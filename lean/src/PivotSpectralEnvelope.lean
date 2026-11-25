import PivotSpectralRows

/-! Spectral lower bounds on the trace of every original pivot history. -/

namespace RPCholesky.Oversampling.GramPath

open Finset
open scoped BigOperators InnerProductSpace Matrix

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

theorem orthogonal_loss_weights {κ : Type*} (g : ι → V) (f : κ → V)
    (hg : ∀ i j, i ≠ j → ⟪g i,g j⟫_𝕜 = 0) (path : List κ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∑ i, w i) ≤ (path.length:ℝ) ∧
      ∀ i, ‖g i‖^2 - ‖projector (𝕜 := 𝕜) f path (g i)‖^2 = ‖g i‖^2*w i := by
  classical
  let S : Finset ι := univ.filter (fun i => g i ≠ 0)
  let P := projector (𝕜 := 𝕜) f path
  let u (i : S) := ((‖g i.val‖ : 𝕜)⁻¹) • g i.val
  have hn (i : S) : 0 < ‖g i.val‖ := norm_pos_iff.mpr (mem_filter.mp i.property).2
  have hu (i : S) : ‖u i‖ = 1 := by
    rw [show u i = ((‖g i.val‖ : 𝕜)⁻¹) • g i.val from rfl, norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_nonneg (hn i).le, inv_mul_cancel₀ (hn i).ne']
  have huo : Orthonormal 𝕜 u := by
    apply orthonormal_iff_ite.mpr
    intro i j
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hu]
      simp
    · rw [if_neg he]
      have hij : i.val ≠ j.val := fun h => he (Subtype.ext h)
      simp [u, inner_smul_left, inner_smul_right, hg _ _ hij]
  let w (i : ι) : ℝ := if hi : i ∈ S then 1-‖P (u ⟨i,hi⟩)‖^2 else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    unfold w
    split_ifs with hi
    · have hb := projector_contracts (𝕜 := 𝕜) f path (u ⟨i,hi⟩)
      rw [hu] at hb
      change ‖P (u ⟨i,hi⟩)‖ ≤ 1 at hb
      exact ⟨by nlinarith [norm_nonneg (P (u ⟨i,hi⟩))], by nlinarith⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · have h := orthonormal_loss_path u huo f path LinearMap.id (fun _ => le_rfl)
    simp only [LinearMap.id_apply, hu, one_pow, ← sum_sub_distrib] at h
    have he : (∑ i, w i) = ∑ i : S, (1-‖P (u i)‖^2) := by
      calc
        _ = ∑ i ∈ S, w i := by
          symm
          exact sum_subset (subset_univ _) (fun i _ hi => by simp [w,hi])
        _ = ∑ i : S, w i.val := (Finset.sum_coe_sort S w).symm
        _ = _ := by
          apply sum_congr rfl
          intro i _
          simp [w,i.property]
    rwa [he]
  · intro i
    by_cases hi : i ∈ S
    · have he : g i = (‖g i‖ : 𝕜) • u ⟨i,hi⟩ := by
        have hh : (‖g i‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hn ⟨i,hi⟩).ne'
        simp [u, smul_smul, mul_inv_cancel₀ hh]
      have hnorm : ‖P (g i)‖ = ‖g i‖*‖P (u ⟨i,hi⟩)‖ := by
        calc
          _ = ‖P ((‖g i‖ : 𝕜) • u ⟨i,hi⟩)‖ := congrArg (fun v => ‖P v‖) he
          _ = _ := by rw [map_smul,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
      change ‖g i‖^2 - ‖P (g i)‖^2 = _
      simp only [w,dif_pos hi,hnorm]
      ring
    · have hzero : g i = 0 := by simpa [S] using hi
      simp [w,hi,hzero]

theorem weighted_eigenvalues_le_head (d w : ι → ℝ) (S : Finset ι) {t : ℝ}
    (ht : 0 ≤ t) (hin : ∀ i∈S, t ≤ d i) (hout : ∀ i∉S, d i ≤ t)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hbudget : (∑ i, w i) ≤ (S.card:ℝ)) :
    (∑ i, d i*w i) ≤ ∑ i ∈ S, d i := by
  classical
  have hp (i : ι) : d i*w i ≤ (if i∈S then d i-t else 0)+t*w i := by
    by_cases h : i∈S
    · simp only [h, if_true]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hin i h)) (sub_nonneg.mpr (hw i).2)]
    · simpa [h] using mul_le_mul_of_nonneg_right (hout i h) (hw i).1
  calc
    _ ≤ ∑ i, ((if i∈S then d i-t else 0)+t*w i) := sum_le_sum (fun i _ => hp i)
    _ = (∑ i ∈ S, d i)-(S.card:ℝ)*t + t*(∑ i, w i) := by
      rw [sum_add_distrib, ← sum_filter, ← mul_sum]
      have hfilter : (univ.filter (fun i => i∈S)) = S := by ext; simp
      rw [hfilter, sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hbudget ht]

theorem trace_projected_ge_spectral_complement {κ : Type*} (f : ι → V) (piv : κ → V) (path : List κ)
    (h : (gram (𝕜 := 𝕜) f).IsHermitian) (S : Finset ι) (hcard : path.length ≤ S.card)
    {t : ℝ} (ht : 0 ≤ t) (hin : ∀ i∈S, t ≤ h.eigenvalues i)
    (hout : ∀ i∉S, h.eigenvalues i ≤ t) :
    (∑ i ∈ univ \ S, h.eigenvalues i) ≤ trace (fun i => projector (𝕜 := 𝕜) piv path (f i)) := by
  let U : Matrix ι ι 𝕜 := h.eigenvectorUnitary
  let g := mixRows U f
  let P := projector (𝕜 := 𝕜) piv path
  have hU : U*Uᴴ = 1 := unitary.coe_mul_star_self h.eigenvectorUnitary
  have hdiag : gram (𝕜 := 𝕜) g = Matrix.diagonal (fun i => (h.eigenvalues i : 𝕜)) :=
    spectral_mixRows f h
  have hn (i) : ‖g i‖^2 = h.eigenvalues i := by
    have he := congrArg (fun M : Matrix ι ι 𝕜 => RCLike.re (M i i)) hdiag
    change RCLike.re ⟪g i, g i⟫_𝕜 = RCLike.re (Matrix.diagonal _ i i) at he
    simpa only [← InnerProductSpace.norm_sq_eq_re_inner, Matrix.diagonal_apply_eq,
      RCLike.ofReal_re] using he
  have ho (i j) (hne : i ≠ j) : ⟪g i,g j⟫_𝕜=0 := by
    have he := congrArg (fun M : Matrix ι ι 𝕜 => M i j) hdiag
    change ⟪g i,g j⟫_𝕜 = Matrix.diagonal _ i j at he
    simpa [Matrix.diagonal_apply, hne] using he
  obtain ⟨w,hw,hbudget,hloss⟩ := orthogonal_loss_weights g piv ho path
  have hl := weighted_eigenvalues_le_head h.eigenvalues w S ht hin hout hw
    (hbudget.trans (by exact_mod_cast hcard))
  have hP : (fun i => P (g i)) = mixRows U (fun i => projector (𝕜 := 𝕜) piv path (f i)) := by
    funext i
    exact projector_mixRows piv f path U i
  have henergy : (∑ i, h.eigenvalues i*w i) =
      (∑ i, h.eigenvalues i) - trace (fun i => projector (𝕜 := 𝕜) piv path (f i)) := by
    calc
      _ = ∑ i, (‖g i‖^2-‖P (g i)‖^2) := by
        apply sum_congr rfl
        intro i _
        rw [hloss, hn]
      _ = _ := by
        rw [sum_sub_distrib]
        simp only [hn]
        have he : (∑ i, ‖P (g i)‖^2) = trace (fun i => projector (𝕜 := 𝕜) piv path (f i)) := by
          change trace (fun i => P (g i)) = _
          rw [hP, trace_mixRows U hU]
        rw [he]
  rw [henergy, ← sum_sdiff (subset_univ S)] at hl
  linarith

theorem trace_residual_ge_spectral_complement (f : ι → V) (path : List ι)
    (h : (gram (𝕜 := 𝕜) f).IsHermitian) (S : Finset ι) (hcard : path.length ≤ S.card)
    {t : ℝ} (ht : 0 ≤ t) (hin : ∀ i∈S, t ≤ h.eigenvalues i)
    (hout : ∀ i∉S, h.eigenvalues i ≤ t) :
    (∑ i ∈ univ \ S, h.eigenvalues i) ≤ trace (residual (𝕜 := 𝕜) f path) :=
  trace_projected_ge_spectral_complement f f path h S hcard ht hin hout
end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.orthogonal_loss_weights
#print axioms RPCholesky.Oversampling.GramPath.weighted_eigenvalues_le_head

#print axioms RPCholesky.Oversampling.GramPath.trace_residual_ge_spectral_complement
