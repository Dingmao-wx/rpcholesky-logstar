import PivotSpectralEnvelope

/-! A contraction applied to the feature rows cannot increase the optimal
spectral tail. The proof cuts out the image of the original head space. -/

namespace RPCholesky.Oversampling.GramPath

open Finset
open scoped BigOperators Matrix InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

theorem spectral_tail_le_of_norm_bound (f : ι → V)
    (L : V →ₗ[𝕜] V) (c : ℝ) (hL : ∀ v, ‖L v‖ ≤ c*‖v‖)
    (h : (gram (𝕜 := 𝕜) f).IsHermitian)
    (h' : (gram (𝕜 := 𝕜) (fun i => L (f i))).IsHermitian)
    (S D : Finset ι) (hDS : S.card ≤ D.card)
    {t : ℝ} (ht : 0 ≤ t) (hin : ∀ i∈D, t ≤ h'.eigenvalues i)
    (hout : ∀ i∉D, h'.eigenvalues i ≤ t) :
    (∑ i ∈ univ \ D, h'.eigenvalues i) ≤ c^2 * ∑ i ∈ univ \ S, h.eigenvalues i := by
  classical
  let U : Matrix ι ι 𝕜 := h.eigenvectorUnitary
  let g := mixRows U f
  let p (i : S) := L (g i.val)
  let path := (univ : Finset S).toList
  let P := projector (𝕜 := 𝕜) p path
  have hU : U*Uᴴ = 1 := unitary.coe_mul_star_self h.eigenvectorUnitary
  have hcard : path.length ≤ D.card := by simpa [path] using hDS
  have hbound := trace_projected_ge_spectral_complement (fun i => L (f i)) p path h' D hcard ht hin hout
  have hdiag : gram (𝕜 := 𝕜) g = Matrix.diagonal (fun i => (h.eigenvalues i : 𝕜)) :=
    spectral_mixRows f h
  have hn (i) : ‖g i‖^2 = h.eigenvalues i := by
    have he := congrArg (fun M : Matrix ι ι 𝕜 => RCLike.re (M i i)) hdiag
    change RCLike.re ⟪g i, g i⟫_𝕜 = RCLike.re (Matrix.diagonal _ i i) at he
    simpa only [← InnerProductSpace.norm_sq_eq_re_inner, Matrix.diagonal_apply_eq,
      RCLike.ofReal_re] using he
  have heq : mixRows U (fun i => P (L (f i))) = fun i => P (L (g i)) := by
    funext i
    symm
    simp only [g, mixRows, map_sum, map_smul]
  have hzero (i : ι) (hi : i ∈ S) : P (L (g i))=0 := by
    change projector (𝕜 := 𝕜) p path (p ⟨i,hi⟩) = 0
    exact projector_annihilates p path (by simp [path])
  change _ ≤ trace (fun i => P (L (f i))) at hbound
  rw [← trace_mixRows U hU (fun i => P (L (f i))), heq] at hbound
  refine hbound.trans ?_
  unfold trace
  have hz : (∑ i ∈ S, ‖P (L (g i))‖^2) = 0 := by
    exact sum_eq_zero (fun i hi => by simp [hzero i hi])
  rw [← sum_sdiff (subset_univ S), hz, add_zero, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← hn]
  have hproj := projector_contracts (𝕜 := 𝕜) p path (L (g i))
  calc
    _ ≤ (c * ‖g i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (hproj.trans (hL _)) _
    _ = _ := by ring

theorem contraction_spectral_tail_le (f : ι → V)
    (L : V →ₗ[𝕜] V) (hL : ∀ v, ‖L v‖ ≤ ‖v‖)
    (h : (gram (𝕜 := 𝕜) f).IsHermitian)
    (h' : (gram (𝕜 := 𝕜) (fun i => L (f i))).IsHermitian)
    (S D : Finset ι) (hDS : S.card ≤ D.card)
    {t : ℝ} (ht : 0 ≤ t) (hin : ∀ i∈D, t ≤ h'.eigenvalues i)
    (hout : ∀ i∉D, h'.eigenvalues i ≤ t) :
    (∑ i ∈ univ \ D, h'.eigenvalues i) ≤ ∑ i ∈ univ \ S, h.eigenvalues i := by
  simpa only [one_pow, one_mul] using
    spectral_tail_le_of_norm_bound f L 1 (fun v => by simpa only [one_mul] using hL v)
      h h' S D hDS ht hin hout

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.contraction_spectral_tail_le
