import PivotSpectralRows
import LogarithmicRestartProcess

/-! General expected trace drift from the actual Gram spectrum. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped BigOperators InnerProductSpace Matrix

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

theorem spectral_row_norm_sq (f : ι → V) (h : (gram (𝕜 := 𝕜) f).IsHermitian) (i : ι) :
    ‖mixRows (h.eigenvectorUnitary : Matrix ι ι 𝕜) f i‖^2 = h.eigenvalues i := by
  have he := congrArg (fun M : Matrix ι ι 𝕜 => RCLike.re (M i i)) (spectral_mixRows f h)
  change RCLike.re ⟪_, _⟫_𝕜 = RCLike.re (Matrix.diagonal _ i i) at he
  simpa only [← InnerProductSpace.norm_sq_eq_re_inner, Matrix.diagonal_apply_eq,
    RCLike.ofReal_re] using he

theorem trace_eq_spectral_sum (f : ι → V) (h : (gram (𝕜 := 𝕜) f).IsHermitian) :
    trace f = ∑ i, h.eigenvalues i := by
  let U : Matrix ι ι 𝕜 := h.eigenvectorUnitary
  rw [← trace_mixRows U (unitary.coe_mul_star_self h.eigenvectorUnitary)]
  unfold trace
  exact sum_congr rfl (fun i _ => spectral_row_norm_sq f h i)

theorem squaredGramRows_eq_spectral (f : ι → V) (h : (gram (𝕜 := 𝕜) f).IsHermitian) :
    (∑ j, squaredGramRow (𝕜 := 𝕜) f j) = ∑ j, (h.eigenvalues j)^2 := by
  let G := gram (𝕜 := 𝕜) f
  let U : Matrix ι ι 𝕜 := h.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (h.eigenvalues i : 𝕜))
  let V' := star U
  have hvu : V' * U = 1 := unitary.coe_star_mul_self h.eigenvectorUnitary
  have huv : U * V' = 1 := unitary.coe_mul_star_self h.eigenvectorUnitary
  have hG : G = U*D*V' := h.spectral_theorem
  have hsq : G*G = U*(D*D)*V' := by
    calc
      _ = U*D*(V'*U)*D*V' := by rw [hG]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hvu, mul_one, Matrix.mul_assoc U D D]
  have hrow : RCLike.re (Matrix.trace (G*Gᴴ)) = ∑ j, squaredGramRow (𝕜 := 𝕜) f j := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, map_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def]
    apply sum_congr rfl
    intro j _
    unfold squaredGramRow
    apply sum_congr rfl
    intro i _
    change RCLike.re (⟪f j,f i⟫_𝕜 * (starRingEnd 𝕜) ⟪f j,f i⟫_𝕜) = _
    rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← hrow, h.eq, hsq, Matrix.trace_mul_comm _ V', ← Matrix.mul_assoc V' U, hvu, one_mul]
  dsimp only [D]
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, map_sum]
  exact sum_congr rfl (fun i _ => by simp only [← RCLike.ofReal_mul, RCLike.ofReal_re, pow_two])

/-- The tail bound is enough for the scalar tangent drift at one actual pivot. -/
theorem spectral_tangent_step (f : ι → V) (r : ℕ) (hr : 0 < r)
    (h : (gram (𝕜 := 𝕜) f).IsHermitian) (S : Finset ι) (hc : S.card = r)
    (htail : ∑ i ∈ univ \ S, h.eigenvalues i ≤ 1)
    (a : ℝ) (ha : 0 ≤ a) :
    expectedTrace (𝕜 := 𝕜) f 1 ≤ (1-(2*a-a^2)/(r:ℝ))*trace f+2*a/(r:ℝ) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hs (i : ι) : 0 ≤ h.eigenvalues i := by rw [← spectral_row_norm_sq f h i]; positivity
  have htrace := trace_eq_spectral_sum f h
  rw [← sum_sdiff (subset_univ S)] at htrace
  let x := trace f
  let y := ∑ i ∈ S, h.eigenvalues i
  have hy : 0 ≤ y := sum_nonneg (fun i _ => hs i)
  have hxy : x-1 ≤ y := by dsimp [x,y]; linarith
  rw [expectedTrace_one_eq]
  change x - _/x ≤ (1-(2*a-a^2)/(r:ℝ))*x+2*a/(r:ℝ)
  by_cases hx : x=0
  · rw [hx,div_zero,sub_zero,mul_zero,zero_add]
    positivity
  · have hx' : 0 < x := lt_of_le_of_ne (trace_nonneg f) (Ne.symm hx)
    have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) h.eigenvalues
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hc] at hh
    have hF : y^2 ≤ (r:ℝ)*∑ j, squaredGramRow (𝕜 := 𝕜) f j := by
      rw [squaredGramRows_eq_spectral f h]
      exact hh.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _)) hp.le)
    have h0 : (2*a*(x-1)-a^2*x)*x ≤ y^2 := by
      nlinarith only [sq_nonneg (y-a*x),
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
          (mul_nonneg hx'.le (sub_nonneg.mpr hxy))]
    have hb : (2*a*(x-1)-a^2*x)/(r:ℝ) ≤
        (∑ j, squaredGramRow (𝕜 := 𝕜) f j)/x := by
      apply (le_div_iff₀ hx').mpr
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hp).mpr (h0.trans (by simpa only [mul_comm (r:ℝ)] using hF))
    calc
      _ ≤ x-(2*a*(x-1)-a^2*x)/(r:ℝ) := sub_le_sub_left hb _
      _ = _ := by ring

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.squaredGramRows_eq_spectral
#print axioms RPCholesky.LogarithmicRestart.spectral_tangent_step

