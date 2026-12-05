import TraceMomentRestart
import LogarithmicRestartMatrix

namespace RPCholesky.LogarithmicRestart
open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace ComplexOrder

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

noncomputable def matrixExpectedTracePower (r : ℕ) : Matrix ι ι 𝕜 → ℕ → ℝ
  | A, 0 => (RCLike.re A.trace)^r
  | A, k+1 => ∑ j, (RCLike.re (A j j) / RCLike.re A.trace) *
      matrixExpectedTracePower r (schurPivot A j) k

omit [DecidableEq ι] in
theorem matrixExpectedTracePower_gram {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (f : ι → V) (r k : ℕ) :
    matrixExpectedTracePower r (gram (𝕜 := 𝕜) f) k =
      expectedTracePower (𝕜 := 𝕜) r f k := by
  induction k generalizing f with
  | zero => simp only [matrixExpectedTracePower, expectedTracePower, trace_gram_real]
  | succ k ih =>
    rw [matrixExpectedTracePower, expectedTracePower, trace_gram_real]
    apply sum_congr rfl
    intro j _
    have hg : schurPivot (gram (𝕜 := 𝕜) f) j = gram (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) := by
      ext i l
      exact (gram_is_original_step f j i l).symm
    rw [hg, ih]
    change (RCLike.re ⟪f j, f j⟫_𝕜 / trace f)*_ = _
    rw [← InnerProductSpace.norm_sq_eq_re_inner]

/-- The normalized trace power bound for the original diagonal-proportional
Schur update on a finite Hermitian PSD input. -/
theorem original_rpcholesky_psd_unit_tail_power (A : Matrix ι ι 𝕜) (hA : A.PosSemidef)
    (r : ℕ) (hr : 0 < r) (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = hA.1.eigenvalues (e j)) (ho : Antitone xs.get)
    (hunit : (xs.drop r).sum = 1) :
    matrixExpectedTracePower r A (2*r*(1+logStarRank r)) ≤ (48:ℝ)^r := by
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  let f (j : ι) : EuclideanSpace 𝕜 ι := (WithLp.equiv 2 (ι → 𝕜)).symm fun i => B i j
  have hg : gram (𝕜 := 𝕜) f = A := by
    calc
      _ = Bᴴ * B := by
        ext i j
        change ⟪f i, f j⟫_𝕜 = (Bᴴ * B) i j
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
        unfold dotProduct
        apply sum_congr rfl
        intro k _
        change B k j * star (B k i) = star (B k i) * B k j
        exact mul_comm _ _
      _ = _ := hB.symm
  have transfer (H : Matrix ι ι 𝕜) (hH : H.IsHermitian) (hh : gram (𝕜 := 𝕜) f = H)
      (hEigen : ∀ j, xs.get j = hH.eigenvalues (e j)) :
      matrixExpectedTracePower r H (2*r*(1+logStarRank r)) ≤ (48:ℝ)^r := by
    subst H
    rw [matrixExpectedTracePower_gram, two_mul]
    exact original_rpcholesky_unit_tail_power f r hr xs e hEigen ho hunit _
      (logStarRank_spec r).1
  exact transfer A hA.1 hg he

end RPCholesky.LogarithmicRestart
#print axioms RPCholesky.LogarithmicRestart.original_rpcholesky_psd_unit_tail_power
