import LogarithmicRestartGeneral
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Matrix formulation for the original RPCholesky transition kernel. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace ComplexOrder

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

/-- The residual update at coordinate `j`. -/
noncomputable def schurPivot (A : Matrix ι ι 𝕜) (j : ι) : Matrix ι ι 𝕜 :=
  Matrix.of fun i k => A i k - A i j * A j k / A j j

/-- Expected residual trace under the original diagonal-proportional law.
A zero matrix contributes zero regardless of the remaining budget. -/
noncomputable def matrixExpectedTrace : Matrix ι ι 𝕜 → ℕ → ℝ
  | A, 0 => RCLike.re A.trace
  | A, k+1 => ∑ j, (RCLike.re (A j j) / RCLike.re A.trace) *
      matrixExpectedTrace (schurPivot A j) k

omit [DecidableEq ι] in
theorem matrixExpectedTrace_gram (f : ι → V) (k : ℕ) :
    matrixExpectedTrace (gram (𝕜 := 𝕜) f) k = expectedTrace (𝕜 := 𝕜) f k := by
  induction k generalizing f with
  | zero => exact trace_gram_real f
  | succ k ih =>
    rw [matrixExpectedTrace, expectedTrace, trace_gram_real]
    apply sum_congr rfl
    intro j _
    have hg : schurPivot (gram (𝕜 := 𝕜) f) j = gram (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) := by
      ext i l
      exact (gram_is_original_step f j i l).symm
    rw [hg, ih]
    change (RCLike.re ⟪f j, f j⟫_𝕜 / trace f)*_ = _
    rw [← InnerProductSpace.norm_sq_eq_re_inner]

omit [DecidableEq ι] in
theorem gram_of_psd (A : Matrix ι ι 𝕜) (hA : A.PosSemidef) :
    ∃ f : ι → EuclideanSpace 𝕜 ι, gram f = A := by
  obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  let f (j : ι) : EuclideanSpace 𝕜 ι := (WithLp.equiv 2 (ι → 𝕜)).symm fun i => B i j
  refine ⟨f,?_⟩
  have hg : gram (𝕜 := 𝕜) f = Bᴴ * B := by
    ext i j
    change ⟪f i, f j⟫_𝕜 = (Bᴴ * B) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    unfold dotProduct
    apply sum_congr rfl
    intro k _
    change B k j * star (B k i) = star (B k i) * B k j
    exact mul_comm _ _
  exact hg.trans hB.symm

/-- The original RPCholesky algorithm on any finite Hermitian positive
semidefinite matrix reaches the stated relative trace error. -/
theorem original_rpcholesky_relative_psd (A : Matrix ι ι 𝕜) (hA : A.PosSemidef)
    (r : ℕ) (hr : 0 < r) (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = hA.1.eigenvalues (e j)) (horder : Antitone xs.get)
    {ε : ℝ} (hε : 0 < ε) (n s : ℕ) (hn : (r:ℝ) ≤ expTower n)
    (hs : 48*(r:ℝ)/ε ≤ (s:ℝ)) :
    matrixExpectedTrace A (min (Fintype.card ι) (2*r*(1+n)+s)) ≤
      (1+ε)*(xs.drop r).sum := by
  obtain ⟨f,hf⟩ := gram_of_psd A hA
  have transfer (G : Matrix ι ι 𝕜) (hG : G.IsHermitian)
      (hGf : gram (𝕜 := 𝕜) f = G) (hEigen : ∀ j, xs.get j = hG.eigenvalues (e j)) :
      matrixExpectedTrace G (min (Fintype.card ι) (2*r*(1+n)+s)) ≤
        (1+ε)*(xs.drop r).sum := by
    subst G
    rw [matrixExpectedTrace_gram]
    exact original_rpcholesky_relative_spectral_tail f r hr xs e hEigen horder hε n s hn hs
  exact transfer A hA.1 hf he

private theorem expTower_ge_index (j : ℕ) : (j:ℝ)+1 ≤ expTower j := by
  induction j with
  | zero => simp [expTower]
  | succ j ih =>
    rw [expTower, Nat.cast_succ]
    linarith [Real.add_one_le_exp (expTower j)]

private theorem exists_tower_ge (r : ℕ) : ∃ d, (r:ℝ) ≤ expTower d :=
  ⟨r, (le_add_of_nonneg_right zero_le_one).trans (expTower_ge_index r)⟩

/-- The least number of exponential tower iterations needed to reach the rank. -/
noncomputable def logStarRank (r : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_tower_ge r)

theorem logStarRank_spec (r : ℕ) :
    (r:ℝ) ≤ expTower (logStarRank r) ∧
    ∀ j < logStarRank r, expTower j < (r:ℝ) := by
  classical
  exact ⟨Nat.find_spec (exists_tower_ge r),
    fun _ hj => lt_of_not_ge (Nat.find_min (exists_tower_ge r) hj)⟩

/-- The explicit iterated-logarithmic oversampling budget. -/
noncomputable def logarithmicPivotBudget (dimension r : ℕ) (ε : ℝ) : ℕ :=
  min dimension (2*r*(1+logStarRank r) + Nat.ceil (48*(r:ℝ)/ε))

theorem original_rpcholesky_log_star_psd (A : Matrix ι ι 𝕜) (hA : A.PosSemidef)
    (r : ℕ) (hr : 0 < r) (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = hA.1.eigenvalues (e j)) (horder : Antitone xs.get)
    {ε : ℝ} (hε : 0 < ε) :
    matrixExpectedTrace A (logarithmicPivotBudget (Fintype.card ι) r ε) ≤
      (1+ε)*(xs.drop r).sum :=
  original_rpcholesky_relative_psd A hA r hr xs e he horder hε _ _
    (logStarRank_spec r).1 (Nat.le_ceil _)

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.original_rpcholesky_log_star_psd