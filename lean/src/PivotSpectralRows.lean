import PivotOrthonormalLoss
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Unitary mixing in the coordinate index preserves total squared row
norm and diagonalizes row inner products. -/

namespace RPCholesky.Oversampling.GramPath

open Finset
open scoped BigOperators InnerProductSpace Matrix

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι]

noncomputable def mixRows (U : Matrix ι ι 𝕜) (f : ι → V) : ι → V :=
  fun i => ∑ j, U j i • f j

theorem gram_mixRows (U : Matrix ι ι 𝕜) (f : ι → V) :
    gram (mixRows U f) = (Uᴴ * gram f) * U := by
  ext i j
  change ⟪∑ a, U a i • f a, ∑ b, U b j • f b⟫_𝕜 = _
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change _ = (starRingEnd 𝕜) (U b i) * ⟪f b, f a⟫_𝕜 * U a j
  ring

theorem trace_gram_real (f : ι → V) :
    RCLike.re (Matrix.trace (gram (𝕜 := 𝕜) f)) = trace f := by
  unfold trace Matrix.trace
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change RCLike.re ⟪f i, f i⟫_𝕜 = _
  rw [← InnerProductSpace.norm_sq_eq_re_inner]

variable [DecidableEq ι]

theorem trace_mixRows (U : Matrix ι ι 𝕜) (hU : U*Uᴴ = 1) (f : ι → V) :
    trace (mixRows U f) = trace f := by
  rw [← trace_gram_real (𝕜 := 𝕜) (mixRows U f), ← trace_gram_real (𝕜 := 𝕜) f, gram_mixRows]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc, hU, Matrix.mul_one]

omit [DecidableEq ι] in theorem projector_mixRows {κ : Type*} (f : κ → V) (h : ι → V) (path : List κ) (U : Matrix ι ι 𝕜) (i : ι) :
    projector (𝕜 := 𝕜) f path (mixRows U h i) =
      mixRows U (fun j => projector (𝕜 := 𝕜) f path (h j)) i := by
  simp only [mixRows, map_sum, map_smul]

omit [Fintype ι] [DecidableEq ι] in theorem gram_isHermitian (f : ι → V) : (gram (𝕜 := 𝕜) f).IsHermitian := by
  ext i j
  exact inner_conj_symm _ _

theorem spectral_mixRows (f : ι → V) (h : (gram (𝕜 := 𝕜) f).IsHermitian) :
    gram (𝕜 := 𝕜) (mixRows (h.eigenvectorUnitary : Matrix ι ι 𝕜) f) =
      Matrix.diagonal (fun i => (h.eigenvalues i : 𝕜)) := by
  rw [gram_mixRows]
  exact h.star_mul_self_mul_eq_diagonal

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.gram_mixRows
#print axioms RPCholesky.Oversampling.GramPath.trace_mixRows
#print axioms RPCholesky.Oversampling.GramPath.spectral_mixRows
