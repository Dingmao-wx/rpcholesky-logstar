import OrderedListCoefficient
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! The ordered principal-minor sum from an arbitrary listing of the
real eigenvalues of a Hermitian matrix. -/

namespace RPCholesky.LogarithmicRestart

open Finset Matrix
open scoped BigOperators Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] [Fintype ι]

theorem ordered_principal_sum_eigenvalues (M : Matrix ι ι 𝕜) (hM : M.IsHermitian)
    (xs : List ℝ) (e : Fin xs.length ≃ ι) (hxs : ∀ i, xs.get i = hM.eigenvalues (e i))
    (k : ℕ) :
    (∑ p : Fin k → ι, RCLike.re (M.submatrix p p).det) =
      (k.factorial:ℝ)*elementary xs k := by
  classical
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  let V : Matrix ι ι 𝕜 := star U
  let d (i : ι) : 𝕜 := (hM.eigenvalues i : 𝕜)
  have hUV : ∀ a b, ∑ j, V a j*U j b = if a=b then 1 else 0 := by
    intro a b
    rw [← Matrix.mul_apply]
    change (star U*U) a b = _
    rw [unitary.coe_star_mul_self hM.eigenvectorUnitary]
    simp [Matrix.one_apply]
  have hspec : ∀ i j, M i j = ∑ a, U i a*(d a*V a j) := by
    intro i j
    have h : M = U * Matrix.diagonal d * V := hM.spectral_theorem
    rw [h, Matrix.mul_apply]
    apply sum_congr rfl
    intro a _
    rw [Matrix.mul_diagonal]
    ring
  have hm := ordered_principal_sum_diagonalized k M U V d hUV hspec
  have hr := congrArg (RCLike.re : 𝕜 → ℝ) hm
  simp only [map_sum] at hr
  rw [hr]
  let F : (Fin k → Fin xs.length) ≃ (Fin k → ι) := Equiv.arrowCongr (Equiv.refl _) e
  rw [← F.sum_comp, ← ordered_diagonal_sum_list xs k]
  apply sum_congr rfl
  intro p _
  have he : ((Matrix.diagonal d).submatrix (F p) (F p)) =
      ((Matrix.diagonal xs.get).submatrix p p).map (algebraMap ℝ 𝕜) := by
    ext i j
    change Matrix.diagonal d (e (p i)) (e (p j)) =
      ((Matrix.diagonal xs.get (p i) (p j) : ℝ) : 𝕜)
    simp only [Matrix.diagonal_apply, e.injective.eq_iff]
    split_ifs <;> simp [d]
    exact (hxs (p i)).symm
  rw [he]
  change RCLike.re (((algebraMap ℝ 𝕜).mapMatrix ((Matrix.diagonal xs.get).submatrix p p)).det) = _
  rw [← RingHom.map_det]
  simp

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.ordered_principal_sum_eigenvalues
