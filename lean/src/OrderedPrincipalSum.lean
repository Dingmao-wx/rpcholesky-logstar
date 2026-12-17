import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The sum of ordered principal minors is unchanged by passing to a
diagonalization. Repeated indices are included and contribute zero. -/

namespace RPCholesky.LogarithmicRestart

open Finset Matrix
open scoped BigOperators

variable {α β K : Type*} [Fintype α] [Fintype β] [DecidableEq β] [CommRing K]

omit [Fintype β] in
private theorem sum_orthogonal_product {k : ℕ} (U : Matrix α β K) (V : Matrix β α K)
    (hUV : ∀ a b, ∑ j, V a j*U j b = if a=b then 1 else 0) (d : β → K)
    (q : Fin k → β) (s : Equiv.Perm (Fin k)) :
    (∑ p : Fin k → α, ∏ i, U (p (s i)) (q i)*(d (q i)*V (q i) (p i))) =
      ∏ i, Matrix.diagonal d (q (s i)) (q i) := by
  classical
  let e : (Fin k → α) ≃ (Fin k → α) := Equiv.arrowCongr s.symm (Equiv.refl α)
  calc
    _ = ∑ p : Fin k → α, ∏ i, U (p (s i)) (q i)*(d (q i)*V (q (s i)) (p (s i))) := by
      apply sum_congr rfl
      intro p _
      simp only [prod_mul_distrib]
      rw [Equiv.prod_comp s (fun i => V (q i) (p i))]
    _ = ∑ p : Fin k → α, ∏ i, U (p i) (q i)*(d (q i)*V (q (s i)) (p i)) := by
      exact e.sum_comp (fun p => ∏ i, U (p i) (q i)*(d (q i)*V (q (s i)) (p i)))
    _ = ∏ i, ∑ j, U j (q i)*(d (q i)*V (q (s i)) j) := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
      apply prod_congr rfl
      intro i _
      calc
        _ = (∑ j, V (q (s i)) j*U j (q i))*d (q i) := by
          rw [sum_mul]
          exact sum_congr rfl (fun j _ => by ring)
        _ = _ := by
          rw [hUV, Matrix.diagonal_apply]
          split_ifs <;> simp_all

theorem ordered_principal_sum_diagonalized [DecidableEq α] (k : ℕ) (M : Matrix α α K)
    (U : Matrix α β K) (V : Matrix β α K) (d : β → K)
    (hUV : ∀ a b, ∑ j, V a j*U j b = if a=b then 1 else 0)
    (hm : ∀ i j, M i j = ∑ a, U i a*(d a*V a j)) :
    (∑ p : Fin k → α, (M.submatrix p p).det) =
      ∑ q : Fin k → β, ((Matrix.diagonal d).submatrix q q).det := by
  classical
  let sign := fun s : Equiv.Perm (Fin k) => ((Equiv.Perm.sign s : ℤ) : K)
  let term (p : Fin k → α) (s : Equiv.Perm (Fin k)) (q : Fin k → β) : K :=
    ∏ i, U (p (s i)) (q i)*(d (q i)*V (q i) (p i))
  calc
    _ = ∑ p, ∑ s, ∑ q, sign s*term p s q := by
      simp only [Matrix.det_apply', Matrix.submatrix_apply, hm, prod_univ_sum,
        Fintype.piFinset_univ, mul_sum, sign, term]
    _ = ∑ s, ∑ p, ∑ q, sign s*term p s q := sum_comm
    _ = ∑ s, ∑ q, ∑ p, sign s*term p s q := sum_congr rfl (fun s _ => sum_comm)
    _ = ∑ q, ∑ s, ∑ p, sign s*term p s q := sum_comm
    _ = _ := by
      simp only [← mul_sum, Matrix.det_apply', Matrix.submatrix_apply, sign, term,
        sum_orthogonal_product U V hUV d]

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.ordered_principal_sum_diagonalized
