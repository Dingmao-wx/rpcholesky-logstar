import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pathwise lift of the one-step marked-minor identity. The determinant
identity is an explicit hypothesis. -/

namespace RPCholesky.Oversampling

open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

noncomputable def rateProduct (rate : Finset ι → ι → ℝ) :
    Finset ι → List ι → ℝ
  | _, [] => 1
  | selected, j :: rest => rate selected j * rateProduct rate (insert j selected) rest

noncomputable def traceProduct (trace : Finset ι → ℝ) :
    Finset ι → List ι → ℝ
  | _, [] => 1
  | selected, j :: rest => trace selected * traceProduct trace (insert j selected) rest

theorem probabilityProduct_eq (rate : Finset ι → ι → ℝ) (trace : Finset ι → ℝ) :
    ∀ (path : List ι) (S : Finset ι),
    rateProduct (fun selected j => rate selected j/trace selected) S path =
      rateProduct rate S path/traceProduct trace S path := by
  intro path
  induction path with
  | nil => intro S; simp [rateProduct, traceProduct]
  | cons j rest ih =>
    intro S
    simp only [rateProduct, traceProduct, ih, div_mul_div_comm]

/-- A trace-independent identity for the sum over all marked subsets of
the pivot path, assuming the one-step determinant identity. -/
theorem marked_path_expansion (rate : Finset ι → ι → ℝ)
    (minor : Finset ι → Finset ι → ℝ)
    (hstep : ∀ S D j, j∉S → j∉D → Disjoint S D →
      rate S j*minor (insert j S) D = minor S D+minor S (insert j D)) :
    ∀ (path : List ι) (S D : Finset ι), path.Nodup → Disjoint path.toFinset S →
      Disjoint D (S∪path.toFinset) →
      rateProduct rate S path * minor (S∪path.toFinset) D =
        ∑ B ∈ path.toFinset.powerset, minor S (D∪B) := by
  intro path
  induction path with
  | nil => intro S D _ _ _; simp [rateProduct]
  | cons j rest ih =>
    intro S D hnodup havoid hD
    have hrest := (List.nodup_cons.mp hnodup)
    have hjrest : j∉rest.toFinset := by simpa using hrest.1
    have hjS : j∉S := by
      intro hj
      exact disjoint_left.mp havoid (by simp) hj
    have hav : Disjoint rest.toFinset (insert j S) := by
      apply disjoint_left.mpr
      intro i hir his
      rcases mem_insert.mp his with h | h
      · exact hjrest (h ▸ hir)
      · exact disjoint_left.mp havoid (by simp [hir]) h
    have hD' : Disjoint D (insert j S ∪ rest.toFinset) := by
      simpa only [List.toFinset_cons, union_insert, insert_union] using hD
    simp only [List.toFinset_cons, rateProduct, union_insert, ← insert_union, mul_assoc]
    rw [ih _ _ hrest.2 hav hD', sum_powerset_insert hjrest, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro B hB
    have hsub : B⊆rest.toFinset := mem_powerset.mp hB
    have hjD : j∉D∪B := by
      intro hij
      rcases mem_union.mp hij with hi | hi
      · exact disjoint_left.mp hD hi (by simp)
      · exact hjrest (hsub hi)
    have hdisj : Disjoint S (D∪B) := by
      apply disjoint_left.mpr
      intro i his hiDB
      rcases mem_union.mp hiDB with hid | hib
      · exact disjoint_left.mp hD hid (by simp [his])
      · exact disjoint_left.mp havoid (by simp [hsub hib]) his
    rw [hstep S (D∪B) j hjS hjD hdisj, union_insert]

/-- Normalizing the path weights does not change the marked-subset numerator. -/
theorem normalized_marked_path (rate : Finset ι → ι → ℝ) (trace : Finset ι → ℝ)
    (minor : Finset ι → Finset ι → ℝ)
    (hstep : ∀ S D j, j∉S → j∉D → Disjoint S D →
      rate S j*minor (insert j S) D = minor S D+minor S (insert j D))
    (path : List ι) (S D : Finset ι) (hnodup : path.Nodup)
    (havoid : Disjoint path.toFinset S) (hD : Disjoint D (S∪path.toFinset)) :
    rateProduct (fun selected j => rate selected j/trace selected) S path *
        minor (S∪path.toFinset) D =
      (∑ B ∈ path.toFinset.powerset, minor S (D∪B))/traceProduct trace S path := by
  rw [probabilityProduct_eq, div_mul_eq_mul_div,
    marked_path_expansion rate minor hstep path S D hnodup havoid hD]

end RPCholesky.Oversampling

#print axioms RPCholesky.Oversampling.marked_path_expansion
#print axioms RPCholesky.Oversampling.normalized_marked_path

