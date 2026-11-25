import OversamplingGramPath
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The marked-minor expansion on the actual ordered coordinate histories. -/

namespace RPCholesky.Oversampling.GramPath

open Finset
open scoped InnerProductSpace BigOperators

variable {𝕜 V ι : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [DecidableEq ι]

noncomputable def signal (f : ι → V) : Matrix ι ι 𝕜 := gram f - 1

noncomputable def minor (f : ι → V) (D : Finset ι) : 𝕜 :=
  ((signal (𝕜 := 𝕜) f).submatrix (fun x : ↑D => x.val) (fun x : ↑D => x.val)).det

theorem marked_step (f : ι → V) (D : Finset ι) (j : ι) (hj : j ∉ D) (hf : f j ≠ 0) :
    ((‖f j‖ ^ 2 : ℝ) : 𝕜) * minor (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) D =
      minor (𝕜 := 𝕜) f D + minor (𝕜 := 𝕜) f (insert j D) := by
  have hsignal : (1 : Matrix ι ι 𝕜) + signal (𝕜 := 𝕜) f = gram f := by
    simp only [signal]
    abel
  have hdiag : 1 + signal (𝕜 := 𝕜) f j j = ((‖f j‖ ^ 2 : ℝ) : 𝕜) := by
    calc
      1 + signal (𝕜 := 𝕜) f j j = ((1 : Matrix ι ι 𝕜) + signal (𝕜 := 𝕜) f) j j := by simp
      _ = _ := by rw [hsignal, RCLike.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (f j)
  have hn : 1 + signal (𝕜 := 𝕜) f j j ≠ 0 := by
    rw [hdiag]
    exact RCLike.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hf))
  have he : (signal (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j)).submatrix (fun x : ↑D => x.val) (fun x : ↑D => x.val) =
      (signalStep (signal (𝕜 := 𝕜) f) j).submatrix (fun x : ↑D => x.val) (fun x : ↑D => x.val) := by
    ext a b
    have ha : a.val ≠ j := fun h => hj (h ▸ a.property)
    have hb : b.val ≠ j := fun h => hj (h ▸ b.property)
    have hh := ordinary_update_flat_entry (signal (𝕜 := 𝕜) f) a.val b.val j ha hb
    rw [hsignal, ← gram_is_original_step] at hh
    change gram (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) a.val b.val -
      (1 : Matrix ι ι 𝕜) a.val b.val = _
    rw [hh]
    abel
  unfold minor
  rw [he, ← hdiag]
  exact signal_marked_minor (signal (𝕜 := 𝕜) f) D j hj hn

noncomputable def pivotProduct : (ι → V) → List ι → 𝕜
  | _, [] => 1
  | f, j :: rest =>
    ((‖f j‖ ^ 2 : ℝ) : 𝕜) * pivotProduct (advance (𝕜 := 𝕜) f j) rest

/-- Every subset in the numerator refers to the initial signal. The state
on the left is computed recursively in the exact order of the pivot list. -/
theorem marked_history (f : ι → V) (path : List ι) (D : Finset ι)
    (hnodup : path.Nodup) (hD : Disjoint D path.toFinset)
    (hpiv : ∀ k : ℕ, ∀ j ∈ path[k]?, residual (𝕜 := 𝕜) f (path.take k) j ≠ 0) :
    pivotProduct (𝕜 := 𝕜) f path * minor (𝕜 := 𝕜) (residual (𝕜 := 𝕜) f path) D =
      ∑ B ∈ path.toFinset.powerset, minor (𝕜 := 𝕜) f (D ∪ B) := by
  induction path generalizing f D with
  | nil =>
    change 1 * minor (𝕜 := 𝕜) f D = _
    simp
  | cons j rest ih =>
    have hrest := List.nodup_cons.mp hnodup
    have hjrest : j ∉ rest.toFinset := by simpa using hrest.1
    have htail : Disjoint D rest.toFinset := hD.mono_right (by simp)
    have hhead : f j ≠ 0 := hpiv 0 j (by simp)
    have hnext : ∀ k : ℕ, ∀ i ∈ rest[k]?,
        residual (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) (rest.take k) i ≠ 0 := by
      intro k i hi
      exact hpiv (k+1) i hi
    rw [pivotProduct, residual_cons, mul_assoc, ih _ _ hrest.2 htail hnext]
    rw [List.toFinset_cons, sum_powerset_insert hjrest, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro B hB
    have hjD : j ∉ D ∪ B := by
      intro h
      rcases mem_union.mp h with h | h
      · exact disjoint_left.mp hD h (by simp)
      · exact hjrest (mem_powerset.mp hB h)
    rw [marked_step f _ _ hjD hhead, union_insert]

variable [Fintype ι]

noncomputable def stateTraceProduct : (ι → V) → List ι → ℝ
  | _, [] => 1
  | f, j :: rest => trace f * stateTraceProduct (advance (𝕜 := 𝕜) f j) rest

omit [DecidableEq ι] in theorem probability_eq_pivotProduct (f : ι → V) (path : List ι) :
    (pathProbability (𝕜 := 𝕜) f path : 𝕜) =
      pivotProduct (𝕜 := 𝕜) f path / (stateTraceProduct (𝕜 := 𝕜) f path : 𝕜) := by
  induction path generalizing f with
  | nil => simp [pathProbability, pivotProduct, stateTraceProduct]
  | cons j rest ih =>
    rw [pathProbability, RCLike.ofReal_mul, RCLike.ofReal_div, ih,
      pivotProduct, stateTraceProduct, RCLike.ofReal_mul, div_mul_div_comm]

theorem normalized_marked_history (f : ι → V) (path : List ι) (D : Finset ι)
    (hnodup : path.Nodup) (hD : Disjoint D path.toFinset)
    (hpiv : ∀ k : ℕ, ∀ j ∈ path[k]?, residual (𝕜 := 𝕜) f (path.take k) j ≠ 0) :
    (pathProbability (𝕜 := 𝕜) f path : 𝕜) * minor (𝕜 := 𝕜) (residual (𝕜 := 𝕜) f path) D =
      (∑ B ∈ path.toFinset.powerset, minor (𝕜 := 𝕜) f (D ∪ B)) /
        (stateTraceProduct (𝕜 := 𝕜) f path : 𝕜) := by
  rw [probability_eq_pivotProduct, div_mul_eq_mul_div, marked_history f path D hnodup hD hpiv]

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.marked_step
#print axioms RPCholesky.Oversampling.GramPath.normalized_marked_history
