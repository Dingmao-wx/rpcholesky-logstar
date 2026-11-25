import OversamplingScaledTrace
import Mathlib.Algebra.BigOperators.Fin

/-! Transfer of prefix trace bounds to a lower bound for the actual expectation. -/

namespace RPCholesky.Oversampling.GramPath

open Finset
open scoped BigOperators

variable {𝕜 ι κ V : Type*} [RCLike 𝕜] [DecidableEq ι] [Fintype ι] [Fintype κ]
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

omit [DecidableEq ι] in
theorem stateTraceProduct_eq_prefix (f : ι → V) (path : List ι) :
    stateTraceProduct (𝕜 := 𝕜) f path =
      ∏ j : Fin path.length, trace (residual (𝕜 := 𝕜) f (path.take j.val)) := by
  induction path generalizing f with
  | nil => simp [stateTraceProduct]
  | cons j rest ih =>
    rw [stateTraceProduct, ih, List.length_cons, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.take_zero, List.take_succ_cons, residual_cons]
    rfl

theorem flatRows_stateTraceProduct_pos (X : Matrix ι κ 𝕜) (path : List ι) (h : path.Nodup) :
    0 < stateTraceProduct (𝕜 := 𝕜) (flatRows X) path := by
  rw [stateTraceProduct_eq_prefix]
  apply prod_pos
  intro j _
  let i := path[j.val]
  have hi : i ∈ path[j.val]? := by
    change path[j.val]? = some i
    exact List.getElem?_eq_getElem j.isLt
  let f := residual (𝕜 := 𝕜) (flatRows X) (path.take j.val)
  have hf : f i ≠ 0 := flatRows_unselected_nonzero X _ _ (getElem?_not_mem_prefix _ h _ hi)
  have hd : 0 < ‖f i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hf) _
  exact hd.trans_le (single_le_sum (fun j _ => sq_nonneg ‖f j‖) (mem_univ i))

/-- The result of multiplying prefix trace caps and summing their reciprocals
against a common marked principal minor. -/
theorem expectedTrace_ge_marked_family {β : Type*} [Fintype β] (X : Matrix ι κ 𝕜)
    (k : ℕ) (p : β ↪ (Fin k → ι)) (D : Finset ι)
    (i : β → ι) (cap : β → Fin k → ℝ)
    (hnodup : ∀ b, (List.ofFn (p b)).Nodup)
    (hi : ∀ b, i b ∉ List.ofFn (p b))
    (hD : ∀ b, i b ∈ D ∧ D \ {i b} ⊆ (List.ofFn (p b)).toFinset)
    (hcap : ∀ b (j : Fin k), trace (residual (𝕜 := 𝕜) (flatRows X)
      ((List.ofFn (p b)).take j.val)) ≤ cap b j) :
    (∑ b, RCLike.re (minor (𝕜 := 𝕜) (flatRows X) D) / ∏ j, cap b j) ≤
      expectedTrace (𝕜 := 𝕜) (flatRows X) k := by
  apply expectedTrace_ge_history_family _ _ p
  intro b
  let path := List.ofFn (p b)
  have hpos := flatRows_stateTraceProduct_pos X path (hnodup b)
  have hle : stateTraceProduct (𝕜 := 𝕜) (flatRows X) path ≤ ∏ j, cap b j := by
    rw [stateTraceProduct_eq_prefix]
    let e : Fin path.length ≃ Fin k := finCongr List.length_ofFn
    rw [← e.prod_comp]
    apply prod_le_prod
    · exact fun _ _ => trace_nonneg _
    · exact fun j _ => hcap b (e j)
  have he : ({i b} : Finset ι) ∪ (D \ {i b}) = D :=
    union_sdiff_of_subset (singleton_subset_iff.mpr (hD b).1)
  refine (div_le_div_of_nonneg_left (initial_minor_re_nonneg X D) hpos hle).trans ?_
  rw [← he]
  exact flatRows_path_lower X path (i b) (hnodup b) (hi b) _ (hD b).2

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.stateTraceProduct_eq_prefix
#print axioms RPCholesky.Oversampling.GramPath.flatRows_stateTraceProduct_pos
#print axioms RPCholesky.Oversampling.GramPath.expectedTrace_ge_marked_family
