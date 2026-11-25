import OversamplingGramMarked
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Realization of the flat-tail matrix by Euclidean features. -/

namespace RPCholesky.Oversampling.GramPath

open Finset
open scoped InnerProductSpace BigOperators

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [DecidableEq ι] [Fintype ι] [Fintype κ]

noncomputable def flatRows (X : Matrix ι κ 𝕜) (i : ι) : EuclideanSpace 𝕜 (ι ⊕ κ) :=
  (WithLp.equiv 2 ((ι ⊕ κ) → 𝕜)).symm fun
    | .inl j => if j = i then 1 else 0
    | .inr a => star (X i a)

def privateCoord (i : ι) : EuclideanSpace 𝕜 (ι ⊕ κ) →ₗ[𝕜] 𝕜 where
  toFun v := v (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gram_flatRows (X : Matrix ι κ 𝕜) :
    gram (flatRows X) = (1 : Matrix ι ι 𝕜) + X * X.conjTranspose := by
  ext i j
  change ⟪flatRows X i, flatRows X j⟫_𝕜 = _
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply', flatRows, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  change (∑ x : ι, (star (if x = i then (1 : 𝕜) else 0)) * (if x = j then 1 else 0)) +
    (∑ a : κ, star (star (X i a)) * star (X j a)) = _
  simp only [star_star]
  congr 1
  simp [Matrix.one_apply, eq_comm]

theorem flatRows_unselected_nonzero (X : Matrix ι κ 𝕜) (path : List ι)
    (i : ι) (hi : i ∉ path) : residual (𝕜 := 𝕜) (flatRows X) path i ≠ 0 := by
  apply unselected_pivot_nonzero (privateCoord i) _ _ hi
  · change (if i = i then (1 : 𝕜) else 0) = 1
    simp
  · intro j hj
    change (if i = j then (1 : 𝕜) else 0) = 0
    simp [Ne.symm hj]

theorem flatRows_signal (X : Matrix ι κ 𝕜) :
    signal (flatRows X) = X * X.conjTranspose := by
  rw [signal, gram_flatRows]
  abel

omit [DecidableEq ι] [Fintype ι] in
theorem getElem?_not_mem_prefix (path : List ι) (h : path.Nodup) (k : ℕ) {i : ι}
    (hi : i ∈ path[k]?) : i ∉ path.take k := by
  induction path generalizing k with
  | nil => simp
  | cons j rest ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hr : i ∈ rest[k]? := hi
      rw [List.take_succ_cons, List.mem_cons, not_or]
      have hn := List.nodup_cons.mp h
      exact ⟨fun he => hn.1 (he ▸ List.mem_of_getElem? (Option.mem_def.mp hr)), ih hn.2 k hr⟩

theorem flatRows_normalized_history (X : Matrix ι κ 𝕜) (path : List ι) (D : Finset ι)
    (hnodup : path.Nodup) (hD : Disjoint D path.toFinset) :
    (pathProbability (𝕜 := 𝕜) (flatRows X) path : 𝕜) *
        minor (𝕜 := 𝕜) (residual (𝕜 := 𝕜) (flatRows X) path) D =
      (∑ B ∈ path.toFinset.powerset,
        ((X * X.conjTranspose).submatrix
          (fun x : ↑(D ∪ B) => x.val) (fun x : ↑(D ∪ B) => x.val)).det) /
        (stateTraceProduct (𝕜 := 𝕜) (flatRows X) path : 𝕜) := by
  rw [normalized_marked_history _ path D hnodup hD]
  · simp only [minor, flatRows_signal]
  · intro k j hj
    exact flatRows_unselected_nonzero X _ _ (getElem?_not_mem_prefix path hnodup k hj)

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.gram_flatRows
#print axioms RPCholesky.Oversampling.GramPath.flatRows_unselected_nonzero
#print axioms RPCholesky.Oversampling.GramPath.flatRows_normalized_history
