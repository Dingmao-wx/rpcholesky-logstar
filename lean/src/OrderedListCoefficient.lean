import LogarithmicRestartCoefficients
import OrderedDiagonalSum

/-! Connect the recursive scalar coefficient to the finite subset sum. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

theorem elementary_eq_subset_sum (xs : List ℝ) (k : ℕ) :
    elementary xs k = ∑ s ∈ (univ : Finset (Fin xs.length)).powersetCard k,
      ∏ i ∈ s, xs.get i := by
  classical
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => simp [elementary]
    | succ k =>
      have hempty : (univ : Finset (Fin ([] : List ℝ).length)) = ∅ := by ext i; exact Fin.elim0 i
      have hps : (∅ : Finset (Fin 0)).powersetCard (k+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [elementary, hempty, hps]
  | cons a xs ih =>
    cases k with
    | zero => simp [elementary]
    | succ k =>
      let e : Fin xs.length ↪ Fin (xs.length+1) := ⟨Fin.succ, Fin.succ_injective _⟩
      let remain := (univ : Finset (Fin xs.length)).map e
      have hzero : (0 : Fin (xs.length+1)) ∉ remain := by
        intro h
        obtain ⟨i,_,he⟩ := mem_map.mp h
        exact Fin.succ_ne_zero i he
      have hset : (univ : Finset (Fin (xs.length+1))) = insert 0 remain := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · exact iff_of_true (mem_univ _) (mem_insert_of_mem (mem_map.mpr ⟨j,mem_univ _,rfl⟩))
      let f : Fin (xs.length+1) → ℝ := fun i => (a::xs).get i
      have hf0 : f 0 = a := rfl
      have hfe (i : Fin xs.length) : f (e i) = xs.get i := rfl
      have hmap (j : ℕ) :
          (∑ s ∈ remain.powersetCard j, ∏ i ∈ s, f i) = elementary xs j := by
        rw [ih j]
        simp only [remain, powersetCard_map, sum_map, RelEmbedding.coe_toEmbedding,
          mapEmbedding_apply, prod_map, hfe]
      have hdisj : Disjoint (remain.powersetCard (k+1)) ((remain.powersetCard k).image (insert 0)) := by
        apply disjoint_left.mpr
        intro s hs ht
        obtain ⟨t,_,he⟩ := mem_image.mp ht
        exact hzero ((mem_powersetCard.mp hs).1 (he ▸ mem_insert_self 0 t))
      change elementary xs (k+1)+a*elementary xs k =
        ∑ s ∈ (univ : Finset (Fin (xs.length+1))).powersetCard (k+1), ∏ i ∈ s, f i
      rw [hset, powersetCard_succ_insert hzero, sum_union hdisj, hmap]
      congr 1
      rw [sum_image]
      · rw [← hmap k, mul_sum]
        apply sum_congr rfl
        intro s hs
        rw [prod_insert (fun h => hzero ((mem_powersetCard.mp hs).1 h)), hf0]
      · intro s hs t ht h
        have h' := congrArg (erase · 0) h
        simpa [erase_insert (fun hz => hzero ((mem_powersetCard.mp hs).1 hz)),
          erase_insert (fun hz => hzero ((mem_powersetCard.mp ht).1 hz))] using h'

theorem ordered_diagonal_sum_list (xs : List ℝ) (k : ℕ) :
    (∑ p : Fin k → Fin xs.length, ((Matrix.diagonal xs.get).submatrix p p).det) =
      (k.factorial:ℝ)*elementary xs k := by
  rw [ordered_diagonal_sum, elementary_eq_subset_sum]

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.elementary_eq_subset_sum
#print axioms RPCholesky.LogarithmicRestart.ordered_diagonal_sum_list
