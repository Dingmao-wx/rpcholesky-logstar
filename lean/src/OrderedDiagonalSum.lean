import OrderedPrincipalSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset

/-! Group the nonzero diagonal terms by their selected coordinate sets. -/

namespace RPCholesky.LogarithmicRestart

open Finset Matrix
open scoped BigOperators

variable {α K : Type*} [Fintype α] [DecidableEq α] [CommRing K]

theorem ordered_diagonal_sum (k : ℕ) (d : α → K) :
    (∑ p : Fin k → α, ((Matrix.diagonal d).submatrix p p).det) =
      (k.factorial : K) * ∑ s ∈ (univ : Finset α).powersetCard k, ∏ i ∈ s, d i := by
  classical
  let good : Finset (Fin k → α) := univ.filter Function.Injective
  let sel (p : Fin k → α) : Finset α := univ.image p
  let sets := (univ : Finset α).powersetCard k
  have hsel (p) (hp : p ∈ good) : sel p ∈ sets := by
    have hi := (mem_filter.mp hp).2
    exact mem_powersetCard.mpr ⟨subset_univ _, by simp [sel, card_image_of_injective _ hi]⟩
  have hcard (s) (hs : s ∈ sets) : (good.filter (fun p => sel p = s)).card = k.factorial := by
    have hs' : s.card = k := (mem_powersetCard.mp hs).2
    let e₀ : Fin k ≃ s := Fintype.equivOfCardEq (by simpa using hs'.symm)
    let fiber := good.filter (fun p => sel p = s)
    let e (p : Fin k → α) (hp : p ∈ fiber) : Fin k ≃ s := by
      have ha := mem_filter.mp hp
      have hmem (i : Fin k) : p i ∈ s := by
        rw [← ha.2]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      refine Equiv.ofBijective (fun i => ⟨p i,hmem i⟩) ⟨?_,?_⟩
      · intro i j h
        exact (mem_filter.mp ha.1).2 (congrArg Subtype.val h)
      · intro i
        let x := i.val
        have hm : x ∈ sel p := ha.2.symm ▸ (show x ∈ s from i.property)
        obtain ⟨j,_,hj⟩ := mem_image.mp hm
        exact ⟨j,Subtype.ext hj⟩
    calc
      fiber.card = (univ : Finset (Fin k ≃ s)).card := by
        apply card_bij e (fun _ _ => mem_univ _)
        · intro p hp q hq h
          funext j
          exact congrArg (fun z : Fin k ≃ s => (z j).val) h
        · intro z _
          let p : Fin k → α := fun j => (z j).val
          have hp : Function.Injective p := fun _ _ h => z.injective (Subtype.ext h)
          have heq : sel p = s := by
            ext x
            constructor
            · rintro h
              obtain ⟨j,_,rfl⟩ := mem_image.mp h
              exact (z j).property
            · intro h
              obtain ⟨j,hj⟩ := z.surjective ⟨x,h⟩
              exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
          refine ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,heq⟩, ?_⟩
          ext j
          rfl
      _ = _ := by rw [card_univ, Fintype.card_equiv e₀, Fintype.card_fin]
  calc
    _ = ∑ p ∈ good, ((Matrix.diagonal d).submatrix p p).det := by
      symm
      apply sum_subset (filter_subset _ _)
      intro p _ hp
      have h : ¬ Function.Injective p := by simpa [good] using hp
      unfold Function.Injective at h
      push_neg at h
      obtain ⟨i,j,he,hne⟩ := h
      exact Matrix.det_zero_of_row_eq hne (by ext t; simp [he])
    _ = ∑ p ∈ good, ∏ i ∈ sel p, d i := by
      apply sum_congr rfl
      intro p hp
      have hi := (mem_filter.mp hp).2
      have he : (Matrix.diagonal d).submatrix p p = Matrix.diagonal (d ∘ p) := by
        ext i j
        simp [Matrix.diagonal_apply, hi.eq_iff]
      rw [he, Matrix.det_diagonal]
      dsimp [sel]
      rw [prod_image (fun i _ j _ h => hi h)]
    _ = ∑ s ∈ sets, ∑ _p ∈ good.filter (fun p => sel p = s), ∏ i ∈ s, d i := by
      symm
      exact sum_fiberwise_of_maps_to' hsel (fun s => ∏ i ∈ s, d i)
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl (fun s hs => by rw [sum_const, hcard s hs, nsmul_eq_mul])

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.ordered_diagonal_sum
