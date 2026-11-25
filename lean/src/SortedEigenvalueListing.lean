import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Data.List.Nodup

/-! Sorting the eigenvalues retains their coordinate labels and multiplicities. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

theorem sorted_eigenvalue_listing (M : Matrix ι ι 𝕜) (h : M.IsHermitian) :
    ∃ xs : List ℝ, ∃ e : Fin xs.length ≃ ι,
      (∀ j, xs.get j = h.eigenvalues (e j)) ∧ Antitone xs.get := by
  classical
  let cmp (a b : ι) : Bool := decide (h.eigenvalues b ≤ h.eigenvalues a)
  let order := (univ : Finset ι).toList.mergeSort cmp
  have hperm : order.Perm (univ : Finset ι).toList := List.mergeSort_perm _ _
  have hn : order.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsurj : Function.Surjective order.get := by
    intro i
    have hm : i∈order := hperm.mem_iff.mpr (by simp)
    rcases List.mem_iff_get.mp hm with ⟨j,hj⟩
    exact ⟨j,hj⟩
  let e₀ := Equiv.ofBijective order.get ⟨List.nodup_iff_injective_get.mp hn,hsurj⟩
  let xs := order.map h.eigenvalues
  let e : Fin xs.length ≃ ι := (finCongr (List.length_map h.eigenvalues)).trans e₀
  have hget (j : Fin xs.length) : xs.get j = h.eigenvalues (e j) := by
    simp [xs,e,e₀,List.get_eq_getElem]
  refine ⟨xs,e,hget,?_⟩
  have hpair : order.Pairwise (fun i j => h.eigenvalues j ≤ h.eigenvalues i) := by
    have ht : ∀ a b c, cmp a b → cmp b c → cmp a c := by
      intro a b c ha hb
      simp [cmp] at ha hb ⊢
      exact hb.trans ha
    have htot : ∀ a b, cmp a b || cmp b a := by
      intro a b
      simp [cmp, le_total]
    simpa [cmp] using List.sorted_mergeSort ht htot ((univ : Finset ι).toList)
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · rw [hget i, hget j]
    exact (List.pairwise_iff_getElem.mp hpair) i.val j.val ((finCongr (List.length_map h.eigenvalues) i).isLt)
      ((finCongr (List.length_map h.eigenvalues) j).isLt) hij
  · exact le_rfl

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.sorted_eigenvalue_listing
