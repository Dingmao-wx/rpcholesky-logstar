import PivotSpectralMonotone
import LogarithmicRestartProcess

/-! A sorted eigenvalue listing supplies the spectral envelope for the
logarithmic block on the actual coordinate histories. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

theorem ordered_tail_certificate (f : ι → V) (k : ℕ)
    (hG : (gram (𝕜 := 𝕜) f).IsHermitian)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = hG.eigenvalues (e j))
    (hx : ∀ x∈xs, 0 ≤ x) (hsort : Antitone xs.get)
    (hk : k < xs.length) :
    ∃ (S : Finset ι) (t : ℝ), S.card = k ∧ 0 ≤ t ∧
      (∀ i∈S, t ≤ hG.eigenvalues i) ∧ (∀ i∉S, hG.eigenvalues i ≤ t) ∧
      (∑ i ∈ univ \ S, hG.eigenvalues i) = (xs.drop k).sum := by
  classical
  let top : Fin k ↪ ι := (⟨Fin.castLE hk.le, Fin.castLE_injective hk.le⟩ : Fin k ↪ Fin xs.length).trans e.toEmbedding
  let S := (univ : Finset (Fin k)).map top
  let low : Fin (xs.length-k) ↪ Fin xs.length :=
    ⟨fun i => ⟨k+i.val, by have hh := i.isLt; omega⟩, by
      intro i j h; apply Fin.ext; have h' := congrArg Fin.val h; dsimp at h'; omega⟩
  let t := xs.get ⟨k,hk⟩
  have htest (j : Fin xs.length) : e j ∈ S ↔ j.val < k := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := mem_map.mp h
      have heq : Fin.castLE hk.le i = j := e.injective hi
      have hv := congrArg Fin.val heq
      exact hv ▸ i.isLt
    · intro h
      exact mem_map.mpr ⟨⟨j.val,h⟩,mem_univ _,congrArg e (Fin.ext rfl)⟩
  have hc : S.card = k := by simp [S]
  have hin (j : ι) (hj : j∈S) : t ≤ hG.eigenvalues j := by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← he]
    exact hsort ((htest i).mp hj).le
  have hout (j : ι) (hj : j∉S) : hG.eigenvalues j ≤ t := by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← he]
    exact hsort (Nat.le_of_not_lt (fun h => hj ((htest i).mpr h)))
  have hset : univ \ S =
      (univ : Finset (Fin (xs.length-k))).map (low.trans e.toEmbedding) := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [mem_sdiff, mem_univ, true_and, htest]
    constructor
    · intro hi
      have hik : k ≤ i.val := Nat.le_of_not_lt hi
      refine mem_map.mpr ⟨⟨i.val-k, by have := i.isLt; omega⟩,mem_univ _,?_⟩
      change e (low _) = e i
      exact congrArg (fun j : Fin xs.length => e j) (Fin.ext (Nat.add_sub_of_le hik))
    · intro hi
      obtain ⟨j,_,hj⟩ := mem_map.mp hi
      change e (low j) = e i at hj
      have hv : k+j.val = i.val := congrArg Fin.val (e.injective hj)
      omega
  have hlist : (List.ofFn fun j : Fin (xs.length-k) => xs.get (low j)) = xs.drop k := by
    let z := xs.drop k
    have hz : z.length = xs.length-k := List.length_drop
    change _ = z
    rw [← List.ofFn_get z, List.ofFn_congr hz]
    congr 1
    funext j
    simp [z, List.get_eq_getElem, List.getElem_drop, low]
  have hsum : (∑ j ∈ univ \ S, hG.eigenvalues j) = (xs.drop k).sum := by
    rw [hset, sum_map]
    change (∑ j : Fin (xs.length-k), hG.eigenvalues (e (low j))) = _
    simp only [← he]
    rw [← List.sum_ofFn, hlist]
  exact ⟨S,t,hc,hx _ (List.get_mem _ _),hin,hout,hsum⟩

theorem ordered_tail_lower_on_path (f : ι → V) (path : List ι)
    (hG : (gram (𝕜 := 𝕜) f).IsHermitian)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = hG.eigenvalues (e j))
    (hx : ∀ x∈xs, 0 ≤ x) (hsort : Antitone xs.get)
    (hk : path.length < xs.length) :
    (xs.drop path.length).sum ≤ trace (residual (𝕜 := 𝕜) f path) := by
  obtain ⟨S,t,hc,ht,hin,hout,heq⟩ := ordered_tail_certificate f path.length hG xs e he hx hsort hk
  rw [← heq]
  exact trace_residual_ge_spectral_complement f path hG S hc.ge ht hin hout

theorem ordered_spectral_history_block (f : ι → V) (r : ℕ) (hr : 0 < r)
    (a b : List ℝ) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hB : b.sum ≤ 1)
    (hG : (gram (𝕜 := 𝕜) f).IsHermitian)
    (e : Fin (a++b).length ≃ ι) (he : ∀ j, (a++b).get j = hG.eigenvalues (e j))
    (hsort : Antitone (a++b).get) :
    expectedTrace (𝕜 := 𝕜) f (r+r) ≤ blockMeanBound a.sum := by
  refine spectral_history_block f r hr a b hlen ha hb hB hG e he ?_
  intro p i
  let path := (List.ofFn p).take i.val
  have hi : i.val < r := i.isLt
  have hpath : path.length = i.val := by simp [path, List.length_take, min_eq_left (by omega : i.val≤r+r)]
  have h := ordered_tail_lower_on_path f path hG (a++b) e he
    (fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)) hsort
    (by rw [hpath, List.length_append, hlen]; omega)
  rw [hpath, List.drop_append_of_le_length (by omega), List.sum_append] at h
  exact (le_add_of_nonneg_right (List.sum_nonneg hb)).trans h

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.ordered_tail_lower_on_path
#print axioms RPCholesky.LogarithmicRestart.ordered_spectral_history_block

