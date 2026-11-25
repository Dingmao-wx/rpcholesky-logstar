import LogarithmicRestartNormalized

/-! The logarithmic restart bound for the actual residual process. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

theorem spectral_listing_nonneg (f : ι → V)
    (h : (gram (𝕜 := 𝕜) f).IsHermitian)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = h.eigenvalues (e j)) :
    ∀ x∈xs, 0 ≤ x := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
  rw [he, ← spectral_row_norm_sq f h (e j)]
  positivity

theorem residual_tail_and_block (f : ι → V) (r : ℕ) (hr : 0 < r)
    (hdim : r < Fintype.card ι) (S : Finset ι) (hS : S.card = r)
    (hSbound : (∑ i ∈ univ \ S, (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues i) ≤ 1)
    (path : List ι) :
    let g := residual (𝕜 := 𝕜) f path
    (∃ D : Finset ι, D.card = r ∧
      (∑ i ∈ univ \ D, (gram_isHermitian (𝕜 := 𝕜) g).eigenvalues i) ≤ 1) ∧
    expectedTrace (𝕜 := 𝕜) g (r+r) ≤ blockMeanBound (trace g) := by
  let g := residual (𝕜 := 𝕜) f path
  let h := gram_isHermitian (𝕜 := 𝕜) f
  let hg := gram_isHermitian (𝕜 := 𝕜) g
  obtain ⟨xs,e,he,horder⟩ := sorted_eigenvalue_listing _ hg
  have hx := spectral_listing_nonneg g hg xs e he
  have hlen : r < xs.length := by
    have hc := Fintype.card_congr e
    simpa only [Fintype.card_fin, ← hc] using hdim
  obtain ⟨D,t,hD,ht,hin,hout,hEq⟩ := ordered_tail_certificate g r hg xs e he hx horder hlen
  have hcard : S.card ≤ D.card := by rw [hD,hS]
  have hDtail : (∑ i ∈ univ \ D, hg.eigenvalues i) ≤ 1 :=
    (contraction_spectral_tail_le f (projector (𝕜 := 𝕜) f path)
      (projector_contracts f path) h hg S D hcard ht hin hout).trans hSbound
  refine ⟨⟨D,hD,hDtail⟩,?_⟩
  let a := xs.take r
  let b := xs.drop r
  have hab : a++b = xs := List.take_append_drop r xs
  have hA : a.length = r := by
    simp [a, List.length_take, min_eq_left hlen.le]
  have hpa : ∀ x ∈ a, 0 ≤ x := fun x hxmem => hx x (List.mem_of_mem_take hxmem)
  have hpb : ∀ x ∈ b, 0 ≤ x := fun x hxmem => hx x (List.mem_of_mem_drop hxmem)
  have hB : b.sum ≤ 1 := hEq ▸ hDtail
  have hfull : xs.sum = trace g := by
    rw [trace_eq_spectral_sum g hg, ← e.sum_comp, ← List.sum_ofFn]
    simp only [← he, List.ofFn_get]
  have hhead : a.sum ≤ trace g := by
    rw [← hfull, ← hab, List.sum_append]
    exact le_add_of_nonneg_right (List.sum_nonneg hpb)
  have split_block (ys : List ℝ) (hys : ys = a++b) (es : Fin ys.length ≃ ι)
      (hes : ∀ j, ys.get j = hg.eigenvalues (es j)) (hos : Antitone ys.get) :
      expectedTrace (𝕜 := 𝕜) g (r+r) ≤ blockMeanBound a.sum := by
    subst ys
    exact ordered_spectral_history_block g r hr a b hA hpa hpb hB hg es hes hos
  exact (split_block xs hab.symm e he horder).trans
    (blockMeanBound_mono (List.sum_nonneg hpa) hhead)

/-- For unit spectral tail, the original coordinate pivot law attains relative
error after one initial block, the inverse-exponential-tower blocks, and the
final cooling steps. -/
theorem original_rpcholesky_relative_unit_tail (f : ι → V) (r : ℕ) (hr : 0 < r)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j))
    (horder : Antitone xs.get) (hunit : (xs.drop r).sum = 1)
    {ε : ℝ} (hε : 0 < ε) (n s : ℕ) (hn : (r:ℝ) ≤ expTower n)
    (hs : 48*(r:ℝ)/ε ≤ (s:ℝ)) :
    expectedTrace (𝕜 := 𝕜) f (2*r*(1+n)+s) ≤ 1+ε := by
  let h := gram_isHermitian (𝕜 := 𝕜) f
  have hx := spectral_listing_nonneg f h xs e he
  have hlen : r < xs.length := by
    by_contra! hlong
    rw [List.drop_eq_nil_of_le hlong, List.sum_nil] at hunit
    exact zero_ne_one hunit
  have hdim : r < Fintype.card ι := by
    have hc := Fintype.card_congr e
    simpa only [Fintype.card_fin, ← hc] using hlen
  obtain ⟨S,t,hS,ht,hin,hout,hEq⟩ := ordered_tail_certificate f r h xs e he hx horder hlen
  have htBound : (∑ i ∈ univ \ S, h.eigenvalues i) ≤ 1 := (hEq.trans hunit).le
  have hseed : expectedTrace (𝕜 := 𝕜) f (2*r) ≤ 2*(r:ℝ) := by
    let a := xs.take r
    let b := xs.drop r
    have hab : a++b = xs := List.take_append_drop r xs
    have split_seed (ys : List ℝ) (hys : ys = a++b) (es : Fin ys.length ≃ ι)
        (hes : ∀ j, ys.get j = h.eigenvalues (es j)) (hos : Antitone ys.get) :
        expectedTrace (𝕜 := 𝕜) f (r+r) ≤ 2*(r:ℝ) := by
      subst ys
      exact ordered_spectral_seed f r hr a b
        (by simp [a, List.length_take, min_eq_left hlen.le])
        (fun x hxmem => hx x (List.mem_of_mem_take hxmem))
        (fun x hxmem => hx x (List.mem_of_mem_drop hxmem))
        hunit h es hes hos
    simpa only [two_mul] using split_seed xs hab.symm e he horder
  have hmono := actual_expected_trace_antitone (𝕜 := 𝕜) f
  apply relative_after_tower_blocks hr hε _ (expectedTrace_nonneg f) hmono _ hseed _ n s hn hs
  · intro k
    rw [two_mul]
    exact expectedTrace_block_rec f k (r+r) fun p =>
      (residual_tail_and_block f r hr hdim S hS htBound (List.ofFn p)).2
  · intro k hk
    exact mean_drift_of_spectral_tails f r hr k
      (fun p => (residual_tail_and_block f r hr hdim S hS htBound (List.ofFn p)).1)
      (hk.trans_le (hmono (Nat.le_succ k)))

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.original_rpcholesky_relative_unit_tail