import LogarithmicRestartRelative

/-! If the benchmark tail vanishes, exact termination follows from the
vanishing of all ordered minors of size one more than the target rank. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem expectedTrace_eq_zero_of_minors (f : ι → V) (r : ℕ)
    (hm : ∀ p : Fin (r+1) → ι, (orderedGram (𝕜 := 𝕜) f p).det = 0) :
    expectedTrace (𝕜 := 𝕜) f r = 0 := by
  induction r generalizing f with
  | zero =>
    rw [expectedTrace, trace]
    apply sum_eq_zero
    intro j _
    have h := hm (Fin.cons j (fun i : Fin 0 => i.elim0))
    rw [orderedGram_cons_det] at h
    simpa [orderedGram] using h
  | succ r ih =>
    rw [expectedTrace]
    apply sum_eq_zero
    intro j _
    by_cases hj : ‖f j‖^2 = 0
    · simp [hj]
    · have hd : ((‖f j‖^2 : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hj
      rw [ih (advance (𝕜 := 𝕜) f j) (fun p => by
        have h := hm (Fin.cons j p)
        rw [orderedGram_cons_det] at h
        exact (mul_eq_zero.mp h).resolve_left hd), mul_zero]

theorem exact_if_spectral_tail_zero (f : ι → V) (r : ℕ)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j))
    (htail : (xs.drop r).sum = 0) :
    expectedTrace (𝕜 := 𝕜) f r = 0 := by
  let h := gram_isHermitian (𝕜 := 𝕜) f
  have hx := spectral_listing_nonneg f h xs e he
  let a := xs.take r
  let b := xs.drop r
  have hab : a++b = xs := List.take_append_drop r xs
  have ha : a.length ≤ r := by simp [a, List.length_take]
  have he0 : elementary xs (r+1) ≤ 0 := by
    have h := elementary_append_le a b
      (fun x hxmem => hx x (List.mem_of_mem_take hxmem))
      (fun x hxmem => hx x (List.mem_of_mem_drop hxmem))
      (B := 0) le_rfl htail.le (r+1-a.length)
    have hpos : r+1-a.length ≠ 0 := by omega
    rw [hab, show a.length+(r+1-a.length) = r+1 by omega, zero_pow hpos,
      zero_div, zero_mul] at h
    exact h
  apply expectedTrace_eq_zero_of_minors
  intro p
  have hd (q : Fin (r+1) → ι) : 0 ≤ RCLike.re (orderedGram (𝕜 := 𝕜) f q).det := by
    rw [orderedGram_det_eq_weighted_product, RCLike.ofReal_re, stateTraceProduct_eq_prefix]
    exact mul_nonneg (pathProbability_nonneg (𝕜 := 𝕜) f _)
      (prod_nonneg fun j _ => trace_nonneg _)
  have hsum := ordered_principal_sum_eigenvalues _ h xs e he (r+1)
  change (∑ q : Fin (r+1) → ι, RCLike.re (orderedGram (𝕜 := 𝕜) f q).det) = _ at hsum
  have hs := (single_le_sum (fun q _ => hd q) (mem_univ p)).trans_eq hsum
  have hp := le_antisymm (hs.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) he0)) (hd p)
  rw [orderedGram_det_eq_weighted_product, RCLike.ofReal_re] at hp
  rw [orderedGram_det_eq_weighted_product, hp, RCLike.ofReal_zero]

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.exact_if_spectral_tail_zero