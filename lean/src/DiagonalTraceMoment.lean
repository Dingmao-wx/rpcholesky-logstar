import LogarithmicRestartMatrix

/-! Moment bounds for diagonal inputs under the original pivot probabilities. -/
namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def diagonalTrace (d : ι → ℝ) : ℝ := ∑ i, d i

def deleteDiagonal (d : ι → ℝ) (j : ι) : ι → ℝ :=
  fun i => if i = j then 0 else d i

noncomputable def diagonalMoment (d : ι → ℝ) (q : ℕ) : ℕ → ℝ
  | 0 => diagonalTrace d ^ q
  | k+1 => ∑ j, (d j / diagonalTrace d) * diagonalMoment (deleteDiagonal d j) q k

omit [Fintype ι] in
private theorem delete_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (j : ι) :
    ∀ i, 0 ≤ deleteDiagonal d j i := by
  intro i
  by_cases h : i = j <;> simp [deleteDiagonal, h, hd]

omit [DecidableEq ι] in
private theorem trace_nonneg_of_diag {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ diagonalTrace d := sum_nonneg (fun i _ => hd i)

private theorem delete_trace_le {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (j : ι) :
    diagonalTrace (deleteDiagonal d j) ≤ diagonalTrace d := by
  apply sum_le_sum
  intro i _
  by_cases h : i = j <;> simp [deleteDiagonal, h, hd]

private theorem tail_delete_le {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (s : Finset ι) (j : ι) :
    ∑ i ∈ (s.erase j)ᶜ, deleteDiagonal d j i ≤ ∑ i ∈ sᶜ, d i := by
  have hcompl (t : Finset ι) : univ.filter (fun i => i ∉ t) = tᶜ := by ext; simp
  rw [← hcompl, ← hcompl, sum_filter, sum_filter]
  apply sum_le_sum
  intro i _
  by_cases h : i = j
  · subst i
    by_cases hs : j ∈ s <;> simp [deleteDiagonal, hs, hd]
  · simp [deleteDiagonal, h, mem_erase]

theorem diagonalMoment_nonneg (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (q k : ℕ) :
    0 ≤ diagonalMoment d q k := by
  induction k generalizing d with
  | zero => exact pow_nonneg (trace_nonneg_of_diag hd) _
  | succ k ih =>
    exact sum_nonneg (fun j _ => mul_nonneg (div_nonneg (hd j) (trace_nonneg_of_diag hd))
      (ih _ (delete_nonneg hd j)))

theorem diagonalMoment_succ_le (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (q k : ℕ) :
    diagonalMoment d (q+1) k ≤ diagonalTrace d * diagonalMoment d q k := by
  induction k generalizing d with
  | zero => simp [diagonalMoment, pow_succ, mul_comm]
  | succ k ih =>
    simp only [diagonalMoment, mul_sum]
    apply sum_le_sum
    intro j _
    have hp := div_nonneg (hd j) (trace_nonneg_of_diag hd)
    calc
      _ ≤ (d j / diagonalTrace d) *
          (diagonalTrace (deleteDiagonal d j) * diagonalMoment (deleteDiagonal d j) q k) :=
        mul_le_mul_of_nonneg_left (ih _ (delete_nonneg hd j)) hp
      _ ≤ (d j / diagonalTrace d) *
          (diagonalTrace d * diagonalMoment (deleteDiagonal d j) q k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (delete_trace_le hd j)
            (diagonalMoment_nonneg _ (delete_nonneg hd j) _ _)) hp
      _ = _ := by ring

omit [DecidableEq ι] in
private theorem sum_prob_le_one (d : ι → ℝ) (s : Finset ι) (hd : ∀ i, 0 ≤ d i) :
    ∑ j ∈ s, d j / diagonalTrace d ≤ 1 := by
  rcases (trace_nonneg_of_diag hd).eq_or_lt with h | h
  · simp [← h]
  · rw [← sum_div, div_le_iff₀ h, one_mul]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hd i)

private theorem moment_zero_le_one (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (k : ℕ) :
    diagonalMoment d 0 k ≤ 1 := by
  induction k generalizing d with
  | zero => simp [diagonalMoment]
  | succ k ih =>
    simp only [diagonalMoment]
    calc
      _ ≤ ∑ j, d j / diagonalTrace d := by
        apply sum_le_sum
        intro j _
        simpa using mul_le_mul_of_nonneg_left (ih _ (delete_nonneg hd j))
          (div_nonneg (hd j) (trace_nonneg_of_diag hd))
      _ ≤ 1 := sum_prob_le_one d univ hd

/-- A group of head coordinates can be chosen at most once per coordinate.
If the remaining tail has mass at most one, the q-th trace moment after
k pivots is bounded by k choose q when k is at least the head size plus q. -/
theorem diagonalMoment_le_choose (d : ι → ℝ) (s : Finset ι)
    (hd : ∀ i, 0 ≤ d i) (htail : ∑ i ∈ sᶜ, d i ≤ 1) (k q : ℕ)
    (hk : s.card + q ≤ k) : diagonalMoment d q k ≤ (k.choose q : ℝ) := by
  induction k generalizing d s q with
  | zero =>
    have hq : q = 0 := by omega
    simp [hq, diagonalMoment]
  | succ k ih =>
    have htail' (j : ι) : ∑ i ∈ (s.erase j)ᶜ, deleteDiagonal d j i ≤ 1 :=
      (tail_delete_le hd s j).trans htail
    cases q with
    | zero => simpa using moment_zero_le_one d hd (k+1)
    | succ q =>
      rcases (trace_nonneg_of_diag hd).eq_or_lt with h | h
      · simp [diagonalMoment, ← h]
      rw [diagonalMoment, ← sum_add_sum_compl s, Nat.choose_succ_succ, Nat.cast_add]
      rw [add_comm (↑(k.choose q) : ℝ)]
      apply add_le_add
      · calc
          _ ≤ ∑ j ∈ s, (d j / diagonalTrace d) * (k.choose (q+1) : ℝ) := by
            apply sum_le_sum
            intro j hj
            apply mul_le_mul_of_nonneg_left _ (div_nonneg (hd j) h.le)
            apply ih _ _ (delete_nonneg hd j) (htail' j)
            have hp := card_erase_add_one hj
            omega
          _ ≤ _ := by
            rw [← sum_mul]
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (sum_prob_le_one d s hd) (Nat.cast_nonneg (α := ℝ) (k.choose (q+1)))
      · calc
          _ ≤ ∑ j ∈ sᶜ, d j * (k.choose q : ℝ) := by
            apply sum_le_sum
            intro j _
            have hq := ih (deleteDiagonal d j) (s.erase j) (delete_nonneg hd j) (htail' j) q
              (by have hc : (s.erase j).card ≤ s.card := card_erase_le; omega)
            have hp := div_nonneg (hd j) h.le
            calc
              _ ≤ (d j / diagonalTrace d) *
                  (diagonalTrace (deleteDiagonal d j) * diagonalMoment (deleteDiagonal d j) q k) :=
                mul_le_mul_of_nonneg_left (diagonalMoment_succ_le _ (delete_nonneg hd j) _ _) hp
              _ ≤ (d j / diagonalTrace d) * (diagonalTrace d * (k.choose q : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (delete_trace_le hd j) hq
                    (diagonalMoment_nonneg _ (delete_nonneg hd j) _ _) h.le) hp
              _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ h.ne']
          _ ≤ _ := by
            rw [← sum_mul]
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg (α := ℝ) (k.choose q))

omit [Fintype ι] in
private theorem schurPivot_diagonal (d : ι → ℝ) (j : ι) :
    schurPivot (Matrix.diagonal d) j = Matrix.diagonal (deleteDiagonal d j) := by
  ext i k
  by_cases hik : i = k
  · subst k
    by_cases hij : i = j
    · subst i
      by_cases h : d j = 0
      · simp [schurPivot, deleteDiagonal, h]
      · simp [schurPivot, deleteDiagonal, mul_div_cancel_right₀ _ h]
    · simp [schurPivot, deleteDiagonal, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij), hij]
  · by_cases hij : i = j
    · subst i
      simp [schurPivot, Matrix.diagonal_apply_ne _ hik]
    · simp [schurPivot, Matrix.diagonal_apply_ne _ hik, Matrix.diagonal_apply_ne _ hij]

/-- The trace moment, computed with the same Schur updates as the main theorem.
For positive orders the absorbing zero state contributes zero. Order zero
counts the total mass of histories with all requested pivots positive. -/
noncomputable def matrixTraceMoment (q : ℕ) (A : Matrix ι ι ℝ) : ℕ → ℝ
  | 0 => A.trace ^ q
  | k+1 => ∑ j, (A j j / A.trace) * matrixTraceMoment q (schurPivot A j) k

theorem matrixTraceMoment_one (A : Matrix ι ι ℝ) (k : ℕ) :
    matrixTraceMoment 1 A k = matrixExpectedTrace A k := by
  induction k generalizing A with
  | zero => simp [matrixTraceMoment, matrixExpectedTrace]
  | succ k ih => simp [matrixTraceMoment, matrixExpectedTrace, ih]

theorem matrixTraceMoment_diagonal (d : ι → ℝ) (q k : ℕ) :
    matrixTraceMoment q (Matrix.diagonal d) k = diagonalMoment d q k := by
  induction k generalizing d with
  | zero => simp [matrixTraceMoment, diagonalMoment, diagonalTrace, Matrix.trace]
  | succ k ih =>
    simp [matrixTraceMoment, diagonalMoment, diagonalTrace, Matrix.trace, schurPivot_diagonal, ih]

theorem matrixTraceMoment_diagonal_le_choose (d : ι → ℝ) (s : Finset ι)
    (hd : ∀ i, 0 ≤ d i) (htail : ∑ i ∈ sᶜ, d i ≤ 1) (k q : ℕ)
    (hk : s.card + q ≤ k) :
    matrixTraceMoment q (Matrix.diagonal d) k ≤ (k.choose q : ℝ) :=
  (matrixTraceMoment_diagonal d q k).trans_le (diagonalMoment_le_choose d s hd htail k q hk)

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.matrixTraceMoment_diagonal_le_choose
#print axioms RPCholesky.LogarithmicRestart.matrixTraceMoment_one
