import ScalarCompletion

/-! The scalar stage for an arbitrary constant-factor starting estimate. -/

namespace RPCholesky

theorem relative_trace_after_warm_start {p B L ε : ℝ}
    (hp : 0 < p) (hB : 0 ≤ B) (hL : 0 < L) (he : 0 < ε)
    (f : ℕ → ℝ) (hmono : Antitone f) (hstart : f 0 ≤ L * B)
    (hstep : ∀ t : ℕ, B < f (t + 1) →
      f (t + 1) ≤ f t - (f t - B)^2 / (p * f t))
    (s : ℕ) (hbudget : L * p / ε ≤ (s : ℝ)) : f s ≤ (1 + ε) * B := by
  rcases hB.eq_or_lt with hzero | hpositive
  · have h := (hmono (Nat.zero_le s)).trans hstart
    simpa [← hzero] using h
  let u (t : ℕ) : ℝ := f t / B - 1
  have hpos (t : ℕ) (ht : 0 < u t) : B < f t := by
    have hratio : 1 < f t / B := by dsimp [u] at ht; linarith
    simpa using (lt_div_iff₀ hpositive).mp hratio
  have hanti : Antitone u := fun a b hab =>
    sub_le_sub_right (div_le_div_of_nonneg_right (hmono hab) hpositive.le) 1
  have hC : 0 < L * p := mul_pos hL hp
  have hrec (t : ℕ) : 0 < u t → (t : ℝ) / (L * p) ≤ 1 / u t := by
    induction t with
    | zero => intro ht; simp [ht.le]
    | succ t ih =>
      intro hnext
      have hcur := hnext.trans_le (hanti (Nat.le_succ t))
      have hfpos := hpositive.trans (hpos t hcur)
      have hlimit : f t / B ≤ L :=
        (div_le_iff₀ hpositive).mpr ((hmono (Nat.zero_le t)).trans hstart)
      have hden : 0 < p * (f t / B) := by positivity
      have hcompare : p * (f t / B) ≤ L * p := by
        rw [mul_comm L p]
        exact mul_le_mul_of_nonneg_left hlimit hp.le
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg (u t)) hden hcompare
      have heq : u t ^ 2 / (p * (f t / B)) = ((f t - B)^2 / (p * f t)) / B := by
        dsimp [u]
        field_simp [hpositive.ne', hp.ne', hfpos.ne']
        ring
      rw [heq] at hdiv
      have hraw := div_le_div_of_nonneg_right (hstep t (hpos (t + 1) hnext)) hpositive.le
      rw [sub_div] at hraw
      have hslow : u (t + 1) ≤ u t - (u t)^2 / (L * p) := by
        dsimp [u]
        dsimp [u] at hdiv
        linarith only [hraw, hdiv]
      have hgain := reciprocal_gain hcur hnext hC hslow
      rw [Nat.cast_succ, add_div]
      linarith only [ih hcur, hgain]
  have htarget : u s ≤ ε := by
    by_cases hs : 0 < u s
    · have hneed : 1 / ε ≤ (s : ℝ) / (L * p) := by
        apply (le_div_iff₀ hC).mpr
        rw [div_mul_eq_mul_div, one_mul]
        exact hbudget
      simpa only [one_mul] using (div_le_div_iff₀ he hs).mp (hneed.trans (hrec s hs))
    · exact (le_of_not_gt hs).trans he.le
  apply (div_le_iff₀ hpositive).mp
  dsimp [u] at htarget
  linarith only [htarget]

#print axioms RPCholesky.relative_trace_after_warm_start

end RPCholesky
