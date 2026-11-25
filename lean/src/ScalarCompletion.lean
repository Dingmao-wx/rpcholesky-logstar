import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The real scalar estimates used to turn the local spectral-tail estimate
into the 6r/ε pivot count. Spectral inputs and stochastic drift are explicit
hypotheses of these theorems. -/

namespace RPCholesky

theorem coupled_warm_start_constant {r τ f : ℝ} (hr : 2 ≤ r)
    (htail : 3 * r ^ 2 - 2 * r ≤ τ)
    (hlocal : r * f ≤ (2 * r - 1) * (6 * r ^ 2)) :
    f ≤ (9 / 2 : ℝ) * τ := by
  have hrpos : 0 < r := by linarith
  have hd : 0 ≤ r ^ 2 * (r - 2) := mul_nonneg (sq_nonneg r) (by linarith)
  have hlower : (2 * r - 1) * (6 * r ^ 2) ≤ r * ((9 / 2 : ℝ) * (3 * r ^ 2 - 2 * r)) := by
    nlinarith only [hd]
  exact (mul_le_mul_left hrpos).mp (calc
    r * f ≤ (2 * r - 1) * (6 * r ^ 2) := hlocal
    _ ≤ r * ((9 / 2 : ℝ) * (3 * r ^ 2 - 2 * r)) := hlower
    _ ≤ r * ((9 / 2 : ℝ) * τ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by norm_num)) hrpos.le)

theorem reciprocal_gain {x y C : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hC : 0 < C)
    (hstep : y ≤ x - x ^ 2 / C) :
    1 / x + 1 / C ≤ 1 / y := by
  have hdrop : x ^ 2 ≤ (x - y) * C := by
    apply (div_le_iff₀ hC).mp
    linarith only [hstep]
  have hyx : y ≤ x := hstep.trans (sub_le_self _ (by positivity))
  have hxy : x * y ≤ x ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hyx hx.le
  have hratio : 1 / C ≤ (x - y) / (x * y) := by
    apply (div_le_div_iff₀ hC (mul_pos hx hy)).mpr
    simpa only [one_mul] using hxy.trans hdrop
  calc
    1 / x + 1 / C ≤ 1 / x + (x - y) / (x * y) := add_le_add_left hratio _
    _ = 1 / y := by field_simp [hx.ne', hy.ne']

theorem reciprocal_cooling_bound {r : ℝ} (hr : 0 < r)
    (u : ℕ → ℝ) (hmono : Antitone u) (hstart : u 0 ≤ 7 / 2)
    (hdrift : ∀ t : ℕ, 0 < u (t + 1) →
      u (t + 1) ≤ u t - (u t) ^ 2 / (r * (1 + u t))) :
    ∀ s : ℕ, 0 < u s → (2 / 7 : ℝ) + (s : ℝ) / ((9 / 2 : ℝ) * r) ≤ 1 / u s := by
  let C : ℝ := (9 / 2 : ℝ) * r
  have hC : 0 < C := by dsimp [C]; positivity
  change ∀ s : ℕ, 0 < u s → (2 / 7 : ℝ) + (s : ℝ) / C ≤ 1 / u s
  intro s
  induction s with
  | zero =>
    intro hp
    simp only [Nat.cast_zero, zero_div, add_zero]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) hp).mpr
    linarith only [hstart]
  | succ s ih =>
    intro hnext
    have hcurrent : 0 < u s := hnext.trans_le (hmono (Nat.le_succ s))
    have hbase : u s ≤ 7 / 2 := (hmono (Nat.zero_le s)).trans hstart
    have hden : 0 < r * (1 + u s) := by positivity
    have hcompare : r * (1 + u s) ≤ C := by
      dsimp [C]
      calc
        r * (1 + u s) ≤ r * (9 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith only [hbase]) hr.le
        _ = (9 / 2 : ℝ) * r := mul_comm _ _
    have hdiv : (u s) ^ 2 / C ≤ (u s) ^ 2 / (r * (1 + u s)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden hcompare
    have hslow : u (s + 1) ≤ u s - (u s) ^ 2 / C :=
      (hdrift s hnext).trans (sub_le_sub_left hdiv _)
    have hgain := reciprocal_gain hcurrent hnext hC hslow
    have hprev := ih hcurrent
    rw [Nat.cast_succ, add_div]
    linarith only [hprev, hgain]

theorem six_r_budget {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hεone : ε ≤ 1)
    (u : ℕ → ℝ) (hmono : Antitone u) (hstart : u 0 ≤ 7 / 2)
    (hdrift : ∀ t : ℕ, 0 < u (t + 1) →
      u (t + 1) ≤ u t - (u t) ^ 2 / (r * (1 + u t)))
    (s : ℕ) (hsteps : 6 * r / ε ≤ 2 * r + (s : ℝ)) :
    u s ≤ ε := by
  by_cases hs : 0 < u s
  · have hC : (0 : ℝ) < (9 / 2 : ℝ) * r := by positivity
    have heasy : r ≤ r / ε := by
      apply (le_div_iff₀ hε).mpr
      simpa using mul_le_mul_of_nonneg_left hεone hr.le
    have hdiv : 6 * r / ε = 6 * (r / ε) := by ring
    have hslack : (9 / 2 : ℝ) * r * (1 / ε - 2 / 7) =
        (9 / 2 : ℝ) * (r / ε) - (9 / 7 : ℝ) * r := by ring
    have hneed : 1 / ε - 2 / 7 ≤ (s : ℝ) / ((9 / 2 : ℝ) * r) := by
      apply (le_div_iff₀ hC).mpr
      rw [mul_comm, hslack]
      rw [hdiv] at hsteps
      linarith only [hsteps, heasy, hr]
    have hrec := reciprocal_cooling_bound hr u hmono hstart hdrift s hs
    have hright : 1 / ε ≤ 1 / u s := by linarith only [hneed, hrec]
    simpa only [one_mul] using (div_le_div_iff₀ hε hs).mp hright
  · exact (le_of_not_gt hs).trans hε.le

/-- The last stage of the covariance theorem. f 0 is the mean trace after
the initial 2r pivots. hlocal and htail are the exact numerical
conclusions of the local spectral-tail estimate and the spectral comparison. -/
theorem relative_trace_of_local_bound_and_drift {r τ ε : ℝ}
    (hr : 2 ≤ r) (hτ : 0 < τ) (hε : 0 < ε) (hεone : ε ≤ 1)
    (f : ℕ → ℝ) (hmono : Antitone f)
    (htail : 3 * r ^ 2 - 2 * r ≤ τ)
    (hlocal : r * f 0 ≤ (2 * r - 1) * (6 * r ^ 2))
    (hdrift : ∀ t : ℕ, τ < f (t + 1) →
      f (t + 1) ≤ f t - (f t - τ) ^ 2 / (r * f t))
    (s : ℕ) (hsteps : 6 * r / ε ≤ 2 * r + (s : ℝ)) :
    f s ≤ (1 + ε) * τ := by
  let u : ℕ → ℝ := fun t => f t / τ - 1
  have hrpos : 0 < r := by linarith
  have hu : Antitone u := by
    intro v w h
    exact sub_le_sub_right (div_le_div_of_nonneg_right (hmono h) hτ.le) 1
  have hstart : u 0 ≤ 7 / 2 := by
    have hf : f 0 / τ ≤ 9 / 2 :=
      (div_le_iff₀ hτ).mpr (coupled_warm_start_constant hr htail hlocal)
    dsimp [u]
    linarith only [hf]
  have hstep (t : ℕ) (hpos : 0 < u (t + 1)) :
      u (t + 1) ≤ u t - (u t) ^ 2 / (r * (1 + u t)) := by
    have hnext : τ < f (t + 1) := by
      have hh : 1 < f (t + 1) / τ := by
        dsimp [u] at hpos
        linarith only [hpos]
      simpa only [one_mul] using (lt_div_iff₀ hτ).mp hh
    have hfpos : 0 < f t := hτ.trans (hnext.trans_le (hmono (Nat.le_succ t)))
    have heq : u t ^ 2 / (r * (1 + u t)) = ((f t - τ) ^ 2 / (r * f t)) / τ := by
      dsimp [u]
      rw [show 1 + (f t / τ - 1) = f t / τ by ring]
      field_simp [hτ.ne', hrpos.ne', hfpos.ne']
      ring
    rw [heq]
    have hh := div_le_div_of_nonneg_right (hdrift t hnext) hτ.le
    rw [sub_div] at hh
    dsimp [u]
    linarith only [hh]
  have huε := six_r_budget hrpos hε hεone u hu hstart hstep s hsteps
  apply (div_le_iff₀ hτ).mp
  dsimp [u] at huε
  linarith only [huε]

#print axioms RPCholesky.coupled_warm_start_constant
#print axioms RPCholesky.reciprocal_gain
#print axioms RPCholesky.reciprocal_cooling_bound
#print axioms RPCholesky.six_r_budget
#print axioms RPCholesky.relative_trace_of_local_bound_and_drift

end RPCholesky

