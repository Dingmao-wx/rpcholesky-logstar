import LogarithmicRestartCoefficients

/-! Finite averaging of the logarithmic trace-product block. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

private theorem factorial_add_le (r k : ℕ) :
    (r+k).factorial ≤ r.factorial*(r+k)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.factorial_succ, Nat.succ_eq_add_one, pow_succ]
    calc
      _ ≤ (r+k+1)*(r.factorial*(r+k)^k) := Nat.mul_le_mul_left _ ih
      _ ≤ (r+k+1)*(r.factorial*(r+k+1)^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by ring

noncomputable def blockMeanBound (x : ℝ) : ℝ := 1+4*(1+Real.log (1+x))

theorem normalized_coefficient_bound (a b : List ℝ) (r : ℕ) (hr : 0 < r)
    (hlen : a.length = r) (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x)
    (hmass : b.sum ≤ 1) :
    (2:ℝ)^r*(((r+r).factorial:ℝ)*elementary (a++b) (r+r)) / suffixProduct 1 a ≤
      (4*(1+Real.log (1+a.sum)))^r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hf := factorial_real_pos r
  have hS := suffixProduct_pos (by norm_num : (0:ℝ)<1) a ha
  have he := elementary_append_le a b ha hb (by norm_num : (0:ℝ)≤1) hmass r
  rw [hlen, one_pow] at he
  let P := (a.map (fun x => x+1/((r+1:ℕ):ℝ))).prod
  change elementary (a++b) (r+r) ≤ (1/(r.factorial:ℝ))*P at he
  let L := 1+Real.log (1+a.sum)
  have hR : P / suffixProduct 1 a ≤ (L/(r:ℝ))^r := by
    have hh := shifted_head_product_le (y := 1) (u := 1/((r+1:ℕ):ℝ))
      (by norm_num) (by positivity) a (by omega) ha
    rw [hlen, div_one, div_one] at hh
    change P / suffixProduct 1 a ≤ _ at hh
    refine hh.trans (pow_le_pow_left₀ ?_ ?_ _)
    · have hl : 0 ≤ Real.log (1+a.sum) :=
        Real.log_nonneg (by linarith [List.sum_nonneg ha])
      positivity
    · apply div_le_div_of_nonneg_right _ hr'.le
      have hfrac : (r:ℝ)*(1/((r+1:ℕ):ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one₀ (by positivity)]
        push_cast
        linarith
      dsimp [L]
      linarith
  have hF : ((r+r).factorial:ℝ)/(r.factorial:ℝ) ≤ (2*(r:ℝ))^r := by
    apply (div_le_iff₀ hf).mpr
    have hh : ((r+r).factorial:ℝ) ≤ (r.factorial:ℝ)*((r+r:ℕ):ℝ)^r := by
      exact_mod_cast factorial_add_le r r
    push_cast at hh
    rw [mul_comm, two_mul]
    exact hh
  calc
    _ ≤ (2:ℝ)^r*((((r+r).factorial:ℝ)/(r.factorial:ℝ))*(P/suffixProduct 1 a)) := by
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he (show 0 ≤ ((r+r).factorial:ℝ) by positivity))
        (show 0 ≤ (2:ℝ)^r by positivity)
      refine (div_le_div_of_nonneg_right hh hS.le).trans_eq ?_
      ring
    _ ≤ (2:ℝ)^r*((2*(r:ℝ))^r*(L/(r:ℝ))^r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul hF hR
      · apply div_nonneg _ hS.le
        dsimp [P]
        rw [← List.ofFn_get ((a.map (fun x => x+1/((r+1:ℕ):ℝ)))), List.prod_ofFn]
        apply prod_nonneg
        intro i _
        obtain ⟨x,hx,heq⟩ := List.mem_map.mp (List.get_mem _ i)
        rw [← heq]
        exact add_nonneg (ha x hx) (by positivity)
      · positivity
    _ = _ := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring

/-- The path hypotheses are the trace-product identity and the pathwise
lower bound from interlacing and monotonicity. The probability law can
include an absorbing zero state. -/
theorem block_mean_le {Ω : Type*} [Fintype Ω] (w T Z : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∑ x, w x = 1)
    (hT : ∀ x, 0 ≤ T x) (hZ : ∀ x, 0 ≤ Z x)
    (a b : List ℝ) (r : ℕ) (hr : 0 < r) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hmass : b.sum ≤ 1)
    (hpath : ∀ x, 1 ≤ T x → suffixProduct 1 a * (T x)^r ≤ (2:ℝ)^r*Z x)
    (hbudget : (∑ x, w x*Z x) ≤ ((r+r).factorial:ℝ)*elementary (a++b) (r+r)) :
    (∑ x, w x*T x) ≤ blockMeanBound a.sum := by
  classical
  let U (x : Ω) := if 1 ≤ T x then T x else 0
  have hU (x : Ω) : 0 ≤ U x := by
    dsimp [U]
    split_ifs <;> simp [hT x]
  have hs := suffixProduct_pos (by norm_num : (0:ℝ)<1) a ha
  have hpoint (x : Ω) : (U x)^r ≤ (2:ℝ)^r*Z x/suffixProduct 1 a := by
    dsimp [U]
    split_ifs with hx
    · apply (le_div_iff₀ hs).mpr
      rw [mul_comm]
      exact hpath x hx
    · rw [zero_pow (Nat.ne_of_gt hr)]
      exact div_nonneg (mul_nonneg (by positivity) (hZ x)) hs.le
  have hsum :
      (∑ x, w x*(U x)^r) ≤ (2:ℝ)^r*((r+r).factorial*elementary (a++b) (r+r)) /
        suffixProduct 1 a := by
    calc
      _ ≤ ∑ x, w x*((2:ℝ)^r*Z x/suffixProduct 1 a) :=
        sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hw x))
      _ = (2:ℝ)^r*(∑ x, w x*Z x)/suffixProduct 1 a := by
        rw [mul_sum, sum_div]
        congr 1
        funext x
        ring
      _ ≤ _ := by gcongr
  have hpowconv : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x : ℝ => x^r) := by
    simpa only [Real.rpow_natCast] using (convexOn_rpow
      (show 1 ≤ (r:ℝ) by exact_mod_cast hr))
  have hj := hpowconv.map_sum_le
    (fun x _ => hw x) hw' (fun x _ => (show U x ∈ Set.Ici (0:ℝ) from hU x))
  simp only [smul_eq_mul] at hj
  have hpow := (hj.trans hsum).trans (normalized_coefficient_bound a b r hr hlen ha hb hmass)
  have hu' : (∑ x, w x*U x) ≤ 4*(1+Real.log (1+a.sum)) :=
    (pow_le_pow_iff_left₀ (sum_nonneg fun x _ => mul_nonneg (hw x) (hU x))
      (by
        have hl : 0 ≤ Real.log (1+a.sum) := Real.log_nonneg (by linarith [List.sum_nonneg ha])
        positivity) (Nat.ne_of_gt hr)).mp hpow
  calc
    _ ≤ ∑ x, w x*(1+U x) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      dsimp [U]
      split_ifs <;> linarith
    _ = 1+∑ x, w x*U x := by simp [mul_add, sum_add_distrib, hw']
    _ ≤ blockMeanBound a.sum := add_le_add_left hu' _

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.normalized_coefficient_bound
#print axioms RPCholesky.LogarithmicRestart.block_mean_le
