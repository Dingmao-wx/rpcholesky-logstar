import LogarithmicRestartPath

/-! The first block has a rank-dependent bound even at arbitrary initial
head amplitude, because the benchmark tail has mass exactly one. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

private theorem ratio_le_one {u : ℝ} (h₁ : u ≤ 1)
    (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) :
    ∀ z ∈ shiftedRatios 1 u a, z ≤ 1 := by
  induction a with
  | nil => simp [shiftedRatios]
  | cons x rest ih =>
    intro z hz
    rw [shiftedRatios, List.mem_cons] at hz
    have hx := ha x (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    rcases hz with rfl | hz
    · apply (div_le_one₀ (by linarith [List.sum_nonneg ha])).mpr
      simp only [List.sum_cons]
      linarith [List.sum_nonneg hrest]
    · exact ih hrest z hz

theorem seed_coefficient_bound (a b : List ℝ) (r : ℕ) (hr : 0 < r)
    (hlen : a.length = r) (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x)
    (hB : b.sum ≤ 1) :
    (((r+r).factorial:ℝ)*elementary (a++b) (r+r)) / suffixProduct 1 a ≤ (2*(r:ℝ))^r := by
  have hd := suffixProduct_pos (by norm_num : (0:ℝ)<1) a ha
  let u := 1/((r+1:ℕ):ℝ)
  have hu : 0 ≤ u := by positivity
  have h₁ : u ≤ 1 := by dsimp [u]; rw [div_le_one₀ (by positivity)]; exact_mod_cast (show 1 ≤ r+1 by omega)
  have hratio : (a.map (fun x => x+u)).prod / suffixProduct 1 a ≤ 1 := by
    rw [← shiftedRatios_prod]
    let l := shiftedRatios 1 u a
    have hl : (∏ j : Fin l.length, l.get j) = l.prod := by
      rw [← List.prod_ofFn, List.ofFn_get]
    change l.prod ≤ 1
    rw [← hl, ← Finset.prod_const_one]
    exact prod_le_prod (fun j _ => shiftedRatios_nonneg (by norm_num) hu a ha _ (List.get_mem _ _))
      (fun j _ => ratio_le_one h₁ a ha _ (List.get_mem _ _))
  have he := elementary_append_le a b ha hb (by norm_num : (0:ℝ) ≤ 1) hB r
  rw [hlen, one_pow] at he
  have hf : ((r+r).factorial:ℝ)/(r.factorial:ℝ) ≤ (2*(r:ℝ))^r := by
    have hh : ∀ k : ℕ, (r+k).factorial ≤ r.factorial*(r+k)^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ, Nat.factorial_succ, Nat.succ_eq_add_one, pow_succ]
        calc
          _ ≤ (r+k+1)*(r.factorial*(r+k)^k) := Nat.mul_le_mul_left _ ih
          _ ≤ (r+k+1)*(r.factorial*(r+k+1)^k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          _ = _ := by ring
    apply (div_le_iff₀ (factorial_real_pos r)).mpr
    have hf' : ((r+r).factorial:ℝ) ≤ (r.factorial:ℝ)*((r+r:ℕ):ℝ)^r := by exact_mod_cast hh r
    push_cast at hf'
    rw [two_mul, mul_comm (((r:ℝ)+(r:ℝ))^r)]
    exact hf'
  calc
    _ ≤ (((r+r).factorial:ℝ)/(r.factorial:ℝ)) *
        ((a.map (fun x => x+u)).prod / suffixProduct 1 a) := by
      have hh := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (show 0 ≤ ((r+r).factorial:ℝ) by positivity)) hd.le
      exact hh.trans_eq (by dsimp [u]; ring)
    _ ≤ ((r+r).factorial:ℝ)/(r.factorial:ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ _ := hf

theorem mean_le_of_subprobability_moment {Ω : Type*} [Fintype Ω] (w T : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∑ x, w x ≤ 1) (ht : ∀ x, 0 ≤ T x)
    {r : ℕ} (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (h : (∑ x, w x*(T x)^r) ≤ B^r) : (∑ x, w x*T x) ≤ B := by
  classical
  let w' : Ω ⊕ Unit → ℝ := Sum.elim w (fun _ => 1-∑ x, w x)
  let T' : Ω ⊕ Unit → ℝ := Sum.elim T (fun _ => 0)
  have htot : ∑ x, w' x = 1 := by rw [Fintype.sum_sum_type]; simp [w']
  have hwt : ∀ x, 0 ≤ w' x := by rintro (x | ⟨⟩); exact hw x; exact sub_nonneg.mpr hw'
  have ht' : ∀ x, T' x ∈ Set.Ici (0:ℝ) := by rintro (x | ⟨⟩); exact ht x; exact (show (0:ℝ) ≤ 0 from le_rfl)
  have hconv : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x : ℝ => x^r) := by
    simpa only [Real.rpow_natCast] using (convexOn_rpow
      (show 1 ≤ (r:ℝ) by exact_mod_cast hr))
  have hj := hconv.map_sum_le (fun x _ => hwt x) htot (fun x _ => ht' x)
  simp only [smul_eq_mul, Fintype.sum_sum_type, w', T', Sum.elim_inl, Sum.elim_inr,
    zero_pow (Nat.ne_of_gt hr), mul_zero, sum_const_zero, add_zero] at hj
  exact (pow_le_pow_iff_left₀ (sum_nonneg fun x _ => mul_nonneg (hw x) (ht x))
    hB (Nat.ne_of_gt hr)).mp (hj.trans h)

theorem seed_mean_le {Ω : Type*} [Fintype Ω] (w T Z : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∑ x, w x ≤ 1) (hT : ∀ x, 0 ≤ T x)
    (a b : List ℝ) (r : ℕ) (hr : 0 < r) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hB : b.sum ≤ 1)
    (hpath : ∀ x, suffixProduct 1 a * (T x)^r ≤ Z x)
    (hbudget : (∑ x, w x*Z x) ≤ ((r+r).factorial:ℝ)*elementary (a++b) (r+r)) :
    (∑ x, w x*T x) ≤ 2*(r:ℝ) := by
  have hp := suffixProduct_pos (by norm_num : (0:ℝ)<1) a ha
  apply mean_le_of_subprobability_moment w T hw hw' hT hr (by positivity)
  refine le_trans ?_ (seed_coefficient_bound a b r hr hlen ha hb hB)
  apply (le_div_iff₀ hp).mpr
  calc
    _ = ∑ x, w x * (suffixProduct 1 a*(T x)^r) := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, w x*Z x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpath x) (hw x)
    _ ≤ _ := hbudget

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.seed_coefficient_bound
#print axioms RPCholesky.LogarithmicRestart.seed_mean_le
