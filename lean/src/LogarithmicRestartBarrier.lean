import LogarithmicRestartGeometric
import LogarithmicRestartCoefficients

/-! Lower bounds for the deterministic coefficient certificate used in a
single block. These concern the certificate, rather than actual pivot error. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

private theorem elementary_nonneg_of_nonneg (a : List ℝ) (ha : ∀ x∈a, 0 ≤ x) (k : ℕ) :
    0 ≤ elementary a k := by
  induction a generalizing k with
  | nil => cases k <;> norm_num [elementary]
  | cons x a ih =>
    have hx := ha x (List.mem_cons_self)
    have hr : ∀ y∈a, 0 ≤ y := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    cases k with
    | zero => simp [elementary]
    | succ k => exact add_nonneg (ih hr (k+1)) (mul_nonneg hx (ih hr k))

private theorem elementary_append_ge (a b : List ℝ)
    (ha : ∀ x∈a, 0 ≤ x) (hb : ∀ x∈b, 0 ≤ x) (q : ℕ) :
    a.prod * elementary b q ≤ elementary (a++b) (a.length+q) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx := ha x (List.mem_cons_self)
    have hr : ∀ y∈a, 0 ≤ y := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    have ht : ∀ y∈a++b, 0 ≤ y := fun y hy => (List.mem_append.mp hy).elim (hr y) (hb y)
    simp only [List.prod_cons, List.length_cons, List.cons_append,
      show a.length+1+q = a.length+q+1 by omega, elementary, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hr) hx).trans
      (le_add_of_nonneg_left (elementary_nonneg_of_nonneg _ ht _))

private theorem factorial_le_add (r q : ℕ) : q^r * q.factorial ≤ (r+q).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, Nat.factorial_succ]
    exact (Nat.mul_le_mul_left q ih).trans
      (Nat.mul_le_mul_right (r+q).factorial (by omega))

/-- Deterministic denominator obtained from the descending spectral envelope
and a fixed lower threshold for the terminal trace. -/
noncomputable def clippedSuffixProduct (B : ℝ) : List ℝ → ℝ
  | [] => 1
  | x::a => max B (1+(x::a).sum) * clippedSuffixProduct B a

private theorem clippedSuffixProduct_pos {B : ℝ} (hB : 1 ≤ B) (a : List ℝ) :
    0 < clippedSuffixProduct B a := by
  induction a with
  | nil => exact zero_lt_one
  | cons x a ih =>
    exact mul_pos ((zero_lt_one.trans_le hB).trans_le (le_max_left _ _)) ih

private theorem clippedSuffixProduct_le {B : ℝ} (hB : 1 ≤ B)
    (a : List ℝ) (ha : ∀ x∈a, 0 ≤ x) :
    clippedSuffixProduct B a ≤ B^a.length * suffixProduct 1 a := by
  induction a with
  | nil => simp [clippedSuffixProduct, suffixProduct]
  | cons x a ih =>
    have hz : 1 ≤ 1+(x::a).sum := le_add_of_nonneg_right (List.sum_nonneg ha)
    have h₁ : B ≤ B*(1+(x::a).sum) := le_mul_of_one_le_right (by linarith) hz
    have h₂ : 1+(x::a).sum ≤ B*(1+(x::a).sum) :=
      le_mul_of_one_le_left (by linarith) hB
    have hi := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    unfold clippedSuffixProduct suffixProduct
    refine (mul_le_mul (max_le h₁ h₂) hi (clippedSuffixProduct_pos hB a).le
      (mul_nonneg (by linarith) (by linarith))).trans_eq ?_
    simp only [List.length_cons, pow_succ]
    ring

/-- An explicit nonnegative spectrum makes the clipped single-block
coefficient certificate large. Its tail has mass one and length `2*q`. -/
theorem single_block_certificate_lower (r q : ℕ) (hr : 0 < r) (hrq : r ≤ q)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ a b : List ℝ, a.length = r ∧ b.length = 2*q ∧ a.sum = (r:ℝ) ∧ b.sum = 1 ∧
      (∀ x ∈ a++b, 0 ≤ x) ∧ (a++b).Pairwise (fun x y => y ≤ x) ∧
      ((q.factorial:ℝ)/(2*(q:ℝ))^q) *
        ((q:ℝ)*Real.log (1+(r:ℝ))/(2*B*(r:ℝ)))^r ≤
        (((r+q).factorial:ℝ)*elementary (a++b) (r+q)) / clippedSuffixProduct B a := by
  have hq : 0 < q := hr.trans_le hrq
  obtain ⟨a, hlen, hsum, ha, haord, halo, hratio⟩ := logarithmic_geometric_head r hr
  let t : ℝ := (2*(q:ℝ))⁻¹
  let v := List.replicate q t
  let b := v++v
  have ht : 0 < t := by dsimp [t]; positivity
  have hv : ∀ x∈v, 0 ≤ x := by
    intro x hx
    simp only [v, List.mem_replicate] at hx
    exact hx.2 ▸ ht.le
  have hb : ∀ x∈b, 0 ≤ x := fun x hx => (List.mem_append.mp hx).elim (hv x) (hv x)
  have hbmass : b.sum = 1 := by
    simp only [b,v,List.sum_append,List.sum_replicate,nsmul_eq_mul,t]
    have hq' : (q:ℝ) ≠ 0 := by positivity
    field_simp [hq']
    <;> ring
  have hborder : b.Pairwise (fun x y => y ≤ x) := by
    simp [b,v, ← List.replicate_add]
  have hbval (x : ℝ) (hx : x∈b) : x = t := by
    have hvx := (List.mem_append.mp hx).elim id id
    simpa [v, hq.ne'] using hvx
  have hmin : t ≤ Real.log (1+(r:ℝ))/(r:ℝ) := by
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    have hq' : (q:ℝ) ≠ 0 := by positivity
    have hrq' : (r:ℝ) ≤ q := by exact_mod_cast hrq
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1≤r by omega)
    have hlog₂ := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
    have hlog := Real.log_le_log (show 0 < (2:ℝ) by norm_num)
      (show (2:ℝ) ≤ 1+(r:ℝ) by linarith)
    calc
      t = (1/2:ℝ)/(q:ℝ) := by dsimp only [t]; field_simp [hq']
      _ ≤ (1/2:ℝ)/(r:ℝ) := div_le_div_of_nonneg_left (by norm_num) hr' hrq'
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hr'.le
  have ho : (a++b).Pairwise (fun x y => y ≤ x) := by
    refine List.pairwise_append.2 ⟨haord,hborder,?_⟩
    intro x hx y hy
    rw [hbval y hy]
    exact hmin.trans (halo x hx)
  refine ⟨a,b,hlen,by simp [b,v,two_mul],hsum,hbmass,
    fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x),ho,?_⟩
  have hvbd : t^q ≤ elementary b q := by
    have h := elementary_append_ge v v hv hv 0
    simpa [b, v, List.prod_replicate, elementary] using h
  have hfull := elementary_append_ge a b ha hb q
  rw [hlen] at hfull
  have hap : 0 ≤ a.prod := by
    have h : (∏ j : Fin a.length, a.get j) = a.prod := by
      rw [← List.prod_ofFn, List.ofFn_get]
    rw [← h]
    exact prod_nonneg (fun j _ => ha _ (List.get_mem _ _))
  have hre := (mul_le_mul_of_nonneg_left hvbd hap).trans hfull
  have hDen := clippedSuffixProduct_pos hB a
  have hD := clippedSuffixProduct_le hB a ha
  rw [hlen] at hD
  have hDen' := suffixProduct_pos (by norm_num : (0:ℝ)<1) a ha
  have hfac : (q:ℝ)^r*(q.factorial:ℝ) ≤ ((r+q).factorial:ℝ) := by
    exact_mod_cast factorial_le_add r q
  rw [shiftedRatios_prod] at hratio
  simp only [add_zero] at hratio
  rw [show (fun x : ℝ => x) = id from rfl, List.map_id] at hratio
  have hratio' := (le_div_iff₀ hDen').mp hratio
  have hhead : 0 ≤ Real.log (1+(r:ℝ))/(2*(r:ℝ)) := by
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])) (by positivity)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have he : (q:ℝ)*Real.log (1+(r:ℝ))/(2*B*(r:ℝ)) =
      (q:ℝ)/B*(Real.log (1+(r:ℝ))/(2*(r:ℝ))) := by
    have hr' : (r:ℝ) ≠ 0 := by positivity
    field_simp [hBpos.ne',hr'] <;> ring_nf <;> simp
  refine (le_div_iff₀ hDen).mpr ?_
  calc
    _ ≤ (((q.factorial:ℝ)/(2*(q:ℝ))^q) *
        ((q:ℝ)*Real.log (1+(r:ℝ))/(2*B*(r:ℝ)))^r) *
          (B^r * suffixProduct 1 a) := by
      apply mul_le_mul_of_nonneg_left hD
      rw [he]
      positivity
    _ = ((q:ℝ)^r * (q.factorial:ℝ)) * ((Real.log (1+(r:ℝ))/(2*(r:ℝ)))^r *
        suffixProduct 1 a * t^q) := by
      rw [he, mul_pow, div_pow]
      dsimp only [t]
      rw [inv_pow]
      field_simp [pow_ne_zero r hBpos.ne', pow_ne_zero q (by positivity : 2*(q:ℝ) ≠ 0)]
      <;> ring
    _ ≤ ((q:ℝ)^r * (q.factorial:ℝ)) * (a.prod * t^q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio' (pow_nonneg ht.le _))
        (by positivity)
    _ ≤ ((r+q).factorial:ℝ) * elementary (a++b) (r+q) :=
      mul_le_mul hfac hre (mul_nonneg hap (pow_nonneg ht.le _)) (by positivity)

private theorem factorial_ratio_ge (q : ℕ) (hq : 0 < q) :
    (1/(2*Real.exp 1))^q ≤ (q.factorial:ℝ)/(2*(q:ℝ))^q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hfac : 0 < (q.factorial:ℝ) := factorial_real_pos q
  have hh := (div_le_iff₀ hfac).mp (@Real.pow_div_factorial_le_exp (q:ℝ) hq'.le q)
  have hExp : Real.exp (q:ℝ) = Real.exp 1 ^ q := by
    simpa only [mul_one] using Real.exp_nat_mul (1:ℝ) q
  rw [hExp] at hh
  have hden : 0 < (2*(q:ℝ))^q := pow_pos (by positivity) _
  apply (le_div_iff₀ hden).mpr
  calc
    _ = ((q:ℝ)^q)/(Real.exp 1)^q := by
      rw [← mul_pow, ← div_pow]
      congr 1
      have he := (Real.exp_pos 1).ne'
      field_simp [he] <;> ring
    _ ≤ _ := (div_le_iff₀ (pow_pos (Real.exp_pos _) _)).mpr (by simpa only [mul_comm] using hh)

/-- For any fixed positive number of extra steps per unit rank and any fixed
threshold, the clipped product certificate cannot give a uniform bound on
the terminal trace. The input dimension is strictly larger than the block. -/
theorem fixed_multiple_certificate_unbounded (m : ℕ) (hm : 0 < m) (B C : ℝ)
    (hB : 1 ≤ B) (hC : 0 < C) :
    ∃ (r : ℕ) (a b : List ℝ), 0 < r ∧ a.length = r ∧ b.length = 2*(m*r) ∧
      a.sum = (r:ℝ) ∧ b.sum = 1 ∧ (a++b).Pairwise (fun x y => y ≤ x) ∧
      (∀ x ∈ a++b, 0 ≤ x) ∧
      C^(m*r) < (((r+m*r).factorial:ℝ)*elementary (a++b) (r+m*r)) /
        clippedSuffixProduct B a := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let L := (2*Real.exp 1*C)^m
  let x := (2*B/(m:ℝ))*L
  obtain ⟨r,hrL⟩ := exists_nat_gt (Real.exp x)
  have hr' : 0 < (r:ℝ) := (Real.exp_pos x).trans hrL
  have hr : 0 < r := by exact_mod_cast hr'
  let q := m*r
  have hqr : r ≤ q := by
    change r ≤ m*r
    calc
      r = 1*r := (one_mul _).symm
      _ ≤ m*r := Nat.mul_le_mul_right _ (by omega)
  have hq : 0 < q := hr.trans_le hqr
  obtain ⟨a,b,ha,hb,has,hbs,hpos,ho,hcert⟩ := single_block_certificate_lower r q hr hqr B hB
  refine ⟨r,a,b,hr,ha,hb,has,hbs,ho,hpos,?_⟩
  have hlog : x < Real.log (1+(r:ℝ)) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (hrL.trans (by linarith))
  have hlo : L < (q:ℝ)*Real.log (1+(r:ℝ))/(2*B*(r:ℝ)) := by
    have hh : L < (m:ℝ)*Real.log (1+(r:ℝ))/(2*B) := by
      apply (lt_div_iff₀ (by positivity : 0 < 2*B)).mpr
      have hp := mul_lt_mul_of_pos_left hlog hm'
      have he : (m:ℝ)*x = L*(2*B) := by dsimp only [x]; field_simp [hm'.ne']; ring
      rwa [he] at hp
    have he : (q:ℝ)*Real.log (1+(r:ℝ))/(2*B*(r:ℝ)) =
        (m:ℝ)*Real.log (1+(r:ℝ))/(2*B) := by
      dsimp only [q]
      push_cast
      field_simp [hr'.ne',hB'.ne']; ring
    rwa [he]
  have hpow : L^r < ((q:ℝ)*Real.log (1+(r:ℝ))/(2*B*(r:ℝ)))^r :=
    pow_lt_pow_left₀ hlo (by dsimp only [L]; positivity) hr.ne'
  have hconst : 0 < 1/(2*Real.exp 1) := by positivity
  calc
    C^(m*r) = (1/(2*Real.exp 1))^q * L^r := by
      rw [show L^r = (2*Real.exp 1*C)^q by dsimp only [L,q]; rw [pow_mul]]
      rw [← mul_pow]
      have he : 1/(2*Real.exp 1)*(2*Real.exp 1*C) = C := by
        field_simp
      rw [he]
    _ < (1/(2*Real.exp 1))^q * ((q:ℝ)*Real.log (1+(r:ℝ))/(2*B*(r:ℝ)))^r :=
      mul_lt_mul_of_pos_left hpow (pow_pos hconst _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (factorial_ratio_ge q hq)
      (pow_nonneg ((by dsimp only [L]; positivity : 0 ≤ L).trans hlo.le) _)).trans hcert

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.single_block_certificate_lower

#print axioms RPCholesky.LogarithmicRestart.fixed_multiple_certificate_unbounded