import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Fin

/-! A logarithmic bound for the head factor in the trace-product estimate. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

noncomputable def shiftedRatios (y u : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: rest => (a+u)/(y+(a::rest).sum) :: shiftedRatios y u rest

noncomputable def suffixProduct (y : ℝ) : List ℝ → ℝ
  | [] => 1
  | a :: rest => (y+(a::rest).sum) * suffixProduct y rest

theorem shiftedRatios_length (y u : ℝ) (a : List ℝ) :
    (shiftedRatios y u a).length = a.length := by
  induction a with
  | nil => rfl
  | cons a rest ih => simp [shiftedRatios, ih]

theorem shiftedRatios_nonneg {y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u)
    (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) :
    ∀ z ∈ shiftedRatios y u a, 0 ≤ z := by
  induction a with
  | nil => simp [shiftedRatios]
  | cons x rest ih =>
    intro z hz
    rw [shiftedRatios, List.mem_cons] at hz
    have hx := ha x (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    rcases hz with rfl | hz
    · exact div_nonneg (add_nonneg hx hu)
        (add_nonneg hy.le (List.sum_nonneg ha))
    · exact ih hrest z hz

private theorem divided_le_log_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x/(y+x) ≤ Real.log (y+x) - Real.log y := by
  have hsum := add_pos_of_pos_of_nonneg hy hx
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hsum hy)
  rw [Real.log_div hsum.ne' hy.ne', inv_div] at h
  have he : 1-y/(y+x)=x/(y+x) := by field_simp
  rwa [he] at h

theorem shiftedRatios_sum_le {y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u)
    (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) :
    (shiftedRatios y u a).sum ≤
      Real.log (y+a.sum) - Real.log y + (a.length:ℝ)*u/y := by
  induction a with
  | nil => simp [shiftedRatios]
  | cons x rest ih =>
    have hx := ha x (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hsum := List.sum_nonneg hrest
    have hl : x/(y+(x::rest).sum) ≤
        Real.log (y+(x::rest).sum)-Real.log (y+rest.sum) := by
      simpa only [List.sum_cons, add_assoc, add_comm x rest.sum] using
        divided_le_log_step hx (add_pos_of_pos_of_nonneg hy hsum)
    have hb : u/(y+(x::rest).sum) ≤ u/y :=
      div_le_div_of_nonneg_left hu hy (le_add_of_nonneg_right (List.sum_nonneg ha))
    simp only [shiftedRatios, List.sum_cons, List.length_cons, Nat.cast_succ]
    rw [add_div, add_mul, one_mul, add_div]
    simp only [List.sum_cons] at hl hb
    linarith only [hl, hb, ih hrest]

theorem list_prod_le_pow_mean (a : List ℝ) (hn : 0 < a.length)
    (ha : ∀ x ∈ a, 0 ≤ x) :
    a.prod ≤ (a.sum/(a.length:ℝ))^a.length := by
  classical
  let n := a.length
  let z : Fin n → ℝ := fun i => a.get i
  have hz (i : Fin n) : 0 ≤ z i := ha _ (List.get_mem _ _)
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : (∑ _ : Fin n, (n:ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have h := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin n))
    (fun _ => (n:ℝ)⁻¹) z (fun _ _ => inv_nonneg.mpr hpos.le) hw (fun i _ => hz i)
  have hsum : (∑ i : Fin n, z i) = a.sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_get a)
  have hprod : (∏ i : Fin n, z i) = a.prod := by
    rw [← List.prod_ofFn]
    exact congrArg List.prod (List.ofFn_get a)
  dsimp only at h
  rw [Real.finset_prod_rpow _ _ (fun i _ => hz i), hprod,
    ← mul_sum, hsum, mul_comm, ← div_eq_mul_inv] at h
  have hp : 0 ≤ a.prod := by rw [← hprod]; exact prod_nonneg (fun i _ => hz i)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h n
  rwa [← Real.rpow_natCast (a.prod ^ (n:ℝ)⁻¹), ← Real.rpow_mul hp,
    inv_mul_cancel₀ hpos.ne', Real.rpow_one] at hpow

theorem suffixProduct_pos {y : ℝ} (hy : 0 < y)
    (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) : 0 < suffixProduct y a := by
  induction a with
  | nil => exact zero_lt_one
  | cons x rest ih =>
    exact mul_pos (add_pos_of_pos_of_nonneg hy (List.sum_nonneg ha))
      (ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)))

theorem shiftedRatios_prod (y u : ℝ) (a : List ℝ) :
    (shiftedRatios y u a).prod = (a.map (fun x => x+u)).prod / suffixProduct y a := by
  induction a with
  | nil => simp [shiftedRatios, suffixProduct]
  | cons x rest ih =>
    simp only [shiftedRatios, List.prod_cons, List.map_cons, suffixProduct, ih, div_mul_div_comm]

theorem shifted_head_product_le {y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u)
    (a : List ℝ) (hn : 0 < a.length) (ha : ∀ x ∈ a, 0 ≤ x) :
    (a.map (fun x => x+u)).prod / suffixProduct y a ≤
      ((Real.log (1+a.sum/y)+(a.length:ℝ)*u/y)/(a.length:ℝ))^a.length := by
  have hp := shiftedRatios_prod y u a
  have ht := shiftedRatios_sum_le hy hu a ha
  have he : Real.log (y+a.sum)-Real.log y = Real.log (1+a.sum/y) := by
    rw [← Real.log_div (add_pos_of_pos_of_nonneg hy (List.sum_nonneg ha)).ne' hy.ne']
    congr 1
    rw [add_div, div_self hy.ne']
  rw [he] at ht
  rw [← hp]
  have hl := shiftedRatios_length y u a
  have hb := list_prod_le_pow_mean _ (by rwa [hl]) (shiftedRatios_nonneg hy hu a ha)
  rw [hl] at hb
  refine hb.trans (pow_le_pow_left₀ ?_ (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)) _)
  exact div_nonneg (List.sum_nonneg (shiftedRatios_nonneg hy hu a ha)) (Nat.cast_nonneg _)

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.shiftedRatios_sum_le
#print axioms RPCholesky.LogarithmicRestart.shifted_head_product_le
