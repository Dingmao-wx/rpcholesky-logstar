import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import DoubleProjectionWindowScalar

/-!
Finite weighted form of the deterministic inference used in Section 2.2.
The weights need not be normalized: the good set has weight at least `p`,
and the total weighted detection count is at most `p*t/2`.
-/

namespace RPCholesky.DoubleProjectionFinite

open Finset
open scoped BigOperators

theorem exists_good_with_small_count
    {S : Type*} [Fintype S]
    (w count : S → ℝ) (good : S → Prop) [DecidablePred good]
    (p t : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hc : ∀ x, 0 ≤ count x)
    (hp : 0 < p) (ht : 0 < t)
    (hgood : p ≤ ∑ x ∈ Finset.univ.filter good, w x)
    (hcost : ∑ x, w x * count x ≤ p * t / 2) :
    ∃ x, good x ∧ count x ≤ t := by
  by_contra! hlarge
  have htotal : p * t ≤ ∑ x, w x * count x := by
    calc
      p * t ≤ (∑ x ∈ univ.filter good, w x) * t := mul_le_mul_of_nonneg_right hgood ht.le
      _ = ∑ x ∈ univ.filter good, w x * t := sum_mul ..
      _ ≤ ∑ x ∈ univ.filter good, w x * count x := sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hlarge x (mem_filter.mp hx).2).le (hw x)
      _ ≤ ∑ x, w x * count x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
        mul_nonneg (hw x) (hc x)
  linarith [mul_pos hp ht]

theorem weighted_overlap_retains
    {S : Type*} [Fintype S] (w a b c d : S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (herror : 8 * (∑ i, w i * ((a i-c i)^2+(b i-d i)^2)) ≤
      ∑ i, w i * (min (a i) (b i))^2) :
    (∑ i, w i * (min (a i) (b i))^2) / 4 ≤
      ∑ i, w i * (min (c i) (d i))^2 := by
  have hpoint (i : S) : (min (a i) (b i))^2 ≤
      2*(min (c i) (d i))^2+4*((a i-c i)^2+(b i-d i)^2) := by
    let x := min (a i) (b i)
    let y := min (c i) (d i)
    let p := |a i-c i|
    let q := |b i-d i|
    have hx : 0 ≤ x := le_min (ha i) (hb i)
    have hy : 0 ≤ y := le_min (hc i) (hd i)
    have hpq : 0 ≤ p+q := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hxy : x ≤ y+(p+q) := by
      have hh : |x-y| ≤ p+q := DoubleProjectionWindowScalar.min_lipschitz
      linarith [le_abs_self (x-y)]
    have hsq : x^2 ≤ (y+(p+q))^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx (add_nonneg hy hpq))]
    have h1 : (y+(p+q))^2 ≤ 2*y^2+2*(p+q)^2 := by nlinarith [sq_nonneg (y-(p+q))]
    have h2 : (p+q)^2 ≤ 2*p^2+2*q^2 := by nlinarith [sq_nonneg (p-q)]
    have he : x^2 ≤ 2*y^2+4*(p^2+q^2) := by linarith [hsq,h1,h2]
    simpa [x,y,p,q,sq_abs] using he
  have hs := sum_le_sum (s := (univ : Finset S)) fun i _ =>
    mul_le_mul_of_nonneg_left (hpoint i) (hw i)
  have hs' : (∑ i, w i * (min (a i) (b i))^2) ≤
      2*(∑ i, w i * (min (c i) (d i))^2)+4*(∑ i, w i * ((a i-c i)^2+(b i-d i)^2)) := by
    convert hs using 1
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith only [hs',herror]

#print axioms exists_good_with_small_count
#print axioms weighted_overlap_retains

end RPCholesky.DoubleProjectionFinite
