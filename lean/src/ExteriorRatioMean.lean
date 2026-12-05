import ExteriorRatioCertificate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Averaging the quotient loss over a finite probability distribution. -/

namespace RPCholesky.ExteriorRatio

open scoped BigOperators

noncomputable def rankAlpha (d : ℝ) : ℝ := Real.sqrt d / (Real.sqrt d+1)

theorem rankAlpha_bounds {d : ℝ} (hd : 1 ≤ d) : 0 ≤ rankAlpha d ∧ rankAlpha d ≤ 1 := by
  have hp : 0 < Real.sqrt d+1 := by positivity
  unfold rankAlpha
  exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩

theorem rankAlpha_identity {d : ℝ} (hd : 1 ≤ d) :
    rankAlpha d ^ 2 * ((d-1)/d) = 2*rankAlpha d-1 := by
  have hp : 0 < Real.sqrt d+1 := by positivity
  unfold rankAlpha
  generalize hroot : Real.sqrt d = root at hp ⊢
  have hs : root ^ 2 = d := hroot ▸ Real.sq_sqrt (show 0 ≤ d by linarith)
  field_simp [hp.ne', show d ≠ 0 by linarith]
  rw [← hs]
  ring

/-- Squared form of the chord bound, including zero residual mass. -/
theorem rank_chord_sq {d w theta : ℝ} (hd : 1 ≤ d) (ht : 0 ≤ theta)
    (hcone : theta ≤ ((d-1)/d)*w) :
    (w-rankAlpha d*theta)^2 ≤ w*(w-theta) := by
  have hgap : 0 ≤ ((d-1)/d)*w-theta := sub_nonneg.mpr hcone
  have h := mul_nonneg (mul_nonneg (sq_nonneg (rankAlpha d)) ht) hgap
  have heq := rankAlpha_identity hd
  apply sub_nonneg.mp
  calc
    w*(w-theta)-(w-rankAlpha d*theta)^2 =
        w*theta*(2*rankAlpha d-1)-rankAlpha d^2*theta^2 := by ring
    _ = rankAlpha d^2*theta*(((d-1)/d)*w-theta) := by rw [← heq]; ring
    _ ≥ 0 := h

variable {ι : Type*} [Fintype ι]

def mean (p f : ι → ℝ) : ℝ := ∑ i, p i * f i

/-- Weighted Cauchy with the convention of real division at zero.
The numerator must vanish at a zero denominator. -/
theorem weighted_square_div (p z D : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hD : ∀ i, 0 ≤ D i) (hz : ∀ i, D i = 0 → z i = 0) :
    mean p z ^ 2 / mean p D ≤ mean p (fun i => z i ^ 2 / D i) := by
  classical
  unfold mean
  have h : (∑ i, p i*z i)^2 ≤ (∑ i, p i*(z i^2 / D i)) * (∑ i, p i*D i) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro i _
      exact mul_nonneg (hp i) (div_nonneg (sq_nonneg _) (hD i))
    · intro i _
      exact mul_nonneg (hp i) (hD i)
    · intro i _
      by_cases hi : D i = 0
      · simp [hi, hz i hi]
      · field_simp [hi]; ring
  exact div_le_of_le_mul₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hD i))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (div_nonneg (sq_nonneg _) (hD i))) h

/-- A common finite mean lemma for both quotient-loss estimates. -/
theorem mean_after_step (p w theta next : ι → ℝ) {s q alpha : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 ≤ theta i) (hle : ∀ i, theta i ≤ w i)
    (hstep : ∀ i, next i ≤ w i - w i*(w i-theta i)/(q+w i+s*theta i))
    (hsq : ∀ i, (w i-alpha*theta i)^2 ≤ w i*(w i-theta i)) :
    let u := mean p w
    let a := mean p theta
    mean p next ≤ u - (u-alpha*a)^2/(q+u+s*a) := by
  let D (i : ι) := q+w i+s*theta i
  let z (i : ι) := w i-alpha*theta i
  have hD (i : ι) : 0 ≤ D i := by
    dsimp [D]
    exact add_nonneg (add_nonneg hq (hw i)) (mul_nonneg hs (ht i))
  have hzero (i : ι) (hi : D i = 0) : z i = 0 := by
    have hst := mul_nonneg hs (ht i)
    dsimp [D] at hi
    have hwi : w i = 0 := by linarith [hw i]
    have hti : theta i = 0 := by linarith [ht i, hle i]
    simp [z, hwi, hti]
  have hmeanD : mean p D = q+mean p w+s*mean p theta := by
    unfold mean D
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hmeanz : mean p z = mean p w-alpha*mean p theta := by
    unfold mean z
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hsum : mean p next ≤ mean p w - mean p (fun i => z i ^ 2 / D i) := by
    unfold mean
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    exact (hstep i).trans (sub_le_sub_left
      (div_le_div_of_nonneg_right (hsq i) (hD i)) _)
  have h := weighted_square_div p z D hp hD hzero
  rw [hmeanz, hmeanD] at h
  exact hsum.trans (sub_le_sub_left h _)

theorem mean_basic (p w theta next : ι → ℝ) {s q : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 ≤ theta i) (hle : ∀ i, theta i ≤ w i)
    (hstep : ∀ i, next i ≤ w i - w i*(w i-theta i)/(q+w i+s*theta i)) :
    let u := mean p w
    let a := mean p theta
    mean p next ≤ u - (u-a)^2/(q+u+s*a) := by
  simpa using (mean_after_step p w theta next (alpha := 1) hp hmass hs hq hw ht hle hstep
    (fun i => by simpa using (show (w i-theta i)^2 ≤ w i*(w i-theta i) by
      calc
        _ = (w i-theta i)*(w i-theta i) := sq _
        _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (ht i)) (sub_nonneg.mpr (hle i)))))

theorem mean_rank_refined (p w theta next : ι → ℝ) {s q d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hd : 1 ≤ d) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 ≤ theta i) (hcone : ∀ i, theta i ≤ ((d-1)/d)*w i)
    (hstep : ∀ i, next i ≤ w i - w i*(w i-theta i)/(q+w i+s*theta i)) :
    let u := mean p w
    let a := mean p theta
    mean p next ≤ u - (u-rankAlpha d*a)^2/(q+u+s*a) := by
  have hcoeff : (d-1)/d ≤ 1 := (div_le_iff₀ (by linarith : 0 < d)).mpr (by linarith)
  have hle i : theta i ≤ w i := (hcone i).trans (mul_le_of_le_one_left (hw i) hcoeff)
  exact mean_after_step p w theta next hp hmass hs hq hw ht hle hstep
    (fun i => rank_chord_sq hd (ht i) (hcone i))

end RPCholesky.ExteriorRatio

#print axioms RPCholesky.ExteriorRatio.rankAlpha_identity
#print axioms RPCholesky.ExteriorRatio.rank_chord_sq
#print axioms RPCholesky.ExteriorRatio.weighted_square_div
#print axioms RPCholesky.ExteriorRatio.mean_basic
#print axioms RPCholesky.ExteriorRatio.mean_rank_refined

