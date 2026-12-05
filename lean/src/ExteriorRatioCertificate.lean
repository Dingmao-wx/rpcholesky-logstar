import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Algebra of the all-order exterior quotient transfer. The Newton quotient
inequalities are explicit real hypotheses. -/

namespace RPCholesky.ExteriorRatio

def delta (s x y : ℝ) : ℝ := s*x - (s+1)*y
def traceLower (s x y : ℝ) : ℝ := s^2*x - (s^2-1)*y

def coeffP (s x y z t : ℝ) : ℝ :=
  (s+1)*t*(x-y) - (s^2+3*s+1)*x*y + (s+2)*y*z + (s+1)^2*y^2

def coeffR (s x y z t : ℝ) : ℝ :=
  (s+1)*t*y*(x-y) - s*(s+2)*x*y*z - (s+1)*x*y^2 + (s+1)*(s+2)*y^2*z

-- The two bounds on z are written after multiplying by the positive s+2.
theorem coeffP_decompose (s x y z t : ℝ) :
    coeffP s x y z t =
      (s+1)*(x-y)*(t-traceLower s x y) +
      y*((s+2)*z - (2*(s+1)*y-s*x)) +
      delta s x y * ((s+1)*delta s x y + (s-1)*y) := by
  unfold coeffP traceLower delta
  ring

theorem coeffR_decompose (s x y z t : ℝ) :
    coeffR s x y z t =
      (s+1)*y*(x-y)*(t-traceLower s x y) +
      y*delta s x y*((s+1)*y-(s+2)*z) +
      s*(s+1)*y*(x-y)*delta s x y := by
  unfold coeffR traceLower delta
  ring

theorem coeffP_nonneg {s x y z t : ℝ} (hs : 1 ≤ s) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hdelta : 0 ≤ delta s x y) (ht : traceLower s x y ≤ t)
    (hz : 2*(s+1)*y-s*x ≤ (s+2)*z) :
    0 ≤ coeffP s x y z t := by
  rw [coeffP_decompose]
  have h₁ : 0 ≤ s-1 := sub_nonneg.mpr hs
  have h₂ : 0 ≤ x-y := sub_nonneg.mpr hxy
  have h₃ : 0 ≤ t-traceLower s x y := sub_nonneg.mpr ht
  have h₄ : 0 ≤ (s+2)*z-(2*(s+1)*y-s*x) := sub_nonneg.mpr hz
  have hs₀ : 0 ≤ s := by linarith
  positivity

theorem coeffR_nonneg {s x y z t : ℝ} (hs : 1 ≤ s) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hdelta : 0 ≤ delta s x y) (ht : traceLower s x y ≤ t)
    (hz : (s+2)*z ≤ (s+1)*y) :
    0 ≤ coeffR s x y z t := by
  rw [coeffR_decompose]
  have h₂ : 0 ≤ x-y := sub_nonneg.mpr hxy
  have h₃ : 0 ≤ t-traceLower s x y := sub_nonneg.mpr ht
  have h₄ : 0 ≤ (s+1)*y-(s+2)*z := sub_nonneg.mpr hz
  have hs₀ : 0 ≤ s := by linarith
  positivity

theorem quotient_gap_eq (s x y z t b L : ℝ)
    (hs : s+1 ≠ 0) (ha : b*x ≠ 0)
    (hEs : b*x+L*b ≠ 0) (hEs1 : b*x*y+L*(b*x) ≠ 0) :
    let a := b*x
    let c := b*x*y
    let d := b*x*y*z
    let Es := a+L*b
    let Es1 := c+L*a
    let Es2 := d+L*c
    let w := Es1/Es
    let v := Es2/Es1
    (1-w*(b/a))*(L+t-(s+2)*v)-w+(s+2)/(s+1)*v =
      b^3*x^2*(y*L^2+coeffP s x y z t*L+coeffR s x y z t)/((s+1)*a*Es*Es1) := by
  dsimp only
  unfold coeffP coeffR
  field_simp; ring

/-- Entrywise spectral elimination, conditional on the Newton quotient bounds. -/
theorem quotient_gap_nonneg {s x y z t b L : ℝ}
    (hs : 1 ≤ s) (hb : 0 < b) (hx : 0 < x) (hL : 0 < L)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hdelta : 0 ≤ delta s x y)
    (ht : traceLower s x y ≤ t)
    (hzlo : 2*(s+1)*y-s*x ≤ (s+2)*z) (hzhi : (s+2)*z ≤ (s+1)*y) :
    let a := b*x
    let c := b*x*y
    let d := b*x*y*z
    let Es := a+L*b
    let Es1 := c+L*a
    let Es2 := d+L*c
    let w := Es1/Es
    let v := Es2/Es1
    w-(s+2)/(s+1)*v ≤ (1-w*(b/a))*(L+t-(s+2)*v) := by
  have hs1 : 0 < s+1 := by linarith
  have ha : 0 < b*x := by positivity
  have hEs : 0 < b*x+L*b := by positivity
  have hEs1 : 0 < b*x*y+L*(b*x) := by positivity
  have hP := coeffP_nonneg hs hy hxy hdelta ht hzlo
  have hR := coeffR_nonneg hs hy hxy hdelta ht hzhi
  have heq := quotient_gap_eq s x y z t b L hs1.ne' ha.ne' hEs.ne' hEs1.ne'
  dsimp only at heq ⊢
  have hnonneg : 0 ≤ b^3*x^2*(y*L^2+coeffP s x y z t*L+coeffR s x y z t)/
      ((s+1)*(b*x)*(b*x+L*b)*(b*x*y+L*(b*x))) := by positivity
  linarith

/-- Once the spectral gap inequality and the finite-branch estimate are
available, the denominator reduces to the two adjacent quotients. -/
theorem conditional_loss_of_gap {s q w theta g kappa next : ℝ}
    (hs : 0 ≤ s) (hq : 0 ≤ q) (ht : 0 ≤ theta) (hle : theta ≤ w)
    (hk : 0 ≤ kappa)
    (hgap : w-theta ≤ kappa*(g-(s+1)*theta))
    (hnext : next ≤ w*(q+(s+1)*theta) /
      (kappa*(q+s+1+g)+(1-kappa)*(q+(s+1)*theta))) :
    next ≤ w-w*(w-theta)/(q+w+s*theta) := by
  have hw := ht.trans hle
  rcases hw.eq_or_lt with hzero | hpos
  · have hθ : theta = 0 := by linarith
    simpa [← hzero, hθ] using hnext
  · have hD : 0 < q+w+s*theta := by positivity
    have hden : q+w+s*theta ≤
        kappa*(q+s+1+g)+(1-kappa)*(q+(s+1)*theta) := by
      nlinarith [mul_nonneg hk (show 0 ≤ s+1 by positivity)]
    apply hnext.trans
    calc
      _ ≤ w*(q+(s+1)*theta)/(q+w+s*theta) :=
        div_le_div_of_nonneg_left (by positivity) hD hden
      _ = _ := by field_simp [hD.ne']; ring

end RPCholesky.ExteriorRatio

#print axioms RPCholesky.ExteriorRatio.coeffP_decompose
#print axioms RPCholesky.ExteriorRatio.coeffR_decompose
#print axioms RPCholesky.ExteriorRatio.quotient_gap_eq
#print axioms RPCholesky.ExteriorRatio.quotient_gap_nonneg
#print axioms RPCholesky.ExteriorRatio.conditional_loss_of_gap

