import ExteriorRatioMean
import LogarithmicRestartIteration

namespace RPCholesky.ExteriorMomentCooling
open Finset
open scoped BigOperators

/-- Affine functions with nonnegative coefficients preserve a finite power
moment bound, including when the finite measure has missing zero mass. -/
theorem affine_moment {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    {a b M : ℝ} {r : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (hX : ∀ i, 0 ≤ X i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 0 < M) (hr : 0 < r) (hC : 0 < a+b*M)
    (hm : ∑ i, w i*(X i)^r ≤ M^r) :
    ∑ i, w i*(a+b*X i)^r ≤ (a+b*M)^r := by
  let B := a+b*M
  let c := a/B
  let d := b*M/B
  have hc : 0 ≤ c := div_nonneg ha hC.le
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hb hM.le) hC.le
  have hcd : c+d = 1 := by dsimp [c,d,B]; rw [← add_div, div_self hC.ne']
  have hconv : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x : ℝ => x^r) := by
    simpa only [Real.rpow_natCast] using (convexOn_rpow
      (show 1 ≤ (r:ℝ) by exact_mod_cast hr))
  have hpoint (i) : ((a+b*X i)/B)^r ≤ c+d*((X i)/M)^r := by
    have h := hconv.2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
      (show X i/M ∈ Set.Ici 0 from div_nonneg (hX i) hM.le) hc hd hcd
    have he : c*1+d*(X i/M) = (a+b*X i)/B := by
      dsimp [c,d]
      field_simp [hC.ne',hM.ne']
      ring
    rw [smul_eq_mul, smul_eq_mul, he] at h
    simpa only [smul_eq_mul, one_pow, mul_one] using h
  have hsum :
      (∑ i, w i*((a+b*X i)/B)^r) ≤ c+d := by
    calc
      _ ≤ ∑ i, w i*(c+d*(X i/M)^r) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i))
      _ = (∑ i, w i)*c+d*((∑ i, w i*(X i)^r)/M^r) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, mul_sum, sum_div]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [div_pow]
        ring
      _ ≤ c+d := by
        have hx : (∑ i, w i*(X i)^r)/M^r ≤ 1 :=
          (div_le_iff₀ (pow_pos hM _)).mpr (by simpa using hm)
        linarith [mul_le_mul_of_nonneg_right hs hc, mul_le_mul_of_nonneg_left hx hd]
  rw [hcd] at hsum
  simp only [div_pow, ← mul_div_assoc, ← sum_div] at hsum
  simpa only [one_mul] using (div_le_iff₀ (pow_pos hC r)).mp hsum

theorem log_tangent {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) :
    Real.log (1+x) ≤ Real.log (1+M)+(x-M)/(1+M) := by
  have hp : 0 < 1+M := by positivity
  have hx' : 0 < 1+x := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx' hp)
  rw [Real.log_div hx'.ne' hp.ne'] at h
  have he : (1+x)/(1+M)-1 = (x-M)/(1+M) := by
    field_simp [hp.ne']
  rw [he] at h
  linarith

/-- Exterior moments can be averaged using Cauchy while keeping their
degree in the drift coefficient. -/
theorem moment_loss {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    {τ p M : ℝ} {j : ℕ} (hτ : 0 < τ) (hp : 0 ≤ p)
    (hw : ∀ i, 0 ≤ w i) (hX : ∀ i, 0 ≤ X i) (hM : 0 < M)
    (hm : ExteriorRatio.mean w (fun i => (X i)^(j+1)) = M^(j+1))
    (hlower : ExteriorRatio.mean w (fun i => (X i)^j) ≤ M^j) :
    M^(j+2)/(τ+p*M) ≤
      ExteriorRatio.mean w (fun i => (X i)^(j+2)/(τ+p*X i)) := by
  let D (i : ι) := (X i)^j*(τ+p*X i)
  have hD (i) : 0 ≤ D i :=
    mul_nonneg (pow_nonneg (hX i) _) (add_nonneg hτ.le (mul_nonneg hp (hX i)))
  have hz (i) (hi : D i = 0) : (X i)^(j+1) = 0 := by
    have hpos : 0 < τ+p*X i := add_pos_of_pos_of_nonneg hτ (mul_nonneg hp (hX i))
    rcases mul_eq_zero.mp hi with hs | hs
    · rw [pow_succ, hs, zero_mul]
    · exact (hpos.ne' hs).elim
  have h := ExteriorRatio.weighted_square_div w (fun i => (X i)^(j+1)) D hw hD hz
  have heD : ExteriorRatio.mean w D ≤ M^j*(τ+p*M) := by
    have hterm (i) : w i*D i = τ*(w i*(X i)^j)+p*(w i*(X i)^(j+1)) := by
      dsimp [D]
      rw [pow_succ]
      ring
    unfold ExteriorRatio.mean
    simp_rw [hterm, sum_add_distrib, ← mul_sum]
    have hl := mul_le_mul_of_nonneg_left hlower hτ.le
    unfold ExteriorRatio.mean at hm hl
    rw [hm, pow_succ]
    linarith
  have hf (i) : ((X i)^(j+1))^2/D i = (X i)^(j+2)/(τ+p*X i) := by
    by_cases hi : X i = 0
    · simp [D, hi]
    · have hden : 0 < τ+p*X i := add_pos_of_pos_of_nonneg hτ (mul_nonneg hp (hX i))
      dsimp [D]
      simp only [pow_succ (X i) j, pow_succ (X i) (j+1)]
      field_simp [hi, hden.ne', pow_ne_zero _ hi]
      ring
  simp only [hf, hm] at h
  have hpos : 0 < ExteriorRatio.mean w D := by
    unfold ExteriorRatio.mean
    apply lt_of_le_of_ne (sum_nonneg (fun i _ => mul_nonneg (hw i) (hD i)))
    intro hzero
    have hall := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hD i))).mp hzero.symm
    have hm0 : ExteriorRatio.mean w (fun i => (X i)^(j+1)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rcases mul_eq_zero.mp (hall i hi) with hw0 | hD0
      · rw [hw0, zero_mul]
      · change w i*(X i)^(j+1) = 0
        rw [hz i hD0, mul_zero]
    rw [hm] at hm0
    exact (pow_pos hM _).ne' hm0
  refine le_trans ?_ h
  have hb : 0 < τ+p*M := by positivity
  have he : (M^(j+1))^2/(M^j*(τ+p*M)) = M^(j+2)/(τ+p*M) := by
    simp only [pow_succ M j, pow_succ M (j+1)]
    field_simp [hM.ne',hb.ne',pow_ne_zero _ hM.ne']
    ring
  rw [← he]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hpos heD

theorem root_cooling {τ p x y : ℝ} {j : ℕ} (hτ : 0 < τ)
    (hj : 0 < j) (hjp : (j:ℝ) ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y^j ≤ x^j*(1-(j:ℝ)*x/(τ+p*x))) :
    y ≤ x-x^2/(τ+p*x) := by
  have hp : 1 ≤ p := (show 1 ≤ (j:ℝ) by exact_mod_cast hj).trans hjp
  have hd : 0 < τ+p*x := add_pos_of_pos_of_nonneg hτ (mul_nonneg (by linarith) hx)
  have ht : x/(τ+p*x) ≤ 1 :=
    (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg (show 0 ≤ p-1 by linarith) hx])
  have hbase : 0 ≤ 1-x/(τ+p*x) := by linarith
  have hBern := one_add_mul_sub_le_pow (show -1 ≤ 1-x/(τ+p*x) by linarith) j
  have he : x*(1-x/(τ+p*x)) = x-x^2/(τ+p*x) := by ring
  rw [← he]
  apply (pow_le_pow_iff_left₀ hy (mul_nonneg hx hbase) (Nat.ne_of_gt hj)).mp
  rw [mul_pow]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx _)
  convert hBern using 1
  ring

theorem spectral_weighted_loss {ι : Type*} [Fintype ι] (lam P : ι → ℝ)
    (horder : ∀ i k, 0 ≤ (lam i-lam k)*(P i-P k)) :
    (∑ i, lam i)*(∑ i, P i) ≤ (Fintype.card ι : ℝ)*(∑ i, lam i*P i) := by
  have hsum : 0 ≤ ∑ i, ∑ k, (lam i-lam k)*(P i-P k) :=
    sum_nonneg (fun i _ => sum_nonneg (fun k _ => horder i k))
  have hid : (∑ i, ∑ k, (lam i-lam k)*(P i-P k)) =
      2*((Fintype.card ι : ℝ)*(∑ i, lam i*P i)-(∑ i, lam i)*(∑ i, P i)) := by
    have he (i k : ι) : (lam i-lam k)*(P i-P k) =
        lam i*P i-lam i*P k-lam k*P i+lam k*P k := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      sum_const, card_univ, nsmul_eq_mul]
    have hfactor : (∑ i, lam i * ((Fintype.card ι : ℝ) * P i)) =
        (Fintype.card ι : ℝ) * ∑ i, lam i * P i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [hfactor]
    ring
  rw [hid] at hsum
  linarith

theorem cooling_after_seed {τ p B : ℝ} (hτ : 0 < τ) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (u : ℕ → ℝ) (hu : ∀ t, 0 ≤ u t) (hseed : p*u 0 ≤ B*τ)
    (hrec : ∀ t, u (t+1) ≤ u t-(u t)^2/(τ+p*u t)) (t : ℕ) (ht : 0 < t) :
    u t ≤ (1+B)*τ/t := by
  let C := (1+B)*τ
  have hC : 0 < C := mul_pos (by linarith) hτ
  have hmono : Antitone u := antitone_nat_of_succ_le (fun k =>
    (hrec k).trans (sub_le_self _ (div_nonneg (sq_nonneg _)
      (add_nonneg hτ.le (mul_nonneg hp (hu k))))))
  have hgain (k : ℕ) (hk : 0 < u (k+1)) : 1/u k+1/C ≤ 1/u (k+1) := by
    have hk' : 0 < u k := hk.trans_le (hmono (Nat.le_succ k))
    have huK := mul_le_mul_of_nonneg_left (hmono (Nat.zero_le k)) hp
    have hc : τ+p*u k ≤ C := by dsimp [C]; nlinarith only [huK,hseed]
    have hden : 0 < τ+p*u k := add_pos_of_pos_of_nonneg hτ (mul_nonneg hp (hu k))
    apply RPCholesky.reciprocal_gain hk' hk hC
    exact (hrec k).trans (sub_le_sub_left
      (div_le_div_of_nonneg_left (sq_nonneg _) hden hc) _)
  have htime (k : ℕ) : 0 < u k → (k:ℝ)/C ≤ 1/u k := by
    induction k with
    | zero => intro hx; simp [hx.le]
    | succ k ih =>
      intro hx
      have hh := ih (hx.trans_le (hmono (Nat.le_succ k)))
      rw [Nat.cast_succ, add_div]
      linarith [hgain k hx]
  by_cases hh : 0 < u t
  · have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    change u t ≤ C/(t:ℝ)
    exact (le_div_iff₀ ht').mpr
      (by simpa only [one_mul, mul_comm] using (div_le_div_iff₀ hC hh).mp (htime t hh))
  · have hright : 0 ≤ C/(t:ℝ) := by positivity
    exact (le_of_not_gt hh).trans hright

end RPCholesky.ExteriorMomentCooling
#print axioms RPCholesky.ExteriorMomentCooling.affine_moment
#print axioms RPCholesky.ExteriorMomentCooling.log_tangent
#print axioms RPCholesky.ExteriorMomentCooling.moment_loss
#print axioms RPCholesky.ExteriorMomentCooling.root_cooling
#print axioms RPCholesky.ExteriorMomentCooling.spectral_weighted_loss
#print axioms RPCholesky.ExteriorMomentCooling.cooling_after_seed
