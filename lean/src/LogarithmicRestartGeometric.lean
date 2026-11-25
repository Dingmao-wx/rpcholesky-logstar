import LogarithmicRestart

/-! A geometric head can have an equal increment in every logarithmic
suffix interval. This tests the deterministic spectral envelope. -/

namespace RPCholesky.LogarithmicRestart

noncomputable def geometricHead (ρ : ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => (ρ-1)*ρ^n :: geometricHead ρ n

theorem geometricHead_length (ρ : ℝ) (r : ℕ) :
    (geometricHead ρ r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [geometricHead, ih]

theorem geometricHead_sum (ρ : ℝ) (r : ℕ) :
    1+(geometricHead ρ r).sum = ρ^r := by
  induction r with
  | zero => simp [geometricHead]
  | succ r ih =>
    simp only [geometricHead, List.sum_cons, pow_succ]
    linarith only [ih, show (ρ-1)*ρ^r+ρ^r=ρ^r*ρ by ring]

theorem geometricHead_nonneg {ρ : ℝ} (hρ : 1 ≤ ρ) (r : ℕ) :
    ∀ x ∈ geometricHead ρ r, 0 ≤ x := by
  induction r with
  | zero => simp [geometricHead]
  | succ r ih =>
    intro x hx
    rw [geometricHead, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact mul_nonneg (sub_nonneg.mpr hρ) (pow_nonneg (by linarith) _)
    · exact ih x hx

theorem geometricHead_ratio_product {ρ : ℝ} (hρ : 0 < ρ) (r : ℕ) :
    (shiftedRatios 1 0 (geometricHead ρ r)).prod = (1-ρ⁻¹)^r := by
  induction r with
  | zero => simp [geometricHead, shiftedRatios]
  | succ r ih =>
    simp only [geometricHead, shiftedRatios, List.prod_cons, add_zero, ih, pow_succ]
    have he : 1+(((ρ-1)*ρ^r)::geometricHead ρ r).sum = ρ^(r+1) :=
      geometricHead_sum ρ (r+1)
    rw [he, pow_succ]
    have hpow : ρ^r ≠ 0 := pow_ne_zero _ hρ.ne'
    field_simp [hρ.ne', hpow]
    ring

private theorem geometricHead_bounds {ρ : ℝ} (hρ : 1 ≤ ρ) (r : ℕ) :
    ∀ x ∈ geometricHead ρ r, ρ-1 ≤ x ∧ x ≤ (ρ-1)*ρ^r := by
  have h := sub_nonneg.mpr hρ
  induction r with
  | zero => simp [geometricHead]
  | succ r ih =>
    intro x hx
    have hp : ρ^r ≤ ρ^(r+1) := pow_le_pow_right₀ hρ (Nat.le_succ r)
    rw [geometricHead, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨le_mul_of_one_le_right h (one_le_pow₀ hρ),
        mul_le_mul_of_nonneg_left hp h⟩
    · exact ⟨(ih _ hx).1, (ih _ hx).2.trans (mul_le_mul_of_nonneg_left hp h)⟩

private theorem geometricHead_decreasing {ρ : ℝ} (hρ : 1 ≤ ρ) (r : ℕ) :
    (geometricHead ρ r).Pairwise (fun x y => y ≤ x) := by
  induction r with
  | zero => simp [geometricHead]
  | succ r ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun x hx => (geometricHead_bounds hρ r x hx).2, ih⟩

theorem logarithmic_geometric_head (r : ℕ) (hr : 0 < r) :
    ∃ a : List ℝ, a.length = r ∧ a.sum = (r:ℝ) ∧ (∀ x ∈ a, 0 ≤ x) ∧
      a.Pairwise (fun x y => y ≤ x) ∧ (∀ y ∈ a, Real.log (1+(r:ℝ))/(r:ℝ) ≤ y) ∧
      (Real.log (1+(r:ℝ))/(2*(r:ℝ)))^r ≤
      (shiftedRatios 1 0 a).prod := by
  let x := Real.log (1+(r:ℝ))/(r:ℝ)
  let ρ := Real.exp x
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg (by linarith)) hr'.le
  have hx' : x ≤ 1 := by
    apply (div_le_one₀ hr').mpr
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+(r:ℝ))
    linarith
  refine ⟨geometricHead ρ r, geometricHead_length ρ r, ?_,
    geometricHead_nonneg (Real.one_le_exp hx) r,
    geometricHead_decreasing (Real.one_le_exp hx) r, ?_, ?_⟩
  · have hh := geometricHead_sum ρ r
    have he : ρ^r = 1+(r:ℝ) := by
      dsimp [ρ,x]
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hr'.ne', Real.exp_log (by linarith)]
    rw [he] at hh
    linarith
  · intro y hy
    exact (by linarith [Real.add_one_le_exp x] : x ≤ ρ-1).trans
      (geometricHead_bounds (Real.one_le_exp hx) r y hy).1
  · rw [geometricHead_ratio_product (Real.exp_pos _) r]
    have hlow : x/2 ≤ 1-ρ⁻¹ := by
      have h₀ : 1+x ≤ ρ := by dsimp [ρ]; linarith [Real.add_one_le_exp x]
      have h₁ : ρ⁻¹ ≤ (1+x)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos x) (by positivity : 0 < 1+x)).mpr h₀
      have h₂ : x/2 ≤ 1-(1+x)⁻¹ := by
        have he : 1-(1+x)⁻¹ = x/(1+x) := by field_simp
        rw [he]
        exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
      linarith
    have hEq : Real.log (1+(r:ℝ))/(2*(r:ℝ)) = x/2 := by dsimp [x]; ring
    rw [hEq]
    exact pow_le_pow_left₀ (by positivity) hlow _

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.geometricHead_ratio_product
#print axioms RPCholesky.LogarithmicRestart.logarithmic_geometric_head
