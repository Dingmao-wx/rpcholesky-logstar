import OversamplingPathLower

/-! Trace bounds for column-scaled signals and fixed linear predictors. -/

namespace RPCholesky.Oversampling.GramPath

open Finset Matrix
open scoped BigOperators

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [DecidableEq ι] [Fintype ι] [Fintype κ]

def featureCoord (a : ι ⊕ κ) : EuclideanSpace 𝕜 (ι ⊕ κ) →ₗ[𝕜] 𝕜 where
  toFun v := v a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def scaleColumns (Y : Matrix ι κ 𝕜) (s : κ → ℝ) : Matrix ι κ 𝕜 :=
  Matrix.of fun i a => (s a : 𝕜) * Y i a

noncomputable def noiseEnergy (path : List ι) (L : ι → ι → 𝕜) : ℝ :=
  ∑ i ∈ univ \ path.toFinset, ∑ j : ι,
    ‖(if j = i then (1 : 𝕜) else 0) - ∑ k ∈ path.toFinset,
      L i k * (if j = k then (1 : 𝕜) else 0)‖ ^ 2

noncomputable def signalEnergy (Y : Matrix ι κ 𝕜) (path : List ι) (L : ι → ι → 𝕜)
    (a : κ) : ℝ :=
  ∑ i ∈ univ \ path.toFinset,
    ‖star (Y i a) - ∑ j ∈ path.toFinset, L i j * star (Y j a)‖ ^ 2

theorem noiseEnergy_nonneg (path : List ι) (L : ι → ι → 𝕜) : 0 ≤ noiseEnergy path L :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype κ] in theorem signalEnergy_nonneg (Y : Matrix ι κ 𝕜) (path : List ι) (L : ι → ι → 𝕜)
    (a : κ) : 0 ≤ signalEnergy Y path L a :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Coefficients depend on the unscaled signal only. Exact interpolation of
a column removes its contribution at every value of the scale. -/
theorem scaled_trace_le (Y : Matrix ι κ 𝕜) (s : κ → ℝ) (path : List ι) (L : ι → ι → 𝕜) :
    trace (residual (𝕜 := 𝕜) (flatRows (scaleColumns Y s)) path) ≤
      noiseEnergy path L + ∑ a, (s a)^2 * signalEnergy Y path L a := by
  apply (trace_le_predictor _ path L).trans
  let f := flatRows (scaleColumns Y s)
  let S := path.toFinset
  change (∑ i ∈ univ \ S, ‖f i - ∑ j ∈ S, L i j • f j‖^2) ≤ _
  have coord (i : ι) (a : ι ⊕ κ) :
      (f i - ∑ j ∈ S, L i j • f j) a =
        f i a - ∑ j ∈ S, L i j * f j a := by
    change featureCoord a (f i - ∑ j ∈ S, L i j • f j) = _
    simp only [map_sub, map_sum, map_smul]
    rfl
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, coord, sum_add_distrib]
  unfold noiseEnergy signalEnergy
  change _ ≤ _ + ∑ a, (s a)^2 * _
  apply le_of_eq
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have h (j : ι) : f j (Sum.inr a) = (s a : 𝕜) * star (Y j a) := by
    change star ((s a : 𝕜) * Y j a) = _
    rw [StarMul.star_mul, mul_comm, RCLike.star_def, RCLike.conj_ofReal]
  simp only [h, ← mul_left_comm (s a : 𝕜), ← mul_sum, ← mul_sub, norm_mul,
    mul_pow, RCLike.norm_ofReal, sq_abs]
  rfl

variable {r : ℕ}

noncomputable def powerScaled (Y : Matrix ι (Fin r) 𝕜) (t : ℝ) : Matrix ι (Fin r) 𝕜 :=
  scaleColumns Y fun a => t^(r-a.val)

/-- Cancelling the first columns bounds every subsequent scale by one further
factor of t². This estimate uses finite amplitudes. -/
theorem power_scaled_trace_le (Y : Matrix ι (Fin r) 𝕜) (path : List ι)
    (L : ι → ι → 𝕜) (a : Fin r) (t : ℝ) (ht : 1 ≤ t)
    (hleading : ∀ b : Fin r, b.val < a.val → signalEnergy Y path L b = 0) :
    trace (residual (𝕜 := 𝕜) (flatRows (powerScaled Y t)) path) ≤
      t^(2*(r-a.val)) * signalEnergy Y path L a +
      t^(2*(r-a.val)-2) * (noiseEnergy path L + ∑ b, signalEnergy Y path L b) := by
  unfold powerScaled
  refine (scaled_trace_le Y _ path L).trans ?_
  let E := signalEnergy Y path L
  let N := noiseEnergy path L
  let d := 2*(r-a.val)
  change N + (∑ b, (t^(r-b.val))^2 * E b) ≤ t^d*E a + t^(d-2)*(N + ∑ b, E b)
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have hlo : 1 ≤ t^(d-2) := one_le_pow₀ ht
  have htail : (∑ b ∈ univ.erase a, (t^(r-b.val))^2 * E b) ≤ t^(d-2)*(∑ b, E b) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ b ∈ univ.erase a, t^(d-2)*E b := by
        apply sum_le_sum
        intro b hb
        by_cases h : b.val < a.val
        · change (t^(r-b.val))^2 * signalEnergy Y path L b ≤
            t^(d-2)*signalEnergy Y path L b
          rw [hleading b h, mul_zero, mul_zero]
        · have hbne := (mem_erase.mp hb).1
          have hne : b.val ≠ a.val := fun h => hbne (Fin.ext h)
          have hpow : (r-b.val)*2 ≤ d-2 := by dsimp [d]; omega
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hpow)
            (signalEnergy_nonneg Y path L b)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun b _ _ =>
        mul_nonneg (pow_nonneg ht0 _) (signalEnergy_nonneg Y path L b)
  have hnoise : N ≤ t^(d-2)*N := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hlo (noiseEnergy_nonneg path L)
  rw [← sum_erase_add _ _ (mem_univ a), ← pow_mul, mul_comm (r-a.val) 2, mul_add]
  linarith

/-- A common finite amplitude works for every member of a finite family of
prefixes. Each budget is relative to its own positive leading bound. -/
theorem exists_common_amplitude {β : Type*} [Fintype β]
    (Y : Matrix ι (Fin r) 𝕜) (path : β → List ι) (L : β → ι → ι → 𝕜)
    (a : β → Fin r) (C : β → ℝ) (hC : ∀ b, 0 < C b) {η : ℝ} (hη : 0 < η)
    (hleading : ∀ b (j : Fin r), j.val < (a b).val → signalEnergy Y (path b) (L b) j = 0)
    (hbound : ∀ b, signalEnergy Y (path b) (L b) (a b) ≤ C b) :
    ∃ t : ℝ, 1 ≤ t ∧ ∀ b,
      trace (residual (𝕜 := 𝕜) (flatRows (powerScaled Y t)) (path b)) ≤
        t^(2*(r-(a b).val)) * ((1+η)*C b) := by
  let cost (b : β) := noiseEnergy (path b) (L b) + ∑ j, signalEnergy Y (path b) (L b) j
  let M := ∑ b, cost b / C b
  have hc (b : β) : 0 ≤ cost b :=
    add_nonneg (noiseEnergy_nonneg _ _) (sum_nonneg fun j _ => signalEnergy_nonneg _ _ _ j)
  have hM : 0 ≤ M := sum_nonneg fun b _ => div_nonneg (hc b) (hC b).le
  let t := 1+M/η
  have ht : 1 ≤ t := by dsimp [t]; linarith [div_nonneg hM hη.le]
  refine ⟨t, ht, fun b => ?_⟩
  have hcost : cost b / C b ≤ M :=
    single_le_sum (fun j _ => div_nonneg (hc j) (hC j).le) (mem_univ b)
  have hMle : M ≤ t^2 * η := by
    have h₁ : M ≤ t * η := by
      dsimp [t]
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
      linarith
    have h₂ : t ≤ t^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ hη.le)
  have hcost' : cost b ≤ t^2*(η*C b) := by
    rw [← mul_assoc]
    exact (div_le_iff₀ (hC b)).mp (hcost.trans hMle)
  let d := 2*(r-(a b).val)
  have hd : d-2+2=d := by have := (a b).isLt; dsimp [d]; omega
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  refine (power_scaled_trace_le Y _ _ _ _ ht (hleading b)).trans ?_
  change t^d * signalEnergy Y (path b) (L b) (a b) + t^(d-2)*cost b ≤ t^d*((1+η)*C b)
  calc
    _ ≤ t^d*C b + t^(d-2)*(t^2*(η*C b)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hbound b) (pow_nonneg ht0 _))
        (mul_le_mul_of_nonneg_left hcost' (pow_nonneg ht0 _))
    _ = _ := by rw [← mul_assoc (t^(d-2)), ← pow_add, hd]; ring

omit [Fintype κ] in
/-- At an unselected row the private coordinate has coefficient one, and
the private coordinates of the predictor contribute their squared norms. -/
theorem noiseEnergy_eq (path : List ι) (L : ι → ι → 𝕜) :
    noiseEnergy path L = ∑ i ∈ univ \ path.toFinset, (1 + ∑ j ∈ path.toFinset, ‖L i j‖^2) := by
  unfold noiseEnergy
  apply sum_congr rfl
  intro i hi
  let S := path.toFinset
  have hiS : i ∉ S := (mem_sdiff.mp hi).2
  have h (j : ι) : (∑ k ∈ S, L i k * (if j = k then (1 : 𝕜) else 0)) =
      if j ∈ S then L i j else 0 := by
    by_cases hj : j ∈ S
    · rw [if_pos hj, sum_eq_single_of_mem j hj]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
    · rw [if_neg hj]
      apply sum_eq_zero
      intro b hb
      have hne : j ≠ b := fun h => hj (h ▸ hb)
      simp [hne]
  change (∑ j : ι, ‖(if j = i then (1 : 𝕜) else 0) -
    ∑ k ∈ S, L i k * (if j = k then (1 : 𝕜) else 0)‖^2) =
       1 + ∑ j ∈ S, ‖L i j‖^2
  have he (j : ι) :
      ‖(if j = i then (1 : 𝕜) else 0) - (if j ∈ S then L i j else 0)‖^2 =
        (if j = i then (1:ℝ) else 0) + (if j ∈ S then ‖L i j‖^2 else 0) := by
    by_cases hji : j = i
    · subst j
      simp [hiS]
    · by_cases hjs : j ∈ S <;> simp [hji, hjs]
  simp only [h, he, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  congr 1
  rw [← sum_filter]
  congr 1
  ext j
  simp

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.scaled_trace_le

#print axioms RPCholesky.Oversampling.GramPath.power_scaled_trace_le

#print axioms RPCholesky.Oversampling.GramPath.exists_common_amplitude

#print axioms RPCholesky.Oversampling.GramPath.noiseEnergy_eq
