import OversamplingTraceTransfer

/-! The column scales cancel in the finite-amplitude path bound. -/

namespace RPCholesky.Oversampling.GramPath

open Finset Matrix
open scoped BigOperators

variable {𝕜 ι V : Type*} [RCLike 𝕜] [DecidableEq ι] [Fintype ι]
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

omit [DecidableEq ι] in
theorem trace_residual_le (f : ι → V) (path : List ι) :
    trace (residual (𝕜 := 𝕜) f path) ≤ trace f := by
  induction path generalizing f with
  | nil => exact le_rfl
  | cons j rest ih =>
    rw [residual_cons]
    exact (ih (advance (𝕜 := 𝕜) f j)).trans (trace_advance_le (𝕜 := 𝕜) f j)

omit [DecidableEq ι] in
theorem trace_prefix_antitone (f : ι → V) (path : List ι) {a b : ℕ} (h : a ≤ b) :
    trace (residual (𝕜 := 𝕜) f (path.take b)) ≤
      trace (residual (𝕜 := 𝕜) f (path.take a)) := by
  induction path generalizing a b f with
  | nil => simp
  | cons j rest ih =>
    cases a with
    | zero => exact trace_residual_le (𝕜 := 𝕜) f _
    | succ a =>
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      simp only [List.take_succ_cons, residual_cons]
      exact ih (advance (𝕜 := 𝕜) f j) (by omega)

variable {r : ℕ}

theorem powerScaled_marked_minor (Y : Matrix ι (Fin r) 𝕜) (D : Finset ι)
    (e : Fin r ≃ ↑D) (hY : ∀ i a, Y (e i).val a = if a = i then 1 else 0)
    (t : ℝ) :
    RCLike.re (minor (𝕜 := 𝕜) (flatRows (powerScaled Y t)) D) =
      ∏ j : Fin r, t^(2*(r-j.val)) := by
  rw [minor, flatRows_signal]
  let X := powerScaled Y t
  let A := (X * Xᴴ).submatrix (fun x : ↑D => x.val) (fun x : ↑D => x.val)
  change RCLike.re A.det = _
  rw [← Matrix.det_submatrix_equiv_self e A]
  have hX (i a : Fin r) : X (e i).val a = if a = i then ((t^(r-i.val) : ℝ) : 𝕜) else 0 := by
    change ((t^(r-a.val) : ℝ) : 𝕜) * Y (e i).val a = _
    rw [hY]
    split_ifs with h <;> simp [h]
  have he : A.submatrix e e =
      diagonal (fun j : Fin r => ((t^(2*(r-j.val)) : ℝ) : 𝕜)) := by
    ext i j
    simp only [A, submatrix_apply, mul_apply, conjTranspose_apply, hX]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst j
        simp [diagonal_apply, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← pow_add,
          show r-i.val+(r-i.val)=2*(r-i.val) by omega]
      · simp [diagonal_apply, hij]
    · intro b _ hb
      simp [hb]
    · simp
  rw [he, det_diagonal, ← RCLike.ofReal_prod, RCLike.ofReal_re]

/-- Assemble a finite-amplitude matrix lower bound from leading-column
predictors, one exact signal interpolation per path, and distinct histories. -/
theorem exists_expectedTrace_from_predictors {β : Type*} [Fintype β] (s : ℕ)
    (Y : Matrix ι (Fin r) 𝕜) (D : Finset ι) (e : Fin r ≃ ↑D)
    (hY : ∀ i a, Y (e i).val a = if a = i then 1 else 0)
    (p : β ↪ (Fin (r+s) → ι)) (i : β → ι)
    (hnodup : ∀ b, (List.ofFn (p b)).Nodup)
    (hi : ∀ b, i b ∉ List.ofFn (p b))
    (hD : ∀ b, i b ∈ D ∧ D \ {i b} ⊆ (List.ofFn (p b)).toFinset)
    (L : β → Fin r → ι → ι → 𝕜) (C : β → Fin r → ℝ) (hC : ∀ b j, 0 < C b j)
    (hleading : ∀ b (j a : Fin r), a.val < j.val →
      signalEnergy Y ((List.ofFn (p b)).take j.val) (L b j) a = 0)
    (hbound : ∀ b (j : Fin r), signalEnergy Y ((List.ofFn (p b)).take j.val) (L b j) j ≤ C b j)
    (closing : β → ι → ι → 𝕜) {B η : ℝ} (hη : 0 < η)
    (hfit : ∀ b (a : Fin r), signalEnergy Y ((List.ofFn (p b)).take r) (closing b) a = 0)
    (hnoise : ∀ b, noiseEnergy ((List.ofFn (p b)).take r) (closing b) ≤ B) :
    ∃ t : ℝ, 1 ≤ t ∧
      (∑ b, 1 / (((1+η)^r * ∏ j, C b j) * B^s)) ≤
        expectedTrace (𝕜 := 𝕜) (flatRows (powerScaled Y t)) (r+s) := by
  classical
  let path (b : β) := List.ofFn (p b)
  obtain ⟨t, ht, hp⟩ := exists_common_amplitude Y
    (fun z : β × Fin r => (path z.1).take z.2.val)
    (fun z => L z.1 z.2) Prod.snd (fun z => C z.1 z.2)
    (fun z => hC z.1 z.2) hη (fun z => hleading z.1 z.2) (fun z => hbound z.1 z.2)
  let X := powerScaled Y t
  let cap (b : β) (j : Fin (r+s)) :=
    if h : j.val < r then t^(2*(r-j.val))*((1+η)*C b ⟨j.val,h⟩) else B
  have hcap (b : β) (j : Fin (r+s)) :
      trace (residual (𝕜 := 𝕜) (flatRows X) ((path b).take j.val)) ≤ cap b j := by
    unfold cap
    split_ifs with h
    · exact hp (b, ⟨j.val,h⟩)
    · apply (trace_prefix_antitone (𝕜 := 𝕜) _ _ (Nat.le_of_not_lt h)).trans
      have hh := scaled_trace_le Y (fun j => t^(r-j.val)) ((path b).take r) (closing b)
      dsimp only [path] at hh
      simp only [hfit, mul_zero, sum_const_zero, add_zero] at hh
      exact hh.trans (hnoise b)
  have hprod (b : β) :
      (∏ j, cap b j) =
        (∏ j : Fin r, t^(2*(r-j.val))) * (((1+η)^r * ∏ j, C b j) * B^s) := by
    rw [Fin.prod_univ_add]
    have ha (j : Fin r) : cap b (Fin.castAdd s j) =
        t^(2*(r-j.val))*((1+η)*C b j) := by
      simp [cap, j.isLt]
    have hb (j : Fin s) : cap b (Fin.natAdd r j) = B := by
      simp [cap]
    simp only [ha, hb, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    ring
  refine ⟨t, ht, ?_⟩
  have hmain := expectedTrace_ge_marked_family X (r+s) p D i cap hnodup hi hD hcap
  simp only [hprod, X, powerScaled_marked_minor Y D e hY] at hmain
  have hs : 0 < ∏ j : Fin r, t^(2*(r-j.val)) := by
    apply prod_pos
    intro j _
    exact pow_pos (lt_of_lt_of_le zero_lt_one ht) _
  convert hmain using 1
  apply sum_congr rfl
  intro b _
  symm
  simpa only [mul_one] using
    (mul_div_mul_left (1:ℝ) (((1+η)^r * ∏ j, C b j) * B^s) hs.ne')

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.powerScaled_marked_minor
#print axioms RPCholesky.Oversampling.GramPath.exists_expectedTrace_from_predictors
