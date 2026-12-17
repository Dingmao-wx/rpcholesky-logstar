import OversamplingMarkedMinor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gram representation of the genuine coordinate pivot process.
One common feature space accommodates signal coordinates and the private
unit coordinates that represent the flat noise baseline. -/

namespace RPCholesky.Oversampling.GramPath

open scoped InnerProductSpace BigOperators
open Finset

variable {𝕜 V ι : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

noncomputable def reject (p : V) : V →ₗ[𝕜] V where
  toFun x := x - (⟪p,x⟫_𝕜 / ⟪p,p⟫_𝕜) • p
  map_add' x y := by
    rw [inner_add_right, add_div, add_smul]
    abel
  map_smul' a x := by
    simp only [inner_smul_right, mul_div_assoc, RingHom.id_apply, smul_sub, smul_smul]

theorem reject_apply (p x : V) :
    reject (𝕜 := 𝕜) p x = x - (⟪p,x⟫_𝕜 / ⟪p,p⟫_𝕜) • p := rfl

theorem reject_self (p : V) : reject (𝕜 := 𝕜) p p = 0 := by
  by_cases hp : p=0
  · simp [hp, reject_apply (𝕜 := 𝕜)]
  · rw [reject_apply, div_self ((inner_self_ne_zero).mpr hp), one_smul, sub_self]

theorem inner_reject_self (p x : V) : ⟪p,reject (𝕜 := 𝕜) p x⟫_𝕜 = 0 := by
  by_cases hp : p=0
  · simp [hp]
  · rw [reject_apply, inner_sub_right, inner_smul_right,
      div_mul_cancel₀ _ ((inner_self_ne_zero).mpr hp), sub_self]

theorem inner_reject (p x y : V) :
    ⟪reject (𝕜 := 𝕜) p x,reject (𝕜 := 𝕜) p y⟫_𝕜 =
      ⟪x,y⟫_𝕜 - ⟪x,p⟫_𝕜 * ⟪p,y⟫_𝕜 / ⟪p,p⟫_𝕜 := by
  have he : ⟪reject (𝕜 := 𝕜) p x,reject (𝕜 := 𝕜) p y⟫_𝕜=⟪x,reject (𝕜 := 𝕜) p y⟫_𝕜 := by
    conv_lhs => rw [reject_apply (𝕜 := 𝕜)]
    simp [inner_sub_left, inner_smul_left, inner_reject_self (𝕜 := 𝕜)]
  rw [he, reject_apply, inner_sub_right, inner_smul_right]
  ring

theorem norm_reject_le (p x : V) : ‖reject (𝕜 := 𝕜) p x‖≤‖x‖ := by
  let c := ⟪p,x⟫_𝕜 / ⟪p,p⟫_𝕜
  have he : c • p + reject (𝕜 := 𝕜) p x=x := by simp [c, reject_apply (𝕜 := 𝕜)]
  have ho : ⟪c • p,reject (𝕜 := 𝕜) p x⟫_𝕜=0 := by
    rw [inner_smul_left, inner_reject_self, mul_zero]
  have h := norm_add_sq (𝕜 := 𝕜) (c • p) (reject (𝕜 := 𝕜) p x)
  rw [he, ho, map_zero] at h
  nlinarith [norm_nonneg (reject (𝕜 := 𝕜) p x), norm_nonneg x, sq_nonneg ‖c • p‖]

noncomputable def advance (f : ι → V) (j : ι) : ι → V :=
  fun i => reject (𝕜 := 𝕜) (f j) (f i)

noncomputable def projector : (ι → V) → List ι → V →ₗ[𝕜] V
  | _, [] => LinearMap.id
  | f, j::rest => (projector (advance (𝕜 := 𝕜) f j) rest).comp (reject (𝕜 := 𝕜) (f j))

noncomputable def residual (f : ι → V) (path : List ι) : ι → V :=
  fun i => projector (𝕜 := 𝕜) f path (f i)

theorem residual_cons (f : ι → V) (j : ι) (rest : List ι) :
    residual (𝕜 := 𝕜) f (j::rest)=residual (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) rest := rfl

theorem residual_snoc (f : ι → V) (path : List ι) (j : ι) :
    residual (𝕜 := 𝕜) f (path++[j])=advance (𝕜 := 𝕜) (residual (𝕜 := 𝕜) f path) j := by
  induction path generalizing f with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, residual_cons]
    exact ih (advance (𝕜 := 𝕜) f i)

theorem projector_contracts (f : ι → V) (path : List ι) (x : V) :
    ‖projector (𝕜 := 𝕜) f path x‖≤‖x‖ := by
  induction path generalizing f x with
  | nil => exact le_rfl
  | cons j rest ih =>
    exact (ih (advance (𝕜 := 𝕜) f j) (reject (𝕜 := 𝕜) (f j) x)).trans (norm_reject_le (𝕜 := 𝕜) _ _)

theorem projector_annihilates (f : ι → V) (path : List ι) {i : ι} (hi : i∈path) :
    projector (𝕜 := 𝕜) f path (f i)=0 := by
  induction path generalizing f with
  | nil => simp at hi
  | cons j rest ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst i
      simp [projector, reject_self (𝕜 := 𝕜)]
    · exact ih (advance (𝕜 := 𝕜) f j) h

theorem projector_preserves_private {i : ι} (ℓ : V →ₗ[𝕜] 𝕜) (f : ι → V)
    (path : List ι) (hn : i∉path) (hZero : ∀ j, j∈path → ℓ (f j)=0)
    (x : V) : ℓ (projector (𝕜 := 𝕜) f path x)=ℓ x := by
  induction path generalizing f x with
  | nil => rfl
  | cons j rest ih =>
    have hj : ℓ (f j)=0 := hZero _ (by simp)
    have hreject (y : V) : ℓ (reject (𝕜 := 𝕜) (f j) y)=ℓ y := by
      rw [reject_apply, map_sub, map_smul, hj, smul_zero, sub_zero]
    have htail : ∀ k, k∈rest → ℓ (advance (𝕜 := 𝕜) f j k)=0 := by
      intro k hk
      unfold advance
      rw [hreject]
      exact hZero _ (List.mem_cons_of_mem _ hk)
    change ℓ (projector (advance (𝕜 := 𝕜) f j) rest (reject (𝕜 := 𝕜) (f j) x))=ℓ x
    rw [ih (advance (𝕜 := 𝕜) f j) (by simpa using fun hk => hn (List.mem_cons_of_mem j hk)) htail]
    exact hreject x

theorem unselected_pivot_nonzero {i : ι} (ℓ : V →ₗ[𝕜] 𝕜) (f : ι → V)
    (path : List ι) (hn : i∉path) (hOne : ℓ (f i)=1)
    (hZero : ∀ j, j≠i → ℓ (f j)=0) : residual (𝕜 := 𝕜) f path i≠0 := by
  have hh := projector_preserves_private ℓ f path hn
    (fun j hj => hZero j (by intro he; subst j; exact hn hj)) (f i)
  rw [hOne] at hh
  intro he
  change projector (𝕜 := 𝕜) f path (f i)=0 at he
  rw [he,map_zero] at hh
  exact zero_ne_one hh

noncomputable def gram (f : ι → V) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => ⟪f i, f j⟫_𝕜

theorem gram_is_original_step (f : ι → V) (j i k : ι) :
    gram (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) i k =
      gram (𝕜 := 𝕜) f i k - gram (𝕜 := 𝕜) f i j * gram (𝕜 := 𝕜) f j k / gram (𝕜 := 𝕜) f j j := by
  exact inner_reject (𝕜 := 𝕜) (f j) (f i) (f k)

variable [DecidableEq ι] [Fintype ι]

noncomputable def trace (f : ι → V) : ℝ := ∑ i, ‖f i‖^2

omit [DecidableEq ι] in theorem trace_nonneg (f : ι → V) : 0≤trace f := sum_nonneg fun _ _ => sq_nonneg _
omit [DecidableEq ι] in theorem trace_advance_le (f : ι → V) (j : ι) : trace (advance (𝕜 := 𝕜) f j)≤trace f := by
  apply sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_reject_le (𝕜 := 𝕜) _ _) _

/-- Trace is bounded by the squared errors of any predictors using the
selected rows. This is the finite variational bound for the trace denominators. -/
theorem trace_le_predictor (f : ι → V) (path : List ι) (L : ι → ι → 𝕜) :
    trace (residual (𝕜 := 𝕜) f path) ≤
      ∑ i ∈ univ \ path.toFinset, ‖f i-∑ j ∈ path.toFinset, L i j • f j‖^2 := by
  unfold trace
  have hs : (∑ i ∈ path.toFinset, ‖residual (𝕜 := 𝕜) f path i‖^2)=0 := by
    apply sum_eq_zero
    intro i hi
    unfold residual
    rw [projector_annihilates (𝕜 := 𝕜) f path (List.mem_toFinset.mp hi)]
    simp
  rw [← sum_sdiff (subset_univ path.toFinset), hs, add_zero]
  apply sum_le_sum
  intro i _
  have he : projector (𝕜 := 𝕜) f path (f i-∑ j ∈ path.toFinset, L i j • f j)=residual (𝕜 := 𝕜) f path i := by
    rw [map_sub, map_sum]
    have hz : (∑ j ∈ path.toFinset, projector (𝕜 := 𝕜) f path (L i j • f j))=0 := by
      apply sum_eq_zero
      intro j hj
      rw [map_smul, projector_annihilates (𝕜 := 𝕜) f path (List.mem_toFinset.mp hj), smul_zero]
    rw [hz,sub_zero]
    rfl
  rw [← he]
  exact pow_le_pow_left₀ (norm_nonneg _) (projector_contracts (𝕜 := 𝕜) _ _ _) _

/-- Actual pivot probabilities and their induced expected residual trace.
At zero residual the remaining value is zero. -/
noncomputable def expectedTrace : (ι → V) → ℕ → ℝ
  | f, 0 => trace f
  | f, k+1 => ∑ j, (‖f j‖^2/trace f)*expectedTrace (advance (𝕜 := 𝕜) f j) k

omit [DecidableEq ι] in
theorem expectedTrace_nonneg (f : ι → V) (k : ℕ) : 0≤expectedTrace (𝕜 := 𝕜) f k := by
  induction k generalizing f with
  | zero => exact trace_nonneg _
  | succ k ih =>
    apply sum_nonneg
    intro j _
    exact mul_nonneg (div_nonneg (sq_nonneg _) (trace_nonneg _)) (ih _)

noncomputable def pathProbability : (ι → V) → List ι → ℝ
  | _, [] => 1
  | f, j::rest => (‖f j‖^2/trace f)*pathProbability (advance (𝕜 := 𝕜) f j) rest

omit [DecidableEq ι] in
theorem expectedTrace_ge_path (f : ι → V) (path : List ι) :
    pathProbability (𝕜 := 𝕜) f path*trace (residual (𝕜 := 𝕜) f path)≤expectedTrace (𝕜 := 𝕜) f path.length := by
  induction path generalizing f with
  | nil => change 1 * trace f ≤ trace f
           rw [one_mul]
  | cons j path ih =>
    rw [pathProbability, residual_cons, mul_assoc, List.length_cons, expectedTrace]
    exact (mul_le_mul_of_nonneg_left (ih (advance (𝕜 := 𝕜) f j))
      (div_nonneg (sq_nonneg _) (trace_nonneg _))).trans
      (single_le_sum (fun i _ => mul_nonneg (div_nonneg (sq_nonneg ‖f i‖) (trace_nonneg f))
        (expectedTrace_nonneg (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f i) path.length)) (mem_univ j))

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.gram_is_original_step
#print axioms RPCholesky.Oversampling.GramPath.unselected_pivot_nonzero
#print axioms RPCholesky.Oversampling.GramPath.trace_le_predictor
#print axioms RPCholesky.Oversampling.GramPath.expectedTrace_ge_path
