import LogarithmicRestartRelative

/-! Scaling all feature rows by a nonzero real scalar preserves every
coordinate probability and scales the expected residual trace quadratically. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

private theorem reject_scale (c : 𝕜) (hc : c ≠ 0) (p x : V) :
    reject (𝕜 := 𝕜) (c • p) (c • x) = c • reject (𝕜 := 𝕜) p x := by
  simp only [reject_apply, inner_smul_left, inner_smul_right, smul_sub, smul_smul, RCLike.star_def]
  have hc' : star c ≠ 0 := by simpa using hc
  have hratio : (c * (star c * ⟪p, x⟫_𝕜)) / (c * (star c * ⟪p, p⟫_𝕜)) =
      ⟪p, x⟫_𝕜 / ⟪p, p⟫_𝕜 := by
    rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hc hc')]
  simp only [← RCLike.star_def, mul_div_assoc, hratio]
  ring_nf

omit [DecidableEq ι] in
theorem trace_scale (c : 𝕜) (f : ι → V) :
    trace (fun i => c • f i) = ‖c‖^2 * trace f := by
  unfold trace
  simp only [norm_smul, mul_pow, mul_sum]

omit [DecidableEq ι] in
theorem expectedTrace_scale (c : 𝕜) (hc : c ≠ 0) (f : ι → V) (k : ℕ) :
    expectedTrace (𝕜 := 𝕜) (fun i => c • f i) k = ‖c‖^2 * expectedTrace (𝕜 := 𝕜) f k := by
  induction k generalizing f with
  | zero => exact trace_scale c f
  | succ k ih =>
    rw [expectedTrace, expectedTrace, mul_sum]
    apply sum_congr rfl
    intro j _
    have h := funext (fun i => reject_scale c hc (f j) (f i))
    change advance (𝕜 := 𝕜) (fun i => c • f i) j = (fun i => c • advance (𝕜 := 𝕜) f j i) at h
    rw [h, ih, trace_scale, norm_smul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))]
    ring

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.expectedTrace_scale