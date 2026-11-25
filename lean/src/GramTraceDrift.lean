import OversamplingGramPath

/-! Exact first-moment trace drift for the Hermitian Gram process. -/

namespace RPCholesky.Oversampling.GramPath

open Finset
open scoped BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι]

theorem norm_sq_reject (p x : V) :
    ‖reject (𝕜 := 𝕜) p x‖^2 =
      ‖x‖^2 - ‖⟪p,x⟫_𝕜‖^2/‖p‖^2 := by
  have he := congrArg (RCLike.re : 𝕜 → ℝ) (inner_reject (𝕜 := 𝕜) p x x)
  have hterm :
      ⟪x,p⟫_𝕜*⟪p,x⟫_𝕜/⟪p,p⟫_𝕜 =
      ((‖⟪p,x⟫_𝕜‖^2/‖p‖^2 : ℝ) : 𝕜) := by
    rw [← inner_conj_symm x p, RCLike.conj_mul,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_div, RCLike.ofReal_pow, RCLike.ofReal_pow]
  rw [hterm] at he
  simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, map_sub,
    RCLike.ofReal_re] using he

noncomputable def squaredGramRow (f : ι → V) (j : ι) : ℝ :=
  ∑ i, ‖⟪f j, f i⟫_𝕜‖^2

theorem trace_advance_eq (f : ι → V) (j : ι) :
    trace (advance (𝕜 := 𝕜) f j) =
      trace f-squaredGramRow (𝕜 := 𝕜) f j/‖f j‖^2 := by
  simp only [trace, advance, norm_sq_reject, sum_sub_distrib,
    squaredGramRow, sum_div]

theorem trace_eq_zero_row {f : ι → V} (h : trace f = 0) (j : ι) : f j = 0 := by
  have he : ‖f j‖^2 ≤ trace f := single_le_sum (fun i _ => sq_nonneg ‖f i‖) (mem_univ j)
  rw [h] at he
  have hn : ‖f j‖=0 := by nlinarith [norm_nonneg (f j)]
  exact norm_eq_zero.mp hn

theorem expectedTrace_one_eq (f : ι → V) :
    expectedTrace (𝕜 := 𝕜) f 1 =
      trace f - (∑ j, squaredGramRow (𝕜 := 𝕜) f j)/trace f := by
  by_cases hT : trace f = 0
  · simp [expectedTrace, hT]
  have hmul (j : ι) : (‖f j‖^2/trace f) *
      (squaredGramRow (𝕜 := 𝕜) f j/‖f j‖^2) =
      squaredGramRow (𝕜 := 𝕜) f j/trace f := by
    by_cases h : f j = 0
    · simp [h, squaredGramRow]
    · have hne := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
      field_simp [hne,hT]
      ring
  simp only [expectedTrace, trace_advance_eq, mul_sub, hmul, div_mul_cancel₀ _ hT, sum_sub_distrib]
  rw [← sum_div]
  rfl

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.trace_advance_eq
#print axioms RPCholesky.Oversampling.GramPath.expectedTrace_one_eq
