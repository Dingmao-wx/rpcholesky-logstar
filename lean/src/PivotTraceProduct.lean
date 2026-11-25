import OversamplingTraceTransfer
import Mathlib.Data.Fin.Tuple.Basic

/-! The trace-product measure of the actual coordinate pivot process.
Ordered paths with repeated coordinates or zero pivots have zero determinant. -/

namespace RPCholesky.Oversampling.GramPath

open Finset Matrix
open scoped BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private def splitFirst (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k+1) where
  toFun := Sum.elim Fin.succ (fun _ => 0)
  invFun := Fin.cases (Sum.inr ()) Sum.inl
  left_inv := by rintro (i | ⟨⟩) <;> simp
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

noncomputable def orderedGram {k : ℕ} (f : ι → V) (p : Fin k → ι) : Matrix (Fin k) (Fin k) 𝕜 :=
  (gram f).submatrix p p

theorem orderedGram_cons_det {k : ℕ} (f : ι → V) (j : ι) (p : Fin k → ι) :
    (orderedGram (𝕜 := 𝕜) f (Fin.cons j p)).det =
      ((‖f j‖ ^ 2 : ℝ) : 𝕜) * (orderedGram (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) p).det := by
  let M := orderedGram (𝕜 := 𝕜) f (Fin.cons j p)
  let a := orderedGram (𝕜 := 𝕜) f p
  let b : Matrix (Fin k) Unit 𝕜 := Matrix.of fun i _ => gram f (p i) j
  let c : Matrix Unit (Fin k) 𝕜 := Matrix.of fun _ i => gram f j (p i)
  let d := gram (𝕜 := 𝕜) f j j
  have hd : d = ((‖f j‖ ^ 2 : ℝ) : 𝕜) := by
    change ⟪f j, f j⟫_𝕜 = _
    rw [RCLike.ofReal_pow, inner_self_eq_norm_sq_to_K]
  have hM : M.submatrix (splitFirst k) (splitFirst k) =
      fromBlocks a b c (d • (1 : Matrix Unit Unit 𝕜)) := by
    ext i l
    rcases i with i | ⟨⟩ <;> rcases l with l | ⟨⟩ <;>
      simp [M, a, b, c, d, splitFirst, orderedGram, Matrix.one_apply_eq]
  have hS : orderedGram (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) p =
      a - d⁻¹ • (b*c) := by
    ext i l
    change gram (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) (p i) (p l) = _
    rw [gram_is_original_step]
    simp [a, b, c, d, orderedGram, Matrix.mul_apply, div_eq_mul_inv]
    ring
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self (splitFirst k) M, hM, ← hd, hS]
  by_cases hn : f j = 0
  · have hd0 : d = 0 := by simp [hd, hn]
    have hc0 : c = 0 := by
      ext x y
      change ⟪f j, f (p y)⟫_𝕜 = _
      simp [hn]
    rw [hd0, hc0, zero_mul]
    apply det_eq_zero_of_row_eq_zero (Sum.inr ())
    rintro (i | ⟨⟩) <;> simp
  · have hd0 : d ≠ 0 := by
      rw [hd]
      exact RCLike.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    rw [block_det_add_one]
    exact (marked_minor_schur a b c d hd0).symm

variable [Fintype ι]

theorem pathProbability_mul_traces (f : ι → V) (p : List ι) :
    ((pathProbability (𝕜 := 𝕜) f p * stateTraceProduct (𝕜 := 𝕜) f p : ℝ) : 𝕜) =
      pivotProduct (𝕜 := 𝕜) f p := by
  induction p generalizing f with
  | nil => simp [pathProbability, stateTraceProduct, pivotProduct]
  | cons j rest ih =>
    have hcancel : (‖f j‖^2/trace f)*trace f = ‖f j‖^2 := by
      by_cases ht : trace f = 0
      · have he : ‖f j‖^2 ≤ trace f :=
          single_le_sum (fun i _ => sq_nonneg ‖f i‖) (mem_univ j)
        rw [ht] at he
        have hz := le_antisymm he (sq_nonneg ‖f j‖)
        simp [ht, hz]
      · exact div_mul_cancel₀ _ ht
    have hreal :
        pathProbability (𝕜 := 𝕜) f (j::rest) * stateTraceProduct (𝕜 := 𝕜) f (j::rest) =
          (‖f j‖^2/trace f*trace f) *
            (pathProbability (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) rest *
              stateTraceProduct (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) rest) := by
      simp only [pathProbability, stateTraceProduct]
      ring
    rw [hreal, hcancel, RCLike.ofReal_mul, ih, pivotProduct]

theorem orderedGram_det_eq_weighted_product {k : ℕ} (f : ι → V) (p : Fin k → ι) :
    (orderedGram (𝕜 := 𝕜) f p).det =
      ((pathProbability (𝕜 := 𝕜) f (List.ofFn p) *
        stateTraceProduct (𝕜 := 𝕜) f (List.ofFn p) : ℝ) : 𝕜) := by
  rw [pathProbability_mul_traces]
  induction k generalizing f with
  | zero => simp [orderedGram, pivotProduct]
  | succ k ih =>
    let j := p 0
    let rest := Fin.tail p
    have hp : Fin.cons j rest = p := Fin.cons_self_tail p
    rw [← hp, orderedGram_cons_det, List.ofFn_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, pivotProduct, ih]

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.orderedGram_cons_det
#print axioms RPCholesky.Oversampling.GramPath.orderedGram_det_eq_weighted_product
