import OversamplingFlatFeatures
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Basic

/-! Lower bounds on actual path contributions and summation over paths. -/

namespace RPCholesky.Oversampling.GramPath

open Finset Matrix
open scoped InnerProductSpace BigOperators

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [DecidableEq ι] [Fintype ι] [Fintype κ]

theorem det_gram_re_nonneg {m : Type*} [Fintype m] [DecidableEq m] (Y : Matrix m κ 𝕜) :
    0 ≤ RCLike.re (Y * Yᴴ).det := by
  suffices hh : ∀ (Z : Matrix κ m 𝕜), 0 ≤ RCLike.re (Zᴴ * Z).det by
    simpa using hh Yᴴ
  intro Z
  let hH := Matrix.isHermitian_transpose_mul_self Z
  have heigen (i : m) : 0 ≤ hH.eigenvalues i := by
    rw [hH.eigenvalues_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    simp only [dotProduct, map_sum, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    apply sum_nonneg
    intro j _
    let w := (Z *ᵥ ⇑(hH.eigenvectorBasis i)) j
    change 0 ≤ RCLike.re (star w * w)
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact sq_nonneg _
  rw [hH.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  exact prod_nonneg fun i _ => heigen i

theorem initial_minor_re_nonneg (X : Matrix ι κ 𝕜) (D : Finset ι) :
    0 ≤ RCLike.re (minor (𝕜 := 𝕜) (flatRows X) D) := by
  rw [minor, flatRows_signal]
  let Y : Matrix (↑D) κ 𝕜 := X.submatrix Subtype.val id
  have he : (X * Xᴴ).submatrix (fun x : ↑D => x.val) (fun x : ↑D => x.val) = Y * Yᴴ := by
    ext i j
    simp [Y, Matrix.mul_apply]
  rw [he]
  exact det_gram_re_nonneg Y

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

theorem singleton_minor_le_trace (f : ι → V) (i : ι) :
    RCLike.re (minor (𝕜 := 𝕜) f {i}) ≤ trace f := by
  letI : Unique (↑({i} : Finset ι)) :=
    ⟨⟨⟨i, mem_singleton_self i⟩⟩, fun x => Subtype.ext (mem_singleton.mp x.property)⟩
  rw [minor, Matrix.det_unique]
  change RCLike.re (gram (𝕜 := 𝕜) f i i - (1 : Matrix ι ι 𝕜) i i) ≤ trace f
  simp only [Matrix.one_apply_eq, map_sub, RCLike.one_re]
  have hh : RCLike.re (gram (𝕜 := 𝕜) f i i) = ‖f i‖ ^ 2 := by
    change RCLike.re ⟪f i, f i⟫_𝕜 = _
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hh]
  exact (sub_le_self _ zero_le_one).trans (single_le_sum (fun j _ => sq_nonneg ‖f j‖) (mem_univ i))

omit [DecidableEq ι] in theorem pathProbability_nonneg (f : ι → V) (path : List ι) :
    0 ≤ pathProbability (𝕜 := 𝕜) f path := by
  induction path generalizing f with
  | nil => exact zero_le_one
  | cons j rest ih =>
    exact mul_nonneg (div_nonneg (sq_nonneg _) (trace_nonneg _)) (ih _)

omit [DecidableEq ι] in theorem stateTraceProduct_nonneg (f : ι → V) (path : List ι) :
    0 ≤ stateTraceProduct (𝕜 := 𝕜) f path := by
  induction path generalizing f with
  | nil => exact zero_le_one
  | cons j rest ih => exact mul_nonneg (trace_nonneg _) (ih _)

/-- A single history whose complement contains one marked row receives the
determinant of any chosen marked extension in its trace numerator. -/
theorem flatRows_path_lower (X : Matrix ι κ 𝕜) (path : List ι) (i : ι)
    (hnodup : path.Nodup) (hi : i ∉ path) (B : Finset ι) (hB : B ⊆ path.toFinset) :
    RCLike.re (minor (𝕜 := 𝕜) (flatRows X) ({i} ∪ B)) /
        stateTraceProduct (𝕜 := 𝕜) (flatRows X) path ≤
      pathProbability (𝕜 := 𝕜) (flatRows X) path *
        trace (residual (𝕜 := 𝕜) (flatRows X) path) := by
  have hD : Disjoint ({i} : Finset ι) path.toFinset := by simpa
  have he := congrArg (RCLike.re : 𝕜 → ℝ) (flatRows_normalized_history X path {i} hnodup hD)
  simp only [RCLike.re_ofReal_mul, RCLike.div_re_ofReal, map_sum] at he
  simp only [← flatRows_signal X, minor] at he
  calc
    _ ≤ (∑ B' ∈ path.toFinset.powerset,
        RCLike.re (minor (𝕜 := 𝕜) (flatRows X) ({i} ∪ B'))) /
        stateTraceProduct (𝕜 := 𝕜) (flatRows X) path := by
          exact div_le_div_of_nonneg_right
            (single_le_sum (fun B' _ => initial_minor_re_nonneg X ({i} ∪ B')) (mem_powerset.mpr hB))
            (stateTraceProduct_nonneg (𝕜 := 𝕜) _ _)
    _ = _ := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (singleton_minor_le_trace _ _)
      (pathProbability_nonneg (𝕜 := 𝕜) _ _)

omit [DecidableEq ι] in
/-- Sum over all ordered paths of the requested length, including zero-weight paths. -/
theorem expectedTrace_eq_history_sum (f : ι → V) (k : ℕ) :
    expectedTrace (𝕜 := 𝕜) f k =
      ∑ p : Fin k → ι, pathProbability (𝕜 := 𝕜) f (List.ofFn p) *
        trace (residual (𝕜 := 𝕜) f (List.ofFn p)) := by
  classical
  induction k generalizing f with
  | zero =>
    have h (p : Fin 0 → ι) : List.ofFn p = [] := by
      apply List.length_eq_zero_iff.mp
      simp
    simp only [h, pathProbability, one_mul, Fintype.sum_unique, expectedTrace]
    rfl
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ι)
    rw [← e.sum_comp, Fintype.sum_prod_type, expectedTrace]
    apply sum_congr rfl
    intro j _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro p _
    change _ = pathProbability (𝕜 := 𝕜) f (List.ofFn (Fin.cons j p)) *
      trace (residual (𝕜 := 𝕜) f (List.ofFn (Fin.cons j p)))
    simp [List.ofFn_succ, pathProbability, residual_cons, mul_assoc]

omit [DecidableEq ι] in
/-- A finite family of distinct scheduled histories can be used together in
a lower bound on the expected trace, with no overcounting. -/
theorem expectedTrace_ge_history_family {β : Type*} [Fintype β]
    (f : ι → V) (k : ℕ) (p : β ↪ (Fin k → ι)) (L : β → ℝ)
    (hL : ∀ b, L b ≤ pathProbability (𝕜 := 𝕜) f (List.ofFn (p b)) *
      trace (residual (𝕜 := 𝕜) f (List.ofFn (p b)))) :
    (∑ b, L b) ≤ expectedTrace (𝕜 := 𝕜) f k := by
  classical
  rw [expectedTrace_eq_history_sum]
  refine (sum_le_sum fun b _ => hL b).trans ?_
  let value (q : Fin k → ι) := pathProbability (𝕜 := 𝕜) f (List.ofFn q) *
    trace (residual (𝕜 := 𝕜) f (List.ofFn q))
  change (∑ b, value (p b)) ≤ ∑ q, value q
  rw [← sum_map univ p value]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ =>
    mul_nonneg (pathProbability_nonneg (𝕜 := 𝕜) f _) (trace_nonneg _)

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.flatRows_path_lower

#print axioms RPCholesky.Oversampling.GramPath.expectedTrace_ge_history_family
