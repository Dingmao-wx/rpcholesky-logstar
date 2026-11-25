import LogarithmicRestartBlock
import PivotTraceProduct
import OversamplingFiniteAssembly

/-! Attach the scalar logarithmic estimate to actual histories. The input
spectral facts are exposed separately: lower trace envelopes and the total
ordered principal-minor sum. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

theorem suffixProduct_eq_prod (y : ℝ) (a : List ℝ) :
    suffixProduct y a = ∏ i : Fin a.length, (y+(a.drop i.val).sum) := by
  induction a with
  | nil => simp [suffixProduct]
  | cons a rest ih =>
    rw [suffixProduct, List.length_cons, Fin.prod_univ_succ, ih]
    simp only [Fin.val_zero, List.drop_zero, Fin.val_succ, List.drop_succ_cons]

theorem clipped_product_path (a : List ℝ) (r : ℕ) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (T : ℕ → ℝ) (hm : Antitone T)
    (hhead : ∀ (i : Fin r), (a.drop i.val).sum ≤ T i.val)
    (htail : 1 ≤ T (r+r)) :
    suffixProduct 1 a * (T (r+r))^r ≤ (2:ℝ)^r * ∏ j : Fin (r+r), T j.val := by
  have hsuf : suffixProduct 1 a = ∏ i : Fin r, (1+(a.drop i.val).sum) := by
    rw [suffixProduct_eq_prod]
    let e : Fin a.length ≃ Fin r := finCongr hlen
    rw [← e.prod_comp]
    rfl
  rw [hsuf, Fin.prod_univ_add]
  have hc (t : ℝ) : (∏ _ : Fin r, t) = t^r := by simp
  have h₁ : (∏ i : Fin r, (1+(a.drop i.val).sum)) ≤
      (2:ℝ)^r * ∏ j : Fin r, T (Fin.castAdd r j).val := by
    rw [← hc 2, ← prod_mul_distrib]
    apply prod_le_prod
    · intro i _
      have hsum : 0 ≤ (a.drop i.val).sum := List.sum_nonneg (fun x hx => ha x (List.mem_of_mem_drop hx))
      linarith
    · intro i _
      have hlo : 1 ≤ T i.val := htail.trans (hm (by have := i.isLt; omega))
      have hhi := hhead i
      change 1+(a.drop i.val).sum ≤ 2*T i.val
      linarith
  have h₂ : (T (r+r))^r ≤ ∏ j : Fin r, T (Fin.natAdd r j).val := by
    rw [← hc]
    apply prod_le_prod (fun _ _ => by linarith)
    intro i _
    exact hm (by simp)
  rw [← mul_assoc]
  exact mul_le_mul h₁ h₂ (pow_nonneg (by linarith) _) (h₁.trans' (by
    apply prod_nonneg
    intro i _
    apply add_nonneg zero_le_one
    exact List.sum_nonneg (fun x hx => ha x (List.mem_of_mem_drop hx))))

/-- Missing probability mass is assigned to an extra absorbing zero outcome. -/
theorem block_mean_le_subprobability {Ω : Type*} [Fintype Ω] (w T Z : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∑ x, w x ≤ 1)
    (hT : ∀ x, 0 ≤ T x) (hZ : ∀ x, 0 ≤ Z x)
    (a b : List ℝ) (r : ℕ) (hr : 0 < r) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hmass : b.sum ≤ 1)
    (hpath : ∀ x, 1 ≤ T x → suffixProduct 1 a * (T x)^r ≤ (2:ℝ)^r*Z x)
    (hbudget : (∑ x, w x*Z x) ≤ ((r+r).factorial:ℝ)*elementary (a++b) (r+r)) :
    (∑ x, w x*T x) ≤ blockMeanBound a.sum := by
  let w' : Ω ⊕ Unit → ℝ := Sum.elim w fun _ => 1-∑ x, w x
  let T' : Ω ⊕ Unit → ℝ := Sum.elim T fun _ => 0
  let Z' : Ω ⊕ Unit → ℝ := Sum.elim Z fun _ => 0
  have hs : ∑ x, w' x = 1 := by
    rw [Fintype.sum_sum_type]
    simp [w']
  have hh := block_mean_le w' T' Z'
    (by rintro (x | ⟨⟩); exact hw x; exact sub_nonneg.mpr hw') hs
    (by rintro (x | ⟨⟩); exact hT x; exact le_rfl)
    (by rintro (x | ⟨⟩); exact hZ x; exact le_rfl) a b r hr hlen ha hb hmass
    (by rintro (x | ⟨⟩); exact hpath x; simp [T'])
    (by simpa [w', Z', Fintype.sum_sum_type] using hbudget)
  simpa [w', T', Fintype.sum_sum_type] using hh

open RPCholesky.Oversampling.GramPath

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι]

theorem histories_subprobability (f : ι → V) (k : ℕ) :
    (∑ p : Fin k → ι, pathProbability (𝕜 := 𝕜) f (List.ofFn p)) ≤ 1 := by
  classical
  induction k generalizing f with
  | zero =>
    have h (p : Fin 0 → ι) : List.ofFn p = [] := by
      apply List.length_eq_zero_iff.mp
      simp
    simp [h, pathProbability]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ι)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    calc
      _ = ∑ j : ι, ‖f j‖^2/trace f *
           ∑ p : Fin k → ι, pathProbability (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) (List.ofFn p) := by
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
        apply sum_congr rfl
        intro p _
        change pathProbability (𝕜 := 𝕜) f (List.ofFn (Fin.cons j p)) = _
        simp [List.ofFn_succ, pathProbability]
      _ ≤ ∑ j : ι, ‖f j‖^2/trace f := by
        apply sum_le_sum
        intro j _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ih (advance (𝕜 := 𝕜) f j))
          (div_nonneg (sq_nonneg _) (trace_nonneg f))
      _ ≤ 1 := by
        rw [← sum_div]
        change trace f / trace f ≤ 1
        exact div_self_le_one _

theorem actual_history_block (f : ι → V) (r : ℕ) (hr : 0 < r)
    (a b : List ℝ) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hB : b.sum ≤ 1)
    (henvelope : ∀ (p : Fin (r+r) → ι) (i : Fin r),
      (a.drop i.val).sum ≤
        trace (residual (𝕜 := 𝕜) f ((List.ofFn p).take i.val)))
    (hprincipal : (∑ p : Fin (r+r) → ι, RCLike.re (orderedGram (𝕜 := 𝕜) f p).det) ≤
      ((r+r).factorial:ℝ)*elementary (a++b) (r+r)) :
    expectedTrace (𝕜 := 𝕜) f (r+r) ≤ blockMeanBound a.sum := by
  classical
  let S (p : Fin (r+r) → ι) (j : ℕ) := trace (residual (𝕜 := 𝕜) f ((List.ofFn p).take j))
  let Z (p : Fin (r+r) → ι) := stateTraceProduct (𝕜 := 𝕜) f (List.ofFn p)
  let w (p : Fin (r+r) → ι) := pathProbability (𝕜 := 𝕜) f (List.ofFn p)
  have hlast (p : Fin (r+r) → ι) :
    (List.ofFn p).take (r+r) = List.ofFn p := List.take_of_length_le (by simp)
  rw [expectedTrace_eq_history_sum]
  have h := block_mean_le_subprobability w (fun p => S p (r+r)) Z
    (fun p => pathProbability_nonneg (𝕜 := 𝕜) f (List.ofFn p)) (histories_subprobability (𝕜 := 𝕜) f _)
    (fun _ => trace_nonneg _) (fun _ => stateTraceProduct_nonneg (𝕜 := 𝕜) _ _)
    a b r hr hlen ha hb hB ?_ ?_
  · simpa only [S, hlast, w] using h
  · intro p hT
    have hp := clipped_product_path a r hlen ha (S p)
      (fun _ _ h => trace_prefix_antitone (𝕜 := 𝕜) f (List.ofFn p) h)
      (henvelope p) hT
    have hZ : Z p = ∏ j : Fin (r+r), S p j.val := by
      dsimp only [Z]
      rw [stateTraceProduct_eq_prefix]
      let e : Fin (List.ofFn p).length ≃ Fin (r+r) := finCongr List.length_ofFn
      rw [← e.prod_comp]
      rfl
    rwa [← hZ] at hp
  · simpa only [orderedGram_det_eq_weighted_product, RCLike.ofReal_re, w, Z] using hprincipal

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.clipped_product_path
#print axioms RPCholesky.LogarithmicRestart.histories_subprobability
#print axioms RPCholesky.LogarithmicRestart.actual_history_block
