import LogarithmicRestartIteration
import LogarithmicRestartSeed
import SpectralPrincipalSum

/-! Scalar estimates composed under the original adaptive pivot law. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι]

theorem expectedTrace_add_condition (f : ι → V) (k L : ℕ) :
    expectedTrace (𝕜 := 𝕜) f (k+L) =
      ∑ p : Fin k → ι, pathProbability (𝕜 := 𝕜) f (List.ofFn p) *
        expectedTrace (𝕜 := 𝕜) (residual (𝕜 := 𝕜) f (List.ofFn p)) L := by
  classical
  induction k generalizing f with
  | zero =>
    have h (p : Fin 0 → ι) : List.ofFn p = [] := by
      apply List.length_eq_zero_iff.mp
      simp
    simp only [Nat.zero_add, h, pathProbability, one_mul, Fintype.sum_unique]
    rfl
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ι)
    rw [← e.sum_comp, Fintype.sum_prod_type, Nat.succ_add, expectedTrace]
    apply sum_congr rfl
    intro j _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro p _
    change _ = pathProbability (𝕜 := 𝕜) f (List.ofFn (Fin.cons j p)) *
      expectedTrace (𝕜 := 𝕜) (residual (𝕜 := 𝕜) f (List.ofFn (Fin.cons j p))) L
    simp [List.ofFn_succ, pathProbability, residual_cons, mul_assoc]

theorem blockMeanBound_jensen_subprobability {Ω : Type*} [Fintype Ω] (w T : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω ≤ 1) (hT : ∀ ω, 0 ≤ T ω) :
    (∑ ω, w ω*blockMeanBound (T ω)) ≤ blockMeanBound (∑ ω, w ω*T ω) := by
  let w' : Ω ⊕ Unit → ℝ := Sum.elim w fun _ => 1-∑ x, w x
  let T' : Ω ⊕ Unit → ℝ := Sum.elim T fun _ => 0
  have hsum : ∑ x, w' x = 1 := by rw [Fintype.sum_sum_type]; simp [w']
  have h := blockMeanBound_jensen w' T'
    (by rintro (x | ⟨⟩); exact hw x; exact sub_nonneg.mpr hs)
    hsum (by rintro (x | ⟨⟩); exact hT x; exact (show (0:ℝ) ≤ 0 from le_rfl))
  simp only [Fintype.sum_sum_type, w', T', Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    mul_zero, add_zero] at h
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs)
    (by norm_num [blockMeanBound]))).trans h

theorem expectedTrace_block_rec (f : ι → V) (k L : ℕ)
    (hblock : ∀ p : Fin k → ι,
      expectedTrace (𝕜 := 𝕜) (residual (𝕜 := 𝕜) f (List.ofFn p)) L ≤
        blockMeanBound (trace (residual (𝕜 := 𝕜) f (List.ofFn p)))) :
    expectedTrace (𝕜 := 𝕜) f (k+L) ≤ blockMeanBound (expectedTrace (𝕜 := 𝕜) f k) := by
  rw [expectedTrace_add_condition, expectedTrace_eq_history_sum f k]
  let w (p : Fin k → ι) := pathProbability (𝕜 := 𝕜) f (List.ofFn p)
  let T (p : Fin k → ι) := trace (residual (𝕜 := 𝕜) f (List.ofFn p))
  refine le_trans (sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hblock p) ?_)) ?_
  · exact pathProbability_nonneg (𝕜 := 𝕜) f _
  · exact blockMeanBound_jensen_subprobability w T
      (fun p => pathProbability_nonneg (𝕜 := 𝕜) f _)
      (histories_subprobability (𝕜 := 𝕜) f k) (fun _ => trace_nonneg _)

variable [DecidableEq ι]

theorem spectral_history_block (f : ι → V) (r : ℕ) (hr : 0 < r)
    (a b : List ℝ) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hB : b.sum ≤ 1)
    (hG : (gram (𝕜 := 𝕜) f).IsHermitian)
    (e : Fin (a++b).length ≃ ι)
    (he : ∀ j, (a++b).get j = hG.eigenvalues (e j))
    (henvelope : ∀ (p : Fin (r+r) → ι) (i : Fin r),
      (a.drop i.val).sum ≤ trace (residual (𝕜 := 𝕜) f ((List.ofFn p).take i.val))) :
    expectedTrace (𝕜 := 𝕜) f (r+r) ≤ blockMeanBound a.sum := by
  refine actual_history_block f r hr a b hlen ha hb hB henvelope ?_
  exact (ordered_principal_sum_eigenvalues _ hG _ e he _).le

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.expectedTrace_add_condition
#print axioms RPCholesky.LogarithmicRestart.expectedTrace_block_rec
#print axioms RPCholesky.LogarithmicRestart.spectral_history_block
