import LogarithmicRestartSpectralBlock
import LogarithmicSpectralDrift
import SortedEigenvalueListing

/-! Finish the logarithmic restart bound for the actual pivot law with
unit spectral tail. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

theorem exact_seed_product_path (a : List ℝ) (r : ℕ) (hlen : a.length=r)
    (ha : ∀ x∈a, 0≤x) (T : ℕ → ℝ) (hm : Antitone T) (hn : 0 ≤ T (r+r))
    (hhead : ∀ i : Fin r, 1+(a.drop i.val).sum ≤ T i.val) :
    suffixProduct 1 a * (T (r+r))^r ≤ ∏ j : Fin (r+r), T j.val := by
  have hh : suffixProduct 1 a = ∏ i : Fin r, (1+(a.drop i.val).sum) := by
    rw [suffixProduct_eq_prod]
    let e : Fin a.length ≃ Fin r := finCongr hlen
    rw [← e.prod_comp]
    rfl
  rw [hh,Fin.prod_univ_add]
  have h₁ : (∏ i : Fin r, (1+(a.drop i.val).sum)) ≤
      ∏ i : Fin r, T (Fin.castAdd r i).val := by
    apply prod_le_prod
    · intro i _
      exact add_nonneg zero_le_one (List.sum_nonneg (fun x hx => ha x (List.mem_of_mem_drop hx)))
    · exact fun i _ => hhead i
  have hc : (∏ _ : Fin r, T (r+r)) = (T (r+r))^r := by simp
  have h₂ : (T (r+r))^r ≤ ∏ i : Fin r, T (Fin.natAdd r i).val := by
    rw [← hc]
    exact prod_le_prod (fun _ _ => hn) (fun i _ => hm (by simp))
  exact mul_le_mul h₁ h₂ (pow_nonneg hn _) (prod_nonneg fun i _ => hn.trans (hm (by
    have hi := i.isLt
    change i.val ≤ r+r
    omega)))

theorem ordered_spectral_seed (f : ι → V) (r : ℕ) (hr : 0<r)
    (a b : List ℝ) (hlen : a.length=r) (ha : ∀ x∈a, 0≤x) (hb : ∀ x∈b, 0≤x)
    (hB : b.sum=1) (hG : (gram (𝕜 := 𝕜) f).IsHermitian)
    (e : Fin (a++b).length ≃ ι) (he : ∀ j, (a++b).get j=hG.eigenvalues (e j))
    (hsort : Antitone (a++b).get) :
    expectedTrace (𝕜 := 𝕜) f (r+r) ≤ 2*(r:ℝ) := by
  let T (p : Fin (r+r) → ι) (j : ℕ) := trace (residual (𝕜 := 𝕜) f ((List.ofFn p).take j))
  let Z (p : Fin (r+r) → ι) := stateTraceProduct (𝕜 := 𝕜) f (List.ofFn p)
  let w (p : Fin (r+r) → ι) := pathProbability (𝕜 := 𝕜) f (List.ofFn p)
  have hlast (p : Fin (r+r) → ι) : (List.ofFn p).take (r+r) = List.ofFn p :=
    List.take_of_length_le (by simp)
  have hbudget : (∑ p, w p*Z p) ≤ ((r+r).factorial:ℝ)*elementary (a++b) (r+r) := by
    have h := (ordered_principal_sum_eigenvalues _ hG _ e he (r+r)).le
    change (∑ p : Fin (r+r) → ι, RCLike.re (orderedGram (𝕜 := 𝕜) f p).det) ≤ _ at h
    simpa only [orderedGram_det_eq_weighted_product, RCLike.ofReal_re, w, Z] using h
  have hp (p : Fin (r+r) → ι) : suffixProduct 1 a*(T p (r+r))^r ≤ Z p := by
    have hZ : Z p = ∏ j : Fin (r+r), T p j.val := by
      dsimp only [Z]
      rw [stateTraceProduct_eq_prefix]
      let e' : Fin (List.ofFn p).length ≃ Fin (r+r) := finCongr List.length_ofFn
      rw [← e'.prod_comp]
      rfl
    rw [hZ]
    apply exact_seed_product_path a r hlen ha (T p)
      (fun _ _ hij => trace_prefix_antitone (𝕜 := 𝕜) f (List.ofFn p) hij)
      (trace_nonneg _)
    intro i
    let path := (List.ofFn p).take i.val
    have hi := i.isLt
    have hpath : path.length = i.val := by
      simp [path, List.length_take, min_eq_left (by omega : i.val≤r+r)]
    have h := ordered_tail_lower_on_path f path hG (a++b) e he
      (fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)) hsort
      (by rw [hpath, List.length_append, hlen]; omega)
    rw [hpath, List.drop_append_of_le_length (by omega), List.sum_append, hB, add_comm] at h
    exact h
  have hh := seed_mean_le w (fun p => T p (r+r)) Z
    (fun _ => pathProbability_nonneg (𝕜 := 𝕜) f _) (histories_subprobability (𝕜 := 𝕜) f _)
    (fun _ => trace_nonneg _) a b r hr hlen ha hb hB.le hp hbudget
  rw [expectedTrace_eq_history_sum]
  simpa only [T, w, hlast] using hh

omit [DecidableEq ι] in
theorem actual_expected_trace_antitone (f : ι → V) :
    Antitone (expectedTrace (𝕜 := 𝕜) f) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [expectedTrace_add_condition f k 1, expectedTrace_eq_history_sum f k]
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (pathProbability_nonneg (𝕜 := 𝕜) f _)
  rw [expectedTrace_one_eq]
  exact sub_le_self _ (div_nonneg (sum_nonneg fun j _ => sum_nonneg fun i _ => sq_nonneg _)
    (trace_nonneg _))

theorem mean_drift_of_spectral_tails (f : ι → V) (r : ℕ) (hr : 0<r) (k : ℕ)
    (htail : ∀ p : Fin k → ι, let v := residual (𝕜 := 𝕜) f (List.ofFn p)
      ∃ S : Finset ι, S.card=r ∧
        ∑ i ∈ univ \ S, (gram_isHermitian (𝕜 := 𝕜) v).eigenvalues i ≤ 1)
    (hbig : 1 < expectedTrace (𝕜 := 𝕜) f k) :
    expectedTrace (𝕜 := 𝕜) f (k+1) ≤
      expectedTrace (𝕜 := 𝕜) f k -
        (expectedTrace (𝕜 := 𝕜) f k-1)^2/((r:ℝ)*expectedTrace (𝕜 := 𝕜) f k) := by
  let u := expectedTrace (𝕜 := 𝕜) f k
  let a := (u-1)/u
  let w (p : Fin k → ι) := pathProbability (𝕜 := 𝕜) f (List.ofFn p)
  let T (p : Fin k → ι) := trace (residual (𝕜 := 𝕜) f (List.ofFn p))
  let d := 1-(2*a-a^2)/(r:ℝ)
  let c := 2*a/(r:ℝ)
  have ha : 0 ≤ a := div_nonneg (by dsimp [u]; linarith) (by dsimp [u]; linarith)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hu : u = ∑ p, w p*T p := expectedTrace_eq_history_sum f k
  have hws : ∑ p, w p ≤ 1 := histories_subprobability (𝕜 := 𝕜) f k
  calc
    _ = ∑ p, w p*expectedTrace (𝕜 := 𝕜) (residual (𝕜 := 𝕜) f (List.ofFn p)) 1 :=
      expectedTrace_add_condition f k 1
    _ ≤ ∑ p, w p*(d*T p+c) := by
      apply sum_le_sum
      intro p _
      obtain ⟨S,hS,hs⟩ := htail p
      exact mul_le_mul_of_nonneg_left (spectral_tangent_step _ r hr _ S hS hs a ha)
        (pathProbability_nonneg (𝕜 := 𝕜) f _)
    _ = d*u + c*(∑ p, w p) := by
      rw [hu, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun p _ => by ring)
    _ ≤ d*u+c := by
      simpa only [mul_one] using add_le_add_left (mul_le_mul_of_nonneg_left hws hc) _
    _ = _ := by
      change d*u+c=u-(u-1)^2/((r:ℝ)*u)
      dsimp [d,c,a]
      have hu' : u ≠ 0 := by dsimp [u]; linarith
      field_simp [hu',hr'.ne']
      ring

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.ordered_spectral_seed
#print axioms RPCholesky.LogarithmicRestart.mean_drift_of_spectral_tails
