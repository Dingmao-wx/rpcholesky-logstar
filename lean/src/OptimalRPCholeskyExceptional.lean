import OptimalRPCholeskyColdMoment
import OptimalRPCholeskyWarmStart

/-! Transfer a tail probability to the relative trace estimate. Only the
    probability bound itself is an input from the continuous-time proof. -/
namespace RPCholesky.LogarithmicRestart
open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace ComplexOrder

private theorem cutoff_power (r : ℕ) (hr : 2 ≤ r) :
    4 * (r:ℝ) ≤ (8:ℝ)^(r-1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r h ih =>
    rw [show r+1-1 = r-1+1 by omega, pow_succ, Nat.cast_succ]
    have hh : (2:ℝ) ≤ r := by exact_mod_cast h
    linarith

private theorem prob_small (r : ℕ) (hr : 2 ≤ r) :
    16*(r:ℝ) * (2 * Real.exp (-7*(r:ℝ))) ≤ 1/2 := by
  have ht : (2:ℝ) ≤ r := by exact_mod_cast hr
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hd : (64:ℝ) ≤ Real.exp 6 := by
    have h := pow_le_pow_left₀ (by norm_num) he 6
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have hh : 64*(r:ℝ) ≤ Real.exp (7*(r:ℝ)) := by
    calc
      _ ≤ Real.exp 6 * Real.exp (r:ℝ) := mul_le_mul hd
        (by linarith [Real.add_one_le_exp (r:ℝ)]) (by positivity) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

/-- A finite path law may lose mass at zero trace. The bad event excludes
    absorbed paths since the threshold is positive. -/
theorem exceptional_mean {Ω : Type*} [Fintype Ω] (w T : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i ≤ 1) (ht : ∀ i, 0 ≤ T i)
    (r : ℕ) (hr : 2 ≤ r) {B : ℝ} (hB : 0 ≤ B)
    (hprob : ∑ i, w i * (if B < T i then (1:ℝ) else 0) ≤ 2*Real.exp (-7*(r:ℝ)))
    (hmom : ∑ i, w i * (T i)^r ≤ (2*(r:ℝ))^r) :
    ∑ i, w i * T i ≤ B+1 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let a := 2*(r:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hpoint (i : Ω) : T i ≤ B + 16*(r:ℝ)*(if B < T i then (1:ℝ) else 0) +
      (T i)^r / a^r / 2 := by
    have ht' := ht i
    have hp : 0 ≤ (T i)^r / a^r / 2 := by positivity
    split_ifs with h
    · by_cases hcut : T i ≤ 16*(r:ℝ)
      · linarith
      have hy : 8 ≤ T i / a := (le_div_iff₀ ha).mpr (by unfold a; linarith)
      have hpow := (cutoff_power r hr).trans (pow_le_pow_left₀ (by norm_num) hy (r-1))
      have hd : 2*T i ≤ (T i)^r / a^r := by
        rw [← div_pow]
        calc
          _ = (T i/a)*(4*(r:ℝ)) := by unfold a; field_simp; ring
          _ ≤ (T i/a)*(T i/a)^(r-1) := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      linarith
    · linarith
  calc
    _ ≤ ∑ i, w i * (B + 16*(r:ℝ)*(if B < T i then (1:ℝ) else 0) +
        (T i)^r / a^r / 2) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i)
    _ = (∑ i, w i)*B + 16*(r:ℝ)*(∑ i, w i*(if B < T i then (1:ℝ) else 0)) +
        (∑ i, w i*(T i)^r) / a^r / 2 := by
      rw [sum_mul, mul_sum, sum_div, sum_div, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ B+1 := by
      have h1 := mul_le_mul_of_nonneg_right hmass hB
      have h2 := (mul_le_mul_of_nonneg_left hprob (by positivity : 0 ≤ 16*(r:ℝ))).trans
        (prob_small r hr)
      have h3 : (∑ i, w i*(T i)^r) / a^r ≤ 1 := (div_le_one (by positivity)).mpr hmom
      linarith

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gram_trace_power_later (f : ι → V) (r k m : ℕ) (hm : k ≤ m) :
    expectedTracePower (𝕜 := 𝕜) r f m ≤ expectedTracePower (𝕜 := 𝕜) r f k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [expectedTracePower_add_condition, expectedTracePower_eq_history f r k]
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (pathProbability_nonneg (𝕜 := 𝕜) f _)
  generalize residual (𝕜 := 𝕜) f (List.ofFn p) = g
  rw [expectedTracePower_eq_history]
  calc
    _ ≤ ∑ q : Fin d → ι, pathProbability (𝕜 := 𝕜) g (List.ofFn q) * (trace g)^r :=
      sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (trace_nonneg _) (trace_residual_le (𝕜 := 𝕜) g _) r)
        (pathProbability_nonneg (𝕜 := 𝕜) g _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (pow_nonneg (trace_nonneg _) _) (histories_subprobability g d)

/-- The only input about the clock. A stopped zero residual contributes
    zero to this sum, just as it does to the trace moments. -/
noncomputable def badTraceMass (f : ι → V) (m : ℕ) (B : ℝ) : ℝ :=
  ∑ p : Fin m → ι, pathProbability (𝕜 := 𝕜) f (List.ofFn p) *
    (if B < trace (residual (𝕜 := 𝕜) f (List.ofFn p)) then (1:ℝ) else 0)

theorem warm_from_bad_trace_mass (f : ι → V) (r m : ℕ) (hr : 0 < r) (hm : 2*r ≤ m)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j))
    (ho : Antitone xs.get) (hunit : (xs.drop r).sum = 1)
    {B : ℝ} (hB : 1 ≤ B)
    (hp : badTraceMass (𝕜 := 𝕜) f m B ≤ 2*Real.exp (-7*(r:ℝ))) :
    expectedTrace (𝕜 := 𝕜) f m ≤ B+1 := by
  have hcold : expectedTracePower (𝕜 := 𝕜) r f (2*r) ≤ (2*(r:ℝ))^r := by
    rw [two_mul]
    let hG := gram_isHermitian (𝕜 := 𝕜) f
    have hx := spectral_listing_nonneg f hG xs e he
    have hlen : r < xs.length := Nat.lt_of_not_ge fun h => by
      rw [List.drop_eq_nil_of_le h, List.sum_nil] at hunit
      norm_num at hunit
    let a := xs.take r
    let b := xs.drop r
    have split (ys : List ℝ) (hy : a++b = ys) (e' : Fin ys.length ≃ ι)
        (he' : ∀ j, ys.get j = hG.eigenvalues (e' j)) (ho' : Antitone ys.get) :
        expectedTracePower (𝕜 := 𝕜) r f (r+r) ≤ (2*(r:ℝ))^r := by
      subst ys
      exact ordered_spectral_power_seed f r hr a b
        (by simp [a, List.length_take, min_eq_left hlen.le])
        (fun x h => hx x (List.mem_of_mem_take h))
        (fun x h => hx x (List.mem_of_mem_drop h)) hunit hG e' he' ho'
    exact split xs (List.take_append_drop r xs) e he ho
  have hpow := (gram_trace_power_later (𝕜 := 𝕜) f r (2*r) m hm).trans hcold
  rw [expectedTracePower_eq_history] at hpow
  rw [expectedTrace_eq_history_sum]
  by_cases h : 2 ≤ r
  · exact exceptional_mean _ (fun p : Fin m → ι =>
      trace (residual (𝕜 := 𝕜) f (List.ofFn p)))
      (fun _ => pathProbability_nonneg (𝕜 := 𝕜) f _) (histories_subprobability f m)
      (fun _ => trace_nonneg _) r h (by linarith : 0 ≤ B) hp hpow
  · have h1 : r = 1 := by omega
    subst r
    simp only [pow_one, Nat.cast_one, mul_one] at hpow
    exact hpow.trans (by linarith)

#print axioms warm_from_bad_trace_mass
/-- The high-probability input required only for normalized matrices.
    It is enough to handle the feature dimension equal to the matrix size. -/
def UnitClockBound (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (r m : ℕ) (B : ℝ) : Prop :=
  ∀ (f : ι → EuclideanSpace 𝕜 ι) (xs : List ℝ) (e : Fin xs.length ≃ ι),
    (∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j)) →
    Antitone xs.get → (xs.drop r).sum = 1 →
    badTraceMass (𝕜 := 𝕜) f m B ≤ 2*Real.exp (-7*(r:ℝ))

/-- Reduction for any spectral tail, including zero. The remaining premise
    is exactly the probability estimate from the continuous-time argument. -/
theorem original_rpcholesky_of_clock_bound (A : Matrix ι ι 𝕜) (hA : A.PosSemidef)
    (r : ℕ) (hr : 0 < r) (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = hA.1.eigenvalues (e j)) (ho : Antitone xs.get)
    (m s : ℕ) (hm : 2*r ≤ m) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε)
    (hs : (B+1)*(r:ℝ)/ε ≤ (s:ℝ)) (clock : UnitClockBound 𝕜 ι r m B) :
    matrixExpectedTrace A (min (Fintype.card ι) (m+s)) ≤ (1+ε)*(xs.drop r).sum := by
  obtain ⟨f,hf⟩ := gram_of_psd A hA
  subst A
  rw [matrixExpectedTrace_gram]
  apply relative_from_unit_bound f r xs e he ho hε _ (by omega)
  intro g ys e' he' ho' hu
  have hw := warm_from_bad_trace_mass g r m hr hm ys e' he' ho' hu hB
    (clock g ys e' he' ho' hu)
  have hv := gram_relative_after_warm_start g r hr ys e' he' ho' m
    (by linarith : 0 < B+1) hε (by simpa only [hu, mul_one] using hw) s hs
  simpa only [hu, mul_one] using hv

#print axioms original_rpcholesky_of_clock_bound
#print axioms exceptional_mean
#print axioms gram_trace_power_later
end RPCholesky.LogarithmicRestart
