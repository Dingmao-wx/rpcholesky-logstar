import LogarithmicRestartMatrix

/-! The discrete part of the optimal-pivot proof, conditional on its warm start. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace ComplexOrder

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

private theorem tangent_with_tail (f : ι → V) (r : ℕ) (hr : 0 < r)
    (h : (gram (𝕜 := 𝕜) f).IsHermitian) (S : Finset ι) (hc : S.card = r)
    {τ : ℝ} (hτ : 0 ≤ τ) (htail : ∑ i ∈ univ \ S, h.eigenvalues i ≤ τ)
    {a : ℝ} (ha : 0 ≤ a) :
    expectedTrace (𝕜 := 𝕜) f 1 ≤ (1-(2*a-a^2)/(r:ℝ))*trace f+2*a*τ/(r:ℝ) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hs (i : ι) : 0 ≤ h.eigenvalues i := by rw [← spectral_row_norm_sq f h i]; positivity
  have htrace := trace_eq_spectral_sum f h
  rw [← sum_sdiff (subset_univ S)] at htrace
  let x := trace f
  let y := ∑ i ∈ S, h.eigenvalues i
  have hy : 0 ≤ y := sum_nonneg (fun i _ => hs i)
  have hxy : x-τ ≤ y := by dsimp [x,y]; linarith
  rw [expectedTrace_one_eq]
  change x - _/x ≤ (1-(2*a-a^2)/(r:ℝ))*x+2*a*τ/(r:ℝ)
  by_cases hx : x=0
  · rw [hx,div_zero,sub_zero,mul_zero,zero_add]
    positivity
  · have hx' : 0 < x := lt_of_le_of_ne (trace_nonneg f) (Ne.symm hx)
    have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) h.eigenvalues
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hc] at hh
    have hF : y^2 ≤ (r:ℝ)*∑ j, squaredGramRow (𝕜 := 𝕜) f j := by
      rw [squaredGramRows_eq_spectral f h]
      exact hh.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _)) hp.le)
    have h0 : (2*a*(x-τ)-a^2*x)*x ≤ y^2 := by
      nlinarith only [sq_nonneg (y-a*x),
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
          (mul_nonneg hx'.le (sub_nonneg.mpr hxy))]
    have hb : (2*a*(x-τ)-a^2*x)/(r:ℝ) ≤
        (∑ j, squaredGramRow (𝕜 := 𝕜) f j)/x := by
      apply (le_div_iff₀ hx').mpr
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hp).mpr (h0.trans (by simpa only [mul_comm (r:ℝ)] using hF))
    calc
      _ ≤ x-(2*a*(x-τ)-a^2*x)/(r:ℝ) := sub_le_sub_left hb _
      _ = _ := by ring

private theorem mean_drift_with_tail (f : ι → V) (r : ℕ) (hr : 0<r) (k : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (htail : ∀ p : Fin k → ι, let v := residual (𝕜 := 𝕜) f (List.ofFn p)
      ∃ S : Finset ι, S.card=r ∧
        ∑ i ∈ univ \ S, (gram_isHermitian (𝕜 := 𝕜) v).eigenvalues i ≤ τ)
    (hbig : τ < expectedTrace (𝕜 := 𝕜) f k) :
    expectedTrace (𝕜 := 𝕜) f (k+1) ≤
      expectedTrace (𝕜 := 𝕜) f k -
        (expectedTrace (𝕜 := 𝕜) f k-τ)^2/((r:ℝ)*expectedTrace (𝕜 := 𝕜) f k) := by
  let u := expectedTrace (𝕜 := 𝕜) f k
  let a := (u-τ)/u
  let w (p : Fin k → ι) := pathProbability (𝕜 := 𝕜) f (List.ofFn p)
  let T (p : Fin k → ι) := trace (residual (𝕜 := 𝕜) f (List.ofFn p))
  let d := 1-(2*a-a^2)/(r:ℝ)
  let c := 2*a*τ/(r:ℝ)
  have hu' : 0 < u := hτ.trans_lt hbig
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hbig.le) hu'.le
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
      exact mul_le_mul_of_nonneg_left (tangent_with_tail _ r hr _ S hS hτ hs ha)
        (pathProbability_nonneg (𝕜 := 𝕜) f _)
    _ = d*u + c*(∑ p, w p) := by
      rw [hu, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun p _ => by ring)
    _ ≤ d*u+c := by
      simpa only [mul_one] using add_le_add_left (mul_le_mul_of_nonneg_left hws hc) _
    _ = _ := by
      change d*u+c=u-(u-τ)^2/((r:ℝ)*u)
      dsimp [d,c,a]
      field_simp [hu'.ne',hr'.ne']
      ring

theorem gram_relative_after_warm_start (f : ι → V) (r : ℕ) (hr : 0 < r)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j))
    (horder : Antitone xs.get) (m : ℕ) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hstart : expectedTrace (𝕜 := 𝕜) f m ≤ L * (xs.drop r).sum)
    (s : ℕ) (hs : L * (r:ℝ) / ε ≤ (s:ℝ)) :
    expectedTrace (𝕜 := 𝕜) f (min (Fintype.card ι) (m+s)) ≤ (1+ε)*(xs.drop r).sum := by
  let h := gram_isHermitian (𝕜 := 𝕜) f
  let τ := (xs.drop r).sum
  have hx := spectral_listing_nonneg f h xs e he
  have hτ : 0 ≤ τ := List.sum_nonneg fun x hxmem => hx x (List.mem_of_mem_drop hxmem)
  have hcard : xs.length = Fintype.card ι := by simpa using Fintype.card_congr e
  have hmono := actual_expected_trace_antitone (𝕜 := 𝕜) f
  change expectedTrace (𝕜 := 𝕜) f m ≤ L * τ at hstart
  change expectedTrace (𝕜 := 𝕜) f (min (Fintype.card ι) (m+s)) ≤ (1+ε)*τ
  by_cases hcap : Fintype.card ι ≤ m+s
  · rw [min_eq_left hcap, exact_if_spectral_tail_zero f (Fintype.card ι) xs e he
      (by rw [← hcard]; simp)]
    positivity
  rw [min_eq_right (Nat.le_of_not_ge hcap)]
  by_cases hzero : τ = 0
  · have hw := hmono (Nat.le_add_right m s)
    rw [hzero, mul_zero] at hstart
    rw [hzero, mul_zero]
    exact hw.trans hstart
  have hlen : r < xs.length := Nat.lt_of_not_ge fun hl => hzero (by
    dsimp [τ]
    rw [List.drop_eq_nil_of_le hl, List.sum_nil])
  obtain ⟨S,t,hS,ht,hin,hout,hEq⟩ := ordered_tail_certificate f r h xs e he hx horder hlen
  have htail (k : ℕ) (p : Fin k → ι) :
      let g := residual (𝕜 := 𝕜) f (List.ofFn p)
      ∃ D : Finset ι, D.card = r ∧
        (∑ i ∈ univ \ D, (gram_isHermitian (𝕜 := 𝕜) g).eigenvalues i) ≤ τ := by
    let g := residual (𝕜 := 𝕜) f (List.ofFn p)
    let hg := gram_isHermitian (𝕜 := 𝕜) g
    obtain ⟨ys,e',he',horder'⟩ := sorted_eigenvalue_listing _ hg
    have hlen' : r < ys.length := by
      have hc : ys.length = Fintype.card ι := by simpa using Fintype.card_congr e'
      rwa [hc, ← hcard]
    obtain ⟨D,u,hD,hu,hdi,hdo,_⟩ := ordered_tail_certificate g r hg ys e' he'
      (spectral_listing_nonneg g hg ys e' he') horder' hlen'
    refine ⟨D,hD,?_⟩
    exact (contraction_spectral_tail_le f (projector (𝕜 := 𝕜) f (List.ofFn p))
      (projector_contracts f (List.ofFn p)) h hg S D (by rw [hS,hD]) hu hdi hdo).trans_eq hEq
  apply relative_trace_after_warm_start (p := (r:ℝ)) (B := τ) (L := L)
    (ε := ε) (by exact_mod_cast hr) hτ hL hε
    (fun k => expectedTrace (𝕜 := 𝕜) f (m+k)) (fun _ _ hle => hmono (Nat.add_le_add_left hle m))
    (by simpa only [Nat.add_zero] using hstart) ?_ s hs
  intro k hnext
  rw [Nat.add_succ] at hnext ⊢
  exact mean_drift_with_tail f r hr (m+k) hτ (htail (m+k))
    (hnext.trans_le (hmono (Nat.le_succ (m+k))))

/-- The matrix-level optimal-order budget from a linear-step constant-factor starting bound. -/
theorem original_rpcholesky_optimal_of_warm_start (A : Matrix ι ι 𝕜) (hA : A.PosSemidef)
    (r : ℕ) (hr : 0 < r) (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = hA.1.eigenvalues (e j)) (horder : Antitone xs.get)
    {W L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hstart : matrixExpectedTrace A (Nat.ceil (W * (r:ℝ))) ≤ L * (xs.drop r).sum) :
    matrixExpectedTrace A (min (Fintype.card ι)
        (Nat.ceil (W * (r:ℝ)) + Nat.ceil (L * (r:ℝ) / ε))) ≤ (1+ε)*(xs.drop r).sum := by
  obtain ⟨F, hF⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  let f (j : ι) : EuclideanSpace 𝕜 ι := (WithLp.equiv 2 (ι → 𝕜)).symm fun i => F i j
  have hg : gram (𝕜 := 𝕜) f = A := by
    rw [hF]
    ext i j
    change ⟪f i, f j⟫_𝕜 = (Fᴴ * F) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    unfold dotProduct
    apply sum_congr rfl
    intro k _
    change F k j * star (F k i) = star (F k i) * F k j
    exact mul_comm _ _
  have transfer (G : Matrix ι ι 𝕜) (hG : G.IsHermitian)
      (hGf : gram (𝕜 := 𝕜) f = G) (hEigen : ∀ j, xs.get j = hG.eigenvalues (e j))
      (hw : matrixExpectedTrace G (Nat.ceil (W * (r:ℝ))) ≤ L * (xs.drop r).sum) :
      matrixExpectedTrace G (min (Fintype.card ι)
          (Nat.ceil (W * (r:ℝ)) + Nat.ceil (L * (r:ℝ) / ε))) ≤ (1+ε)*(xs.drop r).sum := by
    subst G
    rw [matrixExpectedTrace_gram] at hw ⊢
    exact gram_relative_after_warm_start f r hr xs e hEigen horder _ hL hε hw _ (Nat.le_ceil _)
  exact transfer A hA.1 hg he hstart

#print axioms gram_relative_after_warm_start
#print axioms original_rpcholesky_optimal_of_warm_start

end RPCholesky.LogarithmicRestart
