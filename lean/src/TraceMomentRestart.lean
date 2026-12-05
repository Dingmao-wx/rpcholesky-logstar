import ExteriorMomentCooling
import LogarithmicRestartRelative

namespace RPCholesky.LogarithmicRestart
open Finset RPCholesky.ExteriorMomentCooling RPCholesky.Oversampling.GramPath
open scoped BigOperators Matrix InnerProductSpace

theorem block_power_bound {Ω : Type*} [Fintype Ω] (w T Z : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i ≤ 1)
    (hT : ∀ i, 0 ≤ T i) (hZ : ∀ i, 0 ≤ Z i)
    (a b : List ℝ) (r : ℕ) (hr : 0 < r) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hB : b.sum ≤ 1)
    (hpath : ∀ i, 1 ≤ T i → suffixProduct 1 a * (T i)^r ≤ (2:ℝ)^r*Z i)
    (hbudget : (∑ i, w i*Z i) ≤ ((r+r).factorial:ℝ)*elementary (a++b) (r+r)) :
    (∑ i, w i*(T i)^r) ≤ (blockMeanBound a.sum)^r := by
  let U (i : Ω) := if 1 ≤ T i then T i else 0
  let M := 4*(1+Real.log (1+a.sum))
  have hU (i : Ω) : 0 ≤ U i := by dsimp [U]; split_ifs <;> simp [hT i]
  have hT' (i : Ω) : T i ≤ 1+U i := by dsimp [U]; split_ifs <;> linarith
  have hm : 0 < M := by
    have hh : 0 ≤ Real.log (1+a.sum) := Real.log_nonneg (by linarith [List.sum_nonneg ha])
    dsimp [M]
    linarith
  have hs := suffixProduct_pos (by norm_num : (0:ℝ)<1) a ha
  have hpoint (i : Ω) : (U i)^r ≤ (2:ℝ)^r*Z i/suffixProduct 1 a := by
    dsimp [U]
    split_ifs with hi
    · apply (le_div_iff₀ hs).mpr
      rw [mul_comm]
      exact hpath i hi
    · rw [zero_pow (Nat.ne_of_gt hr)]
      exact div_nonneg (mul_nonneg (by positivity) (hZ i)) hs.le
  have hsum : (∑ i, w i*(U i)^r) ≤ M^r := by
    calc
      _ ≤ ∑ i, w i*((2:ℝ)^r*Z i/suffixProduct 1 a) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i))
      _ = (2:ℝ)^r*(∑ i, w i*Z i)/suffixProduct 1 a := by
        rw [mul_sum, sum_div]
        congr 1
        funext i
        ring
      _ ≤ (2:ℝ)^r*((r+r).factorial*elementary (a++b) (r+r))/suffixProduct 1 a := by
        gcongr
      _ ≤ M^r := normalized_coefficient_bound a b r hr hlen ha hb hB
  calc
    _ ≤ ∑ i, w i*(1+1*U i)^r := sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hT i) (by simpa using hT' i) _) (hw i))
    _ ≤ (1+1*M)^r := affine_moment w U hw hmass hU (by norm_num) (by norm_num)
      hm hr (by linarith) hsum
    _ = _ := by simp [M, blockMeanBound]

theorem log_power_transfer {Ω : Type*} [Fintype Ω] (w T : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) (hT : ∀ i, 0 ≤ T i)
    {r : ℕ} (hr : 0 < r) {M : ℝ} (hM : 0 < M)
    (hpow : ∑ i, w i*(T i)^r ≤ M^r) :
    ∑ i, w i*(blockMeanBound (T i))^r ≤ (blockMeanBound M)^r := by
  let b := 4/(1+M)
  let a := blockMeanBound M-b*M
  have hden : 0 < 1+M := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by
    have hlog : 0 ≤ Real.log (1+M) := Real.log_nonneg (by linarith)
    have h' : b*M ≤ 4 := by
      dsimp [b]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hden).mpr (by linarith)
    dsimp [a, blockMeanBound]
    linarith
  have hC : 0 < a+b*M := by
    dsimp [a, blockMeanBound]
    have hlog : 0 ≤ Real.log (1+M) := Real.log_nonneg (by linarith)
    linarith
  have hpoint (i : Ω) : blockMeanBound (T i) ≤ a+b*T i := by
    have h := log_tangent (hT i) hM.le
    have hf : 4*((T i-M)/(1+M)) = b*T i-b*M := by
      dsimp [b]
      field_simp [hden.ne']
      ring
    dsimp [a, blockMeanBound]
    linarith only [h,hf]
  calc
    _ ≤ ∑ i, w i*(a+b*T i)^r := by
      apply sum_le_sum
      intro i _
      have hlog : 0 ≤ Real.log (1+T i) := Real.log_nonneg (by linarith [hT i])
      have hnon : 0 ≤ blockMeanBound (T i) := by unfold blockMeanBound; linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon (hpoint i) _) (hw i)
    _ ≤ (a+b*M)^r := affine_moment w T hw hs hT ha hb hM hr hC hpow
    _ = _ := by dsimp [a]; rw [sub_add_cancel]

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The power bound on a block of actual coordinate pivots with the tail
envelope as premise. The terminal observable is the power of residual trace. -/
theorem actual_history_block_power (f : ι → V) (r : ℕ) (hr : 0 < r)
    (a b : List ℝ) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hB : b.sum ≤ 1)
    (henvelope : ∀ (p : Fin (r+r) → ι) (i : Fin r),
      (a.drop i.val).sum ≤
        trace (residual (𝕜 := 𝕜) f ((List.ofFn p).take i.val)))
    (hprincipal : (∑ p : Fin (r+r) → ι, RCLike.re (orderedGram (𝕜 := 𝕜) f p).det) ≤
      ((r+r).factorial:ℝ)*elementary (a++b) (r+r)) :
    (∑ p : Fin (r+r) → ι, pathProbability (𝕜 := 𝕜) f (List.ofFn p) *
      (trace (residual (𝕜 := 𝕜) f (List.ofFn p)))^r) ≤
      (blockMeanBound a.sum)^r := by
  classical
  let S (p : Fin (r+r) → ι) (j : ℕ) := trace (residual (𝕜 := 𝕜) f ((List.ofFn p).take j))
  let Z (p : Fin (r+r) → ι) := stateTraceProduct (𝕜 := 𝕜) f (List.ofFn p)
  let w (p : Fin (r+r) → ι) := pathProbability (𝕜 := 𝕜) f (List.ofFn p)
  have hlast (p : Fin (r+r) → ι) :
    (List.ofFn p).take (r+r) = List.ofFn p := List.take_of_length_le (by simp)
  have h := block_power_bound w (fun p => S p (r+r)) Z
    (fun p => pathProbability_nonneg (𝕜 := 𝕜) f (List.ofFn p)) (histories_subprobability (𝕜 := 𝕜) f _)
    (fun _ => trace_nonneg _) (fun _ => stateTraceProduct_nonneg (𝕜 := 𝕜) _ _)
    a b r hr hlen ha hb hB ?_ ?_
  · simpa only [S,hlast,w] using h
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
  · simpa only [orderedGram_det_eq_weighted_product, RCLike.ofReal_re,w,Z] using hprincipal

/-- Trace power under the same coordinate law, with zero terminal values
on paths that are already absorbed. -/
noncomputable def expectedTracePower (r : ℕ) : (ι → V) → ℕ → ℝ
  | f, 0 => (trace f)^r
  | f, k+1 => ∑ j, ‖f j‖^2/trace f *
      expectedTracePower r (advance (𝕜 := 𝕜) f j) k

omit [DecidableEq ι] in
theorem expectedTracePower_add_condition (f : ι → V) (r k L : ℕ) :
    expectedTracePower (𝕜 := 𝕜) r f (k+L) =
      ∑ p : Fin k → ι, pathProbability (𝕜 := 𝕜) f (List.ofFn p) *
        expectedTracePower (𝕜 := 𝕜) r (residual (𝕜 := 𝕜) f (List.ofFn p)) L := by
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
    rw [← e.sum_comp, Fintype.sum_prod_type, Nat.succ_add, expectedTracePower]
    apply sum_congr rfl
    intro j _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro p _
    change _ = pathProbability (𝕜 := 𝕜) f (List.ofFn (Fin.cons j p)) *
      expectedTracePower (𝕜 := 𝕜) r (residual (𝕜 := 𝕜) f (List.ofFn (Fin.cons j p))) L
    simp [List.ofFn_succ, pathProbability, residual_cons, mul_assoc]

omit [DecidableEq ι] in
theorem expectedTracePower_eq_history (f : ι → V) (r k : ℕ) :
    expectedTracePower (𝕜 := 𝕜) r f k =
      ∑ p : Fin k → ι, pathProbability (𝕜 := 𝕜) f (List.ofFn p) *
        (trace (residual (𝕜 := 𝕜) f (List.ofFn p)))^r := by
  simpa only [Nat.add_zero, expectedTracePower] using
    expectedTracePower_add_condition (𝕜 := 𝕜) f r k 0

theorem ordered_spectral_power_block (f : ι → V) (r : ℕ) (hr : 0 < r)
    (a b : List ℝ) (hlen : a.length = r)
    (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ x ∈ b, 0 ≤ x) (hB : b.sum ≤ 1)
    (hG : (gram (𝕜 := 𝕜) f).IsHermitian)
    (e : Fin (a++b).length ≃ ι) (he : ∀ j, (a++b).get j = hG.eigenvalues (e j))
    (hsort : Antitone (a++b).get) :
    expectedTracePower (𝕜 := 𝕜) r f (r+r) ≤ (blockMeanBound a.sum)^r := by
  rw [expectedTracePower_eq_history]
  refine actual_history_block_power f r hr a b hlen ha hb hB ?_ ?_
  · intro p i
    let path := (List.ofFn p).take i.val
    have hi : i.val < r := i.isLt
    have hpath : path.length = i.val := by
      simp [path, List.length_take, min_eq_left (by omega : i.val ≤ r+r)]
    have h := ordered_tail_lower_on_path f path hG (a++b) e he
      (fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)) hsort
      (by rw [hpath, List.length_append, hlen]; omega)
    rw [hpath, List.drop_append_of_le_length (by omega), List.sum_append] at h
    exact (le_add_of_nonneg_right (List.sum_nonneg hb)).trans h
  · exact (ordered_principal_sum_eigenvalues _ hG _ e he _).le

theorem ordered_spectral_power_seed (f : ι → V) (r : ℕ) (hr : 0<r)
    (a b : List ℝ) (hlen : a.length=r) (ha : ∀ x∈a, 0≤x) (hb : ∀ x∈b, 0≤x)
    (hB : b.sum=1) (hG : (gram (𝕜 := 𝕜) f).IsHermitian)
    (e : Fin (a++b).length ≃ ι) (he : ∀ j, (a++b).get j=hG.eigenvalues (e j))
    (hsort : Antitone (a++b).get) :
    expectedTracePower (𝕜 := 𝕜) r f (r+r) ≤ (2*(r:ℝ))^r := by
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
  have hcoeff := seed_coefficient_bound a b r hr hlen ha hb hB.le
  rw [expectedTracePower_eq_history]
  have hpow : (∑ p, w p*(T p (r+r))^r) ≤
      ((r+r).factorial:ℝ)*elementary (a++b) (r+r)/suffixProduct 1 a := by
    apply (le_div_iff₀ (suffixProduct_pos (by norm_num : (0:ℝ)<1) a ha)).mpr
    calc
      _ = ∑ p, w p*(suffixProduct 1 a*(T p (r+r))^r) := by
        rw [sum_mul]
        exact sum_congr rfl (fun p _ => by ring)
      _ ≤ ∑ p, w p*Z p := sum_le_sum (fun p _ =>
        mul_le_mul_of_nonneg_left (hp p) (pathProbability_nonneg (𝕜 := 𝕜) f _))
      _ ≤ _ := hbudget
  simpa only [w,T,hlast] using hpow.trans hcoeff

omit [DecidableEq ι] in
theorem expectedTracePower_restart (f : ι → V) (r k L : ℕ) (hr : 0 < r)
    {M : ℝ} (hM : 0 < M)
    (hm : expectedTracePower (𝕜 := 𝕜) r f k ≤ M^r)
    (hblock : ∀ p : Fin k → ι,
      expectedTracePower (𝕜 := 𝕜) r (residual (𝕜 := 𝕜) f (List.ofFn p)) L ≤
        (blockMeanBound (trace (residual (𝕜 := 𝕜) f (List.ofFn p))))^r) :
    expectedTracePower (𝕜 := 𝕜) r f (k+L) ≤ (blockMeanBound M)^r := by
  rw [expectedTracePower_add_condition]
  let w (p : Fin k → ι) := pathProbability (𝕜 := 𝕜) f (List.ofFn p)
  let T (p : Fin k → ι) := trace (residual (𝕜 := 𝕜) f (List.ofFn p))
  refine (sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hblock p)
    (pathProbability_nonneg (𝕜 := 𝕜) f _))).trans ?_
  rw [expectedTracePower_eq_history] at hm
  exact log_power_transfer w T
    (fun p => pathProbability_nonneg (𝕜 := 𝕜) f _)
    (histories_subprobability (𝕜 := 𝕜) f k) (fun _ => trace_nonneg _) hr hM hm

theorem residual_power_block (f : ι → V) (r : ℕ) (hr : 0 < r)
    (hdim : r < Fintype.card ι) (S : Finset ι) (hS : S.card = r)
    (hSbound : (∑ i ∈ univ \ S, (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues i) ≤ 1)
    (path : List ι) :
    let g := residual (𝕜 := 𝕜) f path
    expectedTracePower (𝕜 := 𝕜) r g (r+r) ≤ (blockMeanBound (trace g))^r := by
  let g := residual (𝕜 := 𝕜) f path
  let hg := gram_isHermitian (𝕜 := 𝕜) g
  obtain ⟨D,hD,htail⟩ := (residual_tail_and_block f r hr hdim S hS hSbound path).1
  obtain ⟨xs,e,he,ho⟩ := sorted_eigenvalue_listing _ hg
  have hx := spectral_listing_nonneg g hg xs e he
  have hlen : r < xs.length := by
    have hc := Fintype.card_congr e
    simpa only [Fintype.card_fin, ← hc] using hdim
  obtain ⟨F,t,hF,ht,hin,hout,hEq⟩ := ordered_tail_certificate g r hg xs e he hx ho hlen
  have hcard : D.card ≤ F.card := by rw [hD,hF]
  have hFtail : (∑ i ∈ univ \ F, hg.eigenvalues i) ≤ 1 := by
    exact (contraction_spectral_tail_le g LinearMap.id (fun _ => le_rfl) hg hg D F
      hcard ht hin hout).trans htail
  let a := xs.take r
  let b := xs.drop r
  have hab : a++b = xs := List.take_append_drop r xs
  have hA : a.length = r := by simp [a, List.length_take, min_eq_left hlen.le]
  have hpa : ∀ x ∈ a, 0 ≤ x := fun x hxmem => hx x (List.mem_of_mem_take hxmem)
  have hpb : ∀ x ∈ b, 0 ≤ x := fun x hxmem => hx x (List.mem_of_mem_drop hxmem)
  have hB : b.sum ≤ 1 := hEq ▸ hFtail
  have hfull : xs.sum = trace g := by
    rw [trace_eq_spectral_sum g hg, ← e.sum_comp, ← List.sum_ofFn]
    simp only [← he, List.ofFn_get]
  have hhead : a.sum ≤ trace g := by
    rw [← hfull, ← hab, List.sum_append]
    exact le_add_of_nonneg_right (List.sum_nonneg hpb)
  have split_block (ys : List ℝ) (hys : ys = a++b) (es : Fin ys.length ≃ ι)
      (hes : ∀ j, ys.get j = hg.eigenvalues (es j)) (hos : Antitone ys.get) :
      expectedTracePower (𝕜 := 𝕜) r g (r+r) ≤ (blockMeanBound a.sum)^r := by
    subst ys
    exact ordered_spectral_power_block g r hr a b hA hpa hpb hB hg es hes hos
  have hpos : 0 ≤ blockMeanBound a.sum := by
    have hl : 0 ≤ Real.log (1+a.sum) := Real.log_nonneg (by linarith [List.sum_nonneg hpa])
    unfold blockMeanBound
    linarith
  exact (split_block xs hab.symm e he ho).trans
    (pow_le_pow_left₀ hpos (blockMeanBound_mono (List.sum_nonneg hpa) hhead) _)

theorem tracePower_after_tower_restarts (f : ι → V) (r : ℕ) (hr : 0 < r)
    (hdim : r < Fintype.card ι) (S : Finset ι) (hS : S.card = r)
    (hSbound : (∑ i ∈ univ \ S, (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues i) ≤ 1)
    (n k : ℕ) (hseed : expectedTracePower (𝕜 := 𝕜) r f k ≤ (48*expTower n)^r) :
    expectedTracePower (𝕜 := 𝕜) r f (k+(r+r)*n) ≤ (48:ℝ)^r := by
  induction n generalizing k with
  | zero => simpa [expTower] using hseed
  | succ n ih =>
    have hM : 0 < 48*expTower (n+1) := mul_pos (by norm_num)
      (lt_of_lt_of_le zero_lt_one (expTower_ge_one _))
    have hb := expectedTracePower_restart f r k (r+r) hr hM hseed (fun p =>
      residual_power_block f r hr hdim S hS hSbound (List.ofFn p))
    have hB : 0 ≤ blockMeanBound (48*expTower (n+1)) := by
      have hl : 0 ≤ Real.log (1+48*expTower (n+1)) := Real.log_nonneg (by linarith)
      unfold blockMeanBound
      linarith
    have hk := hb.trans (pow_le_pow_left₀ hB
      (by simpa only [expTower] using blockMeanBound_tower_step (expTower_ge_one n)) r)
    have hcount : k+(r+r)*(n+1) = k+(r+r)+(r+r)*n := by rw [Nat.mul_succ]; omega
    rw [hcount]
    exact ih (k+(r+r)) hk

theorem original_rpcholesky_unit_tail_power (f : ι → V) (r : ℕ) (hr : 0 < r)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j))
    (ho : Antitone xs.get) (hunit : (xs.drop r).sum = 1)
    (n : ℕ) (hn : (r:ℝ) ≤ expTower n) :
    expectedTracePower (𝕜 := 𝕜) r f ((r+r)*(1+n)) ≤ (48:ℝ)^r := by
  let h := gram_isHermitian (𝕜 := 𝕜) f
  have hx := spectral_listing_nonneg f h xs e he
  have hlen : r < xs.length := by
    by_contra! hh
    rw [List.drop_eq_nil_of_le hh, List.sum_nil] at hunit
    exact zero_ne_one hunit
  have hd : r < Fintype.card ι := by
    have hc := Fintype.card_congr e
    simpa only [Fintype.card_fin, ← hc] using hlen
  obtain ⟨S,t,hS,ht,hin,hout,hEq⟩ := ordered_tail_certificate f r h xs e he hx ho hlen
  let a := xs.take r
  let b := xs.drop r
  have hab : a++b = xs := List.take_append_drop r xs
  have split_seed (ys : List ℝ) (hys : ys = a++b) (es : Fin ys.length ≃ ι)
      (hes : ∀ j, ys.get j = h.eigenvalues (es j)) (hos : Antitone ys.get) :
      expectedTracePower (𝕜 := 𝕜) r f (r+r) ≤ (2*(r:ℝ))^r := by
    subst ys
    exact ordered_spectral_power_seed f r hr a b
      (by simp [a, List.length_take, min_eq_left hlen.le])
      (fun x hxmem => hx x (List.mem_of_mem_take hxmem))
      (fun x hxmem => hx x (List.mem_of_mem_drop hxmem)) hunit h es hes hos
  have hseed := (split_seed xs hab.symm e he ho).trans
    (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(r:ℝ))
      (by linarith [expTower_ge_one n] : 2*(r:ℝ) ≤ 48*expTower n) r)
  rw [Nat.mul_add, Nat.mul_one]
  exact tracePower_after_tower_restarts f r hr hd S hS (hEq.trans hunit).le n (r+r) hseed

end RPCholesky.LogarithmicRestart
#print axioms RPCholesky.LogarithmicRestart.block_power_bound
#print axioms RPCholesky.LogarithmicRestart.log_power_transfer
#print axioms RPCholesky.LogarithmicRestart.actual_history_block_power
#print axioms RPCholesky.LogarithmicRestart.ordered_spectral_power_block
#print axioms RPCholesky.LogarithmicRestart.ordered_spectral_power_seed
#print axioms RPCholesky.LogarithmicRestart.expectedTracePower_restart
#print axioms RPCholesky.LogarithmicRestart.original_rpcholesky_unit_tail_power
