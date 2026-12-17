import LogarithmicRestartScale
import LogarithmicRestartZero

/-! The relative bound with an arbitrary spectral tail. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype ι] [DecidableEq ι]

private theorem tail_le_scaled (f : ι → V) (c : 𝕜) (r : ℕ)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j))
    (ho : Antitone xs.get) (hx : r < xs.length)
    (ys : List ℝ) (e' : Fin ys.length ≃ ι)
    (he' : ∀ j, ys.get j =
      (gram_isHermitian (𝕜 := 𝕜) (fun i => c • f i)).eigenvalues (e' j))
    (ho' : Antitone ys.get) (hy : r < ys.length) :
    (ys.drop r).sum ≤ ‖c‖^2 * (xs.drop r).sum := by
  let g := fun i => c • f i
  let hf := gram_isHermitian (𝕜 := 𝕜) f
  let hg := gram_isHermitian (𝕜 := 𝕜) g
  obtain ⟨S,t,hS,ht,hin,hout,hEq⟩ := ordered_tail_certificate f r hf xs e he
    (spectral_listing_nonneg f hf xs e he) ho hx
  obtain ⟨D,u,hD,hu,hdi,hdo,hEq'⟩ := ordered_tail_certificate g r hg ys e' he'
    (spectral_listing_nonneg g hg ys e' he') ho' hy
  have hcard : S.card ≤ D.card := by rw [hS,hD]
  let L : V →ₗ[𝕜] V := c • LinearMap.id
  rw [← hEq, ← hEq']
  exact spectral_tail_le_of_norm_bound f L ‖c‖ (fun v => (norm_smul c v).le)
    hf hg S D hcard hu hdi hdo

theorem relative_from_unit_bound (f : ι → V) (r : ℕ)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j))
    (horder : Antitone xs.get)
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) (hrk : r ≤ K)
    (unit_bound : ∀ (g : ι → V) (ys : List ℝ) (e' : Fin ys.length ≃ ι),
      (∀ j, ys.get j = (gram_isHermitian (𝕜 := 𝕜) g).eigenvalues (e' j)) →
      Antitone ys.get → (ys.drop r).sum = 1 →
      expectedTrace (𝕜 := 𝕜) g (min (Fintype.card ι) K) ≤ 1+ε) :
    expectedTrace (𝕜 := 𝕜) f (min (Fintype.card ι) K) ≤ (1+ε)*(xs.drop r).sum := by
  let h := gram_isHermitian (𝕜 := 𝕜) f
  let τ := (xs.drop r).sum
  have hx := spectral_listing_nonneg f h xs e he
  have ht : 0 ≤ τ := List.sum_nonneg fun x hxmem => hx x (List.mem_of_mem_drop hxmem)
  change expectedTrace (𝕜 := 𝕜) f (min (Fintype.card ι) K) ≤ (1+ε)*τ
  have hcx : xs.length = Fintype.card ι := by simpa using Fintype.card_congr e
  have hmono := actual_expected_trace_antitone (𝕜 := 𝕜) f
  by_cases hcap : Fintype.card ι ≤ K
  · rw [min_eq_left hcap, exact_if_spectral_tail_zero f (Fintype.card ι) xs e he
      (by rw [← hcx]; simp)]
    positivity
  rw [min_eq_right (Nat.le_of_not_ge hcap)]
  rcases ht.eq_or_lt with ht0 | htpos
  · have hz := exact_if_spectral_tail_zero f r xs e he ht0.symm
    exact (hmono hrk).trans (by rw [hz, ← ht0, mul_zero])
  have hlen : r < xs.length := by
    by_contra! hh
    unfold τ at htpos
    rw [List.drop_eq_nil_of_le hh, List.sum_nil] at htpos
    exact (lt_irrefl _ htpos)
  let d := Real.sqrt τ
  have hd : 0 < d := Real.sqrt_pos.2 htpos
  have hd2 : d^2 = τ := Real.sq_sqrt ht
  let c : 𝕜 := (d⁻¹ : ℝ)
  have hc : c ≠ 0 := RCLike.ofReal_ne_zero.mpr (inv_ne_zero hd.ne')
  let g : ι → V := fun i => c • f i
  let hg := gram_isHermitian (𝕜 := 𝕜) g
  obtain ⟨ys,e',he',horder'⟩ := sorted_eigenvalue_listing _ hg
  have hy : r < ys.length := by
    have hcy : ys.length = Fintype.card ι := by simpa using Fintype.card_congr e'
    rwa [hcy, ← hcx]
  have hs₁ := tail_le_scaled f c r xs e he horder hlen ys e' he' horder' hy
  have hback : (fun i => c⁻¹ • g i) = f := by
    funext i
    simp [g, smul_smul, hc]
  have hs₂ := tail_le_scaled g c⁻¹ r ys e' he' horder' hy xs e
    (by simpa only [hback] using he) horder hlen
  have hnrm : ‖c‖ = d⁻¹ := by
    change ‖((d⁻¹ : ℝ) : 𝕜)‖ = _
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hd)]
  rw [hnrm, inv_pow, hd2, inv_mul_cancel₀ htpos.ne'] at hs₁
  have hrev : ‖c⁻¹‖^2 = τ := by rw [norm_inv, hnrm, inv_inv, hd2]
  have hunit : (ys.drop r).sum = 1 := le_antisymm hs₁ (by
    rw [hrev, ← mul_one τ] at hs₂
    exact (mul_le_mul_left htpos).mp (by simpa only [mul_one] using hs₂))
  have hh := unit_bound g ys e' he' horder' hunit
  rw [min_eq_right (Nat.le_of_not_ge hcap)] at hh
  change expectedTrace (𝕜 := 𝕜) (fun i => c • f i) K ≤ 1+ε at hh
  rw [expectedTrace_scale c hc, hnrm, inv_pow, hd2, inv_mul_eq_div] at hh
  exact (div_le_iff₀ htpos).mp hh

theorem original_rpcholesky_relative_spectral_tail (f : ι → V) (r : ℕ) (hr : 0 < r)
    (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = (gram_isHermitian (𝕜 := 𝕜) f).eigenvalues (e j))
    (horder : Antitone xs.get)
    {ε : ℝ} (hε : 0 < ε) (n s : ℕ) (hn : (r:ℝ) ≤ expTower n)
    (hs : 48*(r:ℝ)/ε ≤ (s:ℝ)) :
    expectedTrace (𝕜 := 𝕜) f (min (Fintype.card ι) (2*r*(1+n)+s)) ≤
      (1+ε)*(xs.drop r).sum := by
  apply relative_from_unit_bound f r xs e he horder hε _ (by nlinarith)
  intro g ys e' he' ho' hu
  by_cases hcap : Fintype.card ι ≤ 2*r*(1+n)+s
  · have hcy : ys.length = Fintype.card ι := by simpa using Fintype.card_congr e'
    rw [min_eq_left hcap, exact_if_spectral_tail_zero g (Fintype.card ι) ys e' he'
      (by rw [← hcy]; simp)]
    positivity
  rw [min_eq_right (Nat.le_of_not_ge hcap)]
  exact original_rpcholesky_relative_unit_tail g r hr ys e' he' ho' hu hε n s hn hs

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.original_rpcholesky_relative_spectral_tail
