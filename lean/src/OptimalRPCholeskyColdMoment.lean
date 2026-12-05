import TraceMomentMatrix

/-! Matrix statement of the initial trace moment for unit spectral tail. -/

namespace RPCholesky.LogarithmicRestart

open Finset RPCholesky.Oversampling.GramPath
open scoped Matrix BigOperators InnerProductSpace ComplexOrder

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

theorem original_rpcholesky_psd_cold_moment (A : Matrix ι ι 𝕜) (hA : A.PosSemidef)
    (r : ℕ) (hr : 0 < r) (xs : List ℝ) (e : Fin xs.length ≃ ι)
    (he : ∀ j, xs.get j = hA.1.eigenvalues (e j)) (ho : Antitone xs.get)
    (hunit : (xs.drop r).sum = 1) :
    matrixExpectedTracePower r A (2*r) ≤ (2*(r:ℝ))^r := by
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  let f (j : ι) : EuclideanSpace 𝕜 ι := (WithLp.equiv 2 (ι → 𝕜)).symm fun i => B i j
  have hg : gram (𝕜 := 𝕜) f = A := by
    rw [hB]
    ext i j
    change ⟪f i, f j⟫_𝕜 = (Bᴴ * B) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
    unfold dotProduct
    apply sum_congr rfl
    intro k _
    change B k j * star (B k i) = star (B k i) * B k j
    exact mul_comm _ _
  have transfer (G : Matrix ι ι 𝕜) (hG : G.IsHermitian)
      (hGf : gram (𝕜 := 𝕜) f = G) (hEigen : ∀ j, xs.get j = hG.eigenvalues (e j)) :
      matrixExpectedTracePower r G (2*r) ≤ (2*(r:ℝ))^r := by
    subst G
    rw [matrixExpectedTracePower_gram, two_mul]
    let a := xs.take r
    let b := xs.drop r
    have hab : a++b = xs := List.take_append_drop r xs
    have hlen : r < xs.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [List.drop_eq_nil_of_le h, List.sum_nil] at hunit
      exact zero_ne_one hunit
    have hpos := spectral_listing_nonneg f hG xs e hEigen
    have split (ys : List ℝ) (hys : ys = a++b) (es : Fin ys.length ≃ ι)
        (hes : ∀ j, ys.get j = hG.eigenvalues (es j)) (hos : Antitone ys.get) :
        expectedTracePower (𝕜 := 𝕜) r f (r+r) ≤ (2*(r:ℝ))^r := by
      subst ys
      exact ordered_spectral_power_seed f r hr a b
        (by simp [a, List.length_take, min_eq_left hlen.le])
        (fun x hx => hpos x (List.mem_of_mem_take hx))
        (fun x hx => hpos x (List.mem_of_mem_drop hx)) hunit hG es hes hos
    exact split xs hab.symm e hEigen ho
  exact transfer A hA.1 hg he

#print axioms original_rpcholesky_psd_cold_moment

end RPCholesky.LogarithmicRestart
