import GramTraceDrift
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! At most one unit of unweighted orthonormal energy is lost per pivot. -/

namespace RPCholesky.Oversampling.GramPath

open Finset
open scoped BigOperators InnerProductSpace

variable {𝕜 V ι η : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype η]

theorem contraction_bessel (g : η → V) (hg : Orthonormal 𝕜 g)
    (L : V →ₗ[𝕜] V) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (p : V) :
    (∑ i, ‖⟪p,L (g i)⟫_𝕜‖^2) ≤ ‖p‖^2 := by
  classical
  let c (i : η) := ⟪p,L (g i)⟫_𝕜
  let S : ℝ := ∑ i, ‖c i‖^2
  let v := ∑ i, (star (c i)) • g i
  have hS : 0 ≤ S := sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : ‖v‖^2 = S := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 V]
    dsimp only [v,S]
    rw [hg.inner_sum]
    simp only [RCLike.star_def, RCLike.conj_conj, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  have hi : ⟪p,L v⟫_𝕜 = (S : 𝕜) := by
    dsimp only [v,S]
    rw [map_sum, inner_sum]
    simp only [map_smul, inner_smul_right]
    change (∑ i, star (c i)*c i) = _
    simp only [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_sum]
  have hb := (norm_inner_le_norm (𝕜 := 𝕜) p (L v)).trans
    (mul_le_mul_of_nonneg_left (hL v) (norm_nonneg p))
  rw [hi, RCLike.norm_ofReal, abs_of_nonneg hS, ← hv] at hb
  change S ≤ ‖p‖^2
  by_cases h : ‖v‖ = 0
  · rw [← hv,h,zero_pow (by decide)]
    positivity
  · have hnorm : ‖v‖ ≤ ‖p‖ := by
      exact le_of_mul_le_mul_right (by simpa [pow_two] using hb)
        (lt_of_le_of_ne (norm_nonneg v) (Ne.symm h))
    rw [← hv]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _

theorem orthonormal_loss_step (g : η → V) (hg : Orthonormal 𝕜 g)
    (L : V →ₗ[𝕜] V) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (p : V) :
    (∑ i, ‖L (g i)‖^2) - (∑ i, ‖reject (𝕜 := 𝕜) p (L (g i))‖^2) ≤ 1 := by
  simp only [norm_sq_reject, sum_sub_distrib, sub_sub_cancel, ← sum_div]
  by_cases hp : p = 0
  · simp [hp]
  · exact (div_le_one₀ (pow_pos (norm_pos_iff.mpr hp) _)).mpr
      (contraction_bessel g hg L hL p)

theorem orthonormal_loss_path (g : η → V) (hg : Orthonormal 𝕜 g)
    (f : ι → V) (path : List ι) (L : V →ₗ[𝕜] V) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    (∑ i, ‖L (g i)‖^2) - (∑ i, ‖projector (𝕜 := 𝕜) f path (L (g i))‖^2) ≤
      (path.length:ℝ) := by
  induction path generalizing f L with
  | nil => simp [projector]
  | cons j rest ih =>
    let L' := (reject (𝕜 := 𝕜) (f j)).comp L
    have hc (x : V) : ‖L' x‖ ≤ ‖x‖ := (norm_reject_le (𝕜 := 𝕜) (f j) (L x)).trans (hL x)
    have h₁ := orthonormal_loss_step g hg L hL (f j)
    have h₂ := ih (advance (𝕜 := 𝕜) f j) L' hc
    change (∑ i, ‖L (g i)‖^2) - (∑ i, ‖L' (g i)‖^2) ≤ 1 at h₁
    change (∑ i, ‖L (g i)‖^2) -
      (∑ i, ‖projector (𝕜 := 𝕜) (advance (𝕜 := 𝕜) f j) rest (L' (g i))‖^2) ≤
        ((rest.length+1:ℕ):ℝ)
    push_cast
    linarith only [h₁,h₂]

end RPCholesky.Oversampling.GramPath

#print axioms RPCholesky.Oversampling.GramPath.contraction_bessel
#print axioms RPCholesky.Oversampling.GramPath.orthonormal_loss_path
