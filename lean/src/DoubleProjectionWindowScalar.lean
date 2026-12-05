import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace RPCholesky.DoubleProjectionWindowScalar

theorem min_lipschitz {a b c d : ℝ} :
    |min a b - min c d| ≤ |a - c| + |b - d| := by
  exact (abs_min_sub_min_le_max a b c d).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

theorem max_sub_zero_ge (x t : ℝ) : max (x - t) 0 ≥ x - t := le_max_left _ _

theorem overlap_energy {s m e : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hdecomp : s ≤ m + e) (hsmall : 2 * e ≤ s) : s ^ 2 / 4 ≤ m ^ 2 := by
  have hlower : s / 2 ≤ m := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hlower) (by linarith : 0 ≤ m + s / 2)]

theorem mean_cutoff {mass loss c U : ℝ} (hMass : c * U ≤ mass)
    (hLoss : loss ≤ c * U / 2) : c * U / 2 ≤ mass - loss := by
  linarith

#print axioms min_lipschitz
#print axioms max_sub_zero_ge
#print axioms overlap_energy
#print axioms mean_cutoff

end RPCholesky.DoubleProjectionWindowScalar
