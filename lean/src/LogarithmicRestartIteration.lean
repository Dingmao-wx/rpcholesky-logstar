import LogarithmicRestartBlock
import UniformCooling

/-! Iteration of the logarithmic block estimate, followed by the standard
constant-factor cooling estimate. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

theorem blockMeanBound_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    blockMeanBound x ≤ blockMeanBound y := by
  have hl := Real.log_le_log (by linarith : 0 < 1+x) (add_le_add_left hxy 1)
  unfold blockMeanBound
  linarith

theorem blockMeanBound_jensen {Ω : Type*} [Fintype Ω] (w T : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1) (hT : ∀ ω, 0 ≤ T ω) :
    (∑ ω, w ω*blockMeanBound (T ω)) ≤ blockMeanBound (∑ ω, w ω*T ω) := by
  classical
  have hl := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn
    (t := univ) (w := w) (p := fun ω => (1:ℝ)+T ω)
    (fun ω _ => hw ω) hs
    (fun ω _ => (show (1:ℝ)+T ω ∈ Set.Ioi 0 from by change 0 < 1+T ω; linarith [hT ω]))
  simp only [smul_eq_mul, mul_add, mul_one, sum_add_distrib, hs] at hl
  unfold blockMeanBound
  have he : (∑ ω, w ω*(1+4*(1+Real.log (1+T ω)))) =
      1+4*(1+∑ ω, w ω*Real.log (1+T ω)) := by
    have hterm (ω : Ω) : w ω*(1+4*(1+Real.log (1+T ω))) =
        w ω + 4*w ω + 4*(w ω*Real.log (1+T ω)) := by ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum, hs]
    ring
  rw [he]
  linarith

/-- The tower inverse is the iterated logarithm, from threshold one. -/
noncomputable def expTower : ℕ → ℝ
  | 0 => 1
  | n+1 => Real.exp (expTower n)

theorem expTower_ge_one (n : ℕ) : 1 ≤ expTower n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Real.one_le_exp (by linarith : 0 ≤ expTower n)

theorem blockMeanBound_tower_step {b : ℝ} (hb : 1 ≤ b) :
    blockMeanBound (48*Real.exp b) ≤ 48*b := by
  have h₁ : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  have h₂ : 1+48*Real.exp b ≤ 49*Real.exp b := by linarith
  have hlog := Real.log_le_log (show 0 < 1+48*Real.exp b by positivity) h₂
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have h49 : Real.log 49 ≤ 6 := by
    apply (Real.log_le_log (by norm_num : (0:ℝ)<49) (by norm_num : (49:ℝ)≤64)).trans
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num at h2 ⊢
    linarith
  unfold blockMeanBound
  linarith

theorem mean_after_logarithmic_blocks (n : ℕ) (M : ℕ → ℝ)
    (hnonneg : ∀ i, 0 ≤ M i)
    (hblock : ∀ i, M (i+1) ≤ blockMeanBound (M i))
    (hstart : M 0 ≤ 48*expTower n) :
    M n ≤ 48 := by
  induction n generalizing M with
  | zero => simpa [expTower] using hstart
  | succ n ih =>
    have hfirst :=
      (hblock 0).trans ((blockMeanBound_mono (hnonneg 0) hstart).trans
        (blockMeanBound_tower_step (expTower_ge_one n)))
    exact ih (fun i => M (i+1)) (fun i => hnonneg (i+1)) (fun i => hblock (i+1)) hfirst

theorem relative_after_tower_blocks {r : ℕ} (hr : 0 < r) {ε : ℝ} (he : 0 < ε)
    (f : ℕ → ℝ) (hpos : ∀ i, 0 ≤ f i) (hmono : Antitone f)
    (hblock : ∀ t, f (t+2*r) ≤ blockMeanBound (f t))
    (hseed : f (2*r) ≤ 2*(r:ℝ))
    (hstep : ∀ t, 1 < f (t+1) →
      f (t+1) ≤ f t - (f t-1)^2/((r:ℝ)*f t))
    (n s : ℕ) (hn : (r:ℝ) ≤ expTower n) (hs : 48*(r:ℝ)/ε ≤ (s:ℝ)) :
    f (2*r*(1+n)+s) ≤ 1+ε := by
  have hM : f (2*r*(1+n)) ≤ 48 := by
    let M := fun i => f (2*r*(1+i))
    have hnext (i : ℕ) : M (i+1) ≤ blockMeanBound (M i) := by
      dsimp [M]
      rw [show 2*r*(1+(i+1)) = 2*r*(1+i)+2*r by ring]
      exact hblock _
    have hstart : M 0 ≤ 48*expTower n := by
      dsimp [M]
      simp only [add_zero, mul_one]
      refine hseed.trans ?_
      linarith [expTower_ge_one n]
    exact mean_after_logarithmic_blocks n M (fun i => hpos _) hnext hstart
  let k := 2*r*(1+n)
  let g := fun i => f (k+i)
  have hg : Antitone g := fun a b hab => hmono (Nat.add_le_add_left hab k)
  have hgs (t : ℕ) (h : 1 < g (t+1)) :
      g (t+1) ≤ g t - (g t-1)^2/((r:ℝ)*g t) := by
    simpa only [g, ← Nat.add_assoc] using hstep (k+t) h
  simpa [g, k] using RPCholesky.relative_trace_after_warm_start
    (p := (r:ℝ)) (by exact_mod_cast hr) (B := 1) (L := 48)
    (by norm_num) (by norm_num) he g hg (by simpa [g,k] using hM) hgs s hs

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.blockMeanBound_jensen
#print axioms RPCholesky.LogarithmicRestart.mean_after_logarithmic_blocks
#print axioms RPCholesky.LogarithmicRestart.relative_after_tower_blocks
