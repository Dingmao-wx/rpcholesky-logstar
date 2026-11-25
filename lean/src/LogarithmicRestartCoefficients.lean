import LogarithmicRestart
import Mathlib.Data.Nat.Factorial.Basic

/-! Elementary symmetric estimates for a head of arbitrary scale and a
tail of bounded mass. -/

namespace RPCholesky.LogarithmicRestart

open Finset
open scoped BigOperators

/-- The elementary symmetric polynomial, evaluated on a list of eigenvalues. -/
noncomputable def elementary : List ℝ → ℕ → ℝ
  | _, 0 => 1
  | [], _+1 => 0
  | a::rest, k+1 => elementary rest (k+1)+a*elementary rest k

private theorem two_terms_le_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    b^(k+1)+(k+1:ℕ)*a*b^k ≤ (b+a)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [pow_succ (b+a) (k+1)]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (add_nonneg hb ha))
    push_cast
    rw [pow_succ b (k+1), pow_succ b k]
    have hh := mul_nonneg (mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg a))
      (pow_nonneg hb k)
    nlinarith only [hh]

/-- The diagonal-free tail coefficient is controlled by its mass. -/
theorem factorial_mul_elementary_le (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (k : ℕ) :
    (k.factorial:ℝ)*elementary a k ≤ a.sum^k := by
  induction a generalizing k with
  | nil =>
    cases k with
    | zero => simp [elementary]
    | succ k => simp [elementary]
  | cons x rest ih =>
    cases k with
    | zero => simp [elementary]
    | succ k =>
      have hx := ha x (by simp)
      have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => ha x (List.mem_cons_of_mem _ hx)
      have hb : 0 ≤ rest.sum := List.sum_nonneg hrest
      have hk : 0 ≤ ((k+1:ℕ):ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx
      calc
        _ = ((k+1).factorial:ℝ)*elementary rest (k+1) +
            ((k+1:ℕ):ℝ)*x*((k.factorial:ℝ)*elementary rest k) := by
          rw [elementary, mul_add]
          congr 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
        _ ≤ rest.sum^(k+1)+((k+1:ℕ):ℝ)*x*rest.sum^k :=
          add_le_add (ih hrest (k+1)) (mul_le_mul_of_nonneg_left (ih hrest k) hk)
        _ ≤ (x::rest).sum^(k+1) := by simpa [List.sum_cons, add_comm] using two_terms_le_pow hx hb k

theorem factorial_real_pos (k : ℕ) : 0 < (k.factorial:ℝ) := by
  exact_mod_cast Nat.factorial_pos k

theorem list_prod_map_add_mono (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (a.map (fun x => x+u)).prod ≤ (a.map (fun x => x+v)).prod := by
  induction a with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hx := ha x (by simp)
    have hp : 0 ≤ (rest.map (fun x => x+u)).prod := by
      rw [← List.ofFn_get (rest.map (fun x => x+u)), List.prod_ofFn]
      apply prod_nonneg
      intro i _
      have hm := List.get_mem (rest.map (fun x => x+u)) i
      rcases List.mem_map.mp hm with ⟨z,hz,he⟩
      rw [← he]
      exact add_nonneg (ha z (List.mem_cons_of_mem _ hz)) hu
    exact mul_le_mul (add_le_add_left huv x) (ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)))
      hp (add_nonneg hx (hu.trans huv))

/-- Separate the contribution of the bounded-mass tail without expanding
or bounding the head eigenvalues by a common maximum. -/
theorem elementary_append_le (a b : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x)
    (hb : ∀ x ∈ b, 0 ≤ x) {B : ℝ} (hB : 0 ≤ B) (hsum : b.sum ≤ B) (q : ℕ) :
    elementary (a++b) (a.length+q) ≤
      (B^q/(q.factorial:ℝ)) * (a.map (fun x => x+B/((q+1:ℕ):ℝ))).prod := by
  induction a generalizing q with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add, List.map_nil, List.prod_nil, mul_one]
    apply (le_div_iff₀ (factorial_real_pos q)).mpr
    rw [mul_comm]
    exact (factorial_mul_elementary_le b hb q).trans
      (pow_le_pow_left₀ (List.sum_nonneg hb) hsum _)
  | cons x rest ih =>
    have hx := ha x (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hq : 0 < ((q+1:ℕ):ℝ) := by positivity
    have hq' : 0 ≤ B/((q+2:ℕ):ℝ) := div_nonneg hB (Nat.cast_nonneg _)
    have hu : B/((q+2:ℕ):ℝ) ≤ B/((q+1:ℕ):ℝ) :=
      div_le_div_of_nonneg_left hB hq (by push_cast; linarith)
    have hleft := (ih hrest (q+1)).trans <|
      mul_le_mul_of_nonneg_left (list_prod_map_add_mono rest hrest hq' hu)
        (div_nonneg (pow_nonneg hB _) (factorial_real_pos _).le)
    have hright := mul_le_mul_of_nonneg_left (ih hrest q) hx
    simp only [List.cons_append, List.length_cons, show rest.length+1+q=rest.length+q+1 by omega,
      elementary, List.map_cons, List.prod_cons]
    have hh := add_le_add hleft hright
    rw [← Nat.add_assoc] at hh
    refine hh.trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
    ring

end RPCholesky.LogarithmicRestart

#print axioms RPCholesky.LogarithmicRestart.factorial_mul_elementary_le
#print axioms RPCholesky.LogarithmicRestart.elementary_append_le
