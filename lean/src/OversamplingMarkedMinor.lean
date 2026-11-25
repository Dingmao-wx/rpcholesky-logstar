import OversamplingMarkedPath
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The local determinant identity for a marked minor after a scalar
Schur update. The marked block may be singular. -/

namespace RPCholesky.Oversampling

open Matrix
open scoped Matrix

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- Increasing the scalar pivot by one adds the determinant of the marked
block, with no invertibility assumption on that block. -/
theorem block_det_add_one (A : Matrix m m K) (B : Matrix m Unit K)
    (C : Matrix Unit m K) (d : K) :
    (fromBlocks A B C (d • (1 : Matrix Unit Unit K))).det =
      A.det + (fromBlocks A B C ((d-1) • (1 : Matrix Unit Unit K))).det := by
  let M := fromBlocks A B C ((d-1) • (1 : Matrix Unit Unit K))
  let j : m ⊕ Unit := Sum.inr ()
  let e : m ⊕ Unit → K := fun i => match i with
    | .inl _ => 0
    | .inr _ => 1
  have hp : updateRow M j (M j+e)=fromBlocks A B C (d • (1 : Matrix Unit Unit K)) := by
    ext i k
    rcases i with i | ⟨⟩ <;> rcases k with k | ⟨⟩ <;>
      simp [M, j, e, Matrix.updateRow_apply, Matrix.one_apply_eq]
  have hzero : updateRow M j e=fromBlocks A B 0 (1 : Matrix Unit Unit K) := by
    ext i k
    rcases i with i | ⟨⟩ <;> rcases k with k | ⟨⟩ <;>
      simp [M, j, e, Matrix.updateRow_apply, Matrix.one_apply_eq]
  rw [← hp, det_updateRow_add, updateRow_eq_self, hzero, det_fromBlocks_zero₂₁, det_one]
  ring

/-- Kernel-checked one-step marked-minor identity. In applications (d=1+H_{jj})
and (A-d^{-1}BC) is the new principal block of the signal residual. -/
theorem marked_minor_schur (A : Matrix m m K) (B : Matrix m Unit K)
    (C : Matrix Unit m K) (d : K) (hd : d≠0) :
    d*(A-d⁻¹ • (B*C)).det =
      A.det + (fromBlocks A B C ((d-1) • (1 : Matrix Unit Unit K))).det := by
  let T := fromBlocks (1 : Matrix m m K) ((-d⁻¹) • B) 0 (1 : Matrix Unit Unit K)
  let M := fromBlocks A B C (d • (1 : Matrix Unit Unit K))
  have hT : T.det=1 := by
    unfold T
    rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  have hmul : T*M=fromBlocks (A-d⁻¹ • (B*C)) 0 C (d • (1 : Matrix Unit Unit K)) := by
    unfold T M
    rw [fromBlocks_multiply]
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, mul_inv_cancel₀ hd, sub_eq_add_neg]
  have hdblock : (d • (1 : Matrix Unit Unit K)).det=d := by
    rw [det_unique]
    simp [Matrix.one_apply_eq]
  have hdet : d*(A-d⁻¹ • (B*C)).det=M.det := by
    have hh := congrArg Matrix.det hmul
    rw [det_mul,hT,one_mul,det_fromBlocks_zero₁₂,hdblock] at hh
    rw [mul_comm, ← hh]
  rw [hdet]
  exact block_det_add_one A B C d

/-- The elementary signal update inside the surviving coordinate block. -/
def signalStep {ι : Type*} (H : Matrix ι ι K) (j : ι) : Matrix ι ι K :=
  Matrix.of fun x y => H x y-(1+H j j)⁻¹*(H x j*H j y)

/-- On surviving coordinates the ordinary Schur update of (I+H)
is again the identity baseline plus the signal step. -/
theorem ordinary_update_flat_entry {ι : Type*} [DecidableEq ι]
    (H : Matrix ι ι K) (a b j : ι) (ha : a≠j) (hb : b≠j) :
    ((1 : Matrix ι ι K)+H) a b -
      ((1 : Matrix ι ι K)+H) a j * ((1 : Matrix ι ι K)+H) j b /
        ((1 : Matrix ι ι K)+H) j j =
      (1 : Matrix ι ι K) a b + signalStep H j a b := by
  simp [signalStep, Matrix.one_apply_ne ha, Matrix.one_apply_ne hb.symm, div_eq_mul_inv]
  ring


/-- The determinant identity with an actual finite subset of coordinate
indices. No rank or definiteness of the marked minor is assumed. -/
theorem signal_marked_minor {ι : Type*} [DecidableEq ι]
    (H : Matrix ι ι K) (D : Finset ι) (j : ι) (hj : j∉D) (hd : 1+H j j≠0) :
    (1+H j j)*((signalStep H j).submatrix
      (fun x : ↑D => x.val) (fun x : ↑D => x.val)).det =
      (H.submatrix (fun x : ↑D => x.val) (fun x : ↑D => x.val)).det +
      (H.submatrix (fun x : ↑(insert j D) => x.val) (fun x : ↑(insert j D) => x.val)).det := by
  let f : ↑D ⊕ Unit → ↑(insert j D)
    | .inl a => ⟨a.val, Finset.mem_insert_of_mem a.property⟩
    | .inr _ => ⟨j, Finset.mem_insert_self _ _⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hh := congrArg Subtype.val hab
    rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
    · exact congrArg Sum.inl (Subtype.ext hh)
    · change a.val=j at hh
      exact (hj (hh ▸ a.property)).elim
    · change j=b.val at hh
      exact (hj (hh.symm ▸ b.property)).elim
    · rfl
  have hf_surj : Function.Surjective f := by
    intro a
    rcases Finset.mem_insert.mp a.property with ha | ha
    · exact ⟨Sum.inr (), Subtype.ext ha.symm⟩
    · exact ⟨Sum.inl ⟨a.val,ha⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective f ⟨hf_inj,hf_surj⟩
  let A : Matrix (↑D) (↑D) K := H.submatrix Subtype.val Subtype.val
  let B : Matrix (↑D) Unit K := Matrix.of fun x _ => H x.val j
  let C : Matrix Unit (↑D) K := Matrix.of fun _ y => H j y.val
  let d := 1+H j j
  let M := H.submatrix (fun x : ↑(insert j D) => x.val) (fun x : ↑(insert j D) => x.val)
  have hmarked : (signalStep H j).submatrix
      (fun x : ↑D => x.val) (fun x : ↑D => x.val) = A-d⁻¹ • (B*C) := by
    ext x y
    simp [signalStep, A, B, C, d, Matrix.mul_apply, smul_eq_mul]
  have hblock : M.submatrix e e = fromBlocks A B C ((d-1) • (1 : Matrix Unit Unit K)) := by
    ext x y
    rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;>
      simp [M, e, f, A, B, C, d, Matrix.one_apply_eq]
  have he := Matrix.det_submatrix_equiv_self e M
  rw [hblock] at he
  change d*((signalStep H j).submatrix
    (fun x : ↑D => x.val) (fun x : ↑D => x.val)).det = A.det + M.det
  rw [hmarked, ← he]
  exact marked_minor_schur A B C d hd


end RPCholesky.Oversampling

#print axioms RPCholesky.Oversampling.block_det_add_one
#print axioms RPCholesky.Oversampling.marked_minor_schur
#print axioms RPCholesky.Oversampling.ordinary_update_flat_entry
#print axioms RPCholesky.Oversampling.signal_marked_minor

