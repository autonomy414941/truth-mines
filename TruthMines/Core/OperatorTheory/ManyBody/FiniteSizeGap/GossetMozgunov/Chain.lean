module

public import TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov.Weights
public import TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov.WindowBound
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SupportCalculus
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

/-- The computational basis of the periodic spin chain. -/
abbrev RingWord (m d : ℕ) := SpinWord (fun _ : ZMod m => d)

/-- Cyclic translation of the actual tensor sites. -/
def rotateWord {m d : ℕ} (k : ZMod m) : Equiv.Perm (RingWord m d) where
  toFun x i := x (i - k)
  invFun x i := x (i + k)
  left_inv x := by
    funext i
    exact congrArg x (add_sub_cancel_right i k)
  right_inv x := by
    funext i
    exact congrArg x (sub_add_cancel i k)

/-- The permutation matrix implementing cyclic translation on spin words. -/
noncomputable def translation {m d : ℕ} [NeZero m] (k : ZMod m) :
    SpinOp (fun _ : ZMod m => d) :=
  (Matrix.permMatrixHom (n := RingWord m d) (R := ℂ)) (rotateWord k)

/-- A translation-invariant nearest-neighbor chain of physical orthogonal
projections on the periodic ring. -/
structure PeriodicProjectorChain (m d : ℕ) [NeZero m] where
  edge : ZMod m → SpinOp (fun _ : ZMod m => d)
  hermitian : ∀ i, (edge i).IsHermitian
  idempotent : ∀ i, edge i * edge i = edge i
  supported : ∀ i, SupportedOn ({i, i + 1} : Finset (ZMod m)) (edge i)
  translated : ∀ i k, translation k * edge i * star (translation k) = edge (i + k)

variable {m d : ℕ} [NeZero m]

/-- Hamiltonian of the full physical periodic chain. -/
def PeriodicProjectorChain.hamiltonian (P : PeriodicProjectorChain m d) :
    SpinOp (fun _ : ZMod m => d) := ∑ i, P.edge i

/-- The Hamiltonian of the open n-site window starting at k. -/
def PeriodicProjectorChain.openWindow (P : PeriodicProjectorChain m d) (k : ZMod m)
    (n : ℕ) : SpinOp (fun _ : ZMod m => d) :=
  ∑ j ∈ Finset.range (n - 1), P.edge (k + (j : ZMod m))

/-- The frustration-free condition for a family of orthogonal projectors. -/
def PeriodicProjectorChain.FrustrationFree (P : PeriodicProjectorChain m d) : Prop :=
  ∃ x : RingWord m d → ℂ, x ≠ 0 ∧ ∀ i, (P.edge i).mulVec x = 0

/-- For a positive-semidefinite Hamiltonian, this inequality excludes
positive eigenvalues below the specified gap. -/
def GapCertificate (H : SpinOp (fun _ : ZMod m => d)) (ε : ℝ) : Prop :=
  (H * H - ε • H).PosSemidef

theorem translation_unitary (k : ZMod m) :
    translation (d := d) k ∈ Matrix.unitaryGroup (RingWord m d) ℂ := by
  let f := Matrix.permMatrixHom (n := RingWord m d) (R := ℂ)
  let p := rotateWord (d := d) k
  have hs : star (f p) = f p⁻¹ := by simp [f, Matrix.star_eq_conjTranspose]
  apply Matrix.mem_unitaryGroup_iff.mpr
  change f p * star (f p) = 1
  rw [hs, ← map_mul, mul_inv_cancel, map_one]

theorem edge_psd (P : PeriodicProjectorChain m d) (i : ZMod m) : (P.edge i).PosSemidef := by
  simpa only [P.idempotent i] using square_psd (P.hermitian i)

theorem hamiltonian_psd (P : PeriodicProjectorChain m d) : P.hamiltonian.PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ => edge_psd P i

/-- The weighted deformation of the open window with ℓ edges. -/
noncomputable def PeriodicProjectorChain.weightedWindow (P : PeriodicProjectorChain m d)
    (k : ZMod m) (ℓ : ℕ) : SpinOp (fun _ : ZMod m => d) :=
  ∑ j ∈ Finset.range ℓ, weight ℓ j • P.edge (k + (j : ZMod m))

theorem openWindow_psd (P : PeriodicProjectorChain m d) (k : ZMod m) (ℓ : ℕ) :
    (P.openWindow k (ℓ + 1)).PosSemidef := by
  rw [PeriodicProjectorChain.openWindow, Nat.add_sub_cancel]
  exact Matrix.posSemidef_sum _ fun _ _ => edge_psd P _

theorem weightedWindow_psd (P : PeriodicProjectorChain m d) (k : ZMod m) (ℓ : ℕ) :
    (P.weightedWindow k ℓ).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun j hj => (edge_psd P _).smul (weight_pos (Finset.mem_range.mp hj)).le

theorem weightedWindow_domination (P : PeriodicProjectorChain m d) (k : ZMod m) (ℓ : ℕ) :
    (((ℓ : ℝ) ^ 2) • P.openWindow k (ℓ + 1) - P.weightedWindow k ℓ).PosSemidef := by
  rw [PeriodicProjectorChain.openWindow, Nat.add_sub_cancel, PeriodicProjectorChain.weightedWindow,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h₁ : (j : ℝ) + 1 ≤ ℓ := by exact_mod_cast Nat.succ_le_of_lt hj'
  have h₂ : 0 ≤ (ℓ : ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hj'.le)
  have h₃ : (ℓ : ℝ) - j ≤ ℓ := sub_le_self _ (Nat.cast_nonneg _)
  have hW : weight ℓ j ≤ (ℓ : ℝ) ^ 2 :=
    (mul_le_mul h₁ h₃ h₂ (Nat.cast_nonneg _)).trans_eq (pow_two _).symm
  rw [← sub_smul]
  exact (edge_psd P _).smul (sub_nonneg.mpr hW)

theorem openWindow_translate (P : PeriodicProjectorChain m d) (k : ZMod m) (n : ℕ) :
    P.openWindow k n = translation k * P.openWindow 0 n * star (translation k) := by
  rw [PeriodicProjectorChain.openWindow, PeriodicProjectorChain.openWindow,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [zero_add, add_comm k (j : ZMod m)] using (P.translated (j : ZMod m) k).symm

theorem translated_gap (P : PeriodicProjectorChain m d) (n : ℕ) (ε : ℝ)
    (h : GapCertificate (P.openWindow 0 n) ε) (k : ZMod m) :
    GapCertificate (P.openWindow k n) ε := by
  let U : SpinOp (fun _ : ZMod m => d) := translation k
  let A := P.openWindow 0 n
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem (translation_unitary (d := d) k)
  have hSq : (U * A * star U) * (U * A * star U) = U * (A * A) * star U := by
    calc
      _ = U * A * (star U * U) * A * star U := by noncomm_ring
      _ = _ := by rw [hU, mul_one]; simp only [mul_assoc]
  unfold GapCertificate at h ⊢
  rw [openWindow_translate P k n]
  change ((U * A * star U) * (U * A * star U) - ε • (U * A * star U)).PosSemidef
  rw [hSq]
  have he : U * (A * A) * star U - ε • (U * A * star U) =
      U * (A * A - ε • A) * star U := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [he]
  exact h.mul_mul_conjTranspose_same U

theorem sum_openWindows (P : PeriodicProjectorChain m d) (ℓ : ℕ) :
    (∑ k, P.openWindow k (ℓ + 1)) = (ℓ : ℝ) • P.hamiltonian := by
  simp only [PeriodicProjectorChain.openWindow, Nat.add_sub_cancel]
  rw [Finset.sum_comm]
  have h (j : ℕ) : (∑ k, P.edge (k + (j : ZMod m))) = P.hamiltonian :=
    Equiv.sum_comp (Equiv.addRight (j : ZMod m)) P.edge
  simp only [h, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

theorem sum_weightedWindows (P : PeriodicProjectorChain m d) (ℓ : ℕ) :
    (∑ k, P.weightedWindow k ℓ) = (∑ j ∈ Finset.range ℓ, weight ℓ j) • P.hamiltonian := by
  simp only [PeriodicProjectorChain.weightedWindow]
  rw [Finset.sum_comm]
  have h (j : ℕ) : (∑ k, weight ℓ j • P.edge (k + (j : ZMod m))) = weight ℓ j • P.hamiltonian := by
    rw [← Finset.smul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (j : ZMod m)) P.edge
  simp only [h, Finset.sum_smul]

theorem nonadjacent_product_psd (P : PeriodicProjectorChain m d)
    (i k : ZMod m) (h0 : k ≠ 0) (h1 : k ≠ 1) (hneg : k ≠ -1) :
    (P.edge i * P.edge (i + k)).PosSemidef := by
  have hd : Disjoint ({i, i + 1} : Finset (ZMod m)) {i + k, i + k + 1} := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · apply h0; linear_combination -h
    · apply hneg; linear_combination -h
    · apply h1; linear_combination -h
    · apply h0; linear_combination -h
  have hPQ := (P.supported i).commute (P.supported (i + k)) hd
  have he : (P.edge i * P.edge (i + k))ᴴ * (P.edge i * P.edge (i + k)) =
      P.edge i * P.edge (i + k) := by
    calc
      _ = P.edge (i + k) * (P.edge i * P.edge i) * P.edge (i + k) := by
        simp only [Matrix.conjTranspose_mul, (P.hermitian i).eq, (P.hermitian (i + k)).eq, mul_assoc]
      _ = P.edge (i + k) * P.edge i * P.edge (i + k) := by rw [P.idempotent i]
      _ = _ := by rw [← hPQ.eq, mul_assoc, P.idempotent (i + k)]
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov
