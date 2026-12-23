module

public import TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov.Chain
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The isolated open chain and the periodic ground energy

The open Hamiltonian acts on its own (n)-site space. Lifting it through
the existing spin tensor-factor embedding preserves the gap certificate
in both directions.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

variable {m d : ℕ} [NeZero m]

/-- The first `n` sites in the periodic labeling. -/
def openSites (m n : ℕ) : Finset (ZMod m) :=
  (Finset.range n).image fun j : ℕ => (j : ZMod m)

omit [NeZero m] in
theorem openSites_card {n : ℕ} (hn : n ≤ m) : (openSites m n).card = n := by
  rw [openSites, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' := (Finset.mem_range.mp hi).trans_le hn
  have hj' := (Finset.mem_range.mp hj).trans_le hn
  simpa only [ZMod.val_cast_of_lt hi', ZMod.val_cast_of_lt hj'] using congrArg ZMod.val hij

theorem openWindow_supported (P : PeriodicProjectorChain m d) (n : ℕ) :
    SupportedOn (openSites m n) (P.openWindow 0 n) := by
  unfold PeriodicProjectorChain.openWindow
  apply supportedOn_sum
  intro j hj
  rw [zero_add]
  apply (P.supported (j : ZMod m)).mono
  intro i hi
  have h := Finset.mem_range.mp hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  · rw [← Nat.cast_succ]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

/-- The physical open-window Hamiltonian on just the active tensor factors. -/
def PeriodicProjectorChain.isolatedWindow [NeZero d] (P : PeriodicProjectorChain m d) (n : ℕ) :
    Matrix (WordOn (fun _ => d) (openSites m n)) (WordOn (fun _ => d) (openSites m n)) ℂ :=
  spinExtract (openSites m n) (fun _ => 0) (P.openWindow 0 n)

theorem isolatedWindow_lift [NeZero d] (P : PeriodicProjectorChain m d) (n : ℕ) :
    spinLift (openSites m n) (P.isolatedWindow n) = P.openWindow 0 n :=
  (openWindow_supported P n).spinLift_extract (fun _ => 0)

theorem isolatedWindow_psd [NeZero d] (P : PeriodicProjectorChain m d) (n : ℕ) :
    (P.isolatedWindow n).PosSemidef := by
  have h : (P.openWindow 0 n).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => edge_psd P (0 + (j : ZMod m))
  exact h.submatrix (fun x => (splitSpinSites (fun _ => d) (openSites m n)).symm (x, fun _ => 0))

/-- Tensoring the isolated window by the identity preserves exactly
the positive spectral lower bound. -/
theorem isolatedWindow_gap_iff [NeZero d] (P : PeriodicProjectorChain m d) (n : ℕ) (ε : ℝ) :
    GapCertificate (P.openWindow 0 n) ε ↔
      (P.isolatedWindow n * P.isolatedWindow n - ε • P.isolatedWindow n).PosSemidef := by
  let X := openSites m n
  let A := P.isolatedWindow n
  let e := splitSpinSites (fun _ : ZMod m => d) X
  let D := A * A - ε • A
  unfold GapCertificate
  rw [← isolatedWindow_lift P n, ← spinLift_mul]
  change (Kitaev.inflate e (A * A) - ε • Kitaev.inflate e A).PosSemidef ↔ D.PosSemidef
  have hs : Kitaev.inflate e (ε • A) = ε • Kitaev.inflate e A :=
    Kitaev.inflate_smul e (ε : ℂ) A
  rw [← hs, ← Kitaev.inflate_sub]
  change (Kitaev.inflate e D).PosSemidef ↔ D.PosSemidef
  constructor
  · intro h
    have hsub := h.submatrix (fun x => e.symm (x, fun _ => 0))
    have he : (Kitaev.inflate e D).submatrix
        (fun x => e.symm (x, fun _ => 0)) (fun x => e.symm (x, fun _ => 0)) = D := by
      ext i j
      simp [Matrix.submatrix_apply, Kitaev.inflate_apply]
    rwa [he] at hsub
  · intro h
    have hI : (1 : Matrix (WordOff (fun _ => d) X) (WordOff (fun _ => d) X) ℂ).PosSemidef :=
      Matrix.PosSemidef.one
    exact (h.kronecker hI).submatrix e

theorem hamiltonian_has_zero_eigenvalue (P : PeriodicProjectorChain m d)
    (hff : P.FrustrationFree) :
    ∃ i, (hamiltonian_psd P).isHermitian.eigenvalues i = 0 := by
  obtain ⟨x, hx, he⟩ := hff
  have hxH : P.hamiltonian.mulVec x = 0 := by
    rw [PeriodicProjectorChain.hamiltonian, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => he i
  have hd := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, hxH⟩
  rw [(hamiltonian_psd P).isHermitian.det_eq_prod_eigenvalues] at hd
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hd
  exact ⟨i, Complex.ofReal_injective (hi.trans Complex.ofReal_zero.symm)⟩

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov
