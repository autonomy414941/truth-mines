import TruthMines.CubicSurfaces.Partial

/-! # Determinant identity for simultaneous residue gains -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m] {F : Form}
  {z : Slot m → L} {c : Fin m → L}

omit [NeZero m] in
lemma jac_entry (b : Basis (Slot m) L Ω[L⁄ℚ]) (f : Slot m → L) (i j : Slot m) :
    b.toMatrix (fun j => dlog ℚ (f j)) i j = logDer (deriv b i) (f j) := by
  rw [Basis.toMatrix_apply,dlog,map_smul,Finsupp.smul_apply,smul_eq_mul]
  rfl

theorem Model.determinant (s : Model F z c) (h : F.IsHomogeneous 3) (a : Mode m) :
    jac F z c a = (kaehlerBasis s.basis).det (fun j => dlog ℚ (functions z c a j)) := by
  symm
  let b := kaehlerBasis s.basis
  let A := b.toMatrix (fun j => dlog ℚ (functions z c a j))
  change A.det = _
  have h₁ (i : Fin m) (j : Fin 2) : A (some (i,j)) none = 0 := by
    rw [show A (some (i,j)) none = _ from jac_entry _ _ _ _,functions,logDer]
    simp [b,deriv_apply]
  have h₂ (i : Fin m) (j : Fin 2) (k : Fin m) (r : Fin 2) (hl : k < i) :
      A (some (i,j)) (some (k,r)) = 0 := by
    unfold A
    rw [jac_entry]
    exact s.off_block a i k hl j r
  rw [det_blocks h₁ h₂,jac]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ => ?_)
  · unfold A
    rw [jac_entry,functions,logDer]
    simp [b,deriv_apply]
  · unfold blockDet A
    simp only [jac_entry]
    exact s.area_eq h i a

end CubicSurfaces
