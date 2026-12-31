module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantReciprocal

/-! # Projective height classes of lifts of the full normal rational quartic -/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- Change a lift by scaling its height and adding a coordinate function of the quartic. -/
def changeHeight (φ : F9 →+* K) (a : K) (d : Fin 5 → K) (h : Fin 10 → K) (i : Fin 10) : K :=
  a * h i + ∑ j, d j * φ (base i j)

/-- Equality of projective heights modulo the coordinate functions of the quartic. -/
def SameHeightClass (φ : F9 →+* K) (h g : Fin 10 → K) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∃ d : Fin 5 → K, h = changeHeight φ a d g

private theorem reciprocal_change (φ : F9 →+* K) {h : Fin 10 → K} (a : K) (ha : a ≠ 0)
    (d : Fin 5 → K) (hr : ReciprocalClass φ h) : ReciprocalClass φ (changeHeight φ a d h) := by
  obtain ⟨s,hs,b,hb,c,hc⟩ := hr
  refine ⟨s,hs,a*b,mul_ne_zero ha hb,fun j => a*c j + d j, fun i => ?_⟩
  let p := if hi : i.val < 9 then (φ (node ⟨i.val,hi⟩)-s)⁻¹ else 0
  have he := hc i
  change h i = (∑ j, c j * φ (base i j)) + b*p at he
  change a*h i + (∑ j, d j * φ (base i j)) = (∑ j, (a*c j + d j)*φ (base i j)) + (a*b)*p
  rw [he]
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  ring

/-- The four predicates in the conjugate-secant classification are intrinsic
to the projective height class. -/
theorem height_class_invariants (φ : F9 →+* K) {h g : Fin 10 → K} (hc : SameHeightClass φ h g) :
    (IsArc (normalLift φ h) ↔ IsArc (normalLift φ g)) ∧
    (ReciprocalClass φ h ↔ ReciprocalClass φ g) ∧
    (LiesOnNRC (normalLift φ h) ↔ LiesOnNRC (normalLift φ g)) ∧
    ((∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel (normalLift φ h) 2 y) ↔
      ∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel (normalLift φ g) 2 y) := by
  obtain ⟨a,ha,d,rfl⟩ := hc
  let P : Matrix (Fin 6) (Fin 6) K := Matrix.of (Fin.cons (Fin.cons a d)
    (fun i : Fin 5 => Pi.single i.succ 1))
  let s : Fin 11 → K := Fin.cons a⁻¹ (fun _ => 1)
  have minor : P.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [P, Matrix.submatrix, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero, minor, Matrix.det_one]
    simpa [P,Pi.single_apply] using ha
  have hs (i : Fin 11) : s i ≠ 0 := by
    cases i using Fin.cases <;> simp [s,ha]
  have he : normalLift φ (changeHeight φ a d g) = fun i => s i • P.mulVec (normalLift φ g i) := by
    funext i j
    cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp [s,P,normalLift,ha]
    | succ i =>
      cases j using Fin.cases <;> simp [s,P,normalLift,changeHeight,Matrix.mulVec,dotProduct,
        Pi.single_apply, Fin.sum_univ_succ, ite_mul]
  rw [he,isArc_transform_iff hP hs,liesOnNRC_transform_iff hP hs,inChowdhuryLeftKernel_transform_iff hP hs]
  refine ⟨Iff.rfl,⟨?_,reciprocal_change φ a ha d⟩,Iff.rfl,Iff.rfl⟩
  intro hr
  have hb := reciprocal_change φ a⁻¹ (inv_ne_zero ha) (fun j => -(a⁻¹*d j)) hr
  have undo : changeHeight φ a⁻¹ (fun j => -(a⁻¹*d j)) (changeHeight φ a d g) = g := by
    funext i
    simp only [changeHeight,mul_add,neg_mul,sum_neg_distrib,mul_sum,mul_assoc]
    ring_nf
    rw [mul_inv_cancel₀ ha,one_mul]
  rwa [undo] at hb

end TruthMines.FanSubfieldObstruction.NrcSecant
