/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.AllSimpleBridge
public import TruthMines.Results.YangMills4DMassGap.Stage2SpinProfile

/-! # Native SO(3) irreducible character bridge

Pull back a genuinely continuous unitary SO(3) irreducible through
the actual double cover, preserving irreducibility by surjectivity.
The native SU(2) unitary dual then identifies an even highest weight,
because the kernel element −I acts trivially.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel CompactGraph
open TruthMines.Core.Geometry.QuaternionRotation
open scoped Matrix BigOperators Classical

/-- Surjective pullback identifies the genuine invariant subspaces. -/
def pullbackSubrepIso {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (q : G →* H) (hq : Function.Surjective q)
    (ρ : Representation ℂ H V) :
    Subrepresentation (ρ.comp q) ≃o Subrepresentation ρ where
  toFun S := ⟨S.toSubmodule,fun g v hv=>by
    obtain ⟨u,rfl⟩ := hq g
    exact S.apply_mem_toSubmodule u hv⟩
  invFun S := ⟨S.toSubmodule, fun g _ hv=>S.apply_mem_toSubmodule (q g) hv⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- A genuine SO(3) model pulled back to SU(2). -/
def so3IrrepPullback (ρ : IrrepModel SO3) : IrrepModel (SUN 2) where
  dimensionMinusOne := ρ.dimensionMinusOne
  matrices := ρ.matrices.comp su2ToSO3
  continuous_matrices := ρ.continuous_matrices.comp continuous_su2ToSO3
  irreducible_matrices := by
    change Representation.IsIrreducible ((asRepresentation ρ.matrices).comp su2ToSO3)
    exact (pullbackSubrepIso su2ToSO3 su2ToSO3_surjective _).isSimpleOrder_iff.mpr
      ρ.irreducible_matrices

private theorem halfTrace_negOne : halfTrace su2NegOne = -1 := by
  simp [halfTrace,su2NegOne,Matrix.trace]

/-- The actual irreducible SO(3) representation has integer spin:
its dimension and all characters of the pullback have the native
even-highest-weight formulas. -/
theorem so3_irrep_integerSpin (ρ : IrrepModel SO3) :
    ∃ j : ℕ, ρ.dimensionMinusOne+1=2*j+1 ∧
      ∀ g : SUN 2, (asRepresentation ρ.matrices).character (su2ToSO3 g)=
        (spinCharacter (2*j) g : ℂ) := by
  let A := so3IrrepPullback ρ
  let c : IrrepClass (SUN 2) := Quotient.mk _ A
  let m := spinDualEquiv.symm c
  have hm : spinDualEquiv m=c := spinDualEquiv.apply_symm_apply c
  have hc : Quotient.mk (inferInstance : Setoid (IrrepModel (SUN 2))) A =
      Quotient.mk _ (spinDualEquiv m).representative := (Quotient.out_eq _).trans hm |>.symm
  obtain ⟨e⟩ := Quotient.exact hc
  have hd : ρ.dimensionMinusOne+1=m+1 := by
    have h := e.toLinearEquiv.finrank_eq
    change Module.finrank ℂ (Fin (ρ.dimensionMinusOne+1) → ℂ) =
      Module.finrank ℂ (Fin ((spinDualEquiv m).representative.dimensionMinusOne+1) → ℂ) at h
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin,Fintype.card_fin] at h
    exact h.trans (spinDualEquiv_dimension m)
  have hχ (g : SUN 2) : (asRepresentation ρ.matrices).character (su2ToSO3 g) =
      (spinCharacter m g : ℂ) := by
    have hh := congrFun (Representation.char_iso e) g
    rw [spinDualEquiv_character] at hh
    exact hh
  have hneg : su2ToSO3 su2NegOne=1 := (su2ToSO3_eq_one_iff _).2 (Or.inr rfl)
  have hpar := hχ su2NegOne
  rw [hneg,Representation.char_one,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hd,
    spinCharacter,halfTrace_negOne,Polynomial.Chebyshev.U_eval_neg_one] at hpar
  have hr : ((m+1:ℕ):ℝ)=(-1:ℝ)^m*((m:ℝ)+1) := by
    have h := congrArg Complex.re hpar
    push_cast at h
    have hp : ((-1:ℂ)^m).re = (-1:ℝ)^m := by
      rw [show (-1:ℂ)^m=(((-1:ℝ)^m:ℝ):ℂ) by push_cast; rfl,Complex.ofReal_re]
    simpa [Int.cast_negOnePow_natCast,hp] using h
  have hpow : (-1:ℝ)^m=1 := by
    have hp : 0<(m:ℝ)+1 := by positivity
    exact (mul_right_cancel₀ hp.ne' (show (-1:ℝ)^m*((m:ℝ)+1)=1*((m:ℝ)+1) by
      rw [← hr]; push_cast; ring))
  obtain ⟨j,hj⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).mp hpow
  have hm' : m=2*j := by omega
  exact ⟨j,by rw [hd,hm'],fun g=>by rw [← hm']; exact hχ g⟩

def axialLift (c s : ℝ) (h : s^2+c^2=1) : SUN 2 :=
  ⟨!![(c:ℂ)-Complex.I*(s:ℂ),0;0,(c:ℂ)+Complex.I*(s:ℂ)],by
    rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
    refine ⟨?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
        apply Complex.ext <;> simp <;> nlinarith
    · rw [Matrix.det_fin_two]
      apply Complex.ext <;> simp <;> nlinarith⟩

private theorem axialLift_halfTrace (c s : ℝ) (h : s^2+c^2=1) :
    halfTrace (axialLift c s h)=c := by
  simp [axialLift,halfTrace,Matrix.trace,Fin.sum_univ_two]

/-- True diagonal SU(2) lift of an axial SO(3) rotation. -/
def spinRotationLift (θ : ℝ) : SUN 2 :=
  axialLift (Real.cos (θ/2)) (Real.sin (θ/2)) (Real.sin_sq_add_cos_sq (θ/2))

def spinRotation (θ : ℝ) : SO3 := su2ToSO3 (spinRotationLift θ)

theorem spinRotationLift_halfTrace (θ : ℝ) :
    halfTrace (spinRotationLift θ)=Real.cos (θ/2) := by
  unfold spinRotationLift
  exact axialLift_halfTrace _ _ _

private theorem axialLift_quat (c s : ℝ) (h : s^2+c^2=1) :
    qOfSU2' (axialLift c s h)=mk4 c 0 0 s := by
  simp [qOfSU2',axialLift]

/-- The actual covered rotation is the standard rotation through θ,
not a half-angle in SO(3). -/
theorem spinRotation_matrix (θ : ℝ) :
    (spinRotation θ).1 =
      !![Real.cos θ,-Real.sin θ,0;Real.sin θ,Real.cos θ,0;0,0,1] := by
  have hc : Real.cos θ=Real.cos (θ/2)^2-Real.sin (θ/2)^2 := by
    conv_lhs => rw [show θ=θ/2+θ/2 by ring,Real.cos_add]
    ring
  have hs : Real.sin θ=2*Real.cos (θ/2)*Real.sin (θ/2) := by
    conv_lhs => rw [show θ=θ/2+θ/2 by ring,Real.sin_add]
    ring
  change rotMatOfQuat (qOfSU2' (axialLift _ _ _))=_
  rw [axialLift_quat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatOfQuat,hc,hs] <;>
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]

/-- Character of the actual rotation under any genuine native
SO(3) irreducible, with its actual dimension. -/
theorem so3_irrep_trial_character (ρ : IrrepModel SO3) :
    ∃ j : ℕ, ρ.dimensionMinusOne+1=2*j+1 ∧
      ∀ θ : ℝ, Real.sin (θ/2)≠0 →
        ((asRepresentation ρ.matrices).character (spinRotation θ)).re /
          ((ρ.dimensionMinusOne+1:ℕ):ℝ) = integerSpinCharacter j θ := by
  obtain ⟨j,hd,hχ⟩ := so3_irrep_integerSpin ρ
  refine ⟨j,hd,fun θ hθ=>?_⟩
  unfold spinRotation
  rw [hχ,Complex.ofReal_re,hd]
  push_cast
  exact (integerSpinCharacter_native j θ (spinRotationLift θ) (spinRotationLift_halfTrace θ) hθ).symm

end TruthMines.Results.YangMills4DMassGap.Stage2
