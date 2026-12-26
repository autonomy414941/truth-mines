/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.BoundedWhittakerFactors
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FiniteOrbitSmoothing

/-! # Closed simultaneous mirabolic multiplier relations at all places

Every genuine local multiplier acts on all adelic arguments after the
selected component is deleted. These relations are exact closed
linear conditions, so they survive averaging and synthesis in every
other place.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS

/-- The true outside-of-v adelic evaluation domain. -/
abbrev OutsidePlace (v : Place K) := {p : G // adelicGLEval (n+1) v p=1}

/-- The whole vector-valued evaluation, not a choice at one adelic
point. Its boundedness is inherited from the true Whittaker transform. -/
def boundedWhittakerOutside (v : Place K) : B→L[ℂ](OutsidePlace (n:=n) v→ᵇℂ) :=
  (BoundedContinuousFunction.compContinuousCLM ℂ ℂ
      (⟨Subtype.val,continuous_subtype_val⟩ : C(OutsidePlace (n:=n) v,G))).comp
    (boundedWhittakerTransform.comp (boundedConstituent χ μ S).toSubmodule.subtypeL)

@[simp] theorem boundedWhittakerOutside_apply (v : Place K) (p : OutsidePlace (n:=n) v) (f : B) :
    boundedWhittakerOutside μ χ S v f p=boundedWhittakerAt μ χ S p.val f := rfl

/-- The arithmetic covariance is exact in every outside component. -/
theorem boundedWhittakerOutside_unipotent (v : Place K) (u : Gn.N (n+1) v.Completion) (f : B) :
    boundedWhittakerOutside μ χ S v (ρ (placeGLEmbed (n+1) v u.val) f)=
      v.psi (globalSimpleRootSum u) • boundedWhittakerOutside μ χ S v f := by
  ext p
  rw [BoundedContinuousFunction.smul_apply,boundedWhittakerOutside_apply,boundedWhittakerOutside_apply,
    boundedWhittakerAt_translate,boundedWhittakerAt_apply,boundedWhittakerAt_apply]
  rw [(placeGLEmbed_commutes_of_eval_one v p.val p.prop u.val).symm.eq]
  let F := boundedCuspToCusp f.val
  let U := placeUnipotentEmbed (n+1) v u
  have h := globalWhittakerCoeff_unipotent_mul
    (fun z g=>F.property.left_invariant z.val g) U p.val
  rw [globalGenericChar_placeUnipotentEmbed_val] at h
  have hF : (F.val : G→ℂ)=f.val.val := rfl
  have hU : U.val=placeGLEmbed (n+1) v u.val := rfl
  rw [hF,hU] at h
  rw [smul_eq_mul]
  exact h

/-- The actual multiplier relation on the local mirabolic is an
intersection of kernels of continuous linear maps. -/
def whittakerPlaceFactorClosed (v : Place K)
    (φ : mirabolicSubgroup (n+1) v.Completion→ℂ) : ClosedSubmodule ℂ B :=
  ⨅ (g : G) (_ : adelicGLEval (n+1) v g=1) (q : mirabolicSubgroup (n+1) v.Completion),
    ClosedSubmodule.comap (boundedWhittakerAt μ χ S (g*placeGLEmbed (n+1) v q.val) -
      φ q • boundedWhittakerAt μ χ S g) ⊥

theorem mem_whittakerPlaceFactorClosed_iff (v : Place K)
    (φ : mirabolicSubgroup (n+1) v.Completion→ℂ) (f : B) :
    f∈whittakerPlaceFactorClosed μ χ S v φ ↔
      ∀ g : G,adelicGLEval (n+1) v g=1→∀ q : mirabolicSubgroup (n+1) v.Completion,
        boundedWhittakerAt μ χ S (g*placeGLEmbed (n+1) v q.val) f=
          φ q * boundedWhittakerAt μ χ S g f := by
  simp only [whittakerPlaceFactorClosed,ClosedSubmodule.mem_iInf,ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,sub_eq_zero]

theorem whittakerPlaceFactorClosed_translate (v : Place K)
    (φ : mirabolicSubgroup (n+1) v.Completion→ℂ)
    (a : G) (ha : adelicGLEval (n+1) v a=1)
    (f : B) (hf : f∈whittakerPlaceFactorClosed μ χ S v φ) :
    ρ a f∈whittakerPlaceFactorClosed μ χ S v φ := by
  apply (mem_whittakerPlaceFactorClosed_iff μ χ S v φ _).mpr
  intro g hg q
  rw [boundedWhittakerAt_translate,boundedWhittakerAt_translate,mul_assoc,
    (placeGLEmbed_commutes_of_eval_one v a ha q.val).eq,←mul_assoc]
  exact (mem_whittakerPlaceFactorClosed_iff μ χ S v φ f).mp hf (g*a)
    (by rw [map_mul,hg,ha,one_mul]) q

/-- Restrict any closed subspace of the actual constituent to a local
action that stabilizes it. -/
def boundedLocalClosedAction (v : Place K) (C : ClosedSubmodule ℂ B)
    (hC : ∀ a : PlaceGL (n+1) v,∀ x : B,x∈C→ρ (placeGLEmbed (n+1) v a) x∈C) :
    PlaceGL (n+1) v→*(C→L[ℂ] C) := by
  let τ : PlaceGL (n+1) v→*(B→L[ℂ]B) := (ρ).comp (placeGLEmbed (n+1) v)
  exact closedAction τ C (fun a x hx=>hC a x hx)

theorem boundedLocalClosedAction_continuous (v : Place K) (C : ClosedSubmodule ℂ B)
    (hC : ∀ a : PlaceGL (n+1) v,∀ x : B,x∈C→ρ (placeGLEmbed (n+1) v a) x∈C)
    (x : C) : Continuous fun a=>boundedLocalClosedAction μ χ S hS v C hC a x := by
  let τ : PlaceGL (n+1) v→*(B→L[ℂ]B) := (ρ).comp (placeGLEmbed (n+1) v)
  have hc (y : B) : Continuous fun g=>τ g y :=
    (boundedConstituentAction_strongContinuous χ μ (Nat.succ_pos n) S hS y).comp
      (continuous_placeGLEmbed (n+1) v)
  exact closedAction_continuous τ C (fun a y hy=>hC a y hy) hc x

theorem norm_boundedLocalClosedAction (v : Place K) (C : ClosedSubmodule ℂ B)
    (hC : ∀ a : PlaceGL (n+1) v,∀ x : B,x∈C→ρ (placeGLEmbed (n+1) v a) x∈C)
    (a : PlaceGL (n+1) v) (x : C) :
    ‖boundedLocalClosedAction μ χ S hS v C hC a x‖=‖x‖ :=
  norm_boundedConstituentAction χ μ (Nat.succ_pos n) S hS _ x.val

end TruthMines.Core.NumberTheory.Automorphic.Global
end
