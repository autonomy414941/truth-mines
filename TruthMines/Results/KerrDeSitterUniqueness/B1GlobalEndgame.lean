/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsTypeDClassification
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationKerrEinstein
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiEinstein
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldStrictSpinCeiling
public import TruthMines.Results.KerrDeSitterUniqueness.XIndependentTypeD

/-! # The fixed-spin area-maximization endgame

The model predicate is the actual frozen equivariant isometry
predicate. The topological and local continuation entrances below
are separated from the final packaging; they are not hypotheses
of the frozen claim. -/

@[expose] public noncomputable section
open Set
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def IsModel (S:Space) : Prop :=
  (∃ P:SubextremalKerrDeSitterParams,Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P))∨
  (∃ Q:KerrNariaiParams,Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q))

def smallerArea (S:Space) : ℝ := min S.horizonAreaLeft S.horizonAreaRight

def largerArea (S:Space) : ℝ := max S.horizonAreaLeft S.horizonAreaRight

/-- The intrinsic signed charge can be evaluated on any interior rod
slice. The middle slice provides a definition independent of choices
of the constructed reduced data package. -/
def actualSpin (S:Space) : ℝ := S.komarAngularMomentumSlice (Real.pi/2)

theorem actualSpin_eq (S:Space) (P:ReducedConformalRouthianPackage S) :
    actualSpin S=P.J := P.komar_const _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩

def fixedSpinWindow (Λ J a b:ℝ) (S:Space) : Prop :=
  S.Λ=Λ ∧ actualSpin S=J ∧ a≤smallerArea S ∧ largerArea S≤b

def nonmodelAreaSet (Λ J a b:ℝ) : Set ℝ :=
  {r | ∃ S:Space, fixedSpinWindow Λ J a b S ∧ ¬ IsModel S ∧ smallerArea S=r}

/-- The already proved zero-spin and longitudinally independent
sectors have actual model identifications. -/
theorem model_of_zero_spin (S:Space) (hJ:actualSpin S=0) : IsModel S := by
  obtain ⟨P⟩ := ricci_to_reducedConformalRouthianPackage S
  have hPJ : P.J=0 := (actualSpin_eq S P).symm.trans hJ
  obtain ⟨Q,_,_,_,hD⟩ := zero_spin_unboosted_package S P hPJ
  exact TypeD.any_model_of_typeD S Q hD

theorem model_of_longitudinal_independence (S:Space)
    (P:ReducedConformalRouthianPackage S) (h:LongitudinalIndependent S P) :
    IsModel S := by
  obtain ⟨Q,_,_,_,hD⟩ := longitudinal_typeD S P h
  exact TypeD.any_model_of_typeD S Q hD

/-- Given the compactness and strictly increasing smaller-area
continuation of the nonmodel class in one fixed charge/area window,
that class is empty. This is exactly the final maximum argument;
no topology on proof records is used. -/
theorem nonmodel_window_empty {Λ J a b:ℝ}
    (hcompact:IsCompact (nonmodelAreaSet Λ J a b))
    (huneq:∀ S:Space,fixedSpinWindow Λ J a b S→¬IsModel S→smallerArea S<largerArea S)
    (hstep:∀ S:Space,fixedSpinWindow Λ J a b S→¬IsModel S→
      smallerArea S<largerArea S→
      ∃ T:Space,T.Λ=Λ ∧ actualSpin T=J ∧ ¬IsModel T ∧
        smallerArea S<smallerArea T ∧ largerArea T<largerArea S) :
    nonmodelAreaSet Λ J a b=∅:=by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨m,hm,hmax⟩:=hcompact.exists_isMaxOn ⟨r,hr⟩ continuous_id.continuousOn
  obtain ⟨S,hS,hN,hSm⟩:=hm
  obtain ⟨T,hΛ,hJ,hT,hinc,hdec⟩:=hstep S hS hN (huneq S hS hN)
  have Tw:fixedSpinWindow Λ J a b T :=
    ⟨hΛ,hJ,hS.2.2.1.trans hinc.le,hdec.le.trans hS.2.2.2⟩
  have mem:smallerArea T∈nonmodelAreaSet Λ J a b:=⟨T,Tw,hT,rfl⟩
  exact (not_lt.mpr (show smallerArea T≤m from hmax mem)) (hSm ▸ hinc)

/-- All remaining work in the flagship is the actual model existence.
Once that is proved, the exact invariant uniqueness, strict spin
ceiling and both constructive model realizations give the locked
mathematical statement. -/
theorem complete_classification_of_model_existence (hmodel:∀ S:Space,IsModel S) :
    Claim.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness := by
  refine ⟨?_,ModelRealization.Kerr.exists_realized,ModelRealization.Nariai.exists_realized⟩
  intro S
  obtain ⟨P⟩:=ricci_to_reducedConformalRouthianPackage S
  obtain ⟨K,N⟩:=TypeD.classification_of_model S P (hmodel S)
  exact ⟨P.J,P.komar_const,UltracoldComparison.strict_universal_spin_ceiling S P,K,N⟩

end TruthMines.Results.KerrDeSitterUniqueness
