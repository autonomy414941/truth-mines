module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterModelInvariants
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentNariaiInvariants
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDIsometry
public import TruthMines.Results.KerrDeSitterUniqueness.ArbitraryModelInvariants
public import TruthMines.Results.KerrDeSitterUniqueness.ModelParameters
import Mathlib.Tactic

/-! # Complete classification once the true Petrov Type-D equations hold
This closes the static, nonconfluent rotating and confluent rotating
branches including uniqueness of the actual frozen isometry predicates.
The independent all-spin curvature-defect closure is not assumed here
to have been established. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness
namespace TypeD
variable (S:Space)(P:ReducedConformalRouthianPackage S)

def PrincipalPotential.rephase (Q:PrincipalPotential S P)(ζ:ℂ)(hζ:ζ^3=1):PrincipalPotential S P where
  phi:=fun p=>ζ*Q.phi p
  cT:=ζ*Q.cT
  cP:=ζ*Q.cP
  diff:=fun p hp=>(ComplexDiffAt.const ζ p).mul (Q.diff p hp)
  cube:=by intro p hp;rw [mul_pow,hζ,one_mul,Q.cube p hp]
  time:=by intro p hp;rw [mul_assoc,Q.time p hp]
  axial:=by intro p hp;rw [mul_assoc,Q.axial p hp]
  dz:=by
    intro p hp
    rw [dzConformal_const_mul S.μ ζ (Q.diff p hp),Q.dz p hp]
    ring
  dbar:=by
    intro p hp
    rw [dbarConformal_const_mul S.μ ζ (Q.diff p hp),Q.dbar p hp]
    ring

theorem any_model_of_typeD (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam):
    (∃ M:SubextremalKerrDeSitterParams,Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M))∨
      (∃ M:KerrNariaiParams,Nonempty (IsEquivariantlyIsometricToKerrNariai4 S M)):=by
  by_cases hJ:P.J=0
  · rcases StaticTypeD.static_classification S P hJ with ⟨M,_,h,_⟩|⟨M,_,h,_⟩
    · exact Or.inl ⟨M,h⟩
    · exact Or.inr ⟨M,h⟩
  obtain ⟨Q⟩:=principalPotential_exists S P hD
  obtain ⟨ζ,hζ,hT,hP⟩:=Q.rotating_phase_coefficients S P hD hJ
  let R:=Q.rephase S P ζ hζ
  have ht:R.cT.im=0:=hT
  have hp:R.cP.im=0:=hP
  by_cases h:R.cT.re=0
  · obtain ⟨M,hM,_⟩:=R.classify_confluent_rotating S P hD ht hp hJ h
    exact Or.inr ⟨M,hM⟩
  · obtain ⟨M,hM,_⟩:=R.classify_nonconfluent_rotating S P hD ht hp hJ h
    exact Or.inl ⟨M,hM⟩

/-- Once one actual model identification is available, invariants
give the complete exclusive and unique classification, with no Weyl
condition needed for that final packaging. -/
theorem classification_of_model
    (hModel : (∃ M:SubextremalKerrDeSitterParams,Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M))∨
      (∃ M:KerrNariaiParams,Nonempty (IsEquivariantlyIsometricToKerrNariai4 S M))) :
    (S.horizonAreaLeft ≠ S.horizonAreaRight →
      (¬ ∃ Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
      (∃! M : SubextremalKerrDeSitterParams, Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M)) ∧
      (∀ M : SubextremalKerrDeSitterParams, Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M) →
        M.Λ = S.Λ ∧ min S.horizonAreaLeft S.horizonAreaRight = M.blackHoleArea ∧
        max S.horizonAreaLeft S.horizonAreaRight = M.cosmologicalArea ∧
        (if S.horizonAreaLeft < S.horizonAreaRight then M.komarAngularMomentum
          else -M.komarAngularMomentum) = P.J)) ∧
    (S.horizonAreaLeft = S.horizonAreaRight →
      (¬ ∃ M : SubextremalKerrDeSitterParams, Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M)) ∧
      (∃! Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
      (∀ Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q) →
        Q.Λ = S.Λ ∧ S.horizonAreaLeft = Q.horizonArea ∧ Q.komarAngularMomentum = |P.J|)):=by
  have noKN(h:S.horizonAreaLeft≠S.horizonAreaRight):
      ¬ ∃Q:KerrNariaiParams,Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q):=by
    rintro ⟨Q,hQ⟩
    obtain ⟨_,l,r,_⟩:=Transition.nariai_invariants S P Q hQ
    exact h (l.trans r.symm)
  have noK(h:S.horizonAreaLeft=S.horizonAreaRight):
      ¬ ∃M:SubextremalKerrDeSitterParams,Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M):=by
    rintro ⟨M,hM⟩
    exact (Transition.kerr_invariants S P M hM).2.1 h
  constructor
  · intro h
    have ne:=noKN h
    obtain ⟨M,hM⟩:=hModel.resolve_right ne
    refine ⟨ne,⟨M,hM,?_⟩,?_⟩
    · intro Q hQ
      obtain ⟨mΛ,_,mA,mB,mJ⟩:=Transition.kerr_invariants S P M hM
      obtain ⟨qΛ,_,qA,qB,qJ⟩:=Transition.kerr_invariants S P Q hQ
      refine SubextremalKerrDeSitterParams.parameters_eq_of_invariants Q M
        (qΛ.trans mΛ.symm) (qA.symm.trans mA) (qB.symm.trans mB) ?_
      split_ifs at mJ qJ <;> linarith
    · intro Q hQ
      obtain ⟨a,_,b,c,d⟩:=Transition.kerr_invariants S P Q hQ
      exact ⟨a,b,c,d⟩
  · intro h
    have ne:=noK h
    obtain ⟨M,hM⟩:=hModel.resolve_left ne
    refine ⟨ne,⟨M,hM,?_⟩,?_⟩
    · intro Q hQ
      obtain ⟨mΛ,mA,_,_⟩:=Transition.nariai_invariants S P M hM
      obtain ⟨qΛ,qA,_,_⟩:=Transition.nariai_invariants S P Q hQ
      exact KerrNariaiParams.parameters_eq_of_area Q M (qΛ.trans mΛ.symm) (qA.symm.trans mA)
    · intro Q hQ
      obtain ⟨a,b,_,c⟩:=Transition.nariai_invariants S P Q hQ
      exact ⟨a,b,c⟩

theorem classification_of_typeD (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam):
    (S.horizonAreaLeft ≠ S.horizonAreaRight →
      (¬ ∃ Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
      (∃! M : SubextremalKerrDeSitterParams, Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M)) ∧
      (∀ M : SubextremalKerrDeSitterParams, Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M) →
        M.Λ = S.Λ ∧ min S.horizonAreaLeft S.horizonAreaRight = M.blackHoleArea ∧
        max S.horizonAreaLeft S.horizonAreaRight = M.cosmologicalArea ∧
        (if S.horizonAreaLeft < S.horizonAreaRight then M.komarAngularMomentum
          else -M.komarAngularMomentum) = P.J)) ∧
    (S.horizonAreaLeft = S.horizonAreaRight →
      (¬ ∃ M : SubextremalKerrDeSitterParams, Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S M)) ∧
      (∃! Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q)) ∧
      (∀ Q : KerrNariaiParams, Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q) →
        Q.Λ = S.Λ ∧ S.horizonAreaLeft = Q.horizonArea ∧ Q.komarAngularMomentum = |P.J|)):=
  classification_of_model S P (any_model_of_typeD S P hD)

end TypeD
end TruthMines.Results.KerrDeSitterUniqueness
