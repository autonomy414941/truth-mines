/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCupConnecting
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeCoinducedAcyclic

/-! Compatible coinduced dimension shifting for a continuous
coefficient pairing. The ambient coinduced functions are paired
pointwise with the unshifted factor, so the pairing descends to their
quotients by constants. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false
variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [CompactSpace G]

variable (A : Rep.{0,0,0} k G)

/-- The constant functions in the actual first continuous coinduced term. -/
abbrev nativeCoinducedConstantRange : Submodule k (nativeCoinducedRep A : Type) :=
  (nativeCoinducedUnit A).hom.range.toSubmodule

theorem nativeCoinducedConstantRange_stable (g : G) :
    nativeCoinducedConstantRange A ≤
      (nativeCoinducedConstantRange A).comap ((nativeCoinducedRep A).ρ g) := by
  rintro _ ⟨a,rfl⟩
  exact ⟨A.ρ g a,Rep.hom_comm_apply (nativeCoinducedUnit A) g a⟩

/-- The ordinary dimension-shift coefficient quotient by constants. -/
abbrev nativeCoinducedQuotient :=
  (nativeCoinducedRep A).quotient (nativeCoinducedConstantRange A) (nativeCoinducedConstantRange_stable A)

/-- The actual standard coinduced dimension-shift short complex. -/
def nativeCoinducedShiftSequence : ShortComplex (Rep.{0,0,0} k G) :=
  ShortComplex.mk (nativeCoinducedUnit A)
    ((nativeCoinducedRep A).mkQ (nativeCoinducedConstantRange A) (nativeCoinducedConstantRange_stable A)) (by
      apply Rep.hom_ext
      apply DFunLike.ext
      intro a
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a,rfl⟩)

theorem nativeCoinducedShiftSequence_shortExact : (nativeCoinducedShiftSequence A).ShortExact := by
  refine ShortComplex.ShortExact.mk'
    ((forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful (nativeCoinducedShiftSequence A) ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    intro b
    exact (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl
  · apply (Rep.mono_iff_injective _).2
    intro a b hab
    exact congrArg (fun x : nativeCoinducedRep A => x (1 : G)) hab
  · exact (Rep.epi_iff_surjective _).2 (nativeCoinducedConstantRange A).mkQ_surjective

theorem nativeCoinducedQuotient_orbit
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (a : nativeCoinducedQuotient A) :
    IsLocallyConstant (fun g : G => (nativeCoinducedQuotient A).ρ g a) := by
  obtain ⟨b,rfl⟩ := (nativeCoinducedConstantRange A).mkQ_surjective a
  exact (nativeCoinducedOrbit_locallyConstant A hA b).comp (nativeCoinducedConstantRange A).mkQ

/-- The genuine coinduced acyclicity makes the standard connecting map
onto every positive-degree continuous cohomology group surjective. -/
theorem nativeCoinducedShift_surjective
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (n : ℕ) :
    Function.Surjective (nativeContinuousConnecting
      (nativeCoinducedShiftSequence_shortExact A)
      (nativeCoinducedOrbit_locallyConstant A hA) n) := by
  have he := (nativeContinuousLongExact (nativeCoinducedShiftSequence_shortExact A)
    (nativeCoinducedOrbit_locallyConstant A hA) n).2.2
  have hz := nativeCoinducedH_succ_subsingleton A n
  intro x
  exact (he x).1 (hz.elim _ _)

variable {A} {B C : Rep.{0,0,0} k G}
variable (P : A →ₗ[k] B →ₗ[k] C)
variable (hP : ∀ (g : G) a b, P (A.ρ g a) (B.ρ g b) = C.ρ g (P a b))

/-- Pair a genuine coinduced function pointwise with a coefficient of
the fixed factor. -/
def coinducedCupPairing : nativeCoinducedRep A →ₗ[k] B →ₗ[k] nativeCoinducedRep C where
  toFun a := {
    toFun b := by
      let TA := discreteTopRep A
      let TC := discreteTopRep C
      letI : TopologicalSpace A.V := ⊥
      letI : DiscreteTopology A.V := ⟨rfl⟩
      letI : TopologicalSpace C.V := ⊥
      let a' : C(G,TA) := a
      have hm : Continuous (fun z : TA => (P z b : TC)) := continuous_of_discreteTopology
      let c : C(G,TC) := ⟨fun x => P (a' x) b,hm.comp a'.continuous⟩
      exact c
    map_add' b b' := by
      apply ContinuousMap.ext
      intro x
      exact map_add (P (a x)) b b'
    map_smul' r b := by
      apply ContinuousMap.ext
      intro x
      exact map_smul (P (a x)) r b }
  map_add' a a' := by
    apply DFunLike.ext
    intro b
    apply ContinuousMap.ext
    intro x
    change P (a x + a' x) b = P (a x) b + P (a' x) b
    rw [map_add,LinearMap.add_apply]
  map_smul' r a := by
    apply DFunLike.ext
    intro b
    apply ContinuousMap.ext
    intro x
    change P (r • a x) b = r • P (a x) b
    rw [map_smul,LinearMap.smul_apply]

include hP in
theorem coinducedCupPairing_equivariant (g : G) (a : nativeCoinducedRep A) (b : B) :
    coinducedCupPairing P ((nativeCoinducedRep A).ρ g a) (B.ρ g b) =
      (nativeCoinducedRep C).ρ g (coinducedCupPairing P a b) := by
  apply ContinuousMap.ext
  intro x
  change P (A.ρ g (a (g⁻¹*x))) (B.ρ g b) = C.ρ g (P (a (g⁻¹*x)) b)
  exact hP g _ _

theorem coinducedCupPairing_constants (a : A) (b : B) :
    (nativeCoinducedUnit C).hom (P a b) =
      coinducedCupPairing P ((nativeCoinducedUnit A).hom a) b := by
  apply ContinuousMap.ext
  intro x
  rfl

/-- Pairing on the dimension-shift coefficient quotients. This is well
defined because constant functions pair to constant functions. -/
def coinducedQuotientCupPairing :
    nativeCoinducedQuotient A →ₗ[k] B →ₗ[k] nativeCoinducedQuotient C := by
  let f := (coinducedCupPairing P).compr₂ₛₗ
    (nativeCoinducedShiftSequence C).g.hom.toLinearMap
  refine (nativeCoinducedConstantRange A).liftQ f ?_
  intro a ha
  obtain ⟨a,rfl⟩ := ha
  apply LinearMap.mem_ker.mpr
  apply DFunLike.ext
  intro b
  change ((nativeCoinducedShiftSequence C).g.hom
    (coinducedCupPairing P ((nativeCoinducedUnit A).hom a) b)) = 0
  rw [← coinducedCupPairing_constants]
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨P a b,rfl⟩

theorem coinducedQuotientCupPairing_mk (a : nativeCoinducedRep A) (b : B) :
    (nativeCoinducedShiftSequence C).g.hom (coinducedCupPairing P a b) =
      coinducedQuotientCupPairing P ((nativeCoinducedShiftSequence A).g.hom a) b := rfl

include hP in
theorem coinducedQuotientCupPairing_equivariant
    (g : G) (a : nativeCoinducedQuotient A) (b : B) :
    coinducedQuotientCupPairing P ((nativeCoinducedQuotient A).ρ g a) (B.ρ g b) =
      (nativeCoinducedQuotient C).ρ g (coinducedQuotientCupPairing P a b) := by
  obtain ⟨a,rfl⟩ := (nativeCoinducedConstantRange A).mkQ_surjective a
  change coinducedQuotientCupPairing P
    ((nativeCoinducedShiftSequence A).g.hom ((nativeCoinducedRep A).ρ g a)) (B.ρ g b) =
    (nativeCoinducedQuotient C).ρ g
      (coinducedQuotientCupPairing P ((nativeCoinducedShiftSequence A).g.hom a) b)
  rw [← coinducedQuotientCupPairing_mk,← coinducedQuotientCupPairing_mk,
    coinducedCupPairing_equivariant P hP]
  exact Rep.hom_comm_apply (nativeCoinducedShiftSequence C).g g (coinducedCupPairing P a b)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
