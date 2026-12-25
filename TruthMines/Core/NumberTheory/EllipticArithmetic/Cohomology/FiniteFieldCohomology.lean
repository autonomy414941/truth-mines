/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.FiniteFieldAbsoluteGalois
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousGroupEquivalence
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProcyclicCohomology

/-!
# Continuous Galois cohomology of a finite field

The actual absolute Galois group acts on the coefficient module; the canonical
Frobenius generator identifies its discrete torsion cohomology with
invariants in degree zero, coinvariants in degree one, and zero after that.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {K Ω k : Type} [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "E" => finiteFieldAbsoluteGaloisEquiv (K := K) (Ω := Ω)
local notation "Frob" => FiniteField.frobeniusAlgEquivOfAlgebraic K Ω

variable (A : Rep.{0,0,0} k G)

/-- Restriction of the actual coefficient representation along the
topological Frobenius parametrization. -/
abbrev frobeniusRestriction (A : Rep.{0,0,0} k G) : Rep.{0,0,0} k (Multiplicative ZHat) :=
  Rep.res (E).toMulEquiv.toMonoidHom A

theorem frobeniusRestriction_orbit (A : Rep.{0,0,0} k G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    ∀ a : frobeniusRestriction (K := K) (Ω := Ω) (k := k) A, IsLocallyConstant
      (fun g : Multiplicative ZHat => (frobeniusRestriction (K := K) (Ω := Ω) (k := k) A).ρ g a) := by
  intro a
  change IsLocallyConstant (fun g : Multiplicative ZHat => A.ρ (E g) a)
  exact (hA a).comp_continuous (E).continuous

set_option backward.isDefEq.respectTransparency false in
/-- Frobenius parametrization induces the actual native cohomology
isomorphism in each degree. -/
def finiteFieldCohomologyRestrictionEquiv (A : Rep.{0,0,0} k G) (n : ℕ) :
    (continuousCohomology n (discreteTopRep (k := k) («G» := G) A) : Type) ≃ₗ[k]
      (continuousCohomology n (discreteTopRep (frobeniusRestriction (K := K) (Ω := Ω) (k := k) A)) : Type) :=
  continuousGroupRestrictEquiv E (discreteTopRep (k := k) («G» := G) A) n

/-- Arithmetic Frobenius minus identity on the original Galois module. -/
abbrev finiteFieldFrobeniusDifference (A : Rep.{0,0,0} k G) : A →ₗ[k] A := A.ρ Frob - LinearMap.id

theorem frobeniusRestriction_difference (A : Rep.{0,0,0} k G) :
    zhatGeneratorDifference (frobeniusRestriction (K := K) (Ω := Ω) (k := k) A) = finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := k) A := by
  ext a
  change A.ρ (E zhatGenerator) a - a = A.ρ Frob a - a
  have h := finiteFieldAbsoluteGaloisEquiv_natCast (K := K) (Ω := Ω) 1
  change E zhatGenerator = Frob ^ 1 at h
  rw [h,pow_one]

/-- H0 of the finite field is the Frobenius fixed module. -/
def finiteFieldContinuousH0Equiv (A : Rep.{0,0,0} k G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    (continuousCohomology 0 (discreteTopRep (k := k) («G» := G) A) : Type) ≃ₗ[k]
      LinearMap.ker (finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := k) A) :=
  ((finiteFieldCohomologyRestrictionEquiv (K := K) (Ω := Ω) (k := k) A 0).trans
    (zhatContinuousH0Equiv (frobeniusRestriction (K := K) (Ω := Ω) (k := k) A)
      (frobeniusRestriction_orbit (K := K) (Ω := Ω) (k := k) A hA))).trans
      (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (frobeniusRestriction_difference (K := K) (Ω := Ω) (k := k) A)))

/-- H1 of the finite field is the quotient by Frobenius minus identity. -/
def finiteFieldContinuousH1Equiv (A : Rep.{0,0,0} k G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, ∃ e : ℕ, 0 < e ∧ e • a = 0) :
    nativeH1 (k := k) ( «G» := G) A ≃ₗ[k] (A ⧸ LinearMap.range (finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := k) A)) :=
  ((finiteFieldCohomologyRestrictionEquiv (K := K) (Ω := Ω) (k := k) A 1).trans
    (zhatContinuousH1Equiv (frobeniusRestriction (K := K) (Ω := Ω) (k := k) A)
      (frobeniusRestriction_orbit (K := K) (Ω := Ω) (k := k) A hA) ht)).trans
      (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (frobeniusRestriction_difference (K := K) (Ω := Ω) (k := k) A)))

/-- Every discrete elementwise torsion Galois module of a finite field has
zero continuous cohomology in degrees above one. -/
theorem finiteFieldContinuousH_succ_succ_subsingleton (A : Rep.{0,0,0} k G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, ∃ e : ℕ, 0 < e ∧ e • a = 0) (n : ℕ) :
    Subsingleton (continuousCohomology (n+2) (discreteTopRep (k := k) («G» := G) A)) := by
  letI := zhatContinuousH_succ_succ_subsingleton (frobeniusRestriction (K := K) (Ω := Ω) (k := k) A)
    (frobeniusRestriction_orbit (K := K) (Ω := Ω) (k := k) A hA) ht n
  exact (finiteFieldCohomologyRestrictionEquiv (K := K) (Ω := Ω) (k := k) A (n+2)).injective.subsingleton

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one comparison is evaluation of a representing cocycle
at arithmetic Frobenius, modulo Frobenius minus identity. -/
theorem finiteFieldContinuousH1Equiv_cocycle (A : Rep.{0,0,0} k G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (ht : ∀ a : A, ∃ e : ℕ, 0 < e ∧ e • a = 0)
    (x : nativeH1 (k := k) («G» := G) A) (z : groupCohomology.cocycles₁ A)
    (hz : groupCohomology.H1π A z = (discreteH1Comparison A hA x).val) :
    finiteFieldContinuousH1Equiv (K := K) (Ω := Ω) (k := k) A hA ht x =
      Submodule.Quotient.mk (z Frob) := by
  let φ : Multiplicative ZHat →ₜ* G := E
  let B := frobeniusRestriction (K := K) (Ω := Ω) (k := k) A
  let f : Rep.res φ.toMonoidHom A ⟶ B := 𝟙 B
  let hB := frobeniusRestriction_orbit (K := K) (Ω := Ω) (k := k) A hA
  let x' := finiteFieldCohomologyRestrictionEquiv (K := K) (Ω := Ω) (k := k) A 1 x
  let z' := groupCohomology.mapCocycles₁ φ.toMonoidHom f z
  have hm : x' = _root_.ContinuousCohomology.map φ (discreteTopHom f) 1 x := by
    rfl
  have hz' : groupCohomology.H1π B z' = (discreteH1Comparison B hB x').val := by
    rw [hm]
    change groupCohomology.H1π B (groupCohomology.mapCocycles₁ φ.toMonoidHom f z) = _
    rw [← groupCohomology.H1π_comp_map_apply,hz]
    exact (congrArg Subtype.val (discreteH1Comparison_map φ f hA hB x)).symm
  change (Submodule.quotEquivOfEq _ _
    (congrArg LinearMap.range (frobeniusRestriction_difference (K := K) (Ω := Ω) (k := k) A)))
      (zhatContinuousH1Equiv B hB ht x') = _
  rw [zhatContinuousH1Equiv_cocycle B hB ht x' z' hz',Submodule.quotEquivOfEq_mk]
  change Submodule.Quotient.mk (z (E zhatGenerator)) = Submodule.Quotient.mk (z Frob)
  have he := finiteFieldAbsoluteGaloisEquiv_natCast (K := K) (Ω := Ω) 1
  change E zhatGenerator = Frob ^ 1 at he
  rw [he,pow_one]

/-- The trivial two-element integer-module Galois coefficients witness
nonzero H1 and hence the sharpness of the torsion dimension bound. -/
theorem finiteFieldContinuousH1_trivialZModTwo_nontrivial :
    Nontrivial (nativeH1 (k := ℤ) («G» := G) (Rep.trivial ℤ G (ZMod 2))) := by
  let B := Rep.trivial ℤ G (ZMod 2)
  have hB (a : B) : IsLocallyConstant (fun g : G => B.ρ g a) :=
    IsLocallyConstant.const a
  have ht (a : B) : ∃ e : ℕ, 0 < e ∧ e • a = 0 := by
    refine ⟨2,by decide,?_⟩
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hD : finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := ℤ) B = 0 := by
    apply LinearMap.ext
    intro a
    change a-a = 0
    exact sub_self _
  have hR : LinearMap.range (finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := ℤ) B) = ⊥ := by
    rw [hD,LinearMap.range_zero]
  let e := (finiteFieldContinuousH1Equiv (K := K) (Ω := Ω) (k := ℤ) B hB ht).trans
    ((LinearMap.range (finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := ℤ) B)).quotEquivOfEqBot hR)
  exact ⟨⟨e.symm (0 : B),e.symm (1 : ZMod 2),
    fun h => zero_ne_one (e.symm.injective h : (0 : ZMod 2) = 1)⟩⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
