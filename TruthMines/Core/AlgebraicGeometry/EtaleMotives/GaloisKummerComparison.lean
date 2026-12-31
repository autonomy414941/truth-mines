module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldCohomology
public import TruthMines.Core.NumberTheory.PadicHodge.IntegralKummer

/-!
# Kummer comparison between the étale and continuous Galois constructions

The already established étale Kummer isomorphism is compared to the
continuous Galois Kummer isomorphism through the common quotient by powers.
This comparison concerns the actual Kummer coefficients in degree one,
not an assertion of the étale/Galois comparison for arbitrary coefficients
or higher degrees.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

open CategoryTheory _root_.AlgebraicGeometry Opposite
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Field

variable (k : Type) [Field k] (n : ℕ)

/-- The additive-linear and multiplicative versions of the same unit power quotient. -/
def unitPowerQuotientEquiv :
    (Additive kˣ ⧸ unitPowerSubmodule k n) ≃+
      Additive (kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range) := by
  change (Additive kˣ ⧸ (unitPowerSubmodule k n).toAddSubgroup) ≃+
    (Additive kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range.toAddSubgroup)
  exact QuotientAddGroup.quotientAddEquivOfEq (by ext a; rfl)

@[simp] theorem unitPowerQuotientEquiv_mk (a : kˣ) :
    unitPowerQuotientEquiv k n (Submodule.Quotient.mk (Additive.ofMul a)) =
      Additive.ofMul (QuotientGroup.mk a : kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range) := by
  rfl

/-- The existing étale Kummer equivalence expressed on the shared linear power quotient. -/
def etaleKummerAddEquiv (hn : (n : k) ≠ 0) :
    (Additive kˣ ⧸ unitPowerSubmodule k n) ≃+
      etaleH (Spec (.of k)) (muSheaf (Spec (.of k)) n) 1 :=
  (unitPowerQuotientEquiv k n).trans
    (kummerFieldEquiv k n hn).toAdditive

/-- Kummer-coefficient comparison: the actual étale degree-one group over
a field is isomorphic to the actual native continuous degree-one group
of its canonical absolute separable Galois group. -/
def etaleGaloisKummerEquiv (hn : (n : k) ≠ 0) :
    etaleH (Spec (.of k)) (muSheaf (Spec (.of k)) n) 1 ≃+
      nativeH1 (rootsRep k (SeparableClosure k) n) :=
  (etaleKummerAddEquiv k n hn).symm.trans (absoluteKummerEquiv k n hn).toAddEquiv

/-- The comparison sends the étale connecting class of a unit to its
continuous Galois connecting class. -/
theorem etaleGaloisKummerEquiv_connecting (hn : (n : k) ≠ 0) (a : kˣ) :
    etaleGaloisKummerEquiv k n hn
      (kummerConnecting (Spec (.of k)) n (isUnit_spec_natCast k n hn)
        (Additive.ofMul
          (Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toMonoidHom a))) =
      absoluteKummerEquiv k n hn (Submodule.Quotient.mk (Additive.ofMul a)) := by
  have he : etaleKummerAddEquiv k n hn (Submodule.Quotient.mk (Additive.ofMul a)) =
      kummerConnecting (Spec (.of k)) n (isUnit_spec_natCast k n hn)
        (Additive.ofMul (Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toMonoidHom a)) := by
    rw [etaleKummerAddEquiv, AddEquiv.trans_apply, unitPowerQuotientEquiv_mk]
    exact congrArg Multiplicative.toAdd (kummerFieldEquiv_apply_mk k n hn a)
  rw [← he]
  simp [etaleGaloisKummerEquiv]

end Field

/-- The actual native absolute-Galois cohomology is nontrivial for the
quadratic Kummer coefficients over the rationals, as witnessed by the
existing étale Kummer computation. -/
theorem nontrivial_nativeH1_mu_two_rat :
    Nontrivial (nativeH1 (rootsRep ℚ (SeparableClosure ℚ) 2)) := by
  let : Nontrivial (etaleH (Spec (.of ℚ)) (muSheaf (Spec (.of ℚ)) 2) 1) :=
    nontrivial_etaleH1_mu_two_rat
  let e := etaleGaloisKummerEquiv ℚ 2 (by norm_num)
  exact e.injective.nontrivial

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
