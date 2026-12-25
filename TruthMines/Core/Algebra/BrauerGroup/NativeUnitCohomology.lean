/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.AbsoluteCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleTransport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite
public import TruthMines.Core.NumberTheory.PadicHodge.GaloisKummer

/-!
# Brauer vanishing on arbitrary separable closures and Kummer coefficients

The existing native Brauer comparison uses universe-lifted integer
scalars on the canonical separable closure. Transport through the actual
additive unit and Krull group equivalences gives the usual integer unit
cohomology on any separable closure. The Kummer long exact sequence then
gives the prime-to-characteristic root coefficient vanishing.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.PadicHodge

namespace TruthMines.Core.Algebra.BrauerGroup

set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]

/-- Brauer vanishing is equivalent to vanishing of actual integer
continuous H² of the units of any separable closure. -/
theorem nativeUnitH2_subsingleton_iff_brauer :
    Subsingleton (continuousCohomology 2 (discreteTopRep (Rep.ofAlgebraAutOnUnits K L))) ↔
      Subsingleton (_root_.BrauerGroup.{0,0} K) := by
  let A := Rep.ofAlgebraAutOnUnits K L
  let B := absoluteBrauerUnitRep K
  let e := IsSepClosure.equiv K L (SeparableClosure K)
  let E := TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.conjugateKrull e
  let F : A ≃+ B := (Units.mapEquiv e.toMulEquiv).toAdditive
  have hF (g : L ≃ₐ[K] L) (a : A) : F (A.ρ g a) = B.ρ (E g) (F a) := by
    apply congrArg Additive.ofMul
    apply Units.ext
    change e (g a.toMul.val) = e (g (e.symm (e a.toMul.val)))
    rw [e.symm_apply_apply]
  let β := absoluteBrauerAddEquiv K
  constructor
  · intro h
    have hB := nativeContinuousCohomology_succ_subsingleton_transport B A E.symm F.symm
      (transport_inverse_intertwines A B E F hF) 1 h
    exact ⟨fun x y => β.symm.injective (hB.elim (β.symm x) (β.symm y))⟩
  · intro h
    have hB : Subsingleton (continuousCohomology 2 (discreteTopRep B)) :=
      ⟨fun x y => β.injective (h.elim (β x) (β y))⟩
    exact nativeContinuousCohomology_succ_subsingleton_transport A B E F hF 1 hB

variable (n : ℕ)

/-- A field with trivial Brauer group has vanishing H² of every
prime-to-characteristic finite root-of-unity module. -/
theorem nativeRootH2_subsingleton_of_brauer (hn : (n : L) ≠ 0)
    (h : Subsingleton (_root_.BrauerGroup.{0,0} K)) :
    Subsingleton (continuousCohomology 2 (discreteTopRep (rootsRep K L n))) := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  let hS := unitKummerSequence_shortExact (K := K) (L := L) n hn
  let S := unitKummerSequence (K := K) (L := L) n
  have hU := (nativeUnitH2_subsingleton_iff_brauer K L).2 h
  have hLC := units_rep_orbit_locallyConstant (K := K) (L := L)
  have he := (nativeContinuousLongExact hS hLC 1).2.2
  have hz (x : continuousCohomology 2 (discreteTopRep (rootsRep K L n))) : x = 0 := by
    obtain ⟨y,hy⟩ := (he x).1 (hU.elim _ _)
    have hy0 := nativeH1_units_eq_zero y
    rw [hy0,map_zero] at hy
    exact hy.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable [NeZero n]

/-- When a primitive n-th root is fixed by the Galois group, the genuine
root representation identifies with the constant Z/n representation. -/
theorem nativeConstantH2_subsingleton_of_brauer (hn : (n : L) ≠ 0)
    (ζ : rootsOfUnity n L) (hζ : IsPrimitiveRoot (ζ : Lˣ) n)
    (hfix : ∀ g : L ≃ₐ[K] L, g • ζ = ζ)
    (h : Subsingleton (_root_.BrauerGroup.{0,0} K)) :
    Subsingleton (continuousCohomology 2
      (discreteTopRep (Rep.trivial ℤ (L ≃ₐ[K] L) (ZMod n)))) := by
  let A := Rep.trivial ℤ (L ≃ₐ[K] L) (ZMod n)
  let B := rootsRep K L n
  let F : A ≃+ B := hζ.zmodEquivZPowers.trans (MulEquiv.subgroupCongr hζ.zpowers_eq).toAdditive
  have htriv (g : L ≃ₐ[K] L) (a : B) : B.ρ g a = a := by
    let b : rootsOfUnity n L := Additive.toMul a
    have hb : (b : Lˣ) ∈ Subgroup.zpowers (ζ : Lˣ) := hζ.zpowers_eq.symm ▸ b.prop
    obtain ⟨i,hi⟩ := hb
    have hh : g • b = b := by
      apply Subtype.ext
      change g • (b : Lˣ) = b.val
      rw [← hi,smul_zpow']
      exact congrArg (fun u : Lˣ => u^i) (congrArg Subtype.val (hfix g))
    exact congrArg Additive.ofMul hh
  have hF (g : L ≃ₐ[K] L) (a : A) :
      F (A.ρ g a) = B.ρ ((ContinuousMulEquiv.refl _) g) (F a) := by
    exact (htriv g (F a)).symm
  exact nativeContinuousCohomology_succ_subsingleton_transport A B
    (ContinuousMulEquiv.refl _) F hF 1 (nativeRootH2_subsingleton_of_brauer K L n hn h)

end TruthMines.Core.Algebra.BrauerGroup
