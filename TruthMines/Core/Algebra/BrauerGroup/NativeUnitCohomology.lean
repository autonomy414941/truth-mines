/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.AbsoluteCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.TupleTransport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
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

/-- The native integer continuous unit H² of any chosen separable
closure is the additive group of the actual Brauer group. -/
def nativeUnitH2BrauerAddEquiv :
    continuousCohomology 2 (discreteTopRep (Rep.ofAlgebraAutOnUnits K L)) ≃+
      Additive (_root_.BrauerGroup.{0,0} K) := by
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
  exact (nativeContinuousCohomologyAddEquiv A B E F hF 2).trans
    (absoluteBrauerAddEquiv K)

/-- Brauer vanishing is equivalent to vanishing of actual integer
continuous H² of the units of any separable closure. -/
theorem nativeUnitH2_subsingleton_iff_brauer :
    Subsingleton (continuousCohomology 2 (discreteTopRep (Rep.ofAlgebraAutOnUnits K L))) ↔
      Subsingleton (_root_.BrauerGroup.{0,0} K) := by
  let β := nativeUnitH2BrauerAddEquiv K L
  exact ⟨fun h => ⟨fun _ _ => β.symm.injective (h.elim _ _)⟩,
    fun h => ⟨fun _ _ => β.injective (h.elim _ _)⟩⟩

variable (n : ℕ)

/-- Kummer's actual map on unit cohomology is multiplication by n. -/
theorem unitKummerCohomologyMap_apply (q : ℕ)
    (x : continuousCohomology q (discreteTopRep (Rep.ofAlgebraAutOnUnits K L))) :
    nativeDiscreteCohomologyMap (unitKummerSequence (K := K) (L := L) n).g q x =
      n • x := by
  let A := Rep.ofAlgebraAutOnUnits K L
  have hg : discreteTopHom (f := MonoidHom.id (L ≃ₐ[K] L)) (X := A) (Y := A)
      (unitKummerSequence (K := K) (L := L) n).g =
      n • 𝟙 (discreteTopRep A) := by
    ext a
    rfl
  change (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (discreteTopHom (f := MonoidHom.id (L ≃ₐ[K] L)) (X := A) (Y := A)
      (unitKummerSequence (K := K) (L := L) n).g) q) x = _
  rw [hg,nativeContinuousMap_nsmul_id]
  rfl

/-- Kummer's H² is zero exactly when the actual Brauer n-torsion
is zero, by the native long exact sequence and Hilbert 90. -/
theorem nativeRootH2_subsingleton_iff_brauer_pow (hn : (n : L) ≠ 0) :
    Subsingleton (continuousCohomology 2 (discreteTopRep (rootsRep K L n))) ↔
      ∀ x : _root_.BrauerGroup.{0,0} K, x^n = 1 → x = 1 := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  let hS := unitKummerSequence_shortExact (K := K) (L := L) n hn
  let S := unitKummerSequence (K := K) (L := L) n
  let β := nativeUnitH2BrauerAddEquiv K L
  have hLC := units_rep_orbit_locallyConstant (K := K) (L := L)
  have he := (nativeContinuousLongExact hS hLC 2).1
  have hi := (nativeContinuousLongExact hS hLC 1).2.2
  constructor
  · intro h x hx
    let y := β.symm (Additive.ofMul x)
    have hy : n • y = 0 := by
      apply β.injective
      rw [map_nsmul,β.apply_symm_apply,map_zero]
      exact hx
    have hgy : nativeDiscreteCohomologyMap S.g 2 y = 0 := by
      exact (unitKummerCohomologyMap_apply K L n 2 y).trans hy
    obtain ⟨z,hz⟩ := (he y).1 hgy
    have hz0 : z = 0 := h.elim _ _
    rw [hz0,map_zero] at hz
    have hh := congrArg β hz.symm
    rw [map_zero,β.apply_symm_apply] at hh
    exact hh
  · intro h
    have hz (z : continuousCohomology 2 (discreteTopRep (rootsRep K L n))) : z = 0 := by
      let y := nativeDiscreteCohomologyMap S.f 2 z
      have hgy : nativeDiscreteCohomologyMap S.g 2 y = 0 := (he y).2 ⟨z,rfl⟩
      have hy : n • y = 0 := (unitKummerCohomologyMap_apply K L n 2 y).symm.trans hgy
      have hβ : (β y).toMul ^ n = 1 := by
        change n • β y = 0
        rw [← map_nsmul,hy,map_zero]
      have hy0 : y = 0 := by
        apply β.injective
        rw [map_zero]
        exact h (β y).toMul hβ
      obtain ⟨x,hx⟩ := (hi z).1 hy0
      rw [nativeH1_units_eq_zero x,map_zero] at hx
      exact hx.symm
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- A field with trivial Brauer group has vanishing H² of every
prime-to-characteristic finite root-of-unity module. -/
theorem nativeRootH2_subsingleton_of_brauer (hn : (n : L) ≠ 0)
    (h : Subsingleton (_root_.BrauerGroup.{0,0} K)) :
    Subsingleton (continuousCohomology 2 (discreteTopRep (rootsRep K L n))) :=
  (nativeRootH2_subsingleton_iff_brauer_pow K L n hn).2 (fun _ _ => h.elim _ _)

variable [NeZero n]

/-- When a primitive n-th root is fixed by the Galois group, the genuine
root representation identifies with the constant Z/n representation. -/
theorem nativeConstantH2_subsingleton_of_root
    (ζ : rootsOfUnity n L) (hζ : IsPrimitiveRoot (ζ : Lˣ) n)
    (hfix : ∀ g : L ≃ₐ[K] L, g • ζ = ζ)
    (h : Subsingleton (continuousCohomology 2 (discreteTopRep (rootsRep K L n)))) :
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
    (ContinuousMulEquiv.refl _) F hF 1 h

/-- The constant prime-order coefficient test follows from Brauer
vanishing when the primitive root is fixed. -/
theorem nativeConstantH2_subsingleton_of_brauer (hn : (n : L) ≠ 0)
    (ζ : rootsOfUnity n L) (hζ : IsPrimitiveRoot (ζ : Lˣ) n)
    (hfix : ∀ g : L ≃ₐ[K] L, g • ζ = ζ)
    (h : Subsingleton (_root_.BrauerGroup.{0,0} K)) :
    Subsingleton (continuousCohomology 2
      (discreteTopRep (Rep.trivial ℤ (L ≃ₐ[K] L) (ZMod n)))) :=
  nativeConstantH2_subsingleton_of_root K L n ζ hζ hfix
    (nativeRootH2_subsingleton_of_brauer K L n hn h)

end TruthMines.Core.Algebra.BrauerGroup
