module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# SmoothRegular

Regularity is preserved by smooth algebras over regular rings and, in particular, the stalks of a scheme smooth over a field are regular local rings. The proof uses standard étale charts, the local unramified maximal-ideal equality, and going-down for flat maps.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 600000

section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open Algebra IsLocalRing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
namespace TruthMines.Core.AlgebraicGeometry.SmoothRegular
section Local
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [IsRegularLocalRing A] [IsLocalRing B] [IsNoetherianRing B]
  [IsLocalHom (algebraMap A B)] [Module.Flat A B] [Algebra.EssFiniteType A B]
  [Algebra.FormallyUnramified A B]
include A in
theorem localRegular : IsRegularLocalRing B := by
  have hm := Algebra.FormallyUnramified.map_maximalIdeal (R:=A) (S:=B)
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  have hspan := Ideal.spanFinrank_map_le_of_fg (algebraMap A B) hfg
  letI : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm⟩
  have hheight : (maximalIdeal A).height ≤ (maximalIdeal B).height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B)]
    exact le_self_add
  have hdim : ringKrullDim A ≤ ringKrullDim B := by
    rw [← maximalIdeal_height_eq_ringKrullDim,← maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr hheight
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hm]
  exact le_trans (by exact_mod_cast hspan)
    ((IsRegularLocalRing.spanFinrank_maximalIdeal (R:=A)).le.trans hdim)
end Local
section Etale
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [IsRegularRing A] [Algebra.Etale A B]
include A in
theorem etaleLocalRegular (q : Ideal B) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let p := q.comap (algebraMap A B)
  letI : p.IsPrime := Ideal.IsPrime.comap _
  letI : q.LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p q
  letI : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    infer_instance
  letI : Algebra.EssFiniteType A (Localization.AtPrime q) :=
    Algebra.EssFiniteType.comp A B _
  letI : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_comp A _ _
  letI : Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.FormallyEtale.localization_base p.primeCompl
  exact localRegular (Localization.AtPrime p) (Localization.AtPrime q)
end Etale
section Smooth
variable (k R : Type u) [CommRing k] [IsRegularRing k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
include k in
theorem smoothLocalRegular (p : Ideal R) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨f,hf,n,H,hTower,hE⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R:=k) (p:=p)
  letI := H
  letI := hTower
  letI := hE
  let B := Localization.Away f
  let q := p.map (algebraMap R B)
  have hdis : Disjoint (Submonoid.powers f : Set R) p :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hf
  letI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) B p inferInstance hdis
  have hq : q.comap (algebraMap R B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) B inferInstance hdis
  letI : IsRegularLocalRing (Localization.AtPrime q) :=
    etaleLocalRegular (MvPolynomial (Fin n) k) B q
  letI : IsLocalization.AtPrime (Localization.AtPrime q) p := by
    let p' := q.comap (algebraMap R B)
    letI : p'.IsPrime := Ideal.IsPrime.comap _
    have he : p'.primeCompl = p.primeCompl := by
      ext a
      change a ∉ p' ↔ a ∉ p
      rw [show p' = p from hq]
    change IsLocalization p.primeCompl (Localization.AtPrime q)
    rw [← he]
    exact inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime q) p')
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime q) (Localization.AtPrime p)).toRingEquiv
include k in
/-- Stacks, Algebra, Lemma 10.163.10: smooth algebras over regular rings are regular. -/
theorem smoothRegularRing : IsRegularRing R := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  exact isRegularRing_iff.mpr (fun p _ => smoothLocalRegular k R p)
end Smooth

/-- Stacks, Varieties, Lemma 33.25.3: schemes smooth over a field have regular local rings. -/
theorem smoothStalkRegular {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨p,hp⟩ := hU.range_fromSpec.ge hxU
  let R := Γ(X,U)
  let a := Spec.preimage (hU.fromSpec ≫ f)
  letI := a.hom.toAlgebra
  have hs : Smooth (Spec.map a) := by
    rw [show Spec.map a = hU.fromSpec ≫ f from Spec.map_preimage _]
    infer_instance
  letI : Algebra.Smooth k R := (RingHom.smooth_algebraMap).1
    ((HasRingHomProperty.Spec_iff (P:=@Smooth)).mp hs)
  letI : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    smoothLocalRegular k R p.asIdeal
  let e : X.presheaf.stalk (hU.fromSpec p) ≅ ↧(Localization.AtPrime p.asIdeal) :=
    asIso (hU.fromSpec.stalkMap p) ≪≫ Spec.stalkIso R p
  rw [← hp]
  exact IsRegularLocalRing.of_ringEquiv e.symm.commRingCatIsoToRingEquiv
end TruthMines.Core.AlgebraicGeometry.SmoothRegular
end
