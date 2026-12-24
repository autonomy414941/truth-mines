module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Primary
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.PrimeToPDivisibility
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import Mathlib.GroupTheory.PGroup
import TruthMines.Core.NumberTheory.Arith.Adelic.Often
import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteInflation

/-!
# Finite-layer control theorem for `p`-primary elliptic Selmer groups

For a finite Galois extension `L / F` of Core number fields (`F ≤ L` with `(GKrel F L).Normal`),
an elliptic curve `W` over `F`, and a prime `p`, this file constructs the Galois action of
`Gal(L / F)` on the all-place `p`-primary Selmer group `pointPrimarySelmer L (W.baseChange L) p`,
the restriction homomorphism
`primarySelmerRestrict : pointPrimarySelmer F W p →+ primarySelmerGalInvariants hFL W p`
to the `Gal(L / F)`-invariant subgroup, and proves unconditional finiteness of both its kernel and
its cokernel together with explicit injectivity and bijectivity criteria.

## Main definitions and results

* `primaryH1Restrict`: the natural restriction homomorphism
  `pointPrimaryH1 F W p →+ pointPrimaryH1 L (W.baseChange L) p`.
* `primarySelmerGalAct`: `ℤ`-linear Galois representation of `Gal(L / F)` on
  `pointPrimarySelmer L (W.baseChange L) p`.
* `primarySelmerGalInvariants`: the `Gal(L / F)`-invariant subgroup of
  `pointPrimarySelmer L (W.baseChange L) p`.
* `primarySelmerRestrict`: the natural restriction homomorphism
  `pointPrimarySelmer F W p →+ primarySelmerGalInvariants hFL W p`.
* `finite_primarySelmerRestrict_ker`: unconditional finiteness of `(primarySelmerRestrict hFL W p).ker`.
* `primarySelmerRestrict_injective`: injectivity of `primarySelmerRestrict` when `Gal(L / F)` is a
  finite `p`-group and `W(F)[p] = 0`.
* `exceptionalControlPlace`, `finite_exceptionalControlPlaces`: the finite set of places of `F`
  where a local control obstruction can occur (finite places above `p`, finite places ramified in
  `L / F`, finite places without an integral good model for `W`, and when `p = 2` real infinite
  places that complexify in `L`).
* `placePointH1Map_eq_zero_of_not_exceptionalControlPlace`: vanishing of the local obstruction at
  every non-exceptional place of `F` for classes in `pointPrimaryH1 F W p` whose restriction to `L`
  is locally trivial.
* `finite_primarySelmerRestrict_coker`: unconditional finiteness of
  `primarySelmerGalInvariants hFL W p ⧸ (primarySelmerRestrict hFL W p).range`.
* `primarySelmerRestrict_bijective`: bijectivity of `primarySelmerRestrict` when `Gal(L / F)` is a
  `p`-group, `W(F)[p] = 0`, and each exceptional place has a place above it with vanishing
  `p`-primary local Galois `H¹`.

## References

* B. Mazur, *Rational points of abelian varieties with values in towers of number fields*,
  Invent. Math. 18 (1972), §4–§6.
* R. Greenberg, *Iwasawa theory for elliptic curves*, Arithmetic Theory of Elliptic Curves
  (Cetraro, 1997), Lecture Notes in Math. 1716, Springer (1999), §3 (finite-layer analogues of
  Lemmas 3.1–3.3 and 3.5, the finiteness aspect of Lemma 3.4, and Proposition 3.8).
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §3 and §6.
-/

public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Filter CategoryTheory groupCohomology
open scoped Classical Topology WeierstrassCurve.Affine
open WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

/-! ### Continuous cohomology conjugation and transgression across an open normal subgroup -/

section ContinuousCohomologyControl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def conjGroupHom (N : Subgroup G) [N.Normal] (g₀ : G) : N →ₜ* N where
  toFun n := ⟨g₀⁻¹ * n.val * g₀, Subgroup.Normal.conj_mem' ‹_› n.val n.prop g₀⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]
  continuous_toFun :=
    Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

private def conjCoeffHom (A : Rep ℤ G) (N : Subgroup G) [N.Normal] (g₀ : G) :
    Rep.res (conjGroupHom N g₀ : N →* N) (Rep.res N.subtype A) ⟶ Rep.res N.subtype A :=
  Rep.ofHom ⟨A.ρ g₀, fun n => LinearMap.ext fun a => by
    change A.ρ g₀ (A.ρ (g₀⁻¹ * n.val * g₀) a) = A.ρ n.val (A.ρ g₀ a)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      ← mul_assoc, mul_inv_cancel_left]⟩

private def nativeConjMap (A : Rep ℤ G) (N : Subgroup G) [N.Normal] (g₀ : G) :
    nativeH1 (Rep.res N.subtype A) ⟶ nativeH1 (Rep.res N.subtype A) :=
  _root_.ContinuousCohomology.map (conjGroupHom N g₀) (discreteTopHom (conjCoeffHom A N g₀)) 1

private theorem nativeConjMap_one (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (x : nativeH1 (Rep.res N.subtype A)) :
    nativeConjMap A N 1 x = x := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  unfold nativeConjMap
  have hmap := discreteH1Comparison_map (conjGroupHom N (1 : G)) (conjCoeffHom A N 1) hAN hAN x
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN x).prop
  rw [congrArg Subtype.val hmap]
  change (groupCohomology.map (conjGroupHom N (1 : G) : N →* N) (conjCoeffHom A N 1) 1)
    ((discreteH1Comparison (Rep.res N.subtype A) hAN x).val) = _
  rw [← hz, H1π_comp_map_apply]
  congr 1
  ext n
  change A.ρ (1 : G) (z ⟨(1 : G)⁻¹ * n.val * 1, _⟩) = z n
  have hn : (⟨(1 : G)⁻¹ * n.val * 1, Subgroup.Normal.conj_mem' ‹_› n.val n.prop 1⟩ : N) = n := by
    ext; simp
  rw [hn, map_one, Module.End.one_apply]

private theorem nativeConjMap_mul (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (g₁ g₂ : G) (x : nativeH1 (Rep.res N.subtype A)) :
    nativeConjMap A N g₁ (nativeConjMap A N g₂ x) = nativeConjMap A N (g₁ * g₂) x := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN x).prop
  have hm₂ : discreteH1Comparison _ hAN (nativeConjMap A N g₂ x) =
      mapContinuous (conjGroupHom N g₂ : N →* N) (conjGroupHom N g₂).continuous_toFun
        (conjCoeffHom A N g₂) (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjGroupHom N g₂) (conjCoeffHom A N g₂) hAN hAN x
  have hm₁ : discreteH1Comparison _ hAN (nativeConjMap A N g₁ (nativeConjMap A N g₂ x)) =
      mapContinuous (conjGroupHom N g₁ : N →* N) (conjGroupHom N g₁).continuous_toFun
        (conjCoeffHom A N g₁) (discreteH1Comparison _ hAN (nativeConjMap A N g₂ x)) :=
    discreteH1Comparison_map (conjGroupHom N g₁) (conjCoeffHom A N g₁) hAN hAN
      (nativeConjMap A N g₂ x)
  have hm₁₂ : discreteH1Comparison _ hAN (nativeConjMap A N (g₁ * g₂) x) =
      mapContinuous (conjGroupHom N (g₁ * g₂) : N →* N)
        (conjGroupHom N (g₁ * g₂)).continuous_toFun (conjCoeffHom A N (g₁ * g₂))
        (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjGroupHom N (g₁ * g₂))
      (conjCoeffHom A N (g₁ * g₂)) hAN hAN x
  rw [hm₁, hm₂, hm₁₂]
  change (groupCohomology.map (conjGroupHom N g₁ : N →* N) (conjCoeffHom A N g₁) 1)
      ((groupCohomology.map (conjGroupHom N g₂ : N →* N) (conjCoeffHom A N g₂) 1)
        (discreteH1Comparison _ hAN x).val) =
    (groupCohomology.map (conjGroupHom N (g₁ * g₂) : N →* N) (conjCoeffHom A N (g₁ * g₂)) 1)
      (discreteH1Comparison _ hAN x).val
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply]
  congr 1
  ext n
  change A.ρ g₁ (A.ρ g₂ (z ⟨g₂⁻¹ * (g₁⁻¹ * n.val * g₁) * g₂, _⟩)) =
    A.ρ (g₁ * g₂) (z ⟨(g₁ * g₂)⁻¹ * n.val * (g₁ * g₂), _⟩)
  have hn : (⟨g₂⁻¹ * (g₁⁻¹ * n.val * g₁) * g₂,
      Subgroup.Normal.conj_mem' ‹_› _ (Subgroup.Normal.conj_mem' ‹_› n.val n.prop g₁) g₂⟩ : N) =
    ⟨(g₁ * g₂)⁻¹ * n.val * (g₁ * g₂), Subgroup.Normal.conj_mem' ‹_› n.val n.prop (g₁ * g₂)⟩ := by
    ext; simp [mul_assoc]
  rw [hn, map_mul, Module.End.mul_apply]

private theorem nativeConjMap_mem_eq_self (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] {n₀ : G} (hn₀ : n₀ ∈ N)
    (x : nativeH1 (Rep.res N.subtype A)) :
    nativeConjMap A N n₀ x = x := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN x).prop
  have hm : discreteH1Comparison _ hAN (nativeConjMap A N n₀ x) =
      mapContinuous (conjGroupHom N n₀ : N →* N) (conjGroupHom N n₀).continuous_toFun
        (conjCoeffHom A N n₀) (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjGroupHom N n₀) (conjCoeffHom A N n₀) hAN hAN x
  rw [hm]
  change (groupCohomology.map (conjGroupHom N n₀ : N →* N) (conjCoeffHom A N n₀) 1)
    (discreteH1Comparison _ hAN x).val = (discreteH1Comparison _ hAN x).val
  rw [← hz, H1π_comp_map_apply, H1π_eq_iff]
  let m : N := ⟨n₀, hn₀⟩
  refine ⟨z m, funext fun n => ?_⟩
  let n' : N := conjGroupHom N n₀ n
  have hcomm : m * n' = n * m := by
    ext
    change n₀ * (n₀⁻¹ * n.val * n₀) = n.val * n₀
    rw [← mul_assoc, mul_inv_cancel_left]
  have e₁ := (mem_cocycles₁_iff z).mp z.prop m n'
  have e₂ := (mem_cocycles₁_iff z).mp z.prop n m
  rw [hcomm] at e₁
  have heq : (Rep.res N.subtype A).ρ m (z n') + z m =
      (Rep.res N.subtype A).ρ n (z m) + z n := e₁.symm.trans e₂
  change (Rep.res N.subtype A).ρ n (z m) - z m = A.ρ n₀ (z n') - z n
  have hρm : (Rep.res N.subtype A).ρ m (z n') = A.ρ n₀ (z n') := rfl
  rw [hρm] at heq
  calc (Rep.res N.subtype A).ρ n (z m) - z m
      = ((Rep.res N.subtype A).ρ n (z m) + z n) - z n - z m := by abel
    _ = (A.ρ n₀ (z n') + z m) - z n - z m := by rw [← heq]
    _ = A.ρ n₀ (z n') - z n := by abel

private theorem nativeConjMap_restriction (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (g₀ : G) (y : nativeH1 A) :
    nativeConjMap A N g₀ (nativeRestriction A N y) = nativeRestriction A N y := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison A hA y).prop
  have hres : discreteH1Comparison _ hAN (nativeRestriction A N y) =
      mapContinuous N.subtype continuous_subtype_val (𝟙 (Rep.res N.subtype A))
        (discreteH1Comparison A hA y) :=
    discreteH1Comparison_map ⟨N.subtype, continuous_subtype_val⟩
      (𝟙 (Rep.res N.subtype A)) hA hAN y
  have hm : discreteH1Comparison _ hAN (nativeConjMap A N g₀ (nativeRestriction A N y)) =
      mapContinuous (conjGroupHom N g₀ : N →* N) (conjGroupHom N g₀).continuous_toFun
        (conjCoeffHom A N g₀) (discreteH1Comparison _ hAN (nativeRestriction A N y)) :=
    discreteH1Comparison_map (conjGroupHom N g₀) (conjCoeffHom A N g₀) hAN hAN
      (nativeRestriction A N y)
  rw [hm]
  change (groupCohomology.map (conjGroupHom N g₀ : N →* N) (conjCoeffHom A N g₀) 1)
    (discreteH1Comparison _ hAN (nativeRestriction A N y)).val =
    (discreteH1Comparison _ hAN (nativeRestriction A N y)).val
  rw [congrArg Subtype.val hres]
  change (groupCohomology.map (conjGroupHom N g₀ : N →* N) (conjCoeffHom A N g₀) 1)
      ((groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1)
        (discreteH1Comparison A hA y).val) =
    (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1) (discreteH1Comparison A hA y).val
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_eq_iff]
  refine ⟨z g₀, funext fun n => ?_⟩
  have hcomm : g₀ * (g₀⁻¹ * n.val * g₀) = n.val * g₀ := by
    rw [← mul_assoc, mul_inv_cancel_left]
  have e₁ := (mem_cocycles₁_iff z).mp z.prop g₀ (g₀⁻¹ * n.val * g₀)
  have e₂ := (mem_cocycles₁_iff z).mp z.prop n.val g₀
  rw [hcomm] at e₁
  have heq : A.ρ g₀ (z (g₀⁻¹ * n.val * g₀)) + z g₀ = A.ρ n.val (z g₀) + z n.val :=
    e₁.symm.trans e₂
  change A.ρ n.val (z g₀) - z g₀ = A.ρ g₀ (z (g₀⁻¹ * n.val * g₀)) - z n.val
  calc A.ρ n.val (z g₀) - z g₀
      = (A.ρ n.val (z g₀) + z n.val) - z n.val - z g₀ := by abel
    _ = (A.ρ g₀ (z (g₀⁻¹ * n.val * g₀)) + z g₀) - z n.val - z g₀ := by rw [← heq]
    _ = A.ρ g₀ (z (g₀⁻¹ * n.val * g₀)) - z n.val := by abel

private theorem finite_nativeH1_of_finite {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Finite H] (B : Rep ℤ H)
    (hB : ∀ b : B, IsLocallyConstant (fun h : H => B.ρ h b)) [Finite B] :
    Finite (nativeH1 B) := by
  have : Finite (locallyConstantCocycles B) :=
    Finite.of_injective (fun z : locallyConstantCocycles B => (z.val : H → B))
      (fun z₁ z₂ h => Subtype.ext (Subtype.ext h))
  have : Finite (continuousClasses B) :=
    Finite.of_surjective _ (continuousClassMk_surjective B)
  exact Finite.of_equiv (continuousClasses B) (discreteH1Comparison B hB).symm.toEquiv

private theorem subsingleton_nativeH1_of_subsingleton {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (B : Rep ℤ H)
    (hB : ∀ b : B, IsLocallyConstant (fun h : H => B.ρ h b)) [Subsingleton B] :
    Subsingleton (nativeH1 B) := by
  have : Subsingleton (locallyConstantCocycles B) :=
    Function.Injective.subsingleton (f := fun z : locallyConstantCocycles B => (z.val : H → B))
      (fun z₁ z₂ h => Subtype.ext (Subtype.ext h))
  have : Subsingleton (continuousClasses B) :=
    (continuousClassMk_surjective B).subsingleton
  exact (discreteH1Comparison B hB).toEquiv.subsingleton

private theorem finite_ker_nativeRestriction [CompactSpace G] (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G))
    [Finite (A.quotientToInvariants N)] :
    Finite ((nativeRestriction A N).hom.toLinearMap.toAddMonoidHom).ker := by
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hN
  have : Finite (nativeH1 (A.quotientToInvariants N)) :=
    finite_nativeH1_of_finite (A.quotientToInvariants N) (quotient_orbit_locallyConstant A N hA)
  have hexact := (native_inflation_restriction A N hA).2
  let f : nativeH1 (A.quotientToInvariants N) →+
      ((nativeRestriction A N).hom.toLinearMap.toAddMonoidHom).ker :=
    ((nativeInflation A N).hom.toLinearMap.toAddMonoidHom).codRestrict _ (fun z =>
      (hexact (nativeInflation A N z)).mpr ⟨z, rfl⟩)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (hexact y).mp hy
    exact ⟨z, rfl⟩
  exact Finite.of_surjective f hf_surj

private theorem injective_nativeRestriction_of_subsingleton (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal]
    [Subsingleton (A.quotientToInvariants N)] :
    Function.Injective (nativeRestriction A N) := by
  have : Subsingleton (nativeH1 (A.quotientToInvariants N)) :=
    subsingleton_nativeH1_of_subsingleton (A.quotientToInvariants N)
      (quotient_orbit_locallyConstant A N hA)
  have hexact := (native_inflation_restriction A N hA).2
  intro y₁ y₂ hy
  have hsub : nativeRestriction A N (y₁ - y₂) = 0 := by
    rw [map_sub, hy, sub_self]
  obtain ⟨z, hz⟩ := (hexact (y₁ - y₂)).mp hsub
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

private def nativeRestrictionInvariants (A : Rep ℤ G) (N : Subgroup G) [N.Normal] :
    AddSubgroup (nativeH1 (Rep.res N.subtype A)) where
  carrier := {x | ∀ g : G, nativeConjMap A N g x = x}
  zero_mem' g := map_zero _
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  neg_mem' {a} ha g := by rw [map_neg, ha g]

private def nativeRestrictionToInvariants (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] :
    nativeH1 A →+ nativeRestrictionInvariants A N :=
  ((nativeRestriction A N).hom.toLinearMap.toAddMonoidHom).codRestrict
    (nativeRestrictionInvariants A N)
    (fun y g => nativeConjMap_restriction A hA N g y)

/-- Transgression 2-cocycle injection from
`nativeRestrictionInvariants A N ⧸ (nativeRestrictionToInvariants A hA N).range`
into `(G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N`. -/
private theorem exists_injective_transgression (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) :
    ∃ Φ : (nativeRestrictionInvariants A N ⧸ (nativeRestrictionToInvariants A hA N).range) →
        ((G ⧸ N) × (G ⧸ N) → A.quotientToInvariants N),
      Function.Injective Φ := by
  let hAN := restricted_orbit_locallyConstant A N hA
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology_iff.mpr hN
  let sec : G ⧸ N → G := Cohomology.MixedGauge.sectionRep N
  have hsec_one : sec 1 = 1 := Cohomology.MixedGauge.sectionRep_one N
  have hsec_mk (q : G ⧸ N) : QuotientGroup.mk (s := N) (sec q) = q :=
    Cohomology.MixedGauge.quotientMap_sectionRep N q
  let npart : G → N := Cohomology.MixedGauge.componentN N
  have hnpart_mul (g : G) : (npart g).val * sec (QuotientGroup.mk (s := N) g) = g :=
    Cohomology.MixedGauge.componentN_mul_sectionRep N g
  have hnpart_of_mem (n : N) : npart n.val = n := by
    have h1 := Cohomology.MixedGauge.componentN_mul_N N n (Cohomology.MixedGauge.sectionRep N 1)
    rw [Cohomology.MixedGauge.componentN_sectionRep, mul_one,
      Cohomology.MixedGauge.sectionRep_one, mul_one] at h1
    exact h1
  have hmk_lc : IsLocallyConstant (fun g : G => QuotientGroup.mk (s := N) g) := by
    rw [IsLocallyConstant.iff_continuous]
    exact QuotientGroup.continuous_mk
  have hnpart_cont : Continuous npart :=
    Continuous.subtype_mk
      (continuous_id.mul
        (((continuous_of_discreteTopology (f := sec)).comp QuotientGroup.continuous_mk).inv)) _
  let rep (ξ : nativeRestrictionInvariants A N ⧸ (nativeRestrictionToInvariants A hA N).range) :
      nativeRestrictionInvariants A N := Quotient.out ξ
  have hz_ex (ξ : nativeRestrictionInvariants A N ⧸ (nativeRestrictionToInvariants A hA N).range) :
      ∃ z : cocycles₁ (Rep.res N.subtype A), IsLocallyConstant (z : N → A) ∧
        H1π (Rep.res N.subtype A) z =
          (discreteH1Comparison (Rep.res N.subtype A) hAN (rep ξ).val).val :=
    (mem_continuousClasses_iff _ _).mp
      (discreteH1Comparison (Rep.res N.subtype A) hAN (rep ξ).val).prop
  let z_of (ξ) : cocycles₁ (Rep.res N.subtype A) := Classical.choose (hz_ex ξ)
  have hz_lc (ξ) : IsLocallyConstant (z_of ξ : N → A) := (Classical.choose_spec (hz_ex ξ)).1
  have hz_cls (ξ) : H1π (Rep.res N.subtype A) (z_of ξ) =
      (discreteH1Comparison (Rep.res N.subtype A) hAN (rep ξ).val).val :=
    (Classical.choose_spec (hz_ex ξ)).2
  have hb_ex (ξ) (q : G ⧸ N) :
      ∃ b : A, ∀ n : N,
        A.ρ (sec q) ((z_of ξ) (conjGroupHom N (sec q) n)) - (z_of ξ) n =
          A.ρ n.val b - b := by
    have hfix : nativeConjMap A N (sec q) (rep ξ).val = (rep ξ).val := (rep ξ).prop (sec q)
    have hm : discreteH1Comparison _ hAN (nativeConjMap A N (sec q) (rep ξ).val) =
        mapContinuous (conjGroupHom N (sec q) : N →* N)
          (conjGroupHom N (sec q)).continuous_toFun (conjCoeffHom A N (sec q))
          (discreteH1Comparison _ hAN (rep ξ).val) :=
      discreteH1Comparison_map (conjGroupHom N (sec q)) (conjCoeffHom A N (sec q))
        hAN hAN (rep ξ).val
    have heq : (groupCohomology.map (conjGroupHom N (sec q) : N →* N)
        (conjCoeffHom A N (sec q)) 1)
        ((discreteH1Comparison (Rep.res N.subtype A) hAN (rep ξ).val).val) =
      (discreteH1Comparison (Rep.res N.subtype A) hAN (rep ξ).val).val := by
      have hm' := congrArg Subtype.val hm
      rw [hfix] at hm'
      exact hm'.symm
    rw [← hz_cls ξ, H1π_comp_map_apply, H1π_eq_iff] at heq
    obtain ⟨b, hb⟩ := heq
    exact ⟨b, fun n => (congrFun hb n).symm⟩
  let b_of (ξ) (q : G ⧸ N) : A :=
    if q = 1 then 0 else Classical.choose (hb_ex ξ q)
  have hb_one (ξ) : b_of ξ 1 = 0 := by simp [b_of]
  have hb_spec (ξ) (q : G ⧸ N) (n : N) :
      A.ρ (sec q) ((z_of ξ) (conjGroupHom N (sec q) n)) - (z_of ξ) n =
        A.ρ n.val (b_of ξ q) - b_of ξ q := by
    dsimp [b_of]
    split_ifs with hq
    · subst hq
      rw [hsec_one, map_one, Module.End.one_apply, map_zero, sub_zero]
      have hn : conjGroupHom N (1 : G) n = n :=
        Subtype.ext (by change (1 : G)⁻¹ * n.val * 1 = n.val; simp)
      rw [hn, sub_self]
    · exact Classical.choose_spec (hb_ex ξ q) n
  let Z_of (ξ) (g : G) : A :=
    A.ρ (npart g).val (b_of ξ (QuotientGroup.mk (s := N) g)) + (z_of ξ) (npart g)
  have hZ_on_N (ξ) (n : N) : Z_of ξ n.val = (z_of ξ) n := by
    dsimp [Z_of]
    have hmk : QuotientGroup.mk (s := N) n.val = 1 := (QuotientGroup.eq_one_iff n.val).mpr n.prop
    rw [hmk, hb_one ξ, map_zero, zero_add, hnpart_of_mem n]
  have hZ_lc (ξ) : IsLocallyConstant (Z_of ξ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g₀
    let q₀ : G ⧸ N := QuotientGroup.mk (s := N) g₀
    have hq_ev : ∀ᶠ g : G in 𝓝 g₀, QuotientGroup.mk (s := N) g = q₀ :=
      hmk_lc.eventually_eq g₀
    have hb_ev : ∀ᶠ g : G in 𝓝 g₀, A.ρ (npart g).val (b_of ξ q₀) =
        A.ρ (npart g₀).val (b_of ξ q₀) :=
      ((hA (b_of ξ q₀)).comp_continuous
        (continuous_subtype_val.comp hnpart_cont)).eventually_eq g₀
    have hz_ev : ∀ᶠ g : G in 𝓝 g₀, (z_of ξ) (npart g) = (z_of ξ) (npart g₀) :=
      ((hz_lc ξ).comp_continuous hnpart_cont).eventually_eq g₀
    filter_upwards [hq_ev, hb_ev, hz_ev] with g hq hb hz
    dsimp [Z_of]
    rw [hq, hb, hz]
  let C_raw (ξ) (q₁ q₂ : G ⧸ N) : A :=
    let m := npart (sec q₁ * sec q₂)
    A.ρ m.val (b_of ξ (q₁ * q₂)) + (z_of ξ) m - A.ρ (sec q₁) (b_of ξ q₂) - b_of ξ q₁
  have hZ_defect_mul (ξ) (g₁ g₂ : G) :
      Z_of ξ (g₁ * g₂) - (A.ρ g₁ (Z_of ξ g₂) + Z_of ξ g₁) =
        A.ρ ((npart g₁).val * (sec (QuotientGroup.mk (s := N) g₁) * (npart g₂).val *
          (sec (QuotientGroup.mk (s := N) g₁))⁻¹))
          (C_raw ξ (QuotientGroup.mk (s := N) g₁) (QuotientGroup.mk (s := N) g₂)) := by
    let q₁ : G ⧸ N := QuotientGroup.mk (s := N) g₁
    let q₂ : G ⧸ N := QuotientGroup.mk (s := N) g₂
    let n₁ : N := npart g₁
    let n₂ : N := npart g₂
    let s₁ : G := sec q₁
    let s₂ : G := sec q₂
    let n₂' : N := ⟨s₁ * n₂.val * s₁⁻¹, by
      simpa using Subgroup.Normal.conj_mem' ‹_› n₂.val n₂.prop s₁⁻¹⟩
    let m : N := npart (s₁ * s₂)
    have hconj_n₂' : conjGroupHom N s₁ n₂' = n₂ := by
      ext
      change s₁⁻¹ * (s₁ * n₂.val * s₁⁻¹) * s₁ = n₂.val
      simp [mul_assoc]
    have hmk_s12 : QuotientGroup.mk (s := N) (s₁ * s₂) = q₁ * q₂ := by
      rw [QuotientGroup.mk_mul, hsec_mk, hsec_mk]
    have hm_mul : m.val * sec (q₁ * q₂) = s₁ * s₂ := by
      have h := hnpart_mul (s₁ * s₂)
      rwa [hmk_s12] at h
    have hmk_g12 : QuotientGroup.mk (s := N) (g₁ * g₂) = q₁ * q₂ := by
      rw [QuotientGroup.mk_mul]
    have hnpart_g12 : npart (g₁ * g₂) = n₁ * n₂' * m := by
      ext
      change (g₁ * g₂) * (sec (QuotientGroup.mk (s := N) (g₁ * g₂)))⁻¹ =
        n₁.val * n₂'.val * m.val
      rw [hmk_g12]
      apply mul_right_cancel (b := sec (q₁ * q₂))
      rw [inv_mul_cancel_right, mul_assoc (n₁.val * n₂'.val) m.val, hm_mul]
      calc g₁ * g₂
          = (n₁.val * s₁) * (n₂.val * s₂) := by rw [hnpart_mul g₁, hnpart_mul g₂]
        _ = n₁.val * (s₁ * n₂.val * s₁⁻¹) * (s₁ * s₂) := by group
    have hZ12 : Z_of ξ (g₁ * g₂) =
        A.ρ (n₁ * n₂').val (A.ρ m.val (b_of ξ (q₁ * q₂)) + (z_of ξ) m) +
          (z_of ξ) (n₁ * n₂') := by
      change A.ρ (npart (g₁ * g₂)).val (b_of ξ (QuotientGroup.mk (s := N) (g₁ * g₂))) +
          (z_of ξ) (npart (g₁ * g₂)) = _
      rw [hmk_g12, hnpart_g12]
      have hzc := (mem_cocycles₁_iff (z_of ξ)).mp (z_of ξ).prop (n₁ * n₂') m
      have hρc : (Rep.res N.subtype A).ρ (n₁ * n₂') ((z_of ξ) m) =
          A.ρ (n₁ * n₂').val ((z_of ξ) m) := rfl
      rw [hzc, hρc]
      have hρm : A.ρ (n₁ * n₂' * m).val (b_of ξ (q₁ * q₂)) =
          A.ρ (n₁ * n₂').val (A.ρ m.val (b_of ξ (q₁ * q₂))) := by
        change A.ρ ((n₁ * n₂').val * m.val) (b_of ξ (q₁ * q₂)) = _
        rw [map_mul, Module.End.mul_apply]
      rw [hρm, map_add]
      abel
    have hZ1_2 : A.ρ g₁ (Z_of ξ g₂) + Z_of ξ g₁ =
        A.ρ (n₁ * n₂').val (A.ρ s₁ (b_of ξ q₂) + b_of ξ q₁) + (z_of ξ) (n₁ * n₂') := by
      have hρ_g₁ : A.ρ g₁ = A.ρ n₁.val * A.ρ s₁ := by
        rw [← hnpart_mul g₁, map_mul]
      change A.ρ g₁ (A.ρ n₂.val (b_of ξ q₂) + (z_of ξ) n₂) +
          (A.ρ n₁.val (b_of ξ q₁) + (z_of ξ) n₁) = _
      rw [hρ_g₁, Module.End.mul_apply, map_add, map_add]
      have hs₁_n₂ : A.ρ s₁ (A.ρ n₂.val (b_of ξ q₂)) = A.ρ n₂'.val (A.ρ s₁ (b_of ξ q₂)) := by
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        have heq_g : s₁ * n₂.val = n₂'.val * s₁ := by
          change s₁ * n₂.val = (s₁ * n₂.val * s₁⁻¹) * s₁
          simp [mul_assoc]
        rw [heq_g]
      have hs₁_z : A.ρ s₁ ((z_of ξ) n₂) =
          (z_of ξ) n₂' + A.ρ n₂'.val (b_of ξ q₁) - b_of ξ q₁ := by
        have hb' := hb_spec ξ q₁ n₂'
        rw [hconj_n₂'] at hb'
        calc A.ρ s₁ ((z_of ξ) n₂)
            = (A.ρ s₁ ((z_of ξ) n₂) - (z_of ξ) n₂') + (z_of ξ) n₂' := by abel
          _ = (A.ρ n₂'.val (b_of ξ q₁) - b_of ξ q₁) + (z_of ξ) n₂' := by rw [hb']
          _ = (z_of ξ) n₂' + A.ρ n₂'.val (b_of ξ q₁) - b_of ξ q₁ := by abel
      rw [hs₁_n₂, hs₁_z, map_sub, map_add, map_add]
      have hzc := (mem_cocycles₁_iff (z_of ξ)).mp (z_of ξ).prop n₁ n₂'
      have hρc : (Rep.res N.subtype A).ρ n₁ ((z_of ξ) n₂') = A.ρ n₁.val ((z_of ξ) n₂') := rfl
      rw [hzc, hρc]
      have hmul_val : A.ρ (n₁ * n₂').val = A.ρ n₁.val * A.ρ n₂'.val := A.ρ.map_mul n₁.val n₂'.val
      rw [hmul_val, Module.End.mul_apply, Module.End.mul_apply]
      abel
    rw [hZ12, hZ1_2]
    change (A.ρ (n₁ * n₂').val (A.ρ m.val (b_of ξ (q₁ * q₂)) + (z_of ξ) m) +
        (z_of ξ) (n₁ * n₂')) -
      (A.ρ (n₁ * n₂').val (A.ρ s₁ (b_of ξ q₂) + b_of ξ q₁) + (z_of ξ) (n₁ * n₂')) =
      A.ρ (n₁ * n₂').val (A.ρ m.val (b_of ξ (q₁ * q₂)) + (z_of ξ) m -
        A.ρ s₁ (b_of ξ q₂) - b_of ξ q₁)
    rw [map_sub, map_sub, map_add, map_add]
    abel
  have hC_inv (ξ) (q₁ q₂ : G ⧸ N) (n : N) :
      A.ρ n.val (C_raw ξ q₁ q₂) = C_raw ξ q₁ q₂ := by
    let s₁ := sec q₁
    let s₂ := sec q₂
    let s₁₂ := sec (q₁ * q₂)
    let m := npart (s₁ * s₂)
    have hmk_s12 : QuotientGroup.mk (s := N) (s₁ * s₂) = q₁ * q₂ := by
      rw [QuotientGroup.mk_mul, hsec_mk, hsec_mk]
    have hm_mul : m.val * s₁₂ = s₁ * s₂ := by
      have h := hnpart_mul (s₁ * s₂)
      rwa [hmk_s12] at h
    let n_m : N := conjGroupHom N m.val n
    let n_1 : N := conjGroupHom N s₁ n
    let n_12 : N := conjGroupHom N s₁₂ n_m
    have hn_12_eq : n_12 = conjGroupHom N s₂ n_1 := by
      ext
      change s₁₂⁻¹ * (m.val⁻¹ * n.val * m.val) * s₁₂ = s₂⁻¹ * (s₁⁻¹ * n.val * s₁) * s₂
      have hms : s₁₂⁻¹ * m.val⁻¹ = (m.val * s₁₂)⁻¹ := (mul_inv_rev m.val s₁₂).symm
      calc s₁₂⁻¹ * (m.val⁻¹ * n.val * m.val) * s₁₂
          = (s₁₂⁻¹ * m.val⁻¹) * n.val * (m.val * s₁₂) := by group
        _ = (s₁ * s₂)⁻¹ * n.val * (s₁ * s₂) := by rw [hms, hm_mul]
        _ = s₂⁻¹ * (s₁⁻¹ * n.val * s₁) * s₂ := by group
    have hcomm_m : m * n_m = n * m := by
      ext
      change m.val * (m.val⁻¹ * n.val * m.val) = n.val * m.val
      rw [← mul_assoc, mul_inv_cancel_left]
    have ez₁ := (mem_cocycles₁_iff (z_of ξ)).mp (z_of ξ).prop m n_m
    have ez₂ := (mem_cocycles₁_iff (z_of ξ)).mp (z_of ξ).prop n m
    rw [hcomm_m] at ez₁
    have hz_diff : A.ρ n.val ((z_of ξ) m) - (z_of ξ) m =
        A.ρ m.val ((z_of ξ) n_m) - (z_of ξ) n := by
      have heq : A.ρ m.val ((z_of ξ) n_m) + (z_of ξ) m = A.ρ n.val ((z_of ξ) m) + (z_of ξ) n :=
        ez₁.symm.trans ez₂
      calc A.ρ n.val ((z_of ξ) m) - (z_of ξ) m
          = (A.ρ n.val ((z_of ξ) m) + (z_of ξ) n) - (z_of ξ) m - (z_of ξ) n := by abel
        _ = (A.ρ m.val ((z_of ξ) n_m) + (z_of ξ) m) - (z_of ξ) m - (z_of ξ) n := by rw [← heq]
        _ = A.ρ m.val ((z_of ξ) n_m) - (z_of ξ) n := by abel
    have hterm_b12 : A.ρ n.val (A.ρ m.val (b_of ξ (q₁ * q₂))) - A.ρ m.val (b_of ξ (q₁ * q₂)) =
        A.ρ (s₁ * s₂) ((z_of ξ) n_12) - A.ρ m.val ((z_of ξ) n_m) := by
      have hnm : n.val * m.val = m.val * n_m.val := by
        have h : m.val * (m.val⁻¹ * n.val * m.val) = n.val * m.val := by group
        exact h.symm
      calc A.ρ n.val (A.ρ m.val (b_of ξ (q₁ * q₂))) - A.ρ m.val (b_of ξ (q₁ * q₂))
          = A.ρ (n.val * m.val) (b_of ξ (q₁ * q₂)) - A.ρ m.val (b_of ξ (q₁ * q₂)) := by
              rw [← Module.End.mul_apply, ← map_mul]
        _ = A.ρ m.val (A.ρ n_m.val (b_of ξ (q₁ * q₂)) - b_of ξ (q₁ * q₂)) := by
              rw [hnm, map_sub, ← Module.End.mul_apply, ← map_mul]
        _ = A.ρ m.val (A.ρ s₁₂ ((z_of ξ) n_12) - (z_of ξ) n_m) := by
              rw [← hb_spec ξ (q₁ * q₂) n_m]
        _ = A.ρ (m.val * s₁₂) ((z_of ξ) n_12) - A.ρ m.val ((z_of ξ) n_m) := by
              rw [map_sub, ← Module.End.mul_apply, ← map_mul]
        _ = A.ρ (s₁ * s₂) ((z_of ξ) n_12) - A.ρ m.val ((z_of ξ) n_m) := by rw [hm_mul]
    have hterm_b2 : A.ρ n.val (A.ρ s₁ (b_of ξ q₂)) - A.ρ s₁ (b_of ξ q₂) =
        A.ρ (s₁ * s₂) ((z_of ξ) n_12) - A.ρ s₁ ((z_of ξ) n_1) := by
      have hns₁ : n.val * s₁ = s₁ * n_1.val := by
        change n.val * s₁ = s₁ * (s₁⁻¹ * n.val * s₁)
        rw [← mul_assoc, mul_inv_cancel_left]
      calc A.ρ n.val (A.ρ s₁ (b_of ξ q₂)) - A.ρ s₁ (b_of ξ q₂)
          = A.ρ (n.val * s₁) (b_of ξ q₂) - A.ρ s₁ (b_of ξ q₂) := by
              rw [map_mul, Module.End.mul_apply]
        _ = A.ρ s₁ (A.ρ n_1.val (b_of ξ q₂) - b_of ξ q₂) := by
              rw [hns₁, map_mul, Module.End.mul_apply, map_sub]
        _ = A.ρ s₁ (A.ρ s₂ ((z_of ξ) (conjGroupHom N s₂ n_1)) - (z_of ξ) n_1) := by
              rw [← hb_spec ξ q₂ n_1]
        _ = A.ρ (s₁ * s₂) ((z_of ξ) n_12) - A.ρ s₁ ((z_of ξ) n_1) := by
              rw [← hn_12_eq, map_sub, map_mul, Module.End.mul_apply]
    have hterm_b1 : A.ρ n.val (b_of ξ q₁) - b_of ξ q₁ =
        A.ρ s₁ ((z_of ξ) n_1) - (z_of ξ) n := (hb_spec ξ q₁ n).symm
    apply sub_eq_zero.mp
    change A.ρ n.val (A.ρ m.val (b_of ξ (q₁ * q₂)) + (z_of ξ) m -
        A.ρ s₁ (b_of ξ q₂) - b_of ξ q₁) -
      (A.ρ m.val (b_of ξ (q₁ * q₂)) + (z_of ξ) m - A.ρ s₁ (b_of ξ q₂) - b_of ξ q₁) = 0
    rw [map_sub, map_sub, map_add]
    calc (A.ρ n.val (A.ρ m.val (b_of ξ (q₁ * q₂))) + A.ρ n.val ((z_of ξ) m) -
          A.ρ n.val (A.ρ s₁ (b_of ξ q₂)) - A.ρ n.val (b_of ξ q₁)) -
        (A.ρ m.val (b_of ξ (q₁ * q₂)) + (z_of ξ) m - A.ρ s₁ (b_of ξ q₂) - b_of ξ q₁)
        = (A.ρ n.val (A.ρ m.val (b_of ξ (q₁ * q₂))) - A.ρ m.val (b_of ξ (q₁ * q₂))) +
          (A.ρ n.val ((z_of ξ) m) - (z_of ξ) m) -
          (A.ρ n.val (A.ρ s₁ (b_of ξ q₂)) - A.ρ s₁ (b_of ξ q₂)) -
          (A.ρ n.val (b_of ξ q₁) - b_of ξ q₁) := by abel
      _ = 0 := by rw [hterm_b12, hz_diff, hterm_b2, hterm_b1]; abel
  let Φ (ξ : nativeRestrictionInvariants A N ⧸ (nativeRestrictionToInvariants A hA N).range)
      (qq : (G ⧸ N) × (G ⧸ N)) : A.quotientToInvariants N :=
    ⟨C_raw ξ qq.1 qq.2, fun n => hC_inv ξ qq.1 qq.2 n⟩
  refine ⟨Φ, fun ξ₁ ξ₂ hΦ => ?_⟩
  let W : G → A := fun g => Z_of ξ₁ g - Z_of ξ₂ g
  have hW_coc : W ∈ cocycles₁ A := by
    rw [mem_cocycles₁_iff]
    intro g₁ g₂
    let q₁ := QuotientGroup.mk (s := N) g₁
    let q₂ := QuotientGroup.mk (s := N) g₂
    let n_act : N := ⟨(npart g₁).val * (sec q₁ * (npart g₂).val * (sec q₁)⁻¹),
      N.mul_mem (npart g₁).prop
        (by simpa using Subgroup.Normal.conj_mem' ‹_› (npart g₂).val (npart g₂).prop (sec q₁)⁻¹)⟩
    have hd₁ : Z_of ξ₁ (g₁ * g₂) - (A.ρ g₁ (Z_of ξ₁ g₂) + Z_of ξ₁ g₁) = C_raw ξ₁ q₁ q₂ :=
      (hZ_defect_mul ξ₁ g₁ g₂).trans (hC_inv ξ₁ q₁ q₂ n_act)
    have hd₂ : Z_of ξ₂ (g₁ * g₂) - (A.ρ g₁ (Z_of ξ₂ g₂) + Z_of ξ₂ g₁) = C_raw ξ₂ q₁ q₂ :=
      (hZ_defect_mul ξ₂ g₁ g₂).trans (hC_inv ξ₂ q₁ q₂ n_act)
    have hC_eq : C_raw ξ₁ q₁ q₂ = C_raw ξ₂ q₁ q₂ :=
      congrArg Subtype.val (congrFun hΦ (q₁, q₂))
    dsimp [W]
    rw [map_sub]
    apply sub_eq_zero.mp
    calc (Z_of ξ₁ (g₁ * g₂) - Z_of ξ₂ (g₁ * g₂)) -
          (A.ρ g₁ (Z_of ξ₁ g₂) - A.ρ g₁ (Z_of ξ₂ g₂) + (Z_of ξ₁ g₁ - Z_of ξ₂ g₁))
        = (Z_of ξ₁ (g₁ * g₂) - (A.ρ g₁ (Z_of ξ₁ g₂) + Z_of ξ₁ g₁)) -
          (Z_of ξ₂ (g₁ * g₂) - (A.ρ g₁ (Z_of ξ₂ g₂) + Z_of ξ₂ g₁)) := by abel
      _ = C_raw ξ₁ q₁ q₂ - C_raw ξ₂ q₁ q₂ := by rw [hd₁, hd₂]
      _ = 0 := sub_eq_zero.mpr hC_eq
  have hW_lc : IsLocallyConstant W := (hZ_lc ξ₁).sub (hZ_lc ξ₂)
  let cW : continuousClasses A := ⟨H1π A ⟨W, hW_coc⟩, ⟨W, hW_coc⟩, hW_lc, rfl⟩
  let y : nativeH1 A := (discreteH1Comparison A hA).symm cW
  have hy_res : nativeRestriction A N y = (rep ξ₁).val - (rep ξ₂).val := by
    apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
    apply Subtype.ext
    have hres : discreteH1Comparison _ hAN (nativeRestriction A N y) =
        mapContinuous N.subtype continuous_subtype_val (𝟙 (Rep.res N.subtype A))
          (discreteH1Comparison A hA y) :=
      discreteH1Comparison_map ⟨N.subtype, continuous_subtype_val⟩
        (𝟙 (Rep.res N.subtype A)) hA hAN y
    rw [congrArg Subtype.val hres]
    change (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1)
        ((discreteH1Comparison A hA y).val) =
      (discreteH1Comparison (Rep.res N.subtype A) hAN ((rep ξ₁).val - (rep ξ₂).val)).val
    have hy_val : (discreteH1Comparison A hA y).val = H1π A ⟨W, hW_coc⟩ := by
      dsimp [y]
      rw [LinearEquiv.apply_symm_apply]
    rw [hy_val, H1π_comp_map_apply, map_sub, Submodule.coe_sub, ← hz_cls ξ₁, ← hz_cls ξ₂,
      ← map_sub]
    congr 1
    ext n
    change Z_of ξ₁ n.val - Z_of ξ₂ n.val = (z_of ξ₁) n - (z_of ξ₂) n
    rw [hZ_on_N ξ₁ n, hZ_on_N ξ₂ n]
  have hmem : rep ξ₁ - rep ξ₂ ∈ (nativeRestrictionToInvariants A hA N).range :=
    ⟨y, Subtype.ext hy_res⟩
  have hmk_eq : QuotientAddGroup.mk (s := (nativeRestrictionToInvariants A hA N).range) (rep ξ₁) =
      QuotientAddGroup.mk (rep ξ₂) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hmem
  have hout₁ : QuotientAddGroup.mk (s := (nativeRestrictionToInvariants A hA N).range) (rep ξ₁) =
      ξ₁ := Quotient.out_eq ξ₁
  have hout₂ : QuotientAddGroup.mk (s := (nativeRestrictionToInvariants A hA N).range) (rep ξ₂) =
      ξ₂ := Quotient.out_eq ξ₂
  exact hout₁.symm.trans (hmk_eq.trans hout₂)

private theorem finite_coker_nativeRestrictionToInvariants [CompactSpace G] (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G))
    [Finite (A.quotientToInvariants N)] :
    Finite (nativeRestrictionInvariants A N ⧸ (nativeRestrictionToInvariants A hA N).range) := by
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hN
  obtain ⟨Φ, hΦ⟩ := exists_injective_transgression A hA N hN
  exact Finite.of_injective Φ hΦ

private theorem surjective_nativeRestrictionToInvariants_of_subsingleton (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G))
    [Subsingleton (A.quotientToInvariants N)] :
    Function.Surjective (nativeRestrictionToInvariants A hA N) := by
  obtain ⟨Φ, hΦ⟩ := exists_injective_transgression A hA N hN
  have : Subsingleton
      (nativeRestrictionInvariants A N ⧸ (nativeRestrictionToInvariants A hA N).range) :=
    hΦ.subsingleton
  intro x
  have hmk : QuotientAddGroup.mk (s := (nativeRestrictionToInvariants A hA N).range) x = 0 :=
    Subsingleton.elim _ _
  exact (QuotientAddGroup.eq_zero_iff x).mp hmk

private def cMulEquivToHom {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁]
    [Group H₂] [TopologicalSpace H₂] (φ : H₁ ≃ₜ* H₂) : H₁ →ₜ* H₂ :=
  ⟨φ.toMulEquiv.toMonoidHom, φ.continuous_toFun⟩

private def cMulEquivInvHom {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁]
    [Group H₂] [TopologicalSpace H₂] (φ : H₁ ≃ₜ* H₂) : H₂ →ₜ* H₁ :=
  ⟨φ.symm.toMulEquiv.toMonoidHom, φ.continuous_invFun⟩

private def repEquivHomForward {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁]
    [Group H₂] [TopologicalSpace H₂]
    (φ : H₁ ≃ₜ* H₂) {A₁ : Rep ℤ H₁} {A₂ : Rep ℤ H₂} (e : A₁ ≃+ A₂)
    (he : ∀ g : H₁, ∀ a : A₁, e (A₁.ρ g a) = A₂.ρ (φ g) (e a)) :
    Rep.res (cMulEquivInvHom φ : H₂ →* H₁) A₁ ⟶ A₂ :=
  Rep.ofHom ⟨e.toIntLinearEquiv.toLinearMap, fun h₂ => LinearMap.ext fun a => by
    change e (A₁.ρ (φ.symm h₂) a) = A₂.ρ h₂ (e a)
    rw [he (φ.symm h₂) a, ContinuousMulEquiv.apply_symm_apply]⟩

private def repEquivHomBackward {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁]
    [Group H₂] [TopologicalSpace H₂]
    (φ : H₁ ≃ₜ* H₂) {A₁ : Rep ℤ H₁} {A₂ : Rep ℤ H₂} (e : A₁ ≃+ A₂)
    (he : ∀ g : H₁, ∀ a : A₁, e (A₁.ρ g a) = A₂.ρ (φ g) (e a)) :
    Rep.res (cMulEquivToHom φ : H₁ →* H₂) A₂ ⟶ A₁ :=
  Rep.ofHom ⟨e.symm.toIntLinearEquiv.toLinearMap, fun h₁ => LinearMap.ext fun a => by
    change e.symm (A₂.ρ (φ h₁) a) = A₁.ρ h₁ (e.symm a)
    apply e.injective
    rw [AddEquiv.apply_symm_apply, he h₁ (e.symm a), AddEquiv.apply_symm_apply]⟩

private def nativeH1Equiv {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
    [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
    (φ : H₁ ≃ₜ* H₂) {A₁ : Rep ℤ H₁} {A₂ : Rep ℤ H₂}
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : H₁ => A₁.ρ g a))
    (hA₂ : ∀ a : A₂, IsLocallyConstant (fun g : H₂ => A₂.ρ g a))
    (e : A₁ ≃+ A₂) (he : ∀ g : H₁, ∀ a : A₁, e (A₁.ρ g a) = A₂.ρ (φ g) (e a)) :
    nativeH1 A₁ ≃+ nativeH1 A₂ := by
  let φ_inv := cMulEquivInvHom φ
  let φ_to := cMulEquivToHom φ
  let f_to := repEquivHomForward φ e he
  let f_inv := repEquivHomBackward φ e he
  let toF := _root_.ContinuousCohomology.map φ_inv (discreteTopHom f_to) 1
  let invF := _root_.ContinuousCohomology.map φ_to (discreteTopHom f_inv) 1
  refine {
    toFun := ConcreteCategory.hom toF
    invFun := ConcreteCategory.hom invF
    left_inv := fun x => by
      apply (discreteH1Comparison A₁ hA₁).injective
      apply Subtype.ext
      obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison A₁ hA₁ x).prop
      have hm₁ := discreteH1Comparison_map φ_inv f_to hA₁ hA₂ x
      have hm₂ := discreteH1Comparison_map φ_to f_inv hA₂ hA₁ (toF x)
      rw [congrArg Subtype.val hm₂]
      change (groupCohomology.map (φ_to : H₁ →* H₂) f_inv 1)
          ((discreteH1Comparison A₂ hA₂ (toF x)).val) = _
      rw [congrArg Subtype.val hm₁]
      change (groupCohomology.map (φ_to : H₁ →* H₂) f_inv 1)
          ((groupCohomology.map (φ_inv : H₂ →* H₁) f_to 1)
            ((discreteH1Comparison A₁ hA₁ x).val)) =
        (discreteH1Comparison A₁ hA₁ x).val
      rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply]
      congr 1
      ext g
      change e.symm (e (z (φ.symm (φ g)))) = z g
      rw [ContinuousMulEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    right_inv := fun y => by
      apply (discreteH1Comparison A₂ hA₂).injective
      apply Subtype.ext
      obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison A₂ hA₂ y).prop
      have hm₁ := discreteH1Comparison_map φ_to f_inv hA₂ hA₁ y
      have hm₂ := discreteH1Comparison_map φ_inv f_to hA₁ hA₂ (invF y)
      rw [congrArg Subtype.val hm₂]
      change (groupCohomology.map (φ_inv : H₂ →* H₁) f_to 1)
          ((discreteH1Comparison A₁ hA₁ (invF y)).val) = _
      rw [congrArg Subtype.val hm₁]
      change (groupCohomology.map (φ_inv : H₂ →* H₁) f_to 1)
          ((groupCohomology.map (φ_to : H₁ →* H₂) f_inv 1)
            ((discreteH1Comparison A₂ hA₂ y).val)) =
        (discreteH1Comparison A₂ hA₂ y).val
      rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply]
      congr 1
      ext h
      change e (e.symm (z (φ (φ.symm h)))) = z h
      rw [ContinuousMulEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    map_add' := fun x y => map_add (ConcreteCategory.hom toF) x y
  }

private theorem nativeH1Equiv_natural {H₁ H₂ : Type}
    [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
    [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
    (φ : H₁ ≃ₜ* H₂) {A₁ B₁ : Rep ℤ H₁} {A₂ B₂ : Rep ℤ H₂}
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : H₁ => A₁.ρ g a))
    (hB₁ : ∀ b : B₁, IsLocallyConstant (fun g : H₁ => B₁.ρ g b))
    (hA₂ : ∀ a : A₂, IsLocallyConstant (fun g : H₂ => A₂.ρ g a))
    (hB₂ : ∀ b : B₂, IsLocallyConstant (fun g : H₂ => B₂.ρ g b))
    (eA : A₁ ≃+ A₂) (heA : ∀ g a, eA (A₁.ρ g a) = A₂.ρ (φ g) (eA a))
    (eB : B₁ ≃+ B₂) (heB : ∀ g b, eB (B₁.ρ g b) = B₂.ρ (φ g) (eB b))
    (ι₁ : A₁ ⟶ B₁) (ι₂ : A₂ ⟶ B₂) (hι : ∀ a : A₁, eB (ι₁.hom a) = ι₂.hom (eA a))
    (x : nativeH1 A₁) :
    nativeH1Equiv φ hB₁ hB₂ eB heB (nativeCoeffMap ι₁ x) =
      nativeCoeffMap ι₂ (nativeH1Equiv φ hA₁ hA₂ eA heA x) := by
  let φ_inv := cMulEquivInvHom φ
  let fA := repEquivHomForward φ eA heA
  let fB := repEquivHomForward φ eB heB
  apply (discreteH1Comparison B₂ hB₂).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison A₁ hA₁ x).prop
  have hm_ι₁ := discreteH1Comparison_natural ι₁ hA₁ hB₁ x
  have hm_eB := discreteH1Comparison_map φ_inv fB hB₁ hB₂ (nativeCoeffMap ι₁ x)
  have hm_eA := discreteH1Comparison_map φ_inv fA hA₁ hA₂ x
  have hm_ι₂ := discreteH1Comparison_natural ι₂ hA₂ hB₂ (nativeH1Equiv φ hA₁ hA₂ eA heA x)
  have hlhs : nativeH1Equiv φ hB₁ hB₂ eB heB (nativeCoeffMap ι₁ x) =
      _root_.ContinuousCohomology.map φ_inv (discreteTopHom fB) 1 (nativeCoeffMap ι₁ x) := rfl
  have hrhs : nativeH1Equiv φ hA₁ hA₂ eA heA x =
      _root_.ContinuousCohomology.map φ_inv (discreteTopHom fA) 1 x := rfl
  rw [hlhs, congrArg Subtype.val hm_eB]
  change (groupCohomology.map (φ_inv : H₂ →* H₁) fB 1)
      ((discreteH1Comparison B₁ hB₁ (nativeCoeffMap ι₁ x)).val) = _
  rw [congrArg Subtype.val hm_ι₁, congrArg Subtype.val hm_ι₂, hrhs]
  change (groupCohomology.map (φ_inv : H₂ →* H₁) fB 1)
      ((groupCohomology.map (MonoidHom.id H₁) ι₁ 1)
        ((discreteH1Comparison A₁ hA₁ x).val)) =
    (groupCohomology.map (MonoidHom.id H₂) ι₂ 1)
      ((discreteH1Comparison A₂ hA₂
        (_root_.ContinuousCohomology.map φ_inv (discreteTopHom fA) 1 x)).val)
  rw [congrArg Subtype.val hm_eA]
  change (groupCohomology.map (φ_inv : H₂ →* H₁) fB 1)
      ((groupCohomology.map (MonoidHom.id H₁) ι₁ 1)
        ((discreteH1Comparison A₁ hA₁ x).val)) =
    (groupCohomology.map (MonoidHom.id H₂) ι₂ 1)
      ((groupCohomology.map (φ_inv : H₂ →* H₁) fA 1)
        ((discreteH1Comparison A₁ hA₁ x).val))
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply]
  congr 1
  ext h
  exact hι (z (φ_inv h))

private theorem nativeH1Equiv_conj_cocycle {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (N : Subgroup G) [N.Normal] (φ : H ≃ₜ* N)
    {A₁ : Rep ℤ H} (A : Rep ℤ G)
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : H => A₁.ρ g a))
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (e : A₁ ≃+ Rep.res N.subtype A)
    (he : ∀ g : H, ∀ a : A₁, e (A₁.ρ g a) = (Rep.res N.subtype A).ρ (φ g) (e a))
    (g₁ : G) (y : nativeH1 A₁) (z : cocycles₁ A₁)
    (hz : H1π A₁ z = (discreteH1Comparison A₁ hA₁ y).val) :
    ∃ z₁ : cocycles₁ A₁,
      (∀ g : H, z₁ g = e.symm (A.ρ g₁ (e (z (φ.symm (conjGroupHom N g₁ (φ g))))))) ∧
      H1π A₁ z₁ =
        (discreteH1Comparison A₁ hA₁
          ((nativeH1Equiv φ hA₁ (restricted_orbit_locallyConstant A N hA) e he).symm
            (nativeConjMap A N g₁
              (nativeH1Equiv φ hA₁ (restricted_orbit_locallyConstant A N hA) e he y)))).val := by
  let hAN := restricted_orbit_locallyConstant A N hA
  let φ_inv := cMulEquivInvHom φ
  let φ_to := cMulEquivToHom φ
  let f_to := repEquivHomForward φ e he
  let f_inv := repEquivHomBackward φ e he
  let z_rel := mapCocycles₁ (φ_inv : N →* H) f_to z
  let z_conj := mapCocycles₁ (conjGroupHom N g₁ : N →* N) (conjCoeffHom A N g₁) z_rel
  let z₁ := mapCocycles₁ (φ_to : H →* N) f_inv z_conj
  refine ⟨z₁, fun _ => rfl, ?_⟩
  let eqv := nativeH1Equiv φ hA₁ hAN e he
  have hm₁ := discreteH1Comparison_map φ_inv f_to hA₁ hAN y
  have hm₂ : discreteH1Comparison _ hAN (nativeConjMap A N g₁ (eqv y)) =
      mapContinuous (conjGroupHom N g₁ : N →* N) (conjGroupHom N g₁).continuous_toFun
        (conjCoeffHom A N g₁) (discreteH1Comparison _ hAN (eqv y)) :=
    discreteH1Comparison_map (conjGroupHom N g₁) (conjCoeffHom A N g₁) hAN hAN (eqv y)
  have hm₃ := discreteH1Comparison_map φ_to f_inv hAN hA₁ (nativeConjMap A N g₁ (eqv y))
  have hd : eqv.symm (nativeConjMap A N g₁ (eqv y)) =
      _root_.ContinuousCohomology.map φ_to (discreteTopHom f_inv) 1
        (nativeConjMap A N g₁ (eqv y)) := rfl
  have hd_rel : eqv y = _root_.ContinuousCohomology.map φ_inv (discreteTopHom f_to) 1 y := rfl
  change H1π A₁ z₁ = (discreteH1Comparison A₁ hA₁ (eqv.symm (nativeConjMap A N g₁ (eqv y)))).val
  rw [hd, congrArg Subtype.val hm₃]
  change H1π A₁ z₁ = (groupCohomology.map (φ_to : H →* N) f_inv 1)
      ((discreteH1Comparison _ hAN (nativeConjMap A N g₁ (eqv y))).val)
  rw [congrArg Subtype.val hm₂]
  change H1π A₁ z₁ = (groupCohomology.map (φ_to : H →* N) f_inv 1)
      ((groupCohomology.map (conjGroupHom N g₁ : N →* N) (conjCoeffHom A N g₁) 1)
        ((discreteH1Comparison _ hAN (eqv y)).val))
  rw [hd_rel, congrArg Subtype.val hm₁]
  change H1π A₁ z₁ = (groupCohomology.map (φ_to : H →* N) f_inv 1)
      ((groupCohomology.map (conjGroupHom N g₁ : N →* N) (conjCoeffHom A N g₁) 1)
        ((groupCohomology.map (φ_inv : N →* H) f_to 1)
          ((discreteH1Comparison A₁ hA₁ y).val)))
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply]

private theorem nativeH1Equiv_restrict_cocycle {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (N : Subgroup G) (φ : H ≃ₜ* N)
    {A₁ : Rep ℤ H} (A : Rep ℤ G)
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : H => A₁.ρ g a))
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (e : A₁ ≃+ Rep.res N.subtype A)
    (he : ∀ g : H, ∀ a : A₁, e (A₁.ρ g a) = (Rep.res N.subtype A).ρ (φ g) (e a))
    (y : nativeH1 A) (z : cocycles₁ A)
    (hz : H1π A z = (discreteH1Comparison A hA y).val) :
    ∃ zL : cocycles₁ A₁,
      (∀ g : H, zL g = e.symm (z (φ g).val)) ∧
      H1π A₁ zL =
        (discreteH1Comparison A₁ hA₁
          ((nativeH1Equiv φ hA₁ (restricted_orbit_locallyConstant A N hA) e he).symm
            (nativeRestriction A N y))).val := by
  let hAN := restricted_orbit_locallyConstant A N hA
  let φ_to := cMulEquivToHom φ
  let f_inv := repEquivHomBackward φ e he
  let z_res := mapCocycles₁ N.subtype (𝟙 (Rep.res N.subtype A)) z
  let zL := mapCocycles₁ (φ_to : H →* N) f_inv z_res
  refine ⟨zL, fun _ => rfl, ?_⟩
  let eqv := nativeH1Equiv φ hA₁ hAN e he
  have hm₁ := discreteH1Comparison_map ⟨N.subtype, continuous_subtype_val⟩
    (𝟙 (Rep.res N.subtype A)) hA hAN y
  have hm₂ := discreteH1Comparison_map φ_to f_inv hAN hA₁ (nativeRestriction A N y)
  have hd : eqv.symm (nativeRestriction A N y) =
      _root_.ContinuousCohomology.map φ_to (discreteTopHom f_inv) 1
        (nativeRestriction A N y) := rfl
  change H1π A₁ zL = (discreteH1Comparison A₁ hA₁ (eqv.symm (nativeRestriction A N y))).val
  rw [hd, congrArg Subtype.val hm₂]
  change H1π A₁ zL = (groupCohomology.map (φ_to : H →* N) f_inv 1)
      ((discreteH1Comparison _ hAN (nativeRestriction A N y)).val)
  have hd_res : nativeRestriction A N y =
      _root_.ContinuousCohomology.map ⟨N.subtype, continuous_subtype_val⟩
        (discreteTopHom (𝟙 (Rep.res N.subtype A))) 1 y := rfl
  rw [hd_res, congrArg Subtype.val hm₁]
  change H1π A₁ zL = (groupCohomology.map (φ_to : H →* N) f_inv 1)
      ((groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1)
        ((discreteH1Comparison A hA y).val))
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply]

end ContinuousCohomologyControl

/-! ### Global and local compatibility across a finite Galois extension of number fields -/

section GlobalAndLocalCompatibility

attribute [local instance] qbAlg

private theorem primaryPointRep_locallyConstant {G : Type} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G) (p : ℕ) (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    ∀ b : primaryPointRep A p, IsLocallyConstant (fun g : G => (primaryPointRep A p).ρ g b) :=
  fun b => IsLocallyConstant.desc _ Subtype.val (hA b.val) Subtype.val_injective

private theorem pointRep_rho_some {K : IntermediateField ℚ ℂ} [NumberField K]
    (W : WeierstrassCurve K) (g : GK K) {x y : qbar}
    (h : (W.toAffine ⁄ qbar).Nonsingular x y) :
    ∃ h', (pointRep W).ρ g (.some x y h) = .some ((g : GQ) x) ((g : GQ) y) h' := by
  have heq : (pointRep W).ρ g (.some x y h) =
      Point.map (W' := W.toAffine) (GKEquiv K g).toAlgHom (.some x y h) := rfl
  rw [heq, Point.map_some]
  exact ⟨_, rfl⟩

private theorem affineCurveEqPointEquiv_some {R : Type} [Field R]
    {C₁ C₂ : WeierstrassCurve.Affine R} (hC : C₁ = C₂) {x y : R}
    (h : C₁.Nonsingular x y) :
    ∃ h', affineCurveEqPointEquiv hC (.some x y h) = .some x y h' :=
  ⟨hC ▸ h, rfl⟩

private theorem affineCurveEqPointEquiv_symm_some {R : Type} [Field R]
    {C₁ C₂ : WeierstrassCurve.Affine R} (hC : C₁ = C₂) {x y : R}
    (h : C₂.Nonsingular x y) :
    ∃ h', (affineCurveEqPointEquiv hC).symm (.some x y h) = .some x y h' :=
  ⟨hC.symm ▸ h, rfl⟩

private theorem exists_gk_comp (K : IntermediateField ℚ ℂ) [NumberField K]
    {Ω : Type} [Field Ω] [CharZero Ω] (ι ι' : qbar →+* Ω)
    (hK : ∀ a : K, ι (inclAlg K a) = ι' (inclAlg K a)) :
    ∃ u : GK K, ∀ y : qbar, ι ((u : GQ) y) = ι' y := by
  obtain ⟨σ, hσ⟩ := Emb.exists_comp_galois ι ι'
  have hσ_app (y : qbar) : ι (σ y) = ι' y := RingHom.congr_fun hσ y
  have hσK : σ ∈ GK K := mem_GK_iff_alg.mpr fun a =>
    ι.injective ((hσ_app (inclAlg K a)).trans (hK a).symm)
  exact ⟨⟨σ, hσK⟩, hσ_app⟩

private def gkRelHomeo {F L : IntermediateField ℚ ℂ} (hFL : F ≤ L) :
    GK L ≃ₜ* GKrel F L where
  toFun g := ⟨⟨g.val, GK_antitone hFL g.prop⟩, g.prop⟩
  invFun g := ⟨g.val.val, g.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

private def geomPointEquiv {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) :
    letI := incAlg hFL
    GeometricPoints (W.baseChange L) ≃+ GeometricPoints W :=
  letI := incAlg hFL
  affineCurveEqPointEquiv (F := qbar) (by ext <;> rfl)

private theorem geomPointEquiv_some {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) {x y : qbar}
    (h : letI := incAlg hFL; ((W.baseChange L).toAffine ⁄ qbar).Nonsingular x y) :
    letI := incAlg hFL
    ∃ h', geomPointEquiv hFL W (.some x y h) = .some x y h' := by
  let := incAlg hFL
  exact affineCurveEqPointEquiv_some (by ext <;> rfl) h

private theorem geomPointEquiv_symm_some {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F) {x y : qbar}
    (h : (W.toAffine ⁄ qbar).Nonsingular x y) :
    letI := incAlg hFL
    ∃ h', (geomPointEquiv hFL W).symm (.some x y h) = .some x y h' := by
  let := incAlg hFL
  exact affineCurveEqPointEquiv_symm_some (by ext <;> rfl) h

private theorem geomPointEquiv_intertwines {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F)
    (g : GK L) :
    letI := incAlg hFL
    ∀ P : GeometricPoints (W.baseChange L),
      geomPointEquiv hFL W ((pointRep (W.baseChange L)).ρ g P) =
        (pointRep W).ρ (gkRelHomeo hFL g).val (geomPointEquiv hFL W P) := by
  let := incAlg hFL
  intro P
  cases P with
  | zero => rfl
  | some x y h => rfl

private def pointH1RelEquiv {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) :
    letI := incAlg hFL
    nativeH1 (pointRep (W.baseChange L)) ≃+
      nativeH1 (Rep.res (GKrel F L).subtype (pointRep W)) :=
  letI := incAlg hFL
  nativeH1Equiv (gkRelHomeo hFL)
    (locallyConstant_pointOrbit (W.baseChange L))
    (restricted_orbit_locallyConstant (pointRep W) (GKrel F L) (locallyConstant_pointOrbit W))
    (geomPointEquiv hFL W)
    (fun g P => geomPointEquiv_intertwines hFL W g P)

private def primaryGeomPointEquiv {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) (p : ℕ) :
    letI := incAlg hFL
    primaryPointRep (pointRep (W.baseChange L)) p ≃+
      Rep.res (GKrel F L).subtype (primaryPointRep (pointRep W) p) := by
  letI := incAlg hFL
  refine {
    toFun := fun P => ⟨geomPointEquiv hFL W (show GeometricPoints (W.baseChange L) from P.val), by
      obtain ⟨k, hk⟩ := mem_primaryPointModule_iff.mp P.prop
      refine mem_primaryPointModule_iff.mpr ⟨k, ?_⟩
      have hk' : p ^ k • (show GeometricPoints (W.baseChange L) from P.val) = 0 := hk
      change p ^ k • geomPointEquiv hFL W (show GeometricPoints (W.baseChange L) from P.val) = 0
      rw [← map_nsmul, hk', map_zero]⟩
    invFun := fun P => ⟨(geomPointEquiv hFL W).symm (show GeometricPoints W from P.val), by
      obtain ⟨k, hk⟩ := mem_primaryPointModule_iff.mp P.prop
      refine mem_primaryPointModule_iff.mpr ⟨k, ?_⟩
      have hk' : p ^ k • (show GeometricPoints W from P.val) = 0 := hk
      change p ^ k • (geomPointEquiv hFL W).symm (show GeometricPoints W from P.val) = 0
      rw [← map_nsmul, hk', map_zero]⟩
    left_inv := fun P => Subtype.ext ((geomPointEquiv hFL W).symm_apply_apply P.val)
    right_inv := fun P => Subtype.ext ((geomPointEquiv hFL W).apply_symm_apply P.val)
    map_add' := fun P Q => Subtype.ext (map_add (geomPointEquiv hFL W) P.val Q.val)
  }

private def primaryH1RelEquiv {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) (p : ℕ) :
    letI := incAlg hFL
    pointPrimaryH1 L (W.baseChange L) p ≃+
      nativeH1 (Rep.res (GKrel F L).subtype (primaryPointRep (pointRep W) p)) :=
  letI := incAlg hFL
  nativeH1Equiv (gkRelHomeo hFL)
    (primaryPointRep_locallyConstant (pointRep (W.baseChange L)) p
      (locallyConstant_pointOrbit (W.baseChange L)))
    (restricted_orbit_locallyConstant (primaryPointRep (pointRep W) p) (GKrel F L)
      (primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W)))
    (primaryGeomPointEquiv hFL W p)
    (fun g P => Subtype.ext (geomPointEquiv_intertwines hFL W g P.val))

private def resPrimaryInclude {F L : IntermediateField ℚ ℂ} [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) :
    Rep.res (GKrel F L).subtype (primaryPointRep (pointRep W) p) ⟶
      Rep.res (GKrel F L).subtype (pointRep W) :=
  Rep.ofHom ⟨(primaryInclude (pointRep W) p).hom.toLinearMap, fun _ =>
    LinearMap.ext fun _ => rfl⟩

private theorem pointH1RelEquiv_primaryInclude {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F) (p : ℕ)
    (x : letI := incAlg hFL; pointPrimaryH1 L (W.baseChange L) p) :
    letI := incAlg hFL
    pointH1RelEquiv hFL W
        (nativeCoeffMap (primaryInclude (pointRep (W.baseChange L)) p) x) =
      nativeCoeffMap (resPrimaryInclude (L := L) W p) (primaryH1RelEquiv hFL W p x) := by
  let := incAlg hFL
  exact nativeH1Equiv_natural (gkRelHomeo hFL)
    (A₁ := primaryPointRep (pointRep (W.baseChange L)) p)
    (B₁ := pointRep (W.baseChange L))
    (A₂ := Rep.res (GKrel F L).subtype (primaryPointRep (pointRep W) p))
    (B₂ := Rep.res (GKrel F L).subtype (pointRep W))
    (primaryPointRep_locallyConstant (pointRep (W.baseChange L)) p
      (locallyConstant_pointOrbit (W.baseChange L)))
    (locallyConstant_pointOrbit (W.baseChange L))
    (restricted_orbit_locallyConstant (primaryPointRep (pointRep W) p) (GKrel F L)
      (primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W)))
    (restricted_orbit_locallyConstant (pointRep W) (GKrel F L) (locallyConstant_pointOrbit W))
    (primaryGeomPointEquiv hFL W p)
    (fun g P => Subtype.ext (geomPointEquiv_intertwines hFL W g P.val))
    (geomPointEquiv hFL W)
    (fun g P => geomPointEquiv_intertwines hFL W g P)
    (primaryInclude (pointRep (W.baseChange L)) p)
    (resPrimaryInclude (L := L) W p)
    (fun _ => rfl) x

private def fullH1Restrict {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) :
    letI := incAlg hFL
    nativeH1 (pointRep W) →+ nativeH1 (pointRep (W.baseChange L)) :=
  letI := incAlg hFL
  (pointH1RelEquiv hFL W).symm.toAddMonoidHom.comp
    (nativeRestriction (pointRep W) (GKrel F L)).hom.toLinearMap.toAddMonoidHom

/-- The natural restriction homomorphism
`pointPrimaryH1 F W p →+ pointPrimaryH1 L (W.baseChange L) p`. -/
def primaryH1Restrict {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) (p : ℕ) :
    letI := incAlg hFL
    pointPrimaryH1 F W p →+ pointPrimaryH1 L (W.baseChange L) p :=
  letI := incAlg hFL
  (primaryH1RelEquiv hFL W p).symm.toAddMonoidHom.comp
    (nativeRestriction (primaryPointRep (pointRep W) p) (GKrel F L)).hom.toLinearMap.toAddMonoidHom

private theorem primaryInclude_primaryH1Restrict {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F) (p : ℕ)
    (x : pointPrimaryH1 F W p) :
    letI := incAlg hFL
    nativeCoeffMap (primaryInclude (pointRep (W.baseChange L)) p)
        (primaryH1Restrict hFL W p x) =
      fullH1Restrict hFL W (nativeCoeffMap (primaryInclude (pointRep W) p) x) := by
  let := incAlg hFL
  apply (pointH1RelEquiv hFL W).injective
  rw [pointH1RelEquiv_primaryInclude]
  dsimp [primaryH1Restrict, fullH1Restrict]
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hcomp : nativeRestriction (primaryPointRep (pointRep W) p) (GKrel F L) ≫
      nativeCoeffMap (resPrimaryInclude (L := L) W p) =
    nativeCoeffMap (primaryInclude (pointRep W) p) ≫
      nativeRestriction (pointRep W) (GKrel F L) := by
    unfold nativeRestriction nativeCoeffMap
    rw [← _root_.ContinuousCohomology.map_comp, ← _root_.ContinuousCohomology.map_comp]
    rfl
  exact congrArg (fun f : pointPrimaryH1 F W p ⟶
    nativeH1 (Rep.res (GKrel F L).subtype (pointRep W)) => f x) hcomp

private theorem nativeConjMap_resPrimaryInclude {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) (g₀ : GK F)
    (y : nativeH1 (Rep.res (GKrel F L).subtype (primaryPointRep (pointRep W) p))) :
    nativeCoeffMap (resPrimaryInclude (L := L) W p)
        (nativeConjMap (primaryPointRep (pointRep W) p) (GKrel F L) g₀ y) =
      nativeConjMap (pointRep W) (GKrel F L) g₀
        (nativeCoeffMap (resPrimaryInclude (L := L) W p) y) := by
  have hcomp : nativeConjMap (primaryPointRep (pointRep W) p) (GKrel F L) g₀ ≫
      nativeCoeffMap (resPrimaryInclude (L := L) W p) =
    nativeCoeffMap (resPrimaryInclude (L := L) W p) ≫
      nativeConjMap (pointRep W) (GKrel F L) g₀ := by
    unfold nativeConjMap nativeCoeffMap
    rw [← _root_.ContinuousCohomology.map_comp, ← _root_.ContinuousCohomology.map_comp]
    rfl
  exact congrArg (fun f : nativeH1 (Rep.res (GKrel F L).subtype (primaryPointRep (pointRep W) p)) ⟶
    nativeH1 (Rep.res (GKrel F L).subtype (pointRep W)) => f y) hcomp

private def pointH1Conj {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) [(GKrel F L).Normal] (W : WeierstrassCurve F) (g₀ : GK F) :
    letI := incAlg hFL
    nativeH1 (pointRep (W.baseChange L)) →+ nativeH1 (pointRep (W.baseChange L)) :=
  letI := incAlg hFL
  (pointH1RelEquiv hFL W).symm.toAddMonoidHom.comp
    ((nativeConjMap (pointRep W) (GKrel F L) g₀).hom.toLinearMap.toAddMonoidHom.comp
      (pointH1RelEquiv hFL W).toAddMonoidHom)

private def primaryH1Conj {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) [(GKrel F L).Normal] (W : WeierstrassCurve F) (p : ℕ) (g₀ : GK F) :
    letI := incAlg hFL
    pointPrimaryH1 L (W.baseChange L) p →+ pointPrimaryH1 L (W.baseChange L) p :=
  letI := incAlg hFL
  (primaryH1RelEquiv hFL W p).symm.toAddMonoidHom.comp
    ((nativeConjMap (primaryPointRep (pointRep W) p) (GKrel F L) g₀).hom.toLinearMap.toAddMonoidHom.comp
      (primaryH1RelEquiv hFL W p).toAddMonoidHom)

private theorem primaryInclude_primaryH1Conj {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) (g₀ : GK F)
    (x : letI := incAlg hFL; pointPrimaryH1 L (W.baseChange L) p) :
    letI := incAlg hFL
    nativeCoeffMap (primaryInclude (pointRep (W.baseChange L)) p)
        (primaryH1Conj hFL W p g₀ x) =
      pointH1Conj hFL W g₀
        (nativeCoeffMap (primaryInclude (pointRep (W.baseChange L)) p) x) := by
  let := incAlg hFL
  apply (pointH1RelEquiv hFL W).injective
  rw [pointH1RelEquiv_primaryInclude]
  dsimp [primaryH1Conj, pointH1Conj]
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    nativeConjMap_resPrimaryInclude, pointH1RelEquiv_primaryInclude]

private theorem exists_liftCompletionEquiv
    {F₀ L₀ E' E : Type} [Field F₀] [Field L₀] [Field E'] [Field E]
    [Algebra L₀ E'] [Algebra L₀ E]
    (fFL : F₀ →+* L₀) (σ₀ : L₀ →+* L₀) (hσ₀ : ∀ a : F₀, σ₀ (fFL a) = fFL a)
    (e : E' ≃+* E)
    (he : ∀ a : L₀, e (algebraMap L₀ E' a) = algebraMap L₀ E (σ₀ a))
    [Algebra F₀ (AlgebraicClosure E')] [Algebra F₀ (AlgebraicClosure E)]
    (hFE' : ∀ a : F₀, algebraMap F₀ (AlgebraicClosure E') a =
      algebraMap L₀ (AlgebraicClosure E') (fFL a))
    (hFE : ∀ a : F₀, algebraMap F₀ (AlgebraicClosure E) a =
      algebraMap L₀ (AlgebraicClosure E) (fFL a)) :
    ∃ Etil : AlgebraicClosure E' ≃ₐ[F₀] AlgebraicClosure E,
      ∀ c : E', Etil (algebraMap E' (AlgebraicClosure E') c) =
        algebraMap E (AlgebraicClosure E) (e c) := by
  let eAlg := IsAlgClosure.equivOfEquiv (AlgebraicClosure E') (AlgebraicClosure E) e
  have hbase (c : E') :
      eAlg (algebraMap E' (AlgebraicClosure E') c) =
        algebraMap E (AlgebraicClosure E) (e c) :=
    IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure E') (AlgebraicClosure E) e c
  refine ⟨AlgEquiv.ofRingEquiv (f := eAlg) fun a => ?_, hbase⟩
  rw [hFE' a, IsScalarTower.algebraMap_apply L₀ E' (AlgebraicClosure E'),
    hbase, he, hσ₀, ← IsScalarTower.algebraMap_apply L₀ E (AlgebraicClosure E), ← hFE a]

private theorem exists_conjAbsGalois
    {F₀ E' E : Type} [Field F₀] [Field E'] [Field E]
    [Algebra F₀ (AlgebraicClosure E')] [Algebra F₀ (AlgebraicClosure E)]
    (e : E' ≃+* E)
    (Etil : AlgebraicClosure E' ≃ₐ[F₀] AlgebraicClosure E)
    (hEtil : ∀ c : E', Etil (algebraMap E' (AlgebraicClosure E') c) =
      algebraMap E (AlgebraicClosure E) (e c))
    (τ : Field.absoluteGaloisGroup E) :
    ∃ τ' : Field.absoluteGaloisGroup E',
      ∀ ω : AlgebraicClosure E',
        Etil ((show AlgebraicClosure E' ≃ₐ[E'] AlgebraicClosure E' from τ') ω) =
        (show AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E from τ) (Etil ω) := by
  let τ_aut : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := τ
  have hfix (c : E') :
      Etil.toRingEquiv.symm (τ_aut (Etil (algebraMap E' (AlgebraicClosure E') c))) =
        algebraMap E' (AlgebraicClosure E') c := by
    rw [hEtil c, τ_aut.commutes (e c), ← hEtil c]
    exact Etil.symm_apply_apply _
  refine ⟨AlgEquiv.ofRingEquiv
    (f := Etil.toRingEquiv.trans (τ_aut.toRingEquiv.trans Etil.toRingEquiv.symm)) hfix,
    fun ω => ?_⟩
  exact Etil.apply_symm_apply (τ_aut (Etil ω))

set_option maxHeartbeats 600000 in
/-- Conjugation by any `g₀ : GK F` preserves `pointSha L (W.baseChange L)`. -/
private theorem pointH1Conj_mem_pointSha {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (g₀ : GK F)
    {y : letI := incAlg hFL; nativeH1 (pointRep (W.baseChange L))}
    (hy : letI := incAlg hFL; y ∈ pointSha L (W.baseChange L)) :
    letI := incAlg hFL
    pointH1Conj hFL W g₀ y ∈ pointSha L (W.baseChange L) := by
  let := incAlg hFL
  intro w
  let σ₀ : Gal(L / F) := restrictRel hFL g₀
  let w' : Place L := w.comap σ₀.toRingHom
  have hw' : w.comap σ₀.toRingHom = w' := rfl
  let e_comp : w'.Completion ≃+* w.Completion :=
    { toFun := Place.map σ₀.toRingHom hw'
      invFun := Place.map σ₀.symm.toRingHom (Place.comap_symm_eq σ₀.toRingEquiv hw')
      left_inv := Place.map_symm_apply_apply σ₀.toRingEquiv hw'
      right_inv := fun c =>
        Place.map_symm_apply_apply σ₀.toRingEquiv.symm
          (Place.comap_symm_eq σ₀.toRingEquiv hw') c
      map_mul' := map_mul _
      map_add' := map_add _ }
  have he_alg (a : L) :
      e_comp (algebraMap L w'.Completion a) = algebraMap L w.Completion (σ₀ a) :=
    Place.map_algebraMap σ₀.toRingHom hw' a
  let : Algebra F (AlgebraicClosure w'.Completion) :=
    ((algebraMap L (AlgebraicClosure w'.Completion)).comp (inc hFL)).toAlgebra
  let : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  obtain ⟨Etil_F, hEtil_base⟩ := exists_liftCompletionEquiv (inc hFL) σ₀.toRingHom
    (fun a => σ₀.commutes a) e_comp he_alg (fun _ => rfl) (fun _ => rfl)
  let ι₁ : qbar →+* AlgebraicClosure w.Completion :=
    (placeQbarMap L w).toRingHom.comp (g₀ : GQ).toRingHom
  let ι₂ : qbar →+* AlgebraicClosure w.Completion :=
    Etil_F.toRingEquiv.toRingHom.comp (placeQbarMap L w').toRingHom
  have hι_eq_L (a : L) : ι₂ (inclAlg L a) = ι₁ (inclAlg L a) := by
    let : Algebra L qbar := qbAlg L
    change Etil_F (placeQbarMap L w' (inclAlg L a)) =
      placeQbarMap L w ((g₀ : GQ) (inclAlg L a))
    rw [← inclAlg_restrictRel hFL g₀ a]
    have hL_alg (b : L) : inclAlg L b = algebraMap L qbar b := rfl
    rw [hL_alg a, hL_alg (σ₀ a)]
    rw [(placeQbarMap L w').commutes a, (placeQbarMap L w).commutes (σ₀ a),
      IsScalarTower.algebraMap_apply L w.Completion (AlgebraicClosure w.Completion),
      IsScalarTower.algebraMap_apply L w'.Completion (AlgebraicClosure w'.Completion)]
    exact (hEtil_base (algebraMap L w'.Completion a)).trans
      (congrArg (algebraMap w.Completion _) (he_alg a))
  obtain ⟨u, hu⟩ := exists_gk_comp L ι₂ ι₁ hι_eq_L
  let u_rel : GKrel F L := gkRelHomeo hFL u
  let g₁ : GK F := g₀ * (u_rel.val)⁻¹
  have hconj_eq : pointH1Conj hFL W g₀ y = pointH1Conj hFL W g₁ y := by
    apply (pointH1RelEquiv hFL W).injective
    dsimp [pointH1Conj]
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hmul := nativeConjMap_mul (pointRep W) (locallyConstant_pointOrbit W)
      (GKrel F L) g₀ (u_rel.val)⁻¹ (pointH1RelEquiv hFL W y)
    rw [← hmul]
    exact congrArg (nativeConjMap (pointRep W) (GKrel F L) g₀)
      (nativeConjMap_mem_eq_self (pointRep W) (locallyConstant_pointOrbit W)
        (GKrel F L) ((GKrel F L).inv_mem u_rel.prop) (pointH1RelEquiv hFL W y)).symm
  rw [hconj_eq]
  have hqbar_g₁ (x : qbar) :
      placeQbarMap L w ((g₁ : GQ) x) = Etil_F (placeQbarMap L w' x) := by
    have hu' := hu ((u⁻¹ : GK L).val x)
    change Etil_F (placeQbarMap L w' ((u : GQ) ((u⁻¹ : GK L).val x))) =
      placeQbarMap L w ((g₀ : GQ) ((u⁻¹ : GK L).val x)) at hu'
    have hcan : (u : GQ) ((u⁻¹ : GK L).val x) = x := by
      change ((u * u⁻¹ : GK L) : GQ) x = x
      simp
    rw [hcan] at hu'
    exact hu'.symm
  let hL_lc := locallyConstant_pointOrbit (W.baseChange L)
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison _ hL_lc y).prop
  have hy_w' : placePointH1Map L w' (W.baseChange L) y = 0 := hy w'
  obtain ⟨b', hb'⟩ := (nativeH1_map_eq_zero_iff (gkPlaceRestriction L w')
    (placePointCoeff L w' (W.baseChange L)) hL_lc
    (absPointRep_locallyConstant L w'.Completion (W.baseChange L)) y z hz).mp hy_w'
  obtain ⟨z₁, hz₁_eval, hz₁_cls⟩ := nativeH1Equiv_conj_cocycle (GKrel F L) (gkRelHomeo hFL)
    (A₁ := pointRep (W.baseChange L)) (pointRep W) hL_lc (locallyConstant_pointOrbit W)
    (geomPointEquiv hFL W) (fun g P => geomPointEquiv_intertwines hFL W g P) g₁ y z hz
  unfold placePointH1Map
  rw [nativeH1_map_eq_zero_iff (gkPlaceRestriction L w)
    (placePointCoeff L w (W.baseChange L)) hL_lc
    (absPointRep_locallyConstant L w.Completion (W.baseChange L))
    (pointH1Conj hFL W g₁ y) z₁ hz₁_cls]
  have cEq_w' : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w'.Completion)) =
      (W.toAffine ⁄ (AlgebraicClosure w'.Completion)) := by ext <;> rfl
  have cEq_w : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)) =
      (W.toAffine ⁄ (AlgebraicClosure w.Completion)) := by ext <;> rfl
  let T_pt : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w'.Completion)).Point →+
      ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point :=
    (affineCurveEqPointEquiv cEq_w.symm).toAddMonoidHom.comp
      ((Point.map (W' := W.toAffine) Etil_F.toAlgHom).comp
        (affineCurveEqPointEquiv cEq_w').toAddMonoidHom)
  refine ⟨T_pt b', fun τ => ?_⟩
  let τ_aut : AlgebraicClosure w.Completion ≃ₐ[w.Completion] AlgebraicClosure w.Completion := τ
  obtain ⟨τ', hτ_Etil⟩ := exists_conjAbsGalois e_comp Etil_F hEtil_base τ
  let τ'_aut : AlgebraicClosure w'.Completion ≃ₐ[w'.Completion] AlgebraicClosure w'.Completion := τ'
  have hgk_eq : (gkRelHomeo hFL).symm
      (conjGroupHom (GKrel F L) g₁ (gkRelHomeo hFL (gkPlaceRestriction L w τ))) =
    gkPlaceRestriction L w' τ' := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply (placeQbarMap L w').injective
    apply Etil_F.injective
    have hlhs : Etil_F (placeQbarMap L w' (((gkRelHomeo hFL).symm
        (conjGroupHom (GKrel F L) g₁ (gkRelHomeo hFL (gkPlaceRestriction L w τ))) : GK L).val x)) =
      τ_aut (Etil_F (placeQbarMap L w' x)) := by
      rw [← hqbar_g₁]
      have hg_cancel : (g₁ : GQ) (((gkRelHomeo hFL).symm
          (conjGroupHom (GKrel F L) g₁
            (gkRelHomeo hFL (gkPlaceRestriction L w τ))) : GK L).val x) =
        (gkPlaceRestriction L w τ : GK L).val ((g₁ : GQ) x) := by
        let u₀ : GQ := (gkPlaceRestriction L w τ : GK L).val
        change ((g₁ : GQ) * ((g₁ : GQ)⁻¹ * u₀ * (g₁ : GQ))) x = (u₀ * (g₁ : GQ)) x
        rw [← mul_assoc (g₁ : GQ), mul_inv_cancel_left]
      rw [hg_cancel]
      have hcomm_w := AlgHom.congr_fun (placeQbarMap_commutes L w τ) ((g₁ : GQ) x)
      change placeQbarMap L w ((gkPlaceRestriction L w τ : GK L).val ((g₁ : GQ) x)) =
        τ_aut (placeQbarMap L w ((g₁ : GQ) x)) at hcomm_w
      rw [hcomm_w, hqbar_g₁]
    have hrhs : Etil_F (placeQbarMap L w' ((gkPlaceRestriction L w' τ' : GK L).val x)) =
        τ_aut (Etil_F (placeQbarMap L w' x)) := by
      have hcomm_w' := AlgHom.congr_fun (placeQbarMap_commutes L w' τ') x
      change placeQbarMap L w' ((gkPlaceRestriction L w' τ' : GK L).val x) =
        τ'_aut (placeQbarMap L w' x) at hcomm_w'
      rw [hcomm_w']
      exact hτ_Etil (placeQbarMap L w' x)
    exact hlhs.trans hrhs.symm
  change Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      (z₁ (gkPlaceRestriction L w τ)) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion τ).toAlgHom (T_pt b') -
      T_pt b'
  rw [hz₁_eval, hgk_eq]
  have hT_pt_some {x y : AlgebraicClosure w'.Completion}
      (h : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w'.Completion)).Nonsingular x y) :
      ∃ h', T_pt (.some x y h) = .some (Etil_F x) (Etil_F y) h' := by
    change ∃ h', affineCurveEqPointEquiv cEq_w.symm
      (Point.map (W' := W.toAffine) Etil_F.toAlgHom
        (affineCurveEqPointEquiv cEq_w' (.some x y h))) = _
    obtain ⟨h₁, heq₁⟩ := affineCurveEqPointEquiv_some cEq_w' h
    rw [heq₁, Point.map_some]
    exact affineCurveEqPointEquiv_some cEq_w.symm _
  have hmap_pt (P : GeometricPoints (W.baseChange L)) :
      Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
        ((geomPointEquiv hFL W).symm ((pointRep W).ρ g₁ (geomPointEquiv hFL W P))) =
      T_pt (Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w') P) := by
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h₁, heq₁⟩ := geomPointEquiv_some hFL W h
      rw [heq₁]
      obtain ⟨h₂, hρ⟩ := pointRep_rho_some W g₁ h₁
      rw [hρ]
      obtain ⟨h₃, heq₃⟩ := geomPointEquiv_symm_some hFL W h₂
      rw [heq₃, Point.map_some, Point.map_some]
      obtain ⟨h₄, hT₄⟩ := hT_pt_some _
      rw [hT₄]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hqbar_g₁ x, hqbar_g₁ y⟩
  let P₀ : GeometricPoints (W.baseChange L) := z (gkPlaceRestriction L w' τ')
  let b'_pt : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w'.Completion)).Point := b'
  have hb'' : Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w') P₀ =
      Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w'.Completion τ').toAlgHom b'_pt -
        b'_pt := hb' τ'
  change Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      ((geomPointEquiv hFL W).symm ((pointRep W).ρ g₁ (geomPointEquiv hFL W P₀))) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion τ).toAlgHom
      (T_pt b'_pt) - T_pt b'_pt
  rw [hmap_pt P₀, hb'', map_sub]
  congr 1
  cases b'_pt with
  | zero => rfl
  | some x y h =>
    obtain ⟨h₁, hT₁⟩ := hT_pt_some h
    rw [hT₁, Point.map_some, Point.map_some]
    obtain ⟨h₂, hT₂⟩ := hT_pt_some _
    rw [hT₂]
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hτ_Etil x, hτ_Etil y⟩

private theorem primaryH1Conj_mem_pointPrimarySelmer {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) (g₀ : GK F)
    {x : letI := incAlg hFL; pointPrimaryH1 L (W.baseChange L) p}
    (hx : letI := incAlg hFL; x ∈ pointPrimarySelmer L (W.baseChange L) p) :
    letI := incAlg hFL
    primaryH1Conj hFL W p g₀ x ∈ pointPrimarySelmer L (W.baseChange L) p := by
  let := incAlg hFL
  change nativeCoeffMap (primaryInclude (pointRep (W.baseChange L)) p)
    (primaryH1Conj hFL W p g₀ x) ∈ pointSha L (W.baseChange L)
  rw [primaryInclude_primaryH1Conj]
  exact pointH1Conj_mem_pointSha hFL W g₀ hx

end GlobalAndLocalCompatibility

/-! ### Local completion restriction and inflation–restriction comparison -/

section LocalCompletionCompatibility

attribute [local instance] qbAlg

private def localClosureEquiv {E₀ E₁ : Type} [Field E₀] [Field E₁] [Algebra E₀ E₁]
    [FiniteDimensional E₀ E₁] :
    AlgebraicClosure E₀ ≃ₐ[E₀] AlgebraicClosure E₁ := by
  letI : Algebra (AlgebraicClosure E₀) (AlgebraicClosure E₁) := (closureEmbedding E₀ E₁).toAlgebra
  have : IsScalarTower E₀ (AlgebraicClosure E₀) (AlgebraicClosure E₁) :=
    IsScalarTower.of_algebraMap_eq fun _ => (closureEmbedding E₀ E₁).commutes _ |>.symm
  have : Algebra.IsAlgebraic E₀ (AlgebraicClosure E₁) :=
    Algebra.IsAlgebraic.trans E₀ E₁ (AlgebraicClosure E₁)
  have : Algebra.IsAlgebraic (AlgebraicClosure E₀) (AlgebraicClosure E₁) :=
    @Algebra.IsAlgebraic.tower_top E₀ (AlgebraicClosure E₀) (AlgebraicClosure E₁)
      _ _ _ _ _ _ _ _
  exact AlgEquiv.ofBijective (closureEmbedding E₀ E₁)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicClosure E₀)
      (K := AlgebraicClosure E₁))

private theorem exists_localClosureEquivOver
    {F₀ L₀ E₀ E₁ : Type} [Field F₀] [Field L₀] [Field E₀] [Field E₁]
    [Algebra F₀ E₀] [Algebra L₀ E₁] [Algebra E₀ E₁] [FiniteDimensional E₀ E₁]
    (fFL : F₀ →+* L₀)
    (hf : ∀ a : F₀, algebraMap E₀ E₁ (algebraMap F₀ E₀ a) = algebraMap L₀ E₁ (fFL a))
    [Algebra F₀ (AlgebraicClosure E₁)]
    (hFE₁ : ∀ a : F₀, algebraMap F₀ (AlgebraicClosure E₁) a =
      algebraMap L₀ (AlgebraicClosure E₁) (fFL a)) :
    ∃ Ψ_F : AlgebraicClosure E₀ ≃ₐ[F₀] AlgebraicClosure E₁,
      ∀ ω : AlgebraicClosure E₀,
        (Ψ_F ω : AlgebraicClosure E₁) =
          localClosureEquiv (E₀ := E₀) (E₁ := E₁) ω := by
  let Ψ := localClosureEquiv (E₀ := E₀) (E₁ := E₁)
  refine ⟨AlgEquiv.ofRingEquiv (f := Ψ.toRingEquiv) fun a => ?_, fun _ => rfl⟩
  change Ψ (algebraMap F₀ (AlgebraicClosure E₀) a) = algebraMap F₀ (AlgebraicClosure E₁) a
  rw [IsScalarTower.algebraMap_apply F₀ E₀ (AlgebraicClosure E₀) a,
    Ψ.commutes (algebraMap F₀ E₀ a), hFE₁ a,
    IsScalarTower.algebraMap_apply L₀ E₁ (AlgebraicClosure E₁) (fFL a),
    ← hf a, ← IsScalarTower.algebraMap_apply E₀ E₁ (AlgebraicClosure E₁)]

private def localFixingHom {E₀ E₁ : Type} [Field E₀] [Field E₁] [Algebra E₀ E₁]
    [FiniteDimensional E₀ E₁] [IsGalois E₀ E₁] :
    Field.absoluteGaloisGroup E₀ →* Gal(E₁ / E₀) :=
  (AlgEquiv.restrictNormalHom E₁).comp
    (conjugateKrull (localClosureEquiv (E₀ := E₀) (E₁ := E₁))).toMulEquiv.toMonoidHom

private theorem localFixingHom_surjective {E₀ E₁ : Type} [Field E₀] [Field E₁] [Algebra E₀ E₁]
    [FiniteDimensional E₀ E₁] [IsGalois E₀ E₁] :
    Function.Surjective (localFixingHom (E₀ := E₀) (E₁ := E₁)) :=
  (AlgEquiv.restrictNormalHom_surjective (F := E₀) (K₁ := E₁) (AlgebraicClosure E₁)).comp
    (conjugateKrull (localClosureEquiv (E₀ := E₀) (E₁ := E₁))).surjective

private theorem isOpen_ker_localFixingHom {E₀ E₁ : Type} [Field E₀] [Field E₁] [Algebra E₀ E₁]
    [FiniteDimensional E₀ E₁] [IsGalois E₀ E₁] :
    IsOpen ((localFixingHom (E₀ := E₀) (E₁ := E₁)).ker : Set (Field.absoluteGaloisGroup E₀)) := by
  let Ψ := localClosureEquiv (E₀ := E₀) (E₁ := E₁)
  let f := IsScalarTower.toAlgHom E₀ E₁ (AlgebraicClosure E₁)
  have : FiniteDimensional E₀ f.fieldRange := f.toLinearMap.finiteDimensional_range
  let cΨ : Field.absoluteGaloisGroup E₀ → Gal(AlgebraicClosure E₁ / E₀) :=
    fun g => conjugateKrull Ψ g
  have hcΨ : Continuous cΨ := (conjugateKrull Ψ).continuous_toFun
  have hker : ((localFixingHom (E₀ := E₀) (E₁ := E₁)).ker : Set (Field.absoluteGaloisGroup E₀)) =
      cΨ ⁻¹' (f.fieldRange.fixingSubgroup : Set Gal(AlgebraicClosure E₁ / E₀)) := by
    ext g
    change localFixingHom g = 1 ↔ cΨ g ∈ f.fieldRange.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.ext_iff]
    constructor
    · rintro hg _ ⟨x, rfl⟩
      exact (AlgEquiv.restrictNormal_commutes (conjugateKrull Ψ g) E₁ x).symm.trans
        (congrArg f (hg x))
    · intro hg x
      apply f.injective
      exact (AlgEquiv.restrictNormal_commutes (conjugateKrull Ψ g) E₁ x).trans (hg _ ⟨x, rfl⟩)
  rw [hker]
  exact f.fieldRange.fixingSubgroup_isOpen.preimage hcΨ

set_option maxHeartbeats 600000 in
/-- If a global class `y ∈ H¹(F, W)` vanishes locally at `v = w.comap (inc hFL)`, then its
restriction `fullH1Restrict hFL W y ∈ H¹(L, W_L)` vanishes locally at `w`. -/
private theorem placePointH1Map_fullH1Restrict_eq_zero_of_eq_zero
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F)
    {v : Place F} {w : Place L} (hw : w.comap (inc hFL) = v)
    {y : nativeH1 (pointRep W)} (hy : placePointH1Map F v W y = 0) :
    letI := incAlg hFL
    placePointH1Map L w (W.baseChange L) (fullH1Restrict hFL W y) = 0 := by
  let := incAlg hFL
  let : NormedAlgebra v.Completion w.Completion := Place.mapAlgebra (inc hFL) hw
  have : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite (inc hFL) hw
  let : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  obtain ⟨Ψ_F, hΨ_F⟩ := exists_localClosureEquivOver (E₀ := v.Completion) (E₁ := w.Completion)
    (inc hFL) (fun a => Place.map_algebraMap (inc hFL) hw a) (fun _ => rfl)
  let ι₁ : qbar →+* AlgebraicClosure w.Completion := (placeQbarMap L w).toRingHom
  let ι₂ : qbar →+* AlgebraicClosure w.Completion :=
    Ψ_F.toRingEquiv.toRingHom.comp (placeQbarMap F v).toRingHom
  have hι_F (a : F) : ι₂ (inclAlg F a) = ι₁ (inclAlg F a) := by
    change Ψ_F (placeQbarMap F v (inclAlg F a)) = placeQbarMap L w (inclAlg F a)
    have hFv : placeQbarMap F v (inclAlg F a) = algebraMap F (AlgebraicClosure v.Completion) a := by
      let : Algebra F qbar := qbAlg F
      exact (placeQbarMap F v).commutes a
    have hLw : placeQbarMap L w (inclAlg F a) =
        algebraMap L (AlgebraicClosure w.Completion) (inc hFL a) := by
      let : Algebra L qbar := qbAlg L
      exact (placeQbarMap L w).commutes (inc hFL a)
    rw [hFv, Ψ_F.commutes a, hLw]
    rfl
  obtain ⟨u, hu⟩ := exists_gk_comp F ι₂ ι₁ hι_F
  have hΨ_u (x : qbar) : Ψ_F (placeQbarMap F v ((u : GQ) x)) = placeQbarMap L w x :=
    hu x
  let hF_lc := locallyConstant_pointOrbit W
  let hL_lc := locallyConstant_pointOrbit (W.baseChange L)
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison _ hF_lc y).prop
  obtain ⟨b₀, hb₀⟩ := (nativeH1_map_eq_zero_iff (gkPlaceRestriction F v) (placePointCoeff F v W)
    hF_lc (absPointRep_locallyConstant F v.Completion W) y z hz).mp hy
  obtain ⟨zL, hzL_eval, hzL_cls⟩ := nativeH1Equiv_restrict_cocycle (GKrel F L) (gkRelHomeo hFL)
    (A₁ := pointRep (W.baseChange L)) (pointRep W) hL_lc hF_lc
    (geomPointEquiv hFL W) (fun g P => geomPointEquiv_intertwines hFL W g P) y z hz
  unfold placePointH1Map
  rw [nativeH1_map_eq_zero_iff (gkPlaceRestriction L w) (placePointCoeff L w (W.baseChange L))
    hL_lc (absPointRep_locallyConstant L w.Completion (W.baseChange L))
    (fullH1Restrict hFL W y) zL hzL_cls]
  have cEq_w : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)) =
      (W.toAffine ⁄ (AlgebraicClosure w.Completion)) := by ext <;> rfl
  let T_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point →+
      ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point :=
    (affineCurveEqPointEquiv cEq_w.symm).toAddMonoidHom.comp
      (Point.map (W' := W.toAffine) Ψ_F.toAlgHom)
  let b₀_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point := b₀
  let zu_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point :=
    Point.map (W' := W.toAffine) (placeQbarMap F v) (show GeometricPoints W from z u)
  let b₁ : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point :=
    T_pt (b₀_pt + zu_pt)
  refine ⟨b₁, fun σ₁ => ?_⟩
  let σ₀ : Field.absoluteGaloisGroup v.Completion := absRestrict v.Completion w.Completion σ₁
  let σ₁_aut : AlgebraicClosure w.Completion ≃ₐ[w.Completion] AlgebraicClosure w.Completion := σ₁
  let σ₀_aut : AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion := σ₀
  have hΨ_σ (ω : AlgebraicClosure v.Completion) : Ψ_F (σ₀_aut ω) = σ₁_aut (Ψ_F ω) := by
    rw [hΨ_F, hΨ_F]
    exact absRestrict_closureEmbedding v.Completion w.Completion σ₁ ω
  let gL : GK F := (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val
  let gF : GK F := gkPlaceRestriction F v σ₀
  have hconj_g : u * gL = gF * u := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply (placeQbarMap F v).injective
    apply Ψ_F.injective
    change Ψ_F (placeQbarMap F v ((u : GQ) ((gL : GQ) x))) =
      Ψ_F (placeQbarMap F v ((gF : GQ) ((u : GQ) x)))
    rw [hΨ_u ((gL : GQ) x)]
    have hc₁ := AlgHom.congr_fun (placeQbarMap_commutes L w σ₁) x
    change placeQbarMap L w ((gL : GQ) x) = σ₁_aut (placeQbarMap L w x) at hc₁
    have hc₀ := AlgHom.congr_fun (placeQbarMap_commutes F v σ₀) ((u : GQ) x)
    change placeQbarMap F v ((gF : GQ) ((u : GQ) x)) =
      σ₀_aut (placeQbarMap F v ((u : GQ) x)) at hc₀
    rw [hc₁, hc₀, hΨ_σ, hΨ_u]
  have e₁ := (mem_cocycles₁_iff z).mp z.prop u gL
  have e₂ := (mem_cocycles₁_iff z).mp z.prop gF u
  rw [hconj_g] at e₁
  have hzu_rel : (pointRep W).ρ u (z gL) =
      z gF + ((pointRep W).ρ gF (z u) - z u) := by
    have heq : (pointRep W).ρ u (z gL) + z u = (pointRep W).ρ gF (z u) + z gF := e₁.symm.trans e₂
    calc (pointRep W).ρ u (z gL)
        = ((pointRep W).ρ u (z gL) + z u) - z u := by abel
      _ = ((pointRep W).ρ gF (z u) + z gF) - z u := by rw [← heq]
      _ = z gF + ((pointRep W).ρ gF (z u) - z u) := by abel
  have hT_pt_some {x y : AlgebraicClosure v.Completion}
      (h : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Nonsingular x y) :
      ∃ h', T_pt (.some x y h) = .some (Ψ_F x) (Ψ_F y) h' := by
    change ∃ h', affineCurveEqPointEquiv cEq_w.symm
      (Point.map (W' := W.toAffine) Ψ_F.toAlgHom (.some x y h)) = _
    rw [Point.map_some]
    exact affineCurveEqPointEquiv_some cEq_w.symm _
  have hmap_u (P : GeometricPoints W) :
      Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
        ((geomPointEquiv hFL W).symm P) =
      T_pt (Point.map (W' := W.toAffine) (placeQbarMap F v) ((pointRep W).ρ u P)) := by
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h₁, heq₁⟩ := geomPointEquiv_symm_some hFL W h
      obtain ⟨h₂, hρ⟩ := pointRep_rho_some W u h
      rw [heq₁, hρ, Point.map_some, Point.map_some]
      obtain ⟨h₃, hT₃⟩ := hT_pt_some _
      rw [hT₃]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨(hΨ_u x).symm, (hΨ_u y).symm⟩
  have hT_aut (Q : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point) :
      T_pt (Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom Q) =
        Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom
          (T_pt Q) := by
    cases Q with
    | zero => rfl
    | some x y h =>
      rw [Point.map_some]
      obtain ⟨h₁, hT₁⟩ := hT_pt_some _
      obtain ⟨h₂, hT₂⟩ := hT_pt_some h
      rw [hT₁, hT₂, Point.map_some]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hΨ_σ x, hΨ_σ y⟩
  change Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      (zL (gkPlaceRestriction L w σ₁)) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom b₁ - b₁
  rw [hzL_eval]
  let PgL : GeometricPoints W := z gL
  let PgF : GeometricPoints W := z gF
  let Pzu : GeometricPoints W := z u
  change Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      ((geomPointEquiv hFL W).symm PgL) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom b₁ - b₁
  rw [hmap_u PgL]
  have hzu_pt_eq : (show GeometricPoints W from (pointRep W).ρ u PgL) =
      PgF + ((show GeometricPoints W from (pointRep W).ρ gF Pzu) - Pzu) := hzu_rel
  change T_pt (Point.map (W' := W.toAffine) (placeQbarMap F v)
      (show GeometricPoints W from (pointRep W).ρ u PgL)) = _
  rw [hzu_pt_eq, map_add, map_sub]
  have hb₀' : Point.map (W' := W.toAffine) (placeQbarMap F v) PgF =
      Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom b₀_pt - b₀_pt :=
    hb₀ σ₀
  have hzu_inter : Point.map (W' := W.toAffine) (placeQbarMap F v) ((pointRep W).ρ gF Pzu) =
      Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom zu_pt :=
    placePointMap_intertwines F v W σ₀ Pzu
  rw [hb₀', hzu_inter]
  have hsum : (Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom b₀_pt -
        b₀_pt) +
      (Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom zu_pt - zu_pt) =
    Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom (b₀_pt + zu_pt) -
      (b₀_pt + zu_pt) := by
    rw [map_add]
    abel
  change T_pt ((Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom b₀_pt -
        b₀_pt) +
      (Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom zu_pt - zu_pt)) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom b₁ - b₁
  rw [hsum, map_sub, hT_aut (b₀_pt + zu_pt)]

set_option maxHeartbeats 600000 in
/-- Conversely, if `fullH1Restrict hFL W y` vanishes locally at `w` above `v`, then
`placePointH1Map F v W y` restricts to zero on `(localFixingHom (E₀ := v.Completion) (E₁ := w.Completion)).ker`. -/
private theorem nativeRestriction_localFixingHom_eq_zero_of_fullH1Restrict
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) [(GKrel F L).Normal] (W : WeierstrassCurve F)
    {v : Place F} {w : Place L} (hw : w.comap (inc hFL) = v)
    {y : nativeH1 (pointRep W)}
    (hy : letI := incAlg hFL;
      placePointH1Map L w (W.baseChange L) (fullH1Restrict hFL W y) = 0) :
    letI := incAlg hFL
    letI := Place.mapAlgebra (inc hFL) hw
    haveI := Place.mapAlgebra_finite (inc hFL) hw
    haveI := galoisRel hFL
    haveI := Place.mapAlgebra_isGalois hw
    nativeRestriction (absPointRep F v.Completion W)
      (localFixingHom (E₀ := v.Completion) (E₁ := w.Completion)).ker
      (placePointH1Map F v W y) = 0 := by
  let := incAlg hFL
  let : NormedAlgebra v.Completion w.Completion := Place.mapAlgebra (inc hFL) hw
  have : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite (inc hFL) hw
  have : IsGalois F L := galoisRel hFL
  have : IsGalois v.Completion w.Completion := Place.mapAlgebra_isGalois hw
  let N₀ := (localFixingHom (E₀ := v.Completion) (E₁ := w.Completion)).ker
  let : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  obtain ⟨Ψ_F, hΨ_F⟩ := exists_localClosureEquivOver (E₀ := v.Completion) (E₁ := w.Completion)
    (inc hFL) (fun a => Place.map_algebraMap (inc hFL) hw a) (fun _ => rfl)
  let ι₁ : qbar →+* AlgebraicClosure w.Completion := (placeQbarMap L w).toRingHom
  let ι₂ : qbar →+* AlgebraicClosure w.Completion :=
    Ψ_F.toRingEquiv.toRingHom.comp (placeQbarMap F v).toRingHom
  have hι_F (a : F) : ι₂ (inclAlg F a) = ι₁ (inclAlg F a) := by
    change Ψ_F (placeQbarMap F v (inclAlg F a)) = placeQbarMap L w (inclAlg F a)
    have hFv : placeQbarMap F v (inclAlg F a) = algebraMap F (AlgebraicClosure v.Completion) a := by
      let : Algebra F qbar := qbAlg F
      exact (placeQbarMap F v).commutes a
    have hLw : placeQbarMap L w (inclAlg F a) =
        algebraMap L (AlgebraicClosure w.Completion) (inc hFL a) := by
      let : Algebra L qbar := qbAlg L
      exact (placeQbarMap L w).commutes (inc hFL a)
    rw [hFv, Ψ_F.commutes a, hLw]
    rfl
  obtain ⟨u, hu⟩ := exists_gk_comp F ι₂ ι₁ hι_F
  have hΨ_u (x : qbar) : Ψ_F (placeQbarMap F v ((u : GQ) x)) = placeQbarMap L w x :=
    hu x
  let hF_lc := locallyConstant_pointOrbit W
  let hL_lc := locallyConstant_pointOrbit (W.baseChange L)
  let hv_lc := absPointRep_locallyConstant F v.Completion W
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison _ hF_lc y).prop
  obtain ⟨zL, hzL_eval, hzL_cls⟩ := nativeH1Equiv_restrict_cocycle (GKrel F L) (gkRelHomeo hFL)
    (A₁ := pointRep (W.baseChange L)) (pointRep W) hL_lc hF_lc
    (geomPointEquiv hFL W) (fun g P => geomPointEquiv_intertwines hFL W g P) y z hz
  obtain ⟨b₁, hb₁⟩ := (nativeH1_map_eq_zero_iff (gkPlaceRestriction L w)
    (placePointCoeff L w (W.baseChange L)) hL_lc
    (absPointRep_locallyConstant L w.Completion (W.baseChange L))
    (fullH1Restrict hFL W y) zL hzL_cls).mp hy
  -- Cocycle `zv` representing `placePointH1Map F v W y`
  let zv := mapCocycles₁ (gkPlaceRestriction F v : Field.absoluteGaloisGroup v.Completion →* GK F)
    (placePointCoeff F v W) z
  have hzv_cls : H1π _ zv = (discreteH1Comparison _ hv_lc (placePointH1Map F v W y)).val := by
    have hm := discreteH1Comparison_map (gkPlaceRestriction F v) (placePointCoeff F v W)
      hF_lc hv_lc y
    have hd : placePointH1Map F v W y =
        _root_.ContinuousCohomology.map (gkPlaceRestriction F v)
          (discreteTopHom (placePointCoeff F v W)) 1 y := rfl
    rw [hd, congrArg Subtype.val hm]
    change _ = (groupCohomology.map
        (gkPlaceRestriction F v : Field.absoluteGaloisGroup v.Completion →* GK F)
        (placePointCoeff F v W) 1) ((discreteH1Comparison _ hF_lc y).val)
    rw [← hz, H1π_comp_map_apply]
  rw [nativeRestriction_eq_zero_iff (absPointRep F v.Completion W) hv_lc N₀
    (placePointH1Map F v W y) zv hzv_cls]
  have cEq_w : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)) =
      (W.toAffine ⁄ (AlgebraicClosure w.Completion)) := by ext <;> rfl
  let T_inv : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point →+
      (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point :=
    (Point.map (W' := W.toAffine) Ψ_F.symm.toAlgHom).comp
      (affineCurveEqPointEquiv cEq_w).toAddMonoidHom
  let b₁_pt : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point := b₁
  let zu_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point :=
    Point.map (W' := W.toAffine) (placeQbarMap F v) (show GeometricPoints W from z u)
  let b₀ : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point := T_inv b₁_pt - zu_pt
  refine ⟨b₀, fun n => ?_⟩
  -- Build `σ₁ : Field.absoluteGaloisGroup w.Completion` corresponding to `n ∈ N₀`
  let n_aut : AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion := n.val
  let τ₁ : AlgebraicClosure w.Completion ≃ₐ[v.Completion] AlgebraicClosure w.Completion :=
    conjugateKrull (localClosureEquiv (E₀ := v.Completion) (E₁ := w.Completion)) n.val
  have hτ₁_fix (c : w.Completion) :
      τ₁ (algebraMap w.Completion (AlgebraicClosure w.Completion) c) =
        algebraMap w.Completion (AlgebraicClosure w.Completion) c := by
    have hn_ker : AlgEquiv.restrictNormalHom w.Completion τ₁ = 1 := n.prop
    have hcomm := (AlgEquiv.restrictNormal_commutes τ₁ w.Completion c).symm
    have h1 : τ₁.restrictNormal w.Completion c = c :=
      congrArg (fun f : Gal(w.Completion / v.Completion) => f c) hn_ker
    rw [hcomm, h1]
  let σ₁ : Field.absoluteGaloisGroup w.Completion :=
    AlgEquiv.ofRingEquiv (f := τ₁.toRingEquiv) hτ₁_fix
  let σ₁_aut : AlgebraicClosure w.Completion ≃ₐ[w.Completion] AlgebraicClosure w.Completion := σ₁
  have hΨ_n (ω : AlgebraicClosure v.Completion) : Ψ_F (n_aut ω) = σ₁_aut (Ψ_F ω) := by
    change Ψ_F (n_aut ω) = τ₁ (Ψ_F ω)
    rw [hΨ_F, hΨ_F]
    change localClosureEquiv (n_aut ω) =
      localClosureEquiv (n_aut (localClosureEquiv.symm (localClosureEquiv ω)))
    rw [AlgEquiv.symm_apply_apply]
  have hΨ_symm_σ (ω : AlgebraicClosure w.Completion) :
      Ψ_F.symm (σ₁_aut ω) = n_aut (Ψ_F.symm ω) := by
    apply Ψ_F.injective
    rw [AlgEquiv.apply_symm_apply, hΨ_n (Ψ_F.symm ω), AlgEquiv.apply_symm_apply]
  let gL : GK F := (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val
  let gF : GK F := gkPlaceRestriction F v n.val
  have hconj_g : u * gL = gF * u := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply (placeQbarMap F v).injective
    apply Ψ_F.injective
    change Ψ_F (placeQbarMap F v ((u : GQ) ((gL : GQ) x))) =
      Ψ_F (placeQbarMap F v ((gF : GQ) ((u : GQ) x)))
    rw [hΨ_u ((gL : GQ) x)]
    have hc₁ := AlgHom.congr_fun (placeQbarMap_commutes L w σ₁) x
    change placeQbarMap L w ((gL : GQ) x) = σ₁_aut (placeQbarMap L w x) at hc₁
    have hc₀ := AlgHom.congr_fun (placeQbarMap_commutes F v n.val) ((u : GQ) x)
    change placeQbarMap F v ((gF : GQ) ((u : GQ) x)) =
      n_aut (placeQbarMap F v ((u : GQ) x)) at hc₀
    rw [hc₁, hc₀, hΨ_n, hΨ_u]
  have e₁ := (mem_cocycles₁_iff z).mp z.prop u gL
  have e₂ := (mem_cocycles₁_iff z).mp z.prop gF u
  rw [hconj_g] at e₁
  have hzgF_rel : z gF =
      (pointRep W).ρ u (z gL) - ((pointRep W).ρ gF (z u) - z u) := by
    have heq : (pointRep W).ρ u (z gL) + z u = (pointRep W).ρ gF (z u) + z gF := e₁.symm.trans e₂
    calc z gF
        = ((pointRep W).ρ gF (z u) + z gF) - (pointRep W).ρ gF (z u) := by abel
      _ = ((pointRep W).ρ u (z gL) + z u) - (pointRep W).ρ gF (z u) := by rw [← heq]
      _ = (pointRep W).ρ u (z gL) - ((pointRep W).ρ gF (z u) - z u) := by abel
  have hT_inv_some (x y : AlgebraicClosure w.Completion)
      (h : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Nonsingular x y) :
      ∃ h', T_inv (.some x y h) = .some (Ψ_F.symm x) (Ψ_F.symm y) h' := by
    change ∃ h', Point.map (W' := W.toAffine) Ψ_F.symm.toAlgHom
      (affineCurveEqPointEquiv cEq_w (.some x y h)) = _
    obtain ⟨h₁, heq₁⟩ := affineCurveEqPointEquiv_some cEq_w h
    rw [heq₁, Point.map_some]
    exact ⟨_, rfl⟩
  have hmap_u_inv (P : GeometricPoints W) :
      Point.map (W' := W.toAffine) (placeQbarMap F v) ((pointRep W).ρ u P) =
        T_inv (Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
          ((geomPointEquiv hFL W).symm P)) := by
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h₁, hρ⟩ := pointRep_rho_some W u h
      obtain ⟨h₂, heq₂⟩ := geomPointEquiv_symm_some hFL W h
      rw [hρ, heq₂, Point.map_some, Point.map_some]
      obtain ⟨h₃, hT₃⟩ := hT_inv_some (placeQbarMap L w x) (placeQbarMap L w y) _
      rw [hT₃]
      refine (Point.some.injEq _ _ _ _ _ _).mpr ⟨?_, ?_⟩
      · apply Ψ_F.injective; rw [AlgEquiv.apply_symm_apply]; exact hΨ_u x
      · apply Ψ_F.injective; rw [AlgEquiv.apply_symm_apply]; exact hΨ_u y
  have hT_inv_aut (Q : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point) :
      T_inv (Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom Q) =
        Point.map (W' := W.toAffine) (absAutOver F v.Completion n.val).toAlgHom (T_inv Q) := by
    cases Q with
    | zero => rfl
    | some x y h =>
      rw [Point.map_some]
      obtain ⟨h₁, hT₁⟩ := hT_inv_some ((absAutOver L w.Completion σ₁).toAlgHom x)
        ((absAutOver L w.Completion σ₁).toAlgHom y) _
      obtain ⟨h₂, hT₂⟩ := hT_inv_some x y h
      rw [hT₁, hT₂, Point.map_some]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hΨ_symm_σ x, hΨ_symm_σ y⟩
  let PgL : GeometricPoints W := z gL
  let PgF : GeometricPoints W := z gF
  let Pzu : GeometricPoints W := z u
  change Point.map (W' := W.toAffine) (placeQbarMap F v) PgF =
    Point.map (W' := W.toAffine) (absAutOver F v.Completion n.val).toAlgHom b₀ - b₀
  have hzgF_pt : PgF = (show GeometricPoints W from (pointRep W).ρ u PgL) -
      ((show GeometricPoints W from (pointRep W).ρ gF Pzu) - Pzu) := hzgF_rel
  rw [hzgF_pt, map_sub, map_sub, hmap_u_inv PgL]
  have hb₁_raw := hb₁ σ₁
  rw [hzL_eval] at hb₁_raw
  have hb₁' : Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      ((geomPointEquiv hFL W).symm PgL) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom b₁_pt -
      b₁_pt := hb₁_raw
  have hzu_inter : Point.map (W' := W.toAffine) (placeQbarMap F v) ((pointRep W).ρ gF Pzu) =
      Point.map (W' := W.toAffine) (absAutOver F v.Completion n.val).toAlgHom zu_pt :=
    placePointMap_intertwines F v W n.val Pzu
  rw [hb₁', hzu_inter, map_sub, hT_inv_aut b₁_pt]
  change (Point.map (W' := W.toAffine) (absAutOver F v.Completion n.val).toAlgHom (T_inv b₁_pt) -
        T_inv b₁_pt) -
      (Point.map (W' := W.toAffine) (absAutOver F v.Completion n.val).toAlgHom zu_pt - zu_pt) =
    Point.map (W' := W.toAffine) (absAutOver F v.Completion n.val).toAlgHom (T_inv b₁_pt - zu_pt) -
      (T_inv b₁_pt - zu_pt)
  rw [map_sub]
  abel

/-- Inflation–restriction additive isomorphism between the local completion restriction kernel on
`nativeH1 (absPointRep F v.Completion W)` and `H¹(Gal(w.Completion / v.Completion), W(w.Completion))`. -/
private theorem nonempty_localKerEquivH1 {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L]
    (hFL : F ≤ L) [(GKrel F L).Normal] (W : WeierstrassCurve F)
    {v : Place F} {w : Place L} (hw : w.comap (inc hFL) = v) :
    letI := incAlg hFL
    letI := Place.mapAlgebra (inc hFL) hw
    haveI := Place.mapAlgebra_finite (inc hFL) hw
    haveI := galoisRel hFL
    haveI := Place.mapAlgebra_isGalois hw
    Nonempty (((nativeRestriction (absPointRep F v.Completion W)
        (localFixingHom (E₀ := v.Completion) (E₁ := w.Completion)).ker).hom.toLinearMap.toAddMonoidHom).ker ≃+
      H1 (localCompletionPointRep hw W)) := by
  let := incAlg hFL
  let : NormedAlgebra v.Completion w.Completion := Place.mapAlgebra (inc hFL) hw
  have : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite (inc hFL) hw
  have : IsGalois F L := galoisRel hFL
  have : IsGalois v.Completion w.Completion := Place.mapAlgebra_isGalois hw
  let E₀ := v.Completion
  let E₁ := w.Completion
  let A₀ := absPointRep F E₀ W
  let hA₀ := absPointRep_locallyConstant F E₀ W
  let N₀ := (localFixingHom (E₀ := E₀) (E₁ := E₁)).ker
  have hN₀_open : IsOpen (N₀ : Set (Field.absoluteGaloisGroup E₀)) :=
    isOpen_ker_localFixingHom (E₀ := E₀) (E₁ := E₁)
  -- Step 1: `nativeH1 (A₀.quotientToInvariants N₀) ≃+ ker(nativeRestriction A₀ N₀)`
  have h_inf_res := native_inflation_restriction A₀ N₀ hA₀
  let infToKer : nativeH1 (A₀.quotientToInvariants N₀) →+
      ((nativeRestriction A₀ N₀).hom.toLinearMap.toAddMonoidHom).ker :=
    ((nativeInflation A₀ N₀).hom.toLinearMap.toAddMonoidHom).codRestrict _ fun z =>
      (h_inf_res.2 (nativeInflation A₀ N₀ z)).mpr ⟨z, rfl⟩
  have h_inf_bij : Function.Bijective infToKer := by
    refine ⟨fun a b hab => h_inf_res.1 (congrArg Subtype.val hab), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (h_inf_res.2 y).mp hy
    exact ⟨z, rfl⟩
  let e₁ : ((nativeRestriction A₀ N₀).hom.toLinearMap.toAddMonoidHom).ker ≃+
      nativeH1 (A₀.quotientToInvariants N₀) :=
    (AddEquiv.ofBijective infToKer h_inf_bij).symm
  -- Step 2: `nativeH1 (A₀.quotientToInvariants N₀) ≃+ H1 (A₀.quotientToInvariants N₀)`
  have _ : DiscreteTopology (Field.absoluteGaloisGroup E₀ ⧸ N₀) :=
    QuotientGroup.discreteTopology_iff.mpr hN₀_open
  let hQ_lc := quotient_orbit_locallyConstant A₀ N₀ hA₀
  let dComp := discreteH1Comparison (A₀.quotientToInvariants N₀) hQ_lc
  have he₂_bij : Function.Bijective
      (fun x : nativeH1 (A₀.quotientToInvariants N₀) => (dComp x).val) := by
    refine ⟨fun a b h => dComp.injective (Subtype.ext h), fun y => ?_⟩
    obtain ⟨z, rfl⟩ :=
      ((ModuleCat.epi_iff_surjective (H1π (A₀.quotientToInvariants N₀))).mp inferInstance) y
    exact ⟨dComp.symm ⟨(H1π _).hom z, z, IsLocallyConstant.of_discrete _, rfl⟩,
      congrArg Subtype.val (dComp.apply_symm_apply _)⟩
  let dHom : nativeH1 (A₀.quotientToInvariants N₀) →+ H1 (A₀.quotientToInvariants N₀) :=
    { toFun := fun x => (dComp x).val
      map_zero' := congrArg Subtype.val dComp.map_zero
      map_add' := fun x y => congrArg Subtype.val (dComp.map_add x y) }
  let e₂ : nativeH1 (A₀.quotientToInvariants N₀) ≃+ H1 (A₀.quotientToInvariants N₀) :=
    AddEquiv.ofBijective dHom he₂_bij
  -- Step 3: `H1 (A₀.quotientToInvariants N₀) ≃+ H1 (localCompletionPointRep hw W)`
  let φ_gal : (Field.absoluteGaloisGroup E₀ ⧸ N₀) ≃* Gal(E₁ / E₀) :=
    QuotientGroup.quotientKerEquivOfSurjective
      (localFixingHom (E₀ := E₀) (E₁ := E₁))
      (localFixingHom_surjective (E₀ := E₀) (E₁ := E₁))
  let Ψ := localClosureEquiv (E₀ := E₀) (E₁ := E₁)
  let V₀ : WeierstrassCurve E₀ := W.baseChange E₀
  have cEq₀ : (W.toAffine ⁄ (AlgebraicClosure E₀)) = (V₀.toAffine ⁄ (AlgebraicClosure E₀)) := by
    ext <;> rfl
  let T_to : (W.toAffine ⁄ (AlgebraicClosure E₀)).Point →+
      (V₀.toAffine ⁄ (AlgebraicClosure E₁)).Point :=
    (Point.map (W' := V₀.toAffine) Ψ.toAlgHom).comp
      (affineCurveEqPointEquiv cEq₀).toAddMonoidHom
  let T_from : (V₀.toAffine ⁄ (AlgebraicClosure E₁)).Point →+
      (W.toAffine ⁄ (AlgebraicClosure E₀)).Point :=
    (affineCurveEqPointEquiv cEq₀.symm).toAddMonoidHom.comp
      (Point.map (W' := V₀.toAffine) Ψ.symm.toAlgHom)
  have hT_left (P : (W.toAffine ⁄ (AlgebraicClosure E₀)).Point) : T_from (T_to P) = P := by
    cases P with
    | zero => rfl
    | some a b h =>
      dsimp [T_to, T_from, affineCurveEqPointEquiv]
      simp only [Point.map_some, Point.some.injEq]
      exact ⟨Ψ.symm_apply_apply a, Ψ.symm_apply_apply b⟩
  have hT_right (P : (V₀.toAffine ⁄ (AlgebraicClosure E₁)).Point) : T_to (T_from P) = P := by
    cases P with
    | zero => rfl
    | some a b h =>
      dsimp [T_to, T_from, affineCurveEqPointEquiv]
      simp only [Point.map_some, Point.some.injEq]
      exact ⟨Ψ.apply_symm_apply a, Ψ.apply_symm_apply b⟩
  have h_absRes_mem_N₀ (σ₁ : Field.absoluteGaloisGroup E₁) :
      absRestrict E₀ E₁ σ₁ ∈ N₀ := by
    let σ₁_aut : AlgebraicClosure E₁ ≃ₐ[E₁] AlgebraicClosure E₁ := σ₁
    let g₀ : AlgebraicClosure E₁ ≃ₐ[E₀] AlgebraicClosure E₁ :=
      conjugateKrull Ψ (absRestrict E₀ E₁ σ₁)
    change AlgEquiv.restrictNormalHom E₁ g₀ = 1
    ext c
    apply (algebraMap E₁ (AlgebraicClosure E₁)).injective
    change algebraMap E₁ (AlgebraicClosure E₁) (g₀.restrictNormal E₁ c) =
      algebraMap E₁ (AlgebraicClosure E₁) c
    rw [AlgEquiv.restrictNormal_commutes g₀ E₁ c]
    have hΨ_eq (ω : AlgebraicClosure E₁) : g₀ ω = σ₁_aut ω := by
      change Ψ ((show AlgebraicClosure E₀ ≃ₐ[E₀] AlgebraicClosure E₀ from
        absRestrict E₀ E₁ σ₁) (Ψ.symm ω)) = σ₁_aut ω
      have habs := absRestrict_closureEmbedding E₀ E₁ σ₁ (Ψ.symm ω)
      change Ψ ((show AlgebraicClosure E₀ ≃ₐ[E₀] AlgebraicClosure E₀ from
        absRestrict E₀ E₁ σ₁) (Ψ.symm ω)) = σ₁_aut (Ψ (Ψ.symm ω)) at habs
      rw [AlgEquiv.apply_symm_apply] at habs
      exact habs
    rw [hΨ_eq]
    exact σ₁_aut.commutes c
  have hT_to_inv (x : A₀.quotientToInvariants N₀) :
      T_to (show (W.toAffine ⁄ (AlgebraicClosure E₀)).Point from x.val) ∈
        (absPointRep E₀ E₁ V₀).ρ.invariants := by
    intro σ₁
    let n₀ : N₀ := ⟨absRestrict E₀ E₁ σ₁, h_absRes_mem_N₀ σ₁⟩
    have hx₀ : A₀.ρ n₀.val x.val = x.val := x.prop n₀
    let P₀ : (W.toAffine ⁄ (AlgebraicClosure E₀)).Point := x.val
    change Point.map (W' := V₀.toAffine) (absAutOver E₀ E₁ σ₁).toAlgHom (T_to P₀) = T_to P₀
    have hcomm_pt : Point.map (W' := V₀.toAffine) (absAutOver E₀ E₁ σ₁).toAlgHom (T_to P₀) =
        T_to (Point.map (W' := W.toAffine) (absAutOver F E₀ n₀.val).toAlgHom P₀) := by
      cases P₀ with
      | zero => rfl
      | some a b h =>
        dsimp [T_to, affineCurveEqPointEquiv]
        simp only [Point.map_some, Point.some.injEq]
        exact ⟨(absRestrict_closureEmbedding E₀ E₁ σ₁ a).symm,
          (absRestrict_closureEmbedding E₀ E₁ σ₁ b).symm⟩
    rw [hcomm_pt]
    exact congrArg T_to hx₀
  let invToBase (x : A₀.quotientToInvariants N₀) : (V₀.toAffine ⁄ E₁).Point :=
    (absBasePointsEquivInvariants E₀ E₁ V₀).symm ⟨T_to x.val, hT_to_inv x⟩
  have habs_val (R : (V₀.toAffine ⁄ E₁).Point) :
      (absBasePointsEquivInvariants E₀ E₁ V₀ R).val =
        Point.baseChange (W' := V₀.toAffine) E₁ (AlgebraicClosure E₁) R := rfl
  let baseToInv (Q : (V₀.toAffine ⁄ E₁).Point) : A₀.quotientToInvariants N₀ := by
    let P₁ : (V₀.toAffine ⁄ (AlgebraicClosure E₁)).Point :=
      (absBasePointsEquivInvariants E₀ E₁ V₀ Q).val
    refine ⟨T_from P₁, fun n => ?_⟩
    let n_aut : AlgebraicClosure E₀ ≃ₐ[E₀] AlgebraicClosure E₀ := n.val
    let τ₁ : AlgebraicClosure E₁ ≃ₐ[E₀] AlgebraicClosure E₁ := conjugateKrull Ψ n.val
    have hτ₁_fix (c : E₁) :
        τ₁ (algebraMap E₁ (AlgebraicClosure E₁) c) = algebraMap E₁ (AlgebraicClosure E₁) c := by
      have hn_ker : AlgEquiv.restrictNormalHom E₁ τ₁ = 1 := n.prop
      have hcomm := (AlgEquiv.restrictNormal_commutes τ₁ E₁ c).symm
      have h1 : τ₁.restrictNormal E₁ c = c :=
        congrArg (fun f : Gal(E₁ / E₀) => f c) hn_ker
      rw [hcomm, h1]
    change Point.map (W' := W.toAffine) (absAutOver F E₀ n.val).toAlgHom
        (T_from ((absBasePointsEquivInvariants E₀ E₁ V₀ Q).val)) =
      T_from ((absBasePointsEquivInvariants E₀ E₁ V₀ Q).val)
    rw [habs_val Q]
    cases Q with
    | zero => rfl
    | some a b h =>
      dsimp [T_from, affineCurveEqPointEquiv, Point.baseChange]
      simp only [Point.map_some, Point.some.injEq, Algebra.ofId_apply]
      refine ⟨?_, ?_⟩
      · apply Ψ.injective
        change Ψ (n_aut (Ψ.symm (algebraMap E₁ (AlgebraicClosure E₁) a))) =
          Ψ (Ψ.symm (algebraMap E₁ (AlgebraicClosure E₁) a))
        rw [AlgEquiv.apply_symm_apply]
        exact hτ₁_fix a
      · apply Ψ.injective
        change Ψ (n_aut (Ψ.symm (algebraMap E₁ (AlgebraicClosure E₁) b))) =
          Ψ (Ψ.symm (algebraMap E₁ (AlgebraicClosure E₁) b))
        rw [AlgEquiv.apply_symm_apply]
        exact hτ₁_fix b
  have h_left_mod (x : A₀.quotientToInvariants N₀) : baseToInv (invToBase x) = x := by
    apply Subtype.ext
    have hsymm := (absBasePointsEquivInvariants E₀ E₁ V₀).apply_symm_apply
      ⟨T_to x.val, hT_to_inv x⟩
    change T_from ((absBasePointsEquivInvariants E₀ E₁ V₀ (invToBase x)).val) = x.val
    rw [congrArg Subtype.val hsymm]
    exact hT_left x.val
  have h_right_mod (Q : (V₀.toAffine ⁄ E₁).Point) : invToBase (baseToInv Q) = Q := by
    apply (absBasePointsEquivInvariants E₀ E₁ V₀).injective
    apply Subtype.ext
    have hsymm := (absBasePointsEquivInvariants E₀ E₁ V₀).apply_symm_apply
      ⟨T_to (baseToInv Q).val, hT_to_inv (baseToInv Q)⟩
    change (absBasePointsEquivInvariants E₀ E₁ V₀ (invToBase (baseToInv Q))).val =
      (absBasePointsEquivInvariants E₀ E₁ V₀ Q).val
    rw [hsymm]
    exact hT_right (absBasePointsEquivInvariants E₀ E₁ V₀ Q).val
  let e_mod : A₀.quotientToInvariants N₀ ≃+ localCompletionPointRep hw W :=
    { toFun := invToBase
      invFun := baseToInv
      left_inv := h_left_mod
      right_inv := h_right_mod
      map_add' := fun x y => by
        dsimp [invToBase]
        have hadd : (⟨T_to (x + y).val, hT_to_inv (x + y)⟩ :
            (absPointRep E₀ E₁ V₀).ρ.invariants) =
          ⟨T_to x.val, hT_to_inv x⟩ + ⟨T_to y.val, hT_to_inv y⟩ := by
          apply Subtype.ext
          exact map_add T_to x.val y.val
        exact ((absBasePointsEquivInvariants E₀ E₁ V₀).symm.congr_arg hadd).trans
          (map_add (absBasePointsEquivInvariants E₀ E₁ V₀).symm _ _) }
  have he_mod_inter (q : Field.absoluteGaloisGroup E₀ ⧸ N₀)
      (x : A₀.quotientToInvariants N₀) :
      e_mod ((A₀.quotientToInvariants N₀).ρ q x) =
        (localCompletionPointRep hw W).ρ (φ_gal q) (e_mod x) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨Q, rfl⟩ := e_mod.symm.surjective x
    change e_mod ((A₀.quotientToInvariants N₀).ρ (QuotientGroup.mk g) (e_mod.symm Q)) =
      (localCompletionPointRep hw W).ρ (localFixingHom (E₀ := E₀) (E₁ := E₁) g)
        (e_mod (e_mod.symm Q))
    rw [AddEquiv.apply_symm_apply]
    apply e_mod.symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply Subtype.ext
    cases (show (V₀.toAffine ⁄ E₁).Point from Q) with
    | zero => rfl
    | some a b h =>
      let g_aut : AlgebraicClosure E₀ ≃ₐ[E₀] AlgebraicClosure E₀ := g
      change Point.map (W' := W.toAffine) (absAutOver F E₀ g).toAlgHom
          (T_from ((absBasePointsEquivInvariants E₀ E₁ V₀ (.some a b h)).val)) =
        T_from ((absBasePointsEquivInvariants E₀ E₁ V₀
          (Point.map (W' := V₀.toAffine)
            (localFixingHom (E₀ := E₀) (E₁ := E₁) g).toAlgHom (.some a b h))).val)
      rw [habs_val (.some a b h), habs_val]
      dsimp [T_from, affineCurveEqPointEquiv, Point.baseChange]
      simp only [Point.map_some, Point.some.injEq, Algebra.ofId_apply]
      have hcoord (c : E₁) :
          g_aut (Ψ.symm (algebraMap E₁ (AlgebraicClosure E₁) c)) =
            Ψ.symm (algebraMap E₁ (AlgebraicClosure E₁)
              (localFixingHom (E₀ := E₀) (E₁ := E₁) g c)) := by
        apply Ψ.injective
        rw [AlgEquiv.apply_symm_apply]
        exact (AlgEquiv.restrictNormal_commutes (conjugateKrull Ψ g) E₁ c).symm
      exact ⟨hcoord a, hcoord b⟩
  exact ⟨e₁.trans (e₂.trans
    (groupCohomology.mapIso φ_gal e_mod.toIntLinearEquiv
      (fun g => LinearMap.ext (he_mod_inter g)) 1).toLinearEquiv.toAddEquiv)⟩

end LocalCompletionCompatibility

/-! ### Galois action and finite-layer control for `p`-primary Selmer groups -/

section PrimarySelmerControl

attribute [local instance] qbAlg

private theorem mem_pointPrimarySelmer_iff {K : IntermediateField ℚ ℂ} [NumberField K]
    {W : WeierstrassCurve K} {p : ℕ} {x : pointPrimaryH1 K W p} :
    x ∈ pointPrimarySelmer K W p ↔
      ∀ v : Place K,
        placePointH1Map K v W (nativeCoeffMap (primaryInclude (pointRep W) p) x) = 0 :=
  Iff.rfl

private theorem primaryH1Conj_one {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ)
    (x : letI := incAlg hFL; pointPrimaryH1 L (W.baseChange L) p) :
    letI := incAlg hFL
    primaryH1Conj hFL W p 1 x = x := by
  let := incAlg hFL
  dsimp [primaryH1Conj]
  rw [nativeConjMap_one (primaryPointRep (pointRep W) p)
      (primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W))
      (GKrel F L),
    AddEquiv.symm_apply_apply]

private theorem primaryH1Conj_mul {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) (g₁ g₂ : GK F)
    (x : letI := incAlg hFL; pointPrimaryH1 L (W.baseChange L) p) :
    letI := incAlg hFL
    primaryH1Conj hFL W p g₁ (primaryH1Conj hFL W p g₂ x) =
      primaryH1Conj hFL W p (g₁ * g₂) x := by
  let := incAlg hFL
  dsimp [primaryH1Conj]
  rw [AddEquiv.apply_symm_apply,
    nativeConjMap_mul (primaryPointRep (pointRep W) p)
      (primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W))
      (GKrel F L)]

private theorem primaryH1Conj_eq_of_restrictRel_eq {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) {g₁ g₂ : GK F}
    (h : restrictRel hFL g₁ = restrictRel hFL g₂)
    (x : letI := incAlg hFL; pointPrimaryH1 L (W.baseChange L) p) :
    letI := incAlg hFL
    primaryH1Conj hFL W p g₁ x = primaryH1Conj hFL W p g₂ x := by
  let := incAlg hFL
  have hmem : g₁⁻¹ * g₂ ∈ GKrel F L := by
    rw [← ker_restrictRel hFL, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := (mul_inv_cancel_left g₁ g₂).symm
  rw [hg₂, ← primaryH1Conj_mul]
  dsimp [primaryH1Conj]
  rw [nativeConjMap_mem_eq_self (primaryPointRep (pointRep W) p)
      (primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W))
      (GKrel F L) hmem,
    AddEquiv.symm_apply_apply]

private def primarySelmerConjEnd {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) (g₀ : GK F) :
    letI := incAlg hFL
    Module.End ℤ (pointPrimarySelmer L (W.baseChange L) p) :=
  letI := incAlg hFL
  ({ toFun := fun x => ⟨primaryH1Conj hFL W p g₀ x.val,
        primaryH1Conj_mem_pointPrimarySelmer hFL W p g₀ x.prop⟩
     map_zero' := Subtype.ext (map_zero (primaryH1Conj hFL W p g₀))
     map_add' := fun x y =>
       Subtype.ext (map_add (primaryH1Conj hFL W p g₀) x.val y.val) } :
    pointPrimarySelmer L (W.baseChange L) p →+
      pointPrimarySelmer L (W.baseChange L) p).toIntLinearMap

/-- Covariant `ℤ`-linear Galois representation of `Gal(L / F)` on the `p`-primary Selmer group
`pointPrimarySelmer L (W.baseChange L) p`. -/
def primarySelmerGalAct {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) :
    letI := incAlg hFL
    Representation ℤ Gal(L / F) (pointPrimarySelmer L (W.baseChange L) p) := by
  letI := incAlg hFL
  refine {
    toFun := fun σ =>
      primarySelmerConjEnd hFL W p (Classical.choose (restrictRel_surjective hFL σ))
    map_one' := by
      ext x
      exact (primaryH1Conj_eq_of_restrictRel_eq hFL W p
        ((Classical.choose_spec (restrictRel_surjective hFL 1)).trans (map_one _).symm) x.val).trans
        (primaryH1Conj_one hFL W p x.val)
    map_mul' := fun σ τ => by
      ext x
      let gσ := Classical.choose (restrictRel_surjective hFL σ)
      let gτ := Classical.choose (restrictRel_surjective hFL τ)
      let gστ := Classical.choose (restrictRel_surjective hFL (σ * τ))
      have heq : restrictRel hFL gστ = restrictRel hFL (gσ * gτ) := by
        rw [Classical.choose_spec (restrictRel_surjective hFL (σ * τ)), map_mul,
          Classical.choose_spec (restrictRel_surjective hFL σ),
          Classical.choose_spec (restrictRel_surjective hFL τ)]
      exact (primaryH1Conj_eq_of_restrictRel_eq hFL W p heq x.val).trans
        (primaryH1Conj_mul hFL W p gσ gτ x.val).symm
  }

private theorem primarySelmerGalAct_coe_eq {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) (g : GK F)
    (x : letI := incAlg hFL; pointPrimarySelmer L (W.baseChange L) p) :
    letI := incAlg hFL
    (primarySelmerGalAct hFL W p (restrictRel hFL g) x).val =
      primaryH1Conj hFL W p g x.val := by
  let := incAlg hFL
  exact primaryH1Conj_eq_of_restrictRel_eq hFL W p
    (Classical.choose_spec (restrictRel_surjective hFL (restrictRel hFL g))) x.val

/-- The `Gal(L / F)`-invariant subgroup of `pointPrimarySelmer L (W.baseChange L) p`. -/
@[expose] def primarySelmerGalInvariants {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) :
    letI := incAlg hFL
    AddSubgroup (pointPrimarySelmer L (W.baseChange L) p) :=
  letI := incAlg hFL
  (primarySelmerGalAct hFL W p).invariants.toAddSubgroup

private theorem primaryH1Restrict_mem_pointPrimarySelmer {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L)
    (W : WeierstrassCurve F) (p : ℕ) {x : pointPrimaryH1 F W p}
    (hx : x ∈ pointPrimarySelmer F W p) :
    letI := incAlg hFL
    primaryH1Restrict hFL W p x ∈ pointPrimarySelmer L (W.baseChange L) p := by
  let := incAlg hFL
  intro w
  change placePointH1Map L w (W.baseChange L)
      (nativeCoeffMap (primaryInclude (pointRep (W.baseChange L)) p)
        (primaryH1Restrict hFL W p x)) = 0
  rw [primaryInclude_primaryH1Restrict]
  exact placePointH1Map_fullH1Restrict_eq_zero_of_eq_zero hFL W rfl
    (hx (w.comap (inc hFL)))

private theorem primaryH1Restrict_conj_eq_self {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) (g : GK F) (x : pointPrimaryH1 F W p) :
    letI := incAlg hFL
    primaryH1Conj hFL W p g (primaryH1Restrict hFL W p x) = primaryH1Restrict hFL W p x := by
  let := incAlg hFL
  dsimp [primaryH1Conj, primaryH1Restrict]
  rw [AddEquiv.apply_symm_apply,
    nativeConjMap_restriction (primaryPointRep (pointRep W) p)
      (primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W))
      (GKrel F L) g]

/-- The natural restriction homomorphism
`pointPrimarySelmer F W p →+ primarySelmerGalInvariants hFL W p`. -/
def primarySelmerRestrict {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) :
    letI := incAlg hFL
    pointPrimarySelmer F W p →+ primarySelmerGalInvariants hFL W p := by
  letI := incAlg hFL
  refine {
    toFun := fun x =>
      ⟨⟨primaryH1Restrict hFL W p x.val, primaryH1Restrict_mem_pointPrimarySelmer hFL W p x.prop⟩,
        fun σ => Subtype.ext <| by
          obtain ⟨g, rfl⟩ := restrictRel_surjective hFL σ
          rw [primarySelmerGalAct_coe_eq]
          exact primaryH1Restrict_conj_eq_self hFL W p g x.val⟩
    map_zero' := Subtype.ext (Subtype.ext (map_zero (primaryH1Restrict hFL W p)))
    map_add' := fun x y =>
      Subtype.ext (Subtype.ext (map_add (primaryH1Restrict hFL W p) x.val y.val))
  }

private theorem finite_primaryQuotientInvariants {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    Finite ((primaryPointRep (pointRep W) p).quotientToInvariants (GKrel F L)) := by
  let : Algebra F L := incAlg hFL
  let WL := W.baseChange L
  have : (WL.toAffine ⁄ L).IsElliptic :=
    inferInstanceAs (WL.map (algebraMap L L)).IsElliptic
  have : Finite (AddCommGroup.torsion (BasePoints WL)) :=
    WeierstrassCurve.Affine.finite_torsion
  let M := (primaryPointRep (pointRep W) p).quotientToInvariants (GKrel F L)
  let e_pg := primaryGeomPointEquiv hFL W p
  have h_exists (x : M) :
      ∃ Q : AddCommGroup.torsion (BasePoints WL),
        (basePointsEquivInvariants WL Q.val).val = (e_pg.symm x.val).val := by
    let PL := e_pg.symm x.val
    have hPL_inv : PL.val ∈ (pointRep WL).ρ.invariants := by
      intro g
      have hfix : (primaryPointRep (pointRep W) p).ρ (gkRelHomeo hFL g).val x.val = x.val :=
        x.prop (gkRelHomeo hFL g)
      have hint : e_pg ((primaryPointRep (pointRep WL) p).ρ g PL) =
          (primaryPointRep (pointRep W) p).ρ (gkRelHomeo hFL g).val (e_pg PL) :=
        Subtype.ext (geomPointEquiv_intertwines hFL W g PL.val)
      rw [AddEquiv.apply_symm_apply] at hint
      have hPL : (primaryPointRep (pointRep WL) p).ρ g PL = PL :=
        e_pg.injective (hint.trans (hfix.trans (e_pg.apply_symm_apply x.val).symm))
      exact congrArg Subtype.val hPL
    let Q : BasePoints WL := (basePointsEquivInvariants WL).symm ⟨PL.val, hPL_inv⟩
    have hsymm : (basePointsEquivInvariants WL Q).val = PL.val :=
      congrArg Subtype.val ((basePointsEquivInvariants WL).apply_symm_apply ⟨PL.val, hPL_inv⟩)
    have hQ_tors : Q ∈ AddCommGroup.torsion (BasePoints WL) := by
      obtain ⟨k, hk⟩ := mem_primaryPointModule_iff.mp PL.prop
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, ?_⟩
      apply (basePointsEquivInvariants WL).injective
      apply Subtype.ext
      rw [map_nsmul, map_zero]
      have hk' : p ^ k • (show GeometricPoints WL from PL.val) = 0 := hk
      change p ^ k • (basePointsEquivInvariants WL Q).val = 0
      rwa [hsymm]
    exact ⟨⟨Q, hQ_tors⟩, hsymm⟩
  choose toTors h_toTors using h_exists
  refine Finite.of_injective toTors fun x y h => ?_
  have hval : (e_pg.symm x.val).val = (e_pg.symm y.val).val :=
    (h_toTors x).symm.trans ((congrArg (fun q => (basePointsEquivInvariants WL q.val).val) h).trans
      (h_toTors y))
  exact Subtype.ext (e_pg.symm.injective (Subtype.ext hval))

private theorem pow_nsmul_eq_zero_imp_eq_zero {A : Type*} [AddCommGroup A]
    {p : ℕ} (hA : ∀ x : A, p • x = 0 → x = 0) :
    ∀ (k : ℕ) (x : A), (p ^ k) • x = 0 → x = 0
  | 0, x, hx => by simpa using hx
  | k + 1, x, hx => by
      rw [pow_succ', mul_nsmul] at hx
      exact hA x (pow_nsmul_eq_zero_imp_eq_zero hA k (p • x) hx)

private theorem subsingleton_primaryQuotientInvariants_of_pGroup {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hpg : IsPGroup p (letI := incAlg hFL; Gal(L / F)))
    (hWF : ∀ P : W.toAffine.Point, p • P = 0 → P = 0) :
    Subsingleton ((primaryPointRep (pointRep W) p).quotientToInvariants (GKrel F L)) := by
  let : Algebra F L := incAlg hFL
  have : IsGalois F L := galoisRel hFL
  let Q := GK F ⧸ GKrel F L
  have : Finite Q := Finite.of_equiv Gal(L / F) (galRelEquiv hFL).symm.toEquiv
  have hQ_pg : IsPGroup p Q := by
    rw [IsPGroup.iff_card] at hpg ⊢
    obtain ⟨n, hn⟩ := hpg
    exact ⟨n, (Nat.card_congr (galRelEquiv hFL).toEquiv).trans hn⟩
  let M := (primaryPointRep (pointRep W) p).quotientToInvariants (GKrel F L)
  have : Finite M := finite_primaryQuotientInvariants hFL W p
  let : MulAction Q M :=
    { smul := fun q x => M.ρ q x
      one_smul := fun x => by change M.ρ 1 x = x; rw [map_one]; rfl
      mul_smul := fun q₁ q₂ x => by change M.ρ (q₁ * q₂) x = M.ρ q₁ (M.ρ q₂ x); rw [map_mul]; rfl }
  have cEq_F : (W.toAffine ⁄ F) = W.toAffine := by ext <;> simp
  let e_baseF : BasePoints W ≃+ W.toAffine.Point := affineCurveEqPointEquiv cEq_F
  have hfix_zero (x : MulAction.fixedPoints Q M) : x = ⟨0, fun _ => map_zero _⟩ := by
    apply Subtype.ext
    have hx_all (g : GK F) : (primaryPointRep (pointRep W) p).ρ g x.val.val = x.val.val := by
      have hq : M.ρ (QuotientGroup.mk g) x.val = x.val := x.prop (QuotientGroup.mk g)
      exact congrArg Subtype.val hq
    have hinv : x.val.val.val ∈ (pointRep W).ρ.invariants :=
      fun g => congrArg Subtype.val (hx_all g)
    let P_B : BasePoints W := (basePointsEquivInvariants W).symm ⟨x.val.val.val, hinv⟩
    obtain ⟨k, hk⟩ := mem_primaryPointModule_iff.mp x.val.val.prop
    have hPB_pk : (p ^ k) • P_B = 0 := by
      apply (basePointsEquivInvariants W).injective
      apply Subtype.ext
      rw [map_nsmul, map_zero]
      have hsymm := (basePointsEquivInvariants W).apply_symm_apply ⟨x.val.val.val, hinv⟩
      have hk' : p ^ k • (show GeometricPoints W from x.val.val.val) = 0 := hk
      change p ^ k • (basePointsEquivInvariants W P_B).val = 0
      rwa [congrArg Subtype.val hsymm]
    have hPF_pk : (p ^ k) • e_baseF P_B = 0 := by
      rw [← map_nsmul, hPB_pk, map_zero]
    have hPF0 : e_baseF P_B = 0 :=
      pow_nsmul_eq_zero_imp_eq_zero hWF k (e_baseF P_B) hPF_pk
    have hPB0 : P_B = 0 := e_baseF.injective (hPF0.trans (map_zero e_baseF).symm)
    have hval0 : x.val.val.val = 0 := by
      have hsymm := congrArg Subtype.val
        ((basePointsEquivInvariants W).apply_symm_apply ⟨x.val.val.val, hinv⟩)
      change (basePointsEquivInvariants W P_B).val = x.val.val.val at hsymm
      rw [hPB0, map_zero] at hsymm
      exact hsymm.symm
    exact Subtype.ext (Subtype.ext hval0)
  have hfix_card : Nat.card (MulAction.fixedPoints Q M) = 1 := by
    let : Unique (MulAction.fixedPoints Q M) :=
      { default := ⟨0, fun _ => map_zero _⟩
        uniq := hfix_zero }
    exact Nat.card_unique
  have hmod := IsPGroup.card_modEq_card_fixedPoints hQ_pg M
  rw [hfix_card] at hmod
  have hM_pg : IsPGroup p (Multiplicative M) := fun x => by
    obtain ⟨k, hk⟩ := mem_primaryPointModule_iff.mp (Multiplicative.toAdd x).val.prop
    exact ⟨k, Multiplicative.toAdd.injective (Subtype.ext (Subtype.ext hk))⟩
  obtain ⟨n, hn_dvd⟩ := isPGroup_iff_card_dvd_pow.mp hM_pg
  change Nat.card M ∣ p ^ n at hn_dvd
  obtain ⟨k, _, hcard_eq⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hn_dvd
  have hcard1 : Nat.card M = 1 := by
    rcases k with _ | k
    · simpa using hcard_eq
    · exfalso
      have hp_dvd : p ∣ Nat.card M := hcard_eq ▸ dvd_mul_of_dvd_right dvd_rfl (p ^ k)
      have h01 : 0 ≡ 1 [MOD p] := (Nat.modEq_zero_iff_dvd.mpr hp_dvd).symm.trans hmod
      exact (Fact.out : p.Prime).not_dvd_one (Nat.modEq_zero_iff_dvd.mp h01.symm)
  exact (Nat.card_eq_one_iff_unique.mp hcard1).1

/-- **Unconditional finiteness of the `p`-primary Selmer restriction kernel** across any finite
Galois extension `L / F` of number fields. -/
theorem finite_primarySelmerRestrict_ker {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    Finite (primarySelmerRestrict hFL W p).ker := by
  let := incAlg hFL
  let A_p := primaryPointRep (pointRep W) p
  let hAp := primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W)
  have : Finite (A_p.quotientToInvariants (GKrel F L)) :=
    finite_primaryQuotientInvariants hFL W p
  have : Finite ((nativeRestriction A_p (GKrel F L)).hom.toLinearMap.toAddMonoidHom).ker :=
    finite_ker_nativeRestriction A_p hAp (GKrel F L) isOpen_GKrel
  let ι : (primarySelmerRestrict hFL W p).ker →
      ((nativeRestriction A_p (GKrel F L)).hom.toLinearMap.toAddMonoidHom).ker :=
    fun x => ⟨x.val.val, by
      have hx0 : primaryH1Restrict hFL W p x.val.val = 0 :=
        congrArg (fun u : primarySelmerGalInvariants hFL W p => u.val.val) x.prop
      exact (primaryH1RelEquiv hFL W p).symm.injective
        (hx0.trans (map_zero (primaryH1RelEquiv hFL W p).symm).symm)⟩
  refine Finite.of_injective ι fun x y h => ?_
  have hval : (ι x).val = (ι y).val := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext hval)

/-- **Injectivity of `p`-primary Selmer restriction** when `Gal(L / F)` is a `p`-group and
`W(F)[p] = 0`. -/
theorem primarySelmerRestrict_injective {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hpg : IsPGroup p (letI := incAlg hFL; Gal(L / F)))
    (hWF : ∀ P : W.toAffine.Point, p • P = 0 → P = 0) :
    Function.Injective (primarySelmerRestrict hFL W p) := by
  let := incAlg hFL
  let A_p := primaryPointRep (pointRep W) p
  let hAp := primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W)
  have : Subsingleton (A_p.quotientToInvariants (GKrel F L)) :=
    subsingleton_primaryQuotientInvariants_of_pGroup hFL W p hpg hWF
  have hinj := injective_nativeRestriction_of_subsingleton A_p hAp (GKrel F L)
  intro x y hxy
  have hval : primaryH1Restrict hFL W p x.val = primaryH1Restrict hFL W p y.val :=
    congrArg (fun u : primarySelmerGalInvariants hFL W p => u.val.val) hxy
  exact Subtype.ext (hinj ((primaryH1RelEquiv hFL W p).symm.injective hval))

/-- Places of `F` where a local control obstruction can occur for `p`-primary Selmer restriction
across `L / F`: finite places above `p`, finite places ramified in `L / F`, finite places where
the given Weierstrass equation `W` is not an integral good model (`¬ integralGoodModelAt W v`),
and (when `p = 2`) real archimedean places that complexify in `L`. -/
@[expose] def exceptionalControlPlace {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F) (p : ℕ) :
    Place F → Prop
  | Place.fin v₀ =>
      v₀.resPrime.val = p ∨
        (∃ w : FinPlace L, w.comap (inc hFL) = v₀ ∧ w.relE (inc hFL) ≠ 1) ∨
        ¬ integralGoodModelAt W (Place.fin v₀)
  | Place.inf v₀ =>
      p = 2 ∧ v₀.IsReal ∧
        ∃ w₀ : NumberField.InfinitePlace L,
          (Place.inf w₀).comap (inc hFL) = Place.inf v₀ ∧ w₀.IsComplex

/-- Only finitely many places of `F` are exceptional for `p`-primary Selmer control across `L / F`. -/
theorem finite_exceptionalControlPlaces {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F) [W.IsElliptic]
    (p : ℕ) :
    {v : Place F | exceptionalControlPlace hFL W p v}.Finite := by
  let S_p : Set (FinPlace F) := {v₀ | v₀.resPrime.val = p}
  let S_ram : Set (FinPlace F) :=
    FinPlace.comap (inc hFL) '' {w : FinPlace L | w.relE (inc hFL) ≠ 1}
  let S_bad : Set (FinPlace F) := {v₀ | ¬ integralGoodModelAt W (Place.fin v₀)}
  have hS_p : S_p.Finite := FinPlace.finite_resPrime F p
  have hS_ram : S_ram.Finite :=
    (Filter.eventually_cofinite.mp (FinPlace.eventually_relE (inc hFL))).image
      (FinPlace.comap (inc hFL))
  have hS_bad : S_bad.Finite :=
    Filter.eventually_cofinite.mp (integralGoodModelAt_eventually W)
  have h_fin : (Place.fin '' (S_p ∪ S_ram ∪ S_bad)).Finite :=
    ((hS_p.union hS_ram).union hS_bad).image Place.fin
  have h_inf : (Place.inf '' (Set.univ : Set (NumberField.InfinitePlace F))).Finite :=
    (Set.toFinite _).image Place.inf
  refine (h_fin.union h_inf).subset fun v hv => ?_
  cases v with
  | fin v₀ =>
      left
      refine ⟨v₀, ?_, rfl⟩
      rcases hv with hp | ⟨w, rfl, hw⟩ | hbad
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
      · exact Or.inr hbad
  | inf v₀ =>
      right
      exact ⟨v₀, trivial, rfl⟩

private theorem exists_pow_nsmul_eq_zero_of_pointPrimaryH1 {F : IntermediateField ℚ ℂ}
    [NumberField F] {W : WeierstrassCurve F} {p : ℕ} (x : pointPrimaryH1 F W p) :
    ∃ k : ℕ, (p ^ k) • x = 0 := by
  let A_p := primaryPointRep (pointRep W) p
  let hAp := primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W)
  obtain ⟨z, hz_lc, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison A_p hAp x).prop
  obtain ⟨k, hk⟩ := primaryPointMap_bounded p (fun g => z g) hz_lc
  refine ⟨k, ?_⟩
  apply (discreteH1Comparison A_p hAp).injective
  apply Subtype.ext
  have hmap_nsmul : (discreteH1Comparison A_p hAp ((p ^ k) • x)).val =
      (p ^ k) • (discreteH1Comparison A_p hAp x).val :=
    congrArg Subtype.val (map_nsmul (discreteH1Comparison A_p hAp) (p ^ k) x)
  rw [hmap_nsmul, ← hz, ← map_nsmul]
  have hz0 : (p ^ k) • z = 0 := by
    ext g
    exact hk g
  rw [hz0, map_zero]
  exact congrArg Subtype.val (discreteH1Comparison A_p hAp).map_zero |>.symm

/-- At every non-exceptional place `v` of `F`, any global `p`-primary cohomology class
`x ∈ pointPrimaryH1 F W p` whose restriction to `L` lies in `pointPrimarySelmer L (W.baseChange L) p`
has vanishing local image at `v`. -/
theorem placePointH1Map_eq_zero_of_not_exceptionalControlPlace {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    {x : pointPrimaryH1 F W p}
    (hx : letI := incAlg hFL;
      primaryH1Restrict hFL W p x ∈ pointPrimarySelmer L (W.baseChange L) p)
    {v : Place F} (hv : ¬ exceptionalControlPlace hFL W p v) :
    placePointH1Map F v W (nativeCoeffMap (primaryInclude (pointRep W) p) x) = 0 := by
  let : Algebra F L := incAlg hFL
  have : IsGalois F L := galoisRel hFL
  obtain ⟨w, hw⟩ := Place.comap_surjective (inc hFL) v
  let : NormedAlgebra v.Completion w.Completion := Place.mapAlgebra (inc hFL) hw
  have : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite (inc hFL) hw
  have : IsGalois v.Completion w.Completion := Place.mapAlgebra_isGalois hw
  let y := nativeCoeffMap (primaryInclude (pointRep W) p) x
  have hy_w : placePointH1Map L w (W.baseChange L) (fullH1Restrict hFL W y) = 0 := by
    rw [← primaryInclude_primaryH1Restrict]
    exact hx w
  have hyv_ker : placePointH1Map F v W y ∈
      ((nativeRestriction (absPointRep F v.Completion W)
        (localFixingHom (E₀ := v.Completion) (E₁ := w.Completion)).ker).hom.toLinearMap.toAddMonoidHom).ker :=
    nativeRestriction_localFixingHom_eq_zero_of_fullH1Restrict hFL W hw hy_w
  obtain ⟨k, hk⟩ := exists_pow_nsmul_eq_zero_of_pointPrimaryH1 x
  have hy_pk : (p ^ k) • placePointH1Map F v W y = 0 := by
    dsimp [y]
    rw [← map_nsmul, ← map_nsmul, hk, map_zero, map_zero]
  let eqv := Classical.choice (nonempty_localKerEquivH1 hFL W hw)
  let c := eqv ⟨placePointH1Map F v W y, hyv_ker⟩
  have hc_pk : (p ^ k) • c = 0 := by
    dsimp [c]
    rw [← map_nsmul]
    have hsub0 : (p ^ k) • (⟨placePointH1Map F v W y, hyv_ker⟩ :
        ((nativeRestriction (absPointRep F v.Completion W)
          (localFixingHom (E₀ := v.Completion) (E₁ := w.Completion)).ker).hom.toLinearMap.toAddMonoidHom).ker) = 0 :=
      Subtype.ext hy_pk
    rw [hsub0, map_zero]
  suffices hc0 : c = 0 by
    have hker0 := eqv.injective (hc0.trans (map_zero eqv).symm)
    exact congrArg Subtype.val hker0
  cases v with
  | fin v₀ =>
      cases w with
      | inf w₀ =>
          exact absurd hw (by simp [Place.comap])
      | fin w₀ =>
          have hw₀ : w₀.comap (inc hFL) = v₀ := Place.fin.inj hw
          have hp_ne : v₀.resPrime.val ≠ p := fun h => hv (Or.inl h)
          have he : w₀.relE (inc hFL) = 1 := by
            by_contra hne
            exact hv (Or.inr (Or.inl ⟨w₀, hw₀, hne⟩))
          have hgood : integralGoodModelAt W (Place.fin v₀) := by
            by_contra hbad
            exact hv (Or.inr (Or.inr hbad))
          exact unramifiedGoodReduction_localCompletionH1_primaryTorsion_eq_zero
            hw he W hgood hp_ne k c hc_pk
  | inf v₀ =>
      cases w with
      | fin w₀ =>
          exact absurd hw (by simp [Place.comap])
      | inf w₀ =>
          have hw_alg : (Place.inf w₀).comap (algebraMap F L) = Place.inf v₀ := hw
          rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hp_odd
          · have hcard1 :
                Nat.card Gal((Place.inf w₀).Completion / (Place.inf v₀).Completion) = 1 := by
              rw [← Nat.card_congr (Place.stabilizerEquiv hw_alg).toEquiv,
                Place.card_stabilizer, Place.Infinity.relDeg_inf hw_alg]
              split_ifs with hcond
              · exfalso
                exact hv ⟨rfl, hcond.1, w₀, hw, hcond.2⟩
              · rfl
            have : Subsingleton Gal((Place.inf w₀).Completion / (Place.inf v₀).Completion) :=
              (Nat.card_eq_one_iff_unique.mp hcard1).1
            exact (ModuleCat.isZero_iff_subsingleton.mp
              (isZero_groupCohomology_succ_of_subsingleton _ 0)).elim c 0
          · exact archimedean_localCompletionH1_odd_torsion_eq_zero
              hw_alg W (hp_odd.pow) c hc_pk

private def pullbackSelmerSubgroup {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F) (p : ℕ) :
    AddSubgroup (pointPrimaryH1 F W p) :=
  letI := incAlg hFL
  (pointPrimarySelmer L (W.baseChange L) p).comap (primaryH1Restrict hFL W p)

private theorem mem_pullbackSelmerSubgroup_iff {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F) (p : ℕ)
    {x : pointPrimaryH1 F W p} :
    x ∈ pullbackSelmerSubgroup hFL W p ↔
      (letI := incAlg hFL;
        primaryH1Restrict hFL W p x ∈ pointPrimarySelmer L (W.baseChange L) p) :=
  Iff.rfl

private theorem exists_finite_localPullbackObstruction {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (v : Place F) :
    ∃ (Q : Type) (_ : Finite Q) (φ : pullbackSelmerSubgroup hFL W p → Q),
      ∀ a b : pullbackSelmerSubgroup hFL W p,
        φ a = φ b ↔
          placePointH1Map F v W
            (nativeCoeffMap (primaryInclude (pointRep W) p) (a - b).val) = 0 := by
  let : Algebra F L := incAlg hFL
  have : IsGalois F L := galoisRel hFL
  obtain ⟨w, hw⟩ := Place.comap_surjective (inc hFL) v
  let := Place.mapAlgebra (inc hFL) hw
  have := Place.mapAlgebra_finite (inc hFL) hw
  have := Place.mapAlgebra_isGalois hw
  let U := pullbackSelmerSubgroup hFL W p
  let eqv := Classical.choice (nonempty_localKerEquivH1 hFL W hw)
  let fv : U →+ nativeH1 (absPointRep F v.Completion W) :=
    (((placePointH1Map F v W).hom.toLinearMap.comp
        (nativeCoeffMap (primaryInclude (pointRep W) p)).hom.toLinearMap).toAddMonoidHom).comp
      U.subtype
  have hfv_eval (u : U) :
      fv u = placePointH1Map F v W (nativeCoeffMap (primaryInclude (pointRep W) p) u.val) := rfl
  have hfv_mem (u : U) :
      fv u ∈
        ((nativeRestriction (absPointRep F v.Completion W)
          (localFixingHom (E₀ := v.Completion)
            (E₁ := w.Completion)).ker).hom.toLinearMap.toAddMonoidHom).ker := by
    rw [hfv_eval]
    apply nativeRestriction_localFixingHom_eq_zero_of_fullH1Restrict hFL W hw
    rw [← primaryInclude_primaryH1Restrict]
    have huL := (mem_pullbackSelmerSubgroup_iff hFL W p).mp u.prop
    exact mem_pointPrimarySelmer_iff.mp huL w
  let φ_hom : U →+ H1 (localCompletionPointRep hw W) :=
    eqv.toAddMonoidHom.comp (fv.codRestrict _ hfv_mem)
  have hφ_zero (u : U) :
      φ_hom u = 0 ↔
        placePointH1Map F v W (nativeCoeffMap (primaryInclude (pointRep W) p) u.val) = 0 := by
    constructor
    · intro h0
      have hinj := eqv.injective (h0.trans (map_zero eqv).symm)
      exact (hfv_eval u).symm.trans (congrArg Subtype.val hinj)
    · intro hu0
      have hsub0 : (⟨fv u, hfv_mem u⟩ :
          ((nativeRestriction (absPointRep F v.Completion W)
            (localFixingHom (E₀ := v.Completion)
              (E₁ := w.Completion)).ker).hom.toLinearMap.toAddMonoidHom).ker) = 0 :=
        Subtype.ext ((hfv_eval u).trans hu0)
      exact (congrArg eqv hsub0).trans (map_zero eqv)
  have hFin : Finite (H1 (localCompletionPointRep hw W)) := finite_localCompletionH1 hw W
  refine ⟨H1 (localCompletionPointRep hw W), hFin, fun u => φ_hom u, fun a b => ?_⟩
  rw [← sub_eq_zero, ← map_sub φ_hom a b]
  exact hφ_zero (a - b)

private theorem finite_pullbackSelmer_quotient {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    Finite (pullbackSelmerSubgroup hFL W p ⧸
      (pointPrimarySelmer F W p).comap (pullbackSelmerSubgroup hFL W p).subtype) := by
  let U := pullbackSelmerSubgroup hFL W p
  let S_F : AddSubgroup U := (pointPrimarySelmer F W p).comap U.subtype
  let S_exc : Finset (Place F) := (finite_exceptionalControlPlaces hFL W p).toFinset
  choose Q instFin φ hφ using fun v : S_exc =>
    exists_finite_localPullbackObstruction hFL W p v.val
  have (v : S_exc) : Finite (Q v) := instFin v
  have hSF_mem (u : U) :
      u ∈ S_F ↔
        ∀ v : Place F,
          placePointH1Map F v W (nativeCoeffMap (primaryInclude (pointRep W) p) u.val) = 0 :=
    AddSubgroup.mem_comap.trans mem_pointPrimarySelmer_iff
  have hrel_iff (a b : U) :
      (fun v : S_exc => φ v a) = (fun v : S_exc => φ v b) ↔ a - b ∈ S_F := by
    rw [funext_iff, hSF_mem]
    constructor
    · intro h v
      by_cases hv : exceptionalControlPlace hFL W p v
      · have hv_mem : v ∈ S_exc := (Set.Finite.mem_toFinset _).mpr hv
        exact (hφ ⟨v, hv_mem⟩ a b).mp (h ⟨v, hv_mem⟩)
      · exact placePointH1Map_eq_zero_of_not_exceptionalControlPlace hFL W p ((mem_pullbackSelmerSubgroup_iff hFL W p).mp (a - b).prop) hv
    · intro h v
      exact (hφ v a b).mpr (h v.val)
  have hker₂ : Setoid.ker (fun u : U => fun v : S_exc => φ v u) = QuotientAddGroup.leftRel S_F := by
    ext a b
    rw [Setoid.ker_def, hrel_iff, QuotientAddGroup.leftRel_apply]
    exact ⟨fun h => by convert S_F.neg_mem h using 1; abel,
      fun h => by convert S_F.neg_mem h using 1; abel⟩
  exact Finite.of_injective (Quotient.lift _ hker₂.ge)
    ((Setoid.lift_injective_iff_ker_eq_of_le hker₂.ge).mpr hker₂)

private def pullbackSelmerRestrict {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) :
    letI := incAlg hFL
    pullbackSelmerSubgroup hFL W p →+ primarySelmerGalInvariants hFL W p :=
  letI := incAlg hFL
  { toFun := fun u =>
      ⟨⟨primaryH1Restrict hFL W p u.val, (mem_pullbackSelmerSubgroup_iff hFL W p).mp u.prop⟩,
        fun σ => Subtype.ext <| by
          obtain ⟨g, rfl⟩ := restrictRel_surjective hFL σ
          rw [primarySelmerGalAct_coe_eq]
          exact primaryH1Restrict_conj_eq_self hFL W p g u.val⟩
    map_zero' := Subtype.ext (Subtype.ext (map_zero (primaryH1Restrict hFL W p)))
    map_add' := fun u₁ u₂ =>
      Subtype.ext (Subtype.ext (map_add (primaryH1Restrict hFL W p) u₁.val u₂.val)) }

private theorem primarySelmerRestrict_range_le_pullback {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (p : ℕ) :
    (primarySelmerRestrict hFL W p).range ≤ (pullbackSelmerRestrict hFL W p).range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x.val, (mem_pullbackSelmerSubgroup_iff hFL W p).mpr
    (primaryH1Restrict_mem_pointPrimarySelmer hFL W p x.prop)⟩,
    Subtype.ext (Subtype.ext rfl)⟩

private theorem finite_galInvariants_quotient_pullbackRange {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    Finite (primarySelmerGalInvariants hFL W p ⧸ (pullbackSelmerRestrict hFL W p).range) := by
  let : Algebra F L := incAlg hFL
  let A_p := primaryPointRep (pointRep W) p
  let hAp := primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W)
  have : Finite (A_p.quotientToInvariants (GKrel F L)) :=
    finite_primaryQuotientInvariants hFL W p
  have : Finite (nativeRestrictionInvariants A_p (GKrel F L) ⧸
      (nativeRestrictionToInvariants A_p hAp (GKrel F L)).range) :=
    finite_coker_nativeRestrictionToInvariants A_p hAp (GKrel F L) isOpen_GKrel
  let H₂ := (pullbackSelmerRestrict hFL W p).range
  let C_inv := nativeRestrictionInvariants A_p (GKrel F L) ⧸
      (nativeRestrictionToInvariants A_p hAp (GKrel F L)).range
  have h_toInv_mem (s : primarySelmerGalInvariants hFL W p) (g : GK F) :
      nativeConjMap A_p (GKrel F L) g (primaryH1RelEquiv hFL W p s.val.val) =
        primaryH1RelEquiv hFL W p s.val.val := by
    have hs_act : primarySelmerGalAct hFL W p (restrictRel hFL g) s.val = s.val :=
      s.prop (restrictRel hFL g)
    have hs : primaryH1Conj hFL W p g s.val.val = s.val.val := by
      rw [← primarySelmerGalAct_coe_eq hFL W p g s.val, hs_act]
    apply (primaryH1RelEquiv hFL W p).symm.injective
    change primaryH1Conj hFL W p g s.val.val =
      (primaryH1RelEquiv hFL W p).symm (primaryH1RelEquiv hFL W p s.val.val)
    rw [hs, AddEquiv.symm_apply_apply]
  let f_raw : primarySelmerGalInvariants hFL W p → C_inv := fun s =>
    QuotientAddGroup.mk ⟨primaryH1RelEquiv hFL W p s.val.val, h_toInv_mem s⟩
  have hf_sub (s₁ s₂ : primarySelmerGalInvariants hFL W p) :
      f_raw s₁ = f_raw s₂ ↔ s₁ - s₂ ∈ H₂ := by
    have hdiff : f_raw s₁ = f_raw s₂ ↔ f_raw (s₁ - s₂) = 0 := by
      dsimp [f_raw]
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
      have hsub_inv : (⟨primaryH1RelEquiv hFL W p s₁.val.val, h_toInv_mem s₁⟩ :
            nativeRestrictionInvariants A_p (GKrel F L)) -
          ⟨primaryH1RelEquiv hFL W p s₂.val.val, h_toInv_mem s₂⟩ =
        ⟨primaryH1RelEquiv hFL W p (s₁ - s₂).val.val, h_toInv_mem (s₁ - s₂)⟩ := by
        apply Subtype.ext
        exact (map_sub (primaryH1RelEquiv hFL W p) s₁.val.val s₂.val.val).symm
      rw [hsub_inv]
      rfl
    rw [hdiff]
    let t := s₁ - s₂
    dsimp [f_raw]
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨x, hx⟩
      have hx_val : nativeRestriction A_p (GKrel F L) x = primaryH1RelEquiv hFL W p t.val.val :=
        congrArg Subtype.val hx
      have hres_x : primaryH1Restrict hFL W p x = t.val.val := by
        dsimp [primaryH1Restrict]
        rw [hx_val, AddEquiv.symm_apply_apply]
      have hxU : x ∈ pullbackSelmerSubgroup hFL W p :=
        (mem_pullbackSelmerSubgroup_iff hFL W p).mpr (by rw [hres_x]; exact t.val.prop)
      exact ⟨⟨x, hxU⟩, Subtype.ext (Subtype.ext hres_x)⟩
    · rintro ⟨u, hu⟩
      have hu_val : primaryH1Restrict hFL W p u.val = t.val.val :=
        congrArg (fun z : primarySelmerGalInvariants hFL W p => z.val.val) hu
      refine ⟨u.val, Subtype.ext ?_⟩
      change nativeRestriction A_p (GKrel F L) u.val = primaryH1RelEquiv hFL W p t.val.val
      rw [← hu_val]
      dsimp [primaryH1Restrict]
      rw [AddEquiv.apply_symm_apply]
  have hker₁ : Setoid.ker f_raw = QuotientAddGroup.leftRel H₂ := by
    ext a b
    rw [Setoid.ker_def, hf_sub, QuotientAddGroup.leftRel_apply]
    exact ⟨fun h => by convert H₂.neg_mem h using 1; abel,
      fun h => by convert H₂.neg_mem h using 1; abel⟩
  exact Finite.of_injective (Quotient.lift f_raw hker₁.ge)
    ((Setoid.lift_injective_iff_ker_eq_of_le hker₁.ge).mpr hker₁)

private theorem finite_pullbackRange_quotient_selmerRange {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    Finite ((pullbackSelmerRestrict hFL W p).range ⧸
      ((primarySelmerRestrict hFL W p).range.comap
        (pullbackSelmerRestrict hFL W p).range.subtype)) := by
  let U := pullbackSelmerSubgroup hFL W p
  let S_F : AddSubgroup U := (pointPrimarySelmer F W p).comap U.subtype
  have : Finite (U ⧸ S_F) := finite_pullbackSelmer_quotient hFL W p
  let H₁ := (primarySelmerRestrict hFL W p).range
  let H₂ := (pullbackSelmerRestrict hFL W p).range
  let K₁ := H₁.comap H₂.subtype
  let r_to_H₂ : U →+ H₂ := (pullbackSelmerRestrict hFL W p).rangeRestrict
  have hsub : S_F ≤ K₁.comap r_to_H₂ := fun u hu =>
    ⟨⟨u.val, hu⟩, Subtype.ext (Subtype.ext rfl)⟩
  exact Finite.of_surjective
    (QuotientAddGroup.map S_F K₁ r_to_H₂ hsub)
    (QuotientAddGroup.map_surjective_of_surjective S_F K₁ r_to_H₂
      (QuotientAddGroup.mk_surjective.comp
        (pullbackSelmerRestrict hFL W p).rangeRestrict_surjective) hsub)

/-- **Unconditional finiteness of the `p`-primary Selmer restriction cokernel**
`primarySelmerGalInvariants hFL W p ⧸ (primarySelmerRestrict hFL W p).range` across any finite
Galois extension `L / F` of number fields. -/
theorem finite_primarySelmerRestrict_coker {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] :
    Finite (primarySelmerGalInvariants hFL W p ⧸ (primarySelmerRestrict hFL W p).range) := by
  have : Finite (primarySelmerGalInvariants hFL W p ⧸ (pullbackSelmerRestrict hFL W p).range) :=
    finite_galInvariants_quotient_pullbackRange hFL W p
  have : Finite ((pullbackSelmerRestrict hFL W p).range ⧸
      ((primarySelmerRestrict hFL W p).range.addSubgroupOf
        (pullbackSelmerRestrict hFL W p).range)) :=
    finite_pullbackRange_quotient_selmerRange hFL W p
  exact Finite.of_equiv _
    (AddSubgroup.quotientEquivProdOfLE
      (primarySelmerRestrict_range_le_pullback hFL W p)).symm

/-- **Exact `p`-primary Selmer control (bijectivity criterion)**:
when `Gal(L / F)` is a `p`-group, `W(F)[p] = 0`, and each exceptional place `v` of `F` has a
place `w` of `L` above it with vanishing `p`-primary torsion in
`H¹(Gal(w.Completion / v.Completion), W(w.Completion))`, the restriction map
`primarySelmerRestrict hFL W p` is an isomorphism. -/
theorem primarySelmerRestrict_bijective {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hpg : IsPGroup p (letI := incAlg hFL; Gal(L / F)))
    (hWF : ∀ P : W.toAffine.Point, p • P = 0 → P = 0)
    (hloc : ∀ v : Place F, exceptionalControlPlace hFL W p v →
      ∃ (w : Place L) (hw : w.comap (inc hFL) = v),
        ∀ (k : ℕ)
          (c : letI := incAlg hFL; letI := Place.mapAlgebra (inc hFL) hw;
            H1 (localCompletionPointRep hw W)),
          (p ^ k) • c = 0 → c = 0) :
    Function.Bijective (primarySelmerRestrict hFL W p) := by
  let : Algebra F L := incAlg hFL
  have : IsGalois F L := galoisRel hFL
  refine ⟨primarySelmerRestrict_injective hFL W p hpg hWF, fun s => ?_⟩
  let A_p := primaryPointRep (pointRep W) p
  let hAp := primaryPointRep_locallyConstant (pointRep W) p (locallyConstant_pointOrbit W)
  have : Subsingleton (A_p.quotientToInvariants (GKrel F L)) :=
    subsingleton_primaryQuotientInvariants_of_pGroup hFL W p hpg hWF
  have hsurj := surjective_nativeRestrictionToInvariants_of_subsingleton
    A_p hAp (GKrel F L) isOpen_GKrel
  have hs_inv (g : GK F) :
      nativeConjMap A_p (GKrel F L) g (primaryH1RelEquiv hFL W p s.val.val) =
        primaryH1RelEquiv hFL W p s.val.val := by
    have hs_act : primarySelmerGalAct hFL W p (restrictRel hFL g) s.val = s.val :=
      s.prop (restrictRel hFL g)
    have hs : primaryH1Conj hFL W p g s.val.val = s.val.val := by
      rw [← primarySelmerGalAct_coe_eq hFL W p g s.val, hs_act]
    apply (primaryH1RelEquiv hFL W p).symm.injective
    change primaryH1Conj hFL W p g s.val.val =
      (primaryH1RelEquiv hFL W p).symm (primaryH1RelEquiv hFL W p s.val.val)
    rw [hs, AddEquiv.symm_apply_apply]
  obtain ⟨x, hx⟩ := hsurj ⟨primaryH1RelEquiv hFL W p s.val.val, hs_inv⟩
  have hx_val : nativeRestriction A_p (GKrel F L) x = primaryH1RelEquiv hFL W p s.val.val :=
    congrArg Subtype.val hx
  have hres_x : primaryH1Restrict hFL W p x = s.val.val := by
    dsimp [primaryH1Restrict]
    rw [hx_val, AddEquiv.symm_apply_apply]
  have hx_L : primaryH1Restrict hFL W p x ∈ pointPrimarySelmer L (W.baseChange L) p := by
    rw [hres_x]
    exact s.val.prop
  have hx_F : x ∈ pointPrimarySelmer F W p := by
    intro v
    by_cases hv : exceptionalControlPlace hFL W p v
    · obtain ⟨w, hw, hvan⟩ := hloc v hv
      let := Place.mapAlgebra (inc hFL) hw
      have := Place.mapAlgebra_finite (inc hFL) hw
      have := Place.mapAlgebra_isGalois hw
      let y := nativeCoeffMap (primaryInclude (pointRep W) p) x
      have hy_w : placePointH1Map L w (W.baseChange L) (fullH1Restrict hFL W y) = 0 := by
        rw [← primaryInclude_primaryH1Restrict]
        exact hx_L w
      have hyv_ker :=
        nativeRestriction_localFixingHom_eq_zero_of_fullH1Restrict hFL W hw hy_w
      obtain ⟨k, hk⟩ := exists_pow_nsmul_eq_zero_of_pointPrimaryH1 x
      have hy_pk : (p ^ k) • placePointH1Map F v W y = 0 := by
        dsimp [y]
        rw [← map_nsmul, ← map_nsmul, hk, map_zero, map_zero]
      let eqv := Classical.choice (nonempty_localKerEquivH1 hFL W hw)
      let c := eqv ⟨placePointH1Map F v W y, hyv_ker⟩
      have hc_pk : (p ^ k) • c = 0 := by
        dsimp [c]
        rw [← map_nsmul]
        have hsub0 : (p ^ k) • (⟨placePointH1Map F v W y, hyv_ker⟩ :
            ((nativeRestriction (absPointRep F v.Completion W)
              (localFixingHom (E₀ := v.Completion) (E₁ := w.Completion)).ker).hom.toLinearMap.toAddMonoidHom).ker) = 0 :=
          Subtype.ext hy_pk
        rw [hsub0, map_zero]
      have hc0 := hvan k c hc_pk
      exact congrArg Subtype.val (eqv.injective (hc0.trans (map_zero eqv).symm))
    · exact placePointH1Map_eq_zero_of_not_exceptionalControlPlace hFL W p hx_L hv
  refine ⟨⟨x, hx_F⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hres_x

end PrimarySelmerControl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

end
