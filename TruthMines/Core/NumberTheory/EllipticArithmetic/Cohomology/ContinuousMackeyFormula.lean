/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousMackeyCosets
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeEquivariantUnitTransport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTransferTower

/-! The cohomological Mackey double-coset formula in every degree on
the existing native continuous cohomology groups. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

section Functoriality

variable {k G H : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
variable {A : Rep.{u} k G} {B : Rep.{u} k H}

private abbrev repNativeMap (φ : H →ₜ* G) (f : Rep.res φ A ⟶ B) (n : ℕ) :=
  ContinuousCohomology.map φ (discreteTopHom f) n

set_option backward.isDefEq.respectTransparency false in
private def tupleMapAddHom (φ : H →ₜ* G) :
    (Rep.res φ A ⟶ B) →+
      (equivariantTupleComplex A G ⟶ equivariantTupleComplex B H) where
  toFun := nativeContinuousTupleMap φ
  map_zero' := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    rw [nativeContinuousTupleMap_eval]
    rfl
  map_add' f g := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext c : 1
    apply Subtype.ext
    funext v
    change (((nativeContinuousTupleMap φ (f+g)).f n c :
      equivariantTupleSubmodule B H n).val v) =
      (((nativeContinuousTupleMap φ f).f n c :
        equivariantTupleSubmodule B H n).val v) +
      (((nativeContinuousTupleMap φ g).f n c :
        equivariantTupleSubmodule B H n).val v)
    rw [nativeContinuousTupleMap_eval, nativeContinuousTupleMap_eval,
      nativeContinuousTupleMap_eval]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem repNativeMap_sum {ι : Type u} (s : Finset ι) (φ : H →ₜ* G)
    (f : ι → (Rep.res φ A ⟶ B)) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep A)) :
    repNativeMap φ (∑ i ∈ s, f i) n x = ∑ i ∈ s, repNativeMap φ (f i) n x := by
  classical
  apply (nativeContinuousTupleCohomologyEquiv B n).injective
  rw [map_sum]
  simp only [repNativeMap, nativeContinuousTupleCohomologyEquiv_map]
  let F := homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n
  have hf := map_sum (tupleMapAddHom (A := A) (B := B) φ) f s
  change nativeContinuousTupleMap φ (∑ i ∈ s, f i) = ∑ i ∈ s, nativeContinuousTupleMap φ (f i) at hf
  rw [hf]
  change F.map (∑ i ∈ s, nativeContinuousTupleMap φ (f i)) _ = _
  rw [Functor.map_sum]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

variable {J : Type u} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [LocallyCompactSpace J] {D : Rep.{u} k J}

omit [LocallyCompactSpace G] [LocallyCompactSpace H] [LocallyCompactSpace J] in
set_option backward.isDefEq.respectTransparency false in
private theorem repNativeMap_comp (φ : H →ₜ* G) (ψ : J →ₜ* H)
    (f : Rep.res φ A ⟶ B) (g : Rep.res ψ B ⟶ D) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep A)) :
    repNativeMap ψ g n (repNativeMap φ f n x) =
      repNativeMap (φ.comp ψ) ((Rep.resFunctor ψ.toMonoidHom).map f ≫ g) n x := by
  have hm := ContinuousCohomology.map_comp φ ψ (discreteTopHom f) (discreteTopHom g) n
  have he : _root_.ContinuousCohomology.map (φ.comp ψ)
      ((TopRep.resFunctor ψ.toMonoidHom).map (discreteTopHom f) ≫ discreteTopHom g) n =
        repNativeMap (φ.comp ψ) ((Rep.resFunctor ψ.toMonoidHom).map f ≫ g) n := by
    apply nativeCohomologyMap_congr
    · rfl
    · intro a
      rfl
  exact congrArg (fun m => m x) (hm.symm.trans he)

end Functoriality

section Mackey

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [LocallyCompactSpace G]
variable (H : OpenSubgroup G) (K : Subgroup G) (A : Rep.{u} k G)
variable [CompactSpace K] [LocallyCompactSpace K]

local notation "C" => openCoinduced H (openSubgroupRestricted H A)
local notation "AK" => Rep.res K.subtype A
local notation "AH" => openSubgroupRestricted H A

/-- Restriction to the intersection after conjugating by a double-coset
representative, with its actual coefficient action. -/
abbrev continuousMackeyConjugationMap (ω : ContinuousDoubleCoset H K) (n : ℕ) :=
  ContinuousCohomology.map (mackeyConjugation H K ω)
    (discreteTopHom (mackeyCoefficient H K A ω)) n

abbrev continuousMackeyOrbitMap (ω : ContinuousDoubleCoset H K) (n : ℕ) :=
  ContinuousCohomology.map (continuousSubgroupInclusion K)
    (discreteTopHom (mackeyCoinducedMap H K A ω)) n

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Shapiro on the two subgroup levels is compatible with the actual
orbit coefficient map and conjugation. The inner conjugation on the
ambient group disappears by the simplex-prism theorem. -/
theorem continuousMackeyShapiro (ω : ContinuousDoubleCoset H K) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep C)) :
    continuousShapiroMap (mackeyIntersection H K ω)
        (openSubgroupRestricted (mackeyIntersection H K ω) AK) n
      (continuousMackeyOrbitMap H K A ω n x) =
      continuousMackeyConjugationMap H K A ω n
        (continuousShapiroMap H AH n x) := by
  let J := mackeyIntersection H K ω
  let t := mackeyRepresentative H K ω
  let E := openSubgroupRestricted J AK
  let φ := continuousSubgroupInclusion K
  let ψ := openSubgroupInclusion J
  let i := openSubgroupInclusion H
  let χ := mackeyConjugation H K ω
  let η := mackeyCoefficient H K A ω
  let p := mackeyCoinducedMap H K A ω
  let e := openCoinducedEvaluation J E
  let eH := openCoinducedEvaluation H AH
  let σ := continuousConjugation t
  let b : Rep.res σ.toMonoidHom C ⟶ C := innerConjugationCoefficient C t
  have h : repNativeMap ψ e n (repNativeMap φ p n x) =
      repNativeMap (φ.comp ψ) ((Rep.resFunctor ψ.toMonoidHom).map p ≫ e) n x :=
    repNativeMap_comp φ ψ p e n x
  have hH : repNativeMap χ η n (repNativeMap i eH n x) =
      repNativeMap (i.comp χ) ((Rep.resFunctor χ.toMonoidHom).map eH ≫ η) n x :=
    repNativeMap_comp i χ eH η n x
  let q : Rep.res (i.comp χ).toMonoidHom C ⟶ E := (Rep.resFunctor χ.toMonoidHom).map eH ≫ η
  have he : repNativeMap (φ.comp ψ) ((Rep.resFunctor ψ.toMonoidHom).map p ≫ e) n =
      repNativeMap (A := C) (B := E) (σ.comp (i.comp χ)) ((Rep.resFunctor (i.comp χ).toMonoidHom).map b ≫ q) n := by
    apply nativeCohomologyMap_congr
    · ext s
      change (s.val : G) = t*((mackeyConjugation H K ω s : H) : G)*t⁻¹
      rw [mackeyConjugation_val]
      simp [t,mul_assoc]
    · intro a
      change A.ρ t (a.val (t⁻¹*(1 : G))) = A.ρ t (a.val (1*t⁻¹))
      rw [mul_one,one_mul]
  have hi : repNativeMap σ b n x = x := nativeContinuousInnerConjugation C t n x
  have hσ := repNativeMap_comp σ (i.comp χ) b q n x
  change repNativeMap ψ e n (repNativeMap φ p n x) =
    repNativeMap χ η n (repNativeMap i eH n x)
  exact h.trans ((congrArg (fun m => m x) he).trans
    (hσ.symm.trans ((congrArg (fun y => repNativeMap (i.comp χ) q n y) hi).trans hH.symm)))

private abbrev orbitTrace (ω : ContinuousDoubleCoset H K) :
    Rep.res K.subtype C ⟶ AK :=
  mackeyCoinducedMap H K A ω ≫ openCoinducedTrace (mackeyIntersection H K ω) AK

omit [TopologicalSpace k] [DiscreteTopology k] [LocallyCompactSpace G] in
set_option backward.isDefEq.respectTransparency false in
private theorem mackeyTrace_restriction :
    (Rep.resFunctor (continuousSubgroupInclusion K).toMonoidHom).map
        (openCoinducedTrace H A) =
      ∑ ω : ContinuousDoubleCoset H K, orbitTrace H K A ω := by
  ext a
  rw [Rep.sum_hom]
  change (openCoinducedTrace H A).hom a = _
  exact (mackeyTrace_apply H K A a).trans
    (Representation.IntertwiningMap.sum_apply _ _ Finset.univ
      (fun ω => (orbitTrace H K A ω).hom) a).symm

set_option backward.isDefEq.respectTransparency false in
/-- The native Mackey double-coset formula, for arbitrary degree and
every discrete coefficient representation, with an open source subgroup
and a compact, locally compact target subgroup. -/
theorem continuousCorestriction_mackey (n : ℕ)
    (x : continuousCohomology n (discreteTopRep AH)) :
    nativeSubgroupRestriction A K n (continuousCorestriction H A n x) =
      ∑ ω : ContinuousDoubleCoset H K,
        continuousCorestriction (mackeyIntersection H K ω) AK n
          (continuousMackeyConjugationMap H K A ω n x) := by
  let y := (continuousShapiroEquiv H AH n).symm x
  have hxy : continuousShapiroMap H AH n y = x :=
    (continuousShapiroEquiv H AH n).apply_symm_apply x
  have hc : nativeSubgroupRestriction A K n
      (continuousCoinducedTraceMap H A n y) =
        repNativeMap (continuousSubgroupInclusion K)
          ((Rep.resFunctor (continuousSubgroupInclusion K).toMonoidHom).map
            (openCoinducedTrace H A)) n y := by
    let φ := ContinuousMonoidHom.id G
    let ψ := continuousSubgroupInclusion K
    let f : Rep.res φ.toMonoidHom C ⟶ A := openCoinducedTrace H A
    let g : Rep.res ψ.toMonoidHom A ⟶ AK := 𝟙 _
    have hh := repNativeMap_comp φ ψ f g n y
    have he : repNativeMap (φ.comp ψ) ((Rep.resFunctor ψ.toMonoidHom).map f ≫ g) n =
        repNativeMap ψ ((Rep.resFunctor ψ.toMonoidHom).map f) n := by
      apply nativeCohomologyMap_congr
      · rfl
      · intro a
        rfl
    exact hh.trans (congrArg (fun m => m y) he)
  change nativeSubgroupRestriction A K n (continuousCoinducedTraceMap H A n y) = _
  rw [hc,mackeyTrace_restriction,repNativeMap_sum]
  apply Finset.sum_congr rfl
  intro ω _
  let J := mackeyIntersection H K ω
  let B := openSubgroupRestricted J AK
  have h : repNativeMap (continuousSubgroupInclusion K) (orbitTrace H K A ω) n y =
      continuousCoinducedTraceMap J AK n (continuousMackeyOrbitMap H K A ω n y) := by
    let φ := continuousSubgroupInclusion K
    let ψ := ContinuousMonoidHom.id K
    let f := mackeyCoinducedMap H K A ω
    let g := openCoinducedTrace J AK
    have hh := repNativeMap_comp φ ψ f g n y
    have he : repNativeMap (φ.comp ψ) ((Rep.resFunctor ψ.toMonoidHom).map f ≫ g) n =
        repNativeMap φ (orbitTrace H K A ω) n := by
      apply nativeCohomologyMap_congr
      · rfl
      · intro a
        rfl
    exact (hh.trans (congrArg (fun m => m y) he)).symm
  have hh := continuousMackeyShapiro H K A ω n y
  rw [hxy] at hh
  have hy : (continuousShapiroEquiv J B n).symm
      (continuousMackeyConjugationMap H K A ω n x) = continuousMackeyOrbitMap H K A ω n y :=
    (continuousShapiroEquiv J B n).symm_apply_eq.mpr hh.symm
  change repNativeMap (continuousSubgroupInclusion K) (orbitTrace H K A ω) n y =
    continuousCoinducedTraceMap J AK n ((continuousShapiroEquiv J B n).symm
      (continuousMackeyConjugationMap H K A ω n x))
  rw [h,hy]

end Mackey

section ClosedTarget

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [LocallyCompactSpace G]
variable (H : OpenSubgroup G) (K : Subgroup G) (A : Rep.{u} k G)

/-- The standard full closed/open-subgroup scope of NSW Proposition 1.5.6. -/
theorem continuousCorestriction_mackey_closed (hK : IsClosed (K : Set G)) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (openSubgroupRestricted H A))) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    letI : LocallyCompactSpace K := hK.locallyCompactSpace
    nativeSubgroupRestriction A K n (continuousCorestriction H A n x) =
      ∑ ω : ContinuousDoubleCoset H K,
        continuousCorestriction (mackeyIntersection H K ω) (Rep.res K.subtype A) n
          (continuousMackeyConjugationMap H K A ω n x) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : LocallyCompactSpace K := hK.locallyCompactSpace
  exact continuousCorestriction_mackey H K A n x

end ClosedTarget


section Naturality

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [LocallyCompactSpace G]
variable (S : OpenSubgroup G) {A B : Rep.{u} k S}

set_option backward.isDefEq.respectTransparency false in
/-- Continuous Shapiro is natural in the actual coefficient morphism. -/
theorem continuousShapiro_natural (f : A ⟶ B) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (openCoinduced S A))) :
    continuousShapiroMap S B n
      (ContinuousCohomology.map (ContinuousMonoidHom.id G)
        (discreteTopHom (Rep.coindMap S.toSubgroup.subtype f)) n x) =
      ContinuousCohomology.map (ContinuousMonoidHom.id S) (discreteTopHom f) n
        (continuousShapiroMap S A n x) := by
  let φ := openSubgroupInclusion S
  let i := ContinuousMonoidHom.id G
  let j := ContinuousMonoidHom.id S
  let p := Rep.coindMap S.toSubgroup.subtype f
  let ea := openCoinducedEvaluation S A
  let eb := openCoinducedEvaluation S B
  have h₁ := repNativeMap_comp i φ p eb n x
  have h₂ := repNativeMap_comp φ j ea f n x
  have he : repNativeMap (i.comp φ) ((Rep.resFunctor φ.toMonoidHom).map p ≫ eb) n =
      repNativeMap (φ.comp j) ((Rep.resFunctor j.toMonoidHom).map ea ≫ f) n := by
    apply nativeCohomologyMap_congr
    · rfl
    · intro a
      rfl
  exact h₁.trans ((congrArg (fun m => m x) he).trans h₂.symm)

end Naturality

section TransferNaturality

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [LocallyCompactSpace G]
variable (S : OpenSubgroup G) {A B : Rep.{u} k G}

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Native corestriction commutes with arbitrary coefficient morphisms. -/
theorem continuousCorestriction_natural (f : A ⟶ B) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (openSubgroupRestricted S A))) :
    continuousCorestriction S B n
      (ContinuousCohomology.map (ContinuousMonoidHom.id S)
        (discreteTopHom ((Rep.resFunctor S.toSubgroup.subtype).map f)) n x) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) (discreteTopHom f) n
        (continuousCorestriction S A n x) := by
  let AS := openSubgroupRestricted S A
  let BS := openSubgroupRestricted S B
  let y := (continuousShapiroEquiv S AS n).symm x
  let i := ContinuousMonoidHom.id G
  let j := ContinuousMonoidHom.id S
  let q := (Rep.resFunctor S.toSubgroup.subtype).map f
  let p := Rep.coindMap S.toSubgroup.subtype q
  let tA := openCoinducedTrace S A
  let tB := openCoinducedTrace S B
  have hx : continuousShapiroMap S AS n y = x :=
    (continuousShapiroEquiv S AS n).apply_symm_apply x
  have hn := continuousShapiro_natural S q n y
  rw [hx] at hn
  have hy : (continuousShapiroEquiv S BS n).symm (repNativeMap j q n x) =
      repNativeMap i p n y := (continuousShapiroEquiv S BS n).symm_apply_eq.mpr hn.symm
  change repNativeMap i tB n ((continuousShapiroEquiv S BS n).symm
    (repNativeMap j q n x)) = repNativeMap i f n (repNativeMap i tA n y)
  rw [hy]
  have h₁ := repNativeMap_comp i i p tB n y
  have h₂ := repNativeMap_comp i i tA f n y
  have he : repNativeMap (i.comp i) ((Rep.resFunctor i.toMonoidHom).map p ≫ tB) n =
      repNativeMap (i.comp i) ((Rep.resFunctor i.toMonoidHom).map tA ≫ f) n := by
    apply nativeCohomologyMap_congr
    · rfl
    · intro a
      exact openCoinducedTrace_natural S A f a
  exact h₁.trans ((congrArg (fun m => m y) he).trans h₂.symm)

end TransferNaturality

section Tower

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [LocallyCompactSpace G]
variable (T S : OpenSubgroup G) (A : Rep.{u} k G)
local notation "AT" => openSubgroupRestricted T A
local notation "AS" => openSubgroupRestricted S A
local notation "J" => relativeOpenSubgroup T S
local notation "AJ" => openSubgroupRestricted J AS
local notation "C" => openCoinduced T AT
local notation "CB" => openCoinduced J AJ
local notation "D" => openCoinduced S CB

/-- Restriction along the canonical identification of T as a subgroup
of S with T as a subgroup of G (when T ≤ S). -/
abbrev continuousTowerRestriction (n : ℕ) :=
  ContinuousCohomology.map (relativeOpenSubgroupInto T S)
    (discreteTopHom (X := AT) (Y := AJ) (𝟙 AJ)) n

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Shapiro for a nested pair of subgroups is evaluation at the same
identity after the actual coinduced tower map. -/
theorem continuousTowerShapiro (n : ℕ)
    (x : continuousCohomology n (discreteTopRep C)) :
    continuousShapiroMap J AJ n
      (continuousShapiroMap S CB n
        (ContinuousCohomology.map (ContinuousMonoidHom.id G)
          (discreteTopHom (coinducedTowerMap T S A)) n x)) =
      continuousTowerRestriction T S A n (continuousShapiroMap T AT n x) := by
  let i := ContinuousMonoidHom.id G
  let φ := openSubgroupInclusion S
  let ψ := openSubgroupInclusion J
  let ι := openSubgroupInclusion T
  let θ := relativeOpenSubgroupInto T S
  let e := openCoinducedEvaluation S CB
  let e' := openCoinducedEvaluation J AJ
  let eT := openCoinducedEvaluation T AT
  let f := coinducedTowerMap T S A
  let g : Rep.res θ.toMonoidHom AT ⟶ AJ := 𝟙 AJ
  let p : Rep.res (i.comp φ).toMonoidHom C ⟶ CB :=
    (Rep.resFunctor φ.toMonoidHom).map f ≫ e
  have h₁ := repNativeMap_comp i φ f e n x
  have h₂ := repNativeMap_comp (i.comp φ) ψ p e' n x
  have h₃ := repNativeMap_comp ι θ eT g n x
  have he : repNativeMap ((i.comp φ).comp ψ) ((Rep.resFunctor ψ.toMonoidHom).map p ≫ e') n =
      repNativeMap (A := C) (B := AJ) (ι.comp θ)
        ((Rep.resFunctor θ.toMonoidHom).map eT ≫ g) n := by
    apply nativeCohomologyMap_congr
    · ext j
      rfl
    · intro a
      change a.val ((1 : G)*1) = a.val 1
      rw [one_mul]
  change repNativeMap ψ e' n (repNativeMap φ e n (repNativeMap i f n x)) =
    repNativeMap θ g n (repNativeMap ι eT n x)
  exact (congrArg (fun z => repNativeMap ψ e' n z) h₁).trans
    (h₂.trans ((congrArg (fun m => m x) he).trans h₃.symm))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Corestriction is transitive for the actual nested open subgroups.
The restriction in the formula only identifies the two presentations
of the smallest subgroup. -/
theorem continuousCorestriction_transitive (h : T ≤ S) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep AT)) :
    continuousCorestriction S A n
      (continuousCorestriction J AS n (continuousTowerRestriction T S A n x)) =
      continuousCorestriction T A n x := by
  let y := (continuousShapiroEquiv T AT n).symm x
  let i := ContinuousMonoidHom.id G
  let f := coinducedTowerMap T S A
  let g := Rep.coindMap S.toSubgroup.subtype (openCoinducedTrace J AS)
  let z := repNativeMap i f n y
  let w := continuousShapiroMap S CB n z
  have hx : continuousShapiroMap T AT n y = x :=
    (continuousShapiroEquiv T AT n).apply_symm_apply x
  have hw := continuousTowerShapiro T S A n y
  rw [hx] at hw
  have hw' : (continuousShapiroEquiv J AJ n).symm
      (continuousTowerRestriction T S A n x) = w :=
    (continuousShapiroEquiv J AJ n).symm_apply_eq.mpr hw.symm
  have hnat := continuousShapiro_natural S (openCoinducedTrace J AS) n z
  have hz : (continuousShapiroEquiv S AS n).symm
      (continuousCoinducedTraceMap J AS n w) = repNativeMap i g n z :=
    (continuousShapiroEquiv S AS n).symm_apply_eq.mpr hnat.symm
  change continuousCoinducedTraceMap S A n ((continuousShapiroEquiv S AS n).symm
      (continuousCoinducedTraceMap J AS n ((continuousShapiroEquiv J AJ n).symm
        (continuousTowerRestriction T S A n x)))) = continuousCoinducedTraceMap T A n y
  rw [hw',hz]
  let p := openCoinducedTrace S A
  let f' : Rep.res (i.comp i).toMonoidHom C ⟶ openCoinduced S AS :=
    (Rep.resFunctor i.toMonoidHom).map f ≫ g
  have h₁ := repNativeMap_comp i i f g n y
  have h₂ := repNativeMap_comp (i.comp i) i f' p n y
  have he : repNativeMap ((i.comp i).comp i) ((Rep.resFunctor i.toMonoidHom).map f' ≫ p) n =
      continuousCoinducedTraceMap T A n := by
    apply nativeCohomologyMap_congr
    · rfl
    · intro a
      exact (coinducedTowerTrace T S A h a).symm
  exact (congrArg (fun b => continuousCoinducedTraceMap S A n b) h₁).trans
    (h₂.trans (congrArg (fun m => m y) he))

end Tower

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
