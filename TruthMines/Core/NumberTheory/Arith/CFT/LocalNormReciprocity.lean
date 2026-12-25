/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.CFT.BaseChange
public import TruthMines.Core.NumberTheory.Arith.CFT.FieldLocal
public import TruthMines.Core.NumberTheory.Arith.CFT.NormCharacter
public import TruthMines.Core.NumberTheory.Arith.Local.Place
import TruthMines.Core.NumberTheory.Arith.CFT.Lower
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Local norm compatibility from native class field theory

The reciprocity consequences in this shared arithmetic layer use the
existing `CFT.Reciprocity` interface; clients supply the already-proved class
field theorem without importing an application package into Arith.
The local norm group for the kernel extension of a finite-order Galois
character is the kernel of its true local Hecke component. Globalization
of prescribed open local Galois subgroups and characters uses the closed
embedding into the absolute global Galois group. This gives the local
scalar norm-compositum principle for arbitrary finite p-adic fields in
the chosen algebraic closure, including ramification and overlapping
extensions. No separate class-field reciprocity oracle is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 400000

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open NumberField Place Local IntermediateField
open scoped Topology

namespace TruthMines.Core.NumberTheory.Arith.CFT

namespace LocalNormCompatibility


variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

theorem component_ker_index [CFT.Reciprocity] (χ : GalChar K) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    (χ.hecke.component (fin (finPlace K ι))).ker.index =
      (finPlace χ.H ι).place.relDeg (inc χ.le_H) := by
  let ψ := χ.hecke
  let v := fin (finPlace K ι)
  let D := decompAt K ι
  have hm := (χ.match_hecke.localInfo ι).decomposition
  have hr : Set.range (fun g : localGal K ι => χ (resK K ι g)) =
      (fun u : qbarˣ => (u : qbar)) '' ((D.map χ.toUnits : Subgroup _) : Set _) := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨χ.toUnits (resK K ι g),⟨resK K ι g,⟨g,rfl⟩,rfl⟩,rfl⟩
    · rintro ⟨u,⟨g,⟨a,rfl⟩,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
  let f := (ψ.component v).toUnits
  have hfr : Set.range (ψ.component v) =
      (fun u : qbarˣ => (u : qbar)) '' (f.range : Set _) := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨f g,⟨g,rfl⟩,rfl⟩
    · rintro ⟨u,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
  have he : D.map χ.toUnits = f.range := by
    apply SetLike.coe_injective
    apply Set.image_injective.mpr Units.val_injective
    exact hr.symm.trans (hm.trans hfr)
  change (ψ.component v).ker.index = _
  rw [← Char.ker_toUnits,Subgroup.index_ker,← he,← Subgroup.relIndex_ker,
    Char.ker_toUnits,← χ.GKrel_H,relIndex_GKrel_decompAt χ.le_H ι]

/-- The actual finite-place norm group of the kernel field equals the
kernel of the corresponding local Hecke character, including ramification. -/
theorem component_ker_eq_norm [CFT.Reciprocity] (χ : GalChar K) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    (χ.hecke.component (fin (finPlace K ι))).ker =
      (normMap (inc_over χ.le_H ι)).range := by
  let ψ := χ.hecke
  let N := (normMap (inc_over χ.le_H ι)).range
  let C := (ψ.component (fin (finPlace K ι))).ker
  have hle : N ≤ C := by
    rintro _ ⟨x,rfl⟩
    change ψ.component (fin (finPlace K ι)) (normMap (inc_over χ.le_H ι) x) = 1
    rw [Hecke.component_apply,← Idele.normMap_single (inc_over χ.le_H ι)]
    exact (χ.match_hecke.trivial_norm χ.le_H χ.GKrel_H.le) ⟨_,rfl⟩
  have hN : N.index = (finPlace χ.H ι).place.relDeg (inc χ.le_H) :=
    (NormBound.assemblyStep K χ.H).localIndex _ _ (inc_over χ.le_H ι)
  have hC : C.index = (finPlace χ.H ι).place.relDeg (inc χ.le_H) :=
    component_ker_index χ ι
  have hN0 : N.index ≠ 0 := by rw [hN]; exact (Place.relDeg_pos (inc χ.le_H) (finPlace χ.H ι).place).ne'
  let : N.FiniteIndex := ⟨hN0⟩
  by_contra hne
  have hlt : N < C := lt_of_le_of_ne hle (Ne.symm hne)
  have hl := Subgroup.index_strictAnti hlt
  rw [hN,hC] at hl
  exact (lt_irrefl _ hl)

/-- Local norm reciprocity under arbitrary number-field base change. The
upper kernel field is the actual compositum and every finite place is allowed. -/
theorem local_norm_baseChange_iff [CFT.Reciprocity] (χ : GalChar K) (h : K ≤ L)
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (x : (fin (finPlace L ι)).Completionˣ) :
    x ∈ (normMap (inc_over (χ.baseChange h).le_H ι)).range ↔
      normMap (inc_over h ι) x ∈ (normMap (inc_over χ.le_H ι)).range := by
  rw [← component_ker_eq_norm (χ.baseChange h) ι,← component_ker_eq_norm χ ι,
    Char.mem_ker,Char.mem_ker,GalChar.hecke_baseChange,
    Hecke.component_baseChange _ (inc_over h ι)]

end LocalNormCompatibility

namespace LocalCharacterGlobalization

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

private theorem exists_openNormal_comap_le (N : Subgroup (GQp p))
    (hN : IsOpen (N : Set (GQp p))) :
    ∃ V : OpenNormalSubgroup GQ, V.toSubgroup.comap (resQ ι) ≤ N := by
  obtain ⟨O,hO,hpre⟩ := (isClosedEmbedding_resQ ι).isInducing.isOpen_iff.mp hN
  have h1 : (1:GQ) ∈ O := by
    have hn : (1:GQp p) ∈ (resQ ι) ⁻¹' O := hpre.symm ▸ N.one_mem
    simpa using hn
  obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  refine ⟨V,?_⟩
  intro g hg
  have hg' : g ∈ (resQ ι) ⁻¹' O := hV hg
  change g ∈ (N : Set (GQp p))
  rwa [← hpre]

private theorem comap_sup_embedding (H : Subgroup (GQp p))
    (V : Subgroup GQ) [V.Normal] (hV : V.comap (resQ ι) ≤ H) :
    (H.map (resQ ι) ⊔ V).comap (resQ ι) = H := by
  ext g
  constructor
  · intro hg
    change resQ ι g ∈ H.map (resQ ι) ⊔ V at hg
    obtain ⟨a,ha,b,hb,he⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    obtain ⟨x,hx,hax⟩ := ha
    have hb' : resQ ι (x⁻¹*g) = b := by
      rw [map_mul,map_inv,hax,← he]
      group
    have hmem : x⁻¹*g ∈ H := hV (by change resQ ι (x⁻¹*g) ∈ V; rwa [hb'])
    simpa using H.mul_mem hx hmem
  · intro hg
    exact Subgroup.mem_sup_left ⟨g,hg,rfl⟩

/-- Every finite-order character on an open local Galois subgroup extends
to a number field having that very local subgroup at the specified place.
The construction uses an open normal neighborhood in the absolute global
group, not an approximation of polynomials. -/
theorem exists_globalCharacter (H : Subgroup (GQp p))
    (hH : IsOpen (H : Set (GQp p))) (φ : H →* qbar)
    (hφ : IsOpen (φ.ker : Set H)) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∃ χ : GalChar K,
      ∃ h : localGal K ι = H,
        ∀ g : H, χ (resK K ι ⟨g.val,h.symm ▸ g.property⟩) = φ g := by
  let N := φ.ker.map H.subtype
  have hNo : IsOpen (N : Set (GQp p)) :=
    hH.isOpenMap_subtype_val _ hφ
  have hNH : N ≤ H := by
    rintro _ ⟨g,_,rfl⟩
    exact g.property
  obtain ⟨V,hV⟩ := exists_openNormal_comap_le ι N hNo
  let U := H.map (resQ ι) ⊔ V.toSubgroup
  have hUo : IsOpen (U : Set GQ) := Subgroup.isOpen_mono le_sup_right V.isOpen
  have hpre : U.comap (resQ ι) = H :=
    comap_sup_embedding ι H V.toSubgroup (hV.trans hNH)
  obtain ⟨K,hK,hKu⟩ := exists_GK_eq U hUo
  have hloc : localGal K ι = H := by rw [localGal,hKu,hpre]
  let q := QuotientGroup.mk' V.toSubgroup
  let f : H →* GQ ⧸ V.toSubgroup := q.comp ((resQ ι).comp H.subtype)
  have hker : f.ker ≤ φ.ker := by
    intro g hg
    have h : resQ ι g.val ∈ V.toSubgroup := by
      change q (resQ ι g.val) = 1 at hg
      exact (QuotientGroup.eq_one_iff _).mp hg
    obtain ⟨a,ha,hea⟩ := hV h
    exact (Subtype.ext hea : a = g) ▸ ha
  let ψ : f.range →* qbar := (QuotientGroup.lift f.ker φ hker).comp
    (QuotientGroup.quotientKerEquivRange f).symm.toMonoidHom
  have hψ (g : H) : ψ ⟨f g,⟨g,rfl⟩⟩ = φ g := by
    have h : QuotientGroup.quotientKerEquivRange f (QuotientGroup.mk g) =
        (⟨f g,⟨g,rfl⟩⟩ : f.range) := rfl
    change QuotientGroup.lift f.ker φ hker
      ((QuotientGroup.quotientKerEquivRange f).symm ⟨f g,⟨g,rfl⟩⟩) = _
    rw [← h,MulEquiv.symm_apply_apply]
    rfl
  have hm (g : GK K) : q g.val ∈ f.range := by
    have hg : g.val ∈ U := hKu ▸ g.property
    obtain ⟨a,ha,b,hb,he⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    obtain ⟨x,hx,rfl⟩ := ha
    refine ⟨⟨x,hx⟩,?_⟩
    change q (resQ ι x) = q g.val
    rw [← he,map_mul,show q b = 1 from (QuotientGroup.eq_one_iff _).mpr hb,mul_one]
  let m : GK K →* f.range :=
    (q.comp (GK K).subtype).codRestrict f.range hm
  let χ₀ := ψ.comp m
  have hχopen : IsOpen (χ₀.ker : Set (GK K)) := by
    have hVo : IsOpen ((V.toSubgroup.comap (GK K).subtype : Subgroup _) : Set (GK K)) :=
      V.isOpen.preimage continuous_subtype_val
    apply Subgroup.isOpen_mono _ hVo
    intro g hg
    have hq : q g.val = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    change ψ (m g) = 1
    have hm : m g = 1 := Subtype.ext hq
    rw [hm,map_one]
  let χ : GalChar K := ⟨χ₀,hχopen⟩
  refine ⟨K,hK,χ,hloc,?_⟩
  intro g
  exact hψ g


theorem exists_numberField_realization
    (P : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] P] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ localField K ι = P := by
  let H := P.fixingSubgroup
  have hH : IsOpen (H : Set (GQp p)) := IntermediateField.fixingSubgroup_isOpen P
  let φ : H →* qbar := 1
  have hφ : IsOpen (φ.ker : Set H) := by simp [φ]
  obtain ⟨K,hK,χ,hloc,hχ⟩ := exists_globalCharacter ι H hH φ hφ
  exact ⟨K,hK,by rw [← fixedField_localGal,hloc,InfiniteGalois.fixedField_fixingSubgroup]⟩

private def cyclicFaithfulChar (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    G →* qbar := by
  let : NeZero (Nat.card G) := ⟨Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩⟩
  let ζ := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (↥qbar) (Nat.card G)).choose
  have hζ : IsPrimitiveRoot ζ (Nat.card G) :=
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (↥qbar) (Nat.card G)).choose_spec
  let e : G ≃* rootsOfUnity (Nat.card G) (↥qbar) :=
    mulEquivOfCyclicCardEq hζ.card_rootsOfUnity.symm
  exact (Units.coeHom (↥qbar)).comp ((rootsOfUnity (Nat.card G) (↥qbar)).subtype.comp e.toMonoidHom)

private theorem cyclicFaithfulChar_injective (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Function.Injective (cyclicFaithfulChar G) := by
  unfold cyclicFaithfulChar
  let : NeZero (Nat.card G) := ⟨Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩⟩
  let ζ := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (↥qbar) (Nat.card G)).choose
  have hζ : IsPrimitiveRoot ζ (Nat.card G) :=
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot (↥qbar) (Nat.card G)).choose_spec
  let e : G ≃* rootsOfUnity (Nat.card G) (↥qbar) :=
    mulEquivOfCyclicCardEq hζ.card_rootsOfUnity.symm
  exact Units.val_injective.comp (Subtype.val_injective.comp e.injective)

theorem mem_localGal_kernel_iff {K : IntermediateField ℚ ℂ} [NumberField K]
    (χ : GalChar K) (g : localGal K ι) :
    g.val ∈ localGal χ.H ι ↔ χ (resK K ι g) = 1 := by
  rw [← Char.mem_ker,← χ.GKrel_H]
  rfl

/-- Simultaneously realize a finite p-adic base field and a cyclic
extension by a global cyclic kernel field at the chosen pointed place. -/
theorem exists_cyclic_numberField_realization
    (F E : IntermediateField ℚ_[p] (Qpbar p)) (hFE : F ≤ E)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
    [letI := (IntermediateField.inclusion hFE).toRingHom.toAlgebra; IsGalois F E]
    [letI := (IntermediateField.inclusion hFE).toRingHom.toAlgebra; IsCyclic Gal(E/F)] :
    ∃ K : IntermediateField ℚ ℂ, ∃ _hK : NumberField K, ∃ χ : GalChar K,
      localField K ι = F ∧ localField χ.H ι = E := by
  let : Algebra F E := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E
  let : IsScalarTower F E (Qpbar p) := IsScalarTower.of_algebraMap_eq' rfl
  let H := F.fixingSubgroup
  have hH : IsOpen (H : Set (GQp p)) := IntermediateField.fixingSubgroup_isOpen F
  let r : H →* Gal(E/F) :=
    (AlgEquiv.restrictNormalHom E).comp F.fixingSubgroupEquiv.toMonoidHom
  let φ := (cyclicFaithfulChar Gal(E/F)).comp r
  have hker : φ.ker = E.fixingSubgroup.subgroupOf H := by
    ext g
    change cyclicFaithfulChar Gal(E/F) (r g) = 1 ↔ g.val ∈ E.fixingSubgroup
    rw [← map_one (cyclicFaithfulChar Gal(E/F)),(cyclicFaithfulChar_injective Gal(E/F)).eq_iff]
    change AlgEquiv.restrictNormalHom E (F.fixingSubgroupEquiv g) = 1 ↔ _
    constructor
    · intro he
      apply (E.mem_fixingSubgroup_iff _).mpr
      intro y hy
      have h := AlgEquiv.restrictNormal_commutes (F.fixingSubgroupEquiv g) E ⟨y,hy⟩
      change ((algebraMap E (Qpbar p)) ((AlgEquiv.restrictNormalHom E (F.fixingSubgroupEquiv g)) ⟨y,hy⟩)) = _ at h
      rw [he] at h
      exact h.symm
    · intro hg
      apply AlgEquiv.ext
      intro y
      apply (algebraMap E (Qpbar p)).injective
      change algebraMap E (Qpbar p) ((F.fixingSubgroupEquiv g).restrictNormal E y) = algebraMap E (Qpbar p) y
      rw [AlgEquiv.restrictNormal_commutes]
      exact (E.mem_fixingSubgroup_iff _).mp hg y.val y.property
  have hφ : IsOpen (φ.ker : Set H) := by
    rw [hker]
    exact (IntermediateField.fixingSubgroup_isOpen E).preimage continuous_subtype_val
  obtain ⟨K,hK,χ,hloc,hχ⟩ := exists_globalCharacter ι H hH φ hφ
  let : NumberField K := hK
  refine ⟨K,hK,χ,?_,?_⟩
  · rw [← fixedField_localGal,hloc,InfiniteGalois.fixedField_fixingSubgroup]
  · have he : localGal χ.H ι = E.fixingSubgroup := by
      ext g
      constructor
      · intro hg
        have hgK : g ∈ localGal K ι := localGal_antitone ι χ.le_H hg
        let a : H := ⟨g,hloc ▸ hgK⟩
        have hp : χ (resK K ι ⟨g,hgK⟩) = 1 := (mem_localGal_kernel_iff ι χ ⟨g,hgK⟩).mp hg
        have ha : a ∈ φ.ker := (hχ a).symm.trans hp
        rw [hker] at ha
        exact ha
      · intro hg
        have hgK : g ∈ localGal K ι := hloc.symm ▸
          (IntermediateField.fixingSubgroup_antitone hFE hg)
        let a : H := ⟨g,hloc ▸ hgK⟩
        have ha : a ∈ φ.ker := hker.symm ▸ (show a ∈ E.fixingSubgroup.subgroupOf H from hg)
        exact (mem_localGal_kernel_iff ι χ ⟨g,hgK⟩).mpr ((hχ a).trans ha)
    rw [← fixedField_localGal,he,InfiniteGalois.fixedField_fixingSubgroup]

end LocalCharacterGlobalization

namespace LocalNormTransport
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open NumberField Place Local IntermediateField

variable {p : ℕ} [Fact p.Prime]
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

def localNorm {F E : IntermediateField ℚ_[p] (Qpbar p)} (h : F ≤ E) : Eˣ →* Fˣ :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  Units.map (Algebra.norm F)

theorem completionEquiv_natural (ι : qbar →+* Qpbar p) (h : K ≤ L)
    (x : (fin (finPlace K ι)).Completion) :
    IntermediateField.inclusion (localField_monotone ι h) (Local.completionEquiv K ι x) =
      Local.completionEquiv L ι (Place.map (inc h) (inc_over h ι) x) := by
  let eK := Local.completionEquiv K ι
  let eL := Local.completionEquiv L ι
  let j := IntermediateField.inclusion (localField_monotone ι h)
  let i := Place.map (inc h) (inc_over h ι)
  refine (fin (finPlace K ι)).denseRange_algebraMap.induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (continuous_subtype_val.comp (Local.isometry_completionEquiv K ι).continuous).subtype_mk _
  · exact (Local.isometry_completionEquiv L ι).continuous.comp (Place.continuous_map _ _)
  · intro y
    rw [show Local.completionEquiv K ι (algebraMap K (fin (finPlace K ι)).Completion y) = toLocal K ι y from
      Local.completionEquiv_apply K ι y,Place.map_algebraMap]
    rw [show Local.completionEquiv L ι (algebraMap L (fin (finPlace L ι)).Completion (inc h y)) =
      toLocal L ι (inc h y) from Local.completionEquiv_apply L ι _]
    exact Subtype.ext rfl

theorem completionEquiv_norm (ι : qbar →+* Qpbar p) (h : K ≤ L)
    (x : (fin (finPlace L ι)).Completionˣ) :
    Units.map (Local.completionEquiv K ι).toMonoidHom (normMap (inc_over h ι) x) =
      localNorm (localField_monotone ι h) (Units.map (Local.completionEquiv L ι).toMonoidHom x) := by
  let : Algebra (pPlace K ι).place.Completion (pPlace L ι).place.Completion :=
    (Place.mapAlgebra (inc h) (inc_over h ι)).toAlgebra
  let := (IntermediateField.inclusion (localField_monotone ι h)).toRingHom.toAlgebra
  apply Units.ext
  change Local.completionEquiv K ι (Algebra.norm (pPlace K ι).place.Completion (show (pPlace L ι).place.Completion from x.val)) = Algebra.norm (localField K ι) (Local.completionEquiv L ι x.val)
  have hsq :
      (algebraMap (localField K ι) (localField L ι)).comp (Local.completionEquiv K ι).toRingHom =
      (Local.completionEquiv L ι).toRingHom.comp (algebraMap (pPlace K ι).place.Completion
        (pPlace L ι).place.Completion) :=
    RingHom.ext (completionEquiv_natural ι h)
  rw [Algebra.norm_eq_of_equiv_equiv (Local.completionEquiv K ι).toRingEquiv
    (Local.completionEquiv L ι).toRingEquiv hsq]
  exact (Local.completionEquiv K ι).apply_symm_apply _

theorem completionEquiv_normRange_iff (ι : qbar →+* Qpbar p) (h : K ≤ L)
    (x : (fin (finPlace K ι)).Completionˣ) :
    Units.map (Local.completionEquiv K ι).toMonoidHom x ∈ (localNorm (localField_monotone ι h)).range ↔
      x ∈ (normMap (inc_over h ι)).range := by
  let eK := Units.mapEquiv (Local.completionEquiv K ι).toMulEquiv
  let eL := Units.mapEquiv (Local.completionEquiv L ι).toMulEquiv
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨eL.symm y,eK.injective ?_⟩
    calc
      eK (normMap (inc_over h ι) (eL.symm y)) = localNorm (localField_monotone ι h) (eL (eL.symm y)) :=
        completionEquiv_norm ι h (eL.symm y)
      _ = eK x := by rw [eL.apply_symm_apply]; exact hy
  · rintro ⟨y,rfl⟩
    exact ⟨Units.map (Local.completionEquiv L ι).toMonoidHom y,(completionEquiv_norm ι h y).symm⟩

theorem localNorm_baseChange [CFT.Reciprocity] (ι : qbar →+* Qpbar p) (χ : GalChar K) (h : K ≤ L)
    (x : (localField L ι)ˣ) :
    x ∈ (localNorm (localField_monotone ι (χ.baseChange h).le_H)).range ↔
      localNorm (localField_monotone ι h) x ∈ (localNorm (localField_monotone ι χ.le_H)).range := by
  let eL := Units.mapEquiv (Local.completionEquiv L ι).toMulEquiv
  let y : (fin (finPlace L ι)).Completionˣ := eL.symm x
  have hy : Units.map (Local.completionEquiv L ι).toMonoidHom y = x := eL.apply_symm_apply x
  rw [← hy,completionEquiv_normRange_iff,← completionEquiv_norm,completionEquiv_normRange_iff]
  exact LocalNormCompatibility.local_norm_baseChange_iff χ h ι y

theorem localNorm_range_congr {F E E' : IntermediateField ℚ_[p] (Qpbar p)}
    (h : F ≤ E) (h' : F ≤ E') (he : E = E') :
    (localNorm h).range = (localNorm h').range := by subst E'; rfl

/-- Scalar norm principle for every finite p-adic subfield triple in the
actual fixed algebraic closure: E/F cyclic, T/F arbitrary, no restriction
on ramification or residue characteristic. -/
theorem norm_compositum_iff [CFT.Reciprocity] (ι : qbar →+* Qpbar p)
    (F E T : IntermediateField ℚ_[p] (Qpbar p)) (hFE : F ≤ E) (hFT : F ≤ T)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] T]
    [letI := (IntermediateField.inclusion hFE).toRingHom.toAlgebra; IsGalois F E]
    [letI := (IntermediateField.inclusion hFE).toRingHom.toAlgebra; IsCyclic Gal(E/F)]
    (x : Tˣ) :
    x ∈ (localNorm (le_sup_left : T ≤ T ⊔ E)).range ↔
      localNorm hFT x ∈ (localNorm hFE).range := by
  obtain ⟨K,hK,χ,hF,hE⟩ :=
    LocalCharacterGlobalization.exists_cyclic_numberField_realization ι F E hFE
  let : NumberField K := hK
  obtain ⟨L₀,hL₀,hT₀⟩ := LocalCharacterGlobalization.exists_numberField_realization ι T
  let : NumberField L₀ := hL₀
  let L := K ⊔ L₀
  let hKL : K ≤ L := le_sup_left
  have hT : localField L ι = T := by
    change localField (K ⊔ L₀) ι = T
    rw [localField_sup,hF,hT₀,sup_eq_right.mpr hFT]
  have hM : localField (χ.baseChange hKL).H ι = T ⊔ E := by
    rw [CFT.Char.baseChange_H,localField_sup,hT,hE]
  clear hT₀
  subst F; subst E; subst T
  have hM' := localNorm_baseChange ι χ hKL x
  rw [localNorm_range_congr _ (le_sup_left : localField L ι ≤ localField L ι ⊔ localField χ.H ι) hM] at hM'
  exact hM'

end LocalNormTransport

end TruthMines.Core.NumberTheory.Arith.CFT
