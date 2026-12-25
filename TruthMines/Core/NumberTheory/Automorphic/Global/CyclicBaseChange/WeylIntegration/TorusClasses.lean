/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.WeylFiber

/-!
# The rational torus classes cover the regular twisted norm locus

The indexing set is the actual ordinary group-conjugacy classes of
regular semisimple centralizers. Each regular twisted orbit value
belongs to exactly one such class.
-/

@[expose] public section
noncomputable section

open Matrix Set
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F : Type*} [Field F] {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F

/-- Actual regular semisimple invertible matrices. -/
abbrev RegularElement (F : Type*) [Field F] (n : ℕ) :=
  {u : GeneralLinearGroup (Fin n) F // u.val.charpoly.Separable}

/-- The ordinary rational conjugacy relation between their centralizers.
The relation forgets the choice of regular element of a given torus. -/
def torusConjRel (a b : RegularElement F n) : Prop :=
  ∃ g : B, ∀ z : B, z ∈ rationalTorus a.val ↔ g*z*g⁻¹ ∈ rationalTorus b.val

theorem torusConjRel_refl (a : RegularElement F n) : torusConjRel a a := by
  refine ⟨1,?_⟩
  intro z
  simp

theorem torusConjRel_symm {a b : RegularElement F n} (h : torusConjRel a b) :
    torusConjRel b a := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g⁻¹,fun z => ?_⟩
  have he : g*(g⁻¹*z*(g⁻¹)⁻¹)*g⁻¹ = z := by group
  rw [hg,he]

theorem torusConjRel_trans {a b c : RegularElement F n}
    (h : torusConjRel a b) (h' : torusConjRel b c) : torusConjRel a c := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨g',hg'⟩ := h'
  refine ⟨g'*g,fun z => ?_⟩
  rw [hg,hg']
  group

/-- Rational maximal torus conjugacy classes, represented by genuine
regular centralizers. -/
def torusClassSetoid (F : Type*) [Field F] (n : ℕ) : Setoid (RegularElement F n) where
  r := torusConjRel
  iseqv := ⟨torusConjRel_refl,torusConjRel_symm,torusConjRel_trans⟩

abbrev RationalTorusClass (F : Type*) [Field F] (n : ℕ) := Quotient (torusClassSetoid F n)

/-- A genuine regular rational generator for each torus conjugacy class. -/
def torusClassGenerator (i : RationalTorusClass F n) : RegularElement F n := Quotient.out i

variable {E : Type*} [Field E] [Algebra F E]
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

private theorem charpoly_conj (g t : B) : (g*t*g⁻¹).val.charpoly = t.val.charpoly := by
  simp only [Units.val_mul,Matrix.GeneralLinearGroup.coe_inv,Matrix.charpoly_units_conj]

private theorem charpoly_isConj_eq {x y : G} (h : IsConj x y) :
    x.val.charpoly = y.val.charpoly := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  rw [← hg,charpoly_conj]

/-- The actual regular norm points obtained from a given torus class. -/
def classOrbitImage (σ : Gal(E/F)) (i : RationalTorusClass F n) : Set G :=
  Set.range (normOrbitMap σ (torusClassGenerator i).val)

theorem classOrbitImage_regular (σ : Gal(E/F)) (i : RationalTorusClass F n) {g : G}
    (hg : g ∈ classOrbitImage σ i) : (cyclicNorm σ n g).val.charpoly.Separable := by
  obtain ⟨x,rfl⟩ := hg
  rw [normOrbitMap_norm,charpoly_conj]
  change (x.1.val.val.map (algebraMap F E)).charpoly.Separable
  rw [Matrix.charpoly_map]
  exact x.1.prop.2.1.map

/-- Distinct rational centralizer conjugacy classes have disjoint regular
norm-orbit images. -/
theorem classOrbitImage_disjoint (σ : Gal(E/F)) {i j : RationalTorusClass F n} (h : i ≠ j) :
    Disjoint (classOrbitImage σ i) (classOrbitImage σ j) := by
  rw [Set.disjoint_left]
  rintro g ⟨x,hx⟩ ⟨y,hy⟩
  have hxy := isConj_of_normOrbitMap_eq σ x y (hx.trans hy.symm)
  obtain ⟨a,ha⟩ := isConj_iff.mp hxy
  have hxT := rationalTorus_eq_of_mem (torusClassGenerator i).prop x.1.prop.2.1 x.1.prop.1
  have hyT := rationalTorus_eq_of_mem (torusClassGenerator j).prop y.1.prop.2.1 y.1.prop.1
  have hr : torusConjRel (torusClassGenerator i) (torusClassGenerator j) := by
    refine ⟨a,fun z => ?_⟩
    rw [← hxT,← hyT,← ha,Subgroup.mem_centralizer_singleton_iff,Subgroup.mem_centralizer_singleton_iff]
    change Commute z x.1.val ↔ Commute (MulAut.conj a z) (MulAut.conj a x.1.val)
    constructor
    · intro hz
      change _ * _ = _ * _
      rw [← map_mul,← map_mul,hz.eq]
    · intro hz
      apply (MulAut.conj a).injective
      rw [map_mul,map_mul]
      exact hz.eq
  apply h
  have hq : (Quotient.mk (torusClassSetoid F n) (torusClassGenerator i)) =
      (Quotient.mk (torusClassSetoid F n) (torusClassGenerator j)) := Quotient.sound hr
  exact (Quotient.out_eq' i).symm.trans (hq.trans (Quotient.out_eq' j))

variable [FiniteDimensional F E] [IsGalois F E] [Infinite F]

/-- Every true cyclically regular element belongs to the image of a
rational norm-image torus; no unramified or elliptic restriction. -/
theorem mem_classOrbitImage_of_regular (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (hC : ∀ i : RationalTorusClass F n, ∀ t : normImageTorus σ (torusClassGenerator i).val,
      twistedCentralizer σ n (normLift t) = (rationalTorus (torusClassGenerator i).val).map φ)
    {g : G} (hg : (cyclicNorm σ n g).val.charpoly.Separable) :
    ∃ i : RationalTorusClass F n, g ∈ classOrbitImage σ i := by
  obtain ⟨t₀,ht₀⟩ := cyclicNorm_exists_rationalConj σ hσ n g
  have ht : t₀.val.charpoly.Separable := by
    rw [charpoly_isConj_eq ht₀] at hg
    change ((t₀.val.map (algebraMap F E)).charpoly).Separable at hg
    rw [Matrix.charpoly_map] at hg
    exact (Polynomial.separable_map _).mp hg
  let t : RegularElement F n := ⟨t₀,ht⟩
  let i : RationalTorusClass F n := Quotient.mk (torusClassSetoid F n) t
  let u := torusClassGenerator i
  have htu : torusConjRel t u := Quotient.exact (Quotient.out_eq' i).symm
  obtain ⟨a,ha⟩ := htu
  let y : B := a*t₀*a⁻¹
  have hym : y ∈ rationalTorus u.val :=
    (ha t₀).mp (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have hyr : y.val.charpoly.Separable := by rw [show y = a*t₀*a⁻¹ from rfl,charpoly_conj]; exact ht
  have hN : IsConj (cyclicNorm σ n g) (φ y) := ht₀.trans
    (isConj_iff.mpr ⟨φ a,by simp [y,map_mul,map_inv]⟩)
  obtain ⟨b,hb⟩ := isConj_iff.mp hN
  let z : normImageTorus σ u.val := ⟨y,hym,hyr,
    ⟨twistedOrbitValue σ g b,by rw [cyclicNorm_twistedOrbitValue,hb]⟩⟩
  have hNg : IsConj (cyclicNorm σ n (normLift z)) (cyclicNorm σ n g) := by
    rw [normLift_spec]
    exact hN.symm
  obtain ⟨c,hc⟩ := (cyclicNorm_isConj_iff_twistedConj σ n _ _).mp hNg
  refine ⟨i,⟨(z,(c⁻¹ : G)),?_⟩⟩
  rw [normOrbitMap_mk σ u.val z (hC i z)]
  simpa only [twistedOrbitValue,inv_inv] using hc

section NativeLocal

open NumberField TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
variable {v : FinPlace K} {w : FinPlace L}
variable (hw : w.place.comap (algebraMap K L) = v.place)
variable {n : ℕ}
local notation "D" => MulAction.stabilizer Gal(L/K) w.place

/-- The actual regular twisted norm locus is the union of the disjoint
rational norm-orbit images in the genuine finite completion. -/
theorem native_classOrbitImage_union (s : D) (hs : Subgroup.zpowers s = ⊤) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    (⋃ i : RationalTorusClass v.place.Completion n, classOrbitImage σ i) =
      {g : FinitePlaceGL n w | (cyclicNorm σ n g).val.charpoly.Separable} := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let := Place.mapAlgebra_finite (algebraMap K L) hw
  let := Place.mapAlgebra_isGalois hw
  dsimp only
  ext g
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact classOrbitImage_regular _ _ hi
  · intro h
    exact mem_classOrbitImage_of_regular _ (completionGenerator hw s hs)
      (fun i => exactNormLift_centralizer hw s hs _ (torusClassGenerator i).prop) h

end NativeLocal

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
