/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.AdelicAction
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.Measure
public import TruthMines.Core.MeasureTheory.DiscreteQuotient
import Mathlib.Topology.Algebra.Group.Units

/-!
# Actual global twisted orbits and Galois-invariant quotient measures

The twisted stabilizer and quotient orbit map are on the existing
adelic general linear group. The rational stabilizer is exactly reflected
by its diagonal embedding. Finite Galois actions preserve every ambient
Borel Haar normalization; a Galois-invariant positive compact set permits
using the native Haar uniqueness theorem without choosing a scaling.
The genuine rational automorphic quotient has its counting-fiber Weil
measure, which is preserved by the actual Galois action.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NumberField Topology TopologicalSpace Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {F E : Type*} [Field F] [Field E] [NumberField E] [Algebra F E]

/-- Actual twisted stabilizer in adelic GL, for the field Galois action. -/
def adelicTwistedCentralizer (σ : Gal(E/F)) (n : ℕ) (a : AdelicGL n E) :
    Subgroup (AdelicGL n E) :=
  Shintani.twistedCentralizer (adelicGalois n σ) (orderOf σ)
    ⟨a,by
      have hp : adelicGalois n σ ^ orderOf σ = 1 := by
        rw [← map_pow,pow_orderOf_eq_one,map_one]
      change (adelicGalois n σ ^ orderOf σ) a = a
      rw [hp,MulAut.one_apply]⟩

theorem mem_adelicTwistedCentralizer_iff {σ : Gal(E/F)} {n : ℕ} {a g : AdelicGL n E} :
    g ∈ adelicTwistedCentralizer σ n a ↔ a * adelicGalois n σ g = g * a := by
  have hp : adelicGalois n σ ^ orderOf σ = 1 := by
    rw [← map_pow,pow_orderOf_eq_one,map_one]
  rw [adelicTwistedCentralizer,Shintani.twistedCentralizer_of_period _ _ hp]
  change (MulAut.conj a * adelicGalois n σ) g = g ↔ _
  rw [MulAut.mul_apply,MulAut.conj_apply]
  exact mul_inv_eq_iff_eq_mul

/-- Rational twisted stabilizers are not lost or enlarged at the ambient
adelic level when intersected with the actual rational group. -/
theorem rationalGL_mem_twistedCentralizer_iff {σ : Gal(E/F)} {n : ℕ}
    (a g : Matrix.GeneralLinearGroup (Fin n) E) :
    rationalGL n E g ∈ adelicTwistedCentralizer σ n (rationalGL n E a) ↔
      g ∈ twistedCentralizer σ n a := by
  rw [mem_adelicTwistedCentralizer_iff,mem_twistedCentralizer_iff,
    adelicGalois_rationalGL,← map_mul,← map_mul]
  exact (rationalGL_injective n E).eq_iff

/-- The twisted orbit is the image of the genuine left coset quotient
of its actual stabilizer. -/
def adelicTwistedOrbitMap (σ : Gal(E/F)) (n : ℕ) (a : AdelicGL n E) :
    AdelicGL n E ⧸ adelicTwistedCentralizer σ n a → AdelicGL n E :=
  descend _ (fun g => g⁻¹ * a * adelicGalois n σ g) (by
    intro u g
    have hu := mem_adelicTwistedCentralizer_iff.mp u.property
    calc
      ((u : AdelicGL n E) * g)⁻¹ * a * adelicGalois n σ (u * g) =
          g⁻¹ * (u : AdelicGL n E)⁻¹ * (a * adelicGalois n σ u) *
            adelicGalois n σ g := by rw [_root_.mul_inv_rev,map_mul]; group
      _ = _ := by rw [hu]; group)

@[simp] theorem adelicTwistedOrbitMap_apply (σ : Gal(E/F)) (n : ℕ)
    (a g : AdelicGL n E) :
    adelicTwistedOrbitMap σ n a (inverseCoset _ g) = g⁻¹ * a * adelicGalois n σ g :=
  descend_inverseCoset _ _ _ _

theorem adelicTwistedCentralizer_isClosed (σ : Gal(E/F)) (n : ℕ) (a : AdelicGL n E) :
    IsClosed (adelicTwistedCentralizer σ n a : Set (AdelicGL n E)) := by
  have he : (adelicTwistedCentralizer σ n a : Set (AdelicGL n E)) =
      {g | a * adelicGalois n σ g = g * a} :=
    Set.ext fun g => mem_adelicTwistedCentralizer_iff
  rw [he]
  exact isClosed_eq (continuous_const.mul (continuous_adelicGalois σ n))
    (continuous_id.mul continuous_const)

theorem continuous_adelicTwistedOrbitMap (σ : Gal(E/F)) (n : ℕ) (a : AdelicGL n E) :
    Continuous (adelicTwistedOrbitMap σ n a) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  have he : adelicTwistedOrbitMap σ n a ∘ QuotientGroup.mk =
      fun g => g * a * adelicGalois n σ g⁻¹ := by
    funext g
    change adelicTwistedOrbitMap σ n a (inverseCoset _ g⁻¹) =
      g * a * adelicGalois n σ g⁻¹
    simp
  rw [he]
  exact (continuous_id.mul continuous_const).mul ((continuous_adelicGalois σ n).comp continuous_inv)

/-- The quotient orbit map is faithful; equality of two orbit points
means exactly membership of the two representatives in the same actual
stabilizer coset. -/
theorem adelicTwistedOrbitMap_injective (σ : Gal(E/F)) (n : ℕ) (a : AdelicGL n E) :
    Function.Injective (adelicTwistedOrbitMap σ n a) := by
  intro p q hpq
  obtain ⟨g,rfl⟩ := inverseCoset_surj (adelicTwistedCentralizer σ n a) p
  obtain ⟨h,rfl⟩ := inverseCoset_surj (adelicTwistedCentralizer σ n a) q
  simp only [adelicTwistedOrbitMap_apply] at hpq
  refine (inverseCoset_eq_iff _ g h).mpr ⟨⟨h*g⁻¹,?_⟩,by group⟩
  apply mem_adelicTwistedCentralizer_iff.mpr
  calc
    a * adelicGalois n σ (h*g⁻¹) =
      h * (h⁻¹ * a * adelicGalois n σ h) * (adelicGalois n σ g)⁻¹ := by
      rw [map_mul,map_inv]
      group
    _ = _ := by rw [← hpq]; group

/-- The adelic twisted orbit of a rational point contains exactly its
rational twisted conjugacy class among rational points. Taking the ordered
norm and evaluating at a single genuine completion detects the ordinary
rational conjugacy class, which in turn detects the rational twisted
class by Arthur–Clozel I.1.1. -/
theorem rationalGL_mem_adelicTwistedOrbit_iff [FiniteDimensional F E]
    (σ : Gal(E/F)) (n : ℕ) (a b : Matrix.GeneralLinearGroup (Fin n) E) :
    rationalGL n E b ∈ Set.range (adelicTwistedOrbitMap σ n (rationalGL n E a)) ↔
      (cyclicTwistedSetoid σ n).r a b := by
  let : CharZero F :=
    ⟨fun a b h => Nat.cast_injective (R:=E) (by
      simpa only [map_natCast] using congrArg (algebraMap F E) h)⟩
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨g,rfl⟩ := inverseCoset_surj (adelicTwistedCentralizer σ n (rationalGL n E a)) q
    rw [adelicTwistedOrbitMap_apply] at hq
    have hn := congrArg (twistedNorm (adelicGalois n σ) (orderOf σ)) hq
    have hc : adelicGalois n σ ^ orderOf σ = 1 := by
      rw [← map_pow,pow_orderOf_eq_one,map_one]
    rw [orderedNorm_twisted_conjugate,hc,MulAut.one_apply,
      adelicGalois_norm_rational,adelicGalois_norm_rational] at hn
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    let v : Place E := Place.inf w
    have hE := congrArg (adelicGLEval n v) hn
    simp only [map_mul,map_inv,adelicGLEval_rationalGL] at hE
    apply (cyclicTwistedSetoid_iff σ n a b).mpr
    apply (cyclicNorm_isConj_iff_twistedConj σ n a b).mp
    apply (rationalConj_iff_extension (F:=E) (E:=v.Completion) (cyclicNorm σ n a) (cyclicNorm σ n b)).mp
    refine isConj_iff.mpr ⟨(adelicGLEval n v g)⁻¹,?_⟩
    rw [inv_inv]
    exact hE
  · intro h
    obtain ⟨g,hg⟩ := (cyclicTwistedSetoid_iff σ n a b).mp h
    refine ⟨inverseCoset _ (rationalGL n E g),?_⟩
    rw [adelicTwistedOrbitMap_apply,adelicGalois_rationalGL,← map_inv,← map_mul,← map_mul,hg]

private theorem finiteAction_preservesHaar {Γ G : Type*} [Group Γ] [Finite Γ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (φ : Γ →* MulAut G) (hc : ∀ τ, Continuous (φ τ)) (σ : Γ)
    (μ : Measure G) [μ.IsHaarMeasure] :
    μ.map (φ σ) = μ := by
  classical
  let K : PositiveCompacts G := Classical.choice inferInstance
  let S : Set G := ⋃ τ : Γ, (φ τ) '' (K : Set G)
  have hs : IsCompact S :=
    isCompact_iUnion fun τ => K.isCompact.image (hc τ)
  have hK : (K : Set G) ⊆ S := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨1,⟨x,hx,?_⟩⟩
    rw [map_one,MulAut.one_apply]
  let D : PositiveCompacts G := ⟨⟨S,hs⟩,K.interior_nonempty.mono (interior_mono hK)⟩
  have hsInv : (φ σ) ⁻¹' S = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨τ,y,hy,he⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨σ⁻¹ * τ,y,hy,?_⟩
      rw [map_mul,MulAut.mul_apply,he,← MulAut.mul_apply,← map_mul,
        inv_mul_cancel,map_one,MulAut.one_apply]
    · intro hx
      obtain ⟨τ,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨σ*τ,y,hy,by rw [map_mul,MulAut.mul_apply]⟩
  let e : G ≃ₜ* G :=
    { toMulEquiv := φ σ
      continuous_toFun := hc σ
      continuous_invFun := by
        change Continuous ((φ σ).symm : G → G)
        rw [show (φ σ).symm = φ σ⁻¹ from (map_inv φ σ).symm]
        exact hc σ⁻¹ }
  have : (μ.map (φ σ)).IsHaarMeasure := e.isHaarMeasure_map μ
  have hmass : (μ.map (φ σ)) (D : Set G) = μ (D : Set G) := by
    change (μ.map (φ σ)) S = μ S
    rw [Measure.map_apply (hc σ).measurable hs.measurableSet]
    rw [hsInv]
  calc
    _ = (μ.map (φ σ)) D • haarMeasure D := haarMeasure_unique _ _
    _ = μ D • haarMeasure D := by rw [hmass]
    _ = _ := (haarMeasure_unique μ D).symm

/-- The actual Galois action preserves every Borel Haar normalization
on the ambient adelic matrix group. -/
theorem adelicGalois_preservesHaar [FiniteDimensional F E] (σ : Gal(E/F)) (n : ℕ)
    (μ : Measure (AdelicGL n E)) [μ.IsHaarMeasure] :
    μ.map (adelicGalois n σ) = μ :=
  finiteAction_preservesHaar (adelicGalois n) (fun τ => continuous_adelicGalois τ n) σ μ

open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.CompactOpenWeil

/-- The genuine measure of the automorphic quotient of adelic GL by its
discrete rational subgroup, with counting measure on the rational fibers.
The ambient Haar normalization is unchanged. -/
def automorphicMeasure (n : ℕ) (μ : Measure (AdelicGL n E)) :
    Measure (automorphicQuotient n E) :=
  leftQuotientMeasure (rationalGL n E).range μ

theorem measurable_galQuotientMap (σ : Gal(E/F)) (n : ℕ) :
    Measurable (galQuotientMap σ n) :=
  measurable_descend _ ((measurable_inverseCoset _).comp (continuous_adelicGalois σ n).measurable) _

/-- The quotient measure on the genuine rational automorphic quotient
is independent of the choice of measurable fundamental domain. -/
theorem automorphicMeasure_eq_map_restrict (n : ℕ) (μ : Measure (AdelicGL n E))
    [μ.IsHaarMeasure] {D : Set (AdelicGL n E)}
    (hD : IsFundamentalDomain (rationalGL n E).range D μ) :
    automorphicMeasure n μ =
      (μ.restrict D).map (inverseCoset (rationalGL n E).range) := by
  let H := (rationalGL n E).range
  let : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : Countable H := countable_of_Lindelof_of_discrete
  exact leftQuotientMeasure_eq_map_restrict H μ hD

/-- The Weil formula for the true adelic automorphic quotient, with
counting measure on the rational fibers and the given ambient Haar
measure. This full-quotient measure is an ingredient of the geometric
side of the twisted trace formula; no finite-volume central reduction is asserted. -/
theorem automorphicMeasure_Weil (n : ℕ) (μ : Measure (AdelicGL n E))
    [μ.IsHaarMeasure] {f : AdelicGL n E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, leftAverage (rationalGL n E).range Measure.count f q ∂automorphicMeasure n μ) =
      ∫⁻ g, f g ∂μ := by
  let H := (rationalGL n E).range
  let : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : Countable H := countable_of_Lindelof_of_discrete
  exact lintegral_count_leftAverage H μ hf

/-- The actual Galois action preserves the counting-normalized Haar
measure of the full automorphic quotient, an ingredient of the global
automorphic representation and twisted trace constructions. -/
theorem galQuotientAction_preservesMeasure [FiniteDimensional F E]
    (σ : Gal(E/F)) (n : ℕ) (μ : Measure (AdelicGL n E)) [μ.IsHaarMeasure] :
    (automorphicMeasure n μ).map (galQuotientAction n σ) =
      automorphicMeasure n μ := by
  let H := (rationalGL n E).range
  let D := exactDomain H
  let e := adelicGaloisHomeomorph σ n
  let em := e.toHomeomorph.toMeasurableEquiv
  have hm : MeasurePreserving em μ μ :=
    ⟨em.measurable,adelicGalois_preservesHaar σ n μ⟩
  have hh (τ : Gal(E/F)) (u : H) : adelicGalois n τ u.val ∈ H := by
    obtain ⟨a,ha⟩ := u.property
    rw [← ha,adelicGalois_rationalGL]
    exact ⟨_,rfl⟩
  let eh : H ≃ H :=
    { toFun u := ⟨adelicGalois n σ⁻¹ u.val,hh σ⁻¹ u⟩
      invFun u := ⟨adelicGalois n σ u.val,hh σ u⟩
      left_inv u := by
        apply Subtype.ext
        change adelicGalois n σ (adelicGalois n σ⁻¹ u.val) = u.val
        rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
      right_inv u := by
        apply Subtype.ext
        change adelicGalois n σ⁻¹ (adelicGalois n σ u.val) = u.val
        rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] }
  have hD' : IsFundamentalDomain H (em '' D) μ :=
    (isFundamentalDomain_exactDomain H μ).image_of_equiv em.toEquiv
      (hm.symm em).quasiMeasurePreserving eh (by
        intro u x
        change adelicGalois n σ (adelicGalois n σ⁻¹ u.val * x) =
          u.val * adelicGalois n σ x
        rw [map_mul,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply])
  have hmap := em.restrict_map μ (em '' D)
  rw [hm.map_eq,preimage_image_eq _ em.injective] at hmap
  change ((μ.restrict D).map (inverseCoset H)).map (galQuotientMap σ n) = _
  have hg : galQuotientMap σ n ∘ inverseCoset H = inverseCoset H ∘ em :=
    funext (galQuotientMap_apply σ n)
  rw [Measure.map_map (measurable_galQuotientMap σ n) (measurable_inverseCoset H),
    hg,← Measure.map_map (measurable_inverseCoset H) em.measurable,← hmap]
  exact (automorphicMeasure_eq_map_restrict n μ hD').symm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
