/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.AdelicAction
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Units

/-!
# Actual global twisted orbits and Galois-invariant Haar

The twisted stabilizer and quotient orbit map are on the existing
adelic general linear group. The rational stabilizer is exactly reflected
by its diagonal embedding. Finite Galois actions preserve every ambient
Borel Haar normalization; a Galois-invariant positive compact set permits
using the native Haar uniqueness theorem without choosing a scaling.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NumberField Topology TopologicalSpace Set MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {F E : Type*} [Field F] [Field E] [NumberField E] [Algebra F E]

/-- Actual twisted stabilizer in adelic GL, for the field Galois action. -/
def adelicTwistedCentralizer (σ : Gal(E/F)) (n : ℕ) (a : AdelicGL n E) :
    Subgroup (AdelicGL n E) :=
  fixedGroup (MulAut.conj a * adelicGalois n σ)

theorem mem_adelicTwistedCentralizer_iff {σ : Gal(E/F)} {n : ℕ} {a g : AdelicGL n E} :
    g ∈ adelicTwistedCentralizer σ n a ↔ a * adelicGalois n σ g = g * a := by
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
theorem rationalGL_mem_adelicTwistedOrbit_iff [FiniteDimensional F E] [Infinite F]
    (σ : Gal(E/F)) (n : ℕ) (a b : Matrix.GeneralLinearGroup (Fin n) E) :
    rationalGL n E b ∈ Set.range (adelicTwistedOrbitMap σ n (rationalGL n E a)) ↔
      (cyclicTwistedSetoid σ n).r a b := by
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

/-- The canonical Borel sigma algebra on actual adelic GL, whose units
topology may be stronger than the topology of the matrix-value image. -/
abbrev adelicGLBorelSpace (n : ℕ) (E : Type*) [Field E] [NumberField E] :
    MeasurableSpace (AdelicGL n E) := borel _

attribute [local instance] adelicGLBorelSpace

local instance (n : ℕ) : BorelSpace (AdelicGL n E) := ⟨rfl⟩

local instance (n : ℕ) : LocallyCompactSpace (Matrix (Fin n) (Fin n) (Adele E)) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Adele E))

local instance (n : ℕ) : SecondCountableTopology (Matrix (Fin n) (Fin n) (Adele E)) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Adele E))

local instance (n : ℕ) : LocallyCompactSpace (AdelicGL n E) :=
  inferInstanceAs (LocallyCompactSpace (Matrix (Fin n) (Fin n) (Adele E))ˣ)

local instance (n : ℕ) : SecondCountableTopology (AdelicGL n E) := by
  let M := Matrix (Fin n) (Fin n) (Adele E)
  let : SecondCountableTopology M :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Adele E))
  let : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (M × Mᵐᵒᵖ) := inferInstance
  exact Units.isEmbedding_embedProduct.secondCountableTopology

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

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
