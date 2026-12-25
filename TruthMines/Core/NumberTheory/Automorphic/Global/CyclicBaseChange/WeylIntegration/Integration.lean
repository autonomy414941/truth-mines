/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.NativeClassIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.RegularNormHaar

/-!
# The cyclically twisted Weyl integration formula

Arthur--Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula*, Chapter I, §4, formula (4.1), p. 36. For the actual
finite local extension, partition the regular norm locus into rational
centralizer classes. The ordinary discriminant is the weight on the base
torus, and each regular orbit is counted exactly by its rational Weyl
group. The singular locus is Haar-null. The base and twisted stabilizer
measures are identified by the actual scalar-extension embedding.
-/

@[expose] public section
noncomputable section

open Set Matrix NumberField MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open scoped ENNReal Classical Function

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
variable {v : FinPlace K} {w : FinPlace L}
variable (hw : w.place.comap (algebraMap K L)=v.place)
variable {n : ℕ}
local notation "Fv" => v.place.Completion
local notation "Ew" => w.place.Completion
local notation "B" => FinitePlaceGL n v
local notation "G" => FinitePlaceGL n w
local notation "D" => MulAction.stabilizer Gal(L/K) w.place
local notation "φ" => GeneralLinearGroup.map (Place.map (algebraMap K L) hw)

/-- Rational centralizer conjugacy classes having an actual regular
cyclic norm image. Empty classes contribute zero and are omitted. -/
def nativeNormClasses (s : D) :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  {i : RationalTorusClass Fv n // (classOrbitImage (Place.stabilizerEquiv hw s) i).Nonempty}

/-- The complete cyclically twisted Weyl formula as an equality of
measures, for every finite place, every rank and every cyclic local
decomposition group, including ramification. This equality supplies all
nonnegative measurable tests, and all Bochner integrable tests. -/
theorem native_cyclicTwistedWeyl_measure (s : D) (hs : Subgroup.zpowers s=⊤)
    (K₀ : Subgroup G) (hKo : IsOpen (K₀:Set G)) (hKc : IsCompact (K₀:Set G))
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (τ : ∀ i : RationalTorusClass Fv n, Measure (rationalTorus (torusClassGenerator i).val))
    (hτ : ∀ i, (τ i).IsHaarMeasure) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    let I := nativeNormClasses (n:=n) hw s
    let u (i : I) := (torusClassGenerator i.val).val
    ∃ (l : ∀ i : I, rationalTorus (u i)→G)
      (f : ∀ i : I, rationalTorus (u i)×(G⧸(rationalTorus (u i)).map φ)→G),
      Countable I ∧
      (∀ i : I, Measurable (l i) ∧ (∀ t∈torusNormSet σ (u i), cyclicNorm σ n (l i t)=φ t.val) ∧
        Measurable (f i) ∧
        (∀ x, x.1∈torusNormSet σ (u i) → f i x=twistedOrbitValue σ (l i x.1) x.2.out) ∧
        f i '' (torusNormSet σ (u i)×ˢ univ)=classOrbitImage σ i.val) ∧
      μ=Measure.sum (fun i : I => (Nat.card (rationalWeylGroup (u i)):ℝ≥0∞)⁻¹ •
        Measure.map (f i) (Measure.restrict (nativeWeylSource hw (u i) K₀ μ (τ i.val))
          (torusNormSet σ (u i)×ˢ univ))) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  let I := nativeNormClasses (n:=n) hw s
  let u (i : I) := (torusClassGenerator i.val).val
  let A (i : I) := classOrbitImage σ i.val
  have hu (i : I) : (u i).val.charpoly.Separable := (torusClassGenerator i.val).prop
  have hterm (i : I) : ∃ (l : rationalTorus (u i)→G), Measurable l ∧
      (∀ t∈torusNormSet σ (u i), cyclicNorm σ n (l t)=φ t.val) ∧
      ∃ f : rationalTorus (u i)×(G⧸(rationalTorus (u i)).map φ)→G,
      Measurable f ∧
      (∀ x, x.1∈torusNormSet σ (u i) → f x=twistedOrbitValue σ (l x.1) x.2.out) ∧
      f '' (torusNormSet σ (u i)×ˢ univ)=A i ∧ IsOpen (A i) ∧
      Measure.map f (Measure.restrict (nativeWeylSource hw (u i) K₀ μ (τ i.val))
        (torusNormSet σ (u i)×ˢ univ)) =
        (Nat.card (rationalWeylGroup (u i)):ℝ≥0∞) • μ.restrict (A i) := by
    let : IsHaarMeasure (τ i.val) := hτ i.val
    obtain ⟨y,hy⟩ := i.prop
    obtain ⟨x,hx⟩ := hy
    exact nativeClassWeyl_measure hw s hs (u i) (hu i) K₀ hKo hKc μ (τ i.val) ⟨x.1⟩
  choose l hl hlex f hf hfe him hOpen hmap using hterm
  let : SecondCountableTopology G := generalLinearGroup_secondCountable n
  have hdis : Pairwise (Disjoint on A) := by
    intro i j hij
    exact classOrbitImage_disjoint σ (fun he=>hij (Subtype.ext he))
  have hcount : Countable I := hdis.countable_of_isOpen_disjoint hOpen (fun i=>i.prop)
  let : Countable I := hcount
  have hA : ⋃ i : I,A i = {g : G | (cyclicNorm σ n g).val.charpoly.Separable} := by
    rw [← native_classOrbitImage_union hw s hs]
    ext g
    constructor
    · intro hg
      obtain ⟨i,hi⟩ := mem_iUnion.mp hg
      exact mem_iUnion.mpr ⟨i.val,hi⟩
    · intro hg
      obtain ⟨i,hi⟩ := mem_iUnion.mp hg
      exact mem_iUnion.mpr ⟨⟨i,⟨g,hi⟩⟩,hi⟩
  have hconull : ∀ᵐ g ∂μ,g∈⋃ i : I,A i := by
    rw [hA]
    exact ae_cyclicNorm_regular v w hw n μ σ
  have hμ : μ=Measure.sum (fun i : I=>μ.restrict (A i)) :=
    (Measure.restrict_eq_self_of_ae_mem hconull).symm.trans
      (Measure.restrict_iUnion hdis (fun i=>(hOpen i).measurableSet))
  refine ⟨l,f,hcount,fun i=>⟨hl i,hlex i,hf i,hfe i,him i⟩,?_⟩
  calc
    μ = Measure.sum (fun i : I=>μ.restrict (A i)) := hμ
    _ = _ := by
      congr 1
      funext i
      rw [hmap i,← mul_smul]
      have hfin : Finite (rationalWeylGroup (u i)) := finite_rationalWeylGroup (u i) (hu i)
      let : Finite (rationalWeylGroup (u i)) := hfin
      have hn : 0 < Nat.card (rationalWeylGroup (u i)) := Nat.card_pos
      have hne : (Nat.card (rationalWeylGroup (u i)):ℝ≥0∞)≠0 := by exact_mod_cast hn.ne'
      rw [ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _),one_smul]

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
