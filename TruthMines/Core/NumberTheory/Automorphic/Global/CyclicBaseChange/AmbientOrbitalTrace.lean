/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.AmbientCentralizer
public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Global.AdelicUnimodular

/-! # The actual ambient elliptic orbital measure and geometric trace

Arthur–Clozel, Chapter I, Section 2: the rational centralizer quotient
integral is the genuine ambient quotient integral times the rational
centralizer covolume. This is the geometric term, not the spectral trace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open NumberField Set Function _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open scoped Classical ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.CompactOpenWeil TruthMines.Core.MeasureTheory.Weil
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
variable (σ : Gal(E/F)) (n : ℕ) (hσ : Subgroup.zpowers σ = ⊤)
local notation "G" => normOneGL n E
local notation "B" => Matrix.GeneralLinearGroup (Fin n) E
local notation "ι" => rationalNormOneGL n E
local notation "C" => ambientNormOneTwistedCentralizer σ n
local notation "H" => normOneRationalTwistedCentralizer σ n
local notation "H'" => rationalInAmbientCentralizer σ n

local instance (a : B) : LocallyCompactSpace (C a) :=
  (ambientNormOneTwistedCentralizer_closed σ n a).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance (a : B) : SecondCountableTopology (C a) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

local instance (a : B) : DiscreteTopology (H' a) := by
  apply SetLike.isDiscrete_iff_discreteTopology.mp
  exact (SetLike.isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology (H a))).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective

local instance (a : B) : Countable (H' a) := by
  let j : H' a → H a := fun x => ⟨x.val.val,x.property⟩
  have hj : Injective j := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : H a => z.val) h))
  exact hj.countable

omit [NumberField F] in
/-- A Haar measure of the regular elliptic ambient centralizer is also
right invariant, since the actual centralizer is commutative. -/
theorem ambientCentralizer_haar_right (a : B) (ha : regularEllipticNorm σ n hσ a)
    (η : Measure (C a)) [η.IsHaarMeasure] : IsMulRightInvariant η := by
  constructor
  intro g
  have h : (fun x : C a => x * g) = fun x => g * x :=
    funext fun x => ambientNormOneTwistedCentralizer_commutative σ n hσ a ha x g
  rw [h,map_mul_left_eq_self]

/-- The actual covolume of the rational subgroup in the ambient
determinant-module-one twisted centralizer. -/
def ambientCentralizerVolume (a : B) (η : Measure (C a)) : ℝ≥0∞ :=
  leftQuotientMeasure (H' a) η univ

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem ambientCentralizerVolume_ne_zero (a : B) (η : Measure (C a)) [η.IsHaarMeasure] :
    ambientCentralizerVolume σ n a η ≠ 0 := by
  intro hz
  have he : leftQuotientMeasure (H' a) η = 0 :=
    measure_univ_eq_zero.mp hz
  have hw := lintegral_count_leftAverage (H' a) η
    (f:=fun _ => (1:ℝ≥0∞)) measurable_const
  rw [he,lintegral_zero_measure,lintegral_one] at hw
  exact (measure_pos_of_nonempty_interior η (by simp : (interior (univ : Set (C a))).Nonempty)).ne' hw.symm

/-- Regular ellipticity gives finite covolume in the actual centralizer,
using the compact set of representatives rather than a torus volume axiom. -/
theorem ambientCentralizerVolume_lt_top_research (hn : 0 < n)
    (a : B) (ha : regularEllipticNorm σ n hσ a) (η : Measure (C a))
    [η.IsHaarMeasure]
    (hPres : ∀ g : G, (dxVec (Fin n) E).map (vectorEquiv n g.val) = dxVec (Fin n) E) :
    ambientCentralizerVolume σ n a η < ∞ := by
  obtain ⟨L,hL,hcover⟩ := exists_compact_ambientCentralizerQuotient_research σ n hσ hn a ha hPres
  let f : C a → ℝ≥0∞ := L.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hL.measurableSet
  have hle : (fun _ => (1:ℝ≥0∞)) ≤ leftAverage (H' a) Measure.count f := by
    intro q
    obtain ⟨x,hx,rfl⟩ := Set.eq_univ_iff_forall.mp hcover q
    rw [leftAverage_projection Measure.count hf,lintegral_count]
    have he := ENNReal.le_tsum (f:=fun u : H' a => f ((u : C a)*x)) (1:H' a)
    simpa [f,hx] using he
  calc
    _ = ∫⁻ q, (1:ℝ≥0∞) ∂leftQuotientMeasure (H' a) η := lintegral_one.symm
    _ ≤ ∫⁻ q,leftAverage (H' a) Measure.count f q ∂leftQuotientMeasure (H' a) η := lintegral_mono hle
    _ = ∫⁻ x,f x ∂η := lintegral_count_leftAverage (H' a) η hf
    _ = η L := lintegral_indicator_one hL.measurableSet
    _ < ∞ := hL.measure_lt_top

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
/-- Every slice of the exact rational domain along an ambient twisted
centralizer fiber is an actual fundamental domain for the rational
subgroup inside that centralizer. -/
private theorem slice_fundamental (a : B) (η : Measure (C a)) (g : G) :
    IsFundamentalDomain (H' a) {u : C a | (u : G)*g ∈ exactDomain (H a)} η := by
  let D : Set (C a) := {u | (u : G)*g ∈ exactDomain (H a)}
  have hm : MeasurableSet D :=
    (measurableSet_exactDomain (H a)).preimage (measurable_subtype_coe.mul measurable_const)
  apply IsFundamentalDomain.mk' hm.nullMeasurableSet
  intro x
  obtain ⟨u,hu,huniq⟩ := exactDomain_unique (H a) ((x : G)*g)
  let uc : C a := ⟨u.val,rationalCentralizer_le_ambient σ n a u.property⟩
  let v : H' a := ⟨uc,u.property⟩
  refine ⟨v,?_,?_⟩
  · change (u : G)*(x : G)*g ∈ exactDomain (H a)
    rw [mul_assoc]
    exact hu
  · intro y hy
    let yh : H a := ⟨y.val.val,y.property⟩
    have hy' : (yh : G)*((x : G)*g) ∈ exactDomain (H a) := by
      change ((y.val : G)*(x : G))*g ∈ exactDomain (H a) at hy
      rwa [← mul_assoc]
    exact Subtype.ext (Subtype.ext (congrArg (fun z : H a => z.val) (huniq yh hy')))

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
/-- All such slices have the same genuine quotient covolume. -/
private theorem slice_measure (a : B) (η : Measure (C a)) [η.IsHaarMeasure] (g : G) :
    η {u : C a | (u : G)*g ∈ exactDomain (H a)} = ambientCentralizerVolume σ n a η := by
  rw [ambientCentralizerVolume,leftQuotientMeasure_eq_map_restrict (H' a) η (slice_fundamental σ n a η g)]
  rw [Measure.map_apply (measurable_inverseCoset (H' a)) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]

/-- The actual quotient projection from the rational-centralizer quotient
to the ambient twisted-centralizer quotient. -/
def centralizerQuotientProjection (a : B) : G ⧸ H a → G ⧸ C a :=
  descend (H a) (inverseCoset (C a))
    (fun u g => inverseCoset_subgroup_mul (C a)
      ⟨u.val,rationalCentralizer_le_ambient σ n a u.property⟩ g)

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem measurable_centralizerQuotientProjection (a : B) :
    Measurable (centralizerQuotientProjection σ n a) :=
  measurable_descend _ (measurable_inverseCoset (C a)) _

omit [NumberField F] in
/-- Integration over the rational-centralizer quotient factors through
the actual ambient quotient with a scalar equal to the true centralizer
covolume. This is an equality of positive measures, not a formal exchange
of possibly divergent orbital integrals. -/
theorem centralizerQuotientProjection_map (a : B)
    (ha : regularEllipticNorm σ n hσ a) (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (C a)) [η.IsHaarMeasure] :
    let _ : IsMulRightInvariant η := ambientCentralizer_haar_right σ n hσ a ha η
    (leftQuotientMeasure (H a) μ).map (centralizerQuotientProjection σ n a) =
      ambientCentralizerVolume σ n a η •
        quotientMeasureLCSC (C a) μ η (ambientNormOneTwistedCentralizer_closed σ n a) := by
  let : IsMulRightInvariant η := ambientCentralizer_haar_right σ n hσ a ha η
  let ν := quotientMeasureLCSC (C a) μ η (ambientNormOneTwistedCentralizer_closed σ n a)
  change (leftQuotientMeasure (H a) μ).map (centralizerQuotientProjection σ n a) =
    ambientCentralizerVolume σ n a η • ν
  apply Measure.ext_of_lintegral
  intro f hf
  let F (g : G) := f (inverseCoset (C a) g)
  have hF : Measurable F := hf.comp (measurable_inverseCoset _)
  let FD := (exactDomain (H a)).indicator F
  have hFD : Measurable FD := hF.indicator (measurableSet_exactDomain (H a))
  have hAvg : leftAverage (C a) η FD = fun q => ambientCentralizerVolume σ n a η * f q := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj (C a) q
    rw [leftAverage_projection η hFD]
    let D : Set (C a) := {u | (u : G)*g ∈ exactDomain (H a)}
    have he : (fun u : C a => FD ((u : G)*g)) =
        D.indicator (fun _ => F g) := by
      funext u
      by_cases hu : u ∈ D
      · have hmem : (u : G)*g ∈ exactDomain (H a) := hu
        rw [Set.indicator_of_mem hu]
        change (exactDomain (H a)).indicator F ((u : G)*g) = F g
        rw [Set.indicator_of_mem hmem]
        simp only [F,inverseCoset_subgroup_mul]
      · have hmem : (u : G)*g ∉ exactDomain (H a) := hu
        rw [Set.indicator_of_notMem hu]
        change (exactDomain (H a)).indicator F ((u : G)*g) = 0
        rw [Set.indicator_of_notMem hmem]
    have hD : MeasurableSet D :=
      (measurableSet_exactDomain (H a)).preimage (measurable_subtype_coe.mul measurable_const)
    rw [he,lintegral_indicator_const hD]
    change F g * η {u : C a | (u : G)*g ∈ exactDomain (H a)} = _
    rw [slice_measure σ n a η g,mul_comm]
  calc
    _ = ∫⁻ q,f (centralizerQuotientProjection σ n a q) ∂leftQuotientMeasure (H a) μ :=
      lintegral_map hf (measurable_centralizerQuotientProjection σ n a)
    _ = ∫⁻ g, FD g ∂μ := by
      rw [leftQuotientMeasure]
      have hm : Measurable (fun q => f (centralizerQuotientProjection σ n a q)) :=
        hf.comp (measurable_centralizerQuotientProjection σ n a)
      rw [lintegral_map hm (measurable_inverseCoset (H a))]
      have he : (fun g => f (centralizerQuotientProjection σ n a (inverseCoset (H a) g))) = F := by
        funext g
        simp [centralizerQuotientProjection,F,descend_inverseCoset]
      rw [he,← lintegral_indicator (measurableSet_exactDomain (H a))]
    _ = ∫⁻ q,leftAverage (C a) η FD q ∂ν :=
      (lintegral_quotientMeasureLCSC (C a) μ η (ambientNormOneTwistedCentralizer_closed σ n a) hFD).symm
    _ = ambientCentralizerVolume σ n a η * (∫⁻ q,f q ∂ν) := by
      rw [hAvg,lintegral_const_mul _ hf]
    _ = _ := by rw [lintegral_smul_measure,smul_eq_mul]

/-- The usual orbital map on the full ambient centralizer quotient,
with the same actual matrix point as the rational orbital map. -/
def ambientTwistedOrbitalMap (a : B) : G ⧸ C a → G :=
  descend (C a) (rationalTwistedOrbitalPoint σ n a) (by
    intro u g
    have hu := (mem_ambientNormOneTwistedCentralizer_iff σ n).mp u.property
    unfold rationalTwistedOrbitalPoint
    rw [_root_.mul_inv_rev,map_mul]
    calc
      _ = g⁻¹*(u : G)⁻¹*(rationalNormOneGL n E a*galNormOne σ n (u : G))*galNormOne σ n g := by group
      _ = _ := by rw [hu]; group)

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem measurable_ambientTwistedOrbitalMap (a : B) :
    Measurable (ambientTwistedOrbitalMap σ n a) :=
  measurable_descend _ (measurable_rationalTwistedOrbitalPoint σ n a) _

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem rationalTwistedOrbitalMap_factor (a : B) :
    rationalTwistedOrbitalMap σ n a =
      ambientTwistedOrbitalMap σ n a ∘ centralizerQuotientProjection σ n a := by
  funext q
  obtain ⟨g,rfl⟩ := inverseCoset_surj (H a) q
  simp [ambientTwistedOrbitalMap,rationalTwistedOrbitalMap,centralizerQuotientProjection,descend_inverseCoset]

/-- The invariant quotient measure normalized by the two actual Haar measures. -/
def ambientTwistedQuotientMeasure (a : B) (ha : regularEllipticNorm σ n hσ a)
    (μ : Measure G) [μ.IsHaarMeasure] (η : Measure (C a)) [η.IsHaarMeasure] :
    Measure (G ⧸ C a) :=
  let _ : IsMulRightInvariant η := ambientCentralizer_haar_right σ n hσ a ha η
  quotientMeasureLCSC (C a) μ η (ambientNormOneTwistedCentralizer_closed σ n a)

omit [NumberField F] in
/-- Right invariance of the actual ambient quotient measure in the
canonical determinant-module-one adelic group. -/
theorem ambientTwistedQuotientMeasure_rightTranslation (a : B)
    (ha : regularEllipticNorm σ n hσ a) (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (C a)) [η.IsHaarMeasure] (g : G) :
    Measure.map (g⁻¹ • ·) (ambientTwistedQuotientMeasure σ n hσ a ha μ η) =
      ambientTwistedQuotientMeasure σ n hσ a ha μ η := by
  let : IsMulRightInvariant η := ambientCentralizer_haar_right σ n hσ a ha η
  exact quotientMeasureLCSC_rightTranslation (C a) μ η
    (ambientNormOneTwistedCentralizer_closed σ n a) g

omit [NumberField F] in
/-- Actual rational orbital image measure equals the ambient image
measure multiplied by the centralizer covolume. -/
theorem rationalTwistedOrbitalMeasure_factor (a : B)
    (ha : regularEllipticNorm σ n hσ a) (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (C a)) [η.IsHaarMeasure] :
    (leftQuotientMeasure (H a) μ).map (rationalTwistedOrbitalMap σ n a) =
      ambientCentralizerVolume σ n a η •
        (ambientTwistedQuotientMeasure σ n hσ a ha μ η).map
          (ambientTwistedOrbitalMap σ n a) := by
  rw [rationalTwistedOrbitalMap_factor,← Measure.map_map
    (measurable_ambientTwistedOrbitalMap σ n a) (measurable_centralizerQuotientProjection σ n a)]
  rw [centralizerQuotientProjection_map σ n hσ a ha μ η,Measure.map_smul]
  · rfl
  · exact (measurable_ambientTwistedOrbitalMap σ n a).aemeasurable

omit [NumberField F] in
/-- The genuine complex orbital integral identity. No integrability
assumption is needed for the equality of totalized Bochner integrals,
while the compact-support corollary supplies integrability separately. -/
theorem integral_rationalTwistedOrbital_factor (a : B)
    (ha : regularEllipticNorm σ n hσ a) (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (C a)) [η.IsHaarMeasure] {f : G → ℂ} (hf : Measurable f) :
    (∫ q, f (rationalTwistedOrbitalMap σ n a q) ∂leftQuotientMeasure (H a) μ) =
      (ambientCentralizerVolume σ n a η).toReal •
        (∫ q, f (ambientTwistedOrbitalMap σ n a q) ∂ambientTwistedQuotientMeasure σ n hσ a ha μ η) := by
  rw [← integral_map (measurable_rationalTwistedOrbitalMap σ n a).aemeasurable
    hf.aestronglyMeasurable, rationalTwistedOrbitalMeasure_factor σ n hσ a ha μ η,
    integral_smul_measure,
    integral_map (measurable_ambientTwistedOrbitalMap σ n a).aemeasurable hf.aestronglyMeasurable]

/-- The true geometric regular elliptic diagonal identity with actual
ambient centralizer quotient measures and actual rational covolumes.
The Haar family can be chosen independently on each centralizer; the
product is independent of those normalizations by the measure identity. -/
theorem integral_regularEllipticKernel_ambient (μ : Measure G) [μ.IsHaarMeasure]
    (η : ∀ a : B, Measure (C a)) (hη : ∀ a : B, (η a).IsHaarMeasure)
    {f : G → ℂ} (hf : Measurable f)
    (hfi : Integrable f (regularEllipticKernelMeasure σ n hσ μ)) :
    (∫ q, regularEllipticKernel σ n hσ f q ∂normOneAutomorphicMeasure n μ) =
      ∑' c : @MulAction.orbitRel.Quotient B B _
          (frobTwistAction (glCoefficients n σ)),
        if ha : regularEllipticNorm σ n hσ c.out then
          let _ := hη c.out
          (ambientCentralizerVolume σ n c.out (η c.out)).toReal •
          (∫ q, f (ambientTwistedOrbitalMap σ n c.out q) ∂
            ambientTwistedQuotientMeasure σ n hσ c.out ha μ (η c.out))
        else 0 := by
  rw [integral_regularEllipticKernel σ n hσ μ hf hfi]
  apply tsum_congr
  intro c
  let := hη c.out
  rw [regularEllipticOrbitalFunction_eq]
  split_ifs with ha
  · exact integral_rationalTwistedOrbital_factor σ n hσ c.out ha μ (η c.out) hf
  · simp

/-- True ambient orbital integrability of compact tests, not merely a
formal identity of totalized integrals. -/
theorem integrable_ambientTwistedOrbital_research (hn : 0 < n)
    (μ : Measure G) [μ.IsHaarMeasure]
    (c : @MulAction.orbitRel.Quotient B B _ (frobTwistAction (glCoefficients n σ)))
    (ha : regularEllipticNorm σ n hσ c.out)
    (η : Measure (C c.out)) [η.IsHaarMeasure]
    {f : G → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hPres : ∀ g : G, (dxVec (Fin n) E).map (vectorEquiv n g.val) = dxVec (Fin n) E) :
    Integrable (f ∘ ambientTwistedOrbitalMap σ n c.out)
      (ambientTwistedQuotientMeasure σ n hσ c.out ha μ η) := by
  have hfi := integrable_regularEllipticKernelMeasure_research σ n hσ μ hf hn hfs hPres
  have hI := integrable_regularEllipticOrbitalFunction σ n hσ μ hfi c
  rw [regularEllipticOrbitalFunction_eq,ite_eq_left ha] at hI
  have hp := (integrable_map_measure hf.measurable.aestronglyMeasurable
    (measurable_rationalTwistedOrbitalMap σ n c.out).aemeasurable).mpr hI
  rw [rationalTwistedOrbitalMeasure_factor σ n hσ c.out ha μ η] at hp
  have hV₀ := ambientCentralizerVolume_ne_zero σ n c.out η
  have hVfin := (ambientCentralizerVolume_lt_top_research σ n hσ hn c.out ha η hPres).ne
  exact ((integrable_smul_measure hV₀ hVfin).mp hp).comp_measurable
    (measurable_ambientTwistedOrbitalMap σ n c.out)

/-- Geometric elliptic trace of any compact continuous test, with
coherent ambient quotient Haar measures. -/
theorem integral_regularEllipticKernel_ambient_compact_research (μ : Measure G) [μ.IsHaarMeasure]
    (η : ∀ a : B, Measure (C a)) (hη : ∀ a : B, (η a).IsHaarMeasure)
    {f : G → ℂ} (hf : Continuous f) (hn : 0 < n) (hfs : HasCompactSupport f)
    (hPres : ∀ g : G, (dxVec (Fin n) E).map (vectorEquiv n g.val) = dxVec (Fin n) E) :
    (∫ q, regularEllipticKernel σ n hσ f q ∂normOneAutomorphicMeasure n μ) =
      ∑' c : @MulAction.orbitRel.Quotient B B _
          (frobTwistAction (glCoefficients n σ)),
        if ha : regularEllipticNorm σ n hσ c.out then
          let _ := hη c.out
          (ambientCentralizerVolume σ n c.out (η c.out)).toReal •
          (∫ q, f (ambientTwistedOrbitalMap σ n c.out q) ∂
            ambientTwistedQuotientMeasure σ n hσ c.out ha μ (η c.out))
        else 0 :=
  integral_regularEllipticKernel_ambient σ n hσ μ η hη hf.measurable
    (integrable_regularEllipticKernelMeasure_research σ n hσ μ hf hn hfs hPres)

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
