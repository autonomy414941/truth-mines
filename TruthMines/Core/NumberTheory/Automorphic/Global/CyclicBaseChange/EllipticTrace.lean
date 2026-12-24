/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticKernel
public import TruthMines.Core.MeasureTheory.DiscreteQuotient.Nested
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The actual regular elliptic geometric trace on rational centralizer quotients -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open NumberField Set Function _root_.MeasureTheory _root_.MeasureTheory.Measure Topology MulAction
open scoped Classical ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.CompactOpenWeil
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
variable (σ : Gal(E/F)) (n : ℕ) (hσ : Subgroup.zpowers σ = ⊤)
local notation "G" => normOneGL n E
local notation "B" => Matrix.GeneralLinearGroup (Fin n) E
local notation "ι" => rationalNormOneGL n E
local notation "Γ" => MonoidHom.range (rationalNormOneGL n E)
local notation "Q" => normOneAutomorphicQuotient n E
local notation "α" => galNormOne σ n
local notation "β" => glCoefficients n σ
local notation "Classes" => @MulAction.orbitRel.Quotient B B _ (frobTwistAction β)
local notation "J" => @MulAction.stabilizer B B _ (frobTwistAction β)
/-- The image of the native rational twisted stabilizer in the actual
norm-one adelic matrix group. -/
abbrev normOneRationalTwistedCentralizer (a : B) : Subgroup G :=
  Subgroup.map ι (J a)

local notation "H" => normOneRationalTwistedCentralizer σ n

omit [NumberField F] [NumberField E] [FiniteDimensional F E] [IsGalois F E] in
/-- The native orbit relation used for the trace is exactly the previous
rational twisted norm-class relation. -/
theorem rationalTwistedOrbitRel_eq :
    @MulAction.orbitRel B B _ (frobTwistAction β) = cyclicTwistedSetoid σ n := by
  ext a b
  change (∃ g : B, g*b*(β g)⁻¹=a) ↔ _
  rw [cyclicTwistedSetoid_iff]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    change g*b*(β g)⁻¹=a at hg
    rw [← hg]
    group
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    rw [← hg]
    group

omit [NumberField F] [NumberField E] [FiniteDimensional F E] [IsGalois F E] in
/-- The stabilizer is precisely the canonical rational twisted centralizer. -/
theorem rationalTwistedStabilizer_eq (a : B) : J a = twistedCentralizer σ n a := by
  rw [stabilizer_frobTwistAction,twistedCentralizer_eq_fixedGroup]

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
private theorem centralizer_map_le (a : B) : H a ≤ Γ := by
  rintro x ⟨b,hb,rfl⟩
  exact ⟨b,rfl⟩

instance normOneRationalTwistedCentralizer_discrete (a : B) : DiscreteTopology (H a) :=
  SetLike.isDiscrete_iff_discreteTopology.mp
    ((SetLike.isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Γ)).mono
      (centralizer_map_le σ n a))

instance normOneRationalTwistedCentralizer_countable (a : B) : Countable (H a) :=
  (show Function.Injective (fun x : H a =>
      (⟨x.val,centralizer_map_le σ n a x.property⟩ : Γ))
    from fun _x _y h => Subtype.ext (congrArg (fun z : Γ => z.val) h)).countable

local instance : Countable B :=
  (show Function.Injective (fun a : B => (⟨ι a,⟨a,rfl⟩⟩ : Γ))
    from fun _a _b h => rationalNormOneGL_injective (E:=E) n (congrArg Subtype.val h)).countable

/-- The actual twisted orbital point in the same norm-one group. -/
def rationalTwistedOrbitalPoint (a : B) (g : G) : G := g⁻¹*ι a*α g

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem measurable_rationalTwistedOrbitalPoint (a : B) :
    Measurable (rationalTwistedOrbitalPoint σ n a) :=
  ((continuous_inv.mul continuous_const).mul (continuous_galNormOne σ n)).measurable

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem rationalTwistedOrbitalPoint_invariant (a : B) (u : H a) (g : G) :
    rationalTwistedOrbitalPoint σ n a ((u : G)*g) = rationalTwistedOrbitalPoint σ n a g := by
  obtain ⟨b,hb,hr⟩ := u.property
  rw [rationalTwistedStabilizer_eq] at hb
  have he := mem_twistedCentralizer_iff.mp hb
  have he' : ι a * α (ι b) = ι b * ι a := by
    rw [galNormOne_rational,← map_mul,← map_mul,he]
  unfold rationalTwistedOrbitalPoint
  rw [← hr,_root_.mul_inv_rev,map_mul]
  calc
    _ = g⁻¹*(ι b)⁻¹*(ι a*α (ι b))*α g := by group
    _ = _ := by rw [he']; group

/-- Actual left quotient by the image of the rational twisted centralizer,
distinct from the local ambient adelic centralizer quotient. -/
def rationalTwistedOrbitalMap (a : B) : G ⧸ H a → G :=
  descend (H a) (rationalTwistedOrbitalPoint σ n a) (rationalTwistedOrbitalPoint_invariant σ n a)

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem measurable_rationalTwistedOrbitalMap (a : B) :
    Measurable (rationalTwistedOrbitalMap σ n a) :=
  measurable_descend _ (measurable_rationalTwistedOrbitalPoint σ n a) _

omit [NumberField F] in
theorem regularEllipticTerm_centralizer_invariant {W : Type*} [Zero W] (f : G → W) (a : B)
    (u : H a) (g : G) :
    regularEllipticTerm σ n hσ f a ((u : G)*g) = regularEllipticTerm σ n hσ f a g := by
  unfold regularEllipticTerm
  change (if regularEllipticNorm σ n hσ a then f (rationalTwistedOrbitalPoint σ n a ((u : G)*g)) else 0) =
    (if regularEllipticNorm σ n hσ a then f (rationalTwistedOrbitalPoint σ n a g) else 0)
  rw [rationalTwistedOrbitalPoint_invariant]

omit [NumberField F] in
private theorem measurable_term {W : Type*} [Zero W] [MeasurableSpace W]
    {f : G → W} (hf : Measurable f) (a : B) :
    Measurable (regularEllipticTerm σ n hσ f a) := by
  unfold regularEllipticTerm
  split_ifs
  · exact hf.comp (measurable_rationalTwistedOrbitalPoint σ n a)
  · exact measurable_const

/-- A rational-centralizer orbital test, with zero on nonelliptic classes. -/
def regularEllipticOrbitalFunction {W : Type*} [Zero W] (f : G → W) (a : B) :
    G ⧸ H a → W :=
  descend (H a) (regularEllipticTerm σ n hσ f a) (regularEllipticTerm_centralizer_invariant σ n hσ f a)

omit [NumberField F] in
theorem regularEllipticOrbitalFunction_eq {W : Type*} [Zero W] (f : G → W) (a : B) :
    regularEllipticOrbitalFunction σ n hσ f a =
      if regularEllipticNorm σ n hσ a then f ∘ rationalTwistedOrbitalMap σ n a else 0 := by
  funext q
  obtain ⟨g,rfl⟩ := inverseCoset_surj (H a) q
  by_cases ha : regularEllipticNorm σ n hσ a <;>
    simp [regularEllipticOrbitalFunction,regularEllipticTerm,rationalTwistedOrbitalMap,rationalTwistedOrbitalPoint,ha]

/-- Genuine rational orbit-stabilizer regrouping of the nonnegative
elliptic twisted diagonal. -/
theorem regularEllipticKernel_class_sum (f : G → ℝ≥0∞) (g : G) :
    regularEllipticKernelAmbient σ n hσ f g =
      ∑' c : Classes, ∑' q : B ⧸ J c.out, regularEllipticTerm σ n hσ f c.out (ι q.out⁻¹*g) := by
  let : MulAction B B := frobTwistAction β
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer B B
  unfold regularEllipticKernelAmbient
  calc
    _ = ∑' z : Σ c : Classes, B ⧸ J c.out, regularEllipticTerm σ n hσ f (e.symm z) g :=
      (e.symm.tsum_eq _).symm
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro c
      apply tsum_congr
      intro q
      have he : e.symm ⟨c,q⟩ = MulAction.ofQuotientStabilizer B c.out q := rfl
      have hq : MulAction.ofQuotientStabilizer B c.out q =
          q.out*c.out*(β q.out)⁻¹ := by
        calc
          _ = MulAction.ofQuotientStabilizer B c.out (QuotientGroup.mk q.out) :=
            congrArg _ (Quotient.out_eq' q).symm
          _ = _ := rfl
      rw [he,hq]
      rw [regularEllipticTerm_translate σ n hσ f c.out q.out⁻¹ g,inv_inv,map_inv]

/-- Exact nonnegative geometric trace unfolding on actual rational
centralizer quotients, with the native counting-fiber Haar normalization.
No absolute convergence is asserted by this extended integral identity. -/
theorem lintegral_regularEllipticKernel (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, regularEllipticKernel σ n hσ f q ∂normOneAutomorphicMeasure n μ) =
      ∑' c : Classes, ∫⁻ q, regularEllipticOrbitalFunction σ n hσ f c.out q ∂leftQuotientMeasure (H c.out) μ := by
  let Fc (c : Classes) := leftAverage Γ Measure.count
    ((exactDomain (H c.out)).indicator (regularEllipticTerm σ n hσ f c.out))
  have hm (c : Classes) : Measurable (Fc c) := measurable_leftAverage Measure.count
    ((measurable_term σ n hσ hf c.out).indicator (measurableSet_exactDomain (H c.out)))
  have he : regularEllipticKernel σ n hσ f = fun q => ∑' c : Classes, Fc c q := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj Γ q
    rw [regularEllipticKernel,descend_inverseCoset,regularEllipticKernel_class_sum]
    apply tsum_congr
    intro c
    exact (nested_leftAverage_projection ι (rationalNormOneGL_injective (E:=E) n) (J c.out) _
      (measurable_term σ n hσ hf c.out) (regularEllipticTerm_centralizer_invariant σ n hσ f c.out) g).symm
  rw [he,lintegral_tsum (fun c => (hm c).aemeasurable)]
  apply tsum_congr
  intro c
  exact (lintegral_nested_quotient ι (J c.out) μ _
    (measurable_term σ n hσ hf c.out) (regularEllipticTerm_centralizer_invariant σ n hσ f c.out)).symm

/-- The actual positive image measure of all regular elliptic rational terms. -/
def regularEllipticKernelMeasure (μ : Measure G) : Measure G :=
  Measure.sum fun a : B =>
    if regularEllipticNorm σ n hσ a then
      (μ.restrict (exactDomain Γ)).map (rationalTwistedOrbitalPoint σ n a) else 0

/-- Geometric measure: the sum of actual rational centralizer orbit
pushforwards for regular elliptic twisted classes, in the same Haar normalization. -/
def regularEllipticGeometricMeasure (μ : Measure G) : Measure G :=
  Measure.sum fun c : Classes =>
    if regularEllipticNorm σ n hσ c.out then
      (leftQuotientMeasure (H c.out) μ).map (rationalTwistedOrbitalMap σ n c.out) else 0

/-- Nonnegative integration against the kernel measure is the actual
elliptic diagonal integral. -/
theorem lintegral_regularEllipticKernelMeasure (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂regularEllipticKernelMeasure σ n hσ μ) =
      ∫⁻ q, regularEllipticKernel σ n hσ f q ∂normOneAutomorphicMeasure n μ := by
  let μD := μ.restrict (exactDomain Γ)
  have hd : Measurable (regularEllipticKernel σ n hσ f) :=
    measurable_descend _ (Measurable.tsum fun a => measurable_term σ n hσ hf a) _
  rw [regularEllipticKernelMeasure,lintegral_sum_measure]
  have he (a : B) :
      (∫⁻ x, f x ∂(if regularEllipticNorm σ n hσ a then μD.map (rationalTwistedOrbitalPoint σ n a) else 0)) =
        ∫⁻ g, regularEllipticTerm σ n hσ f a g ∂μD := by
    by_cases ha : regularEllipticNorm σ n hσ a
    · simp [ha,lintegral_map hf (measurable_rationalTwistedOrbitalPoint σ n a),regularEllipticTerm,rationalTwistedOrbitalPoint]
    · simp [ha,regularEllipticTerm]
  change (∑' a : B, ∫⁻ x, f x ∂(if regularEllipticNorm σ n hσ a then μD.map (rationalTwistedOrbitalPoint σ n a) else 0)) = _
  rw [tsum_congr he]
  rw [← lintegral_tsum (fun a => (measurable_term σ n hσ hf a).aemeasurable)]
  rw [normOneAutomorphicMeasure,leftQuotientMeasure,lintegral_map hd (measurable_inverseCoset Γ)]
  simp only [regularEllipticKernel,descend_inverseCoset,regularEllipticKernelAmbient]
  rfl

/-- Equality of native positive measures, including all elliptic
twisted conjugacy classes and their true rational centralizer quotients. -/
theorem regularEllipticKernelMeasure_eq_geometric (μ : Measure G) [μ.IsHaarMeasure] :
    regularEllipticKernelMeasure σ n hσ μ = regularEllipticGeometricMeasure σ n hσ μ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_regularEllipticKernelMeasure σ n hσ μ hf,lintegral_regularEllipticKernel σ n hσ μ hf,
    regularEllipticGeometricMeasure,lintegral_sum_measure]
  apply tsum_congr
  intro c
  rw [regularEllipticOrbitalFunction_eq]
  by_cases hc : regularEllipticNorm σ n hσ c.out
  · simp [hc,lintegral_map hf (measurable_rationalTwistedOrbitalMap σ n c.out)]
  · simp [hc]

/-- The actual Bochner geometric identity for an absolutely integrable
test on the elliptic counting kernel measure. -/
theorem integral_regularEllipticKernel (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : Measurable f)
    (hfi : Integrable f (regularEllipticKernelMeasure σ n hσ μ)) :
    (∫ q, regularEllipticKernel σ n hσ f q ∂normOneAutomorphicMeasure n μ) =
      ∑' c : Classes, ∫ q, regularEllipticOrbitalFunction σ n hσ f c.out q ∂leftQuotientMeasure (H c.out) μ := by
  let μD := μ.restrict (exactDomain Γ)
  have hd : Measurable (regularEllipticKernel σ n hσ f) :=
    measurable_descend _ (Measurable.tsum fun a => measurable_term σ n hσ hf a) _
  have hnorm :
      (∑' a : B, ∫⁻ g, ‖regularEllipticTerm σ n hσ f a g‖ₑ ∂μD) =
      ∫⁻ x, ‖f x‖ₑ ∂regularEllipticKernelMeasure σ n hσ μ := by
    rw [regularEllipticKernelMeasure,lintegral_sum_measure]
    apply tsum_congr
    intro a
    by_cases ha : regularEllipticNorm σ n hσ a
    · simp [ha,regularEllipticTerm,rationalTwistedOrbitalPoint,
        lintegral_map (hf.enorm) (measurable_rationalTwistedOrbitalPoint σ n a),μD]
    · simp [ha,regularEllipticTerm]
  have hfi' : Integrable f (regularEllipticGeometricMeasure σ n hσ μ) :=
    (regularEllipticKernelMeasure_eq_geometric σ n hσ μ) ▸ hfi
  calc
    _ = ∫ g, ∑' a : B, regularEllipticTerm σ n hσ f a g ∂μD := by
      rw [normOneAutomorphicMeasure,leftQuotientMeasure,
        integral_map (measurable_inverseCoset Γ).aemeasurable hd.aestronglyMeasurable]
      simp only [regularEllipticKernel,descend_inverseCoset,regularEllipticKernelAmbient]
      rfl
    _ = ∑' a : B, ∫ g, regularEllipticTerm σ n hσ f a g ∂μD := by
      apply integral_tsum (fun a => (measurable_term σ n hσ hf a).aestronglyMeasurable)
      rw [hnorm]
      exact hfi.hasFiniteIntegral.ne
    _ = ∫ x,f x ∂regularEllipticKernelMeasure σ n hσ μ := by
      unfold regularEllipticKernelMeasure at hfi ⊢
      rw [integral_sum_measure hfi]
      apply tsum_congr
      intro a
      by_cases ha : regularEllipticNorm σ n hσ a
      · simp [ha,regularEllipticTerm,rationalTwistedOrbitalPoint,
          integral_map (measurable_rationalTwistedOrbitalPoint σ n a).aemeasurable hf.aestronglyMeasurable,μD]
      · simp [ha,regularEllipticTerm]
    _ = ∫ x,f x ∂regularEllipticGeometricMeasure σ n hσ μ := by
      rw [regularEllipticKernelMeasure_eq_geometric]
    _ = _ := by
      unfold regularEllipticGeometricMeasure at hfi' ⊢
      rw [integral_sum_measure hfi']
      apply tsum_congr
      intro c
      rw [regularEllipticOrbitalFunction_eq]
      by_cases hc : regularEllipticNorm σ n hσ c.out
      · simp [hc,integral_map (measurable_rationalTwistedOrbitalMap σ n c.out).aemeasurable
          hf.aestronglyMeasurable]
      · simp [hc]

omit [NumberField F] in
private theorem regularEllipticTerm_norm (f : G → ℂ) (a : B) (g : G) :
    regularEllipticTerm σ n hσ (fun x => ‖f x‖) a g = ‖regularEllipticTerm σ n hσ f a g‖ := by
  by_cases ha : regularEllipticNorm σ n hσ a <;> simp [regularEllipticTerm,ha]

omit [NumberField F] in
private theorem regularEllipticTerm_enorm (f : G → ℂ) (a : B) (g : G) :
    regularEllipticTerm σ n hσ (fun x => ‖f x‖ₑ) a g =
      ENNReal.ofReal (regularEllipticTerm σ n hσ (fun x => ‖f x‖) a g) := by
  by_cases ha : regularEllipticNorm σ n hσ a <;> simp [regularEllipticTerm,ha,ofReal_norm]

private theorem regularEllipticKernel_enorm (f : G → ℂ) (hfs : HasCompactSupport f) (q : Q) :
    regularEllipticKernel σ n hσ (fun x => ‖f x‖ₑ) q =
      ENNReal.ofReal (regularEllipticKernel σ n hσ (fun x => ‖f x‖) q) := by
  obtain ⟨g,rfl⟩ := inverseCoset_surj Γ q
  obtain ⟨T,hT⟩ := regularEllipticTerm_finite_window σ n hσ
    (isCompact_singleton (x:=g)) hfs (subset_closure : Function.support f ⊆ tsupport f)
  have hs : Summable (fun a => regularEllipticTerm σ n hσ (fun x => ‖f x‖) a g) :=
    summable_of_ne_finset_zero (s:=T) fun a ha => by
      rw [regularEllipticTerm_norm,hT g (Set.mem_singleton g) a ha,norm_zero]
  simp only [regularEllipticKernel,descend_inverseCoset,regularEllipticKernelAmbient,regularEllipticTerm_enorm]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun a => by rw [regularEllipticTerm_norm]; exact norm_nonneg _) hs).symm

/-- An actual compactly supported continuous test is absolutely integrable
for the full regular elliptic kernel measure. The temporary determinant-Jacobian
input is exactly the one discharged in the companion support theorem. -/
theorem integrable_regularEllipticKernelMeasure_research (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : Continuous f) (hn : 0 < n) (hfs : HasCompactSupport f)
    (hPres : ∀ g : G, (dxVec (Fin n) E).map (vectorEquiv n g.val) = dxVec (Fin n) E) :
    Integrable f (regularEllipticKernelMeasure σ n hσ μ) := by
  let k := regularEllipticKernel σ n hσ (fun x => ‖f x‖)
  have hI : Integrable k (normOneAutomorphicMeasure n μ) :=
    integrable_regularEllipticKernel_research σ n hσ μ hf.norm hn hfs.norm hPres
  have hnon (q : Q) : 0 ≤ k q := by
    obtain ⟨g,rfl⟩ := inverseCoset_surj Γ q
    simp only [k,regularEllipticKernel,descend_inverseCoset,regularEllipticKernelAmbient,regularEllipticTerm_norm]
    exact tsum_nonneg fun a => norm_nonneg _
  refine ⟨hf.measurable.aestronglyMeasurable,?_⟩
  change (∫⁻ x, ‖f x‖ₑ ∂regularEllipticKernelMeasure σ n hσ μ) < ∞
  rw [lintegral_regularEllipticKernelMeasure σ n hσ μ hf.measurable.enorm]
  simp_rw [regularEllipticKernel_enorm σ n hσ f hfs]
  change (∫⁻ q, ENNReal.ofReal (k q) ∂normOneAutomorphicMeasure n μ) < ∞
  simp_rw [← Real.enorm_eq_ofReal (hnon _)]
  exact hI.hasFiniteIntegral

/-- Each actual rational-centralizer orbital test is absolutely
integrable whenever the elliptic counting kernel test is. -/
theorem integrable_regularEllipticOrbitalFunction (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ}
    (hfi : Integrable f (regularEllipticKernelMeasure σ n hσ μ)) (c : Classes) :
    Integrable (regularEllipticOrbitalFunction σ n hσ f c.out) (leftQuotientMeasure (H c.out) μ) := by
  have hfi' : Integrable f (regularEllipticGeometricMeasure σ n hσ μ) :=
    (regularEllipticKernelMeasure_eq_geometric σ n hσ μ) ▸ hfi
  have hi := hfi'.mono_measure (Measure.le_sum (fun a : Classes =>
    if regularEllipticNorm σ n hσ a.out then (leftQuotientMeasure (H a.out) μ).map
      (rationalTwistedOrbitalMap σ n a.out) else 0) c)
  rw [regularEllipticOrbitalFunction_eq]
  by_cases hc : regularEllipticNorm σ n hσ c.out
  · simp only [hc,ite_true] at hi ⊢
    exact hi.comp_measurable (measurable_rationalTwistedOrbitalMap σ n c.out)
  · simp [hc]

/-- Actual complex geometric elliptic trace unfolding for compact tests.
The input is the exact determinant measure law, to be proved by the
native adelic Fourier scaling rather than a trace-class hypothesis. -/
theorem integral_regularEllipticKernel_compact_research (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : Continuous f) (hn : 0 < n) (hfs : HasCompactSupport f)
    (hPres : ∀ g : G, (dxVec (Fin n) E).map (vectorEquiv n g.val) = dxVec (Fin n) E) :
    (∫ q, regularEllipticKernel σ n hσ f q ∂normOneAutomorphicMeasure n μ) =
      ∑' c : Classes, ∫ q, regularEllipticOrbitalFunction σ n hσ f c.out q ∂leftQuotientMeasure (H c.out) μ :=
  integral_regularEllipticKernel σ n hσ μ hf.measurable
    (integrable_regularEllipticKernelMeasure_research σ n hσ μ hf hn hfs hPres)

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
