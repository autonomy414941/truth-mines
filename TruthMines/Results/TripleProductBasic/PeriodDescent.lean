/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupValue
public import TruthMines.Results.TripleProductBasic.Slice
public import TruthMines.Results.TripleProductBasic.Statement.Period
public import TruthMines.Results.TripleProductBasic.WhittakerMatrix

/-!
# Descent, rescaling and integration in angles
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

/-!
## Cancellation of the top roots in every matrix frame
-/

section

variable {v} {χ : Scale v} {α : Satake} {W : Functions v} {F : Bundle v}
  {b : Physical v} {f : Section v}

@[expose] public def linear (z : Free v) : LocalField v := z.2 + ∑ i, z.1 i

public lemma linear_free (u : Uppers v) (h : ShortUppers v) :
    linear (free u h) = ∑ i, lastRoot u i := by
  simp only [linear,free,Pi.sub_apply,sum_sub_distrib]
  abel

private lemma cancel_phase (χ : Scale v) (a b : LocalField v) :
    phase v χ a * phase v (opposite v χ) (a + b) =
      phase v (opposite v χ) b := by
  have hn : phase v χ a = phase v (opposite v χ) (-a) := by
    change (Place.fin v).psi (χ.val.val * a) = (Place.fin v).psi ((-χ.val.val) * (-a))
    rw [neg_mul_neg]
  rw [hn,← AddChar.map_add_eq_mul,neg_add_cancel_left]

namespace Level

variable (m : Level) (P : Parameters) (u : Uppers v) (h : ShortUppers v) (k : KParts v)

public lemma eta_frame :
    eta v P (m.frame u h k) = eta v P (m.torus v) := by
  have ht : (m.frame u h k).2.2.toAdd = (m.torus v).2.2.toAdd := m.frameTime u h k
  have hd (i) : v.ord (Gn.det ((m.frame u h k).2.1 i)) = v.ord (Gn.det ((m.torus v).2.1 i)) := by
    change v.ord (Gn.det ((h i).val * iwasawaDiagonal v (m.H i) * (k.2 i).val)) =
      v.ord (Gn.det (iwasawaDiagonal v (m.H i)))
    rw [map_mul,map_mul,short_det,one_mul,FinPlace.ord_mul,
      GodementJacquet.determinant_order_eq_zero_of_integral v _ (k.2 i).property,add_zero]
  simp only [eta,grade,ht,hd,frameOrder,order_torus]

public lemma whittaker_frame (hw : unramified v (opposite v χ) α W) :
    (∏ i, W i ((m.frame u h k).1 i)) =
      phase v (opposite v χ) (start u + linear (free u h)) *
        ∏ i, W i (iwasawaDiagonal v (m.L i)) := by
  rw [linear_free,start,← sum_add_distrib,phase_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change W i ((u i).val * iwasawaDiagonal v (m.L i) * (k.1 i).val) = _
  rw [(hw i).1.right,two_roots (hw i).1]
  rfl

@[expose] public def layer (χ : Scale v) (W : Functions v) (f : Section v) (z : Free v) : ℂ :=
  eta v P (m.torus v) * m.amplitude v f z *
    (phase v (opposite v χ) (linear z) * ∏ i, W i (iwasawaDiagonal v (m.L i)))

public lemma period_frame (hw : unramified v (opposite v χ) α W)
    (hb : Extends F b) (hf : Lifts (opposite v χ) f F) :
    period v P W b (m.frame u h k) = m.layer P χ W f (free u h) := by
  rw [period,eta_frame,m.generator_frame hb hf,m.whittaker_frame u h k hw,layer,
    ← cancel_phase χ (start u) (linear (free u h))]
  ring

end Level

end

/-!
## Unipotent descent and right compact invariance of the period
-/

section

variable {v} {χ : Scale v} {α : Satake} {W : Functions v} {F : Bundle v}
  {b : Physical v} {f : Section v} (P : Parameters)
  (hw : unramified v (opposite v χ) α W) (hb : Extends F b) (hf : Lifts (opposite v χ) f F)

include hw hb hf

public lemma period_compact (k : KParts v) (g : Gamma v) :
    period v P W b (g * pack v k) = period v P W b g := by
  obtain ⟨u,h,m,k',rfl⟩ := decompose v g
  have he : pack v k' * pack v k = pack v (k'*k) := Prod.ext rfl (Prod.ext rfl (one_mul _))
  rw [mul_assoc _ (pack v k'),he,← Level.frame,← Level.frame,
    m.period_frame P u h (k'*k) hw hb hf,m.period_frame P u h k' hw hb hf]

public lemma period_stabilizer (u : Uppers v) (h : ShortUppers v) (hz : free u h = 0)
    (g : Gamma v) :
    period v P W b (upper v u h * g) = period v P W b g := by
  obtain ⟨u',h',m,k,rfl⟩ := decompose v g
  rw [← mul_assoc,← mul_assoc,← upper_mul,← Level.frame,← Level.frame,
    m.period_frame P _ _ _ hw hb hf,m.period_frame P _ _ _ hw hb hf,free_mul,hz,zero_add]

public lemma period_coordinates (m : Level) (u : Uppers v) (h : ShortUppers v) (k : KParts v)
    (z : Free v) :
    onGroup v (period v P W b) (m.frame u h k,z) = m.layer P χ W f (z + free u h) := by
  obtain ⟨u',h',he,_,hz⟩ := input_exists z
  rw [onGroup,he,Level.frame,← mul_assoc,← mul_assoc,← upper_mul,← Level.frame,
    m.period_frame P _ _ _ hw hb hf,free_mul,hz]

public lemma period_continuous : Continuous (onGroup v (period v P W b)) := by
  have hc := (uniform_pack (period_compact P hw hb hf)).cont
  exact hc.comp ((continuous_input v).comp continuous_snd |>.mul continuous_fst)

end

/-!
## Invertibility and the action of the angular units
-/

section

attribute [local instance] free_sigma

variable {v}

private lemma reversible {F G : Free v → Free v} (hf : Measurable F) (hg : Measurable G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F) :
    MeasurableEmbedding F :=
  MeasurableEmbedding.of_measurable_inverse hf
    (by rw [Set.range_eq_univ.mpr hr.surjective]; exact MeasurableSet.univ) hg hl

variable (v)

public lemma change_embedding (a : Levels) (r : ℤ) : MeasurableEmbedding (change v a r) := by
  apply reversible (change_measure v a r).measurable (change_measure v (-a) (-r)).measurable
  · intro x
    simp [change,← mul_assoc,← power_add,power_zero]
  · intro x
    simp [change,← mul_assoc,← power_add,power_zero]

@[expose] public def unitChange (z : Angular v) (w : Angles v) (x : Free v) : Free v :=
  (fun i => z.val.val * (w i).val.val * x.1 i,z.val.val * x.2)

private lemma single_unit (z : Angular v) :
    MeasurePreserving (fun t => z.val.val * t) (unitAdditiveHaar v) (unitAdditiveHaar v) := by
  refine ⟨measurable_const_mul _,?_⟩
  rw [unitAdditiveHaar_map_mul,Place.moduleCharacter_def,
    (Place.mem_subgroup_fin v z.val).mp z.property,one_pow,inv_one,ENNReal.ofReal_one,one_smul]

public lemma unit_change (z : Angular v) (w : Angles v) :
    MeasurePreserving (unitChange v z w) (freeMeasure v) (freeMeasure v) := by
  have h : MeasurePreserving
      (fun a : Triple v => fun i => z.val.val * (w i).val.val * a i)
      (tensorHaar v) (tensorHaar v) := project_three fun i => single_unit v (z * w i)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  exact h.prod (single_unit v z)

public lemma change_inverse (z : Angular v) (w : Angles v) (x : Free v) :
    unitChange v (z⁻¹) (w⁻¹) (unitChange v z w x) = x := by
  apply Prod.ext
  · funext i
    change (z.val⁻¹).val * ((w i).val⁻¹).val * (z.val.val * (w i).val.val * x.1 i) = x.1 i
    rw [mul_assoc,mul_left_comm (((w i).val⁻¹).val),mul_assoc z.val.val,Units.inv_mul_cancel_left,
      Units.mul_inv_cancel_left]
  · exact Units.inv_mul_cancel_left _ _

public lemma unit_embedding (z : Angular v) (w : Angles v) :
    MeasurableEmbedding (unitChange v z w) := by
  apply reversible (unit_change v z w).measurable (unit_change v z⁻¹ w⁻¹).measurable
    (change_inverse v z w)
  intro x
  simpa only [inv_inv] using change_inverse v z⁻¹ w⁻¹ x

end

/-!
## Removing both compact angular integrations
-/

section

attribute [local instance] free_sigma

variable {v} {f : Section v} (x : Base) (z : Angular v) (w : Angles v)

public lemma unit_section (hs : spherical v f) (c : Free v) :
    f x 1 (unitChange v z w c).1 (unitChange v z w c).2 = f x w c.1 c.2 := by
  refine hs x w 1 _ _ _ _ z.val.val (fun i => ((z * w i)⁻¹ : Angular v).val.val) 0 0
    ((Place.mem_subgroup_fin v z.val).mp z.property) (fun i => ?_) ?_
  · refine ⟨(Place.mem_subgroup_fin v _).mp (show ((z * w i)⁻¹ : Angular v).val ∈
      Place.subgroup (Place.fin v) from Subtype.property _),by simp,by simp,?_,?_⟩
    · simp only [fiber,entry,Pi.one_apply,Subgroup.coe_one,Units.val_one,mul_one,
        Subgroup.coe_inv,Subgroup.coe_mul,Units.val_inv_eq_inv_val,Units.val_mul]
      field_simp
    · simp [unitChange,Units.val_inv_eq_inv_val]
  · simp [unitChange]

public lemma unit_phase (ξ : Scale v) (p : ℤ) (c : Free v) :
    oscillator v ξ x p 1 1 (unitChange v z w c).1 (unitChange v z w c).2 =
      oscillator v ξ x p z w c.1 c.2 := by
  simp only [oscillator,joint,unitChange,fiber,entry,Pi.one_apply,Subgroup.coe_one,
    Units.val_one,mul_one]
  congr 1
  rw [mul_assoc (power v p),mul_add z.val.val,mul_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

public lemma free_integrable (hu : supported v f) (hm : smooth v f) :
    Integrable (fun c : Free v => f x w c.1 c.2) (freeMeasure v) := by
  have hc : Continuous (onChart v f x) := (hm x).continuous
  have ht := slice_compact x hu
  unfold freeMeasure tensorHaar
  apply (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (ht.isCompact.image continuous_snd)
  intro c h
  change onChart v f x (w,c) = 0
  exact image_eq_zero_of_notMem_tsupport (fun ha => h ⟨(w,c),ha,rfl⟩)

@[expose] public def localWave (ξ : Scale v) (f : Section v) (x : Base) (p : ℤ)
    (z : Angular v) (w : Angles v) (c : Free v) : ℂ :=
  f x w c.1 c.2 * oscillator v ξ x p z w c.1 c.2

variable (ξ : Scale v) (p : ℤ)

public lemma local_integrable (hu : supported v f) (hm : smooth v f) :
    Integrable (localWave ξ f x p z w) (freeMeasure v) := by
  have hc : Continuous (onChart v f x) := (hm x).continuous
  have hp : Continuous (fun c : Free v => oscillator v ξ x p z w c.1 c.2) :=
    (phase_continuous v ξ).comp (continuous_const.mul
      ((joint_continuous v x).comp (continuous_const.prodMk continuous_id)))
  have hf : Continuous (fun c : Free v => f x w c.1 c.2) :=
    hc.comp (continuous_const.prodMk continuous_id)
  apply (free_integrable x w hu hm).norm.mono' (hf.mul hp).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun c => by simp [oscillator,phase_norm]

public lemma orbital_free (hu : supported v f) (hm : smooth v f) (hs : spherical v f) :
    orbital v ξ f x p = ∫ c, localWave ξ f x p 1 1 c ∂freeMeasure v := by
  have he (z : Angular v) (w : Angles v) :
      (∫ y, ∫ d, f x w y d * oscillator v ξ x p z w y d
        ∂unitAdditiveHaar v ∂tensorHaar v) =
      ∫ c, localWave ξ f x p 1 1 c ∂freeMeasure v := by
    let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
    have hi := local_integrable x z w ξ p hu hm
    unfold freeMeasure at hi
    rw [← (unit_change v z w).integral_comp (unit_embedding v z w)]
    refine (integral_prod _ hi).symm.trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => by
      simp only [localWave,unit_phase,unit_section x z w hs])
  simp only [orbital,he,integral_const,Measure.real,angular_univ,angle_univ,
    ENNReal.toReal_one,one_smul]

public lemma fiber_free (hu : supported v f) (hm : smooth v f) (hs : spherical v f) :
    fiberNorm v f x = ∫ c : Free v, ‖f x 1 c.1 c.2‖ ∂freeMeasure v := by
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  have h := (slice_integrable x hu hm).norm
  have he (w : Angles v) :
      (∫ c : Free v, ‖f x w c.1 c.2‖ ∂freeMeasure v) =
      ∫ c : Free v, ‖f x 1 c.1 c.2‖ ∂freeMeasure v := by
    conv_rhs => rw [← (unit_change v 1 w).integral_comp (unit_embedding v 1 w)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => by
      simp only [unit_section x 1 w hs])
  change Integrable _ ((angularHaar v).prod (freeMeasure v)) at h
  rw [fiberNorm]
  change (∫ a, ‖onChart v f x a‖ ∂(angularHaar v).prod (freeMeasure v)) = _
  rw [integral_prod _ h]
  simp only [onChart,he,integral_const,probReal_univ,one_smul]

end

end Fourier

end TruthMines.Results.TripleProductBasic
