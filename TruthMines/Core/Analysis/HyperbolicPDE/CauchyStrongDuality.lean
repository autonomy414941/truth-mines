module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongDifferences
import Mathlib.Tactic.Positivity

/-!
# Exact global energy duality for actual weak displacement and momentum primitives

The two-sided differences in this file allow both derivatives to be only in L².
The weights may become nondifferentiable on a null set, as in endpoint freezing.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
set_option backward.isDefEq.respectTransparency false
section Averages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Absolute integrability of the translated pairing on every finite shift strip.
This supplies Fubini for time differences without evaluating an L²-valued integral. -/
theorem shift_inner_strip_integrable (x d : Lp H 2 (volume : Measure ℝ)) (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => inner ℝ (x p.2) (d (p.2+p.1)))
      ((volume.restrict (Ioc a b)).prod volume) := by
  let X (q : ℝ × ℝ) := x q.2
  let Y (q : ℝ × ℝ) := d (q.2+q.1)
  let m := volume.restrict (Ioc a b)
  have mX : StronglyMeasurable X := (Lp.stronglyMeasurable x).comp_measurable measurable_snd
  have mY : StronglyMeasurable Y :=
    (Lp.stronglyMeasurable d).comp_measurable (measurable_snd.add measurable_fst)
  have mf : AEStronglyMeasurable (fun q : ℝ × ℝ => inner ℝ (X q) (Y q)) (m.prod volume) :=
    (mX.inner mY).aestronglyMeasurable
  let T (z : ℝ) := Lp.compMeasurePreserving (fun r : ℝ => r+z) (measurePreserving_add_right volume z) d
  have co (z : ℝ) : (fun r => T z r) =ᵐ[volume] (fun r => d (r+z)) :=
    Lp.coeFn_compMeasurePreserving d (measurePreserving_add_right volume z)
  have hi (z : ℝ) : Integrable (fun r => inner ℝ (x r) (d (r+z))) := by
    have h : Integrable (fun r => inner ℝ (x r) (T z r)) := L2.integrable_inner x (T z)
    apply h.congr
    filter_upwards [co z] with r hr
    rw [hr]
  have bound (z : ℝ) : (∫ r, ‖inner ℝ (x r) (d (r+z))‖) ≤ ‖x‖*‖d‖ := by
    calc
      _ = ∫ r, ‖inner ℝ (x r) (T z r)‖ := by
        apply integral_congr_ae
        filter_upwards [co z] with r hr
        rw [hr]
      _ ≤ ∫ r, ‖x r‖*‖T z r‖ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
          ((Lp.memLp x).norm.integrable_mul (Lp.memLp (T z)).norm)
        exact .of_forall fun r => norm_inner_le_norm _ _
      _ ≤ ‖x‖*‖T z‖ := integral_norm_product_le x (T z)
      _ = _ := by rw [show ‖T z‖ = ‖d‖ from Lp.norm_compMeasurePreserving d _]
  apply (integrable_prod_iff mf).mpr
  constructor
  · exact .of_forall hi
  · have : IsFiniteMeasure m := by dsimp [m]; infer_instance
    apply (integrable_const (μ := m) (‖x‖*‖d‖)).mono' mf.norm.integral_prod_right'
    filter_upwards with z
    change ‖∫ r, ‖inner ℝ (x r) (d (r+z))‖‖ ≤ ‖x‖*‖d‖
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact bound z

/-- Fubini between the physical time primitive and the strongly continuous L² translation
orbit. Neither point evaluation nor taking a trace is a continuous functional on L². -/
theorem shift_inner_fubini (x d : Lp H 2 (volume : Measure ℝ)) (a b : ℝ) (hab : a ≤ b) :
    (∫ t, inner ℝ (x t) (∫ z in a..b, d (t+z))) =
      ∫ z in a..b, inner ℝ x (Lp.compMeasurePreserving (fun r : ℝ => r+z)
        (measurePreserving_add_right volume z) d) := by
  have loc (t : ℝ) : IntegrableOn (fun z => d (t+z)) (Ioc a b) := by
    have f : MemLp (fun z => d (t+z)) 2 := (Lp.memLp d).comp_measurePreserving (measurePreserving_add_left volume t)
    exact ((f.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  calc
    _ = ∫ t, ∫ z in Ioc a b, inner ℝ (x t) (d (t+z)) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [intervalIntegral.integral_of_le hab]
      exact ((innerSL ℝ (x t)).integral_comp_comm (loc t)).symm
    _ = ∫ z in Ioc a b, ∫ t, inner ℝ (x t) (d (t+z)) :=
      (integral_integral_swap (shift_inner_strip_integrable x d a b)).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hab]
      apply integral_congr_ae
      filter_upwards with z
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving d (measurePreserving_add_right volume z)] with t ht
      rw [ht]
      rfl

theorem shift_inner_fubini_oriented (x d : Lp H 2 (volume : Measure ℝ)) (a b : ℝ) :
    (∫ t, inner ℝ (x t) (∫ z in a..b, d (t+z))) =
      ∫ z in a..b, inner ℝ x (Lp.compMeasurePreserving (fun r : ℝ => r+z)
        (measurePreserving_add_right volume z) d) := by
  rcases le_total a b with hab | hba
  · exact shift_inner_fubini x d a b hab
  · calc
      _ = -(∫ t, inner ℝ (x t) (∫ z in b..a, d (t+z))) := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with t
        rw [intervalIntegral.integral_symm b a,inner_neg_right]
      _ = _ := (congrArg Neg.neg (shift_inner_fubini x d b a hba)).trans (intervalIntegral.integral_symm b a).symm

/-- Two-sided difference quotients of a Bochner primitive converge weakly against *every*
physical L² test. The time-translated inner pairing is justified by genuine Fubini. -/
theorem primitive_pair_weak_quotient (x d : Lp H 2 (volume : Measure ℝ)) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ t, inner ℝ (x t) (∫ z in t..t+h, d z))
      (𝓝[≠] 0) (𝓝 (inner ℝ x d)) := by
  let T (z : ℝ) := Lp.compMeasurePreserving (fun r : ℝ => r+z) (measurePreserving_add_right volume z) d
  have hc : Continuous T := continuous_time_shift d
  have cf : Continuous (fun q : Lp H 2 (volume : Measure ℝ) => inner ℝ x q) :=
    continuous_const.inner continuous_id
  have lim := (cf.tendsto d).comp (average_translated_L2 d)
  apply lim.congr'
  apply Filter.Eventually.of_forall
  intro h
  change inner ℝ x (h⁻¹ • ∫ z in (0:ℝ)..h, T z) = _
  rw [real_inner_smul_right]
  congr 1
  calc
    _ = ∫ z in (0:ℝ)..h, inner ℝ x (T z) := by
      exact ((innerSL ℝ x).intervalIntegral_comp_comm (hc.intervalIntegrable 0 h)).symm
    _ = ∫ t, inner ℝ (x t) (∫ z in (0:ℝ)..h, d (t+z)) := (shift_inner_fubini_oriented x d 0 h).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [intervalIntegral.integral_comp_add_left,add_zero]

omit [CompleteSpace H] in
private theorem inner_pair_integrable {u v : ℝ → H} (hu : MemLp u 2) (hv : MemLp v 2) :
    Integrable (fun r => inner ℝ (u r) (v r)) := by
  apply (hu.norm.integrable_mul hv.norm).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
  exact .of_forall fun r => norm_inner_le_norm (u r) (v r)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Mixed integration by parts for the two actual Bochner primitives. Both derivatives,
but neither test smoothed in space, may be merely square integrable. -/
theorem mixed_primitive_integration_by_parts (J : K →L[ℝ] H)
    (v d : Lp K 2 (volume : Measure ℝ)) (P g : Lp H 2 (volume : Measure ℝ))
    (ip : ∀ h : ℝ, ∀ᵐ r : ℝ, J.adjoint (P (r+h)-P r) = ∫ z in r..r+h, d z)
    (iv : ∀ h : ℝ, ∀ᵐ r : ℝ, J (v (r+h)-v r) = ∫ z in r..r+h, g z) :
    inner ℝ v d = -inner ℝ P g := by
  have corr (h : ℝ) :
      (∫ r, inner ℝ (v r) (∫ z in r..r+h, d z)) =
      ∫ r, inner ℝ (P r) (∫ z in r..r+(-h), g z) := by
    have hv : MemLp (fun r => J (v r)) 2 := J.comp_memLp v
    have hvminus : MemLp (fun r => J (v (r-h))) 2 := by
      simpa only [Function.comp_def,sub_eq_add_neg] using hv.comp_measurePreserving (measurePreserving_add_right volume (-h))
    have hpplus : MemLp (fun r => P (r+h)) 2 := (Lp.memLp P).comp_measurePreserving (measurePreserving_add_right volume h)
    have swap : (∫ r, inner ℝ (J (v r)) (P (r+h))) = ∫ r, inner ℝ (P r) (J (v (r-h))) := by
      calc
        _ = ∫ r, inner ℝ (P (r+h)) (J (v ((r+h)-h))) := by
          apply integral_congr_ae
          filter_upwards with r
          rw [add_sub_cancel_right,real_inner_comm]
        _ = _ := integral_add_right_eq_self (fun r => inner ℝ (P r) (J (v (r-h)))) h
    calc
      _ = ∫ r, inner ℝ (J (v r)) (P (r+h) - P r) := by
        apply integral_congr_ae
        filter_upwards [ip h] with r hr
        rw [←hr,J.adjoint_inner_right]
      _ = (∫ r, inner ℝ (J (v r)) (P (r+h))) - ∫ r, inner ℝ (J (v r)) (P r) := by
        simp only [inner_sub_right]
        exact integral_sub (inner_pair_integrable hv hpplus) (inner_pair_integrable hv (Lp.memLp P))
      _ = (∫ r, inner ℝ (P r) (J (v (r-h)))) - ∫ r, inner ℝ (P r) (J (v r)) := by
        rw [swap]
        congr 1
        apply integral_congr_ae
        exact .of_forall fun _ => real_inner_comm _ _
      _ = ∫ r, inner ℝ (P r) (J (v (r-h)-v r)) := by
        simp only [map_sub,inner_sub_right]
        exact (integral_sub (inner_pair_integrable (Lp.memLp P) hvminus) (inner_pair_integrable (Lp.memLp P) hv)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [iv (-h)] with r hr
        rw [sub_eq_add_neg r h,hr]
  have negfilter : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh
  have rhs := ((primitive_pair_weak_quotient P g).comp negfilter).neg
  apply tendsto_nhds_unique (primitive_pair_weak_quotient v d)
  apply rhs.congr'
  filter_upwards with h
  change -((-h)⁻¹ * _) = h⁻¹ * _
  rw [corr h,inv_neg,neg_mul,neg_neg]

end Averages

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def timeTranslate (h : ℝ) (x : Lp E 2 (volume : Measure ℝ)) :=
  Lp.compMeasurePreserving (fun r : ℝ => r+h) (measurePreserving_add_right volume h) x

def timeCentral (h : ℝ) (x : Lp E 2 (volume : Measure ℝ)) :=
  h⁻¹ • (timeTranslate h x - timeTranslate (-h) x)

/-- A.e. representatives for the signed centered quotient (twice the usual normalization). -/
theorem timeCentral_ae (h : ℝ) (x : Lp E 2 (volume : Measure ℝ)) :
    (⇑(timeCentral h x)) =ᵐ[volume] fun r => h⁻¹ • (x (r+h)-x (r+(-h))) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (timeTranslate h x - timeTranslate (-h) x),
    Lp.coeFn_sub (timeTranslate h x) (timeTranslate (-h) x),
    Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume h),
    Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume (-h))]
    with r h₁ h₂ h₃ h₄
  change timeCentral h x r = h⁻¹ • _ at h₁
  change (timeTranslate h x - timeTranslate (-h) x) r = timeTranslate h x r - timeTranslate (-h) x r at h₂
  change timeTranslate h x r = x (r+h) at h₃
  change timeTranslate (-h) x r = x (r+(-h)) at h₄
  rw [h₁,h₂,h₃,h₄]

omit [CompleteSpace F] in
theorem interval_timeCentral (h a b : ℝ) (x : Lp F 2 (volume : Measure ℝ)) :
    (∫ r in a..b, timeCentral h x r) =
      h⁻¹ • ((∫ r in a+h..b+h, x r) - ∫ r in a+(-h)..b+(-h), x r) := by
  have ii (z : ℝ) : IntervalIntegrable (fun r => x (r+z)) volume a b :=
    intervalIntegrable_iff.mpr (((((Lp.memLp x).comp_measurePreserving
      (measurePreserving_add_right volume z)).locallyIntegrable (by norm_num)).integrableOn_isCompact
        isCompact_uIcc).mono_set uIoc_subset_uIcc)
  calc
    _ = ∫ r in a..b, h⁻¹ • (x (r+h) - x (r+(-h))) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [timeCentral_ae h x] with r hr _
      exact hr
    _ = _ := by
      rw [intervalIntegral.integral_smul,intervalIntegral.integral_sub (ii h) (ii (-h)),
        intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right]

/-- Translations of a true weak primitive retain its exact time increments. -/
theorem kinematic_timeCentral (J : E →L[ℝ] F)
    (x : Lp E 2 (volume : Measure ℝ)) (w : Lp F 2 (volume : Measure ℝ))
    (kin : ∀ z : ℝ, ∀ᵐ r : ℝ, J (x (r+z)-x r) = ∫ y in r..r+z, w y) (h z : ℝ) :
    ∀ᵐ r : ℝ, J (timeCentral h x (r+z) - timeCentral h x r) =
      ∫ y in r..r+z, timeCentral h w y := by
  have sx := timeCentral_ae h x
  have sz := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae sx
  have p := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (kin z)
  have m := (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae (kin z)
  filter_upwards [sx,sz,p,m] with r hr hrz hp hm
  change timeCentral h x (r+z) = h⁻¹ • (x ((r+z)+h)-x ((r+z)+(-h))) at hrz
  change J (x ((r+h)+z)-x (r+h)) = _ at hp
  change J (x ((r+(-h))+z)-x (r+(-h))) = _ at hm
  change timeCentral h x r = h⁻¹ • (x (r+h)-x (r+(-h))) at hr
  rw [hrz,hr,← smul_sub,map_smul,interval_timeCentral]
  rw [add_right_comm r z h,add_right_comm r z (-h),←hp,←hm,←map_sub]
  congr 2
  abel


end TruthMines.Core.Analysis.HyperbolicPDE.Variational

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace K] in
/-- The physical weak derivative gives the exact weak L² limit of the centered quotients
in the pivot, even if the embedding has no inverse as a continuous map. -/
theorem physical_centered_weak_limit (J : K →L[ℝ] H) (x : Lp K 2 (volume : Measure ℝ))
    (w P : Lp H 2 (volume : Measure ℝ))
    (kin : ∀ z : ℝ, ∀ᵐ r : ℝ, J (x (r+z)-x r) = ∫ y in r..r+z, w y) :
    Tendsto (fun h : ℝ => ∫ r, inner ℝ (P r) (J (timeCentral h x r))) (𝓝[≠] 0)
      (𝓝 (2*inner ℝ P w)) := by
  let I (h : ℝ) := ∫ r, inner ℝ (P r) (∫ y in r..r+h, w y)
  have eq (h : ℝ) : (∫ r, inner ℝ (P r) (J (timeCentral h x r))) =
      h⁻¹ * I h + (-h)⁻¹ * I (-h) := by
    have hi (z : ℝ) : Integrable fun r => inner ℝ (P r) (J (x (r+z)-x r)) :=
      inner_pair_integrable (Lp.memLp P) (J.comp_memLp' (((Lp.memLp x).comp_measurePreserving
        (measurePreserving_add_right volume z)).sub (Lp.memLp x)))
    have eqI (z : ℝ) : (∫ r, inner ℝ (P r) (J (x (r+z)-x r))) = I z := by
      apply integral_congr_ae
      filter_upwards [kin z] with r hr
      rw [hr]
    calc
      _ = ∫ r, h⁻¹ * (inner ℝ (P r) (J (x (r+h)-x r)) - inner ℝ (P r) (J (x (r+(-h))-x r))) := by
        apply integral_congr_ae
        filter_upwards [timeCentral_ae h x] with r hr
        rw [hr,map_smul,real_inner_smul_right]
        simp only [map_sub,inner_sub_right]
        ring
      _ = _ := by
        rw [integral_const_mul,integral_sub (hi h) (hi (-h)),eqI,eqI,inv_neg]
        ring
  have hl : Tendsto (fun h : ℝ => h⁻¹*I h) (𝓝[≠] 0) (𝓝 (inner ℝ P w)) :=
    primitive_pair_weak_quotient P w
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh; simpa using hh
  rw [two_mul]
  apply (hl.add (hl.comp hn)).congr'
  exact .of_forall fun h => (eq h).symm

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace K] in
/-- The bilinear time difference is a duality on the actual L² field, not its point values. -/
theorem timeCentral_form_limit (A B : ℝ → Form K) (C : ℝ) (hb : ∀ z, ‖A z‖ ≤ C)
    (k : ℝ≥0) (hl : LipschitzWith k A) (hd : ∀ᵐ t : ℝ, HasDerivAt A (B t) t)
    (hs : ∀ z u v, A z u v = A z v u) (x : Lp K 2 (volume : Measure ℝ)) :
    Tendsto (fun h : ℝ => ∫ r, A r (x r) (timeCentral h x r)) (𝓝[≠] 0)
      (𝓝 (-(∫ r, B r (x r) (x r)))) := by
  apply (centered_time_pair_limit A B C hb k hl hd hs x).congr'
  filter_upwards with h
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [timeCentral_ae h x] with r hr
  rw [hr,map_smul]
  rfl

/-- Energy duality for a genuine global, integrated wave system:
`J u` has weak derivative `w`, and the actual dual momentum `J*Mw` has
weak derivative `J*q−Au`. The coefficients need not be elliptic or invertible;
compact smooth time localization will introduce the usual cutoff derivative in `q`. -/
theorem primitive_wave_energy_duality (J : K →L[ℝ] H)
    (A A₁ : ℝ → Form K) (M M₁ : ℝ → Form H)
    (ca cm : ℝ) (ba : ∀ r, ‖A r‖ ≤ ca) (bm : ∀ r, ‖M r‖ ≤ cm)
    (ka km : ℝ≥0) (la : LipschitzWith ka A) (lm : LipschitzWith km M)
    (da : ∀ᵐ r : ℝ, HasDerivAt A (A₁ r) r)
    (dm : ∀ᵐ r : ℝ, HasDerivAt M (M₁ r) r)
    (sa : ∀ r u v, A r u v = A r v u) (sm : ∀ r u v, M r u v = M r v u)
    (u d : Lp K 2 (volume : Measure ℝ)) (w p q : Lp H 2 (volume : Measure ℝ))
    (ipair : ∀ᵐ r : ℝ, ∀ v : H, inner ℝ (p r) v = M r (w r) v)
    (irate : ∀ᵐ r : ℝ, ∀ v : K, inner ℝ (d r) v = inner ℝ (q r) (J v) - A r (u r) v)
    (moment : ∀ h : ℝ, ∀ᵐ r : ℝ, J.adjoint (p (r+h)-p r) = ∫ z in r..r+h, d z)
    (kin : ∀ h : ℝ, ∀ᵐ r : ℝ, J (u (r+h)-u r) = ∫ z in r..r+h, w z) :
    (∫ r, M₁ r (w r) (w r)) - (∫ r, A₁ r (u r) (u r)) = 2 * inner ℝ q w := by
  have eq (h : ℝ) :
      (∫ r, A r (u r) (timeCentral h u r)) -
        (∫ r, M r (w r) (timeCentral h w r)) = ∫ r, inner ℝ (q r) (J (timeCentral h u r)) := by
    have hi := mixed_primitive_integration_by_parts J (timeCentral h u) d p (timeCentral h w)
      moment (kinematic_timeCentral J u w kin h)
    have ha := bounded_time_form_integrable la.continuous.aestronglyMeasurable ba (Lp.memLp u) (Lp.memLp (timeCentral h u))
    have hq : Integrable (fun r => inner ℝ (q r) (J (timeCentral h u r))) := inner_pair_integrable (Lp.memLp q) (J.comp_memLp (timeCentral h u))
    have vs : inner ℝ (timeCentral h u) d = (∫ r, inner ℝ (q r) (J (timeCentral h u r))) -
        ∫ r, A r (u r) (timeCentral h u r) := by
      rw [MeasureTheory.L2.inner_def,←integral_sub hq ha]
      apply integral_congr_ae
      filter_upwards [irate] with r hr
      rw [real_inner_comm]
      exact hr _
    have ws : inner ℝ p (timeCentral h w) = ∫ r, M r (w r) (timeCentral h w r) := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ipair] with r hr
      exact hr _
    rw [vs,ws] at hi
    linarith
  have hleft := (timeCentral_form_limit A A₁ ca ba ka la da sa u).sub
    (timeCentral_form_limit M M₁ cm bm km lm dm sm w)
  have hright := physical_centered_weak_limit J u w q kin
  have final := tendsto_nhds_unique (hleft.congr' (.of_forall eq)) hright
  linarith
end TruthMines.Core.Analysis.HyperbolicPDE.Variational

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Time increments are unchanged on passing to the actual Bochner L² representatives;
for each translation there is one null set, uniformly in every testing vector. -/
theorem representative_increment (J : E →L[ℝ] F) {x : ℝ → E} {y : ℝ → F}
    (hx : MemLp x 2 (volume : Measure ℝ)) (hy : MemLp y 2 (volume : Measure ℝ))
    (inc : ∀ h : ℝ, ∀ᵐ r : ℝ, J (x (r+h) - x r) = ∫ z in r..r+h, y z) (h : ℝ) :
    ∀ᵐ r : ℝ, J (hx.toLp x (r+h) - hx.toLp x r) = ∫ z in r..r+h, hy.toLp y z := by
  have hs := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hx.coeFn_toLp
  filter_upwards [hx.coeFn_toLp,hs,inc h] with r hr hrh hi
  rw [hr,hrh,hi]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hy.coeFn_toLp] with z hz _
  exact hz.symm

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The energy duality uses only ordinary raw Bochner fields and the two exact equations,
not a spatial compactness hypothesis or a regularization in the unknown energy domain. -/
theorem raw_wave_energy_duality (J : K →L[ℝ] H)
    (A A₁ : ℝ → Form K) (M M₁ : ℝ → Form H)
    (ca cm : ℝ) (ba : ∀ r, ‖A r‖ ≤ ca) (bm : ∀ r, ‖M r‖ ≤ cm)
    (ka km : ℝ≥0) (la : LipschitzWith ka A) (lm : LipschitzWith km M)
    (da : ∀ᵐ r : ℝ, HasDerivAt A (A₁ r) r)
    (dm : ∀ᵐ r : ℝ, HasDerivAt M (M₁ r) r)
    (sa : ∀ r u v, A r u v = A r v u) (sm : ∀ r u v, M r u v = M r v u)
    (u d : ℝ → K) (w p q : ℝ → H)
    (hu : MemLp u 2 (volume : Measure ℝ)) (hd : MemLp d 2 (volume : Measure ℝ))
    (hw : MemLp w 2 (volume : Measure ℝ)) (hp : MemLp p 2 (volume : Measure ℝ))
    (hq : MemLp q 2 (volume : Measure ℝ))
    (ipair : ∀ᵐ r : ℝ, ∀ v : H, inner ℝ (p r) v = M r (w r) v)
    (irate : ∀ᵐ r : ℝ, ∀ v : K, inner ℝ (d r) v = inner ℝ (q r) (J v) - A r (u r) v)
    (moment : ∀ h : ℝ, ∀ᵐ r : ℝ, J.adjoint (p (r+h)-p r) = ∫ z in r..r+h, d z)
    (kin : ∀ h : ℝ, ∀ᵐ r : ℝ, J (u (r+h)-u r) = ∫ z in r..r+h, w z) :
    (∫ r, M₁ r (w r) (w r)) - (∫ r, A₁ r (u r) (u r)) =
      2 * ∫ r, inner ℝ (q r) (w r) := by
  have ep : ∀ᵐ r : ℝ, ∀ v : H, inner ℝ (hp.toLp p r) v = M r (hw.toLp w r) v := by
    filter_upwards [hp.coeFn_toLp,hw.coeFn_toLp,ipair] with r h1 h2 h3
    rw [h1,h2]; exact h3
  have er : ∀ᵐ r : ℝ, ∀ v : K, inner ℝ (hd.toLp d r) v =
      inner ℝ (hq.toLp q r) (J v) - A r (hu.toLp u r) v := by
    filter_upwards [hd.coeFn_toLp,hq.coeFn_toLp,hu.coeFn_toLp,irate] with r h1 h2 h3 h4
    rw [h1,h2,h3]; exact h4
  have core := primitive_wave_energy_duality J A A₁ M M₁ ca cm ba bm ka km la lm da dm sa sm
    _ _ _ _ _ ep er (representative_increment J.adjoint hp hd moment) (representative_increment J hu hw kin)
  have em : (∫ r, M₁ r (hw.toLp w r) (hw.toLp w r)) = ∫ r, M₁ r (w r) (w r) :=
    integral_congr_ae (hw.coeFn_toLp.mono (fun r e => by simp only [e]))
  have ea : (∫ r, A₁ r (hu.toLp u r) (hu.toLp u r)) = ∫ r, A₁ r (u r) (u r) :=
    integral_congr_ae (hu.coeFn_toLp.mono (fun r e => by simp only [e]))
  have eq : inner ℝ (hq.toLp q) (hw.toLp w) = ∫ r, inner ℝ (q r) (w r) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp,hw.coeFn_toLp] with r h1 h2
    rw [h1,h2]
  rwa [em,ea,eq] at core
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
