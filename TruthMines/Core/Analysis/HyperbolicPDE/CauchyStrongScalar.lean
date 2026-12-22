module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongEnergyLaw
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# An absolutely continuous scalar energy and bounded weak trajectories

A distributional balance for the variational wave gives an absolutely continuous
scalar representative. This identifies its values only almost everywhere; neither
the strong displacement trace nor the strong velocity trace is assumed here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Function
open scoped Interval Topology ContDiff
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

/-- A normalized smooth testing bump strictly inside any nontrivial real time slab. -/
theorem exists_slab_unit_bump {s t : ℝ} (hst : s < t) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo s t ∧ ∫ r, ψ r = 1 := by
  let c := (s+t)/2
  let b : ContDiffBump c := ⟨(t-s)/8,(t-s)/4,by positivity,by linarith⟩
  refine ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,?_,b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  intro r hr
  rw [Metric.mem_closedBall,Real.dist_eq] at hr
  change |r-(s+t)/2| ≤ (t-s)/4 at hr
  rcases abs_le.mp hr with ⟨hl,hu⟩
  constructor <;> linarith

/-- A compactly supported test of mean zero has a compactly supported C¹ primitive
strictly inside the *same open interval*, not only in its closure. -/
theorem compact_primitive_of_mean_zero {s t : ℝ} (q : ℝ → ℝ) (hc : Continuous q)
    (hk : HasCompactSupport q) (hsub : tsupport q ⊆ Ioo s t) (hz : ∫ r, q r = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ tsupport ψ ⊆ Ioo s t ∧ deriv ψ = q := by
  by_cases hn : (tsupport q).Nonempty
  · obtain ⟨a,ha⟩ := hk.exists_isLeast hn
    obtain ⟨b,hb⟩ := hk.exists_isGreatest hn
    let F (r : ℝ) := ∫ z in s..r, q z
    have hd (r : ℝ) : HasDerivAt F (q r) r :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s r)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hder : deriv F = q := funext (fun r => (hd r).deriv)
    have dc : ContDiff ℝ 1 F := (contDiff_one_iff_deriv).mpr
      ⟨fun r => (hd r).differentiableAt,by rwa [hder]⟩
    have out : support F ⊆ Icc a b := by
      intro r hr
      by_contra h
      rcases not_and_or.mp h with hlo | hhi
      · have ra : r < a := lt_of_not_ge hlo
        have sa : s < a := (hsub ha.1).1
        have eqz : F r = ∫ z in s..r, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro z hzr
          have hza : z < a := lt_of_le_of_lt hzr.2 (max_lt sa ra)
          exact notMem_support.mp (fun hzs => (not_le.mpr hza) (ha.2 (subset_tsupport _ hzs)))
        simp [eqz] at hr
      · have br : b < r := lt_of_not_ge hhi
        have sr : s < r := (hsub hb.1).1.trans br
        have outs (y : ℝ) (hy : y ∉ Ioc s r) : q y = 0 := notMem_support.mp fun hyq =>
          have ht := subset_tsupport q hyq
          hy ⟨(hsub ht).1,(hb.2 ht).trans br.le⟩
        have eqz : F r = 0 := by
          rw [show F r = ∫ y in s..r, q y from rfl,intervalIntegral.integral_of_le sr.le]
          exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero outs).trans hz
        exact hr eqz
    refine ⟨F,dc,(closure_minimal out isClosed_Icc).trans (fun r hr => ?_),hder⟩
    exact ⟨(hsub ha.1).1.trans_le hr.1,hr.2.trans_lt (hsub hb.1).2⟩
  · have hzero : q = 0 := by
      funext r
      exact notMem_support.mp (fun h => hn ⟨r,subset_tsupport _ h⟩)
    subst q
    refine ⟨0,contDiff_const,?_,?_⟩ <;> simp
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
/-- Vanishing distributional derivative identifies a genuine constant a.e. on the entire
connected interval, including nonuniform testing functions near either end. -/
theorem weak_zero_derivative_constant {s t : ℝ} (hst : s < t) (g : ℝ → ℝ)
    (hg : Integrable g)
    (hz : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → tsupport η ⊆ Ioo s t → (∫ r, deriv η r * g r) = 0) :
    ∃ C : ℝ, g =ᵐ[slab s t] fun _ => C := by
  obtain ⟨b,db,kb,sb,bint⟩ := exists_slab_unit_bump hst
  let C := ∫ r, b r * g r
  have itest (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (kφ : HasCompactSupport φ) :
      Integrable fun r => φ r * g r := by
    obtain ⟨B,bB⟩ := kφ.exists_bound_of_continuous hφ.continuous
    apply (hg.norm.const_mul B).mono' (hφ.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards with r
    change ‖φ r * g r‖ ≤ B * ‖g r‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bB r) (norm_nonneg _)
  have bi := itest b db kb
  have functional (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
      (kφ : HasCompactSupport φ) (sφ : tsupport φ ⊆ Ioo s t) :
      (∫ r, φ r*g r) = (∫ r, φ r) * C := by
    let α := ∫ r, φ r
    let q (r : ℝ) := φ r - α*b r
    have su : support q ⊆ tsupport φ ∪ tsupport b := by
      intro r hr
      by_contra no
      have h₁ : φ r = 0 := notMem_support.mp (fun h => no (Or.inl (subset_tsupport _ h)))
      have h₂ : b r = 0 := notMem_support.mp (fun h => no (Or.inr (subset_tsupport _ h)))
      exact hr (by simp [q,h₁,h₂])
    have du : tsupport q ⊆ tsupport φ ∪ tsupport b := closure_minimal su (isClosed_closure.union isClosed_closure)
    have ck : HasCompactSupport q := (kφ.union kb).of_isClosed_subset isClosed_closure du
    have st : tsupport q ⊆ Ioo s t := du.trans (union_subset sφ sb)
    have dq : Continuous q := hφ.continuous.sub (continuous_const.mul db.continuous)
    have fi : Integrable φ (volume : Measure ℝ) := hφ.continuous.integrable_of_hasCompactSupport kφ
    have ib : Integrable b (volume : Measure ℝ) := db.continuous.integrable_of_hasCompactSupport kb
    have mi : ∫ r, q r = 0 := by
      change (∫ r, φ r-α*b r) = 0
      rw [integral_sub fi (ib.const_mul α),integral_const_mul,bint,mul_one]
      exact sub_self _
    obtain ⟨v,dv,sv,vd⟩ := compact_primitive_of_mean_zero q dq ck st mi
    have h := hz v dv sv
    rw [vd] at h
    have iphi := itest φ hφ kφ
    have split : (fun r => q r*g r) = fun r => φ r*g r - α*(b r*g r) := by funext r; dsimp only [q]; ring
    rw [split,integral_sub iphi (bi.const_mul α),integral_const_mul] at h
    exact sub_eq_zero.mp h
  have loc : LocallyIntegrableOn (fun r => g r-C) (Ioo s t) volume :=
    (hg.locallyIntegrable.sub (locallyIntegrable_const C)).locallyIntegrableOn _
  have hztest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo s t → (∫ r, φ r • (g r-C)) = 0 := by
    intro φ dφ kφ sφ
    have d1 : ContDiff ℝ 1 φ := dφ.of_le (by norm_num)
    have iphi := itest φ d1 kφ
    have intφ : Integrable φ (volume : Measure ℝ) := d1.continuous.integrable_of_hasCompactSupport kφ
    have exp : (fun r => φ r • (g r-C)) = fun r => φ r*g r-φ r*C := by funext r; simp [mul_sub]
    rw [exp,integral_sub iphi (intφ.mul_const C),integral_mul_const,functional φ d1 kφ sφ,sub_self]
  have zero := (isOpen_Ioo (a:=s) (b:=t)).ae_eq_zero_of_integral_contDiff_smul_eq_zero loc hztest
  have eqs : g =ᵐ[volume.restrict (Ioo s t)] fun _ => C := (ae_restrict_iff' measurableSet_Ioo).mpr <| by
    filter_upwards [zero] with r hr h
    exact sub_eq_zero.mp (hr h)
  refine ⟨C,?_⟩
  change g =ᵐ[volume.restrict (Ioc s t)] _
  rwa [←restrict_Ioo_eq_restrict_Ioc]
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
/-- A scalar L¹ distribution on a finite interval whose distributional derivative is L¹
admits an absolutely continuous representative, with genuine increments at arbitrary
times of the closed slab. This by itself does not identify any candidate point value. -/
theorem slab_ac_of_distributional_derivative {s t : ℝ} (hst : s<t) (e p : ℝ → ℝ)
    (he : Integrable e (slab s t)) (hp : Integrable p (slab s t))
    (bal : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → tsupport η ⊆ Ioo s t →
      -(∫ r, deriv η r * e r ∂slab s t) = ∫ r, η r * p r ∂slab s t) :
    ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E s t ∧ e =ᵐ[slab s t] E ∧
      ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, E b - E a = ∫ r in a..b, p r := by
  let p₀ : ℝ → ℝ := (Ioc s t).indicator p
  have pi : Integrable p₀ := (integrable_indicator_iff measurableSet_Ioc).mpr hp
  have localp (a b : ℝ) : IntervalIntegrable p₀ volume a b := pi.intervalIntegrable
  let F (r : ℝ) := ∫ y in s..r, p₀ y
  have fc : Continuous F := intervalIntegral.continuous_primitive localp s
  have fac : AbsolutelyContinuousOnInterval F s t :=
    bochner_primitive_ac (localp s t) left_mem_uIcc
  have finc (a b : ℝ) : F b - F a = ∫ r in a..b, p₀ r := by
    dsimp only [F]
    rw [←intervalIntegral.integral_add_adjacent_intervals (localp s a) (localp a b)]
    ring
  have fi : Integrable F (slab s t) :=
    (fc.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=s) (b:=t))).mono_set Ioc_subset_Icc_self
  let g : ℝ → ℝ := (Ioc s t).indicator (fun r => e r-F r)
  have gi : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr (he.sub fi)
  have pair (k q : ℝ → ℝ) (hk : Continuous k) (hq : Integrable q (slab s t)) :
      Integrable (fun r => k r*q r) (slab s t) :=
    IntegrableOn.continuousOn_mul_of_subset hk.continuousOn (show IntegrableOn q (Ioc s t) volume from hq) (isCompact_Icc (a:=s) (b:=t)) measurableSet_Ioc Ioc_subset_Icc_self
  have mask : ∀ᵐ r ∂slab s t, p₀ r = p r := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with r hr
    exact indicator_of_mem hr _
  have nul (η : ℝ → ℝ) (dη : ContDiff ℝ 1 η) (tη : tsupport η ⊆ Ioo s t) :
      (∫ r, deriv η r*g r) = 0 := by
    have es : η s = 0 := notMem_support.mp fun z => (lt_irrefl s) (tη (subset_tsupport _ z)).1
    have et : η t = 0 := notMem_support.mp fun z => (lt_irrefl t) (tη (subset_tsupport _ z)).2
    have di := (contDiff_one_iff_deriv.mp dη).2
    have q := scalar_times_primitive_increment F p₀ localp finc η dη s t
    simp only [es,et,smul_eq_mul,intervalIntegral.integral_of_le hst.le] at q
    have pi₀ : Integrable p₀ (slab s t) := pi.integrableOn
    rw [integral_add (pair _ F di fi) (pair η p₀ dη.continuous pi₀)] at q
    have qeq : (∫ r, η r * p₀ r ∂slab s t) = ∫ r, η r * p r ∂slab s t :=
      integral_congr_ae (mask.mono fun r h => congrArg (η r * ·) h)
    rw [qeq] at q
    have hb := bal η dη tη
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ioc s t)
      (f := fun r => deriv η r*g r) (fun r hr => by simp [g,indicator_of_notMem hr])]
    calc
      _ = ∫ r, deriv η r * e r - deriv η r * F r ∂slab s t := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with r hr
        simp only [g,indicator_of_mem hr,mul_sub]
      _ = 0 := by rw [integral_sub (pair _ e di he) (pair _ F di fi)]; linarith
  obtain ⟨C,hC⟩ := weak_zero_derivative_constant hst g gi nul
  have cc : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) s t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  refine ⟨fun r => C+F r,cc.add fac,?_,?_⟩
  · filter_upwards [hC,ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with r hr hi
    change (Ioc s t).indicator (fun y => e y-F y) r = C at hr
    rw [indicator_of_mem hi] at hr
    linarith
  · intro a ha b hb
    change (C+F b)-(C+F a) = _
    rw [add_sub_add_left_eq_sub,finc]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with z hz
    exact indicator_of_mem (show z ∈ Ioc s t from ⟨(le_min ha.1 hb.1).trans_lt hz.1,hz.2.trans (max_le ha.2 hb.2)⟩) _
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every genuine weak solution has a scalar AC energy on the closed slab, satisfying the
exact integral law at all times. The equality with the quadratic phase energy is a.e.:
strong traces require a separate argument at exceptional times. -/
theorem energySolution_scalar_AC {J : V →L[ℝ] H} {s t : ℝ} (hst : s<t)
    {G : PrincipalForms J s t} {u₀ : V} {w₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (hs : IsEnergySolution G u₀ w₀ f u w) :
    ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E s t ∧
      (fun r => (G.mass r (w r) (w r)+G.stiffness r (u r) (u r))/2) =ᵐ[slab s t] E ∧
      ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, E b - E a = ∫ r in a..b, inner ℝ (f r) (w r) +
        ((deriv G.stiffness r) (u r) (u r) - (deriv G.mass r) (w r) (w r)) / 2 := by
  have m := slab_weighted_form_integrable (fun _ => (1:ℝ)) G.mass continuous_const G.mass_c1.continuous (Lp.memLp w) (Lp.memLp w)
  have a := slab_weighted_form_integrable (fun _ => (1:ℝ)) G.stiffness continuous_const G.stiffness_c1.continuous (Lp.memLp u) (Lp.memLp u)
  have m₁ := slab_weighted_form_integrable (fun _ => (1:ℝ)) (deriv G.mass) continuous_const (contDiff_one_iff_deriv.mp G.mass_c1).2 (Lp.memLp w) (Lp.memLp w)
  have a₁ := slab_weighted_form_integrable (fun _ => (1:ℝ)) (deriv G.stiffness) continuous_const (contDiff_one_iff_deriv.mp G.stiffness_c1).2 (Lp.memLp u) (Lp.memLp u)
  have fw := slab_weighted_form_integrable (fun _ => (1:ℝ)) (fun _ => innerSL ℝ) continuous_const continuous_const (Lp.memLp f) (Lp.memLp w)
  simp only [one_mul] at m a m₁ a₁ fw
  exact slab_ac_of_distributional_derivative hst _ _ ((m.add a).div_const 2)
    (fw.add ((a₁.sub m₁).div_const 2)) (energySolution_distributional_balance hst.le hs)
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The scalar energy identity and the true pivot displacement give an essential
energy-space bound for *each* solution, without already assigning it strong traces. -/
theorem energySolution_phase_bounds {J : V →L[ℝ] H} {s t : ℝ} (hst : s<t)
    {G : PrincipalForms J s t} {u₀ : V} {w₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (hs : IsEnergySolution G u₀ w₀ f u w) :
    ∃ R P : ℝ, ∀ᵐ r ∂slab s t, ‖u r‖ ≤ R ∧ ‖w r‖ ≤ P := by
  obtain ⟨E,ac,ae,_⟩ := energySolution_scalar_AC hst hs
  obtain ⟨K,eb⟩ := isCompact_uIcc.exists_bound_of_continuousOn ac.continuousOn
  have iw : IntervalIntegrable (w : ℝ → H) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mpr ((Lp.memLp w).integrable (by norm_num))
  let X (r : ℝ) := J u₀ + ∫ y in s..r, w y
  have cx : ContinuousOn X (uIcc s t) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' iw left_mem_uIcc)
  obtain ⟨B,xb⟩ := isCompact_uIcc.exists_bound_of_continuousOn cx
  obtain ⟨c,hc,co⟩ := G.elliptic
  obtain ⟨d,hd,ma⟩ := G.mass_coercive
  have both : ∀ᵐ r ∂slab s t, ‖u r‖ ≤ max 1 ((2*K+B^2)/c) ∧ ‖w r‖ ≤ max 1 (2*K/d) := by
    filter_upwards [ae, pivot_primitive_from_solution hst.le hs,
      ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with r er jr hr
    have hr' := Ioc_subset_Icc_self hr
    have hru := Icc_subset_uIcc hr'
    have eb' : E r ≤ K := (le_abs_self _).trans (eb r hru)
    have xb' : ‖J (u r)‖ ≤ B := by rw [jr]; exact xb r hru
    have xq : ‖J (u r)‖^2 ≤ B^2 := by nlinarith [mul_self_le_mul_self (norm_nonneg _) xb']
    have mk := ma r hr' (w r)
    have sk := co r hr' (u r)
    have sn := G.stiffness_nonneg r hr' (u r)
    change (G.mass r (w r) (w r) + G.stiffness r (u r) (u r)) / 2 = E r at er
    have un : ‖u r‖^2 ≤ (2*K+B^2)/c := (le_div_iff₀ hc).mpr (by
      nlinarith [mul_nonneg hd.le (sq_nonneg ‖w r‖)])
    have wn : ‖w r‖^2 ≤ 2*K/d := (le_div_iff₀ hd).mpr (by nlinarith)
    have bnd {x T : ℝ} (h : x^2 ≤ T) : x ≤ max 1 T := by
      by_cases hx : x ≤ 1
      · exact hx.trans (le_max_left _ _)
      · have hx' : x*(x-1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        exact (show x ≤ T by nlinarith).trans (le_max_right _ _)
    exact ⟨bnd un,bnd wn⟩
  exact ⟨_,_,both⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
