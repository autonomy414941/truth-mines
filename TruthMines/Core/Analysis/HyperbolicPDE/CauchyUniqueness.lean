module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyMomentum
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyPrimitive
public import TruthMines.Core.Analysis.HyperbolicPDE.VariationalCauchy

/-!
# Backward weighted uniqueness for every energy solution, without test-density assumptions.
-/

@[expose] public section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 500000 in
/-- One integration by parts for two vector-valued AC primitives. The two incoming
endpoints can be different, so a forward momentum can be paired with a backward test. -/
theorem ac_dual_green {a b c d : ℝ} (hc : c ∈ uIcc a b) (hd : d ∈ uIcc a b)
    (p₀ : V) {q g : ℝ → V} (hq : IntervalIntegrable q volume a b)
    (hg : IntervalIntegrable g volume a b) :
    let P := fun r => p₀ + ∫ z in c..r, q z
    let W := fun r => ∫ z in d..r, g z
    (∫ r in a..b, inner ℝ (P r) (g r) + inner ℝ (q r) (W r)) =
      inner ℝ (P b) (W b) - inner ℝ (P a) (W a) := by
  let P := fun r => p₀ + ∫ z in c..r, q z
  let W := fun r => ∫ z in d..r, g z
  have hp₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => p₀) a b :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hp : AbsolutelyContinuousOnInterval P a b := hp₀.add (bochner_primitive_ac hq hc)
  have hw : AbsolutelyContinuousOnInterval W a b := bochner_primitive_ac hg hd
  have hc' : AbsolutelyContinuousOnInterval (fun r => inner ℝ (P r) (W r)) a b :=
    ac_apply ((innerSL ℝ).lipschitz.comp_absolutelyContinuousOnInterval hp) hw
  change (∫ r in a..b, inner ℝ (P r) (g r) + inner ℝ (q r) (W r)) = _
  rw [← hc'.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hq.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with r hr hs hrab
  have dP : HasDerivAt P (q r) r := (hr (uIoc_subset_uIcc hrab) c hc).const_add _
  have dW : HasDerivAt W (g r) r := hs (uIoc_subset_uIcc hrab) d hd
  exact (dP.inner ℝ dW).deriv.symm

/-- The weak Cauchy equation can be tested by the terminal primitive of the actual
rough displacement. This is a consequence of absolute continuity in the dual energy
space, *not* an assumed extension of the admissible C¹ test class. Includes forcing
and the true initial momentum; the homogeneous consequence is immediate. -/
theorem energySolution_terminal_selftest {J : V →L[ℝ] H} {s t : ℝ} (hst : s ≤ t)
    {G : PrincipalForms J s t} {u₀ : V} {v₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (h : IsEnergySolution G u₀ v₀ f u w) (weight : ℝ → ℝ) (hWeight : Continuous weight) :
    let W := fun r => ∫ z in t..r, (-weight z) • u z
    (∫ r, weight r * G.mass r (w r) (J (u r)) + G.stiffness r (u r) (W r) -
      inner ℝ (f r) (J (W r)) ∂slab s t) = G.mass s v₀ (J (W s)) := by
  let q := fun r => momentumRateAt J (G.stiffness r) (u r) (f r)
  let g := fun r => (-weight r) • u r
  let P := fun r => momentumAt J (G.mass s) v₀ + ∫ z in s..r, q z
  let W := fun r => ∫ z in t..r, g z
  have iu : Integrable (u : ℝ → V) (slab s t) := (Lp.memLp u).integrable (by norm_num)
  have ifc : Integrable (f : ℝ → H) (slab s t) := (Lp.memLp f).integrable (by norm_num)
  have iq : Integrable q (slab s t) := (J.adjoint.integrable_comp ifc).sub
    ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (integrable_slab_eval G.stiffness G.stiffness_c1.continuous iu))
  have compactSlab : IsCompact (uIcc s t) := isCompact_uIcc
  obtain ⟨C,hC⟩ := compactSlab.exists_bound_of_continuousOn hWeight.neg.continuousOn
  have ig : Integrable g (slab s t) := by
    apply iu.bdd_smul C hWeight.neg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact hC r (Icc_subset_uIcc (Ioc_subset_Icc_self hr))
  have hh := ac_dual_green (c := s) (d := t) left_mem_uIcc right_mem_uIcc
    (momentumAt J (G.mass s) v₀) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 iq)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 ig)
  change (∫ r in s..t, inner ℝ (P r) (g r) + inner ℝ (q r) (W r)) =
    inner ℝ (P t) (W t) - inner ℝ (P s) (W s) at hh
  have ew : W t = 0 := by simp [W]
  have ep : P s = momentumAt J (G.mass s) v₀ := by simp [P]
  rw [intervalIntegral.integral_of_le hst,ew,ep,inner_zero_right,momentumAt_pair,zero_sub] at hh
  have e : (fun r => inner ℝ (P r) (g r) + inner ℝ (q r) (W r)) =ᵐ[slab s t]
      fun r => -(weight r * G.mass r (w r) (J (u r)) + G.stiffness r (u r) (W r) -
        inner ℝ (f r) (J (W r))) := by
    filter_upwards [momentum_primitive_from_solution hst h] with r hr
    change momentumAt J (G.mass r) (w r) = P r at hr
    rw [← hr]
    simp only [g, q, real_inner_smul_right, momentumAt_pair, momentumRateAt_pair]
    ring
  change (∫ r, weight r * G.mass r (w r) (J (u r)) + G.stiffness r (u r) (W r) -
      inner ℝ (f r) (J (W r)) ∂slab s t) = _
  rw [integral_congr_ae e,integral_neg] at hh
  exact neg_injective hh

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If the entire pivot primitive is zero almost everywhere, so is its Bochner
derivative. Unlike the invalid argument using one exceptional set for all Hilbert
coordinates, this uses continuity on the open real interval. -/
theorem zero_of_ae_zero_primitive {s t : ℝ} (hst : s ≤ t) {w : ℝ → H}
    (hw : Integrable w (slab s t))
    (he : (fun r => ∫ y in s..r, w y) =ᵐ[slab s t] 0) : w =ᵐ[slab s t] 0 := by
  let X := fun r => ∫ y in s..r, w y
  have iw : IntervalIntegrable w volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hw
  have hX : ContinuousOn X (uIcc s t) := (bochner_primitive_ac iw left_mem_uIcc).continuousOn
  have eX : EqOn X 0 (Ioc s t) :=
    Measure.eqOn_Ioc_of_ae_eq (volume : Measure ℝ) he
      (hX.mono (Ioc_subset_Icc_self.trans Icc_subset_uIcc))
      continuousOn_const
  have heI : (∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc s t → r ∈ Ioo s t) := by
    filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s) (b := t)] with r hr h
    exact hr.mpr h
  apply (ae_restrict_iff' measurableSet_Ioc).2
  filter_upwards [heI, iw.ae_hasDerivAt_integral] with r hr hd hI
  have hi : r ∈ Ioo s t := hr hI
  have e0 : X =ᶠ[𝓝 r] (0 : ℝ → H) :=
    Filter.mem_of_superset (Ioo_mem_nhds hi.1 hi.2) (fun y hy => eX (Ioo_subset_Ioc_self hy))
  have dX : HasDerivAt X (w r) r := hd (Icc_subset_uIcc (Ioc_subset_Icc_self hI)) s left_mem_uIcc
  exact dX.unique ((hasDerivAt_const r (0:H)).congr_of_eventuallyEq e0)

/-- The coercive mass rules out every surviving L² phase, including the case in which
spatial stiffness has a nontrivial kernel. The premise is only the final scalar *bulk*
estimate, to be delivered by the preceding backward multiplier, never a norm bound
assumed on a weak solution in the Cauchy theorem. -/
theorem homogeneous_zero_from_mass_bulk {J : V →L[ℝ] H} (hJ : Function.Injective J)
    {s t : ℝ} (hst : s ≤ t) {G : PrincipalForms J s t} {w : TimeL2 H s t}
    {u : TimeL2 V s t} (h : IsEnergySolution G 0 0 0 u w) (k : ℝ)
    (hbulk : (∫ r, Real.exp (-(k*r)) * G.mass r (J (u r)) (J (u r)) ∂slab s t) ≤ 0) :
    u = 0 ∧ w = 0 := by
  let X := fun r => ∫ y in s..r, w y
  have ep₀ : (fun r => J (u r)) =ᵐ[slab s t] X := by
    simpa only [map_zero,zero_add] using pivot_primitive_from_solution hst h
  have iw : IntervalIntegrable (w : ℝ → H) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 ((Lp.memLp w).integrable (by norm_num))
  have cx : ContinuousOn X (uIcc s t) := (bochner_primitive_ac iw left_mem_uIcc).continuousOn
  have cF : ContinuousOn (fun r => Real.exp (-(k*r)) * G.mass r (X r) (X r)) (uIcc s t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      ((G.mass_c1.continuous.continuousOn.clm_apply cx).clm_apply cx)
  have hi : Integrable (fun r => Real.exp (-(k*r)) * G.mass r (J (u r)) (J (u r))) (slab s t) := by
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 cF.intervalIntegrable).congr
    filter_upwards [ep₀] with r hr
    rw [hr]
  obtain ⟨c,hc,hm⟩ := G.mass_coercive
  have inn : 0 ≤ᵐ[slab s t] fun r => Real.exp (-(k*r)) * G.mass r (J (u r)) (J (u r)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact mul_nonneg (Real.exp_pos _).le ((mul_nonneg hc.le (sq_nonneg _)).trans
      (hm r (Ioc_subset_Icc_self hr) (J (u r))))
  have hmass := (integral_eq_zero_iff_of_nonneg_ae inn hi).1
    (le_antisymm hbulk (integral_nonneg_of_ae inn))
  have hp : (fun r => J (u r)) =ᵐ[slab s t] 0 := by
    filter_upwards [hmass,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr hI
    have mh : G.mass r (J (u r)) (J (u r)) = 0 :=
      (mul_eq_zero.mp hr).resolve_left (Real.exp_pos _).ne'
    have he := hm r (Ioc_subset_Icc_self hI) (J (u r))
    rw [mh] at he
    have hsq : ‖J (u r)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right he hc
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (J (u r))]
  have eU : u = 0 := by
    apply Lp.ext
    filter_upwards [hp,Lp.coeFn_zero V 2 (slab s t)] with r hr hzero
    rw [hzero]; exact hJ ((hr : J (u r) = 0).trans J.map_zero.symm)
  refine ⟨eU,?_⟩
  have ep := pivot_primitive_from_solution hst h
  have eim : (fun r => ∫ y in s..r, w y) =ᵐ[slab s t] 0 := by
    simpa only [map_zero,zero_add] using ep.symm.trans hp
  have wz := zero_of_ae_zero_primitive hst ((Lp.memLp w).integrable (by norm_num)) eim
  exact Lp.ext (wz.trans (Lp.coeFn_zero H 2 (slab s t)).symm)

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Use of the product rule requires only derivatives *at the time in question*.
For integration the two derivatives occur merely almost everywhere. -/
private theorem backward_balance_pointwise {r k : ℝ} {m : ℝ → Form H} {a : ℝ → Form V}
    {m' : Form H} {a' : Form V} {x : ℝ → H} {W : ℝ → V} {u : V} {w : H}
    (hm : HasDerivAt m m' r) (ha : HasDerivAt a a' r) (hx : HasDerivAt x w r)
    (hW : HasDerivAt W (-Real.exp (-(k*r)) • u) r)
    (ms : ∀ p q, m r p q = m r q p) (asym : ∀ p q, a r p q = a r q p) :
    HasDerivAt (fun z => Real.exp (-(k*z))*m z (x z) (x z) - Real.exp (k*z)*a z (W z) (W z))
      (2*(Real.exp (-(k*r))*m r w (x r) + a r u (W r)) -
        (Real.exp (-(k*r)) * (k*m r (x r) (x r) - m' (x r) (x r)) +
          Real.exp (k*r) * (k*a r (W r) (W r) + a' (W r) (W r)))) r := by
  have dm := (hm.clm_apply hx).clm_apply hx
  have da := (ha.clm_apply hW).clm_apply hW
  have hkr : HasDerivAt (fun z : ℝ => k*z) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  convert (hkr.neg.exp.mul dm).sub (hkr.exp.mul da) using 1
  simp only [add_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.neg_apply]
  rw [ms (x r) w, asym (W r) u,Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

/-- Homogeneous uniqueness for all Bochner energy solutions. No Hölder continuity
is silently required of u or w, nor does the energy equation assume its own test density.
Work is proved integrable as a consequence of D'=2work−gain and gain continuity. -/
theorem energySolution_homogeneous_unique {J : V →L[ℝ] H} (hJ : Function.Injective J)
    {s t : ℝ} (hst : s ≤ t) {G : PrincipalForms J s t} {w : TimeL2 H s t} {u : TimeL2 V s t}
    (h : IsEnergySolution G 0 0 0 u w) : u = 0 ∧ w = 0 := by
  obtain ⟨K,hK,hKg⟩ := G.growth
  let k := K+1
  let weight := fun r : ℝ => Real.exp (-(k*r))
  let e := fun r : ℝ => Real.exp (k*r)
  let x := fun r => ∫ z in s..r, w z
  let v := fun r => (-weight r) • u r
  let W := fun r => ∫ z in t..r, v z
  let M := fun r => G.mass r (x r) (x r)
  let A := fun r => G.stiffness r (W r) (W r)
  let work := fun r => weight r * G.mass r (w r) (x r) + G.stiffness r (u r) (W r)
  let gain := fun r => weight r * (k * M r - deriv G.mass r (x r) (x r)) +
    e r * (k * A r + deriv G.stiffness r (W r) (W r))
  let D := fun r => weight r * M r - e r * A r
  have dWeight : ContDiff ℝ 1 weight := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  have de : ContDiff ℝ 1 e := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have iu : Integrable (u : ℝ → V) (slab s t) := (Lp.memLp u).integrable (by norm_num)
  have iw : IntervalIntegrable (w : ℝ → H) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 ((Lp.memLp w).integrable (by norm_num))
  have cs : IsCompact (uIcc s t) := isCompact_uIcc
  obtain ⟨C,hC⟩ := cs.exists_bound_of_continuousOn dWeight.continuous.neg.continuousOn
  have iv : IntervalIntegrable v volume s t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
    apply iu.bdd_smul C dWeight.continuous.neg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact hC _ (Icc_subset_uIcc (Ioc_subset_Icc_self hr))
  have Xac : AbsolutelyContinuousOnInterval x s t := bochner_primitive_ac iw left_mem_uIcc
  have Wac : AbsolutelyContinuousOnInterval W s t := bochner_primitive_ac iv right_mem_uIcc
  have Mac : AbsolutelyContinuousOnInterval M s t :=
    ac_apply (ac_apply G.mass_c1.contDiffOn.absolutelyContinuousOnInterval Xac) Xac
  have Aac : AbsolutelyContinuousOnInterval A s t :=
    ac_apply (ac_apply G.stiffness_c1.contDiffOn.absolutelyContinuousOnInterval Wac) Wac
  have Dac : AbsolutelyContinuousOnInterval D s t :=
    (dWeight.contDiffOn.absolutelyContinuousOnInterval.fun_mul Mac).sub
      (de.contDiffOn.absolutelyContinuousOnInterval.fun_mul Aac)
  have cGain : ContinuousOn gain (uIcc s t) :=
    (dWeight.continuous.continuousOn.mul
      ((continuousOn_const.mul Mac.continuousOn).sub
        (((contDiff_one_iff_deriv.mp G.mass_c1).2.continuousOn.clm_apply Xac.continuousOn).clm_apply Xac.continuousOn))).add
      (de.continuous.continuousOn.mul
        ((continuousOn_const.mul Aac.continuousOn).add
          (((contDiff_one_iff_deriv.mp G.stiffness_c1).2.continuousOn.clm_apply Wac.continuousOn).clm_apply Wac.continuousOn)))
  have idI : Integrable (deriv D) (slab s t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 Dac.intervalIntegrable_deriv
  have igI : Integrable gain (slab s t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 cGain.intervalIntegrable
  have deq : (fun r => 2*work r) =ᵐ[slab s t] (fun r => deriv D r + gain r) := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards [iw.ae_hasDerivAt_integral, iv.ae_hasDerivAt_integral] with r hw hv hi
    have hr := Ioc_subset_Icc_self hi
    have du : HasDerivAt x (w r) r := hw (Icc_subset_uIcc hr) s left_mem_uIcc
    have dW : HasDerivAt W (v r) r := hv (Icc_subset_uIcc hr) t right_mem_uIcc
    have dd : HasDerivAt D (2*work r - gain r) r :=
      backward_balance_pointwise (((contDiff_one_iff_deriv.mp G.mass_c1).1 r).hasDerivAt)
        (((contDiff_one_iff_deriv.mp G.stiffness_c1).1 r).hasDerivAt)
        du dW (G.mass_symmetric r hr) (G.stiffness_symmetric r hr)
    rw [dd.deriv]; ring
  have xd : (fun r => J (u r)) =ᵐ[slab s t] x := by
    simpa only [map_zero,zero_add] using pivot_primitive_from_solution hst h
  have w0 : (∫ r,work r ∂slab s t) = 0 := by
    have hself := energySolution_terminal_selftest hst h weight dWeight.continuous
    have ie : work =ᵐ[slab s t] (fun r => weight r * G.mass r (w r) (J (u r)) +
        G.stiffness r (u r) (W r) - inner ℝ ((0 : TimeL2 H s t) r) (J (W r))) := by
      filter_upwards [xd,Lp.coeFn_zero H 2 (slab s t)] with r hr hzero
      change _ = _ - inner ℝ ((0 : TimeL2 H s t) r) _
      simp only [work,hr,hzero,Pi.zero_apply,inner_zero_left,sub_zero]
    rw [integral_congr_ae ie]
    simpa only [map_zero,ContinuousLinearMap.zero_apply] using hself
  have E := integral_congr_ae deq
  rw [integral_const_mul,w0,mul_zero,integral_add idI igI,
    ← intervalIntegral.integral_of_le hst,Dac.integral_deriv_eq_sub] at E
  have xs : x s = 0 := by simp [x]
  have Wt : W t = 0 := by simp [W]
  obtain ⟨c,hc,hm⟩ := G.mass_coercive
  have m0 (r) (hr : r ∈ Icc s t) : 0 ≤ M r :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hm r hr (x r))
  have Ds : D s ≤ 0 := by
    have hmS : M s = 0 := by simp [M,xs]
    simp only [D,hmS,mul_zero,zero_sub,neg_nonpos]
    exact mul_nonneg (Real.exp_pos _).le (G.stiffness_nonneg s (left_mem_Icc.mpr hst) _)
  have Dt : 0 ≤ D t := by
    have haT : A t = 0 := by simp [A,Wt]
    simp only [D,haT,mul_zero,sub_zero]
    exact mul_nonneg (Real.exp_pos _).le (m0 t (right_mem_Icc.mpr hst))
  have lmg : (fun r => weight r*M r) ≤ᵐ[slab s t] gain := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hi
    have hr := Ioc_subset_Icc_self hi
    obtain ⟨hm',ha'⟩ := hKg r hr
    have m1 := (abs_le.mp (hm' (x r))).2
    have a1 := (abs_le.mp (ha' (W r))).1
    have m2 : M r ≤ k*M r - deriv G.mass r (x r) (x r) := by dsimp [k,M] at *; linarith
    have a2 : 0 ≤ k*A r + deriv G.stiffness r (W r) (W r) := by
      have a0 := G.stiffness_nonneg r hr (W r)
      dsimp [k,A] at *; linarith
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left m2 (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le a2)
  have imI : Integrable (fun r => weight r * M r) (slab s t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := (volume : Measure ℝ)) hst).1
    (dWeight.continuous.continuousOn.mul Mac.continuousOn).intervalIntegrable
  have cmp := integral_mono_ae imI igI lmg
  apply homogeneous_zero_from_mass_bulk hJ hst h k
  have fEq : (fun r => weight r*G.mass r (J (u r)) (J (u r))) =ᵐ[slab s t] (fun r => weight r*M r) := by
    filter_upwards [xd] with r hr; simp only [M,hr]
  rw [integral_congr_ae fEq]
  linarith

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
