module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongEndpointBalance
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Physical energy and strong traces of the original variational waves

Apply the endpoint identity to the actual pivot displacement and dual momentum
primitives of each original weak solution. Positive, degenerate and reverse
time intervals give the same oriented energy law. Positive inertia and the
Gårding bound on stiffness plus the actual pivot norm then yield strong
continuity of both phase fields, up to and including both slab endpoints.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped Topology NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

section
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem subslab_measure_le {s t a b : ℝ} (sa : s≤a) (bt : b≤t) :
    slab a b ≤ slab s t := Measure.restrict_mono_set _ (Ioc_subset_Ioc sa bt)

theorem subslab_interval_congr {s t a b : ℝ} (sa : s≤a) (ab : a≤b) (bt : b≤t)
    {f g : ℝ → E} (ef : f =ᵐ[slab s t] g) : (∫ r in a..b, f r)=∫ r in a..b, g r := by
  rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
  exact integral_congr_ae (ef.filter_mono (ae_mono (subslab_measure_le sa bt)))

omit [CompleteSpace F] in
/-- Actual pivot primitives on the full slab imply the required held
primitive on *every* interior or boundary subinterval. -/
theorem held_increment_of_slab_primitive {s t a b : ℝ} (sa : s≤a) (ab : a≤b) (bt : b≤t)
    (J : E →L[ℝ] F) (x : ℝ → E) (v : ℝ → F) (c : F) (vi : Integrable v (slab s t))
    (pref : ∀ r ∈ Icc s t, J (x r)=c+∫ z in s..r, v z) (r z : ℝ) :
    J (holdWaveEndpoints a b x (x a) (x b) z - holdWaveEndpoints a b x (x a) (x b) r) =
      ∫ y in r..z, (Ioc a b).indicator v y := by
  have ints (u q : ℝ) (su : s≤u) (uq : u≤q) (qt : q≤t) : IntervalIntegrable v volume u q :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le uq).mpr
      (vi.mono_measure (subslab_measure_le su qt))
  have loc (q : ℝ) (hq : q∈Icc a b) : J (x q)=J (x a)+∫ z in a..q, v z := by
    rw [pref q ⟨sa.trans hq.1,hq.2.trans bt⟩,pref a ⟨sa,ab.trans bt⟩,
      ←intervalIntegral.integral_add_adjacent_intervals (ints s a le_rfl sa (ab.trans bt))
        (ints a q sa hq.1 (hq.2.trans bt))]
    abel
  have iab := ints a b sa ab bt
  have strong := held_wave_primitive ab J x v (x a) (x b) iab
    (fun q hi => loc q (Ioc_subset_Icc_self hi)) (loc b ⟨ab,le_rfl⟩)
  exact increment_of_global_prefix J _ _ ((integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp iab)) a (J (x a)) strong r z

end

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem subslab_truncate_memLp {E : Type*} [NormedAddCommGroup E] {s t a b : ℝ} (sa : s≤a) (bt : b≤t)
    {g : ℝ → E} (h : MemLp g 2 (slab s t)) : MemLp ((Ioc a b).indicator g) 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict (μ:=volume) measurableSet_Ioc.nullMeasurableSet).mpr
    (h.mono_measure (subslab_measure_le sa bt))

/-- The two-endpoint identity is obtained from the actual closed-slab weak
phase of the variational equation, not from a dense strong-domain assumption,
nor by assigning its scalar a.e. energy a value at the queried times. -/
theorem WeakWavePhase.two_time_energy {J : V →L[ℝ] H} {s t : ℝ} {st : s<t}
    {G : PrincipalForms J s t} {u₀ : V} {w₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (ph : WeakWavePhase st G u₀ w₀ f u w) {a b : ℝ} (sa : s≤a) (ab : a<b) (bt : b≤t) :
    let x := IccExtend st.le ph.U
    let v := IccExtend st.le ph.W
    (G.mass b (v b) (v b)+G.stiffness b (x b) (x b)) -
      (G.mass a (v a) (v a)+G.stiffness a (x a) (x a)) =
        2*(∫ r in a..b, inner ℝ (f r) (v r)) + (∫ r in a..b, deriv G.stiffness r (x r) (x r)) -
          (∫ r in a..b, deriv G.mass r (v r) (v r)) := by
  let x := IccExtend st.le ph.U
  let v := IccExtend st.le ph.W
  let p (r : ℝ) : H := (InnerProductSpace.toDual ℝ H).symm (G.mass r (v r))
  let d (r : ℝ) := momentumRateAt J (G.stiffness r) (x r) (f r)
  let Rv := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Rh := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have xL : MemLp x 2 (slab s t) := (Lp.memLp u).ae_eq ph.aeU
  have vL : MemLp v 2 (slab s t) := (Lp.memLp w).ae_eq ph.aeW
  have pL : MemLp p 2 (slab s t) :=
    Rh.comp_memLp' (slab_eval_memLp G.mass G.mass_c1.continuous vL)
  have dL : MemLp d 2 (slab s t) :=
    (J.adjoint.comp_memLp' (Lp.memLp f)).sub
      (Rv.comp_memLp' (slab_eval_memLp G.stiffness G.stiffness_c1.continuous xL))
  have wglob (r : ℝ) (hr : r∈Icc s t) : J (x r)=J u₀+∫ z in s..r, v z := by
    rw [show x r=ph.U ⟨r,hr⟩ from Set.IccExtend_of_mem st.le ph.U hr,ph.pivot]
    rw [subslab_interval_congr le_rfl hr.1 hr.2 ph.aeW]
  have dglob (r : ℝ) (hr : r∈Icc s t) : J.adjoint (p r) = momentumAt J (G.mass s) w₀+
      ∫ z in s..r, d z := by
    change momentumAt J (G.mass r) (v r)=_
    rw [show v r=ph.W ⟨r,hr⟩ from Set.IccExtend_of_mem st.le ph.W hr]
    have eqd : (fun z => momentumRateAt J (G.stiffness z) (u z) (f z)) =ᵐ[slab s t] d := by
      filter_upwards [ph.aeU] with z e
      change u z=x z at e
      simp only [d,e]
    exact (ph.momentum ⟨r,hr⟩).trans (congrArg (momentumAt J (G.mass s) w₀+·)
      (subslab_interval_congr le_rfl hr.1 hr.2 eqd))
  have ix := held_increment_of_slab_primitive sa ab.le bt J x v (J u₀)
    (vL.integrable (by norm_num)) wglob
  have ip := held_increment_of_slab_primitive sa ab.le bt J.adjoint p d (momentumAt J (G.mass s) w₀)
    (dL.integrable (by norm_num)) dglob
  obtain ⟨Ru,bU⟩ := ph.boundedU
  obtain ⟨Rw,bW⟩ := ph.boundedW
  obtain ⟨C,bC⟩ : ∃ C : ℝ, ∀ z ∈ Icc a b, ‖G.mass z‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn G.mass_c1.continuous.continuousOn
  have Cp : 0≤C := (norm_nonneg _).trans (bC a ⟨le_rfl,ab.le⟩)
  have bp (r : ℝ) (hr : r∈Icc a b) : ‖p r‖ ≤ C*Rw := by
    change ‖(InnerProductSpace.toDual ℝ H).symm (G.mass r (v r))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact ((G.mass r).le_opNorm (v r)).trans (mul_le_mul (bC r hr) (bW (projIcc s t st.le r))
      (norm_nonneg _) Cp)
  have incl : Icc a b ⊆ Icc s t := fun r hr => ⟨sa.trans hr.1,hr.2.trans bt⟩
  apply endpoint_energy_from_primitives ab J G.stiffness G.mass G.stiffness_c1 G.mass_c1
    (fun r hr => G.stiffness_symmetric r (incl hr)) (fun r hr => G.mass_symmetric r (incl hr))
    x d v p f (subslab_truncate_memLp sa bt xL) (subslab_truncate_memLp sa bt vL) (subslab_truncate_memLp sa bt (Lp.memLp f)) (subslab_truncate_memLp sa bt dL) (subslab_truncate_memLp sa bt pL)
    ⟨Ru,fun r => bU (projIcc s t st.le r)⟩ ⟨C*Rw,bp⟩
    (fun z => (ph.weakU z).comp continuous_projIcc) (fun z => (ph.weakW z).comp continuous_projIcc)
    (fun r _ z => momentumRateAt_pair J (G.stiffness r) (x r) (f r) z)
    (fun r _ z => InnerProductSpace.toDual_symm_apply) ix ip
end

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {J : V →L[ℝ] H} {s t : ℝ} {st : s<t} {G : PrincipalForms J s t}
    {u₀ : V} {w₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}

def WeakWavePhase.energy (ph : WeakWavePhase st G u₀ w₀ f u w) (r : ℝ) : ℝ :=
  let x := IccExtend st.le ph.U r
  let v := IccExtend st.le ph.W r
  (G.mass r v v+G.stiffness r x x)/2
def WeakWavePhase.power (ph : WeakWavePhase st G u₀ w₀ f u w) (r : ℝ) : ℝ :=
  let x := IccExtend st.le ph.U r
  let v := IccExtend st.le ph.W r
  inner ℝ (f r) v + ((deriv G.stiffness r) x x-(deriv G.mass r) v v)/2

theorem WeakWavePhase.integrable_power_terms (ph : WeakWavePhase st G u₀ w₀ f u w) :
    let x := IccExtend st.le ph.U
    let v := IccExtend st.le ph.W
    Integrable (fun r => inner ℝ (f r) (v r)) (slab s t) ∧
    Integrable (fun r => deriv G.stiffness r (x r) (x r)) (slab s t) ∧
    Integrable (fun r => deriv G.mass r (v r) (v r)) (slab s t) := by
  let x := IccExtend st.le ph.U
  let v := IccExtend st.le ph.W
  have xL : MemLp x 2 (slab s t) := (Lp.memLp u).ae_eq ph.aeU
  have vL : MemLp v 2 (slab s t) := (Lp.memLp w).ae_eq ph.aeW
  refine ⟨?_,?_,?_⟩
  · apply ((Lp.memLp f).norm.integrable_mul vL.norm).mono' ((Lp.memLp f).aestronglyMeasurable.inner vL.aestronglyMeasurable)
    exact .of_forall fun r => norm_inner_le_norm _ _
  · simpa only [one_mul] using slab_weighted_form_integrable (fun _ => (1:ℝ)) (deriv G.stiffness)
      continuous_const (contDiff_one_iff_deriv.mp G.stiffness_c1).2 xL xL
  · simpa only [one_mul] using slab_weighted_form_integrable (fun _ => (1:ℝ)) (deriv G.mass)
      continuous_const (contDiff_one_iff_deriv.mp G.mass_c1).2 vL vL

/-- Genuine quadratic energy at every order of endpoints equals the
integrated work plus stiffness variation minus inertia variation. -/
theorem WeakWavePhase.exact_balance (ph : WeakWavePhase st G u₀ w₀ f u w) :
    ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, ph.energy b-ph.energy a = ∫ r in a..b, ph.power r := by
  let x := IccExtend st.le ph.U
  let v := IccExtend st.le ph.W
  let F (r : ℝ) := inner ℝ (f r) (v r)
  let K (r : ℝ) := deriv G.stiffness r (x r) (x r)
  let N (r : ℝ) := deriv G.mass r (v r) (v r)
  obtain ⟨iF,iK,iN⟩ := ph.integrable_power_terms
  have pos (a b : ℝ) (sa : s≤a) (ab : a<b) (bt : b≤t) :
      ph.energy b-ph.energy a=∫ r in a..b, ph.power r := by
    have ii (g : ℝ → ℝ) (ig : Integrable g (slab s t)) : IntervalIntegrable g volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ab.le).mpr (ig.mono_measure (subslab_measure_le sa bt))
    have k := ii K iK
    have n := ii N iN
    have vq := ii F iF
    have right : (∫ r in a..b, ph.power r) =
        (∫ r in a..b, F r)+((∫ r in a..b, K r)-(∫ r in a..b, N r))/2 := by
      change (∫ r in a..b, F r+(K r-N r)/2)=_
      have kn : IntervalIntegrable (fun r => K r-N r) volume a b := k.sub n
      rw [intervalIntegral.integral_add vq (kn.div_const 2),intervalIntegral.integral_div,
        intervalIntegral.integral_sub k n]
    rw [right]
    have e := ph.two_time_energy sa ab bt
    change (G.mass b (v b) (v b)+G.stiffness b (x b) (x b))-
      (G.mass a (v a) (v a)+G.stiffness a (x a) (x a))=
      2*(∫ r in a..b, F r)+(∫ r in a..b, K r)-(∫ r in a..b, N r) at e
    change (G.mass b (v b) (v b)+G.stiffness b (x b) (x b))/2-
      (G.mass a (v a) (v a)+G.stiffness a (x a) (x a))/2=_
    linarith
  intro a ha b hb
  rcases lt_trichotomy a b with h | rfl | h
  · exact pos a b ha.1 h hb.2
  · simp
  · rw [intervalIntegral.integral_symm]
    linarith [pos b a hb.1 h ha.2]

/-- Closed-slab strong V×H continuity follows for the actual weak phase,
including the prescribed initial data and both endpoint traces. -/
theorem WeakWavePhase.strong (ph : WeakWavePhase st G u₀ w₀ f u w) : Continuous ph.U ∧ Continuous ph.W := by
  apply weakWavePhase_strong_of_energy_continuous ph
  obtain ⟨ifc,ika,ima⟩ := ph.integrable_power_terms
  have ip : Integrable ph.power (slab s t) := ifc.add ((ika.sub ima).div_const 2)
  have ii := (intervalIntegrable_iff_integrableOn_Ioc_of_le st.le).mpr ip
  have c := wave_primitive_continuous_on_slab ph.power ii (ph.energy s)
  have e (r : Icc s t) : G.mass r (ph.W r) (ph.W r)+G.stiffness r (ph.U r) (ph.U r) =
      2*(ph.energy s+∫ z in s..(r:ℝ), ph.power z) := by
    have ea := ph.exact_balance s ⟨le_rfl,st.le⟩ r r.property
    have er : ph.energy r=(G.mass r (ph.W r) (ph.W r)+G.stiffness r (ph.U r) (ph.U r))/2 := by
      simp only [WeakWavePhase.energy,Set.IccExtend_of_mem st.le ph.U r.property,Set.IccExtend_of_mem st.le ph.W r.property]
    rw [er] at ea
    linarith
  rw [show (fun r : Icc s t => G.mass r (ph.W r) (ph.W r)+G.stiffness r (ph.U r) (ph.U r)) = _ from funext e]
  exact continuous_const.mul c
end

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
