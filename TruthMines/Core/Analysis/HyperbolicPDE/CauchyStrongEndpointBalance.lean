module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongEndpointStrips
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Exact energy at arbitrary weak trace times

Extend the C¹ coefficient curves constantly off the chosen interval. Centered
differences of symmetric forms converge to their signed coefficient derivatives.
The four edge averages converge because each is a continuous scalar test of a
bounded weak trajectory against a fixed endpoint vector. The result identifies
the actual endpoint energies, including times exceptional for the original L²
representatives. A Gårding estimate upgrades weak to strong continuity once
pointwise energy continuity is known.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped Topology NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant endpoint extension of a C¹ Banach-valued time coefficient. This
single curve result applies to both bilinear forms and material operators. -/
theorem clamped_time_curve_regular {a b : ℝ} (hab : a < b) (A : ℝ → E)
    (hc : ContDiff ℝ 1 A) :
    let C := fun r : ℝ => A (projIcc a b hab.le r)
    (∃ k : ℝ, ∀ r, ‖C r‖ ≤ k) ∧ (∃ k : ℝ≥0, LipschitzWith k C) ∧
      ∀ᵐ r : ℝ, HasDerivAt C ((Ioo a b).indicator (deriv A) r) r := by
  dsimp only
  obtain ⟨c,hc'⟩ : ∃ c : ℝ, ∀ r ∈ Icc a b, ‖A r‖ ≤ c := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn hc.continuous.continuousOn
  obtain ⟨d,hd⟩ : ∃ d : ℝ, ∀ r ∈ Icc a b, ‖deriv A r‖ ≤ d := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn
    (contDiff_one_iff_deriv.mp hc).2.continuousOn
  let K : ℝ≥0 := ⟨max 0 d, le_max_left _ _⟩
  have localLip : LipschitzOnWith K A (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
      (fun r _ => (contDiff_one_iff_deriv.mp hc).1 r) (fun r hr => by
        change ‖deriv A r‖ ≤ max 0 d
        exact (hd r hr).trans (le_max_right _ _))
  refine ⟨⟨c,fun r => hc' _ (projIcc a b hab.le r).property⟩,⟨K,?_⟩,?_⟩
  · simpa [Function.comp_def,Set.domRestrict] using localLip.to_restrict.comp (LipschitzWith.projIcc hab.le)
  · filter_upwards [(volume : Measure ℝ).ae_ne a,(volume : Measure ℝ).ae_ne b] with r ha hb
    rcases lt_or_gt_of_ne ha with left | right
    · have e : (fun q : ℝ => A (projIcc a b hab.le q)) =ᶠ[𝓝 r] fun _ => A a := by
        filter_upwards [Iio_mem_nhds left] with q hq
        change A (max a (min b q)) = A a
        rw [max_eq_left ((min_le_right b q).trans (le_of_lt hq))]
      rw [indicator_of_notMem (fun (h : r ∈ Ioo a b) => (not_lt_of_ge left.le) h.1)]
      exact (hasDerivAt_const r (A a)).congr_of_eventuallyEq e
    · rcases lt_or_gt_of_ne hb with inside | past
      · have hi : r ∈ Ioo a b := ⟨right,inside⟩
        have e : (fun q : ℝ => A (projIcc a b hab.le q)) =ᶠ[𝓝 r] A := by
          filter_upwards [isOpen_Ioo.mem_nhds hi] with q hq
          change A (max a (min b q)) = A q
          rw [min_eq_right hq.2.le,max_eq_right hq.1.le]
        rw [indicator_of_mem hi]
        exact ((contDiff_one_iff_deriv.mp hc).1 r).hasDerivAt.congr_of_eventuallyEq e
      · have e : (fun q : ℝ => A (projIcc a b hab.le q)) =ᶠ[𝓝 r] fun _ => A b := by
          filter_upwards [Ioi_mem_nhds past] with q hq
          change A (max a (min b q)) = A b
          rw [min_eq_left (le_of_lt hq),max_eq_right hab.le]
        rw [indicator_of_notMem (fun (h : r ∈ Ioo a b) => (not_lt_of_ge past.le) h.2)]
        exact (hasDerivAt_const r (A b)).congr_of_eventuallyEq e

/-- Restrict the two coefficient curves to their physical interval and hold
them constant outside; no Banach-valued Rademacher theorem is needed. -/
theorem clamped_time_form_regular {a b : ℝ} (hab : a < b) (A : ℝ → Form E)
    (hc : ContDiff ℝ 1 A) (sym : ∀ r ∈ Icc a b, ∀ x y, A r x y = A r y x) :
    let C := fun r : ℝ => A (projIcc a b hab.le r)
    (∃ k : ℝ, ∀ r, ‖C r‖ ≤ k) ∧ (∃ k : ℝ≥0, LipschitzWith k C) ∧
      (∀ᵐ r : ℝ, HasDerivAt C ((Ioo a b).indicator (deriv A) r) r) ∧
      (∀ r x y, C r x y = C r y x) := by
  obtain ⟨bounded,lipschitz,derivative⟩ := clamped_time_curve_regular hab A hc
  exact ⟨bounded,lipschitz,derivative,fun r x y => sym _ (projIcc a b hab.le r).property x y⟩

end

section
/-- Endpoint averages of moving tests use weak continuity through a scalar
continuous function; no endpoint norm convergence is invoked. -/
theorem right_edge_average_limit (g : ℝ → ℝ) (hg : Continuous g) (a : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ r in a..a+h, g r) (𝓝[≠] 0) (𝓝 (g a)) := by
  have d := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a a)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter (hg.continuousAt (x:=a))
  simpa [smul_eq_mul] using d.tendsto_slope_zero
theorem left_edge_average_limit (g : ℝ → ℝ) (hg : Continuous g) (a : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ r in a-h..a, g r) (𝓝[≠] 0) (𝓝 (g a)) := by
  have d := intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable a a)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter (hg.continuousAt (x:=a))
  have h0 : HasDerivAt (fun y : ℝ => a-y) (-1) 0 := by
    have hi : HasDerivAt (fun x : ℝ => x) 1 0 := hasDerivAt_id 0
    exact hi.const_sub a
  have d0 : HasDerivAt (fun h : ℝ => ∫ r in a-h..a, g r) (g a) 0 := by
    have d' : HasDerivAt (fun q : ℝ => ∫ r in q..a, g r) (-g a) (a-0) := by simpa using d
    simpa [Function.comp_def] using d'.comp 0 h0
  simpa [smul_eq_mul] using d0.tendsto_slope_zero
end

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
theorem continuous_moving_weak_test {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : T → StrongDual ℝ E) (hA : Continuous A) (u : T → E)
    (R : ℝ) (hu : ∀ t, ‖u t‖ ≤ R)
    (hw : ∀ z, Continuous fun t => inner ℝ (u t) z) :
    Continuous fun t => A t (u t) := by
  rw [continuous_iff_continuousAt]
  intro t
  let z := (InnerProductSpace.toDual ℝ E).symm (A t)
  have fixed (q : T) : A t (u q) = inner ℝ (u q) z := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply.symm
  have bnd (q : T) : ‖(A q - A t) (u q)‖ ≤ ‖A q - A t‖ * R :=
    ((A q - A t).le_opNorm (u q)).trans (mul_le_mul_of_nonneg_left (hu q) (norm_nonneg _))
  have dl : Tendsto (fun q => ‖A q - A t‖ * R) (𝓝 t) (𝓝 0) := by
    have hconst : Tendsto (fun _ : T => A t) (𝓝 t) (𝓝 (A t)) := tendsto_const_nhds
    simpa using ((hA.tendsto t).sub hconst).norm.mul_const R
  have dz : Tendsto (fun q => (A q - A t) (u q)) (𝓝 t) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) bnd dl)
  have fc : ContinuousAt (fun q => A t (u q)) t := by
    simp_rw [fixed]
    exact (hw z).continuousAt
  change Tendsto (fun q => A q (u q)) (𝓝 t) (𝓝 (A t (u t)))
  simpa using dz.add fc

/-- A coercive quadratic upper control tending to zero gives norm convergence,
without sequential extraction or any separability assumption. -/
theorem continuousAt_of_quadratic_control {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] (u : T → E) (z : T) (Q : T → ℝ) (hc : ContinuousAt Q z)
    (hz : Q z = 0) (c : ℝ) (cp : 0 < c) (bound : ∀ r, c * ‖u r-u z‖^2 ≤ Q r) :
    ContinuousAt u z := by
  have lim : Tendsto (fun r => Q r / c) (𝓝 z) (𝓝 (0:ℝ)) := by
    simpa [hz] using hc.tendsto.div_const c
  have sq := squeeze_zero (fun r => sq_nonneg ‖u r-u z‖) (fun r =>
    (le_div_iff₀ cp).2 (by simpa [mul_comm] using bound r)) lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp sq

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Once the actual pointwise quadratic energy is continuous, the
Gårding inequality plus the *actual pivot primitive* promotes both weak
trajectories to ordinary norm-continuous V/H curves. -/
theorem weakWavePhase_strong_of_energy_continuous {J : V →L[ℝ] H} {s t : ℝ} {hst : s<t}
    {G : PrincipalForms J s t} {u₀ : V} {w₀ : H} {f : TimeL2 H s t}
    {u : TimeL2 V s t} {w : TimeL2 H s t} (p : WeakWavePhase hst G u₀ w₀ f u w)
    (he : Continuous (fun r : Icc s t => G.mass r (p.W r) (p.W r) +
      G.stiffness r (p.U r) (p.U r))) : Continuous p.U ∧ Continuous p.W := by
  obtain ⟨R,bU⟩ := p.boundedU
  obtain ⟨S,bW⟩ := p.boundedW
  obtain ⟨cm,cm0,bm⟩ := G.mass_coercive
  obtain ⟨ca,ca0,ba⟩ := G.elliptic
  have ca' : Continuous (fun r : Icc s t => G.stiffness (r:ℝ)) :=
    G.stiffness_c1.continuous.comp continuous_subtype_val
  have cm' : Continuous (fun r : Icc s t => G.mass (r:ℝ)) :=
    G.mass_c1.continuous.comp continuous_subtype_val
  have iw : IntervalIntegrable (w : ℝ → H) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mpr ((Lp.memLp w).integrable (by norm_num))
  have cj : Continuous fun r => J (p.U r) := by
    simpa only [p.pivot] using (wave_primitive_continuous_on_slab (w : ℝ → H) iw (J u₀))
  have atz (z : Icc s t) : ContinuousAt p.U z ∧ ContinuousAt p.W z := by
    let Q (r : Icc s t) := G.mass r (p.W r-p.W z) (p.W r-p.W z) +
      G.stiffness r (p.U r-p.U z) (p.U r-p.U z) + ‖J (p.U r-p.U z)‖^2
    have fa : Continuous fun r : Icc s t => G.stiffness r (p.U z) :=
      ca'.clm_apply continuous_const
    have fm : Continuous fun r : Icc s t => G.mass r (p.W z) := cm'.clm_apply continuous_const
    have aw := continuous_moving_weak_test _ fa p.U R bU p.weakU
    have mw := continuous_moving_weak_test _ fm p.W S bW p.weakW
    have rep (r : Icc s t) : Q r =
        (G.mass r (p.W r) (p.W r)+G.stiffness r (p.U r) (p.U r)) -
        2*(G.mass r (p.W z) (p.W r)+G.stiffness r (p.U z) (p.U r))+
        (G.mass r (p.W z) (p.W z)+G.stiffness r (p.U z) (p.U z)) +
        ‖J (p.U r)-J (p.U z)‖^2 := by
      simp only [Q,map_sub,sub_apply]
      rw [G.mass_symmetric r r.property (p.W r) (p.W z),
        G.stiffness_symmetric r r.property (p.U r) (p.U z)]
      ring
    have cQ : Continuous Q := by
      rw [show Q = _ from funext rep]
      exact ((he.sub (continuous_const.mul (mw.add aw))).add
        ((fm.clm_apply continuous_const).add (fa.clm_apply continuous_const))).add
          ((cj.sub continuous_const).norm.pow 2)
    have q0 : Q z = 0 := by simp [Q]
    refine ⟨continuousAt_of_quadratic_control p.U z Q cQ.continuousAt q0 ca ca0 ?_,
      continuousAt_of_quadratic_control p.W z Q cQ.continuousAt q0 cm cm0 ?_⟩
    · intro r
      have l := ba r r.property (p.U r-p.U z)
      have mr := bm r r.property (p.W r-p.W z)
      dsimp [Q]
      linarith [mul_nonneg cm0.le (sq_nonneg ‖p.W r-p.W z‖)]
    · intro r
      have l := bm r r.property (p.W r-p.W z)
      have n := G.stiffness_nonneg r r.property (p.U r-p.U z)
      dsimp [Q]
      linarith [sq_nonneg ‖J (p.U r-p.U z)‖]
  exact ⟨continuous_iff_continuousAt.2 fun z => (atz z).1,
    continuous_iff_continuousAt.2 fun z => (atz z).2⟩
end

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace E] in
/-- The centered derivative of an operator-valued energy for raw L² fields.
The pointwise conclusion uses an actual representative and is insensitive to
all the null sets introduced by translation. -/
theorem raw_timeCentral_form_limit (A B : ℝ → Form E) (C : ℝ) (hb : ∀ r, ‖A r‖ ≤ C)
    (k : ℝ≥0) (hl : LipschitzWith k A) (hd : ∀ᵐ r : ℝ, HasDerivAt A (B r) r)
    (hs : ∀ r x y, A r x y = A r y x) (x : ℝ → E) (hx : MemLp x 2 (volume : Measure ℝ)) :
    Tendsto (fun h : ℝ => ∫ r, A r (x r) (h⁻¹ • waveJump h x r)) (𝓝[≠] 0)
      (𝓝 (-(∫ r, B r (x r) (x r)))) := by
  have l := timeCentral_form_limit A B C hb k hl hd hs (hx.toLp x)
  have target : (∫ r, B r (hx.toLp x r) (hx.toLp x r)) = ∫ r, B r (x r) (x r) :=
    integral_congr_ae (hx.coeFn_toLp.mono (fun r e => by simp only [e]))
  rw [target] at l
  apply l.congr'
  filter_upwards with h
  apply integral_congr_ae
  have e₁ := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hx.coeFn_toLp
  have e₂ := (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae hx.coeFn_toLp
  filter_upwards [hx.coeFn_toLp,timeCentral_ae h (hx.toLp x),e₁,e₂] with r hr hc ep em
  change hx.toLp x (r+h) = x (r+h) at ep
  change hx.toLp x (r+(-h)) = x (r+(-h)) at em
  change timeCentral h (hx.toLp x) r = h⁻¹ • (hx.toLp x (r+h)-hx.toLp x (r+(-h))) at hc
  simp only [waveJump,sub_eq_add_neg r h,hr,hc,ep,em]

omit [CompleteSpace E] in
/-- Testing a physical raw displacement primitive against any L² forcing
recovers twice the velocity pairing. -/
theorem raw_physical_centered_limit (J : E →L[ℝ] H) (x : ℝ → E) (w q : ℝ → H)
    (hx : MemLp x 2 (volume : Measure ℝ)) (hw : MemLp w 2 (volume : Measure ℝ))
    (hq : MemLp q 2 (volume : Measure ℝ))
    (inc : ∀ k : ℝ, ∀ᵐ r : ℝ, J (x (r+k)-x r) = ∫ z in r..r+k, w z) :
    Tendsto (fun h : ℝ => ∫ r : ℝ, inner ℝ (q r) (J (h⁻¹ • waveJump h x r)))
      (𝓝[≠] 0) (𝓝 (2*(∫ r : ℝ, inner ℝ (q r) (w r)))) := by
  have base := physical_centered_weak_limit J (hx.toLp x) (hw.toLp w) (hq.toLp q)
    (representative_increment J hx hw inc)
  have target : inner ℝ (hq.toLp q) (hw.toLp w) = ∫ r : ℝ, inner ℝ (q r) (w r) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp,hw.coeFn_toLp] with r eq ew
    rw [eq,ew]
  rw [target] at base
  apply base.congr'
  filter_upwards with h
  apply integral_congr_ae
  have e₁ := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hx.coeFn_toLp
  have e₂ := (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae hx.coeFn_toLp
  filter_upwards [hq.coeFn_toLp,timeCentral_ae h (hx.toLp x),e₁,e₂] with r hr hc ep em
  change hx.toLp x (r+h) = x (r+h) at ep
  change hx.toLp x (r+(-h)) = x (r+(-h)) at em
  change timeCentral h (hx.toLp x) r = h⁻¹ • (hx.toLp x (r+h)-hx.toLp x (r+(-h))) at hc
  simp only [waveJump,sub_eq_add_neg r h,hr,hc,ep,em]
end

section
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
omit [CompleteSpace V] in
/-- Testing the actual endpoint-held primitive against a force restricted to
the interval gives the physical power. The remote translated copy makes no
contribution, not even at either endpoint strip. -/
theorem held_forcing_centered_limit {a b : ℝ} (hab : a ≤ b) (J : V →L[ℝ] H)
    (x : ℝ → V) (v q : ℝ → H) (xa xb : V)
    (xm : AEStronglyMeasurable ((Ioc a b).indicator x) (volume : Measure ℝ))
    (xbnd : ∃ C : ℝ, ‖xa‖ ≤ C ∧ ‖xb‖ ≤ C ∧ ∀ r ∈ Ioc a b, ‖x r‖ ≤ C)
    (vm : MemLp ((Ioc a b).indicator v) 2 (volume : Measure ℝ))
    (qm : MemLp ((Ioc a b).indicator q) 2 (volume : Measure ℝ))
    (ix : ∀ r z : ℝ, J (holdWaveEndpoints a b x xa xb z-holdWaveEndpoints a b x xa xb r) =
      ∫ y in r..z, (Ioc a b).indicator v y) :
    Tendsto (fun h : ℝ => ∫ r : ℝ, inner ℝ ((Ioc a b).indicator q r)
      (J (h⁻¹ • waveJump h (holdWaveEndpoints a b x xa xb) r))) (𝓝[>] 0)
      (𝓝 (2*(∫ r : ℝ, inner ℝ ((Ioc a b).indicator q r) ((Ioc a b).indicator v r)))) := by
  let L := b-a+3
  let X := holdWaveEndpoints a b x xa xb
  let W := (Ioc a b).indicator v
  let F := (Ioc a b).indicator q
  have sep : b-a+2 < L := by dsimp [L]; linarith
  obtain ⟨C,ha,hb,hx⟩ := xbnd
  have Xp : MemLp (fun r => X r-X (r-L)) 2 (volume : Measure ℝ) := by
    simpa only [sub_eq_add_neg] using translated_held_memLp hab xm xa xb C ha hb hx (-L)
  have Wp : MemLp (fun r => W r-W (r-L)) 2 (volume : Measure ℝ) := by
    refine (vm.sub (vm.comp_measurePreserving (measurePreserving_add_right volume (-L)))).ae_eq
      (.of_forall (fun r => ?_))
    change W r-W (r+(-L)) = W r-W (r-L)
    rw [sub_eq_add_neg r L]
  have vi := integrable_of_truncated_memLp vm
  have raw := raw_physical_centered_limit J (fun r => X r-X (r-L)) (fun r => W r-W (r-L)) F
    Xp Wp qm (fun k => .of_forall fun r => by
      simpa only [sub_eq_add_neg] using translatedDifference_primitive J X W vi ix (-L) r (r+k))
  have same : (∫ r : ℝ, inner ℝ (F r) (W r-W (r-L))) = ∫ r : ℝ, inner ℝ (F r) (W r) := by
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Ioc a b
    · have hfar : r-L ∉ Ioc a b := fun h => by linarith [h.1,hr.2]
      simp [W,indicator_of_notMem hfar]
    · simp [F,indicator_of_notMem hr]
  rw [same] at raw
  have filt : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  apply (raw.mono_left filt).congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with h hpos h1
  apply integral_congr_ae
  filter_upwards with r
  by_cases ri : r ∈ Ioc a b
  · have e := waveJump_held_left (a:=a) (b:=b) (r:=r+(-L)) (le_of_lt hpos)
      (show r+(-L)+h ≤ a by linarith [ri.2]) x xa xb
    change waveJump h X (r+(-L)) = 0 at e
    simp only [sub_eq_add_neg _ L,waveJump_sub_translation,e,sub_zero]
    rfl
  · simp [F,indicator_of_notMem ri]
end

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem truncated_form_deriv_integral {a b : ℝ} (ab : a ≤ b) (A' : ℝ → Form E) (x : ℝ → E) :
    (∫ r : ℝ, ((Ioo a b).indicator A' r) ((Ioc a b).indicator x r) ((Ioc a b).indicator x r)) =
      ∫ r in a..b, A' r (x r) (x r) := by
  rw [intervalIntegral.integral_of_le ab, ←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne b] with r ne
  by_cases hr : r ∈ Ioc a b
  · have oo : r ∈ Ioo a b := ⟨hr.1,lt_of_le_of_ne hr.2 ne⟩
    simp [indicator_of_mem hr,indicator_of_mem oo]
  · have oo : r ∉ Ioo a b := fun h => hr ⟨h.1,h.2.le⟩
    simp [indicator_of_notMem hr,indicator_of_notMem oo]

theorem truncated_power_integral {a b : ℝ} (ab : a ≤ b) (f w : ℝ → E) :
    (∫ r : ℝ, inner ℝ ((Ioc a b).indicator f r) ((Ioc a b).indicator w r)) =
      ∫ r in a..b, inner ℝ (f r) (w r) := by
  rw [intervalIntegral.integral_of_le ab, ←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Ioc a b <;> simp [hr]

/-- One-sided limiting step for the four exact scalar edge averages.
The coefficient integrals are signed, and no value of an a.e. quadratic
energy representative is substituted for the actual endpoints. -/
theorem four_edge_limits (a b : ℝ) (ga gb ma mb : ℝ → ℝ) (F K N : ℝ → ℝ)
    (ca : Continuous ga) (cb : Continuous gb) (cm : Continuous ma) (cn : Continuous mb)
    (tf tk tn : ℝ) (lf : Tendsto (fun h : ℝ => h⁻¹*F h) (𝓝[>] 0) (𝓝 tf))
    (lk : Tendsto (fun h : ℝ => h⁻¹*K h) (𝓝[>] 0) (𝓝 tk))
    (ln : Tendsto (fun h : ℝ => h⁻¹*N h) (𝓝[>] 0) (𝓝 tn))
    (eq : ∀ᶠ h in 𝓝[>] (0:ℝ),
      ((∫ r in b-h..b, gb r)+(∫ r in b-h..b, mb r)) -
      ((∫ r in a..a+h, ga r)+(∫ r in a..a+h, ma r)) = F h-K h+N h) :
    (gb b+mb b)-(ga a+ma a)=tf-tk+tn := by
  have filt : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have la := (right_edge_average_limit ga ca a).mono_left filt
  have lb := (left_edge_average_limit gb cb b).mono_left filt
  have lm := (right_edge_average_limit ma cm a).mono_left filt
  have lmb := (left_edge_average_limit mb cn b).mono_left filt
  have left := (lb.add lmb).sub (la.add lm)
  have right := (lf.sub lk).add ln
  apply tendsto_nhds_unique (left.congr' ?_) right
  filter_upwards [eq] with h he
  linear_combination h⁻¹*he
end

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] weakDualNorm weakDualSpace waveFormNorm waveFormSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- All-time energy equality for actual bounded weak trajectories carrying
the two genuine physical primitive equations. Genuine endpoint values occur
on both sides, not the values of an a.e.-defined scalar representative. -/
theorem endpoint_energy_from_primitives {a b : ℝ} (ab : a<b) (J : V →L[ℝ] H)
    (A : ℝ → Form V) (M : ℝ → Form H) (ca : ContDiff ℝ 1 A) (cm : ContDiff ℝ 1 M)
    (sa : ∀ r ∈ Icc a b, ∀ x y, A r x y=A r y x)
    (sm : ∀ r ∈ Icc a b, ∀ x y, M r x y=M r y x)
    (x d : ℝ → V) (w p q : ℝ → H)
    (x2 : MemLp ((Ioc a b).indicator x) 2 (volume : Measure ℝ))
    (w2 : MemLp ((Ioc a b).indicator w) 2 (volume : Measure ℝ))
    (q2 : MemLp ((Ioc a b).indicator q) 2 (volume : Measure ℝ))
    (d2 : MemLp ((Ioc a b).indicator d) 2 (volume : Measure ℝ))
    (p2 : MemLp ((Ioc a b).indicator p) 2 (volume : Measure ℝ))
    (xbnd : ∃ C : ℝ, ∀ r, ‖x r‖ ≤ C)
    (pbnd : ∃ C : ℝ, ∀ r ∈ Icc a b, ‖p r‖ ≤ C)
    (xweak : ∀ z, Continuous fun r => inner ℝ (x r) z)
    (wweak : ∀ z, Continuous fun r => inner ℝ (w r) z)
    (dp : ∀ r ∈ Ioc a b, ∀ z, inner ℝ (d r) z=inner ℝ (q r) (J z)-A r (x r) z)
    (pp : ∀ r ∈ Icc a b, ∀ z, inner ℝ (p r) z=M r (w r) z)
    (ix : ∀ r z : ℝ, J (holdWaveEndpoints a b x (x a) (x b) z-holdWaveEndpoints a b x (x a) (x b) r)
      = ∫ t in r..z, (Ioc a b).indicator w t)
    (ip : ∀ r z : ℝ, J.adjoint (holdWaveEndpoints a b p (p a) (p b) z-
        holdWaveEndpoints a b p (p a) (p b) r) = ∫ t in r..z, (Ioc a b).indicator d t) :
    (M b (w b) (w b)+A b (x b) (x b))-(M a (w a) (w a)+A a (x a) (x a)) =
      2*(∫ r in a..b, inner ℝ (q r) (w r))+
        (∫ r in a..b, deriv A r (x r) (x r))-(∫ r in a..b, deriv M r (w r) (w r)) := by
  let Ac (r : ℝ) := A (projIcc a b ab.le r)
  let Mc (r : ℝ) := M (projIcc a b ab.le r)
  let X := holdWaveEndpoints a b x (x a) (x b)
  let Z := (Ioc a b).indicator x
  let W := (Ioc a b).indicator w
  let Q := (Ioc a b).indicator q
  have eqp (r : ℝ) (hr : r ∈ Icc a b) : (projIcc a b ab.le r : ℝ)=r :=
    congrArg Subtype.val (Set.projIcc_of_mem ab.le hr)
  have ea (r : ℝ) (hr : r ∈ Icc a b) : Ac r=A r := congrArg A (eqp r hr)
  have em (r : ℝ) (hr : r ∈ Icc a b) : Mc r=M r := congrArg M (eqp r hr)
  obtain ⟨⟨cA,bA⟩,⟨kA,lA⟩,da,sA⟩ := clamped_time_form_regular ab A ca sa
  obtain ⟨⟨cM,bM⟩,⟨kM,lM⟩,dm,sM⟩ := clamped_time_form_regular ab M cm sm
  change LipschitzWith kA Ac at lA
  change LipschitzWith kM Mc at lM
  obtain ⟨R,bx⟩ := xbnd
  obtain ⟨S,bp⟩ := pbnd
  have ba : ∃ C : ℝ, ‖x a‖≤C ∧ ‖x b‖≤C ∧ ∀ r ∈ Ioc a b, ‖x r‖≤C :=
    ⟨R,bx a,bx b,fun r _ => bx r⟩
  have bm : ∃ C : ℝ, ‖p a‖≤C ∧ ‖p b‖≤C ∧ ∀ r ∈ Ioc a b, ‖p r‖≤C :=
    ⟨S,bp a ⟨le_rfl,ab.le⟩,bp b ⟨ab.le,le_rfl⟩,fun r hr => bp r (Ioc_subset_Icc_self hr)⟩
  have testA (z : V) : Continuous fun r => Ac r (x r) z := by
    have test := continuous_moving_weak_test (fun r => Ac r z)
      (lA.continuous.clm_apply continuous_const) x R bx xweak
    convert test using 1
    funext r
    exact sA r (x r) z
  have testM (z : H) : Continuous fun r => inner ℝ z (w r) := by
    convert wweak z using 1
    funext r
    exact real_inner_comm _ _
  let Fh (h : ℝ) := ∫ r : ℝ, inner ℝ (Q r) (J (waveJump h X r))
  let Kh (h : ℝ) := ∫ r : ℝ, Ac r (Z r) (waveJump h Z r)
  let Nh (h : ℝ) := ∫ r : ℝ, Mc r (W r) (waveJump h W r)
  have filt : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have lf : Tendsto (fun h => h⁻¹*Fh h) (𝓝[>] 0) (𝓝 (2*(∫ r in a..b, inner ℝ (q r) (w r)))) := by
    simpa only [Fh,X,Q,map_smul,real_inner_smul_right,integral_const_mul,truncated_power_integral ab.le]
      using held_forcing_centered_limit ab.le J x w q (x a) (x b) x2.aestronglyMeasurable ba w2 q2 ix
  have lk : Tendsto (fun h => h⁻¹*Kh h) (𝓝[>] 0) (𝓝 (-(∫ r in a..b, deriv A r (x r) (x r)))) := by
    simpa only [Kh,Z,map_smul,smul_eq_mul,integral_const_mul,truncated_form_deriv_integral ab.le]
      using (raw_timeCentral_form_limit Ac ((Ioo a b).indicator (deriv A)) cA bA kA lA da sA Z x2).mono_left filt
  have ln : Tendsto (fun h => h⁻¹*Nh h) (𝓝[>] 0) (𝓝 (-(∫ r in a..b, deriv M r (w r) (w r)))) := by
    simpa only [Nh,W,map_smul,smul_eq_mul,integral_const_mul,truncated_form_deriv_integral ab.le]
      using (raw_timeCentral_form_limit Mc ((Ioo a b).indicator (deriv M)) cM bM kM lM dm sM W w2).mono_left filt
  have ef := four_edge_limits a b _ _ _ _ Fh Kh Nh (testA (x a)) (testA (x b)) (testM (p a))
    (testM (p b)) _ _ _ lf lk ln
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h ∧ h≤1 ∧ h≤b-a := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0),
      (eventually_lt_nhds (sub_pos.mpr ab)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)]
      with h h0 h1 h2
    exact ⟨h0,h1.le,h2.le⟩
  have z := ef (small.mono (fun h hh => by
    apply finite_physical_strips hh.1 hh.2.2 J Ac Mc cA cM bA bM lA.continuous.aestronglyMeasurable
      lM.continuous.aestronglyMeasurable x d w p q (x a) (x b) (p a) (p b) x2 w2 q2 ba
      (fun r hr z => by rw [ea r (Ioc_subset_Icc_self hr)]; exact dp r hr z)
      (fun r hr z => by rw [em r (Ioc_subset_Icc_self hr)]; exact pp r (Ioc_subset_Icc_self hr) z)
      (testA _) (testA _) (testM _) (testM _)
    exact held_finite_mixed_pair ab.le J x d w p (x a) (x b) (p a) (p b) x2.aestronglyMeasurable
      p2.aestronglyMeasurable ba bm d2 w2 ix ip h hh.1.le hh.2.1))
  have aa : a ∈ Icc a b := ⟨le_rfl,ab.le⟩
  have bb : b ∈ Icc a b := ⟨ab.le,le_rfl⟩
  rw [ea b bb,ea a aa,pp b bb,pp a aa] at z
  linarith
end

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
