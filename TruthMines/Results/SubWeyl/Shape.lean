module

public import TruthMines.Results.SubWeyl.Powers

/-!
# Mellin integrals of smooth windows

Compact support away from zero gives smooth dependence on both real coordinates
of the complex parameter and allows differentiation under the integral.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory
open scoped ContDiff

structure Shape (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  cpt : HasCompactSupport b
  away : (0:ℝ) ∉ tsupport b

def mellinWindow (b : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ := ↑(b x)*absPower ρ x

def mellinInt (b : ℝ → ℝ) (ρ : ℂ) : ℂ := ∫ x, mellinWindow b ρ x

variable {b : ℝ → ℝ}

theorem mellin_support (b : ℝ → ℝ) (ρ : ℂ) :
    tsupport (mellinWindow b ρ) ⊆ tsupport b := by
  apply closure_mono
  intro x hx
  exact fun e => hx (by simp [mellinWindow,e])

theorem Shape.joint (h : Shape b) : Joint (mellinWindow b) := by
  rw [Joint,contDiff_iff_contDiffAt]
  intro p
  by_cases hx : p.2 = 0
  · have he : b =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.mp (hx ▸ h.away)
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.continuousAt (x := p)).eventually he] with q hq
    change b q.2 = 0 at hq
    simp [Function.uncurry,mellinWindow,hq]
  · change ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => mellinWindow b q.1 q.2) p
    simp only [mellinWindow,absPower,Real.log_abs]
    exact (Complex.ofRealCLM.contDiff.comp (h.smooth.comp contDiff_snd)).contDiffAt.mul
      (contDiffAt_fst.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_snd.log hx))).cexp

theorem Shape.window (h : Shape b) (ρ : ℂ) : Smooth (mellinWindow b ρ) :=
  ⟨h.joint.slice ρ,h.cpt.of_isClosed_subset (isClosed_tsupport _) (mellin_support b ρ)⟩

theorem Shape.log (h : Shape b) : Shape (fun x => b x*Real.log x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,h.cpt.mul_right,
    fun e => h.away (tsupport_mul_subset_left e)⟩
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h.away] with y hy
    change b y = 0 at hy
    simp [hy]
  · exact h.smooth.contDiffAt.mul (contDiffAt_id.log hx)

theorem window_deriv (b : ℝ → ℝ) (x : ℝ) (ρ : ℂ) :
    HasDerivAt (fun z => mellinWindow b z x)
      (mellinWindow (fun t => b t*Real.log t) ρ x) ρ := by
  simp only [mellinWindow,absPower,Real.log_abs]
  convert (((hasDerivAt_id' ρ).mul_const (↑(Real.log x):ℂ)).cexp.const_mul
    (↑(b x):ℂ)) using 1
  push_cast
  ring

theorem Shape.entire (h : Shape b) : Differentiable ℂ (mellinInt b) := by
  have hs : IsCompact (tsupport b) := h.cpt
  have he : mellinInt b = fun z => ∫ x in tsupport b, mellinWindow b z x := by
    ext1 z
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hx' => hx (mellin_support b z hx')).symm
  rw [he]
  intro z
  obtain ⟨K,hk,hz⟩ := exists_compact_mem_nhds z
  obtain ⟨C,hc⟩ := (hk.prod hs).exists_bound_of_continuousOn
    h.log.joint.continuous.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := mellinWindow b) (F' := mellinWindow (fun t => b t*Real.log t))
    (bound := fun _ => C) (μ := MeasureTheory.volume.restrict (tsupport b)) hz
    (Eventually.of_forall fun y => (h.joint.slice y).continuous.aestronglyMeasurable)
    (h.window z).int.integrableOn (h.log.joint.slice z).continuous.aestronglyMeasurable
    ?_ (integrableOn_const hs.measure_ne_top)
    (Eventually.of_forall fun x y _ => window_deriv b x y)).2.differentiableAt
  filter_upwards [ae_restrict_mem hs.measurableSet] with t ht
  exact fun y hy => hc (y,t) ⟨hy,ht⟩

theorem mellinInt_bound (b : ℝ → ℝ) {ρ σ : ℂ} (h : ρ.re = σ.re) :
    ‖mellinInt b ρ‖ ≤ ∫ x, ‖mellinWindow b σ x‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  ext1 x
  by_cases hx : x = 0
  · simp [hx,mellinWindow,absPower]
  simp only [mellinWindow,norm_mul,norm_absPower _ hx,h]


end TruthMines.Results.SubWeyl
