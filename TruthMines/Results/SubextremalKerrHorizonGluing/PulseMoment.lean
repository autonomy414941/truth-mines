module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseVariation

/-!
# Exponential moments of the first variation along stationary orbits
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


open MeasureTheory

abbrev spanT := uIcc (-(1/4) : ℝ) (1/4)

def trace (κ d : ℝ) (F : Family) (z : Vec4) (t : ℝ) : ℝ :=
  Real.exp (-d*t) * variation F (boost κ t z)

def moment (κ d : ℝ) (F : Family) (z : Vec4) : ℝ :=
  ∫ t in (-(1/4) : ℝ)..1/4, trace κ d F z t

/-- A germ around the whole orbit segment, including the endpoints. -/
def Regular (κ : ℝ) (o : Vec4) (n : ℕ) (F : Family) : Prop :=
  ∀ t ∈ spanT, ContDiffAt ℝ ((n : ℕ∞ω)+1) (Function.uncurry F) (0,boost κ t o)

variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

lemma Regular.near (h : Regular κ o n F) : ∀ᶠ z in 𝓝 o, Regular κ z n F := by
  apply Parametric.tube (p := fun q => ContDiffAt ℝ ((n : ℕ∞ω)+1)
    (Function.uncurry F) (0,boost κ q.2 q.1)) isCompact_uIcc
  intro t ht
  have he : ContinuousAt (fun q : Vec4 × ℝ => ((0 : ℝ),boost κ q.2 q.1)) (o,t) :=
    continuousAt_const.prodMk_nhds (boost_smooth κ).continuous.continuousAt
  exact he.tendsto.eventually ((h t ht).eventually (by simp))

lemma Regular.diff (h : Regular κ o n F) {t : ℝ} (ht : t ∈ spanT) :
    DifferentiableAt ℝ (Function.uncurry F) (0,boost κ t o) :=
  (h t ht).differentiableAt (by simp)

lemma trace_smooth (d : ℝ) (h : Regular κ o n F) {t : ℝ} (ht : t ∈ spanT) :
    ContDiffAt ℝ n (fun p : Vec4 × ℝ => trace κ d F p.1 p.2) (o,t) := by
  exact (show ContDiffAt ℝ n (fun p : Vec4 × ℝ => Real.exp (-d*p.2)) (o,t)
    by fun_prop).mul ((variation_smooth (h t ht)).comp (o,t)
      ((boost_smooth κ).of_le (by simp)).contDiffAt)

lemma trace_continuous (d : ℝ) (h : Regular κ o n F) {t : ℝ} (ht : t ∈ spanT) :
    ContinuousAt (trace κ d F o) t :=
  ContinuousAt.comp (g := fun p : Vec4 × ℝ => trace κ d F p.1 p.2)
    (f := fun s : ℝ => (o,s)) (trace_smooth d h ht).continuousAt
      (continuousAt_const.prodMk_nhds continuousAt_id)

lemma trace_integrable (d : ℝ) (h : Regular κ o n F) :
    IntervalIntegrable (trace κ d F o) volume (-(1/4)) (1/4) :=
  ContinuousOn.intervalIntegrable (fun _ ht => (trace_continuous d h ht).continuousWithinAt)

lemma moment_pd (d : ℝ) (i : Fin 4) (h : Regular κ o (n+1) F) :
    pderiv4 i (moment κ d F) o = moment κ (d + rate κ i) (pd i F) o := by
  let H := fun p : Vec4 × ℝ => trace κ d F p.1 p.2
  have hc (t : ℝ) (ht : t ∈ spanT) : ContDiffAt ℝ 1 (variation F) (boost κ t o) :=
    (variation_smooth (h t ht)).of_le (by simp)
  have hh : ∀ t ∈ spanT, ContDiffAt ℝ 1 H (o,t) := by
    intro t ht
    exact (trace_smooth d h ht).of_le (by simp)
  unfold moment pderiv4
  rw [Parametric.integral_partial (F := H) hh]
  apply intervalIntegral.integral_congr
  intro t ht
  have hd := (hc t ht).differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ (fun z => variation F (boost κ t z)) o :=
    hd.comp o (boost_deriv κ t o).differentiableAt
  change pderiv4 i (fun z => Real.exp (-d*t) * variation F (boost κ t z)) o =
    Real.exp (-(d + rate κ i)*t) * variation (pd i F) (boost κ t o)
  rw [pderiv4_const_mul hd',partial_boost _ _ _ _ hd,variation_pd i
    ((h t ht).of_le (by norm_cast; omega)),← mul_assoc,← Real.exp_add]
  congr 2
  ring


end TruthMines.SubextremalKerrHorizonGluing.Pulse
