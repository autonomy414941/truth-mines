module

public import TruthMines.Results.StationaryPrehorizonClosure.Pullback
public import TruthMines.Results.StationaryPrehorizonClosure.VectorSystem
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # A parameter-dependent disk system

Both residual bounds are uniform in the parameter. We extend the smooth
germs simultaneously so log-polar cylinders can be defined on all of ℝ².
No equation away from the initial neighborhood is used.
-/

open Metric
abbrev Domain := Base × Plane

def slice {E F : Type*} (f : E × Plane → F) (x : E) (w : Plane) := f (x,w)

section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × Plane → F} {x : E} {w : Plane}

theorem slice_smooth (hf : ContDiffAt ℝ ∞ f (x,w)) :
    ContDiffAt ℝ ∞ (slice f x) w :=
  hf.comp w (contDiffAt_const.prodMk contDiffAt_id)

theorem slice_deriv (hf : ContDiffAt ℝ ∞ f (x,w)) (v : Plane) :
    along v (slice f x) w = fderiv ℝ f (x,w) (0,v) := by
  have dh := ((hf.differentiableAt (by simp)).hasFDerivAt).comp w
    ((hasFDerivAt_const (𝕜 := ℝ) x w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))
  exact congrArg (fun L : Plane →L[ℝ] F => L v) dh.fderiv

theorem smooth_sliced (h : ∀ᶠ y in 𝓝 (x,w), ContDiffAt ℝ ∞ f y) (v : Plane) :
    ContDiffAt ℝ ∞ (fun y : E × Plane => along v (slice f y.1) y.2) (x,w) := by
  have hd := h.self_of_nhds.fderiv_right (m := ∞) (by simp)
  refine (hd.clm_apply (contDiffAt_const (c := ((0 : E),v)))).congr_of_eventuallyEq ?_
  filter_upwards [h] with y hy using slice_deriv (x := y.1) (w := y.2) hy v

omit [NormedSpace ℝ E] in
theorem near_slice {P : E × Plane → Prop}
    (h : ∀ᶠ y in 𝓝 (x,w), P y) : ∀ᶠ v in 𝓝 w, P (x,v) :=
  (continuousAt_const.prodMk continuousAt_id).eventually h

theorem clip [FiniteDimensional ℝ E] {P : E → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ y, P (f y)) ∧ f =ᶠ[𝓝 x] id := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨φ, hs, _, hd, _, hx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds x hr)
  let a := fun y => Real.smoothTransition (2 * φ y)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.mul hd)
  refine ⟨fun y => x + a y • (y - x), contDiff_const.add
    (ha.smul (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · intro y
    by_cases hy : φ y = 0
    · have he : a y = 0 := Real.smoothTransition.zero_of_nonpos (by simp [hy])
      simpa [he] using h.self_of_nhds
    · have hm : y ∈ ball x r := hs (subset_tsupport φ hy)
      have h1 : 0 ≤ a y := Real.smoothTransition.nonneg _
      have h2 : a y ≤ 1 := Real.smoothTransition.le_one _
      apply hr'
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg h1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans_lt
        (by simpa [dist_eq_norm] using hm)
  · have hp : 1/2 < φ x := by rw [hx]; norm_num
    filter_upwards [hd.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    have he : a y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [he]

end Calculus

structure Disk where
  u : Domain → DataSpace
  z : Domain → ℂ
  s : Domain → ℝ
  d : Domain → ℝ

namespace Disk
variable (D : Disk)

structure SmoothAt (y : Domain) : Prop where
  u : ContDiffAt ℝ ∞ D.u y
  z : ContDiffAt ℝ ∞ D.z y
  s : ContDiffAt ℝ ∞ D.s y
  d : ContDiffAt ℝ ∞ D.d y
  pos : 0 < D.d y

def first (y : Domain) :=
  along ex (slice D.u y.1) y.2 + D.s y • along ey (slice D.u y.1) y.2 +
    D.d y • rot (along ey (slice D.u y.1) y.2)

def second (y : Domain) := along y.2 (slice D.z y.1) y.2 + D.z y

def Tests (K : ℝ) (y : Domain) :=
  ‖D.first y‖ ≤ K * (‖D.u y‖ + ‖D.z y‖) ∧
  ‖D.second y‖ ≤ ‖y.2‖ * (K * (‖D.u y‖ + ‖D.z y‖))

def Zero (y : Domain) := D.u y = 0 ∧ D.z y = 0

def Germ (x : Base) := ∀ᶠ v in 𝓝 (0 : Plane), D.Zero (x,v)

def extend (f : Domain → Domain) : Disk := ⟨D.u ∘ f, D.z ∘ f, D.s ∘ f, D.d ∘ f⟩

theorem same {y : Domain} {f : Domain → Domain} (he : f =ᶠ[𝓝 y] id) (K : ℝ) :
    ((D.extend f).Zero y ↔ D.Zero y) ∧ ((D.extend f).Tests K y ↔ D.Tests K y) := by
  have ee : f y = y := he.eq_of_nhds
  have hs (E : Type) (F : Domain → E) : slice (F ∘ f) y.1 =ᶠ[𝓝 y.2] slice F y.1 :=
    (near_slice (x := y.1) (w := y.2) he).mono fun _ h => congrArg F h
  simp only [Zero, Tests, first, second, extend, Function.comp_apply, ee,
    along_eq (hs _ D.u), along_eq (hs _ D.z), and_self]

theorem globalize {y : Domain} {K : ℝ}
    (hs : ∀ᶠ x in 𝓝 y, D.SmoothAt x) (ht : ∀ᶠ x in 𝓝 y, D.Tests K x) :
    ∃ G : Disk, (∀ x, G.SmoothAt x) ∧ (∀ᶠ x in 𝓝 y, G.Tests K x) ∧
      ∀ᶠ x in 𝓝 y, G.Zero x ↔ D.Zero x := by
  obtain ⟨f,hf,hg,he⟩ := clip hs
  refine ⟨D.extend f, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hu,hz,hs',hd,hp⟩ := hg x
    exact ⟨hu.comp x hf.contDiffAt, hz.comp x hf.contDiffAt,
      hs'.comp x hf.contDiffAt, hd.comp x hf.contDiffAt, hp⟩
  · filter_upwards [he.eventuallyEq_nhds, ht] with x hx hx' using
      (D.same hx K).2.mpr hx'
  · exact he.eventuallyEq_nhds.mono fun _ hx => (D.same hx K).1

end Disk
end TruthMines.Results.StationaryPrehorizonClosure
