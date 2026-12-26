module

public import TruthMines.Results.OddTensorRank.FlatFan
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A unit-speed segment and the first variation of squared distance
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.Schanuel.CAT
open Filter Set MeasureTheory
open scoped unitInterval Topology

namespace TruthMines.OddTensorRank

/-- A closed unit-speed segment parametrized on the real line. -/
structure Axis (X : Type*) [MetricSpace X] (D : ℝ) where
  pt : ℝ → X
  lip : LipschitzWith 1 pt
  length : ∀ {s t : ℝ}, s ∈ Icc 0 D → t ∈ Icc 0 D → dist (pt s) (pt t) = |s - t|

namespace Axis

variable {X : Type*} [MetricSpace X] {D : ℝ}

theorem between [Space X] (a b : X) (hD : 0 < D) (hab : dist a b = D) :
    ∃ h : Axis X D, h.pt 0 = a ∧ h.pt D = b := by
  let c (u : Icc (0:ℝ) D) : I :=
    ⟨u / D, div_nonneg u.prop.1 hD.le, (div_le_one hD).mpr u.prop.2⟩
  let g (u : Icc (0:ℝ) D) := chord a b (c u)
  have hg : Isometry g := by
    refine Isometry.of_dist_eq fun u v => ?_
    dsimp only [g]
    rw [dist_chord_time, hab, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp [c]
    rw [← sub_div, abs_div, abs_of_pos hD, div_mul_cancel₀ _ hD.ne']
  let f := g ∘ projIcc 0 D hD.le
  have eq {s : ℝ} (hs : s ∈ Icc 0 D) : f s = g ⟨s, hs⟩ := by
    rw [show f s = g _ by rfl, projIcc_of_mem hD.le hs]
  refine ⟨⟨f, hg.lipschitzWith.comp (LipschitzWith.projIcc hD.le) |>.weaken (by simp), ?_⟩, ?_, ?_⟩
  · intro s t hs ht
    rw [eq hs, eq ht, hg.dist_eq, Subtype.dist_eq, Real.dist_eq]
  · change f 0 = _
    rw [eq (left_mem_Icc.mpr hD.le)]
    have e : c ⟨0, left_mem_Icc.mpr hD.le⟩ = 0 := Subtype.ext (by simp [c])
    simp [g, e]
  · change f D = _
    rw [eq (right_mem_Icc.mpr hD.le)]
    have e : c ⟨D, right_mem_Icc.mpr hD.le⟩ = 1 := Subtype.ext (by simp [c, hD.ne'])
    simp [g, e]

variable (h : Axis X D)

/-- The profile giving the distances of a site to the segment. -/
def radius (x : X) (t : ℝ) := dist x (h.pt t)

lemma lip_radius (x : X) : LipschitzWith 1 (h.radius x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  rw [Real.dist_eq]
  exact (abs_dist_sub_le (h.pt s) (h.pt t) x |>.trans
    (h.lip.dist_le_mul s t)) |>.trans' (by simp [radius, dist_comm x])

lemma dense (x : X) :
    Dense {t | DifferentiableAt ℝ (fun u => h.radius x u ^ 2) t} := by
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [(h.lip_radius x).ae_differentiableAt (μ := volume)] with t ht
  exact ht.pow 2

lemma linear [Space X] {s t : ℝ} (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D) (a : I) :
    h.pt (s + a * (t - s)) = chord (h.pt s) (h.pt t) a := by
  have h₀ := a.prop.1
  have h₁ := a.prop.2
  have hm : s + a * (t - s) ∈ Icc (0:ℝ) D := by
    constructor
    · nlinarith [hs.1, ht.1]
    · nlinarith [hs.2, ht.2]
  apply eq_chord
  · rw [h.length hm hs, h.length hs ht, add_sub_cancel_left, abs_mul,
      abs_of_nonneg h₀, abs_sub_comm t]
  · rw [h.length hm ht, h.length hs ht, show s + a * (t - s) - t = (1 - (a:ℝ)) * (s - t)
      by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁)]

lemma nearby {t : ℝ} (ht : t ∈ Ioo 0 D) (u : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, t + a * u ∈ Icc 0 D := by
  have hf : Tendsto (fun a : ℝ => t + a * u) (𝓝[>] 0) (𝓝 t) := by
    simpa using (show ContinuousWithinAt (fun a : ℝ => t + a * u) (Ioi 0) 0 by fun_prop).tendsto
  exact hf.eventually (Icc_mem_nhds ht.1 ht.2)

/-- A finite-scale comparison which retains the quadratic term in the tangent. -/
lemma radial_bound [Space X] (x : X) {t : ℝ} (ht : t ∈ Ioo 0 D)
    {a : I} (ha : 0 < (a : ℝ)) (u : ℝ) (hu : t + a * u ∈ Icc 0 D) :
    ((a : ℝ)⁻¹ * dist (chord (h.pt t) x a) (h.pt (t + a * u))) ^ 2 ≤
      (1 - (a : ℝ)) * u^2 + h.radius x t ^ 2 +
        (a : ℝ)⁻¹ * (h.radius x (t + a * u) ^ 2 - h.radius x t ^ 2) := by
  have e := cn (h.pt t) x a (h.pt (t + a * u))
  rw [h.length hu (Ioo_subset_Icc_self ht), add_sub_cancel_left, sq_abs,
    dist_comm (h.pt (t + a * u)) x, dist_comm (h.pt t) x, dist_comm] at e
  unfold radius
  field_simp
  linear_combination e

end Axis

lemma radial_limit {f : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt f a t) (u : ℝ) :
    Tendsto (fun s : ℝ => s⁻¹ * (f (t + s * u) - f t)) (𝓝[>] 0) (𝓝 (a * u)) := by
  have hd : HasDerivAt (fun s : ℝ => t + s * u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const u).const_add t
  have hf : HasDerivAt f a (t + 0 * u) := by simpa
  have e := (hasDerivAt_iff_tendsto_slope_zero.mp (hf.comp 0 hd)).mono_left
    (nhdsGT_le_nhdsNE (a := (0 : ℝ)))
  simpa only [Function.comp_def, zero_add, zero_mul, add_zero, smul_eq_mul] using e

/-- Right limits at endpoints of generic estimates. -/
lemma dense_right {G : Set ℝ} (hg : Dense G) {a b : ℝ} (hab : a < b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hh : Continuous g)
    (h : ∀ x ∈ Ioo a b, x ∈ G → f x ≤ g x) :
    f a ≤ g a := by
  have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le
  have hs : Ioo a b ⊆ {x | f x ≤ g x} :=
    (hg.open_subset_closure_inter isOpen_Ioo).trans
      (closure_minimal (fun x hx => h x hx.1 hx.2) (isClosed_le hf hh))
  exact closure_minimal hs (isClosed_le hf hh) ha

end TruthMines.OddTensorRank
