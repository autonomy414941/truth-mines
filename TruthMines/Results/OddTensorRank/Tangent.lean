module

public import TruthMines.Results.OddTensorRank.Ellipse
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Convexity
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.BaseChange
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Distance
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.MeanWidth
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Patch

/-!
# An ellipse at almost every point of a diameter

Rescale the price at an interior time where the squared distance to a site is
differentiable. The two halves of the diameter extend to a full line in the
limit. CAT(0) comparison bounds the distance from the site to every point on
the line. Comparison across opposite points forces equality. The flat diagonal
law on the resulting fan then controls the sum of the two focal distances.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel CAT TensorPrice TensorRate
open Filter Set
open scoped unitInterval Topology

namespace TruthMines.OddTensorRank

variable {K X : Type} [Field K] [MetricSpace X] [Space X] {D t : ℝ}

private lemma width_map {T J : Type} [Finite J] (p : Price K T) (f : J → T) :
    p (Obj.map f (coin K J)) = p.width f := by
  change (p.pull f).width id = _
  rw [p.width_pull, Function.comp_id]

private lemma width_shrink [PriceHull] (p : Price K X) (hp : p.d = dist)
    {J : Type} [Finite J] (x : X) (f : J → X) (a : I) :
    p.width (fun i => chord x (f i) a) ≤ (a : ℝ) * p.width f := by
  have e := PriceHull.joint p (coin K J) (fun _ => x) f
    (fun i => chord x (f i) a) a a.prop
    (fun i => by rw [hp, dist_comm x (chord ..), dist_chord_left])
    (fun i => by rw [hp, dist_chord_right])
  rwa [p.colocate, mul_zero, zero_add, width_map, width_map] at e

namespace Axis

private def sample (h : Axis X D) (x : X) (t : ℝ) (a : I) : Option ℝ → X
  | none => chord (h.pt t) x a
  | some u => h.pt (t + a * u)

private def zoom (h : Axis X D) (p : Price K X) (x : X) (t a : ℝ) : Price K (Option ℝ) :=
  let b := projIcc 0 1 zero_le_one a
  (p.pull (h.sample x t b)).scale (b : ℝ)⁻¹ (inv_nonneg.mpr b.prop.1)

private lemma zoom_d (h : Axis X D) (p : Price K X) (hp : p.d = dist)
    (x : X) (t : ℝ) (a : I) (i j : Option ℝ) :
    (h.zoom p x t a).d i j = (a : ℝ)⁻¹ * dist (h.sample x t a i) (h.sample x t a j) := by
  simp only [zoom, projIcc_of_mem zero_le_one a.prop, Price.d_scale, Price.d_pull, hp]

private lemma zoom_line (h : Axis X D) (p : Price K X) (hp : p.d = dist)
    (x : X) (ht : t ∈ Ioo 0 D) (u v : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, (h.zoom p x t a).d (some u) (some v) = |u - v| := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one),
    nearby ht u, nearby ht v] with a ha ha' hu hv
  change 0 < a at ha
  rw [h.zoom_d p hp x t ⟨a, ha.le, ha'⟩]
  dsimp only [sample]
  rw [h.length hu hv, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos ha,
    inv_mul_cancel_left₀ ha.ne']

private lemma zoom_tip (h : Axis X D) (p : Price K X) (hp : p.d = dist) (x : X) (t : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, (h.zoom p x t a).d none (some 0) = h.radius x t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)]
    with a ha ha'
  change 0 < a at ha
  rw [h.zoom_d p hp x t ⟨a, ha.le, ha'⟩]
  dsimp only [sample, radius]
  rw [mul_zero, add_zero, dist_chord_left, inv_mul_cancel_left₀ ha.ne', dist_comm]

private lemma zoom_limit (h : Axis X D) (p : Price K X) (hp : p.d = dist)
    (x : X) (ht : t ∈ Ioo 0 D) (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ q, Tendsto (h.zoom p x t) (l : Filter ℝ) (𝓝 q) := by
  let R : Option ℝ → ℝ
    | none => h.radius x t
    | some u => |u|
  have e (i) : ∀ᶠ a in (l : Filter ℝ), (h.zoom p x t a).d i (some 0) = R i := by
    cases i with
    | none => exact (h.zoom_tip p hp x t).filter_mono hl
    | some u => simpa [R] using (h.zoom_line p hp x ht u 0).filter_mono hl
  refine Price.ultralimit (fun i j => R i + R j) _ l fun i j => ?_
  filter_upwards [e i, e j] with a hi hj
  refine (PlacementMetric.triangle _ i (some 0) j).trans ?_
  rw [Price.d_symm _ (some 0) j, hi, hj]

private lemma limit_upper (h : Axis X D) (p : Price K X) (hp : p.d = dist)
    (x : X) (ht : t ∈ Ioo 0 D) {α : ℝ}
    (hα : HasDerivAt (fun v => h.radius x v ^ 2) (2 * α) t)
    {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0)
    {q : Price K (Option ℝ)} (hq : Tendsto (h.zoom p x t) (l : Filter ℝ) (𝓝 q)) (u : ℝ) :
    q.d none (some u) ^ 2 ≤ u^2 + h.radius x t ^ 2 + 2 * α * u := by
  have hu : Tendsto (fun a : ℝ => (1 - a) * u^2 + h.radius x t ^ 2) (𝓝[>] 0)
      (𝓝 (u^2 + h.radius x t ^ 2)) := by
    simpa using (show ContinuousWithinAt (fun a : ℝ => (1 - a) * u^2 + h.radius x t ^ 2)
      (Ioi 0) 0 by fun_prop).tendsto
  refine le_of_tendsto_of_tendsto
    ((((Price.continuous_d none (some u)).tendsto q).comp hq).pow 2)
    ((hu.add (radial_limit hα u)).mono_left hl) (Eventually.filter_mono hl ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one),
    nearby ht u] with a ha ha' hu'
  change 0 < a at ha
  change (h.zoom p x t a).d none (some u) ^ 2 ≤ _
  rw [h.zoom_d p hp x t ⟨a, ha.le, ha'⟩]
  exact h.radial_bound x ht (a := ⟨a, ha.le, ha'⟩) ha u hu'

private lemma limit_lower (h : Axis X D) (p : Price K X) (hp : p.d = dist)
    (x : X) (ht : t ∈ Ioo 0 D)
    {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0)
    {q : Price K (Option ℝ)} (hq : Tendsto (h.zoom p x t) (l : Filter ℝ) (𝓝 q))
    (u : ℝ) (hu : u ∈ Icc 0 D) :
    q.d none (some (u - t)) ≤ h.radius x u := by
  refine le_of_tendsto (((Price.continuous_d _ _).tendsto q).comp hq)
    (Eventually.filter_mono hl ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)]
    with a ha ha'
  change 0 < a at ha
  let b : I := ⟨a, ha.le, ha'⟩
  change (h.zoom p x t a).d none (some (u-t)) ≤ _
  rw [h.zoom_d p hp x t b]
  simp only [sample, h.linear (Ioo_subset_Icc_self ht) hu]
  rw [inv_mul_le_iff₀ (show 0 < (b : ℝ) from ha)]
  exact dist_chord_tip _ _ _ _

private def marks (D t : ℝ) : Fin 3 → Option ℝ :=
  ![some (0 - t), some (D - t), none]

private lemma width_limit [PriceHull] (h : Axis X D) (p : Price K X) (hp : p.d = dist)
    (x : X) (ht : t ∈ Ioo 0 D) (hw : p.width ![h.pt 0, h.pt D, x] ≤ 1)
    {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0)
    {q : Price K (Option ℝ)} (hq : Tendsto (h.zoom p x t) (l : Filter ℝ) (𝓝 q)) :
    q.width (marks D t) ≤ 1 := by
  refine le_of_tendsto (((Price.continuous_eval _).tendsto q).comp hq)
    (Eventually.filter_mono hl ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)]
    with a ha ha'
  change 0 < a at ha
  let b : I := ⟨a, ha.le, ha'⟩
  let f : Fin 3 → X := ![h.pt 0, h.pt D, x]
  have hD := (ht.1.trans ht.2).le
  have he : h.sample x t b ∘ marks D t = fun i => chord (h.pt t) (f i) b := by
    funext i
    fin_cases i
    · exact h.linear (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr hD) b
    · exact h.linear (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hD) b
    · rfl
  change (h.zoom p x t a).width (marks D t) ≤ 1
  simp only [zoom, show projIcc 0 1 zero_le_one a = b from projIcc_of_mem _ (show a ∈ Icc (0:ℝ) 1 from ⟨ha.le, ha'⟩), Price.width_scale, Price.width_pull]
  change (b : ℝ)⁻¹ * p.width (h.sample x t b ∘ marks D t) ≤ 1
  rw [he, inv_mul_le_iff₀ (show 0 < (b : ℝ) from ha)]
  exact (width_shrink p hp _ f b).trans (mul_le_mul_of_nonneg_left hw b.prop.1)

/-- The upper distance estimates on the two halves of the line are simultaneously sharp. -/
private lemma exact_limit (h : Axis X D) (p : Price K X) (hp : p.d = dist)
    (x : X) (ht : t ∈ Ioo 0 D) {α : ℝ}
    (hα : HasDerivAt (fun v => h.radius x v ^ 2) (2 * α) t)
    {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0)
    {q : Price K (Option ℝ)} (hq : Tendsto (h.zoom p x t) (l : Filter ℝ) (𝓝 q)) :
    (∀ u v : ℝ, q.d (some u) (some v) = |u - v|) ∧
    ∃ z : ℂ, ∀ u : ℝ, q.d none (some u) = dist z (u : ℂ) ∧
      dist z (u : ℂ) ^ 2 = u^2 + h.radius x t ^ 2 + 2 * α * u := by
  have line (u v : ℝ) : q.d (some u) (some v) = |u - v| :=
    tendsto_nhds_unique (((Price.continuous_d _ _).tendsto q).comp hq)
      (tendsto_const_nhds.congr' ((h.zoom_line p hp x ht u v).filter_mono hl |>.mono (fun _ e => e.symm)))
  have tip : q.d none (some 0) = h.radius x t :=
    tendsto_nhds_unique (((Price.continuous_d _ _).tendsto q).comp hq)
      (tendsto_const_nhds.congr' ((h.zoom_tip p hp x t).filter_mono hl |>.mono (fun _ e => e.symm)))
  have sharp (u : ℝ) : q.d none (some u) ^ 2 = u^2 + h.radius x t ^ 2 + 2 * α * u := by
    have hu := h.limit_upper p hp x ht hα hl hq u
    have hv := h.limit_upper p hp x ht hα hl hq (-u)
    have mid := TensorRate.cn q (some u) (some (-u)) (some 0) none (t := 1/2)
      (by constructor <;> norm_num)
      (by rw [line, line, sub_zero, sub_neg_eq_add, ← two_mul, abs_mul]; norm_num; linarith)
      (by rw [line, line, sub_zero, abs_neg, sub_neg_eq_add, ← two_mul, abs_mul]; norm_num; linarith)
    rw [line, sq_abs, tip] at mid
    apply le_antisymm hu
    linear_combination 2 * mid + hv
  have hv : 0 ≤ h.radius x t ^ 2 - α ^ 2 := by
    nlinarith [sharp (-α), sq_nonneg (q.d none (some (-α)))]
  let z : ℂ := ⟨-α, √(h.radius x t ^ 2 - α ^ 2)⟩
  refine ⟨line, z, fun u => ?_⟩
  have e : dist z (u : ℂ) ^ 2 = u^2 + h.radius x t ^ 2 + 2 * α * u := by
    rw [complex_real_dist_sq]
    dsimp only [z]
    rw [Real.sq_sqrt hv]
    ring
  exact ⟨(sq_eq_sq₀ (q.nonneg _) dist_nonneg).mp ((sharp u).trans e.symm), e⟩

private lemma flat_perimeter [PriceHull] (fl : FlatLaw) (q : Price K (Option ℝ))
    (hD : 0 ≤ D) (hw : q.width (marks D t) ≤ 1)
    (line : ∀ u v : ℝ, q.d (some u) (some v) = |u - v|) (z : ℂ)
    (tip : ∀ u : ℝ, q.d none (some u) = dist z (u : ℂ)) :
    D + dist z ((0 - t : ℝ) : ℂ) + dist z ((D - t : ℝ) : ℂ) ≤ 2 := by
  classical
  obtain ⟨Y, _, _, _, p, e, hp, rfl⟩ := PriceHull.hull q
  simp only [Price.d_pull, hp] at line tip
  have fan : Fan (fun u => e (some u)) (e none) z := ⟨line,tip⟩
  obtain ⟨C, hc, f, hf, ⟨hz, ez⟩, base⟩ := fan.patch
  obtain ⟨ha, ea⟩ := base (0 - t)
  obtain ⟨hb, eb⟩ := base (D - t)
  let a := ((0 - t : ℝ) : ℂ)
  let b := ((D - t : ℝ) : ℂ)
  let g : Fin 3 → C := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨z, hz⟩]
  have eg : f ∘ g = e ∘ marks D t := by
    funext i
    fin_cases i
    · exact ea
    · exact eb
    · exact ez
  have im : Finset.univ.image (fun i => (g i : ℂ)) = {a,b,z} := by
    ext w
    simp [Fin.exists_fin_succ, g, eq_comm]
  let r : Rates K Y := ⟨_, PriceCorrespondence.of_prerequisites.rates p⟩
  have rd : r.d = dist := hp
  have hw' := fl r C hc f (fun v w => by rw [rd, hf.dist_eq]) g
  rw [eg, im, W_triangle, dist_comm b z, show dist a b = D by
    rw [complex_line_dist, sub_sub_sub_cancel_right, zero_sub, abs_neg, abs_of_nonneg hD]] at hw'
  rw [Price.width_pull] at hw
  change r.width (e ∘ marks D t) ≤ 1 at hw
  rw [hw'] at hw
  change D + dist z a + dist z b ≤ 2
  linarith

theorem profile [PriceHull] (fl : FlatLaw) (h : Axis X D)
    (p : Price K X) (hp : p.d = dist) (x : X)
    (h₀ : h.radius x 0 ≤ D) (h₁ : h.radius x D ≤ D)
    (htp : h.radius x 0 + h.radius x D ≤ 1 + √(1 - D))
    (hw : p.width ![h.pt 0, h.pt D, x] ≤ 1) :
    Profile D (h.radius x) := by
  refine ⟨h.lip_radius x, fun _ => dist_nonneg, h₀, h₁, htp, (h.dense x).mono ?_⟩
  intro t hd ht
  change DifferentiableAt ℝ (fun u => h.radius x u ^ 2) t at hd
  let α := deriv (fun u => h.radius x u ^ 2) t / 2
  have hα : HasDerivAt (fun v => h.radius x v ^ 2) (2 * α) t := by
    rw [show 2 * α = _ from mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hd.hasDerivAt
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (𝓝[>] (0:ℝ))
  obtain ⟨q, hq⟩ := h.zoom_limit p hp x ht l hl
  obtain ⟨line, z, tip⟩ := h.exact_limit p hp x ht hα hl hq
  have eq (u : ℝ) : dist z ((u-t : ℝ) : ℂ) ^ 2 =
      (u - (z.re + t)) ^ 2 + z.im ^ 2 := by rw [complex_real_dist_sq]; ring
  refine ⟨⟨z.re + t, z.im ^ 2, dist z ((0 - t : ℝ) : ℂ), dist z ((D - t : ℝ) : ℂ),
    sq_nonneg _, dist_nonneg, dist_nonneg, ?_, eq D, ?_, ?_,
    flat_perimeter fl q (ht.1.trans ht.2).le (h.width_limit p hp x ht hw hl hq) line z
      (fun u => (tip u).1)⟩⟩
  · simpa only [zero_sub, neg_sq] using eq 0
  · rw [← eq, (tip _).2]
    ring
  · intro u hu
    rw [← eq, ← (tip _).1]
    exact pow_le_pow_left₀ (q.nonneg _) (h.limit_lower p hp x ht hl hq u hu) 2

end Axis

end TruthMines.OddTensorRank
