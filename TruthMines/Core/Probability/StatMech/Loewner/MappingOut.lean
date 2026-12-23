module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Convex.Contractible

/-!
# The mapping-out function of a hull in the upper half-plane

A mapping-out function of a bounded set `K` is a conformal map `g` of the complement of `K` in the
upper half-plane onto the upper half-plane with `g z - z → 0` at infinity (`IsMappingOut`). If
`z (g z - z) → c`, then `c` is the half-plane capacity of `K` (`HasHalfPlaneCapacity`).

The main result is the uniqueness of `g` (`IsMappingOut.eqOn`), hence of the half-plane capacity
(`HasHalfPlaneCapacity.unique`). The existence for every hull is not treated here.

Proof. Let `g` and `g'` be mapping-out functions and `φ = g' ∘ g⁻¹`. The inverse `g⁻¹` moves points
high above `K` by at most `1`, so `φ (i y) - i y → 0` for `y → ∞`. The Schwarz–Pick inequality for
the points `i y` and `w` (`schwarzPick_upperHalfPlane`) gives `Im w ≤ Im (φ w)` in the limit. By
symmetry `Im φ w = Im w`, so `φ w - w` is constant, and the constant is `0`. This argument does not
use the Schwarz reflection principle or boundary values.

It also uses that the inverse of an injective holomorphic function is holomorphic
(`differentiableOn_of_bijOn`).

Reference: N. Berestycki, J. R. Norris, *Lectures on Schramm–Loewner Evolution*, 2016, Theorem 4.3
for the uniqueness, and Section 6.2 for the half-plane capacity.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology Bornology ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ## Injective holomorphic functions -/

section Injective

variable {g h : ℂ → ℂ} {D E : Set ℂ}

private theorem not_eventually_const (hD : IsOpen D) (hinj : InjOn g D) {z : ℂ} (hz : z ∈ D) :
    ¬ ∀ᶠ x in 𝓝 z, g x = g z := fun hc ↦ by
  have h1 : ∀ᶠ x in 𝓝[≠] z, g x = g z ∧ x ∈ D :=
    (hc.and (hD.mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, ⟨hx, hxD⟩, hne⟩ := (h1.and self_mem_nhdsWithin).exists
  exact hne (hinj hxD hz hx)

/-- An injective holomorphic function is open. -/
theorem nhds_le_map_nhds_of_injOn (hD : IsOpen D) (hg : DifferentiableOn ℂ g D) (hinj : InjOn g D)
    {z : ℂ} (hz : z ∈ D) : 𝓝 (g z) ≤ map g (𝓝 z) :=
  (hg.analyticAt (hD.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds.resolve_left
    (not_eventually_const hD hinj hz)

/-- The inverse of an injective holomorphic function is holomorphic. -/
theorem differentiableOn_of_bijOn (hD : IsOpen D) (hg : DifferentiableOn ℂ g D)
    (hb : BijOn g D E) (hl : LeftInvOn h g D) : DifferentiableOn ℂ h E := by
  have hcont {z : ℂ} (hz : z ∈ D) : Tendsto h (𝓝 (g z)) (𝓝 z) := by
    refine Tendsto.mono_left ?_ (nhds_le_map_nhds_of_injOn hD hg hb.injOn hz)
    rw [tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hD.mem_nhds hz] with x hx using (hl hx).symm
  have hE {z : ℂ} (hz : z ∈ D) : E ∈ 𝓝 (g z) := by
    rw [← hb.image_eq]
    exact nhds_le_map_nhds_of_injOn hD hg hb.injOn hz (image_mem_map (hD.mem_nhds hz))
  have hr {w : ℂ} (hw : w ∈ E) : g (h w) = w := by
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
    rw [hl hz]
  have hd {z : ℂ} (hz : z ∈ D) (h0 : deriv g z ≠ 0) : DifferentiableAt ℂ h (g z) := by
    have h1 : HasDerivAt g (deriv g z) (h (g z)) := by
      rw [hl hz]
      exact (hg.differentiableAt (hD.mem_nhds hz)).hasDerivAt
    refine (HasDerivAt.of_local_left_inverse ?_ h1 h0 ?_).differentiableAt
    · rw [ContinuousAt, hl hz]
      exact hcont hz
    · filter_upwards [hE hz] with w hw using hr hw
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (by rw [ContinuousAt, hl hz]; exact hcont hz)).differentiableAt.differentiableWithinAt
  have hne : ∀ᶠ x in 𝓝[≠] z, deriv g x ≠ 0 := by
    refine (hg.analyticAt (hD.mem_nhds hz)).deriv.eventually_eq_zero_or_eventually_ne_zero
      |>.resolve_left fun h0 ↦ not_eventually_const hD hb.injOn hz ?_
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (hD.mem_nhds hz))
    filter_upwards [Metric.ball_mem_nhds z hε] with x hx
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z ε).isPreconnected
      (hg.mono fun y hy ↦ (hball y hy).2) (fun y hy ↦ (hball y hy).1) hx
      (Metric.mem_ball_self hε)
  have hpunct : Tendsto h (𝓝[≠] (g z)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hcont hz).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hE hz), self_mem_nhdsWithin] with w hw hne hwz
    exact hne (by rw [← hr hw, hwz]; rfl)
  filter_upwards [hpunct.eventually hne, mem_nhdsWithin_of_mem_nhds (hE hz)] with w h1 h2
  obtain ⟨x, hx, rfl⟩ := hb.surjOn h2
  rw [hl hx] at h1
  exact hd hx h1

end Injective

/-! ## A Schwarz–Pick inequality -/

section Pick

private theorem norm_sub_conj_sq (a b : ℂ) : ‖a - conj b‖ ^ 2 = ‖a - b‖ ^ 2 + 4 * a.im * b.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem sub_conj_ne_zero {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) : a - conj b ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

private theorem norm_sub_lt_norm_sub_conj {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    ‖a - b‖ < ‖a - conj b‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sub_conj_sq]
  have : 0 < a.im * b.im := by positivity
  linarith

/-- The **Schwarz–Pick inequality** for holomorphic maps of the upper half-plane into itself. -/
theorem schwarzPick_upperHalfPlane {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (hm : MapsTo φ upperHalfPlaneSet upperHalfPlaneSet) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    z.im * w.im * ‖φ z - conj (φ w)‖ ^ 2 ≤ (φ z).im * (φ w).im * ‖z - conj w‖ ^ 2 := by
  have hφw : 0 < (φ w).im := hm hw
  have hφz : 0 < (φ z).im := hm hz
  let c : ℂ → ℂ := fun ζ ↦ (w - conj w * ζ) / (1 - ζ)
  have h1 {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : 1 - ζ ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h] at hζ
    simp at hζ
  have hc {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : 0 < (c ζ).im := by
    have h2 : (c ζ).im = w.im * (1 - Complex.normSq ζ) / Complex.normSq (1 - ζ) := by
      simp only [c, Complex.div_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]
      ring
    rw [h2]
    have h3 : Complex.normSq ζ < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have : ‖ζ‖ < 1 := by simpa using hζ
      exact pow_lt_one₀ (norm_nonneg _) this two_ne_zero
    exact div_pos (mul_pos hw (by linarith)) (Complex.normSq_pos.2 (h1 hζ))
  let F : ℂ → ℂ := fun ζ ↦ (φ (c ζ) - φ w) / (φ (c ζ) - conj (φ w))
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    have h2 : DifferentiableOn ℂ (fun ζ ↦ φ (c ζ)) (Metric.ball 0 1) := by
      refine hd.comp (t := upperHalfPlaneSet) (fun ζ hζ ↦ ?_) fun ζ hζ ↦ hc hζ
      exact (DifferentiableAt.div (by fun_prop) (by fun_prop) (h1 hζ)).differentiableWithinAt
    exact (h2.sub_const _).div (h2.sub_const _) fun ζ hζ ↦ sub_conj_ne_zero (hm (hc hζ)) hφw
  have hF1 : MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro ζ hζ
    rw [mem_closedBall_zero_iff, norm_div]
    exact div_le_one_of_le₀ (norm_sub_lt_norm_sub_conj (hm (hc hζ)) hφw).le (norm_nonneg _)
  set ζ := (z - w) / (z - conj w) with hζ
  have hzw := sub_conj_ne_zero hz hw
  have hww := sub_conj_ne_zero hw hw
  have hζ1 : ‖ζ‖ < 1 := by
    rw [hζ, norm_div, div_lt_one (norm_pos_iff.2 hzw)]
    exact norm_sub_lt_norm_sub_conj hz hw
  have hcζ : c ζ = z := by
    have h2 : 1 - ζ = (w - conj w) / (z - conj w) := by rw [hζ]; field_simp; ring
    have h3 : w - conj w * ζ = z * (w - conj w) / (z - conj w) := by rw [hζ]; field_simp; ring
    simp only [c, h2, h3]
    field_simp
  have key := Complex.norm_le_norm_of_mapsTo_ball hF hF1 (by simp [F, c]) hζ1
  have hFζ : F ζ = (φ z - φ w) / (φ z - conj (φ w)) := by simp only [F, hcζ]
  rw [hFζ, hζ, norm_div, norm_div] at key
  have p1 := norm_pos_iff.2 hzw
  have p2 := norm_pos_iff.2 (sub_conj_ne_zero hφz hφw)
  rw [div_le_div_iff₀ p2 p1] at key
  have key2 := pow_le_pow_left₀ (by positivity) key 2
  rw [mul_pow, mul_pow, norm_sub_conj_sq, norm_sub_conj_sq] at key2
  rw [norm_sub_conj_sq, norm_sub_conj_sq]
  nlinarith [key2]

/-- A holomorphic map `φ` of the upper half-plane into itself with `φ (i y) - i y → 0` does not
decrease the imaginary part. -/
theorem im_le_im_of_tendsto_sub {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (hm : MapsTo φ upperHalfPlaneSet upperHalfPlaneSet)
    (hφ : Tendsto (fun y : ℝ ↦ φ (y * Complex.I) - y * Complex.I) atTop (𝓝 0)) {w : ℂ}
    (hw : 0 < w.im) : w.im ≤ (φ w).im := by
  have hinv : Tendsto (fun y : ℝ ↦ ((y : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [Function.comp_def] using this
  have key (ψ : ℝ → ℂ) (hψ : Tendsto (fun y : ℝ ↦ ψ y - y * Complex.I) atTop (𝓝 0)) (a : ℂ) :
      Tendsto (fun y : ℝ ↦ (ψ y - a) / y) atTop (𝓝 Complex.I) := by
    have h1 := ((hψ.sub_const a).mul hinv).add_const Complex.I
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    field_simp
    ring
  have l1 := ((key _ hφ (conj (φ w))).norm.pow 2).const_mul w.im
  have l2 := (Complex.continuous_im.tendsto _).comp (key _ hφ 0)
  have l3 := (key (fun y ↦ y * Complex.I) (by simp) (conj w)).norm.pow 2
  have l4 := (l2.mul_const (φ w).im).mul l3
  simp only [Complex.norm_I, one_pow, mul_one, Complex.I_im, one_mul] at l1 l4
  refine le_of_tendsto_of_tendsto l1 l4 ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have h1 := schwarzPick_upperHalfPlane hd hm (z := y * Complex.I) (by simpa using hy) hw
  have h2 : (((φ (y * Complex.I) - 0) / y : ℂ)).im = (φ (y * Complex.I)).im / y := by
    rw [sub_zero, Complex.div_ofReal_im]
  simp only [Function.comp_apply, h2, norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le,
    div_pow]
  have h3 : ((y : ℂ) * Complex.I).im = y := by simp
  rw [h3] at h1
  rw [← sub_nonneg] at h1 ⊢
  have h4 : (φ (y * Complex.I)).im / y * (φ w).im * (‖y * Complex.I - conj w‖ ^ 2 / y ^ 2) -
      w.im * (‖φ (y * Complex.I) - conj (φ w)‖ ^ 2 / y ^ 2) =
      ((φ (y * Complex.I)).im * (φ w).im * ‖y * Complex.I - conj w‖ ^ 2 -
        y * w.im * ‖φ (y * Complex.I) - conj (φ w)‖ ^ 2) / y ^ 3 := by
    field_simp
  rw [h4]
  positivity

end Pick

/-! ## Mapping-out functions -/

/-- A hull in the upper half-plane: a bounded, relatively closed subset with simply connected
complement. -/
structure IsHalfPlaneHull (K : Set ℂ) : Prop where
  subset : K ⊆ upperHalfPlaneSet
  isBounded : IsBounded K
  isOpen_diff : IsOpen (upperHalfPlaneSet \ K)
  isSimplyConnected_diff : IsSimplyConnected (upperHalfPlaneSet \ K)

/-- `g` maps the complement of `K` in the upper half-plane conformally onto the upper half-plane,
with the hydrodynamic normalization `g z - z → 0` at infinity. -/
structure IsMappingOut (K : Set ℂ) (g : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ g (upperHalfPlaneSet \ K)
  bijOn : BijOn g (upperHalfPlaneSet \ K) upperHalfPlaneSet
  tendsto_sub : Tendsto (fun z ↦ g z - z) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)

/-- `K` has half-plane capacity `c`: it has a mapping-out function `g`, and `g z` is
`z + c / z + o(1 / |z|)` at infinity. -/
def HasHalfPlaneCapacity (K : Set ℂ) (c : ℝ) : Prop :=
  ∃ g, IsMappingOut K g ∧
    Tendsto (fun z ↦ z * (g z - z)) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 (c : ℂ))

/-- The points `i y` tend to infinity in the upper half-plane for `y → ∞`. -/
theorem tendsto_mul_I_atTop :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.I) atTop (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
  · simpa using tendsto_abs_atTop_atTop
  · filter_upwards [eventually_gt_atTop 0] with y hy
    simpa [upperHalfPlaneSet] using hy

instance neBot_cobounded_inf_upperHalfPlaneSet : NeBot (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) :=
  tendsto_mul_I_atTop.neBot

/-- Points of the upper half-plane near infinity are off a bounded set. -/
theorem eventually_mem_diff {K : Set ℂ} (hK : IsBounded K) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet, z ∈ upperHalfPlaneSet \ K := by
  have h1 : Kᶜ ∈ cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet := mem_inf_of_left (isBounded_def.1 hK)
  have h2 : upperHalfPlaneSet ∈ cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with z hz hz' using ⟨hz', hz⟩

namespace IsMappingOut

variable {K : Set ℂ} {g g' : ℂ → ℂ}

/-- High above the hull, the inverse of a mapping-out function moves points by at most `1`. -/
theorem exists_norm_sub_le (hg : IsMappingOut K g) (hK : IsBounded K)
    (hKo : IsOpen (upperHalfPlaneSet \ K)) {h : ℂ → ℂ}
    (hh : LeftInvOn h g (upperHalfPlaneSet \ K)) : ∃ R, ∀ w : ℂ, R < w.im → ‖h w - w‖ ≤ 1 := by
  have h1 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet, ‖g z - z‖ ≤ 1 ∧ z ∉ K := by
    refine Eventually.and ?_ ((eventually_mem_diff hK).mono fun z hz ↦ hz.2)
    filter_upwards [hg.tendsto_sub.norm.eventually_le_const (by simp : ‖(0 : ℂ)‖ < 1)] with z hz
    exact hz
  rw [eventually_inf_principal, hasBasis_cobounded_norm.eventually_iff] at h1
  obtain ⟨R₀, -, hR₀⟩ := h1
  set R := max R₀ 0
  have hR {z : ℂ} (hz : R < z.im) : z ∈ upperHalfPlaneSet \ K ∧ ‖g z - z‖ ≤ 1 := by
    have h2 : 0 < z.im := (le_max_right _ _).trans_lt hz
    have h3 := hR₀ (show R₀ ≤ ‖z‖ from (le_max_left _ _).trans
      (hz.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z)))) h2
    exact ⟨⟨h2, h3.2⟩, h3.1⟩
  have hhalf (r : ℝ) : Convex ℝ {w : ℂ | r < w.im} := convex_halfSpace_im_gt r
  have hSo : IsOpen (g '' {z | R < z.im}) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    exact nhds_le_map_nhds_of_injOn hKo hg.differentiableOn hg.bijOn.injOn (hR hz).1
      (image_mem_map ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz))
  have hsub : {w : ℂ | R + 1 < w.im} ⊆ g '' {z | R < z.im} := by
    refine (hhalf (R + 1)).isPreconnected.subset_of_closure_inter_subset hSo ?_ ?_
    · refine ⟨g (((R + 3 : ℝ) : ℂ) * Complex.I), ?_, _, ?_, rfl⟩
      · have h2 := (hR (z := ((R + 3 : ℝ) : ℂ) * Complex.I) (by simp)).2
        have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h2)).1
        rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im] at h3
        change R + 1 < _
        linarith
      · change R < _
        rw [Complex.im_ofReal_mul, Complex.I_im]
        linarith
    · rintro w ⟨hw, hwR⟩
      obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.1 hw
      choose z hz hzx using hx
      have hzb : ∀ n, z n - x n ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
        rw [mem_closedBall_zero_iff, ← hzx n, norm_sub_rev]
        exact (hR (hz n)).2
      obtain ⟨a, ha, k, hk, hka⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzb
      have hlim : Tendsto (z ∘ k) atTop (𝓝 (a + w)) := by
        refine (hka.add (hxw.comp hk.tendsto_atTop)).congr fun n ↦ ?_
        simp
      have haw : R < (a + w).im := by
        have h2 := (abs_le.1 ((Complex.abs_im_le_norm a).trans (mem_closedBall_zero_iff.1 ha))).1
        have h3 : R + 1 < w.im := hwR
        rw [Complex.add_im]
        linarith
      refine ⟨a + w, haw, tendsto_nhds_unique
        ((hg.differentiableOn.differentiableAt
          (hKo.mem_nhds (hR haw).1)).continuousAt.tendsto.comp hlim) ?_⟩
      exact (hxw.comp hk.tendsto_atTop).congr fun n ↦ (hzx (k n)).symm
  refine ⟨R + 1, fun w hw ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := hsub hw
  rw [hh (hR hz).1, norm_sub_rev]
  exact (hR hz).2

/-- The inverse of a mapping-out function satisfies `g⁻¹ (i y) → ∞` for `y → ∞`. -/
theorem tendsto_cobounded (hg : IsMappingOut K g) (hK : IsBounded K)
    (hKo : IsOpen (upperHalfPlaneSet \ K)) {h : ℂ → ℂ}
    (hh : LeftInvOn h g (upperHalfPlaneSet \ K)) :
    Tendsto (fun y : ℝ ↦ h (y * Complex.I)) atTop (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
  obtain ⟨R, hR⟩ := hg.exists_norm_sub_le hK hKo hh
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
    filter_upwards [eventually_gt_atTop R, eventually_gt_atTop 0] with y hy hy0
    have h1 := hR (y * Complex.I) (by simpa using hy)
    have h2 := norm_sub_norm_le ((y : ℂ) * Complex.I) (h (y * Complex.I))
    rw [norm_sub_rev] at h2
    have h3 : ‖(y : ℂ) * Complex.I‖ = y := by simp [hy0.le]
    simp only [id]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with y hy
    obtain ⟨z, hz, hzy⟩ := hg.bijOn.surjOn (show (y : ℂ) * Complex.I ∈ upperHalfPlaneSet by
      simpa [upperHalfPlaneSet] using hy)
    rw [← hzy, hh hz]
    exact hz.1

/-- The transition map between two mapping-out functions is asymptotic to the identity. -/
private theorem tendsto_comp_sub (hg : IsMappingOut K g) (hg' : IsMappingOut K g')
    (hK : IsBounded K) (hKo : IsOpen (upperHalfPlaneSet \ K)) {h : ℂ → ℂ}
    (hh : LeftInvOn h g (upperHalfPlaneSet \ K)) :
    Tendsto (fun y : ℝ ↦ g' (h (y * Complex.I)) - y * Complex.I) atTop (𝓝 0) := by
  have h1 := hg.tendsto_cobounded hK hKo hh
  have h2 := (hg'.tendsto_sub.comp h1).sub (hg.tendsto_sub.comp h1)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  obtain ⟨z, hz, hzy⟩ := hg.bijOn.surjOn (show (y : ℂ) * Complex.I ∈ upperHalfPlaneSet by
    simpa [upperHalfPlaneSet] using hy)
  simp only [Function.comp_apply, ← hzy, hh hz]
  ring

private theorem im_le_im (hg : IsMappingOut K g) (hg' : IsMappingOut K g') (hK : IsBounded K)
    (hKo : IsOpen (upperHalfPlaneSet \ K)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet \ K) :
    (g z).im ≤ (g' z).im := by
  have hh := hg.bijOn.injOn.leftInvOn_invFunOn
  have hd := differentiableOn_of_bijOn hKo hg.differentiableOn hg.bijOn hh
  have hm := hg.bijOn.surjOn.mapsTo_invFunOn
  have := im_le_im_of_tendsto_sub (hg'.differentiableOn.comp hd hm) (hg'.bijOn.mapsTo.comp hm)
    (hg.tendsto_comp_sub hg' hK hKo hh) (hg.bijOn.mapsTo hz)
  simpa only [Function.comp_apply, hh hz] using this

/-- **Uniqueness of the mapping-out function.** -/
theorem eqOn (hg : IsMappingOut K g) (hg' : IsMappingOut K g') (hK : IsBounded K)
    (hKo : IsOpen (upperHalfPlaneSet \ K)) : EqOn g g' (upperHalfPlaneSet \ K) := by
  have hh := hg.bijOn.injOn.leftInvOn_invFunOn
  set h := Function.invFunOn g (upperHalfPlaneSet \ K)
  have hd : DifferentiableOn ℂ h upperHalfPlaneSet :=
    differentiableOn_of_bijOn hKo hg.differentiableOn hg.bijOn hh
  have hm : MapsTo h upperHalfPlaneSet (upperHalfPlaneSet \ K) := hg.bijOn.surjOn.mapsTo_invFunOn
  have hψ : DifferentiableOn ℂ (fun w ↦ g' (h w) - w) upperHalfPlaneSet :=
    (hg'.differentiableOn.comp hd hm).sub differentiableOn_id
  have hconn : IsConnected upperHalfPlaneSet :=
    ⟨⟨Complex.I, by simp [upperHalfPlaneSet]⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  obtain ⟨c, hc⟩ := (hψ.analyticOnNhd isOpen_upperHalfPlaneSet).eq_const_of_im_eq_const (c₀ := 0)
    (fun w hw ↦ by
      obtain ⟨z, hz, rfl⟩ := hg.bijOn.surjOn hw
      rw [hh hz, Complex.sub_im, sub_eq_zero]
      exact (hg'.im_le_im hg hK hKo hz).antisymm (hg.im_le_im hg' hK hKo hz))
    isOpen_upperHalfPlaneSet hconn
  have hc0 : c = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hg.tendsto_comp_sub hg' hK hKo hh)
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact (hc _ (by simpa [upperHalfPlaneSet] using hy)).symm
  intro z hz
  have := hc _ (hg.bijOn.mapsTo hz)
  rw [hh hz, hc0, sub_eq_zero] at this
  exact this.symm

/-- The complement of a set with a mapping-out function is simply connected. -/
theorem isSimplyConnected_diff (hg : IsMappingOut K g) (hKo : IsOpen (upperHalfPlaneSet \ K)) :
    IsSimplyConnected (upperHalfPlaneSet \ K) := by
  have hh := hg.bijOn.injOn.leftInvOn_invFunOn
  have hr := hg.bijOn.surjOn.rightInvOn_invFunOn
  have hd := differentiableOn_of_bijOn hKo hg.differentiableOn hg.bijOn hh
  have hm := hg.bijOn.surjOn.mapsTo_invFunOn
  let e : ↥(upperHalfPlaneSet \ K) ≃ₜ ↥upperHalfPlaneSet :=
    { toFun := hg.bijOn.mapsTo.restrict
      invFun := hm.restrict
      left_inv := fun z ↦ Subtype.ext (hh z.2)
      right_inv := fun w ↦ Subtype.ext (hr w.2)
      continuous_toFun := hg.differentiableOn.continuousOn.mapsToRestrict _
      continuous_invFun := hd.continuousOn.mapsToRestrict _ }
  have : ContractibleSpace ↥upperHalfPlaneSet :=
    Convex.contractibleSpace (convex_halfSpace_im_gt 0) ⟨Complex.I, by simp⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

end IsMappingOut

/-- The half-plane capacity is unique. -/
theorem HasHalfPlaneCapacity.unique {K : Set ℂ} {c c' : ℝ} (hc : HasHalfPlaneCapacity K c)
    (hc' : HasHalfPlaneCapacity K c') (hK : IsBounded K) (hKo : IsOpen (upperHalfPlaneSet \ K)) :
    c = c' := by
  obtain ⟨g, hg, hgc⟩ := hc
  obtain ⟨g', hg', hgc'⟩ := hc'
  refine Complex.ofReal_injective (tendsto_nhds_unique hgc (hgc'.congr' ?_))
  filter_upwards [eventually_mem_diff hK] with z hz
  rw [hg.eqOn hg' hK hKo hz]

end TruthMines.Core.Probability.StatMech
