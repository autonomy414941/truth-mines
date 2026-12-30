module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Product and Tauberian Counting

Hadamard finite products, Stieltjes transforms, moment approximations, Tauberian counting, weights, and strip zero sums.
-/

@[expose] public noncomputable section
/-!
## Asymptotic
-/

section

/-! # The scale of the zero count -/


open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

/-- The scale of a zero count with both signs of the imaginary part included. -/
def scale (x : ℝ) : ℝ := x * log x

theorem scale_pos {x : ℝ} (hx : 1 < x) : 0 < scale x :=
  mul_pos (zero_lt_one.trans hx) (log_pos hx)

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop

theorem linear_small (c : ℝ) : Tendsto (fun x => x * c / scale x) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := c) |>.div_atTop tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (mul_div_mul_left c (log x) hx.ne').symm

theorem affine_top {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)

theorem scale_affine {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => scale (a * x + b) / scale x) atTop (𝓝 a) := by
  have hr : Tendsto (fun x => (a * x + b) / x) atTop (𝓝 a) := by
    have h : Tendsto (fun x : ℝ => a + b / x) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have ht := (hr.log ha.ne').div_atTop tendsto_log_atTop
  have hl := hr.mul (ht.add_const 1)
  rw [zero_add, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (affine_top ha b).eventually (eventually_gt_atTop 0)] with x hx h'
  have hx' := zero_lt_one.trans hx
  have hn := (log_pos hx).ne'
  simp only [scale, log_div h'.ne' hx'.ne']
  field_simp
  ring

/-- Rescale the argument of a logarithmic asymptotic. -/
theorem affine_limit {f : ℝ → ℝ} {d a : ℝ}
    (h : Tendsto (fun x => f x / scale x) atTop (𝓝 d)) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => f (a * x + b) / scale x) atTop (𝓝 (d * a)) := by
  refine ((h.comp (affine_top ha b)).mul (scale_affine ha b)).congr' ?_
  filter_upwards [(affine_top ha b).eventually (eventually_gt_atTop 1)] with x hx
  exact div_mul_div_cancel₀ (scale_pos hx).ne'

end TruthMines.ZetaMultiplicity

end

/-!
## Finite products of zeros of an entire function

Remove any finite collection of zeros with their exact multiplicities.
The quotient is entire, and is nonzero throughout any disk whose zeros
were all included. Extra points with zero multiplicity do no harm.
-/

section

open Set Metric Filter Function
open scoped Classical Topology

namespace TruthMines.ZetaMultiplicity

/-- Order as an integer, with the identically zero germ assigned order zero. -/
def vanish (f : ℂ → ℂ) (z : ℂ) : ℤ := (meromorphicOrderAt f z).untop₀

theorem cast_vanish {f : ℂ → ℂ} {z : ℂ} (h : meromorphicOrderAt f z ≠ ⊤) :
    (vanish f z : WithTop ℤ) = meromorphicOrderAt f z := by
  unfold vanish
  lift meromorphicOrderAt f z to ℤ using h with n
  simp

theorem vanish_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    vanish f z = 0 := by
  rw [vanish, hf.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz]
  rfl

theorem vanish_nonneg {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) : 0 ≤ vanish f z := by
  by_cases h : meromorphicOrderAt f z = ⊤
  · rw [vanish, h]; exact le_rfl
  · rw [← WithTop.coe_nonneg, cast_vanish h]
    exact hf.meromorphicOrderAt_nonneg

theorem finite_vanish {f : ℂ → ℂ} {S : Set ℂ} (hf : MeromorphicOn f S) (hS : IsCompact S) :
    {z ∈ S | vanish f z ≠ 0}.Finite := by
  refine ((MeromorphicOn.divisor f S).finiteSupport hS).subset ?_
  rintro z ⟨hz, h⟩
  change MeromorphicOn.divisor f S z ≠ 0
  rwa [hf.divisor_apply hz]

/-- An entire function with a nonzero value at the base point of the zero product. -/
structure Regular (f : ℂ → ℂ) : Prop where
  analytic : ∀ z, AnalyticAt ℂ f z
  base : f (-1) ≠ 0

namespace Regular

variable {f : ℂ → ℂ} (hf : Regular f)

include hf

theorem finite_order (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := by
  have hm : MeromorphicOn f univ := fun w _ => (hf.analytic w).meromorphicAt
  refine hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ (-1)) (mem_univ z) ?_
  rw [(hf.analytic _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf.base]
  exact WithTop.zero_ne_top

theorem vanish_iff (z : ℂ) : vanish f z = 0 ↔ f z ≠ 0 := by
  rw [← (hf.analytic _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff,
    ← cast_vanish (hf.finite_order z), WithTop.coe_eq_zero]

/-- The factor left after dividing by the indicated powers of linear factors. -/
theorem remove (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ (∀ z ∈ S, g z ≠ 0) ∧
      (∀ z, z ∉ S ∨ f z ≠ 0 → f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w) := by
  let d : ℂ → ℤ := fun z => if z ∈ S then vanish f z else 0
  have ds : support d ⊆ S := support_subset_iff'.mpr (fun z hz => ite_eq_right hz)
  have dd : d.HasFiniteSupport := S.finite_toSet.subset ds
  have d0 (z : ℂ) : 0 ≤ d z := by
    dsimp [d]
    split
    · exact vanish_nonneg (hf.analytic z)
    · exact le_rfl
  let P : ℂ → ℂ := ∏ᶠ w, (· - w) ^ d w
  have hP (z : ℂ) : AnalyticAt ℂ P z := FactorizedRational.analyticAt (d0 z)
  have hdiv : MeromorphicOn (f / P) univ :=
    fun z _ => (hf.analytic z).meromorphicAt.div (hP z).meromorphicAt
  let g := toMeromorphicNFOn (f / P) univ
  have hNF (z : ℂ) : MeromorphicNFAt g z :=
    meromorphicNFOn_toMeromorphicNFOn _ _ (mem_univ z)
  have hord (z : ℂ) : meromorphicOrderAt g z = ((vanish f z - d z : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr (hdiv.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)),
      meromorphicOrderAt_div (hf.analytic z).meromorphicAt (hP z).meromorphicAt,
      ← cast_vanish (hf.finite_order z)]
    rw [show meromorphicOrderAt P z = (d z : WithTop ℤ) from
      FactorizedRational.meromorphicOrderAt_eq d dd]
    rfl
  have hg (z : ℂ) : AnalyticAt ℂ g z := by
    rw [← (hNF z).meromorphicOrderAt_nonneg_iff_analyticAt, hord, WithTop.coe_nonneg]
    apply sub_nonneg.mpr
    dsimp [d]
    split
    · exact le_rfl
    · exact vanish_nonneg (hf.analytic z)
  refine ⟨g, hg, ?_, ?_⟩
  · intro z hz
    rw [← (hNF z).meromorphicOrderAt_eq_zero_iff, hord]
    simp [d, hz]
  · intro z hz
    have dz : d z = 0 := by
      rcases hz with h | h
      · exact ite_eq_right h
      · simp [d, (hf.vanish_iff _).mpr h]
    have pn : P z ≠ 0 := FactorizedRational.ne_zero dz
    have he : g z = (f / P) z := EventuallyEq.eq_of_nhds <|
      ((hg z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        ((hf.analytic z).div (hP z) pn).continuousAt).mp
        (hdiv.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z))
    have pe : P z = ∏ w ∈ S, (z - w) ^ vanish f w := by
      unfold P
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by rwa [FactorizedRational.mulSupport]),
        Finset.prod_apply]
      apply Finset.prod_congr rfl
      intro w hw
      simp [d, hw]
    rw [← pe, he, Pi.div_apply, div_mul_cancel₀ _ pn]

end Regular
end TruthMines.ZetaMultiplicity

end

/-!
## Removing the affine ambiguity in a zero product

For a harmonic function on a disk with only a one-sided bound, control
a second divided difference at the points `-1, 0, x`. Borel–Carathéodory
gives a two-sided bound on the half disk. Schwarz's lemma, applied first
to a holomorphic lift and then to its divided difference, saves two
powers of the radius.
-/

section

open Complex Metric InnerProductSpace Set

namespace TruthMines.ZetaMultiplicity

/-- A three-point functional, zero on real affine functions. -/
def contrast (u : ℂ → ℝ) (x : ℝ) : ℝ :=
  u x - u 0 + x * (u (-1) - u 0)

private lemma dslope_diff {g : ℂ → ℂ} {M R : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball 0 (2 * R)))
    (hb : MapsTo g (ball 0 (2 * R)) {z | z.re ≤ M}) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    dist (dslope g 0 z) (dslope g 0 0) ≤ 4 * (M / R ^ 2) * ‖z‖ := by
  have sub : ball (0 : ℂ) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have bd : MapsTo g (ball 0 R) (closedBall (g 0) (2 * M)) := by
    intro w hw
    have hm := borelCaratheodory_zero hM hg hb (by positivity) (sub hw) h0
    rw [mem_closedBall, h0, dist_zero_right]
    apply hm.trans
    have hn := mem_ball_zero_iff.mp hw
    rw [div_le_iff₀ (by linarith : 0 < 2 * R - ‖w‖)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd := hg.mono sub
  have bound : ∀ w ∈ ball (0 : ℂ) R, ‖dslope g 0 w‖ ≤ 2 * M / R :=
    fun _ hw => norm_dslope_le_div_of_mapsTo_ball hd bd hw
  have b : MapsTo (dslope g 0) (ball 0 R) (closedBall (dslope g 0 0) (2 * M / R + 2 * M / R)) :=
    fun w hw => mem_closedBall.mpr <| (dist_le_norm_add_norm _ _).trans
      (add_le_add (bound w hw) (bound 0 (mem_ball_self hR)))
  have d := (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).mpr hd
  refine (dist_le_div_mul_dist_of_mapsTo_ball d b hz).trans_eq ?_
  rw [dist_zero_right]
  ring

theorem contrast_bound {u : ℂ → ℝ} {M R x : ℝ} (hM : 0 < M) (hx : 1 ≤ x) (hR : x < R)
    (hu : HarmonicOnNhd u (ball 0 (2 * R))) (hb : ∀ z ∈ ball (0 : ℂ) (2 * R), u z - u 0 ≤ M) :
    |contrast u x| ≤ 4 * x * (x + 1) * (M / R ^ 2) := by
  have x0 : 0 < x := by linarith
  have r0 := x0.trans hR
  obtain ⟨f, hf, he⟩ := hu.exists_analyticOnNhd_ball_re_eq
  let g : ℂ → ℂ := fun z => f z - f 0
  have hg : DifferentiableOn ℂ g (ball 0 (2 * R)) := hf.differentiableOn.sub_const _
  have g0 : g 0 = 0 := sub_self _
  have hre : ∀ z ∈ ball (0 : ℂ) (2 * R), (g z).re = u z - u 0 :=
    fun _ hz => (sub_re _ _).trans (congrArg₂ (· - ·) (he hz) (he (mem_ball_self (by positivity))))
  have bg : MapsTo g (ball 0 (2 * R)) {z | z.re ≤ M} :=
    fun z hz => (hre z hz).trans_le (hb z hz)
  have hxR : (x : ℂ) ∈ ball 0 R := by rwa [mem_ball_zero_iff, Complex.norm_of_nonneg x0.le]
  have h1R : (-1 : ℂ) ∈ ball 0 R := by simp [hx.trans_lt hR]
  have sub : ball (0 : ℂ) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have h := (dist_triangle_right (dslope g 0 x) (dslope g 0 (-1)) (dslope g 0 0)).trans
    (add_le_add (dslope_diff hM r0 hg bg g0 hxR) (dslope_diff hM r0 hg bg g0 h1R))
  rw [dist_eq_norm_sub, Complex.norm_of_nonneg x0.le, norm_neg, norm_one] at h
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr x0.ne'
  have heq : (x : ℂ) * (dslope g 0 x - dslope g 0 (-1)) = g x + x * g (-1) := by
    rw [dslope_of_ne _ hx', dslope_of_ne _ (neg_ne_zero.mpr one_ne_zero),
      slope_def_field, slope_def_field, g0]
    field_simp
    ring
  have hval : contrast u x = ((x : ℂ) * (dslope g 0 x - dslope g 0 (-1))).re := by
    rw [heq, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre _ (sub hxR), hre _ (sub h1R)]
    rfl
  rw [hval]
  apply (abs_re_le_norm _).trans
  rw [norm_mul, Complex.norm_of_nonneg x0.le]
  exact (mul_le_mul_of_nonneg_left h x0.le).trans_eq (by ring)

theorem affine_bound {g : ℂ → ℂ} {M R : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball 0 (2 * R)))
    (hb : MapsTo g (ball 0 (2 * R)) {z | z.re ≤ M}) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖g z - z * deriv g 0‖ ≤ 4 * (M / R ^ 2) * ‖z‖ ^ 2 := by
  by_cases hn : z = 0
  · simp [hn, h0]
  have h := dslope_diff hM hR hg hb h0 hz
  have he : z * (dslope g 0 z - dslope g 0 0) = g z - z * deriv g 0 := by
    rw [dslope_of_ne _ hn, slope_def_field, dslope_same, h0, sub_zero, sub_zero, mul_sub,
      mul_div_cancel₀ _ hn]
  rw [← he, norm_mul, ← dist_eq_norm_sub]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

end TruthMines.ZetaMultiplicity

end

/-!
## From logarithmic potentials to Stieltjes transforms

For positive linear functionals, convergence on a one-parameter family
of logarithms implies convergence on their derivatives. The tangent line
to the logarithm bounds the two difference quotients on the correct sides.
-/

section

open Filter MeasureTheory Set Real Topology

namespace TruthMines.ZetaMultiplicity.Tauberian

def potential (b t : ℝ) : ℝ := Real.log (1 + b / t ^ 2)

def kernel (b t : ℝ) : ℝ := (b + t ^ 2)⁻¹

variable {ι : Type*} {l : Filter ι} {A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ} {d : ℝ}

/-- Convergence of logarithmic potentials with the scaling of Lebesgue measure. -/
structure LogLaw (l : Filter ι) (A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  mono : ∀ᶠ i in l, ∀ f g : ℝ → ℝ, (∀ t, 0 < t → f t ≤ g t) → A i f ≤ A i g
  limit : ∀ b : ℝ, 0 < b → Tendsto (fun i => A i (potential b)) l (𝓝 (d * √b))

/-- The asserted limit against one test function on the positive half-line. -/
structure Matches (l : Filter ι) (A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ) (d : ℝ) (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (Ioi 0)
  limit : Tendsto (fun i => A i f) l (𝓝 (d / π * ∫ t : ℝ in Ioi 0, f t))

private theorem tangent {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    potential c t - potential b t ≤ (c - b) * kernel b t := by
  unfold potential kernel
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
  field_simp
  ring

theorem kernel_pos {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 < kernel b t := by
  unfold kernel
  positivity

theorem kernel_le_one {b : ℝ} (hb : 1 ≤ b) (t : ℝ) : kernel b t ≤ 1 :=
  inv_le_one_of_one_le₀ (hb.trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem kernel_integral {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi 0, kernel b t = π / (2 * √b) := by
  have hs := Real.sqrt_pos.mpr hb
  have e : (fun t => kernel b (√b * t)) = fun t : ℝ => b⁻¹ * (1 + t ^ 2)⁻¹ := by
    funext t
    rw [kernel, mul_pow, Real.sq_sqrt hb.le, ← mul_inv, mul_add, mul_one]
  have h := integral_comp_mul_left_Ioi (kernel b) 0 hs
  rw [e, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, mul_zero,
    smul_eq_mul] at h
  apply mul_left_cancel₀ (inv_ne_zero hs.ne')
  rw [← h]
  field_simp
  rw [Real.sq_sqrt hb.le]

theorem integrable_kernel {b : ℝ} (hb : 0 < b) : IntegrableOn (kernel b) (Ioi 0) := by
  by_contra h
  have e := kernel_integral hb
  rw [integral_undef h] at e
  exact (by positivity : 0 < π / (2 * √b)).ne e

namespace LogLaw

variable (h : LogLaw l A d)

include h

private theorem secant {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ i in l, A i (potential c) - A i (potential b) ≤ (c - b) * A i (kernel b) := by
  filter_upwards [h.mono] with i hi
  simpa only [map_sub, map_smul, smul_eq_mul] using
    hi (potential c - potential b) ((c - b) • kernel b) (fun _ ht => tangent hb hc ht)

theorem kernel_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun i => A i (kernel b)) l (𝓝 (d / (2 * √b))) := by
  have hs : Tendsto (slope (fun c : ℝ => d * √c) b) (𝓝[≠] b) (𝓝 (d / (2 * √b))) := by
    simpa only [mul_one_div] using ((Real.hasDerivAt_sqrt hb.ne').const_mul d).tendsto_slope
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c, hc, hca⟩ := (eventually_mem_nhdsWithin.and
      ((hs.mono_left (nhdsGT_le_nhdsNE b)).eventually (lt_mem_nhds ha))).exists
    have hbc : b < c := hc
    rw [slope_def_field] at hca
    have hn := sub_pos.mpr hbc
    filter_upwards [h.secant hb (hb.trans hbc),
      (((h.limit c (hb.trans hbc)).sub (h.limit b hb)).div_const (c - b)).eventually
        (lt_mem_nhds hca)] with i hi hlt
    exact hlt.trans_le ((div_le_iff₀' hn).mpr hi)
  · intro a ha
    obtain ⟨c, hc, hca⟩ := ((show ∀ᶠ c in 𝓝[<] b, c ∈ Ioo 0 b from Ioo_mem_nhdsLT hb).and
      ((hs.mono_left (nhdsLT_le_nhdsNE b)).eventually (gt_mem_nhds ha))).exists
    rw [slope_def_field] at hca
    have hn := sub_neg.mpr hc.2
    filter_upwards [h.secant hb hc.1,
      (((h.limit c hc.1).sub (h.limit b hb)).div_const (c - b)).eventually
        (gt_mem_nhds hca)] with i hi hlt
    exact ((le_div_iff_of_neg' hn).mpr hi).trans_lt hlt

theorem kernel_matches {b : ℝ} (hb : 0 < b) : Matches l A d (kernel b) := by
  refine ⟨integrable_kernel hb, ?_⟩
  rw [kernel_integral hb, div_mul_div_cancel₀ Real.pi_ne_zero]
  exact h.kernel_limit hb

end LogLaw

end TruthMines.ZetaMultiplicity.Tauberian

end

/-!
## Approximation
-/

section

/-! # Closure of the Stieltjes convergence class in a weighted uniform norm -/


open Filter MeasureTheory Set Real Topology

namespace TruthMines.ZetaMultiplicity.Tauberian

variable {ι : Type*} {l : Filter ι} {A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ} {d : ℝ} {f g : ℝ → ℝ}

theorem Matches.add (hf : Matches l A d f) (hg : Matches l A d g) : Matches l A d (f + g) := by
  refine ⟨hf.integrable.add hg.integrable, ?_⟩
  simp only [map_add, Pi.add_apply, integral_add hf.integrable hg.integrable, mul_add]
  exact hf.limit.add hg.limit

theorem Matches.sub (hf : Matches l A d f) (hg : Matches l A d g) : Matches l A d (f - g) := by
  refine ⟨hf.integrable.sub hg.integrable, ?_⟩
  simp only [map_sub, Pi.sub_apply, integral_sub hf.integrable hg.integrable, mul_sub]
  exact hf.limit.sub hg.limit

theorem Matches.smul (c : ℝ) (hf : Matches l A d f) : Matches l A d (c • f) := by
  refine ⟨hf.integrable.const_mul c, ?_⟩
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  rw [mul_left_comm]
  exact hf.limit.const_mul c

theorem mean_le (hd : 0 ≤ d) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t, 0 < t → f t ≤ g t) :
    d / π * (∫ t in Ioi 0, f t) ≤ d / π * (∫ t in Ioi 0, g t) :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg measurableSet_Ioi h)
    (div_nonneg hd pi_pos.le)

theorem LogLaw.approx (h : LogLaw l A d) (hc : Continuous f)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ g, Matches l A d g ∧
      ∀ t, 0 < t → |f t - g t| ≤ ε * kernel 1 t) : Matches l A d f := by
  have hk := h.kernel_matches zero_lt_one
  have hi : IntegrableOn f (Ioi 0) := by
    obtain ⟨g, hg, he⟩ := happ 1 zero_lt_one
    have hi : IntegrableOn (f - g) (Ioi 0) := by
      refine Integrable.mono' hk.integrable
        (hc.aestronglyMeasurable.sub hg.integrable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs, Pi.sub_apply, one_mul] using he t ht
    simpa using hi.add hg.integrable
  refine ⟨hi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let C := d / π * ∫ t in Ioi 0, kernel 1 t
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt hε (2 * C + 2)
  obtain ⟨g, hg, he⟩ := happ δ hδ
  have hlo (t : ℝ) (ht : 0 < t) : (g - δ • kernel 1) t ≤ f t := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_le.mp (he t ht)).1]
  have hhi (t : ℝ) (ht : 0 < t) : f t ≤ (g + δ • kernel 1) t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_le.mp (he t ht)).2]
  have hb₁ := mean_le h.nonneg (hg.sub (hk.smul δ)).integrable hi hlo
  have hb₂ := mean_le h.nonneg hi (hg.add (hk.smul δ)).integrable hhi
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    integral_sub hg.integrable (hk.integrable.const_mul δ),
    integral_add hg.integrable (hk.integrable.const_mul δ), integral_const_mul] at hb₁ hb₂
  filter_upwards [h.mono, hk.limit.eventually (gt_mem_nhds (show C < C + 1 by linarith)),
    (Metric.tendsto_nhds.mp hg.limit (δ / 2) (by positivity))] with i hmono hi₁ hi₂
  have l := hmono _ _ hlo
  have u := hmono _ _ hhi
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at l u
  rw [Real.dist_eq, abs_lt] at hi₂ ⊢
  change A i (kernel 1) < C + 1 at hi₁
  have hb := mul_lt_mul_of_pos_left hi₁ hδ
  dsimp only [C] at hb hδ'
  constructor <;> linarith

end TruthMines.ZetaMultiplicity.Tauberian

end

/-!
## Resolvents, powers and continuous observables

Compactify the half-line with the coordinate `u = 1 / (1 + t²)`.
A difference of two resolvents is a scalar times their product.
This gives convergence on the powers of `u` by taking the second
resolvent parameter to one. Polynomial approximation then suffices.
-/

section

open Filter MeasureTheory Set Real Topology

namespace TruthMines.ZetaMultiplicity.Tauberian

theorem continuous_kernel {b : ℝ} (hb : 0 < b) : Continuous (kernel b) :=
  (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by
    change b + t ^ 2 ≠ 0
    positivity)

private lemma resolvent {b : ℝ} (hb : 0 < b) (t : ℝ) :
    kernel 1 t - kernel b t = (b - 1) * kernel 1 t * kernel b t := by
  unfold kernel
  field_simp
  ring

namespace LogLaw

variable {ι : Type*} {l : Filter ι} {A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ} {d : ℝ}
  (h : LogLaw l A d)

include h

theorem moments (n : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    Matches l A d (fun t => kernel 1 t ^ n * kernel b t) := by
  induction n generalizing b with
  | zero => simpa using h.kernel_matches (zero_lt_one.trans_le hb)
  | succ n ih =>
    have step {c : ℝ} (hc : 1 < c) :
        Matches l A d (fun t => kernel 1 t ^ (n + 1) * kernel c t) := by
      have hd := ((ih le_rfl).sub (ih hc.le)).smul (c - 1)⁻¹
      convert hd using 1
      funext t
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← mul_sub]
      rw [resolvent (zero_lt_one.trans hc)]
      have := sub_pos.mpr hc
      field_simp
      ring
    rcases hb.eq_or_lt with rfl | hb
    · have hcont := continuous_kernel zero_lt_one
      apply h.approx ((hcont.pow _).mul hcont)
      intro ε hε
      have he : 1 < 1 + ε := by linarith
      refine ⟨_, step he, ?_⟩
      intro t _
      have h₁ := kernel_pos zero_lt_one t
      have h₂ := kernel_pos (zero_lt_one.trans he) t
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [← mul_sub, resolvent (zero_lt_one.trans he), add_sub_cancel_left,
        abs_of_nonneg (by positivity)]
      calc
        _ ≤ ε * kernel 1 t * kernel (1 + ε) t :=
          mul_le_of_le_one_left (by positivity) (pow_le_one₀ h₁.le (kernel_le_one le_rfl _))
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (kernel_le_one he.le _)
    · exact step hb

theorem polynomial (p : Polynomial ℝ) :
    Matches l A d (fun t => kernel 1 t * p.eval (kernel 1 t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext t
    rw [Polynomial.eval_add, mul_add, Pi.add_apply]
  | monomial n a =>
    convert (h.moments n le_rfl).smul a using 1
    funext t
    rw [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
    ring

theorem continuous {F : ℝ → ℝ} (hF : Continuous F) :
    Matches l A d (fun t => kernel 1 t * F (kernel 1 t)) := by
  have hc := continuous_kernel zero_lt_one
  apply h.approx (hc.mul (hF.comp hc))
  intro ε hε
  let f : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => F x, hF.comp continuous_subtype_val⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
  refine ⟨_, h.polynomial p, ?_⟩
  intro t _
  have hu := kernel_pos zero_lt_one t
  let u : Icc (0 : ℝ) 1 := ⟨kernel 1 t, hu.le, kernel_le_one le_rfl t⟩
  have ha : ‖p.eval (kernel 1 t) - F (kernel 1 t)‖ ≤ ε :=
    ((p.toContinuousMapOn _ - f).norm_coe_le_norm u).trans hp.le
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [← mul_sub, abs_mul, abs_of_pos hu, abs_sub_comm, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using ha) hu.le

end LogLaw

end TruthMines.ZetaMultiplicity.Tauberian

end

/-!
## Counting from a logarithmic asymptotic

Convergence on the logarithms `log (1 + b / t²)` against a positive
family implies convergence on the indicator of the unit interval.
The functions used to approximate this discontinuous cutoff are
continuous in the coordinate `1 / (1 + t²)`.
-/

section

open Filter MeasureTheory Set Real Topology

namespace TruthMines.ZetaMultiplicity.Tauberian

def step (a : ℝ) : ℝ → ℝ := (Iic a).indicator (fun _ => 1)

theorem step_apply (a t : ℝ) : step a t = if t ≤ a then 1 else 0 := by
  simp [step, indicator]

private lemma step_integrable (a : ℝ) : IntegrableOn (step a) (Ioi 0) := by
  rw [step, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
    inter_comm, Ioi_inter_Iic]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private lemma step_integral {a : ℝ} (ha : 0 ≤ a) : ∫ t in Ioi 0, step a t = a := by
  rw [step, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const,
    volume_real_Ioc_of_le ha, smul_eq_mul, mul_one, sub_zero]

private def ramp (a b u : ℝ) : ℝ :=
  min 1 (max 0 ((u - kernel 1 b) / (kernel 1 a - kernel 1 b))) / max (kernel 1 b) u

private lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  have h := kernel_pos zero_lt_one b
  unfold ramp
  fun_prop (disch := exact fun _ => (lt_of_lt_of_le h (le_max_left _ _)).ne')

private theorem kernel_anti {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    kernel 1 b < kernel 1 a := by
  unfold kernel
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

private theorem ramp_sandwich {a b : ℝ} (ha : 0 < a) (hb : a < b) (t : ℝ) (ht : 0 < t) :
    step a t ≤ kernel 1 t * ramp a b (kernel 1 t) ∧
    kernel 1 t * ramp a b (kernel 1 t) ≤ step b t := by
  have hd := kernel_anti ha hb
  have hp := kernel_pos zero_lt_one t
  have hp' := kernel_pos zero_lt_one b
  rw [step_apply, step_apply, ramp]
  rcases le_or_gt t b with h | h
  · have hbt : kernel 1 b ≤ kernel 1 t := by
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (kernel_anti ht h).le
    rw [ite_eq_left h, max_eq_right hbt, mul_div_cancel₀ _ hp.ne']
    refine ⟨?_, min_le_left _ _⟩
    split
    · next hta =>
      have hat : kernel 1 a ≤ kernel 1 t := by
        rcases hta.eq_or_lt with rfl | hta
        · exact le_rfl
        · exact (kernel_anti ht hta).le
      refine le_min le_rfl (le_max_of_le_right ?_)
      rw [le_div_iff₀ (sub_pos.mpr hd)]
      linarith
    · exact le_min zero_le_one (le_max_left _ _)
  · have hs := kernel_anti (ha.trans hb) h
    have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (sub_nonneg.mpr hd.le)
    simp [h.not_ge, (hb.trans h).not_ge, max_eq_left hn]

/-- A Tauberian theorem for the family of logarithmic potentials. -/
theorem LogLaw.count {ι : Type*} {l : Filter ι} {A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ} {d : ℝ}
    (h : LogLaw l A d) : Tendsto (fun i => A i (step 1)) l (𝓝 (d / π)) := by
  have hc : Tendsto (fun a : ℝ => d / π * a) (𝓝 1) (𝓝 (d / π)) := by
    simpa using (continuousAt_id.const_mul (d / π) (x := (1 : ℝ))).tendsto
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨a, ha, hay⟩ := ((show ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and
      ((hc.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hy))).exists
    have hm := h.continuous (continuous_ramp a 1)
    have hl := mean_le h.nonneg (step_integrable a) hm.integrable
      (fun t ht => (ramp_sandwich ha.1 ha.2 t ht).1)
    rw [step_integral ha.1.le] at hl
    filter_upwards [h.mono, hm.limit.eventually (lt_mem_nhds (hay.trans_le hl))] with i hi hlt
    exact hlt.trans_le (hi _ _ (fun t ht => (ramp_sandwich ha.1 ha.2 t ht).2))
  · intro y hy
    obtain ⟨b, hb, hby⟩ := (eventually_mem_nhdsWithin.and
      ((hc.mono_left (nhdsWithin_le_nhds (s := Ioi 1))).eventually (gt_mem_nhds hy))).exists
    have hb' : 1 < b := hb
    have hm := h.continuous (continuous_ramp 1 b)
    have hu := mean_le h.nonneg hm.integrable (step_integrable b)
      (fun t ht => (ramp_sandwich zero_lt_one hb' t ht).2)
    rw [step_integral (zero_le_one.trans hb'.le)] at hu
    filter_upwards [h.mono, hm.limit.eventually (gt_mem_nhds (hu.trans_lt hby))] with i hi hlt
    exact (hi _ _ (fun t ht => (ramp_sandwich zero_lt_one hb' t ht).1)).trans_lt hlt

end TruthMines.ZetaMultiplicity.Tauberian

end

/-!
## A three-point Hadamard formula

We evaluate at `x - 1`, `-1` and `-2`. This loses the affine part of
the logarithm of the zero-free factor. A product normalized at `-1`
over zeros at distance at most `2R` has norm at least one on the circle
of radius `4R`. This makes a one-sided growth hypothesis sufficient.
-/

section

open Set Metric Filter InnerProductSpace
open scoped Classical Topology

namespace TruthMines.ZetaMultiplicity

/-- A logarithmic difference of three values. -/
def test (f : ℂ → ℂ) (x : ℝ) : ℝ := contrast (fun z => Real.log ‖f (z - 1)‖) x

/-- The contribution per unit of multiplicity of a zero at `w`. -/
def weight (x : ℝ) (w : ℂ) : ℝ := test (fun z => z - w) x

/-- The maximum modulus grows subquadratically on the logarithmic scale. -/
def SmallGrowth (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z ∈ sphere (-1 : ℂ) (4 * R),
    ‖f z‖ ≤ Real.exp (ε * R ^ 2) * ‖f (-1)‖

namespace Regular

variable {f g : ℂ → ℂ} {S : Finset ℂ} {M R : ℝ}

private theorem log_remove (h : ∀ z, z ∉ S ∨ f z ≠ 0 →
    f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w) {z : ℂ} (hz : f z ≠ 0) :
    Real.log ‖f z‖ = Real.log ‖g z‖ + ∑ w ∈ S, (vanish f w : ℝ) * Real.log ‖z - w‖ := by
  have he := h z (.inr hz)
  have hn := mul_ne_zero_iff.mp (he ▸ hz : g z * ∏ w ∈ S, (z - w) ^ vanish f w ≠ 0)
  rw [he, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hn.1) (norm_ne_zero_iff.mpr hn.2),
    norm_prod, Real.log_prod (fun w hw => norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp hn.2 w hw))]
  simp only [norm_zpow, Real.log_zpow]

private theorem test_remove (h : ∀ z, z ∉ S ∨ f z ≠ 0 →
    f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w) {x : ℝ}
    (h₁ : f (-1) ≠ 0) (h₂ : f (-2) ≠ 0) (h₃ : f (x - 1) ≠ 0) :
    test f x - ∑ w ∈ S, (vanish f w : ℝ) * weight x w = test g x := by
  simp only [weight, test, contrast, zero_sub, show (-1 : ℂ) - 1 = -2 by norm_num]
  rw [log_remove h h₁, log_remove h h₂, log_remove h h₃]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp_rw [mul_left_comm (vanish f _ : ℝ) x]
  ring

private theorem outer_bound (hf : Regular f) (hR : 0 < R)
    (hS : ∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R))
    (hfM : ∀ z ∈ sphere (-1 : ℂ) (4 * R), ‖f z‖ ≤ Real.exp M * ‖f (-1)‖)
    (h : ∀ z, z ∉ S ∨ f z ≠ 0 → f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w)
    (z : ℂ) (hz : z ∈ sphere (-1 : ℂ) (4 * R)) :
    ‖g z‖ ≤ Real.exp M * ‖g (-1)‖ := by
  have ho : z ∉ S := by
    intro he
    linarith [mem_sphere.mp hz, mem_closedBall.mp (hS z he)]
  let P (v : ℂ) := ∏ w ∈ S, (v - w) ^ vanish f w
  have he : f (-1) = g (-1) * P (-1) := h _ (.inr hf.base)
  have pn : 0 < ‖P (-1)‖ := norm_pos_iff.mpr (right_ne_zero_of_mul (he ▸ hf.base))
  have hp : ‖P (-1)‖ ≤ ‖P z‖ := by
    unfold P
    rw [norm_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro w hw
    rw [norm_zpow, norm_zpow]
    apply zpow_le_zpow_left₀ (vanish_nonneg (hf.analytic w)) (norm_nonneg _)
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, dist_comm (-1)]
    linarith [dist_triangle z w (-1), mem_sphere.mp hz, mem_closedBall.mp (hS w hw)]
  apply le_of_mul_le_mul_right _ pn
  calc
    ‖g z‖ * ‖P (-1)‖ ≤ ‖g z‖ * ‖P z‖ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = ‖f z‖ := by rw [← norm_mul, h z (.inl ho)]
    _ ≤ Real.exp M * ‖f (-1)‖ := hfM z hz
    _ = _ := by rw [he, norm_mul, mul_assoc]

/-- Factor out the zeros in the inner disk. The log modulus of the residual
function inherits the one-sided bound on the larger circle. -/
theorem remove_bound (hf : Regular f) (r : 0 < R)
    (hfM : ∀ z ∈ sphere (-1 : ℂ) (4 * R), ‖f z‖ ≤ Real.exp M * ‖f (-1)‖)
    (hS : ∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R))
    (hzS : ∀ w ∈ closedBall (-1 : ℂ) (2 * R), vanish f w ≠ 0 → w ∈ S) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * R), g (z - 1) ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * R), Real.log ‖g (z - 1)‖ - Real.log ‖g (0 - 1)‖ ≤ M) ∧
      ∀ z, z ∉ S ∨ f z ≠ 0 → f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w := by
  obtain ⟨g, hg, hn, he⟩ := hf.remove S
  have hgn (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * R)) : g (z - 1) ≠ 0 := by
    have hc : z - 1 ∈ closedBall (-1 : ℂ) (2 * R) := by
      simpa only [zero_sub, dist_zero_right, mem_closedBall, dist_sub_right] using
        (show dist (z - 1) (0 - 1) ≤ 2 * R from (dist_sub_right ..).trans_le (mem_ball.mp hz).le)
    by_cases hw : z - 1 ∈ S
    · exact hn _ hw
    have hfz := (hf.vanish_iff _).mp (by by_contra ht; exact hw (hzS _ hc ht))
    exact left_ne_zero_of_mul ((he _ (.inl hw)) ▸ hfz)
  refine ⟨g, hg, hgn, ?_, he⟩
  · intro z hz
    have b : ‖g (z - 1)‖ ≤ Real.exp M * ‖g (-1)‖ := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le
        (isBounded_ball (x := (-1 : ℂ)) (r := 4 * R))
        (show Differentiable ℂ g from fun w => (hg w).differentiableAt).diffContOnCl
      · rw [frontier_ball _ (by positivity : 4 * R ≠ 0)]
        exact outer_bound hf r hS hfM he
      · apply subset_closure
        rw [mem_ball, ← zero_sub (1 : ℂ), dist_sub_right]
        exact (mem_ball.mp hz).trans (by linarith)
    have h0 := hgn 0 (mem_ball_self (by positivity))
    rw [zero_sub] at h0 ⊢
    have l := Real.log_le_log (norm_pos_iff.mpr (hgn z hz)) b
    rwa [Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr h0), Real.log_exp,
      ← sub_le_iff_le_add] at l

theorem finite_estimate (hf : Regular f) {x : ℝ} (hx : 1 ≤ x) (hR : x < R)
    (h₂ : f (-2) ≠ 0) (h₃ : f (x - 1) ≠ 0)
    (hM : 0 < M) (hfM : ∀ z ∈ sphere (-1 : ℂ) (4 * R), ‖f z‖ ≤ Real.exp M * ‖f (-1)‖)
    (hS : ∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R))
    (hzS : ∀ w ∈ closedBall (-1 : ℂ) (2 * R), vanish f w ≠ 0 → w ∈ S) :
    |test f x - ∑ w ∈ S, (vanish f w : ℝ) * weight x w| ≤
      4 * x * (x + 1) * (M / R ^ 2) := by
  obtain ⟨g, hg, hgn, hb, he⟩ := hf.remove_bound (by linarith) hfM hS hzS
  rw [test_remove he hf.base h₂ h₃]
  refine contrast_bound hM hx hR ?_ hb
  intro z hz
  have h : AnalyticAt ℂ (fun w : ℂ => g (w - 1)) z :=
    (hg _).comp (analyticAt_id.sub analyticAt_const)
  exact h.harmonicAt_log_norm (hgn z hz)

theorem product_estimate (hf : Regular f) (hg : SmallGrowth f) {x : ℝ} (hx : 1 ≤ x)
    (h₂ : f (-2) ≠ 0) (h₃ : f (x - 1) ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℂ,
      (∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R)) →
      (∀ w ∈ closedBall (-1 : ℂ) (2 * R), vanish f w ≠ 0 → w ∈ S) →
      |test f x - ∑ w ∈ S, (vanish f w : ℝ) * weight x w| ≤ 1 := by
  have hx' : 0 < x := by linarith
  filter_upwards [eventually_gt_atTop x, hg (4 * x * (x + 1))⁻¹ (by positivity)]
    with R hR hb S hs hz
  have hr := hx'.trans hR
  apply (hf.finite_estimate hx hR h₂ h₃ (by positivity) hb hs hz).trans_eq
  field_simp

end Regular
end TruthMines.ZetaMultiplicity

end

/-!
## Weights
-/

section

/-! # Comparison of the three-point weights with logarithmic potentials -/


open Complex

namespace TruthMines.ZetaMultiplicity

private def part (y : ℝ) (s : ℂ) : ℝ :=
  Real.log ‖(y : ℂ) - 1 - s‖ - Real.log ‖-1 - s‖

private lemma parts (x : ℝ) (s : ℂ) : weight x s = part x s + x * part (-1) s := by
  simp [weight, test, contrast, part]

lemma dist_base {s : ℂ} (hl : 0 ≤ s.re) : 1 ≤ ‖-1 - s‖ := by
  refine le_trans ?_ (abs_re_le_norm _)
  simp only [sub_re, neg_re, one_re]
  exact (by linarith : 1 ≤ -(-1 - s.re)).trans (neg_le_abs _)

theorem base_sq (s : ℂ) : ‖-1 - s‖ ^ 2 = (1 + s.re) ^ 2 + s.im ^ 2 := by
  have h := sq_norm_sub_sq_re (-1 - s)
  simp only [sub_re, neg_re, one_re, sub_im, neg_im, one_im] at h
  linarith

private lemma shift_sq (s : ℂ) (y : ℝ) :
    ‖(y : ℂ) - 1 - s‖ ^ 2 = ‖-1 - s‖ ^ 2 + y * (y - 2 - 2 * s.re) := by
  rw [base_sq]
  have h := sq_norm_sub_sq_re ((y : ℂ) - 1 - s)
  simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im] at h
  linarith

private lemma farther {s : ℂ} (hl : 0 ≤ s.re) (hh : s.re ≤ 1) {y : ℝ}
    (hy : y = -1 ∨ 4 ≤ y) : 0 ≤ y * (y - 2 - 2 * s.re) := by
  rcases hy with rfl | hy
  · linarith
  · exact mul_nonneg (by linarith) (by linarith)

private lemma part_nonneg {s : ℂ} (hl : 0 ≤ s.re) (hh : s.re ≤ 1) {y : ℝ}
    (hy : y = -1 ∨ 4 ≤ y) : 0 ≤ part y s := by
  have hb : 0 < ‖-1 - s‖ := zero_lt_one.trans_le (dist_base hl)
  apply sub_nonneg.mpr (Real.log_le_log hb ?_)
  rw [← abs_of_nonneg hb.le, ← abs_of_nonneg (norm_nonneg ((y : ℂ) - 1 - s)), ← sq_le_sq,
    shift_sq]
  exact le_add_of_nonneg_right (farther hl hh hy)

private lemma part_sq {s : ℂ} (hl : 0 ≤ s.re) (hh : s.re ≤ 1) {y : ℝ}
    (hy : y = -1 ∨ 4 ≤ y) :
    2 * part y s = Real.log (1 + y * (y - 2 - 2 * s.re) / ‖-1 - s‖ ^ 2) := by
  have hb := sq_pos_of_pos (zero_lt_one.trans_le (dist_base hl))
  have ha : 0 < ‖(y : ℂ) - 1 - s‖ ^ 2 := by
    rw [shift_sq]
    exact add_pos_of_pos_of_nonneg hb (farther hl hh hy)
  rw [← div_self hb.ne', ← add_div, ← shift_sq, Real.log_div ha.ne' hb.ne',
    Real.log_pow, Real.log_pow, part, mul_sub]
  norm_num

/-- For a zero in the closed strip, the logarithmic potential at scale
`x` lies between twice the three-point weight (up to a linear error)
and twice that weight at scale `x + 4`. -/
theorem potential_bounds {s : ℂ} (hl : 0 ≤ s.re) (hh : s.re ≤ 1)
    {x : ℝ} (hx : 4 ≤ x) :
    2 * weight x s - x * weight 4 s ≤ Real.log (1 + x ^ 2 / ‖-1 - s‖ ^ 2) ∧
    Real.log (1 + x ^ 2 / ‖-1 - s‖ ^ 2) ≤ 2 * weight (x + 4) s := by
  have h₀ : 0 ≤ x := by linarith
  have hn := part_nonneg hl hh (.inl rfl)
  have hc := part_nonneg hl hh (.inr (le_refl 4))
  rw [parts, parts, parts]
  constructor
  · refine le_trans (b := 2 * part x s) ?_ ?_
    · nlinarith
    rw [part_sq hl hh (.inr hx)]
    apply Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (farther hl hh (.inr hx)) (sq_nonneg _)))
    exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)) _
  · refine le_trans (b := 2 * part (x + 4) s) ?_ (by nlinarith)
    rw [part_sq hl hh (.inr (by linarith))]
    apply Real.log_le_log (by positivity)
    exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)) _

end TruthMines.ZetaMultiplicity

end

/-!
## Logarithmic sums for zeros in a strip

An entire function with zeros in the closed critical strip and with
a specified rate of growth on the positive real axis. The first cutoff
is at radius `2R` about `-1`. Its size can depend on the scale `x` of
the test function.
-/

section

open Set Metric Filter Topology

namespace TruthMines.ZetaMultiplicity

structure StripFunction (f : ℂ → ℂ) (d : ℝ) : Prop extends Regular f where
  growth : SmallGrowth f
  strip : ∀ z, f z = 0 → 0 ≤ z.re ∧ z.re ≤ 1
  nonneg : 0 ≤ d
  rate : Tendsto (fun x : ℝ => Real.log ‖f x‖ / scale x) atTop (𝓝 (d / 2))

namespace StripFunction

variable {f : ℂ → ℂ} {d : ℝ} (h : StripFunction f d)

include h

def zeros (R : ℝ) : Finset ℂ :=
  (finite_vanish (fun z _ => (h.analytic z).meromorphicAt)
    (isCompact_closedBall (-1 : ℂ) (2 * R))).toFinset

theorem mem_zeros (R : ℝ) (z : ℂ) :
    z ∈ h.zeros R ↔ ‖-1 - z‖ ≤ 2 * R ∧ f z = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_closedBall,
    dist_eq_norm_sub, norm_sub_rev z, ne_eq, h.vanish_iff, not_not]

theorem test_limit :
    Tendsto (fun x => test f x / scale x) atTop (𝓝 (d / 2)) := by
  have hp := affine_limit (f := fun x => Real.log ‖f x‖) h.rate zero_lt_one (-1)
  have hc := (tendsto_const_nhds (x := Real.log ‖f (-1)‖)).div_atTop scale_top
  have hl := linear_small (Real.log ‖f (-2)‖ - Real.log ‖f (-1)‖)
  simpa only [test, contrast, zero_sub, show (-1 : ℂ) - 1 = -2 by norm_num,
    one_mul, Complex.ofReal_sub, Complex.ofReal_one, ← sub_eq_add_neg,
    mul_one, sub_zero, add_zero, add_div, sub_div] using (hp.sub hc).add hl

private theorem estimate {x : ℝ} (hx : 4 ≤ x) :
    ∀ᶠ R in atTop, |test f x - ∑ z ∈ h.zeros R, (vanish f z : ℝ) * weight x z| ≤ 1 := by
  have h₂ : f (-2) ≠ 0 := by
    intro he
    have := (h.strip _ he).1
    norm_num at this
  have h₃ : f (x - 1) ≠ 0 := by
    intro he
    have := (h.strip _ he).2
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at this
    linarith
  filter_upwards [h.product_estimate h.growth (by linarith : 1 ≤ x) h₂ h₃] with R hr
  apply hr
  · intro z hz
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub]
    exact ((h.mem_zeros R z).mp hz).1
  · intro z hz hn
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub] at hz
    exact (h.mem_zeros R z).mpr ⟨hz, by by_contra ht; exact hn ((h.vanish_iff z).mpr ht)⟩

/-- The error at the lower end of the squeeze includes a fixed linear
term, negligible compared with the main term of order `x log x`. -/
theorem squeeze {x : ℝ} (hx : 4 ≤ x) :
    ∀ᶠ R in atTop,
      2 * (test f x - 1) - x * (test f 4 + 1) ≤
        ∑ z ∈ h.zeros R, (vanish f z : ℝ) * Real.log (1 + x ^ 2 / ‖-1 - z‖ ^ 2) ∧
      ∑ z ∈ h.zeros R, (vanish f z : ℝ) * Real.log (1 + x ^ 2 / ‖-1 - z‖ ^ 2) ≤
        2 * (test f (x + 4) + 1) := by
  filter_upwards [h.estimate hx, h.estimate (le_refl 4), h.estimate (by linarith : 4 ≤ x + 4)]
    with R hr hr₄ hr'
  have hn (z : ℂ) : (0 : ℝ) ≤ vanish f z := by exact_mod_cast vanish_nonneg (h.analytic z)
  have hb (z : ℂ) (hz : z ∈ h.zeros R) :=
    h.strip _ ((h.mem_zeros R z).mp hz).2
  constructor
  · have hlo := (abs_le.mp hr).2
    have hc := (abs_le.mp hr₄).1
    refine le_trans (b := 2 * (∑ z ∈ h.zeros R, (vanish f z : ℝ) * weight x z) -
      x * ∑ z ∈ h.zeros R, (vanish f z : ℝ) * weight 4 z) ?_ ?_
    · apply sub_le_sub <;> apply mul_le_mul_of_nonneg_left <;> linarith
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun z hz => ?_
    have ht := potential_bounds (hb z hz).1 (hb z hz).2 hx
    rw [mul_left_comm 2, mul_left_comm x, ← mul_sub]
    exact mul_le_mul_of_nonneg_left ht.1 (hn z)
  · refine le_trans (b := 2 * ∑ z ∈ h.zeros R, (vanish f z : ℝ) * weight (x + 4) z) ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (potential_bounds (hb z hz).1 (hb z hz).2 hx).2 (hn z)
    · linarith [(abs_le.mp hr').1]

end StripFunction
end TruthMines.ZetaMultiplicity

end

/-!
## An asymptotic formula for the number of zeros

Truncate the zero product at a radius `2R` which can be arbitrarily
large for each fixed test scale `x`. We take the limit with respect to
the curried filter. The step function count does not depend on the
truncation as soon as `2R ≥ x`.
-/

section

open Set Metric Filter Topology Real

namespace TruthMines.ZetaMultiplicity

open Tauberian

/-- Count a divisor in the closed disk of radius `x` about `-1`. -/
def diskCount (m : ℂ → ℤ) (x : ℝ) : ℝ :=
  ∑ᶠ z, if ‖-1 - z‖ ≤ x then (m z : ℝ) else 0

namespace StripFunction

variable {f : ℂ → ℂ} {d : ℝ} (h : StripFunction f d)

private def averages (p : ℝ × ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (scale p.1)⁻¹ • ∑ z ∈ h.zeros p.2, (vanish f z : ℝ) •
    (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) (‖-1 - z‖ / p.1))

private theorem averages_apply (x R : ℝ) (g : ℝ → ℝ) :
    h.averages (x, R) g =
      (∑ z ∈ h.zeros R, (vanish f z : ℝ) * g (‖-1 - z‖ / x)) / scale x := by
  simp only [averages, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    smul_eq_mul, div_eq_inv_mul]

private abbrev limits := (atTop : Filter ℝ).curry (atTop : Filter ℝ)

private theorem averages_mono :
    ∀ᶠ p in limits, ∀ g k : ℝ → ℝ, (∀ t, 0 < t → g t ≤ k t) →
      h.averages p g ≤ h.averages p k := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  refine Eventually.of_forall fun R g k hg => ?_
  rw [averages_apply, averages_apply]
  apply div_le_div_of_nonneg_right _ (scale_pos hx).le
  apply Finset.sum_le_sum
  intro z hz
  have hn := (h.strip _ ((h.mem_zeros R z).mp hz).2).1
  apply mul_le_mul_of_nonneg_left (hg _ (div_pos (zero_lt_one.trans_le (dist_base hn))
    (zero_lt_one.trans hx)))
  exact_mod_cast vanish_nonneg (h.analytic z)

private theorem averages_potential {b : ℝ} (hb : 0 < b) (x R : ℝ) :
    h.averages (x, R) (potential b) =
      (∑ z ∈ h.zeros R, (vanish f z : ℝ) * Real.log (1 + (√b * x) ^ 2 / ‖-1 - z‖ ^ 2)) /
        scale x := by
  rw [averages_apply]
  simp only [potential, div_pow, div_div_eq_mul_div, mul_pow, sq_sqrt hb.le]

private theorem averages_limit (b : ℝ) (hb : 0 < b) :
    Tendsto (fun p => h.averages p (potential b)) limits (𝓝 (d * √b)) := by
  have ha := Real.sqrt_pos.mpr hb
  have h₀ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop scale_top
  have ht := affine_limit (f := test f) h.test_limit ha 0
  simp only [add_zero] at ht
  have hc := linear_small (√b * (test f 4 + 1))
  have hl := (((ht.sub h₀).const_mul 2).sub hc)
  have hu := ((affine_limit (f := test f) h.test_limit ha 4).add h₀).const_mul 2
  rw [sub_zero, sub_zero, show 2 * (d / 2 * √b) = d * √b by ring] at hl
  rw [add_zero, show 2 * (d / 2 * √b) = d * √b by ring] at hu
  have hlim : Tendsto Prod.fst limits atTop := tendsto_fst.mono_left curry_le_prod
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp hlim) (hu.comp hlim)
  · rw [eventually_curry_iff]
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop 4)] with x hx hy
    filter_upwards [h.squeeze hy] with R hr
    rw [averages_potential h hb]
    apply le_trans _ (div_le_div_of_nonneg_right hr.1 (scale_pos hx).le)
    simp only [Function.comp_apply, id_eq, sub_div, mul_div_assoc]
    exact le_of_eq (by ring)
  · rw [eventually_curry_iff]
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop 4)] with x hx hy
    filter_upwards [h.squeeze hy] with R hr
    rw [averages_potential h hb]
    apply le_trans (div_le_div_of_nonneg_right hr.2 (scale_pos hx).le)
    simp only [Function.comp_apply, id_eq, add_div, mul_div_assoc]
    exact le_of_eq (by ring)

private theorem averages_count {x R : ℝ} (hx : 0 < x) (hR : x ≤ 2 * R) :
    h.averages (x, R) (step 1) = diskCount (vanish f) x / scale x := by
  rw [averages_apply, diskCount, finsum_eq_sum_of_support_subset _ (s := h.zeros R)]
  · simp only [step_apply, div_le_iff₀ hx, one_mul, mul_ite, mul_one, mul_zero]
  · intro z hz
    rw [Finset.mem_coe, h.mem_zeros]
    have hn : ‖-1 - z‖ ≤ x := by
      by_contra ht
      exact hz (ite_eq_right ht)
    refine ⟨hn.trans hR, ?_⟩
    by_contra ht
    apply hz
    simp [hn, (h.vanish_iff z).mpr ht]

include h

/-- The number of zeros of `f` in the disk about `-1` of radius `x`,
counted with multiplicities, is asymptotic on the `x log x` scale to
`d / π`. This includes the case of zero leading coefficient. -/
theorem count :
    Tendsto (fun x => diskCount (vanish f) x / scale x) atTop (𝓝 (d / π)) := by
  have law : LogLaw limits h.averages d :=
    ⟨h.nonneg, h.averages_mono, h.averages_limit⟩
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  have hu := eventually_curry_iff.mp (law.count.eventually (eventually_mem_set.mpr hU))
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with x hux hx
  obtain ⟨R, hr, hm⟩ := ((eventually_ge_atTop x).and hux).exists
  rwa [← h.averages_count (R := R) hx (by linarith)]

end StripFunction
end TruthMines.ZetaMultiplicity

end
