import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

/-!
# No ordered functional comparable to `sup f` decreases under transport and under relaxation

Split the inhomogeneous Landau equation into free transport `f(x,v) ↦ f(x - τ v, v)` and collisions
at fixed `x`. The long-time limit of the collisions replaces every velocity slice by the Maxwellian
with the same mass, mean velocity and temperature (`relax`).

`no_split_monotone_functional`: there is no order-preserving functional `N` on phase-space densities
that is comparable to the supremum and does not increase under either operation. The reason is
`box_stage`: one transport step followed by relaxation, applied to `H` times the indicator of a
product of two cubes, is at least `2 H` on a smaller product of two cubes, and this can be iterated.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.LandauCoulomb.Split

/-- Position space and velocity space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Functions of position and velocity. -/
abbrev Density := V → V → ℝ

/-- Nonnegative measurable phase-space functions. -/
structure IsDensity (f : Density) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ x v, 0 ≤ f x v

/-- Free transport for time `τ`. -/
def transport (τ : ℝ) (f : Density) : Density := fun x v => f (x - τ • v) v

/-- Mass of a velocity profile. -/
def mass (h : V → ℝ) : ℝ := ∫ v, h v

/-- Mean velocity. -/
def mean (h : V → ℝ) : V := (mass h)⁻¹ • ∫ v, h v • v

/-- Temperature: a third of the variance. -/
def temp (h : V → ℝ) : ℝ := (3 * mass h)⁻¹ * ∫ v, h v * ‖v - mean h‖ ^ 2

/-- The Maxwellian with density `ρ`, mean velocity `u` and temperature `T`. -/
def maxwellian (ρ : ℝ) (u : V) (T : ℝ) (v : V) : ℝ :=
  ρ * (√(2 * Real.pi * T) ^ 3)⁻¹ * Real.exp (-(‖v - u‖ ^ 2 / (2 * T)))

/-- Full relaxation of every velocity slice to its Maxwellian. -/
def relax (f : Density) : Density := fun x => maxwellian (mass (f x)) (mean (f x)) (temp (f x))

/-- `H` times the indicator of the product of the open cubes of half widths `s` and `r`. -/
def box (H s r : ℝ) : Density := fun x v =>
  if (∀ i, |x i| < s) ∧ (∀ i, |v i| < r) then H else 0


/-- The normalisation is right: `maxwellian ρ u T` has mass `ρ`. -/
lemma mass_maxwellian (ρ : ℝ) (u : V) {T : ℝ} (hT : 0 < T) : mass (maxwellian ρ u T) = ρ := by
  have h1 : ∀ v : V, maxwellian ρ u T v =
      (fun w : V => ρ * (√(2 * Real.pi * T) ^ 3)⁻¹ * Real.exp (-(1 / (2 * T)) * ‖w‖ ^ 2)) (v - u) := by
    intro v; simp only [maxwellian]; congr 2; ring
  have h2 : ∫ w : V, Real.exp (-(1 / (2 * T)) * ‖w‖ ^ 2) = √(2 * Real.pi * T) ^ 3 := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < 1 / (2 * T))]
    have h3 : Real.pi / (1 / (2 * T)) = 2 * Real.pi * T := by field_simp
    rw [h3, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    simp
    norm_num
  rw [mass]
  simp_rw [h1]
  rw [integral_sub_right_eq_self
    (fun w : V => ρ * (√(2 * Real.pi * T) ^ 3)⁻¹ * Real.exp (-(1 / (2 * T)) * ‖w‖ ^ 2)) u,
    integral_const_mul, h2]
  have h4 : √(2 * Real.pi * T) ^ 3 ≠ 0 := by positivity
  field_simp

/-! ### Moments of a cube -/

/-- Indicator of the interval `(-a, a)`. -/
def slab (a t : ℝ) : ℝ := (Ioo (-a) a).indicator 1 t

/-- Indicator of the open cube of half width `a`. -/
def cube (a : ℝ) (w : V) : ℝ := ∏ i, slab a (w i)

lemma slab_eq (a t : ℝ) : slab a t = if |t| < a then 1 else 0 := by
  simp [slab, indicator_apply, abs_lt]

lemma cube_eq (a : ℝ) (w : V) : cube a w = if ∀ i, |w i| < a then 1 else 0 := by
  simp only [cube, slab_eq, Finset.prod_ite_zero, Finset.mem_univ, true_implies, Finset.prod_const_one]

lemma cube_nonneg (a : ℝ) (w : V) : 0 ≤ cube a w := by
  rw [cube_eq]; split_ifs <;> norm_num

lemma cube_neg (a : ℝ) (w : V) : cube a (-w) = cube a w := by
  simp [cube_eq]

lemma integral_slab_mul_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ t, slab a t * t ^ n = (a ^ (n + 1) - (-a) ^ (n + 1)) / (n + 1) := by
  have h : (fun t => slab a t * t ^ n) = (Ioo (-a) a).indicator fun t => t ^ n := by
    funext t; by_cases ht : t ∈ Ioo (-a) a <;> simp [slab, ht]
  rw [h, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), integral_pow]

lemma integrable_slab_mul_pow (a : ℝ) (n : ℕ) : Integrable fun t => slab a t * t ^ n := by
  have h : (fun t => slab a t * t ^ n) = (Ioo (-a) a).indicator fun t => t ^ n := by
    funext t; by_cases ht : t ∈ Ioo (-a) a <;> simp [slab, ht]
  rw [h, integrable_indicator_iff measurableSet_Ioo]
  exact ((continuous_pow n).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

lemma integral_prod_coord (g : Fin 3 → ℝ → ℝ) :
    ∫ v : V, ∏ i, g i (v i) = ∏ i, ∫ t, g i t := by
  rw [← integral_fintype_prod_volume_eq_prod]
  exact (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun w : Fin 3 → ℝ => ∏ i, g i (w i))

lemma integrable_prod_coord {g : Fin 3 → ℝ → ℝ} (hg : ∀ i, Integrable (g i)) :
    Integrable fun v : V => ∏ i, g i (v i) :=
  ((PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).2
    (Integrable.fintype_prod (f := g) hg)

lemma integrable_cube (a : ℝ) : Integrable (cube a) :=
  integrable_prod_coord (g := fun _ => slab a) fun _ => by
    simpa using integrable_slab_mul_pow a 0

lemma integral_cube {a : ℝ} (ha : 0 < a) : ∫ w, cube a w = (2 * a) ^ 3 := by
  have h : ∫ t, slab a t = 2 * a := by
    have := integral_slab_mul_pow ha 0
    simp only [pow_zero, mul_one] at this
    rw [this]; norm_num; ring
  unfold cube
  rw [integral_prod_coord fun _ => slab a, Finset.prod_const, h]; simp

/-- The factor `t ^ 2` is attached to coordinate `i`. -/
lemma cube_mul_sq (a : ℝ) (w : V) (i : Fin 3) :
    cube a w * w i ^ 2 = ∏ j, (fun j t => slab a t * t ^ (if j = i then 2 else 0)) j (w j) := by
  simp only [cube, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (by intro j _ hj; simp [hj]) (by simp)]
  simp

lemma cube_mul_norm_sq (a : ℝ) (w : V) :
    cube a w * ‖w‖ ^ 2 = ∑ i, cube a w * w i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; simp

lemma integrable_cube_mul_sq (a : ℝ) (i : Fin 3) : Integrable fun w : V => cube a w * w i ^ 2 := by
  simp_rw [cube_mul_sq]
  exact integrable_prod_coord fun j => integrable_slab_mul_pow a _

lemma integrable_cube_mul_norm_sq (a : ℝ) : Integrable fun w : V => cube a w * ‖w‖ ^ 2 := by
  simp_rw [cube_mul_norm_sq]
  exact integrable_finsetSum _ fun i _ => integrable_cube_mul_sq a i

lemma integral_cube_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    ∫ w : V, cube a w * ‖w‖ ^ 2 = 8 * a ^ 5 := by
  simp_rw [cube_mul_norm_sq]
  rw [integral_finsetSum _ fun i _ => integrable_cube_mul_sq a i]
  have h0 := integral_slab_mul_pow ha 0
  have h2 := integral_slab_mul_pow ha 2
  have h : ∀ i : Fin 3, ∫ w : V, cube a w * w i ^ 2 = 8 * a ^ 5 / 3 := by
    intro i
    simp_rw [cube_mul_sq]
    rw [integral_prod_coord fun j t => slab a t * t ^ (if j = i then 2 else 0)]
    fin_cases i <;> simp [Fin.prod_univ_three, h2] <;> simp at h0 <;> rw [h0] <;> ring
  simp [h]; ring

lemma integrable_cube_smul (a : ℝ) : Integrable fun w : V => cube a w • w := by
  refine ((integrable_cube a).add (integrable_cube_mul_norm_sq a)).mono'
    ((integrable_cube a).aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
  filter_upwards with w
  rw [norm_smul, Real.norm_of_nonneg (cube_nonneg a w)]
  have := cube_nonneg a w
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w, mul_nonneg this (sq_nonneg (‖w‖ - 1)),
    mul_nonneg this (sq_nonneg ‖w‖)]

lemma integral_cube_smul (a : ℝ) : ∫ w : V, cube a w • w = 0 := by
  have h := integral_neg_eq_self (fun w : V => cube a w • w) volume
  simp only [cube_neg, smul_neg, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ w : V, cube a w • w = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ### A velocity slice that is constant on a cube -/

section Slice

variable {H a : ℝ} (u : V)

lemma mass_slice (ha : 0 < a) : mass (fun v => H * cube a (v - u)) = H * (2 * a) ^ 3 := by
  rw [mass, integral_sub_right_eq_self (fun w => H * cube a w) u, integral_const_mul,
    integral_cube ha]

lemma mean_slice (hH : 0 < H) (ha : 0 < a) : mean (fun v => H * cube a (v - u)) = u := by
  have h : ∫ v, (H * cube a (v - u)) • v = (H * (2 * a) ^ 3) • u := by
    have h1 : (fun v => (H * cube a (v - u)) • v) =
        fun v => (fun w => H • (cube a w • w) + (H * cube a w) • u) (v - u) := by
      funext v
      simp only [smul_smul, smul_sub]
      abel
    rw [h1, integral_sub_right_eq_self (fun w => H • (cube a w • w) + (H * cube a w) • u) u,
      integral_add (f := fun w => H • (cube a w • w)) (g := fun w => (H * cube a w) • u)
        ((integrable_cube_smul a).smul H) (((integrable_cube a).const_mul H).smul_const u),
      integral_smul, integral_cube_smul, integral_smul_const, integral_const_mul, integral_cube ha]
    simp
  rw [mean, mass_slice u ha, h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

lemma temp_slice (hH : 0 < H) (ha : 0 < a) :
    temp (fun v => H * cube a (v - u)) = a ^ 2 / 3 := by
  have h : ∫ v, H * cube a (v - u) * ‖v - u‖ ^ 2 = H * (8 * a ^ 5) := by
    rw [integral_sub_right_eq_self (fun w => H * cube a w * ‖w‖ ^ 2) u]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_cube_mul_norm_sq ha]
  rw [temp, mean_slice u hH ha, mass_slice u ha, h]
  field_simp
  ring

end Slice

/-! ### One stage -/

lemma sqrt_cube_bound {r : ℝ} (hr : 0 < r) :
    √(2 * Real.pi * ((r / 2) ^ 2 / 3)) ^ 3 ≤ 0.41 * r ^ 3 := by
  have h1 : √(2 * Real.pi * ((r / 2) ^ 2 / 3)) ≤ 0.725 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.pi_lt_d2, sq_nonneg r, mul_pos hr hr]
  calc √(2 * Real.pi * ((r / 2) ^ 2 / 3)) ^ 3 ≤ (0.725 * r) ^ 3 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 3
    _ ≤ 0.41 * r ^ 3 := by nlinarith [pow_pos hr 3]

set_option linter.overlappingInstances false in
lemma ite_eq_mul_ite (H : ℝ) (p : Prop) [h1 : Decidable p] [h2 : Decidable p] :
    (@ite _ p h1 H 0) = H * @ite _ p h2 1 0 := by
  by_cases h : p <;> simp [h]

/-- The slice at `x` after transport for time `2 s / r` is constant on a full cube. -/
lemma transport_box_slice {H s r : ℝ} (hs : 0 < s) (hr : 0 < r) {x : V}
    (hx : ∀ i, |x i| < s / 10) :
    transport (2 * s / r) (box H s r) x =
      fun v => H * cube (r / 2) (v - (2 * s / r)⁻¹ • x) := by
  funext v
  have hτ : 0 < 2 * s / r := by positivity
  have key : ∀ i, |x i - 2 * s / r * v i| < s ↔ |v i - (2 * s / r)⁻¹ * x i| < r / 2 := by
    intro i
    have h1 : x i - 2 * s / r * v i = -(2 * s / r * (v i - (2 * s / r)⁻¹ * x i)) := by
      field_simp; ring
    rw [h1, abs_neg, abs_mul, abs_of_pos hτ, ← lt_div_iff₀' hτ]
    have h2 : s / (2 * s / r) = r / 2 := by field_simp
    rw [h2]
  have hu : ∀ i, |(2 * s / r)⁻¹ * x i| < r / 20 := by
    intro i
    rw [abs_mul, abs_of_pos (inv_pos.2 hτ), inv_mul_lt_iff₀ hτ]
    have h2 : 2 * s / r * (r / 20) = s / 10 := by field_simp; norm_num
    rw [h2]; exact hx i
  simp only [transport, box, cube_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, key]
  have hiff : ((∀ i, |v i - (2 * s / r)⁻¹ * x i| < r / 2) ∧ ∀ i, |v i| < r) ↔
      ∀ i, |v i - (2 * s / r)⁻¹ * x i| < r / 2 := by
    refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_⟩⟩
    have h1 := abs_lt.1 (h i)
    have h2 := abs_lt.1 (hu i)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  simp only [hiff]
  exact ite_eq_mul_ite H _

/-- **One stage.** Transport for time `2 s / r` followed by relaxation doubles the height, on a
smaller product of cubes. -/
theorem box_stage {H s r : ℝ} (hH : 0 < H) (hs : 0 < s) (hr : 0 < r) (x v : V) :
    box (2 * H) (s / 10) (r / 20) x v ≤ relax (transport (2 * s / r) (box H s r)) x v := by
  have hτ : 0 < 2 * s / r := by positivity
  by_cases h : (∀ i, |x i| < s / 10) ∧ ∀ i, |v i| < r / 20
  · have ha : 0 < r / 2 := by positivity
    set u : V := (2 * s / r)⁻¹ • x with hu
    have hslice := transport_box_slice (H := H) hs hr h.1
    have hui : ∀ i, |u i| < r / 20 := by
      intro i
      rw [hu, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hτ),
        inv_mul_lt_iff₀ hτ]
      have h2 : 2 * s / r * (r / 20) = s / 10 := by field_simp; norm_num
      rw [h2]; exact h.1 i
    have hn : ‖v - u‖ ^ 2 ≤ 3 * (r / 10) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h3 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ‖(v - u) i‖ ^ 2 ≤ (r / 10) ^ 2 := by
        intro i _
        rw [Real.norm_eq_abs, sq_abs, ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have h1 := abs_lt.1 (h.2 i)
        have h2 := abs_lt.1 (hui i)
        rw [PiLp.sub_apply]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      simpa using Finset.sum_le_sum h3
    rw [box, ite_eq_left h, relax, hslice, mass_slice u ha, mean_slice u hH ha, temp_slice u hH ha,
      maxwellian]
    set q := √(2 * Real.pi * ((r / 2) ^ 2 / 3)) ^ 3 with hq
    have hq0 : 0 < q := by positivity
    have hq1 : q ≤ 0.41 * r ^ 3 := sqrt_cube_bound hr
    have hexp : (0.82 : ℝ) ≤ Real.exp (-(‖v - u‖ ^ 2 / (2 * ((r / 2) ^ 2 / 3)))) := by
      have h1 : ‖v - u‖ ^ 2 / (2 * ((r / 2) ^ 2 / 3)) ≤ 0.18 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hn]
      have h2 := Real.add_one_le_exp (-(‖v - u‖ ^ 2 / (2 * ((r / 2) ^ 2 / 3))))
      linarith
    have h4 : 2 * H ≤ H * (2 * (r / 2)) ^ 3 * q⁻¹ * 0.82 := by
      have h5 : H * (2 * (r / 2)) ^ 3 * q⁻¹ * 0.82 = H * (0.82 * r ^ 3) / q := by
        rw [div_eq_mul_inv]; ring
      rw [h5, le_div_iff₀ hq0]
      nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  · rw [box, ite_eq_right h, relax, maxwellian]
    have hm : 0 ≤ mass (transport (2 * s / r) (box H s r) x) := by
      refine integral_nonneg fun w => ?_
      simp only [transport, box]; split_ifs <;> simp [hH.le]
    positivity

/-! ### Densities are preserved -/

lemma isDensity_box {H s r : ℝ} (hH : 0 ≤ H) : IsDensity (box H s r) := by
  refine ⟨?_, fun x v => ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : ∀ (i : Fin 3) (c : ℝ), MeasurableSet {p : V × V | |p.1 i| < c} := fun i c =>
      measurableSet_lt (by fun_prop) measurable_const
    have h2 : ∀ (i : Fin 3) (c : ℝ), MeasurableSet {p : V × V | |p.2 i| < c} := fun i c =>
      measurableSet_lt (by fun_prop) measurable_const
    have h3 : {p : V × V | (∀ i, |p.1 i| < s) ∧ ∀ i, |p.2 i| < r} =
        (⋂ i, {p : V × V | |p.1 i| < s}) ∩ ⋂ i, {p : V × V | |p.2 i| < r} := by
      ext p; simp
    exact h3 ▸ (MeasurableSet.iInter fun i => h1 i s).inter (MeasurableSet.iInter fun i => h2 i r)
  · simp only [box]; split_ifs <;> simp [hH]

lemma IsDensity.transport {f : Density} (hf : IsDensity f) (τ : ℝ) :
    IsDensity (transport τ f) := by
  refine ⟨?_, fun x v => hf.nonneg _ _⟩
  exact hf.meas.comp (f := fun p : V × V => (p.1 - τ • p.2, p.2)) (by fun_prop)

lemma IsDensity.relax {f : Density} (hf : IsDensity f) : IsDensity (relax f) := by
  have hmass : Measurable fun x => mass (f x) :=
    (hf.meas.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hmean : Measurable fun x => mean (f x) := by
    refine hmass.inv.smul ?_
    exact (StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun p : V × V => f p.1 p.2 • p.2)
      (hf.meas.smul measurable_snd).stronglyMeasurable).measurable
  have htemp : Measurable fun x => temp (f x) := by
    refine (hmass.const_mul 3).inv.mul ?_
    exact (StronglyMeasurable.integral_prod_right' (ν := volume)
      (f := fun p : V × V => f p.1 p.2 * ‖p.2 - mean (f p.1)‖ ^ 2)
      (hf.meas.mul ((measurable_snd.sub (hmean.comp measurable_fst)).norm.pow_const 2)
        ).stronglyMeasurable).measurable
  refine ⟨?_, fun x v => ?_⟩
  · have h1 : Measurable fun p : V × V => mass (f p.1) := hmass.comp measurable_fst
    have h2 : Measurable fun p : V × V => mean (f p.1) := hmean.comp measurable_fst
    have h3 : Measurable fun p : V × V => temp (f p.1) := htemp.comp measurable_fst
    unfold Function.uncurry Split.relax maxwellian
    fun_prop
  · have hm : 0 ≤ mass (f x) := integral_nonneg fun w => hf.nonneg x w
    simp only [Split.relax, maxwellian]
    positivity

/-! ### The theorem -/

/-- **No ordered functional comparable to the supremum decreases under both parts of the split
equation.** `N` is only assumed to be defined on densities, with values in `[0, ∞]`. The lower
bound is asked only for functions that are at least `H` on a nonempty open set, so `N` may be
comparable to the essential supremum. -/
theorem no_split_monotone_functional (N : Density → ℝ≥0∞) {c C : ℝ≥0∞} (hc : c ≠ 0) (hC : C ≠ ∞)
    (lower : ∀ f, IsDensity f → ∀ H : ℝ, (∃ U : Set (V × V), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, H ≤ f p.1 p.2) → c * ENNReal.ofReal H ≤ N f)
    (upper : ∀ f, IsDensity f → (∀ x v, f x v ≤ 1) → N f ≤ C)
    (mono : ∀ f g, IsDensity f → IsDensity g → (∀ x v, f x v ≤ g x v) → N f ≤ N g)
    (htransport : ∀ f, IsDensity f → ∀ τ, 0 ≤ τ → N (transport τ f) ≤ N f)
    (hrelax : ∀ f, IsDensity f → N (relax f) ≤ N f) : False := by
  have chain : ∀ n : ℕ, ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ N (box (2 ^ n) s r) ≤ C := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, 1, one_pos, one_pos, upper _ (isDensity_box (by norm_num)) fun x v => ?_⟩
      simp only [box]; split_ifs <;> norm_num
    | succ n ih =>
      obtain ⟨s, r, hs, hr, h⟩ := ih
      have hb : IsDensity (box (2 ^ n) s r) := isDensity_box (by positivity)
      refine ⟨s / 10, r / 20, by positivity, by positivity, ?_⟩
      have hstage := box_stage (H := 2 ^ n) (by positivity) hs hr
      rw [← pow_succ'] at hstage
      calc N (box (2 ^ (n + 1)) (s / 10) (r / 20))
          ≤ N (relax (transport (2 * s / r) (box (2 ^ n) s r))) :=
            mono _ _ (isDensity_box (by positivity)) (hb.transport _).relax hstage
        _ ≤ N (transport (2 * s / r) (box (2 ^ n) s r)) := hrelax _ (hb.transport _)
        _ ≤ N (box (2 ^ n) s r) := htransport _ hb _ (by positivity)
        _ ≤ C := h
  have bound : ∀ n : ℕ, c * 2 ^ n ≤ C := by
    intro n
    obtain ⟨s, r, hs, hr, h⟩ := chain n
    refine le_trans ?_ h
    have h1 := lower (box (2 ^ n) s r) (isDensity_box (by positivity)) (2 ^ n)
      ⟨{p | (∀ i, |p.1 i| < s) ∧ ∀ i, |p.2 i| < r}, ?_, ⟨(0, 0), by simp [hs, hr]⟩, ?_⟩
    · simpa [ENNReal.ofReal_pow] using h1
    · have h3 : {p : V × V | (∀ i, |p.1 i| < s) ∧ ∀ i, |p.2 i| < r} =
          (⋂ i, {p : V × V | |p.1 i| < s}) ∩ ⋂ i, {p : V × V | |p.2 i| < r} := by
        ext p; simp
      rw [h3]
      exact (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const)
    · intro p hp
      simp only [box]
      split_ifs with h2
      · exact le_rfl
      · exact absurd hp h2
  have hlim : Tendsto (fun n : ℕ => c * (2 : ℝ≥0∞) ^ n) atTop (𝓝 ∞) := by
    have := ENNReal.Tendsto.const_mul (a := c)
      (ENNReal.tendsto_pow_atTop_nhds_top_iff.2 (by norm_num : (1 : ℝ≥0∞) < 2)) (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top hc] at this
  exact hC (top_le_iff.1 (le_of_tendsto' hlim bound))

end TruthMines.LandauCoulomb.Split
