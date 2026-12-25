module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.AngularGaussianModes.RadialMoments

/-!
# Meridian Analysis: Equations (1)–(3) and Strict Sign-Change Classification

This module analyzes the unnormalized ESAG meridian profile
`meridianProfile d α a t = J_{d-1}(t, a) = ∫_{r > 0} r^{d-1} exp(-(a + (1 - a) t^2) r^2 / 2 + α t r) dr`:

* `hasDerivAt_radialIntegral_comp`: unified differentiation under the integral sign for smooth
  curves `(D(x), b(x))` with `D(x) > 0`;
* **Equation (1)** (`hasDerivAt_meridianIntegral`, `hasDerivAt_meridianProfile`):
  `F_a'(t) = α J_d(t, a) - (1 - a) t J_{d+1}(t, a)` for all `t` with `a + (1 - a) t^2 > 0`;
* **Equation (2)** (`meridianProfile_deriv_one`, `meridianProfile_deriv_neg_one`):
  `F_a'(1) = d M_{d-1}(α) (a H_d(α) - 1)` and `F_a'(-1) = d M_{d-1}(-α) (1 - a H_d(-α))`;
* **Equation (3)** (`strictMonoOn_meridianRatio`): the rescaled ratio
  `m_σ(v) = v J_{d+1}(σ v, a) / J_d(σ v, a)` is strictly increasing on `(0, 1]` (proved via a
  single-variable Chebyshev identity for `Cov(Z, Z^2) > 0`) and tends to `0` as `v → 0⁺`;
* Complete monotonicity and unimodality classification of `meridianProfile d α a` on `[-1, 1]`
  for both northern (`0 < a ≤ 1`) and southern (`1 ≤ a`) envelopes, including the equality cases
  `a = 1 / H_d(±α)`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace TruthMines.Results.AngularGaussianModes

/-! ### Unified parametric differentiation under the radial integral -/

/-- Precision `a + (1 - a) t^2` stays strictly positive for `a > 0` and `t ∈ [-1, 1]`. -/
lemma meridianPrecision_pos {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < a + (1 - a) * t ^ 2 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have h1 : 0 ≤ 1 - t ^ 2 := by linarith
  have h2 : a + (1 - a) * t ^ 2 = a * (1 - t ^ 2) + t ^ 2 := by ring
  rw [h2]
  rcases eq_or_lt_of_le (sq_nonneg t) with ht0 | htpos
  · have : t ^ 2 = 0 := ht0.symm
    rw [this]; linarith
  · nlinarith

/-- Unified differentiation under the integral sign for `x ↦ radialIntegral j (D x) (b x)` along
curves with continuous derivatives near `x₀` and `0 < D x₀`. -/
lemma hasDerivAt_radialIntegral_comp (j : ℕ) {D D' b b' : ℝ → ℝ} {x₀ : ℝ}
    (hD0 : 0 < D x₀)
    (hD_deriv : ∀ᶠ x in 𝓝 x₀, HasDerivAt D (D' x) x)
    (hb_deriv : ∀ᶠ x in 𝓝 x₀, HasDerivAt b (b' x) x)
    (hD'_cont : ContinuousAt D' x₀)
    (hb'_cont : ContinuousAt b' x₀) :
    HasDerivAt (fun x ↦ radialIntegral j (D x) (b x))
      (b' x₀ * radialIntegral (j + 1) (D x₀) (b x₀) -
       (D' x₀ / 2) * radialIntegral (j + 2) (D x₀) (b x₀)) x₀ := by
  have hD_cont : ContinuousAt D x₀ := hD_deriv.self_of_nhds.continuousAt
  have hb_cont : ContinuousAt b x₀ := hb_deriv.self_of_nhds.continuousAt
  -- Pick a neighborhood `s ∈ 𝓝 x₀` on which `D ≥ D x₀ / 2`, `b ≤ b x₀ + 1`, `|D'| ≤ |D' x₀| + 1`,
  -- `|b'| ≤ |b' x₀| + 1`, and both derivatives exist.
  have hD_low : ∀ᶠ x in 𝓝 x₀, D x₀ / 2 ≤ D x :=
    hD_cont.eventually (Ici_mem_nhds (by linarith))
  have hb_up : ∀ᶠ x in 𝓝 x₀, b x ≤ b x₀ + 1 :=
    hb_cont.eventually (Iic_mem_nhds (by linarith))
  have hD'_bd : ∀ᶠ x in 𝓝 x₀, |D' x| ≤ |D' x₀| + 1 :=
    (continuous_abs.continuousAt.comp hD'_cont).eventually
      (Iic_mem_nhds (show |D' x₀| < |D' x₀| + 1 by linarith))
  have hb'_bd : ∀ᶠ x in 𝓝 x₀, |b' x| ≤ |b' x₀| + 1 :=
    (continuous_abs.continuousAt.comp hb'_cont).eventually
      (Iic_mem_nhds (show |b' x₀| < |b' x₀| + 1 by linarith))
  let s : Set ℝ :=
    {x | HasDerivAt D (D' x) x ∧ HasDerivAt b (b' x) x ∧
      D x₀ / 2 ≤ D x ∧ b x ≤ b x₀ + 1 ∧ |D' x| ≤ |D' x₀| + 1 ∧ |b' x| ≤ |b' x₀| + 1}
  have hs : s ∈ 𝓝 x₀ :=
    hD_deriv.and (hb_deriv.and (hD_low.and (hb_up.and (hD'_bd.and hb'_bd))))
  let F : ℝ → ℝ → ℝ := fun x r ↦ r ^ j * Real.exp (-D x * r ^ 2 / 2 + b x * r)
  let F' : ℝ → ℝ → ℝ := fun x r ↦
    b' x * (r ^ (j + 1) * Real.exp (-D x * r ^ 2 / 2 + b x * r)) -
      (D' x / 2) * (r ^ (j + 2) * Real.exp (-D x * r ^ 2 / 2 + b x * r))
  let D₀ : ℝ := D x₀ / 2
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; linarith
  let B : ℝ := b x₀ + 1
  let C1 : ℝ := (Nat.factorial (j + 1) : ℝ) * Real.exp ((B + 2) ^ 2 / (2 * D₀))
  let C2 : ℝ := (Nat.factorial (j + 2) : ℝ) * Real.exp ((B + 2) ^ 2 / (2 * D₀))
  let Ctot : ℝ := (|b' x₀| + 1) * C1 + ((|D' x₀| + 1) / 2) * C2
  let bound : ℝ → ℝ := fun r ↦ Ctot * Real.exp (-r)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_exp_neg_Ioi_zero.const_mul Ctot
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun x ↦ by
      have hcont : Continuous (F x) := by dsimp only [F]; fun_prop
      exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F x₀) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_radialIntegrand j hD0 (b x₀)
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous (F' x₀) := by dsimp only [F']; fun_prop
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ x ∈ s, ‖F' x r‖ ≤ bound r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr x hx
    have hr0 : 0 ≤ r := le_of_lt hr
    rcases hx with ⟨_, _, hxD, hxb, hxD', hxb'⟩
    have h1 := radialIntegrand_le_dom (j := j + 1) hD₀_pos hxD hxb hr0
    have h2 := radialIntegrand_le_dom (j := j + 2) hD₀_pos hxD hxb hr0
    have hnn1 : 0 ≤ r ^ (j + 1) * Real.exp (-D x * r ^ 2 / 2 + b x * r) :=
      mul_nonneg (pow_nonneg hr0 _) (le_of_lt (Real.exp_pos _))
    have hnn2 : 0 ≤ r ^ (j + 2) * Real.exp (-D x * r ^ 2 / 2 + b x * r) :=
      mul_nonneg (pow_nonneg hr0 _) (le_of_lt (Real.exp_pos _))
    rw [Real.norm_eq_abs]
    calc |F' x r|
        ≤ |b' x * (r ^ (j + 1) * Real.exp (-D x * r ^ 2 / 2 + b x * r))| +
          |(D' x / 2) * (r ^ (j + 2) * Real.exp (-D x * r ^ 2 / 2 + b x * r))| := abs_sub _ _
      _ = |b' x| * (r ^ (j + 1) * Real.exp (-D x * r ^ 2 / 2 + b x * r)) +
          (|D' x| / 2) * (r ^ (j + 2) * Real.exp (-D x * r ^ 2 / 2 + b x * r)) := by
          rw [abs_mul (b' x), abs_mul (D' x / 2), abs_of_nonneg hnn1, abs_of_nonneg hnn2, abs_div,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (|b' x₀| + 1) * (C1 * Real.exp (-r)) + ((|D' x₀| + 1) / 2) * (C2 * Real.exp (-r)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hxb' h1 hnn1 (by positivity)
          · exact mul_le_mul (by linarith) h2 hnn2 (by positivity)
      _ = bound r := by dsimp only [bound, Ctot]; ring
  have h_diff : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ x ∈ s, HasDerivAt (F · r) (F' x r) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _ x hx
    rcases hx with ⟨hxD, hxb, _, _, _, _⟩
    have harg : HasDerivAt (fun y ↦ -D y * r ^ 2 / 2 + b y * r)
        (-D' x * r ^ 2 / 2 + b' x * r) x := by
      have h1 : HasDerivAt (fun y ↦ -D y * r ^ 2 / 2) (-D' x * r ^ 2 / 2) x :=
        ((hxD.neg).mul_const (r ^ 2)).div_const 2
      have h2 : HasDerivAt (fun y ↦ b y * r) (b' x * r) x := hxb.mul_const r
      exact h1.add h2
    have hexp := harg.exp
    convert hexp.const_mul (r ^ j) using 1
    dsimp only [F']
    have hp1 : r ^ (j + 1) = r ^ j * r := pow_succ r j
    have hp2 : r ^ (j + 2) = r ^ j * r ^ 2 := by rw [pow_add]
    rw [hp1, hp2]
    ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hint1 := integrableOn_radialIntegrand (j + 1) hD0 (b x₀)
  have hint2 := integrableOn_radialIntegrand (j + 2) hD0 (b x₀)
  have hsplit : (∫ r in Set.Ioi (0 : ℝ), F' x₀ r) =
      b' x₀ * radialIntegral (j + 1) (D x₀) (b x₀) -
        (D' x₀ / 2) * radialIntegral (j + 2) (D x₀) (b x₀) := by
    dsimp only [F']
    rw [integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  rwa [hsplit] at hres

/-! ### Equations (1) and (2) for `meridianIntegral` and `meridianProfile` -/

/-- **Equation (1)** (general order `j`): derivative of `t ↦ J_j(t, a)`. -/
theorem hasDerivAt_meridianIntegral (j : ℕ) (α : ℝ) {a t : ℝ} (hpos : 0 < a + (1 - a) * t ^ 2) :
    HasDerivAt (fun s ↦ meridianIntegral j α a s)
      (α * meridianIntegral (j + 1) α a t - (1 - a) * t * meridianIntegral (j + 2) α a t) t := by
  have hD : ∀ x : ℝ, HasDerivAt (fun s ↦ a + (1 - a) * s ^ 2) (2 * (1 - a) * x) x := by
    intro x
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert (hsq.const_mul (1 - a)).const_add a using 1
    ring
  have hb : ∀ x : ℝ, HasDerivAt (fun s ↦ α * s) α x := by
    intro x
    simpa using (hasDerivAt_id x).const_mul α
  have h := hasDerivAt_radialIntegral_comp j
    (D := fun s ↦ a + (1 - a) * s ^ 2) (D' := fun s ↦ 2 * (1 - a) * s)
    (b := fun s ↦ α * s) (b' := fun _ ↦ α) hpos
    (Eventually.of_forall hD) (Eventually.of_forall hb)
    (by fun_prop) continuousAt_const
  have heq : α * meridianIntegral (j + 1) α a t - (1 - a) * t * meridianIntegral (j + 2) α a t =
      α * radialIntegral (j + 1) (a + (1 - a) * t ^ 2) (α * t) -
        2 * (1 - a) * t / 2 * radialIntegral (j + 2) (a + (1 - a) * t ^ 2) (α * t) := by
    unfold meridianIntegral
    ring
  rw [heq]
  exact h

/-- **Equation (1)**: derivative of `meridianProfile d α a` at every `t` with `a + (1 - a) t^2 > 0`. -/
theorem hasDerivAt_meridianProfile {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {a t : ℝ}
    (hpos : 0 < a + (1 - a) * t ^ 2) :
    HasDerivAt (fun s ↦ meridianProfile d α a s)
      (α * meridianIntegral d α a t - (1 - a) * t * meridianIntegral (d + 1) α a t) t := by
  have h := hasDerivAt_meridianIntegral (d - 1) α hpos
  have hd1 : d - 1 + 1 = d := by omega
  have hd2 : d - 1 + 2 = d + 1 := by omega
  rw [hd1, hd2] at h
  exact h

lemma meridianIntegral_one (j : ℕ) (α a : ℝ) :
    meridianIntegral j α a 1 = radialMoment j α := by
  unfold meridianIntegral
  rw [radialMoment_eq_radialIntegral]
  congr 1 <;> ring

lemma meridianIntegral_neg_one (j : ℕ) (α a : ℝ) :
    meridianIntegral j α a (-1) = radialMoment j (-α) := by
  unfold meridianIntegral
  rw [radialMoment_eq_radialIntegral]
  congr 1 <;> ring

lemma meridianProfile_one (d : ℕ) (α a : ℝ) :
    meridianProfile d α a 1 = radialMoment (d - 1) α :=
  meridianIntegral_one (d - 1) α a

lemma meridianProfile_neg_one (d : ℕ) (α a : ℝ) :
    meridianProfile d α a (-1) = radialMoment (d - 1) (-α) :=
  meridianIntegral_neg_one (d - 1) α a

/-- **Equation (2)** at the north pole `t = 1`: `F_a'(1) = d M_{d-1}(α) (a H_d(α) - 1)`. -/
theorem meridianProfile_deriv_one {d : ℕ} (hd : 2 ≤ d) (α a : ℝ) :
    α * meridianIntegral d α a 1 - (1 - a) * 1 * meridianIntegral (d + 1) α a 1 =
      (d : ℝ) * radialMoment (d - 1) α * (a * criticalThreshold d α - 1) := by
  rw [meridianIntegral_one, meridianIntegral_one]
  have hrec := radialMoment_recurrence (by omega : 1 ≤ d) α
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < radialMoment (d - 1) α := radialMoment_pos (d - 1) α
  have hden : (d : ℝ) * radialMoment (d - 1) α ≠ 0 := ne_of_gt (mul_pos hd_pos hm_pos)
  unfold criticalThreshold
  have hmul : (d : ℝ) * radialMoment (d - 1) α * (a * (radialMoment (d + 1) α / ((d : ℝ) * radialMoment (d - 1) α))) =
      a * radialMoment (d + 1) α := by
    calc (d : ℝ) * radialMoment (d - 1) α * (a * (radialMoment (d + 1) α / ((d : ℝ) * radialMoment (d - 1) α)))
        = a * (radialMoment (d + 1) α / ((d : ℝ) * radialMoment (d - 1) α) * ((d : ℝ) * radialMoment (d - 1) α)) := by ring
      _ = a * radialMoment (d + 1) α := by rw [div_mul_cancel₀ _ hden]
  linarith

/-- **Equation (2)** at the south pole `t = -1`: `F_a'(-1) = d M_{d-1}(-α) (1 - a H_d(-α))`. -/
theorem meridianProfile_deriv_neg_one {d : ℕ} (hd : 2 ≤ d) (α a : ℝ) :
    α * meridianIntegral d α a (-1) - (1 - a) * (-1) * meridianIntegral (d + 1) α a (-1) =
      (d : ℝ) * radialMoment (d - 1) (-α) * (1 - a * criticalThreshold d (-α)) := by
  rw [meridianIntegral_neg_one, meridianIntegral_neg_one]
  have hrec := radialMoment_recurrence (by omega : 1 ≤ d) (-α)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < radialMoment (d - 1) (-α) := radialMoment_pos (d - 1) (-α)
  have hden : (d : ℝ) * radialMoment (d - 1) (-α) ≠ 0 := ne_of_gt (mul_pos hd_pos hm_pos)
  unfold criticalThreshold
  have hmul : (d : ℝ) * radialMoment (d - 1) (-α) * (a * (radialMoment (d + 1) (-α) / ((d : ℝ) * radialMoment (d - 1) (-α)))) =
      a * radialMoment (d + 1) (-α) := by
    calc (d : ℝ) * radialMoment (d - 1) (-α) * (a * (radialMoment (d + 1) (-α) / ((d : ℝ) * radialMoment (d - 1) (-α))))
        = a * (radialMoment (d + 1) (-α) / ((d : ℝ) * radialMoment (d - 1) (-α)) * ((d : ℝ) * radialMoment (d - 1) (-α))) := by ring
      _ = a * radialMoment (d + 1) (-α) := by rw [div_mul_cancel₀ _ hden]
  linarith

/-! ### Rescaled ratio `m_σ(v)`, Chebyshev covariance positivity, and Equation (3) -/

/-- The ratio `m_σ(v) = v * J_{d+1}(σ v, a) / J_d(σ v, a)`. -/
noncomputable def meridianRatio (d : ℕ) (α a σ v : ℝ) : ℝ :=
  v * meridianIntegral (d + 1) α a (σ * v) / meridianIntegral d α a (σ * v)

/-- Change of variables `x = v * r` (`v > 0`, `σ^2 = 1`):
`J_k(σ v, a) = (v ^ (k + 1))⁻¹ * radialIntegral k (a / v^2 + (1 - a)) (σ * α)`. -/
lemma meridianIntegral_rescale (k : ℕ) (α a : ℝ) {σ v : ℝ} (hσ : σ ^ 2 = 1) (hv : 0 < v) :
    meridianIntegral k α a (σ * v) =
      (v ^ (k + 1))⁻¹ * radialIntegral k (a / v ^ 2 + (1 - a)) (σ * α) := by
  let g : ℝ → ℝ := fun x ↦ x ^ k * Real.exp (-(a / v ^ 2 + (1 - a)) * x ^ 2 / 2 + (σ * α) * x)
  have hcomp := integral_comp_mul_left_Ioi g 0 hv
  rw [mul_zero, smul_eq_mul] at hcomp
  have hg_eq : ∀ r : ℝ, g (v * r) =
      v ^ k * (r ^ k * Real.exp (-(a + (1 - a) * (σ * v) ^ 2) * r ^ 2 / 2 + α * (σ * v) * r)) := by
    intro r
    dsimp only [g]
    rw [mul_pow, mul_assoc]
    congr 3
    have hvne : v ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hv)
    have h1 : (a / v ^ 2 + (1 - a)) * (v * r) ^ 2 = (a + (1 - a) * (σ * v) ^ 2) * r ^ 2 := by
      calc (a / v ^ 2 + (1 - a)) * (v * r) ^ 2
          = (a / v ^ 2 * v ^ 2 + (1 - a) * v ^ 2) * r ^ 2 := by ring
        _ = (a + (1 - a) * (1 * v ^ 2)) * r ^ 2 := by rw [div_mul_cancel₀ _ hvne, one_mul]
        _ = (a + (1 - a) * (σ ^ 2 * v ^ 2)) * r ^ 2 := by rw [hσ]
        _ = (a + (1 - a) * (σ * v) ^ 2) * r ^ 2 := by ring
    linarith
  have hint_eq : (∫ r in Set.Ioi (0 : ℝ), g (v * r)) = v ^ k * meridianIntegral k α a (σ * v) := by
    simp_rw [hg_eq]
    rw [integral_const_mul]
    rfl
  rw [hint_eq] at hcomp
  have hvk : v ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hv)
  have hmul : v ^ k * meridianIntegral k α a (σ * v) =
      v⁻¹ * radialIntegral k (a / v ^ 2 + (1 - a)) (σ * α) := hcomp
  calc meridianIntegral k α a (σ * v)
      = (v ^ k)⁻¹ * (v ^ k * meridianIntegral k α a (σ * v)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hvk, one_mul]
    _ = (v ^ k)⁻¹ * (v⁻¹ * radialIntegral k (a / v ^ 2 + (1 - a)) (σ * α)) := by rw [hmul]
    _ = (v ^ (k + 1))⁻¹ * radialIntegral k (a / v ^ 2 + (1 - a)) (σ * α) := by
        rw [← mul_assoc, ← mul_inv, ← pow_succ v k]

lemma meridianRatio_eq_rescaled (d : ℕ) (α a : ℝ) {σ v : ℝ} (hσ : σ ^ 2 = 1) (hv : 0 < v) :
    meridianRatio d α a σ v =
      radialIntegral (d + 1) (a / v ^ 2 + (1 - a)) (σ * α) /
        radialIntegral d (a / v ^ 2 + (1 - a)) (σ * α) := by
  unfold meridianRatio
  rw [meridianIntegral_rescale (d + 1) α a hσ hv, meridianIntegral_rescale d α a hσ hv]
  have hvne : v ≠ 0 := ne_of_gt hv
  have hvd : (v ^ (d + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero (d + 1) hvne)
  have hcancel : v * (v ^ (d + 2))⁻¹ = (v ^ (d + 1))⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc]
    have : v * (v ^ (d + 1))⁻¹ * v⁻¹ = (v * v⁻¹) * (v ^ (d + 1))⁻¹ := by ring
    rw [this, mul_inv_cancel₀ hvne, one_mul]
  rw [← mul_assoc, hcancel, mul_div_mul_left _ _ hvd]

/-- Strict positivity of `Cov(Z, Z^2)` under the `r^d`-weighted Gaussian law on `(0, ∞)`, proved
via the single-variable identity `∫ (x - μ)^2 (x + μ) w(x) dx = K_{d+3} - μ K_{d+2}`. -/
lemma radialIntegral_cov_pos (d : ℕ) {D : ℝ} (hD : 0 < D) (b : ℝ) :
    0 < radialIntegral (d + 3) D b * radialIntegral d D b -
        radialIntegral (d + 2) D b * radialIntegral (d + 1) D b := by
  have hKd_pos : 0 < radialIntegral d D b := radialIntegral_pos d hD b
  let μ : ℝ := radialIntegral (d + 1) D b / radialIntegral d D b
  have hμ_pos : 0 < μ := div_pos (radialIntegral_pos (d + 1) hD b) hKd_pos
  have hμ_eq : radialIntegral (d + 1) D b - μ * radialIntegral d D b = 0 := by
    dsimp only [μ]
    rw [div_mul_cancel₀ _ (ne_of_gt hKd_pos), sub_self]
  let w : ℝ → ℝ := fun x ↦ x ^ d * Real.exp (-D * x ^ 2 / 2 + b * x)
  let h : ℝ → ℝ := fun x ↦ (x - μ) ^ 2 * (x + μ) * w x
  have h0 := integrableOn_radialIntegrand d hD b
  have h1 := integrableOn_radialIntegrand (d + 1) hD b
  have h2 := integrableOn_radialIntegrand (d + 2) hD b
  have h3 := integrableOn_radialIntegrand (d + 3) hD b
  have hdecomp : ∀ x : ℝ, h x =
      (x ^ (d + 3) * Real.exp (-D * x ^ 2 / 2 + b * x) -
        μ * (x ^ (d + 2) * Real.exp (-D * x ^ 2 / 2 + b * x))) -
      (μ ^ 2 * (x ^ (d + 1) * Real.exp (-D * x ^ 2 / 2 + b * x)) -
        μ ^ 3 * (x ^ d * Real.exp (-D * x ^ 2 / 2 + b * x))) := by
    intro x
    dsimp only [h, w]
    have hp1 : x ^ (d + 1) = x ^ d * x := pow_succ x d
    have hp2 : x ^ (d + 2) = x ^ d * x ^ 2 := by rw [pow_add]
    have hp3 : x ^ (d + 3) = x ^ d * x ^ 3 := by rw [pow_add]
    rw [hp1, hp2, hp3]
    ring
  have hh_int : IntegrableOn h (Set.Ioi 0) := by
    have hRHS : IntegrableOn (fun x ↦
        (x ^ (d + 3) * Real.exp (-D * x ^ 2 / 2 + b * x) -
          μ * (x ^ (d + 2) * Real.exp (-D * x ^ 2 / 2 + b * x))) -
        (μ ^ 2 * (x ^ (d + 1) * Real.exp (-D * x ^ 2 / 2 + b * x)) -
          μ ^ 3 * (x ^ d * Real.exp (-D * x ^ 2 / 2 + b * x)))) (Set.Ioi 0) :=
      (h3.sub (h2.const_mul μ)).sub ((h1.const_mul (μ ^ 2)).sub (h0.const_mul (μ ^ 3)))
    exact hRHS.congr_fun (fun x _ ↦ (hdecomp x).symm) measurableSet_Ioi
  have hh_val : (∫ x in Set.Ioi (0 : ℝ), h x) =
      radialIntegral (d + 3) D b - μ * radialIntegral (d + 2) D b := by
    have heq : (∫ x in Set.Ioi (0 : ℝ), h x) =
        (radialIntegral (d + 3) D b - μ * radialIntegral (d + 2) D b) -
        (μ ^ 2 * radialIntegral (d + 1) D b - μ ^ 3 * radialIntegral d D b) := by
      have ha_int : IntegrableOn (fun x ↦
          x ^ (d + 3) * Real.exp (-D * x ^ 2 / 2 + b * x) -
            μ * (x ^ (d + 2) * Real.exp (-D * x ^ 2 / 2 + b * x))) (Set.Ioi 0) :=
        h3.sub (h2.const_mul μ)
      have hb_int : IntegrableOn (fun x ↦
          μ ^ 2 * (x ^ (d + 1) * Real.exp (-D * x ^ 2 / 2 + b * x)) -
            μ ^ 3 * (x ^ d * Real.exp (-D * x ^ 2 / 2 + b * x))) (Set.Ioi 0) :=
        (h1.const_mul (μ ^ 2)).sub (h0.const_mul (μ ^ 3))
      simp_rw [hdecomp]
      rw [integral_sub ha_int hb_int,
        integral_sub h3 (h2.const_mul μ),
        integral_sub (h1.const_mul (μ ^ 2)) (h0.const_mul (μ ^ 3)),
        integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    rw [heq]
    have hzero : μ ^ 2 * radialIntegral (d + 1) D b - μ ^ 3 * radialIntegral d D b = 0 := by
      calc μ ^ 2 * radialIntegral (d + 1) D b - μ ^ 3 * radialIntegral d D b
          = μ ^ 2 * (radialIntegral (d + 1) D b - μ * radialIntegral d D b) := by ring
        _ = 0 := by rw [hμ_eq, mul_zero]
    linarith
  have hh_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), h x := by
    refine setIntegral_Ioi_pos_of_lower_bound hh_int ?_
      (a := μ + 1) (b := μ + 2)
      (c := Real.exp (-D * (μ + 2) ^ 2 / 2 - |b| * (μ + 2)))
      (by linarith) (by linarith) (Real.exp_pos _) ?_
    · intro x hx
      dsimp only [h, w]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hx.out]))
        (mul_nonneg (pow_nonneg (le_of_lt hx.out) d) (le_of_lt (Real.exp_pos _)))
    · intro x hx
      have hx1 : μ + 1 ≤ x := le_of_lt hx.1
      have hx2 : x ≤ μ + 2 := le_of_lt hx.2
      have hge1 : (1 : ℝ) ≤ (x - μ) ^ 2 * (x + μ) * x ^ d := by
        have ha : (1 : ℝ) ≤ (x - μ) ^ 2 := by nlinarith
        have hb' : (1 : ℝ) ≤ x + μ := by linarith
        have hc' : (1 : ℝ) ≤ x ^ d := one_le_pow₀ (by linarith)
        nlinarith [mul_le_mul ha hb' (by norm_num) (sq_nonneg _)]
      have harg : -D * (μ + 2) ^ 2 / 2 - |b| * (μ + 2) ≤ -D * x ^ 2 / 2 + b * x := by
        have hx2sq : x ^ 2 ≤ (μ + 2) ^ 2 := by nlinarith
        have hbx : -(|b| * (μ + 2)) ≤ b * x := by
          have h1 : -(|b| * x) ≤ b * x := by nlinarith [neg_abs_le b]
          have h2 : |b| * x ≤ |b| * (μ + 2) := by nlinarith [abs_nonneg b]
          linarith
        nlinarith
      dsimp only [h, w]
      calc Real.exp (-D * (μ + 2) ^ 2 / 2 - |b| * (μ + 2))
          = 1 * Real.exp (-D * (μ + 2) ^ 2 / 2 - |b| * (μ + 2)) := (one_mul _).symm
        _ ≤ ((x - μ) ^ 2 * (x + μ) * x ^ d) * Real.exp (-D * x ^ 2 / 2 + b * x) :=
            mul_le_mul hge1 (Real.exp_le_exp.mpr harg) (le_of_lt (Real.exp_pos _)) (by linarith)
        _ = (x - μ) ^ 2 * (x + μ) * (x ^ d * Real.exp (-D * x ^ 2 / 2 + b * x)) := by ring
  rw [hh_val] at hh_pos
  have hmul := mul_pos hh_pos hKd_pos
  have hsimp : (radialIntegral (d + 3) D b - μ * radialIntegral (d + 2) D b) * radialIntegral d D b =
      radialIntegral (d + 3) D b * radialIntegral d D b -
        radialIntegral (d + 2) D b * radialIntegral (d + 1) D b := by
    dsimp only [μ]
    calc (radialIntegral (d + 3) D b - radialIntegral (d + 1) D b / radialIntegral d D b * radialIntegral (d + 2) D b) *
            radialIntegral d D b
        = radialIntegral (d + 3) D b * radialIntegral d D b -
          radialIntegral (d + 2) D b * (radialIntegral (d + 1) D b / radialIntegral d D b * radialIntegral d D b) := by ring
      _ = radialIntegral (d + 3) D b * radialIntegral d D b -
          radialIntegral (d + 2) D b * radialIntegral (d + 1) D b := by
          rw [div_mul_cancel₀ _ (ne_of_gt hKd_pos)]
  linarith

/-- **Equation (3)**: for `a > 0` and `σ ∈ {-1, 1}`, the ratio `v ↦ meridianRatio d α a σ v`
has strictly positive derivative on `(0, 1]`, hence is strictly increasing on `(0, 1]`. -/
theorem hasDerivAt_meridianRatio_pos (d : ℕ) (α : ℝ) {a σ v : ℝ}
    (ha : 0 < a) (hσ : σ ^ 2 = 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ r > 0, HasDerivAt (meridianRatio d α a σ) r v := by
  have hv_pos : 0 < v := hv.1
  have hv_le : v ≤ 1 := hv.2
  have hD_pos : 0 < a / v ^ 2 + (1 - a) := by
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
    have hnum : 0 < a + (1 - a) * v ^ 2 :=
      meridianPrecision_pos ha ⟨by linarith, hv_le⟩
    have heq : a / v ^ 2 + (1 - a) = (a + (1 - a) * v ^ 2) / v ^ 2 := by
      rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hv2_pos)]
    rw [heq]
    exact div_pos hnum hv2_pos
  have hD_deriv : ∀ᶠ x in 𝓝 v, HasDerivAt (fun s ↦ a / s ^ 2 + (1 - a)) (-2 * a / x ^ 3) x := by
    filter_upwards [Ioi_mem_nhds hv_pos] with x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have hinv : HasDerivAt (fun s : ℝ ↦ s ^ (-2 : ℤ)) ((-2 : ℤ) * x ^ (-3 : ℤ)) x := by
      simpa using hasDerivAt_zpow (-2 : ℤ) x (Or.inl hxne)
    have hdiv_eq : (fun s : ℝ ↦ a / s ^ 2 + (1 - a)) = fun s ↦ a * s ^ (-2 : ℤ) + (1 - a) := by
      funext s
      rw [div_eq_mul_inv, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    rw [hdiv_eq]
    convert (hinv.const_mul a).add_const (1 - a) using 1
    rw [Int.cast_neg, Int.cast_ofNat, zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
    ring
  have hD'_cont : ContinuousAt (fun x : ℝ ↦ -2 * a / x ^ 3) v := by
    have hne : v ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hv_pos)
    exact continuousAt_const.div (continuousAt_id.pow 3) hne
  have hb_deriv : ∀ᶠ x in 𝓝 v, HasDerivAt (fun _ : ℝ ↦ σ * α) 0 x :=
    Eventually.of_forall fun x ↦ hasDerivAt_const x (σ * α)
  have hK : ∀ k : ℕ, HasDerivAt (fun s ↦ radialIntegral k (a / s ^ 2 + (1 - a)) (σ * α))
      ((a / v ^ 3) * radialIntegral (k + 2) (a / v ^ 2 + (1 - a)) (σ * α)) v := by
    intro k
    have h := hasDerivAt_radialIntegral_comp k
      (D := fun s ↦ a / s ^ 2 + (1 - a)) (D' := fun s ↦ -2 * a / s ^ 3)
      (b := fun _ ↦ σ * α) (b' := fun _ ↦ 0)
      hD_pos hD_deriv hb_deriv hD'_cont continuousAt_const
    convert h using 1
    ring
  let D := a / v ^ 2 + (1 - a)
  have hKd_pos : 0 < radialIntegral d D (σ * α) := radialIntegral_pos d hD_pos (σ * α)
  have hquot := (hK (d + 1)).div (hK d) (ne_of_gt hKd_pos)
  have hev : meridianRatio d α a σ =ᶠ[𝓝 v]
      fun s ↦ radialIntegral (d + 1) (a / s ^ 2 + (1 - a)) (σ * α) /
        radialIntegral d (a / s ^ 2 + (1 - a)) (σ * α) := by
    filter_upwards [Ioi_mem_nhds hv_pos] with s hs
    exact meridianRatio_eq_rescaled d α a hσ hs
  have hderiv := hquot.congr_of_eventuallyEq hev
  let r : ℝ := (a / v ^ 3) *
    (radialIntegral (d + 3) D (σ * α) * radialIntegral d D (σ * α) -
      radialIntegral (d + 2) D (σ * α) * radialIntegral (d + 1) D (σ * α)) /
    (radialIntegral d D (σ * α)) ^ 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact div_pos (mul_pos (div_pos ha (pow_pos hv_pos 3)) (radialIntegral_cov_pos d hD_pos (σ * α)))
      (sq_pos_of_pos hKd_pos)
  refine ⟨r, hr_pos, ?_⟩
  convert hderiv using 1
  dsimp only [r, D]
  ring

theorem strictMonoOn_meridianRatio (d : ℕ) (α : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : σ ^ 2 = 1) :
    StrictMonoOn (meridianRatio d α a σ) (Set.Ioc 0 1) := by
  have hcont : ContinuousOn (meridianRatio d α a σ) (Set.Ioc 0 1) := fun v hv ↦ by
    obtain ⟨_, _, hdv⟩ := hasDerivAt_meridianRatio_pos d α ha hσ hv
    exact hdv.continuousAt.continuousWithinAt
  have hderiv_pos : ∀ v ∈ interior (Set.Ioc (0 : ℝ) 1), 0 < deriv (meridianRatio d α a σ) v := by
    intro v hv
    have hv' : v ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hv
    obtain ⟨r, hr_pos, hdv⟩ := hasDerivAt_meridianRatio_pos d α ha hσ hv'
    rwa [hdv.deriv]
  exact strictMonoOn_of_deriv_pos (convex_Ioc 0 1) hcont hderiv_pos

/-- As `v → 0⁺`, `meridianRatio d α a σ v → 0`. -/
lemma tendsto_meridianRatio_zero (d : ℕ) (α : ℝ) {a σ : ℝ} (ha : 0 < a) :
    Tendsto (meridianRatio d α a σ) (𝓝[>] 0) (nhds 0) := by
  have hpos0 : 0 < a + (1 - a) * (0 : ℝ) ^ 2 := by simpa using ha
  have hcont1 : ContinuousAt (fun t ↦ meridianIntegral (d + 1) α a t) 0 :=
    (hasDerivAt_meridianIntegral (d + 1) α hpos0).continuousAt
  have hcont0 : ContinuousAt (fun t ↦ meridianIntegral d α a t) 0 :=
    (hasDerivAt_meridianIntegral d α hpos0).continuousAt
  have hJ0_pos : 0 < meridianIntegral d α a 0 := by
    unfold meridianIntegral
    exact radialIntegral_pos d hpos0 (α * 0)
  have hvid : Tendsto (fun v : ℝ ↦ v) (𝓝[>] 0) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun v : ℝ ↦ σ * v) (𝓝[>] 0) (nhds 0) := by
    simpa using hvid.const_mul σ
  have ht1 : Tendsto (fun v : ℝ ↦ meridianIntegral (d + 1) α a (σ * v)) (𝓝[>] 0)
      (nhds (meridianIntegral (d + 1) α a 0)) := hcont1.tendsto.comp hlin
  have ht0 : Tendsto (fun v : ℝ ↦ meridianIntegral d α a (σ * v)) (𝓝[>] 0)
      (nhds (meridianIntegral d α a 0)) := hcont0.tendsto.comp hlin
  have hres : Tendsto
      (fun v : ℝ ↦ v * meridianIntegral (d + 1) α a (σ * v) / meridianIntegral d α a (σ * v))
      (𝓝[>] 0) (nhds (0 * meridianIntegral (d + 1) α a 0 / meridianIntegral d α a 0)) :=
    (hvid.mul ht1).div ht0 (ne_of_gt hJ0_pos)
  change Tendsto
      (fun v : ℝ ↦ v * meridianIntegral (d + 1) α a (σ * v) / meridianIntegral d α a (σ * v))
      (𝓝[>] 0) (nhds 0)
  simpa using hres

/-! ### Complete sign-change and monotonicity classification on `[-1, 1]` -/

lemma continuousOn_meridianProfile {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (meridianProfile d α a) (Set.Icc (-1) 1) := fun _ ht ↦
  (hasDerivAt_meridianProfile hd α (meridianPrecision_pos ha ht)).continuousAt.continuousWithinAt

/-- Helper: sign of `F_a'(t)` in terms of `m_+(t)` for `t > 0`. -/
lemma meridianProfile_deriv_eq_north (d : ℕ) (α a : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (ha : 0 < a) :
    α * meridianIntegral d α a t - (1 - a) * t * meridianIntegral (d + 1) α a t =
      meridianIntegral d α a t * (α - (1 - a) * meridianRatio d α a 1 t) := by
  have hJd_pos : 0 < meridianIntegral d α a t := by
    unfold meridianIntegral
    exact radialIntegral_pos d (meridianPrecision_pos ha ⟨by linarith [ht.1], ht.2⟩) (α * t)
  unfold meridianRatio
  simp only [one_mul]
  have hcancel : meridianIntegral d α a t *
      ((1 - a) * (t * meridianIntegral (d + 1) α a t / meridianIntegral d α a t)) =
      (1 - a) * t * meridianIntegral (d + 1) α a t := by
    calc meridianIntegral d α a t *
          ((1 - a) * (t * meridianIntegral (d + 1) α a t / meridianIntegral d α a t))
        = (1 - a) * t * (meridianIntegral (d + 1) α a t / meridianIntegral d α a t *
            meridianIntegral d α a t) := by ring
      _ = (1 - a) * t * meridianIntegral (d + 1) α a t := by
          rw [div_mul_cancel₀ _ (ne_of_gt hJd_pos)]
  linarith

/-- Helper: sign of `F_a'(-v)` in terms of `m_-(v)` for `v > 0`. -/
lemma meridianProfile_deriv_eq_south (d : ℕ) (α a : ℝ) {v : ℝ} (hv : v ∈ Set.Ioc (0 : ℝ) 1)
    (ha : 0 < a) :
    α * meridianIntegral d α a (-v) - (1 - a) * (-v) * meridianIntegral (d + 1) α a (-v) =
      meridianIntegral d α a (-v) * (α - (a - 1) * meridianRatio d α a (-1) v) := by
  have hJd_pos : 0 < meridianIntegral d α a (-v) := by
    unfold meridianIntegral
    exact radialIntegral_pos d (meridianPrecision_pos ha ⟨by linarith [hv.2], by linarith [hv.1]⟩)
      (α * (-v))
  unfold meridianRatio
  simp only [neg_one_mul]
  have hcancel : meridianIntegral d α a (-v) *
      ((a - 1) * (v * meridianIntegral (d + 1) α a (-v) / meridianIntegral d α a (-v))) =
      (a - 1) * v * meridianIntegral (d + 1) α a (-v) := by
    calc meridianIntegral d α a (-v) *
          ((a - 1) * (v * meridianIntegral (d + 1) α a (-v) / meridianIntegral d α a (-v)))
        = (a - 1) * v * (meridianIntegral (d + 1) α a (-v) / meridianIntegral d α a (-v) *
            meridianIntegral d α a (-v)) := by ring
      _ = (a - 1) * v * meridianIntegral (d + 1) α a (-v) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hJd_pos)]
  linarith

/-- For `0 < a ≤ 1`, `F_a'(t) > 0` on all of `[-1, 0]` (so `F_a` is strictly increasing on
`[-1, 0]`). -/
lemma meridianProfile_deriv_pos_nonpos {d : ℕ} (hd : 2 ≤ d) {α a t : ℝ}
    (hα : 0 < α) (ha : 0 < a) (ha1 : a ≤ 1) (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    0 < deriv (meridianProfile d α a) t := by
  have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hpos := meridianPrecision_pos ha ht'
  rw [(hasDerivAt_meridianProfile hd α hpos).deriv]
  have hJd : 0 < meridianIntegral d α a t := radialIntegral_pos d hpos (α * t)
  have hJd1 : 0 < meridianIntegral (d + 1) α a t := radialIntegral_pos (d + 1) hpos (α * t)
  have hterm : 0 ≤ -(1 - a) * t * meridianIntegral (d + 1) α a t := by
    have h1 : 0 ≤ -(1 - a) * t := by nlinarith [ht.2]
    exact mul_nonneg h1 (le_of_lt hJd1)
  nlinarith

/-- For `1 ≤ a`, `F_a'(t) > 0` on all of `[0, 1]` (so `F_a` is strictly increasing on `[0, 1]`). -/
lemma meridianProfile_deriv_pos_nonneg {d : ℕ} (hd : 2 ≤ d) {α a t : ℝ}
    (hα : 0 < α) (ha1 : 1 ≤ a) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < deriv (meridianProfile d α a) t := by
  have ha : 0 < a := by linarith
  have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hpos := meridianPrecision_pos ha ht'
  rw [(hasDerivAt_meridianProfile hd α hpos).deriv]
  have hJd : 0 < meridianIntegral d α a t := radialIntegral_pos d hpos (α * t)
  have hJd1 : 0 < meridianIntegral (d + 1) α a t := radialIntegral_pos (d + 1) hpos (α * t)
  have hterm : 0 ≤ (a - 1) * t * meridianIntegral (d + 1) α a t := by
    have h1 : 0 ≤ (a - 1) * t := mul_nonneg (by linarith) ht.1
    exact mul_nonneg h1 (le_of_lt hJd1)
  nlinarith

/-- Subcritical/critical northern envelope (`1 / H_d(α) ≤ a ≤ 1`): `F_a` is strictly increasing on
all of `[-1, 1]`, including the equality case `a = 1 / H_d(α)`. -/
theorem strictMonoOn_meridianProfile_of_ge_inv_north {d : ℕ} (hd : 2 ≤ d) {α a : ℝ}
    (hα : 0 < α) (ha1 : a ≤ 1) (ha_ge : (criticalThreshold d α)⁻¹ ≤ a) :
    StrictMonoOn (meridianProfile d α a) (Set.Icc (-1) 1) := by
  have hH_pos : 0 < criticalThreshold d α := lt_trans zero_lt_one (criticalThreshold_bounds hd hα).2.2
  have ha : 0 < a := lt_of_lt_of_le (inv_pos.mpr hH_pos) ha_ge
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (continuousOn_meridianProfile hd α ha) ?_
  intro t ht
  rw [interior_Icc] at ht
  rcases le_or_gt t 0 with ht0 | ht0
  · exact meridianProfile_deriv_pos_nonpos hd hα ha ha1 ⟨le_of_lt ht.1, ht0⟩
  · have hpos := meridianPrecision_pos ha ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [(hasDerivAt_meridianProfile hd α hpos).deriv,
      meridianProfile_deriv_eq_north d α a ⟨ht0, le_of_lt ht.2⟩ ha]
    have hJd : 0 < meridianIntegral d α a t := radialIntegral_pos d hpos (α * t)
    refine mul_pos hJd ?_
    rcases eq_or_lt_of_le ha1 with rfl | ha_lt
    · simpa using hα
    · have h1_nonneg : 0 ≤ α - (1 - a) * meridianRatio d α a 1 1 := by
        have hJd1 : 0 < meridianIntegral d α a 1 := by
          rw [meridianIntegral_one]; exact radialMoment_pos d α
        have heq1 := meridianProfile_deriv_eq_north d α a ⟨zero_lt_one, le_rfl⟩ ha
        rw [meridianProfile_deriv_one hd α a] at heq1
        have haH : 0 ≤ a * criticalThreshold d α - 1 := by
          have := (inv_le_iff_one_le_mul₀ hH_pos).mp ha_ge
          linarith
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hLHS : 0 ≤ (d : ℝ) * radialMoment (d - 1) α * (a * criticalThreshold d α - 1) :=
          mul_nonneg (mul_nonneg (le_of_lt hd_pos) (le_of_lt (radialMoment_pos (d - 1) α))) haH
        nlinarith
      have hm_lt : meridianRatio d α a 1 t < meridianRatio d α a 1 1 :=
        strictMonoOn_meridianRatio d α ha (by norm_num) ⟨ht0, le_of_lt ht.2⟩
          ⟨zero_lt_one, le_rfl⟩ ht.2
      nlinarith

/-- Supercritical northern envelope (`0 < a < 1 / H_d(α)`): there exists a unique latitude
`t_* ∈ (0, 1)` such that `F_a` is strictly increasing on `[-1, t_*]` and strictly decreasing on
`[t_*, 1]`. -/
theorem existsUnique_north_peak {d : ℕ} (hd : 2 ≤ d) {α a : ℝ}
    (hα : 0 < α) (ha : 0 < a) (ha_lt : a < (criticalThreshold d α)⁻¹) :
    ∃! tStar : ℝ, tStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      StrictMonoOn (meridianProfile d α a) (Set.Icc (-1) tStar) ∧
      StrictAntiOn (meridianProfile d α a) (Set.Icc tStar 1) := by
  have hH_gt : 1 < criticalThreshold d α := (criticalThreshold_bounds hd hα).2.2
  have hH_pos : 0 < criticalThreshold d α := lt_trans zero_lt_one hH_gt
  have ha1 : a < 1 := lt_trans ha_lt (inv_lt_one_of_one_lt₀ hH_gt)
  let g : ℝ → ℝ := fun v ↦ α - (1 - a) * meridianRatio d α a 1 v
  have hg_anti : StrictAntiOn g (Set.Ioc 0 1) := fun x hx y hy hxy ↦ by
    have hm := strictMonoOn_meridianRatio d α (σ := 1) ha (by norm_num) hx hy hxy
    dsimp only [g]
    nlinarith
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) := fun v hv ↦ by
    obtain ⟨_, _, hdv⟩ := hasDerivAt_meridianRatio_pos d α (σ := 1) ha (by norm_num) hv
    exact (continuousAt_const.sub (continuousAt_const.mul hdv.continuousAt)).continuousWithinAt
  have hg_one_neg : g 1 < 0 := by
    have hJd1 : 0 < meridianIntegral d α a 1 := by
      rw [meridianIntegral_one]; exact radialMoment_pos d α
    have heq1 := meridianProfile_deriv_eq_north d α a ⟨zero_lt_one, le_rfl⟩ ha
    rw [meridianProfile_deriv_one hd α a] at heq1
    have haH : a * criticalThreshold d α - 1 < 0 := by
      have hmul := mul_lt_mul_of_pos_right ha_lt hH_pos
      rw [inv_mul_cancel₀ (ne_of_gt hH_pos)] at hmul
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLHS : (d : ℝ) * radialMoment (d - 1) α * (a * criticalThreshold d α - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hd_pos (radialMoment_pos (d - 1) α)) haH
    dsimp only [g]
    nlinarith
  have hg_lim : Tendsto g (𝓝[>] 0) (nhds α) := by
    have hm0 := tendsto_meridianRatio_zero d α (σ := 1) ha
    simpa [g] using tendsto_const_nhds.sub (hm0.const_mul (1 - a))
  have hpos_ev : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < g v :=
    hg_lim.eventually (Ioi_mem_nhds hα)
  have hlt1_ev : ∀ᶠ v in 𝓝[>] (0 : ℝ), v < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
  have hex_lo : ∃ v₀ ∈ Set.Ioo (0 : ℝ) 1, 0 < g v₀ := by
    have hev := (hpos_ev.and hlt1_ev).and self_mem_nhdsWithin
    obtain ⟨v₀, ⟨hgv₀, hv₀1⟩, hv₀0⟩ := hev.exists
    exact ⟨v₀, ⟨hv₀0, hv₀1⟩, hgv₀⟩
  obtain ⟨v₀, ⟨hv₀0, hv₀1⟩, hgv₀⟩ := hex_lo
  have hsub : Set.Icc v₀ 1 ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨lt_of_lt_of_le hv₀0 hx.1, hx.2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g v₀) := ⟨le_of_lt hg_one_neg, le_of_lt hgv₀⟩
  obtain ⟨tStar, htStar_mem, hg_tStar⟩ :=
    intermediate_value_Icc' (le_of_lt hv₀1) (hg_cont.mono hsub) h0_mem
  have htStar_Ioo : tStar ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le hv₀0 htStar_mem.1, ?_⟩
    rcases eq_or_lt_of_le htStar_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hmono : StrictMonoOn (meridianProfile d α a) (Set.Icc (-1) tStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) tStar)
      ((continuousOn_meridianProfile hd α ha).mono
        (Set.Icc_subset_Icc_right (le_of_lt htStar_Ioo.2))) ?_
    intro t ht
    rw [interior_Icc] at ht
    rcases le_or_gt t 0 with ht0 | ht0
    · exact meridianProfile_deriv_pos_nonpos hd hα ha (le_of_lt ha1) ⟨le_of_lt ht.1, ht0⟩
    · have hpos := meridianPrecision_pos ha ⟨le_of_lt ht.1, le_of_lt (lt_trans ht.2 htStar_Ioo.2)⟩
      rw [(hasDerivAt_meridianProfile hd α hpos).deriv,
        meridianProfile_deriv_eq_north d α a ⟨ht0, le_of_lt (lt_trans ht.2 htStar_Ioo.2)⟩ ha]
      have hJd : 0 < meridianIntegral d α a t := radialIntegral_pos d hpos (α * t)
      have hgt : g tStar < g t :=
        hg_anti ⟨ht0, le_of_lt (lt_trans ht.2 htStar_Ioo.2)⟩ ⟨htStar_Ioo.1, le_of_lt htStar_Ioo.2⟩ ht.2
      rw [hg_tStar] at hgt
      exact mul_pos hJd hgt
  have hanti : StrictAntiOn (meridianProfile d α a) (Set.Icc tStar 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc tStar 1)
      ((continuousOn_meridianProfile hd α ha).mono
        (Set.Icc_subset_Icc_left (by linarith [htStar_Ioo.1]))) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans htStar_Ioo.1 ht.1
    have hpos := meridianPrecision_pos ha ⟨by linarith, le_of_lt ht.2⟩
    rw [(hasDerivAt_meridianProfile hd α hpos).deriv,
      meridianProfile_deriv_eq_north d α a ⟨ht0, le_of_lt ht.2⟩ ha]
    have hJd : 0 < meridianIntegral d α a t := radialIntegral_pos d hpos (α * t)
    have hlt : g t < g tStar :=
      hg_anti ⟨htStar_Ioo.1, le_of_lt htStar_Ioo.2⟩ ⟨ht0, le_of_lt ht.2⟩ ht.1
    rw [hg_tStar] at hlt
    exact mul_neg_of_pos_of_neg hJd hlt
  refine ⟨tStar, ⟨htStar_Ioo, hmono, hanti⟩, ?_⟩
  intro t' ⟨ht'_Ioo, hmono', hanti'⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : meridianProfile d α a t' < meridianProfile d α a tStar :=
      hmono ⟨by linarith [ht'_Ioo.1], le_of_lt hlt⟩ ⟨by linarith [htStar_Ioo.1], le_rfl⟩ hlt
    have h2 : meridianProfile d α a tStar < meridianProfile d α a t' :=
      hanti' ⟨le_rfl, le_of_lt ht'_Ioo.2⟩ ⟨le_of_lt hlt, le_of_lt htStar_Ioo.2⟩ hlt
    linarith
  · have h1 : meridianProfile d α a tStar < meridianProfile d α a t' :=
      hmono' ⟨by linarith [htStar_Ioo.1], le_of_lt hgt⟩ ⟨by linarith [ht'_Ioo.1], le_rfl⟩ hgt
    have h2 : meridianProfile d α a t' < meridianProfile d α a tStar :=
      hanti ⟨le_rfl, le_of_lt htStar_Ioo.2⟩ ⟨le_of_lt hgt, le_of_lt ht'_Ioo.2⟩ hgt
    linarith

/-- Subcritical/critical southern envelope (`1 ≤ a ≤ 1 / H_d(-α)`): `F_a` is strictly increasing on
all of `[-1, 1]`, including the equality case `a = 1 / H_d(-α)`. -/
theorem strictMonoOn_meridianProfile_of_le_inv_south {d : ℕ} (hd : 2 ≤ d) {α a : ℝ}
    (hα : 0 < α) (ha1 : 1 ≤ a) (ha_le : a ≤ (criticalThreshold d (-α))⁻¹) :
    StrictMonoOn (meridianProfile d α a) (Set.Icc (-1) 1) := by
  have hH_pos : 0 < criticalThreshold d (-α) := (criticalThreshold_bounds hd hα).1
  have ha : 0 < a := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (continuousOn_meridianProfile hd α ha) ?_
  intro t ht
  rw [interior_Icc] at ht
  rcases le_or_gt 0 t with ht0 | ht0
  · exact meridianProfile_deriv_pos_nonneg hd hα ha1 ⟨ht0, le_of_lt ht.2⟩
  · let v : ℝ := -t
    have hv_Ioo : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith [ht.1]⟩
    have ht_eq : t = -v := by dsimp only [v]; ring
    have hpos := meridianPrecision_pos ha ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [(hasDerivAt_meridianProfile hd α hpos).deriv]
    rw [ht_eq] at hpos ⊢
    rw [meridianProfile_deriv_eq_south d α a ⟨hv_Ioo.1, le_of_lt hv_Ioo.2⟩ ha]
    have hJd : 0 < meridianIntegral d α a (-v) := radialIntegral_pos d hpos (α * (-v))
    refine mul_pos hJd ?_
    rcases eq_or_lt_of_le ha1 with rfl | ha_gt
    · simpa using hα
    · have h1_nonneg : 0 ≤ α - (a - 1) * meridianRatio d α a (-1) 1 := by
        have hJd1 : 0 < meridianIntegral d α a (-1) := by
          rw [meridianIntegral_neg_one]; exact radialMoment_pos d (-α)
        have heq1 := meridianProfile_deriv_eq_south d α a ⟨zero_lt_one, le_rfl⟩ ha
        rw [meridianProfile_deriv_neg_one hd α a] at heq1
        have haH : 0 ≤ 1 - a * criticalThreshold d (-α) := by
          have hmul := mul_le_mul_of_nonneg_right ha_le (le_of_lt hH_pos)
          rw [inv_mul_cancel₀ (ne_of_gt hH_pos)] at hmul
          linarith
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hLHS : 0 ≤ (d : ℝ) * radialMoment (d - 1) (-α) * (1 - a * criticalThreshold d (-α)) :=
          mul_nonneg (mul_nonneg (le_of_lt hd_pos) (le_of_lt (radialMoment_pos (d - 1) (-α)))) haH
        nlinarith
      have hm_lt : meridianRatio d α a (-1) v < meridianRatio d α a (-1) 1 :=
        strictMonoOn_meridianRatio d α (σ := -1) ha (by norm_num) ⟨hv_Ioo.1, le_of_lt hv_Ioo.2⟩
          ⟨zero_lt_one, le_rfl⟩ hv_Ioo.2
      nlinarith

/-- Supercritical southern envelope (`1 / H_d(-α) < a`): there exists a unique latitude
`t_* ∈ (-1, 0)` such that `F_a` is strictly decreasing on `[-1, t_*]` and strictly increasing on
`[t_*, 1]`. -/
theorem existsUnique_south_trough {d : ℕ} (hd : 2 ≤ d) {α a : ℝ}
    (hα : 0 < α) (ha_gt : (criticalThreshold d (-α))⁻¹ < a) :
    ∃! tStar : ℝ, tStar ∈ Set.Ioo (-1 : ℝ) 0 ∧
      StrictAntiOn (meridianProfile d α a) (Set.Icc (-1) tStar) ∧
      StrictMonoOn (meridianProfile d α a) (Set.Icc tStar 1) := by
  have hH_pos : 0 < criticalThreshold d (-α) := (criticalThreshold_bounds hd hα).1
  have hH_lt : criticalThreshold d (-α) < 1 := (criticalThreshold_bounds hd hα).2.1
  have hinv_gt : 1 < (criticalThreshold d (-α))⁻¹ := one_lt_inv_iff₀.mpr ⟨hH_pos, hH_lt⟩
  have ha1 : 1 < a := lt_trans hinv_gt ha_gt
  have ha : 0 < a := by linarith
  let g : ℝ → ℝ := fun v ↦ α - (a - 1) * meridianRatio d α a (-1) v
  have hg_anti : StrictAntiOn g (Set.Ioc 0 1) := fun x hx y hy hxy ↦ by
    have hm := strictMonoOn_meridianRatio d α (σ := -1) ha (by norm_num) hx hy hxy
    dsimp only [g]
    nlinarith
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) := fun v hv ↦ by
    obtain ⟨_, _, hdv⟩ := hasDerivAt_meridianRatio_pos d α (σ := -1) ha (by norm_num) hv
    exact (continuousAt_const.sub (continuousAt_const.mul hdv.continuousAt)).continuousWithinAt
  have hg_one_neg : g 1 < 0 := by
    have hJd1 : 0 < meridianIntegral d α a (-1) := by
      rw [meridianIntegral_neg_one]; exact radialMoment_pos d (-α)
    have heq1 := meridianProfile_deriv_eq_south d α a ⟨zero_lt_one, le_rfl⟩ ha
    rw [meridianProfile_deriv_neg_one hd α a] at heq1
    have haH : 1 - a * criticalThreshold d (-α) < 0 := by
      have hmul := mul_lt_mul_of_pos_right ha_gt hH_pos
      rw [inv_mul_cancel₀ (ne_of_gt hH_pos)] at hmul
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLHS : (d : ℝ) * radialMoment (d - 1) (-α) * (1 - a * criticalThreshold d (-α)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hd_pos (radialMoment_pos (d - 1) (-α))) haH
    dsimp only [g]
    nlinarith
  have hg_lim : Tendsto g (𝓝[>] 0) (nhds α) := by
    have hm0 := tendsto_meridianRatio_zero d α (σ := -1) ha
    simpa [g] using tendsto_const_nhds.sub (hm0.const_mul (a - 1))
  have hpos_ev : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < g v :=
    hg_lim.eventually (Ioi_mem_nhds hα)
  have hlt1_ev : ∀ᶠ v in 𝓝[>] (0 : ℝ), v < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
  have hex_lo : ∃ v₀ ∈ Set.Ioo (0 : ℝ) 1, 0 < g v₀ := by
    have hev := (hpos_ev.and hlt1_ev).and self_mem_nhdsWithin
    obtain ⟨v₀, ⟨hgv₀, hv₀1⟩, hv₀0⟩ := hev.exists
    exact ⟨v₀, ⟨hv₀0, hv₀1⟩, hgv₀⟩
  obtain ⟨v₀, ⟨hv₀0, hv₀1⟩, hgv₀⟩ := hex_lo
  have hsub : Set.Icc v₀ 1 ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨lt_of_lt_of_le hv₀0 hx.1, hx.2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g v₀) := ⟨le_of_lt hg_one_neg, le_of_lt hgv₀⟩
  obtain ⟨vStar, hvStar_mem, hg_vStar⟩ :=
    intermediate_value_Icc' (le_of_lt hv₀1) (hg_cont.mono hsub) h0_mem
  have hvStar_Ioo : vStar ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le hv₀0 hvStar_mem.1, ?_⟩
    rcases eq_or_lt_of_le hvStar_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  let tStar : ℝ := -vStar
  have htStar_Ioo : tStar ∈ Set.Ioo (-1 : ℝ) 0 :=
    ⟨by dsimp only [tStar]; linarith [hvStar_Ioo.2], by dsimp only [tStar]; linarith [hvStar_Ioo.1]⟩
  have hanti : StrictAntiOn (meridianProfile d α a) (Set.Icc (-1) tStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1) tStar)
      ((continuousOn_meridianProfile hd α ha).mono
        (Set.Icc_subset_Icc_right (by linarith [htStar_Ioo.2]))) ?_
    intro t ht
    rw [interior_Icc] at ht
    let v : ℝ := -t
    have hv_Ioo : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [v, tStar] at *; linarith [ht.2, hvStar_Ioo.1],
      by dsimp only [v]; linarith [ht.1]⟩
    have hv_gt : vStar < v := by dsimp only [v, tStar] at *; linarith [ht.2]
    have ht_eq : t = -v := by dsimp only [v]; ring
    have hpos := meridianPrecision_pos ha ⟨le_of_lt ht.1, by linarith [ht.2, htStar_Ioo.2]⟩
    rw [(hasDerivAt_meridianProfile hd α hpos).deriv]
    rw [ht_eq] at hpos ⊢
    rw [meridianProfile_deriv_eq_south d α a ⟨hv_Ioo.1, le_of_lt hv_Ioo.2⟩ ha]
    have hJd : 0 < meridianIntegral d α a (-v) := radialIntegral_pos d hpos (α * (-v))
    have hlt : g v < g vStar :=
      hg_anti ⟨hvStar_Ioo.1, le_of_lt hvStar_Ioo.2⟩ ⟨hv_Ioo.1, le_of_lt hv_Ioo.2⟩ hv_gt
    rw [hg_vStar] at hlt
    exact mul_neg_of_pos_of_neg hJd hlt
  have hmono : StrictMonoOn (meridianProfile d α a) (Set.Icc tStar 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc tStar 1)
      ((continuousOn_meridianProfile hd α ha).mono
        (Set.Icc_subset_Icc_left (le_of_lt htStar_Ioo.1))) ?_
    intro t ht
    rw [interior_Icc] at ht
    rcases le_or_gt 0 t with ht0 | ht0
    · exact meridianProfile_deriv_pos_nonneg hd hα (le_of_lt ha1) ⟨ht0, le_of_lt ht.2⟩
    · let v : ℝ := -t
      have hv_Ioo : v ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp only [v]; linarith, by dsimp only [v, tStar] at *; linarith [ht.1, hvStar_Ioo.2]⟩
      have hv_lt : v < vStar := by dsimp only [v, tStar] at *; linarith [ht.1]
      have ht_eq : t = -v := by dsimp only [v]; ring
      have hpos := meridianPrecision_pos ha ⟨le_of_lt (lt_trans htStar_Ioo.1 ht.1), le_of_lt ht.2⟩
      rw [(hasDerivAt_meridianProfile hd α hpos).deriv]
      rw [ht_eq] at hpos ⊢
      rw [meridianProfile_deriv_eq_south d α a ⟨hv_Ioo.1, le_of_lt hv_Ioo.2⟩ ha]
      have hJd : 0 < meridianIntegral d α a (-v) := radialIntegral_pos d hpos (α * (-v))
      have hgt : g vStar < g v :=
        hg_anti ⟨hv_Ioo.1, le_of_lt hv_Ioo.2⟩ ⟨hvStar_Ioo.1, le_of_lt hvStar_Ioo.2⟩ hv_lt
      rw [hg_vStar] at hgt
      exact mul_pos hJd hgt
  refine ⟨tStar, ⟨htStar_Ioo, hanti, hmono⟩, ?_⟩
  intro t' ⟨ht'_Ioo, hanti', hmono'⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : meridianProfile d α a tStar < meridianProfile d α a t' :=
      hanti ⟨le_of_lt ht'_Ioo.1, le_of_lt hlt⟩ ⟨le_of_lt htStar_Ioo.1, le_rfl⟩ hlt
    have h2 : meridianProfile d α a t' < meridianProfile d α a tStar :=
      hmono' ⟨le_rfl, by linarith [ht'_Ioo.2]⟩ ⟨le_of_lt hlt, by linarith [htStar_Ioo.2]⟩ hlt
    linarith
  · have h1 : meridianProfile d α a t' < meridianProfile d α a tStar :=
      hanti' ⟨le_of_lt htStar_Ioo.1, le_of_lt hgt⟩ ⟨le_of_lt ht'_Ioo.1, le_rfl⟩ hgt
    have h2 : meridianProfile d α a tStar < meridianProfile d α a t' :=
      hmono ⟨le_rfl, by linarith [htStar_Ioo.2]⟩ ⟨le_of_lt hgt, by linarith [ht'_Ioo.2]⟩ hgt
    linarith

end TruthMines.Results.AngularGaussianModes

end
