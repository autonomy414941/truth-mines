import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.Pi

/-!
# Sharp Mean-Constrained Multivariate Boppana–Chase–Lovett–Yuster Entropy Inequality

For natural-logarithm binary entropy `h(x) = -x ln x - (1 - x) ln(1 - x)` on `[0, 1]` and every
integer `k ≥ 2`, this module proves the sharp mean-constrained `k`-variable entropy inequality across
the entire supercritical regime `x₀ ∈ (0, 1)` with `1 ≤ x₀^k + x₀`.
-/

set_option autoImplicit false

namespace TruthMines.ApproxUnionClosed

open Real Set

/-! ### Section 1: Natural-log binary entropy `binEntropy` on `[0, 1]` -/

/-- Natural-logarithm binary Shannon entropy `h(x) = -x ln x - (1 - x) ln(1 - x)`. -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

lemma binEntropy_eq_negMulLog (x : ℝ) :
    binEntropy x = Real.negMulLog x + Real.negMulLog (1 - x) := by
  simp only [binEntropy, Real.negMulLog]
  ring

@[simp]
lemma binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy]

@[simp]
lemma binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy]

lemma binEntropy_symm (x : ℝ) : binEntropy (1 - x) = binEntropy x := by
  unfold binEntropy
  ring_nf

lemma continuous_binEntropy : Continuous binEntropy := by
  have h1 : Continuous (fun x : ℝ => -x * Real.log x) := by
    have hc : Continuous (fun x : ℝ => -(x * Real.log x)) := Real.continuous_mul_log.neg
    convert hc using 1
    ext x; ring
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact h1.sub h2

lemma continuousOn_binEntropy (s : Set ℝ) : ContinuousOn binEntropy s :=
  continuous_binEntropy.continuousOn

lemma binEntropy_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < binEntropy x := by
  have hlog1 : Real.log x < 0 := Real.log_neg hx0 hx1
  have h1mx_lt1 : 1 - x < 1 := sub_lt_self 1 hx0
  have hlog2 : Real.log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx1) h1mx_lt1
  unfold binEntropy
  have p1 : 0 < -x * Real.log x := by nlinarith
  have p2 : 0 < -(1 - x) * Real.log (1 - x) := by nlinarith
  linarith

lemma binEntropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEntropy x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · simp
    · exact le_of_lt (binEntropy_pos hx0' hx1')

lemma concaveOn_binEntropy : ConcaveOn ℝ (Icc 0 1) binEntropy := by
  have h1 : ConcaveOn ℝ (Icc 0 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun x hx => hx.1) (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Icc 0 1) (fun x : ℝ => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Ici (0 : ℝ) := sub_nonneg.mpr hx.2
    have hy' : 1 - y ∈ Ici (0 : ℝ) := sub_nonneg.mpr hy.2
    have hlin : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      linarith
    dsimp only
    rw [hlin]
    exact Real.concaveOn_negMulLog.2 hx' hy' ha hb hab
  have hsum := h1.add h2
  refine ⟨hsum.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have := hsum.2 hx hy ha hb hab
  simpa only [Pi.add_apply, binEntropy_eq_negMulLog] using this

lemma hasDerivAt_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEntropy (Real.log (1 - x) - Real.log x) x := by
  have d1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-Real.log x - 1) x := by
    have dt : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id' x).mul (Real.hasDerivAt_log (ne_of_gt hx0))
    rw [one_mul, mul_inv_cancel₀ (ne_of_gt hx0)] at dt
    have dneg : HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-(Real.log x + 1)) x := dt.neg
    have hfun : (fun t : ℝ => -t * Real.log t) = (fun t : ℝ => -(t * Real.log t)) := by
      ext t; ring
    rw [hfun]
    convert dneg using 1
    ring
  have d2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
    have dsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      convert this using 1
      ring
    have dlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
      have := (Real.hasDerivAt_log (ne_of_gt (sub_pos.mpr hx1))).comp x dsub
      change HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * -1) x at this
      convert this using 1
      ring
    have dmul : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * (-(1 - x)⁻¹)) x := dsub.mul dlog
    convert dmul using 1
    have hne : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx1)
    field_simp [hne]
    ring
  have dtotal : HasDerivAt (fun t : ℝ => -t * Real.log t - (1 - t) * Real.log (1 - t))
      ((-Real.log x - 1) - (-Real.log (1 - x) - 1)) x := d1.sub d2
  change HasDerivAt binEntropy ((-Real.log x - 1) - (-Real.log (1 - x) - 1)) x at dtotal
  convert dtotal using 1
  ring

lemma mul_deriv_binEntropy {x : ℝ} :
    x * (Real.log (1 - x) - Real.log x) = binEntropy x + Real.log (1 - x) := by
  unfold binEntropy
  ring

/-! ### Section 2: Auxiliary exponential-polynomial inequalities -/

private lemma pos_of_zero_and_deriv_pos {f f' : ℝ → ℝ}
    (h0 : f 0 = 0) (hd : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hpos : ∀ t : ℝ, 0 < t → 0 < f' t) {v : ℝ} (hv : 0 < v) :
    0 < f v := by
  have hcont : Continuous f := Differentiable.continuous (fun t => (hd t).differentiableAt)
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact hpos t ht
  have hlt : f 0 < f v := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (le_of_lt hv)) hv
  linarith

/-- Cubic exponential remainder `(v - 2) e^v + v + 2 - v^3 / 6 > 0` for all `v > 0`. -/
lemma exp_cubic_aux_pos {v : ℝ} (hv : 0 < v) :
    0 < (v - 2) * Real.exp v + v + 2 - v ^ 3 / 6 := by
  let g2 : ℝ → ℝ := fun t => t * (Real.exp t - 1)
  let g1 : ℝ → ℝ := fun t => (t - 1) * Real.exp t + 1 - t ^ 2 / 2
  let g0 : ℝ → ℝ := fun t => (t - 2) * Real.exp t + t + 2 - t ^ 3 / 6
  have hd1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := by
    intro t
    have p1 : HasDerivAt (fun s : ℝ => (s - 1) * Real.exp s)
        (1 * Real.exp t + (t - 1) * Real.exp t) t :=
      ((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_exp t)
    have p2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1; ring
    have p3 : HasDerivAt g1 ((1 * Real.exp t + (t - 1) * Real.exp t + 0) - t) t :=
      (p1.add (hasDerivAt_const t (1 : ℝ))).sub p2
    convert p3 using 1; dsimp [g2]; ring
  have hd0 : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := by
    intro t
    have p1 : HasDerivAt (fun s : ℝ => (s - 2) * Real.exp s)
        (1 * Real.exp t + (t - 2) * Real.exp t) t :=
      ((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)
    have p3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      have := (hasDerivAt_pow 3 t).div_const 6
      convert this using 1; ring
    have p4 : HasDerivAt g0
        (((1 * Real.exp t + (t - 2) * Real.exp t) + 1 + 0) - t ^ 2 / 2) t :=
      (((p1.add (hasDerivAt_id' t)).add (hasDerivAt_const t (2 : ℝ))).sub p3)
    convert p4 using 1; dsimp [g1]; ring
  have hg1_pos : ∀ t : ℝ, 0 < t → 0 < g1 t := fun t ht =>
    pos_of_zero_and_deriv_pos (by simp [g1]) hd1
      (fun s hs => mul_pos hs (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs))) ht
  exact pos_of_zero_and_deriv_pos (by simp [g0]) hd0 hg1_pos hv

/-- Quartic-type remainder `u^3 e^u / 3 + u^2 + 2 u + 2 - 2 e^u > 0` for all `u > 0`. -/
lemma exp_A_second_deriv_aux_pos {u : ℝ} (hu : 0 < u) :
    0 < u ^ 3 * Real.exp u / 3 + u ^ 2 + 2 * u + 2 - 2 * Real.exp u := by
  let p3 : ℝ → ℝ := fun t => t * (6 + 3 * t + t ^ 2 / 3) * Real.exp t
  let p2 : ℝ → ℝ := fun t => (2 * t + 2 * t ^ 2 + t ^ 3 / 3) * Real.exp t + 2 - 2 * Real.exp t
  let p1 : ℝ → ℝ := fun t => (t ^ 2 + t ^ 3 / 3) * Real.exp t + 2 * t + 2 - 2 * Real.exp t
  let p0 : ℝ → ℝ := fun t => t ^ 3 * Real.exp t / 3 + t ^ 2 + 2 * t + 2 - 2 * Real.exp t
  have hd2 : ∀ t : ℝ, HasDerivAt p2 (p3 t) t := by
    intro t
    have a1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      have := (hasDerivAt_id' t).const_mul 2; convert this using 1; ring
    have a2 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul 2; convert this using 1; ring
    have a3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      have := (hasDerivAt_pow 3 t).div_const 3; convert this using 1; ring
    have q1 : HasDerivAt (fun s : ℝ => 2 * s + 2 * s ^ 2 + s ^ 3 / 3) (2 + 4 * t + t ^ 2) t :=
      (a1.add a2).add a3
    have q2 : HasDerivAt p2
        (((2 + 4 * t + t ^ 2) * Real.exp t + (2 * t + 2 * t ^ 2 + t ^ 3 / 3) * Real.exp t + 0) -
          2 * Real.exp t) t :=
      ((q1.mul (Real.hasDerivAt_exp t)).add (hasDerivAt_const t (2 : ℝ))).sub
        ((Real.hasDerivAt_exp t).const_mul 2)
    convert q2 using 1; dsimp [p3]; ring
  have hd1 : ∀ t : ℝ, HasDerivAt p1 (p2 t) t := by
    intro t
    have a1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      have := hasDerivAt_pow 2 t; convert this using 1; ring
    have a2 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      have := (hasDerivAt_pow 3 t).div_const 3; convert this using 1; ring
    have a3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      have := (hasDerivAt_id' t).const_mul 2; convert this using 1; ring
    have q2 : HasDerivAt p1
        ((((2 * t + t ^ 2) * Real.exp t + (t ^ 2 + t ^ 3 / 3) * Real.exp t) + 2 + 0) -
          2 * Real.exp t) t :=
      ((((a1.add a2).mul (Real.hasDerivAt_exp t)).add a3).add
        (hasDerivAt_const t (2 : ℝ))).sub ((Real.hasDerivAt_exp t).const_mul 2)
    convert q2 using 1; dsimp [p2]; ring
  have hd0 : ∀ t : ℝ, HasDerivAt p0 (p1 t) t := by
    intro t
    have q1 : HasDerivAt (fun s : ℝ => s ^ 3 * Real.exp s / 3)
        ((3 * t ^ 2 * Real.exp t + t ^ 3 * Real.exp t) / 3) t :=
      ((hasDerivAt_pow 3 t).mul (Real.hasDerivAt_exp t)).div_const 3
    have a1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      have := hasDerivAt_pow 2 t; convert this using 1; ring
    have a2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      have := (hasDerivAt_id' t).const_mul 2; convert this using 1; ring
    have q3 : HasDerivAt p0
        ((((3 * t ^ 2 * Real.exp t + t ^ 3 * Real.exp t) / 3 + 2 * t) + 2 + 0) -
          2 * Real.exp t) t :=
      (((q1.add a1).add a2).add (hasDerivAt_const t (2 : ℝ))).sub
        ((Real.hasDerivAt_exp t).const_mul 2)
    convert q3 using 1; dsimp [p1]; ring
  have hp2_pos : ∀ t : ℝ, 0 < t → 0 < p2 t := fun t ht =>
    pos_of_zero_and_deriv_pos (by simp [p2]) hd2
      (fun s hs => mul_pos (mul_pos hs (by nlinarith)) (Real.exp_pos s)) ht
  have hp1_pos : ∀ t : ℝ, 0 < t → 0 < p1 t := fun t ht =>
    pos_of_zero_and_deriv_pos (by simp [p1]) hd1 hp2_pos ht
  exact pos_of_zero_and_deriv_pos (by simp [p0]) hd0 hp1_pos hu

/-- Quadratic exponential lower bound `e^v - 1 - v > v^2 / 2 + v^3 / 6` for all `v > 0`. -/
lemma exp_sub_one_sub_gt_quad {v : ℝ} (hv : 0 < v) :
    v ^ 2 / 2 + v ^ 3 / 6 < Real.exp v - 1 - v := by
  let q3 : ℝ → ℝ := fun t => Real.exp t - 1
  let q2 : ℝ → ℝ := fun t => Real.exp t - 1 - t
  let q1 : ℝ → ℝ := fun t => Real.exp t - 1 - t - t ^ 2 / 2
  let q0 : ℝ → ℝ := fun t => Real.exp t - 1 - t - t ^ 2 / 2 - t ^ 3 / 6
  have hd2 : ∀ t : ℝ, HasDerivAt q2 (q3 t) t := fun t => by
    exact ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)
  have hd1 : ∀ t : ℝ, HasDerivAt q1 (q2 t) t := fun t => by
    have p := (hasDerivAt_pow 2 t).div_const 2
    have := (hd2 t).sub p
    convert this using 1; dsimp [q2]; ring
  have hd0 : ∀ t : ℝ, HasDerivAt q0 (q1 t) t := fun t => by
    have p := (hasDerivAt_pow 3 t).div_const 6
    have := (hd1 t).sub p
    convert this using 1; dsimp [q1]; ring
  have hq2 : ∀ t : ℝ, 0 < t → 0 < q2 t := fun t ht =>
    pos_of_zero_and_deriv_pos (by simp [q2]) hd2
      (fun s hs => sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)) ht
  have hq1 : ∀ t : ℝ, 0 < t → 0 < q1 t := fun t ht =>
    pos_of_zero_and_deriv_pos (by simp [q1]) hd1 hq2 ht
  have hq0 : 0 < q0 v := pos_of_zero_and_deriv_pos (by simp [q0]) hd0 hq1 hv
  dsimp [q0] at hq0
  linarith

lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have h1 : (14 : ℝ) / 15 ≤ Real.exp (-(1 : ℝ) / 15) := by
    have := Real.add_one_le_exp (-(1 : ℝ) / 15)
    linarith
  have hpow : ((14 : ℝ) / 15) ^ (10 : ℕ) ≤ (Real.exp (-(1 : ℝ) / 15)) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 10
  rw [← Real.exp_nat_mul] at hpow
  have hnum : (1 : ℝ) / 2 < ((14 : ℝ) / 15) ^ (10 : ℕ) := by norm_num
  have hexp_neg : (1 : ℝ) / 2 < Real.exp (-(2 : ℝ) / 3) := by
    have heq : (10 : ℕ) * (-(1 : ℝ) / 15) = -(2 : ℝ) / 3 := by norm_num
    rw [heq] at hpow
    exact lt_of_lt_of_le hnum hpow
  have hexp_pos : Real.exp ((2 : ℝ) / 3) < 2 := by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.exp_neg] at hexp_neg
    have hpos : 0 < Real.exp ((2 : ℝ) / 3) := Real.exp_pos _
    rw [lt_inv_comm₀ (by norm_num) hpos] at hexp_neg
    linarith
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact hexp_pos

/-! ### Section 3: Symmetric and quasiconvex log-entropy ratios `S`, `T`, and `W_k` -/

/-- Reciprocal logarithmic mean `f(z) = (1 - z) / (-ln z)` on `(0, 1)`. -/
noncomputable def logMeanRecip (z : ℝ) : ℝ :=
  (1 - z) / (-Real.log z)

/-- First derivative of `logMeanRecip`: `f'(z) = (z ln z - z + 1) / (z (ln z)^2)`. -/
noncomputable def logMeanRecipDeriv (z : ℝ) : ℝ :=
  (z * Real.log z - z + 1) / (z * Real.log z ^ 2)

/-- Second derivative of `logMeanRecip`:
`f''(z) = -((z + 1) ln z + 2 (1 - z)) / (z^2 (ln z)^3)`. -/
noncomputable def logMeanRecipDeriv2 (z : ℝ) : ℝ :=
  -((z + 1) * Real.log z + 2 * (1 - z)) / (z ^ 2 * Real.log z ^ 3)

lemma logMeanRecip_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < logMeanRecip z := by
  unfold logMeanRecip
  exact div_pos (sub_pos.mpr hz1) (neg_pos.mpr (Real.log_neg hz0 hz1))

lemma hasDerivAt_logMeanRecip {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt logMeanRecip (logMeanRecipDeriv z) z := by
  have hlog_ne : Real.log z ≠ 0 := ne_of_lt (Real.log_neg hz0 hz1)
  have hz_ne : z ≠ 0 := ne_of_gt hz0
  have dnum : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    have := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)
    convert this using 1; ring
  have dden : HasDerivAt (fun t : ℝ => -Real.log t) (-z⁻¹) z :=
    (Real.hasDerivAt_log hz_ne).neg
  have ddiv := dnum.div dden (neg_ne_zero.mpr hlog_ne)
  change HasDerivAt logMeanRecip _ z at ddiv
  convert ddiv using 1
  unfold logMeanRecipDeriv
  field_simp [hz_ne, hlog_ne]
  ring

lemma hasDerivAt_logMeanRecipDeriv {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt logMeanRecipDeriv (logMeanRecipDeriv2 z) z := by
  have hlog_ne : Real.log z ≠ 0 := ne_of_lt (Real.log_neg hz0 hz1)
  have hz_ne : z ≠ 0 := ne_of_gt hz0
  have dnum : HasDerivAt (fun t : ℝ => t * Real.log t - t + 1) (Real.log z) z := by
    have d1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log z + z * z⁻¹) z :=
      (hasDerivAt_id' z).mul (Real.hasDerivAt_log hz_ne)
    have d2 := (d1.sub (hasDerivAt_id' z)).add (hasDerivAt_const z (1 : ℝ))
    convert d2 using 1
    field_simp [hz_ne]
    ring
  have dden : HasDerivAt (fun t : ℝ => t * Real.log t ^ 2)
      (Real.log z ^ 2 + 2 * Real.log z) z := by
    have dl2 : HasDerivAt (fun t : ℝ => Real.log t ^ 2) (2 * Real.log z * z⁻¹) z := by
      have := (hasDerivAt_pow 2 (Real.log z)).comp z (Real.hasDerivAt_log hz_ne)
      change HasDerivAt (fun t : ℝ => Real.log t ^ 2) (2 * Real.log z ^ (2 - 1) * z⁻¹) z at this
      convert this using 1; ring
    have dm := (hasDerivAt_id' z).mul dl2
    convert dm using 1
    field_simp [hz_ne]
  have hden_ne : z * Real.log z ^ 2 ≠ 0 := mul_ne_zero hz_ne (pow_ne_zero 2 hlog_ne)
  have ddiv := dnum.div dden hden_ne
  change HasDerivAt logMeanRecipDeriv _ z at ddiv
  convert ddiv using 1
  unfold logMeanRecipDeriv2
  field_simp [hz_ne, hlog_ne]
  ring

/-- For every `z ∈ (0, 1)`, `-f''(z) > 1 / (6 z)`; in particular `f''(z) < 0` on `(0, 1)`
and `f''(w) < -1/3` on `(0, 1/2]`. -/
lemma neg_logMeanRecipDeriv2_gt {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    1 / (6 * z) < -logMeanRecipDeriv2 z := by
  set v : ℝ := -Real.log z
  have hv : 0 < v := neg_pos.mpr (Real.log_neg hz0 hz1)
  have hexpv : Real.exp v = z⁻¹ := by
    dsimp [v]; rw [Real.exp_neg, Real.exp_log hz0]
  have hz_eq : z = (Real.exp v)⁻¹ := by rw [hexpv, inv_inv]
  have hlogz : Real.log z = -v := by dsimp [v]; ring
  have hcub := exp_cubic_aux_pos hv
  have hrew : -logMeanRecipDeriv2 z =
      Real.exp v * ((v - 2) * Real.exp v + v + 2) / v ^ 3 := by
    unfold logMeanRecipDeriv2
    rw [hlogz, hz_eq]
    have hexp_ne : Real.exp v ≠ 0 := ne_of_gt (Real.exp_pos v)
    have hv_ne : v ≠ 0 := ne_of_gt hv
    field_simp [hexp_ne, hv_ne]
    ring
  rw [hrew]
  have h1 : Real.exp v * (v ^ 3 / 6) / v ^ 3 <
      Real.exp v * ((v - 2) * Real.exp v + v + 2) / v ^ 3 := by
    apply div_lt_div_of_pos_right _ (pow_pos hv 3)
    exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos v)
  have h2 : Real.exp v * (v ^ 3 / 6) / v ^ 3 = 1 / (6 * z) := by
    rw [hexpv]
    have hz_ne : z ≠ 0 := ne_of_gt hz0
    have hv_ne : v ≠ 0 := ne_of_gt hv
    field_simp [hz_ne, hv_ne]
  linarith

lemma logMeanRecipDeriv2_neg {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    logMeanRecipDeriv2 z < 0 := by
  have h := neg_logMeanRecipDeriv2_gt hz0 hz1
  have hp : 0 < 1 / (6 * z) := by positivity
  linarith

lemma strictAntiOn_logMeanRecipDeriv : StrictAntiOn logMeanRecipDeriv (Ioo 0 1) := by
  have hdiff : ∀ z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ logMeanRecipDeriv z :=
    fun z hz => (hasDerivAt_logMeanRecipDeriv hz.1 hz.2).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [interior_Ioo] at hz
  rw [(hasDerivAt_logMeanRecipDeriv hz.1 hz.2).deriv]
  exact logMeanRecipDeriv2_neg hz.1 hz.2

lemma logMeanRecipDeriv_gt_eleven_eighteenths {w : ℝ} (hw0 : 0 < w) (hw_half : w ≤ 1 / 2) :
    (11 : ℝ) / 18 < logMeanRecipDeriv w := by
  set v : ℝ := -Real.log w
  have hw1 : w < 1 := by linarith
  have hv : 0 < v := neg_pos.mpr (Real.log_neg hw0 hw1)
  have hv_ge : Real.log 2 ≤ v := by
    dsimp [v]
    have hle : Real.log w ≤ Real.log (1 / 2) := Real.log_le_log hw0 hw_half
    have hlog_half : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hv_gt : (2 : ℝ) / 3 < v := lt_of_lt_of_le two_thirds_lt_log_two hv_ge
  have hexpv : Real.exp v = w⁻¹ := by dsimp [v]; rw [Real.exp_neg, Real.exp_log hw0]
  have hw_eq : w = (Real.exp v)⁻¹ := by rw [hexpv, inv_inv]
  have hlogw : Real.log w = -v := by dsimp [v]; ring
  have hrew : logMeanRecipDeriv w = (Real.exp v - 1 - v) / v ^ 2 := by
    unfold logMeanRecipDeriv
    rw [hlogw, hw_eq]
    have hexp_ne : Real.exp v ≠ 0 := ne_of_gt (Real.exp_pos v)
    have hv_ne : v ≠ 0 := ne_of_gt hv
    field_simp [hexp_ne, hv_ne]
    ring
  rw [hrew]
  have hquad := exp_sub_one_sub_gt_quad hv
  have hdiv : (v ^ 2 / 2 + v ^ 3 / 6) / v ^ 2 < (Real.exp v - 1 - v) / v ^ 2 :=
    div_lt_div_of_pos_right hquad (sq_pos_of_pos hv)
  have hsimp : (v ^ 2 / 2 + v ^ 3 / 6) / v ^ 2 = 1 / 2 + v / 6 := by
    have hv_ne : v ≠ 0 := ne_of_gt hv
    field_simp [hv_ne]
  linarith

/-- Symmetric entropy-log ratio `S(z) = (-ln z)(-ln(1 - z)) / h(z)` on `(0, 1)`. -/
noncomputable def symmEntropyLogRatio (z : ℝ) : ℝ :=
  (-Real.log z) * (-Real.log (1 - z)) / binEntropy z

/-- Reciprocal `r(z) = 1 / S(z) = f(z) + f(1 - z)` on `(0, 1)`. -/
noncomputable def symmEntropyRecip (z : ℝ) : ℝ :=
  logMeanRecip z + logMeanRecip (1 - z)

lemma symmEntropyLogRatio_symm (z : ℝ) :
    symmEntropyLogRatio (1 - z) = symmEntropyLogRatio z := by
  unfold symmEntropyLogRatio
  rw [binEntropy_symm]
  ring_nf

lemma symmEntropyLogRatio_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < symmEntropyLogRatio z := by
  unfold symmEntropyLogRatio
  have h1 : 0 < -Real.log z := neg_pos.mpr (Real.log_neg hz0 hz1)
  have h2 : 0 < -Real.log (1 - z) := neg_pos.mpr (Real.log_neg (sub_pos.mpr hz1) (by linarith))
  exact div_pos (mul_pos h1 h2) (binEntropy_pos hz0 hz1)

lemma symmEntropyLogRatio_eq_inv_recip {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    symmEntropyLogRatio z = (symmEntropyRecip z)⁻¹ := by
  unfold symmEntropyLogRatio symmEntropyRecip logMeanRecip binEntropy
  have hl1 : Real.log z ≠ 0 := ne_of_lt (Real.log_neg hz0 hz1)
  have hl2 : Real.log (1 - z) ≠ 0 := ne_of_lt (Real.log_neg (sub_pos.mpr hz1) (by linarith))
  have hh : -z * Real.log z - (1 - z) * Real.log (1 - z) ≠ 0 :=
    ne_of_gt (binEntropy_pos hz0 hz1)
  have hsum : (1 - z) / -Real.log z + (1 - (1 - z)) / -Real.log (1 - z) =
      (-z * Real.log z - (1 - z) * Real.log (1 - z)) / ((-Real.log z) * (-Real.log (1 - z))) := by
    field_simp [hl1, hl2]
    ring
  rw [hsum, inv_div]

lemma hasDerivAt_symmEntropyRecip {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt symmEntropyRecip (logMeanRecipDeriv z - logMeanRecipDeriv (1 - z)) z := by
  have d1 := hasDerivAt_logMeanRecip hz0 hz1
  have dsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    have := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)
    convert this using 1; ring
  have d2 : HasDerivAt (fun t : ℝ => logMeanRecip (1 - t)) (-logMeanRecipDeriv (1 - z)) z := by
    have := (hasDerivAt_logMeanRecip (sub_pos.mpr hz1) (by linarith)).comp z dsub
    change HasDerivAt (fun t : ℝ => logMeanRecip (1 - t)) (logMeanRecipDeriv (1 - z) * -1) z at this
    convert this using 1; ring
  have dsum := d1.add d2
  change HasDerivAt symmEntropyRecip (logMeanRecipDeriv z + -logMeanRecipDeriv (1 - z)) z at dsum
  simpa only [sub_eq_add_neg] using dsum

lemma hasDerivAt_symmEntropyLogRatio {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt symmEntropyLogRatio
      (-(logMeanRecipDeriv z - logMeanRecipDeriv (1 - z)) / symmEntropyRecip z ^ 2) z := by
  have hpos : 0 < symmEntropyRecip z :=
    add_pos (logMeanRecip_pos hz0 hz1) (logMeanRecip_pos (sub_pos.mpr hz1) (by linarith))
  have dinv : HasDerivAt (fun t : ℝ => (symmEntropyRecip t)⁻¹)
      (-(logMeanRecipDeriv z - logMeanRecipDeriv (1 - z)) / symmEntropyRecip z ^ 2) z :=
    (hasDerivAt_symmEntropyRecip hz0 hz1).inv (ne_of_gt hpos)
  refine dinv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz0 hz1] with t ht
  exact symmEntropyLogRatio_eq_inv_recip ht.1 ht.2

lemma deriv_symmEntropyLogRatio_pos {z : ℝ} (hz_half : 1 / 2 < z) (hz1 : z < 1) :
    0 < deriv symmEntropyLogRatio z := by
  have hz0 : 0 < z := by linarith
  rw [(hasDerivAt_symmEntropyLogRatio hz0 hz1).deriv]
  have hpos : 0 < symmEntropyRecip z :=
    add_pos (logMeanRecip_pos hz0 hz1) (logMeanRecip_pos (sub_pos.mpr hz1) (by linarith))
  have hlt : logMeanRecipDeriv z < logMeanRecipDeriv (1 - z) :=
    strictAntiOn_logMeanRecipDeriv ⟨sub_pos.mpr hz1, by linarith⟩ ⟨hz0, hz1⟩ (by linarith)
  exact div_pos (by linarith) (sq_pos_of_pos hpos)

lemma deriv_symmEntropyLogRatio_neg {z : ℝ} (hz0 : 0 < z) (hz_half : z < 1 / 2) :
    deriv symmEntropyLogRatio z < 0 := by
  have hz1 : z < 1 := by linarith
  rw [(hasDerivAt_symmEntropyLogRatio hz0 hz1).deriv]
  have hpos : 0 < symmEntropyRecip z :=
    add_pos (logMeanRecip_pos hz0 hz1) (logMeanRecip_pos (sub_pos.mpr hz1) (by linarith))
  have hgt : logMeanRecipDeriv (1 - z) < logMeanRecipDeriv z :=
    strictAntiOn_logMeanRecipDeriv ⟨hz0, hz1⟩ ⟨sub_pos.mpr hz1, by linarith⟩ (by linarith)
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hpos)

lemma strictMonoOn_symmEntropyLogRatio_half :
    StrictMonoOn symmEntropyLogRatio (Ico (1 / 2) 1) := by
  have hcont : ContinuousOn symmEntropyLogRatio (Ico (1 / 2) 1) := by
    intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    exact (hasDerivAt_symmEntropyLogRatio hz0 hz.2).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ico (1 / 2) 1) hcont ?_
  intro z hz
  rw [interior_Ico] at hz
  exact deriv_symmEntropyLogRatio_pos hz.1 hz.2

lemma strictAntiOn_symmEntropyLogRatio_half :
    StrictAntiOn symmEntropyLogRatio (Ioc 0 (1 / 2)) := by
  have hcont : ContinuousOn symmEntropyLogRatio (Ioc 0 (1 / 2)) := by
    intro z hz
    have hz1 : z < 1 := by linarith [hz.2]
    exact (hasDerivAt_symmEntropyLogRatio hz.1 hz1).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (1 / 2)) hcont ?_
  intro z hz
  rw [interior_Ioc] at hz
  exact deriv_symmEntropyLogRatio_neg hz.1 hz.2


/-- Auxiliary function `V(z) = -ln(1 - z) / h(z)` on `(0, 1)`. -/
noncomputable def entropyAuxV (z : ℝ) : ℝ :=
  -Real.log (1 - z) / binEntropy z

lemma symmEntropyLogRatio_eq_mul_auxV {z : ℝ} :
    symmEntropyLogRatio z = (-Real.log z) * entropyAuxV z := by
  unfold symmEntropyLogRatio entropyAuxV
  ring

lemma hasDerivAt_entropyAuxV {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt entropyAuxV
      ((binEntropy z / (1 - z) + Real.log (1 - z) * (Real.log (1 - z) - Real.log z)) /
        binEntropy z ^ 2) z := by
  have hsub_pos : 0 < 1 - z := sub_pos.mpr hz1
  have hsub_ne : 1 - z ≠ 0 := ne_of_gt hsub_pos
  have hh_ne : binEntropy z ≠ 0 := ne_of_gt (binEntropy_pos hz0 hz1)
  have dsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    have := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)
    convert this using 1; ring
  have dnum : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) ((1 - z)⁻¹) z := by
    have := ((Real.hasDerivAt_log hsub_ne).comp z dsub).neg
    change HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (-((1 - z)⁻¹ * -1)) z at this
    convert this using 1; ring
  have ddiv := dnum.div (hasDerivAt_binEntropy hz0 hz1) hh_ne
  change HasDerivAt entropyAuxV _ z at ddiv
  convert ddiv using 1
  field_simp [hsub_ne, hh_ne]
  ring

/-- Derivative log-ratio `T(z) = S(z) + (-ln z) z S'(z) = (-ln z)^2 z V'(z)` on `(0, 1)`. -/
noncomputable def derivLogRatio (z : ℝ) : ℝ :=
  (-Real.log z) ^ 2 * z * deriv entropyAuxV z

lemma derivLogRatio_eq_symm_add_deriv {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    derivLogRatio z =
      symmEntropyLogRatio z + (-Real.log z) * z * deriv symmEntropyLogRatio z := by
  have dV := hasDerivAt_entropyAuxV hz0 hz1
  have dlog : HasDerivAt (fun t : ℝ => -Real.log t) (-z⁻¹) z :=
    (Real.hasDerivAt_log (ne_of_gt hz0)).neg
  have dS : HasDerivAt symmEntropyLogRatio
      ((-z⁻¹) * entropyAuxV z + (-Real.log z) * deriv entropyAuxV z) z := by
    have dm := dlog.mul dV.differentiableAt.hasDerivAt
    refine dm.congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with t _
    exact symmEntropyLogRatio_eq_mul_auxV
  rw [dS.deriv]
  unfold derivLogRatio
  rw [symmEntropyLogRatio_eq_mul_auxV]
  have hz_ne : z ≠ 0 := ne_of_gt hz0
  field_simp [hz_ne]
  ring

/-- Strict concavity of `u ↦ r(e^(-u))` on `(0, ln 2]` and strict convexity of `s(u) = S(e^(-u))`
yield `T'(z) > 0` on `(1/2, 1)` and hence `StrictMonoOn derivLogRatio (Ico (1/2) 1)`. -/
lemma strictMonoOn_derivLogRatio_half :
    StrictMonoOn derivLogRatio (Ico (1 / 2) 1) := by
  -- Work in the variable `u = -ln z ∈ (0, ln 2]`, so `z = e^(-u) ∈ [1/2, 1)` and `T(e^(-u)) = s(u) - u s'(u)`.
  let ru : ℝ → ℝ := fun u => symmEntropyRecip (Real.exp (-u))
  let ru1 : ℝ → ℝ := fun u =>
    -Real.exp (-u) * (logMeanRecipDeriv (Real.exp (-u)) - logMeanRecipDeriv (1 - Real.exp (-u)))
  let ru2 : ℝ → ℝ := fun u =>
    Real.exp (-u) * (logMeanRecipDeriv (Real.exp (-u)) - logMeanRecipDeriv (1 - Real.exp (-u))) +
    Real.exp (-u) ^ 2 * (logMeanRecipDeriv2 (Real.exp (-u)) + logMeanRecipDeriv2 (1 - Real.exp (-u)))
  have hexp_mem : ∀ {u : ℝ}, 0 < u → Real.exp (-u) ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    refine ⟨Real.exp_pos (-u), ?_⟩
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hd_exp_neg : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
    intro u
    have := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id' u).neg
    change HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * -1) u at this
    convert this using 1; ring
  have hd_ru : ∀ {u : ℝ}, 0 < u → HasDerivAt ru (ru1 u) u := by
    intro u hu
    have hm := hexp_mem hu
    have := (hasDerivAt_symmEntropyRecip hm.1 hm.2).comp u (hd_exp_neg u)
    change HasDerivAt ru _ u at this
    convert this using 1; dsimp [ru1]; ring
  have hd_ru1 : ∀ {u : ℝ}, 0 < u → HasDerivAt ru1 (ru2 u) u := by
    intro u hu
    have hm := hexp_mem hu
    have dA : HasDerivAt (fun t : ℝ => logMeanRecipDeriv (Real.exp (-t)))
        (logMeanRecipDeriv2 (Real.exp (-u)) * (-Real.exp (-u))) u := by
      have h := (hasDerivAt_logMeanRecipDeriv hm.1 hm.2).comp u (hd_exp_neg u)
      exact h
    have d1sub : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
      have := (hasDerivAt_const u (1 : ℝ)).sub (hd_exp_neg u)
      convert this using 1; ring
    have dB : HasDerivAt (fun t : ℝ => logMeanRecipDeriv (1 - Real.exp (-t)))
        (logMeanRecipDeriv2 (1 - Real.exp (-u)) * Real.exp (-u)) u := by
      have h := (hasDerivAt_logMeanRecipDeriv (sub_pos.mpr hm.2) (by linarith [hm.1])).comp u d1sub
      exact h
    have dneg_exp : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-u)) u := by
      have := (hd_exp_neg u).neg
      convert this using 1; ring
    have dprod2 := dneg_exp.mul (dA.sub dB)
    change HasDerivAt ru1 _ u at dprod2
    convert dprod2 using 1; dsimp [ru2]; ring
  -- Key estimate: `ru2 u < 0` on `(0, ln 2]`.
  have hru2_neg : ∀ {u : ℝ}, 0 < u → u ≤ Real.log 2 → ru2 u < 0 := by
    intro u hu hu2
    set z : ℝ := Real.exp (-u)
    set w : ℝ := 1 - z
    have hm := hexp_mem hu
    have hz0 : 0 < z := hm.1
    have hz1 : z < 1 := hm.2
    have hz_half : (1 : ℝ) / 2 ≤ z := by
      dsimp [z]
      have h1 : -Real.log 2 ≤ -u := by linarith
      have h2 : Real.exp (-Real.log 2) ≤ Real.exp (-u) := Real.exp_le_exp.mpr h1
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    have hw0 : 0 < w := sub_pos.mpr hz1
    have hw_half : w ≤ 1 / 2 := by dsimp [w]; linarith
    -- Split `ru2 u = A''(u) + B''(u)` where `A''(u) = z * f'(z) + z^2 * f''(z)` and `B''(u) = z^2 * f''(w) - z * f'(w)`.
    have hsplit : ru2 u =
        (z * logMeanRecipDeriv z + z ^ 2 * logMeanRecipDeriv2 z) +
        (z ^ 2 * logMeanRecipDeriv2 w - z * logMeanRecipDeriv w) := by
      dsimp [ru2, z, w]; ring
    rw [hsplit]
    -- Part 1: `A''(u) < 1 / 3` from `exp_A_second_deriv_aux_pos hu`.
    have hlogz : Real.log z = -u := by dsimp [z]; exact Real.log_exp (-u)
    have hzx : z * Real.exp u = 1 := by
      dsimp [z]; rw [← Real.exp_add]; simp

    -- Let's prove `hA_lt : z * logMeanRecipDeriv z + z ^ 2 * logMeanRecipDeriv2 z < 1 / 3` cleanly!
    have hA_lt : z * logMeanRecipDeriv z + z ^ 2 * logMeanRecipDeriv2 z < 1 / 3 := by
      unfold logMeanRecipDeriv logMeanRecipDeriv2
      rw [hlogz]
      have hz_ne : z ≠ 0 := ne_of_gt hz0
      have hu_ne : u ≠ 0 := ne_of_gt hu
      have hId : z * ((z * -u - z + 1) / (z * (-u) ^ 2)) +
          z ^ 2 * (-((z + 1) * -u + 2 * (1 - z)) / (z ^ 2 * (-u) ^ 3)) =
          (2 - 2 * z - 2 * z * u - z * u ^ 2) / u ^ 3 := by
        field_simp [hz_ne, hu_ne]
        ring
      rw [hId, div_lt_iff₀ (pow_pos hu 3)]
      have haux := exp_A_second_deriv_aux_pos hu
      have hm_pos : 0 < z * (u ^ 3 * Real.exp u / 3 + u ^ 2 + 2 * u + 2 - 2 * Real.exp u) :=
        mul_pos hz0 haux
      have hexpand : z * (u ^ 3 * Real.exp u / 3 + u ^ 2 + 2 * u + 2 - 2 * Real.exp u) =
          (z * Real.exp u) * (u ^ 3 / 3) + z * u ^ 2 + 2 * z * u + 2 * z - 2 * (z * Real.exp u) := by
        ring
      rw [hzx] at hexpand
      linarith
    -- Part 2: `B''(u) < -1 / 3`.
    have hfw1 : (11 : ℝ) / 18 < logMeanRecipDeriv w :=
      logMeanRecipDeriv_gt_eleven_eighteenths hw0 hw_half
    have hfw2 : logMeanRecipDeriv2 w < -(1 : ℝ) / 3 := by
      have hgt := neg_logMeanRecipDeriv2_gt hw0 (by dsimp [w]; linarith)
      have hw_inv : (1 : ℝ) / 3 ≤ 1 / (6 * w) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have hB_lt : z ^ 2 * logMeanRecipDeriv2 w - z * logMeanRecipDeriv w < -(1 : ℝ) / 3 := by
      have hz2 : (1 : ℝ) / 4 ≤ z ^ 2 := by nlinarith
      have t1 : z ^ 2 * logMeanRecipDeriv2 w < (1 / 4) * (-(1 : ℝ) / 3) := by
        nlinarith
      have t2 : (1 / 2) * ((11 : ℝ) / 18) < z * logMeanRecipDeriv w := by
        nlinarith
      linarith
    linarith
  -- Deduce `s''(u) > 0` and `(T ∘ exp ∘ neg)'(u) = -u s''(u) < 0` on `(0, ln 2]`.
  let su : ℝ → ℝ := fun u => (ru u)⁻¹
  let su1 : ℝ → ℝ := fun u => -(ru1 u) / (ru u) ^ 2
  let su2 : ℝ → ℝ := fun u => (2 * (ru1 u) ^ 2 - ru u * ru2 u) / (ru u) ^ 3
  have hru_pos : ∀ {u : ℝ}, 0 < u → 0 < ru u := by
    intro u hu
    have hm := hexp_mem hu
    exact add_pos (logMeanRecip_pos hm.1 hm.2) (logMeanRecip_pos (sub_pos.mpr hm.2) (by linarith [hm.1]))
  have hd_su : ∀ {u : ℝ}, 0 < u → HasDerivAt su (su1 u) u := by
    intro u hu
    exact (hd_ru hu).inv (ne_of_gt (hru_pos hu))
  have hd_su1 : ∀ {u : ℝ}, 0 < u → HasDerivAt su1 (su2 u) u := by
    intro u hu
    have hne : ru u ≠ 0 := ne_of_gt (hru_pos hu)
    have dnum : HasDerivAt (fun t : ℝ => -ru1 t) (-ru2 u) u := (hd_ru1 hu).neg
    have dden : HasDerivAt (fun t : ℝ => (ru t) ^ 2) (2 * ru u * ru1 u) u := by
      have := (hasDerivAt_pow 2 (ru u)).comp u (hd_ru hu)
      change HasDerivAt (fun t : ℝ => (ru t) ^ 2) (2 * (ru u) ^ (2 - 1) * ru1 u) u at this
      convert this using 1; ring
    have ddiv := dnum.div dden (pow_ne_zero 2 hne)
    change HasDerivAt su1 _ u at ddiv
    convert ddiv using 1; dsimp [su2]
    field_simp [hne]; ring
  let Tu : ℝ → ℝ := fun u => su u - u * su1 u
  have hTu_eq : ∀ {u : ℝ}, 0 < u → derivLogRatio (Real.exp (-u)) = Tu u := by
    intro u hu
    have hm := hexp_mem hu
    rw [derivLogRatio_eq_symm_add_deriv hm.1 hm.2]
    have hsu_eq : symmEntropyLogRatio (Real.exp (-u)) = su u :=
      symmEntropyLogRatio_eq_inv_recip hm.1 hm.2
    have hlog : -Real.log (Real.exp (-u)) = u := by rw [Real.log_exp]; ring
    -- Relate `su1 u` to `deriv symmEntropyLogRatio (exp (-u)) * (-exp (-u))`:
    have hdS_comp : HasDerivAt (fun t : ℝ => symmEntropyLogRatio (Real.exp (-t)))
        (deriv symmEntropyLogRatio (Real.exp (-u)) * (-Real.exp (-u))) u := by
      have h := (hasDerivAt_symmEntropyLogRatio hm.1 hm.2).differentiableAt.hasDerivAt.comp u (hd_exp_neg u)
      exact h
    have hdS_congr : HasDerivAt (fun t : ℝ => symmEntropyLogRatio (Real.exp (-t))) (su1 u) u := by
      refine (hd_su hu).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with t ht
      exact symmEntropyLogRatio_eq_inv_recip (hexp_mem ht).1 (hexp_mem ht).2
    have heq_d : su1 u = deriv symmEntropyLogRatio (Real.exp (-u)) * (-Real.exp (-u)) :=
      hdS_congr.unique hdS_comp
    dsimp [Tu]
    rw [hsu_eq, hlog, heq_d]
    ring
  have hd_Tu : ∀ {u : ℝ}, 0 < u → HasDerivAt Tu (-u * su2 u) u := by
    intro u hu
    have dm : HasDerivAt (fun t : ℝ => t * su1 t) (1 * su1 u + u * su2 u) u :=
      (hasDerivAt_id' u).mul (hd_su1 hu)
    have ds := (hd_su hu).sub dm
    change HasDerivAt Tu _ u at ds
    convert ds using 1; ring
  have hTu_anti : StrictAntiOn Tu (Ioc 0 (Real.log 2)) := by
    have hcont : ContinuousOn Tu (Ioc 0 (Real.log 2)) :=
      fun u hu => (hd_Tu hu.1).continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.log 2)) hcont ?_
    intro u hu
    rw [interior_Ioc] at hu
    rw [(hd_Tu hu.1).deriv]
    have hrp : 0 < ru u := hru_pos hu.1
    have hr2 : ru2 u < 0 := hru2_neg hu.1 (le_of_lt hu.2)
    have hsu2_pos : 0 < su2 u := by
      dsimp [su2]
      apply div_pos _ (pow_pos hrp 3)
      have hsq : 0 ≤ 2 * (ru1 u) ^ 2 := by positivity
      have hpr : 0 < -(ru u * ru2 u) := by nlinarith
      linarith
    nlinarith [hu.1, hsu2_pos]
  -- Transfer from `u = -ln z ∈ (0, ln 2]` back to `z ∈ [1/2, 1)`.
  intro z1 hz1 z2 hz2 hlt
  have hz1_pos : 0 < z1 := by linarith [hz1.1]
  have hz2_pos : 0 < z2 := by linarith [hz1.1]
  set u1 : ℝ := -Real.log z1
  set u2 : ℝ := -Real.log z2
  have hu2_pos : 0 < u2 := neg_pos.mpr (Real.log_neg hz2_pos hz2.2)
  have hu1_pos : 0 < u1 := neg_pos.mpr (Real.log_neg hz1_pos hz1.2)
  have hu_lt : u2 < u1 := neg_lt_neg (Real.log_lt_log hz1_pos hlt)
  have hu1_le : u1 ≤ Real.log 2 := by
    dsimp [u1]
    have hle : Real.log ((1 : ℝ) / 2) ≤ Real.log z1 := Real.log_le_log (by norm_num) hz1.1
    rw [one_div, Real.log_inv] at hle
    linarith
  have he1 : Real.exp (-u1) = z1 := by dsimp [u1]; rw [neg_neg, Real.exp_log hz1_pos]
  have he2 : Real.exp (-u2) = z2 := by dsimp [u2]; rw [neg_neg, Real.exp_log hz2_pos]
  have hT1 : derivLogRatio z1 = Tu u1 := by rw [← he1]; exact hTu_eq hu1_pos
  have hT2 : derivLogRatio z2 = Tu u2 := by rw [← he2]; exact hTu_eq hu2_pos
  rw [hT1, hT2]
  exact hTu_anti ⟨hu2_pos, le_of_lt (lt_of_lt_of_le hu_lt hu1_le)⟩ ⟨hu1_pos, hu1_le⟩ hu_lt

/-- Master 1-variable domination for `T`: for every `z ∈ (1/2, 1)` and `w ∈ [1 - z, z)`,
`T(w) < T(z)`. -/
lemma derivLogRatio_lt_of_mem_Ico {z w : ℝ} (hz_half : 1 / 2 < z) (hz1 : z < 1)
    (hw_lo : 1 - z ≤ w) (hw_hi : w < z) :
    derivLogRatio w < derivLogRatio z := by
  by_cases hw_half : (1 : ℝ) / 2 ≤ w
  · exact strictMonoOn_derivLogRatio_half ⟨hw_half, lt_trans hw_hi hz1⟩
      ⟨le_of_lt hz_half, hz1⟩ hw_hi
  · have hw_half : w < 1 / 2 := lt_of_not_ge hw_half
    have hw0 : 0 < w := by linarith
    have hw1 : w < 1 := by linarith
    have hz0 : 0 < z := by linarith
    rw [derivLogRatio_eq_symm_add_deriv hw0 hw1, derivLogRatio_eq_symm_add_deriv hz0 hz1]
    have hSw_d : deriv symmEntropyLogRatio w < 0 := deriv_symmEntropyLogRatio_neg hw0 hw_half
    have hSz_d : 0 < deriv symmEntropyLogRatio z := deriv_symmEntropyLogRatio_pos hz_half hz1
    have hlogw : 0 < (-Real.log w) * w :=
      mul_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) hw0
    have hlogz : 0 < (-Real.log z) * z :=
      mul_pos (neg_pos.mpr (Real.log_neg hz0 hz1)) hz0
    have hSw_le : symmEntropyLogRatio w ≤ symmEntropyLogRatio (1 - z) := by
      rcases eq_or_lt_of_le hw_lo with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (strictAntiOn_symmEntropyLogRatio_half
          ⟨sub_pos.mpr hz1, by linarith⟩ ⟨hw0, le_of_lt hw_half⟩ hlt)
    rw [symmEntropyLogRatio_symm] at hSw_le
    nlinarith


/-- Exponent-selection function `W_k(x) = (k - 1) + V(x) - k V(x^k)` for `k : ℕ`. -/
noncomputable def weightExpFn (k : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ) - 1) + entropyAuxV x - (k : ℝ) * entropyAuxV (x ^ k)

lemma mul_neg_log_weightExpFn_sub (k : ℕ) (x : ℝ) :
    (-Real.log x) * (weightExpFn k x - ((k : ℝ) - 1)) =
      symmEntropyLogRatio x - symmEntropyLogRatio (x ^ k) := by
  have hlogpow : -Real.log (x ^ k) = (k : ℝ) * (-Real.log x) := by
    rw [Real.log_pow]; ring
  rw [symmEntropyLogRatio_eq_mul_auxV, symmEntropyLogRatio_eq_mul_auxV, hlogpow]
  unfold weightExpFn
  ring

lemma weightExpFn_lt_of_pow_add_lt_one {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hsub : x ^ k + x < 1) :
    weightExpFn k x < (k : ℝ) - 1 := by
  have hk0 : k ≠ 0 := by omega
  have hxk_pos : 0 < x ^ k := pow_pos hx0 k
  have hxk_lt_x : x ^ k < x := by
    calc x ^ k ≤ x ^ 2 := pow_le_pow_of_le_one (le_of_lt hx0) (le_of_lt hx1) hk
    _ = x * x := sq x
    _ < 1 * x := mul_lt_mul_of_pos_right hx1 hx0
    _ = x := one_mul x
  have hS_lt : symmEntropyLogRatio x < symmEntropyLogRatio (x ^ k) := by
    by_cases hx_half : x ≤ 1 / 2
    · exact strictAntiOn_symmEntropyLogRatio_half
        ⟨hxk_pos, le_trans (le_of_lt hxk_lt_x) hx_half⟩ ⟨hx0, hx_half⟩ hxk_lt_x
    · have hx_gt : (1 : ℝ) / 2 < x := lt_of_not_ge hx_half
      have h1x_half : 1 - x < 1 / 2 := by linarith
      have hxk_lt_1x : x ^ k < 1 - x := by linarith
      have hlt := strictAntiOn_symmEntropyLogRatio_half
        ⟨hxk_pos, le_of_lt (lt_trans hxk_lt_1x h1x_half)⟩
        ⟨sub_pos.mpr hx1, le_of_lt h1x_half⟩ hxk_lt_1x
      rwa [symmEntropyLogRatio_symm] at hlt
  have hid := mul_neg_log_weightExpFn_sub k x
  have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hprod_neg : (-Real.log x) * (weightExpFn k x - ((k : ℝ) - 1)) < 0 := by linarith
  have hsub_neg : weightExpFn k x - ((k : ℝ) - 1) < 0 := by
    by_contra hge
    have hge' : 0 ≤ weightExpFn k x - ((k : ℝ) - 1) := le_of_not_gt hge
    nlinarith
  linarith

lemma weightExpFn_eq_of_pow_add_eq_one {k : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (heq : x ^ k + x = 1) :
    weightExpFn k x = (k : ℝ) - 1 := by
  have h1x : x ^ k = 1 - x := by linarith
  have hid := mul_neg_log_weightExpFn_sub k x
  rw [h1x, symmEntropyLogRatio_symm, sub_self] at hid
  have hlog_ne : Real.log x ≠ 0 := ne_of_lt (Real.log_neg hx0 hx1)
  have hzero : weightExpFn k x - ((k : ℝ) - 1) = 0 := (mul_eq_zero.mp hid).resolve_left (neg_ne_zero.mpr hlog_ne)
  linarith

lemma weightExpFn_ge_of_one_le_pow_add {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hge : 1 ≤ x ^ k + x) :
    (k : ℝ) - 1 ≤ weightExpFn k x := by
  have hxk_lt_x : x ^ k < x := by
    calc x ^ k ≤ x ^ 2 := pow_le_pow_of_le_one (le_of_lt hx0) (le_of_lt hx1) hk
    _ = x * x := sq x
    _ < 1 * x := mul_lt_mul_of_pos_right hx1 hx0
    _ = x := one_mul x
  have hx_half : (1 : ℝ) / 2 < x := by linarith
  have h1x_le : 1 - x ≤ x ^ k := by linarith
  have hS_ge : symmEntropyLogRatio (x ^ k) ≤ symmEntropyLogRatio x := by
    by_cases hxk_half : (1 : ℝ) / 2 ≤ x ^ k
    · exact le_of_lt (strictMonoOn_symmEntropyLogRatio_half
        ⟨hxk_half, lt_trans hxk_lt_x hx1⟩ ⟨le_of_lt hx_half, hx1⟩ hxk_lt_x)
    · have hxk_lt : x ^ k < 1 / 2 := lt_of_not_ge hxk_half
      have hle : symmEntropyLogRatio (x ^ k) ≤ symmEntropyLogRatio (1 - x) := by
        rcases eq_or_lt_of_le h1x_le with hEq | hLt
        · rw [hEq]
        · exact le_of_lt (strictAntiOn_symmEntropyLogRatio_half
            ⟨sub_pos.mpr hx1, le_trans h1x_le (le_of_lt hxk_lt)⟩
            ⟨pow_pos hx0 k, le_of_lt hxk_lt⟩ hLt)
      rwa [symmEntropyLogRatio_symm] at hle
  have hid := mul_neg_log_weightExpFn_sub k x
  have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hprod_nonneg : 0 ≤ (-Real.log x) * (weightExpFn k x - ((k : ℝ) - 1)) := by linarith
  by_contra hlt
  have hneg : weightExpFn k x - ((k : ℝ) - 1) < 0 := by linarith
  nlinarith

lemma hasDerivAt_weightExpFn {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (weightExpFn k)
      ((derivLogRatio x - derivLogRatio (x ^ k)) / (x * (-Real.log x) ^ 2)) x := by
  have hxk0 : 0 < x ^ k := pow_pos hx0 k
  have hxk1 : x ^ k < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 (by omega)
  have dV1 := (hasDerivAt_entropyAuxV hx0 hx1).differentiableAt.hasDerivAt
  have dpow : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x := hasDerivAt_pow k x
  have dV2 : HasDerivAt (fun t : ℝ => entropyAuxV (t ^ k))
      (deriv entropyAuxV (x ^ k) * ((k : ℝ) * x ^ (k - 1))) x :=
    (hasDerivAt_entropyAuxV hxk0 hxk1).differentiableAt.hasDerivAt.comp x dpow
  have dW : HasDerivAt (weightExpFn k)
      (0 + deriv entropyAuxV x - (k : ℝ) * (deriv entropyAuxV (x ^ k) * ((k : ℝ) * x ^ (k - 1)))) x :=
    ((hasDerivAt_const x ((k : ℝ) - 1)).add dV1).sub (dV2.const_mul (k : ℝ))
  convert dW using 1
  unfold derivLogRatio
  have hlogpow : -Real.log (x ^ k) = (k : ℝ) * (-Real.log x) := by rw [Real.log_pow]; ring
  rw [hlogpow]
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have hlog_ne : Real.log x ≠ 0 := ne_of_lt (Real.log_neg hx0 hx1)
  have hpow_split : x ^ k = x * x ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [hpow_split]
  field_simp [hx_ne, hlog_ne]
  ring

/-- For every `k ≥ 2`, `W_k` has strictly positive derivative at every `x ∈ (0, 1)` with `1 ≤ x^k + x`. -/
lemma deriv_weightExpFn_pos {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hge : 1 ≤ x ^ k + x) :
    0 < deriv (weightExpFn k) x := by
  rw [(hasDerivAt_weightExpFn hk hx0 hx1).deriv]
  have hxk_lt_x : x ^ k < x := by
    calc x ^ k ≤ x ^ 2 := pow_le_pow_of_le_one (le_of_lt hx0) (le_of_lt hx1) hk
    _ = x * x := sq x
    _ < 1 * x := mul_lt_mul_of_pos_right hx1 hx0
    _ = x := one_mul x
  have hx_half : (1 : ℝ) / 2 < x := by linarith
  have hT := derivLogRatio_lt_of_mem_Ico hx_half hx1 (by linarith) hxk_lt_x
  have hden : 0 < x * (-Real.log x) ^ 2 :=
    mul_pos hx0 (sq_pos_of_pos (neg_pos.mpr (Real.log_neg hx0 hx1)))
  exact div_pos (sub_pos.mpr hT) hden

lemma strictMonoOn_weightExpFn_of_supercrit {k : ℕ} (hk : 2 ≤ k) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hge : 1 ≤ x₀ ^ k + x₀) :
    StrictMonoOn (weightExpFn k) (Ico x₀ 1) := by
  have hsuper : ∀ x ∈ Ico x₀ 1, 1 ≤ x ^ k + x := by
    intro x hx
    have hpow : x₀ ^ k ≤ x ^ k := pow_le_pow_left₀ (le_of_lt hx₀0) hx.1 k
    linarith [hx.1]
  have hcont : ContinuousOn (weightExpFn k) (Ico x₀ 1) := by
    intro x hx
    exact (hasDerivAt_weightExpFn hk (lt_of_lt_of_le hx₀0 hx.1) hx.2).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ico x₀ 1) hcont ?_
  intro x hx
  rw [interior_Ico] at hx
  exact deriv_weightExpFn_pos hk (lt_trans hx₀0 hx.1) hx.2 (hsuper x ⟨le_of_lt hx.1, hx.2⟩)

/-! ### Section 4: Diagonal Minimality, S-Shaped Truncation, and Mean-Constrained Multivariate Bound -/

/-- First-order Bernoulli inequality `(1 - δ)^n ≥ 1 - n δ` for `δ ∈ [0, 1]`. -/
lemma one_sub_mul_le_pow_one_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := one_sub_mul_le_pow_one_sub hδ0 hδ1 n
      have h1d : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
      have hmul : (1 - (n : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ n * (1 - δ) :=
        mul_le_mul_of_nonneg_right ih h1d
      have hsq : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Second-order Bernoulli upper bound `(1 - δ)^n ≤ 1 - n δ + n(n-1)/2 · δ^2` for `δ ∈ [0, 1]`. -/
lemma pow_one_sub_le_quad {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ n : ℕ, (1 - δ) ^ n ≤ 1 - (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2
  | 0 => by simp
  | n + 1 => by
      have ih := pow_one_sub_le_quad hδ0 hδ1 n
      have h1d : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
      have hmul : (1 - δ) ^ n * (1 - δ) ≤
          (1 - (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2) * (1 - δ) :=
        mul_le_mul_of_nonneg_right ih h1d
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        rcases n with _ | m
        · simp
        · push_cast
          ring_nf
          positivity
      have hcub : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 3 := by
        have hd3 : 0 ≤ δ ^ 3 := pow_nonneg hδ0 3
        nlinarith
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith

lemma mul_neg_log_lt_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (-Real.log x) < binEntropy x := by
  have h1mx_lt1 : 1 - x < 1 := sub_lt_self 1 hx0
  have hlog2 : Real.log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx1) h1mx_lt1
  have hpos : 0 < -(1 - x) * Real.log (1 - x) := by nlinarith
  unfold binEntropy
  linarith

lemma binEntropy_le_mul_neg_log_add_one {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    binEntropy x ≤ x * (-Real.log x + 1) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hinv : 0 < (1 - x)⁻¹ := inv_pos.mpr h1x
  have hlog_inv : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog_inv
  have hmul : (1 - x) * (-Real.log (1 - x)) ≤ (1 - x) * ((1 - x)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hlog_inv (le_of_lt h1x)
  have hsimp : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
    have hne : 1 - x ≠ 0 := ne_of_gt h1x
    field_simp [hne]; ring
  rw [hsimp] at hmul
  unfold binEntropy
  linarith

lemma binEntropy_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binEntropy x ≤ 1 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · simp
    · have h1 : x * (-Real.log x) ≤ 1 - x := by
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0')
        rw [Real.log_inv] at hl
        have hm := mul_le_mul_of_nonneg_left hl (le_of_lt hx0')
        have hne : x ≠ 0 := ne_of_gt hx0'
        have hs : x * (x⁻¹ - 1) = 1 - x := by field_simp [hne]
        linarith
      have h2 : (1 - x) * (-Real.log (1 - x)) ≤ x := by
        have h1x : 0 < 1 - x := sub_pos.mpr hx1'
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
        rw [Real.log_inv] at hl
        have hm := mul_le_mul_of_nonneg_left hl (le_of_lt h1x)
        have hne : 1 - x ≠ 0 := ne_of_gt h1x
        have hs : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp [hne]; ring
        linarith
      unfold binEntropy
      linarith

/-- Power-weighted diagonal ratio `q_{k, p}(x) = h(x^k) / (k x^{(k-1)p} h(x))`. -/
noncomputable def diagPowerRatio (k : ℕ) (p x : ℝ) : ℝ :=
  binEntropy (x ^ k) / ((k : ℝ) * x ^ (((k : ℝ) - 1) * p) * binEntropy x)

/-- Unweighted diagonal entropy power ratio `R_k(x) = h(x^k) / h(x)`. -/
noncomputable def entropyPowerRatio (k : ℕ) (x : ℝ) : ℝ :=
  binEntropy (x ^ k) / binEntropy x

/-- Logarithm of `diagPowerRatio k p x` on `(0, 1)`. -/
noncomputable def logDiagPowerRatio (k : ℕ) (p x : ℝ) : ℝ :=
  Real.log (binEntropy (x ^ k)) - Real.log (k : ℝ) -
    ((k : ℝ) - 1) * p * Real.log x - Real.log (binEntropy x)

lemma exp_logDiagPowerRatio {k : ℕ} (hk : 2 ≤ k) (p : ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    Real.exp (logDiagPowerRatio k p x) = diagPowerRatio k p x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hxk0 : 0 < x ^ k := pow_pos hx0 k
  have hxk1 : x ^ k < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 (by omega)
  have hh1 : 0 < binEntropy x := binEntropy_pos hx0 hx1
  have hhk : 0 < binEntropy (x ^ k) := binEntropy_pos hxk0 hxk1
  unfold logDiagPowerRatio diagPowerRatio
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log hhk, Real.exp_neg, Real.exp_log hk_pos,
    Real.exp_neg, Real.exp_neg, Real.exp_log hh1]
  have hrpow : x ^ (((k : ℝ) - 1) * p) = Real.exp (((k : ℝ) - 1) * p * Real.log x) := by
    rw [Real.rpow_def_of_pos hx0]
    ring_nf
  rw [hrpow]
  have hne1 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hne2 : Real.exp (((k : ℝ) - 1) * p * Real.log x) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hne3 : binEntropy x ≠ 0 := ne_of_gt hh1
  field_simp [hne1, hne2, hne3]

lemma hasDerivAt_logDiagPowerRatio {k : ℕ} (hk : 2 ≤ k) (p : ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (logDiagPowerRatio k p)
      ((weightExpFn k x - ((k : ℝ) - 1) * p) / x) x := by
  have hxk0 : 0 < x ^ k := pow_pos hx0 k
  have hxk1 : x ^ k < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 (by omega)
  have hh1 : 0 < binEntropy x := binEntropy_pos hx0 hx1
  have hhk : 0 < binEntropy (x ^ k) := binEntropy_pos hxk0 hxk1
  have dpow : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x := hasDerivAt_pow k x
  have dh_pow : HasDerivAt (fun t : ℝ => binEntropy (t ^ k))
      ((Real.log (1 - x ^ k) - Real.log (x ^ k)) * ((k : ℝ) * x ^ (k - 1))) x :=
    (hasDerivAt_binEntropy hxk0 hxk1).comp x dpow
  have d1 : HasDerivAt (fun t : ℝ => Real.log (binEntropy (t ^ k)))
      (((Real.log (1 - x ^ k) - Real.log (x ^ k)) * ((k : ℝ) * x ^ (k - 1))) / binEntropy (x ^ k)) x := by
    have h := (Real.hasDerivAt_log (ne_of_gt hhk)).comp x dh_pow
    change HasDerivAt (fun t : ℝ => Real.log (binEntropy (t ^ k)))
      ((binEntropy (x ^ k))⁻¹ * ((Real.log (1 - x ^ k) - Real.log (x ^ k)) * ((k : ℝ) * x ^ (k - 1)))) x at h
    convert h using 1; ring
  have d2 : HasDerivAt (fun _ : ℝ => Real.log (k : ℝ)) 0 x := hasDerivAt_const x _
  have d3 : HasDerivAt (fun t : ℝ => ((k : ℝ) - 1) * p * Real.log t)
      (((k : ℝ) - 1) * p * x⁻¹) x := (Real.hasDerivAt_log (ne_of_gt hx0)).const_mul _
  have d4 : HasDerivAt (fun t : ℝ => Real.log (binEntropy t))
      ((Real.log (1 - x) - Real.log x) / binEntropy x) x := by
    have h := (Real.hasDerivAt_log (ne_of_gt hh1)).comp x (hasDerivAt_binEntropy hx0 hx1)
    change HasDerivAt (fun t : ℝ => Real.log (binEntropy t))
      ((binEntropy x)⁻¹ * (Real.log (1 - x) - Real.log x)) x at h
    convert h using 1; ring
  have dtot := ((d1.sub d2).sub d3).sub d4
  change HasDerivAt (logDiagPowerRatio k p) _ x at dtot
  convert dtot using 1
  have hpow_split : x * x ^ (k - 1) = x ^ k := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ']
  have hid1 : x * (Real.log (1 - x) - Real.log x) = binEntropy x + Real.log (1 - x) :=
    mul_deriv_binEntropy
  have hidk : x ^ k * (Real.log (1 - x ^ k) - Real.log (x ^ k)) =
      binEntropy (x ^ k) + Real.log (1 - x ^ k) := mul_deriv_binEntropy
  unfold weightExpFn entropyAuxV
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have hh1_ne : binEntropy x ≠ 0 := ne_of_gt hh1
  have hhk_ne : binEntropy (x ^ k) ≠ 0 := ne_of_gt hhk
  have hnumk : (Real.log (1 - x ^ k) - Real.log (x ^ k)) * ((k : ℝ) * x ^ (k - 1)) * x =
      (k : ℝ) * (binEntropy (x ^ k) + Real.log (1 - x ^ k)) := by
    calc (Real.log (1 - x ^ k) - Real.log (x ^ k)) * ((k : ℝ) * x ^ (k - 1)) * x
        = (k : ℝ) * ((x * x ^ (k - 1)) * (Real.log (1 - x ^ k) - Real.log (x ^ k))) := by ring
      _ = (k : ℝ) * (x ^ k * (Real.log (1 - x ^ k) - Real.log (x ^ k))) := by rw [hpow_split]
      _ = (k : ℝ) * (binEntropy (x ^ k) + Real.log (1 - x ^ k)) := by rw [hidk]
  field_simp [hx_ne, hh1_ne, hhk_ne]
  nlinarith [hid1, hnumk]

/-- Global minimality and `< 1` bound for `diagPowerRatio k p` at any supercritical `x₀`. -/
theorem diagPowerRatio_min_and_lt_one {k : ℕ} (hk : 2 ≤ k) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) (hge : 1 ≤ x₀ ^ k + x₀) :
    let p := weightExpFn k x₀ / ((k : ℝ) - 1)
    1 ≤ p ∧ 0 < diagPowerRatio k p x₀ ∧ diagPowerRatio k p x₀ < 1 ∧
      (∀ x : ℝ, 0 < x → x < 1 → diagPowerRatio k p x₀ ≤ diagPowerRatio k p x) := by
  intro p
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1_pos
  have hp_mul : ((k : ℝ) - 1) * p = weightExpFn k x₀ := by
    dsimp [p]; field_simp [hk1_ne]
  have hW_ge : (k : ℝ) - 1 ≤ weightExpFn k x₀ :=
    weightExpFn_ge_of_one_le_pow_add hk hx₀0 hx₀1 hge
  have hp1 : 1 ≤ p := by
    dsimp [p]
    rwa [le_div_iff₀ hk1_pos, one_mul]
  have hq_pos : 0 < diagPowerRatio k p x₀ := by
    rw [← exp_logDiagPowerRatio hk p hx₀0 hx₀1]
    exact Real.exp_pos _
  have h_anti : StrictAntiOn (logDiagPowerRatio k p) (Ioc 0 x₀) := by
    have hcont : ContinuousOn (logDiagPowerRatio k p) (Ioc 0 x₀) := by
      intro x hx
      exact (hasDerivAt_logDiagPowerRatio hk p hx.1 (lt_of_le_of_lt hx.2 hx₀1)).continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x₀) hcont ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_logDiagPowerRatio hk p hx.1 (lt_trans hx.2 hx₀1)).deriv]
    have hW_lt : weightExpFn k x < weightExpFn k x₀ := by
      by_cases hsub : x ^ k + x < 1
      · exact lt_of_lt_of_le (weightExpFn_lt_of_pow_add_lt_one hk hx.1 (lt_trans hx.2 hx₀1) hsub) hW_ge
      · have hsup_x : 1 ≤ x ^ k + x := le_of_not_gt hsub
        exact strictMonoOn_weightExpFn_of_supercrit hk hx.1 hsup_x
          ⟨le_refl x, lt_trans hx.2 hx₀1⟩ ⟨le_of_lt hx.2, hx₀1⟩ hx.2
    rw [hp_mul]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hW_lt) hx.1
  have h_mono : StrictMonoOn (logDiagPowerRatio k p) (Ico x₀ 1) := by
    have hcont : ContinuousOn (logDiagPowerRatio k p) (Ico x₀ 1) := by
      intro x hx
      exact (hasDerivAt_logDiagPowerRatio hk p (lt_of_lt_of_le hx₀0 hx.1) hx.2).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ico x₀ 1) hcont ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_logDiagPowerRatio hk p (lt_trans hx₀0 hx.1) hx.2).deriv]
    have hW_gt : weightExpFn k x₀ < weightExpFn k x :=
      strictMonoOn_weightExpFn_of_supercrit hk hx₀0 hge
        ⟨le_refl x₀, hx₀1⟩ ⟨le_of_lt hx.1, hx.2⟩ hx.1
    rw [hp_mul]
    exact div_pos (sub_pos.mpr hW_gt) (lt_trans hx₀0 hx.1)
  have hmin : ∀ x : ℝ, 0 < x → x < 1 → diagPowerRatio k p x₀ ≤ diagPowerRatio k p x := by
    intro x hx0 hx1
    rw [← exp_logDiagPowerRatio hk p hx₀0 hx₀1, ← exp_logDiagPowerRatio hk p hx0 hx1]
    apply Real.exp_le_exp.mpr
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · exact le_of_lt (h_anti ⟨hx0, le_of_lt hlt⟩ ⟨hx₀0, le_refl x₀⟩ hlt)
    · exact le_refl _
    · exact le_of_lt (h_mono ⟨le_refl x₀, hx₀1⟩ ⟨le_of_lt hgt, hx1⟩ hgt)
  have hlt_one : diagPowerRatio k p x₀ < 1 := by
    by_contra hge1
    have hq0_ge1 : 1 ≤ diagPowerRatio k p x₀ := le_of_not_gt hge1
    let x₁ : ℝ := (x₀ + 1) / 2
    have hx₁_gt : x₀ < x₁ := by dsimp [x₁]; linarith
    have hx₁1 : x₁ < 1 := by dsimp [x₁]; linarith
    have hx₁0 : 0 < x₁ := lt_trans hx₀0 hx₁_gt
    have hq1_gt : diagPowerRatio k p x₀ < diagPowerRatio k p x₁ := by
      rw [← exp_logDiagPowerRatio hk p hx₀0 hx₀1, ← exp_logDiagPowerRatio hk p hx₁0 hx₁1]
      exact Real.exp_lt_exp.mpr (h_mono ⟨le_refl x₀, hx₀1⟩ ⟨le_of_lt hx₁_gt, hx₁1⟩ hx₁_gt)
    let ε : ℝ := (diagPowerRatio k p x₁ - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let a : ℝ := ((k : ℝ) - 1) * p
    have ha_pos : 0 < a := mul_pos hk1_pos (lt_of_lt_of_le zero_lt_one hp1)
    let N : ℕ := Nat.ceil a
    have ha_le_N : a ≤ (N : ℝ) := Nat.le_ceil a
    let M : ℝ := max (max (2 / (1 - x₁)) (2 * (N : ℝ) + 2))
      (((1 + 2 * ε) * (N : ℝ) + 2) / (2 * ε))
    have hM_ge1 : 2 / (1 - x₁) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM_ge2 : 2 * (N : ℝ) + 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hM_ge3 : ((1 + 2 * ε) * (N : ℝ) + 2) / (2 * ε) ≤ M := le_max_right _ _
    have hM_pos : 0 < M := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    let δ : ℝ := Real.exp (-M)
    have hδ_pos : 0 < δ := Real.exp_pos (-M)
    have hδ_lt_invM : δ < 1 / M := by
      have hexpM : M + 1 < Real.exp M := by
        have := Real.add_one_lt_exp (ne_of_gt hM_pos)
        linarith
      have hM_lt : M < Real.exp M := by linarith
      dsimp [δ]
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ hM_pos hM_lt
    have hδ_lt1 : δ < 1 := by
      have : 1 / M ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      linarith
    have hx_gt_x₁ : x₁ < 1 - δ := by
      have h1x₁ : 0 < 1 - x₁ := sub_pos.mpr hx₁1
      have hinv : 1 / M ≤ (1 - x₁) / 2 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        have := (div_le_iff₀ h1x₁).mp hM_ge1
        linarith
      linarith
    have hx_lt1 : 1 - δ < 1 := by linarith
    have hx_pos : 0 < 1 - δ := lt_trans hx₁0 hx_gt_x₁
    have hq_ge : 1 + 2 * ε ≤ diagPowerRatio k p (1 - δ) := by
      have hmono_x : diagPowerRatio k p x₁ ≤ diagPowerRatio k p (1 - δ) := by
        rw [← exp_logDiagPowerRatio hk p hx₁0 hx₁1, ← exp_logDiagPowerRatio hk p hx_pos hx_lt1]
        exact Real.exp_le_exp.mpr (le_of_lt (h_mono ⟨le_of_lt hx₁_gt, hx₁1⟩
          ⟨le_of_lt (lt_trans hx₁_gt hx_gt_x₁), hx_lt1⟩ hx_gt_x₁))
      dsimp [ε] at *
      linarith
    let s : ℝ := 1 - (1 - δ) ^ k
    have hs_ge_δ : δ ≤ s := by
      dsimp [s]
      have : (1 - δ) ^ k ≤ (1 - δ) ^ 1 :=
        pow_le_pow_of_le_one (le_of_lt hx_pos) (le_of_lt hx_lt1) (by omega)
      rw [pow_one] at this
      linarith
    have hs_pos : 0 < s := lt_of_lt_of_le hδ_pos hs_ge_δ
    have hs_lt1 : s < 1 := by
      dsimp [s]
      have : 0 < (1 - δ) ^ k := pow_pos hx_pos k
      linarith
    have hs_le_kδ : s ≤ (k : ℝ) * δ := by
      dsimp [s]
      have := one_sub_mul_le_pow_one_sub (le_of_lt hδ_pos) (le_of_lt hδ_lt1) k
      linarith
    have hlog_δ : -Real.log δ = M := by dsimp [δ]; rw [Real.log_exp]; ring
    have hnum_ub : binEntropy ((1 - δ) ^ k) ≤ (k : ℝ) * δ * (M + 1) := by
      have hsym : binEntropy ((1 - δ) ^ k) = binEntropy s := by
        dsimp [s]; rw [← binEntropy_symm]
      rw [hsym]
      have hub := binEntropy_le_mul_neg_log_add_one hs_pos hs_lt1
      have hlog_le : -Real.log s + 1 ≤ M + 1 := by
        have := Real.log_le_log hδ_pos hs_ge_δ
        linarith [hlog_δ]
      have hlog_s_pos : 0 < -Real.log s + 1 := by
        have := Real.log_neg hs_pos hs_lt1
        linarith
      calc binEntropy s ≤ s * (-Real.log s + 1) := hub
        _ ≤ ((k : ℝ) * δ) * (M + 1) :=
            mul_le_mul hs_le_kδ hlog_le (le_of_lt hlog_s_pos) (by positivity)
        _ = (k : ℝ) * δ * (M + 1) := by ring
    have hden_h : δ * M < binEntropy (1 - δ) := by
      rw [binEntropy_symm]
      have := mul_neg_log_lt_binEntropy hδ_pos hδ_lt1
      rwa [hlog_δ] at this
    have hrpow_ge : 1 - (N : ℝ) / M ≤ (1 - δ) ^ a := by
      have hpow_le : (1 - δ) ^ (N : ℝ) ≤ (1 - δ) ^ a :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos (le_of_lt hx_lt1) ha_le_N
      rw [Real.rpow_natCast] at hpow_le
      have hbern := one_sub_mul_le_pow_one_sub (le_of_lt hδ_pos) (le_of_lt hδ_lt1) N
      have hNd : (N : ℝ) * δ ≤ (N : ℝ) / M := by
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left (le_of_lt hδ_lt_invM) hN0
      linarith
    have h1NM_pos : 0 < 1 - (N : ℝ) / M := by
      rw [sub_pos, div_lt_one hM_pos]
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hden_lb : (k : ℝ) * (1 - (N : ℝ) / M) * (δ * M) ≤
        (k : ℝ) * (1 - δ) ^ a * binEntropy (1 - δ) := by
      have h1 : (1 - (N : ℝ) / M) * (δ * M) ≤ (1 - δ) ^ a * binEntropy (1 - δ) :=
        mul_le_mul hrpow_ge (le_of_lt hden_h) (mul_pos hδ_pos hM_pos).le
          (Real.rpow_pos_of_pos hx_pos a).le
      nlinarith
    have hden_pos : 0 < (k : ℝ) * (1 - (N : ℝ) / M) * (δ * M) :=
      mul_pos (mul_pos hk_pos h1NM_pos) (mul_pos hδ_pos hM_pos)
    have hq_ub : diagPowerRatio k p (1 - δ) ≤ (1 + 1 / M) / (1 - (N : ℝ) / M) := by
      unfold diagPowerRatio
      change binEntropy ((1 - δ) ^ k) / ((k : ℝ) * (1 - δ) ^ a * binEntropy (1 - δ)) ≤ _
      calc binEntropy ((1 - δ) ^ k) / ((k : ℝ) * (1 - δ) ^ a * binEntropy (1 - δ))
          ≤ ((k : ℝ) * δ * (M + 1)) / ((k : ℝ) * (1 - (N : ℝ) / M) * (δ * M)) :=
            div_le_div₀ (by positivity) hnum_ub hden_pos hden_lb
        _ = (1 + 1 / M) / (1 - (N : ℝ) / M) := by
            have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
            have hd_ne : δ ≠ 0 := ne_of_gt hδ_pos
            have hM_ne : M ≠ 0 := ne_of_gt hM_pos
            have h1_ne : 1 - (N : ℝ) / M ≠ 0 := ne_of_gt h1NM_pos
            field_simp [hk_ne, hd_ne, hM_ne, h1_ne]
    have hstrict : (1 + 1 / M) / (1 - (N : ℝ) / M) < 1 + 2 * ε := by
      rw [div_lt_iff₀ h1NM_pos]
      have h2ε : 0 < 2 * ε := by linarith
      have hmulM : (1 + 2 * ε) * (N : ℝ) + 2 ≤ M * (2 * ε) :=
        (div_le_iff₀ h2ε).mp hM_ge3
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have hdiv : ((1 + 2 * ε) * (N : ℝ) + 1) / M < 2 * ε := by
        rw [div_lt_iff₀ hM_pos]
        linarith
      have hexp_alg : (1 + 2 * ε) * (1 - (N : ℝ) / M) - (1 + 1 / M) =
          2 * ε - ((1 + 2 * ε) * (N : ℝ) + 1) / M := by
        field_simp [hM_ne]; ring
      linarith
    linarith
  exact ⟨hp1, hq_pos, hlt_one, hmin⟩

/-! ### Section 4B: Unweighted `entropyPowerRatio` monotonicity and critical root -/

lemma strictMonoOn_binEntropy_half : StrictMonoOn binEntropy (Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) (continuousOn_binEntropy _) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_binEntropy hx.1 (by linarith [hx.2])).deriv]
  have hlt : x < 1 - x := by linarith [hx.2]
  exact sub_pos.mpr (Real.log_lt_log hx.1 hlt)

lemma entropyPowerRatio_lt_one_of_pow_add_lt_one {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hsub : x ^ k + x < 1) :
    entropyPowerRatio k x < 1 := by
  unfold entropyPowerRatio
  rw [div_lt_one (binEntropy_pos hx0 hx1)]
  have hxk0 : 0 < x ^ k := pow_pos hx0 k
  have hxk_lt_x : x ^ k < x := by
    calc x ^ k ≤ x ^ 2 := pow_le_pow_of_le_one (le_of_lt hx0) (le_of_lt hx1) hk
      _ = x * x := sq x
      _ < 1 * x := mul_lt_mul_of_pos_right hx1 hx0
      _ = x := one_mul x
  by_cases hhalf : x ≤ 1 / 2
  · exact strictMonoOn_binEntropy_half
      ⟨le_of_lt hxk0, le_trans (le_of_lt hxk_lt_x) hhalf⟩ ⟨le_of_lt hx0, hhalf⟩ hxk_lt_x
  · have h1x_lt : 1 - x < 1 / 2 := by linarith
    have hxk_lt : x ^ k < 1 - x := by linarith
    have hlt := strictMonoOn_binEntropy_half
      ⟨le_of_lt hxk0, le_of_lt (lt_trans hxk_lt h1x_lt)⟩
      ⟨le_of_lt (sub_pos.mpr hx1), le_of_lt h1x_lt⟩ hxk_lt
    rwa [binEntropy_symm] at hlt

lemma entropyPowerRatio_eq_one_of_pow_add_eq_one {k : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (heq : x ^ k + x = 1) :
    entropyPowerRatio k x = 1 := by
  unfold entropyPowerRatio
  have h1x : x ^ k = 1 - x := by linarith
  rw [h1x, binEntropy_symm]
  exact div_self (ne_of_gt (binEntropy_pos hx0 hx1))

lemma entropyPowerRatio_eq_mul_diagPowerRatio_zero {k : ℕ} (hk : 2 ≤ k) {x : ℝ} :
    entropyPowerRatio k x = (k : ℝ) * diagPowerRatio k 0 x := by
  unfold entropyPowerRatio diagPowerRatio
  rw [mul_zero, Real.rpow_zero, mul_one]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp [hk0]

lemma strictMonoOn_entropyPowerRatio_of_supercrit {k : ℕ} (hk : 2 ≤ k) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hge : 1 ≤ x₀ ^ k + x₀) :
    StrictMonoOn (entropyPowerRatio k) (Ico x₀ 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog_mono : StrictMonoOn (logDiagPowerRatio k 0) (Ico x₀ 1) := by
    have hcont : ContinuousOn (logDiagPowerRatio k 0) (Ico x₀ 1) := by
      intro x hx
      exact (hasDerivAt_logDiagPowerRatio hk 0 (lt_of_lt_of_le hx₀0 hx.1) hx.2).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ico x₀ 1) hcont ?_
    intro x hx
    rw [interior_Ico] at hx
    have hx_pos : 0 < x := lt_trans hx₀0 hx.1
    rw [(hasDerivAt_logDiagPowerRatio hk 0 hx_pos hx.2).deriv, mul_zero, sub_zero]
    have hpow : x₀ ^ k ≤ x ^ k := pow_le_pow_left₀ (le_of_lt hx₀0) (le_of_lt hx.1) k
    have hW : (k : ℝ) - 1 ≤ weightExpFn k x :=
      weightExpFn_ge_of_one_le_pow_add hk hx_pos hx.2 (by linarith [hx.1])
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact div_pos (lt_of_lt_of_le hk1 hW) hx_pos
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀0 hx.1
  have hy_pos : 0 < y := lt_of_lt_of_le hx₀0 hy.1
  rw [entropyPowerRatio_eq_mul_diagPowerRatio_zero hk,
    entropyPowerRatio_eq_mul_diagPowerRatio_zero hk,
    ← exp_logDiagPowerRatio hk 0 hx_pos hx.2,
    ← exp_logDiagPowerRatio hk 0 hy_pos hy.2]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (hlog_mono hx hy hxy)) hk_pos

/-- Existence of the unique critical root `x_k^* ∈ (1/2, 1)` solving `x^k + x = 1` for `k ≥ 2`. -/
lemma exists_crit_root (k : ℕ) (hk : 2 ≤ k) :
    ∃ x_star : ℝ, (1 : ℝ) / 2 < x_star ∧ x_star < 1 ∧ x_star ^ k + x_star = 1 ∧
      (∀ y : ℝ, 0 < y → y < x_star → y ^ k + y < 1) ∧
      (∀ y : ℝ, x_star ≤ y → 1 ≤ y ^ k + y) := by
  let g : ℝ → ℝ := fun x => x ^ k + x
  have hcont : ContinuousOn g (Icc (1 / 2) 1) :=
    ((continuous_pow k).add continuous_id).continuousOn
  have hg_half : g (1 / 2) < 1 := by
    dsimp [g]
    have : ((1 : ℝ) / 2) ^ k ≤ ((1 : ℝ) / 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
  have hg_one : (1 : ℝ) < g 1 := by dsimp [g]; norm_num
  have hmem : (1 : ℝ) ∈ Icc (g (1 / 2)) (g 1) := ⟨le_of_lt hg_half, le_of_lt hg_one⟩
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) / 2 ≤ 1) hcont hmem with ⟨x_star, hx_mem, hgx⟩
  have hx_gt : (1 : ℝ) / 2 < x_star := by
    rcases eq_or_lt_of_le hx_mem.1 with hEq | hLt
    · exfalso; rw [← hEq] at hgx; linarith
    · exact hLt
  have hx_lt : x_star < 1 := by
    rcases eq_or_lt_of_le hx_mem.2 with hEq | hLt
    · exfalso; rw [hEq] at hgx; linarith
    · exact hLt
  refine ⟨x_star, hx_gt, hx_lt, hgx, ?_, ?_⟩
  · intro y hy0 hy_lt
    have hpow : y ^ k ≤ x_star ^ k := pow_le_pow_left₀ (le_of_lt hy0) (le_of_lt hy_lt) k
    dsimp [g] at hgx
    linarith
  · intro y hy_ge
    have hx0 : 0 ≤ x_star := by linarith
    have hpow : x_star ^ k ≤ y ^ k := pow_le_pow_left₀ hx0 hy_ge k
    dsimp [g] at hgx
    linarith

/-- Explicit closed-form positive frequency threshold `δ_k(c) = exp(-k(k + ln k + 1) / ((k-1)c))`
satisfying `1 ≤ (1 - δ)^k + (1 - δ)` and `k - (k - 1) c < entropyPowerRatio k (1 - δ)`. -/
theorem entropyPowerRatio_closed_form_gt {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    let δ := Real.exp (-((k : ℝ) * ((k : ℝ) + Real.log (k : ℝ) + 1) / (((k : ℝ) - 1) * c)))
    0 < δ ∧ δ < 1 ∧ 1 ≤ (1 - δ) ^ k + (1 - δ) ∧
      (k : ℝ) - ((k : ℝ) - 1) * c < entropyPowerRatio k (1 - δ) := by
  intro δ
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  let u : ℝ := (k : ℝ) * ((k : ℝ) + Real.log (k : ℝ) + 1) / (((k : ℝ) - 1) * c)
  have hkc_lt_k : ((k : ℝ) - 1) * c < (k : ℝ) := by
    calc ((k : ℝ) - 1) * c ≤ ((k : ℝ) - 1) * 1 := mul_le_mul_of_nonneg_left hc1 (le_of_lt hk1_pos)
      _ < (k : ℝ) := by linarith
  have hkc_pos : 0 < ((k : ℝ) - 1) * c := mul_pos hk1_pos hc0
  have hu_gt : (k : ℝ) + Real.log (k : ℝ) + 1 < u := by
    dsimp [u]
    rw [lt_div_iff₀ hkc_pos]
    have hB_pos : 0 < (k : ℝ) + Real.log (k : ℝ) + 1 := by linarith
    nlinarith
  have hu_pos : 0 < u := by linarith
  have hδ_eq : δ = Real.exp (-u) := rfl
  have hδ_pos : 0 < δ := Real.exp_pos (-u)
  have hδ_lt_inv : δ < 1 / (u + 1) := by
    rw [hδ_eq, Real.exp_neg, one_div]
    have hexp : u + 1 < Real.exp u := by
      have := Real.add_one_lt_exp (ne_of_gt hu_pos)
      linarith
    exact inv_strictAnti₀ (by linarith) hexp
  have hδ_lt1 : δ < 1 := by
    have : 1 / (u + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hkδ_lt : (k : ℝ) * δ < (k : ℝ) / (u + 1) := by
    have := mul_lt_mul_of_pos_left hδ_lt_inv hk_pos
    simpa [div_eq_mul_inv] using this
  have hkδ_lt1 : (k : ℝ) * δ < 1 := by
    have : (k : ℝ) / (u + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  let s : ℝ := 1 - (1 - δ) ^ k
  have hs_le : s ≤ (k : ℝ) * δ := by
    dsimp [s]
    have := one_sub_mul_le_pow_one_sub (le_of_lt hδ_pos) (le_of_lt hδ_lt1) k
    linarith
  have hs_ge : (k : ℝ) * δ * (1 - (k : ℝ) * δ) ≤ s := by
    dsimp [s]
    have hq := pow_one_sub_le_quad (le_of_lt hδ_pos) (le_of_lt hδ_lt1) k
    have hcoeff : ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ ((k : ℝ) * δ) ^ 2 := by
      have hd2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      nlinarith
    nlinarith
  have hs_pos : 0 < s := by
    have : 0 < (k : ℝ) * δ * (1 - (k : ℝ) * δ) :=
      mul_pos (mul_pos hk_pos hδ_pos) (sub_pos.mpr hkδ_lt1)
    linarith
  have hs_lt1 : s < 1 := lt_of_le_of_lt hs_le hkδ_lt1
  have hlog_δ : -Real.log δ = u := by rw [hδ_eq, Real.log_exp]; ring
  have hlogs_ge : u - Real.log (k : ℝ) ≤ -Real.log s := by
    have hle : Real.log s ≤ Real.log ((k : ℝ) * δ) := Real.log_le_log hs_pos hs_le
    rw [Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hδ_pos)] at hle
    linarith
  have hnum_gt : (k : ℝ) * δ * (1 - (k : ℝ) * δ) * (u - Real.log (k : ℝ)) <
      binEntropy ((1 - δ) ^ k) := by
    have hsym : binEntropy ((1 - δ) ^ k) = binEntropy s := by
      dsimp [s]; rw [← binEntropy_symm]
    rw [hsym]
    have h1 := mul_neg_log_lt_binEntropy hs_pos hs_lt1
    have h2 : (k : ℝ) * δ * (1 - (k : ℝ) * δ) * (u - Real.log (k : ℝ)) ≤ s * (-Real.log s) :=
      mul_le_mul hs_ge hlogs_ge (by linarith) (le_of_lt hs_pos)
    linarith
  have hden_le : binEntropy (1 - δ) ≤ δ * (u + 1) := by
    rw [binEntropy_symm]
    have := binEntropy_le_mul_neg_log_add_one hδ_pos hδ_lt1
    rwa [hlog_δ] at this
  have hden_pos : 0 < binEntropy (1 - δ) :=
    binEntropy_pos (by linarith) (by linarith)
  have hratio_gt : (k : ℝ) - ((k : ℝ) - 1) * c < entropyPowerRatio k (1 - δ) := by
    unfold entropyPowerRatio
    have hdiv1 : ((k : ℝ) * δ * (1 - (k : ℝ) * δ) * (u - Real.log (k : ℝ))) / (δ * (u + 1)) <
        binEntropy ((1 - δ) ^ k) / binEntropy (1 - δ) := by
      have h1 : ((k : ℝ) * δ * (1 - (k : ℝ) * δ) * (u - Real.log (k : ℝ))) / (δ * (u + 1)) ≤
          ((k : ℝ) * δ * (1 - (k : ℝ) * δ) * (u - Real.log (k : ℝ))) / binEntropy (1 - δ) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hk_pos) (le_of_lt hδ_pos)) (by linarith)) (by linarith)) hden_pos hden_le
      have h2 : ((k : ℝ) * δ * (1 - (k : ℝ) * δ) * (u - Real.log (k : ℝ))) / binEntropy (1 - δ) <
          binEntropy ((1 - δ) ^ k) / binEntropy (1 - δ) :=
        div_lt_div_of_pos_right hnum_gt hden_pos
      exact lt_of_le_of_lt h1 h2
    have hsimp : ((k : ℝ) * δ * (1 - (k : ℝ) * δ) * (u - Real.log (k : ℝ))) / (δ * (u + 1)) =
        (k : ℝ) * (1 - (k : ℝ) * δ) * (1 - (Real.log (k : ℝ) + 1) / (u + 1)) := by
      have hd_ne : δ ≠ 0 := ne_of_gt hδ_pos
      have hu1_ne : u + 1 ≠ 0 := by linarith
      field_simp [hd_ne, hu1_ne]
      ring
    rw [hsimp] at hdiv1
    have hprod_ge : (k : ℝ) * (1 - (k : ℝ) * δ - (Real.log (k : ℝ) + 1) / (u + 1)) ≤
        (k : ℝ) * (1 - (k : ℝ) * δ) * (1 - (Real.log (k : ℝ) + 1) / (u + 1)) := by
      have hprod_nn : 0 ≤ (k : ℝ) * ((k : ℝ) * δ) * ((Real.log (k : ℝ) + 1) / (u + 1)) :=
        mul_nonneg (mul_nonneg (le_of_lt hk_pos) (mul_nonneg (le_of_lt hk_pos) (le_of_lt hδ_pos)))
          (div_nonneg (by linarith) (by linarith))
      nlinarith
    have hsub_gt : (k : ℝ) * (1 - ((k : ℝ) + Real.log (k : ℝ) + 1) / (u + 1)) <
        (k : ℝ) * (1 - (k : ℝ) * δ - (Real.log (k : ℝ) + 1) / (u + 1)) := by
      have hsame : 1 - ((k : ℝ) + Real.log (k : ℝ) + 1) / (u + 1) =
          1 - (k : ℝ) / (u + 1) - (Real.log (k : ℝ) + 1) / (u + 1) := by
        have hu1_ne : u + 1 ≠ 0 := by linarith
        field_simp [hu1_ne]; ring
      rw [hsame]
      nlinarith
    have htarget : (k : ℝ) - ((k : ℝ) - 1) * c <
        (k : ℝ) * (1 - ((k : ℝ) + Real.log (k : ℝ) + 1) / (u + 1)) := by
      have hu_lt : u < u + 1 := by linarith
      have hnum_pos : 0 < (k : ℝ) + Real.log (k : ℝ) + 1 := by linarith
      have hfrac_lt : ((k : ℝ) + Real.log (k : ℝ) + 1) / (u + 1) <
          ((k : ℝ) + Real.log (k : ℝ) + 1) / u :=
        div_lt_div_of_pos_left hnum_pos hu_pos hu_lt
      have hfrac_eq : ((k : ℝ) + Real.log (k : ℝ) + 1) / u = (((k : ℝ) - 1) * c) / (k : ℝ) := by
        dsimp [u]
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hkc_ne : ((k : ℝ) - 1) * c ≠ 0 := ne_of_gt hkc_pos
        have hnum_ne : (k : ℝ) + Real.log (k : ℝ) + 1 ≠ 0 := ne_of_gt hnum_pos
        field_simp [hk_ne, hkc_ne, hnum_ne]
      rw [hfrac_eq] at hfrac_lt
      have hm := mul_lt_mul_of_pos_left hfrac_lt hk_pos
      have hcancel : (k : ℝ) * ((((k : ℝ) - 1) * c) / (k : ℝ)) = ((k : ℝ) - 1) * c :=
        mul_div_cancel₀ _ (ne_of_gt hk_pos)
      linarith
    linarith
  have hsuper : 1 ≤ (1 - δ) ^ k + (1 - δ) := by
    by_contra hlt
    have hlt' : (1 - δ) ^ k + (1 - δ) < 1 := lt_of_not_ge hlt
    have hr_lt1 : entropyPowerRatio k (1 - δ) < 1 :=
      entropyPowerRatio_lt_one_of_pow_add_lt_one hk (by linarith) (by linarith) hlt'
    have h1_le : 1 ≤ (k : ℝ) - ((k : ℝ) - 1) * c := by
      have : ((k : ℝ) - 1) * c ≤ (k : ℝ) - 1 := by
        calc ((k : ℝ) - 1) * c ≤ ((k : ℝ) - 1) * 1 :=
              mul_le_mul_of_nonneg_left hc1 (le_of_lt hk1_pos)
          _ = (k : ℝ) - 1 := mul_one _
      linarith
    linarith
  exact ⟨hδ_pos, hδ_lt1, hsuper, hratio_gt⟩

/-! ### Section 4C: S-shape of `psiPow p u = exp(p u) h(exp(-u))` -/

/-- Transformed 1D function `ψ_p(u) = e^{p u} h(e^{-u})` on `[0, ∞)`. -/
noncomputable def psiPow (p u : ℝ) : ℝ :=
  Real.exp (p * u) * binEntropy (Real.exp (-u))

/-- First-derivative expression `ψ_p'(u) = e^{p u} ((p - 1) h(e^{-u}) - ln(1 - e^{-u}))`. -/
noncomputable def psiPowDeriv (p u : ℝ) : ℝ :=
  Real.exp (p * u) * ((p - 1) * binEntropy (Real.exp (-u)) - Real.log (1 - Real.exp (-u)))

/-- Second-derivative factor `M_p(x) = (p - 1)^2 h(x) - (2p - 1) ln(1 - x) - x / (1 - x)`. -/
noncomputable def psiSecondAux (p x : ℝ) : ℝ :=
  (p - 1) ^ 2 * binEntropy x - (2 * p - 1) * Real.log (1 - x) - x / (1 - x)

@[simp]
lemma psiPow_zero (p : ℝ) : psiPow p 0 = 0 := by
  simp [psiPow]

lemma continuous_psiPow (p : ℝ) : Continuous (psiPow p) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_binEntropy.comp (Real.continuous_exp.comp continuous_neg))

lemma hasDerivAt_psiPow (p : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (psiPow p) (psiPowDeriv p u) u := by
  let x : ℝ := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have dexp1 : HasDerivAt (fun t : ℝ => Real.exp (p * t)) (p * Real.exp (p * u)) u := by
    have hc := ((hasDerivAt_id' u).const_mul p).exp
    convert hc using 1; ring
  have dexp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-x) u := by
    have hc := (hasDerivAt_id' u).neg.exp
    change HasDerivAt (fun t : ℝ => Real.exp (-t)) (x * -1) u at hc
    convert hc using 1; ring
  have dh : HasDerivAt (fun t : ℝ => binEntropy (Real.exp (-t)))
      ((Real.log (1 - x) - Real.log x) * (-x)) u := by
    have hc := HasDerivAt.comp u (hasDerivAt_binEntropy hx0 hx1) dexp_neg
    exact hc
  have dprod := dexp1.mul dh
  change HasDerivAt (psiPow p)
    (p * Real.exp (p * u) * binEntropy x +
      Real.exp (p * u) * ((Real.log (1 - x) - Real.log x) * (-x))) u at dprod
  convert dprod using 1
  unfold psiPowDeriv
  change Real.exp (p * u) * ((p - 1) * binEntropy x - Real.log (1 - x)) = _
  have hid : x * (Real.log (1 - x) - Real.log x) = binEntropy x + Real.log (1 - x) :=
    mul_deriv_binEntropy
  have hrew : (Real.log (1 - x) - Real.log x) * (-x) = -(binEntropy x + Real.log (1 - x)) := by
    linarith
  rw [hrew]
  ring

lemma strictMonoOn_psiPow {p : ℝ} (hp : 1 ≤ p) :
    StrictMonoOn (psiPow p) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_psiPow p).continuousOn ?_
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [(hasDerivAt_psiPow p hu).deriv]
  unfold psiPowDeriv
  have hx0 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hx1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hh : 0 < binEntropy (Real.exp (-u)) := binEntropy_pos hx0 hx1
  have hl : Real.log (1 - Real.exp (-u)) < 0 :=
    Real.log_neg (sub_pos.mpr hx1) (by linarith)
  have hfac : 0 < (p - 1) * binEntropy (Real.exp (-u)) - Real.log (1 - Real.exp (-u)) := by
    have : 0 ≤ (p - 1) * binEntropy (Real.exp (-u)) :=
      mul_nonneg (by linarith) (le_of_lt hh)
    linarith
  exact mul_pos (Real.exp_pos _) hfac

lemma hasDerivAt_psiPowDeriv (p : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (psiPowDeriv p) (Real.exp (p * u) * psiSecondAux p (Real.exp (-u))) u := by
  let x : ℝ := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have dexp1 : HasDerivAt (fun t : ℝ => Real.exp (p * t)) (p * Real.exp (p * u)) u := by
    have hc := ((hasDerivAt_id' u).const_mul p).exp
    convert hc using 1; ring
  have dexp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-x) u := by
    have hc := (hasDerivAt_id' u).neg.exp
    change HasDerivAt (fun t : ℝ => Real.exp (-t)) (x * -1) u at hc
    convert hc using 1; ring
  have dh0 : HasDerivAt (fun t : ℝ => binEntropy (Real.exp (-t)))
      ((Real.log (1 - x) - Real.log x) * (-x)) u :=
    HasDerivAt.comp u (hasDerivAt_binEntropy hx0 hx1) dexp_neg
  have dh : HasDerivAt (fun t : ℝ => (p - 1) * binEntropy (Real.exp (-t)))
      ((p - 1) * ((Real.log (1 - x) - Real.log x) * (-x))) u :=
    dh0.const_mul (p - 1)
  have d1mx : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) x u := by
    have := (hasDerivAt_const u (1 : ℝ)).sub dexp_neg
    convert this using 1; ring
  have dlog : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t))) (x / (1 - x)) u :=
    d1mx.log (ne_of_gt h1x)
  have dg : HasDerivAt (fun t : ℝ => (p - 1) * binEntropy (Real.exp (-t)) - Real.log (1 - Real.exp (-t)))
      ((p - 1) * ((Real.log (1 - x) - Real.log x) * (-x)) - x / (1 - x)) u := dh.sub dlog
  have dprod := dexp1.mul dg
  change HasDerivAt (psiPowDeriv p)
    (p * Real.exp (p * u) * ((p - 1) * binEntropy x - Real.log (1 - x)) +
      Real.exp (p * u) * ((p - 1) * ((Real.log (1 - x) - Real.log x) * (-x)) - x / (1 - x))) u at dprod
  convert dprod using 1
  unfold psiSecondAux
  change Real.exp (p * u) * ((p - 1) ^ 2 * binEntropy x - (2 * p - 1) * Real.log (1 - x) - x / (1 - x)) = _
  have hid : (Real.log (1 - x) - Real.log x) * (-x) = -(binEntropy x + Real.log (1 - x)) := by
    have := mul_deriv_binEntropy (x := x)
    linarith
  rw [hid]
  ring

lemma concaveOn_psiPow_one : ConcaveOn ℝ (Ici 0) (psiPow 1) := by
  have hanti : StrictAntiOn (deriv (psiPow 1)) (interior (Ici 0)) := by
    rw [interior_Ici]
    have hpsi_anti : StrictAntiOn (psiPowDeriv 1) (Ioi 0) := by
      have hcont : ContinuousOn (psiPowDeriv 1) (Ioi 0) :=
        fun u hu => (hasDerivAt_psiPowDeriv 1 hu).continuousAt.continuousWithinAt
      refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont ?_
      intro u hu
      rw [interior_Ioi, mem_Ioi] at hu
      rw [(hasDerivAt_psiPowDeriv 1 hu).deriv]
      let x : ℝ := Real.exp (-u)
      have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h1x : 0 < 1 - x := sub_pos.mpr hx1
      have hinv_ne1 : (1 - x)⁻¹ ≠ 1 := by
        intro heq
        have := inv_eq_one.mp heq
        have : 0 < x := Real.exp_pos (-u)
        linarith
      have hlog_lt : Real.log ((1 - x)⁻¹) < (1 - x)⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (inv_pos.mpr h1x) hinv_ne1
      rw [Real.log_inv] at hlog_lt
      have hsimp : (1 - x)⁻¹ - 1 = x / (1 - x) := by
        have hne : 1 - x ≠ 0 := ne_of_gt h1x
        field_simp [hne]; ring
      rw [hsimp] at hlog_lt
      have hM : psiSecondAux 1 x < 0 := by
        unfold psiSecondAux
        change (1 - 1) ^ 2 * binEntropy x - (2 * 1 - 1) * Real.log (1 - x) - x / (1 - x) < 0
        linarith
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hM
    refine hpsi_anti.congr ?_
    intro u hu
    exact (hasDerivAt_psiPow 1 hu).deriv.symm
  exact (hanti.strictConcaveOn_of_deriv (convex_Ici 0) (continuous_psiPow 1).continuousOn).concaveOn

lemma strictConcaveOn_psiSecondAux (p : ℝ) :
    StrictConcaveOn ℝ (Ico 0 1) (psiSecondAux p) := by
  have hcont : ContinuousOn (psiSecondAux p) (Ico 0 1) := by
    unfold psiSecondAux
    refine (((continuous_const.mul continuous_binEntropy).continuousOn).sub ?_).sub ?_
    · refine continuous_const.continuousOn.mul ?_
      intro x hx
      exact ((Real.continuousAt_log (ne_of_gt (sub_pos.mpr hx.2))).comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    · intro x hx
      exact (continuousAt_id.div ((continuous_const.sub continuous_id).continuousAt)
        (ne_of_gt (sub_pos.mpr hx.2))).continuousWithinAt
  let dM : ℝ → ℝ := fun x =>
    (p - 1) ^ 2 * (Real.log (1 - x) - Real.log x) + (2 * p - 1) / (1 - x) - 1 / (1 - x) ^ 2
  have hdM : ∀ {x : ℝ}, 0 < x → x < 1 → HasDerivAt (psiSecondAux p) (dM x) x := by
    intro x hx0 hx1
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x
    have dsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      convert this using 1; ring
    have d1 := (hasDerivAt_binEntropy hx0 hx1).const_mul ((p - 1) ^ 2)
    have d2 : HasDerivAt (fun t : ℝ => (2 * p - 1) * Real.log (1 - t))
        (-(2 * p - 1) / (1 - x)) x := by
      have hc := ((Real.hasDerivAt_log h1x_ne).comp x dsub).const_mul (2 * p - 1)
      change HasDerivAt (fun t : ℝ => (2 * p - 1) * Real.log (1 - t))
        ((2 * p - 1) * ((1 - x)⁻¹ * -1)) x at hc
      convert hc using 1; field_simp [h1x_ne]
    have d3 : HasDerivAt (fun t : ℝ => t / (1 - t)) (1 / (1 - x) ^ 2) x := by
      have hd := (hasDerivAt_id' x).div dsub h1x_ne
      convert hd using 1; field_simp [h1x_ne]; ring
    have dtot := (d1.sub d2).sub d3
    change HasDerivAt (psiSecondAux p) _ x at dtot
    convert dtot using 1; dsimp [dM]; ring
  have hdM2 : ∀ {x : ℝ}, 0 < x → x < 1 →
      HasDerivAt dM ((-(p * x - (p - 1)) ^ 2 - x) / (x * (1 - x) ^ 3)) x := by
    intro x hx0 hx1
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x
    have hx_ne : x ≠ 0 := ne_of_gt hx0
    have dsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      convert this using 1; ring
    have dl1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
      have hc := (Real.hasDerivAt_log h1x_ne).comp x dsub
      change HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * -1) x at hc
      convert hc using 1; ring
    have da := (dl1.sub (Real.hasDerivAt_log hx_ne)).const_mul ((p - 1) ^ 2)
    have db : HasDerivAt (fun t : ℝ => (2 * p - 1) / (1 - t))
        ((2 * p - 1) / (1 - x) ^ 2) x := by
      have hc := (hasDerivAt_const x (2 * p - 1)).div dsub h1x_ne
      convert hc using 1; field_simp [h1x_ne]; ring
    have dsq : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - x)) x := by
      have hc := (hasDerivAt_pow 2 (1 - x)).comp x dsub
      change HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - x) ^ (2 - 1) * -1) x at hc
      convert hc using 1; ring
    have dc : HasDerivAt (fun t : ℝ => 1 / (1 - t) ^ 2) (2 / (1 - x) ^ 3) x := by
      have hc := (hasDerivAt_const x (1 : ℝ)).div dsq (pow_ne_zero 2 h1x_ne)
      convert hc using 1; field_simp [h1x_ne]; ring
    have dtot := (da.add db).sub dc
    change HasDerivAt dM _ x at dtot
    convert dtot using 1
    field_simp [hx_ne, h1x_ne]
    ring
  have hanti_dM : StrictAntiOn dM (Ioo 0 1) := by
    have hcont_dM : ContinuousOn dM (Ioo 0 1) :=
      fun x hx => (hdM2 hx.1 hx.2).continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont_dM ?_
    intro x hx
    rw [interior_Ioo] at hx
    rw [(hdM2 hx.1 hx.2).deriv]
    have hnum : -(p * x - (p - 1)) ^ 2 - x < 0 := by
      have : 0 ≤ (p * x - (p - 1)) ^ 2 := sq_nonneg _
      linarith [hx.1]
    have hden : 0 < x * (1 - x) ^ 3 := mul_pos hx.1 (pow_pos (sub_pos.mpr hx.2) 3)
    exact div_neg_of_neg_of_pos hnum hden
  have hanti : StrictAntiOn (deriv (psiSecondAux p)) (interior (Ico 0 1)) := by
    rw [interior_Ico]
    refine hanti_dM.congr ?_
    intro x hx
    exact (hdM hx.1 hx.2).deriv.symm
  exact hanti.strictConcaveOn_of_deriv (convex_Ico 0 1) hcont

/-- Existence of the inflection threshold `u_inf > 0` of `psiPow p` for `p > 1`. -/
lemma exists_inflection_psiPow {p : ℝ} (hp : 1 < p) :
    ∃ u_inf : ℝ, 0 < u_inf ∧
      ConcaveOn ℝ (Icc 0 u_inf) (psiPow p) ∧
      ConvexOn ℝ (Ici u_inf) (psiPow p) := by
  have hp1_pos : 0 < (p - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp)
  let upos : ℝ := 3 / (p - 1) ^ 2 + 1
  have hupos : 1 < upos := by
    have h3 : 0 < 3 / (p - 1) ^ 2 := div_pos (by norm_num) hp1_pos
    dsimp [upos]; linarith
  let x_pos : ℝ := Real.exp (-upos)
  have hx_pos0 : 0 < x_pos := Real.exp_pos _
  have hx_pos_half : x_pos < 1 / 2 := by
    dsimp [x_pos]
    have hexp : (2 : ℝ) < Real.exp upos := by
      have := Real.add_one_lt_exp (show upos ≠ 0 by linarith)
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp
  have hM_pos : 0 < psiSecondAux p x_pos := by
    unfold psiSecondAux
    have hx1 : x_pos < 1 := by linarith
    have hh : x_pos * upos < binEntropy x_pos := by
      have := mul_neg_log_lt_binEntropy hx_pos0 hx1
      have hlog : -Real.log x_pos = upos := by dsimp [x_pos]; rw [Real.log_exp]; ring
      rwa [hlog] at this
    have hl : Real.log (1 - x_pos) < 0 := Real.log_neg (sub_pos.mpr hx1) (by linarith)
    have h2p : 0 < 2 * p - 1 := by linarith
    have hterm2 : 0 < -(2 * p - 1) * Real.log (1 - x_pos) := by nlinarith
    have hdiv : x_pos / (1 - x_pos) ≤ 2 * x_pos := by
      rw [div_le_iff₀ (sub_pos.mpr hx1)]
      nlinarith
    have hmain : (p - 1) ^ 2 * (x_pos * upos) = (3 + (p - 1) ^ 2) * x_pos := by
      dsimp [upos]
      have hne : (p - 1) ^ 2 ≠ 0 := ne_of_gt hp1_pos
      field_simp [hne]
    have h1 : (p - 1) ^ 2 * (x_pos * upos) < (p - 1) ^ 2 * binEntropy x_pos :=
      mul_lt_mul_of_pos_left hh hp1_pos
    nlinarith
  let B : ℝ := (p - 1) ^ 2 + 4 * p
  have hB_pos : 0 < B := by dsimp [B]; linarith
  let t : ℝ := min (1 / 2) (1 / (4 * B))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_B : t ≤ 1 / (4 * B) := min_le_right _ _
  let x_neg : ℝ := 1 - t ^ 2
  have hx_neg_ge : (3 : ℝ) / 4 ≤ x_neg := by
    dsimp [x_neg]
    have : t ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) ht_half
    linarith
  have hx_neg_lt1 : x_neg < 1 := by dsimp [x_neg]; nlinarith [sq_pos_of_pos ht_pos]
  have hM_neg : psiSecondAux p x_neg < 0 := by
    unfold psiSecondAux
    have h1mx : 1 - x_neg = t ^ 2 := by dsimp [x_neg]; ring
    have hh_le1 : binEntropy x_neg ≤ 1 := binEntropy_le_one (by linarith) (le_of_lt hx_neg_lt1)
    have hlog_ub : -Real.log (1 - x_neg) < 2 / t := by
      rw [h1mx]
      have hlt : Real.log (t⁻¹) < t⁻¹ - 1 := by
        refine Real.log_lt_sub_one_of_pos (inv_pos.mpr ht_pos) ?_
        intro heq
        have := inv_eq_one.mp heq
        linarith
      have hlog_t2 : -Real.log (t ^ 2) = 2 * Real.log (t⁻¹) := by
        rw [Real.log_pow, Real.log_inv]; ring
      rw [hlog_t2, div_eq_mul_inv]
      linarith
    have h1 : (p - 1) ^ 2 * binEntropy x_neg ≤ (p - 1) ^ 2 := by nlinarith
    have h2 : -(2 * p - 1) * Real.log (1 - x_neg) < (2 * p - 1) * (2 / t) := by
      have h2p : 0 < 2 * p - 1 := by linarith
      linarith [mul_lt_mul_of_pos_left hlog_ub h2p]
    have h3 : 1 / (2 * t ^ 2) < x_neg / (1 - x_neg) := by
      rw [h1mx]
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have : (1 : ℝ) / 2 < x_neg := by linarith
      rw [div_lt_div_iff₀ (by positivity) ht2_pos]
      nlinarith
    have h4 : (p - 1) ^ 2 + (2 * p - 1) * (2 / t) ≤ 1 / (2 * t ^ 2) := by
      have h4B : 0 < 4 * B := by linarith
      have hBt : 4 * B * t ≤ 1 := by
        have := (le_div_iff₀ h4B).mp ht_B
        linarith
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      rw [le_div_iff₀ (by positivity)]
      have hlhs : ((p - 1) ^ 2 + (2 * p - 1) * (2 / t)) * (2 * t ^ 2) =
          2 * (p - 1) ^ 2 * t ^ 2 + 4 * (2 * p - 1) * t := by
        field_simp [ht_ne]; ring
      rw [hlhs]
      have htsq : t ^ 2 ≤ t := by nlinarith
      have hcomb : 2 * (p - 1) ^ 2 * t ^ 2 + 4 * (2 * p - 1) * t ≤ 4 * B * t := by
        dsimp [B]
        nlinarith
      linarith
    linarith
  have hx_ord : x_pos < x_neg := by linarith
  have hsc := strictConcaveOn_psiSecondAux p
  have hcont_Icc : ContinuousOn (psiSecondAux p) (Icc x_pos x_neg) := by
    have hcont_all : ContinuousOn (psiSecondAux p) (Ico 0 1) := by
      unfold psiSecondAux
      refine (((continuous_const.mul continuous_binEntropy).continuousOn).sub ?_).sub ?_
      · refine continuous_const.continuousOn.mul ?_
        intro x hx
        exact ((Real.continuousAt_log (ne_of_gt (sub_pos.mpr hx.2))).comp
          (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
      · intro x hx
        exact (continuousAt_id.div ((continuous_const.sub continuous_id).continuousAt)
          (ne_of_gt (sub_pos.mpr hx.2))).continuousWithinAt
    exact hcont_all.mono (fun x hx => ⟨le_trans (le_of_lt hx_pos0) hx.1, lt_of_le_of_lt hx.2 hx_neg_lt1⟩)
  have hzero_mem : (0 : ℝ) ∈ Icc (psiSecondAux p x_neg) (psiSecondAux p x_pos) :=
    ⟨le_of_lt hM_neg, le_of_lt hM_pos⟩
  rcases intermediate_value_Icc' (le_of_lt hx_ord) hcont_Icc hzero_mem with ⟨x_inf, hx_inf_mem, hx_inf_eq⟩
  have hx_inf0 : 0 < x_inf := lt_of_lt_of_le hx_pos0 hx_inf_mem.1
  have hx_inf1 : x_inf < 1 := lt_of_le_of_lt hx_inf_mem.2 hx_neg_lt1
  have hM0 : psiSecondAux p 0 = 0 := by simp [psiSecondAux]
  have hM_pos_below : ∀ x : ℝ, 0 < x → x < x_inf → 0 < psiSecondAux p x := by
    intro x hx0 hx_lt
    let θ : ℝ := x / x_inf
    have hθ0 : 0 < θ := div_pos hx0 hx_inf0
    have hθ1 : 0 < 1 - θ := by dsimp [θ]; rw [sub_pos, div_lt_one hx_inf0]; exact hx_lt
    have hcomb : (1 - θ) • (0 : ℝ) + θ • x_inf = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      dsimp [θ]; exact div_mul_cancel₀ x (ne_of_gt hx_inf0)
    have hstrict := hsc.2 ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt hx_inf0, hx_inf1⟩
      (ne_of_lt hx_inf0) hθ1 hθ0 (by linarith)
    rw [hcomb, hM0, hx_inf_eq] at hstrict
    simpa using hstrict
  have hM_neg_above : ∀ x : ℝ, x_inf < x → x < 1 → psiSecondAux p x < 0 := by
    intro x hx_gt hx1
    have hx0 : 0 < x := lt_trans hx_inf0 hx_gt
    let θ : ℝ := x_inf / x
    have hθ0 : 0 < θ := div_pos hx_inf0 hx0
    have hθ1 : 0 < 1 - θ := by dsimp [θ]; rw [sub_pos, div_lt_one hx0]; exact hx_gt
    have hcomb : (1 - θ) • (0 : ℝ) + θ • x = x_inf := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      dsimp [θ]; exact div_mul_cancel₀ x_inf (ne_of_gt hx0)
    have hstrict := hsc.2 ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt hx0, hx1⟩
      (ne_of_lt hx0) hθ1 hθ0 (by linarith)
    rw [hcomb, hM0, hx_inf_eq] at hstrict
    simp only [smul_eq_mul, mul_zero, zero_add] at hstrict
    by_contra hge
    have hge' : 0 ≤ psiSecondAux p x := le_of_not_gt hge
    nlinarith
  let u_inf : ℝ := -Real.log x_inf
  have hu_inf_pos : 0 < u_inf := neg_pos.mpr (Real.log_neg hx_inf0 hx_inf1)
  have hexp_uinf : Real.exp (-u_inf) = x_inf := by
    dsimp [u_inf]; rw [neg_neg, Real.exp_log hx_inf0]
  have hconc : ConcaveOn ℝ (Icc 0 u_inf) (psiPow p) := by
    have hanti : StrictAntiOn (deriv (psiPow p)) (interior (Icc 0 u_inf)) := by
      rw [interior_Icc]
      have hd_anti : StrictAntiOn (psiPowDeriv p) (Ioo 0 u_inf) := by
        have hcont_d : ContinuousOn (psiPowDeriv p) (Ioo 0 u_inf) :=
          fun u hu => (hasDerivAt_psiPowDeriv p hu.1).continuousAt.continuousWithinAt
        refine strictAntiOn_of_deriv_neg (convex_Ioo 0 u_inf) hcont_d ?_
        intro u hu
        rw [interior_Ioo] at hu
        rw [(hasDerivAt_psiPowDeriv p hu.1).deriv]
        have hexp_gt : x_inf < Real.exp (-u) := by
          rw [← hexp_uinf]
          exact Real.exp_lt_exp.mpr (by linarith [hu.2])
        have hexp_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hu.1])
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hM_neg_above _ hexp_gt hexp_lt1)
      refine hd_anti.congr ?_
      intro u hu
      exact (hasDerivAt_psiPow p hu.1).deriv.symm
    exact (hanti.strictConcaveOn_of_deriv (convex_Icc 0 u_inf)
      (continuous_psiPow p).continuousOn).concaveOn
  have hconv : ConvexOn ℝ (Ici u_inf) (psiPow p) := by
    have hmono : StrictMonoOn (deriv (psiPow p)) (interior (Ici u_inf)) := by
      rw [interior_Ici]
      have hd_mono : StrictMonoOn (psiPowDeriv p) (Ioi u_inf) := by
        have hcont_d : ContinuousOn (psiPowDeriv p) (Ioi u_inf) :=
          fun u hu => (hasDerivAt_psiPowDeriv p (lt_trans hu_inf_pos hu)).continuousAt.continuousWithinAt
        refine strictMonoOn_of_deriv_pos (convex_Ioi u_inf) hcont_d ?_
        intro u hu
        rw [interior_Ioi, mem_Ioi] at hu
        have hu0 : 0 < u := lt_trans hu_inf_pos hu
        rw [(hasDerivAt_psiPowDeriv p hu0).deriv]
        have hexp_lt : Real.exp (-u) < x_inf := by
          rw [← hexp_uinf]
          exact Real.exp_lt_exp.mpr (by linarith)
        exact mul_pos (Real.exp_pos _) (hM_pos_below _ (Real.exp_pos _) hexp_lt)
      refine hd_mono.congr ?_
      intro u hu
      exact (hasDerivAt_psiPow p (lt_trans hu_inf_pos hu)).deriv.symm
    exact (hmono.strictConvexOn_of_deriv (convex_Ici u_inf)
      (continuous_psiPow p).continuousOn).convexOn
  exact ⟨u_inf, hu_inf_pos, hconc, hconv⟩

/-! ### Section 4D: Coordinatewise truncation + Jensen and expectation theorems -/

private lemma convexOn_sub_le_sub {g : ℝ → ℝ} {c b a d : ℝ}
    (hg : ConvexOn ℝ (Ici c) g) (hcb : c ≤ b) (hba : b ≤ a) (hd : 0 ≤ d) :
    g (b + d) - g b ≤ g (a + d) - g a := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · rcases eq_or_lt_of_le hba with rfl | hba_pos
    · exact le_refl _
    · let D : ℝ := a - b + d
      have hD_pos : 0 < D := by dsimp [D]; linarith
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let θ : ℝ := d / D
      have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hd_pos) (le_of_lt hD_pos)
      have h1θ0 : 0 ≤ 1 - θ := by
        dsimp [θ, D]; rw [sub_nonneg, div_le_one hD_pos]; linarith
      have hb_mem : b ∈ Ici c := hcb
      have had_mem : a + d ∈ Ici c := by show c ≤ a + d; linarith
      have h1 := hg.2 hb_mem had_mem h1θ0 hθ0 (by linarith)
      have h2 := hg.2 hb_mem had_mem hθ0 h1θ0 (by linarith)
      have hc1 : (1 - θ) • b + θ • (a + d) = b + d := by
        simp only [smul_eq_mul]; dsimp [θ, D]; field_simp [hD_ne]; ring
      have hc2 : θ • b + (1 - θ) • (a + d) = a := by
        simp only [smul_eq_mul]; dsimp [θ, D]; field_simp [hD_ne]; ring
      rw [hc1] at h1
      rw [hc2] at h2
      simp only [smul_eq_mul] at h1 h2
      linarith

private lemma convexOn_sum_increments_le {ι : Type*} [DecidableEq ι]
    {g : ℝ → ℝ} {c A : ℝ} (hg : ConvexOn ℝ (Ici c) g) (hcA : c ≤ A)
    (u : ι → ℝ) :
    ∀ S : Finset ι,
      ∑ i ∈ S, (g (u i) - g (min (u i) c)) ≤
        g (A + ∑ i ∈ S, (u i - min (u i) c)) - g A := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S' hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have hsum_nn : 0 ≤ ∑ i ∈ S', (u i - min (u i) c) :=
        Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (min_le_left _ _))
      let A' : ℝ := A + ∑ i ∈ S', (u i - min (u i) c)
      have hcA' : c ≤ A' := by dsimp [A']; linarith
      have hstep : g (u j) - g (min (u j) c) ≤ g (A' + (u j - min (u j) c)) - g A' := by
        by_cases hle : u j ≤ c
        · rw [min_eq_left hle, sub_self, sub_self, add_zero, sub_self]
        · have hgt : c < u j := lt_of_not_ge hle
          rw [min_eq_right (le_of_lt hgt)]
          have hrew : u j = c + (u j - c) := by ring
          nth_rw 1 [hrew]
          exact convexOn_sub_le_sub hg (le_refl c) hcA' (by linarith)
      have hassoc : A' + (u j - min (u j) c) = A + (u j - min (u j) c + ∑ i ∈ S', (u i - min (u i) c)) := by
        dsimp [A']; ring
      rw [hassoc] at hstep
      linarith

private lemma psiPow_jensen_on_concave {k : ℕ} (hk : 2 ≤ k) {p q₀ : ℝ}
    (hq₀_pos : 0 < q₀)
    (hdiag : ∀ v : ℝ, 0 ≤ v → q₀ * (k : ℝ) * psiPow p v ≤ psiPow p ((k : ℝ) * v))
    {s : Set ℝ} (hconc : ConcaveOn ℝ s (psiPow p))
    (u : Fin k → ℝ) (hu_nn : ∀ i : Fin k, 0 ≤ u i) (hu_mem : ∀ i : Fin k, u i ∈ s) :
    q₀ * ∑ i : Fin k, psiPow p (u i) ≤ psiPow p (∑ i : Fin k, u i) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  let w : Fin k → ℝ := fun _ => 1 / (k : ℝ)
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ w i := fun _ _ => by positivity
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin k)), w i = 1 := by
    simp [w, Finset.sum_const, hk_ne]
  have hj := hconc.le_map_sum hw0 hw1 (fun i _ => hu_mem i)
  simp only [w, smul_eq_mul, ← Finset.mul_sum] at hj
  let v : ℝ := (1 / (k : ℝ)) * ∑ i : Fin k, u i
  have hv_nn : 0 ≤ v := mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hu_nn i))
  have hkv : (k : ℝ) * v = ∑ i : Fin k, u i := by
    dsimp [v]; field_simp [hk_ne]
  have hmul : q₀ * (k : ℝ) * ((1 / (k : ℝ)) * ∑ i : Fin k, psiPow p (u i)) ≤
      q₀ * (k : ℝ) * psiPow p v :=
    mul_le_mul_of_nonneg_left hj (by positivity)
  have hlhs : q₀ * (k : ℝ) * ((1 / (k : ℝ)) * ∑ i : Fin k, psiPow p (u i)) =
      q₀ * ∑ i : Fin k, psiPow p (u i) := by
    field_simp [hk_ne]
  rw [hlhs] at hmul
  have hd := hdiag v hv_nn
  rw [hkv] at hd
  exact le_trans hmul hd

lemma psiPow_sum_ge_mul_sum {k : ℕ} (hk : 2 ≤ k) {p q₀ : ℝ}
    (hp : 1 ≤ p) (hq₀_pos : 0 < q₀) (hq₀_le : q₀ ≤ 1)
    (hdiag : ∀ v : ℝ, 0 ≤ v → q₀ * (k : ℝ) * psiPow p v ≤ psiPow p ((k : ℝ) * v))
    (u : Fin k → ℝ) (hu : ∀ i : Fin k, 0 ≤ u i) :
    q₀ * ∑ i : Fin k, psiPow p (u i) ≤ psiPow p (∑ i : Fin k, u i) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · exact psiPow_jensen_on_concave hk hq₀_pos hdiag concaveOn_psiPow_one u hu (fun i => hu i)
  · rcases exists_inflection_psiPow hp_gt with ⟨u_inf, hu_inf_pos, hconc, hconv⟩
    by_cases hall : ∀ i : Fin k, u i ≤ u_inf
    · exact psiPow_jensen_on_concave hk hq₀_pos hdiag hconc u hu (fun i => ⟨hu i, hall i⟩)
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      let ut : Fin k → ℝ := fun i => min (u i) u_inf
      have hut_nn : ∀ i : Fin k, 0 ≤ ut i := fun i => le_min (hu i) (le_of_lt hu_inf_pos)
      have hut_mem : ∀ i : Fin k, ut i ∈ Icc 0 u_inf :=
        fun i => ⟨hut_nn i, min_le_right _ _⟩
      have hj_trunc : q₀ * ∑ i : Fin k, psiPow p (ut i) ≤ psiPow p (∑ i : Fin k, ut i) :=
        psiPow_jensen_on_concave hk hq₀_pos hdiag hconc ut hut_nn hut_mem
      let Ut : ℝ := ∑ i : Fin k, ut i
      have hUt_ge : u_inf ≤ Ut := by
        have h1 : ut i₀ ≤ Ut :=
          Finset.single_le_sum (fun i _ => hut_nn i) (Finset.mem_univ i₀)
        have h2 : ut i₀ = u_inf := min_eq_right (le_of_lt hi₀)
        linarith
      have hinc := convexOn_sum_increments_le hconv hUt_ge u (Finset.univ : Finset (Fin k))
      have hsum_eq : Ut + ∑ i : Fin k, (u i - min (u i) u_inf) = ∑ i : Fin k, u i := by
        dsimp [Ut, ut]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _; ring
      rw [hsum_eq] at hinc
      have hmono := (strictMonoOn_psiPow hp).monotoneOn
      have hdiff_nn : 0 ≤ ∑ i : Fin k, (psiPow p (u i) - psiPow p (ut i)) := by
        refine Finset.sum_nonneg ?_
        intro i _
        have : psiPow p (ut i) ≤ psiPow p (u i) :=
          hmono (hut_nn i) (hu i) (min_le_left _ _)
        linarith
      have hq_diff : q₀ * ∑ i : Fin k, (psiPow p (u i) - psiPow p (ut i)) ≤
          ∑ i : Fin k, (psiPow p (u i) - psiPow p (ut i)) := by
        nlinarith
      have hsplit : q₀ * ∑ i : Fin k, (psiPow p (u i) - psiPow p (ut i)) =
          q₀ * ∑ i : Fin k, psiPow p (u i) - q₀ * ∑ i : Fin k, psiPow p (ut i) := by
        rw [Finset.sum_sub_distrib]; ring
      dsimp [Ut, ut] at *
      linarith

/-- Pointwise `k`-variable power-weighted entropy inequality on `[0, 1]^k`. -/
theorem multivariate_power_entropy_le {k : ℕ} (hk : 2 ≤ k) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) (hge : 1 ≤ x₀ ^ k + x₀)
    (x : Fin k → ℝ) (hx : ∀ i : Fin k, x i ∈ Icc 0 1) :
    let p := weightExpFn k x₀ / ((k : ℝ) - 1)
    let q₀ := diagPowerRatio k p x₀
    q₀ * ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (x j) ^ p) * binEntropy (x i) ≤
      binEntropy (∏ i : Fin k, x i) := by
  intro p q₀
  have hdiag_props := diagPowerRatio_min_and_lt_one hk hx₀0 hx₀1 hge
  have hp1 : 1 ≤ p := hdiag_props.1
  have hq₀_pos : 0 < q₀ := hdiag_props.2.1
  have hq₀_lt1 : q₀ < 1 := hdiag_props.2.2.1
  have hq₀_min : ∀ z : ℝ, 0 < z → z < 1 → q₀ ≤ diagPowerRatio k p z := hdiag_props.2.2.2
  by_cases hzero : ∃ i₀ : Fin k, x i₀ = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    have hprod_zero : ∏ i : Fin k, x i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    rw [hprod_zero, binEntropy_zero]
    have hsum_zero : ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (x j) ^ p) * binEntropy (x i) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      by_cases hij : i = i₀
      · subst hij; rw [hi₀, binEntropy_zero, mul_zero]
      · have hmem : i₀ ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ i₀⟩
        have hp_ne : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
        have hfac : (x i₀) ^ p = 0 := by rw [hi₀, Real.zero_rpow hp_ne]
        have hpz : ∏ j ∈ Finset.univ.erase i, (x j) ^ p = 0 :=
          Finset.prod_eq_zero hmem hfac
        rw [hpz, zero_mul]
    rw [hsum_zero, mul_zero]
  · push Not at hzero
    have hx_pos : ∀ i : Fin k, 0 < x i :=
      fun i => lt_of_le_of_ne (hx i).1 (Ne.symm (hzero i))
    have hdiag_psi : ∀ v : ℝ, 0 ≤ v → q₀ * (k : ℝ) * psiPow p v ≤ psiPow p ((k : ℝ) * v) := by
      intro v hv
      rcases eq_or_lt_of_le hv with rfl | hv_pos
      · simp
      · let z : ℝ := Real.exp (-v)
        have hz0 : 0 < z := Real.exp_pos (-v)
        have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hmin_z := hq₀_min z hz0 hz1
        unfold diagPowerRatio at hmin_z
        have hzk : z ^ k = Real.exp (-((k : ℝ) * v)) := by
          dsimp [z]
          rw [← Real.exp_nat_mul]
          ring_nf
        have hzpow : z ^ (((k : ℝ) - 1) * p) = Real.exp (-(((k : ℝ) - 1) * p * v)) := by
          dsimp [z]
          rw [Real.rpow_def_of_pos hz0, Real.log_exp]
          ring_nf
        have hden_pos : 0 < (k : ℝ) * z ^ (((k : ℝ) - 1) * p) * binEntropy z := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          exact mul_pos (mul_pos hk_pos (Real.rpow_pos_of_pos hz0 _)) (binEntropy_pos hz0 hz1)
        have hmul := (le_div_iff₀ hden_pos).mp hmin_z
        rw [hzk, hzpow] at hmul
        have hexp_mul := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos ((k : ℝ) * p * v)))
        unfold psiPow
        have hlhs : Real.exp ((k : ℝ) * p * v) *
            (q₀ * ((k : ℝ) * Real.exp (-(((k : ℝ) - 1) * p * v)) * binEntropy z)) =
            q₀ * (k : ℝ) * (Real.exp (p * v) * binEntropy z) := by
          have heq_exp : Real.exp ((k : ℝ) * p * v) * Real.exp (-(((k : ℝ) - 1) * p * v)) =
              Real.exp (p * v) := by
            rw [← Real.exp_add]; ring_nf
          calc Real.exp ((k : ℝ) * p * v) *
              (q₀ * ((k : ℝ) * Real.exp (-(((k : ℝ) - 1) * p * v)) * binEntropy z))
              = q₀ * (k : ℝ) * ((Real.exp ((k : ℝ) * p * v) * Real.exp (-(((k : ℝ) - 1) * p * v))) *
                  binEntropy z) := by ring
            _ = q₀ * (k : ℝ) * (Real.exp (p * v) * binEntropy z) := by rw [heq_exp]
        have hrhs : Real.exp ((k : ℝ) * p * v) * binEntropy (Real.exp (-((k : ℝ) * v))) =
            Real.exp (p * ((k : ℝ) * v)) * binEntropy (Real.exp (-((k : ℝ) * v))) := by
          ring_nf
        dsimp [z] at hlhs hexp_mul
        linarith
    let u : Fin k → ℝ := fun i => -Real.log (x i)
    have hu_nn : ∀ i : Fin k, 0 ≤ u i :=
      fun i => neg_nonneg.mpr (Real.log_nonpos (le_of_lt (hx_pos i)) (hx i).2)
    have hpsi_ineq := psiPow_sum_ge_mul_sum hk hp1 hq₀_pos (le_of_lt hq₀_lt1) hdiag_psi u hu_nn
    let U : ℝ := ∑ i : Fin k, u i
    have hexp_u : ∀ i : Fin k, Real.exp (-u i) = x i := by
      intro i; dsimp [u]; rw [neg_neg, Real.exp_log (hx_pos i)]
    have hexp_U : Real.exp (-U) = ∏ i : Fin k, x i := by
      dsimp [U]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl ?_
      intro i _; exact hexp_u i
    have hmul_back := mul_le_mul_of_nonneg_left hpsi_ineq (le_of_lt (Real.exp_pos (-p * U)))
    have hrhs_back : Real.exp (-p * U) * psiPow p U = binEntropy (∏ i : Fin k, x i) := by
      unfold psiPow
      rw [hexp_U, ← mul_assoc, ← Real.exp_add]
      have : -p * U + p * U = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hlhs_back : Real.exp (-p * U) * (q₀ * ∑ i : Fin k, psiPow p (u i)) =
        q₀ * ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (x j) ^ p) * binEntropy (x i) := by
      calc Real.exp (-p * U) * (q₀ * ∑ i : Fin k, psiPow p (u i))
          = q₀ * ∑ i : Fin k, (Real.exp (-p * U) * psiPow p (u i)) := by
              rw [← mul_assoc, mul_comm (Real.exp (-p * U)) q₀, mul_assoc, Finset.mul_sum]
        _ = q₀ * ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (x j) ^ p) * binEntropy (x i) := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro i _
              unfold psiPow
              rw [hexp_u i, ← mul_assoc, ← Real.exp_add]
              congr 1
              have hU_split : U = u i + ∑ j ∈ Finset.univ.erase i, u j := by
                dsimp [U]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              have hexp_eq : -p * U + p * u i = ∑ j ∈ Finset.univ.erase i, (-p * u j) := by
                rw [hU_split, ← Finset.mul_sum]
                ring
              rw [hexp_eq, Real.exp_sum]
              refine Finset.prod_congr rfl ?_
              intro j _
              rw [Real.rpow_def_of_pos (hx_pos j)]
              dsimp [u]
              ring_nf
    change Real.exp (-p * U) * (q₀ * ∑ i : Fin k, psiPow p (u i)) ≤
      Real.exp (-p * U) * psiPow p U at hmul_back
    rwa [hlhs_back, hrhs_back] at hmul_back

/-- Sharp Mean-Constrained Multivariate Boppana–Chase–Lovett–Yuster Entropy Theorem
for `k` independent finitely supported distributions on `[0, 1]` with means `≥ x₀`. -/
theorem mean_constrained_multivariate_entropy_bound {β : Type*} [DecidableEq β]
    {k : ℕ} (hk : 2 ≤ k) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) (hge : 1 ≤ x₀ ^ k + x₀)
    (s : Finset β) (w val : Fin k → β → ℝ)
    (hw_nn : ∀ i : Fin k, ∀ a ∈ s, 0 ≤ w i a)
    (hw_sum : ∀ i : Fin k, ∑ a ∈ s, w i a = 1)
    (hval_mem : ∀ i : Fin k, ∀ a ∈ s, val i a ∈ Icc 0 1)
    (hmean : ∀ i : Fin k, x₀ ≤ ∑ a ∈ s, w i a * val i a) :
    (binEntropy (x₀ ^ k) / ((k : ℝ) * binEntropy x₀)) *
        ∑ i : Fin k, ∑ a ∈ s, w i a * binEntropy (val i a) ≤
      ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
        (∏ i : Fin k, w i (v i)) * binEntropy (∏ i : Fin k, val i (v i)) := by
  let p : ℝ := weightExpFn k x₀ / ((k : ℝ) - 1)
  let q₀ : ℝ := diagPowerRatio k p x₀
  have hdiag_props := diagPowerRatio_min_and_lt_one hk hx₀0 hx₀1 hge
  have hp1 : 1 ≤ p := hdiag_props.1
  have hq₀_pos : 0 < q₀ := hdiag_props.2.1
  -- Step 1: Pointwise inequality summed against product weights `∏ i, w i (v i)`:
  have hsum_pt :
      q₀ * ∑ i : Fin k,
          ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
            (∏ j : Fin k, w j (v j)) *
              ((∏ j ∈ Finset.univ.erase i, (val j (v j)) ^ p) * binEntropy (val i (v i))) ≤
        ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
          (∏ i : Fin k, w i (v i)) * binEntropy (∏ i : Fin k, val i (v i)) := by
    have hpt : ∀ v ∈ Fintype.piFinset (fun _ : Fin k => s),
        (∏ i : Fin k, w i (v i)) *
            (q₀ * ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (val j (v j)) ^ p) * binEntropy (val i (v i))) ≤
          (∏ i : Fin k, w i (v i)) * binEntropy (∏ i : Fin k, val i (v i)) := by
      intro v hv
      have hv_mem : ∀ i : Fin k, v i ∈ s := Fintype.mem_piFinset.mp hv
      have hwnn : 0 ≤ ∏ i : Fin k, w i (v i) :=
        Finset.prod_nonneg (fun i _ => hw_nn i (v i) (hv_mem i))
      have hm := multivariate_power_entropy_le hk hx₀0 hx₀1 hge
        (fun i => val i (v i)) (fun i => hval_mem i (v i) (hv_mem i))
      exact mul_le_mul_of_nonneg_left hm hwnn
    have hsum := Finset.sum_le_sum hpt
    refine le_trans ?_ hsum
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl ?_)
    intro v _
    refine Finset.sum_congr rfl ?_
    intro i _; ring
  -- Step 2: Factor each `i`-summand over `piFinset` and lower-bound `E[(val j)^p] ≥ x₀^p`:
  have hjensen_p : ∀ j : Fin k, x₀ ^ p ≤ ∑ a ∈ s, w j a * (val j a) ^ p := by
    intro j
    have hconv_p := convexOn_rpow hp1
    have hj_ineq := hconv_p.map_sum_le (hw_nn j) (hw_sum j)
      (fun a ha => (hval_mem j a ha).1)
    simp only [smul_eq_mul] at hj_ineq
    have hm_pow : x₀ ^ p ≤ (∑ a ∈ s, w j a * val j a) ^ p :=
      Real.rpow_le_rpow (le_of_lt hx₀0) (hmean j) (le_trans zero_le_one hp1)
    exact le_trans hm_pow hj_ineq
  have hfactor : ∀ i : Fin k,
      x₀ ^ (((k : ℝ) - 1) * p) * (∑ a ∈ s, w i a * binEntropy (val i a)) ≤
        ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
          (∏ j : Fin k, w j (v j)) *
            ((∏ j ∈ Finset.univ.erase i, (val j (v j)) ^ p) * binEntropy (val i (v i))) := by
    intro i
    let F : Fin k → β → ℝ := fun j a =>
      if j = i then w i a * binEntropy (val i a) else w j a * (val j a) ^ p
    have hprod_sum : ∏ j : Fin k, ∑ a ∈ s, F j a =
        ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s), ∏ j : Fin k, F j (v j) :=
      Finset.prod_univ_sum (fun _ : Fin k => s) F
    have hrhs_eq : (∑ v ∈ Fintype.piFinset (fun _ : Fin k => s), ∏ j : Fin k, F j (v j)) =
        ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
          (∏ j : Fin k, w j (v j)) *
            ((∏ j ∈ Finset.univ.erase i, (val j (v j)) ^ p) * binEntropy (val i (v i))) := by
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [← Finset.mul_prod_erase Finset.univ (fun j => F j (v j)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => w j (v j)) (Finset.mem_univ i)]
      have hFi : F i (v i) = w i (v i) * binEntropy (val i (v i)) := by simp [F]
      have hFerase : ∏ j ∈ Finset.univ.erase i, F j (v j) =
          (∏ j ∈ Finset.univ.erase i, w j (v j)) * (∏ j ∈ Finset.univ.erase i, (val j (v j)) ^ p) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [F, hne]
      rw [hFi, hFerase]
      ring
    rw [← hrhs_eq, ← hprod_sum]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ a ∈ s, F j a) (Finset.mem_univ i)]
    have hsum_i : (∑ a ∈ s, F i a) = ∑ a ∈ s, w i a * binEntropy (val i a) := by
      simp [F]
    rw [hsum_i]
    have hsum_i_nn : 0 ≤ ∑ a ∈ s, w i a * binEntropy (val i a) :=
      Finset.sum_nonneg (fun a ha => mul_nonneg (hw_nn i a ha)
        (binEntropy_nonneg (hval_mem i a ha).1 (hval_mem i a ha).2))
    have hprod_ge : x₀ ^ (((k : ℝ) - 1) * p) ≤
        ∏ j ∈ Finset.univ.erase i, ∑ a ∈ s, F j a := by
      have hterm_ge : ∀ j ∈ Finset.univ.erase i, x₀ ^ p ≤ ∑ a ∈ s, F j a := by
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        have heq : (∑ a ∈ s, F j a) = ∑ a ∈ s, w j a * (val j a) ^ p := by
          refine Finset.sum_congr rfl ?_; intro a _; simp [F, hne]
        rw [heq]
        exact hjensen_p j
      have hconst_prod : ∏ _j ∈ Finset.univ.erase i, x₀ ^ p ≤
          ∏ j ∈ Finset.univ.erase i, ∑ a ∈ s, F j a := by
        have haux : ∀ T : Finset (Fin k), (∀ j ∈ T, x₀ ^ p ≤ ∑ a ∈ s, F j a) →
            ∏ _j ∈ T, x₀ ^ p ≤ ∏ j ∈ T, ∑ a ∈ s, F j a := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert m T' hm ih =>
              intro hT
              rw [Finset.prod_insert hm, Finset.prod_insert hm]
              have h1 := hT m (Finset.mem_insert_self m T')
              have h2 := ih (fun j hj => hT j (Finset.mem_insert_of_mem hj))
              have hpos0 : 0 ≤ x₀ ^ p := le_of_lt (Real.rpow_pos_of_pos hx₀0 p)
              have hprod0 : 0 ≤ ∏ _j ∈ T', x₀ ^ p :=
                Finset.prod_nonneg (fun _ _ => hpos0)
              exact mul_le_mul h1 h2 hprod0 (le_trans hpos0 h1)
        exact haux (Finset.univ.erase i) hterm_ge
      have hcard : (Finset.univ.erase i : Finset (Fin k)).card = k - 1 := by
        simp
      have hpow_eq : (∏ _j ∈ Finset.univ.erase i, x₀ ^ p) = x₀ ^ (((k : ℝ) - 1) * p) := by
        rw [Finset.prod_const, hcard, ← Real.rpow_natCast (x₀ ^ p), ← Real.rpow_mul (le_of_lt hx₀0)]
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hk_cast, mul_comm]
      rwa [hpow_eq] at hconst_prod
    have := mul_le_mul_of_nonneg_right hprod_ge hsum_i_nn
    linarith
  -- Step 3: Sum over `i : Fin k` and simplify `q₀ * x₀^((k-1)p)`:
  have hsum_i := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hfactor i)
  rw [← Finset.mul_sum] at hsum_i
  have hmul_q := mul_le_mul_of_nonneg_left hsum_i (le_of_lt hq₀_pos)
  have hq_cancel : q₀ * x₀ ^ (((k : ℝ) - 1) * p) =
      binEntropy (x₀ ^ k) / ((k : ℝ) * binEntropy x₀) := by
    dsimp [q₀]
    unfold diagPowerRatio
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hr_ne : x₀ ^ (((k : ℝ) - 1) * p) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx₀0 _)
    have hh_ne : binEntropy x₀ ≠ 0 := ne_of_gt (binEntropy_pos hx₀0 hx₀1)
    field_simp [hk_ne, hr_ne, hh_ne]
  have hlhs_eq : q₀ * (x₀ ^ (((k : ℝ) - 1) * p) * ∑ i : Fin k, ∑ a ∈ s, w i a * binEntropy (val i a)) =
      (binEntropy (x₀ ^ k) / ((k : ℝ) * binEntropy x₀)) *
        ∑ i : Fin k, ∑ a ∈ s, w i a * binEntropy (val i a) := by
    rw [← mul_assoc, hq_cancel]
  rw [hlhs_eq] at hmul_q
  exact le_trans hmul_q hsum_pt

/-- I.i.d. specialization of `mean_constrained_multivariate_entropy_bound`:
`E[h(X₁ ⋯ X_k)] ≥ (h(x₀^k) / h(x₀)) E[h(X₁)]` whenever `E[X₁] ≥ x₀` and `1 ≤ x₀^k + x₀`. -/
theorem mean_constrained_iid_entropy_bound {β : Type*} [DecidableEq β]
    {k : ℕ} (hk : 2 ≤ k) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) (hge : 1 ≤ x₀ ^ k + x₀)
    (s : Finset β) (w val : β → ℝ)
    (hw_nn : ∀ a ∈ s, 0 ≤ w a)
    (hw_sum : ∑ a ∈ s, w a = 1)
    (hval_mem : ∀ a ∈ s, val a ∈ Icc 0 1)
    (hmean : x₀ ≤ ∑ a ∈ s, w a * val a) :
    entropyPowerRatio k x₀ * ∑ a ∈ s, w a * binEntropy (val a) ≤
      ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
        (∏ i : Fin k, w (v i)) * binEntropy (∏ i : Fin k, val (v i)) := by
  have hgen := mean_constrained_multivariate_entropy_bound hk hx₀0 hx₀1 hge
    s (fun _ => w) (fun _ => val)
    (fun _ => hw_nn) (fun _ => hw_sum) (fun _ => hval_mem) (fun _ => hmean)
  refine le_trans ?_ hgen
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hconst : (∑ _i : Fin k, ∑ a ∈ s, w a * binEntropy (val a)) =
      (k : ℝ) * ∑ a ∈ s, w a * binEntropy (val a) := by
    simp [Finset.sum_const]
  rw [hconst]
  unfold entropyPowerRatio
  have hh_ne : binEntropy x₀ ≠ 0 := ne_of_gt (binEntropy_pos hx₀0 hx₀1)
  refine le_of_eq ?_
  field_simp [hk_ne, hh_ne]

end TruthMines.ApproxUnionClosed
