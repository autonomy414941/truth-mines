module

public import TruthMines.NoSlipInviscidLimit.Calculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometry of the wall layer

For a smooth domain `{ρ < 0}`: the derivative of `ρ` is bounded below near the boundary, the layer
`{-ρ ≤ 2h}` has area `O(h)`, and every point `x` of the domain is within `O(-ρ x)` of the zero set
of `ρ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

namespace SmoothDomain

variable (Ω : SmoothDomain)

theorem isOpen_carrier : IsOpen Ω.carrier := isOpen_lt Ω.smooth.continuous continuous_const

theorem measurableSet_carrier : MeasurableSet Ω.carrier := Ω.isOpen_carrier.measurableSet

theorem isBounded_carrier : Bornology.IsBounded Ω.carrier := Ω.bounded

theorem isCompact_closure : IsCompact (closure Ω.carrier) :=
  Ω.isBounded_carrier.isCompact_closure

instance isFiniteMeasure_restrict : IsFiniteMeasure (volume.restrict Ω.carrier) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact Ω.isBounded_carrier.measure_lt_top⟩

theorem rho_nonpos_of_mem_closure {x : Plane} (hx : x ∈ closure Ω.carrier) : Ω.ρ x ≤ 0 := by
  have h : closure Ω.carrier ⊆ {x | Ω.ρ x ≤ 0} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le Ω.smooth.continuous continuous_const)
    have hy' : Ω.ρ y < 0 := hy
    exact hy'.le
  exact h hx

/-- A radius containing the domain. -/
theorem exists_radius : ∃ R : ℝ, 0 < R ∧ Ω.carrier ⊆ Metric.ball 0 R := by
  obtain ⟨R, hR⟩ := Ω.isBounded_carrier.subset_ball 0
  exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩

/-- The wall layer `{0 < -ρ ≤ 2h}`. -/
def strip (h : ℝ) : Set Plane := {x | Ω.ρ x < 0 ∧ -(Ω.ρ x) ≤ 2 * h}

theorem measurableSet_strip (h : ℝ) : MeasurableSet (Ω.strip h) :=
  (measurableSet_lt Ω.smooth.continuous.measurable measurable_const).inter
    (measurableSet_le Ω.smooth.continuous.measurable.neg measurable_const)

/-- The derivative of the defining function is bounded below near the boundary. -/
theorem exists_nondegenerate : ∃ m : ℝ, 0 < m ∧
    ∀ x ∈ Ω.carrier, -(Ω.ρ x) < m → m ≤ ‖fderiv ℝ Ω.ρ x‖ := by
  have hD : Continuous (fderiv ℝ Ω.ρ) := Ω.smooth.continuous_fderiv (by simp)
  have hF : Continuous fun x => max (-(Ω.ρ x)) ‖fderiv ℝ Ω.ρ x‖ :=
    Ω.smooth.continuous.neg.max hD.norm
  rcases (closure Ω.carrier).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have : x ∈ closure Ω.carrier := subset_closure hx
    simp [he] at this
  · obtain ⟨y, hy, hmin⟩ := Ω.isCompact_closure.exists_isMinOn hne hF.continuousOn
    refine ⟨max (-(Ω.ρ y)) ‖fderiv ℝ Ω.ρ y‖, ?_, fun x hx hlt => ?_⟩
    · rcases (Ω.rho_nonpos_of_mem_closure hy).lt_or_eq with h | h
      · exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right (norm_pos_iff.mpr (Ω.regular y h))
    · have h := hmin (subset_closure hx)
      simp only [mem_ofPred_eq] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hlt)
      · exact h

theorem norm_sq_le_sum (L : Plane →L[ℝ] ℝ) : ‖L‖ ^ 2 ≤ 2 * ∑ i, (L (unit i)) ^ 2 := by
  have h : ‖L‖ ≤ |L (unit 0)| + |L (unit 1)| := by
    refine L.opNorm_le_bound (by positivity) fun x => ?_
    have hx : x = x 0 • unit 0 + x 1 • unit 1 := by
      ext i
      fin_cases i <;> simp
    have h0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have h1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
    calc ‖L x‖ = |x 0 * L (unit 0) + x 1 * L (unit 1)| := by
          conv_lhs => rw [hx]
          rw [map_add, map_smul, map_smul, Real.norm_eq_abs]
          simp only [smul_eq_mul]
      _ ≤ |x 0| * |L (unit 0)| + |x 1| * |L (unit 1)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ ‖x‖ * |L (unit 0)| + ‖x‖ * |L (unit 1)| := by
          gcongr
          · exact h0
          · exact h1
      _ = (|L (unit 0)| + |L (unit 1)|) * ‖x‖ := by ring
  rw [Fin.sum_univ_two]
  calc ‖L‖ ^ 2 ≤ (|L (unit 0)| + |L (unit 1)|) ^ 2 := by gcongr
    _ ≤ 2 * (|L (unit 0)| ^ 2 + |L (unit 1)| ^ 2) := by
        nlinarith [sq_nonneg (|L (unit 0)| - |L (unit 1)|)]
    _ = 2 * (L (unit 0) ^ 2 + L (unit 1) ^ 2) := by rw [sq_abs, sq_abs]

/-- The wall layer has area `O(h)`. -/
theorem exists_strip_volume : ∃ C h₀ : ℝ, 0 ≤ C ∧ 0 < h₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → volume.real (Ω.strip h) ≤ C * h := by
  obtain ⟨m, hm, hnd⟩ := Ω.exists_nondegenerate
  obtain ⟨R, hR, hball⟩ := Ω.exists_radius
  let κ : ContDiffBump (0 : Plane) := ⟨R, R + 1, hR, by linarith⟩
  have hκs : ContDiff ℝ ∞ κ := κ.contDiff
  have hρD : ContDiff ℝ ∞ (fderiv ℝ Ω.ρ) := Ω.smooth.fderiv_right (by simp)
  let A : Fin 2 → Plane → ℝ := fun i x => κ x * fderiv ℝ Ω.ρ x (unit i)
  have hA : ∀ i, ContDiff ℝ ∞ (A i) := fun i => hκs.mul (hρD.clm_apply contDiff_const)
  have hAc : ∀ i, HasCompactSupport (A i) := fun i => κ.hasCompactSupport.mul_right
  let B : ℝ := 10 * ∑ i, ∫ x, |fderiv ℝ (A i) x (unit i)|
  have hBnn : 0 ≤ B := by
    have : 0 ≤ ∑ i, ∫ x, |fderiv ℝ (A i) x (unit i)| :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun x => abs_nonneg _
    positivity
  refine ⟨2 * B / m ^ 2, m / 3, by positivity, by positivity, fun h hh hle => ?_⟩
  let F : Plane → ℝ := fun x => 5 * Real.arctan (Ω.ρ x / h)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_const.mul (Real.contDiff_arctan.comp (Ω.smooth.div_const h))
  have hF' : ∀ x v, fderiv ℝ F x v = 5 * (1 / (1 + (Ω.ρ x / h) ^ 2)) * (fderiv ℝ Ω.ρ x v / h) := by
    intro x v
    have h1 : HasFDerivAt (fun y => Ω.ρ y / h) (h⁻¹ • fderiv ℝ Ω.ρ x) x := by
      have := ((Ω.smooth.differentiable (by simp)) x).hasFDerivAt.const_smul h⁻¹
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [div_eq_inv_mul]
    have h2 := (h1.arctan.const_mul 5).fderiv
    change fderiv ℝ (fun y => 5 * Real.arctan (Ω.ρ y / h)) x v = _
    rw [h2]
    simp only [smul_apply, smul_eq_mul]
    field_simp
  have hFb : ∀ x, |F x| ≤ 10 := by
    intro x
    have h1 := Real.arctan_lt_pi_div_two (Ω.ρ x / h)
    have h2 := Real.neg_pi_div_two_lt_arctan (Ω.ρ x / h)
    have h3 := Real.pi_le_four
    rw [abs_le]
    constructor <;> simp only [F] <;> linarith
  have hparts : ∀ i, ∫ x, A i x * fderiv ℝ F x (unit i) =
      -∫ x, fderiv ℝ (A i) x (unit i) * F x := by
    intro i
    have hDA : Continuous fun x => fderiv ℝ (A i) x (unit i) :=
      ((hA i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hDF : Continuous fun x => fderiv ℝ F x (unit i) :=
      (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => ((hA i).differentiable (by simp)) x) (fun x _ => (hF.differentiable (by simp)) x)
    · exact (hDA.mul hF.continuous).integrable_of_hasCompactSupport
        ((((hAc i).fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L (unit i))
          (by simp)).mul_right)
    · exact ((hA i).continuous.mul hDF).integrable_of_hasCompactSupport (hAc i).mul_right
    · exact ((hA i).continuous.mul hF.continuous).integrable_of_hasCompactSupport (hAc i).mul_right
  have hintA : ∀ i, Integrable fun x => A i x * fderiv ℝ F x (unit i) := fun i =>
    ((hA i).continuous.mul ((hF.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hAc i).mul_right
  have hupper : ∫ x, ∑ i, A i x * fderiv ℝ F x (unit i) ≤ B := by
    rw [integral_finsetSum _ fun i _ => hintA i]
    simp only [B, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hparts i, ← integral_neg, ← integral_const_mul]
    refine integral_mono ?_ ?_ ?_
    · refine Integrable.neg ?_
      exact ((((hA i).continuous_fderiv (by simp)).clm_apply continuous_const).mul
        hF.continuous).integrable_of_hasCompactSupport
          ((((hAc i).fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L (unit i))
            (by simp)).mul_right)
    · refine Integrable.const_mul ?_ 10
      exact ((((hA i).continuous_fderiv (by simp)).clm_apply continuous_const).abs
        ).integrable_of_hasCompactSupport
          (((hAc i).fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => |L (unit i)|) (by simp))
    · intro x
      have h1 : -(fderiv ℝ (A i) x (unit i) * F x) ≤ |fderiv ℝ (A i) x (unit i)| * |F x| := by
        rw [← abs_mul]
        exact neg_le_abs _
      have h2 := mul_le_mul_of_nonneg_left (hFb x) (abs_nonneg (fderiv ℝ (A i) x (unit i)))
      simp only
      linarith
  have hpos : ∀ x, 0 ≤ ∑ i, A i x * fderiv ℝ F x (unit i) := by
    intro x
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [A, hF']
    have h1 : 0 ≤ κ x := κ.nonneg
    have h2 : 0 ≤ fderiv ℝ Ω.ρ x (unit i) * fderiv ℝ Ω.ρ x (unit i) := mul_self_nonneg _
    have h3 : 0 < 1 / (1 + (Ω.ρ x / h) ^ 2) := by positivity
    calc (0 : ℝ) ≤ κ x * (5 * (1 / (1 + (Ω.ρ x / h) ^ 2))) *
          (fderiv ℝ Ω.ρ x (unit i) * fderiv ℝ Ω.ρ x (unit i)) / h := by positivity
      _ = _ := by ring
  have hlower : ∀ x ∈ Ω.strip h, m ^ 2 / (2 * h) ≤ ∑ i, A i x * fderiv ℝ F x (unit i) := by
    intro x hx
    have hxΩ : x ∈ Ω.carrier := hx.1
    have hκ1 : κ x = 1 := κ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hball hxΩ))
    have hgrad : m ≤ ‖fderiv ℝ Ω.ρ x‖ := hnd x hxΩ (by linarith [hx.2])
    have hsum := norm_sq_le_sum (fderiv ℝ Ω.ρ x)
    have hq : (Ω.ρ x / h) ^ 2 ≤ 4 := by
      have h1 : -(2 * h) ≤ Ω.ρ x := by linarith [hx.2]
      have h2 : Ω.ρ x < 0 := hx.1
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    have hfac : 1 ≤ 5 * (1 / (1 + (Ω.ρ x / h) ^ 2)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    have hS : ∑ i, A i x * fderiv ℝ F x (unit i) =
        5 * (1 / (1 + (Ω.ρ x / h) ^ 2)) * ((∑ i, (fderiv ℝ Ω.ρ x (unit i)) ^ 2) / h) := by
      simp only [A, hF', hκ1, Fin.sum_univ_two]
      ring
    rw [hS]
    have hm2 : m ^ 2 / 2 ≤ ∑ i, (fderiv ℝ Ω.ρ x (unit i)) ^ 2 := by
      have : m ^ 2 ≤ ‖fderiv ℝ Ω.ρ x‖ ^ 2 := by gcongr
      linarith
    calc m ^ 2 / (2 * h) = 1 * (m ^ 2 / 2 / h) := by field_simp
      _ ≤ _ := by gcongr
  have hfin : volume (Ω.strip h) ≠ ⊤ :=
    ((Ω.isBounded_carrier.subset fun x hx => hx.1).measure_lt_top).ne
  have hchain : m ^ 2 / (2 * h) * volume.real (Ω.strip h) ≤ B := by
    calc m ^ 2 / (2 * h) * volume.real (Ω.strip h)
        = ∫ _ in Ω.strip h, m ^ 2 / (2 * h) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Ω.strip h, ∑ i, A i x * fderiv ℝ F x (unit i) :=
          setIntegral_mono_on (integrableOn_const hfin)
            (integrable_finsetSum _ fun i _ => hintA i).integrableOn (Ω.measurableSet_strip h) hlower
      _ ≤ ∫ x, ∑ i, A i x * fderiv ℝ F x (unit i) :=
          setIntegral_le_integral (integrable_finsetSum _ fun i _ => hintA i)
            (Eventually.of_forall hpos)
      _ ≤ B := hupper
  have hm2 : 0 < m ^ 2 / (2 * h) := by positivity
  calc volume.real (Ω.strip h) = (m ^ 2 / (2 * h) * volume.real (Ω.strip h)) / (m ^ 2 / (2 * h)) := by
        field_simp
    _ ≤ B / (m ^ 2 / (2 * h)) := by gcongr
    _ = 2 * B / m ^ 2 * h := by field_simp

/-- Near the boundary, a segment of length at most a multiple of `-ρ` leads from a point of the
domain to the zero set of `ρ`, and along it `ρ` stays between its initial value and zero. -/
theorem exists_path_to_zero : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ω.carrier, -(Ω.ρ x) ≤ δ →
    ∃ (v : Plane) (s : ℝ), ‖v‖ ≤ 1 ∧ 0 ≤ s ∧ s ≤ C * (-(Ω.ρ x)) ∧ Ω.ρ (x + s • v) = 0 ∧
      ∀ r ∈ Icc 0 s, Ω.ρ x ≤ Ω.ρ (x + r • v) ∧ Ω.ρ (x + r • v) ≤ 0 := by
  obtain ⟨m, hm, hnd⟩ := Ω.exists_nondegenerate
  obtain ⟨R, hR, hball⟩ := Ω.exists_radius
  have hρD : ContDiff ℝ ∞ (fderiv ℝ Ω.ρ) := Ω.smooth.fderiv_right (by simp)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Plane) (R + 1)).exists_bound_of_continuousOn
    (hρD.continuous_fderiv (by simp)).continuousOn
  let L' : ℝ := max L 1
  have hL'1 : 1 ≤ L' := le_max_right _ _
  have hL' : ∀ x ∈ Metric.closedBall (0 : Plane) (R + 1), ‖fderiv ℝ (fderiv ℝ Ω.ρ) x‖ ≤ L' :=
    fun x hx => (hL x hx).trans (le_max_left _ _)
  let r : ℝ := min 1 (m / (4 * L'))
  have hr : 0 < r := lt_min one_pos (by positivity)
  refine ⟨4 / m, min (m / 2) (m / 4 * r), by positivity, lt_min (by positivity) (by positivity),
    fun x hx hδ => ?_⟩
  have hρx : Ω.ρ x < 0 := hx
  have hgrad : m ≤ ‖fderiv ℝ Ω.ρ x‖ := by
    refine hnd x hx ?_
    have := hδ.trans (min_le_left _ _)
    linarith
  obtain ⟨v, hv1, hv⟩ : ∃ v : Plane, ‖v‖ ≤ 1 ∧ m / 2 ≤ fderiv ℝ Ω.ρ x v := by
    obtain ⟨v, hv1, hv⟩ := (fderiv ℝ Ω.ρ x).exists_lt_apply_of_lt_opNorm
      (r := m / 2) (by linarith)
    rw [Real.norm_eq_abs] at hv
    rcases abs_cases (fderiv ℝ Ω.ρ x v) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨v, hv1.le, by linarith⟩
    · refine ⟨-v, by rw [norm_neg]; exact hv1.le, ?_⟩
      rw [map_neg]
      linarith
  let s₀ : ℝ := 4 / m * (-(Ω.ρ x))
  have hs₀ : 0 ≤ s₀ := mul_nonneg (by positivity) (by linarith)
  have hs₀r : s₀ ≤ r := by
    have h1 := hδ.trans (min_le_right _ _)
    calc s₀ ≤ 4 / m * (m / 4 * r) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r := by field_simp
  have hxR : ‖x‖ < R := by simpa using hball hx
  have hmem : ∀ s ∈ Icc 0 s₀, x + s • v ∈ Metric.closedBall (0 : Plane) (R + 1) := by
    intro s hs
    rw [mem_closedBall_zero_iff]
    have h1 : ‖s • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖v‖ ≤ 1 * 1 := mul_le_mul (hs.2.trans (hs₀r.trans (min_le_left _ _))) hv1
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith [norm_add_le x (s • v)]
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Ω.ρ (x + s • v)) (fderiv ℝ Ω.ρ (x + s • v) v) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    exact ((Ω.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
  have hder : ∀ s ∈ Icc 0 s₀, m / 4 ≤ fderiv ℝ Ω.ρ (x + s • v) v := by
    intro s hs
    have hx0 : x ∈ Metric.closedBall (0 : Plane) (R + 1) := by
      rw [mem_closedBall_zero_iff]
      linarith
    have h1 := (convex_closedBall (0 : Plane) (R + 1)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun y _ => (hρD.differentiable (by simp)) y) hL' hx0 (hmem s hs)
    have h2 : ‖x + s • v - x‖ ≤ s := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_right hs.1 hv1
    have h3 : |(fderiv ℝ Ω.ρ (x + s • v) - fderiv ℝ Ω.ρ x) v| ≤ L' * s := by
      calc |(fderiv ℝ Ω.ρ (x + s • v) - fderiv ℝ Ω.ρ x) v|
          ≤ ‖fderiv ℝ Ω.ρ (x + s • v) - fderiv ℝ Ω.ρ x‖ * ‖v‖ := by
            rw [← Real.norm_eq_abs]
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ Ω.ρ (x + s • v) - fderiv ℝ Ω.ρ x‖ * 1 := by gcongr
        _ ≤ L' * s := by
            rw [mul_one]
            exact h1.trans (by gcongr)
    have h4 : L' * s ≤ m / 4 := by
      have h5 : s ≤ m / (4 * L') := hs.2.trans (hs₀r.trans (min_le_right _ _))
      calc L' * s ≤ L' * (m / (4 * L')) := by gcongr
        _ = m / 4 := by field_simp
    rw [sub_apply] at h3
    linarith [(abs_le.mp h3).1]
  have hcont : Continuous fun s : ℝ => Ω.ρ (x + s • v) :=
    Ω.smooth.continuous.comp (by fun_prop)
  have hgrow := (convex_Icc (0 : ℝ) s₀).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
    (fun s _ => (hg s).differentiableAt.differentiableWithinAt) (C := m / 4)
    (fun s hs => by rw [(hg s).deriv]; exact hder s (interior_subset hs)) 0
    (left_mem_Icc.mpr hs₀) s₀ (right_mem_Icc.mpr hs₀) hs₀
  have hend : 0 ≤ Ω.ρ (x + s₀ • v) := by
    have h1 : m / 4 * (s₀ - 0) = -(Ω.ρ x) := by
      simp only [s₀]
      field_simp
      ring
    simp only [zero_smul, add_zero] at hgrow
    linarith
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc hs₀ hcont.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hρx.le, hend⟩)
  have hmono : MonotoneOn (fun s : ℝ => Ω.ρ (x + s • v)) (Icc 0 s₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 s₀) hcont.continuousOn
      (fun r _ => (hg r).differentiableAt.differentiableWithinAt) fun r hr => by
        rw [(hg r).deriv]
        exact (by positivity : 0 ≤ m / 4).trans (hder r (interior_subset hr))
  refine ⟨v, s, hv1, hs.1, hs.2, hz, fun r hr => ⟨?_, ?_⟩⟩
  · have h1 := hmono (left_mem_Icc.mpr hs₀) ⟨hr.1, hr.2.trans hs.2⟩ hr.1
    simpa using h1
  · have h1 := hmono ⟨hr.1, hr.2.trans hs.2⟩ hs hr.2
    exact h1.trans hz.le

/-- Near the boundary, the distance to the zero set of `ρ` is at most a multiple of `-ρ`. -/
theorem exists_near_zero : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ω.carrier, -(Ω.ρ x) ≤ δ →
    ∃ z, Ω.ρ z = 0 ∧ ‖x - z‖ ≤ C * (-(Ω.ρ x)) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := Ω.exists_path_to_zero
  refine ⟨C, δ, hC, hδ, fun x hx hxδ => ?_⟩
  obtain ⟨v, s, hv, hs, hsC, hz, -⟩ := h x hx hxδ
  refine ⟨x + s • v, hz, ?_⟩
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs]
  exact (mul_le_of_le_one_right hs hv).trans hsC

end SmoothDomain

end TruthMines.NoSlipInviscidLimit
