module

public import TruthMines.FourierTail.Modulus

/-!
# Sharp two-sided Fourier-to-Lévy–Prokhorov modulus on the Euclidean ball

Characterizes the sharp worst-case Lévy–Prokhorov / Ky Fan coupling distance
`prokhorov μ ν = inf {r > 0 | ∃ γ ∈ Π(μ, ν), γ{dist x y ≥ r} ≤ r}`
(equal to the classical Lévy–Prokhorov distance by Strassen's theorem) on the closed unit ball
under an arbitrary frequency-dependent radial Fourier discrepancy budget `M : Budget a b`, with
the sharpness construction holding unconditionally for all `a > 0` and `d ≥ 1` (including the
subcritical range `a + d / 2 ≤ 1`).
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset SlicingSharpness CriticalFourierDisk

variable {a b : ℝ} {d : ℕ}

/-- Admissible coupling radii `r > 0` for the Ky Fan / Strassen–Prokhorov distance between `μ`
and `ν`. -/
def prokhorovSet {d : ℕ} (μ ν : Measure (Space d)) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ∃ γ : Measure (Space d × Space d),
    IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧ distTail γ r ≤ r}

/-- The Lévy–Prokhorov / Ky Fan coupling metric `inf {r > 0 | ∃ γ ∈ Π(μ, ν), γ{dist ≥ r} ≤ r}`. -/
def prokhorov {d : ℕ} (μ ν : Measure (Space d)) : ℝ :=
  sInf (prokhorovSet μ ν)

lemma prokhorovSet_bddBelow {d : ℕ} (μ ν : Measure (Space d)) :
    BddBelow (prokhorovSet μ ν) :=
  ⟨0, fun _ hr => hr.1.le⟩

lemma prokhorovSet_nonempty {d : ℕ} (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (prokhorovSet μ ν).Nonempty := by
  refine ⟨2, by norm_num, μ.prod ν, inferInstance, Measure.fst_prod, Measure.snd_prod, ?_⟩
  exact measureReal_le_one.trans (by norm_num)

lemma exists_dyadic_mul_weight_le_one (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) :
    ∃ i : ℕ, dyadic i * M.weight d (dyadic i) ≤ 1 := by
  obtain ⟨i, hi⟩ := exists_weight_dyadic_le_one M d ha
  refine ⟨i, ?_⟩
  exact (mul_le_of_le_one_left (M.weight_pos d (dyadic_pos i)).le (dyadic_le_one i)).trans hi

/-- First dyadic index `k` at which `2^(-k) * M.weight d (2^(-k)) ≤ 1`, i.e.
`(2^(-k))^(1 + d / 2) ≤ M(2^k)`. -/
def prokhorovIndex (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) : ℕ :=
  Nat.find (exists_dyadic_mul_weight_le_one M d ha)

/-- Intrinsic Lévy–Prokhorov scale `2^(-prokhorovIndex M d ha) ∈ (0, 1]` determined by `M`. -/
def prokhorovScale (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) : ℝ :=
  dyadic (prokhorovIndex M d ha)

lemma prokhorovScale_pos (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) :
    0 < prokhorovScale M d ha :=
  dyadic_pos _

lemma prokhorovScale_le_one (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) :
    prokhorovScale M d ha ≤ 1 :=
  dyadic_le_one _

lemma prokhorovScale_mul_weight_le_one (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) :
    prokhorovScale M d ha * M.weight d (prokhorovScale M d ha) ≤ 1 :=
  Nat.find_spec (exists_dyadic_mul_weight_le_one M d ha)

lemma one_lt_dyadic_mul_weight_of_lt_prokhorovIndex {M : Budget a b} {d : ℕ} [NeZero d]
    {ha : 0 < a} {i : ℕ} (hi : i < prokhorovIndex M d ha) :
    1 < dyadic i * M.weight d (dyadic i) :=
  not_le.mp (Nat.find_min (exists_dyadic_mul_weight_le_one M d ha) hi)

/-- **Unconditional Lévy–Prokhorov Lower Bound for General Frequency Budgets (`a > 0`, `d ≥ 1`)**:
Without assuming `1 < a + d / 2`, there exists `c_LP > 0` depending only on `(d, a, b)` such that
for every `M : Budget a b`, some unit-ball pair `μ, ν` satisfying the **pointwise** Fourier bound
`M.Pointwise μ ν` has `c_LP * prokhorovScale M d ha ≤ prokhorov μ ν`. -/
theorem prokhorov_lower_sharp (d : ℕ) [NeZero d] (ha : 0 < a) (b : ℝ) :
    ∃ c_LP : ℝ, 0 < c_LP ∧ c_LP ≤ 1 ∧ ∀ M : Budget a b,
      ∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
        c_LP * prokhorovScale M d ha ≤ prokhorov μ ν := by
  obtain ⟨c, hc_pos, hc_le1, hlow⟩ := lower d ha b
  let c_LP := min c (1 / 3)
  have hc_LP_pos : 0 < c_LP := lt_min hc_pos (by norm_num)
  have hc_LP_le1 : c_LP ≤ 1 := (min_le_left _ _).trans hc_le1
  refine ⟨c_LP, hc_LP_pos, hc_LP_le1, fun M => ?_⟩
  let k := prokhorovIndex M d ha
  let r_star := prokhorovScale M d ha
  have hr_pos : 0 < r_star := prokhorovScale_pos M d ha
  have hr_le1 : r_star ≤ 1 := prokhorovScale_le_one M d ha
  let t : ℕ → ℝ := fun j => dyadic (k + j)
  have hgrid : Grid t := by
    refine ⟨fun j => dyadic_pos (k + j), dyadic_le_one k, fun j => ?_⟩
    change 2 * dyadic (k + (j + 1)) ≤ dyadic (k + j)
    rw [← Nat.add_assoc]
    exact (two_mul_dyadic_succ (k + j)).le
  let g : ℕ → ℝ := fun _ => (1 / 2 : ℝ) * r_star
  have hadm : Admissible M d t g := by
    refine ⟨fun _ => by unfold g; positivity, monotone_const, fun _ => by unfold g; linarith, fun N => ?_⟩
    have hterm : ∀ j ∈ range (N + 1),
        (M.weight d (t j) * g j) ^ 2 ≤ (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ j := by
      intro j _
      have hkj : k ≤ k + j := Nat.le_add_right k j
      have hw_le := weight_dyadic_lower M d hkj
      have hsub : k + j - k = j := Nat.add_sub_cancel_left k j
      rw [hsub] at hw_le
      have hprod_le : M.weight d (t j) * r_star ≤ (dyadic j) ^ (a + loss d) := by
        have h1 : M.weight d (t j) * r_star ≤
            (dyadic j) ^ (a + loss d) * (r_star * M.weight d r_star) := by
          change M.weight d (dyadic (k + j)) * r_star ≤
            (dyadic j) ^ (a + loss d) * (r_star * M.weight d (dyadic k))
          calc
            M.weight d (dyadic (k + j)) * r_star
              ≤ ((dyadic j) ^ (a + loss d) * M.weight d (dyadic k)) * r_star :=
                mul_le_mul_of_nonneg_right hw_le hr_pos.le
            _ = (dyadic j) ^ (a + loss d) * (r_star * M.weight d (dyadic k)) := by ring
        exact h1.trans (mul_le_of_le_one_right (Real.rpow_nonneg (dyadic_pos j).le _)
          (prokhorovScale_mul_weight_le_one M d ha))
      have hnn_lhs : 0 ≤ M.weight d (t j) * g j :=
        mul_nonneg (M.weight_pos d (dyadic_pos _)).le (by positivity)
      have hg_eq : M.weight d (t j) * g j = (1 / 2 : ℝ) * (M.weight d (t j) * r_star) := by
        unfold g; ring
      have hsq1 : (M.weight d (t j) * g j) ^ 2 ≤
          ((1 / 2 : ℝ) * (dyadic j) ^ (a + loss d)) ^ 2 := by
        rw [hg_eq]
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg (M.weight_pos d (dyadic_pos _)).le hr_pos.le))
          (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) 2
      refine hsq1.trans ?_
      have hquarter : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
      rw [mul_pow, hquarter]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have h2exp : (1 : ℝ) ≤ 2 * (a + loss d) := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
        unfold TruthMines.FourierTransport.loss
        linarith
      have hdy_sq : ((dyadic j) ^ (a + loss d)) ^ 2 = (dyadic j) ^ (2 * (a + loss d)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (dyadic_pos j).le]
        ring_nf
      rw [hdy_sq]
      refine (Real.rpow_le_self_of_le_one (dyadic_pos j).le (dyadic_le_one j) h2exp).trans_eq ?_
      rfl
    refine (sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ range (N + 1), ((2 : ℝ)⁻¹) ^ j ≤ 2 := by
      have hid : ∀ m : ℕ, ∑ j ∈ range m, ((2 : ℝ)⁻¹) ^ j + 2 * ((2 : ℝ)⁻¹) ^ m = 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, pow_succ]; linear_combination ih
      have hnn : 0 ≤ 2 * ((2 : ℝ)⁻¹) ^ (N + 1) := by positivity
      linarith [hid (N + 1)]
    linarith
  obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, γ, hγ_p, hγ_l, hγ_r, hreal⟩ :=
    hlow M t g hgrid hadm
  have : IsProbabilityMeasure μ := hμ_p
  have : IsProbabilityMeasure ν := hν_p
  refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, ?_⟩
  apply le_csInf (prokhorovSet_nonempty μ ν)
  intro r hr
  rcases hr with ⟨_hr_pos, η, hη_p, hη_l, hη_r, hη_tail⟩
  by_contra hlt
  push Not at hlt
  have hr_le_cr : r ≤ c * t 0 := by
    have ht0 : t 0 = r_star := by simp [t, r_star, prokhorovScale, k]
    rw [ht0]
    exact hlt.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le)
  have hmono_tail : distTail η (c * t 0) ≤ distTail η r := by
    unfold distTail
    have : IsProbabilityMeasure η := hη_p
    exact measureReal_mono (fun z hz => hr_le_cr.trans hz) (measure_ne_top η _)
  have hleast0 : g 0 ≤ distTail η (c * t 0) := by
    rw [← hreal.exact 0]
    exact hreal.least η hη_p (hη_l.trans hγ_l.symm) (hη_r.trans hγ_r.symm) (c * t 0)
  have hg0 : g 0 = (1 / 2 : ℝ) * r_star := rfl
  have hc_LP_third : c_LP * r_star ≤ (1 / 3 : ℝ) * r_star :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le
  linarith

/-- **Sharp Two-Sided Fourier-to-Lévy–Prokhorov Modulus Theorem**:
For `d ≥ 1` and `0 < a ≤ b` (`1 < a + d / 2`), there exist `0 < c_LP ≤ 1 ≤ C_LP` depending only on
`(d, a, b)` such that for every frequency-dependent radial Fourier budget `M : Budget a b`:
1. Every unit-ball pair `μ, ν` satisfying the angular RMS bound `M.Spherical μ ν 1` satisfies
   `prokhorov μ ν ≤ C_LP * prokhorovScale M d ha`.
2. Conversely, there exist unit-ball `μ, ν` satisfying `M.Pointwise μ ν` with
   `c_LP * prokhorovScale M d ha ≤ prokhorov μ ν`. -/
theorem prokhorov_sharp_bounds (d : ℕ) [NeZero d] (ha : 0 < a) (hb : a ≤ b)
    (hp : 1 < a + loss d) :
    ∃ c_LP C_LP : ℝ, 0 < c_LP ∧ c_LP ≤ 1 ∧ 1 ≤ C_LP ∧ ∀ M : Budget a b,
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
        prokhorov μ ν ≤ C_LP * prokhorovScale M d ha) ∧
      (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
        c_LP * prokhorovScale M d ha ≤ prokhorov μ ν) := by
  obtain ⟨_, C, _, _, h1C, hclass⟩ := classification d ha hb hp
  obtain ⟨c_LP, hc_pos, hc_le1, hlow⟩ := prokhorov_lower_sharp d ha b
  let C_LP := 3 * C
  have h1_CLP : 1 ≤ C_LP := by unfold C_LP; linarith
  refine ⟨c_LP, C_LP, hc_pos, hc_le1, h1_CLP, fun M => ⟨?_, hlow M⟩⟩
  intro μ ν _ _ hμ hν hS
  obtain ⟨γ, hγ, hl, hr, hadm⟩ := (hclass M).1 μ ν hμ hν hS
  have : IsProbabilityMeasure γ := hγ
  have hA : Admissible M d dyadic (fun i => distTail γ (C * dyadic i)) :=
    hadm dyadic grid_dyadic
  let k := prokhorovIndex M d ha
  let r_star := prokhorovScale M d ha
  let R := C_LP * r_star
  have hR_pos : 0 < R := mul_pos (zero_lt_one.trans_le h1_CLP) (prokhorovScale_pos M d ha)
  apply csInf_le (prokhorovSet_bddBelow μ ν)
  refine ⟨hR_pos, γ, hγ, hl, hr, ?_⟩
  by_cases hk0 : k = 0
  · have hr1 : r_star = 1 := by simp [r_star, prokhorovScale, k, hk0]
    have hR_gt2 : 2 < R := by unfold R C_LP; rw [hr1]; linarith
    have htail_zero : distTail γ R = 0 := by
      unfold distTail
      rw [measureReal_eq_zero_iff]
      apply measure_mono_null (t := {z : Space d × Space d | ¬ dist z.1 z.2 ≤ 2})
      · intro z hz
        change ¬ dist z.1 z.2 ≤ 2
        linarith [show R ≤ dist z.1 z.2 from hz]
      · exact ae_iff.mp (ae_dist_le_two hμ hν hl hr)
    rw [htail_zero]
    exact hR_pos.le
  · have hk1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one
    have hu_prev := one_lt_dyadic_mul_weight_of_lt_prokhorovIndex (M := M) (d := d) (ha := ha) hk1
    have hdy_prev : dyadic (k - 1) = 2 * r_star := by
      change dyadic (k - 1) = 2 * dyadic k
      have hk_eq : k = (k - 1) + 1 := by omega
      nth_rw 2 [hk_eq]
      rw [two_mul_dyadic_succ]
    rw [hdy_prev] at hu_prev
    have hw_single : (M.weight d (dyadic (k - 1)) * distTail γ (C * dyadic (k - 1))) ^ 2 ≤ 1 := by
      have hmem : k - 1 ∈ range (k - 1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self (k - 1))
      exact (Finset.single_le_sum (f := fun i => (M.weight d (dyadic i) * distTail γ (C * dyadic i)) ^ 2) (fun _ _ => sq_nonneg _) hmem).trans (hA.square (k - 1))
    have hw_prod : M.weight d (2 * r_star) * distTail γ (C * (2 * r_star)) ≤ 1 := by
      rw [← hdy_prev]
      exact le_of_sq_le_sq (by simpa using hw_single) zero_le_one
    have hw_pos : 0 < M.weight d (2 * r_star) :=
      M.weight_pos d (by have := prokhorovScale_pos M d ha; positivity)
    have htail_2C : distTail γ (2 * C * r_star) ≤ 2 * r_star := by
      have heq : 2 * C * r_star = C * (2 * r_star) := by ring
      rw [heq]
      have h1 : distTail γ (C * (2 * r_star)) ≤ 1 / M.weight d (2 * r_star) := by
        rw [le_div_iff₀ hw_pos, mul_comm]
        exact hw_prod
      have h2 : 1 / M.weight d (2 * r_star) ≤ 2 * r_star := by
        rw [div_le_iff₀ hw_pos]
        exact hu_prev.le
      exact h1.trans h2
    have h2C_le_R : 2 * C * r_star ≤ R := by
      unfold R C_LP
      have := (prokhorovScale_pos M d ha).le
      nlinarith
    have hmono : distTail γ R ≤ distTail γ (2 * C * r_star) := by
      unfold distTail
      exact measureReal_mono (fun z hz => h2C_le_R.trans hz) (measure_ne_top γ _)
    have h2r_le_R : 2 * r_star ≤ R := by
      unfold R C_LP
      have := (prokhorovScale_pos M d ha).le
      nlinarith
    exact (hmono.trans htail_2C).trans h2r_le_R

/-- **Sharp Power-Budget Fourier-to-Lévy–Prokhorov Exponent (`D^(1 / (1 + h + d / 2))`)**:
For `d ≥ 1` and `h > 0` (`1 < h + d / 2`), the worst-case Lévy–Prokhorov distance on the closed
unit ball under Fourier discrepancy `D` (`0 < D ≤ 1`) has exact order `D^(1 / (1 + h + d / 2))`. -/
theorem prokhorov_power_sharp (d : ℕ) [NeZero d] {h : ℝ} (hh : 0 < h)
    (hpc : 1 < h + loss d) :
    ∃ c_LP C_LP : ℝ, 0 < c_LP ∧ c_LP ≤ C_LP ∧ ∀ {D : ℝ}, 0 < D → D ≤ 1 →
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → FourierTransport.Angular μ ν h D →
        prokhorov μ ν ≤ C_LP * D ^ (1 / (1 + h + loss d))) ∧
      (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ FourierTransport.Uniform μ ν h D ∧
        c_LP * D ^ (1 / (1 + h + loss d)) ≤ prokhorov μ ν) := by
  obtain ⟨c₀, C₀, hc₀_pos, hc₀_le1, h1_C₀, hLP⟩ := prokhorov_sharp_bounds d hh le_rfl hpc
  let q := 1 + h + loss d
  have hq_pos : 0 < q := by unfold q; linarith
  refine ⟨c₀ / 2, C₀, half_pos hc₀_pos, by linarith, fun {D} hD hD1 => ?_⟩
  let M := Budget.scaledPower hh hD
  let k := prokhorovIndex M d hh
  let r_star := prokhorovScale M d hh
  have hr_up : r_star ≤ D ^ (1 / q) := by
    have hwk := prokhorovScale_mul_weight_le_one M d hh
    change r_star * M.weight d r_star ≤ 1 at hwk
    rw [Budget.scaledPower_weight hh hD d (prokhorovScale_pos M d hh)] at hwk
    have hmul : r_star * (r_star ^ (h + loss d) / D) = r_star ^ q / D := by
      rw [← mul_div_assoc]
      congr 1
      have h1 : r_star * r_star ^ (h + loss d) =
          r_star ^ (1 : ℝ) * r_star ^ (h + loss d) := by rw [Real.rpow_one]
      have hq_eq : (1 : ℝ) + (h + loss d) = q := by unfold q; ring
      rw [h1, ← Real.rpow_add (prokhorovScale_pos M d hh), hq_eq]
    rw [hmul, div_le_one hD] at hwk
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (prokhorovScale_pos M d hh).le _) hwk (one_div_nonneg.mpr hq_pos.le)
    rwa [← Real.rpow_mul (prokhorovScale_pos M d hh).le, mul_one_div_cancel hq_pos.ne',
      Real.rpow_one] at h1
  have hr_low : (1 / 2 : ℝ) * D ^ (1 / q) ≤ r_star := by
    by_cases hk0 : k = 0
    · have hr1 : r_star = 1 := by simp [r_star, prokhorovScale, k, hk0]
      rw [hr1]
      have hD_pow : D ^ (1 / q) ≤ 1 :=
        Real.rpow_le_one hD.le hD1 (one_div_nonneg.mpr hq_pos.le)
      linarith
    · have hk1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one
      have hprev := one_lt_dyadic_mul_weight_of_lt_prokhorovIndex (M := M) (d := d) (ha := hh) hk1
      rw [Budget.scaledPower_weight hh hD d (dyadic_pos (k - 1))] at hprev
      have hstep : dyadic (k - 1) = 2 * r_star := by
        change dyadic (k - 1) = 2 * dyadic k
        have hk_eq : k = (k - 1) + 1 := by omega
        nth_rw 2 [hk_eq]
        rw [two_mul_dyadic_succ]
      rw [hstep] at hprev
      have h2r_pos : 0 < 2 * r_star := by have := prokhorovScale_pos M d hh; positivity
      have hmul : (2 * r_star) * ((2 * r_star) ^ (h + loss d) / D) = (2 * r_star) ^ q / D := by
        rw [← mul_div_assoc]
        congr 1
        have h1 : (2 * r_star) * (2 * r_star) ^ (h + loss d) =
            (2 * r_star) ^ (1 : ℝ) * (2 * r_star) ^ (h + loss d) := by rw [Real.rpow_one]
        have hq_eq : (1 : ℝ) + (h + loss d) = q := by unfold q; ring
        rw [h1, ← Real.rpow_add h2r_pos, hq_eq]
      rw [hmul, one_lt_div hD] at hprev
      have h1 := Real.rpow_le_rpow hD.le hprev.le (one_div_nonneg.mpr hq_pos.le)
      rw [← Real.rpow_mul h2r_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1
      linarith
  refine ⟨?_, ?_⟩
  · intro μ ν _ _ hμ hν hAng
    have hSph : M.Spherical μ ν 1 := ⟨zero_le_one, fun ξ => by
      simpa only [M, Budget.scaledPower, one_mul] using hAng.bound ξ⟩
    refine ((hLP M).1 μ ν hμ hν hSph).trans ?_
    exact mul_le_mul_of_nonneg_left hr_up (zero_le_one.trans h1_C₀)
  · obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, hge⟩ := (hLP M).2
    have hUnif : FourierTransport.Uniform μ ν h D :=
      ⟨hD.le, fun ξ => by simpa only [M, Budget.scaledPower] using hpt ξ⟩
    refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hUnif, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hr_low hc₀_pos.le
    calc
      (c₀ / 2) * D ^ (1 / q) = c₀ * ((1 / 2 : ℝ) * D ^ (1 / q)) := by ring
      _ ≤ c₀ * r_star := hmul
      _ ≤ prokhorov μ ν := hge

end TruthMines.FourierTail
