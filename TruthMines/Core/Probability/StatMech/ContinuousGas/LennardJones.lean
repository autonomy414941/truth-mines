module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import TruthMines.Core.Probability.StatMech.ContinuousGas.PairPotential

/-!
# Gases with potentials of Lennard-Jones type, and hard spheres

A potential in dimension `d` is of Lennard-Jones type if it is infinite at the origin and, for some
`s > d`, at least `a / ‖x‖ ^ s` near the origin with `a > 0`, bounded below, and at most
`A / ‖x‖ ^ s` in absolute value far from the origin.

* `IsLennardJonesType.exists_isStable`, `IsLennardJonesType.isRegular`: these potentials are stable,
  and regular at all temperatures.
* `IsLennardJonesType.exists_pressure`, `IsLennardJonesType.exists_correlation`: the theorem of
  Penrose and Ruelle for these potentials, with hypotheses on the potential only.
* `isLennardJonesType_lennardJones`: the Lennard-Jones potential
  `4 ε ((σ / ‖x‖) ^ 12 - (σ / ‖x‖) ^ 6)` is of this type in dimensions `d ≤ 5`.
* `isStable_hardSphere`, `isRegular_hardSphere`: the hard-sphere potential is stable with `B = 0`,
  and `C(β)` is the volume of the ball whose radius is the diameter of the spheres.

For stability it is enough that in every configuration there is a particle whose interaction with
the others is at least `-B`. Take one of the two particles with the smallest distance `δ`. The
attraction of the particles outside of a fixed ball is at most a constant times `δ ^ (-d)`, because
the balls of radius `δ / 2` about the particles are disjoint (`exists_sum_rpow_le`). If `δ` is
small, the repulsion `a δ ^ (-s)` of the nearest particle is larger.

Reference: D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin, 1969, Chapters 3 and 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Finset Filter Metric MeasureTheory Topology Module

section Separated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integrable_rpow_off_ball {s c : ℝ} (hs : finrank ℝ E < s) (hc : 0 < c) :
    Integrable ({x : E | c ≤ ‖x‖}.indicator fun x ↦ ‖x‖ ^ (-s)) μ := by
  have hs₀ : 0 < s := (Nat.cast_nonneg _).trans_lt hs
  refine ((integrable_one_add_norm (μ := μ) hs).const_mul ((1 / c + 1) ^ s)).mono'
    (((measurable_norm.pow_const _).indicator
      (measurableSet_le measurable_const measurable_norm)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : c ≤ ‖x‖
  · have hx₀ : 0 < ‖x‖ := hc.trans_le hx
    rw [Set.indicator_of_mem (by exact hx), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hx₀.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Real.mul_rpow (by positivity) hx₀.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hs₀.le
    have h₁ : 1 ≤ 1 / c * ‖x‖ := by rw [one_div, inv_mul_eq_div]; exact (one_le_div hc).2 hx
    linarith
  · rw [Set.indicator_of_notMem (by exact hx), norm_zero]
    positivity

/-- The sum of `‖y‖ ^ (-s)` over points `y` with mutual distances at least `δ`, which also have
the distance `δ` from the origin and lie outside of a fixed ball, is at most a constant times
`δ ^ (-d)`. -/
theorem exists_sum_rpow_le {s c : ℝ} (hs : finrank ℝ E < s) (hc : 0 < c) :
    ∃ K, 0 ≤ K ∧ ∀ (ι : Type) (S : Finset ι) (y : ι → E) (δ : ℝ), 0 < δ →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ dist (y i) (y j)) → (∀ i ∈ S, δ ≤ ‖y i‖) →
      (∀ i ∈ S, c ≤ ‖y i‖) → ∑ i ∈ S, ‖y i‖ ^ (-s) ≤ K * (δ ^ finrank ℝ E)⁻¹ := by
  have hs₀ : 0 < s := (Nat.cast_nonneg _).trans_lt hs
  let μ : Measure E := Measure.addHaar
  set d := finrank ℝ E
  set F : E → ℝ := {x : E | c / 2 ≤ ‖x‖}.indicator fun x ↦ ‖x‖ ^ (-s) with hF
  have hFi : Integrable F μ := integrable_rpow_off_ball μ hs (half_pos hc)
  have hF₀ (x : E) : 0 ≤ F x := Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  set V := μ.real (ball (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨(3 / 2) ^ s * 2 ^ d * V⁻¹ * ∫ x, F x ∂μ,
    mul_nonneg (by positivity) (integral_nonneg hF₀), fun ι S y δ hδ hsep hyδ hyc ↦ ?_⟩
  have h₁ : ∀ i ∈ S, (3 / 2 : ℝ) ^ (-s) * ‖y i‖ ^ (-s) * ((δ / 2) ^ d * V) ≤
      ∫ x in ball (y i) (δ / 2), F x ∂μ := by
    intro i hi
    have hyi : 0 < ‖y i‖ := hδ.trans_le (hyδ i hi)
    have hvol : μ.real (ball (y i) (δ / 2)) = (δ / 2) ^ d * V := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos μ _ (half_pos hδ), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
    calc (3 / 2 : ℝ) ^ (-s) * ‖y i‖ ^ (-s) * ((δ / 2) ^ d * V)
        = ∫ _ in ball (y i) (δ / 2), (3 / 2 : ℝ) ^ (-s) * ‖y i‖ ^ (-s) ∂μ := by
          rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in ball (y i) (δ / 2), F x ∂μ := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            hFi.integrableOn measurableSet_ball fun x hx ↦ ?_
          rw [mem_ball, dist_eq_norm] at hx
          have h₂ := norm_sub_norm_le (y i) x
          have h₃ := norm_sub_norm_le x (y i)
          rw [norm_sub_rev] at h₂
          have h₄ := hyδ i hi
          have h₅ := hyc i hi
          have h₆ : c / 2 ≤ ‖x‖ := by linarith
          have h₇ : 0 < ‖x‖ := (half_pos hc).trans_le h₆
          rw [hF, Set.indicator_of_mem (by exact h₆),
            ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
          exact Real.rpow_le_rpow_of_nonpos h₇ (by linarith) (by linarith)
  have h₂ : ∑ i ∈ S, ∫ x in ball (y i) (δ / 2), F x ∂μ ≤ ∫ x, F x ∂μ := by
    rw [← integral_biUnion_finset S (fun _ _ ↦ measurableSet_ball) (fun i hi j hj hij ↦
      ball_disjoint_ball (by linarith [hsep i hi j hj hij])) fun _ _ ↦ hFi.integrableOn]
    exact setIntegral_le_integral hFi (Eventually.of_forall hF₀)
  have h₃ := (sum_le_sum h₁).trans h₂
  rw [← sum_mul, ← mul_sum, Real.rpow_neg (by norm_num), div_pow] at h₃
  have h₄ : (0 : ℝ) < (3 / 2) ^ s := by positivity
  calc ∑ i ∈ S, ‖y i‖ ^ (-s)
      = (3 / 2) ^ s * 2 ^ d * V⁻¹ * (((3 / 2 : ℝ) ^ s)⁻¹ * (∑ i ∈ S, ‖y i‖ ^ (-s)) *
          (δ ^ d / 2 ^ d * V)) * (δ ^ d)⁻¹ := by
        field_simp
    _ ≤ (3 / 2) ^ s * 2 ^ d * V⁻¹ * (∫ x, F x ∂μ) * (δ ^ d)⁻¹ := by gcongr

end Separated

namespace PairPotential

section List

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] (Φ : PairPotential E)

/-- The energy of particles at the entries of a list. -/
noncomputable def listEnergy : List E → EReal
  | [] => 0
  | x :: L => (L.map fun y ↦ Φ (x - y)).sum + listEnergy L

theorem listEnergy_perm {L L' : List E} (h : L.Perm L') : Φ.listEnergy L = Φ.listEnergy L' := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [listEnergy, listEnergy, ih, (h.map _).sum_eq]
  | swap x y L =>
    simp only [listEnergy, List.map_cons, List.sum_cons]
    rw [← neg_sub x y, Φ.neg']
    abel
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem listEnergy_ofFn {n : ℕ} (v : Fin n → E) : Φ.listEnergy (List.ofFn v) = Φ.energy v := by
  induction n with
  | zero => simp [listEnergy, energy]
  | succ n ih =>
    rw [List.ofFn_succ, listEnergy, ih, energy, energy, Fin.sum_univ_succ, Fin.sum_Ioi_zero,
      List.map_ofFn, List.sum_ofFn]
    simp only [Fin.sum_Ioi_succ, Function.comp_apply]

/-- A potential is stable if among any particles there is one whose interaction with all others is
bounded below. -/
theorem isStable_of_forall_exists {B : ℝ}
    (h : ∀ (n : ℕ) (v : Fin (n + 1) → E), ∃ i,
      ((-B : ℝ) : EReal) ≤ ∑ j, Φ (v i - v (i.succAbove j))) : Φ.IsStable B := by
  intro n v
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    obtain ⟨i, hi⟩ := h n v
    rw [← listEnergy_ofFn, Φ.listEnergy_perm (ofFn_perm_cons_succAbove v i), listEnergy,
      listEnergy_ofFn, List.map_ofFn, List.sum_ofFn]
    refine le_trans ?_ (add_le_add hi (ih fun j ↦ v (i.succAbove j)))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    push_cast
    linarith

end List

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Potentials of Lennard-Jones type in dimension `d`: they are infinite at the origin and, for some
`s > d` and `0 < c ≤ c'`,
* at least `a / ‖x‖ ^ s` for `‖x‖ ≤ c`, with a constant `a > 0`,
* at least `-A / ‖x‖ ^ s` for `‖x‖ > c`,
* at most `A / ‖x‖ ^ s` for `‖x‖ > c'`.

So for `c < ‖x‖ ≤ c'` they are only bounded below. In particular a hard core may be open or closed,
and it may have any shape which contains a ball about the origin. -/
def IsLennardJonesType (Φ : PairPotential E) : Prop :=
  ∃ s a A c c' : ℝ, finrank ℝ E < s ∧ 0 < a ∧ 0 ≤ A ∧ 0 < c ∧ c ≤ c' ∧ Φ 0 = ⊤ ∧
    (∀ x, x ≠ 0 → ‖x‖ ≤ c → ((a * ‖x‖ ^ (-s) : ℝ) : EReal) ≤ Φ x) ∧
    (∀ x, c < ‖x‖ → ((-(A * ‖x‖ ^ (-s)) : ℝ) : EReal) ≤ Φ x) ∧
    ∀ x, c' < ‖x‖ → Φ x ≤ ((A * ‖x‖ ^ (-s) : ℝ) : EReal)

variable [FiniteDimensional ℝ E] [BorelSpace E] {Φ : PairPotential E}

/-- **Potentials of Lennard-Jones type are stable.** The particle to remove is one of the two which
have the smallest distance. -/
theorem IsLennardJonesType.exists_isStable (h : Φ.IsLennardJonesType) :
    ∃ B, 0 ≤ B ∧ Φ.IsStable B := by
  obtain ⟨s, a, A, c, -, hs, ha, hA, hc, -, h₀, hnear, hlow, -⟩ := h
  have hs₀ : 0 < s := (Nat.cast_nonneg _).trans_lt hs
  obtain ⟨K, hK₀, hK⟩ := exists_sum_rpow_le (E := E) hs hc
  set d := finrank ℝ E
  -- For small `δ` the repulsion of the nearest particle dominates.
  obtain ⟨δ₁, hδ₁, hsmall⟩ : ∃ δ₁ > 0, ∀ δ, 0 < δ → δ ≤ δ₁ →
      A * K * (δ ^ d)⁻¹ ≤ a * δ ^ (-s) := by
    have hlim : Tendsto (fun δ : ℝ ↦ A * K * δ ^ (s - d)) (𝓝[>] 0) (𝓝 0) := by
      have h₁ : Tendsto (fun δ : ℝ ↦ A * K * δ ^ (s - d)) (𝓝[>] 0)
          (𝓝 (A * K * 0 ^ (s - (d : ℝ)))) :=
        ((Real.continuousAt_rpow_const 0 (s - d) (Or.inr (sub_pos.2 hs).le)).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul (A * K)
      rwa [Real.zero_rpow (sub_pos.2 hs).ne', mul_zero] at h₁
    obtain ⟨δ₁, hδ₁, h₂⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hlim.eventually_le_const ha)
    refine ⟨δ₁, hδ₁, fun δ hδ hδ' ↦ ?_⟩
    have h₃ : A * K * δ ^ (s - d) ≤ a := h₂ ⟨hδ, hδ'⟩
    have h₄ : (δ ^ d)⁻¹ = δ ^ (s - d) * δ ^ (-s) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_natCast, ← Real.rpow_neg hδ.le]
      congr 1
      ring
    rw [h₄, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  set m := min c δ₁ with hm
  have hm₀ : 0 < m := lt_min hc hδ₁
  refine ⟨A * K * (m ^ d)⁻¹, by positivity, Φ.isStable_of_forall_exists fun n v ↦ ?_⟩
  rcases n with _ | n
  · refine ⟨0, ?_⟩
    simp only [univ_eq_empty, sum_empty, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have : 0 ≤ A * K * (m ^ d)⁻¹ := by positivity
    linarith
  -- two particles with the smallest distance
  obtain ⟨⟨i, j⟩, hij, hmin⟩ := exists_min_image
    (univ.filter fun p : Fin (n + 2) × Fin (n + 2) ↦ p.1 ≠ p.2) (fun p ↦ dist (v p.1) (v p.2))
    ⟨(0, 1), by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hij hmin
  obtain ⟨k₀, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  refine ⟨i, ?_⟩
  set δ := dist (v i) (v (i.succAbove k₀)) with hδ
  set y : Fin (n + 1) → E := fun k ↦ v i - v (i.succAbove k) with hy
  have hyδ (k : Fin (n + 1)) : δ ≤ ‖y k‖ := by
    rw [hy, ← dist_eq_norm]
    exact hmin (i, i.succAbove k) (Fin.succAbove_ne i k).symm
  have hyk₀ : ‖y k₀‖ = δ := by rw [hy, hδ, dist_eq_norm]
  rcases (dist_nonneg : 0 ≤ δ).eq_or_lt with hδ₀ | hδ₀
  · have h₁ : y k₀ = 0 := norm_eq_zero.1 (hyk₀.trans hδ₀.symm)
    rw [← add_sum_erase _ _ (mem_univ k₀)]
    change _ ≤ Φ (y k₀) + _
    rw [h₁, h₀, EReal.top_add_of_ne_bot]
    · exact le_top
    · exact (boltzmann_sum one_pos _ fun _ _ ↦ Φ.ne_bot' _).1
  set S : Finset (Fin (n + 1)) := univ.filter fun k ↦ c < ‖y k‖ with hS
  have hsum : ∑ k ∈ S, ‖y k‖ ^ (-s) ≤ K * (δ ^ d)⁻¹ := by
    refine hK _ S y δ hδ₀ (fun k _ l _ hkl ↦ ?_) (fun k _ ↦ hyδ k)
      fun k hk ↦ (mem_filter.1 hk).2.le
    have h₁ : dist (y k) (y l) = dist (v (i.succAbove k)) (v (i.succAbove l)) := by
      rw [hy]; exact dist_sub_left _ _ _
    rw [h₁]
    exact hmin (i.succAbove k, i.succAbove l) (Fin.succAbove_right_injective.ne hkl)
  -- a lower bound for each term
  set e : Fin (n + 1) → ℝ := fun k ↦
    if c < ‖y k‖ then -(A * ‖y k‖ ^ (-s)) else a * ‖y k‖ ^ (-s) with he
  have hle (k : Fin (n + 1)) : (e k : EReal) ≤ Φ (y k) := by
    rw [he]
    dsimp only
    split_ifs with hk
    · exact hlow _ hk
    · exact hnear _ (norm_pos_iff.1 (hδ₀.trans_le (hyδ k))) (not_lt.1 hk)
  refine le_trans ?_ (sum_le_sum fun k _ ↦ hle k)
  rw [← EReal.coe_finsetSum, EReal.coe_le_coe_iff]
  have hsplit : ∑ k, e k = (∑ k ∈ univ.filter fun k ↦ ¬ c < ‖y k‖, a * ‖y k‖ ^ (-s)) -
      A * ∑ k ∈ S, ‖y k‖ ^ (-s) := by
    rw [he, sum_ite, mul_sum, sum_neg_distrib]
    ring
  have hpos : ∀ k ∈ univ.filter fun k ↦ ¬ c < ‖y k‖, 0 ≤ a * ‖y k‖ ^ (-s) := fun k _ ↦ by
    positivity
  have hAsum : A * ∑ k ∈ S, ‖y k‖ ^ (-s) ≤ A * K * (δ ^ d)⁻¹ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum hA
  have hBpos : 0 ≤ A * K * (m ^ d)⁻¹ := by positivity
  rw [hsplit]
  rcases le_or_gt δ m with hδm | hδm
  · have h₁ : a * δ ^ (-s) ≤ ∑ k ∈ univ.filter fun k ↦ ¬ c < ‖y k‖, a * ‖y k‖ ^ (-s) := by
      rw [← hyk₀]
      refine single_le_sum (f := fun k ↦ a * ‖y k‖ ^ (-s)) hpos (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [hyk₀, not_lt]
      exact hδm.trans (min_le_left _ _)
    linarith [hsmall δ hδ₀ (hδm.trans (min_le_right _ _))]
  · have h₁ : (δ ^ d)⁻¹ ≤ (m ^ d)⁻¹ := by gcongr
    have h₂ : A * K * (δ ^ d)⁻¹ ≤ A * K * (m ^ d)⁻¹ :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    linarith [sum_nonneg hpos]

theorem abs_exp_sub_one_le_mul_exp (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have h₁ : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
  have h₂ := Real.add_one_le_exp u
  have h₃ := Real.add_one_le_exp (-u)
  have h₄ : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have h₅ := Real.exp_pos u
  have h₆ : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.2 (le_abs_self u)
  have h₇ := le_abs_self u
  have h₈ := neg_abs_le u
  have h₉ : |u| ≤ |u| * Real.exp |u| := le_mul_of_one_le_right (abs_nonneg u) h₁
  rw [abs_le]
  constructor
  · linarith
  · have h₁₀ : Real.exp u - 1 ≤ u * Real.exp u := by nlinarith
    have h₁₁ : u * Real.exp u ≤ |u| * Real.exp |u| :=
      mul_le_mul h₇ h₆ h₅.le (abs_nonneg u)
    linarith

/-- **Potentials of Lennard-Jones type are regular** at every temperature. -/
theorem IsLennardJonesType.isRegular (h : Φ.IsLennardJonesType) (μ : Measure E)
    [μ.IsAddHaarMeasure] {β : ℝ} (hβ : 0 < β) : Φ.IsRegular μ β := by
  obtain ⟨s, a, A, c, c', hs, ha, hA, hc, hcc', h₀, hnear, hlow, hfar⟩ := h
  have hs₀ : 0 < s := (Nat.cast_nonneg _).trans_lt hs
  set W := Real.exp (β * (A * c ^ (-s))) with hW
  have hW₁ : 1 ≤ W := Real.one_le_exp (by positivity)
  have h₁ : Integrable (fun x : E ↦ (closedBall (0 : E) c').indicator (fun _ ↦ W) x +
      β * A * W * ({x : E | c ≤ ‖x‖}.indicator (fun x ↦ ‖x‖ ^ (-s)) x)) μ :=
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)).add
        ((integrable_rpow_off_ball μ hs hc).const_mul (β * A * W))
  refine h₁.mono' (((measurable_boltzmann β).comp Φ.measurable').sub_const 1).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hind : 0 ≤ {x : E | c ≤ ‖x‖}.indicator (fun x ↦ ‖x‖ ^ (-s)) x :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hcs (hx : c < ‖x‖) : A * ‖x‖ ^ (-s) ≤ A * c ^ (-s) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc hx.le (by linarith)) hA
  rcases le_or_gt ‖x‖ c' with hx | hx
  · -- here the potential is bounded below by `-A / c ^ s`
    rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hx)]
    have h₂ : ((-(A * c ^ (-s)) : ℝ) : EReal) ≤ Φ x := by
      have h₃ : -(A * c ^ (-s)) ≤ 0 := neg_nonpos.2 (by positivity)
      rcases eq_or_ne x 0 with rfl | hx₀
      · rw [h₀]; exact le_top
      rcases le_or_gt ‖x‖ c with hxc | hxc
      · exact (EReal.coe_le_coe_iff.2 (h₃.trans (by positivity))).trans (hnear x hx₀ hxc)
      · exact (EReal.coe_le_coe_iff.2 (neg_le_neg (hcs hxc))).trans (hlow x hxc)
    have h₃ : boltzmann β (Φ x) ≤ W := by
      refine (boltzmann_le hβ h₂).trans_eq ?_
      rw [hW]
      congr 1
      ring
    have h₄ := boltzmann_nonneg β (Φ x)
    have h₅ : 0 ≤ β * A * W * {x : E | c ≤ ‖x‖}.indicator (fun x ↦ ‖x‖ ^ (-s)) x := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have hxc := hcc'.trans_lt hx
    rw [Set.indicator_of_notMem (by simpa using hx), Set.indicator_of_mem (by exact hxc.le),
      zero_add]
    have h₂ := hlow x hxc
    have h₃ := hfar x hx
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Φ x = t := ⟨(Φ x).toReal, (EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) h₃) (Φ.ne_bot' x)).symm⟩
    rw [ht, EReal.coe_le_coe_iff] at h₂ h₃
    have h₄ : |t| ≤ A * ‖x‖ ^ (-s) := abs_le.2 ⟨h₂, h₃⟩
    have h₆ : |-(β * t)| ≤ β * (A * ‖x‖ ^ (-s)) := by
      rw [abs_neg, abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left h₄ hβ.le
    rw [ht, boltzmann_coe]
    calc |Real.exp (-(β * t)) - 1| ≤ |-(β * t)| * Real.exp |-(β * t)| :=
          abs_exp_sub_one_le_mul_exp _
      _ ≤ β * (A * ‖x‖ ^ (-s)) * W := by
          have h₇ : |-(β * t)| ≤ β * (A * c ^ (-s)) :=
            h₆.trans (mul_le_mul_of_nonneg_left (hcs hxc) hβ.le)
          have h₈ : Real.exp |-(β * t)| ≤ W := Real.exp_le_exp.2 h₇
          gcongr
      _ = β * A * W * ‖x‖ ^ (-s) := by ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem IsLennardJonesType.tendsto_cobounded (h : Φ.IsLennardJonesType) :
    Tendsto Φ (Bornology.cobounded E) (𝓝 0) := by
  obtain ⟨s, a, A, c, c', hs, -, -, -, hcc', -, -, hlow, hfar⟩ := h
  have hs₀ : 0 < s := (Nat.cast_nonneg _).trans_lt hs
  have h₁ : Tendsto (fun x : E ↦ A * ‖x‖ ^ (-s)) (Bornology.cobounded E) (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hs₀).comp tendsto_norm_cobounded_atTop).const_mul A
  have h₂ : ∀ᶠ x : E in Bornology.cobounded E, c' < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually_gt_atTop c'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x ↦ ((-(A * ‖x‖ ^ (-s)) : ℝ) : EReal))
    (h := fun x ↦ ((A * ‖x‖ ^ (-s) : ℝ) : EReal)) ?_ ?_
      (h₂.mono fun x hx ↦ hlow x (hcc'.trans_lt hx)) (h₂.mono hfar)
  · have h₃ := (continuous_coe_real_ereal.tendsto _).comp h₁.neg
    rwa [neg_zero, EReal.coe_zero] at h₃
  · exact (continuous_coe_real_ereal.tendsto _).comp h₁

/-- **Gases of Lennard-Jones type at small activity.** At every temperature there is a disc of
activities in which the pressure exists along all van Hove families of volumes, for complex `z` as
the limit of `log |Ξ| / |Λ|`, and is the real part of an analytic function. In every volume the
partition function has no zeros in this disc. The convergence is uniform, by
`tendstoUniformlyOn_mayerSeries_div`. -/
theorem IsLennardJonesType.exists_pressure (h : Φ.IsLennardJonesType) (μ : Measure E)
    [μ.IsAddHaarMeasure] {β : ℝ} (hβ : 0 < β) : ∃ r > 0, ∃ p : ℂ → ℂ,
      DifferentiableOn ℂ p (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ Λ : Set E, μ Λ ≠ ⊤ → Φ.grandPartition μ β Λ z ≠ 0) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ {ι : Type*} {l : Filter ι} {Λ : ι → Set E}, IsVanHove μ l Λ →
        Tendsto (fun i ↦ Real.log ‖Φ.grandPartition μ β (Λ i) z‖ / μ.real (Λ i)) l
          (𝓝 (p z).re) := by
  obtain ⟨B, hB, hΦ⟩ := h.exists_isStable
  have hμ := h.isRegular μ hβ
  obtain ⟨r, hr₀, hr⟩ := Φ.exists_radius μ β B
  have hz {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      Real.exp (2 * β * B + 1) * Φ.mayerIntegral μ β * ‖z‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le
      (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ abs_nonneg _))).trans hr
  exact ⟨r, hr₀, Φ.pressure μ β, differentiableOn_pressure hΦ hμ hβ hr,
    fun z hz' Λ hΛ ↦ grandPartition_ne_zero hΦ hμ hβ hΛ (hz hz'),
    fun z hz' _ _ _ hΛ ↦ tendsto_log_norm_grandPartition_div hΦ hμ hβ (hz hz') hΛ⟩

/-- **Correlation functions of gases of Lennard-Jones type at small activity.** At every temperature
there is a disc of activities in which the correlation functions converge as the volume increases
to the whole space. The limits are analytic in the activity, and they factorize when two groups of
particles are moved apart. The convergence is uniform in the activity, and holds along more general
families of volumes, by `tendstoUniformlyOn_correlation`. -/
theorem IsLennardJonesType.exists_correlation (h : Φ.IsLennardJonesType) (μ : Measure E)
    [μ.IsAddHaarMeasure] {β : ℝ} (hβ : 0 < β) :
    ∃ r > 0, ∃ ρ : ∀ n : ℕ, (Fin n → E) → ℂ → ℂ,
      (∀ n v, DifferentiableOn ℂ (ρ n v) (ball 0 r)) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ n v, ∀ Λ : ℕ → Set E, (∀ i, MeasurableSet (Λ i)) →
        (∀ i, μ (Λ i) ≠ ⊤) → (∀ x, ∀ᶠ i in atTop, x ∈ Λ i) →
          Tendsto (fun i ↦ Φ.correlation μ β (Λ i) z v) atTop (𝓝 (ρ n v z))) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ m n v w,
        Tendsto (fun a ↦ ρ (m + n) (Fin.append v fun j ↦ w j + a) z) (Bornology.cobounded E)
          (𝓝 (ρ m v z * ρ n w z)) := by
  obtain ⟨B, hB, hΦ⟩ := h.exists_isStable
  have hμ := h.isRegular μ hβ
  obtain ⟨r, hr₀, hr⟩ := Φ.exists_radius μ β B
  refine ⟨r, hr₀, fun n v z ↦ Φ.infiniteCorrelation μ β z v,
    fun n v ↦ differentiableOn_infiniteCorrelation hΦ hμ hβ hr v,
    fun z hz n v Λ hΛm hΛf hΛ ↦ ?_, fun z hz m n v w ↦ ?_⟩
  · exact (tendstoUniformlyOn_correlation hΦ hμ hβ hr₀.le hr (Eventually.of_forall hΛm)
      (Eventually.of_forall hΛf) hΛ v).tendsto_at (ball_subset_closedBall hz)
  · refine tendsto_infiniteCorrelation_append hΦ hμ hβ (le_trans ?_ hr) h.tendsto_cobounded v w
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le
      (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ abs_nonneg _))

/-! ## Examples -/

open scoped Classical in
/-- The **Lennard-Jones potential** `4 ε ((σ / ‖x‖) ^ 12 - (σ / ‖x‖) ^ 6)`. -/
noncomputable def lennardJones (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (ε σ : ℝ) : PairPotential E where
  toFun x := if x = 0 then ⊤ else ((4 * ε * ((σ / ‖x‖) ^ 12 - (σ / ‖x‖) ^ 6) : ℝ) : EReal)
  measurable' := Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_coe_real_ereal.comp (by fun_prop))
  neg' x := by simp
  ne_bot' x := by
    split_ifs
    · exact top_ne_bot
    · exact EReal.coe_ne_bot _

omit [FiniteDimensional ℝ E] in
/-- In dimension at most `5` the Lennard-Jones potential is of Lennard-Jones type. -/
theorem isLennardJonesType_lennardJones {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hd : finrank ℝ E < 6) : (lennardJones E ε σ).IsLennardJonesType := by
  have hpow (x : E) : ‖x‖ ^ (-(6 : ℝ)) = (‖x‖ ^ 6)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg x)]
    norm_cast
  suffices h : ∀ x : E, σ / 2 < ‖x‖ →
      ((-(260 * ε * σ ^ 6 * ‖x‖ ^ (-(6 : ℝ))) : ℝ) : EReal) ≤ lennardJones E ε σ x ∧
        lennardJones E ε σ x ≤ ((260 * ε * σ ^ 6 * ‖x‖ ^ (-(6 : ℝ)) : ℝ) : EReal) by
    refine ⟨6, 4 * ε * σ ^ 6, 260 * ε * σ ^ 6, σ / 2, σ / 2, by exact_mod_cast hd, by positivity,
      by positivity, by positivity, le_rfl, by simp [lennardJones], fun x hx hx' ↦ ?_,
      fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩
    have hx₀ : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [lennardJones, hx, ite_false, hpow, EReal.coe_le_coe_iff]
    have h₁ : 2 ≤ σ / ‖x‖ := by rw [le_div_iff₀ hx₀]; linarith
    have h₂ : (2 : ℝ) ^ 6 ≤ (σ / ‖x‖) ^ 6 := pow_le_pow_left₀ (by norm_num) h₁ 6
    have h₃ : 4 * ε * σ ^ 6 * (‖x‖ ^ 6)⁻¹ = 4 * ε * (σ / ‖x‖) ^ 6 := by
      rw [div_pow]; ring
    rw [h₃]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  intro x hx
  have hx₀ : 0 < ‖x‖ := (half_pos hσ).trans hx
  simp only [lennardJones, norm_pos_iff.1 hx₀, ite_false, hpow, EReal.coe_le_coe_iff]
  have h₁ : σ / ‖x‖ ≤ 2 := by rw [div_le_iff₀ hx₀]; linarith
  have h₂ : (σ / ‖x‖) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by positivity) h₁ 6
  have h₃ : 260 * ε * σ ^ 6 * (‖x‖ ^ 6)⁻¹ = 260 * ε * (σ / ‖x‖) ^ 6 := by
    rw [div_pow]; ring
  have h₄ : 0 ≤ (σ / ‖x‖) ^ 6 := by positivity
  have h₅ : 0 ≤ ε * (σ / ‖x‖) ^ 6 := by positivity
  have h₆ : ε * (σ / ‖x‖) ^ 6 * (σ / ‖x‖) ^ 6 ≤ ε * (σ / ‖x‖) ^ 6 * 2 ^ 6 :=
    mul_le_mul_of_nonneg_left h₂ h₅
  have h₇ : 0 ≤ ε * (σ / ‖x‖) ^ 6 * (σ / ‖x‖) ^ 6 := by positivity
  rw [h₃]
  constructor <;> nlinarith

/-- The **hard-sphere potential**: particles at a distance less than `a` are forbidden. -/
noncomputable def hardSphere (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (a : ℝ) : PairPotential E where
  toFun x := if ‖x‖ < a then ⊤ else 0
  measurable' := Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    measurable_const measurable_const
  neg' x := by simp
  ne_bot' x := by split_ifs <;> simp

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem isStable_hardSphere (a : ℝ) : (hardSphere E a).IsStable 0 := fun n v ↦ by
  simp only [mul_zero, neg_zero, EReal.coe_zero, energy]
  refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  simp only [hardSphere]
  split_ifs <;> simp

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem boltzmann_hardSphere {β : ℝ} (hβ : 0 < β) (a : ℝ) (x : E) :
    boltzmann β (hardSphere E a x) - 1 = -(ball (0 : E) a).indicator (fun _ ↦ 1) x := by
  simp only [hardSphere]
  split_ifs with h
  · rw [boltzmann_top hβ, Set.indicator_of_mem (mem_ball_zero_iff.2 h)]
    ring
  · rw [boltzmann_zero, Set.indicator_of_notMem (by simpa using h)]
    ring

/-- For the hard-sphere gas, `C(β)` is the volume of the ball of radius `a`. So the results hold for
`|z| ≤ 1 / (e |B_a|)`. -/
theorem isRegular_hardSphere (μ : Measure E) [μ.IsAddHaarMeasure] {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    (hardSphere E a).IsRegular μ β ∧ (hardSphere E a).mayerIntegral μ β = μ.real (ball 0 a) := by
  constructor
  · simp only [IsRegular, boltzmann_hardSphere hβ]
    exact ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne)).neg
  · simp only [mayerIntegral, boltzmann_hardSphere hβ, abs_neg]
    rw [show (fun x : E ↦ |(ball (0 : E) a).indicator (fun _ ↦ (1 : ℝ)) x|) =
      (ball (0 : E) a).indicator fun _ ↦ 1 from funext fun x ↦
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x),
      integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]

end PairPotential

end TruthMines.Core.Probability.StatMech.ContinuousGas
