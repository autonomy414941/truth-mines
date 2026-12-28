/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.VacuumIsolation

/-!
# All-Chirality `2 π²` Small-Curvature Asymptotic Lower Bound on `ℤ⁴` (Clause 3)

Extends `site_weighted_weitzenbock_le` to bounded non-negative test weights on `ℤ⁴`
(`bounded_weighted_weitzenbock_le`), evaluates it on the finite-box inverse-RMS test weights
`ψ_N(x) := boxInt4 N (fun z => W_r(x, z) / regRMS(r, ε, z))`, couples the resulting bound with
the sharp compact-box 4D Aubin–Talenti inequality (`aubin_talenti_4d_compact` in `Sobolev4D.lean`)
applied to `F_R(z) := cutoff4D R z * (√(regRMS(r, ε, z)) - √ε)`, and passes `R → ∞`, `N → ∞`,
`ε → 0⁺`, `R₁ → ∞`, `r → 0⁺`, `δ → 0⁺` to obtain the all-chirality small-curvature
asymptotic lower bound `2 * π² - ε ≤ wilsonDefectActionZ4 U` (`Clause 3`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

/-! ### 1. Infinite-Volume Bounded Weighted Weitzenböck Inequality on `ℤ⁴` -/

/-- `ℓ^∞` lattice norm `max_{0 ≤ k < 4} |x_k|` on `SiteZ4`. -/
def supNormSiteZ4 (x : SiteZ4) : ℕ :=
  Finset.univ.sup fun k : Fin 4 => (x k).natAbs

/-- Finite hypercube `{x ∈ ℤ⁴ | ∀ k, -K ≤ x_k ≤ K}` in `SiteZ4`. -/
def siteCube (K : ℕ) : Finset SiteZ4 :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) (K : ℤ)

theorem mem_siteCube_iff (K : ℕ) (x : SiteZ4) :
    x ∈ siteCube K ↔ supNormSiteZ4 x ≤ K := by
  unfold siteCube supNormSiteZ4
  rw [Fintype.mem_piFinset, Finset.sup_le_iff]
  constructor
  · intro h k _
    have hk := Finset.mem_Icc.mp (h k)
    omega
  · intro h k
    have hk := h k (Finset.mem_univ k)
    rw [Finset.mem_Icc]
    omega

theorem abs_supNormSiteZ4_shift_le (x : SiteZ4) (i : Fin 4) :
    |((supNormSiteZ4 (shiftSiteZ4 x i) : ℕ) : ℝ) - (supNormSiteZ4 x : ℝ)| ≤ 1 := by
  have h1 : supNormSiteZ4 (shiftSiteZ4 x i) ≤ supNormSiteZ4 x + 1 := by
    change Finset.univ.sup (fun k : Fin 4 => (shiftSiteZ4 x i k).natAbs) ≤ supNormSiteZ4 x + 1
    rw [Finset.sup_le_iff]
    intro k _
    have hk : (x k).natAbs ≤ supNormSiteZ4 x :=
      Finset.le_sup (f := fun j : Fin 4 => (x j).natAbs) (Finset.mem_univ k)
    by_cases hki : k = i
    · subst hki; simp only [shiftSiteZ4, Function.update_self]; omega
    · simp only [shiftSiteZ4, Function.update_of_ne hki]; omega
  have h2 : supNormSiteZ4 x ≤ supNormSiteZ4 (shiftSiteZ4 x i) + 1 := by
    change Finset.univ.sup (fun k : Fin 4 => (x k).natAbs) ≤ supNormSiteZ4 (shiftSiteZ4 x i) + 1
    rw [Finset.sup_le_iff]
    intro k _
    have hk : (shiftSiteZ4 x i k).natAbs ≤ supNormSiteZ4 (shiftSiteZ4 x i) :=
      Finset.le_sup (f := fun j : Fin 4 => (shiftSiteZ4 x i j).natAbs) (Finset.mem_univ k)
    by_cases hki : k = i
    · subst hki
      have hval : shiftSiteZ4 x k k = x k + 1 := by simp [shiftSiteZ4]
      rw [hval] at hk; omega
    · have hval : shiftSiteZ4 x i k = x k := by simp [shiftSiteZ4, hki]
      rw [hval] at hk; omega
  have hr1 : ((supNormSiteZ4 (shiftSiteZ4 x i) : ℕ) : ℝ) ≤ (supNormSiteZ4 x : ℝ) + 1 := by
    exact_mod_cast h1
  have hr2 : (supNormSiteZ4 x : ℝ) ≤ ((supNormSiteZ4 (shiftSiteZ4 x i) : ℕ) : ℝ) + 1 := by
    exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

private theorem cont_congr {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f g : α → β} (hf : Continuous f) (h : ∀ x, f x = g x) : Continuous g := by
  have heq : f = g := funext h
  rwa [heq] at hf

private theorem cont_comp {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {g : β → γ} {f : α → β}
    (hg : Continuous g) (hf : Continuous f) : Continuous (fun x => g (f x)) :=
  cont_congr (hg.comp hf) (fun _ => rfl)

private theorem continuous_insCoord4_1d (i : Fin 4) (y₀ y₁ y₂ : ℝ) :
    Continuous (fun u : ℝ => insCoord4 i u y₀ y₁ y₂) := by
  refine continuous_pi fun k => ?_
  fin_cases i <;> fin_cases k <;>
    dsimp only [insCoord4, vec4] <;> fun_prop

private theorem continuous_insCoord4_tuple (i : Fin 4) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1) := by
  refine continuous_pi fun k => ?_
  fin_cases i <;> fin_cases k <;>
    dsimp only [insCoord4, vec4] <;> fun_prop

/-- Discrete tent cutoff on `ℤ⁴`: equal to `1` on `siteCube (N + 1)`, supported in
`siteCube (2 * (N + 1))`, and `(1 / (N + 1))`-Lipschitz along lattice edges. -/
noncomputable def discTent (N : ℕ) (x : SiteZ4) : ℝ :=
  max 0 (min 1 (2 - (supNormSiteZ4 x : ℝ) / ((N : ℝ) + 1)))

theorem discTent_bounds (N : ℕ) (x : SiteZ4) :
    0 ≤ discTent N x ∧ discTent N x ≤ 1 := by
  unfold discTent
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem discTent_eq_zero_of_notMem (N : ℕ) {x : SiteZ4}
    (hx : x ∉ siteCube (2 * (N + 1))) : discTent N x = 0 := by
  rw [mem_siteCube_iff, not_le] at hx
  have hgt : (2 * ((N : ℝ) + 1)) < (supNormSiteZ4 x : ℝ) := by exact_mod_cast hx
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  have hneg : 2 - (supNormSiteZ4 x : ℝ) / ((N : ℝ) + 1) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hpos]; linarith
  unfold discTent
  rw [min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg]

theorem discTent_eq_one_of_le (N : ℕ) {x : SiteZ4}
    (hx : supNormSiteZ4 x ≤ N + 1) : discTent N x = 1 := by
  have hle : (supNormSiteZ4 x : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hx
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  have hge1 : 1 ≤ 2 - (supNormSiteZ4 x : ℝ) / ((N : ℝ) + 1) := by
    have hdiv : (supNormSiteZ4 x : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
      (div_le_one hpos).mpr hle
    linarith
  unfold discTent
  rw [min_eq_left hge1, max_eq_right zero_le_one]

theorem abs_discTent_shift_sub_le (N : ℕ) (x : SiteZ4) (i : Fin 4) :
    |discTent N (shiftSiteZ4 x i) - discTent N x| ≤ 1 / ((N : ℝ) + 1) := by
  -- Both `u ↦ min 1 u` and `u ↦ max 0 u` are 1-Lipschitz:
  have hlip : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b => by
    have hm1 : |min 1 a - min 1 b| ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · simp [min_eq_right ha, min_eq_right hb]
    refine le_trans ?_ hm1
    rcases le_total 0 (min 1 a) with ha0 | ha0 <;> rcases le_total 0 (min 1 b) with hb0 | hb0
    · simp [max_eq_right ha0, max_eq_right hb0]
    · rw [max_eq_right ha0, max_eq_left hb0, sub_zero, abs_of_nonneg ha0,
          abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha0, max_eq_right hb0, zero_sub, abs_neg, abs_of_nonneg hb0,
          abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left ha0, max_eq_left hb0]
  unfold discTent
  refine le_trans (hlip _ _) ?_
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  rw [show (2 - (supNormSiteZ4 (shiftSiteZ4 x i) : ℝ) / ((N : ℝ) + 1)) -
        (2 - (supNormSiteZ4 x : ℝ) / ((N : ℝ) + 1)) =
      -((supNormSiteZ4 (shiftSiteZ4 x i) : ℝ) - (supNormSiteZ4 x : ℝ)) / ((N : ℝ) + 1) by ring,
      abs_div, abs_neg, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (abs_supNormSiteZ4_shift_le x i) (le_of_lt hpos)

theorem stepSup_le_of_bdd {ψ : SiteZ4 → ℝ} {B : ℝ} (_hB : 0 ≤ B) (hbd : ∀ x, ψ x ≤ B)
    (y : SiteZ4) : stepSup ψ y ≤ B := by
  unfold stepSup
  rw [Finset.sup'_le_iff]
  intro d _
  exact le_trans (hbd _) (by linarith)

/-- **Infinite-Volume Bounded Weighted Weitzenböck Inequality on `ℤ⁴`**:
Extends `site_weighted_weitzenbock_le` from finitely supported test functions to every bounded
nonnegative weight `0 ≤ ψ x ≤ B_ψ`. -/
theorem bounded_weighted_weitzenbock_le {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U)
    {δ : ℝ} (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    {ψ : SiteZ4 → ℝ} {B_ψ : ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_bd : ∀ x, ψ x ≤ B_ψ) :
    let M := Real.sqrt (2 * δ)
    (∑' x : SiteZ4, ψ x * siteD U x) +
      (1 / 2 : ℝ) * ∑ i : Fin 4, ∑' x : SiteZ4,
        (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) ≤
    ∑' x : SiteZ4,
      (Real.sqrt 6 * M * ψ x + (8 / Real.sqrt 6 + Real.sqrt 6 * M) * stepSup ψ x) *
        siteH U x ^ 3 := by
  intro M
  have hB_nn : 0 ≤ B_ψ := le_trans (hψ_nn originSiteZ4) (hψ_bd originSiteZ4)
  have hs_D : Summable (fun x : SiteZ4 => ψ x * siteD U x) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (hψ_nn x) (siteD_nonneg U x))
      (fun x => mul_le_mul_of_nonneg_right (hψ_bd x) (siteD_nonneg U x))
      ((summable_siteD hstat hδ).mul_left B_ψ)
  have hs_H2_sh : ∀ i : Fin 4, Summable (fun x : SiteZ4 => siteH2 U (shiftSiteZ4 x i)) := fun i =>
    ((stepSiteEquiv (true, i)).summable_iff.mpr (summable_siteH2 hstat.1)).congr fun _ => rfl
  have hs_diff : ∀ i : Fin 4, Summable (fun x : SiteZ4 =>
      (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) := fun i => by
    refine Summable.of_norm_bounded
      (((hs_H2_sh i).add (summable_siteH2 hstat.1)).mul_left B_ψ) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |ψ (shiftSiteZ4 x i) - ψ x| ≤ B_ψ := by
      rw [abs_le]; constructor <;> linarith [hψ_nn (shiftSiteZ4 x i), hψ_bd (shiftSiteZ4 x i),
        hψ_nn x, hψ_bd x]
    have h2 : |siteH2 U (shiftSiteZ4 x i) - siteH2 U x| ≤
        siteH2 U (shiftSiteZ4 x i) + siteH2 U x := by
      rw [abs_le]; constructor <;> linarith [siteH2_nonneg U (shiftSiteZ4 x i), siteH2_nonneg U x]
    exact mul_le_mul h1 h2 (abs_nonneg _) hB_nn
  let C_rhs : ℝ := Real.sqrt 6 * M * B_ψ + (8 / Real.sqrt 6 + Real.sqrt 6 * M) * B_ψ
  have hs_rhs : Summable (fun x : SiteZ4 =>
      (Real.sqrt 6 * M * ψ x + (8 / Real.sqrt 6 + Real.sqrt 6 * M) * stepSup ψ x) *
        siteH U x ^ 3) := by
    refine Summable.of_nonneg_of_le
      (fun x => mul_nonneg
        (add_nonneg (mul_nonneg (by positivity) (hψ_nn x))
          (mul_nonneg (by positivity) (stepSup_nonneg hψ_nn x)))
        (pow_nonneg (siteH_nonneg U x) 3))
      (fun x => mul_le_mul_of_nonneg_right
        (add_le_add
          (mul_le_mul_of_nonneg_left (hψ_bd x) (by positivity))
          (mul_le_mul_of_nonneg_left (stepSup_le_of_bdd hB_nn hψ_bd x) (by positivity)))
        (pow_nonneg (siteH_nonneg U x) 3))
      ((summable_siteH_cube hstat.1 hδ).mul_left C_rhs)
  -- Show LHS ≤ RHS + η₀ for every `η₀ > 0` using `ψ_N(x) := discTent N x * ψ x`:
  refine le_of_forall_pos_le_add fun η₀ hη₀ => ?_
  let maj (x : SiteZ4) : ℝ :=
    B_ψ * siteD U x +
      B_ψ * ∑ i : Fin 4, (siteH2 U (shiftSiteZ4 x i) + siteH2 U x)
  have hmaj_nn : ∀ x, 0 ≤ maj x := fun x =>
    add_nonneg (mul_nonneg hB_nn (siteD_nonneg U x))
      (mul_nonneg hB_nn (Finset.sum_nonneg fun i _ =>
        add_nonneg (siteH2_nonneg U _) (siteH2_nonneg U _)))
  have hmaj_sum : Summable maj :=
    ((summable_siteD hstat hδ).mul_left B_ψ).add
      ((summable_sum fun i _ =>
        (hs_H2_sh i).add (summable_siteH2 hstat.1)).mul_left B_ψ)
  have hhas := hmaj_sum.hasSum
  change Tendsto (fun s : Finset SiteZ4 => ∑ b ∈ s, maj b) atTop
    (𝓝 (∑' b : SiteZ4, maj b)) at hhas
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas (η₀ / 2) (half_pos hη₀)
  have htail_lt : (∑' x : SiteZ4, maj x) - (∑ x ∈ F, maj x) < η₀ / 2 := by
    have hd := hF F subset_rfl
    rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Summable.sum_le_tsum F (fun x _ => hmaj_nn x) hmaj_sum))] at hd
    exact hd
  -- Pick `N : ℕ` large enough that `F` and `shiftSiteZ4 '' F` lie inside `siteCube (N + 1)`,
  -- and `(8 * B_ψ * wilsonDefectActionZ4 U) / (N + 1) < η₀ / 2`:
  let K_F : ℕ := F.sup supNormSiteZ4 + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((8 * B_ψ * wilsonDefectActionZ4 U) / (η₀ / 2))
  let N : ℕ := max K_F N₀
  let S_N : Finset SiteZ4 := siteCube (2 * (N + 1))
  let ψ_N (x : SiteZ4) : ℝ := discTent N x * ψ x
  have hψN_nn : ∀ x, 0 ≤ ψ_N x := fun x => mul_nonneg (discTent_bounds N x).1 (hψ_nn x)
  have hψN_supp : ∀ x ∉ S_N, ψ_N x = 0 := fun x hx => by
    dsimp only [ψ_N]; rw [discTent_eq_zero_of_notMem N hx, zero_mul]
  have hw_N := site_weighted_weitzenbock_le hstat hδ S_N ψ_N hψN_nn hψN_supp
  dsimp only at hw_N
  -- Upper bound the RHS of `hw_N` by the full `tsum`:
  have hstepSup_le : ∀ y : SiteZ4, stepSup ψ_N y ≤ stepSup ψ y := fun y => by
    unfold stepSup
    rw [Finset.sup'_le_iff]
    intro d _
    calc ψ_N (stepSiteZ4 y d)
        = discTent N (stepSiteZ4 y d) * ψ (stepSiteZ4 y d) := rfl
      _ ≤ 1 * ψ (stepSiteZ4 y d) :=
          mul_le_mul_of_nonneg_right (discTent_bounds N _).2 (hψ_nn _)
      _ = ψ (stepSiteZ4 y d) := one_mul _
      _ ≤ stepSup ψ y := le_stepSup ψ y d
  have hrhs_le :
      ∑ x ∈ stepNeighborhood S_N,
        (Real.sqrt 6 * Real.sqrt (2 * δ) * ψ_N x +
          (8 / Real.sqrt 6 + Real.sqrt 6 * Real.sqrt (2 * δ)) * stepSup ψ_N x) *
          siteH U x ^ 3 ≤
      ∑' x : SiteZ4,
        (Real.sqrt 6 * M * ψ x + (8 / Real.sqrt 6 + Real.sqrt 6 * M) * stepSup ψ x) *
          siteH U x ^ 3 := by
    refine le_trans (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right
        (add_le_add
          (mul_le_mul_of_nonneg_left
            (by dsimp only [ψ_N]; exact mul_le_of_le_one_left (hψ_nn x) (discTent_bounds N x).2)
            (by positivity))
          (mul_le_mul_of_nonneg_left (hstepSup_le x) (by positivity)))
        (pow_nonneg (siteH_nonneg U x) 3)) ?_
    exact Summable.sum_le_tsum (stepNeighborhood S_N)
      (fun x _ => mul_nonneg
        (add_nonneg (mul_nonneg (by positivity) (hψ_nn x))
          (mul_nonneg (by positivity) (stepSup_nonneg hψ_nn x)))
        (pow_nonneg (siteH_nonneg U x) 3))
      hs_rhs
  -- Rewrite the LHS of `hw_N` as infinite sums over `SiteZ4`:
  have hlhs_N_eq :
      (∑ x ∈ stepNeighborhood S_N, ψ_N x * siteD U x) +
        (1 / 2 : ℝ) * ∑ x ∈ stepNeighborhood S_N, ∑ i : Fin 4,
          (ψ_N (shiftSiteZ4 x i) - ψ_N x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) =
      (∑' x : SiteZ4, ψ_N x * siteD U x) +
        (1 / 2 : ℝ) * ∑ i : Fin 4, ∑' x : SiteZ4,
          (ψ_N (shiftSiteZ4 x i) - ψ_N x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := by
    have hD_eq : (∑' x : SiteZ4, ψ_N x * siteD U x) =
        ∑ x ∈ stepNeighborhood S_N, ψ_N x * siteD U x :=
      tsum_eq_sum fun x hx => by
        have hx0 : x ∉ S_N := fun h => hx (mem_stepNeighborhood_self h)
        rw [hψN_supp x hx0, zero_mul]
    have hdiff_N_eq : ∀ i : Fin 4,
        (∑' x : SiteZ4,
          (ψ_N (shiftSiteZ4 x i) - ψ_N x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) =
        ∑ x ∈ stepNeighborhood S_N,
          (ψ_N (shiftSiteZ4 x i) - ψ_N x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := fun i =>
      tsum_eq_sum fun x hx => by
        have hx0 : x ∉ S_N := fun h => hx (mem_stepNeighborhood_self h)
        have hx1 : shiftSiteZ4 x i ∉ S_N := fun h =>
          hx (mem_stepNeighborhood_of_step_mem (d := (true, i)) h)
        rw [hψN_supp x hx0, hψN_supp (shiftSiteZ4 x i) hx1, sub_self, zero_mul]
    rw [hD_eq, Finset.sum_comm]
    congr 2
    exact (Finset.sum_congr rfl fun i _ => hdiff_N_eq i).symm
  -- Estimate the difference between `LHS(ψ)` and `LHS(ψ_N)`:
  have hs_DN : Summable (fun x : SiteZ4 => ψ_N x * siteD U x) :=
    summable_of_ne_finset_zero (s := S_N) fun x hx => by rw [hψN_supp x hx, zero_mul]
  have hs_diffN : ∀ i : Fin 4, Summable (fun x : SiteZ4 =>
      (ψ_N (shiftSiteZ4 x i) - ψ_N x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) := fun i =>
    summable_of_ne_finset_zero (s := stepNeighborhood S_N) fun x hx => by
      have hx0 : x ∉ S_N := fun h => hx (mem_stepNeighborhood_self h)
      have hx1 : shiftSiteZ4 x i ∉ S_N := fun h =>
        hx (mem_stepNeighborhood_of_step_mem (d := (true, i)) h)
      rw [hψN_supp x hx0, hψN_supp (shiftSiteZ4 x i) hx1, sub_self, zero_mul]
  -- Decompose `(ψ - ψ_N) (x + e_i) - (ψ - ψ_N) x = (1 - discTent(x + e_i)) * (ψ(x + e_i) - ψ x) - (discTent(x + e_i) - discTent x) * ψ x`:
  have hdiff_err :
      ((∑' x : SiteZ4, ψ x * siteD U x) +
        (1 / 2 : ℝ) * ∑ i : Fin 4, ∑' x : SiteZ4,
          (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) -
      ((∑' x : SiteZ4, ψ_N x * siteD U x) +
        (1 / 2 : ℝ) * ∑ i : Fin 4, ∑' x : SiteZ4,
          (ψ_N (shiftSiteZ4 x i) - ψ_N x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) ≤ η₀ := by
    let err (x : SiteZ4) : ℝ :=
      (ψ x - ψ_N x) * siteD U x +
        (1 / 2 : ℝ) * ∑ i : Fin 4,
          (((ψ (shiftSiteZ4 x i) - ψ x) - (ψ_N (shiftSiteZ4 x i) - ψ_N x)) *
            (siteH2 U (shiftSiteZ4 x i) - siteH2 U x))
    have hs_D_sub : Summable (fun x : SiteZ4 => (ψ x - ψ_N x) * siteD U x) :=
      (hs_D.sub hs_DN).congr fun x => by ring
    have hs_diff_sub : ∀ i : Fin 4, Summable (fun x : SiteZ4 =>
        ((ψ (shiftSiteZ4 x i) - ψ x) - (ψ_N (shiftSiteZ4 x i) - ψ_N x)) *
          (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) := fun i =>
      ((hs_diff i).sub (hs_diffN i)).congr fun x => by ring
    have hs_err : Summable err :=
      hs_D_sub.add ((summable_sum fun i _ => hs_diff_sub i).mul_left (1 / 2))
    have herr_sum :
        ((∑' x : SiteZ4, ψ x * siteD U x) +
          (1 / 2 : ℝ) * ∑ i : Fin 4, ∑' x : SiteZ4,
            (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) -
        ((∑' x : SiteZ4, ψ_N x * siteD U x) +
          (1 / 2 : ℝ) * ∑ i : Fin 4, ∑' x : SiteZ4,
            (ψ_N (shiftSiteZ4 x i) - ψ_N x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) =
        ∑' x : SiteZ4, err x := by
      dsimp only [err]
      have htsum_fin :
          (∑' x : SiteZ4, ∑ i : Fin 4,
            (((ψ (shiftSiteZ4 x i) - ψ x) - (ψ_N (shiftSiteZ4 x i) - ψ_N x)) *
              (siteH2 U (shiftSiteZ4 x i) - siteH2 U x))) =
          ∑ i : Fin 4, ∑' x : SiteZ4,
            (((ψ (shiftSiteZ4 x i) - ψ x) - (ψ_N (shiftSiteZ4 x i) - ψ_N x)) *
              (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) :=
        Summable.tsum_finsetSum
          (f := fun (i : Fin 4) (x : SiteZ4) =>
            ((ψ (shiftSiteZ4 x i) - ψ x) - (ψ_N (shiftSiteZ4 x i) - ψ_N x)) *
              (siteH2 U (shiftSiteZ4 x i) - siteH2 U x))
          (s := Finset.univ)
          fun i _ => hs_diff_sub i
      have hsub_D : (∑' x : SiteZ4, (ψ x - ψ_N x) * siteD U x) =
          (∑' x : SiteZ4, ψ x * siteD U x) - (∑' x : SiteZ4, ψ_N x * siteD U x) := by
        rw [← Summable.tsum_sub hs_D hs_DN]
        exact tsum_congr fun x => by ring
      rw [Summable.tsum_add hs_D_sub
            ((summable_sum fun i _ => hs_diff_sub i).mul_left (1 / 2)),
          hsub_D,
          tsum_mul_left,
          htsum_fin]
      have hsub_fin : (∑ i : Fin 4, ∑' x : SiteZ4,
          ((ψ (shiftSiteZ4 x i) - ψ x) - (ψ_N (shiftSiteZ4 x i) - ψ_N x)) *
            (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) =
          (∑ i : Fin 4, ∑' x : SiteZ4,
            (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) -
          (∑ i : Fin 4, ∑' x : SiteZ4,
            (ψ_N (shiftSiteZ4 x i) - ψ_N x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Summable.tsum_sub (hs_diff i) (hs_diffN i)]
        exact tsum_congr fun x => by ring
      rw [hsub_fin]; ring
    rw [herr_sum]
    -- On `x ∈ F`, both `discTent N x = 1` and `discTent N (shiftSiteZ4 x i) = 1`, so `err x = 0`!
    have herr_F : ∀ x ∈ F, err x = 0 := fun x hx => by
      have hsup_x : supNormSiteZ4 x ≤ F.sup supNormSiteZ4 := Finset.le_sup hx
      have hK_le : K_F ≤ N := le_max_left K_F N₀
      have hx1 : supNormSiteZ4 x ≤ N + 1 := by dsimp only [K_F] at hK_le; omega
      have hdt_x : discTent N x = 1 := discTent_eq_one_of_le N hx1
      have hdt_sh : ∀ i : Fin 4, discTent N (shiftSiteZ4 x i) = 1 := fun i => by
        refine discTent_eq_one_of_le N ?_
        have hsh := abs_supNormSiteZ4_shift_le x i
        have hle_r : ((supNormSiteZ4 (shiftSiteZ4 x i) : ℕ) : ℝ) ≤ (supNormSiteZ4 x : ℝ) + 1 :=
          by linarith [(abs_le.mp hsh).2]
        have hle_n : supNormSiteZ4 (shiftSiteZ4 x i) ≤ supNormSiteZ4 x + 1 := by exact_mod_cast hle_r
        dsimp only [K_F] at hK_le; omega
      dsimp only [err, ψ_N]
      simp [hdt_x, hdt_sh]
    -- Globally for all `x : SiteZ4`, `err x ≤ (if x ∈ F then 0 else maj x) + slopeErr x`:
    let slopeErr (x : SiteZ4) : ℝ :=
      (B_ψ / (2 * ((N : ℝ) + 1))) *
        ∑ i : Fin 4, (siteH2 U (shiftSiteZ4 x i) + siteH2 U x)
    have hs_slope : Summable slopeErr :=
      (summable_sum fun i _ =>
        (hs_H2_sh i).add (summable_siteH2 hstat.1)).mul_left _
    have herr_pt : ∀ x : SiteZ4,
        err x ≤ (if x ∈ F then 0 else maj x) + slopeErr x := fun x => by
      by_cases hxF : x ∈ F
      · simp only [herr_F x hxF, hxF, ↓reduceIte, zero_add]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          add_nonneg (siteH2_nonneg U _) (siteH2_nonneg U _))
      · simp only [hxF, ↓reduceIte]
        dsimp only [err, maj, slopeErr, ψ_N]
        have hD_pt : (ψ x - discTent N x * ψ x) * siteD U x ≤ B_ψ * siteD U x := by
          have h1 : ψ x - discTent N x * ψ x = (1 - discTent N x) * ψ x := by ring
          rw [h1]
          have hle1 : (1 - discTent N x) * ψ x ≤ 1 * B_ψ :=
            mul_le_mul (by linarith [(discTent_bounds N x).1]) (hψ_bd x) (hψ_nn x) zero_le_one
          rw [one_mul] at hle1
          exact mul_le_mul_of_nonneg_right hle1 (siteD_nonneg U x)
        have hsum_pt :
            (1 / 2 : ℝ) * ∑ i : Fin 4,
              (((ψ (shiftSiteZ4 x i) - ψ x) -
                  (discTent N (shiftSiteZ4 x i) * ψ (shiftSiteZ4 x i) - discTent N x * ψ x)) *
                (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) ≤
            B_ψ * ∑ i : Fin 4, (siteH2 U (shiftSiteZ4 x i) + siteH2 U x) +
              (B_ψ / (2 * ((N : ℝ) + 1))) *
                ∑ i : Fin 4, (siteH2 U (shiftSiteZ4 x i) + siteH2 U x) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have hid : (ψ (shiftSiteZ4 x i) - ψ x) -
              (discTent N (shiftSiteZ4 x i) * ψ (shiftSiteZ4 x i) - discTent N x * ψ x) =
              (1 - discTent N (shiftSiteZ4 x i)) * (ψ (shiftSiteZ4 x i) - ψ x) -
                (discTent N (shiftSiteZ4 x i) - discTent N x) * ψ x := by ring
          rw [hid]
          have habs1 : |(1 - discTent N (shiftSiteZ4 x i)) * (ψ (shiftSiteZ4 x i) - ψ x)| ≤ B_ψ := by
            rw [abs_mul, abs_of_nonneg (by linarith [(discTent_bounds N (shiftSiteZ4 x i)).2])]
            have hd1 : 1 - discTent N (shiftSiteZ4 x i) ≤ 1 := by
              linarith [(discTent_bounds N (shiftSiteZ4 x i)).1]
            have hp1 : |ψ (shiftSiteZ4 x i) - ψ x| ≤ B_ψ := by
              rw [abs_le]; constructor <;> linarith [hψ_nn (shiftSiteZ4 x i), hψ_bd (shiftSiteZ4 x i),
                hψ_nn x, hψ_bd x]
            exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hd1) hp1
          have habs2 : |(discTent N (shiftSiteZ4 x i) - discTent N x) * ψ x| ≤
              B_ψ / ((N : ℝ) + 1) := by
            rw [abs_mul, abs_of_nonneg (hψ_nn x), div_eq_mul_inv, mul_comm B_ψ]
            have hlip := abs_discTent_shift_sub_le N x i
            rw [one_div] at hlip
            exact mul_le_mul hlip (hψ_bd x) (hψ_nn x) (by positivity)
          have habs_H2 : |siteH2 U (shiftSiteZ4 x i) - siteH2 U x| ≤
              siteH2 U (shiftSiteZ4 x i) + siteH2 U x := by
            rw [abs_le]; constructor <;> linarith [siteH2_nonneg U (shiftSiteZ4 x i), siteH2_nonneg U x]
          have hprod : ((1 - discTent N (shiftSiteZ4 x i)) * (ψ (shiftSiteZ4 x i) - ψ x) -
              (discTent N (shiftSiteZ4 x i) - discTent N x) * ψ x) *
              (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) ≤
              (B_ψ + B_ψ / ((N : ℝ) + 1)) * (siteH2 U (shiftSiteZ4 x i) + siteH2 U x) := by
            refine le_trans (le_abs_self _) ?_
            rw [abs_mul]
            refine mul_le_mul ?_ habs_H2 (abs_nonneg _) (by positivity)
            linarith [abs_sub ((1 - discTent N (shiftSiteZ4 x i)) * (ψ (shiftSiteZ4 x i) - ψ x))
              ((discTent N (shiftSiteZ4 x i) - discTent N x) * ψ x), habs1, habs2]
          have hm := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have hhalf_B : (1 / 2 : ℝ) * B_ψ ≤ B_ψ := by linarith
          have hnn_sum : 0 ≤ siteH2 U (shiftSiteZ4 x i) + siteH2 U x :=
            add_nonneg (siteH2_nonneg U _) (siteH2_nonneg U _)
          have hm2 := mul_le_mul_of_nonneg_right hhalf_B hnn_sum
          have hrew : (1 / 2 : ℝ) * ((B_ψ + B_ψ / ((N : ℝ) + 1)) *
              (siteH2 U (shiftSiteZ4 x i) + siteH2 U x)) =
              (1 / 2 : ℝ) * B_ψ * (siteH2 U (shiftSiteZ4 x i) + siteH2 U x) +
                (B_ψ / (2 * ((N : ℝ) + 1))) * (siteH2 U (shiftSiteZ4 x i) + siteH2 U x) := by
            have hposN : ((N : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
            field_simp [hposN]
          linarith only [hm, hm2, hrew]
        linarith only [hD_pt, hsum_pt]
    have hs_tail : Summable (fun x : SiteZ4 => if x ∈ F then (0 : ℝ) else maj x) :=
      Summable.of_nonneg_of_le
        (fun x => by split_ifs <;> [exact le_rfl; exact hmaj_nn x])
        (fun x => by split_ifs <;> [exact hmaj_nn x; exact le_rfl])
        hmaj_sum
    have htail_eq : (∑' x : SiteZ4, if x ∈ F then (0 : ℝ) else maj x) =
        (∑' x : SiteZ4, maj x) - ∑ x ∈ F, maj x := by
      have hsplit : maj = fun x : SiteZ4 =>
          (if x ∈ F then maj x else 0) + (if x ∈ F then 0 else maj x) := by
        funext x; split_ifs <;> ring
      have hs_in : Summable (fun x : SiteZ4 => if x ∈ F then maj x else 0) :=
        summable_of_ne_finset_zero (s := F) fun x hx => by simp [hx]
      have htot : (∑' x : SiteZ4, maj x) =
          (∑' x : SiteZ4, if x ∈ F then maj x else 0) +
            (∑' x : SiteZ4, if x ∈ F then 0 else maj x) := by
        conv_lhs => rw [hsplit]
        exact Summable.tsum_add hs_in hs_tail
      have hin_eq : (∑' x : SiteZ4, if x ∈ F then maj x else 0) = ∑ x ∈ F, maj x := by
        rw [tsum_eq_sum (s := F) fun x hx => by simp [hx]]
        exact Finset.sum_congr rfl fun x hx => by simp [hx]
      linarith only [htot, hin_eq]
    have hslope_eq : (∑' x : SiteZ4, slopeErr x) =
        (8 * B_ψ * wilsonDefectActionZ4 U) / ((N : ℝ) + 1) := by
      dsimp only [slopeErr]
      have htsum_fin2 :
          (∑' x : SiteZ4, ∑ i : Fin 4, (siteH2 U (shiftSiteZ4 x i) + siteH2 U x)) =
          ∑ i : Fin 4, ∑' x : SiteZ4, (siteH2 U (shiftSiteZ4 x i) + siteH2 U x) :=
        Summable.tsum_finsetSum
          (f := fun (i : Fin 4) (x : SiteZ4) => siteH2 U (shiftSiteZ4 x i) + siteH2 U x)
          (s := Finset.univ)
          fun i _ => (hs_H2_sh i).add (summable_siteH2 hstat.1)
      rw [tsum_mul_left, htsum_fin2]
      have hi_eq : ∀ i : Fin 4,
          (∑' x : SiteZ4, (siteH2 U (shiftSiteZ4 x i) + siteH2 U x)) =
            4 * wilsonDefectActionZ4 U := fun i => by
        rw [Summable.tsum_add (hs_H2_sh i) (summable_siteH2 hstat.1)]
        have hsh_eq : (∑' x : SiteZ4, siteH2 U (shiftSiteZ4 x i)) =
            ∑' y : SiteZ4, siteH2 U y :=
          (stepSiteEquiv (true, i)).tsum_eq (siteH2 U)
        rw [hsh_eq, tsum_siteH2_eq_two_wilsonDefectActionZ4 hstat.1]
        ring
      simp_rw [hi_eq, Finset.sum_const, Finset.card_fin]
      have hposN : ((N : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
      field_simp [hposN]; ring
    have hslope_lt : (8 * B_ψ * wilsonDefectActionZ4 U) / ((N : ℝ) + 1) < η₀ / 2 := by
      have hN_gt : (8 * B_ψ * wilsonDefectActionZ4 U) / (η₀ / 2) < (N : ℝ) + 1 := by
        have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right K_F N₀
        linarith
      rw [div_lt_iff₀ (by positivity : 0 < (N : ℝ) + 1)]
      rw [div_lt_iff₀ (half_pos hη₀)] at hN_gt
      linarith only [hN_gt]
    have htsum_le := Summable.tsum_le_tsum herr_pt hs_err (hs_tail.add hs_slope)
    rw [Summable.tsum_add hs_tail hs_slope, htail_eq, hslope_eq] at htsum_le
    linarith only [htsum_le, htail_lt, hslope_lt]
  rw [hlhs_N_eq] at hw_N
  linarith only [hw_N, hrhs_le, hdiff_err]

/-! ### 2. Inverse-RMS Weitzenböck Test, Aubin–Talenti Coupling, and Clause 3 (`2 π²` Lower Bound) -/

theorem shiftPt4_insCoord4_self (i : Fin 4) (t y₀ y₁ y₂ s : ℝ) :
    shiftPt4 (insCoord4 i t y₀ y₁ y₂) i s = insCoord4 i (t + s) y₀ y₁ y₂ := by
  fin_cases i <;> (ext k; fin_cases k <;> simp [shiftPt4, insCoord4, vec4])

/-- Elementary algebraic lower bound for the inverse-RMS difference cancellation:
whenever `0 < α`, `0 < β`, `β ^ 4 ≤ K * α ^ 4`, `α ^ 4 ≤ K * β ^ 4`, and `1 ≤ K`,
`(1 / 2) * (1 / β ^ 2 - 1 / α ^ 2) * (β ^ 4 - α ^ 4) ≥ -4 * K * (β - α) ^ 2`. -/
theorem inv_rms_diff_cancel_ge {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 1 ≤ K)
    (h1 : β ^ 4 ≤ K * α ^ 4) (h2 : α ^ 4 ≤ K * β ^ 4) :
    -4 * K * (β - α) ^ 2 ≤
      (1 / 2 : ℝ) * (1 / β ^ 2 - 1 / α ^ 2) * (β ^ 4 - α ^ 4) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let c : ℝ := Real.sqrt (Real.sqrt K)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hK_pos)
  have hc1 : 1 ≤ c := by
    dsimp only [c]
    have h1 : (1 : ℝ) ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hK
    simpa using Real.sqrt_le_sqrt h1
  have hc4 : c ^ 4 = K := by
    dsimp only [c]
    calc Real.sqrt (Real.sqrt K) ^ 4
        = (Real.sqrt (Real.sqrt K) ^ 2) ^ 2 := by ring
      _ = K := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt hK_pos)]
  have hβ_le : β ≤ c * α := by
    have hp : β ^ 4 ≤ (c * α) ^ 4 := by rw [mul_pow, hc4]; exact h1
    by_contra hnot
    rw [not_le] at hnot
    have hgt : (c * α) ^ 4 < β ^ 4 := pow_lt_pow_left₀ hnot (by positivity) (by decide)
    linarith
  have hα_le : α ≤ c * β := by
    have hp : α ^ 4 ≤ (c * β) ^ 4 := by rw [mul_pow, hc4]; exact h2
    by_contra hnot
    rw [not_le] at hnot
    have hgt : (c * β) ^ 4 < α ^ 4 := pow_lt_pow_left₀ hnot (by positivity) (by decide)
    linarith
  have hsum_sq : (β + α) ^ 2 ≤ 4 * c ^ 2 * α * β := by
    have hs1 : β + α ≤ 2 * c * α := by nlinarith
    have hs2 : β + α ≤ 2 * c * β := by nlinarith
    have hm := mul_le_mul hs1 hs2 (by positivity) (by positivity)
    linarith only [hm]
  have hquad_le : β ^ 2 + α ^ 2 ≤ 2 * c * α * β := by
    have hb2 : β ^ 2 ≤ c * α * β := by nlinarith
    have ha2 : α ^ 2 ≤ c * α * β := by nlinarith
    linarith only [hb2, ha2]
  have hprod_le : (β + α) ^ 2 * (β ^ 2 + α ^ 2) ≤ 8 * K * α ^ 2 * β ^ 2 := by
    have hm := mul_le_mul hsum_sq hquad_le (by positivity) (by positivity)
    have hc3_le : c ^ 3 ≤ c ^ 4 := by
      have hsub : c ^ 4 - c ^ 3 = c ^ 3 * (c - 1) := by ring
      have hnn : 0 ≤ c ^ 3 * (c - 1) := mul_nonneg (by positivity) (by linarith)
      linarith only [hsub, hnn]
    have hm2 := mul_le_mul_of_nonneg_right hc3_le (by positivity : 0 ≤ 8 * α ^ 2 * β ^ 2)
    rw [hc4] at hm2
    linarith only [hm, hm2]
  have ha2_ne : α ^ 2 ≠ 0 := ne_of_gt (pow_pos hα 2)
  have hb2_ne : β ^ 2 ≠ 0 := ne_of_gt (pow_pos hβ 2)
  have hid : (1 / 2 : ℝ) * (1 / β ^ 2 - 1 / α ^ 2) * (β ^ 4 - α ^ 4) =
      -((β - α) ^ 2 * ((β + α) ^ 2 * (β ^ 2 + α ^ 2))) / (2 * α ^ 2 * β ^ 2) := by
    field_simp [ha2_ne, hb2_ne]; ring
  rw [hid, le_div_iff₀ (by positivity : 0 < 2 * α ^ 2 * β ^ 2)]
  have hm := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg (β - α))
  linarith only [hm]

/-- Integrating `(f (z + e_i) - f z) ^ 2` over `[-A, A]⁴` (`0 ≤ A`) is bounded by integrating
`(df_i z) ^ 2` over `[-(A + 1), A + 1]⁴`. -/
theorem boxInt4_unit_shift_diff_sq_le {A : ℝ} (hA : 0 ≤ A)
    {f df : Pt4 → ℝ} (i : Fin 4) (hf_cont : Continuous f) (hdf_cont : Continuous df)
    (hdf_deriv : ∀ (y₀ y₁ y₂ t : ℝ),
      HasDerivAt (fun s => f (insCoord4 i s y₀ y₁ y₂)) (df (insCoord4 i t y₀ y₁ y₂)) t) :
    boxInt4 A (fun z => (f (shiftPt4 z i 1) - f z) ^ 2) ≤
      boxInt4 (A + 1) (fun z => df z ^ 2) := by
  have hab : -A ≤ A := by linarith
  have h1d : ∀ y₀ y₁ y₂ : ℝ,
      (∫ t in (-A)..A, (f (insCoord4 i (t + 1) y₀ y₁ y₂) - f (insCoord4 i t y₀ y₁ y₂)) ^ 2) ≤
        ∫ u in (-(A + 1))..(A + 1), df (insCoord4 i u y₀ y₁ y₂) ^ 2 := fun y₀ y₁ y₂ => by
    let g (u : ℝ) : ℝ := df (insCoord4 i u y₀ y₁ y₂)
    have hg_cont : Continuous g :=
      cont_comp hdf_cont (continuous_insCoord4_1d i y₀ y₁ y₂)
    have hftc : ∀ t : ℝ,
        (f (insCoord4 i (t + 1) y₀ y₁ y₂) - f (insCoord4 i t y₀ y₁ y₂)) ^ 2 ≤
          ∫ s in (0 : ℝ)..1, g (t + s) ^ 2 := fun t => by
      have heq : f (insCoord4 i (t + 1) y₀ y₁ y₂) - f (insCoord4 i t y₀ y₁ y₂) =
          ∫ s in (0 : ℝ)..1, g (t + s) := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun τ => f (insCoord4 i (t + τ) y₀ y₁ y₂)) (g (t + s)) s := fun s _ => by
          have h1 := HasDerivAt.comp s (hdf_deriv y₀ y₁ y₂ (t + s)) ((hasDerivAt_id' s).const_add t)
          simpa only [Function.comp_def, mul_one] using h1
        have hgc : Continuous (fun s : ℝ => g (t + s)) :=
          cont_comp hg_cont (continuous_const.add continuous_id)
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.intervalIntegrable 0 1)
        simpa only [add_zero] using hint.symm
      rw [heq]
      let c : ℝ := ∫ s in (0 : ℝ)..1, g (t + s)
      have hvar_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (g (t + s) - c) ^ 2 :=
        integral_nonneg zero_le_one fun _ _ => sq_nonneg _
      have hexp : (∫ s in (0 : ℝ)..1, (g (t + s) - c) ^ 2) =
          (∫ s in (0 : ℝ)..1, g (t + s) ^ 2) - c ^ 2 := by
        have hfun : (fun s : ℝ => (g (t + s) - c) ^ 2) =
            fun s : ℝ => (g (t + s) ^ 2 - (2 * c) * g (t + s)) + c ^ 2 := by funext s; ring
        have hgc : Continuous (fun s : ℝ => g (t + s)) :=
          cont_comp hg_cont (continuous_const.add continuous_id)
        have hgc2 : Continuous (fun s : ℝ => g (t + s) ^ 2) := hgc.pow 2
        have hgc_mul : Continuous (fun s : ℝ => (2 * c) * g (t + s)) := continuous_const.mul hgc
        have hgc_sub : Continuous (fun s : ℝ => g (t + s) ^ 2 - (2 * c) * g (t + s)) :=
          hgc2.sub hgc_mul
        rw [hfun,
            intervalIntegral.integral_add
              (hgc_sub.intervalIntegrable 0 1)
              (continuous_const.intervalIntegrable 0 1),
            intervalIntegral.integral_sub
              (hgc2.intervalIntegrable 0 1)
              (hgc_mul.intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const]
        dsimp only [c]; simp; ring
      dsimp only [c] at hexp
      linarith only [hvar_nn, hexp]
    have hH_cont : Continuous (Function.uncurry fun (t s : ℝ) => g (t + s) ^ 2) := by
      have heq : (Function.uncurry fun (t s : ℝ) => g (t + s) ^ 2) =
          fun p : ℝ × ℝ => (g (p.1 + p.2)) ^ 2 := by funext p; rfl
      rw [heq]; exact (cont_comp hg_cont (continuous_fst.add continuous_snd)).pow 2
    have hstep1 :
        (∫ t in (-A)..A, (f (insCoord4 i (t + 1) y₀ y₁ y₂) - f (insCoord4 i t y₀ y₁ y₂)) ^ 2) ≤
          ∫ t in (-A)..A, ∫ s in (0 : ℝ)..1, g (t + s) ^ 2 := by
      have hc_l : Continuous (fun t : ℝ =>
          (f (insCoord4 i (t + 1) y₀ y₁ y₂) - f (insCoord4 i t y₀ y₁ y₂)) ^ 2) := by
        have hc_ins : Continuous (fun u : ℝ => f (insCoord4 i u y₀ y₁ y₂)) :=
          cont_comp hf_cont (continuous_insCoord4_1d i y₀ y₁ y₂)
        exact ((cont_comp hc_ins (continuous_id.add continuous_const)).sub hc_ins).pow 2
      have hc_r : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..1, g (t + s) ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun t s => g (t + s) ^ 2) hH_cont 0 1
      exact integral_mono_on hab (hc_l.intervalIntegrable _ _) (hc_r.intervalIntegrable _ _)
        fun t _ => hftc t
    have hswap : (∫ t in (-A)..A, ∫ s in (0 : ℝ)..1, g (t + s) ^ 2) =
        ∫ s in (0 : ℝ)..1, ∫ t in (-A)..A, g (t + s) ^ 2 := by
      refine intervalIntegral_intervalIntegral_swap ?_
      exact (hH_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    refine le_trans hstep1 ?_
    rw [hswap]
    have hg2 : Continuous (fun u : ℝ => g u ^ 2) := hg_cont.pow 2
    have hs_le : ∀ s ∈ Icc (0 : ℝ) 1,
        (∫ t in (-A)..A, g (t + s) ^ 2) ≤ ∫ u in (-(A + 1))..(A + 1), g u ^ 2 := fun s hs => by
      rw [intervalIntegral.integral_comp_add_right (fun u => g u ^ 2) s,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hg2.intervalIntegrable (-(A + 1)) (-A + s))
            (hg2.intervalIntegrable (-A + s) (A + 1)),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hg2.intervalIntegrable (-A + s) (A + s))
            (hg2.intervalIntegrable (A + s) (A + 1))]
      have h1 : 0 ≤ ∫ u in (-(A + 1))..(-A + s), g u ^ 2 :=
        integral_nonneg (by linarith [hs.1]) fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∫ u in (A + s)..(A + 1), g u ^ 2 :=
        integral_nonneg (by linarith [hs.2]) fun _ _ => sq_nonneg _
      linarith only [h1, h2]
    have hc_s : Continuous (fun s : ℝ => ∫ t in (-A)..A, g (t + s) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t => g (t + s) ^ 2)
        (by
          have heq : (Function.uncurry fun (s t : ℝ) => g (t + s) ^ 2) =
              fun p : ℝ × ℝ => (g (p.2 + p.1)) ^ 2 := by funext p; rfl
          rw [heq]; exact (cont_comp hg_cont (continuous_snd.add continuous_fst)).pow 2)
        (-A) A
    refine le_trans (integral_mono_on zero_le_one (hc_s.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) hs_le) ?_
    simp [intervalIntegral.integral_const, g]
  have hcont_lhs : Continuous (fun z : Pt4 => (f (shiftPt4 z i 1) - f z) ^ 2) :=
    ((cont_comp hf_cont (continuous_shiftPt4 i 1)).sub hf_cont).pow 2
  rw [boxInt4_move_coord_inner hcont_lhs i]
  have hrew : ∀ y₀ y₁ y₂ t : ℝ,
      (f (shiftPt4 (insCoord4 i t y₀ y₁ y₂) i 1) - f (insCoord4 i t y₀ y₁ y₂)) ^ 2 =
        (f (insCoord4 i (t + 1) y₀ y₁ y₂) - f (insCoord4 i t y₀ y₁ y₂)) ^ 2 := fun y₀ y₁ y₂ t => by
    rw [shiftPt4_insCoord4_self]
  simp_rw [hrew]
  -- Compare `∫_{[-A, A]³} ∫_{-(A+1)}^{A+1} df²` with `boxInt4 (A + 1) (df²)`:
  have hcont_ins : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      df (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1) ^ 2) :=
    (cont_comp hdf_cont (continuous_insCoord4_tuple i)).pow 2
  have hcont_lhs4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      (f (insCoord4 i (p.2.2.2 + 1) p.1 p.2.1 p.2.2.1) -
        f (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1)) ^ 2) := by
    have hc1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => f (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1)) :=
      cont_comp hf_cont (continuous_insCoord4_tuple i)
    have hc_sh4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2 + 1)) := by fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        f (insCoord4 i (p.2.2.2 + 1) p.1 p.2.1 p.2.2.1)) :=
      cont_congr (hc1.comp hc_sh4) (fun _ => rfl)
    exact (hc2.sub hc1).pow 2
  have hstep_A :
      (∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ t in (-A)..A,
        (f (insCoord4 i (t + 1) y₀ y₁ y₂) - f (insCoord4 i t y₀ y₁ y₂)) ^ 2) ≤
      ∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ u in (-(A + 1))..(A + 1),
        df (insCoord4 i u y₀ y₁ y₂) ^ 2 :=
    integral_mono_on hab
      ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A)
        (continuous_int_last (A := A) hcont_lhs4))).intervalIntegrable _ _)
      ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A)
        (continuous_int_last (A := A + 1) hcont_ins))).intervalIntegrable _ _)
      fun y₀ _ => integral_mono_on hab
        ((cont_comp (continuous_int_last2 (A := A) (continuous_int_last (A := A) hcont_lhs4))
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
        ((cont_comp (continuous_int_last2 (A := A) (continuous_int_last (A := A + 1) hcont_ins))
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
        fun y₁ _ => integral_mono_on hab
          ((cont_comp (continuous_int_last (A := A) hcont_lhs4)
            (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))).intervalIntegrable _ _)
          ((cont_comp (continuous_int_last (A := A + 1) hcont_ins)
            (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))).intervalIntegrable _ _)
          fun y₂ _ => h1d y₀ y₁ y₂
  refine le_trans hstep_A ?_
  have hdf2 : Continuous (fun z : Pt4 => df z ^ 2) := hdf_cont.pow 2
  rw [boxInt4_move_coord_inner hdf2 i]
  have hint_sub : ∀ {g : ℝ → ℝ}, Continuous g → (∀ v, 0 ≤ g v) →
      (∫ v in (-A)..A, g v) ≤ ∫ v in (-(A + 1))..(A + 1), g v := fun {g} hg_c hg_nn => by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_c.intervalIntegrable (-(A + 1)) (-A)) (hg_c.intervalIntegrable (-A) (A + 1)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg_c.intervalIntegrable (-A) A) (hg_c.intervalIntegrable A (A + 1))]
    have h1 : 0 ≤ ∫ v in (-(A + 1))..(-A), g v :=
      integral_nonneg (by linarith) fun _ _ => hg_nn _
    have h2 : 0 ≤ ∫ v in A..(A + 1), g v :=
      integral_nonneg (by linarith) fun _ _ => hg_nn _
    linarith only [h1, h2]
  have h3_nn : ∀ y₀ y₁ y₂, 0 ≤ ∫ u in (-(A + 1))..(A + 1), df (insCoord4 i u y₀ y₁ y₂) ^ 2 :=
    fun _ _ _ => integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have h2_nn : ∀ y₀ y₁, 0 ≤ ∫ y₂ in (-(A + 1))..(A + 1), ∫ u in (-(A + 1))..(A + 1),
      df (insCoord4 i u y₀ y₁ y₂) ^ 2 :=
    fun _ _ => integral_nonneg (by linarith) fun y₂ _ => h3_nn _ _ y₂
  have h1_nn : ∀ y₀, 0 ≤ ∫ y₁ in (-(A + 1))..(A + 1), ∫ y₂ in (-(A + 1))..(A + 1),
      ∫ u in (-(A + 1))..(A + 1), df (insCoord4 i u y₀ y₁ y₂) ^ 2 :=
    fun _ => integral_nonneg (by linarith) fun y₁ _ => h2_nn _ y₁
  exact le_trans (integral_mono_on hab
    ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A)
      (continuous_int_last (A := A + 1) hcont_ins))).intervalIntegrable _ _)
    ((continuous_int_last1 (A := A + 1) (continuous_int_last2 (A := A + 1)
      (continuous_int_last (A := A + 1) hcont_ins))).intervalIntegrable _ _)
    fun y₀ _ => le_trans (integral_mono_on hab
      ((cont_comp (continuous_int_last2 (A := A) (continuous_int_last (A := A + 1) hcont_ins))
        (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
      ((cont_comp (continuous_int_last2 (A := A + 1) (continuous_int_last (A := A + 1) hcont_ins))
        (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
      fun y₁ _ => hint_sub (cont_comp (continuous_int_last (A := A + 1) hcont_ins)
        (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))) (h3_nn y₀ y₁))
      (hint_sub (cont_comp (continuous_int_last2 (A := A + 1) (continuous_int_last (A := A + 1) hcont_ins))
        (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))) (h2_nn y₀)))
    (hint_sub (continuous_int_last1 (A := A + 1) (continuous_int_last2 (A := A + 1)
      (continuous_int_last (A := A + 1) hcont_ins))) h1_nn)

/-- Nonnegative integral over two outer slabs `[-A, -B] ∪ [B, A]` along coordinate `i`
(`0 ≤ B ≤ A`) is bounded by `boxInt4 A G - boxInt4 B G`. -/
theorem slab_integral_le_boxInt4_sub {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A)
    {G : Pt4 → ℝ} (i : Fin 4) (hG_cont : Continuous G) (hG_nn : ∀ z, 0 ≤ G z) :
    (∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A,
      ((∫ u in (-A)..(-B), G (insCoord4 i u y₀ y₁ y₂)) +
        (∫ u in B..A, G (insCoord4 i u y₀ y₁ y₂)))) ≤
    boxInt4 A G - boxInt4 B G := by
  have hab : -A ≤ A := by linarith
  have hcont_ins : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      G (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1)) :=
    cont_comp hG_cont (continuous_insCoord4_tuple i)
  have h1d_eq : ∀ y₀ y₁ y₂ : ℝ,
      ((∫ u in (-A)..(-B), G (insCoord4 i u y₀ y₁ y₂)) +
        (∫ u in B..A, G (insCoord4 i u y₀ y₁ y₂))) =
      (∫ u in (-A)..A, G (insCoord4 i u y₀ y₁ y₂)) -
        (∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂)) := fun y₀ y₁ y₂ => by
    have hc_u : Continuous (fun u : ℝ => G (insCoord4 i u y₀ y₁ y₂)) :=
      cont_comp hG_cont (continuous_insCoord4_1d i y₀ y₁ y₂)
    have htot : (∫ u in (-A)..A, G (insCoord4 i u y₀ y₁ y₂)) =
        (∫ u in (-A)..(-B), G (insCoord4 i u y₀ y₁ y₂)) +
          ((∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂)) +
            (∫ u in B..A, G (insCoord4 i u y₀ y₁ y₂))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hc_u.intervalIntegrable (-B) B) (hc_u.intervalIntegrable B A),
          intervalIntegral.integral_add_adjacent_intervals
            (hc_u.intervalIntegrable (-A) (-B)) (hc_u.intervalIntegrable (-B) A)]
    linarith only [htot]
  simp_rw [h1d_eq]
  have hA3 := continuous_int_last (A := A) hcont_ins
  have hB3 := continuous_int_last (A := B) hcont_ins
  have hint_sub3 :
      (∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A,
        ((∫ u in (-A)..A, G (insCoord4 i u y₀ y₁ y₂)) -
          (∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂)))) =
      boxInt4 A G -
        (∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A,
          ∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂)) := by
    rw [boxInt4_move_coord_inner hG_cont i]
    have hsub1 : ∀ y₀ y₁ : ℝ,
        (∫ y₂ in (-A)..A,
          ((∫ u in (-A)..A, G (insCoord4 i u y₀ y₁ y₂)) -
            (∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂)))) =
        (∫ y₂ in (-A)..A, ∫ u in (-A)..A, G (insCoord4 i u y₀ y₁ y₂)) -
          (∫ y₂ in (-A)..A, ∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂)) := fun y₀ y₁ =>
      intervalIntegral.integral_sub
        ((cont_comp hA3 (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))).intervalIntegrable _ _)
        ((cont_comp hB3 (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))).intervalIntegrable _ _)
    simp_rw [hsub1]
    have hsub2 : ∀ y₀ : ℝ,
        (∫ y₁ in (-A)..A,
          ((∫ y₂ in (-A)..A, ∫ u in (-A)..A, G (insCoord4 i u y₀ y₁ y₂)) -
            (∫ y₂ in (-A)..A, ∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂)))) =
        (∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ u in (-A)..A, G (insCoord4 i u y₀ y₁ y₂)) -
          (∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A, ∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂)) := fun y₀ =>
      intervalIntegral.integral_sub
        ((cont_comp (continuous_int_last2 (A := A) hA3)
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
        ((cont_comp (continuous_int_last2 (A := A) hB3)
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
    simp_rw [hsub2]
    exact intervalIntegral.integral_sub
      ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A) hA3)).intervalIntegrable _ _)
      ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A) hB3)).intervalIntegrable _ _)
  rw [hint_sub3]
  have hint_sub1 : ∀ {g : ℝ → ℝ}, Continuous g → (∀ v, 0 ≤ g v) →
      (∫ v in (-B)..B, g v) ≤ ∫ v in (-A)..A, g v := fun {g} hg_c hg_nn => by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_c.intervalIntegrable (-A) (-B)) (hg_c.intervalIntegrable (-B) A),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg_c.intervalIntegrable (-B) B) (hg_c.intervalIntegrable B A)]
    have h1 : 0 ≤ ∫ v in (-A)..(-B), g v := integral_nonneg (by linarith) fun _ _ => hg_nn _
    have h2 : 0 ≤ ∫ v in B..A, g v := integral_nonneg hBA fun _ _ => hg_nn _
    linarith only [h1, h2]
  have hmid_ge : boxInt4 B G ≤
      ∫ y₀ in (-A)..A, ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A,
        ∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂) := by
    rw [boxInt4_move_coord_inner hG_cont i]
    have h3_nn : ∀ y₀ y₁ y₂, 0 ≤ ∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂) :=
      fun _ _ _ => integral_nonneg (by linarith) fun _ _ => hG_nn _
    have h2_nn : ∀ y₀ y₁, 0 ≤ ∫ y₂ in (-A)..A, ∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂) :=
      fun _ _ => integral_nonneg hab fun y₂ _ => h3_nn _ _ y₂
    have h1_nn : ∀ y₀, 0 ≤ ∫ y₁ in (-A)..A, ∫ y₂ in (-A)..A,
        ∫ u in (-B)..B, G (insCoord4 i u y₀ y₁ y₂) :=
      fun _ => integral_nonneg hab fun y₁ _ => h2_nn _ y₁
    exact le_trans (integral_mono_on (by linarith)
      ((continuous_int_last1 (A := B) (continuous_int_last2 (A := B) hB3)).intervalIntegrable _ _)
      ((continuous_int_last1 (A := A) (continuous_int_last2 (A := A) hB3)).intervalIntegrable _ _)
      fun y₀ _ => le_trans (integral_mono_on (by linarith)
        ((cont_comp (continuous_int_last2 (A := B) hB3)
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
        ((cont_comp (continuous_int_last2 (A := A) hB3)
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
        fun y₁ _ => hint_sub1 (cont_comp hB3
          (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂)))
          (h3_nn y₀ y₁))
        (hint_sub1 (cont_comp (continuous_int_last2 (A := A) hB3)
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁)))
          (h2_nn y₀)))
      (hint_sub1 (continuous_int_last1 (A := A) (continuous_int_last2 (A := A) hB3)) h1_nn)
  linarith only [hmid_ge]

private theorem inverse_rms_axis_diff_ge {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U)
    {r δ ε : ℝ} (hr : 0 < r) (hδ_lt : δ < 1) (hε : 0 < ε)
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ)
    (N : ℕ) (hN1 : 1 ≤ N) (i : Fin 4) :
    -4 * Real.exp r * boxInt4 ((N : ℝ) + 1)
        (fun z => (regRMSDeriv U r ε i z / (2 * Real.sqrt (regRMS U r ε z))) ^ 2) -
      (1 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
        boxInt4 ((N : ℝ) - 1) (smoothedU2 U r)) ≤
    (1 / 2 : ℝ) * ∑' x : SiteZ4,
      (boxInt4 (N : ℝ) (fun z => laplaceBox4D r (shiftSiteZ4 x i) z / regRMS U r ε z) -
        boxInt4 (N : ℝ) (fun z => laplaceBox4D r x z / regRMS U r ε z)) *
        (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := by
  let a (z : Pt4) : ℝ := regRMS U r ε z
  let dF (z : Pt4) : ℝ := regRMSDeriv U r ε i z / (2 * Real.sqrt (a z))
  let ψ (x : SiteZ4) : ℝ := boxInt4 (N : ℝ) (fun z => laplaceBox4D r x z / a z)
  change -4 * Real.exp r * boxInt4 ((N : ℝ) + 1) (fun z => dF z ^ 2) -
      (1 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
        boxInt4 ((N : ℝ) - 1) (smoothedU2 U r)) ≤
    (1 / 2 : ℝ) * ∑' x : SiteZ4,
      (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNm1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  let F (z : Pt4) : ℝ := Real.sqrt (a z) - Real.sqrt ε
  have ha_cont : Continuous a := continuous_regRMS hstat.1 hr ε
  have ha_pos : ∀ z, 0 < a z := fun z => regRMS_pos hr hε z
  have ha_ge : ∀ z, ε ≤ a z := fun z => regRMS_ge (U := U) hr (le_of_lt hε) z
  have hF_cont : Continuous F := (cont_comp Real.continuous_sqrt ha_cont).sub continuous_const
  have hdF_cont : Continuous dF :=
    (continuous_regRMSDeriv hstat hδ hδ_lt hr hε i).div
      (continuous_const.mul (cont_comp Real.continuous_sqrt ha_cont))
      fun z => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (ha_pos z)))
  have hdF_deriv : ∀ (y₀ y₁ y₂ t : ℝ),
      HasDerivAt (fun s => F (insCoord4 i s y₀ y₁ y₂))
        (dF (insCoord4 i t y₀ y₁ y₂)) t := fun y₀ y₁ y₂ t => by
    dsimp only [F, dF, a]
    have hd := (hasDerivAt_regRMS_axis hstat hδ hδ_lt hr hε i y₀ y₁ y₂ t).sqrt
      (ne_of_gt (ha_pos _))
    simpa using hd.sub_const (Real.sqrt ε)
  have hs_H2 : Summable (siteH2 U) := summable_siteH2 hstat.1
  have hs_H2_sh : Summable (fun x : SiteZ4 => siteH2 U (shiftSiteZ4 x i)) :=
    ((stepSiteEquiv (true, i)).summable_iff.mpr hs_H2).congr fun _ => rfl
  have hsum_box_eq :
      (∑' x : SiteZ4,
        (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) =
      boxInt4 (N : ℝ) (fun z =>
        ((smoothedU2 U r z - smoothedU2 U r (shiftPt4 z i (-1))) -
          (smoothedU2 U r (shiftPt4 z i 1) - smoothedU2 U r z)) / a z) := by
    have hpt_id : ∀ z : Pt4,
        (∑' x : SiteZ4,
          ((laplaceBox4D r (shiftSiteZ4 x i) z - laplaceBox4D r x z) / a z) *
            (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) =
        ((smoothedU2 U r z - smoothedU2 U r (shiftPt4 z i (-1))) -
          (smoothedU2 U r (shiftPt4 z i 1) - smoothedU2 U r z)) / a z := fun z => by
      have hmul : (fun x : SiteZ4 =>
          ((laplaceBox4D r (shiftSiteZ4 x i) z - laplaceBox4D r x z) / a z) *
            (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) =
          fun x : SiteZ4 =>
            ((laplaceBox4D r (shiftSiteZ4 x i) z * siteH2 U (shiftSiteZ4 x i) -
                laplaceBox4D r (shiftSiteZ4 x i) z * siteH2 U x) -
              (laplaceBox4D r x z * siteH2 U (shiftSiteZ4 x i) -
                laplaceBox4D r x z * siteH2 U x)) / a z := by
        funext x; ring
      rw [hmul, tsum_div_const]
      congr 1
      have hs1 : Summable (fun x : SiteZ4 =>
          laplaceBox4D r (shiftSiteZ4 x i) z * siteH2 U (shiftSiteZ4 x i)) :=
        ((stepSiteEquiv (true, i)).summable_iff.mpr
          (summable_smoothedU2_term hstat.1 hr z)).congr fun _ => rfl
      have hs2 : Summable (fun x : SiteZ4 =>
          laplaceBox4D r (shiftSiteZ4 x i) z * siteH2 U x) := by
        simpa only [laplaceBox4D_shiftSiteZ4_eq] using
          summable_smoothedU2_term hstat.1 hr (shiftPt4 z i (-1))
      have hs3 : Summable (fun x : SiteZ4 =>
          laplaceBox4D r x z * siteH2 U (shiftSiteZ4 x i)) :=
        Summable.of_nonneg_of_le
          (fun x => mul_nonneg (laplaceBox4D_nonneg hr x z) (siteH2_nonneg U _))
          (fun x => mul_le_of_le_one_left (siteH2_nonneg U _) (laplaceBox4D_le_one hr x z))
          hs_H2_sh
      have hs4 := summable_smoothedU2_term hstat.1 hr z
      rw [Summable.tsum_sub (hs1.sub hs2) (hs3.sub hs4),
          Summable.tsum_sub hs1 hs2,
          Summable.tsum_sub hs3 hs4]
      have ht1 : (∑' x : SiteZ4,
          laplaceBox4D r (shiftSiteZ4 x i) z * siteH2 U (shiftSiteZ4 x i)) =
          smoothedU2 U r z :=
        (stepSiteEquiv (true, i)).tsum_eq (fun y => laplaceBox4D r y z * siteH2 U y)
      have ht2 : (∑' x : SiteZ4, laplaceBox4D r (shiftSiteZ4 x i) z * siteH2 U x) =
          smoothedU2 U r (shiftPt4 z i (-1)) := by
        unfold smoothedU2; simp_rw [laplaceBox4D_shiftSiteZ4_eq]
      have ht3 : (∑' x : SiteZ4, laplaceBox4D r x z * siteH2 U (shiftSiteZ4 x i)) =
          smoothedU2 U r (shiftPt4 z i 1) := by
        rw [← (stepSiteEquiv (false, i)).tsum_eq]
        unfold smoothedU2
        refine tsum_congr fun y => ?_
        change laplaceBox4D r (unShiftSiteZ4 y i) z *
          siteH2 U (shiftSiteZ4 (unShiftSiteZ4 y i) i) = _
        rw [shiftSiteZ4_unShiftSiteZ4, laplaceBox4D_unShiftSiteZ4_eq]
      rw [ht1, ht2, ht3]; rfl
    have hbox := boxInt4_tsum
      (f := fun x z => ((laplaceBox4D r (shiftSiteZ4 x i) z - laplaceBox4D r x z) / a z) *
        (siteH2 U (shiftSiteZ4 x i) - siteH2 U x))
      hN_nn
      (fun x => (((continuous_laplaceBox4D r (shiftSiteZ4 x i)).sub
        (continuous_laplaceBox4D r x)).div ha_cont fun z => ne_of_gt (ha_pos z)).mul
        continuous_const)
      (((hs_H2_sh.add hs_H2)).mul_left (1 / ε))
      fun x z => by
        rw [abs_mul, abs_div, abs_of_pos (ha_pos z)]
        have hw1 : |laplaceBox4D r (shiftSiteZ4 x i) z - laplaceBox4D r x z| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [laplaceBox4D_nonneg hr (shiftSiteZ4 x i) z,
            laplaceBox4D_le_one hr (shiftSiteZ4 x i) z,
            laplaceBox4D_nonneg hr x z, laplaceBox4D_le_one hr x z]
        have hd1 : |laplaceBox4D r (shiftSiteZ4 x i) z - laplaceBox4D r x z| / a z ≤ 1 / ε :=
          div_le_div₀ zero_le_one hw1 hε (ha_ge z)
        have hh1 : |siteH2 U (shiftSiteZ4 x i) - siteH2 U x| ≤
            siteH2 U (shiftSiteZ4 x i) + siteH2 U x := by
          rw [abs_le]; constructor <;>
            linarith [siteH2_nonneg U (shiftSiteZ4 x i), siteH2_nonneg U x]
        exact mul_le_mul hd1 hh1 (abs_nonneg _) (by positivity)
    simp_rw [hpt_id] at hbox
    rw [hbox]
    refine tsum_congr fun x => ?_
    dsimp only [ψ]
    have hr1 : (fun z : Pt4 =>
        ((laplaceBox4D r (shiftSiteZ4 x i) z - laplaceBox4D r x z) / a z) *
          (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)) =
        fun z : Pt4 =>
          (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) *
            ((laplaceBox4D r (shiftSiteZ4 x i) z / a z) - (laplaceBox4D r x z / a z)) := by
      funext z; ring
    have hc_sh_a : Continuous (fun z : Pt4 => laplaceBox4D r (shiftSiteZ4 x i) z / a z) :=
      (continuous_laplaceBox4D r (shiftSiteZ4 x i)).div ha_cont fun z => ne_of_gt (ha_pos z)
    have hc_x_a : Continuous (fun z : Pt4 => laplaceBox4D r x z / a z) :=
      (continuous_laplaceBox4D r x).div ha_cont fun z => ne_of_gt (ha_pos z)
    rw [hr1, boxInt4_const_mul, boxInt4_sub hc_sh_a hc_x_a]
    ring
  rw [hsum_box_eq]
  let Q_fwd (z : Pt4) : ℝ :=
    (smoothedU2 U r (shiftPt4 z i 1) - smoothedU2 U r z) / a (shiftPt4 z i 1)
  let Q_here (z : Pt4) : ℝ :=
    (smoothedU2 U r (shiftPt4 z i 1) - smoothedU2 U r z) / a z
  have hQ_fwd_cont : Continuous Q_fwd :=
    (((cont_comp (continuous_smoothedU2 hstat.1 hr) (continuous_shiftPt4 i 1)).sub
      (continuous_smoothedU2 hstat.1 hr)).div
      (cont_comp ha_cont (continuous_shiftPt4 i 1))
      fun _ => ne_of_gt (ha_pos _))
  have hQ_here_cont : Continuous Q_here :=
    (((cont_comp (continuous_smoothedU2 hstat.1 hr) (continuous_shiftPt4 i 1)).sub
      (continuous_smoothedU2 hstat.1 hr)).div ha_cont fun z => ne_of_gt (ha_pos z))
  have hQ_bwd_cont : Continuous (fun z : Pt4 =>
      (smoothedU2 U r z - smoothedU2 U r (shiftPt4 z i (-1))) / a z) :=
    ((continuous_smoothedU2 hstat.1 hr).sub
      (cont_comp (continuous_smoothedU2 hstat.1 hr) (continuous_shiftPt4 i (-1)))).div
      ha_cont fun z => ne_of_gt (ha_pos z)
  have hsplit_box :
      boxInt4 (N : ℝ) (fun z =>
        ((smoothedU2 U r z - smoothedU2 U r (shiftPt4 z i (-1))) -
          (smoothedU2 U r (shiftPt4 z i 1) - smoothedU2 U r z)) / a z) =
      boxInt4 (N : ℝ) (fun z => Q_fwd z - Q_here z) +
        (boxInt4 (N : ℝ) (fun z =>
          (smoothedU2 U r z - smoothedU2 U r (shiftPt4 z i (-1))) / a z) -
          boxInt4 (N : ℝ) Q_fwd) := by
    have hr1 : (fun z : Pt4 =>
        ((smoothedU2 U r z - smoothedU2 U r (shiftPt4 z i (-1))) -
          (smoothedU2 U r (shiftPt4 z i 1) - smoothedU2 U r z)) / a z) =
        fun z : Pt4 =>
          (smoothedU2 U r z - smoothedU2 U r (shiftPt4 z i (-1))) / a z - Q_here z := by
      funext z; dsimp only [Q_here]; ring
    rw [hr1, boxInt4_sub hQ_bwd_cont hQ_here_cont, boxInt4_sub hQ_fwd_cont hQ_here_cont]
    ring
  rw [hsplit_box, mul_add]
  have hoverlap :
      -4 * Real.exp r * boxInt4 ((N : ℝ) + 1) (fun z => dF z ^ 2) ≤
        (1 / 2 : ℝ) * boxInt4 (N : ℝ) (fun z => Q_fwd z - Q_here z) := by
    have hpt_ov : ∀ z : Pt4,
        (-4 * Real.exp r) * (F (shiftPt4 z i 1) - F z) ^ 2 ≤
          (1 / 2 : ℝ) * (Q_fwd z - Q_here z) := fun z => by
      let α : ℝ := Real.sqrt (a z)
      let β : ℝ := Real.sqrt (a (shiftPt4 z i 1))
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (ha_pos z)
      have hβ_pos : 0 < β := Real.sqrt_pos.mpr (ha_pos (shiftPt4 z i 1))
      have hα2 : α ^ 2 = a z := Real.sq_sqrt (le_of_lt (ha_pos z))
      have hβ2 : β ^ 2 = a (shiftPt4 z i 1) := Real.sq_sqrt (le_of_lt (ha_pos _))
      have hα4 : α ^ 4 = smoothedU2 U r z + ε ^ 2 := by
        calc α ^ 4 = (α ^ 2) ^ 2 := by ring
          _ = smoothedU2 U r z + ε ^ 2 := by rw [hα2]; exact regRMS_sq hr ε z
      have hβ4 : β ^ 4 = smoothedU2 U r (shiftPt4 z i 1) + ε ^ 2 := by
        calc β ^ 4 = (β ^ 2) ^ 2 := by ring
          _ = smoothedU2 U r (shiftPt4 z i 1) + ε ^ 2 := by rw [hβ2]; exact regRMS_sq hr ε _
      have h1 : β ^ 4 ≤ Real.exp r * α ^ 4 := by
        rw [hβ4, hα4]
        have hu := smoothedU2_shift_le hstat.1 hr z i (s := 1) (by norm_num)
        have hε2 : ε ^ 2 ≤ Real.exp r * ε ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg ε) (Real.one_le_exp (le_of_lt hr))
        linarith only [hu, hε2]
      have h2 : α ^ 4 ≤ Real.exp r * β ^ 4 := by
        rw [hα4, hβ4]
        have hback : shiftPt4 (shiftPt4 z i 1) i (-1) = z := by
          ext k; by_cases hk : k = i
          · subst hk; simp [shiftPt4]
          · simp [shiftPt4, Function.update_of_ne hk]
        have hu := smoothedU2_shift_le hstat.1 hr (shiftPt4 z i 1) i (s := -1) (by norm_num)
        rw [hback] at hu
        have hε2 : ε ^ 2 ≤ Real.exp r * ε ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg ε) (Real.one_le_exp (le_of_lt hr))
        linarith only [hu, hε2]
      have hcancel := inv_rms_diff_cancel_ge hα_pos hβ_pos (Real.one_le_exp (le_of_lt hr)) h1 h2
      have hF_diff : β - α = F (shiftPt4 z i 1) - F z := by
        dsimp only [F, α, β]; ring
      have hQ_eq : (1 / 2 : ℝ) * (1 / β ^ 2 - 1 / α ^ 2) * (β ^ 4 - α ^ 4) =
          (1 / 2 : ℝ) * (Q_fwd z - Q_here z) := by
        rw [hβ2, hα2, hβ4, hα4]
        dsimp only [Q_fwd, Q_here]; ring
      rw [hF_diff, hQ_eq] at hcancel
      linarith only [hcancel]
    have hc_ov_l : Continuous (fun z : Pt4 => (-4 * Real.exp r) * (F (shiftPt4 z i 1) - F z) ^ 2) :=
      continuous_const.mul (((cont_comp hF_cont (continuous_shiftPt4 i 1)).sub hF_cont).pow 2)
    have hc_ov_r : Continuous (fun z : Pt4 => (1 / 2 : ℝ) * (Q_fwd z - Q_here z)) :=
      continuous_const.mul (hQ_fwd_cont.sub hQ_here_cont)
    have hmono := boxInt4_mono hN_nn hc_ov_l hc_ov_r hpt_ov
    rw [boxInt4_const_mul, boxInt4_const_mul] at hmono
    have hshift_le := boxInt4_unit_shift_diff_sq_le hN_nn i hF_cont hdF_cont hdF_deriv
    have hm := mul_le_mul_of_nonneg_left hshift_le (by positivity : 0 ≤ 4 * Real.exp r)
    linarith only [hmono, hm]
  have hslab :
      -((1 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
          boxInt4 ((N : ℝ) - 1) (smoothedU2 U r))) ≤
      (1 / 2 : ℝ) *
        (boxInt4 (N : ℝ) (fun z =>
          (smoothedU2 U r z - smoothedU2 U r (shiftPt4 z i (-1))) / a z) -
          boxInt4 (N : ℝ) Q_fwd) := by
    rw [boxInt4_move_coord_inner hQ_bwd_cont i,
        boxInt4_move_coord_inner hQ_fwd_cont i]
    have hcont_Qins : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        Q_fwd (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1)) :=
      cont_comp hQ_fwd_cont (continuous_insCoord4_tuple i)
    have h1d_diff : ∀ y₀ y₁ y₂ : ℝ,
        (∫ t in (-(N : ℝ))..(N : ℝ),
          (smoothedU2 U r (insCoord4 i t y₀ y₁ y₂) -
            smoothedU2 U r (shiftPt4 (insCoord4 i t y₀ y₁ y₂) i (-1))) /
            a (insCoord4 i t y₀ y₁ y₂)) -
        (∫ t in (-(N : ℝ))..(N : ℝ), Q_fwd (insCoord4 i t y₀ y₁ y₂)) =
        (∫ u in (-(N : ℝ) - 1)..(-(N : ℝ)), Q_fwd (insCoord4 i u y₀ y₁ y₂)) -
          (∫ u in ((N : ℝ) - 1)..(N : ℝ), Q_fwd (insCoord4 i u y₀ y₁ y₂)) := fun y₀ y₁ y₂ => by
      have hrew : ∀ u : ℝ,
          Q_fwd (insCoord4 i (u - 1) y₀ y₁ y₂) =
            (smoothedU2 U r (insCoord4 i u y₀ y₁ y₂) -
              smoothedU2 U r (shiftPt4 (insCoord4 i u y₀ y₁ y₂) i (-1))) /
              a (insCoord4 i u y₀ y₁ y₂) := fun u => by
        dsimp only [Q_fwd]
        rw [shiftPt4_insCoord4_self, shiftPt4_insCoord4_self]
        simp [sub_eq_add_neg]
      have hchg := intervalIntegral.integral_comp_sub_right
        (fun u => Q_fwd (insCoord4 i u y₀ y₁ y₂)) 1 (a := -(N : ℝ)) (b := (N : ℝ))
      simp_rw [hrew] at hchg
      rw [hchg]
      have hc_u : Continuous (fun u : ℝ => Q_fwd (insCoord4 i u y₀ y₁ y₂)) :=
        cont_comp hQ_fwd_cont (continuous_insCoord4_1d i y₀ y₁ y₂)
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hc_u.intervalIntegrable (-(N : ℝ) - 1) (-(N : ℝ)))
        (hc_u.intervalIntegrable (-(N : ℝ)) ((N : ℝ) - 1))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hc_u.intervalIntegrable (-(N : ℝ)) ((N : ℝ) - 1))
        (hc_u.intervalIntegrable ((N : ℝ) - 1) (N : ℝ))
      rw [← h1, ← h2]; ring
    have hcont_Uins : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        smoothedU2 U r (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1)) :=
      cont_comp (continuous_smoothedU2 hstat.1 hr) (continuous_insCoord4_tuple i)
    have h1d_ge : ∀ y₀ y₁ y₂ : ℝ,
        -(2 / ε) *
          ((∫ u in (-((N : ℝ) + 1))..(-((N : ℝ) - 1)),
              smoothedU2 U r (insCoord4 i u y₀ y₁ y₂)) +
            (∫ u in ((N : ℝ) - 1)..((N : ℝ) + 1),
              smoothedU2 U r (insCoord4 i u y₀ y₁ y₂))) ≤
        (∫ t in (-(N : ℝ))..(N : ℝ),
          (smoothedU2 U r (insCoord4 i t y₀ y₁ y₂) -
            smoothedU2 U r (shiftPt4 (insCoord4 i t y₀ y₁ y₂) i (-1))) /
            a (insCoord4 i t y₀ y₁ y₂)) -
        (∫ t in (-(N : ℝ))..(N : ℝ), Q_fwd (insCoord4 i t y₀ y₁ y₂)) := fun y₀ y₁ y₂ => by
      rw [h1d_diff y₀ y₁ y₂]
      have hc_Q : Continuous (fun u : ℝ => Q_fwd (insCoord4 i u y₀ y₁ y₂)) :=
        cont_comp hQ_fwd_cont (continuous_insCoord4_1d i y₀ y₁ y₂)
      have hc_U : Continuous (fun u : ℝ => smoothedU2 U r (insCoord4 i u y₀ y₁ y₂)) :=
        cont_comp (continuous_smoothedU2 hstat.1 hr) (continuous_insCoord4_1d i y₀ y₁ y₂)
      have hc_U1 : Continuous (fun u : ℝ => smoothedU2 U r (insCoord4 i (u + 1) y₀ y₁ y₂)) :=
        cont_congr (hc_U.comp (continuous_id.add continuous_const)) (fun _ => rfl)
      have hc_Usum : Continuous (fun u : ℝ =>
          (1 / ε) * (smoothedU2 U r (insCoord4 i (u + 1) y₀ y₁ y₂) +
            smoothedU2 U r (insCoord4 i u y₀ y₁ y₂))) :=
        continuous_const.mul (hc_U1.add hc_U)
      have hQ_abs : ∀ u : ℝ, |Q_fwd (insCoord4 i u y₀ y₁ y₂)| ≤
          (1 / ε) * (smoothedU2 U r (insCoord4 i (u + 1) y₀ y₁ y₂) +
            smoothedU2 U r (insCoord4 i u y₀ y₁ y₂)) := fun u => by
        dsimp only [Q_fwd]
        rw [shiftPt4_insCoord4_self, abs_div, abs_of_pos (ha_pos _), one_div_mul_eq_div]
        have hnum : |smoothedU2 U r (insCoord4 i (u + 1) y₀ y₁ y₂) -
            smoothedU2 U r (insCoord4 i u y₀ y₁ y₂)| ≤
            smoothedU2 U r (insCoord4 i (u + 1) y₀ y₁ y₂) +
              smoothedU2 U r (insCoord4 i u y₀ y₁ y₂) := by
          rw [abs_le]; constructor <;>
            linarith [smoothedU2_nonneg (U := U) hr (insCoord4 i (u + 1) y₀ y₁ y₂),
                      smoothedU2_nonneg (U := U) hr (insCoord4 i u y₀ y₁ y₂)]
        exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt (ha_pos _)))
          (div_le_div_of_nonneg_left
            (add_nonneg (smoothedU2_nonneg hr _) (smoothedU2_nonneg hr _)) hε (ha_ge _))
      have hsub_in : ∀ {c d p q : ℝ}, p ≤ c → c ≤ d → d ≤ q →
          (∫ v in c..d, smoothedU2 U r (insCoord4 i v y₀ y₁ y₂)) ≤
            ∫ v in p..q, smoothedU2 U r (insCoord4 i v y₀ y₁ y₂) :=
        fun {c d p q} hpc _ hdq => by
          rw [← intervalIntegral.integral_add_adjacent_intervals
                (hc_U.intervalIntegrable p c) (hc_U.intervalIntegrable c q),
              ← intervalIntegral.integral_add_adjacent_intervals
                (hc_U.intervalIntegrable c d) (hc_U.intervalIntegrable d q)]
          have h1 : 0 ≤ ∫ v in p..c, smoothedU2 U r (insCoord4 i v y₀ y₁ y₂) :=
            integral_nonneg hpc fun _ _ => smoothedU2_nonneg hr _
          have h2 : 0 ≤ ∫ v in d..q, smoothedU2 U r (insCoord4 i v y₀ y₁ y₂) :=
            integral_nonneg hdq fun _ _ => smoothedU2_nonneg hr _
          linarith only [h1, h2]
      have hleft :
          |∫ u in (-(N : ℝ) - 1)..(-(N : ℝ)), Q_fwd (insCoord4 i u y₀ y₁ y₂)| ≤
            (2 / ε) * ∫ u in (-((N : ℝ) + 1))..(-((N : ℝ) - 1)),
              smoothedU2 U r (insCoord4 i u y₀ y₁ y₂) := by
        refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by linarith)) ?_
        refine le_trans (integral_mono_on (by linarith)
          (hc_Q.abs.intervalIntegrable _ _)
          (hc_Usum.intervalIntegrable _ _)
          fun u _ => hQ_abs u) ?_
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add
              (hc_U1.intervalIntegrable _ _)
              (hc_U.intervalIntegrable _ _),
            intervalIntegral.integral_comp_add_right
              (fun v => smoothedU2 U r (insCoord4 i v y₀ y₁ y₂)) 1]
        have hs1 := hsub_in (c := -(N : ℝ) - 1 + 1) (d := -(N : ℝ) + 1)
          (p := -((N : ℝ) + 1)) (q := -((N : ℝ) - 1))
          (by linarith) (by linarith) (by linarith)
        have hs2 := hsub_in (c := -(N : ℝ) - 1) (d := -(N : ℝ))
          (p := -((N : ℝ) + 1)) (q := -((N : ℝ) - 1))
          (by linarith) (by linarith) (by linarith)
        have hm := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity : 0 ≤ 1 / ε)
        exact le_trans hm (le_of_eq (by ring))
      have hright :
          |∫ u in ((N : ℝ) - 1)..(N : ℝ), Q_fwd (insCoord4 i u y₀ y₁ y₂)| ≤
            (2 / ε) * ∫ u in ((N : ℝ) - 1)..((N : ℝ) + 1),
              smoothedU2 U r (insCoord4 i u y₀ y₁ y₂) := by
        refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by linarith)) ?_
        refine le_trans (integral_mono_on (by linarith)
          (hc_Q.abs.intervalIntegrable _ _)
          (hc_Usum.intervalIntegrable _ _)
          fun u _ => hQ_abs u) ?_
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add
              (hc_U1.intervalIntegrable _ _)
              (hc_U.intervalIntegrable _ _),
            intervalIntegral.integral_comp_add_right
              (fun v => smoothedU2 U r (insCoord4 i v y₀ y₁ y₂)) 1]
        have hs1 := hsub_in (c := (N : ℝ) - 1 + 1) (d := (N : ℝ) + 1)
          (p := (N : ℝ) - 1) (q := (N : ℝ) + 1)
          (by linarith) (by linarith) (by linarith)
        have hs2 := hsub_in (c := (N : ℝ) - 1) (d := (N : ℝ))
          (p := (N : ℝ) - 1) (q := (N : ℝ) + 1)
          (by linarith) (by linarith) (by linarith)
        have hm := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity : 0 ≤ 1 / ε)
        exact le_trans hm (le_of_eq (by ring))
      have hl1 := neg_abs_le (∫ u in (-(N : ℝ) - 1)..(-(N : ℝ)), Q_fwd (insCoord4 i u y₀ y₁ y₂))
      have hr1 := le_abs_self (∫ u in ((N : ℝ) - 1)..(N : ℝ), Q_fwd (insCoord4 i u y₀ y₁ y₂))
      linarith only [hl1, hr1, hleft, hright]
    let slab1D (y₀ y₁ y₂ : ℝ) : ℝ :=
      (∫ u in (-((N : ℝ) + 1))..(-((N : ℝ) - 1)),
          smoothedU2 U r (insCoord4 i u y₀ y₁ y₂)) +
        (∫ u in ((N : ℝ) - 1)..((N : ℝ) + 1),
          smoothedU2 U r (insCoord4 i u y₀ y₁ y₂))
    have hslab_nn : ∀ y₀ y₁ y₂, 0 ≤ slab1D y₀ y₁ y₂ := fun _ _ _ =>
      add_nonneg (integral_nonneg (by linarith) fun _ _ => smoothedU2_nonneg hr _)
        (integral_nonneg (by linarith) fun _ _ => smoothedU2_nonneg hr _)
    have hc_uncurry : Continuous (Function.uncurry fun (p : ℝ × ℝ × ℝ) (u : ℝ) =>
        smoothedU2 U r (insCoord4 i u p.1 p.2.1 p.2.2)) := by
      have heq : (Function.uncurry fun (p : ℝ × ℝ × ℝ) (u : ℝ) =>
          smoothedU2 U r (insCoord4 i u p.1 p.2.1 p.2.2)) =
          fun q : (ℝ × ℝ × ℝ) × ℝ =>
            smoothedU2 U r (insCoord4 i q.2 q.1.1 q.1.2.1 q.1.2.2) := by funext q; rfl
      rw [heq]
      exact cont_congr (hcont_Uins.comp (by fun_prop : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ =>
        (q.1.1, q.1.2.1, q.1.2.2, q.2))) (fun _ => rfl)
    have hc_slab3 : Continuous (fun p : ℝ × ℝ × ℝ => slab1D p.1 p.2.1 p.2.2) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ × ℝ) (u : ℝ) => smoothedU2 U r (insCoord4 i u p.1 p.2.1 p.2.2))
        hc_uncurry (-((N : ℝ) + 1)) (-((N : ℝ) - 1))).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ × ℝ) (u : ℝ) => smoothedU2 U r (insCoord4 i u p.1 p.2.1 p.2.2))
        hc_uncurry ((N : ℝ) - 1) ((N : ℝ) + 1))
    have hcont_bwd4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
        (smoothedU2 U r (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1) -
          smoothedU2 U r (shiftPt4 (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1) i (-1))) /
          a (insCoord4 i p.2.2.2 p.1 p.2.1 p.2.2.1)) :=
      cont_comp hQ_bwd_cont (continuous_insCoord4_tuple i)
    have hb3 := continuous_int_last (A := (N : ℝ)) hcont_bwd4
    have hf3 := continuous_int_last (A := (N : ℝ)) hcont_Qins
    have hsub3 :
        (∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ), ∫ y₂ in (-(N : ℝ))..(N : ℝ),
          ∫ t in (-(N : ℝ))..(N : ℝ),
            (smoothedU2 U r (insCoord4 i t y₀ y₁ y₂) -
              smoothedU2 U r (shiftPt4 (insCoord4 i t y₀ y₁ y₂) i (-1))) /
              a (insCoord4 i t y₀ y₁ y₂)) -
        (∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ), ∫ y₂ in (-(N : ℝ))..(N : ℝ),
          ∫ t in (-(N : ℝ))..(N : ℝ), Q_fwd (insCoord4 i t y₀ y₁ y₂)) =
        ∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ), ∫ y₂ in (-(N : ℝ))..(N : ℝ),
          ((∫ t in (-(N : ℝ))..(N : ℝ),
            (smoothedU2 U r (insCoord4 i t y₀ y₁ y₂) -
              smoothedU2 U r (shiftPt4 (insCoord4 i t y₀ y₁ y₂) i (-1))) /
              a (insCoord4 i t y₀ y₁ y₂)) -
          (∫ t in (-(N : ℝ))..(N : ℝ), Q_fwd (insCoord4 i t y₀ y₁ y₂))) := by
      rw [← intervalIntegral.integral_sub
        ((continuous_int_last1 (A := (N : ℝ)) (continuous_int_last2 (A := (N : ℝ)) hb3)).intervalIntegrable _ _)
        ((continuous_int_last1 (A := (N : ℝ)) (continuous_int_last2 (A := (N : ℝ)) hf3)).intervalIntegrable _ _)]
      refine integral_congr fun y₀ _ => ?_
      rw [← intervalIntegral.integral_sub
        ((cont_comp (continuous_int_last2 (A := (N : ℝ)) hb3)
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)
        ((cont_comp (continuous_int_last2 (A := (N : ℝ)) hf3)
          (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))).intervalIntegrable _ _)]
      refine integral_congr fun y₁ _ => ?_
      exact (intervalIntegral.integral_sub
        ((cont_comp hb3 (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))).intervalIntegrable _ _)
        ((cont_comp hf3 (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))).intervalIntegrable _ _)).symm
    rw [hsub3]
    have hmono3 :
        -(2 / ε) *
          (∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ),
            ∫ y₂ in (-(N : ℝ))..(N : ℝ), slab1D y₀ y₁ y₂) ≤
        ∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ), ∫ y₂ in (-(N : ℝ))..(N : ℝ),
          ((∫ t in (-(N : ℝ))..(N : ℝ),
            (smoothedU2 U r (insCoord4 i t y₀ y₁ y₂) -
              smoothedU2 U r (shiftPt4 (insCoord4 i t y₀ y₁ y₂) i (-1))) /
              a (insCoord4 i t y₀ y₁ y₂)) -
          (∫ t in (-(N : ℝ))..(N : ℝ), Q_fwd (insCoord4 i t y₀ y₁ y₂))) := by
      have hd3 : Continuous (fun p : ℝ × ℝ × ℝ =>
          (∫ t in (-(N : ℝ))..(N : ℝ),
            (smoothedU2 U r (insCoord4 i t p.1 p.2.1 p.2.2) -
              smoothedU2 U r (shiftPt4 (insCoord4 i t p.1 p.2.1 p.2.2) i (-1))) /
              a (insCoord4 i t p.1 p.2.1 p.2.2)) -
          (∫ t in (-(N : ℝ))..(N : ℝ), Q_fwd (insCoord4 i t p.1 p.2.1 p.2.2))) := hb3.sub hf3
      have hc_l3 : Continuous (fun p : ℝ × ℝ × ℝ => -(2 / ε) * slab1D p.1 p.2.1 p.2.2) :=
        continuous_const.mul hc_slab3
      have hint :
          (∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ),
            ∫ y₂ in (-(N : ℝ))..(N : ℝ), -(2 / ε) * slab1D y₀ y₁ y₂) ≤
          ∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ), ∫ y₂ in (-(N : ℝ))..(N : ℝ),
            ((∫ t in (-(N : ℝ))..(N : ℝ),
              (smoothedU2 U r (insCoord4 i t y₀ y₁ y₂) -
                smoothedU2 U r (shiftPt4 (insCoord4 i t y₀ y₁ y₂) i (-1))) /
                a (insCoord4 i t y₀ y₁ y₂)) -
            (∫ t in (-(N : ℝ))..(N : ℝ), Q_fwd (insCoord4 i t y₀ y₁ y₂))) :=
        integral_mono_on (by linarith)
          ((continuous_int_last1 (A := (N : ℝ)) (continuous_int_last2 (A := (N : ℝ)) hc_l3)).intervalIntegrable _ _)
          ((continuous_int_last1 (A := (N : ℝ)) (continuous_int_last2 (A := (N : ℝ)) hd3)).intervalIntegrable _ _)
          fun y₀ _ => integral_mono_on (by linarith)
            ((cont_congr ((continuous_int_last2 (A := (N : ℝ)) hc_l3).comp
              (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))) (fun _ => rfl)).intervalIntegrable _ _)
            ((cont_congr ((continuous_int_last2 (A := (N : ℝ)) hd3).comp
              (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))) (fun _ => rfl)).intervalIntegrable _ _)
            fun y₁ _ => integral_mono_on (by linarith)
              ((cont_congr (hc_l3.comp
                (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))) (fun _ => rfl)).intervalIntegrable _ _)
              ((cont_congr (hd3.comp
                (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))) (fun _ => rfl)).intervalIntegrable _ _)
              fun y₂ _ => h1d_ge y₀ y₁ y₂
      simpa only [intervalIntegral.integral_const_mul] using hint
    have hint_sub : ∀ {g : ℝ → ℝ}, Continuous g → (∀ v, 0 ≤ g v) →
        (∫ v in (-(N : ℝ))..(N : ℝ), g v) ≤ ∫ v in (-((N : ℝ) + 1))..((N : ℝ) + 1), g v :=
      fun {g} hg_c hg_nn => by
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hg_c.intervalIntegrable (-((N : ℝ) + 1)) (-(N : ℝ)))
              (hg_c.intervalIntegrable (-(N : ℝ)) ((N : ℝ) + 1)),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hg_c.intervalIntegrable (-(N : ℝ)) (N : ℝ))
              (hg_c.intervalIntegrable (N : ℝ) ((N : ℝ) + 1))]
        have h1 : 0 ≤ ∫ v in (-((N : ℝ) + 1))..(-(N : ℝ)), g v :=
          integral_nonneg (by linarith) fun _ _ => hg_nn _
        have h2 : 0 ≤ ∫ v in (N : ℝ)..((N : ℝ) + 1), g v :=
          integral_nonneg (by linarith) fun _ _ => hg_nn _
        linarith only [h1, h2]
    have hslab_enlarge :
        (∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ),
          ∫ y₂ in (-(N : ℝ))..(N : ℝ), slab1D y₀ y₁ y₂) ≤
        ∫ y₀ in (-((N : ℝ) + 1))..((N : ℝ) + 1), ∫ y₁ in (-((N : ℝ) + 1))..((N : ℝ) + 1),
          ∫ y₂ in (-((N : ℝ) + 1))..((N : ℝ) + 1), slab1D y₀ y₁ y₂ := by
      have h2_nn : ∀ y₀ y₁, 0 ≤ ∫ y₂ in (-((N : ℝ) + 1))..((N : ℝ) + 1), slab1D y₀ y₁ y₂ :=
        fun _ _ => integral_nonneg (by linarith) fun y₂ _ => hslab_nn _ _ y₂
      have h1_nn : ∀ y₀, 0 ≤ ∫ y₁ in (-((N : ℝ) + 1))..((N : ℝ) + 1),
          ∫ y₂ in (-((N : ℝ) + 1))..((N : ℝ) + 1), slab1D y₀ y₁ y₂ :=
        fun _ => integral_nonneg (by linarith) fun y₁ _ => h2_nn _ y₁
      exact le_trans (integral_mono_on (by linarith)
        ((continuous_int_last1 (A := (N : ℝ)) (continuous_int_last2 (A := (N : ℝ)) hc_slab3)).intervalIntegrable _ _)
        ((continuous_int_last1 (A := (N : ℝ) + 1) (continuous_int_last2 (A := (N : ℝ) + 1) hc_slab3)).intervalIntegrable _ _)
        fun y₀ _ => le_trans (integral_mono_on (by linarith)
          ((cont_congr ((continuous_int_last2 (A := (N : ℝ)) hc_slab3).comp
            (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))) (fun _ => rfl)).intervalIntegrable _ _)
          ((cont_congr ((continuous_int_last2 (A := (N : ℝ) + 1) hc_slab3).comp
            (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))) (fun _ => rfl)).intervalIntegrable _ _)
          fun y₁ _ => hint_sub (cont_congr (hc_slab3.comp
            (by fun_prop : Continuous fun y₂ : ℝ => (y₀, y₁, y₂))) (fun _ => rfl))
            (hslab_nn y₀ y₁))
          (hint_sub (cont_congr ((continuous_int_last2 (A := (N : ℝ) + 1) hc_slab3).comp
            (by fun_prop : Continuous fun y₁ : ℝ => (y₀, y₁))) (fun _ => rfl))
            (h2_nn y₀)))
        (hint_sub (continuous_int_last1 (A := (N : ℝ) + 1)
          (continuous_int_last2 (A := (N : ℝ) + 1) hc_slab3)) h1_nn)
    have hslab_box := slab_integral_le_boxInt4_sub hNm1_nn
      (by linarith : (N : ℝ) - 1 ≤ (N : ℝ) + 1) i
      (continuous_smoothedU2 hstat.1 hr) (smoothedU2_nonneg hr)
    have htot_slab := le_trans hslab_enlarge hslab_box
    have hm1 := mul_le_mul_of_nonneg_left htot_slab (by positivity : 0 ≤ 1 / ε)
    have hm2 := mul_le_mul_of_nonneg_left hmono3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrew : (1 / 2 : ℝ) * (-(2 / ε) *
        (∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ),
          ∫ y₂ in (-(N : ℝ))..(N : ℝ), slab1D y₀ y₁ y₂)) =
        -(1 / ε) *
          (∫ y₀ in (-(N : ℝ))..(N : ℝ), ∫ y₁ in (-(N : ℝ))..(N : ℝ),
            ∫ y₂ in (-(N : ℝ))..(N : ℝ), slab1D y₀ y₁ y₂) := by ring
    linarith only [hm1, hm2, hrew]
  linarith only [hoverlap, hslab]

/-- **Parametric All-Chirality Stationary Action Lower Bound via Inverse-RMS Weitzenböck Test**:
Whenever `0 < r`, `0 < δ < 1`, and `0 < (1 - η_r) / K_r - e^r`, every non-pure-gauge stationary
`SU(2)` configuration `U` on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ δ` satisfies
`((1 - η_r) / K_r - e^r) * (16 √6 π / 3) ≤ L_r * √(2 * wilsonDefectActionZ4 U)`. -/
theorem inverse_rms_parametric_action_bound {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) (hnp : ¬ IsPureGaugeZ4 U)
    {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ_lt : δ < 1)
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) :
    let M := Real.sqrt (2 * δ)
    let a_M := Real.sqrt ((2 + M) / 3) + δ / (1 - δ)
    let K_r := Real.exp r * (Real.exp r * a_M + r / 2) ^ 2
    let L_r := (8 / Real.sqrt 6) * Real.exp r + Real.sqrt 6 * (1 + Real.exp r) * M
    let C_var := Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2
    let η_r := (3 / 2 : ℝ) * (Real.sqrt 6 * M) * C_var * Real.exp r * L_r
    0 < (1 - η_r) / K_r - Real.exp r →
      ((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) ≤
        L_r * Real.sqrt (2 * wilsonDefectActionZ4 U) := by
  intro M a_M K_r L_r C_var η_r hcoef_pos
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hKr_pos : 0 < K_r := by dsimp only [K_r, a_M, M]; positivity
  have hLr_pos : 0 < L_r := by dsimp only [L_r, M]; positivity
  have h1_sub_η_pos : 0 < 1 - η_r := by
    have h1 : Real.exp r < (1 - η_r) / K_r := sub_pos.mp hcoef_pos
    have h2 : 0 < (1 - η_r) / K_r := lt_trans (Real.exp_pos r) h1
    exact (div_pos_iff_of_pos_right hKr_pos).mp h2
  let S : ℝ := wilsonDefectActionZ4 U
  have hS_pos : 0 < S := by
    have hnn : 0 ≤ S := tsum_nonneg fun p => plaquetteDefectZ4_nonneg (by decide) U p
    refine lt_of_le_of_ne hnn fun h0 => hnp ?_
    rw [isPureGaugeZ4_iff_plaquetteDefectZ4_eq_zero (by decide)]
    intro p
    have hle := Summable.le_tsum hstat.1 p fun q _ => plaquetteDefectZ4_nonneg (by decide) U q
    have hnn_p := plaquetteDefectZ4_nonneg (by decide) U p
    change plaquetteDefectZ4 U p ≤ S at hle
    linarith only [hle, hnn_p, h0]
  -- Step 1: Fix `ε > 0` and `R₁ > 0`, establish the Aubin–Talenti + inverse-RMS bound at `(R₁, ε)`:
  have hstep_R1_eps : ∀ {R₁ ε : ℝ}, 0 < R₁ → 0 < ε →
      ((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) *
        Real.sqrt (boxInt4 R₁ (fun z => (Real.sqrt (regRMS U r ε z) - Real.sqrt ε) ^ 4)) ≤
      L_r * (2 * S) := by
    intro R₁ ε hR₁ hε
    let a (z : Pt4) : ℝ := regRMS U r ε z
    let F (z : Pt4) : ℝ := Real.sqrt (a z) - Real.sqrt ε
    let dF (l : Fin 4) (z : Pt4) : ℝ := regRMSDeriv U r ε l z / (2 * Real.sqrt (a z))
    have ha_cont : Continuous a := continuous_regRMS hstat.1 hr ε
    have ha_pos : ∀ z, 0 < a z := fun z => regRMS_pos hr hε z
    have ha_ge : ∀ z, ε ≤ a z := fun z => regRMS_ge (U := U) hr (le_of_lt hε) z
    have hF_cont : Continuous F := (cont_comp Real.continuous_sqrt ha_cont).sub continuous_const
    have hF_nn : ∀ z, 0 ≤ F z := fun z => sub_nonneg.mpr (Real.sqrt_le_sqrt (ha_ge z))
    have hdF_cont : ∀ l, Continuous (dF l) := fun l =>
      (continuous_regRMSDeriv hstat hδ hδ_lt hr hε l).div
        (continuous_const.mul (cont_comp Real.continuous_sqrt ha_cont))
        fun z => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (ha_pos z)))
    have hdF_deriv : ∀ (l : Fin 4) (y₀ y₁ y₂ t : ℝ),
        HasDerivAt (fun s => F (insCoord4 l s y₀ y₁ y₂))
          (dF l (insCoord4 l t y₀ y₁ y₂)) t := fun l y₀ y₁ y₂ t => by
      dsimp only [F, dF, a]
      have hd := (hasDerivAt_regRMS_axis hstat hδ hδ_lt hr hε l y₀ y₁ y₂ t).sqrt
        (ne_of_gt (ha_pos _))
      simpa using hd.sub_const (Real.sqrt ε)
    have hF2_le : ∀ z : Pt4, F z ^ 2 ≤ smoothedU2 U r z / (2 * ε) := fun z => by
      have hrt_le : Real.sqrt ε ≤ Real.sqrt (a z) := Real.sqrt_le_sqrt (ha_ge z)
      have hm1 : ε ≤ Real.sqrt (a z) * Real.sqrt ε := by
        have h := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg ε)
        rwa [Real.mul_self_sqrt (le_of_lt hε)] at h
      have h1 : F z ^ 2 ≤ a z - ε := by
        dsimp only [F]
        rw [sub_sq, Real.sq_sqrt (le_of_lt (ha_pos z)), Real.sq_sqrt (le_of_lt hε)]
        linarith only [hm1]
      have h2 : (a z - ε) * (2 * ε) ≤ smoothedU2 U r z := by
        have hge : 2 * ε ≤ a z + ε := by linarith [ha_ge z]
        have hm := mul_le_mul_of_nonneg_left hge (by linarith [ha_ge z] : 0 ≤ a z - ε)
        have hsq : (a z - ε) * (a z + ε) = smoothedU2 U r z := by
          have hr1 : (a z - ε) * (a z + ε) = a z ^ 2 - ε ^ 2 := by ring
          rw [hr1]; dsimp only [a]; rw [regRMS_sq hr ε z]; ring
        linarith only [hm, hsq]
      rw [le_div_iff₀ (by positivity : 0 < 2 * ε)]
      exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
    -- Pointwise `4 * ∑ l, dF l z ^ 2 ≤ K_r * (smoothedSiteD U r z / a z)`:
    have hdF_pt_le : ∀ z : Pt4,
        4 * (∑ l : Fin 4, dF l z ^ 2) ≤ K_r * (smoothedSiteD U r z / a z) := fun z => by
      have heq : 4 * (∑ l : Fin 4, dF l z ^ 2) =
          (∑ l : Fin 4, regRMSDeriv U r ε l z ^ 2) / a z := by
        dsimp only [dF]
        have hne : a z ≠ 0 := ne_of_gt (ha_pos z)
        have hl : ∀ l : Fin 4,
            4 * (regRMSDeriv U r ε l z / (2 * Real.sqrt (a z))) ^ 2 =
              regRMSDeriv U r ε l z ^ 2 / a z := fun l => by
          rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt (ha_pos z))]
          field_simp [hne]; ring
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => hl l
      rw [heq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (sum_regRMSDeriv_sq_pt_le hstat hδ hδ_lt hr hε z)
        (le_of_lt (ha_pos z))
    let G_box (A : ℝ) : ℝ := 4 * boxInt4 A (fun z => ∑ l : Fin 4, dF l z ^ 2)
    have hG_box_ub : ∀ {A : ℝ}, 0 ≤ A → G_box A ≤ (K_r / ε) * ∑' x : SiteZ4, siteD U x :=
      fun {A} hA => by
        dsimp only [G_box]
        rw [← boxInt4_const_mul]
        have hpt : ∀ z : Pt4,
            4 * (∑ l : Fin 4, dF l z ^ 2) ≤ (K_r / ε) * smoothedSiteD U r z := fun z => by
          refine le_trans (hdF_pt_le z) ?_
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (smoothedSiteD_nonneg hr z) hε (ha_ge z))
            (le_of_lt hKr_pos)
        have hc_4dF : Continuous (fun z : Pt4 => 4 * ∑ l : Fin 4, dF l z ^ 2) :=
          continuous_const.mul (continuous_finsetSum Finset.univ fun l _ => (hdF_cont l).pow 2)
        have hc_Ksd : Continuous (fun z : Pt4 => (K_r / ε) * smoothedSiteD U r z) :=
          continuous_const.mul (continuous_smoothedSiteD hstat hδ hr)
        refine le_trans (boxInt4_mono hA hc_4dF hc_Ksd hpt) ?_
        rw [boxInt4_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold smoothedSiteD
        rw [boxInt4_tsum (f := fun x z => laplaceBox4D r x z * siteD U x) hA
          (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
          (summable_siteD hstat hδ)
          fun x z => by
            rw [abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
                abs_of_nonneg (siteD_nonneg U x)]
            exact mul_le_of_le_one_left (siteD_nonneg U x) (laplaceBox4D_le_one hr x z)]
        exact Summable.tsum_le_tsum
          (fun x => by
            have hr1 : (fun z => laplaceBox4D r x z * siteD U x) =
                fun z => siteD U x * laplaceBox4D r x z := by funext z; ring
            rw [hr1, boxInt4_const_mul]
            exact mul_le_of_le_one_right (siteD_nonneg U x) (boxInt4_laplaceBox4D_le_one hr hA x))
          (hasSum_boxInt4 (f := fun x z => laplaceBox4D r x z * siteD U x) hA
            (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
            (summable_siteD hstat hδ)
            fun x z => by
              rw [abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
                  abs_of_nonneg (siteD_nonneg U x)]
              exact mul_le_of_le_one_left (siteD_nonneg U x) (laplaceBox4D_le_one hr x z)).summable
          (summable_siteD hstat hδ)
    -- Monotone sequence `G_seq N := G_box N` and its supremum `G_inf`:
    let G_seq (N : ℕ) : ℝ := G_box (N : ℝ)
    have hG_mono : Monotone G_seq := fun m n hmn => by
      dsimp only [G_seq, G_box]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact boxInt4_mono_radius (Nat.cast_nonneg m) (by exact_mod_cast hmn)
        (continuous_finsetSum Finset.univ fun l _ => (hdF_cont l).pow 2)
        fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hG_bdd : BddAbove (Set.range G_seq) :=
      ⟨(K_r / ε) * ∑' x : SiteZ4, siteD U x, by
        rintro _ ⟨N, rfl⟩; exact hG_box_ub (Nat.cast_nonneg N)⟩
    let G_inf : ℝ := ⨆ N : ℕ, G_seq N
    have hG_tendsto : Tendsto G_seq atTop (𝓝 G_inf) := tendsto_atTop_ciSup hG_mono hG_bdd
    have hG_box_le_inf : ∀ {A : ℝ}, 0 ≤ A → G_box A ≤ G_inf := fun {A} hA => by
      obtain ⟨N, hN⟩ := exists_nat_ge A
      have h1 : G_box A ≤ G_seq N := by
        dsimp only [G_seq, G_box]
        exact mul_le_mul_of_nonneg_left
          (boxInt4_mono_radius hA hN
            (continuous_finsetSum Finset.univ fun l _ => (hdF_cont l).pow 2)
            fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by norm_num)
      exact le_trans h1 (le_ciSup hG_bdd N)
    -- Evaluate `bounded_weighted_weitzenbock_le` on `ψ_N(x) := boxInt4 N (W_r(x, ·) / a)` for `1 ≤ N`:
    have hN_ineq : ∀ N : ℕ, 1 ≤ N →
        ((1 - η_r) / K_r) * G_seq N - Real.exp r * G_seq (N + 1) ≤
          L_r * (2 * S) +
            (4 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
              boxInt4 ((N : ℝ) - 1) (smoothedU2 U r)) := by
      intro N hN1
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      let ψ (x : SiteZ4) : ℝ := boxInt4 (N : ℝ) (fun z => laplaceBox4D r x z / a z)
      have hψ_nn : ∀ x, 0 ≤ ψ x := fun x =>
        boxInt4_nonneg hN_nn fun z => div_nonneg (laplaceBox4D_nonneg hr x z) (le_of_lt (ha_pos z))
      have hψ_bd : ∀ x, ψ x ≤ 1 / ε := fun x => by
        dsimp only [ψ]
        have hc_la : Continuous (fun z : Pt4 => laplaceBox4D r x z / a z) :=
          (continuous_laplaceBox4D r x).div ha_cont fun z => ne_of_gt (ha_pos z)
        have hc_el : Continuous (fun z : Pt4 => (1 / ε) * laplaceBox4D r x z) :=
          continuous_const.mul (continuous_laplaceBox4D r x)
        refine le_trans (boxInt4_mono hN_nn hc_la hc_el fun z => ?_) ?_
        · rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (laplaceBox4D_nonneg hr x z) hε (ha_ge z)
        · rw [boxInt4_const_mul]
          exact mul_le_of_le_one_right (by positivity) (boxInt4_laplaceBox4D_le_one hr hN_nn x)
      have hψ_step : ∀ y : SiteZ4, stepSup ψ y ≤ Real.exp r * ψ y := fun y => by
        unfold stepSup
        rw [Finset.sup'_le_iff]
        intro d _
        dsimp only [ψ]
        rw [← boxInt4_const_mul]
        have hc_st : Continuous (fun z : Pt4 => laplaceBox4D r (stepSiteZ4 y d) z / a z) :=
          (continuous_laplaceBox4D r (stepSiteZ4 y d)).div ha_cont fun z => ne_of_gt (ha_pos z)
        have hc_ey : Continuous (fun z : Pt4 => Real.exp r * (laplaceBox4D r y z / a z)) :=
          continuous_const.mul ((continuous_laplaceBox4D r y).div ha_cont fun z => ne_of_gt (ha_pos z))
        exact boxInt4_mono hN_nn hc_st hc_ey fun z => by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (laplaceBox4D_step_le hr y d z) (le_of_lt (ha_pos z))
      have hw := bounded_weighted_weitzenbock_le hstat hδ hψ_nn hψ_bd
      dsimp only at hw
      let J_N : ℝ := ∑' x : SiteZ4, ψ x * siteD U x
      have hJN_eq : J_N = boxInt4 (N : ℝ) (fun z => smoothedSiteD U r z / a z) := by
        dsimp only [J_N, ψ, smoothedSiteD]
        have hfun : (fun z : Pt4 => (∑' x : SiteZ4, laplaceBox4D r x z * siteD U x) / a z) =
            fun z : Pt4 => ∑' x : SiteZ4, (laplaceBox4D r x z / a z) * siteD U x := by
          funext z
          rw [← tsum_div_const]
          exact tsum_congr fun x => by ring
        rw [hfun, boxInt4_tsum (f := fun x z => (laplaceBox4D r x z / a z) * siteD U x) hN_nn
          (fun x => ((continuous_laplaceBox4D r x).div ha_cont fun z => ne_of_gt (ha_pos z)).mul
            continuous_const)
          ((summable_siteD hstat hδ).mul_left (1 / ε))
          fun x z => by
            rw [abs_mul, abs_div, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
                abs_of_pos (ha_pos z), abs_of_nonneg (siteD_nonneg U x)]
            have hd : laplaceBox4D r x z / a z ≤ 1 / ε :=
              div_le_div₀ zero_le_one (laplaceBox4D_le_one hr x z) hε (ha_ge z)
            exact mul_le_mul_of_nonneg_right hd (siteD_nonneg U x)]
        refine tsum_congr fun x => ?_
        have hr1 : (fun z => (laplaceBox4D r x z / a z) * siteD U x) =
            fun z => siteD U x * (laplaceBox4D r x z / a z) := by funext z; ring
        rw [hr1, boxInt4_const_mul]; ring
      have hG_le_JN : G_seq N ≤ K_r * J_N := by
        dsimp only [G_seq, G_box]
        rw [← boxInt4_const_mul, hJN_eq, ← boxInt4_const_mul]
        have hc_4dF : Continuous (fun z : Pt4 => 4 * ∑ l : Fin 4, dF l z ^ 2) :=
          continuous_const.mul (continuous_finsetSum Finset.univ fun l _ => (hdF_cont l).pow 2)
        have hc_Kda : Continuous (fun z : Pt4 => K_r * (smoothedSiteD U r z / a z)) :=
          continuous_const.mul ((continuous_smoothedSiteD hstat hδ hr).div ha_cont
            fun z => ne_of_gt (ha_pos z))
        exact boxInt4_mono hN_nn hc_4dF hc_Kda hdF_pt_le
      -- Upper bound RHS of `hw`:
      have hrhs_N :
          (∑' x : SiteZ4,
            (Real.sqrt 6 * Real.sqrt (2 * δ) * ψ x +
              (8 / Real.sqrt 6 + Real.sqrt 6 * Real.sqrt (2 * δ)) * stepSup ψ x) *
              siteH U x ^ 3) ≤
          L_r * (2 * S) + η_r * J_N := by
        have h1 : (∑' x : SiteZ4,
            (Real.sqrt 6 * Real.sqrt (2 * δ) * ψ x +
              (8 / Real.sqrt 6 + Real.sqrt 6 * Real.sqrt (2 * δ)) * stepSup ψ x) *
              siteH U x ^ 3) ≤
            L_r * ∑' x : SiteZ4, ψ x * siteH U x ^ 3 := by
          rw [← tsum_mul_left]
          refine Summable.tsum_le_tsum
            (fun x => by
              have hst := mul_le_mul_of_nonneg_left (hψ_step x)
                (by positivity : 0 ≤ 8 / Real.sqrt 6 + Real.sqrt 6 * Real.sqrt (2 * δ))
              have hcoef : Real.sqrt 6 * Real.sqrt (2 * δ) * ψ x +
                  (8 / Real.sqrt 6 + Real.sqrt 6 * Real.sqrt (2 * δ)) * stepSup ψ x ≤
                  L_r * ψ x := by
                dsimp only [L_r, M]; linarith only [hst]
              have hm := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (siteH_nonneg U x) 3)
              linarith only [hm])
            (Summable.of_nonneg_of_le
              (fun x => mul_nonneg
                (add_nonneg (mul_nonneg (by positivity) (hψ_nn x))
                  (mul_nonneg (by positivity) (stepSup_nonneg hψ_nn x)))
                (pow_nonneg (siteH_nonneg U x) 3))
              (fun x => mul_le_mul_of_nonneg_right
                (add_le_add
                  (mul_le_mul_of_nonneg_left (hψ_bd x) (by positivity))
                  (mul_le_mul_of_nonneg_left (stepSup_le_of_bdd (by positivity) hψ_bd x) (by positivity)))
                (pow_nonneg (siteH_nonneg U x) 3))
              ((summable_siteH_cube hstat.1 hδ).mul_left
                (Real.sqrt 6 * Real.sqrt (2 * δ) * (1 / ε) +
                  (8 / Real.sqrt 6 + Real.sqrt 6 * Real.sqrt (2 * δ)) * (1 / ε))))
            ((Summable.of_nonneg_of_le
              (fun x => mul_nonneg (hψ_nn x) (pow_nonneg (siteH_nonneg U x) 3))
              (fun x => mul_le_mul_of_nonneg_right (hψ_bd x) (pow_nonneg (siteH_nonneg U x) 3))
              ((summable_siteH_cube hstat.1 hδ).mul_left (1 / ε))).mul_left L_r)
        refine le_trans h1 ?_
        -- Pointwise mean-cube + 4D Poincaré + `tsum_weighted_siteH_diff_sq_le` (`K = e^r`):
        have hcube_int : (∑' x : SiteZ4, ψ x * siteH U x ^ 3) =
            boxInt4 (N : ℝ) (fun z => (∑' x : SiteZ4, laplaceBox4D r x z * siteH U x ^ 3) / a z) := by
          dsimp only [ψ]
          have hfun : (fun z : Pt4 => (∑' x : SiteZ4, laplaceBox4D r x z * siteH U x ^ 3) / a z) =
              fun z : Pt4 => ∑' x : SiteZ4, (laplaceBox4D r x z / a z) * siteH U x ^ 3 := by
            funext z; rw [← tsum_div_const]; exact tsum_congr fun x => by ring
          rw [hfun, boxInt4_tsum (f := fun x z => (laplaceBox4D r x z / a z) * siteH U x ^ 3) hN_nn
            (fun x => ((continuous_laplaceBox4D r x).div ha_cont fun z => ne_of_gt (ha_pos z)).mul
              continuous_const)
            ((summable_siteH_cube hstat.1 hδ).mul_left (1 / ε))
            fun x z => by
              rw [abs_mul, abs_div, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
                  abs_of_pos (ha_pos z), abs_of_nonneg (pow_nonneg (siteH_nonneg U x) 3)]
              exact mul_le_mul_of_nonneg_right
                (div_le_div₀ zero_le_one (laplaceBox4D_le_one hr x z) hε (ha_ge z))
                (pow_nonneg (siteH_nonneg U x) 3)]
          refine tsum_congr fun x => ?_
          have hr1 : (fun z => (laplaceBox4D r x z / a z) * siteH U x ^ 3) =
              fun z => siteH U x ^ 3 * (laplaceBox4D r x z / a z) := by funext z; ring
          rw [hr1, boxInt4_const_mul]; ring
        have hH_le : ∀ x : SiteZ4, siteH U x ≤ Real.sqrt 6 * M := fun x => by
          have h2 : Real.sqrt 6 * M = Real.sqrt (12 * δ) := by
            dsimp only [M]; rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]; congr 1; ring
          rw [show siteH U x = Real.sqrt (siteH2 U x) from rfl, h2]
          exact Real.sqrt_le_sqrt (siteH2_le_twelve_mul_defect U hδ x)
        have hpt_z : ∀ z : Pt4,
            (∑' x : SiteZ4, laplaceBox4D r x z * siteH U x ^ 3) / a z ≤
              smoothedU2 U r z +
                ((3 / 2 : ℝ) * (Real.sqrt 6 * M) * C_var * Real.exp r) *
                  (smoothedSiteD U r z / a z) := fun z => by
          have hmc := tsum_cube_le_rms_cube_add_var
            (fun x => laplaceBox4D_nonneg hr x z) (hasSum_laplaceBox4D hr z)
            (siteH_nonneg U) hH_le
          dsimp only at hmc
          have hu2_z : (∑' x : SiteZ4, laplaceBox4D r x z * siteH U x ^ 2) = smoothedU2 U r z := by
            unfold smoothedU2; simp_rw [siteH_sq]
          rw [hu2_z] at hmc
          have hvar := laplaceBox4D_var_pt_le hr (by positivity : 0 ≤ Real.sqrt 6 * M)
            (fun x => by rw [abs_of_nonneg (siteH_nonneg U x)]; exact hH_le x) z
          have hdiffD := (tsum_weighted_siteH_diff_sq_le U
            (fun x => laplaceBox4D r x z) (fun x => laplaceBox4D_nonneg hr x z)
            (Real.one_le_exp (le_of_lt hr))
            (fun y d => laplaceBox4D_step_le hr y d z)
            (summable_smoothedSiteD_term hstat hδ hr z)).2
          have hrms_div : Real.sqrt (smoothedU2 U r z) ^ 3 / a z ≤ smoothedU2 U r z := by
            rw [div_le_iff₀ (ha_pos z)]
            have hle_a : Real.sqrt (smoothedU2 U r z) ≤ a z :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
            calc Real.sqrt (smoothedU2 U r z) ^ 3
                = smoothedU2 U r z * Real.sqrt (smoothedU2 U r z) := by
                    calc Real.sqrt (smoothedU2 U r z) ^ 3
                        = Real.sqrt (smoothedU2 U r z) ^ 2 * Real.sqrt (smoothedU2 U r z) := by ring
                      _ = _ := by rw [Real.sq_sqrt (smoothedU2_nonneg hr z)]
              _ ≤ smoothedU2 U r z * a z :=
                  mul_le_mul_of_nonneg_left hle_a (smoothedU2_nonneg hr z)
          have hvar_D : (3 / 2 : ℝ) * (Real.sqrt 6 * M) *
              (∑' x : SiteZ4, laplaceBox4D r x z *
                (siteH U x - ∑' y : SiteZ4, laplaceBox4D r y z * siteH U y) ^ 2) ≤
              ((3 / 2 : ℝ) * (Real.sqrt 6 * M) * C_var * Real.exp r) * smoothedSiteD U r z := by
            have h1 := le_trans hvar (mul_le_mul_of_nonneg_left hdiffD
              (div_nonneg (Real.exp_nonneg _) (sq_nonneg _)))
            have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (3 / 2 : ℝ) * (Real.sqrt 6 * M))
            change _ ≤ ((3 / 2 : ℝ) * (Real.sqrt 6 * M) * C_var * Real.exp r) *
              (∑' x : SiteZ4, laplaceBox4D r x z * siteD U x)
            linarith only [hm]
          have htot_z : (∑' x : SiteZ4, laplaceBox4D r x z * siteH U x ^ 3) ≤
              Real.sqrt (smoothedU2 U r z) ^ 3 +
                ((3 / 2 : ℝ) * (Real.sqrt 6 * M) * C_var * Real.exp r) * smoothedSiteD U r z :=
            le_trans hmc (add_le_add le_rfl hvar_D)
          have hdiv := div_le_div_of_nonneg_right htot_z (le_of_lt (ha_pos z))
          rw [add_div, mul_div_assoc] at hdiv
          exact le_trans hdiv (add_le_add hrms_div le_rfl)
        have hcont_cube_div : Continuous (fun z : Pt4 =>
            (∑' x : SiteZ4, laplaceBox4D r x z * siteH U x ^ 3) / a z) :=
          (continuous_tsum
            (f := fun x z => laplaceBox4D r x z * siteH U x ^ 3)
            (fun x => (continuous_laplaceBox4D r x).mul continuous_const)
            (summable_siteH_cube hstat.1 hδ)
            fun x z => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
                  abs_of_nonneg (pow_nonneg (siteH_nonneg U x) 3)]
              exact mul_le_of_le_one_left (pow_nonneg (siteH_nonneg U x) 3)
                (laplaceBox4D_le_one hr x z)).div
            ha_cont fun z => ne_of_gt (ha_pos z)
        have hc_sd_div : Continuous (fun z : Pt4 =>
            ((3 / 2 : ℝ) * (Real.sqrt 6 * M) * C_var * Real.exp r) *
              (smoothedSiteD U r z / a z)) :=
          continuous_const.mul ((continuous_smoothedSiteD hstat hδ hr).div ha_cont
            fun z => ne_of_gt (ha_pos z))
        have hc_rhs_z : Continuous (fun z : Pt4 =>
            smoothedU2 U r z +
              ((3 / 2 : ℝ) * (Real.sqrt 6 * M) * C_var * Real.exp r) *
                (smoothedSiteD U r z / a z)) :=
          (continuous_smoothedU2 hstat.1 hr).add hc_sd_div
        have hbox_le := boxInt4_mono hN_nn hcont_cube_div hc_rhs_z hpt_z
        rw [boxInt4_add (continuous_smoothedU2 hstat.1 hr) hc_sd_div,
            boxInt4_const_mul, ← hJN_eq] at hbox_le
        rw [hcube_int]
        have hm := mul_le_mul_of_nonneg_left
          (le_trans hbox_le (add_le_add (boxInt4_smoothedU2_le hstat.1 hr hN_nn)
            (le_refl (((3 / 2 : ℝ) * (Real.sqrt 6 * M) * C_var * Real.exp r) * J_N))))
          (le_of_lt hLr_pos)
        dsimp only [η_r, S] at hm ⊢
        linarith only [hm]
      -- Lower bound each axis difference term `(1 / 2) * ∑' x, (ψ(x + e_i) - ψ x) * (h^2(x + e_i) - h^2 x)`:
      have hdiff_axis_ge : ∀ i : Fin 4,
          -4 * Real.exp r * boxInt4 ((N : ℝ) + 1) (fun z => dF i z ^ 2) -
            (1 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
              boxInt4 ((N : ℝ) - 1) (smoothedU2 U r)) ≤
          (1 / 2 : ℝ) * ∑' x : SiteZ4,
            (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) :=
        fun i => inverse_rms_axis_diff_ge hstat hr hδ_lt hε hδ N hN1 i
      -- Sum `hdiff_axis_ge` over `i : Fin 4` and combine with `hw`, `hrhs_N`, and `hG_le_JN`:
      have hsum_axes :
          -Real.exp r * G_seq (N + 1) -
            (4 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
              boxInt4 ((N : ℝ) - 1) (smoothedU2 U r)) ≤
          (1 / 2 : ℝ) * ∑ i : Fin 4, ∑' x : SiteZ4,
            (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := by
        have hsum4 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
          fun i _ => hdiff_axis_ge i
        rw [Finset.mul_sum]
        refine le_trans (le_of_eq ?_) hsum4
        dsimp only [G_seq, G_box]
        push_cast
        rw [boxInt4_finset_sum (F := fun i z => dF i z ^ 2) Finset.univ fun i _ => (hdF_cont i).pow 2]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin]
        ring
      have hJN_bound : (1 - η_r) * J_N - Real.exp r * G_seq (N + 1) ≤
          L_r * (2 * S) +
            (4 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
              boxInt4 ((N : ℝ) - 1) (smoothedU2 U r)) := by
        change J_N + _ ≤ _ at hw
        linarith only [hw, hrhs_N, hsum_axes]
      have hG_div : ((1 - η_r) / K_r) * G_seq N ≤ (1 - η_r) * J_N := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hKr_pos]
        have hm := mul_le_mul_of_nonneg_left hG_le_JN (le_of_lt h1_sub_η_pos)
        linarith only [hm]
      linarith only [hJN_bound, hG_div]
    -- Pass `N → ∞` to obtain `((1 - η_r) / K_r - e^r) * G_inf ≤ L_r * (2 * S)`:
    have hG_inf_le : ((1 - η_r) / K_r - Real.exp r) * G_inf ≤ L_r * (2 * S) := by
      have ht_lhs : Tendsto
          (fun N : ℕ => ((1 - η_r) / K_r) * G_seq N - Real.exp r * G_seq (N + 1)) atTop
          (𝓝 (((1 - η_r) / K_r - Real.exp r) * G_inf)) := by
        have h1 := hG_tendsto.const_mul ((1 - η_r) / K_r)
        have h2 := (hG_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul (Real.exp r)
        have h3 : ((1 - η_r) / K_r) * G_inf - Real.exp r * G_inf =
            ((1 - η_r) / K_r - Real.exp r) * G_inf := by ring
        rw [← h3]
        exact h1.sub h2
      have ht_rhs : Tendsto
          (fun N : ℕ =>
            L_r * (2 * S) +
              (4 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
                boxInt4 ((N : ℝ) - 1) (smoothedU2 U r)))
          atTop (𝓝 (L_r * (2 * S))) := by
        have hu_lim := tendsto_boxInt4_smoothedU2 hstat.1 hr
        have hp1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)) atTop atTop :=
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop
        have hm1 : Tendsto (fun N : ℕ => ((N : ℝ) - 1)) atTop atTop :=
          (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop
        have hsub0 : Tendsto
            (fun N : ℕ => (4 / ε) * (boxInt4 ((N : ℝ) + 1) (smoothedU2 U r) -
              boxInt4 ((N : ℝ) - 1) (smoothedU2 U r)))
            atTop (𝓝 0) := by
          simpa using ((hu_lim.comp hp1).sub (hu_lim.comp hm1)).const_mul (4 / ε)
        simpa using tendsto_const_nhds.add hsub0
      refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      exact hN_ineq N hN1
    -- Apply `aubin_talenti_4d_compact` on `[-2R, 2R]⁴` to `F_R(z) := cutoff4D R z * F(z)`:
    have hAT_R1 : (16 * Real.sqrt 6 * Real.pi / 3) *
        Real.sqrt (boxInt4 R₁ (fun z => F z ^ 4)) ≤ G_inf := by
      have hstep_gamma : ∀ {γ : ℝ}, 0 < γ →
          (4 * Real.sqrt 6 * Real.pi / 3) *
            Real.sqrt (boxInt4 R₁ (fun z => F z ^ 4)) ≤
          (1 + γ) * (G_inf / 4) := by
        intro γ hγ
        refine le_of_forall_pos_le_add fun η₀ hη₀ => ?_
        have hlim_R : Tendsto
            (fun R : ℝ => (1 + 1 / γ) * ((16 * S / ε) / R ^ 2)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
          have hrew : (fun R : ℝ => (1 + 1 / γ) * ((16 * S / ε) / R ^ 2)) =
              fun R : ℝ => ((1 + 1 / γ) * (16 * S / ε)) * (R ^ 2)⁻¹ := by funext R; ring
          rw [hrew]; simpa using hinv.const_mul ((1 + 1 / γ) * (16 * S / ε))
        rw [Metric.tendsto_atTop] at hlim_R
        obtain ⟨R₂, hR₂⟩ := hlim_R η₀ hη₀
        let R : ℝ := max (max R₁ R₂) 1
        have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
        have hR_ge_R1 : R₁ ≤ R := le_trans (le_max_left R₁ R₂) (le_max_left _ 1)
        have hR_ge_R2 : R₂ ≤ R := le_trans (le_max_right R₁ R₂) (le_max_left _ 1)
        let w (z : Pt4) : ℝ := cutoff4D R z * F z
        let dw (k : Fin 4) (z : Pt4) : ℝ :=
          cutoff4DDeriv R k z * F z + cutoff4D R z * dF k z
        have hw_cont : Continuous w := (continuous_cutoff4D R).mul hF_cont
        have hw_nn : ∀ z, 0 ≤ w z := fun z => mul_nonneg (cutoff4D_bounds hR_pos z).1 (hF_nn z)
        have hw_bdry : ∀ (k : Fin 4) (y₀ y₁ y₂ : ℝ),
            w (insCoord4 k (-(2 * R)) y₀ y₁ y₂) = 0 ∧ w (insCoord4 k (2 * R) y₀ y₁ y₂) = 0 :=
          fun k y₀ y₁ y₂ => by
            obtain ⟨h1, h2⟩ := cutoff4D_bdry_zero R k y₀ y₁ y₂
            exact ⟨by dsimp only [w]; rw [h1, zero_mul], by dsimp only [w]; rw [h2, zero_mul]⟩
        have hdw_cont : ∀ k, Continuous (dw k) := fun k =>
          ((continuous_cutoff4DDeriv R k).mul hF_cont).add
            ((continuous_cutoff4D R).mul (hdF_cont k))
        have hdw_deriv : ∀ (k : Fin 4) (y₀ y₁ y₂ t : ℝ),
            HasDerivAt (fun s => w (insCoord4 k s y₀ y₁ y₂))
              (dw k (insCoord4 k t y₀ y₁ y₂)) t := fun k y₀ y₁ y₂ t => by
          dsimp only [w, dw]
          exact (hasDerivAt_cutoff4D_axis R k y₀ y₁ y₂ t).mul (hdF_deriv k y₀ y₁ y₂ t)
        have hAT := aubin_talenti_4d_compact (A := 2 * R) (by positivity)
          hw_cont hw_nn hw_bdry hdw_cont hdw_deriv
        have hlhs_le : boxInt4 R₁ (fun z => F z ^ 4) ≤ boxInt4 (2 * R) (fun z => w z ^ 4) := by
          have h1 : boxInt4 R₁ (fun z => F z ^ 4) ≤ boxInt4 R₁ (fun z => w z ^ 4) := by
            refine boxInt4_mono_on (le_of_lt hR₁) (hF_cont.pow 4) (hw_cont.pow 4)
              fun x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃ => ?_
            have hcut : cutoff4D R (vec4 x₀ x₁ x₂ x₃) = 1 :=
              cutoff4D_eq_one_on hR_pos fun k => by
                fin_cases k
                · exact ⟨by change -R ≤ vec4 x₀ x₁ x₂ x₃ 0; rw [vec4_0]; linarith [hx₀.1],
                         by change vec4 x₀ x₁ x₂ x₃ 0 ≤ R; rw [vec4_0]; linarith [hx₀.2]⟩
                · exact ⟨by change -R ≤ vec4 x₀ x₁ x₂ x₃ 1; rw [vec4_1]; linarith [hx₁.1],
                         by change vec4 x₀ x₁ x₂ x₃ 1 ≤ R; rw [vec4_1]; linarith [hx₁.2]⟩
                · exact ⟨by change -R ≤ vec4 x₀ x₁ x₂ x₃ 2; rw [vec4_2]; linarith [hx₂.1],
                         by change vec4 x₀ x₁ x₂ x₃ 2 ≤ R; rw [vec4_2]; linarith [hx₂.2]⟩
                · exact ⟨by change -R ≤ vec4 x₀ x₁ x₂ x₃ 3; rw [vec4_3]; linarith [hx₃.1],
                         by change vec4 x₀ x₁ x₂ x₃ 3 ≤ R; rw [vec4_3]; linarith [hx₃.2]⟩
            dsimp only [w]; rw [hcut, one_mul]
          exact le_trans h1 (boxInt4_mono_radius (le_of_lt hR₁) (by linarith)
            (hw_cont.pow 4) fun z => pow_nonneg (hw_nn z) 4)
        have hgrad_le : boxInt4 (2 * R) (fun z => ∑ k : Fin 4, dw k z ^ 2) ≤
            (1 + 1 / γ) * ((16 * S / ε) / R ^ 2) + (1 + γ) * (G_inf / 4) := by
          have hpt : ∀ z : Pt4,
              (∑ k : Fin 4, dw k z ^ 2) ≤
                ((1 + 1 / γ) * (16 / R ^ 2) * (1 / (2 * ε))) * smoothedU2 U r z +
                  (1 + γ) * ∑ k : Fin 4, dF k z ^ 2 := fun z => by
            have hyoung : ∀ k : Fin 4,
                dw k z ^ 2 ≤
                  (1 + 1 / γ) * (cutoff4DDeriv R k z ^ 2 * F z ^ 2) +
                    (1 + γ) * dF k z ^ 2 := fun k => by
              dsimp only [dw]
              let p := cutoff4DDeriv R k z * F z
              let q := cutoff4D R z * dF k z
              have hy : (p + q) ^ 2 ≤ (1 + 1 / γ) * p ^ 2 + (1 + γ) * q ^ 2 := by
                have hdiff : ((1 + 1 / γ) * p ^ 2 + (1 + γ) * q ^ 2) - (p + q) ^ 2 =
                    (1 / γ) * (p - γ * q) ^ 2 := by
                  field_simp [ne_of_gt hγ]; ring
                have hnn : 0 ≤ (1 / γ) * (p - γ * q) ^ 2 := by positivity
                linarith only [hdiff, hnn]
              have hq_le : q ^ 2 ≤ dF k z ^ 2 := by
                dsimp only [q]; rw [mul_pow]
                have hb := cutoff4D_bounds hR_pos z
                exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
              have hp_eq : p ^ 2 = cutoff4DDeriv R k z ^ 2 * F z ^ 2 := by
                dsimp only [p]; ring
              rw [hp_eq] at hy
              exact le_trans hy (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_le (by positivity)))
            refine le_trans (Finset.sum_le_sum fun k _ => hyoung k) ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
            refine add_le_add ?_ le_rfl
            have hm := mul_le_mul (sum_cutoff4DDeriv_sq_le hR_pos z) (hF2_le z)
              (sq_nonneg _) (by positivity)
            have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + 1 / γ)
            refine le_trans hm2 (le_of_eq ?_); ring
          have hc_u_f : Continuous (fun z : Pt4 =>
              ((1 + 1 / γ) * (16 / R ^ 2) * (1 / (2 * ε))) * smoothedU2 U r z) :=
            continuous_const.mul (continuous_smoothedU2 hstat.1 hr)
          have hc_d_f : Continuous (fun z : Pt4 => (1 + γ) * ∑ k : Fin 4, dF k z ^ 2) :=
            continuous_const.mul (continuous_finsetSum Finset.univ fun k _ => (hdF_cont k).pow 2)
          have hc_ud_f : Continuous (fun z : Pt4 =>
              ((1 + 1 / γ) * (16 / R ^ 2) * (1 / (2 * ε))) * smoothedU2 U r z +
                (1 + γ) * ∑ k : Fin 4, dF k z ^ 2) := hc_u_f.add hc_d_f
          refine le_trans (boxInt4_mono (by positivity)
            (continuous_finsetSum Finset.univ fun k _ => (hdw_cont k).pow 2) hc_ud_f hpt) ?_
          rw [boxInt4_add hc_u_f hc_d_f, boxInt4_const_mul, boxInt4_const_mul]
          have hu_le := mul_le_mul_of_nonneg_left
            (boxInt4_smoothedU2_le hstat.1 hr (A := 2 * R) (by positivity))
            (by positivity : 0 ≤ (1 + 1 / γ) * (16 / R ^ 2) * (1 / (2 * ε)))
          have hrew : ((1 + 1 / γ) * (16 / R ^ 2) * (1 / (2 * ε))) * (2 * S) =
              (1 + 1 / γ) * ((16 * S / ε) / R ^ 2) := by
            field_simp [ne_of_gt hε]
          rw [hrew] at hu_le
          have hG_le : boxInt4 (2 * R) (fun z => ∑ k : Fin 4, dF k z ^ 2) ≤ G_inf / 4 := by
            have h := hG_box_le_inf (A := 2 * R) (by positivity)
            dsimp only [G_box] at h; linarith only [h]
          exact add_le_add hu_le (mul_le_mul_of_nonneg_left hG_le (by positivity))
        have hR_tail := hR₂ R hR_ge_R2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR_tail
        have hrt_mono := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlhs_le)
          (by positivity : 0 ≤ 4 * Real.sqrt 6 * Real.pi / 3)
        linarith only [hrt_mono, hAT, hgrad_le, hR_tail]
      -- Send `γ → 0⁺` and multiply by `4`:
      have hdiv4 : (4 * Real.sqrt 6 * Real.pi / 3) *
          Real.sqrt (boxInt4 R₁ (fun z => F z ^ 4)) ≤ G_inf / 4 := by
        have hG_nn : 0 ≤ G_inf :=
          le_trans (show (0 : ℝ) ≤ G_box 0 by unfold G_box boxInt4; simp)
            (hG_box_le_inf le_rfl)
        refine le_of_forall_pos_le_add fun η₁ hη₁ => ?_
        let γ : ℝ := η₁ / (G_inf / 4 + 1)
        have hγ : 0 < γ := div_pos hη₁ (by positivity)
        have h1 := hstep_gamma hγ
        have h2 : γ * (G_inf / 4) ≤ η₁ := by
          have hden : 0 < G_inf / 4 + 1 := by positivity
          calc γ * (G_inf / 4)
              ≤ γ * (G_inf / 4 + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hγ)
            _ = η₁ := by dsimp only [γ]; exact div_mul_cancel₀ _ (ne_of_gt hden)
        linarith only [h1, h2]
      linarith only [hdiv4]
    have hm := mul_le_mul_of_nonneg_left hAT_R1 (le_of_lt hcoef_pos)
    rw [← mul_assoc] at hm
    exact le_trans hm hG_inf_le
  -- Step 2: Pass `ε → 0⁺` at fixed `R₁ > 0`:
  have hstep_R1 : ∀ {R₁ : ℝ}, 0 < R₁ →
      ((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) *
        Real.sqrt (boxInt4 R₁ (smoothedU2 U r)) ≤
      L_r * (2 * S) := by
    intro R₁ hR₁
    let Q : ℝ := Real.sqrt (Real.sqrt (12 * δ))
    have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
    -- For every `ε > 0`, `smoothedU2(z) - 4 * Q^3 * √ε ≤ (√(regRMS U r ε z) - √ε)^4`:
    have hF4_lb : ∀ {ε : ℝ} (hε : 0 < ε) (z : Pt4),
        smoothedU2 U r z - (4 * Q ^ 3) * Real.sqrt ε ≤
          (Real.sqrt (regRMS U r ε z) - Real.sqrt ε) ^ 4 := fun {ε} hε z => by
      let q : ℝ := Real.sqrt (Real.sqrt (smoothedU2 U r z))
      let η : ℝ := Real.sqrt ε
      have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
      have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
      have hq_le_Q : q ≤ Q :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (smoothedU2_le_twelve_mul_defect U hr hδ z))
      have hq4 : q ^ 4 = smoothedU2 U r z := by
        dsimp only [q]
        calc Real.sqrt (Real.sqrt (smoothedU2 U r z)) ^ 4
            = (Real.sqrt (Real.sqrt (smoothedU2 U r z)) ^ 2) ^ 2 := by ring
          _ = smoothedU2 U r z := by
              rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (smoothedU2_nonneg hr z)]
      have hF_ge : max 0 (q - η) ≤ Real.sqrt (regRMS U r ε z) - η := by
        refine max_le (sub_nonneg.mpr (Real.sqrt_le_sqrt (regRMS_ge hr (le_of_lt hε) z))) ?_
        have h1 : Real.sqrt (smoothedU2 U r z) ≤ regRMS U r ε z :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        exact sub_le_sub_right (Real.sqrt_le_sqrt h1) η
      have hpow_ge : max 0 (q - η) ^ 4 ≤ (Real.sqrt (regRMS U r ε z) - η) ^ 4 :=
        pow_le_pow_left₀ (le_max_left 0 _) hF_ge 4
      refine le_trans ?_ hpow_ge
      rw [← hq4]
      by_cases hqη : q ≤ η
      · rw [max_eq_left (by linarith : q - η ≤ 0), zero_pow (by norm_num)]
        have hq3 : q ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ hq_nn hq_le_Q 3
        have hm1 : q ^ 4 ≤ Q ^ 3 * η := by
          calc q ^ 4 = q ^ 3 * q := by ring
            _ ≤ Q ^ 3 * η := mul_le_mul hq3 hqη hq_nn (pow_nonneg hQ_nn 3)
        have h3Q : 0 ≤ 3 * Q ^ 3 * η := by positivity
        linarith only [hm1, h3Q]
      · rw [not_le] at hqη
        rw [max_eq_right (by linarith : 0 ≤ q - η)]
        have hid : q ^ 4 - (q - η) ^ 4 =
            η * ((q - η) ^ 3 + (q - η) ^ 2 * q + (q - η) * q ^ 2 + q ^ 3) := by ring
        have hqm_nn : 0 ≤ q - η := by linarith
        have hqm_le : q - η ≤ Q := by linarith
        have ht1 : (q - η) ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ hqm_nn hqm_le 3
        have ht2 : (q - η) ^ 2 * q ≤ Q ^ 3 := by
          calc (q - η) ^ 2 * q ≤ Q ^ 2 * Q :=
                mul_le_mul (pow_le_pow_left₀ hqm_nn hqm_le 2) hq_le_Q hq_nn (sq_nonneg Q)
            _ = Q ^ 3 := by ring
        have ht3 : (q - η) * q ^ 2 ≤ Q ^ 3 := by
          calc (q - η) * q ^ 2 ≤ Q * Q ^ 2 :=
                mul_le_mul hqm_le (pow_le_pow_left₀ hq_nn hq_le_Q 2) (sq_nonneg q) hQ_nn
            _ = Q ^ 3 := by ring
        have ht4 : q ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ hq_nn hq_le_Q 3
        have hm := mul_le_mul_of_nonneg_left
          (show (q - η) ^ 3 + (q - η) ^ 2 * q + (q - η) * q ^ 2 + q ^ 3 ≤ 4 * Q ^ 3 by
            linarith only [ht1, ht2, ht3, ht4]) hη_nn
        linarith only [hid, hm]
    -- Sequence `ε_m := (((m : ℝ) + 1)⁻¹) ^ 2 > 0` (`√ε_m = ((m : ℝ) + 1)⁻¹ → 0`):
    have hseq_le : ∀ m : ℕ,
        ((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) *
          Real.sqrt (boxInt4 R₁ (smoothedU2 U r) -
            (2 * R₁) ^ 4 * ((4 * Q ^ 3) * ((m : ℝ) + 1)⁻¹)) ≤
        L_r * (2 * S) := fun m => by
      let ε_m : ℝ := (((m : ℝ) + 1)⁻¹) ^ 2
      have hε_m : 0 < ε_m := by dsimp only [ε_m]; positivity
      have hrt_m : Real.sqrt ε_m = ((m : ℝ) + 1)⁻¹ :=
        Real.sqrt_sq (by positivity)
      have hbox_lb : boxInt4 R₁ (smoothedU2 U r) -
          (2 * R₁) ^ 4 * ((4 * Q ^ 3) * ((m : ℝ) + 1)⁻¹) ≤
          boxInt4 R₁ (fun z => (Real.sqrt (regRMS U r ε_m z) - Real.sqrt ε_m) ^ 4) := by
        rw [← hrt_m]
        have hc_c_m : Continuous (fun _ : Pt4 => (4 * Q ^ 3) * Real.sqrt ε_m) := continuous_const
        have hc_sub_m : Continuous (fun z : Pt4 =>
            smoothedU2 U r z - (4 * Q ^ 3) * Real.sqrt ε_m) :=
          (continuous_smoothedU2 hstat.1 hr).sub hc_c_m
        have hc_F4_m : Continuous (fun z : Pt4 =>
            (Real.sqrt (regRMS U r ε_m z) - Real.sqrt ε_m) ^ 4) :=
          ((cont_comp Real.continuous_sqrt (continuous_regRMS hstat.1 hr ε_m)).sub continuous_const).pow 4
        have hmono := boxInt4_mono (le_of_lt hR₁) hc_sub_m hc_F4_m (hF4_lb hε_m)
        rw [boxInt4_sub (continuous_smoothedU2 hstat.1 hr) hc_c_m,
            boxInt4_const] at hmono
        exact hmono
      exact le_trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbox_lb)
          (mul_nonneg (le_of_lt hcoef_pos) (by positivity)))
        (hstep_R1_eps hR₁ hε_m)
    have hinv0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hlim_m : Tendsto
        (fun m : ℕ =>
          ((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) *
            Real.sqrt (boxInt4 R₁ (smoothedU2 U r) -
              (2 * R₁) ^ 4 * ((4 * Q ^ 3) * ((m : ℝ) + 1)⁻¹)))
        atTop
        (𝓝 (((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) *
          Real.sqrt (boxInt4 R₁ (smoothedU2 U r)))) := by
      have hsub : Tendsto
          (fun m : ℕ => boxInt4 R₁ (smoothedU2 U r) -
            (2 * R₁) ^ 4 * ((4 * Q ^ 3) * ((m : ℝ) + 1)⁻¹))
          atTop (𝓝 (boxInt4 R₁ (smoothedU2 U r))) := by
        simpa using tendsto_const_nhds.sub
          ((hinv0.const_mul (4 * Q ^ 3)).const_mul ((2 * R₁) ^ 4))
      exact (Real.continuous_sqrt.continuousAt.tendsto.comp hsub).const_mul _
    exact le_of_tendsto hlim_m (Filter.Eventually.of_forall hseq_le)
  -- Step 3: Pass `R₁ → ∞` (`boxInt4 R₁ (smoothedU2 U r) → 2 * S`) and cancel `√(2 * S) > 0`:
  have hlim_R1 : Tendsto
      (fun R₁ : ℝ =>
        ((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) *
          Real.sqrt (boxInt4 R₁ (smoothedU2 U r)))
      atTop
      (𝓝 (((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) *
        Real.sqrt (2 * S))) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_boxInt4_smoothedU2 hstat.1 hr)).const_mul _
  have hprod_2S :
      ((1 - η_r) / K_r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3) * Real.sqrt (2 * S) ≤
        (L_r * Real.sqrt (2 * S)) * Real.sqrt (2 * S) := by
    have h1 := le_of_tendsto hlim_R1 (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R₁ hR₁
      exact hstep_R1 hR₁)
    have h2 : L_r * (2 * S) = (L_r * Real.sqrt (2 * S)) * Real.sqrt (2 * S) := by
      rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    rwa [h2] at h1
  exact le_of_mul_le_mul_right hprod_2S (Real.sqrt_pos.mpr (by positivity))

/-- **Clause 3 of `Claim.smallCurvatureStationaryActionGapSU2` (All-Chirality `2 π²` Asymptotic Lower Bound)**:
For every `ε > 0`, there exists `δ > 0` such that every non-pure-gauge stationary `SU(2)` link
configuration `U` on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ δ` everywhere satisfies
`2 * π² - ε ≤ wilsonDefectActionZ4 U`. -/
theorem small_curvature_stationary_action_floor_two_pi_sq :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U →
        ¬ IsPureGaugeZ4 U →
        (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) →
        2 * Real.pi ^ 2 - ε ≤ wilsonDefectActionZ4 U := by
  intro ε hε
  by_cases htriv : 2 * Real.pi ^ 2 - ε ≤ 0
  · refine ⟨1 / 2, by norm_num, fun U hstat _ _ => ?_⟩
    exact le_trans htriv (tsum_nonneg fun p => plaquetteDefectZ4_nonneg (by decide) U p)
  · rw [not_le] at htriv
    let τ : ℝ := Real.sqrt (2 * (2 * Real.pi ^ 2 - ε))
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    have hτ_lt : τ < 2 * Real.pi := by
      have hsq : τ ^ 2 < (2 * Real.pi) ^ 2 := by
        dsimp only [τ]; rw [Real.sq_sqrt (by positivity)]; linarith
      by_contra hnot
      rw [not_lt] at hnot
      have hge := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Real.pi) hnot 2
      linarith
    -- Step A: Send `r → 0` at `δ = 0`:
    let K₀ (r : ℝ) : ℝ := Real.exp r * (Real.exp r * Real.sqrt (2 / 3 : ℝ) + r / 2) ^ 2
    let L₀ (r : ℝ) : ℝ := (8 / Real.sqrt 6) * Real.exp r
    let Φ₀ (r : ℝ) : ℝ := ((1 / K₀ r - Real.exp r) * (16 * Real.sqrt 6 * Real.pi / 3)) / L₀ r
    have hK₀_zero : K₀ 0 = 2 / 3 := by
      dsimp only [K₀]
      rw [Real.exp_zero, one_mul, one_mul, zero_div, add_zero,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hL₀_zero : L₀ 0 = 8 / Real.sqrt 6 := by
      dsimp only [L₀]; rw [Real.exp_zero, mul_one]
    have hrt6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hrt6_sq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hΦ₀_zero : Φ₀ 0 = 2 * Real.pi := by
      dsimp only [Φ₀]
      rw [hK₀_zero, hL₀_zero, Real.exp_zero]
      field_simp [hrt6_ne]
      nlinarith [hrt6_sq]
    have hcont_K₀ : ContinuousAt K₀ 0 := by
      dsimp only [K₀]; fun_prop
    have hcont_L₀ : ContinuousAt L₀ 0 := by
      dsimp only [L₀]; fun_prop
    have hcont_coef₀ : ContinuousAt (fun r : ℝ => 1 / K₀ r - Real.exp r) 0 :=
      (continuousAt_const.div hcont_K₀ (by rw [hK₀_zero]; norm_num)).sub
        Real.continuous_exp.continuousAt
    have hcont_Φ₀ : ContinuousAt Φ₀ 0 :=
      (hcont_coef₀.mul continuousAt_const).div hcont_L₀
        (by rw [hL₀_zero]; positivity)
    have hmid_lt : (τ + 2 * Real.pi) / 2 < 2 * Real.pi := by linarith
    have hev_r : ∀ᶠ r : ℝ in 𝓝 0,
        (τ + 2 * Real.pi) / 2 < Φ₀ r ∧ 0 < 1 / K₀ r - Real.exp r := by
      have h1 : ∀ᶠ r : ℝ in 𝓝 0, (τ + 2 * Real.pi) / 2 < Φ₀ r :=
        hcont_Φ₀.eventually (isOpen_Ioi.mem_nhds (by
          show (τ + 2 * Real.pi) / 2 < Φ₀ 0; rw [hΦ₀_zero]; exact hmid_lt))
      have h2 : ∀ᶠ r : ℝ in 𝓝 0, 0 < 1 / K₀ r - Real.exp r :=
        hcont_coef₀.eventually (isOpen_Ioi.mem_nhds (by
          show (0 : ℝ) < 1 / K₀ 0 - Real.exp 0; rw [hK₀_zero, Real.exp_zero]; norm_num))
      exact h1.and h2
    rw [Metric.eventually_nhds_iff] at hev_r
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := hev_r
    let r₀ : ℝ := ρ₁ / 2
    have hr₀_pos : 0 < r₀ := half_pos hρ₁_pos
    obtain ⟨hΦ₀_r₀, hcoef₀_r₀⟩ := hρ₁ (y := r₀) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]; dsimp only [r₀]; linarith)
    -- Step B: Freeze `r₀ > 0` and send `δ → 0` (using `max 0 d` inside `Real.sqrt` so continuity holds on `𝓝 0`):
    let M_d (d : ℝ) : ℝ := Real.sqrt (2 * max 0 d)
    let a_d (d : ℝ) : ℝ := Real.sqrt ((2 + M_d d) / 3) + d / (1 - d)
    let K_d (d : ℝ) : ℝ := Real.exp r₀ * (Real.exp r₀ * a_d d + r₀ / 2) ^ 2
    let L_d (d : ℝ) : ℝ :=
      (8 / Real.sqrt 6) * Real.exp r₀ + Real.sqrt 6 * (1 + Real.exp r₀) * M_d d
    let C_var₀ : ℝ := Real.exp (2 * r₀) / (1 - Real.exp (-r₀ / 2)) ^ 2
    let η_d (d : ℝ) : ℝ := (3 / 2 : ℝ) * (Real.sqrt 6 * M_d d) * C_var₀ * Real.exp r₀ * L_d d
    let coef_d (d : ℝ) : ℝ := (1 - η_d d) / K_d d - Real.exp r₀
    let Φ_d (d : ℝ) : ℝ := (coef_d d * (16 * Real.sqrt 6 * Real.pi / 3)) / L_d d
    have hM_zero : M_d 0 = 0 := by dsimp only [M_d]; simp
    have ha_zero : a_d 0 = Real.sqrt (2 / 3 : ℝ) := by dsimp only [a_d]; rw [hM_zero]; simp
    have hK_zero : K_d 0 = K₀ r₀ := by dsimp only [K_d, K₀]; rw [ha_zero]
    have hL_zero : L_d 0 = L₀ r₀ := by dsimp only [L_d, L₀]; rw [hM_zero]; ring
    have hη_zero : η_d 0 = 0 := by dsimp only [η_d]; rw [hM_zero]; ring
    have hcoef_zero : coef_d 0 = 1 / K₀ r₀ - Real.exp r₀ := by
      dsimp only [coef_d]; rw [hη_zero, sub_zero, hK_zero]
    have hΦ_zero : Φ_d 0 = Φ₀ r₀ := by
      dsimp only [Φ_d, Φ₀]; rw [hcoef_zero, hL_zero]
    have hcont_M : ContinuousAt M_d 0 := by
      dsimp only [M_d]; fun_prop
    have hcont_a : ContinuousAt a_d 0 :=
      (Real.continuous_sqrt.continuousAt.comp
        ((continuousAt_const.add hcont_M).div_const 3)).add
        (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num))
    have hcont_K : ContinuousAt K_d 0 :=
      continuousAt_const.mul (((continuousAt_const.mul hcont_a).add continuousAt_const).pow 2)
    have hcont_L : ContinuousAt L_d 0 :=
      continuousAt_const.add (continuousAt_const.mul hcont_M)
    have hcont_η : ContinuousAt η_d 0 :=
      (((continuousAt_const.mul (continuousAt_const.mul hcont_M)).mul continuousAt_const).mul
        continuousAt_const).mul hcont_L
    have hK₀_r₀_pos : 0 < K₀ r₀ := by dsimp only [K₀]; positivity
    have hL₀_r₀_pos : 0 < L₀ r₀ := by dsimp only [L₀]; positivity
    have hcont_coef : ContinuousAt coef_d 0 :=
      ((continuousAt_const.sub hcont_η).div hcont_K (by rw [hK_zero]; exact ne_of_gt hK₀_r₀_pos)).sub
        continuousAt_const
    have hcont_Φ : ContinuousAt Φ_d 0 :=
      (hcont_coef.mul continuousAt_const).div hcont_L (by rw [hL_zero]; exact ne_of_gt hL₀_r₀_pos)
    have hτ_lt_Φ : τ < Φ_d 0 := by rw [hΦ_zero]; linarith
    have hev_d : ∀ᶠ d : ℝ in 𝓝 0, τ < Φ_d d ∧ 0 < coef_d d := by
      have h1 : ∀ᶠ d : ℝ in 𝓝 0, τ < Φ_d d :=
        hcont_Φ.eventually (isOpen_Ioi.mem_nhds hτ_lt_Φ)
      have h2 : ∀ᶠ d : ℝ in 𝓝 0, 0 < coef_d d :=
        hcont_coef.eventually (isOpen_Ioi.mem_nhds (by rw [hcoef_zero]; exact hcoef₀_r₀))
      exact h1.and h2
    rw [Metric.eventually_nhds_iff] at hev_d
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := hev_d
    let δ₀ : ℝ := min (ρ₂ / 2) (1 / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hρ₂_pos) (by norm_num)
    have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨hτ_lt_δ₀, hcoef_δ₀⟩ := hρ₂ (y := δ₀) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨δ₀, hδ₀_pos, fun U hstat hnp hδ => ?_⟩
    have hmax_δ₀ : max 0 δ₀ = δ₀ := max_eq_right (le_of_lt hδ₀_pos)
    have hparam := inverse_rms_parametric_action_bound hstat hnp hr₀_pos hδ₀_pos hδ₀_lt1 hδ
    dsimp only at hparam
    have hcoef_match : 0 < (1 -
        (3 / 2 : ℝ) * (Real.sqrt 6 * Real.sqrt (2 * δ₀)) *
          (Real.exp (2 * r₀) / (1 - Real.exp (-r₀ / 2)) ^ 2) * Real.exp r₀ *
          ((8 / Real.sqrt 6) * Real.exp r₀ + Real.sqrt 6 * (1 + Real.exp r₀) * Real.sqrt (2 * δ₀))) /
        (Real.exp r₀ * (Real.exp r₀ *
          (Real.sqrt ((2 + Real.sqrt (2 * δ₀)) / 3) + δ₀ / (1 - δ₀)) + r₀ / 2) ^ 2) -
        Real.exp r₀ := by
      simpa only [coef_d, η_d, K_d, L_d, C_var₀, a_d, M_d, hmax_δ₀] using hcoef_δ₀
    have hbound := hparam hcoef_match
    have hL_δ₀_pos : 0 < L_d δ₀ := by
      dsimp only [L_d, M_d]; rw [hmax_δ₀]; positivity
    have hΦ_le : Φ_d δ₀ ≤ Real.sqrt (2 * wilsonDefectActionZ4 U) := by
      dsimp only [Φ_d, coef_d, η_d, K_d, L_d, C_var₀, a_d, M_d] at hL_δ₀_pos ⊢
      simp only [hmax_δ₀] at hL_δ₀_pos ⊢
      rwa [div_le_iff₀ hL_δ₀_pos, mul_comm (Real.sqrt (2 * wilsonDefectActionZ4 U))]
    have hτ_le : τ ≤ Real.sqrt (2 * wilsonDefectActionZ4 U) :=
      le_trans (le_of_lt hτ_lt_δ₀) hΦ_le
    have hsq := pow_le_pow_left₀ (le_of_lt hτ_pos) hτ_le 2
    have hS_nn : 0 ≤ wilsonDefectActionZ4 U :=
      tsum_nonneg fun p => plaquetteDefectZ4_nonneg (by decide) U p
    dsimp only [τ] at hsq
    rw [Real.sq_sqrt (by positivity),
        Real.sq_sqrt (mul_nonneg (by norm_num) hS_nn)] at hsq
    linarith only [hsq]

end TruthMines.Results.YangMills4DStationaryGap
