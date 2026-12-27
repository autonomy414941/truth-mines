/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.DiscreteGagliardoNirenbergZ4
public import TruthMines.Results.YangMills4DStationaryGap.StationaryMinimum

/-!
# Unconditional Global Stationary Action Gap Lifting on `ℤ⁴` (`S_def(U) > 2 / 7`)

Couples the global discrete `L³` Gagliardo–Nirenberg inequality (`DiscreteGagliardoNirenbergZ4.lean`),
the unweighted curvature-amplitude gradient bound (`tsum_weighted_siteH_diff_sq_le` at `W ≡ 1, K = 1`),
24-corner plaquette injectivity at every site `x ∈ ℤ⁴` (`siteH2 U x ≤ S_def(U) / 2`), and an
unweighted quartic+cubic Weitzenböck inequality (`tsum_siteD_le_quartic`, with zero pointwise
plaquette-defect `δ` cap) to lift the unconditional global stationary Wilson defect action gap
for every non-pure-gauge finite-action stationary `SU(2)` link configuration on `ℤ⁴` from `#1776`'s
`1 / 180000` to `2 / 7` (a `> 51,428×` improvement, exceeding `1 / 4` and `4× (1 / 14)`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators

/-! ### 1. 24-Corner Injectivity at a Fixed Site `x ∈ ℤ⁴` and Unconditional `‖siteH‖_∞` Bound -/

private theorem cornerPlaqBase_coord_fst (s : Bool × Bool) (x : SiteZ4) {μ ν : Fin 4}
    (hne : μ ≠ ν) :
    cornerPlaqBase s x μ ν μ = if s.1 then x μ else x μ - 1 := by
  rcases s with ⟨s₁, s₂⟩
  cases s₁ <;> cases s₂ <;>
    simp [cornerPlaqBase, unShiftSiteZ4, Function.update_of_ne hne]

private theorem cornerPlaqBase_coord_snd (s : Bool × Bool) (x : SiteZ4) {μ ν : Fin 4}
    (hne : μ ≠ ν) :
    cornerPlaqBase s x μ ν ν = if s.2 then x ν else x ν - 1 := by
  rcases s with ⟨s₁, s₂⟩
  cases s₁ <;> cases s₂ <;>
    simp [cornerPlaqBase, unShiftSiteZ4, Function.update_of_ne hne.symm]

/-- At any fixed site `x ∈ ℤ⁴`, the 24 corner plaquettes `(s, h) ↦ cornerPlaqEquiv s (x, h)`
(`s ∈ Bool × Bool`, `h ∈ AxisPair4`) are 24 pairwise distinct elementary plaquettes of `ℤ⁴`. -/
theorem siteCornerPlaq_injective (x : SiteZ4) :
    Function.Injective (fun p : (Bool × Bool) × AxisPair4 => cornerPlaqEquiv p.1 (x, p.2)) := by
  rintro ⟨⟨s₁₁, s₁₂⟩, ⟨⟨μ₁, ν₁⟩, h₁⟩⟩ ⟨⟨s₂₁, s₂₂⟩, ⟨⟨μ₂, ν₂⟩, h₂⟩⟩ heq
  have hraw := Subtype.mk.inj heq
  have hbase : cornerPlaqBase (s₁₁, s₁₂) x μ₁ ν₁ = cornerPlaqBase (s₂₁, s₂₂) x μ₂ ν₂ :=
    (Prod.mk.inj hraw).1
  have haxes : (μ₁, ν₁) = (μ₂, ν₂) := (Prod.mk.inj hraw).2
  have hμ : μ₁ = μ₂ := (Prod.mk.inj haxes).1
  have hν : ν₁ = ν₂ := (Prod.mk.inj haxes).2
  subst hμ; subst hν
  have hne : μ₁ ≠ ν₁ := ne_of_lt h₁
  have hc1 := congrFun hbase μ₁
  rw [cornerPlaqBase_coord_fst _ x hne, cornerPlaqBase_coord_fst _ x hne] at hc1
  have hs1 : s₁₁ = s₂₁ := by
    cases hs11 : s₁₁ <;> cases hs21 : s₂₁
    · rfl
    · rw [hs11, hs21] at hc1; simp only [↓reduceIte, Bool.false_eq_true] at hc1; omega
    · rw [hs11, hs21] at hc1; simp only [↓reduceIte, Bool.false_eq_true] at hc1; omega
    · rfl
  have hc2 := congrFun hbase ν₁
  rw [cornerPlaqBase_coord_snd _ x hne, cornerPlaqBase_coord_snd _ x hne] at hc2
  have hs2 : s₁₂ = s₂₂ := by
    cases hs12 : s₁₂ <;> cases hs22 : s₂₂
    · rfl
    · rw [hs12, hs22] at hc2; simp only [↓reduceIte, Bool.false_eq_true] at hc2; omega
    · rw [hs12, hs22] at hc2; simp only [↓reduceIte, Bool.false_eq_true] at hc2; omega
    · rfl
  subst hs1; subst hs2
  rfl

/-- **Unconditional Pointwise Curvature-Square Ceiling on `ℤ⁴`**:
For every finite-action `SU(2)` link configuration `U` and every site `x ∈ ℤ⁴`,
`siteH2 U x ≤ (1 / 2) * wilsonDefectActionZ4 U` (improving the naive `2 * S_def` bound by `4×`). -/
theorem siteH2_le_half_wilsonDefectActionZ4 {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) (x : SiteZ4) :
    siteH2 U x ≤ (1 / 2 : ℝ) * wilsonDefectActionZ4 U := by
  rw [siteH2_eq_sum_corners U x, ← Fintype.sum_prod_type']
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let emb : ((Bool × Bool) × AxisPair4) ↪ PlaquetteZ4 :=
    ⟨fun p => cornerPlaqEquiv p.1 (x, p.2), siteCornerPlaq_injective x⟩
  have hmap : (∑ p : (Bool × Bool) × AxisPair4, plaquetteDefectZ4 U (cornerPlaqEquiv p.1 (x, p.2))) =
      ∑ q ∈ Finset.univ.map emb, plaquetteDefectZ4 U q := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  exact hfin.sum_le_tsum _ fun q _ => plaquetteDefectZ4_nonneg (by decide) U q

theorem siteH_le_sqrt_half_wilsonDefectActionZ4 {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) (x : SiteZ4) :
    siteH U x ≤ Real.sqrt ((1 / 2 : ℝ) * wilsonDefectActionZ4 U) :=
  Real.sqrt_le_sqrt (siteH2_le_half_wilsonDefectActionZ4 hfin x)

/-! ### 2. Unweighted Quartic+Cubic Weitzenböck Inequality (Zero Plaquette-Defect Cap) -/

theorem sum_linkDefectSum_eq (U : LinkField (SUN 2)) (x : SiteZ4) :
    (∑ a : SignedDir, linkDefectSum U x a) = 4 * siteH2 U x := by
  unfold linkDefectSum siteH2
  rw [← Finset.mul_sum, Finset.sum_comm]
  ring

theorem linkDefectSum_le_two_siteH2 (U : LinkField (SUN 2)) (x : SiteZ4) (a : SignedDir) :
    linkDefectSum U x a ≤ 2 * siteH2 U x := by
  let s_ne : Finset SignedDir := Finset.univ.filter (fun d => d.2 ≠ a.2)
  have hsum_eq : linkDefectSum U x a = (1 / 2 : ℝ) * ∑ d ∈ s_ne, quatMatNormSq (commMat U x d a) := by
    unfold linkDefectSum
    congr 1
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd => ?_
    simp only [s_ne, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hd
    rw [commMat_eq_zero_of_axis_eq U x hd]
    unfold quatMatNormSq quatMatInner; simp
  let e1 : SignedDir ↪ SignedDir × SignedDir := ⟨fun d => (d, a), fun _ _ h => (Prod.mk.inj h).1⟩
  let e2 : SignedDir ↪ SignedDir × SignedDir := ⟨fun d => (a, d), fun _ _ h => (Prod.mk.inj h).2⟩
  have hdisj : Disjoint (s_ne.map e1) (s_ne.map e2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨d1, hd1, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨_d2, _, heq⟩
    have hda : d1 = a := (Prod.mk.inj heq).1.symm
    exact (Finset.mem_filter.mp hd1).2 (congrArg Prod.snd hda)
  have hu : ∑ p ∈ (s_ne.map e1 ∪ s_ne.map e2), quatMatNormSq (commMat U x p.1 p.2) ≤
      ∑ p : SignedDir × SignedDir, quatMatNormSq (commMat U x p.1 p.2) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => quatMatNormSq_nonneg _
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at hu
  have hm2 : ∑ d ∈ s_ne, quatMatNormSq (commMat U x (e2 d).1 (e2 d).2) =
      ∑ d ∈ s_ne, quatMatNormSq (commMat U x d a) :=
    Finset.sum_congr rfl fun d _ => quatMatNormSq_commMat_swap U x d a
  have hm1 : ∑ d ∈ s_ne, quatMatNormSq (commMat U x (e1 d).1 (e1 d).2) =
      ∑ d ∈ s_ne, quatMatNormSq (commMat U x d a) := rfl
  have htot : ∑ p : SignedDir × SignedDir, quatMatNormSq (commMat U x p.1 p.2) = 8 * siteH2 U x := by
    rw [Fintype.sum_prod_type]; unfold siteH2; ring
  linarith

theorem sum_linkDefectSum_sq_le (U : LinkField (SUN 2)) (x : SiteZ4) :
    (∑ a : SignedDir, linkDefectSum U x a ^ 2) ≤ 8 * siteH U x ^ 4 := by
  have h1 : (∑ a : SignedDir, linkDefectSum U x a ^ 2) ≤
      ∑ a : SignedDir, (2 * siteH2 U x) * linkDefectSum U x a :=
    Finset.sum_le_sum fun a _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (linkDefectSum_le_two_siteH2 U x a)
        (linkDefectSum_nonneg U x a)
  rw [← Finset.mul_sum, sum_linkDefectSum_eq] at h1
  have h4 : siteH U x ^ 4 = siteH2 U x ^ 2 := by
    calc siteH U x ^ 4 = (siteH U x ^ 2) ^ 2 := by ring
      _ = siteH2 U x ^ 2 := by rw [siteH_sq]
  rw [h4]; linarith

theorem summable_siteH_cube_uncond {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U) :
    Summable (fun x : SiteZ4 => siteH U x ^ 3) := by
  let M := Real.sqrt ((1 / 2 : ℝ) * wilsonDefectActionZ4 U)
  refine Summable.of_nonneg_of_le (fun x => pow_nonneg (siteH_nonneg U x) 3) ?_
    ((summable_siteH2 hfin).mul_left M)
  intro x
  calc siteH U x ^ 3 = siteH U x * siteH U x ^ 2 := by ring
    _ = siteH U x * siteH2 U x := by rw [siteH_sq]
    _ ≤ M * siteH2 U x :=
        mul_le_mul_of_nonneg_right (siteH_le_sqrt_half_wilsonDefectActionZ4 hfin x)
          (siteH2_nonneg U x)

theorem summable_siteH_fourth_uncond {U : LinkField (SUN 2)} (hfin : HasFiniteWilsonActionZ4 U) :
    Summable (fun x : SiteZ4 => siteH U x ^ 4) := by
  let M2 := (1 / 2 : ℝ) * wilsonDefectActionZ4 U
  refine Summable.of_nonneg_of_le (fun x => pow_nonneg (siteH_nonneg U x) 4) ?_
    ((summable_siteH2 hfin).mul_left M2)
  intro x
  calc siteH U x ^ 4 = (siteH U x ^ 2) * (siteH U x ^ 2) := by ring
    _ = siteH2 U x * siteH2 U x := by rw [siteH_sq]
    _ ≤ M2 * siteH2 U x :=
        mul_le_mul_of_nonneg_right (siteH2_le_half_wilsonDefectActionZ4 hfin x)
          (siteH2_nonneg U x)

/-- Finitely supported site-weighted quartic+cubic Weitzenböck inequality on `ℤ⁴` with zero
plaquette-defect `δ` hypothesis. -/
theorem site_weighted_weitzenbock_quartic_le {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) (S : Finset SiteZ4) (ψ : SiteZ4 → ℝ)
    (hψ : ∀ x, 0 ≤ ψ x) (hsupp : ∀ x ∉ S, ψ x = 0) :
    let S₁ := stepNeighborhood S
    ∑ x ∈ S₁, ψ x * siteD U x +
      (1 / 2 : ℝ) * ∑ x ∈ S₁, ∑ i : Fin 4,
        (ψ (shiftSiteZ4 x i) - ψ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) ≤
    ∑ x ∈ S₁, (2 * ψ x + 2 * stepSup ψ x) * siteH U x ^ 4 +
      ∑ x ∈ S₁, ((8 / Real.sqrt 6) * stepSup ψ x) * siteH U x ^ 3 := by
  intro S₁
  rw [lap_pairing_finset_eq U S ψ hsupp]
  have hres : ∀ f : SiteZ4 → ℝ, ∑ x ∈ S₁, ψ x * f x = ∑ x ∈ S, ψ x * f x := fun f => by
    symm
    refine Finset.sum_subset (fun x hx => mem_stepNeighborhood_self hx) fun x _ hx => ?_
    rw [hsupp x hx, zero_mul]
  rw [hres]
  have hsplit : ∀ x : SiteZ4,
      (∑ a : SignedDir, ∑ b : SignedDir, quatMatInner (lapMat U x a b) (commMat U x a b)) =
      (∑ a : SignedDir, ∑ b : SignedDir, quatMatInner (divDiffMat U x a b) (commMat U x a b)) +
      (∑ a : SignedDir, ∑ b : SignedDir, quatMatInner (spinMat U x a b) (commMat U x a b)) := by
    intro x
    have hadd : ∀ a b, quatMatInner (divDiffMat U x a b + spinMat U x a b) (commMat U x a b) =
        quatMatInner (divDiffMat U x a b) (commMat U x a b) +
          quatMatInner (spinMat U x a b) (commMat U x a b) := fun a b => by
      simpa using quatMatInner_linearity 1 1 (divDiffMat U x a b) (spinMat U x a b) (commMat U x a b)
    simp_rw [lapMat_eq_weitzenbock, hadd, Finset.sum_add_distrib]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  rw [mul_add]
  refine add_le_add ?_ ?_
  · -- Quartic divergence term (zero δ cap):
    simp_rw [divDiff_inner_comm_eq hstat]
    have hcomm_sum_b : ∀ (y : SiteZ4) (a : SignedDir),
        (∑ b : SignedDir, quatMatNormSq (commMat U y a b)) = 2 * linkDefectSum U y a := by
      intro y a
      unfold linkDefectSum
      have hs : (∑ b : SignedDir, quatMatNormSq (commMat U y a b)) =
          ∑ b : SignedDir, quatMatNormSq (commMat U y b a) :=
        Finset.sum_congr rfl fun b _ => (quatMatNormSq_commMat_swap U y a b).symm
      rw [hs]; ring
    have hcomm_sum_a : ∀ (y : SiteZ4) (b : SignedDir),
        (∑ a : SignedDir, quatMatNormSq (commMat U y a b)) = 2 * linkDefectSum U y b := by
      intro y b; unfold linkDefectSum; ring
    have hpt_x : ∀ x : SiteZ4,
        (∑ a : SignedDir, ∑ b : SignedDir,
          (linkDefectSum U x a + linkDefectSum U x b) * quatMatNormSq (commMat U x a b)) ≤
        32 * siteH U x ^ 4 := by
      intro x
      have heq : (∑ a : SignedDir, ∑ b : SignedDir,
          (linkDefectSum U x a + linkDefectSum U x b) * quatMatNormSq (commMat U x a b)) =
          4 * ∑ a : SignedDir, linkDefectSum U x a ^ 2 := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        have h1 : (∑ a : SignedDir, ∑ b : SignedDir,
            linkDefectSum U x a * quatMatNormSq (commMat U x a b)) =
            2 * ∑ a : SignedDir, linkDefectSum U x a ^ 2 := by
          simp_rw [← Finset.mul_sum, hcomm_sum_b]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have h2 : (∑ a : SignedDir, ∑ b : SignedDir,
            linkDefectSum U x b * quatMatNormSq (commMat U x a b)) =
            2 * ∑ b : SignedDir, linkDefectSum U x b ^ 2 := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hcomm_sum_a]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]; ring
      rw [heq]
      linarith [sum_linkDefectSum_sq_le U x]
    let Kd (y : SiteZ4) (d₁ : SignedDir) : ℝ :=
      ∑ b : SignedDir, linkDefectSum U y b * quatMatNormSq (commMat U y d₁ b)
    have hKd_nn : ∀ y d₁, 0 ≤ Kd y d₁ := fun y d₁ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (linkDefectSum_nonneg U y b) (quatMatNormSq_nonneg _)
    have hKd_sum : ∀ y : SiteZ4, ∑ d₁ : SignedDir, Kd y d₁ ≤ 16 * siteH U y ^ 4 := by
      intro y
      have heq : (∑ d₁ : SignedDir, Kd y d₁) = 2 * ∑ b : SignedDir, linkDefectSum U y b ^ 2 := by
        dsimp [Kd]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hcomm_sum_a]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      linarith [sum_linkDefectSum_sq_le U y]
    have hsh_x : ∀ x : SiteZ4,
        (∑ a : SignedDir, ∑ b : SignedDir,
          (linkDefectSum U (stepSiteZ4 x a) b + linkDefectSum U (stepSiteZ4 x b) a) *
            quatMatNormSq (commMat U x a b)) =
        2 * ∑ a : SignedDir, Kd (stepSiteZ4 x a) (negDir a) := by
      intro x
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ a : SignedDir, ∑ b : SignedDir,
          linkDefectSum U (stepSiteZ4 x a) b * quatMatNormSq (commMat U x a b)) =
          ∑ a : SignedDir, Kd (stepSiteZ4 x a) (negDir a) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [← quatMatNormSq_commMat_step_left]
      have h2 : (∑ a : SignedDir, ∑ b : SignedDir,
          linkDefectSum U (stepSiteZ4 x b) a * quatMatNormSq (commMat U x a b)) =
          ∑ b : SignedDir, Kd (stepSiteZ4 x b) (negDir b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
          rw [quatMatNormSq_commMat_swap, ← quatMatNormSq_commMat_step_left]
      rw [h1, h2]; ring
    have htot_x : ∀ x : SiteZ4,
        ψ x * (∑ a : SignedDir, ∑ b : SignedDir,
          (linkDefectSum U (stepSiteZ4 x a) b + linkDefectSum U x a +
            linkDefectSum U x b + linkDefectSum U (stepSiteZ4 x b) a) *
            quatMatNormSq (commMat U x a b)) ≤
        32 * ψ x * siteH U x ^ 4 +
          2 * ∑ a : SignedDir, ψ x * Kd (stepSiteZ4 x a) (negDir a) := by
      intro x
      have hrew : (∑ a : SignedDir, ∑ b : SignedDir,
          (linkDefectSum U (stepSiteZ4 x a) b + linkDefectSum U x a +
            linkDefectSum U x b + linkDefectSum U (stepSiteZ4 x b) a) *
            quatMatNormSq (commMat U x a b)) =
          (∑ a : SignedDir, ∑ b : SignedDir,
            (linkDefectSum U x a + linkDefectSum U x b) * quatMatNormSq (commMat U x a b)) +
          (∑ a : SignedDir, ∑ b : SignedDir,
            (linkDefectSum U (stepSiteZ4 x a) b + linkDefectSum U (stepSiteZ4 x b) a) *
              quatMatNormSq (commMat U x a b)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hrew, mul_add, hsh_x x]
      have hm1 := mul_le_mul_of_nonneg_left (hpt_x x) (hψ x)
      have hm2 : ψ x * (2 * ∑ a : SignedDir, Kd (stepSiteZ4 x a) (negDir a)) =
          2 * ∑ a : SignedDir, ψ x * Kd (stepSiteZ4 x a) (negDir a) := by
        rw [← mul_assoc, mul_comm (ψ x) 2, mul_assoc, Finset.mul_sum]
      rw [hm2]; linarith
    have hstep_d := sum_S_step_le_stepNeighborhood (S := S) hψ Kd hKd_nn
    have hstep_d2 : ∑ y ∈ S₁, stepSup ψ y * ∑ d₁ : SignedDir, Kd y d₁ ≤
        ∑ y ∈ S₁, 16 * stepSup ψ y * siteH U y ^ 4 :=
      Finset.sum_le_sum fun y _ => by
        have hm := mul_le_mul_of_nonneg_left (hKd_sum y) (stepSup_nonneg hψ y)
        linarith
    have hS_to_S₁ : ∑ x ∈ S, 32 * ψ x * siteH U x ^ 4 =
        ∑ y ∈ S₁, 32 * ψ y * siteH U y ^ 4 := by
      refine Finset.sum_subset (fun x hx => mem_stepNeighborhood_self hx) fun y _ hy => ?_
      rw [hsupp y hy]; ring
    calc (1 / 16 : ℝ) * ∑ x ∈ S, ψ x * _
        ≤ (1 / 16 : ℝ) * ∑ x ∈ S,
            (32 * ψ x * siteH U x ^ 4 +
              2 * ∑ a : SignedDir, ψ x * Kd (stepSiteZ4 x a) (negDir a)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => htot_x x) (by norm_num)
      _ = (1 / 16 : ℝ) * (∑ y ∈ S₁, 32 * ψ y * siteH U y ^ 4 +
            2 * ∑ x ∈ S, ∑ a : SignedDir, ψ x * Kd (stepSiteZ4 x a) (negDir a)) := by
          rw [Finset.sum_add_distrib, hS_to_S₁, ← Finset.mul_sum]
      _ ≤ (1 / 16 : ℝ) * (∑ y ∈ S₁, 32 * ψ y * siteH U y ^ 4 +
            2 * ∑ y ∈ S₁, 16 * stepSup ψ y * siteH U y ^ 4) := by
          gcongr; exact le_trans hstep_d hstep_d2
      _ = ∑ y ∈ S₁, (2 * ψ y + 2 * stepSup ψ y) * siteH U y ^ 4 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  · -- Cubic spin term:
    let Ks (y : SiteZ4) (d₁ : SignedDir) : ℝ :=
      4 * ∑ d₂ : SignedDir, ∑ d₃ : SignedDir,
        Real.sqrt (quatMatNormSq (commMat U y d₁ d₂)) *
          Real.sqrt (quatMatNormSq (commMat U y d₂ d₃)) *
          Real.sqrt (quatMatNormSq (commMat U y d₁ d₃))
    have hKs_nn : ∀ y d₁, 0 ≤ Ks y d₁ := fun _ _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hpt_s : ∀ x : SiteZ4,
        ψ x * (∑ a : SignedDir, ∑ b : SignedDir, quatMatInner (spinMat U x a b) (commMat U x a b)) ≤
        ∑ a : SignedDir, ψ x * Ks (stepSiteZ4 x a) (negDir a) := fun x => by
      have hm := mul_le_mul_of_nonneg_left (spinMat_inner_commMat_le U x) (hψ x)
      refine le_trans hm (le_of_eq ?_)
      rw [← mul_assoc, mul_comm (ψ x) 4, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [Ks]; ring
    have hstep_s := sum_S_step_le_stepNeighborhood (S := S) hψ Ks hKs_nn
    calc (1 / 16 : ℝ) * ∑ x ∈ S, ψ x * _
        ≤ (1 / 16 : ℝ) * ∑ x ∈ S, ∑ a : SignedDir, ψ x * Ks (stepSiteZ4 x a) (negDir a) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt_s x) (by norm_num)
      _ ≤ (1 / 16 : ℝ) * ∑ y ∈ S₁, stepSup ψ y * ∑ d₁ : SignedDir, Ks y d₁ :=
          mul_le_mul_of_nonneg_left hstep_s (by norm_num)
      _ ≤ ∑ y ∈ S₁, ((8 / Real.sqrt 6) * stepSup ψ y) * siteH U y ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          have hv := spin_vertex_bound U y
          have hKs_eq : (1 / 16 : ℝ) * (∑ d₁ : SignedDir, Ks y d₁) =
              (1 / 4 : ℝ) * ∑ d₁ : SignedDir, ∑ d₂ : SignedDir, ∑ d₃ : SignedDir,
                Real.sqrt (quatMatNormSq (commMat U y d₁ d₂)) *
                  Real.sqrt (quatMatNormSq (commMat U y d₂ d₃)) *
                  Real.sqrt (quatMatNormSq (commMat U y d₁ d₃)) := by
            dsimp [Ks]; rw [← Finset.mul_sum]; ring
          have hm := mul_le_mul_of_nonneg_left (hKs_eq.trans_le hv) (stepSup_nonneg hψ y)
          linarith

/-- **Global Unweighted Quartic+Cubic Weitzenböck Inequality on `ℤ⁴`**:
For every stationary `SU(2)` configuration `U` on `ℤ⁴` (with zero plaquette-defect `δ` hypothesis),
`Summable (siteD U)` and
`∑'_x siteD U x ≤ 4 * ∑'_x siteH U x ^ 4 + (8 / √6) * ∑'_x siteH U x ^ 3`. -/
theorem tsum_siteD_le_quartic {U : LinkField (SUN 2)} (hstat : IsStationaryWilsonZ4 U) :
    Summable (siteD U) ∧
      (∑' x : SiteZ4, siteD U x) ≤
        4 * (∑' x : SiteZ4, siteH U x ^ 4) +
          (8 / Real.sqrt 6) * (∑' x : SiteZ4, siteH U x ^ 3) := by
  have hsum_D : Summable (siteD U) :=
    summable_siteD hstat (δ := 2) (fun p => plaquetteDefectZ4_le_two (by decide) U p)
  refine ⟨hsum_D, hsum_D.tsum_le_of_sum_le fun F => ?_⟩
  let H4 := ∑' x : SiteZ4, siteH U x ^ 4
  let H3 := ∑' x : SiteZ4, siteH U x ^ 3
  let RHS := 4 * H4 + (8 / Real.sqrt 6) * H3
  have hS_nn : 0 ≤ wilsonDefectActionZ4 U :=
    tsum_nonneg fun p => plaquetteDefectZ4_nonneg (by decide) U p
  let l1 (x : SiteZ4) : ℝ := ∑ i : Fin 4, |(x i : ℝ)|
  let B : ℕ := F.sup (fun x => ∑ i : Fin 4, (x i).natAbs)
  have hl1_F : ∀ x ∈ F, l1 x ≤ (B : ℝ) := by
    intro x hx
    have hnat : ∑ i : Fin 4, (x i).natAbs ≤ B :=
      Finset.le_sup (f := fun z : SiteZ4 => ∑ i : Fin 4, (z i).natAbs) hx
    have hcast : (∑ i : Fin 4, ((x i).natAbs : ℝ)) ≤ (B : ℝ) := by exact_mod_cast hnat
    refine le_trans (le_of_eq ?_) hcast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Int.natAbs_eq (x i) with h | h <;> rw [h] <;> push_cast <;> simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let K_num : ℝ := (B : ℝ) * (∑ x ∈ F, siteD U x) + 8 * wilsonDefectActionZ4 U + 1
  obtain ⟨N, hN⟩ := exists_nat_gt (K_num / ε + (B : ℝ))
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let τ (x : SiteZ4) : ℝ := max 0 (1 - l1 x / ((N : ℝ) + 1))
  let boxN : Finset SiteZ4 :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)
  have hτ_nn : ∀ x, 0 ≤ τ x := fun _ => le_max_left 0 _
  have hτ_le1 : ∀ x, τ x ≤ 1 := fun x => by
    dsimp [τ]; refine max_le (by norm_num) ?_
    have hl1_nn : 0 ≤ l1 x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdiv_nn : 0 ≤ l1 x / ((N : ℝ) + 1) := div_nonneg hl1_nn (le_of_lt hN1_pos)
    linarith
  have hτ_supp : ∀ x ∉ boxN, τ x = 0 := by
    intro x hx
    simp only [boxN, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and_or, not_le] at hx
    rcases hx with ⟨i₀, hi₀⟩
    have habs : (N : ℝ) + 1 < |(x i₀ : ℝ)| := by
      rcases hi₀ with hlt | hgt
      · have hle : x i₀ ≤ -(N : ℤ) - 2 := by omega
        have hr : (x i₀ : ℝ) ≤ -(N : ℝ) - 2 := by exact_mod_cast hle
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : (N : ℤ) + 2 ≤ x i₀ := by omega
        have hr : (N : ℝ) + 2 ≤ (x i₀ : ℝ) := by exact_mod_cast hge
        rw [abs_of_pos (by linarith)]; linarith
    have hl1_gt : (N : ℝ) + 1 < l1 x := by
      have hsub : |(x i₀ : ℝ)| ≤ l1 x :=
        Finset.single_le_sum (fun i _ => abs_nonneg (x i : ℝ)) (Finset.mem_univ i₀)
      linarith
    have hdiv : 1 < l1 x / ((N : ℝ) + 1) := (one_lt_div hN1_pos).mpr hl1_gt
    exact max_eq_left (by linarith)
  have hτ_lip : ∀ (x : SiteZ4) (i : Fin 4),
      |τ (shiftSiteZ4 x i) - τ x| ≤ 1 / ((N : ℝ) + 1) := by
    intro x i
    have hl1_diff : |l1 (shiftSiteZ4 x i) - l1 x| ≤ 1 := by
      have hdiff_eq : l1 (shiftSiteZ4 x i) - l1 x = |((x i : ℝ) + 1)| - |(x i : ℝ)| := by
        dsimp [l1]
        rw [← Finset.sum_sub_distrib,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have her : ∑ j ∈ Finset.univ.erase i, (|(shiftSiteZ4 x i j : ℝ)| - |(x j : ℝ)|) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp [shiftSiteZ4, Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [her, add_zero]; simp [shiftSiteZ4]
      rw [hdiff_eq]
      simpa using abs_abs_sub_abs_le_abs_sub ((x i : ℝ) + 1) (x i : ℝ)
    have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
      rw [abs_le]
      refine ⟨?_, ?_⟩ <;> cases le_total 0 a <;> cases le_total 0 b <;>
        simp only [max_eq_left, max_eq_right, *] <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    refine le_trans (hmax_lip _ _) ?_
    have hq : (1 - l1 (shiftSiteZ4 x i) / ((N : ℝ) + 1)) - (1 - l1 x / ((N : ℝ) + 1)) =
        -(l1 (shiftSiteZ4 x i) - l1 x) / ((N : ℝ) + 1) := by ring
    rw [hq, abs_div, abs_neg, abs_of_pos hN1_pos]
    exact div_le_div_of_nonneg_right hl1_diff (le_of_lt hN1_pos)
  have hw := site_weighted_weitzenbock_quartic_le hstat boxN τ hτ_nn hτ_supp
  let S₁ := stepNeighborhood boxN
  have hstep_le1 : ∀ x, stepSup τ x ≤ 1 := fun _ =>
    Finset.sup'_le _ _ fun _ _ => hτ_le1 _
  have hrhs_le : (∑ x ∈ S₁, (2 * τ x + 2 * stepSup τ x) * siteH U x ^ 4 +
      ∑ x ∈ S₁, ((8 / Real.sqrt 6) * stepSup τ x) * siteH U x ^ 3) ≤ RHS := by
    have h4_le : (∑ x ∈ S₁, (2 * τ x + 2 * stepSup τ x) * siteH U x ^ 4) ≤ 4 * H4 := by
      calc (∑ x ∈ S₁, (2 * τ x + 2 * stepSup τ x) * siteH U x ^ 4)
          ≤ ∑ x ∈ S₁, 4 * siteH U x ^ 4 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
              (by linarith [hτ_le1 x, hstep_le1 x]) (pow_nonneg (siteH_nonneg U x) 4)
        _ = 4 * ∑ x ∈ S₁, siteH U x ^ 4 := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * H4 := mul_le_mul_of_nonneg_left
            ((summable_siteH_fourth_uncond hstat.1).sum_le_tsum S₁ fun x _ =>
              pow_nonneg (siteH_nonneg U x) 4) (by norm_num)
    have h3_le : (∑ x ∈ S₁, ((8 / Real.sqrt 6) * stepSup τ x) * siteH U x ^ 3) ≤
        (8 / Real.sqrt 6) * H3 := by
      calc (∑ x ∈ S₁, ((8 / Real.sqrt 6) * stepSup τ x) * siteH U x ^ 3)
          ≤ ∑ x ∈ S₁, (8 / Real.sqrt 6) * siteH U x ^ 3 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
              (by
                have hs := hstep_le1 x
                have hc : (0 : ℝ) ≤ 8 / Real.sqrt 6 := by positivity
                nlinarith)
              (pow_nonneg (siteH_nonneg U x) 3)
        _ = (8 / Real.sqrt 6) * ∑ x ∈ S₁, siteH U x ^ 3 := (Finset.mul_sum _ _ _).symm
        _ ≤ (8 / Real.sqrt 6) * H3 := mul_le_mul_of_nonneg_left
            ((summable_siteH_cube_uncond hstat.1).sum_le_tsum S₁ fun x _ =>
              pow_nonneg (siteH_nonneg U x) 3) (by positivity)
    dsimp [RHS]; linarith
  have hgrad_ge : -(8 * wilsonDefectActionZ4 U / ((N : ℝ) + 1)) ≤
      (1 / 2 : ℝ) * ∑ x ∈ S₁, ∑ i : Fin 4,
        (τ (shiftSiteZ4 x i) - τ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := by
    have habs_le : ∑ x ∈ S₁, ∑ i : Fin 4,
        |(τ (shiftSiteZ4 x i) - τ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)| ≤
        (16 * wilsonDefectActionZ4 U) / ((N : ℝ) + 1) := by
      have hterm : ∀ (x : SiteZ4) (i : Fin 4),
          |(τ (shiftSiteZ4 x i) - τ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)| ≤
            (1 / ((N : ℝ) + 1)) * (siteH2 U (shiftSiteZ4 x i) + siteH2 U x) := by
        intro x i
        rw [abs_mul]
        refine mul_le_mul (hτ_lip x i) ?_ (abs_nonneg _) (by positivity)
        have h1 := siteH2_nonneg U (shiftSiteZ4 x i)
        have h2 := siteH2_nonneg U x
        rw [abs_le]; constructor <;> linarith
      calc ∑ x ∈ S₁, ∑ i : Fin 4, _
          ≤ ∑ x ∈ S₁, ∑ i : Fin 4,
              (1 / ((N : ℝ) + 1)) * (siteH2 U (shiftSiteZ4 x i) + siteH2 U x) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hterm x i
        _ = (1 / ((N : ℝ) + 1)) * ∑ i : Fin 4,
              ((∑ x ∈ S₁, siteH2 U (shiftSiteZ4 x i)) + (∑ x ∈ S₁, siteH2 U x)) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (1 / ((N : ℝ) + 1)) * ∑ _i : Fin 4,
              (2 * wilsonDefectActionZ4 U + 2 * wilsonDefectActionZ4 U) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            have hts2 := tsum_siteH2_eq_two_wilsonDefectActionZ4 hstat.1
            have hb2 : ∑ x ∈ S₁, siteH2 U x ≤ 2 * wilsonDefectActionZ4 U := by
              rw [← hts2]
              exact (summable_siteH2 hstat.1).sum_le_tsum S₁ fun x _ => siteH2_nonneg U x
            let embi : SiteZ4 ↪ SiteZ4 := (stepSiteEquiv (true, i)).toEmbedding
            have hb1 : ∑ x ∈ S₁, siteH2 U (shiftSiteZ4 x i) ≤ 2 * wilsonDefectActionZ4 U := by
              have hm : ∑ x ∈ S₁, siteH2 U (shiftSiteZ4 x i) = ∑ y ∈ S₁.map embi, siteH2 U y := by
                rw [Finset.sum_map]; rfl
              rw [hm, ← hts2]
              exact (summable_siteH2 hstat.1).sum_le_tsum _ fun y _ => siteH2_nonneg U y
            linarith
        _ = (16 * wilsonDefectActionZ4 U) / ((N : ℝ) + 1) := by simp; ring
    have hneg : -(∑ x ∈ S₁, ∑ i : Fin 4,
        |(τ (shiftSiteZ4 x i) - τ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x)|) ≤
        ∑ x ∈ S₁, ∑ i : Fin 4,
          (τ (shiftSiteZ4 x i) - τ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun _ _ => neg_le_of_abs_le (le_refl _)
    have hhalf_ge : -((16 * wilsonDefectActionZ4 U) / ((N : ℝ) + 1)) ≤
        ∑ x ∈ S₁, ∑ i : Fin 4,
          (τ (shiftSiteZ4 x i) - τ x) * (siteH2 U (shiftSiteZ4 x i) - siteH2 U x) :=
      le_trans (neg_le_neg habs_le) hneg
    have hdiv2 : -(8 * wilsonDefectActionZ4 U / ((N : ℝ) + 1)) =
        (1 / 2 : ℝ) * (-((16 * wilsonDefectActionZ4 U) / ((N : ℝ) + 1))) := by ring
    rw [hdiv2]
    exact mul_le_mul_of_nonneg_left hhalf_ge (by norm_num)
  have hBN : (B : ℝ) ≤ (N : ℝ) := by
    have hK_nn : 0 ≤ K_num / ε := by
      dsimp [K_num]
      have hF_nn : 0 ≤ ∑ x ∈ F, siteD U x := Finset.sum_nonneg fun x _ => siteD_nonneg U x
      positivity
    linarith
  have hF_sub : F ⊆ S₁ := by
    intro x hx
    refine mem_stepNeighborhood_self ?_
    simp only [boxN, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi_le : |(x i : ℝ)| ≤ (B : ℝ) :=
      le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (x j : ℝ)) (Finset.mem_univ i))
        (hl1_F x hx)
    have h1 : ((-(N : ℤ) - 1 : ℤ) : ℝ) ≤ (x i : ℝ) := by push_cast; linarith [(abs_le.mp hi_le).1]
    have h2 : (x i : ℝ) ≤ (((N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith [(abs_le.mp hi_le).2]
    exact ⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩
  have hF_le : (1 - (B : ℝ) / ((N : ℝ) + 1)) * (∑ x ∈ F, siteD U x) ≤
      ∑ x ∈ S₁, τ x * siteD U x := by
    calc (1 - (B : ℝ) / ((N : ℝ) + 1)) * (∑ x ∈ F, siteD U x)
        = ∑ x ∈ F, (1 - (B : ℝ) / ((N : ℝ) + 1)) * siteD U x := Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ F, τ x * siteD U x := Finset.sum_le_sum fun x hx => by
          refine mul_le_mul_of_nonneg_right ?_ (siteD_nonneg U x)
          refine le_trans ?_ (le_max_right 0 _)
          have hdiv := div_le_div_of_nonneg_right (hl1_F x hx) (le_of_lt hN1_pos)
          linarith
      _ ≤ ∑ x ∈ S₁, τ x * siteD U x :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun x _ _ =>
            mul_nonneg (hτ_nn x) (siteD_nonneg U x)
  have hcomb : ∑ x ∈ F, siteD U x ≤ RHS + K_num / ((N : ℝ) + 1) := by
    have h1 : (1 - (B : ℝ) / ((N : ℝ) + 1)) * (∑ x ∈ F, siteD U x) ≤
        RHS + 8 * wilsonDefectActionZ4 U / ((N : ℝ) + 1) := by linarith
    have hrew : (1 - (B : ℝ) / ((N : ℝ) + 1)) * (∑ x ∈ F, siteD U x) =
        (∑ x ∈ F, siteD U x) - ((B : ℝ) * (∑ x ∈ F, siteD U x)) / ((N : ℝ) + 1) := by ring
    have hextra : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    dsimp [K_num]
    rw [add_div, add_div]
    linarith
  have hK_lt : K_num / ((N : ℝ) + 1) ≤ ε := by
    have hgt : K_num / ε < (N : ℝ) + 1 := by
      have : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
      linarith
    rw [div_le_iff₀ hN1_pos]
    have hgt' := (div_lt_iff₀ hε).mp hgt
    linarith [mul_comm ε ((N : ℝ) + 1)]
  linarith

/-! ### 3. Unconditional Global Stationary Action Gap `S_def(U) > 2 / 7` (`> 51,428×` `#1776`) -/

/-- **Unconditional Small-Total-Action Vacuum Isolation on `ℤ⁴` (`S_def(U) ≤ 2 / 7`)**:
Every stationary `SU(2)` link configuration `U` on `ℤ⁴` with total Wilson defect action
`wilsonDefectActionZ4 U ≤ 2 / 7` (with zero pointwise plaquette-defect or chirality hypothesis)
is globally pure gauge. -/
theorem isPureGaugeZ4_of_stationary_action_le_two_sevenths
    (U : LinkField (SUN 2)) (hstat : IsStationaryWilsonZ4 U)
    (hS : wilsonDefectActionZ4 U ≤ 2 / 7) :
    IsPureGaugeZ4 U := by
  let S := wilsonDefectActionZ4 U
  have hS_nn : 0 ≤ S := tsum_nonneg fun p => plaquetteDefectZ4_nonneg (by decide) U p
  let M_inf : ℝ := Real.sqrt ((1 / 2 : ℝ) * S)
  have hM_nn : 0 ≤ M_inf := Real.sqrt_nonneg _
  have hf_nn : ∀ x : SiteZ4, 0 ≤ siteH U x := siteH_nonneg U
  have hf_le : ∀ x : SiteZ4, siteH U x ≤ M_inf :=
    siteH_le_sqrt_half_wilsonDefectActionZ4 hstat.1
  have hsum_f2 : Summable (fun x : SiteZ4 => siteH U x ^ 2) := by
    simp_rw [siteH_sq]; exact summable_siteH2 hstat.1
  have hf2_eq : (∑' x : SiteZ4, siteH U x ^ 2) = 2 * S := by
    simp_rw [siteH_sq]; exact tsum_siteH2_eq_two_wilsonDefectActionZ4 hstat.1
  obtain ⟨hsum_D, hD_quart⟩ := tsum_siteD_le_quartic hstat
  obtain ⟨hsum_df0, hdf_le0⟩ := tsum_weighted_siteH_diff_sq_le U (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) le_rfl (fun _ _ => by norm_num)
    (by simpa only [one_mul] using hsum_D)
  have hsum_df : Summable (fun x : SiteZ4 => ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2) := by
    simpa only [one_mul] using hsum_df0
  have hdf_le_D : (∑' x : SiteZ4, ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2) ≤
      ∑' x : SiteZ4, siteD U x := by
    simpa only [one_mul] using hdf_le0
  have hh4_le : (∑' x : SiteZ4, siteH U x ^ 4) ≤ M_inf * ∑' x : SiteZ4, siteH U x ^ 3 := by
    rw [← tsum_mul_left]
    exact (summable_siteH_fourth_uncond hstat.1).tsum_le_tsum
      (fun x => by
        calc siteH U x ^ 4 = siteH U x * siteH U x ^ 3 := by ring
          _ ≤ M_inf * siteH U x ^ 3 :=
              mul_le_mul_of_nonneg_right (hf_le x) (pow_nonneg (hf_nn x) 3))
      ((summable_siteH_cube_uncond hstat.1).mul_left M_inf)
  have hD_le_H3 : (∑' x : SiteZ4, siteD U x) ≤
      (4 * M_inf + 8 / Real.sqrt 6) * ∑' x : SiteZ4, siteH U x ^ 3 := by
    have h4 := mul_le_mul_of_nonneg_left hh4_le (by norm_num : (0 : ℝ) ≤ 4)
    linarith [hD_quart, h4]
  have hgn := (discrete_gagliardo_nirenberg_L3_Z4_hermite
    (α := 7 / 10) (by norm_num) (by norm_num) hf_nn hf_le hsum_f2 hsum_df).2
  rw [hf2_eq] at hgn
  let K3 : ℝ := ((6 * cGN4D) / (5 * (7 / 10 : ℝ))) * Real.sqrt (2 * S) +
    ((27 * (7 / 10 : ℝ)) / 70) * M_inf
  have hK3_nn : 0 ≤ K3 := by dsimp [K3]; positivity
  have hcontr : (∑' x : SiteZ4, siteH U x ^ 3) ≤
      (K3 * (4 * M_inf + 8 / Real.sqrt 6)) * ∑' x : SiteZ4, siteH U x ^ 3 := by
    calc (∑' x : SiteZ4, siteH U x ^ 3)
        ≤ K3 * (∑' x : SiteZ4, ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2) := hgn
      _ ≤ K3 * (∑' x : SiteZ4, siteD U x) := mul_le_mul_of_nonneg_left hdf_le_D hK3_nn
      _ ≤ K3 * ((4 * M_inf + 8 / Real.sqrt 6) * ∑' x : SiteZ4, siteH U x ^ 3) :=
          mul_le_mul_of_nonneg_left hD_le_H3 hK3_nn
      _ = (K3 * (4 * M_inf + 8 / Real.sqrt 6)) * ∑' x : SiteZ4, siteH U x ^ 3 := by ring
  -- Numerical certification that `K3 * (4 * M_inf + 8 / √6) < 1` for `S ≤ 2 / 7`:
  have hlt1 : K3 * (4 * M_inf + 8 / Real.sqrt 6) < 1 := by
    have hM_le : M_inf ≤ 378 / 1000 := by
      have h1 : (1 / 2 : ℝ) * S ≤ (378 / 1000 : ℝ) ^ 2 := by
        change (1 / 2 : ℝ) * wilsonDefectActionZ4 U ≤ _
        linarith [hS]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have h2S_le : Real.sqrt (2 * S) ≤ 756 / 1000 := by
      have h1 : 2 * S ≤ (756 / 1000 : ℝ) ^ 2 := by
        change 2 * wilsonDefectActionZ4 U ≤ _
        linarith [hS]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hpi_gt : (314 / 100 : ℝ) < Real.pi := by
      linarith [Real.pi_gt_d2]
    have hrt6_le : Real.sqrt 6 ≤ 245 / 100 := by
      have h1 : (6 : ℝ) ≤ (245 / 100 : ℝ) ^ 2 := by norm_num
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hrt6_ge : (2449 / 1000 : ℝ) ≤ Real.sqrt 6 := by
      have h1 : (2449 / 1000 : ℝ) ^ 2 ≤ 6 := by norm_num
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hcGN_le : cGN4D ≤ (6561 * (245 / 100 : ℝ)) / (65536 * (314 / 100 : ℝ)) := by
      unfold cGN4D
      have hnum : 6561 * Real.sqrt 6 ≤ 6561 * (245 / 100 : ℝ) := by linarith
      have hden : 65536 * (314 / 100 : ℝ) ≤ 65536 * Real.pi := by linarith
      exact div_le_div₀ (by norm_num) hnum (by norm_num) hden
    have hK3_le : K3 ≤
        ((6 * ((6561 * (245 / 100 : ℝ)) / (65536 * (314 / 100 : ℝ)))) / (5 * (7 / 10 : ℝ))) *
          (756 / 1000 : ℝ) + ((27 * (7 / 10 : ℝ)) / 70) * (378 / 1000 : ℝ) := by
      dsimp only [K3]
      have ha : ((6 * cGN4D) / (5 * (7 / 10 : ℝ))) * Real.sqrt (2 * S) ≤
          ((6 * ((6561 * (245 / 100 : ℝ)) / (65536 * (314 / 100 : ℝ)))) / (5 * (7 / 10 : ℝ))) *
            (756 / 1000 : ℝ) :=
        mul_le_mul
          (div_le_div_of_nonneg_right (by linarith [hcGN_le]) (by norm_num))
          h2S_le (Real.sqrt_nonneg _) (by norm_num)
      have hb : ((27 * (7 / 10 : ℝ)) / 70) * M_inf ≤
          ((27 * (7 / 10 : ℝ)) / 70) * (378 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hM_le (by norm_num)
      linarith
    have hW_le : 4 * M_inf + 8 / Real.sqrt 6 ≤ 4 * (378 / 1000 : ℝ) + 8 / (2449 / 1000 : ℝ) := by
      have hdiv : 8 / Real.sqrt 6 ≤ 8 / (2449 / 1000 : ℝ) :=
        div_le_div₀ (by norm_num) le_rfl (by norm_num) hrt6_ge
      linarith
    have hprod_le : K3 * (4 * M_inf + 8 / Real.sqrt 6) ≤
        (((6 * ((6561 * (245 / 100 : ℝ)) / (65536 * (314 / 100 : ℝ)))) / (5 * (7 / 10 : ℝ))) *
          (756 / 1000 : ℝ) + ((27 * (7 / 10 : ℝ)) / 70) * (378 / 1000 : ℝ)) *
        (4 * (378 / 1000 : ℝ) + 8 / (2449 / 1000 : ℝ)) :=
      mul_le_mul hK3_le hW_le (by positivity) (by norm_num)
    exact lt_of_le_of_lt hprod_le (by norm_num)
  exact isPureGaugeZ4_of_siteH_cube_contraction hstat.1 (δ := 2)
    (fun p => plaquetteDefectZ4_le_two (by decide) U p) hlt1 hcontr

/-- **Unconditional Global Stationary Wilson Defect Action Gap `S_def(U) > 2 / 7` on `ℤ⁴`**:
Every non-pure-gauge stationary `SU(2)` link configuration `U` on `ℤ⁴` (with zero pointwise
plaquette-defect or chirality hypothesis) satisfies `(2 / 7 : ℝ) < wilsonDefectActionZ4 U`
(a `> 51,428×` improvement over `#1776`'s `1 / 180000`, and `> 4×` above `1 / 14`). -/
theorem unconditional_stationary_action_gap_two_sevenths (U : LinkField (SUN 2))
    (hstat : IsStationaryWilsonZ4 U) (hnp : ¬ IsPureGaugeZ4 U) :
    (2 / 7 : ℝ) < wilsonDefectActionZ4 U := by
  by_contra hle
  rw [not_lt] at hle
  exact hnp (isPureGaugeZ4_of_stationary_action_le_two_sevenths U hstat hle)

/-- **Upgraded Minimal Non-Pure-Gauge Stationary Action Attainment on `ℤ⁴`**:
There exists a non-pure-gauge stationary `SU(2)` link configuration `U_min` on `ℤ⁴` attaining
the global infimum of `wilsonDefectActionZ4` over all non-pure-gauge stationary `SU(2)` fields,
with `(2 / 7 : ℝ) < wilsonDefectActionZ4 U_min ∧ wilsonDefectActionZ4 U_min ≤ 12`. -/
theorem exists_minimal_stationary_not_pureGauge_su2_upgraded :
    ∃ U_min : LinkField (SUN 2),
      IsStationaryWilsonZ4 U_min ∧ ¬ IsPureGaugeZ4 U_min ∧
        (2 / 7 : ℝ) < wilsonDefectActionZ4 U_min ∧
        wilsonDefectActionZ4 U_min ≤ 12 ∧
        ∀ U : LinkField (SUN 2),
          IsStationaryWilsonZ4 U → ¬ IsPureGaugeZ4 U →
            wilsonDefectActionZ4 U_min ≤ wilsonDefectActionZ4 U := by
  obtain ⟨U_min, hstat, hnp, _, hle12, hmin⟩ := exists_minimal_stationary_not_pureGauge_su2
  exact ⟨U_min, hstat, hnp,
    unconditional_stationary_action_gap_two_sevenths U_min hstat hnp, hle12, hmin⟩

end TruthMines.Results.YangMills4DStationaryGap
