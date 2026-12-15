module

public import TruthMines.TwinPrimeParityBarrier.SwitchedLinearSieveAndSmoothFourthMoment

/-!
# Exact Positive-Shift Collapse of the Residue-Averaged Type-II Fourth Moment and Unconditional Elimination of Asymmetric Short-Inner-Sum Boxes

This module proves two exact structural reductions on the residue-averaged Type-II fourth-moment
dispersion sum
`∑_{a ∈ unitResiduesMod e} fourthMomentProgressionOffDiag (residueFiber (Ioc X₁ X₂) e a) (residueFiber (Ioc Y₁ Y₂) e (partnerModTwo e a))`
for every odd modulus `e` (`e % 2 = 1`):

1. **Exact Positive-Shift Collapse (`positiveShiftBoxFourthMoment`,
   `residueAvg_fourthMoment_eq_positiveShiftBoxFourthMoment`)**:
   Summing over all coprime residue classes `a ∈ (ℤ/eℤ)^×` eliminates the residue parameter `a`
   completely and collapses the fourth-moment sum **with zero error** into pure `ℕ` positive-shift
   two-point Chowla correlations:
   `2 * ∑_{h = 1}^{(X₂ - X₁) / e} ∑_{x ∈ (X₁, X₂ - h * e]} (∑_{y ∈ (Y₁, Y₂], e ∣ x * y + 2} λ((x * y + 2) / e) * λ((x * y + 2) / e + h * y))^2`.

2. **Exact Residue-Averaged Duality & Unconditional Elimination of Short-Inner-Sum Boxes `V₂ < U₂`
   (`partnerModTwo_mem_unitResiduesMod`, `partnerModTwo_partnerModTwo`,
   `residueAvg_fourthMoment_duality_eq`, `residueAvg_fourthMoment_swap_le`,
   `residueAvg_le_of_longInnerSide_positiveShift`)**:
   Because `a ↦ partnerModTwo e a` is an involution on `unitResiduesMod e` for odd `e`, summing
   `offDiagFourthMoment_duality_eq` over `a ∈ unitResiduesMod e` transfers any asymmetric box with
   `V₂ < U₂` (where the inner progression over `v` is shorter than the outer `u` range, entering
   the `DualFourthMomentBarrier` `2 |V| ≤ |U|` regime) onto its swapped long-inner-sum dual
   `(V₁, V₂] × (U₁, U₂]` up to an explicit dual-diagonal transfer term bounded unconditionally by
   `(4 * e / (V₂ - V₁)) * ((U₂ - U₁)^2 * (V₂ - V₁)^2 / e^3)` — which decays like a power
   `O(N^{-(θ_{U₀} - θ_E)} (log N)^{18}) = o((1 + log N)^{-59})`. Consequently, the fourth-moment
   hypothesis is required **only on long-inner-sum boxes `X₂ ≤ Y₂`**.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Involution Symmetry of `partnerModTwo` on `unitResiduesMod` for Odd Moduli -/

/-- If `e` is odd (`e % 2 = 1`) and `e ∣ (x * y + 2)`, then both `x` and `y` are coprime to `e`. -/
theorem coprime_of_odd_of_dvd_mul_add_two
    {e x y : ℕ} (hodd : e % 2 = 1) (hdvd : e ∣ (x * y + 2)) :
    Nat.Coprime x e ∧ Nat.Coprime y e := by
  constructor
  · rw [Nat.Coprime]
    let g := Nat.gcd x e
    have hgx : g ∣ x := Nat.gcd_dvd_left x e
    have hge : g ∣ e := Nat.gcd_dvd_right x e
    have hg_xy : g ∣ x * y := dvd_mul_of_dvd_left hgx y
    have hg_sum : g ∣ (x * y + 2) := dvd_trans hge hdvd
    have hg2 : g ∣ 2 := (Nat.dvd_add_right hg_xy).mp hg_sum
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right x (by omega)
    rcases hge with ⟨k, hk⟩
    by_contra hne1
    have hg2_eq : g = 2 := by omega
    rw [hg2_eq] at hk
    omega
  · rw [Nat.Coprime]
    let g := Nat.gcd y e
    have hgy : g ∣ y := Nat.gcd_dvd_left y e
    have hge : g ∣ e := Nat.gcd_dvd_right y e
    have hg_xy : g ∣ x * y := dvd_mul_of_dvd_right hgy x
    have hg_sum : g ∣ (x * y + 2) := dvd_trans hge hdvd
    have hg2 : g ∣ 2 := (Nat.dvd_add_right hg_xy).mp hg_sum
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right y (by omega)
    rcases hge with ⟨k, hk⟩
    by_contra hne1
    have hg2_eq : g = 2 := by omega
    rw [hg2_eq] at hk
    omega

/-- For odd `e` (`e % 2 = 1`), `partnerModTwo e` maps `unitResiduesMod e` into `unitResiduesMod e`. -/
theorem partnerModTwo_mem_unitResiduesMod
    {e a : ℕ} (hodd : e % 2 = 1) (ha : a ∈ unitResiduesMod e) :
    partnerModTwo e a ∈ unitResiduesMod e := by
  have he : 1 ≤ e := by omega
  unfold unitResiduesMod at ha ⊢
  rcases Finset.mem_filter.mp ha with ⟨ha_rng, hcop_a⟩
  have hb_lt : partnerModTwo e a < e := partnerModTwo_lt he hcop_a
  have hdvd : e ∣ a * partnerModTwo e a + 2 :=
    (dvd_mul_add_two_iff_partnerModTwo (partnerModTwo e a) he hcop_a rfl).mpr
      (Nat.mod_eq_of_lt hb_lt)
  have hcop_b : Nat.Coprime (partnerModTwo e a) e :=
    (coprime_of_odd_of_dvd_mul_add_two hodd hdvd).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hcop_b⟩

/-- For odd `e` (`e % 2 = 1`), `partnerModTwo e` is an involution on `unitResiduesMod e`:
`partnerModTwo e (partnerModTwo e a) = a`. -/
theorem partnerModTwo_partnerModTwo
    {e a : ℕ} (hodd : e % 2 = 1) (ha : a ∈ unitResiduesMod e) :
    partnerModTwo e (partnerModTwo e a) = a := by
  have he : 1 ≤ e := by omega
  have hb_mem := partnerModTwo_mem_unitResiduesMod hodd ha
  unfold unitResiduesMod at ha hb_mem
  rcases Finset.mem_filter.mp ha with ⟨ha_rng, hcop_a⟩
  rcases Finset.mem_filter.mp hb_mem with ⟨hb_rng, hcop_b⟩
  have ha_lt : a < e := Finset.mem_range.mp ha_rng
  have hb_lt : partnerModTwo e a < e := Finset.mem_range.mp hb_rng
  have hdvd_ab : e ∣ a * partnerModTwo e a + 2 :=
    (dvd_mul_add_two_iff_partnerModTwo (partnerModTwo e a) he hcop_a rfl).mpr
      (Nat.mod_eq_of_lt hb_lt)
  have hdvd_ba : e ∣ partnerModTwo e a * a + 2 := by
    rwa [mul_comm]
  have hmod_a : a % e = partnerModTwo e (partnerModTwo e a) :=
    (dvd_mul_add_two_iff_partnerModTwo a he hcop_b rfl).mp hdvd_ba
  rw [Nat.mod_eq_of_lt ha_lt] at hmod_a
  exact hmod_a.symm

/-! ### Part 2: Exact Positive-Shift Box Collapse of the Residue-Averaged Fourth Moment -/

/-- Positive-shift two-point Chowla mean-square sum on `(X₁, X₂] × (Y₁, Y₂]` modulo `e`:
`2 * ∑_{h ∈ [1, (X₂ - X₁)/e]} ∑_{x ∈ (X₁, X₂ - h * e]} (∑_{y ∈ (Y₁, Y₂], e ∣ x * y + 2} λ((x * y + 2) / e) * λ((x * y + 2) / e + h * y))^2`. -/
noncomputable def positiveShiftBoxFourthMoment (X₁ X₂ Y₁ Y₂ e : ℕ) : ℝ :=
  2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
    ∑ x ∈ Finset.Ioc X₁ (X₂ - h * e),
      (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)),
        (liouvilleSign ((x * y + 2) / e) : ℝ) *
          (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)) ^ 2

lemma positiveShiftBoxFourthMoment_nonneg (X₁ X₂ Y₁ Y₂ e : ℕ) :
    0 ≤ positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e :=
  mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Auxiliary ordered-pair sum over `x₁ < x₂` in `Ioc X₁ X₂` with `x₁ % e = x₂ % e`. -/
private noncomputable def orderedCongruentPairSum (X₁ X₂ Y₁ Y₂ e : ℕ) : ℝ :=
  ∑ x₁ ∈ Finset.Ioc X₁ X₂,
    ∑ x₂ ∈ (Finset.Ioc X₁ X₂).filter (fun x₂ => x₁ < x₂ ∧ x₁ % e = x₂ % e),
      (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x₁ * y + 2)),
        (liouvilleSign (x₁ * y + 2) : ℝ) * (liouvilleSign (x₂ * y + 2) : ℝ)) ^ 2

private lemma dvd_sub_of_mod_eq {x₁ x₂ e : ℕ} (hmod : x₁ % e = x₂ % e) :
    e ∣ (x₂ - x₁) := by
  refine ⟨x₂ / e - x₁ / e, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have h1 : e * (x₁ / e) + x₁ % e = x₁ := Nat.div_add_mod x₁ e
  have h2 : e * (x₂ / e) + x₁ % e = x₂ := by rw [hmod]; exact Nat.div_add_mod x₂ e
  omega

private lemma orderedCongruentPairSum_eq_positiveShift
    {X₁ X₂ Y₁ Y₂ e : ℕ} (hX₁ : 1 ≤ X₁) (he : 1 ≤ e) :
    2 * orderedCongruentPairSum X₁ X₂ Y₁ Y₂ e =
      positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e := by
  unfold positiveShiftBoxFourthMoment orderedCongruentPairSum
  congr 1
  let P₁ : Finset (ℕ × ℕ) :=
    (Finset.Ioc X₁ X₂ ×ˢ Finset.Ioc X₁ X₂).filter (fun p => p.1 < p.2 ∧ p.1 % e = p.2 % e)
  let P₂ : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 ((X₂ - X₁) / e) ×ˢ Finset.Ioc X₁ X₂).filter (fun q => q.2 ≤ X₂ - q.1 * e)
  have hL_eq :
      (∑ x₁ ∈ Finset.Ioc X₁ X₂,
        ∑ x₂ ∈ (Finset.Ioc X₁ X₂).filter (fun x₂ => x₁ < x₂ ∧ x₁ % e = x₂ % e),
          (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x₁ * y + 2)),
            (liouvilleSign (x₁ * y + 2) : ℝ) * (liouvilleSign (x₂ * y + 2) : ℝ)) ^ 2) =
        ∑ p ∈ P₁,
          (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (p.1 * y + 2)),
            (liouvilleSign (p.1 * y + 2) : ℝ) * (liouvilleSign (p.2 * y + 2) : ℝ)) ^ 2 := by
    dsimp [P₁]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x₁ _ => by
      dsimp
      exact Finset.sum_filter _ _
  have hR_eq :
      (∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
        ∑ x ∈ Finset.Ioc X₁ (X₂ - h * e),
          (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)),
            (liouvilleSign ((x * y + 2) / e) : ℝ) *
              (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)) ^ 2) =
        ∑ q ∈ P₂,
          (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (q.2 * y + 2)),
            (liouvilleSign ((q.2 * y + 2) / e) : ℝ) *
              (liouvilleSign ((q.2 * y + 2) / e + q.1 * y) : ℝ)) ^ 2 := by
    dsimp [P₂]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun h hh => ?_
    dsimp
    have hh_hi : h ≤ (X₂ - X₁) / e := (Finset.mem_Icc.mp hh).2
    have hhe_le : h * e ≤ X₂ - X₁ := (Nat.le_div_iff_mul_le he).mp hh_hi
    have hfilt : (Finset.Ioc X₁ X₂).filter (fun x => x ≤ X₂ - h * e) =
        Finset.Ioc X₁ (X₂ - h * e) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_filter, hfilt]
  rw [hL_eq, hR_eq]
  refine Finset.sum_bij (fun p _ => ((p.2 - p.1) / e, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩ hp
    dsimp [P₁] at hp ⊢
    rcases Finset.mem_filter.mp hp with ⟨hprod, hlt, hmod⟩
    rcases Finset.mem_product.mp hprod with ⟨hx₁, hx₂⟩
    rcases Finset.mem_Ioc.mp hx₁ with ⟨hX₁_lt, hx₁_le⟩
    rcases Finset.mem_Ioc.mp hx₂ with ⟨_, hx₂_le⟩
    have hdvd_diff : e ∣ (x₂ - x₁) := dvd_sub_of_mod_eq hmod
    have hmul_diff : ((x₂ - x₁) / e) * e = x₂ - x₁ := Nat.div_mul_cancel hdvd_diff
    have hh_lo : 1 ≤ (x₂ - x₁) / e := by
      rcases Nat.eq_zero_or_pos ((x₂ - x₁) / e) with hzero | hpos
      · rw [hzero, zero_mul] at hmul_diff; omega
      · exact hpos
    have hh_hi : (x₂ - x₁) / e ≤ (X₂ - X₁) / e :=
      Nat.div_le_div_right (by omega)
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hh_lo, hh_hi⟩,
        Finset.mem_Ioc.mpr ⟨hX₁_lt, hx₁_le⟩⟩, ?_⟩
    dsimp
    omega
  · rintro ⟨x₁, x₂⟩ hp₁ ⟨x₁', x₂'⟩ hp₂ heq
    dsimp [P₁] at hp₁ hp₂ heq
    rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨hdiv_eq, rfl⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨_, hlt₁, hmod₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨_, hlt₂, hmod₂⟩
    dsimp at hlt₁ hmod₁ hlt₂ hmod₂
    have hm₁ := Nat.div_mul_cancel (dvd_sub_of_mod_eq hmod₁)
    have hm₂ := Nat.div_mul_cancel (dvd_sub_of_mod_eq hmod₂)
    rw [hdiv_eq] at hm₁
    have : x₂ = x₂' := by omega
    subst this; rfl
  · rintro ⟨h, x⟩ hq
    dsimp [P₂] at hq
    rcases Finset.mem_filter.mp hq with ⟨hprod, hx_hi⟩
    rcases Finset.mem_product.mp hprod with ⟨hh, hx⟩
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hh_hi⟩
    rcases Finset.mem_Ioc.mp hx with ⟨hX₁x, hx_le⟩
    dsimp at hx_hi
    have hhe_le : h * e ≤ X₂ - X₁ := (Nat.le_div_iff_mul_le he).mp hh_hi
    have hhe_pos : 1 ≤ h * e := Nat.mul_pos hh1 he
    refine ⟨(x, x + h * e), ?_, ?_⟩
    · dsimp [P₁]
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hX₁x, hx_le⟩,
          Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩, by dsimp; omega, ?_⟩
      dsimp
      rw [Nat.add_mul_mod_self_right]
    · dsimp
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ he]
  · rintro ⟨x₁, x₂⟩ hp
    dsimp [P₁] at hp ⊢
    rcases Finset.mem_filter.mp hp with ⟨hprod, hlt, hmod⟩
    rcases Finset.mem_product.mp hprod with ⟨hx₁, _⟩
    have hX₁_lt : X₁ < x₁ := (Finset.mem_Ioc.mp hx₁).1
    dsimp at hlt hmod
    let h : ℕ := (x₂ - x₁) / e
    have hx₂_eq : x₂ = x₁ + h * e := by
      have hm : h * e = x₂ - x₁ := Nat.div_mul_cancel (dvd_sub_of_mod_eq hmod)
      omega
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    have hdvd₁ : e ∣ (x₁ * y + 2) := (Finset.mem_filter.mp hy).2
    let m : ℕ := (x₁ * y + 2) / e
    have hm_mul : e * m = x₁ * y + 2 := Nat.mul_div_cancel' hdvd₁
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · rw [hm0, mul_zero] at hm_mul; omega
      · exact hpos
    have hx₂y : x₂ * y + 2 = e * (m + h * y) := by
      calc
        x₂ * y + 2 = (x₁ + h * e) * y + 2 := by rw [hx₂_eq]
        _ = (x₁ * y + 2) + e * (h * y) := by ring
        _ = e * m + e * (h * y) := by rw [hm_mul]
        _ = e * (m + h * y) := by ring
    have hx₁y : x₁ * y + 2 = e * m := hm_mul.symm
    rw [hx₁y, hx₂y,
      liouvilleSign_mul (by omega) (by omega),
      liouvilleSign_mul (by omega) (by omega)]
    push_cast
    have hsq_e : (liouvilleSign e : ℝ) * (liouvilleSign e : ℝ) = 1 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) (liouvilleSign_sq e)
      push_cast at this
      exact this
    have hdiv_back : (e * m) / e = m := Nat.mul_div_right m he
    rw [hdiv_back]
    calc
      ((liouvilleSign e : ℝ) * (liouvilleSign m : ℝ)) *
          ((liouvilleSign e : ℝ) * (liouvilleSign (m + h * y) : ℝ))
          = ((liouvilleSign e : ℝ) * (liouvilleSign e : ℝ)) *
              ((liouvilleSign m : ℝ) * (liouvilleSign (m + h * y) : ℝ)) := by ring
      _ = (liouvilleSign m : ℝ) * (liouvilleSign (m + h * y) : ℝ) := by
            rw [hsq_e, one_mul]

/-- **Exact Positive-Shift Box Collapse of the Residue-Averaged Type-II Fourth Moment**:
For every odd modulus `e` (`e % 2 = 1`), `1 ≤ X₁`, and any `X₂ Y₁ Y₂ : ℕ`, summing
`fourthMomentProgressionOffDiag` across all `a ∈ unitResiduesMod e` equals
`positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e` **with zero error**. -/
theorem residueAvg_fourthMoment_eq_positiveShiftBoxFourthMoment
    {X₁ X₂ Y₁ Y₂ e : ℕ} (hodd : e % 2 = 1) (hX₁ : 1 ≤ X₁) :
    (∑ a ∈ unitResiduesMod e,
      fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc X₁ X₂) e a)
        (residueFiber (Finset.Ioc Y₁ Y₂) e (partnerModTwo e a))) =
      positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e := by
  have he : 1 ≤ e := by omega
  rw [← orderedCongruentPairSum_eq_positiveShift hX₁ he]
  -- Rewrite each `a ∈ unitResiduesMod e` term via `offDiagFourthMoment_shiftedLiouville_eq`:
  have hfiber_eq : ∀ a ∈ unitResiduesMod e,
      fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc X₁ X₂) e a)
          (residueFiber (Finset.Ioc Y₁ Y₂) e (partnerModTwo e a)) =
        2 * ∑ x₁ ∈ residueFiber (Finset.Ioc X₁ X₂) e a,
          ∑ x₂ ∈ (residueFiber (Finset.Ioc X₁ X₂) e a).filter (fun x₂ => x₁ < x₂),
            (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x₁ * y + 2)),
              (liouvilleSign (x₁ * y + 2) : ℝ) * (liouvilleSign (x₂ * y + 2) : ℝ)) ^ 2 := by
    intro a ha
    unfold unitResiduesMod at ha
    rcases Finset.mem_filter.mp ha with ⟨ha_rng, hcop⟩
    have ha_lt : a < e := Finset.mem_range.mp ha_rng
    let U_a := residueFiber (Finset.Ioc X₁ X₂) e a
    let V_a := residueFiber (Finset.Ioc Y₁ Y₂) e (partnerModTwo e a)
    have hU_pos : ∀ u ∈ U_a, 1 ≤ u := by
      intro u hu
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
      omega
    rw [← offDiagFourthMoment_shiftedLiouville_eq U_a V_a hU_pos]
    unfold offDiagFourthMoment
    -- Split `U_a.erase x₁ = filter (< x₁) ∪ filter (x₁ <)` and fold the two symmetric halves:
    let F : ℕ → ℕ → ℝ := fun x₁ x₂ =>
      (∑ y ∈ V_a, (liouvilleSign (x₁ * y + 2) : ℝ) * (liouvilleSign (x₂ * y + 2) : ℝ)) ^ 2
    have hF_symm : ∀ x₁ x₂ : ℕ, F x₁ x₂ = F x₂ x₁ := by
      intro x₁ x₂
      dsimp [F]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hsplit : ∀ x₁ ∈ U_a,
        (∑ x₂ ∈ U_a.erase x₁, F x₁ x₂) =
          (∑ x₂ ∈ U_a.filter (fun x₂ => x₂ < x₁), F x₁ x₂) +
            (∑ x₂ ∈ U_a.filter (fun x₂ => x₁ < x₂), F x₁ x₂) := by
      intro x₁ _
      have hdisj : Disjoint (U_a.filter (fun x₂ => x₂ < x₁)) (U_a.filter (fun x₂ => x₁ < x₂)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have h1 := (Finset.mem_filter.mp hz1).2
        have h2 := (Finset.mem_filter.mp hz2).2
        omega
      have hunion : U_a.erase x₁ =
          U_a.filter (fun x₂ => x₂ < x₁) ∪ U_a.filter (fun x₂ => x₁ < x₂) := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        by_cases hz : z ∈ U_a
        · simp only [hz, true_and, and_true]; omega
        · simp [hz]
      rw [hunion, Finset.sum_union hdisj]
    change (∑ x₁ ∈ U_a, ∑ x₂ ∈ U_a.erase x₁, F x₁ x₂) = _
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hswap_half :
        (∑ x₁ ∈ U_a, ∑ x₂ ∈ U_a.filter (fun x₂ => x₂ < x₁), F x₁ x₂) =
          ∑ x₁ ∈ U_a, ∑ x₂ ∈ U_a.filter (fun x₂ => x₁ < x₂), F x₁ x₂ := by
      calc
        (∑ x₁ ∈ U_a, ∑ x₂ ∈ U_a.filter (fun x₂ => x₂ < x₁), F x₁ x₂)
            = ∑ x₁ ∈ U_a, ∑ x₂ ∈ U_a, if x₂ < x₁ then F x₁ x₂ else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ x₂ ∈ U_a, ∑ x₁ ∈ U_a, if x₂ < x₁ then F x₁ x₂ else 0 := Finset.sum_comm
        _ = ∑ x₂ ∈ U_a, ∑ x₁ ∈ U_a, if x₂ < x₁ then F x₂ x₁ else 0 :=
              Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => by
                rw [hF_symm x₁ x₂]
        _ = ∑ x₁ ∈ U_a, ∑ x₂ ∈ U_a.filter (fun x₂ => x₁ < x₂), F x₁ x₂ :=
              Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
    rw [hswap_half, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun x₁ hx₁ => Finset.sum_congr rfl fun x₂ _ => ?_
    have hx₁_mod : x₁ % e = a % e := by
      rw [(Finset.mem_filter.mp hx₁).2, Nat.mod_eq_of_lt ha_lt]
    have hV_eq : V_a = (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x₁ * y + 2)) := by
      ext y
      simp only [V_a, residueFiber, Finset.mem_filter]
      exact and_congr_right fun _ =>
        (dvd_mul_add_two_iff_partnerModTwo y he hcop hx₁_mod).symm
    dsimp [F]
    rw [hV_eq]
  rw [Finset.sum_congr rfl hfiber_eq, ← Finset.mul_sum]
  congr 1
  unfold orderedCongruentPairSum
  -- Collapse `∑_{a ∈ unitResiduesMod e} ∑_{x₁ ∈ U_a}` to `∑_{x₁ ∈ Ioc X₁ X₂}`, noting non-coprime
  -- `x₁` have `{y | e ∣ x₁ * y + 2} = ∅` (so squared sum = `0`):
  let G : ℕ → ℝ := fun x₁ =>
    ∑ x₂ ∈ (Finset.Ioc X₁ X₂).filter (fun x₂ => x₁ < x₂ ∧ x₁ % e = x₂ % e),
      (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x₁ * y + 2)),
        (liouvilleSign (x₁ * y + 2) : ℝ) * (liouvilleSign (x₂ * y + 2) : ℝ)) ^ 2
  have hinner_a : ∀ a ∈ unitResiduesMod e,
      (∑ x₁ ∈ residueFiber (Finset.Ioc X₁ X₂) e a,
        ∑ x₂ ∈ (residueFiber (Finset.Ioc X₁ X₂) e a).filter (fun x₂ => x₁ < x₂),
          (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x₁ * y + 2)),
            (liouvilleSign (x₁ * y + 2) : ℝ) * (liouvilleSign (x₂ * y + 2) : ℝ)) ^ 2) =
        ∑ x₁ ∈ residueFiber (Finset.Ioc X₁ X₂) e a, G x₁ := by
    intro a _
    refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
    have hx₁_mod : x₁ % e = a := (Finset.mem_filter.mp hx₁).2
    have hfilt_eq :
        (residueFiber (Finset.Ioc X₁ X₂) e a).filter (fun x₂ => x₁ < x₂) =
          (Finset.Ioc X₁ X₂).filter (fun x₂ => x₁ < x₂ ∧ x₁ % e = x₂ % e) := by
      ext x₂
      simp only [residueFiber, Finset.mem_filter, hx₁_mod]
      tauto
    dsimp [G]
    rw [hfilt_eq]
  rw [Finset.sum_congr rfl hinner_a]
  calc
    (∑ a ∈ unitResiduesMod e, ∑ x₁ ∈ residueFiber (Finset.Ioc X₁ X₂) e a, G x₁)
        = ∑ x₁ ∈ Finset.Ioc X₁ X₂, ∑ a ∈ unitResiduesMod e,
            if x₁ % e = a then G x₁ else 0 := by
          unfold residueFiber
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
    _ = ∑ x₁ ∈ Finset.Ioc X₁ X₂, G x₁ := by
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          by_cases hcop : Nat.Coprime x₁ e
          · have ha_mem : x₁ % e ∈ unitResiduesMod e := by
              unfold unitResiduesMod
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x₁ he), ?_⟩
              rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
              exact hcop
            rw [Finset.sum_eq_single (x₁ % e)]
            · simp
            · intro b _ hb_ne; simp [Ne.symm hb_ne]
            · intro hnot; exact absurd ha_mem hnot
          · have hsum0 : (∑ a ∈ unitResiduesMod e, if x₁ % e = a then G x₁ else 0) = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              have hcop_a : Nat.Coprime a e := (Finset.mem_filter.mp ha).2
              split_ifs with hmod
              · exfalso
                apply hcop
                have hcop_mod : Nat.Coprime (x₁ % e) e := hmod ▸ hcop_a
                rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
                exact hcop_mod
              · rfl
            rw [hsum0]
            -- Also `G x₁ = 0` because no `y` can satisfy `e ∣ x₁ * y + 2` when `¬ Coprime x₁ e`:
            have hempty : (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x₁ * y + 2)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro y _ hdvd
              exact hcop (coprime_of_odd_of_dvd_mul_add_two hodd hdvd).1
            dsimp [G]
            symm
            refine Finset.sum_eq_zero fun x₂ _ => ?_
            rw [hempty]
            simp

/-! ### Part 3: Residue-Averaged Duality & Unconditional Elimination of Asymmetric Boxes `V₂ < U₂` -/

/-- **Exact Residue-Averaged Fourth-Moment Duality**:
For every odd modulus `e` (`e % 2 = 1`), `1 ≤ U₁`, and `1 ≤ V₁`,
`∑_{a ∈ (ℤ/eℤ)^×} (|U_{e,a}| * |V_{e,ã}|^2 + fourthMomentProgressionOffDiag U_{e,a} V_{e,ã})`
equals the dual expression with `(U₁, U₂)` and `(V₁, V₂)` swapped. -/
theorem residueAvg_fourthMoment_duality_eq
    {U₁ U₂ V₁ V₂ e : ℕ} (hodd : e % 2 = 1) (hU₁ : 1 ≤ U₁) (hV₁ : 1 ≤ V₁) :
    (∑ a ∈ unitResiduesMod e,
      (((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
          ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ) ^ 2 +
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc U₁ U₂) e a)
          (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)))) =
      ∑ b ∈ unitResiduesMod e,
        (((residueFiber (Finset.Ioc V₁ V₂) e b).card : ℝ) *
            ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ) ^ 2 +
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc V₁ V₂) e b)
            (residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b))) := by
  let g : ℕ → ℝ := fun n => (liouvilleSign (n + 2) : ℝ)
  have hunit : ∀ x y : ℕ, g (x * y) ^ 2 = 1 := fun x y => by
    dsimp [g]; exact liouvilleSign_cast_sq (x * y + 2)
  have hpt : ∀ a ∈ unitResiduesMod e,
      (((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
          ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ) ^ 2 +
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc U₁ U₂) e a)
          (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))) =
        (((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ) *
            ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) ^ 2 +
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))
            (residueFiber (Finset.Ioc U₁ U₂) e a)) := by
    intro a _
    let U_a := residueFiber (Finset.Ioc U₁ U₂) e a
    let V_a := residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)
    have hU_pos : ∀ u ∈ U_a, 1 ≤ u := fun u hu => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1; omega
    have hV_pos : ∀ v ∈ V_a, 1 ≤ v := fun v hv => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1).1; omega
    rw [← offDiagFourthMoment_shiftedLiouville_eq U_a V_a hU_pos,
      ← offDiagFourthMoment_shiftedLiouville_eq V_a U_a hV_pos]
    exact offDiagFourthMoment_duality_eq U_a V_a g (fun u _ v _ => hunit u v)
  rw [Finset.sum_congr rfl hpt]
  refine Finset.sum_bij (fun a _ => partnerModTwo e a) ?_ ?_ ?_ ?_
  · intro a ha; exact partnerModTwo_mem_unitResiduesMod hodd ha
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 := partnerModTwo_partnerModTwo hodd ha₁
    have h2 := partnerModTwo_partnerModTwo hodd ha₂
    rw [← h1, ← h2, heq]
  · intro b hb
    exact ⟨partnerModTwo e b, partnerModTwo_mem_unitResiduesMod hodd hb,
      partnerModTwo_partnerModTwo hodd hb⟩
  · intro a ha
    rw [partnerModTwo_partnerModTwo hodd ha]

/-- **Unconditional Asymmetric-Box Dual Swap Bound (`4 * e / (V₂ - V₁)` Transfer)**:
Whenever `e % 2 = 1`, `1 ≤ U₁`, `1 ≤ V₁`, `e ≤ U₂ - U₁`, and `e ≤ V₂ - V₁`, swapping `(U₁, U₂)`
and `(V₁, V₂)` changes the residue-averaged fourth moment by at most
`((4 * (e : ℝ)) / (V₂ - V₁ : ℝ)) * (((U₂ - U₁ : ℕ) : ℝ)^2 * ((V₂ - V₁ : ℕ) : ℝ)^2 / (e : ℝ)^3)`. -/
theorem residueAvg_fourthMoment_swap_le
    {U₁ U₂ V₁ V₂ e : ℕ} (hodd : e % 2 = 1) (hU₁ : 1 ≤ U₁) (hV₁ : 1 ≤ V₁)
    (heU : e ≤ U₂ - U₁) (heV : e ≤ V₂ - V₁) :
    (∑ a ∈ unitResiduesMod e,
      fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc U₁ U₂) e a)
        (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))) ≤
      ((4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
        ((((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) +
      positiveShiftBoxFourthMoment V₁ V₂ U₁ U₂ e := by
  have he : 1 ≤ e := by omega
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hV_pos : (0 : ℝ) < ((V₂ - V₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (le_trans he heV)
  have hdual := residueAvg_fourthMoment_duality_eq (U₁ := U₁) (U₂ := U₂) (V₁ := V₁) (V₂ := V₂)
    hodd hU₁ hV₁
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    residueAvg_fourthMoment_eq_positiveShiftBoxFourthMoment hodd hV₁] at hdual
  have hL_nn : 0 ≤ ∑ a ∈ unitResiduesMod e,
      ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) *
        ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  -- Bound the dual diagonal sum `∑_{b ∈ unitResiduesMod e} |V_{e,b}| * |U_{e,b̃}|^2`:
  have hdiag_dual :
      (∑ b ∈ unitResiduesMod e,
        ((residueFiber (Finset.Ioc V₁ V₂) e b).card : ℝ) *
          ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ) ^ 2) ≤
        ((4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
          ((((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
    have heU_r : (e : ℝ) ≤ ((U₂ - U₁ : ℕ) : ℝ) := Nat.cast_le.mpr heU
    have heV_r : (e : ℝ) ≤ ((V₂ - V₁ : ℕ) : ℝ) := Nat.cast_le.mpr heV
    have hpt_le : ∀ b ∈ unitResiduesMod e,
        ((residueFiber (Finset.Ioc V₁ V₂) e b).card : ℝ) *
          ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ) ^ 2 ≤
        ((2 * ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ)) * (2 * ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ))) *
          ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ) := by
      intro b hb
      have hb_lt : b < e := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hcop_b : Nat.Coprime b e := (Finset.mem_filter.mp hb).2
      have hpb_lt : partnerModTwo e b < e := partnerModTwo_lt he hcop_b
      have hV_hi : ((residueFiber (Finset.Ioc V₁ V₂) e b).card : ℝ) ≤
          2 * ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) := by
        have hnat := (card_residueFiber_Ioc_bounds V₁ V₂ he hb_lt).2
        have h1 : (((V₂ - V₁) / e + 1 : ℕ) : ℝ) ≤ ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1 := by
          push_cast
          linarith [Nat.cast_div_le (m := V₂ - V₁) (n := e) (α := ℝ)]
        have h2 : ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1 ≤ 2 * ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ he_pos]
          have : (((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + 1) * (e : ℝ) =
              ((V₂ - V₁ : ℕ) : ℝ) + (e : ℝ) := by
            field_simp [ne_of_gt he_pos]
          rw [this]; linarith
        exact (Nat.cast_le.mpr hnat).trans (h1.trans h2)
      have hU_hi : ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ) ≤
          2 * ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ) := by
        have hnat := (card_residueFiber_Ioc_bounds U₁ U₂ he hpb_lt).2
        have h1 : (((U₂ - U₁) / e + 1 : ℕ) : ℝ) ≤ ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ) + 1 := by
          push_cast
          linarith [Nat.cast_div_le (m := U₂ - U₁) (n := e) (α := ℝ)]
        have h2 : ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ) + 1 ≤ 2 * ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ he_pos]
          have : (((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ) + 1) * (e : ℝ) =
              ((U₂ - U₁ : ℕ) : ℝ) + (e : ℝ) := by
            field_simp [ne_of_gt he_pos]
          rw [this]; linarith
        exact (Nat.cast_le.mpr hnat).trans (h1.trans h2)
      let cU : ℝ := ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ)
      calc
        ((residueFiber (Finset.Ioc V₁ V₂) e b).card : ℝ) * cU ^ 2
            = (((residueFiber (Finset.Ioc V₁ V₂) e b).card : ℝ) * cU) * cU := by ring
        _ ≤ ((2 * ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ)) * (2 * ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ))) * cU := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              exact mul_le_mul hV_hi hU_hi (Nat.cast_nonneg _) (by positivity)
    have hsum_pb :
        (∑ b ∈ unitResiduesMod e,
          ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ)) ≤
          ((U₂ - U₁ : ℕ) : ℝ) := by
      have hbij_sum :
          (∑ b ∈ unitResiduesMod e,
            ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ)) =
            ∑ a ∈ unitResiduesMod e,
              ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) := by
        refine Finset.sum_bij (fun b _ => partnerModTwo e b)
          (fun b hb => partnerModTwo_mem_unitResiduesMod hodd hb)
          (fun b₁ hb₁ b₂ hb₂ h => by
            rw [← partnerModTwo_partnerModTwo hodd hb₁,
              ← partnerModTwo_partnerModTwo hodd hb₂, h])
          (fun a ha => ⟨partnerModTwo e a, partnerModTwo_mem_unitResiduesMod hodd ha,
            partnerModTwo_partnerModTwo hodd ha⟩)
          (fun _ _ => rfl)
      rw [hbij_sum]
      have hnat := sum_unitResiduesMod_card_residueFiber_le (Finset.Ioc U₁ U₂) e
      have hcast : (∑ a ∈ unitResiduesMod e, ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ)) ≤
          ((Finset.Ioc U₁ U₂).card : ℝ) := by exact_mod_cast hnat
      rwa [Nat.card_Ioc] at hcast
    calc
      (∑ b ∈ unitResiduesMod e,
        ((residueFiber (Finset.Ioc V₁ V₂) e b).card : ℝ) *
          ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ) ^ 2)
          ≤ ∑ b ∈ unitResiduesMod e,
              ((2 * ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ)) * (2 * ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ))) *
                ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ) :=
            Finset.sum_le_sum hpt_le
      _ = ((2 * ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ)) * (2 * ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ))) *
            ∑ b ∈ unitResiduesMod e,
              ((residueFiber (Finset.Ioc U₁ U₂) e (partnerModTwo e b)).card : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ)) * (2 * ((U₂ - U₁ : ℕ) : ℝ) / (e : ℝ))) *
            ((U₂ - U₁ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_pb (by positivity)
      _ = ((4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
            ((((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
            field_simp [ne_of_gt he_pos, ne_of_gt hV_pos]
            ring
  linarith

/-- **Complete Elimination of Asymmetric Short-Inner-Sum Boxes (`V₂ < U₂`)**:
If a saving bound `η_shift` holds for `positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e` **only on
long-inner-sum boxes with `X₂ ≤ Y₂`**, then for **every** box `(U₁, U₂) × (V₁, V₂)` (regardless of
whether `U₂ ≤ V₂` or `V₂ < U₂`), the residue-averaged Type-II fourth moment is bounded with factor
`η_shift + (4 * e) / (V₂ - V₁)`. -/
theorem residueAvg_le_of_longInnerSide_positiveShift
    {U₁ U₂ V₁ V₂ e : ℕ} {η_shift : ℝ}
    (hodd : e % 2 = 1) (hU₁ : 1 ≤ U₁) (hV₁ : 1 ≤ V₁)
    (heU : e ≤ U₂ - U₁) (heV : e ≤ V₂ - V₁)
    (hlong :
      (U₂ ≤ V₂ →
        positiveShiftBoxFourthMoment U₁ U₂ V₁ V₂ e ≤
          η_shift * (((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) ∧
      (V₂ ≤ U₂ →
        positiveShiftBoxFourthMoment V₁ V₂ U₁ U₂ e ≤
          η_shift * (((V₂ - V₁ : ℕ) : ℝ) ^ 2 * ((U₂ - U₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3)) :
    (∑ a ∈ unitResiduesMod e,
      fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc U₁ U₂) e a)
        (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))) ≤
      (η_shift + (4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
        (((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
  have he : 1 ≤ e := by omega
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hV_pos : (0 : ℝ) < ((V₂ - V₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (le_trans he heV)
  by_cases hUV : U₂ ≤ V₂
  · rw [residueAvg_fourthMoment_eq_positiveShiftBoxFourthMoment hodd hU₁]
    have hextra_nn :
        0 ≤ ((4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
          ((((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
      positivity
    have h1 := hlong.1 hUV
    have hrew :
        (η_shift + (4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
          (((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 =
        η_shift * (((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 +
          ((4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
            ((((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
      ring
    linarith
  · have hVU : V₂ ≤ U₂ := by omega
    have hswap := residueAvg_fourthMoment_swap_le hodd hU₁ hV₁ heU heV
    have h2 := hlong.2 hVU
    have hcomm :
        (((V₂ - V₁ : ℕ) : ℝ) ^ 2 * ((U₂ - U₁ : ℕ) : ℝ) ^ 2) =
          (((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) := mul_comm _ _
    rw [hcomm] at h2
    have hrew :
        (η_shift + (4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
          (((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 =
        ((4 * (e : ℝ)) / ((V₂ - V₁ : ℕ) : ℝ)) *
          ((((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) +
        η_shift * (((U₂ - U₁ : ℕ) : ℝ) ^ 2 * ((V₂ - V₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
      ring
    linarith

end TruthMines.TwinPrimeParityBarrier
