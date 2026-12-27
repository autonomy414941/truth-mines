module

public import TruthMines.Results.QuinticDelPezzoOneThreeManin.CuspTruncation
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.OuterLattice
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.SieveWeight

/-!
# Positive-`y` Grid Shaving, `chamberKernelSlice` Regularity, and Inner Double Möbius Sieve

This module reduces `#(primChamber ch c B)` on each chamber (`ch = false` for Chamber 1,
`ch = true` for Chamber 2) to the box-centered completed inner sieve sum over pairwise disjoint
power-of-two integer grid squares `Q ∈ goodBoxes c B` in the upper half-plane `y = z.2 > 0`,
split into two disjoint small-divisor halves (`Half A` for `w₁` small and `Half B` for
`w₂ = |f_c(z)| / w₁` small), with total discrepancy `O_c(B (log B) log (log B))`.
-/

open Finset Real MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-! ### Section 1: Positive-`y` Symmetry Reduction and All-`M_k` Dyadic Shell Summations -/

/-- Upper half-plane primitive chamber `{p ∈ primChamber ch c B | 0 < p.1.2}`. -/
def primChamberPos (ch : Bool) (c : CubicCoeffs) (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (primChamber ch c B).filter (fun p => 0 < p.1.2)

lemma mem_primChamberPos {ch : Bool} {c : CubicCoeffs} {B : ℝ} {p : (ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ primChamberPos ch c B ↔ p ∈ primChamber ch c B ∧ 0 < p.1.2 :=
  Finset.mem_filter

/-- Simultaneous negation `(z, η) ↦ (-z, -η)` preserves `primChamber` and swaps `0 < z.2` with
`z.2 < 0`, while every `(z, η) ∈ primChamber ch c B` with `z.2 = 0` has `height2 z = 1 < 2`. -/
theorem abs_card_primChamber_sub_two_pos_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_pos : ℝ, 0 < C_pos ∧
      ∀ (ch : Bool) {B : ℝ}, 1 ≤ B →
        |((#(primChamber ch c B) : ℝ)) - 2 * ((#(primChamberPos ch c B) : ℝ))| ≤ C_pos * B := by
  obtain ⟨C_sm, hCsm_pos, hsm_bd⟩ := card_primChamber_small_z_le hc
  refine ⟨64 * C_sm, by positivity, fun ch {B} hB1 => ?_⟩
  let P_all := primChamber ch c B
  let P_pos := primChamberPos ch c B
  let P_neg := P_all.filter (fun p => p.1.2 < 0)
  let P_zero := P_all.filter (fun p => p.1.2 = 0)
  have hdisj_pn : Disjoint P_pos P_neg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hdisj_pz : Disjoint (P_pos ∪ P_neg) P_zero := by
    rw [Finset.disjoint_iff_ne]
    intro p hp q hq heq
    subst heq
    have hz0 : p.1.2 = 0 := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_union.mp hp with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hunion : P_all = (P_pos ∪ P_neg) ∪ P_zero := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, P_pos, P_neg, P_zero, primChamberPos]
    constructor
    · intro hp
      rcases lt_trichotomy p.1.2 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hp, hlt⟩)
      · exact Or.inr ⟨hp, heq⟩
      · exact Or.inl (Or.inl ⟨hp, hgt⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hcard_split : #P_all = #P_pos + #P_neg + #P_zero := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_pz, Finset.card_union_of_disjoint hdisj_pn] at h1
    exact h1
  have hneg_eq_pos : #P_neg = #P_pos := by
    refine Finset.card_bij
      (fun p _ => ((-p.1.1, -p.1.2), (-p.2.1, -p.2.2)))
      (fun p hp => ?_)
      (fun p₁ _ p₂ _ heq => ?_)
      (fun q hq => ?_)
    · obtain ⟨hp_mem, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hz_p, hη_p, hd_ne, hcmp, hden⟩ := mem_primChamber.mp hp_mem
      refine Finset.mem_filter.mpr ⟨mem_primChamber.mpr ?_, by dsimp; omega⟩
      have hz_p' : IsPrim2 (-p.1.1, -p.1.2) := by unfold IsPrim2 at hz_p ⊢; simpa using hz_p
      have hη_p' : IsPrim2 (-p.2.1, -p.2.2) := by unfold IsPrim2 at hη_p ⊢; simpa using hη_p
      have hd_eq : det2 (-p.1.1, -p.1.2) (-p.2.1, -p.2.2) = det2 p.1 p.2 := by
        unfold det2; ring
      have hht1 : height2 (-p.1.1, -p.1.2) = height2 p.1 := by unfold height2; simp
      have hht2 : height2 (-p.2.1, -p.2.2) = height2 p.2 := by unfold height2; simp
      have hw1 : w1Nat c (-p.1.1, -p.1.2) (-p.2.1, -p.2.2) = w1Nat c p.1 p.2 := by
        unfold w1Nat
        rw [hd_eq]
        have hcub : evalCubic c (-p.1.1) (-p.1.2) = -evalCubic c p.1.1 p.1.2 := by
          unfold evalCubic; ring
        rw [hcub, Int.natAbs_neg]
      have hden_eq : chamberDenom ch c ((-p.1.1 : ℤ), (-p.1.2 : ℤ)) ((-p.2.1 : ℤ), (-p.2.2 : ℤ)) =
          chamberDenom ch c (p.1.1, p.1.2) (p.2.1, p.2.2) := by
        have hsm := chamberDenom_smul ch c (-1) (-1) ((p.1.1 : ℝ), (p.1.2 : ℝ))
          ((p.2.1 : ℝ), (p.2.2 : ℝ))
        have ha1 : ((-1 : ℝ) * (p.1.1 : ℝ), (-1 : ℝ) * (p.1.2 : ℝ)) =
            (((-p.1.1 : ℤ) : ℝ), ((-p.1.2 : ℤ) : ℝ)) := by push_cast; ring_nf
        have ha2 : ((-1 : ℝ) * (p.2.1 : ℝ), (-1 : ℝ) * (p.2.2 : ℝ)) =
            (((-p.2.1 : ℤ) : ℝ), ((-p.2.2 : ℤ) : ℝ)) := by push_cast; ring_nf
        rw [ha1, ha2] at hsm
        linarith [show (-1 : ℝ) ^ 2 * (-1 : ℝ) ^ 2 = 1 by norm_num, hsm]
      refine ⟨hz_p', hη_p', by rwa [hd_eq], by rwa [hht1, hht2], by rwa [hden_eq, hw1]⟩
    · have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      have h11 : -p₁.1.1 = -p₂.1.1 := (Prod.mk.inj h1).1
      have h12 : -p₁.1.2 = -p₂.1.2 := (Prod.mk.inj h1).2
      have h21 : -p₁.2.1 = -p₂.2.1 := (Prod.mk.inj h2).1
      have h22 : -p₁.2.2 = -p₂.2.2 := (Prod.mk.inj h2).2
      ext <;> omega
    · obtain ⟨hq_mem, hgt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hz_p, hη_p, hd_ne, hcmp, hden⟩ := mem_primChamber.mp hq_mem
      refine ⟨((-q.1.1, -q.1.2), (-q.2.1, -q.2.2)), Finset.mem_filter.mpr ⟨mem_primChamber.mpr ?_, by dsimp; omega⟩, ?_⟩
      · have hz_p' : IsPrim2 (-q.1.1, -q.1.2) := by unfold IsPrim2 at hz_p ⊢; simpa using hz_p
        have hη_p' : IsPrim2 (-q.2.1, -q.2.2) := by unfold IsPrim2 at hη_p ⊢; simpa using hη_p
        have hd_eq : det2 (-q.1.1, -q.1.2) (-q.2.1, -q.2.2) = det2 q.1 q.2 := by
          unfold det2; ring
        have hht1 : height2 (-q.1.1, -q.1.2) = height2 q.1 := by unfold height2; simp
        have hht2 : height2 (-q.2.1, -q.2.2) = height2 q.2 := by unfold height2; simp
        have hw1 : w1Nat c (-q.1.1, -q.1.2) (-q.2.1, -q.2.2) = w1Nat c q.1 q.2 := by
          unfold w1Nat; rw [hd_eq]
          have hcub : evalCubic c (-q.1.1) (-q.1.2) = -evalCubic c q.1.1 q.1.2 := by
            unfold evalCubic; ring
          rw [hcub, Int.natAbs_neg]
        have hden_eq : chamberDenom ch c ((-q.1.1 : ℤ), (-q.1.2 : ℤ)) ((-q.2.1 : ℤ), (-q.2.2 : ℤ)) =
            chamberDenom ch c (q.1.1, q.1.2) (q.2.1, q.2.2) := by
          have hsm := chamberDenom_smul ch c (-1) (-1) ((q.1.1 : ℝ), (q.1.2 : ℝ))
            ((q.2.1 : ℝ), (q.2.2 : ℝ))
          have ha1 : ((-1 : ℝ) * (q.1.1 : ℝ), (-1 : ℝ) * (q.1.2 : ℝ)) =
              (((-q.1.1 : ℤ) : ℝ), ((-q.1.2 : ℤ) : ℝ)) := by push_cast; ring_nf
          have ha2 : ((-1 : ℝ) * (q.2.1 : ℝ), (-1 : ℝ) * (q.2.2 : ℝ)) =
              (((-q.2.1 : ℤ) : ℝ), ((-q.2.2 : ℤ) : ℝ)) := by push_cast; ring_nf
          rw [ha1, ha2] at hsm
          linarith [show (-1 : ℝ) ^ 2 * (-1 : ℝ) ^ 2 = 1 by norm_num, hsm]
        exact ⟨hz_p', hη_p', by rwa [hd_eq], by rwa [hht1, hht2], by rwa [hden_eq, hw1]⟩
      · ext <;> dsimp <;> omega
  have hzero_sub : P_zero ⊆ P_all.filter (fun p => height2 p.1 < 2) := by
    intro p hp
    obtain ⟨hp_mem, hz20⟩ := Finset.mem_filter.mp hp
    have hz_p := (mem_primChamber.mp hp_mem).1
    unfold IsPrim2 at hz_p
    rw [hz20, Int.natAbs_zero, Nat.gcd_zero_right] at hz_p
    have hht1 : height2 p.1 = 1 := by
      unfold height2; rw [hz20, hz_p, Int.natAbs_zero]; simp
    exact Finset.mem_filter.mpr ⟨hp_mem, by omega⟩
  have hzero_le : ((#P_zero : ℕ) : ℝ) ≤ 64 * C_sm * B := by
    have h1 : ((#P_zero : ℕ) : ℝ) ≤ ((#(P_all.filter (fun p => height2 p.1 < 2)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hzero_sub)
    have h2 : ((#(P_all.filter (fun p => height2 p.1 < 2)) : ℕ) : ℝ) ≤ C_sm * (2 : ℝ) ^ 6 * B :=
      hsm_bd ch hB1 (Z_min := 2) (by omega)
    calc ((#P_zero : ℕ) : ℝ) ≤ C_sm * (2 : ℝ) ^ 6 * B := h1.trans h2
      _ = 64 * C_sm * B := by ring
  have hdiff : ((#P_all : ℕ) : ℝ) - 2 * ((#P_pos : ℕ) : ℝ) = ((#P_zero : ℕ) : ℝ) := by
    have hc : ((#P_all : ℕ) : ℝ) = ((#P_pos : ℕ) : ℝ) + ((#P_neg : ℕ) : ℝ) + ((#P_zero : ℕ) : ℝ) := by
      exact_mod_cast hcard_split
    rw [hc, hneg_eq_pos]; ring
  rw [hdiff, abs_of_nonneg (Nat.cast_nonneg _)]
  exact hzero_le

instance instDecidableIsPrim2 (z : ℤ × ℤ) : Decidable (IsPrim2 z) := by
  unfold IsPrim2; infer_instance

/-- Outer height shell `{z ∈ [-2 Z₁, 2 Z₁]² | IsPrim2 z ∧ Z₁ ≤ height2 z < 2 Z₁}`. -/
def outerZShell (Z₁ : ℕ) : Finset (ℤ × ℤ) :=
  let N : ℤ := 2 * (Z₁ : ℤ)
  ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N)).filter
    (fun z => IsPrim2 z ∧ Z₁ ≤ height2 z ∧ height2 z < 2 * Z₁)

lemma mem_outerZShell {Z₁ : ℕ} {z : ℤ × ℤ} :
    z ∈ outerZShell Z₁ ↔ IsPrim2 z ∧ Z₁ ≤ height2 z ∧ height2 z < 2 * Z₁ := by
  unfold outerZShell
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨_, _, hhi⟩ := h
  have h1 : z.1.natAbs ≤ 2 * Z₁ := (le_max_left _ _).trans hhi.le
  have h2 : z.2.natAbs ≤ 2 * Z₁ := (le_max_right _ _).trans hhi.le
  have c1 : |z.1| ≤ 2 * (Z₁ : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h1
  have c2 : |z.2| ≤ 2 * (Z₁ : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp c1), Finset.mem_Icc.mpr (abs_le.mp c2)⟩

private lemma finset_sum_biUnion_le_nonneg' {α β : Type*} [DecidableEq β]
    (I : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ I.biUnion t, f x) ≤ ∑ i ∈ I, ∑ x ∈ t i, f x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc (∑ x ∈ t a ∪ s.biUnion t, f x)
        ≤ (∑ x ∈ t a, f x) + (∑ x ∈ s.biUnion t, f x) := by
          rw [← Finset.sum_union_inter]
          linarith [Finset.sum_nonneg (fun x (_ : x ∈ t a ∩ s.biUnion t) => hf x)]
      _ ≤ (∑ x ∈ t a, f x) + ∑ i ∈ s, ∑ x ∈ t i, f x := add_le_add le_rfl ih

/-- **All-`M_k` Summed Outer Shell Bound (`sum_outerZShell_window_le`)**:
Summing `sum_outerShell_window_le` over all dyadic cubic values `M_k = 2^m` (`|f_c(z)| < M_cut`)
for a fixed outer height shell `Z₁ ≥ 2` and divisor window `[W_lo, W_hi]` (`1 ≤ W_lo ≤ W_hi`) gives
`≤ C_zwin * B * (1 + ((M_cut ^ (1/3)) / Z₁) * (1 + log (W_hi / W_lo)))`. -/
theorem sum_outerZShell_window_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_zwin : ℝ, 0 < C_zwin ∧
      ∀ (ch : Bool) {B : ℝ}, 0 ≤ B →
        ∀ {Z₁ : ℕ}, 2 ≤ Z₁ →
          ∀ {M_cut W_lo W_hi : ℝ}, 1 ≤ M_cut → 1 ≤ W_lo → W_lo ≤ W_hi →
            (∑ z ∈ (outerZShell Z₁).filter
                (fun z => ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ M_cut),
              ∑ w₁ ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
                  (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi),
                ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
                    (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)) ≤
              C_zwin * B *
                (1 + (M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) := by
  obtain ⟨C_sh, hCsh_pos, hsh_bd⟩ := sum_outerShell_window_le hc
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  let r_m16 : ℝ := (2 : ℝ) ^ (-1 / 6 : ℝ)
  let r_13 : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hrm16_lt1 : r_m16 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrm16_nn : 0 ≤ r_m16 := Real.rpow_nonneg (by norm_num) _
  have hr13_gt1 : 1 < r_13 := Real.one_lt_rpow (by norm_num) (by norm_num)
  let N_hi : ℝ := (Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 4 : ℕ)
  let C_geom_a : ℝ := 1 / (1 - r_m16)
  let C_geom_b : ℝ := r_13 / (r_13 - 1)
  have hga_pos : 0 < C_geom_a := div_pos (by norm_num) (by linarith)
  have hgb_pos : 0 < C_geom_b := div_pos (by linarith) (by linarith)
  refine ⟨C_sh * (C_geom_a + N_hi + C_geom_b + 1), by positivity,
    fun ch {B} hB {Z₁} hZ₁ {M_cut W_lo W_hi} hMcut1 hWlo hWle => ?_⟩
  have hZ₁_pos : (0 : ℝ) < (Z₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWlo_pos : 0 < W_lo := zero_lt_one.trans_le hWlo
  have hlogW_nn : 0 ≤ Real.log (W_hi / W_lo) := Real.log_nonneg ((one_le_div hWlo_pos).mpr hWle)
  set m_top : ℕ := Nat.log 2 (Nat.floor (min M_cut (8 * coeffSum c * (Z₁ : ℝ) ^ 3)))
  let fibFn (z : ℤ × ℤ) : ℝ :=
    ∑ w₁ ∈ ((evalCubic c z.1 z.2).natAbs.divisors).filter
        (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi),
      ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
          (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)
  have hfib_nn : ∀ z, 0 ≤ fibFn z := fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcov : (outerZShell Z₁).filter (fun z => ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ M_cut) ⊆
      (Finset.range (m_top + 1)).biUnion (fun m => outerShell c Z₁ (2 ^ m)) := by
    intro z hz
    obtain ⟨hz_Z, hle_cut⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz_p, hz_lo, hz_hi⟩ := mem_outerZShell.mp hz_Z
    have hfn_pos : 1 ≤ (evalCubic c z.1 z.2).natAbs :=
      Int.natAbs_pos.mpr (evalCubic_ne_zero_of_noRatRoot hc (by
        intro h0; rw [h0] at hz_p; simp [IsPrim2] at hz_p))
    have hfn_le_8K : ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by
      have hr := abs_realCubic_le c (z.1, z.2)
      rw [max_abs_intCast_eq_height2 z] at hr
      have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
        unfold evalCubic realCubic; push_cast; ring
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
      simp only [Int.cast_abs, Int.cast_natCast] at h2
      have hht_le : (height2 z : ℝ) ≤ 2 * (Z₁ : ℝ) := by exact_mod_cast hz_hi.le
      calc ((evalCubic c z.1 z.2).natAbs : ℝ) = |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := by
            rw [← h1, h2]
        _ ≤ coeffSum c * (height2 z : ℝ) ^ 3 := hr
        _ ≤ coeffSum c * (2 * (Z₁ : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hht_le 3) (by linarith)
        _ = 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by ring
    have hfn_le_fl : (evalCubic c z.1 z.2).natAbs ≤
        Nat.floor (min M_cut (8 * coeffSum c * (Z₁ : ℝ) ^ 3)) :=
      Nat.le_floor (le_min hle_cut hfn_le_8K)
    set m : ℕ := Nat.log 2 (evalCubic c z.1 z.2).natAbs
    have hm_le : m ≤ m_top := Nat.log_mono_right hfn_le_fl
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le),
      mem_outerShell.mpr ⟨hz_p, hz_lo, hz_hi,
        Nat.pow_log_le_self 2 (by omega),
        by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _⟩⟩
  have hsum1 : (∑ m ∈ Finset.range (m_top + 1), (((2 ^ m : ℕ) : ℝ) ^ (-1 / 6 : ℝ))) ≤ C_geom_a := by
    have heq : ∀ m : ℕ, (((2 ^ m : ℕ) : ℝ) ^ (-1 / 6 : ℝ)) = r_m16 ^ m := fun m => by
      push_cast; dsimp [r_m16]
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        mul_comm (m : ℝ) (-1 / 6 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    simp_rw [heq, geom_sum_eq (ne_of_lt hrm16_lt1)]
    dsimp [C_geom_a]
    have hneg : r_m16 - 1 < 0 := by linarith
    have hpos : 0 < 1 - r_m16 := by linarith
    have h1 : (r_m16 ^ (m_top + 1) - 1) / (r_m16 - 1) = (1 - r_m16 ^ (m_top + 1)) / (1 - r_m16) := by
      rw [show r_m16 ^ (m_top + 1) - 1 = -(1 - r_m16 ^ (m_top + 1)) by ring,
        show r_m16 - 1 = -(1 - r_m16) by ring, neg_div_neg_eq]
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hrm16_nn (m_top + 1)]) hpos.le
  have hsum2 : (∑ m ∈ Finset.range (m_top + 1),
      (if (Z₁ : ℝ) ^ 3 / 4 < ((2 ^ m : ℕ) : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0)) ≤ N_hi := by
    let S_hi := (Finset.range (m_top + 1)).filter (fun m => (Z₁ : ℝ) ^ 3 / 4 < ((2 ^ m : ℕ) : ℝ))
    rw [← Finset.sum_filter]
    have hZ_inv_le1 : (Z₁ : ℝ) ^ (-1 / 6 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ Z₁)) (by norm_num)
    have hcard_S : ((#S_hi : ℕ) : ℝ) ≤ N_hi := by
      by_cases hemp : S_hi = ∅
      · rw [hemp, Finset.card_empty, Nat.cast_zero]; dsimp [N_hi]; positivity
      · set m_lo : ℕ := Nat.log 2 (Z₁ ^ 3 / 4)
        have hsub_Icc : S_hi ⊆ Finset.Icc m_lo m_top := by
          intro m hm
          obtain ⟨hm_r, hm_gt⟩ := Finset.mem_filter.mp hm
          refine Finset.mem_Icc.mpr ⟨?_, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_r)⟩
          by_contra hlt
          push Not at hlt
          have hpow_le : 2 ^ (m + 1) ≤ 2 ^ m_lo := Nat.pow_le_pow_right (by norm_num) hlt
          have hZ3_ge : 2 ≤ Z₁ ^ 3 / 4 := by
            have : 8 ≤ Z₁ ^ 3 := Nat.pow_le_pow_left hZ₁ 3
            omega
          have hlog_le : 2 ^ m_lo ≤ Z₁ ^ 3 / 4 := Nat.pow_log_le_self 2 (by omega)
          have hcast_le : ((2 ^ m : ℕ) : ℝ) ≤ ((Z₁ ^ 3 / 4 : ℕ) : ℝ) := by
            have : 2 ^ m ≤ Z₁ ^ 3 / 4 :=
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)).trans (hpow_le.trans hlog_le)
            exact_mod_cast this
          have hdiv_le : ((Z₁ ^ 3 / 4 : ℕ) : ℝ) ≤ (Z₁ : ℝ) ^ 3 / 4 := by
            have h1 : ((Z₁ ^ 3 / 4) * 4 : ℕ) ≤ Z₁ ^ 3 := Nat.div_mul_le_self _ 4
            have hr : (((Z₁ ^ 3 / 4) * 4 : ℕ) : ℝ) ≤ ((Z₁ ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr h1
            push_cast at hr; linarith
          linarith
        have hdiff_m : m_top - m_lo ≤ Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 3 := by
          have h2mtop : ((2 ^ m_top : ℕ) : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by
            have hmin_nn : 0 ≤ min M_cut (8 * coeffSum c * (Z₁ : ℝ) ^ 3) :=
              le_min (by linarith) (by positivity)
            have hfl_pos : 1 ≤ Nat.floor (min M_cut (8 * coeffSum c * (Z₁ : ℝ) ^ 3)) := by
              refine Nat.le_floor ?_
              have h8Z : (8 : ℝ) ≤ (Z₁ : ℝ) ^ 3 := by
                have : 8 ≤ Z₁ ^ 3 := Nat.pow_le_pow_left hZ₁ 3
                exact_mod_cast this
              have h8K : (1 : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by
                calc (1 : ℝ) ≤ 8 * 1 * 8 := by norm_num
                  _ ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hK1 (by norm_num)) h8Z
                        (by norm_num) (by positivity)
              exact_mod_cast le_min hMcut1 h8K
            have h1 : 2 ^ m_top ≤ Nat.floor (min M_cut (8 * coeffSum c * (Z₁ : ℝ) ^ 3)) :=
              Nat.pow_log_le_self 2 (by omega)
            exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le hmin_nn).trans (min_le_right _ _))
          have h2mlo : (Z₁ : ℝ) ^ 3 / 4 < ((2 ^ (m_lo + 2) : ℕ) : ℝ) := by
            have h1 : Z₁ ^ 3 / 4 < 2 ^ (m_lo + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
            have h2 : Z₁ ^ 3 < 4 * (Z₁ ^ 3 / 4 + 1) := by omega
            have h3 : Z₁ ^ 3 < 4 * 2 ^ (m_lo + 1) := by omega
            have h4 : Z₁ ^ 3 ≤ 2 ^ (m_lo + 3) := by
              have : 4 * 2 ^ (m_lo + 1) = 2 ^ (m_lo + 3) := by ring
              omega
            have hr : ((Z₁ ^ 3 : ℕ) : ℝ) ≤ ((2 ^ (m_lo + 3) : ℕ) : ℝ) := Nat.cast_le.mpr h4
            push_cast at hr ⊢
            have : (2 : ℝ) ^ (m_lo + 3) = 2 * (2 : ℝ) ^ (m_lo + 2) := by ring
            linarith [show (0 : ℝ) < (2 : ℝ) ^ (m_lo + 2) by positivity]
          have hpow_rat : 2 ^ m_top < 2 ^ (m_lo + 2 + (Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 1)) := by
            have hceil_lt : 32 * coeffSum c < ((2 ^ (Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 1) : ℕ) : ℝ) := by
              have h1 : (32 * coeffSum c) ≤ (Nat.ceil (32 * coeffSum c) : ℝ) := Nat.le_ceil _
              have h2 : Nat.ceil (32 * coeffSum c) < 2 ^ (Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
              exact lt_of_le_of_lt h1 (by exact_mod_cast h2)
            have hr_lt : ((2 ^ m_top : ℕ) : ℝ) <
                ((2 ^ (m_lo + 2) : ℕ) : ℝ) * ((2 ^ (Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 1) : ℕ) : ℝ) := by
              calc ((2 ^ m_top : ℕ) : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := h2mtop
                _ = (32 * coeffSum c) * ((Z₁ : ℝ) ^ 3 / 4) := by ring
                _ < ((2 ^ (Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 1) : ℕ) : ℝ) *
                      ((2 ^ (m_lo + 2) : ℕ) : ℝ) :=
                    mul_lt_mul'' hceil_lt h2mlo (by positivity) (by positivity)
                _ = _ := mul_comm _ _
            rw [← Nat.cast_mul, ← pow_add] at hr_lt
            exact_mod_cast hr_lt
          have hlt_exp : m_top < m_lo + 2 + (Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 1) :=
            (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_rat
          omega
        have hcard_le : #S_hi ≤ m_top + 1 - m_lo := by
          have := Finset.card_le_card hsub_Icc
          rw [Nat.card_Icc] at this; exact this
        have hnat : #S_hi ≤ Nat.log 2 (Nat.ceil (32 * coeffSum c)) + 4 := by omega
        dsimp [N_hi]; exact_mod_cast hnat
    calc (∑ _m ∈ S_hi, (Z₁ : ℝ) ^ (-1 / 6 : ℝ))
        ≤ ∑ _m ∈ S_hi, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hZ_inv_le1
      _ = ((#S_hi : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ N_hi := hcard_S
  have hsum3 : (∑ m ∈ Finset.range (m_top + 1), (((2 ^ m : ℕ) : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ))) ≤
      C_geom_b * (M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) := by
    have heq : ∀ m : ℕ, (((2 ^ m : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = r_13 ^ m := fun m => by
      push_cast; dsimp [r_13]
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        mul_comm (m : ℝ) (1 / 3 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [← Finset.sum_div]
    simp_rw [heq]
    rw [geom_sum_eq hr13_gt1.ne', div_eq_mul_inv]
    have h2mtop_le : ((2 ^ m_top : ℕ) : ℝ) ≤ M_cut := by
      have hmin_nn : 0 ≤ min M_cut (8 * coeffSum c * (Z₁ : ℝ) ^ 3) :=
        le_min (by linarith) (by positivity)
      have hfl_pos : 1 ≤ Nat.floor (min M_cut (8 * coeffSum c * (Z₁ : ℝ) ^ 3)) := by
        refine Nat.le_floor ?_
        have h8Z : (8 : ℝ) ≤ (Z₁ : ℝ) ^ 3 := by
          have : 8 ≤ Z₁ ^ 3 := Nat.pow_le_pow_left hZ₁ 3
          exact_mod_cast this
        have h8K : (1 : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by
          calc (1 : ℝ) ≤ 8 * 1 * 8 := by norm_num
            _ ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hK1 (by norm_num)) h8Z
                  (by norm_num) (by positivity)
        exact_mod_cast le_min hMcut1 h8K
      have h1 : 2 ^ m_top ≤ Nat.floor (min M_cut (8 * coeffSum c * (Z₁ : ℝ) ^ 3)) :=
        Nat.pow_log_le_self 2 (by omega)
      exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le hmin_nn).trans (min_le_left _ _))
    have hrm_le : r_13 ^ m_top ≤ M_cut ^ (1 / 3 : ℝ) := by
      rw [← heq m_top]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) h2mtop_le (by norm_num)
    have hnum_le : r_13 ^ (m_top + 1) - 1 ≤ r_13 * M_cut ^ (1 / 3 : ℝ) := by
      rw [pow_succ']
      linarith [mul_le_mul_of_nonneg_left hrm_le (by linarith : 0 ≤ r_13)]
    dsimp [C_geom_b]
    calc ((r_13 ^ (m_top + 1) - 1) / (r_13 - 1)) * (Z₁ : ℝ)⁻¹
        ≤ ((r_13 * M_cut ^ (1 / 3 : ℝ)) / (r_13 - 1)) * (Z₁ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le (by linarith)) (by positivity)
      _ = (r_13 / (r_13 - 1)) * (M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) := by ring
  calc (∑ z ∈ (outerZShell Z₁).filter
          (fun z => ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ M_cut), fibFn z)
      ≤ ∑ m ∈ Finset.range (m_top + 1), ∑ z ∈ outerShell c Z₁ (2 ^ m), fibFn z :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun z _ _ => hfib_nn z).trans
          (finset_sum_biUnion_le_nonneg' _ _ _ hfib_nn)
    _ ≤ ∑ m ∈ Finset.range (m_top + 1),
          C_sh * B *
            ((((2 ^ m : ℕ) : ℝ) ^ (-1 / 6 : ℝ)) +
              (if (Z₁ : ℝ) ^ 3 / 4 < ((2 ^ m : ℕ) : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0) +
              (((2 ^ m : ℕ) : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) :=
        Finset.sum_le_sum fun m _ => hsh_bd ch hB hZ₁ Nat.one_le_two_pow hWlo hWle
    _ = C_sh * B *
          ((∑ m ∈ Finset.range (m_top + 1), (((2 ^ m : ℕ) : ℝ) ^ (-1 / 6 : ℝ))) +
            (∑ m ∈ Finset.range (m_top + 1),
              (if (Z₁ : ℝ) ^ 3 / 4 < ((2 ^ m : ℕ) : ℝ) then (Z₁ : ℝ) ^ (-1 / 6 : ℝ) else 0)) +
            (∑ m ∈ Finset.range (m_top + 1), (((2 ^ m : ℕ) : ℝ) ^ (1 / 3 : ℝ) / (Z₁ : ℝ))) *
              (1 + Real.log (W_hi / W_lo))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ C_sh * B *
          (C_geom_a + N_hi +
            (C_geom_b * (M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ))) * (1 + Real.log (W_hi / W_lo))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsum1 hsum2)
          (mul_le_mul_of_nonneg_right hsum3 (by linarith))) (mul_nonneg hCsh_pos.le hB)
    _ ≤ C_sh * (C_geom_a + N_hi + C_geom_b + 1) * B *
          (1 + (M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) := by
        refine sub_nonneg.mp ?_
        have hX_nn : 0 ≤ (M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo)) :=
          mul_nonneg (by positivity) (by linarith)
        have hNh_nn : 0 ≤ N_hi := by dsimp [N_hi]; positivity
        have hid_diff :
            C_sh * (C_geom_a + N_hi + C_geom_b + 1) * B *
              (1 + (M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo))) -
            C_sh * B *
              (C_geom_a + N_hi +
                (C_geom_b * (M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ))) * (1 + Real.log (W_hi / W_lo))) =
            C_sh * B * ((C_geom_b + 1) +
              (C_geom_a + N_hi + 1) *
                ((M_cut ^ (1 / 3 : ℝ) / (Z₁ : ℝ)) * (1 + Real.log (W_hi / W_lo)))) := by ring
        rw [hid_diff]
        exact mul_nonneg (mul_nonneg hCsh_pos.le hB) (add_nonneg (by linarith)
          (mul_nonneg (by linarith) hX_nn))

/-- **Large-Slope Outer Shell Bound (`sum_outerZShell_large_slope_le`)**:
For `Z₁ ≥ 2` and any slope threshold `U_cut ≥ 2 * coeffSum c`, summing the inner fiber cardinality
over `z ∈ outerZShell Z₁` with `0 < z.2` and `U_cut < |(z.1 : ℝ) / (z.2 : ℝ)|` and all divisors
`w₁ ∣ |f_c(z)|` gives `≤ C_sl * B * (Z₁ ^ (-1/6) + U_cut ^ (-2/3) * (1 + log Z₁))`. -/
theorem sum_outerZShell_large_slope_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_sl : ℝ, 0 < C_sl ∧
      ∀ (ch : Bool) {B : ℝ}, 0 ≤ B →
        ∀ {Z₁ : ℕ}, 2 ≤ Z₁ →
          ∀ {U_cut : ℝ}, 2 * coeffSum c ≤ U_cut →
            (∑ z ∈ (outerZShell Z₁).filter
                (fun z => 0 < z.2 ∧ U_cut < |(z.1 : ℝ) / (z.2 : ℝ)|),
              ∑ w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors,
                ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
                    (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)) ≤
              C_sl * B * ((Z₁ : ℝ) ^ (-1 / 6 : ℝ) + U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ))) := by
  obtain ⟨C_slice, hCs_pos, _, hslice_tail⟩ := exists_chamberKernelSlice_le c
  obtain ⟨C_ν1, hCν1_pos, hsum_ν1⟩ := sum_nuCubic_le hc
  obtain ⟨C_νi, hCνi_pos, hsum_νi⟩ := sum_nuCubic_div_interval_le hc
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  let r13 : ℝ := (2 : ℝ) ^ (-1 / 3 : ℝ)
  let r23 : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hr13_lt1 : r13 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr13_nn : 0 ≤ r13 := Real.rpow_nonneg (by norm_num) _
  have hr23_gt1 : 1 < r23 := Real.one_lt_rpow (by norm_num) (by norm_num)
  let C_wt : ℝ := 2 * C_slice + 132
  let C_g1 : ℝ := 1 / (1 - r13)
  let C_g2 : ℝ := 4 * r23 / (r23 - 1)
  have hg1_pos : 0 < C_g1 := div_pos (by norm_num) (by linarith)
  have hg2_pos : 0 < C_g2 := div_pos (by linarith) (by linarith)
  have hlog8K_nn : 0 ≤ Real.log (8 * coeffSum c) := Real.log_nonneg (by linarith)
  let C_sl : ℝ := 4 * C_wt *
    (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * C_g1 +
      32 * C_νi * (2 + Real.log (8 * coeffSum c)) * C_g2)
  refine ⟨C_sl, by dsimp [C_sl, C_wt]; positivity,
    fun ch {B} hB {Z₁} hZ₁ {U_cut} hUcut => ?_⟩
  have hZ₁_pos : (0 : ℝ) < (Z₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_pos : 0 < U_cut := by linarith
  have hlogZ_nn : 0 ≤ Real.log (Z₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z₁))
  let F_sl := (outerZShell Z₁).filter (fun z => 0 < z.2 ∧ U_cut < |(z.1 : ℝ) / (z.2 : ℝ)|)
  change (∑ z ∈ F_sl, _) ≤ _
  by_cases hemp : F_sl = ∅
  · rw [hemp, Finset.sum_empty]; dsimp [C_sl, C_wt]; positivity
  · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hw₀_Z, hw₀_y, hw₀_u⟩ := Finset.mem_filter.mp hw₀
    obtain ⟨_, _, hw₀_hi⟩ := mem_outerZShell.mp hw₀_Z
    have hY_ub_ge1 : 1 ≤ 2 * (Z₁ : ℝ) / U_cut := by
      have hy1 : (1 : ℝ) ≤ (w₀.2 : ℝ) := by exact_mod_cast hw₀_y
      have hy_r_pos : (0 : ℝ) < (w₀.2 : ℝ) := by linarith
      have hx_le : |(w₀.1 : ℝ)| ≤ 2 * (Z₁ : ℝ) :=
        (le_max_left _ |(w₀.2 : ℝ)|).trans (by
          rw [max_abs_intCast_eq_height2 w₀]; exact_mod_cast hw₀_hi.le)
      rw [abs_div, abs_of_pos hy_r_pos] at hw₀_u
      have hmul_u : U_cut * (w₀.2 : ℝ) < |(w₀.1 : ℝ)| := (lt_div_iff₀ hy_r_pos).mp hw₀_u
      rw [le_div_iff₀ hU_pos]
      calc 1 * U_cut = U_cut * 1 := by ring
        _ ≤ U_cut * (w₀.2 : ℝ) := mul_le_mul_of_nonneg_left hy1 hU_pos.le
        _ ≤ 2 * (Z₁ : ℝ) := hmul_u.le.trans hx_le
    set D_max : ℕ := Nat.sqrt (Nat.floor (8 * coeffSum c * (Z₁ : ℝ) ^ 3))
    have h8KZ_ge1 : (1 : ℝ) ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by
      have h8Z : (8 : ℝ) ≤ (Z₁ : ℝ) ^ 3 := by
        have : 8 ≤ Z₁ ^ 3 := Nat.pow_le_pow_left hZ₁ 3
        exact_mod_cast this
      calc (1 : ℝ) ≤ 8 * 1 * 8 := by norm_num
        _ ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK1 (by norm_num)) h8Z
              (by norm_num) (by positivity)
    have hD_ge1 : 1 ≤ D_max := Nat.le_sqrt.mpr (by
      have : 1 ≤ Nat.floor (8 * coeffSum c * (Z₁ : ℝ) ^ 3) :=
        Nat.le_floor (by exact_mod_cast h8KZ_ge1)
      omega)
    have hD_le : (D_max : ℝ) ≤ ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : (D_max : ℝ) ^ 2 ≤ 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by
        have h1 := Nat.sqrt_le (Nat.floor (8 * coeffSum c * (Z₁ : ℝ) ^ 3))
        have hr : ((D_max * D_max : ℕ) : ℝ) ≤ (Nat.floor (8 * coeffSum c * (Z₁ : ℝ) ^ 3) : ℝ) :=
          Nat.cast_le.mpr h1
        push_cast at hr
        rw [sq]
        exact hr.trans (Nat.floor_le (by positivity))
      have hrhs_sq : (((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)) ^ 2 =
          8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast ((8 * coeffSum c) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast ((Z₁ : ℝ) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul hZ₁_pos.le,
          show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (hrhs_sq ▸ hsq)
    have hdiv_2small : ∀ z ∈ F_sl,
        ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ) ≤
          2 * ∑ d ∈ Finset.Icc 1 D_max,
            if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0 := by
      intro z hz
      obtain ⟨hz_p, _, hz_hi⟩ := mem_outerZShell.mp (Finset.mem_filter.mp hz).1
      set n : ℕ := (evalCubic c z.1 z.2).natAbs
      have hn_pos : 1 ≤ n := Int.natAbs_pos.mpr (evalCubic_ne_zero_of_noRatRoot hc (by
        intro h0; rw [h0] at hz_p; simp [IsPrim2] at hz_p))
      have hn_le_fl : n ≤ Nat.floor (8 * coeffSum c * (Z₁ : ℝ) ^ 3) := by
        refine Nat.le_floor ?_
        have hr := abs_realCubic_le c (z.1, z.2)
        rw [max_abs_intCast_eq_height2 z] at hr
        have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
          unfold evalCubic realCubic; push_cast; ring
        have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
        simp only [Int.cast_abs, Int.cast_natCast] at h2
        have hht_le : (height2 z : ℝ) ≤ 2 * (Z₁ : ℝ) := by exact_mod_cast hz_hi.le
        calc (n : ℝ) = |realCubic c (z.1 : ℝ) (z.2 : ℝ)| := by dsimp [n]; rw [← h1, h2]
          _ ≤ coeffSum c * (height2 z : ℝ) ^ 3 := hr
          _ ≤ coeffSum c * (2 * (Z₁ : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hht_le 3) (by linarith)
          _ = 8 * coeffSum c * (Z₁ : ℝ) ^ 3 := by ring
      let D_sm := n.divisors.filter (fun d => d ≤ D_max)
      let D_lg := n.divisors.filter (fun d => D_max < d)
      have hcov_d : n.divisors = D_sm ∪ D_lg := by
        ext d; simp only [Finset.mem_union, Finset.mem_filter, D_sm, D_lg]
        by_cases h : d ≤ D_max
        · exact ⟨fun hd => Or.inl ⟨hd, h⟩, fun hr => hr.elim And.left And.left⟩
        · push Not at h; exact ⟨fun hd => Or.inr ⟨hd, h⟩, fun hr => hr.elim And.left And.left⟩
      have hlg_le : #D_lg ≤ #D_sm := by
        refine Finset.card_le_card_of_injOn (fun d => n / d) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ heq => ?_)
        · obtain ⟨hd_div, hd_gt⟩ := Finset.mem_filter.mp hd
          have hmul : (n / d) * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd_div)
          have hnd_le : n / d ≤ D_max := by
            by_contra hgt
            push Not at hgt
            have h1 : (D_max + 1) * (D_max + 1) ≤ (n / d) * d := Nat.mul_le_mul hgt hd_gt
            have h2 : n < (D_max + 1) * (D_max + 1) :=
              lt_of_le_of_lt hn_le_fl (Nat.lt_succ_sqrt _)
            omega
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d, hmul.symm⟩, by omega⟩, hnd_le⟩
        · have hd1' := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
          have hd2' := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
          have hq_pos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd1')
            (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
          dsimp at heq
          have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd1'
          have h2 : d₂ * (n / d₁) = n := by rw [heq]; exact Nat.mul_div_cancel' hd2'
          exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
      have hsm_sub : D_sm ⊆ (Finset.Icc 1 D_max).filter (fun d : ℕ => (d : ℤ) ∣ evalCubic c z.1 z.2) := by
        intro d hd
        obtain ⟨hd_div, hd_le⟩ := Finset.mem_filter.mp hd
        have hd_dvd : (d : ℤ) ∣ evalCubic c z.1 z.2 :=
          (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors hd_div)).trans Int.natAbs_dvd_self
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_div, hd_le⟩, hd_dvd⟩
      have hnat : #(n.divisors) ≤ 2 * #((Finset.Icc 1 D_max).filter (fun d : ℕ => (d : ℤ) ∣ evalCubic c z.1 z.2)) := by
        have hc1 : #(n.divisors) ≤ #D_sm + #D_lg := by rw [hcov_d]; exact Finset.card_union_le _ _
        have hc2 := Finset.card_le_card hsm_sub
        omega
      have hr : ((#(n.divisors) : ℕ) : ℝ) ≤
          2 * ((#((Finset.Icc 1 D_max).filter (fun d : ℕ => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    set S_cut : ℕ := Nat.log 2 (Nat.floor (2 * (Z₁ : ℝ) / U_cut))
    let ySlab (s : ℕ) : Finset (ℤ × ℤ) :=
      F_sl.filter (fun z => (2 ^ s : ℤ) ≤ z.2 ∧ z.2 < (2 ^ (s + 1) : ℤ))
    have hy_cov : F_sl ⊆ (Finset.range (S_cut + 1)).biUnion ySlab := by
      intro z hz
      obtain ⟨hz_Z, hz_y, hz_u⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, _, hz_hi⟩ := mem_outerZShell.mp hz_Z
      have hy_pos : 1 ≤ z.2.natAbs := Int.natAbs_pos.mpr (by omega)
      have hy_eq : (z.2.natAbs : ℤ) = z.2 := Int.natAbs_of_nonneg (by omega)
      have hy_le_fl : z.2.natAbs ≤ Nat.floor (2 * (Z₁ : ℝ) / U_cut) := by
        refine Nat.le_floor ?_
        have hx_le : |(z.1 : ℝ)| ≤ 2 * (Z₁ : ℝ) :=
          (le_max_left _ |(z.2 : ℝ)|).trans (by
            rw [max_abs_intCast_eq_height2 z]; exact_mod_cast hz_hi.le)
        have hy_r_pos : (0 : ℝ) < (z.2 : ℝ) := Int.cast_pos.mpr hz_y
        rw [abs_div, abs_of_pos hy_r_pos] at hz_u
        have h1 : U_cut * (z.2 : ℝ) < |(z.1 : ℝ)| := (lt_div_iff₀ hy_r_pos).mp hz_u
        have h2 : (z.2.natAbs : ℝ) = (z.2 : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) hy_eq
          simpa using this
        rw [h2, le_div_iff₀ hU_pos]; linarith
      set s : ℕ := Nat.log 2 z.2.natAbs
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hy_le_fl)),
        Finset.mem_filter.mpr ⟨hz, ?_, ?_⟩⟩
      · rw [← hy_eq]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      · rw [← hy_eq]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
    have hsum_d1 : (∑ d ∈ Finset.Icc 1 D_max, (nuCubic c d : ℝ)) ≤
        C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) := by
      calc (∑ d ∈ Finset.Icc 1 D_max, (nuCubic c d : ℝ))
          ≤ C_ν1 * (D_max : ℝ) := hsum_ν1 D_max hD_ge1
        _ ≤ C_ν1 * (((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hD_le hCν1_pos.le
        _ = _ := by ring
    have hsum_di : (∑ d ∈ Finset.Icc 1 D_max, (nuCubic c d : ℝ) / (d : ℝ)) ≤
        C_νi * (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)) := by
      have hi := hsum_νi (R_lo := (1 : ℝ)) (R_hi := (D_max : ℝ)) le_rfl (by exact_mod_cast hD_ge1)
      have hceil1 : Nat.ceil (1 : ℝ) = 1 := by norm_num
      have hflD : Nat.floor (D_max : ℝ) = D_max := Nat.floor_natCast D_max
      rw [hceil1, hflD, Real.log_one, sub_zero] at hi
      have hlogD : 1 + Real.log (D_max : ℝ) ≤
          (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)) := by
        have hD_pos : (0 : ℝ) < (D_max : ℝ) := Nat.cast_pos.mpr hD_ge1
        have hlog1 : Real.log (D_max : ℝ) ≤
            Real.log (((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)) :=
          Real.log_le_log hD_pos hD_le
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by positivity), Real.log_rpow hZ₁_pos] at hlog1
        refine sub_nonneg.mp ?_
        have hsub : (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)) -
            (1 + Real.log (D_max : ℝ)) =
            (1 + (1 / 2) * Real.log (8 * coeffSum c) + (1 / 2) * Real.log (Z₁ : ℝ) +
              Real.log (8 * coeffSum c) * Real.log (Z₁ : ℝ)) +
            ((1 / 2) * Real.log (8 * coeffSum c) + (3 / 2) * Real.log (Z₁ : ℝ) -
              Real.log (D_max : ℝ)) := by ring
        rw [hsub]
        have hdiff_nn : 0 ≤ (1 / 2) * Real.log (8 * coeffSum c) + (3 / 2) * Real.log (Z₁ : ℝ) -
            Real.log (D_max : ℝ) := by linarith only [hlog1]
        positivity
      calc (∑ d ∈ Finset.Icc 1 D_max, (nuCubic c d : ℝ) / (d : ℝ))
          ≤ C_νi * (1 + Real.log (D_max : ℝ)) := hi
        _ ≤ C_νi * ((2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left hlogD hCνi_pos.le
        _ = _ := by ring
    have hslab_bd : ∀ s ∈ Finset.range (S_cut + 1),
        (∑ z ∈ ySlab s, ∑ w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors,
          ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
              (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)) ≤
        2 * C_wt * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) *
          (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) +
            16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) *
              (C_νi * (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)))) := by
      intro s hs
      have hs_le : s ≤ S_cut := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      have h2s_le_2Z : (2 : ℝ) ^ s ≤ 2 * (Z₁ : ℝ) := by
        have hfl_pos : 1 ≤ Nat.floor (2 * (Z₁ : ℝ) / U_cut) :=
          Nat.le_floor (by exact_mod_cast hY_ub_ge1)
        have h1 : 2 ^ s ≤ 2 ^ S_cut := Nat.pow_le_pow_right (by norm_num) hs_le
        have h2 : 2 ^ S_cut ≤ Nat.floor (2 * (Z₁ : ℝ) / U_cut) := Nat.pow_log_le_self 2 (by omega)
        have hr : ((2 ^ s : ℕ) : ℝ) ≤ (2 * (Z₁ : ℝ) / U_cut) :=
          (Nat.cast_le.mpr (h1.trans h2)).trans (Nat.floor_le (by positivity))
        push_cast at hr
        exact hr.trans (div_le_self (by positivity) (by linarith only [hK1, hUcut]))
      have hpt_wt : ∀ z ∈ ySlab s, ∀ w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors,
          ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
              (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ) ≤
            C_wt * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by
        intro z hz w₁ hw₁
        obtain ⟨hz_F, hy_lo, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz_Z, hz_y, hz_u⟩ := Finset.mem_filter.mp hz_F
        obtain ⟨hz_p, hz_lo, _⟩ := mem_outerZShell.mp hz_Z
        have hz2_r_pos : (0 : ℝ) < (z.2 : ℝ) := Int.cast_pos.mpr hz_y
        have hy_ge_2s : (2 : ℝ) ^ s ≤ |(z.2 : ℝ)| := by
          rw [abs_of_pos hz2_r_pos]
          have hr : (((2 ^ s : ℕ) : ℤ) : ℝ) ≤ (z.2 : ℝ) := Int.cast_le.mpr (by simpa using hy_lo)
          push_cast at hr; exact hr
        have hu_gt_2K : 2 * coeffSum c < |(z.1 : ℝ) / (z.2 : ℝ)| := lt_of_le_of_lt hUcut hz_u
        have hx_ge_y : |(z.2 : ℝ)| ≤ |(z.1 : ℝ)| := by
          rw [abs_div] at hu_gt_2K
          have h1 : 2 * coeffSum c * |(z.2 : ℝ)| < |(z.1 : ℝ)| :=
            (lt_div_iff₀ (abs_pos.mpr hz2_r_pos.ne')).mp hu_gt_2K
          have h2 : 1 * |(z.2 : ℝ)| ≤ (2 * coeffSum c) * |(z.2 : ℝ)| :=
            mul_le_mul_of_nonneg_right (by linarith only [hK1]) (abs_nonneg _)
          linarith only [h1, h2]
        have hx_ge_Z : (Z₁ : ℝ) ≤ |(z.1 : ℝ)| := by
          have : (Z₁ : ℝ) ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
            rw [max_abs_intCast_eq_height2 z]; exact Nat.cast_le.mpr hz_lo
          rwa [max_eq_left hx_ge_y] at this
        have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_mem_divisors hw₁
        have hw₁_r_pos : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁_pos
        have hf_u_ne : realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 ≠ 0 := by
          intro h0
          have hhom : realCubic c (z.1 : ℝ) (z.2 : ℝ) =
              (z.2 : ℝ) ^ 3 * realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 := by
            unfold realCubic; field_simp [hz2_r_pos.ne']
          rw [h0, mul_zero] at hhom
          have h1 := one_le_abs_realCubic_of_noRatRoot hc hz_p
          rw [hhom, abs_zero] at h1; norm_num at h1
        have hcard := card_innerSublatticeFinset_filter_ge_le ch hc hz_p hw₁_pos
          (mul_nonneg hw₁_r_pos.le hB)
        have hvol := volume_chamberStar_vec ch c (z := ((z.1 : ℝ), (z.2 : ℝ))) (R := (w₁ : ℝ) * B)
          hz2_r_pos.ne' hf_u_ne (mul_nonneg hw₁_r_pos.le hB)
        have hvol_toR : (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ (w₁ : ℝ) * B}).toReal /
            (w₁ : ℝ) = B * ((1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))) := by
          rw [hvol, ENNReal.toReal_ofReal (mul_nonneg
            (div_nonneg (mul_nonneg hw₁_r_pos.le hB) (sq_nonneg _))
            (chamberKernelSlice_nonneg ch c _))]
          field_simp [hw₁_r_pos.ne', hz2_r_pos.ne']
        have hmin_le : min (((w₁ : ℝ) * B) / ((w₁ : ℝ) * (height2 z : ℝ) ^ 2))
            (Real.sqrt (2 * ((w₁ : ℝ) * B)) / (w₁ : ℝ)) ≤ B / (Z₁ : ℝ) ^ 2 := by
          refine (min_le_left _ _).trans ?_
          have h1 : ((w₁ : ℝ) * B) / ((w₁ : ℝ) * (height2 z : ℝ) ^ 2) = B / (height2 z : ℝ) ^ 2 := by
            field_simp [hw₁_r_pos.ne']
          rw [h1]
          exact div_le_div_of_nonneg_left hB (sq_pos_of_pos hZ₁_pos)
            (pow_le_pow_left₀ hZ₁_pos.le (Nat.cast_le.mpr hz_lo) 2)
        have hks_bd : (1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ)) ≤
            C_slice * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by
          have hy_pos : 0 < |(z.2 : ℝ)| := abs_pos.mpr hz2_r_pos.ne'
          have hid : (1 / (z.2 : ℝ) ^ 2) * (|(z.1 : ℝ) / (z.2 : ℝ)| ^ (-5 / 3 : ℝ)) =
              |(z.1 : ℝ)| ^ (-5 / 3 : ℝ) * |(z.2 : ℝ)| ^ (-1 / 3 : ℝ) := by
            rw [abs_div, Real.div_rpow (abs_nonneg _) hy_pos.le,
              show (-5 / 3 : ℝ) = -(5 / 3 : ℝ) by norm_num,
              Real.rpow_neg hy_pos.le, div_inv_eq_mul,
              show (-(5 / 3 : ℝ)) = (-5 / 3 : ℝ) by norm_num]
            have hsq : 1 / (z.2 : ℝ) ^ 2 = |(z.2 : ℝ)| ^ (-2 : ℝ) := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy_pos.le,
                Real.rpow_natCast, sq_abs, one_div]
            rw [hsq]
            calc |(z.2 : ℝ)| ^ (-2 : ℝ) * (|(z.1 : ℝ)| ^ (-5 / 3 : ℝ) * |(z.2 : ℝ)| ^ (5 / 3 : ℝ))
                = |(z.1 : ℝ)| ^ (-5 / 3 : ℝ) *
                    (|(z.2 : ℝ)| ^ (-2 : ℝ) * |(z.2 : ℝ)| ^ (5 / 3 : ℝ)) := by ring
              _ = |(z.1 : ℝ)| ^ (-5 / 3 : ℝ) * |(z.2 : ℝ)| ^ (-1 / 3 : ℝ) := by
                  rw [← Real.rpow_add hy_pos]; norm_num
          calc (1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))
              ≤ (1 / (z.2 : ℝ) ^ 2) * (C_slice * |(z.1 : ℝ) / (z.2 : ℝ)| ^ (-5 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hslice_tail ch hu_gt_2K) (by positivity)
            _ = C_slice * (|(z.1 : ℝ)| ^ (-5 / 3 : ℝ) * |(z.2 : ℝ)| ^ (-1 / 3 : ℝ)) := by
                rw [← mul_assoc, mul_comm (1 / (z.2 : ℝ) ^ 2) C_slice, mul_assoc, hid]
            _ ≤ C_slice * ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul
                  (Real.rpow_le_rpow_of_nonpos hZ₁_pos hx_ge_Z (by norm_num))
                  (Real.rpow_le_rpow_of_nonpos h2s_pos hy_ge_2s (by norm_num))
                  (Real.rpow_nonneg hy_pos.le _) (Real.rpow_nonneg hZ₁_pos.le _)) hCs_pos.le
            _ = C_slice * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by ring
        have hZ_inv2 : 1 / (Z₁ : ℝ) ^ 2 ≤
            2 * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by
          have h2s_inv : ((2 : ℝ) ^ (-1 / 3 : ℝ)) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ) ≤
              ((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ) := by
            have := Real.rpow_le_rpow_of_nonpos h2s_pos h2s_le_2Z (by norm_num : (-1 / 3 : ℝ) ≤ 0)
            rwa [Real.mul_rpow (by norm_num) hZ₁_pos.le] at this
          have h2_ge_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) := by
            have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 / 3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have hinv : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
              rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
            linarith
          calc 1 / (Z₁ : ℝ) ^ 2 = (Z₁ : ℝ) ^ (-2 : ℝ) := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hZ₁_pos.le,
                  Real.rpow_natCast, one_div]
            _ = (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ) := by
                rw [← Real.rpow_add hZ₁_pos]; norm_num
            _ ≤ (Z₁ : ℝ) ^ (-5 / 3 : ℝ) *
                  (2 * ((2 : ℝ) ^ (-1 / 3 : ℝ) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (by
                    have h1 : 1 * (Z₁ : ℝ) ^ (-1 / 3 : ℝ) ≤
                        (2 * (2 : ℝ) ^ (-1 / 3 : ℝ)) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ) :=
                      mul_le_mul_of_nonneg_right (by linarith only [h2_ge_half])
                        (Real.rpow_nonneg hZ₁_pos.le _)
                    linarith only [h1, show 2 * ((2 : ℝ) ^ (-1 / 3 : ℝ) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ)) =
                      (2 * (2 : ℝ) ^ (-1 / 3 : ℝ)) * (Z₁ : ℝ) ^ (-1 / 3 : ℝ) by ring])
                  (Real.rpow_nonneg hZ₁_pos.le _)
            _ ≤ (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (2 * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2s_inv (by norm_num))
                  (Real.rpow_nonneg hZ₁_pos.le _)
            _ = 2 * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by ring
        rw [mul_div_assoc, hvol_toR] at hcard
        calc ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
                (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)
            ≤ 2 * (B * ((1 / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ)))) +
                66 * (B / (Z₁ : ℝ) ^ 2) :=
              hcard.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin_le (by norm_num)))
          _ ≤ 2 * (B * (C_slice * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)))) +
                66 * (B * (2 * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)))) :=
              add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hks_bd hB) zero_le_two)
                (mul_le_mul_of_nonneg_left (by
                  rw [div_eq_mul_inv, ← one_div]
                  exact mul_le_mul_of_nonneg_left hZ_inv2 hB) (by norm_num))
          _ = C_wt * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) := by
              dsimp [C_wt]; ring
      have hd_slab : ∀ d ∈ Finset.Icc 1 D_max,
          ((#((ySlab s).filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) ≤
            (nuCubic c d : ℝ) * (1 + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        rw [card_filter_dvd_evalCubic_eq_sum c hd1
          (fun z hz => (mem_outerZShell.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1),
          Nat.cast_sum]
        calc ∑ t ∈ cubicRootsModFinset c d,
              ((#((ySlab s).filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2))) : ℕ) : ℝ)
            ≤ ∑ _t ∈ cubicRootsModFinset c d, (1 + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) := by
              refine Finset.sum_le_sum fun t _ => ?_
              have hbd := card_prim_slope_congruence_le
                (F := (ySlab s).filter (fun z => (d : ℤ) ∣ (z.1 - (t : ℤ) * z.2)))
                hd1 (t := (t : ℤ)) (Y₂ := 2 * ((2 : ℝ) ^ s)) (by positivity)
                (a := -2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s)) (b := 2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s))
                (by
                  have : 0 ≤ 2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s) := by positivity
                  linarith [show -2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s) = -(2 * (Z₁ : ℝ) / ((2 : ℝ) ^ s)) by ring])
                (fun z hz => (mem_outerZShell.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1).1)
                (fun z hz => by
                  obtain ⟨hz_F, _, hy_hi⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
                  have hy_pos : (0 : ℝ) < (z.2 : ℝ) := Int.cast_pos.mpr (Finset.mem_filter.mp hz_F).2.1
                  have hy_le : (z.2 : ℝ) ≤ ((2 ^ (s + 1) : ℤ) : ℝ) := Int.cast_le.mpr hy_hi.le
                  push_cast at hy_le; rw [pow_succ'] at hy_le
                  exact ⟨hy_pos, hy_le⟩)
                (fun z hz => by
                  obtain ⟨hz_F, hy_lo, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
                  have hy_pos : (0 : ℝ) < (z.2 : ℝ) := Int.cast_pos.mpr (Finset.mem_filter.mp hz_F).2.1
                  have hy_ge : (2 : ℝ) ^ s ≤ (z.2 : ℝ) := by
                    have hr : (((2 ^ s : ℕ) : ℤ) : ℝ) ≤ (z.2 : ℝ) := Int.cast_le.mpr (by simpa using hy_lo)
                    push_cast at hr; exact hr
                  have hx_le : |(z.1 : ℝ)| ≤ 2 * (Z₁ : ℝ) :=
                    (le_max_left _ |(z.2 : ℝ)|).trans (by
                      rw [max_abs_intCast_eq_height2 z]
                      exact_mod_cast (mem_outerZShell.mp (Finset.mem_filter.mp hz_F).1).2.2.le)
                  obtain ⟨hx1, hx2⟩ := abs_le.mp hx_le
                  refine ⟨?_, ?_⟩
                  · rw [div_le_div_iff₀ h2s_pos hy_pos]
                    calc (-2 * (Z₁ : ℝ)) * (z.2 : ℝ)
                        ≤ (-2 * (Z₁ : ℝ)) * ((2 : ℝ) ^ s) :=
                          mul_le_mul_of_nonpos_left hy_ge (by linarith only [hZ₁_pos])
                      _ = (-(2 * (Z₁ : ℝ))) * ((2 : ℝ) ^ s) := by ring
                      _ ≤ (z.1 : ℝ) * ((2 : ℝ) ^ s) :=
                          mul_le_mul_of_nonneg_right hx1 h2s_pos.le
                  · rw [div_le_div_iff₀ hy_pos h2s_pos]
                    calc (z.1 : ℝ) * ((2 : ℝ) ^ s)
                        ≤ (2 * (Z₁ : ℝ)) * ((2 : ℝ) ^ s) :=
                          mul_le_mul_of_nonneg_right hx2 h2s_pos.le
                      _ ≤ (2 * (Z₁ : ℝ)) * (z.2 : ℝ) :=
                          mul_le_mul_of_nonneg_left hy_ge (by positivity))
                (fun z hz => (Finset.mem_filter.mp hz).2)
              refine hbd.trans (le_of_eq ?_)
              field_simp [h2s_pos.ne', hd_pos.ne']; ring
          _ = (nuCubic c d : ℝ) * (1 + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_cubicRootsModFinset c hd1]
      set W_s : ℝ := C_wt * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))
      have hWs_nn : 0 ≤ W_s := by dsimp [W_s, C_wt]; positivity
      calc (∑ z ∈ ySlab s, ∑ w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors,
              ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
                  (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ))
          ≤ ∑ z ∈ ySlab s, W_s * ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun z hz => ?_
            calc _ ≤ ∑ _w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors, W_s :=
                  Finset.sum_le_sum (hpt_wt z hz)
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ ySlab s, W_s * (2 * ∑ d ∈ Finset.Icc 1 D_max,
              if (d : ℤ) ∣ evalCubic c z.1 z.2 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun z hz =>
              mul_le_mul_of_nonneg_left (hdiv_2small z (Finset.mem_filter.mp hz).1) hWs_nn
        _ = 2 * W_s * ∑ d ∈ Finset.Icc 1 D_max,
              ((#((ySlab s).filter (fun z => (d : ℤ) ∣ evalCubic c z.1 z.2)) : ℕ) : ℝ) := by
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun d _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 2 * W_s * ∑ d ∈ Finset.Icc 1 D_max,
              (nuCubic c d : ℝ) * (1 + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd_slab) (by positivity)
        _ = 2 * W_s * ((∑ d ∈ Finset.Icc 1 D_max, (nuCubic c d : ℝ)) +
              16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) *
                (∑ d ∈ Finset.Icc 1 D_max, (nuCubic c d : ℝ) / (d : ℝ))) := by
            congr 1
            simp_rw [show ∀ d : ℕ, (nuCubic c d : ℝ) * (1 + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) / (d : ℝ)) =
              (nuCubic c d : ℝ) + 16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) * ((nuCubic c d : ℝ) / (d : ℝ))
              from fun _ => by ring]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 2 * W_s *
              (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) +
                16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) *
                  (C_νi * (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)))) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum_d1
              (mul_le_mul_of_nonneg_left hsum_di (by positivity))) (by positivity)
        _ = _ := by dsimp [W_s]; ring
    have hg_s1 : (∑ s ∈ Finset.range (S_cut + 1), (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) ≤ C_g1 := by
      have heq : ∀ s : ℕ, (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) = r13 ^ s := fun s => by
        dsimp [r13]
        rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num),
          mul_comm (s : ℝ) (-1 / 3 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      simp_rw [heq, geom_sum_eq (ne_of_lt hr13_lt1)]
      dsimp [C_g1]
      have hneg : r13 - 1 < 0 := by linarith
      have hpos : 0 < 1 - r13 := by linarith
      rw [show (r13 ^ (S_cut + 1) - 1) / (r13 - 1) = (1 - r13 ^ (S_cut + 1)) / (1 - r13) by
        rw [show r13 ^ (S_cut + 1) - 1 = -(1 - r13 ^ (S_cut + 1)) by ring,
          show r13 - 1 = -(1 - r13) by ring, neg_div_neg_eq]]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr13_nn (S_cut + 1)]) hpos.le
    have hg_s2 : (∑ s ∈ Finset.range (S_cut + 1), (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s)) ≤
        C_g2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ) := by
      have heq : ∀ s : ℕ, (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s) = r23 ^ s := fun s => by
        have hp : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        have hadd : (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s) = ((2 : ℝ) ^ s) ^ (2 / 3 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one ((2 : ℝ) ^ s),
            show (((2 : ℝ) ^ s) ^ (1 : ℝ)) ^ (-1 / 3 : ℝ) = ((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add hp]
          norm_num
        rw [hadd]; dsimp [r23]
        rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num),
          mul_comm (s : ℝ) (2 / 3 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      simp_rw [heq, geom_sum_eq hr23_gt1.ne']
      have h2S : ((2 : ℝ) ^ S_cut) ≤ 2 * (Z₁ : ℝ) / U_cut := by
        have hfl_pos : 1 ≤ Nat.floor (2 * (Z₁ : ℝ) / U_cut) :=
          Nat.le_floor (by exact_mod_cast hY_ub_ge1)
        have h1 : 2 ^ S_cut ≤ Nat.floor (2 * (Z₁ : ℝ) / U_cut) := Nat.pow_log_le_self 2 (by omega)
        have h1r : ((2 ^ S_cut : ℕ) : ℝ) ≤ (Nat.floor (2 * (Z₁ : ℝ) / U_cut) : ℝ) :=
          Nat.cast_le.mpr h1
        push_cast at h1r
        exact h1r.trans (Nat.floor_le (by positivity))
      have hrS : r23 ^ S_cut ≤ 2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ) := by
        have hr_eq : r23 ^ S_cut = ((2 : ℝ) ^ S_cut) ^ (2 / 3 : ℝ) := by
          dsimp [r23]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) S_cut, ← Real.rpow_mul (by norm_num),
            mul_comm (2 / 3 : ℝ) (S_cut : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hr_eq]
        calc ((2 : ℝ) ^ S_cut) ^ (2 / 3 : ℝ)
            ≤ (2 * (Z₁ : ℝ) / U_cut) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h2S (by norm_num)
          _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ) := by
              rw [Real.div_rpow (by positivity) hU_pos.le,
                Real.mul_rpow (by norm_num) hZ₁_pos.le, div_eq_mul_inv,
                show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hU_pos.le]
          _ ≤ 2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
                (by positivity)
              calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      have hnum : r23 ^ (S_cut + 1) - 1 ≤
          r23 * (2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ)) := by
        rw [pow_succ']
        linarith [mul_le_mul_of_nonneg_left hrS (by linarith : 0 ≤ r23)]
      dsimp [C_g2]
      calc (r23 ^ (S_cut + 1) - 1) / (r23 - 1)
          ≤ (r23 * (2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ))) / (r23 - 1) :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (4 * r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ) := by
            have hnn : 0 ≤ (r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ) :=
              mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity))
                (by positivity)
            linarith [show (r23 * (2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ))) / (r23 - 1) =
              2 * ((r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ)) by ring,
              show (4 * r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ) =
              4 * ((r23 / (r23 - 1)) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ)) by ring]
    have hZ_e1 : (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) = (Z₁ : ℝ) ^ (-1 / 6 : ℝ) := by
      rw [← Real.rpow_add hZ₁_pos]; norm_num
    have hZ_e2 : (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) * (Z₁ : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      conv_lhs => rw [← Real.rpow_one (Z₁ : ℝ),
        show ((Z₁ : ℝ) ^ (1 : ℝ)) ^ (-5 / 3 : ℝ) = (Z₁ : ℝ) ^ (-5 / 3 : ℝ) by rw [Real.rpow_one],
        show ((Z₁ : ℝ) ^ (1 : ℝ)) ^ (2 / 3 : ℝ) = (Z₁ : ℝ) ^ (2 / 3 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hZ₁_pos, ← Real.rpow_add hZ₁_pos]
      norm_num
    let fibAll (z : ℤ × ℤ) : ℝ :=
      ∑ w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors,
        ((#((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
            (fun η => height2 z ≤ height2 η)) : ℕ) : ℝ)
    have hfibAll_nn : ∀ z, 0 ≤ fibAll z := fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    calc (∑ z ∈ F_sl, fibAll z)
        ≤ ∑ s ∈ Finset.range (S_cut + 1), ∑ z ∈ ySlab s, fibAll z :=
          (Finset.sum_le_sum_of_subset_of_nonneg hy_cov fun z _ _ => hfibAll_nn z).trans
            (finset_sum_biUnion_le_nonneg' _ _ _ hfibAll_nn)
      _ ≤ ∑ s ∈ Finset.range (S_cut + 1),
            2 * C_wt * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) *
              (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) +
                16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) *
                  (C_νi * (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)))) :=
          Finset.sum_le_sum hslab_bd
      _ = 2 * C_wt * B *
            (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) *
              ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)) *
              (∑ s ∈ Finset.range (S_cut + 1), (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ))) +
            16 * C_νi * (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)) *
              ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ)) *
              (∑ s ∈ Finset.range (S_cut + 1), (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s))) := by
          simp_rw [show ∀ s : ℕ,
              2 * C_wt * B * (Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) *
                (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) +
                  16 * (Z₁ : ℝ) * ((2 : ℝ) ^ s) *
                    (C_νi * (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)))) =
              (2 * C_wt * B * (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) *
                ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) ^ (3 / 2 : ℝ)))) *
                (((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) +
              (2 * C_wt * B * (16 * C_νi * (2 + Real.log (8 * coeffSum c)) *
                (1 + Real.log (Z₁ : ℝ)) * ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ)))) *
                ((((2 : ℝ) ^ s) ^ (-1 / 3 : ℝ)) * ((2 : ℝ) ^ s)) from fun _ => by ring]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 2 * C_wt * B *
            (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * (Z₁ : ℝ) ^ (-1 / 6 : ℝ) * C_g1 +
            16 * C_νi * (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)) *
              ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ)) *
              (C_g2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ))) := by
          rw [hZ_e1]
          have hlog8K_nn : 0 ≤ Real.log (8 * coeffSum c) := Real.log_nonneg (by linarith)
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hg_s1 (by positivity))
            (mul_le_mul_of_nonneg_left hg_s2 (by positivity))) (by dsimp [C_wt]; positivity)
      _ = 2 * C_wt * B *
            (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * C_g1 * (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
              16 * C_νi * (2 + Real.log (8 * coeffSum c)) * C_g2 *
                (U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ)))) := by
          have hid : 16 * C_νi * (2 + Real.log (8 * coeffSum c)) * (1 + Real.log (Z₁ : ℝ)) *
              ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ)) *
              (C_g2 * (Z₁ : ℝ) ^ (2 / 3 : ℝ) * U_cut ^ (-2 / 3 : ℝ)) =
            16 * C_νi * (2 + Real.log (8 * coeffSum c)) * C_g2 *
              (U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ))) *
              ((Z₁ : ℝ) ^ (-5 / 3 : ℝ) * (Z₁ : ℝ) * (Z₁ : ℝ) ^ (2 / 3 : ℝ)) := by ring
          rw [hid, hZ_e2, mul_one]; ring
      _ ≤ C_sl * B * ((Z₁ : ℝ) ^ (-1 / 6 : ℝ) + U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ))) := by
          refine sub_nonneg.mp ?_
          have hlog8K_nn : 0 ≤ Real.log (8 * coeffSum c) := Real.log_nonneg (by linarith)
          have hA_nn : 0 ≤ C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * C_g1 := by positivity
          have hB_nn : 0 ≤ C_νi * (2 + Real.log (8 * coeffSum c)) * C_g2 := by positivity
          have hX_nn : 0 ≤ (Z₁ : ℝ) ^ (-1 / 6 : ℝ) := by positivity
          have hY_nn : 0 ≤ U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ)) := by positivity
          have hW_nn : 0 ≤ C_wt * B := by dsimp [C_wt]; positivity
          have hid_diff :
              C_sl * B * ((Z₁ : ℝ) ^ (-1 / 6 : ℝ) + U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ))) -
              2 * C_wt * B *
                (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * C_g1 * (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
                  16 * C_νi * (2 + Real.log (8 * coeffSum c)) * C_g2 *
                    (U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ)))) =
              C_wt * B *
                (2 * (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * C_g1) * (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
                 4 * (C_ν1 * ((8 * coeffSum c) ^ (1 / 2 : ℝ)) * C_g1) *
                   (U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ))) +
                 128 * (C_νi * (2 + Real.log (8 * coeffSum c)) * C_g2) * (Z₁ : ℝ) ^ (-1 / 6 : ℝ) +
                 96 * (C_νi * (2 + Real.log (8 * coeffSum c)) * C_g2) *
                   (U_cut ^ (-2 / 3 : ℝ) * (1 + Real.log (Z₁ : ℝ)))) := by
            dsimp [C_sl]; ring
          rw [hid_diff]
          positivity

/-! ### Section 2: Power-of-Two Grid Tiling, Good Boxes, and Shaved Pentagon Reduction -/

/-- Exact power-of-two grid box index `(k, j, i)` in the upper half-plane `y > 0`. -/
structure GridBox where
  k : ℕ
  j : ℕ
  i : ℤ
  deriving DecidableEq

/-- Dyadic grid refinement exponent `rGrid B = ⌈400 log(log B) / log 2⌉₊ + 2`. -/
def rGrid (B : ℝ) : ℕ :=
  Nat.ceil (400 * Real.log (Real.log B) / Real.log 2) + 2

/-- Lower active dyadic `y`-band index `kLo B = ⌈1200 log(log B) / log 2⌉₊ + 12`. -/
def kLo (B : ℝ) : ℕ :=
  Nat.ceil (1200 * Real.log (Real.log B) / Real.log 2) + 12

/-- Upper active dyadic `y`-band index `kHi B = ⌊log(√B / (log B)^1200) / log 2⌋₊ - 2`. -/
def kHi (B : ℝ) : ℕ :=
  Nat.floor (Real.log (Real.sqrt B / (Real.log B) ^ 1200) / Real.log 2) - 2

/-- Contiguous active dyadic `y`-bands `[kLo B, kHi B]`. -/
def activeKBands (B : ℝ) : Finset ℕ :=
  Finset.Icc (kLo B) (kHi B)

/-- Integer side length `S_k = 2 ^ (k - rGrid B)` of every grid square in band `k`. -/
def boxSide (B : ℝ) (k : ℕ) : ℕ :=
  2 ^ (k - rGrid B)

/-- Lower `x`-coordinate `i * S_k` of `q : GridBox`. -/
def boxXLo (B : ℝ) (q : GridBox) : ℤ :=
  q.i * (boxSide B q.k : ℤ)

/-- Lower `y`-coordinate `2 ^ k + j * S_k` of `q : GridBox`. -/
def boxYLo (B : ℝ) (q : GridBox) : ℕ :=
  2 ^ q.k + q.j * boxSide B q.k

/-- Center `x`-coordinate of `q : GridBox` (matching the real square `[xLo, xLo + S_k]`). -/
def boxXCenter (B : ℝ) (q : GridBox) : ℝ :=
  (boxXLo B q : ℝ) + (boxSide B q.k : ℝ) / 2

/-- Center `y`-coordinate of `q : GridBox` (matching the real square `[yLo, yLo + S_k]`). -/
def boxYCenter (B : ℝ) (q : GridBox) : ℝ :=
  (boxYLo B q : ℝ) + (boxSide B q.k : ℝ) / 2

/-- Center slope `u₀ = xCenter / yCenter` of `q : GridBox`. -/
def boxSlope (B : ℝ) (q : GridBox) : ℝ :=
  boxXCenter B q / boxYCenter B q

/-- Integer lattice points `z ∈ [xLo, xLo + S_k - 1] × [yLo, yLo + S_k - 1]` of `q : GridBox`,
defined directly via `sqBoxFinset` so congruence lattice bounds apply without conversion. -/
def boxFinset (B : ℝ) (q : GridBox) : Finset (ℤ × ℤ) :=
  sqBoxFinset (boxXLo B q : ℝ) (boxYLo B q : ℝ) (((boxSide B q.k - 1 : ℕ) : ℝ))

/-- Horizontal column search bound `I_max` covering all boxes with `|boxSlope B q| ≤ (log B)^13`. -/
def boxIMax (B : ℝ) : ℤ :=
  ((Nat.ceil (4 * (Real.log B) ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ)) + 4 : ℕ) : ℤ)

/-- Candidate grid boxes in `activeKBands B` before the slope/cusp filter. -/
def allBandBoxes (B : ℝ) : Finset GridBox :=
  (activeKBands B).biUnion fun k =>
    ((Finset.range (2 ^ rGrid B)) ×ˢ (Finset.Icc (-boxIMax B) (boxIMax B))).map
      ⟨fun ji => ⟨k, ji.1, ji.2⟩, fun a b h => by
        cases a; cases b; cases h; rfl⟩

/-- Good grid boxes: center slope `|u₀| ≤ (log B)^13` and non-cusp `|f_c(u₀, 1)| ≥ (log B)^(-12)`. -/
def goodBoxes (c : CubicCoeffs) (B : ℝ) : Finset GridBox :=
  (allBandBoxes B).filter fun q =>
    |boxSlope B q| ≤ (Real.log B) ^ 13 ∧
      (Real.log B) ^ (-12 : ℝ) ≤ |realCubic c (boxSlope B q) 1|

/-- Half-A (`w₁` small) lower divisor endpoint `max((log B)^240, Y^4 (log B)^300 / B)`. -/
def wALo (B Y : ℝ) : ℝ :=
  max ((Real.log B) ^ 240) (Y ^ 4 * (Real.log B) ^ 300 / B)

/-- Half-A (`w₁` small) upper divisor endpoint `Y^(3/2) / (log B)^750`. -/
def wAHi (B Y : ℝ) : ℝ :=
  Y ^ (3 / 2 : ℝ) / (Real.log B) ^ 750

/-- Half-B (`w₂ = |f_c(z)| / w₁` small) lower divisor endpoint `max(1, Y^3 (log B)^280 / (2 B))`. -/
def wBLo (B Y : ℝ) : ℝ :=
  max 1 (Y ^ 3 * (Real.log B) ^ 280 / (2 * B))

/-- Half-B (`w₂ = |f_c(z)| / w₁` small) upper divisor endpoint
`min(Y^(3/2) / (log B)^750, B / (Y (log B)^312))`. -/
def wBHi (B Y : ℝ) : ℝ :=
  min (Y ^ (3 / 2 : ℝ) / (Real.log B) ^ 750) (B / (Y * (Real.log B) ^ 312))

/-- Half-A divisor subset of `|f_c(z)|` on box `q`. -/
def halfADivisors (c : CubicCoeffs) (B : ℝ) (q : GridBox) (z : ℤ × ℤ) : Finset ℕ :=
  ((evalCubic c z.1 z.2).natAbs.divisors).filter fun w₁ =>
    wALo B (boxYCenter B q) ≤ (w₁ : ℝ) ∧ (w₁ : ℝ) ≤ wAHi B (boxYCenter B q)

/-- Half-B divisor subset of `|f_c(z)|` on box `q` (indexed by `w₁`, filtering `w₂ = |f_c(z)| / w₁`). -/
def halfBDivisors (c : CubicCoeffs) (B : ℝ) (q : GridBox) (z : ℤ × ℤ) : Finset ℕ :=
  let M := (evalCubic c z.1 z.2).natAbs
  (M.divisors).filter fun w₁ =>
    wBLo B (boxYCenter B q) ≤ ((M / w₁ : ℕ) : ℝ) ∧ ((M / w₁ : ℕ) : ℝ) ≤ wBHi B (boxYCenter B q)

/-- Active un-height-filtered inner primitive fiber for `(z, w₁)`:
`{η ∈ innerSublatticeFinset ch c z w₁ (w₁ * B) | IsPrim2 η ∧ w1Nat c z η = w₁}`. -/
def activeInnerPrimFiber (ch : Bool) (c : CubicCoeffs) (B : ℝ) (z : ℤ × ℤ) (w₁ : ℕ) :
    Finset (ℤ × ℤ) :=
  (innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
    (fun η => IsPrim2 η ∧ w1Nat c z η = w₁)

lemma mem_boxFinset_int {B : ℝ} {q : GridBox} {z : ℤ × ℤ} :
    z ∈ boxFinset B q ↔
      boxXLo B q ≤ z.1 ∧ z.1 < boxXLo B q + (boxSide B q.k : ℤ) ∧
        (boxYLo B q : ℤ) ≤ z.2 ∧ z.2 < (boxYLo B q : ℤ) + (boxSide B q.k : ℤ) := by
  unfold boxFinset
  rw [mem_sqBoxFinset]
  have hS_pos : 1 ≤ boxSide B q.k := Nat.one_le_two_pow
  have hS_sub : (((boxSide B q.k - 1 : ℕ) : ℝ)) = (boxSide B q.k : ℝ) - 1 := by
    rw [Nat.cast_sub hS_pos, Nat.cast_one]
  rw [hS_sub]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hx1' : boxXLo B q ≤ z.1 := by exact_mod_cast hx1
    have hx2' : z.1 ≤ boxXLo B q + (boxSide B q.k : ℤ) - 1 := by
      have hr : (z.1 : ℝ) ≤ ((boxXLo B q + (boxSide B q.k : ℤ) - 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hr
    have hy1' : (boxYLo B q : ℤ) ≤ z.2 := by exact_mod_cast hy1
    have hy2' : z.2 ≤ (boxYLo B q : ℤ) + (boxSide B q.k : ℤ) - 1 := by
      have hr : (z.2 : ℝ) ≤ (((boxYLo B q : ℤ) + (boxSide B q.k : ℤ) - 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hr
    refine ⟨hx1', by omega, hy1', by omega⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have hx2' : z.1 ≤ boxXLo B q + (boxSide B q.k : ℤ) - 1 := by omega
    have hy2' : z.2 ≤ (boxYLo B q : ℤ) + (boxSide B q.k : ℤ) - 1 := by omega
    refine ⟨⟨by exact_mod_cast hx1, ?_⟩, ⟨by exact_mod_cast hy1, ?_⟩⟩
    · have hr : (z.1 : ℝ) ≤ ((boxXLo B q + (boxSide B q.k : ℤ) - 1 : ℤ) : ℝ) := by
        exact_mod_cast hx2'
      push_cast at hr; linarith
    · have hr : (z.2 : ℝ) ≤ (((boxYLo B q : ℤ) + (boxSide B q.k : ℤ) - 1 : ℤ) : ℝ) := by
        exact_mod_cast hy2'
      push_cast at hr; linarith

lemma mem_allBandBoxes {B : ℝ} {q : GridBox} :
    q ∈ allBandBoxes B ↔
      q.k ∈ activeKBands B ∧ q.j < 2 ^ rGrid B ∧ -boxIMax B ≤ q.i ∧ q.i ≤ boxIMax B := by
  unfold allBandBoxes
  simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, ⟨j, i⟩, ⟨hj, hi1, hi2⟩, hq⟩
    cases hq; exact ⟨hk, hj, hi1, hi2⟩
  · rintro ⟨hk, hj, hi1, hi2⟩
    exact ⟨q.k, hk, (q.j, q.i), ⟨hj, hi1, hi2⟩, by cases q; rfl⟩

lemma rGrid_le_kLo (B : ℝ) : rGrid B + 10 ≤ kLo B := by
  unfold rGrid kLo
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hll : 0 ≤ Real.log (Real.log B)
  · have hle : 400 * Real.log (Real.log B) / Real.log 2 ≤
        1200 * Real.log (Real.log B) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    have hc := Nat.ceil_mono hle
    omega
  · push Not at hll
    have hc1 : Nat.ceil (400 * Real.log (Real.log B) / Real.log 2) = 0 :=
      Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hlog2_pos.le)
    omega
lemma two_pow_rGrid_mul_boxSide {B : ℝ} {k : ℕ} (hk : rGrid B ≤ k) :
    2 ^ rGrid B * boxSide B k = 2 ^ k := by
  unfold boxSide
  rw [← pow_add, Nat.add_sub_of_le hk]

lemma boxY_bounds_of_lt {B : ℝ} {q : GridBox} (hk : rGrid B ≤ q.k) (hj : q.j < 2 ^ rGrid B) :
    2 ^ q.k ≤ boxYLo B q ∧ boxYLo B q + boxSide B q.k ≤ 2 ^ (q.k + 1) := by
  unfold boxYLo
  have hmul := two_pow_rGrid_mul_boxSide hk
  have hj1 : (q.j + 1) * boxSide B q.k ≤ 2 ^ q.k := by
    rw [← hmul]; exact Nat.mul_le_mul_right _ hj
  refine ⟨Nat.le_add_right _ _, ?_⟩
  calc 2 ^ q.k + q.j * boxSide B q.k + boxSide B q.k
      = 2 ^ q.k + (q.j + 1) * boxSide B q.k := by ring
    _ ≤ 2 ^ q.k + 2 ^ q.k := Nat.add_le_add_left hj1 _
    _ = 2 ^ (q.k + 1) := by ring

/-- Grid squares `boxFinset B q` across `q ∈ allBandBoxes B` are pairwise disjoint. -/
lemma boxFinset_disjoint {B : ℝ} {q₁ q₂ : GridBox}
    (hq₁ : q₁ ∈ allBandBoxes B) (hq₂ : q₂ ∈ allBandBoxes B) (hne : q₁ ≠ q₂) :
    Disjoint (boxFinset B q₁) (boxFinset B q₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨hk₁_mem, hj₁, _, _⟩ := mem_allBandBoxes.mp hq₁
  obtain ⟨hk₂_mem, hj₂, _, _⟩ := mem_allBandBoxes.mp hq₂
  have hk₁_r : rGrid B ≤ q₁.k :=
    (Nat.le_add_right (rGrid B) 10).trans ((rGrid_le_kLo B).trans (Finset.mem_Icc.mp hk₁_mem).1)
  have hk₂_r : rGrid B ≤ q₂.k :=
    (Nat.le_add_right (rGrid B) 10).trans ((rGrid_le_kLo B).trans (Finset.mem_Icc.mp hk₂_mem).1)
  obtain ⟨hx1_lo, hx1_hi, hy1_lo, hy1_hi⟩ := mem_boxFinset_int.mp hz₁
  obtain ⟨hx2_lo, hx2_hi, hy2_lo, hy2_hi⟩ := mem_boxFinset_int.mp hz₂
  obtain ⟨hby1_lo, hby1_hi⟩ := boxY_bounds_of_lt hk₁_r hj₁
  obtain ⟨hby2_lo, hby2_hi⟩ := boxY_bounds_of_lt hk₂_r hj₂
  have hk_eq : q₁.k = q₂.k := by
    rcases lt_trichotomy q₁.k q₂.k with hlt | heq | hgt
    · have hp : 2 ^ (q₁.k + 1) ≤ 2 ^ q₂.k := Nat.pow_le_pow_right (by norm_num) hlt
      have c1 : z.2 < (2 ^ (q₁.k + 1) : ℤ) :=
        lt_of_lt_of_le hy1_hi (by exact_mod_cast hby1_hi)
      have c2 : (2 ^ q₂.k : ℤ) ≤ z.2 :=
        le_trans (by exact_mod_cast hby2_lo) hy2_lo
      have cp : (2 ^ (q₁.k + 1) : ℤ) ≤ (2 ^ q₂.k : ℤ) := by exact_mod_cast hp
      omega
    · exact heq
    · have hp : 2 ^ (q₂.k + 1) ≤ 2 ^ q₁.k := Nat.pow_le_pow_right (by norm_num) hgt
      have c1 : z.2 < (2 ^ (q₂.k + 1) : ℤ) :=
        lt_of_lt_of_le hy2_hi (by exact_mod_cast hby2_hi)
      have c2 : (2 ^ q₁.k : ℤ) ≤ z.2 :=
        le_trans (by exact_mod_cast hby1_lo) hy1_lo
      have cp : (2 ^ (q₂.k + 1) : ℤ) ≤ (2 ^ q₁.k : ℤ) := by exact_mod_cast hp
      omega
  have hj_eq : q₁.j = q₂.j := by
    unfold boxYLo at hy1_lo hy1_hi hy2_lo hy2_hi
    rw [hk_eq] at hy1_lo hy1_hi
    push_cast at hy1_lo hy1_hi hy2_lo hy2_hi
    rcases lt_trichotomy q₁.j q₂.j with hlt | heq | hgt
    · have hm : ((q₁.j + 1 : ℤ)) * (boxSide B q₂.k : ℤ) ≤ (q₂.j : ℤ) * (boxSide B q₂.k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
      linarith
    · exact heq
    · have hm : ((q₂.j + 1 : ℤ)) * (boxSide B q₂.k : ℤ) ≤ (q₁.j : ℤ) * (boxSide B q₂.k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
      linarith
  have hi_eq : q₁.i = q₂.i := by
    unfold boxXLo at hx1_lo hx1_hi hx2_lo hx2_hi
    rw [hk_eq] at hx1_lo hx1_hi
    set S : ℤ := (boxSide B q₂.k : ℤ)
    have hS_pos : 0 < S := Int.natCast_pos.mpr (by unfold boxSide; positivity)
    rcases lt_trichotomy q₁.i q₂.i with hlt | heq | hgt
    · have hm : (q₁.i + 1) * S ≤ q₂.i * S := mul_le_mul_of_nonneg_right (by omega) hS_pos.le
      linarith
    · exact heq
    · have hm : (q₂.i + 1) * S ≤ q₁.i * S := mul_le_mul_of_nonneg_right (by omega) hS_pos.le
      linarith
  apply hne
  cases q₁; cases q₂
  dsimp at hk_eq hj_eq hi_eq
  subst hk_eq; subst hj_eq; subst hi_eq; rfl

/-- Threshold base `B₀_base c` guaranteeing `log B ≥ max 300 (16 * coeffSum c + 16 * coeffBoundLb c)`
and `log(log B) ≥ 4` (`log B ≥ 300 > 4^4 ≥ e^4`), so all poly-log grid/shave ratios are well-ordered. -/
def B0Base (c : CubicCoeffs) : ℝ :=
  Real.exp (max 300 (16 * coeffSum c + 16 * coeffBoundLb c))

lemma sixteen_le_B0Base (c : CubicCoeffs) : 16 ≤ B0Base c := by
  unfold B0Base
  have h300 : (300 : ℝ) ≤ max 300 (16 * coeffSum c + 16 * coeffBoundLb c) := le_max_left _ _
  have hexp : (16 : ℝ) ≤ Real.exp 300 := by
    have h1 := Real.add_one_le_exp 300
    linarith
  exact hexp.trans (Real.exp_le_exp.mpr h300)

lemma log_ge_of_B0Base {c : CubicCoeffs} {B : ℝ} (hB : B0Base c ≤ B) :
    100 ≤ Real.log B ∧
      16 * coeffSum c + 16 * coeffBoundLb c ≤ Real.log B ∧
      4 ≤ Real.log (Real.log B) := by
  have hlog_ge : max 300 (16 * coeffSum c + 16 * coeffBoundLb c) ≤ Real.log B := by
    have hpos : 0 < B0Base c := by unfold B0Base; positivity
    have h := Real.log_le_log hpos hB
    unfold B0Base at h
    rwa [Real.log_exp] at h
  have h300 : 300 ≤ Real.log B := (le_max_left _ _).trans hlog_ge
  have h100 : 100 ≤ Real.log B := by linarith
  have hcoeff : 16 * coeffSum c + 16 * coeffBoundLb c ≤ Real.log B := (le_max_right _ _).trans hlog_ge
  have hll4 : 4 ≤ Real.log (Real.log B) := by
    have he1 : Real.exp 1 ≤ 4 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
      have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp (-1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
          _ = Real.exp (-1 : ℝ) := by
              rw [sq, ← Real.exp_add]; norm_num
      rw [Real.exp_neg] at hsq
      have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos 1)).mp hsq
      norm_num at this; exact this
    have he4 : Real.exp 4 ≤ (300 : ℝ) := by
      have he4_eq : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he4_eq]
      calc (Real.exp 1) ^ 4 ≤ (4 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        _ ≤ 300 := by norm_num
    have := Real.log_le_log (Real.exp_pos 4) (he4.trans h300)
    rwa [Real.log_exp] at this
  exact ⟨h100, hcoeff, hll4⟩

private lemma two_pow_rGrid_bounds {B : ℝ} (hL : 100 ≤ Real.log B) :
    4 * (Real.log B) ^ 400 ≤ ((2 ^ rGrid B : ℕ) : ℝ) ∧
      ((2 ^ rGrid B : ℕ) : ℝ) ≤ 8 * (Real.log B) ^ 400 := by
  have hL_pos : 0 < Real.log B := by linarith
  have hll_pos : 0 < Real.log (Real.log B) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_r : ℕ := Nat.ceil (400 * Real.log (Real.log B) / Real.log 2)
  have hcr_lo : 400 * Real.log (Real.log B) / Real.log 2 ≤ (c_r : ℝ) := Nat.le_ceil _
  have hcr_hi : (c_r : ℝ) < 400 * Real.log (Real.log B) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hexp_eq : Real.exp (400 * Real.log (Real.log B)) = (Real.log B) ^ 400 := by
    rw [show (400 : ℝ) * Real.log (Real.log B) = Real.log ((Real.log B) ^ 400) by
      rw [Real.log_pow]; ring, Real.exp_log (pow_pos hL_pos 400)]
  have h2pow : ((2 ^ rGrid B : ℕ) : ℝ) = 4 * Real.exp ((c_r : ℝ) * Real.log 2) := by
    change ((2 ^ (c_r + 2) : ℕ) : ℝ) = _
    rw [pow_add, Nat.cast_mul, show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num, mul_comm _ 4]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) c_r,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2pow]
  constructor
  · have h1 : 400 * Real.log (Real.log B) ≤ (c_r : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hcr_lo
    calc 4 * (Real.log B) ^ 400 = 4 * Real.exp (400 * Real.log (Real.log B)) := by rw [hexp_eq]
      _ ≤ 4 * Real.exp ((c_r : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
  · have h2 : (c_r : ℝ) * Real.log 2 ≤ 400 * Real.log (Real.log B) + Real.log 2 := by
      have := (lt_div_iff₀ hlog2_pos).mp ((sub_lt_iff_lt_add).mpr hcr_hi)
      linarith
    calc 4 * Real.exp ((c_r : ℝ) * Real.log 2)
        ≤ 4 * Real.exp (400 * Real.log (Real.log B) + Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)
      _ = 8 * (Real.log B) ^ 400 := by
          rw [Real.exp_add, hexp_eq, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring

lemma two_pow_kLo_bounds {B : ℝ} (hL : 100 ≤ Real.log B) :
    (2 ^ 12 : ℝ) * (Real.log B) ^ 1200 ≤ ((2 ^ kLo B : ℕ) : ℝ) ∧
      ((2 ^ kLo B : ℕ) : ℝ) ≤ (2 ^ 13 : ℝ) * (Real.log B) ^ 1200 := by
  have hL_pos : 0 < Real.log B := by linarith
  have hll_pos : 0 < Real.log (Real.log B) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_k : ℕ := Nat.ceil (1200 * Real.log (Real.log B) / Real.log 2)
  have hck_lo : 1200 * Real.log (Real.log B) / Real.log 2 ≤ (c_k : ℝ) := Nat.le_ceil _
  have hck_hi : (c_k : ℝ) < 1200 * Real.log (Real.log B) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hexp_eq : Real.exp (1200 * Real.log (Real.log B)) = (Real.log B) ^ 1200 := by
    rw [show (1200 : ℝ) * Real.log (Real.log B) = Real.log ((Real.log B) ^ 1200) by
      rw [Real.log_pow]; ring, Real.exp_log (pow_pos hL_pos 1200)]
  have h2pow : ((2 ^ kLo B : ℕ) : ℝ) = (2 ^ 12 : ℝ) * Real.exp ((c_k : ℝ) * Real.log 2) := by
    change ((2 ^ (c_k + 12) : ℕ) : ℝ) = _
    rw [pow_add, Nat.cast_mul, mul_comm _ ((2 ^ 12 : ℕ) : ℝ)]
    congr 1
    · push_cast; norm_num
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) c_k,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2pow]
  constructor
  · have h1 : 1200 * Real.log (Real.log B) ≤ (c_k : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hck_lo
    rw [← hexp_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
  · have h2 : (c_k : ℝ) * Real.log 2 ≤ 1200 * Real.log (Real.log B) + Real.log 2 := by
      have := (lt_div_iff₀ hlog2_pos).mp ((sub_lt_iff_lt_add).mpr hck_hi)
      linarith
    calc (2 ^ 12 : ℝ) * Real.exp ((c_k : ℝ) * Real.log 2)
        ≤ (2 ^ 12 : ℝ) * Real.exp (1200 * Real.log (Real.log B) + Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)
      _ = (2 ^ 13 : ℝ) * (Real.log B) ^ 1200 := by
          rw [Real.exp_add, hexp_eq, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring

lemma two_pow_kHi_succ_bounds {B : ℝ}
    (hY_gap : (2 ^ 17 : ℝ) * (Real.log B) ^ 2400 ≤ Real.sqrt B)
    (hL : 100 ≤ Real.log B) :
    kLo B ≤ kHi B ∧
      (1 / 8 : ℝ) * (Real.sqrt B / (Real.log B) ^ 1200) ≤ ((2 ^ (kHi B + 1) : ℕ) : ℝ) ∧
      ((2 ^ (kHi B + 1) : ℕ) : ℝ) ≤ Real.sqrt B / (Real.log B) ^ 1200 := by
  have hL_pos : 0 < Real.log B := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set X : ℝ := Real.sqrt B / (Real.log B) ^ 1200
  have hX_ge : (2 ^ 17 : ℝ) * (Real.log B) ^ 1200 ≤ X := by
    dsimp [X]
    rw [le_div_iff₀ (pow_pos hL_pos 1200)]
    linarith [show (2 ^ 17 : ℝ) * (Real.log B) ^ 1200 * (Real.log B) ^ 1200 =
      (2 ^ 17 : ℝ) * (Real.log B) ^ 2400 by ring]
  have hX_ge_16 : (16 : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ (Real.log B) ^ 1200 := one_le_pow₀ (by linarith)
    nlinarith
  set f_hi : ℕ := Nat.floor (Real.log X / Real.log 2)
  have hf_ge4 : 4 ≤ f_hi := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog2_pos]
    have h16 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log X :=
      Real.log_le_log (by norm_num) (by norm_num; exact hX_ge_16)
    rwa [Real.log_pow, Nat.cast_ofNat] at h16
  have hkHi_eq : kHi B + 1 = f_hi - 1 := by
    unfold kHi; change (f_hi - 2) + 1 = f_hi - 1; omega
  have hf_lo : Real.log X / Real.log 2 - 1 < (f_hi : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log X / Real.log 2)
    linarith
  have hf_hi : (f_hi : ℝ) ≤ Real.log X / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
  have hexp_X : Real.exp (Real.log X) = X := Real.exp_log (by linarith)
  have h2pow_f : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ) = Real.exp ((n : ℝ) * Real.log 2) := fun n => by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hub : ((2 ^ (kHi B + 1) : ℕ) : ℝ) ≤ X := by
    rw [hkHi_eq, h2pow_f]
    have h1 : ((f_hi - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log X := by
      have hsub : ((f_hi - 1 : ℕ) : ℝ) ≤ (f_hi : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le f_hi 1)
      exact (mul_le_mul_of_nonneg_right hsub hlog2_pos.le).trans ((le_div_iff₀ hlog2_pos).mp hf_hi)
    exact (Real.exp_le_exp.mpr h1).trans (le_of_eq hexp_X)
  have hlb : (1 / 8 : ℝ) * X ≤ ((2 ^ (kHi B + 1) : ℕ) : ℝ) := by
    rw [hkHi_eq, h2pow_f]
    have hsub_eq : ((f_hi - 1 : ℕ) : ℝ) = (f_hi : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ f_hi), Nat.cast_one]
    have h1 : Real.log X - 2 * Real.log 2 ≤ ((f_hi - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [hsub_eq]
      have := mul_lt_mul_of_pos_right hf_lo hlog2_pos
      rw [sub_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at this
      linarith
    calc (1 / 8 : ℝ) * X
        ≤ (1 / 4 : ℝ) * X := by linarith
      _ = Real.exp (Real.log X - 2 * Real.log 2) := by
          rw [Real.exp_sub, hexp_X, show (2 : ℝ) * Real.log 2 = Real.log 4 by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring,
            Real.exp_log (by norm_num : (0 : ℝ) < 4)]
          ring
      _ ≤ Real.exp (((f_hi - 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
  have hklo_le : kLo B ≤ kHi B := by
    have h2klo := (two_pow_kLo_bounds hL).2
    have hpow_lt : ((2 ^ kLo B : ℕ) : ℝ) < ((2 ^ (kHi B + 1) : ℕ) : ℝ) := by
      calc ((2 ^ kLo B : ℕ) : ℝ) ≤ (2 ^ 13 : ℝ) * (Real.log B) ^ 1200 := h2klo
        _ < (1 / 8 : ℝ) * ((2 ^ 17 : ℝ) * (Real.log B) ^ 1200) := by
            have : (0 : ℝ) < (Real.log B) ^ 1200 := pow_pos hL_pos 1200
            linarith
        _ ≤ (1 / 8 : ℝ) * X := mul_le_mul_of_nonneg_left hX_ge (by norm_num)
        _ ≤ ((2 ^ (kHi B + 1) : ℕ) : ℝ) := hlb
    have hnat_lt : 2 ^ kLo B < 2 ^ (kHi B + 1) := by exact_mod_cast hpow_lt
    have hk_lt : kLo B < kHi B + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat_lt
    omega
  exact ⟨hklo_le, hlb, hub⟩

/-- Existence of threshold `B₀(c) ≥ B0Base c ≥ 16` above which `2^17 * (log B)^2400 ≤ √B`. -/
lemma exists_B0_full (c : CubicCoeffs) :
    ∃ B₀ : ℝ, B0Base c ≤ B₀ ∧
      ∀ {B : ℝ}, B₀ ≤ B → (2 ^ 17 : ℝ) * (Real.log B) ^ 2400 ≤ Real.sqrt B := by
  have htend : Filter.Tendsto (fun B : ℝ => (Real.log B) ^ 4800 / (1 * B + 0))
      Filter.atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 4800 one_ne_zero
  have hev := (Metric.tendsto_nhds.mp htend ((1 / (2 ^ 34 : ℝ))) (by norm_num)).and
    (Filter.eventually_ge_atTop (B0Base c))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨B₀, hB₀⟩ := hev
  refine ⟨max B₀ (B0Base c), le_max_right _ _, fun {B} hB => ?_⟩
  obtain ⟨hdist, hB_base⟩ := hB₀ B ((le_max_left _ _).trans hB)
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB_base
  have hB_pos : 0 < B := by linarith
  have hL_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  rw [Real.dist_eq, sub_zero, one_mul, add_zero,
    abs_of_nonneg (div_nonneg (pow_nonneg hL_nn 4800) hB_pos.le)] at hdist
  have hsq_le : ((2 ^ 17 : ℝ) * (Real.log B) ^ 2400) ^ 2 ≤ (Real.sqrt B) ^ 2 := by
    rw [Real.sq_sqrt hB_pos.le]
    have hmul := (div_lt_iff₀ hB_pos).mp hdist
    calc ((2 ^ 17 : ℝ) * (Real.log B) ^ 2400) ^ 2
        = (2 ^ 34 : ℝ) * (Real.log B) ^ 4800 := by ring
      _ ≤ (2 ^ 34 : ℝ) * ((1 / (2 ^ 34 : ℝ)) * B) :=
          mul_le_mul_of_nonneg_left hmul.le (by norm_num)
      _ = B := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg B) hsq_le

/-- Every lattice point `z` in the active `y`-band `2^(kLo B) ≤ z.2 < 2^(kHi B + 1)` belongs to a
grid square `⟨k, j, i⟩` with `k ∈ activeKBands B` and `j < 2 ^ rGrid B`; moreover, if
`|i| > boxIMax B`, then `|(z.1 : ℝ) / (z.2 : ℝ)| > (log B)^13`. -/
lemma exists_gridBox_of_mem_yBand {B : ℝ} (hL : 100 ≤ Real.log B) {z : ℤ × ℤ}
    (hy_lo : ((2 ^ kLo B : ℕ) : ℤ) ≤ z.2)
    (hy_hi : z.2 < ((2 ^ (kHi B + 1) : ℕ) : ℤ)) :
    ∃ q : GridBox, q.k ∈ activeKBands B ∧ q.j < 2 ^ rGrid B ∧ z ∈ boxFinset B q ∧
      (¬ (-boxIMax B ≤ q.i ∧ q.i ≤ boxIMax B) →
        (Real.log B) ^ 13 < |(z.1 : ℝ) / (z.2 : ℝ)|) := by
  have hy_pos : 1 ≤ z.2.natAbs := Int.natAbs_pos.mpr (by
    have : (1 : ℤ) ≤ ((2 ^ kLo B : ℕ) : ℤ) := by exact_mod_cast (Nat.one_le_two_pow (n := kLo B))
    omega)
  have hy_eq : (z.2.natAbs : ℤ) = z.2 := Int.natAbs_of_nonneg (by
    have : (0 : ℤ) ≤ ((2 ^ kLo B : ℕ) : ℤ) := Nat.cast_nonneg _
    omega)
  set k : ℕ := Nat.log 2 z.2.natAbs
  have hk_lo : kLo B ≤ k := by
    have h1 : 2 ^ kLo B ≤ z.2.natAbs := by
      have : ((2 ^ kLo B : ℕ) : ℤ) ≤ (z.2.natAbs : ℤ) := by rwa [hy_eq]
      exact_mod_cast this
    exact (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr h1
  have hk_hi : k ≤ kHi B := by
    have h1 : z.2.natAbs < 2 ^ (kHi B + 1) := by
      have : (z.2.natAbs : ℤ) < ((2 ^ (kHi B + 1) : ℕ) : ℤ) := by rwa [hy_eq]
      exact_mod_cast this
    exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega)).mpr h1)
  have hk_r : rGrid B ≤ k :=
    (Nat.le_add_right (rGrid B) 10).trans ((rGrid_le_kLo B).trans hk_lo)
  set S : ℕ := boxSide B k
  have hS_pos : 0 < S := Nat.pos_of_ne_zero (by dsimp [S]; unfold boxSide; positivity)
  have hS_int_pos : (0 : ℤ) < (S : ℤ) := Int.natCast_pos.mpr hS_pos
  have hy_ge_2k : 2 ^ k ≤ z.2.natAbs := Nat.pow_log_le_self 2 (by omega)
  have hy_lt_2k1 : z.2.natAbs < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
  set j : ℕ := (z.2.natAbs - 2 ^ k) / S
  have hj_lt : j < 2 ^ rGrid B := by
    have hmul : 2 ^ rGrid B * S = 2 ^ k := two_pow_rGrid_mul_boxSide hk_r
    have hsub_lt : z.2.natAbs - 2 ^ k < 2 ^ rGrid B * S := by
      rw [hmul]; rw [pow_succ'] at hy_lt_2k1; omega
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hsub_lt)
  set i : ℤ := z.1 / (S : ℤ)
  refine ⟨⟨k, j, i⟩, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, hj_lt, ?_, ?_⟩
  · rw [mem_boxFinset_int]
    dsimp [boxXLo, boxYLo]
    have hx_mod_nn : 0 ≤ z.1 % (S : ℤ) := Int.emod_nonneg z.1 hS_int_pos.ne'
    have hx_mod_lt : z.1 % (S : ℤ) < (S : ℤ) := Int.emod_lt_of_pos z.1 hS_int_pos
    have hx_ediv : (S : ℤ) * i + z.1 % (S : ℤ) = z.1 := Int.mul_ediv_add_emod z.1 (S : ℤ)
    have hy_div_le : j * S ≤ z.2.natAbs - 2 ^ k := Nat.div_mul_le_self _ S
    have hy_lt_div : z.2.natAbs - 2 ^ k < j * S + S := by
      have h1 : S * j + (z.2.natAbs - 2 ^ k) % S = z.2.natAbs - 2 ^ k :=
        Nat.div_add_mod (z.2.natAbs - 2 ^ k) S
      have h2 : (z.2.natAbs - 2 ^ k) % S < S := Nat.mod_lt (z.2.natAbs - 2 ^ k) hS_pos
      have h3 : S * j = j * S := mul_comm S j
      omega
    have hy_lo_nat : 2 ^ k + j * S ≤ z.2.natAbs := by omega
    have hy_hi_nat : z.2.natAbs < 2 ^ k + j * S + S := by omega
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [← hy_eq]; exact_mod_cast hy_lo_nat
    · rw [← hy_eq]; exact_mod_cast hy_hi_nat
  · intro hi_out
    dsimp at hi_out
    have hL_pos : 0 < Real.log B := by linarith
    have hy_r_pos : (0 : ℝ) < (z.2 : ℝ) := by
      have : (0 : ℤ) < z.2 := by
        have : (1 : ℤ) ≤ ((2 ^ kLo B : ℕ) : ℤ) := by exact_mod_cast (Nat.one_le_two_pow (n := kLo B))
        omega
      exact Int.cast_pos.mpr this
    have hy_le_2k1 : (z.2 : ℝ) ≤ 2 * ((2 ^ rGrid B : ℕ) : ℝ) * (S : ℝ) := by
      have hmul : 2 ^ rGrid B * S = 2 ^ k := two_pow_rGrid_mul_boxSide hk_r
      have h1 : z.2.natAbs ≤ 2 * (2 ^ rGrid B * S) := by
        rw [hmul]; rw [pow_succ'] at hy_lt_2k1; omega
      have hr : ((z.2.natAbs : ℕ) : ℝ) ≤ ((2 * (2 ^ rGrid B * S) : ℕ) : ℝ) := Nat.cast_le.mpr h1
      have hzr : ((z.2.natAbs : ℕ) : ℝ) = (z.2 : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hy_eq; simpa using this
      push_cast at hr ⊢; linarith
    have hi_abs_gt : (boxIMax B : ℝ) + 1 ≤ |(i : ℝ)| := by
      have hIM_nn : (0 : ℤ) ≤ boxIMax B := by unfold boxIMax; exact Nat.cast_nonneg _
      have : boxIMax B + 1 ≤ |i| := by
        rcases not_and_or.mp hi_out with h1 | h2
        · push Not at h1
          have hi_neg : i < 0 := by omega
          rw [abs_of_neg hi_neg]; omega
        · push Not at h2
          have hi_pos : 0 ≤ i := by omega
          rw [abs_of_nonneg hi_pos]; omega
      have hr : ((boxIMax B + 1 : ℤ) : ℝ) ≤ ((|i| : ℤ) : ℝ) := Int.cast_le.mpr this
      simpa using hr
    have hx_abs_ge : (|(i : ℝ)| - 1) * (S : ℝ) ≤ |(z.1 : ℝ)| := by
      have hx_mod_nn : 0 ≤ z.1 % (S : ℤ) := Int.emod_nonneg z.1 hS_int_pos.ne'
      have hx_mod_lt : z.1 % (S : ℤ) < (S : ℤ) := Int.emod_lt_of_pos z.1 hS_int_pos
      have hx_ediv : (S : ℤ) * i + z.1 % (S : ℤ) = z.1 := Int.mul_ediv_add_emod z.1 (S : ℤ)
      have h1 : (i : ℝ) * (S : ℝ) ≤ (z.1 : ℝ) := by
        have : i * (S : ℤ) ≤ z.1 := by linarith
        exact_mod_cast this
      have h2 : (z.1 : ℝ) ≤ ((i : ℝ) + 1) * (S : ℝ) := by
        have : z.1 ≤ (i + 1) * (S : ℤ) := by linarith
        exact_mod_cast this
      have hS_r_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
      rcases le_or_gt 0 (i : ℝ) with hi_nn | hi_neg
      · rw [abs_of_nonneg hi_nn]
        have hsub_le : ((i : ℝ) - 1) * (S : ℝ) ≤ (i : ℝ) * (S : ℝ) := by linarith
        exact hsub_le.trans (h1.trans (le_abs_self _))
      · rw [abs_of_neg hi_neg]
        have : (-(i : ℝ) - 1) * (S : ℝ) ≤ -(z.1 : ℝ) := by
          have : -(((i : ℝ) + 1) * (S : ℝ)) = (-(i : ℝ) - 1) * (S : ℝ) := by ring
          linarith
        exact this.trans (neg_le_abs _)
    have hIM_ge : 4 * (Real.log B) ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ) + 2 ≤ (boxIMax B : ℝ) := by
      have hc := Nat.le_ceil (4 * (Real.log B) ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ))
      unfold boxIMax
      have hcast : (((Nat.ceil (4 * (Real.log B) ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ)) + 4 : ℕ) : ℤ) : ℝ) =
          (Nat.ceil (4 * (Real.log B) ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ)) : ℝ) + 4 := by
        rw [Int.cast_natCast, Nat.cast_add, Nat.cast_ofNat]
      rw [hcast]; linarith
    have hx_gt : 2 * (Real.log B) ^ 13 * (z.2 : ℝ) < |(z.1 : ℝ)| := by
      have hS_r_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
      calc 2 * (Real.log B) ^ 13 * (z.2 : ℝ)
          ≤ 2 * (Real.log B) ^ 13 * (2 * ((2 ^ rGrid B : ℕ) : ℝ) * (S : ℝ)) :=
            mul_le_mul_of_nonneg_left hy_le_2k1 (by positivity)
        _ = (4 * (Real.log B) ^ 13 * ((2 ^ rGrid B : ℕ) : ℝ)) * (S : ℝ) := by ring
        _ < (|(i : ℝ)| - 1) * (S : ℝ) :=
            mul_lt_mul_of_pos_right (by linarith) hS_r_pos
        _ ≤ |(z.1 : ℝ)| := hx_abs_ge
    rw [abs_div, abs_of_pos hy_r_pos, lt_div_iff₀ hy_r_pos]
    have : (Real.log B) ^ 13 * (z.2 : ℝ) ≤ 2 * (Real.log B) ^ 13 * (z.2 : ℝ) := by
      have : 0 < (Real.log B) ^ 13 * (z.2 : ℝ) := by positivity
      linarith
    linarith

/-- Uniform geometric and arithmetic invariants for every point `z ∈ boxFinset B q` in a good box
`q ∈ goodBoxes c B` (`B ≥ B0Base c`). -/
theorem goodBox_point_invariants {c : CubicCoeffs} {B : ℝ} (hB : B0Base c ≤ B)
    {q : GridBox} (hq : q ∈ goodBoxes c B) {z : ℤ × ℤ} (hz : z ∈ boxFinset B q) :
    let L := Real.log B
    let Y := boxYCenter B q
    let S := (boxSide B q.k : ℝ)
    (1024 ≤ S ∧ S ≤ Y / (4 * L ^ 400)) ∧
      (L ^ 1200 ≤ Y ∧ Y ≤ Real.sqrt B / L ^ 1200) ∧
      ((1 / 2 : ℝ) * Y ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * Y ∧ |(z.2 : ℝ) - Y| ≤ S / 2) ∧
      (|(z.1 : ℝ) / (z.2 : ℝ) - boxSlope B q| ≤ L ^ (-385 : ℝ) ∧
        |(z.1 : ℝ) / (z.2 : ℝ)| ≤ 2 * L ^ 13) ∧
      ((1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ∧
        |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ≤ L ^ 41) ∧
      ((1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3 ≤ ((evalCubic c z.1 z.2).natAbs : ℝ) ∧
        ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ 8 * L ^ 41 * Y ^ 3) ∧
      ((1 / 2 : ℝ) * Y ≤ (height2 z : ℝ) ∧ (height2 z : ℝ) ≤ 4 * L ^ 13 * Y) ∧
      Disjoint (halfADivisors c B q z) (halfBDivisors c B q z) := by
  obtain ⟨hL100, hcoeff, _⟩ := log_ge_of_B0Base hB
  set L : ℝ := Real.log B
  set Y : ℝ := boxYCenter B q
  set S : ℝ := (boxSide B q.k : ℝ)
  have hL_pos : 0 < L := by linarith
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  have hK_le : coeffSum c ≤ L / 16 := by
    have hclb := coeffBoundLb_pos c; linarith
  obtain ⟨hq_band, hu0_le, hfu0_ge⟩ := Finset.mem_filter.mp hq
  obtain ⟨hk_mem, hj_lt, _, _⟩ := mem_allBandBoxes.mp hq_band
  obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk_mem
  have hk_r10 : rGrid B + 10 ≤ q.k := (rGrid_le_kLo B).trans hk_lo
  have hk_r : rGrid B ≤ q.k := (Nat.le_add_right _ 10).trans hk_r10
  obtain ⟨hby_lo, hby_hi⟩ := boxY_bounds_of_lt hk_r hj_lt
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := mem_boxFinset_int.mp hz
  -- 1. S and Y bounds
  have hS_1024 : (1024 : ℝ) ≤ S := by
    have h1 : 2 ^ 10 ≤ boxSide B q.k := by
      unfold boxSide; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : ((2 ^ 10 : ℕ) : ℝ) ≤ S := Nat.cast_le.mpr h1
    norm_num at hr; exact hr
  have hS_pos : 0 < S := by linarith
  have hY_ge_2k : ((2 ^ q.k : ℕ) : ℝ) ≤ Y := by
    dsimp [Y]; unfold boxYCenter
    have : ((2 ^ q.k : ℕ) : ℝ) ≤ (boxYLo B q : ℝ) := Nat.cast_le.mpr hby_lo
    linarith
  have hY_le_2k1 : Y ≤ ((2 ^ (q.k + 1) : ℕ) : ℝ) := by
    dsimp [Y]; unfold boxYCenter
    have : (boxYLo B q : ℝ) + (boxSide B q.k : ℝ) ≤ ((2 ^ (q.k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hby_hi
    dsimp [S] at *; linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_ge_2k
  have hS_le_Y : S ≤ Y / (4 * L ^ 400) := by
    have hmul : ((2 ^ rGrid B : ℕ) : ℝ) * (boxSide B q.k : ℝ) = ((2 ^ q.k : ℕ) : ℝ) := by
      exact_mod_cast two_pow_rGrid_mul_boxSide hk_r
    have hr_lo := (two_pow_rGrid_bounds hL100).1
    rw [le_div_iff₀ (by positivity)]
    calc S * (4 * L ^ 400) = (4 * L ^ 400) * S := mul_comm _ _
      _ ≤ ((2 ^ rGrid B : ℕ) : ℝ) * S := mul_le_mul_of_nonneg_right hr_lo hS_pos.le
      _ = ((2 ^ q.k : ℕ) : ℝ) := hmul
      _ ≤ Y := hY_ge_2k
  have hS_le_Y8 : S ≤ Y / 8 := by
    have h1 : (8 : ℝ) ≤ 4 * L ^ 400 := by
      have : (2 : ℝ) ≤ L ^ 400 := by
        calc (2 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
          _ ≤ L ^ 400 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    exact hS_le_Y.trans (div_le_div_of_nonneg_left hY_pos.le (by norm_num) h1)
  have hY_lo : L ^ 1200 ≤ Y := by
    have h1 := (two_pow_kLo_bounds hL100).1
    have h2 : ((2 ^ kLo B : ℕ) : ℝ) ≤ ((2 ^ q.k : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) hk_lo)
    have h3 : L ^ 1200 ≤ (2 ^ 12 : ℝ) * L ^ 1200 := by
      have : 0 ≤ L ^ 1200 := by positivity
      linarith
    exact h3.trans (h1.trans (h2.trans hY_ge_2k))
  have hY_hi : Y ≤ Real.sqrt B / L ^ 1200 := by
    have h1 : q.k + 1 ≤ kHi B + 1 := Nat.succ_le_succ hk_hi
    have h2 : ((2 ^ (q.k + 1) : ℕ) : ℝ) ≤ ((2 ^ (kHi B + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) h1)
    let X : ℝ := Real.sqrt B / (Real.log B) ^ 1200
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX_gt1 : 1 < X := by
      by_contra hle
      push Not at hle
      have hfl0 : Nat.floor (Real.log X / Real.log 2) = 0 := by
        have hX_nn : 0 ≤ X := by dsimp [X]; positivity
        rcases eq_or_lt_of_le hX_nn with hX0 | hX_pos
        · rw [← hX0, Real.log_zero, zero_div, Nat.floor_zero]
        · have : Real.log X ≤ 0 := Real.log_nonpos hX_pos.le hle
          exact Nat.floor_eq_zero.mpr
            (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg this hlog2_pos.le) zero_lt_one)
      have hkHi0 : kHi B = 0 := by unfold kHi; dsimp [X] at hfl0; rw [hfl0]
      have : kLo B = 0 := by omega
      unfold kLo at this; omega
    have h2pow_kHi : ((2 ^ (kHi B + 1) : ℕ) : ℝ) ≤ X := by
      have hf_ge2 : 2 ≤ Nat.floor (Real.log X / Real.log 2) := by
        by_contra hlt
        have hkHi0 : kHi B = 0 := by unfold kHi; dsimp [X] at hlt; omega
        have : kLo B = 0 := by omega
        unfold kLo at this; omega
      have hsub : kHi B + 1 ≤ Nat.floor (Real.log X / Real.log 2) := by
        unfold kHi; dsimp [X] at hf_ge2 ⊢; omega
      have hr : ((kHi B + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log X := by
        calc ((kHi B + 1 : ℕ) : ℝ) * Real.log 2
            ≤ (Nat.floor (Real.log X / Real.log 2) : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) hlog2_pos.le
          _ ≤ (Real.log X / Real.log 2) * Real.log 2 :=
              mul_le_mul_of_nonneg_right
                (Nat.floor_le (div_nonneg (Real.log_nonneg hX_gt1.le) hlog2_pos.le)) hlog2_pos.le
          _ = Real.log X := div_mul_cancel₀ _ hlog2_pos.ne'
      calc ((2 ^ (kHi B + 1) : ℕ) : ℝ)
          = Real.exp (((kHi B + 1 : ℕ) : ℝ) * Real.log 2) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (kHi B + 1),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr hr
        _ = X := Real.exp_log (zero_lt_one.trans hX_gt1)
    exact hY_le_2k1.trans (h2.trans h2pow_kHi)
  -- 2. Coordinate distance from box center
  have hz2_diff : |(z.2 : ℝ) - Y| ≤ S / 2 := by
    dsimp [Y, S]; unfold boxYCenter
    have h1 : (boxYLo B q : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hy_lo
    have h2 : (z.2 : ℝ) ≤ (boxYLo B q : ℝ) + (boxSide B q.k : ℝ) := by
      have hr : (z.2 : ℝ) ≤ (((boxYLo B q : ℤ) + (boxSide B q.k : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr hy_hi.le
      push_cast at hr; exact hr
    rw [abs_le]; constructor <;> linarith
  have hz1_diff : |(z.1 : ℝ) - boxXCenter B q| ≤ S / 2 := by
    dsimp [S]; unfold boxXCenter
    have h1 : (boxXLo B q : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hx_lo
    have h2 : (z.1 : ℝ) ≤ (boxXLo B q : ℝ) + (boxSide B q.k : ℝ) := by
      have hr : (z.1 : ℝ) ≤ ((boxXLo B q + (boxSide B q.k : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr hx_hi.le
      push_cast at hr; exact hr
    rw [abs_le]; constructor <;> linarith
  have hz2_bounds : (1 / 2 : ℝ) * Y ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * Y := by
    obtain ⟨h1, h2⟩ := abs_le.mp hz2_diff
    constructor <;> linarith
  have hz2_pos : 0 < (z.2 : ℝ) := lt_of_lt_of_le (by positivity) hz2_bounds.1
  -- 3. Slope variation across box
  have hsl_diff : |(z.1 : ℝ) / (z.2 : ℝ) - boxSlope B q| ≤ L ^ (-385 : ℝ) := by
    unfold boxSlope
    have hsub_eq : (z.1 : ℝ) / (z.2 : ℝ) - boxXCenter B q / Y =
        (((z.1 : ℝ) - boxXCenter B q) - (boxXCenter B q / Y) * ((z.2 : ℝ) - Y)) / (z.2 : ℝ) := by
      field_simp [hz2_pos.ne', hY_pos.ne']; ring
    rw [hsub_eq, abs_div, abs_of_pos hz2_pos]
    have hnum_le : |((z.1 : ℝ) - boxXCenter B q) - (boxXCenter B q / Y) * ((z.2 : ℝ) - Y)| ≤
        (1 + L ^ 13) * (S / 2) := by
      calc |((z.1 : ℝ) - boxXCenter B q) - (boxXCenter B q / Y) * ((z.2 : ℝ) - Y)|
          ≤ |(z.1 : ℝ) - boxXCenter B q| + |(boxXCenter B q / Y) * ((z.2 : ℝ) - Y)| :=
            abs_sub _ _
        _ = |(z.1 : ℝ) - boxXCenter B q| + |boxSlope B q| * |(z.2 : ℝ) - Y| := by
            rw [abs_mul]; rfl
        _ ≤ S / 2 + L ^ 13 * (S / 2) :=
            add_le_add hz1_diff (mul_le_mul hu0_le hz2_diff (abs_nonneg _) (by positivity))
        _ = (1 + L ^ 13) * (S / 2) := by ring
    calc |((z.1 : ℝ) - boxXCenter B q) - (boxXCenter B q / Y) * ((z.2 : ℝ) - Y)| / (z.2 : ℝ)
        ≤ ((1 + L ^ 13) * (S / 2)) / ((1 / 2 : ℝ) * Y) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hz2_bounds.1
      _ = (1 + L ^ 13) * (S / Y) := by field_simp [hY_pos.ne']
      _ ≤ (2 * L ^ 13) * (1 / (4 * L ^ 400)) := by
          have h1 : 1 + L ^ 13 ≤ 2 * L ^ 13 := by
            have : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ (by linarith)
            linarith
          have h2 : S / Y ≤ 1 / (4 * L ^ 400) := by
            rw [div_le_div_iff₀ hY_pos (by positivity), one_mul]
            exact (le_div_iff₀ (by positivity)).mp hS_le_Y
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ L ^ (-385 : ℝ) := by
          rw [show (-385 : ℝ) = -((385 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast]
          have : (2 * L ^ 13) * (1 / (4 * L ^ 400)) = 1 / (2 * L ^ 387) := by
            field_simp [hL_pos.ne']; ring
          rw [this, one_div]
          refine inv_anti₀ (pow_pos hL_pos 385) ?_
          have hL2 : (1 : ℝ) ≤ 2 * L ^ 2 := by nlinarith
          calc L ^ 385 = L ^ 385 * 1 := (mul_one _).symm
            _ ≤ L ^ 385 * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hL2 (by positivity)
            _ = 2 * L ^ 387 := by ring
  have hu_le : |(z.1 : ℝ) / (z.2 : ℝ)| ≤ 2 * L ^ 13 := by
    have h1 : L ^ (-385 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ (by linarith)
    have h3 : |(z.1 : ℝ) / (z.2 : ℝ)| ≤ |boxSlope B q| + |(z.1 : ℝ) / (z.2 : ℝ) - boxSlope B q| := by
      have := abs_add_le (boxSlope B q) ((z.1 : ℝ) / (z.2 : ℝ) - boxSlope B q)
      simpa using this
    linarith
  -- 4. Cubic value on box
  have hcub_diff : |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 - realCubic c (boxSlope B q) 1| ≤
      (1 / 2 : ℝ) * L ^ (-12 : ℝ) := by
    set u := (z.1 : ℝ) / (z.2 : ℝ)
    set u₀ := boxSlope B q
    have hfac : realCubic c u 1 - realCubic c u₀ 1 =
        (u - u₀) * ((u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀) + (c.a2 : ℝ)) := by
      unfold realCubic; ring
    have hpoly_le : |(u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀) + (c.a2 : ℝ)| ≤
        16 * coeffSum c * L ^ 26 := by
      have hu0_2 : |u₀| ≤ 2 * L ^ 13 := hu0_le.trans (by
        have : (0 : ℝ) ≤ L ^ 13 := by positivity
        linarith)
      have hL13_1 : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ (by linarith)
      have hL26_1 : (1 : ℝ) ≤ L ^ 26 := one_le_pow₀ (by linarith)
      have ha1_le : |(c.a1 : ℝ)| ≤ coeffSum c := by
        unfold coeffSum; linarith [abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
      have ha2_le : |(c.a2 : ℝ)| ≤ coeffSum c := by
        unfold coeffSum; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a3 : ℝ)]
      have hq1 : |u ^ 2 + u * u₀ + u₀ ^ 2| ≤ 12 * L ^ 26 := by
        calc |u ^ 2 + u * u₀ + u₀ ^ 2|
            ≤ |u ^ 2 + u * u₀| + |u₀ ^ 2| := abs_add_le _ _
          _ ≤ |u ^ 2| + |u * u₀| + |u₀ ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = |u| ^ 2 + |u| * |u₀| + |u₀| ^ 2 := by simp [abs_mul, abs_pow]
          _ ≤ (2 * L ^ 13) ^ 2 + (2 * L ^ 13) * (2 * L ^ 13) + (2 * L ^ 13) ^ 2 :=
              add_le_add (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hu_le 2)
                (mul_le_mul hu_le hu0_2 (abs_nonneg _) (by positivity)))
                (pow_le_pow_left₀ (abs_nonneg _) hu0_2 2)
          _ = 12 * L ^ 26 := by ring
      have hq2 : |(c.a1 : ℝ) * (u + u₀)| ≤ 3 * coeffSum c * L ^ 26 := by
        rw [abs_mul]
        have huu0 : |u + u₀| ≤ 3 * L ^ 26 := by
          calc |u + u₀| ≤ |u| + |u₀| := abs_add_le _ _
            _ ≤ 2 * L ^ 13 + L ^ 13 := add_le_add hu_le hu0_le
            _ = 3 * L ^ 13 * 1 := by ring
            _ ≤ 3 * L ^ 13 * L ^ 13 := mul_le_mul_of_nonneg_left hL13_1 (by positivity)
            _ = 3 * L ^ 26 := by ring
        calc |(c.a1 : ℝ)| * |u + u₀| ≤ coeffSum c * (3 * L ^ 26) :=
              mul_le_mul ha1_le huu0 (abs_nonneg _) (by linarith)
          _ = 3 * coeffSum c * L ^ 26 := by ring
      calc |(u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀) + (c.a2 : ℝ)|
          ≤ |(u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀)| + |(c.a2 : ℝ)| := abs_add_le _ _
        _ ≤ |u ^ 2 + u * u₀ + u₀ ^ 2| + |(c.a1 : ℝ) * (u + u₀)| + |(c.a2 : ℝ)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ 12 * L ^ 26 + 3 * coeffSum c * L ^ 26 + coeffSum c * L ^ 26 := by
            refine add_le_add (add_le_add hq1 hq2) ?_
            calc |(c.a2 : ℝ)| ≤ coeffSum c * 1 := by rw [mul_one]; exact ha2_le
              _ ≤ coeffSum c * L ^ 26 := mul_le_mul_of_nonneg_left hL26_1 (by linarith)
        _ ≤ 12 * coeffSum c * L ^ 26 + 3 * coeffSum c * L ^ 26 + coeffSum c * L ^ 26 := by
            have : 12 * L ^ 26 ≤ 12 * coeffSum c * L ^ 26 := by
              calc 12 * L ^ 26 = 12 * 1 * L ^ 26 := by ring
                _ ≤ 12 * coeffSum c * L ^ 26 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1 (by norm_num))
                      (by positivity)
            linarith
        _ = 16 * coeffSum c * L ^ 26 := by ring
    rw [hfac, abs_mul]
    calc |u - u₀| * |(u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀) + (c.a2 : ℝ)|
        ≤ L ^ (-385 : ℝ) * (16 * coeffSum c * L ^ 26) :=
          mul_le_mul hsl_diff hpoly_le (abs_nonneg _) (by positivity)
      _ ≤ L ^ (-385 : ℝ) * (L * L ^ 26) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (by positivity)
      _ = L ^ (-358 : ℝ) := by
          rw [show L * L ^ 26 = L ^ (27 : ℕ) by ring, ← Real.rpow_natCast L 27,
            ← Real.rpow_add hL_pos]
          norm_num
      _ ≤ (1 / 2 : ℝ) * L ^ (-12 : ℝ) := by
          have h1 : L ^ (-358 : ℝ) = L ^ (-346 : ℝ) * L ^ (-12 : ℝ) := by
            rw [← Real.rpow_add hL_pos]; norm_num
          rw [h1]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc L ^ (-346 : ℝ) ≤ L ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = L⁻¹ := Real.rpow_neg_one L
            _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hfu_lo : (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| := by
    have htri := abs_add_le (realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1)
      (realCubic c (boxSlope B q) 1 - realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1)
    rw [add_sub_cancel, abs_sub_comm] at htri
    linarith
  have hfu_hi : |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| ≤ L ^ 41 := by
    have hr := abs_realCubic_le c ((z.1 : ℝ) / (z.2 : ℝ), 1)
    have hmax : max |(z.1 : ℝ) / (z.2 : ℝ)| |(1 : ℝ)| ≤ 2 * L ^ 13 :=
      max_le hu_le (by
        rw [abs_one]
        have : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ (by linarith)
        linarith)
    calc |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1|
        ≤ coeffSum c * (max |(z.1 : ℝ) / (z.2 : ℝ)| |(1 : ℝ)|) ^ 3 := hr
      _ ≤ (L / 16) * (2 * L ^ 13) ^ 3 :=
          mul_le_mul hK_le (pow_le_pow_left₀ (by positivity) hmax 3) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * L ^ 40 := by ring
      _ ≤ L ^ 41 := by
          have : (1 : ℝ) ≤ L := by linarith
          calc (1 / 2 : ℝ) * L ^ 40 ≤ 1 * (L ^ 40 * L) :=
                mul_le_mul (by norm_num) (le_mul_of_one_le_right (by positivity) this)
                  (by positivity) zero_le_one
            _ = L ^ 41 := by ring
  have hhom : ((evalCubic c z.1 z.2).natAbs : ℝ) =
      (z.2 : ℝ) ^ 3 * |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| := by
    have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
      unfold evalCubic realCubic; push_cast; ring
    have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
    simp only [Int.cast_abs, Int.cast_natCast] at h2
    have h3 : realCubic c (z.1 : ℝ) (z.2 : ℝ) =
        (z.2 : ℝ) ^ 3 * realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1 := by
      unfold realCubic; field_simp [hz2_pos.ne']
    rw [← h2, h1, h3, abs_mul, abs_pow, abs_of_pos hz2_pos]
  have hMz_lo : (1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3 ≤ ((evalCubic c z.1 z.2).natAbs : ℝ) := by
    rw [hhom]
    calc (1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3
        = ((1 / 2 : ℝ) * Y) ^ 3 * ((1 / 2 : ℝ) * L ^ (-12 : ℝ)) := by ring
      _ ≤ (z.2 : ℝ) ^ 3 * |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1| :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hz2_bounds.1 3) hfu_lo
            (by positivity) (by positivity)
  have hMz_hi : ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ 8 * L ^ 41 * Y ^ 3 := by
    rw [hhom]
    calc (z.2 : ℝ) ^ 3 * |realCubic c ((z.1 : ℝ) / (z.2 : ℝ)) 1|
        ≤ (2 * Y) ^ 3 * L ^ 41 :=
          mul_le_mul (pow_le_pow_left₀ hz2_pos.le hz2_bounds.2 3) hfu_hi
            (abs_nonneg _) (by positivity)
      _ = 8 * L ^ 41 * Y ^ 3 := by ring
  have hht_lo : (1 / 2 : ℝ) * Y ≤ (height2 z : ℝ) := by
    rw [← max_abs_intCast_eq_height2 z]
    exact (hz2_bounds.1.trans (le_abs_self _)).trans (le_max_right _ _)
  have hht_hi : (height2 z : ℝ) ≤ 4 * L ^ 13 * Y := by
    rw [← max_abs_intCast_eq_height2 z]
    have hx_le : |(z.1 : ℝ)| ≤ 4 * L ^ 13 * Y := by
      rw [abs_div, abs_of_pos hz2_pos] at hu_le
      calc |(z.1 : ℝ)| ≤ 2 * L ^ 13 * (z.2 : ℝ) := (div_le_iff₀ hz2_pos).mp hu_le
        _ ≤ 2 * L ^ 13 * (2 * Y) := mul_le_mul_of_nonneg_left hz2_bounds.2 (by positivity)
        _ = 4 * L ^ 13 * Y := by ring
    refine max_le hx_le ?_
    rw [abs_of_pos hz2_pos]
    have : (1 : ℝ) ≤ 2 * L ^ 13 := by
      have : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ (by linarith)
      linarith
    calc (z.2 : ℝ) ≤ 1 * (2 * Y) := by rw [one_mul]; exact hz2_bounds.2
      _ ≤ (2 * L ^ 13) * (2 * Y) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 4 * L ^ 13 * Y := by ring
  have hdisj_AB : Disjoint (halfADivisors c B q z) (halfBDivisors c B q z) := by
    rw [Finset.disjoint_left]
    intro w₁ hwA hwB
    obtain ⟨hw_div, _, hwA_hi⟩ := Finset.mem_filter.mp hwA
    obtain ⟨_, _, hwB_hi⟩ := Finset.mem_filter.mp hwB
    set M := (evalCubic c z.1 z.2).natAbs
    have hmul : w₁ * (M / w₁) = M := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hw_div)
    have hmul_r : (w₁ : ℝ) * ((M / w₁ : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hmul
    have hwA_ub : (w₁ : ℝ) ≤ Y ^ (3 / 2 : ℝ) / L ^ 750 := hwA_hi
    have hwB_ub : ((M / w₁ : ℕ) : ℝ) ≤ Y ^ (3 / 2 : ℝ) / L ^ 750 :=
      hwB_hi.trans (min_le_left _ _)
    have hprod_le : (M : ℝ) ≤ Y ^ 3 / L ^ 1500 := by
      rw [← hmul_r]
      have hY3 : Y ^ (3 / 2 : ℝ) * Y ^ (3 / 2 : ℝ) = Y ^ 3 := by
        rw [← Real.rpow_add hY_pos, show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      calc (w₁ : ℝ) * ((M / w₁ : ℕ) : ℝ)
          ≤ (Y ^ (3 / 2 : ℝ) / L ^ 750) * (Y ^ (3 / 2 : ℝ) / L ^ 750) :=
            mul_le_mul hwA_ub hwB_ub (Nat.cast_nonneg _) (by positivity)
        _ = (Y ^ (3 / 2 : ℝ) * Y ^ (3 / 2 : ℝ)) / L ^ 1500 := by ring
        _ = Y ^ 3 / L ^ 1500 := by rw [hY3]
    have hlt_M : Y ^ 3 / L ^ 1500 < (1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3 := by
      rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
        Real.rpow_natCast]
      have h16 : (16 : ℝ) * L ^ 12 < L ^ 1500 := by
        calc (16 : ℝ) * L ^ 12 < L * L ^ 12 :=
              mul_lt_mul_of_pos_right (by linarith) (pow_pos hL_pos 12)
          _ = L ^ 13 * 1 := by ring
          _ ≤ L ^ 13 * L ^ 1487 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
          _ = L ^ 1500 := by ring
      have hinv : 1 / L ^ 1500 < (1 / 16 : ℝ) * (L ^ 12)⁻¹ := by
        rw [one_div, one_div, ← mul_inv]
        exact inv_strictAnti₀ (by positivity) h16
      calc Y ^ 3 / L ^ 1500 = (1 / L ^ 1500) * Y ^ 3 := by ring
        _ < ((1 / 16 : ℝ) * (L ^ 12)⁻¹) * Y ^ 3 :=
            mul_lt_mul_of_pos_right hinv (pow_pos hY_pos 3)
    linarith
  exact ⟨⟨hS_1024, hS_le_Y⟩, ⟨hY_lo, hY_hi⟩,
    ⟨hz2_bounds.1, hz2_bounds.2, hz2_diff⟩, ⟨hsl_diff, hu_le⟩,
    ⟨hfu_lo, hfu_hi⟩, ⟨hMz_lo, hMz_hi⟩, ⟨hht_lo, hht_hi⟩, hdisj_AB⟩

/-- Combined active divisor set `halfADivisors c B q z ∪ halfBDivisors c B q z` on a good box `q`. -/
def activeDivisors (c : CubicCoeffs) (B : ℝ) (q : GridBox) (z : ℤ × ℤ) : Finset ℕ :=
  halfADivisors c B q z ∪ halfBDivisors c B q z

/-- Pointwise bound on inner sublattice points failing `heightCmp ch (height2 z) (height2 η)`:
`#((innerSublatticeFinset ch c z w₁ R).filter (fun η => ¬ heightCmp ch (height2 z) (height2 η)))`
`≤ 20 * (height2 z)^2 / w₁`. -/
lemma card_small_inner_congruence_le (ch : Bool) {c : CubicCoeffs} (hc : NoRatRoot c)
    {z : ℤ × ℤ} (hz : IsPrim2 z) {w₁ : ℕ} (hw₁ : 1 ≤ w₁) (R : ℝ) :
    ((#((innerSublatticeFinset ch c z w₁ R).filter
        (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ) ≤
      20 * (height2 z : ℝ) ^ 2 / (w₁ : ℝ) := by
  set Z : ℕ := height2 z
  have hZ_pos : 1 ≤ Z := height2_pos_of_isPrim2 hz
  have hw₁_pos : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁
  obtain ⟨v, hdet_zv, _⟩ := exists_bezout_partner hz
  let F := (innerSublatticeFinset ch c z w₁ R).filter
    (fun η => ¬ heightCmp ch (height2 z) (height2 η))
  set M_q : ℕ := (2 * Z ^ 2) / w₁
  let Q_set : Finset ℤ := (Finset.Icc (-(M_q : ℤ)) (M_q : ℤ)).erase 0
  have hF_le : ∀ η ∈ F, height2 η ≤ Z := fun η hη => by
    have hnot := (Finset.mem_filter.mp hη).2
    cases ch <;> dsimp [heightCmp] at hnot <;> omega
  have hF_cov : F ⊆ Q_set.biUnion (fun m => F.filter (fun η => det2 z η = (w₁ : ℤ) * m)) := by
    intro η hη
    have hη_in := (Finset.mem_filter.mp hη).1
    obtain ⟨hd_ne, hdvd, _⟩ := (mem_innerSublatticeFinset hc hz).mp hη_in
    obtain ⟨m, hm_eq⟩ := hdvd
    have hm_ne : m ≠ 0 := fun h0 => hd_ne (by rw [hm_eq, h0, mul_zero])
    have hη_ht : height2 η ≤ Z := hF_le η hη
    have hdet_le : (det2 z η).natAbs ≤ 2 * Z ^ 2 := by
      unfold det2
      have h1 : η.1.natAbs ≤ Z := (le_max_left _ _).trans hη_ht
      have h2 : η.2.natAbs ≤ Z := (le_max_right _ _).trans hη_ht
      have h3 : z.1.natAbs ≤ Z := le_max_left _ _
      have h4 : z.2.natAbs ≤ Z := le_max_right _ _
      have htri := Int.natAbs_sub_le (η.1 * z.2) (η.2 * z.1)
      rw [Int.natAbs_mul, Int.natAbs_mul] at htri
      have hm1 : η.1.natAbs * z.2.natAbs ≤ Z * Z := Nat.mul_le_mul h1 h4
      have hm2 : η.2.natAbs * z.1.natAbs ≤ Z * Z := Nat.mul_le_mul h2 h3
      have hsqZ : Z * Z = Z ^ 2 := (sq Z).symm
      omega
    have hm_abs : m.natAbs ≤ M_q := by
      have habs_eq : w₁ * m.natAbs = (det2 z η).natAbs := by
        rw [hm_eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm, habs_eq]; exact hdet_le)
    have hm_Icc : -(M_q : ℤ) ≤ m ∧ m ≤ (M_q : ℤ) := by
      have : |m| ≤ (M_q : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hm_abs
      exact abs_le.mp this
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_Icc.mpr hm_Icc⟩,
      Finset.mem_filter.mpr ⟨hη, hm_eq⟩⟩
  have hfiber_le : ∀ m ∈ Q_set, #(F.filter (fun η => det2 z η = (w₁ : ℤ) * m)) ≤ 5 := by
    intro m _
    set Fm := F.filter (fun η => det2 z η = (w₁ : ℤ) * m)
    by_cases hemp : Fm = ∅
    · rw [hemp, Finset.card_empty]; omega
    · obtain ⟨η₀, hη₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      set p₀ : ℤ := det2 η₀ v
      have hinj : ∀ η₁ ∈ Fm, ∀ η₂ ∈ Fm, det2 η₁ v = det2 η₂ v → η₁ = η₂ := by
        intro η₁ h₁ η₂ h₂ hp_eq
        have hq₁ := (Finset.mem_filter.mp h₁).2
        have hq₂ := (Finset.mem_filter.mp h₂).2
        rw [bezout_coord_decomp hdet_zv η₁, bezout_coord_decomp hdet_zv η₂, hq₁, hq₂, hp_eq]
      have himg_sub : Fm.image (fun η => det2 η v) ⊆ Finset.Icc (p₀ - 2) (p₀ + 2) := by
        intro p hp
        obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hp
        have hq_η := (Finset.mem_filter.mp hη).2
        have hq_₀ := (Finset.mem_filter.mp hη₀).2
        have hb_η := bezout_coord_decomp hdet_zv η
        have hb_₀ := bezout_coord_decomp hdet_zv η₀
        have hd1 : (det2 η v - p₀) * z.1 = η.1 - η₀.1 := by
          have h1 := congrArg Prod.fst hb_η
          have h0 := congrArg Prod.fst hb_₀
          dsimp at h1 h0; rw [hq_η] at h1; rw [hq_₀] at h0
          dsimp [p₀]; linarith
        have hd2 : (det2 η v - p₀) * z.2 = η.2 - η₀.2 := by
          have h1 := congrArg Prod.snd hb_η
          have h0 := congrArg Prod.snd hb_₀
          dsimp at h1 h0; rw [hq_η] at h1; rw [hq_₀] at h0
          dsimp [p₀]; linarith
        have hht_η := hF_le η (Finset.mem_filter.mp hη).1
        have hht_₀ := hF_le η₀ (Finset.mem_filter.mp hη₀).1
        have hp_abs : (det2 η v - p₀).natAbs ≤ 2 := by
          rcases max_choice z.1.natAbs z.2.natAbs with hc1 | hc2
          · have hz1 : z.1.natAbs = Z := hc1.symm
            have hmul : (det2 η v - p₀).natAbs * Z ≤ 2 * Z := by
              rw [← hz1, ← Int.natAbs_mul, hd1]
              have a1 : η.1.natAbs ≤ Z := (le_max_left _ _).trans hht_η
              have a0 : η₀.1.natAbs ≤ Z := (le_max_left _ _).trans hht_₀
              exact (Int.natAbs_sub_le _ _).trans (by omega)
            exact Nat.le_of_mul_le_mul_right hmul (by omega)
          · have hz2 : z.2.natAbs = Z := hc2.symm
            have hmul : (det2 η v - p₀).natAbs * Z ≤ 2 * Z := by
              rw [← hz2, ← Int.natAbs_mul, hd2]
              have a1 : η.2.natAbs ≤ Z := (le_max_right _ _).trans hht_η
              have a0 : η₀.2.natAbs ≤ Z := (le_max_right _ _).trans hht_₀
              exact (Int.natAbs_sub_le _ _).trans (by omega)
            exact Nat.le_of_mul_le_mul_right hmul (by omega)
        have hp_int : |det2 η v - p₀| ≤ 2 := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hp_abs
        obtain ⟨h1, h2⟩ := abs_le.mp hp_int
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard_img : #(Fm.image (fun η => det2 η v)) = #Fm :=
        Finset.card_image_of_injOn fun η₁ h₁ η₂ h₂ h => hinj η₁ h₁ η₂ h₂ h
      have hcard_Icc : #(Finset.Icc (p₀ - 2) (p₀ + 2)) = 5 := by
        rw [Int.card_Icc]; omega
      rw [← hcard_img]
      exact (Finset.card_le_card himg_sub).trans (le_of_eq hcard_Icc)
  have hQ_card : #Q_set = 2 * M_q := by
    have hMq_nn : (0 : ℤ) ≤ (M_q : ℤ) := Nat.cast_nonneg M_q
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(M_q : ℤ)) (M_q : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    dsimp [Q_set]
    rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
    omega
  have hF_card_nat : #F ≤ 10 * M_q := by
    calc #F ≤ #(Q_set.biUnion (fun m => F.filter (fun η => det2 z η = (w₁ : ℤ) * m))) :=
          Finset.card_le_card hF_cov
      _ ≤ ∑ m ∈ Q_set, #(F.filter (fun η => det2 z η = (w₁ : ℤ) * m)) := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Q_set, 5 := Finset.sum_le_sum hfiber_le
      _ = #Q_set * 5 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 10 * M_q := by rw [hQ_card]; ring
  have hMq_r : (M_q : ℝ) ≤ 2 * (Z : ℝ) ^ 2 / (w₁ : ℝ) := by
    rw [le_div_iff₀ hw₁_pos]
    have h1 : M_q * w₁ ≤ 2 * Z ^ 2 := Nat.div_mul_le_self _ _
    exact_mod_cast h1
  calc ((#F : ℕ) : ℝ) ≤ 10 * (M_q : ℝ) := by exact_mod_cast hF_card_nat
    _ ≤ 10 * (2 * (Z : ℝ) ^ 2 / (w₁ : ℝ)) := mul_le_mul_of_nonneg_left hMq_r (by norm_num)
    _ = 20 * (Z : ℝ) ^ 2 / (w₁ : ℝ) := by ring

/-- Every active divisor `w₁ ∈ activeDivisors c B q z` on a good box `q ∈ goodBoxes c B`
(`B ≥ B0Base c`) satisfies `max ((log B)^240) (Y^4 * (log B)^290 / B) ≤ w₁` and
`w₁ ≤ 2 * B / (log B)^220`, where `Y = boxYCenter B q`. -/
lemma activeDivisors_w1_bounds {c : CubicCoeffs} {B : ℝ} (hB : B0Base c ≤ B)
    {q : GridBox} (hq : q ∈ goodBoxes c B) {z : ℤ × ℤ} (hz : z ∈ boxFinset B q)
    {w₁ : ℕ} (hw₁ : w₁ ∈ activeDivisors c B q z) :
    let L := Real.log B
    let Y := boxYCenter B q
    w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors ∧
      max (L ^ 240) (Y ^ 4 * L ^ 290 / B) ≤ (w₁ : ℝ) ∧
      (w₁ : ℝ) ≤ 2 * B / L ^ 220 := by
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  set Y : ℝ := boxYCenter B q
  have hL_pos : 0 < L := by linarith
  obtain ⟨_, ⟨hY_lo, hY_hi⟩, _, _, _, ⟨hMz_lo, hMz_hi⟩, _, _⟩ :=
    goodBox_point_invariants hB hq hz
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  set M := (evalCubic c z.1 z.2).natAbs
  rcases Finset.mem_union.mp hw₁ with hwA | hwB
  · obtain ⟨hdiv, hlo, hhi⟩ := Finset.mem_filter.mp hwA
    refine ⟨hdiv, ?_, ?_⟩
    · refine le_trans (max_le_max le_rfl ?_) hlo
      refine div_le_div_of_nonneg_right ?_ hB_pos.le
      calc Y ^ 4 * L ^ 290 = Y ^ 4 * L ^ 290 * 1 := (mul_one _).symm
        _ ≤ Y ^ 4 * L ^ 290 * L ^ 10 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
        _ = Y ^ 4 * L ^ 300 := by ring
    · -- w₁ ≤ Y^(3/2) / L^750 ≤ (B^(3/4) / L^1800) / L^750 ≤ 2 * B / L^220
      have hY_sq : Y ^ 2 ≤ B / L ^ 2400 := by
        have := pow_le_pow_left₀ hY_pos.le hY_hi 2
        rw [div_pow, Real.sq_sqrt hB_pos.le] at this
        simpa [ ← pow_mul ] using this
      have hY1 : (1 : ℝ) ≤ Y := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L)).trans hY_lo
      have hY32_le : Y ^ (3 / 2 : ℝ) ≤ Y ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
        rwa [Real.rpow_ofNat] at h
      calc (w₁ : ℝ) ≤ Y ^ (3 / 2 : ℝ) / L ^ 750 := hhi
        _ ≤ Y ^ 2 / L ^ 750 := div_le_div_of_nonneg_right hY32_le (by positivity)
        _ ≤ (B / L ^ 2400) / L ^ 750 := div_le_div_of_nonneg_right hY_sq (by positivity)
        _ = B / L ^ 3150 := by rw [div_div, ← pow_add]
        _ ≤ 2 * B / L ^ 220 := by
            calc B / L ^ 3150 ≤ B / L ^ 220 :=
                  div_le_div_of_nonneg_left hB_pos.le (pow_pos hL_pos 220)
                    (pow_le_pow_right₀ (by linarith) (by norm_num))
              _ ≤ 2 * B / L ^ 220 :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨hdiv, hlo, hhi⟩ := Finset.mem_filter.mp hwB
    have hmul : (w₁ : ℝ) * ((M / w₁ : ℕ) : ℝ) = (M : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)
    have hw2_pos : (0 : ℝ) < ((M / w₁ : ℕ) : ℝ) :=
      lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlo)
    have hw1_eq : (w₁ : ℝ) = (M : ℝ) / ((M / w₁ : ℕ) : ℝ) :=
      eq_div_of_mul_eq hw2_pos.ne' hmul
    refine ⟨hdiv, max_le ?_ ?_, ?_⟩
    · rw [hw1_eq]
      have hw2_ub : ((M / w₁ : ℕ) : ℝ) ≤ Y ^ (3 / 2 : ℝ) / L ^ 750 :=
        hhi.trans (min_le_left _ _)
      have hY_split : Y ^ 3 / Y ^ (3 / 2 : ℝ) = Y ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast Y 3, ← Real.rpow_sub hY_pos]
        norm_num
      have hY32_ge : L ^ 1800 ≤ Y ^ (3 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hY_lo (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rw [← Real.rpow_natCast L 1200, ← Real.rpow_mul hL_pos.le,
          show ((1200 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((1800 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] at h1
        exact h1
      calc L ^ 240 ≤ (1 / 16 : ℝ) * L ^ 2538 := by
            have h16 : (16 : ℝ) ≤ L := by linarith
            calc L ^ 240 = (1 / 16 : ℝ) * (16 * L ^ 240 * 1) := by ring
              _ ≤ (1 / 16 : ℝ) * (L * L ^ 240 * L ^ 2297) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (mul_le_mul_of_nonneg_right h16 (by positivity))
                      (one_le_pow₀ (by linarith)) zero_le_one (by positivity)) (by norm_num)
              _ = (1 / 16 : ℝ) * L ^ 2538 := by ring
        _ ≤ (1 / 16 : ℝ) * (L ^ (-12 : ℝ) * L ^ 750 * Y ^ (3 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hexp : L ^ 2538 = L ^ (-12 : ℝ) * L ^ 750 * L ^ 1800 := by
              rw [← Real.rpow_natCast L 750, ← Real.rpow_natCast L 1800,
                ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos,
                show (-12 : ℝ) + ((750 : ℕ) : ℝ) + ((1800 : ℕ) : ℝ) = ((2538 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]
            rw [hexp]
            exact mul_le_mul_of_nonneg_left hY32_ge (by positivity)
        _ = ((1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3) / (Y ^ (3 / 2 : ℝ) / L ^ 750) := by
            have hy32 : Y ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hY_pos _).ne'
            have hY_sq3 : Y ^ (3 : ℕ) = (Y ^ (3 / 2 : ℝ)) ^ 2 := by
              rw [sq, ← Real.rpow_add hY_pos]; norm_num
            rw [hY_sq3]
            field_simp [hy32, hL_pos.ne']
        _ ≤ (M : ℝ) / ((M / w₁ : ℕ) : ℝ) :=
            div_le_div₀ (Nat.cast_nonneg _) hMz_lo hw2_pos hw2_ub
    · rw [hw1_eq]
      have hw2_ub : ((M / w₁ : ℕ) : ℝ) ≤ B / (Y * L ^ 312) :=
        hhi.trans (min_le_right _ _)
      calc Y ^ 4 * L ^ 290 / B
          ≤ ((1 / 16 : ℝ) * (L ^ (-12 : ℝ) * L ^ 312)) * (Y ^ 4 / B) := by
            rw [show L ^ (-12 : ℝ) * L ^ 312 = L ^ 300 by
              rw [← Real.rpow_natCast L 312, ← Real.rpow_add hL_pos,
                show (-12 : ℝ) + ((312 : ℕ) : ℝ) = ((300 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast]]
            have h16 : L ^ 290 ≤ (1 / 16 : ℝ) * L ^ 300 := by
              have : (16 : ℝ) ≤ L ^ 10 := by
                calc (16 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
                  _ ≤ L ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
              calc L ^ 290 = (1 / 16 : ℝ) * (16 * L ^ 290) := by ring
                _ ≤ (1 / 16 : ℝ) * (L ^ 10 * L ^ 290) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity))
                      (by norm_num)
                _ = (1 / 16 : ℝ) * L ^ 300 := by ring
            calc Y ^ 4 * L ^ 290 / B = L ^ 290 * (Y ^ 4 / B) := by ring
              _ ≤ ((1 / 16 : ℝ) * L ^ 300) * (Y ^ 4 / B) :=
                  mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = ((1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3) / (B / (Y * L ^ 312)) := by
            field_simp [hB_pos.ne', hY_pos.ne', hL_pos.ne']
        _ ≤ (M : ℝ) / ((M / w₁ : ℕ) : ℝ) :=
            div_le_div₀ (Nat.cast_nonneg _) hMz_lo hw2_pos hw2_ub
    · rw [hw1_eq]
      have hw2_lb : Y ^ 3 * L ^ 280 / (2 * B) ≤ ((M / w₁ : ℕ) : ℝ) :=
        (le_max_right _ _).trans hlo
      calc (M : ℝ) / ((M / w₁ : ℕ) : ℝ)
          ≤ (8 * L ^ 41 * Y ^ 3) / (Y ^ 3 * L ^ 280 / (2 * B)) :=
            div_le_div₀ (by positivity) hMz_hi (by positivity) hw2_lb
        _ = (16 * B) / L ^ 239 := by
            field_simp [hB_pos.ne', hY_pos.ne', hL_pos.ne']; ring
        _ ≤ 2 * B / L ^ 220 := by
            have : (8 : ℝ) * L ^ 220 ≤ L ^ 239 := by
              calc (8 : ℝ) * L ^ 220 ≤ L * L ^ 220 * 1 :=
                    by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ ≤ L * L ^ 220 * L ^ 18 :=
                    mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
                _ = L ^ 239 := by ring
            rw [div_le_div_iff₀ (pow_pos hL_pos 239) (pow_pos hL_pos 220)]
            calc 16 * B * L ^ 220 = (2 * B) * (8 * L ^ 220) := by ring
              _ ≤ (2 * B) * L ^ 239 := mul_le_mul_of_nonneg_left this (by positivity)
/-- On any candidate box `q ∈ allBandBoxes B` (`B ≥ B0Base c`) and `z ∈ boxFinset B q`, if
`|(z.1 : ℝ) / (z.2 : ℝ)| ≤ (1 / 2) * (log B)^13`, then `|boxSlope B q| ≤ (log B)^13`, and if
moreover `q ∉ goodBoxes c B` while `z ∈ outerZShell Z₁`, then
`((evalCubic c z.1 z.2).natAbs : ℝ) ≤ 16 * (Z₁ : ℝ)^3 * (log B)^(-12)`. -/
private lemma bandBox_not_good_implies_cusp {c : CubicCoeffs} {B : ℝ} (hB : B0Base c ≤ B)
    {q : GridBox} (hq_band : q ∈ allBandBoxes B) (hq_not : q ∉ goodBoxes c B)
    {Z₁ : ℕ} {z : ℤ × ℤ} (hz_box : z ∈ boxFinset B q) (hz_Z : z ∈ outerZShell Z₁)
    (hu_half : |(z.1 : ℝ) / (z.2 : ℝ)| ≤ (1 / 2 : ℝ) * (Real.log B) ^ 13) :
    ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ 16 * (Z₁ : ℝ) ^ 3 * (Real.log B) ^ (-12 : ℝ) := by
  obtain ⟨hL100, hcoeff, _⟩ := log_ge_of_B0Base hB
  set L : ℝ := Real.log B
  set Y : ℝ := boxYCenter B q
  set S : ℝ := (boxSide B q.k : ℝ)
  have hL_pos : 0 < L := by linarith
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  have hK_le : coeffSum c ≤ L / 16 := by linarith [coeffBoundLb_pos c]
  obtain ⟨hk_mem, hj_lt, _, _⟩ := mem_allBandBoxes.mp hq_band
  have hk_lo := (Finset.mem_Icc.mp hk_mem).1
  have hk_r : rGrid B ≤ q.k :=
    (Nat.le_add_right _ 10).trans ((rGrid_le_kLo B).trans hk_lo)
  obtain ⟨hby_lo, _⟩ := boxY_bounds_of_lt hk_r hj_lt
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := mem_boxFinset_int.mp hz_box
  have hS_pos : 0 < S := Nat.cast_pos.mpr (by unfold boxSide; positivity)
  have hY_ge_2k : ((2 ^ q.k : ℕ) : ℝ) ≤ Y := by
    dsimp [Y]; unfold boxYCenter
    have : ((2 ^ q.k : ℕ) : ℝ) ≤ (boxYLo B q : ℝ) := Nat.cast_le.mpr hby_lo
    linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_ge_2k
  have hS_le_Y : S ≤ Y / (4 * L ^ 400) := by
    have hmul : ((2 ^ rGrid B : ℕ) : ℝ) * (boxSide B q.k : ℝ) = ((2 ^ q.k : ℕ) : ℝ) := by
      exact_mod_cast two_pow_rGrid_mul_boxSide hk_r
    have hr_lo := (two_pow_rGrid_bounds hL100).1
    rw [le_div_iff₀ (by positivity)]
    calc S * (4 * L ^ 400) = (4 * L ^ 400) * S := mul_comm _ _
      _ ≤ ((2 ^ rGrid B : ℕ) : ℝ) * S := mul_le_mul_of_nonneg_right hr_lo hS_pos.le
      _ = ((2 ^ q.k : ℕ) : ℝ) := hmul
      _ ≤ Y := hY_ge_2k
  have hz2_diff : |(z.2 : ℝ) - Y| ≤ S / 2 := by
    dsimp [Y, S]; unfold boxYCenter
    have h1 : (boxYLo B q : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hy_lo
    have h2 : (z.2 : ℝ) ≤ (boxYLo B q : ℝ) + (boxSide B q.k : ℝ) := by
      have hr : (z.2 : ℝ) ≤ (((boxYLo B q : ℤ) + (boxSide B q.k : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr hy_hi.le
      push_cast at hr; exact hr
    rw [abs_le]; constructor <;> linarith
  have hz1_diff : |(z.1 : ℝ) - boxXCenter B q| ≤ S / 2 := by
    dsimp [S]; unfold boxXCenter
    have h1 : (boxXLo B q : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hx_lo
    have h2 : (z.1 : ℝ) ≤ (boxXLo B q : ℝ) + (boxSide B q.k : ℝ) := by
      have hr : (z.1 : ℝ) ≤ ((boxXLo B q + (boxSide B q.k : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr hx_hi.le
      push_cast at hr; exact hr
    rw [abs_le]; constructor <;> linarith
  have hS_le_Y8 : S ≤ Y / 8 := by
    have h1 : (8 : ℝ) ≤ 4 * L ^ 400 := by
      have : (2 : ℝ) ≤ L ^ 400 := by
        calc (2 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
          _ ≤ L ^ 400 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    exact hS_le_Y.trans (div_le_div_of_nonneg_left hY_pos.le (by norm_num) h1)
  have hz2_bounds : (1 / 2 : ℝ) * Y ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ (3 / 2 : ℝ) * Y := by
    obtain ⟨h1, h2⟩ := abs_le.mp hz2_diff
    constructor <;> linarith
  have hz2_pos : 0 < (z.2 : ℝ) := lt_of_lt_of_le (by positivity) hz2_bounds.1
  have hu0_diff : |boxSlope B q - (z.1 : ℝ) / (z.2 : ℝ)| ≤ L ^ (-385 : ℝ) := by
    unfold boxSlope
    have hsub_eq : boxXCenter B q / Y - (z.1 : ℝ) / (z.2 : ℝ) =
        ((boxXCenter B q - (z.1 : ℝ)) + ((z.1 : ℝ) / (z.2 : ℝ)) * ((z.2 : ℝ) - Y)) / Y := by
      field_simp [hz2_pos.ne', hY_pos.ne']; ring
    rw [hsub_eq, abs_div, abs_of_pos hY_pos]
    have hnum_le : |(boxXCenter B q - (z.1 : ℝ)) + ((z.1 : ℝ) / (z.2 : ℝ)) * ((z.2 : ℝ) - Y)| ≤
        (1 + L ^ 13) * (S / 2) := by
      have hu_le13 : |(z.1 : ℝ) / (z.2 : ℝ)| ≤ L ^ 13 := hu_half.trans (by
        have : (0 : ℝ) ≤ L ^ 13 := by positivity
        linarith)
      calc |(boxXCenter B q - (z.1 : ℝ)) + ((z.1 : ℝ) / (z.2 : ℝ)) * ((z.2 : ℝ) - Y)|
          ≤ |boxXCenter B q - (z.1 : ℝ)| + |((z.1 : ℝ) / (z.2 : ℝ)) * ((z.2 : ℝ) - Y)| :=
            abs_add_le _ _
        _ = |(z.1 : ℝ) - boxXCenter B q| + |(z.1 : ℝ) / (z.2 : ℝ)| * |(z.2 : ℝ) - Y| := by
            rw [abs_sub_comm, abs_mul]
        _ ≤ S / 2 + L ^ 13 * (S / 2) :=
            add_le_add hz1_diff (mul_le_mul hu_le13 hz2_diff (abs_nonneg _) (by positivity))
        _ = (1 + L ^ 13) * (S / 2) := by ring
    calc |(boxXCenter B q - (z.1 : ℝ)) + ((z.1 : ℝ) / (z.2 : ℝ)) * ((z.2 : ℝ) - Y)| / Y
        ≤ ((1 + L ^ 13) * (S / 2)) / ((1 / 2 : ℝ) * Y) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) (by linarith)
      _ = (1 + L ^ 13) * (S / Y) := by field_simp [hY_pos.ne']
      _ ≤ (2 * L ^ 13) * (1 / (4 * L ^ 400)) := by
          have h1 : 1 + L ^ 13 ≤ 2 * L ^ 13 := by
            have : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ (by linarith)
            linarith
          have h2 : S / Y ≤ 1 / (4 * L ^ 400) := by
            rw [div_le_div_iff₀ hY_pos (by positivity), one_mul]
            exact (le_div_iff₀ (by positivity)).mp hS_le_Y
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ L ^ (-385 : ℝ) := by
          rw [show (-385 : ℝ) = -((385 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast]
          have : (2 * L ^ 13) * (1 / (4 * L ^ 400)) = 1 / (2 * L ^ 387) := by
            field_simp [hL_pos.ne']; ring
          rw [this, one_div]
          refine inv_anti₀ (pow_pos hL_pos 385) ?_
          have hL2 : (1 : ℝ) ≤ 2 * L ^ 2 := by nlinarith
          calc L ^ 385 = L ^ 385 * 1 := (mul_one _).symm
            _ ≤ L ^ 385 * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hL2 (by positivity)
            _ = 2 * L ^ 387 := by ring
  have hu0_le : |boxSlope B q| ≤ L ^ 13 := by
    have h1 : L ^ (-385 : ℝ) ≤ (1 / 2 : ℝ) * L ^ 13 := by
      calc L ^ (-385 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * L ^ 13 := by
            have : (2 : ℝ) ≤ L ^ 13 := by
              calc (2 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
                _ ≤ L ^ 13 := pow_le_pow_right₀ (by linarith) (by norm_num)
            linarith
    have htri := abs_add_le ((z.1 : ℝ) / (z.2 : ℝ)) (boxSlope B q - (z.1 : ℝ) / (z.2 : ℝ))
    rw [add_sub_cancel] at htri
    linarith
  have hfu0_lt : |realCubic c (boxSlope B q) 1| < L ^ (-12 : ℝ) := by
    by_contra hge
    push Not at hge
    exact hq_not (Finset.mem_filter.mpr ⟨hq_band, hu0_le, hge⟩)
  set u := (z.1 : ℝ) / (z.2 : ℝ)
  set u₀ := boxSlope B q
  have hcub_diff : |realCubic c u 1 - realCubic c u₀ 1| ≤ L ^ (-12 : ℝ) := by
    have hfac : realCubic c u 1 - realCubic c u₀ 1 =
        (u - u₀) * ((u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀) + (c.a2 : ℝ)) := by
      unfold realCubic; ring
    have hu_le2 : |u| ≤ 2 * L ^ 13 := hu_half.trans (by
      have : (0 : ℝ) ≤ L ^ 13 := by positivity
      linarith)
    have hu0_le2 : |u₀| ≤ 2 * L ^ 13 := hu0_le.trans (by
      have : (0 : ℝ) ≤ L ^ 13 := by positivity
      linarith)
    have hL13_1 : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ (by linarith)
    have hL26_1 : (1 : ℝ) ≤ L ^ 26 := one_le_pow₀ (by linarith)
    have ha1_le : |(c.a1 : ℝ)| ≤ coeffSum c := by
      unfold coeffSum; linarith [abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
    have ha2_le : |(c.a2 : ℝ)| ≤ coeffSum c := by
      unfold coeffSum; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a3 : ℝ)]
    have hpoly_le : |(u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀) + (c.a2 : ℝ)| ≤
        16 * coeffSum c * L ^ 26 := by
      have hq1 : |u ^ 2 + u * u₀ + u₀ ^ 2| ≤ 12 * L ^ 26 := by
        calc |u ^ 2 + u * u₀ + u₀ ^ 2|
            ≤ |u ^ 2 + u * u₀| + |u₀ ^ 2| := abs_add_le _ _
          _ ≤ |u ^ 2| + |u * u₀| + |u₀ ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = |u| ^ 2 + |u| * |u₀| + |u₀| ^ 2 := by simp [abs_mul, abs_pow]
          _ ≤ (2 * L ^ 13) ^ 2 + (2 * L ^ 13) * (2 * L ^ 13) + (2 * L ^ 13) ^ 2 :=
              add_le_add (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hu_le2 2)
                (mul_le_mul hu_le2 hu0_le2 (abs_nonneg _) (by positivity)))
                (pow_le_pow_left₀ (abs_nonneg _) hu0_le2 2)
          _ = 12 * L ^ 26 := by ring
      have hq2 : |(c.a1 : ℝ) * (u + u₀)| ≤ 4 * coeffSum c * L ^ 26 := by
        rw [abs_mul]
        have huu0 : |u + u₀| ≤ 4 * L ^ 26 := by
          calc |u + u₀| ≤ |u| + |u₀| := abs_add_le _ _
            _ ≤ 2 * L ^ 13 + 2 * L ^ 13 := add_le_add hu_le2 hu0_le2
            _ = 4 * L ^ 13 * 1 := by ring
            _ ≤ 4 * L ^ 13 * L ^ 13 := mul_le_mul_of_nonneg_left hL13_1 (by positivity)
            _ = 4 * L ^ 26 := by ring
        calc |(c.a1 : ℝ)| * |u + u₀| ≤ coeffSum c * (4 * L ^ 26) :=
              mul_le_mul ha1_le huu0 (abs_nonneg _) (by linarith)
          _ = 4 * coeffSum c * L ^ 26 := by ring
      -- 12 + 4 + 1 = 17, let's bound by 17 * coeffSum c * L ^ 26 or note |u + u₀| ≤ 3 * L ^ 13!
      have huu0_3 : |u + u₀| ≤ 3 * L ^ 26 := by
        calc |u + u₀| ≤ |u| + |u₀| := abs_add_le _ _
          _ ≤ (1 / 2 : ℝ) * L ^ 13 + L ^ 13 := add_le_add hu_half hu0_le
          _ ≤ 3 * L ^ 13 * 1 := by linarith [show (0 : ℝ) ≤ L ^ 13 by positivity]
          _ ≤ 3 * L ^ 13 * L ^ 13 := mul_le_mul_of_nonneg_left hL13_1 (by positivity)
          _ = 3 * L ^ 26 := by ring
      have hq2' : |(c.a1 : ℝ) * (u + u₀)| ≤ 3 * coeffSum c * L ^ 26 := by
        rw [abs_mul]
        calc |(c.a1 : ℝ)| * |u + u₀| ≤ coeffSum c * (3 * L ^ 26) :=
              mul_le_mul ha1_le huu0_3 (abs_nonneg _) (by linarith)
          _ = 3 * coeffSum c * L ^ 26 := by ring
      calc |(u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀) + (c.a2 : ℝ)|
          ≤ |u ^ 2 + u * u₀ + u₀ ^ 2| + |(c.a1 : ℝ) * (u + u₀)| + |(c.a2 : ℝ)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 12 * L ^ 26 + 3 * coeffSum c * L ^ 26 + coeffSum c * L ^ 26 :=
            add_le_add (add_le_add hq1 hq2') (by
              calc |(c.a2 : ℝ)| = |(c.a2 : ℝ)| * 1 := (mul_one _).symm
                _ ≤ coeffSum c * L ^ 26 :=
                    mul_le_mul ha2_le hL26_1 zero_le_one (by linarith))
        _ ≤ 16 * coeffSum c * L ^ 26 := by
            have : 12 * L ^ 26 ≤ 12 * coeffSum c * L ^ 26 := by
              calc 12 * L ^ 26 = 12 * 1 * L ^ 26 := by ring
                _ ≤ 12 * coeffSum c * L ^ 26 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1 (by norm_num))
                      (by positivity)
            linarith
    rw [hfac, abs_mul, abs_sub_comm u u₀]
    calc |u₀ - u| * |(u ^ 2 + u * u₀ + u₀ ^ 2) + (c.a1 : ℝ) * (u + u₀) + (c.a2 : ℝ)|
        ≤ L ^ (-385 : ℝ) * (16 * coeffSum c * L ^ 26) :=
          mul_le_mul hu0_diff hpoly_le (abs_nonneg _) (by positivity)
      _ ≤ L ^ (-385 : ℝ) * (L * L ^ 26) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (by positivity)
      _ = L ^ (-358 : ℝ) := by
          rw [show L * L ^ 26 = L ^ (27 : ℕ) by ring, ← Real.rpow_natCast L 27,
            ← Real.rpow_add hL_pos]; norm_num
      _ ≤ L ^ (-12 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hfu_le : |realCubic c u 1| ≤ 2 * L ^ (-12 : ℝ) := by
    have htri := abs_add_le (realCubic c u₀ 1) (realCubic c u 1 - realCubic c u₀ 1)
    rw [add_sub_cancel] at htri
    linarith
  have hy_le_2Z : (z.2 : ℝ) ≤ 2 * (Z₁ : ℝ) := by
    have hhi := (mem_outerZShell.mp hz_Z).2.2
    exact ((le_abs_self _).trans (le_max_right |(z.1 : ℝ)| _)).trans
      (by rw [max_abs_intCast_eq_height2 z]; exact_mod_cast hhi.le)
  have hhom : ((evalCubic c z.1 z.2).natAbs : ℝ) = (z.2 : ℝ) ^ 3 * |realCubic c u 1| := by
    have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
      unfold evalCubic realCubic; push_cast; ring
    have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
    simp only [Int.cast_abs, Int.cast_natCast] at h2
    have h3 : realCubic c (z.1 : ℝ) (z.2 : ℝ) = (z.2 : ℝ) ^ 3 * realCubic c u 1 := by
      dsimp [u]; unfold realCubic; field_simp [hz2_pos.ne']
    rw [← h2, h1, h3, abs_mul, abs_pow, abs_of_pos hz2_pos]
  rw [hhom]
  calc (z.2 : ℝ) ^ 3 * |realCubic c u 1|
      ≤ (2 * (Z₁ : ℝ)) ^ 3 * (2 * L ^ (-12 : ℝ)) :=
        mul_le_mul (pow_le_pow_left₀ hz2_pos.le hy_le_2Z 3) hfu_le (abs_nonneg _) (by positivity)
    _ = 16 * (Z₁ : ℝ) ^ 3 * L ^ (-12 : ℝ) := by ring

/-- Classification of discarded divisors `w₁ ∉ activeDivisors c B q z` on a good box
`q ∈ goodBoxes c B` (`z ∈ boxFinset B q ∩ outerZShell Z₁`) into four pure `Z₁`-dependent windows. -/
private lemma not_mem_activeDivisors_four_windows {c : CubicCoeffs} {B : ℝ} (hB : B0Base c ≤ B)
    {q : GridBox} (hq : q ∈ goodBoxes c B) {Z₁ : ℕ} (hZ₁ : 2 ≤ Z₁)
    {z : ℤ × ℤ} (hz_box : z ∈ boxFinset B q) (hz_Z : z ∈ outerZShell Z₁)
    {w₁ : ℕ} (hw₁_div : w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors)
    (hw₁_lo_apr : (height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ) ≤
      coeffBoundLb c * (w₁ : ℝ) * B)
    (hw₁_hi_apr : (w₁ : ℝ) ≤ 2 * B)
    (hw₁_not : w₁ ∉ activeDivisors c B q z) :
    let L := Real.log B
    (1 ≤ (w₁ : ℝ) ∧ (w₁ : ℝ) ≤ L ^ 240) ∨
      (max 1 (L ^ (-60 : ℝ) * (Z₁ : ℝ) ^ 4 / B) ≤ (w₁ : ℝ) ∧
        (w₁ : ℝ) ≤ max 1 (L ^ 380 * (Z₁ : ℝ) ^ 4 / B)) ∨
      (max 1 ((Z₁ : ℝ) ^ (3 / 2 : ℝ) / L ^ 780) ≤ (w₁ : ℝ) ∧
        (w₁ : ℝ) ≤ max 1 ((Z₁ : ℝ) ^ (3 / 2 : ℝ) * L ^ 820)) ∨
      (max 1 (2 * B / L ^ 320) ≤ (w₁ : ℝ) ∧ (w₁ : ℝ) ≤ 2 * B) := by
  obtain ⟨hL100, hcoeff, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  set Y : ℝ := boxYCenter B q
  set M : ℕ := (evalCubic c z.1 z.2).natAbs
  have hL_pos : 0 < L := by linarith
  have hZ₁_pos : (0 : ℝ) < (Z₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hclb_le : coeffBoundLb c ≤ L / 16 := by linarith [coeffSum_pos c]
  have hclb_pos : 0 < coeffBoundLb c := coeffBoundLb_pos c
  obtain ⟨_, ⟨hY_lo, _⟩, _, _, _, ⟨hMz_lo, hMz_hi⟩, ⟨hht_lo, hht_hi⟩, _⟩ :=
    goodBox_point_invariants hB hq hz_box
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  obtain ⟨_, hz_lo, hz_hi⟩ := mem_outerZShell.mp hz_Z
  have hZ_lo_r : (Z₁ : ℝ) ≤ (height2 z : ℝ) := Nat.cast_le.mpr hz_lo
  have hZ_hi_r : (height2 z : ℝ) ≤ 2 * (Z₁ : ℝ) := by exact_mod_cast hz_hi.le
  have hY_le_4Z : Y ≤ 4 * (Z₁ : ℝ) := by linarith
  have hY_ge_Z : (Z₁ : ℝ) / (4 * L ^ 13) ≤ Y :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [show (4 * L ^ 13) * Y = Y * (4 * L ^ 13) by ring])
  have hw₁_ge1 : (1 : ℝ) ≤ (w₁ : ℝ) := by exact_mod_cast (Nat.pos_of_mem_divisors hw₁_div)
  have hMz_ge_Z : (Z₁ : ℝ) ^ 3 / (1024 * L ^ 51) ≤ (M : ℝ) := by
    have hcube : ((Z₁ : ℝ) / (4 * L ^ 13)) ^ 3 ≤ Y ^ 3 :=
      pow_le_pow_left₀ (by positivity) hY_ge_Z 3
    calc (Z₁ : ℝ) ^ 3 / (1024 * L ^ 51)
        = (1 / 16 : ℝ) * L ^ (-12 : ℝ) * ((Z₁ : ℝ) / (4 * L ^ 13)) ^ 3 := by
          rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast]
          field_simp [hL_pos.ne']; ring
      _ ≤ (1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ (M : ℝ) := hMz_lo
  have hMz_le_Z : (M : ℝ) ≤ 512 * L ^ 41 * (Z₁ : ℝ) ^ 3 := by
    calc (M : ℝ) ≤ 8 * L ^ 41 * Y ^ 3 := hMz_hi
      _ ≤ 8 * L ^ 41 * (4 * (Z₁ : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY_pos.le hY_le_4Z 3) (by positivity)
      _ = 512 * L ^ 41 * (Z₁ : ℝ) ^ 3 := by ring
  have hw₁_apr_lb : max 1 (L ^ (-60 : ℝ) * (Z₁ : ℝ) ^ 4 / B) ≤ (w₁ : ℝ) := by
    refine max_le hw₁_ge1 ?_
    have h1 : (Z₁ : ℝ) * ((Z₁ : ℝ) ^ 3 / (1024 * L ^ 51)) ≤ coeffBoundLb c * (w₁ : ℝ) * B :=
      (mul_le_mul hZ_lo_r hMz_ge_Z (by positivity) (Nat.cast_nonneg _)).trans hw₁_lo_apr
    have h2 : (Z₁ : ℝ) ^ 4 / (1024 * L ^ 51 * L) ≤ (w₁ : ℝ) * B := by
      have hclb_L : coeffBoundLb c ≤ L := by linarith
      rw [div_le_iff₀ (by positivity)]
      calc (Z₁ : ℝ) ^ 4 = (Z₁ : ℝ) * ((Z₁ : ℝ) ^ 3 / (1024 * L ^ 51)) * (1024 * L ^ 51) := by
            field_simp [hL_pos.ne']
        _ ≤ (coeffBoundLb c * (w₁ : ℝ) * B) * (1024 * L ^ 51) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (L * (w₁ : ℝ) * B) * (1024 * L ^ 51) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hclb_L (by positivity))
                hB_pos.le) (by positivity)
        _ = (w₁ : ℝ) * B * (1024 * L ^ 51 * L) := by ring
    have h1024 : 1024 * L ^ 51 * L ≤ L ^ 60 := by
      have : (1024 : ℝ) ≤ L ^ 8 := by
        calc (1024 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
          _ ≤ L ^ 2 * 1 := by rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) hL100 2
          _ ≤ L ^ 2 * L ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
          _ = L ^ 8 := by ring
      calc 1024 * L ^ 51 * L = 1024 * L ^ 52 := by ring
        _ ≤ L ^ 8 * L ^ 52 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = L ^ 60 := by ring
    rw [div_le_iff₀ hB_pos, show (-60 : ℝ) = -((60 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hL_pos.le, Real.rpow_natCast, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h1024).trans h2
  have hnotA : ¬ (wALo B Y ≤ (w₁ : ℝ) ∧ (w₁ : ℝ) ≤ wAHi B Y) := fun h =>
    hw₁_not (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hw₁_div, h⟩)))
  have hnotB : ¬ (wBLo B Y ≤ ((M / w₁ : ℕ) : ℝ) ∧ ((M / w₁ : ℕ) : ℝ) ≤ wBHi B Y) := fun h =>
    hw₁_not (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw₁_div, h⟩)))
  have hmul : (w₁ : ℝ) * ((M / w₁ : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hw₁_div)
  have hw2_ge1 : (1 : ℝ) ≤ ((M / w₁ : ℕ) : ℝ) := by
    have hM_pos : 1 ≤ M := by
      have : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hMz_ge_Z
      exact_mod_cast (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at this))
    have hd := Nat.dvd_of_mem_divisors hw₁_div
    have hq_pos : 1 ≤ M / w₁ := Nat.div_pos (Nat.le_of_dvd hM_pos hd) (Nat.pos_of_mem_divisors hw₁_div)
    exact_mod_cast hq_pos
  rcases lt_or_ge (w₁ : ℝ) (wALo B Y) with hlt_ALo | hge_ALo
  · -- w₁ < max (L^240) (Y^4 * L^300 / B)
    unfold wALo at hlt_ALo
    rcases le_or_gt (w₁ : ℝ) (L ^ 240) with h1 | h1
    · exact Or.inl ⟨hw₁_ge1, h1⟩
    · have hlt2 : (w₁ : ℝ) < Y ^ 4 * L ^ 300 / B := by
        by_contra hge2; push Not at hge2
        exact not_le_of_gt hlt_ALo (max_le h1.le hge2)
      refine Or.inr (Or.inl ⟨hw₁_apr_lb, le_trans hlt2.le (le_trans ?_ (le_max_right 1 _))⟩)
      refine div_le_div_of_nonneg_right ?_ hB_pos.le
      have h256 : (256 : ℝ) ≤ L ^ 80 := by
        calc (256 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
          _ ≤ L ^ 2 * 1 := by rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) hL100 2
          _ ≤ L ^ 2 * L ^ 78 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
          _ = L ^ 80 := by ring
      calc Y ^ 4 * L ^ 300 ≤ (4 * (Z₁ : ℝ)) ^ 4 * L ^ 300 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hY_pos.le hY_le_4Z 4) (by positivity)
        _ = 256 * L ^ 300 * (Z₁ : ℝ) ^ 4 := by ring
        _ ≤ L ^ 80 * L ^ 300 * (Z₁ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h256 (by positivity)) (by positivity)
        _ = L ^ 380 * (Z₁ : ℝ) ^ 4 := by ring
  · have hgt_AHi : wAHi B Y < (w₁ : ℝ) := by
      by_contra hle; push Not at hle; exact hnotA ⟨hge_ALo, hle⟩
    rcases lt_or_ge ((M / w₁ : ℕ) : ℝ) (wBLo B Y) with hlt_BLo | hge_BLo
    · -- M / w₁ < max 1 (Y^3 * L^280 / (2 * B)), and 1 ≤ M / w₁, so M / w₁ < Y^3 * L^280 / (2 * B)
      unfold wBLo at hlt_BLo
      have hlt_B : ((M / w₁ : ℕ) : ℝ) < Y ^ 3 * L ^ 280 / (2 * B) := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hlt_BLo (max_le hw2_ge1 hge)
      refine Or.inr (Or.inr (Or.inr ⟨max_le hw₁_ge1 ?_, hw₁_hi_apr⟩))
      have hw1_gt : (M : ℝ) / (Y ^ 3 * L ^ 280 / (2 * B)) ≤ (w₁ : ℝ) := by
        rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hw2_ge1.trans hlt_B.le)), ← hmul]
        exact mul_le_mul_of_nonneg_left hlt_B.le (Nat.cast_nonneg _)
      refine le_trans ?_ hw1_gt
      have h16 : (16 : ℝ) ≤ L ^ 28 := by
        calc (16 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
          _ ≤ L ^ 28 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 2 * B / L ^ 320
          ≤ ((1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3) / (Y ^ 3 * L ^ 280 / (2 * B)) := by
            rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
              Real.rpow_natCast]
            have hid : ((1 / 16 : ℝ) * (L ^ 12)⁻¹ * Y ^ 3) / (Y ^ 3 * L ^ 280 / (2 * B)) =
                (2 * B) / (16 * L ^ 292) := by
              field_simp [hB_pos.ne', hY_pos.ne', hL_pos.ne']
            rw [hid]
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            calc 16 * L ^ 292 ≤ L ^ 28 * L ^ 292 :=
                  mul_le_mul_of_nonneg_right h16 (by positivity)
              _ = L ^ 320 := by ring
        _ ≤ (M : ℝ) / (Y ^ 3 * L ^ 280 / (2 * B)) :=
            div_le_div_of_nonneg_right hMz_lo (by positivity)
    · -- M / w₁ > wBHi B Y = min (Y^(3/2) / L^750) (B / (Y * L^312))
      have hgt_BHi : wBHi B Y < ((M / w₁ : ℕ) : ℝ) := by
        by_contra hle; push Not at hle; exact hnotB ⟨hge_BLo, hle⟩
      unfold wBHi at hgt_BHi
      rcases min_lt_iff.mp hgt_BHi with hgt1 | hgt2
      · -- Window 3: Z₁^(3/2) / L^780 ≤ w₁ ≤ Z₁^(3/2) * L^820
        refine Or.inr (Or.inr (Or.inl ⟨max_le hw₁_ge1 ?_, le_trans ?_ (le_max_right 1 _)⟩))
        · have hY32_ge : (Z₁ : ℝ) ^ (3 / 2 : ℝ) / L ^ 30 ≤ Y ^ (3 / 2 : ℝ) := by
            have hpow : ((Z₁ : ℝ) / (4 * L ^ 13)) ^ (3 / 2 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hY_ge_Z (by norm_num)
            have h4L : (4 * L ^ 13) ^ (3 / 2 : ℝ) ≤ L ^ 30 := by
              have h4_le : 4 * L ^ 13 ≤ L ^ 20 := by
                have h4 : (4 : ℝ) ≤ L ^ 7 := by
                  calc (4 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
                    _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
                calc 4 * L ^ 13 ≤ L ^ 7 * L ^ 13 :=
                      mul_le_mul_of_nonneg_right h4 (by positivity)
                  _ = L ^ 20 := by ring
              calc (4 * L ^ 13) ^ (3 / 2 : ℝ)
                  ≤ (L ^ (20 : ℕ)) ^ (3 / 2 : ℝ) :=
                    Real.rpow_le_rpow (by positivity) h4_le (by norm_num)
                _ = L ^ (30 : ℝ) := by
                    rw [← Real.rpow_natCast L 20, ← Real.rpow_mul hL_pos.le]; norm_num
                _ = L ^ (30 : ℕ) := by norm_cast
            rw [Real.div_rpow hZ₁_pos.le (by positivity)] at hpow
            exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h4L).trans hpow
          calc (Z₁ : ℝ) ^ (3 / 2 : ℝ) / L ^ 780
              = ((Z₁ : ℝ) ^ (3 / 2 : ℝ) / L ^ 30) / L ^ 750 := by
                rw [div_div, show L ^ 30 * L ^ 750 = L ^ 780 by ring]
            _ ≤ Y ^ (3 / 2 : ℝ) / L ^ 750 :=
                div_le_div_of_nonneg_right hY32_ge (by positivity)
            _ ≤ (w₁ : ℝ) := hgt_AHi.le
        · have hw1_le : (w₁ : ℝ) ≤ (M : ℝ) / (Y ^ (3 / 2 : ℝ) / L ^ 750) := by
            rw [le_div_iff₀ (by positivity), ← hmul]
            exact mul_le_mul_of_nonneg_left hgt1.le (Nat.cast_nonneg _)
          refine hw1_le.trans ?_
          have hY3 : Y ^ (3 : ℕ) = Y ^ (3 / 2 : ℝ) * Y ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hY_pos]
            norm_num
          have hY32_le : Y ^ (3 / 2 : ℝ) ≤ 8 * (Z₁ : ℝ) ^ (3 / 2 : ℝ) := by
            calc Y ^ (3 / 2 : ℝ) ≤ (4 * (Z₁ : ℝ)) ^ (3 / 2 : ℝ) :=
                  Real.rpow_le_rpow hY_pos.le hY_le_4Z (by norm_num)
              _ = (4 : ℝ) ^ (3 / 2 : ℝ) * (Z₁ : ℝ) ^ (3 / 2 : ℝ) :=
                  Real.mul_rpow (by norm_num) hZ₁_pos.le
              _ = 8 * (Z₁ : ℝ) ^ (3 / 2 : ℝ) := by
                  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
                    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
                      ← Real.rpow_natCast (2 : ℝ) 2,
                      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    norm_num
                  rw [h4]
          have h64 : (64 : ℝ) ≤ L ^ 29 := by
            calc (64 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
              _ ≤ L ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
          calc (M : ℝ) / (Y ^ (3 / 2 : ℝ) / L ^ 750)
              ≤ (8 * L ^ 41 * Y ^ 3) / (Y ^ (3 / 2 : ℝ) / L ^ 750) :=
                div_le_div_of_nonneg_right hMz_hi (by positivity)
            _ = 8 * L ^ 791 * Y ^ (3 / 2 : ℝ) := by
                have hy32 : Y ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hY_pos _).ne'
                rw [hY3]
                field_simp [hy32, hL_pos.ne']
            _ ≤ 8 * L ^ 791 * (8 * (Z₁ : ℝ) ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hY32_le (by positivity)
            _ = 64 * L ^ 791 * (Z₁ : ℝ) ^ (3 / 2 : ℝ) := by ring
            _ ≤ L ^ 29 * L ^ 791 * (Z₁ : ℝ) ^ (3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64 (by positivity))
                  (by positivity)
            _ = (Z₁ : ℝ) ^ (3 / 2 : ℝ) * L ^ 820 := by ring
      · -- Window 2: L^(-60) * Z₁^4 / B ≤ w₁ ≤ L^380 * Z₁^4 / B
        refine Or.inr (Or.inl ⟨hw₁_apr_lb, le_trans ?_ (le_max_right 1 _)⟩)
        have hw1_le : (w₁ : ℝ) ≤ (M : ℝ) / (B / (Y * L ^ 312)) := by
          rw [le_div_iff₀ (by positivity), ← hmul]
          exact mul_le_mul_of_nonneg_left hgt2.le (Nat.cast_nonneg _)
        refine hw1_le.trans ?_
        have h2048 : (2048 : ℝ) ≤ L ^ 27 := by
          calc (2048 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
            _ ≤ L ^ 2 * 1 := by rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) hL100 2
            _ ≤ L ^ 2 * L ^ 25 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
            _ = L ^ 27 := by ring
        calc (M : ℝ) / (B / (Y * L ^ 312))
            ≤ (8 * L ^ 41 * Y ^ 3) / (B / (Y * L ^ 312)) :=
              div_le_div_of_nonneg_right hMz_hi (by positivity)
          _ = 8 * L ^ 353 * Y ^ 4 / B := by
              field_simp [hB_pos.ne', hY_pos.ne', hL_pos.ne']
          _ ≤ 8 * L ^ 353 * (4 * (Z₁ : ℝ)) ^ 4 / B :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY_pos.le hY_le_4Z 4) (by positivity))
                hB_pos.le
          _ = 2048 * L ^ 353 * (Z₁ : ℝ) ^ 4 / B := by ring
          _ ≤ L ^ 27 * L ^ 353 * (Z₁ : ℝ) ^ 4 / B :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2048 (by positivity))
                  (by positivity))
                hB_pos.le
          _ = L ^ 380 * (Z₁ : ℝ) ^ 4 / B := by ring

/-! ### Section 2C: Shaving `primChamberPos` to `activeInnerSum` -/

/-- Sum of `#(activeInnerPrimFiber ch c B z w₁)` over all `q ∈ goodBoxes c B`,
`z ∈ (boxFinset B q).filter IsPrim2`, and `w₁ ∈ activeDivisors c B q z`. -/
def activeInnerSum (ch : Bool) (c : CubicCoeffs) (B : ℝ) : ℝ :=
  ∑ q ∈ goodBoxes c B,
    ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
      ∑ w₁ ∈ activeDivisors c B q z,
        ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he1 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
    have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp (-1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
        _ = Real.exp (-1 : ℝ) := by rw [sq, ← Real.exp_add]; norm_num
    rw [Real.exp_neg] at hsq
    have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos 1)).mp hsq
    norm_num at this; exact this
  have hlog4 : 1 ≤ Real.log 4 := by
    have := Real.log_le_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma card_dyadic_filter_le {a_max : ℕ} {Y X : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) :
    ((#((Finset.Icc 1 a_max).filter
        (fun a => Y ≤ ((2 ^ a : ℕ) : ℝ) ∧ ((2 ^ a : ℕ) : ℝ) ≤ X)) : ℕ) : ℝ) ≤
      2 * Real.log (X / Y) + 1 := by
  have hX : 0 < X := hY.trans_le hYX
  have hlog_nn : 0 ≤ Real.log (X / Y) := Real.log_nonneg ((one_le_div hY).mpr hYX)
  set F := (Finset.Icc 1 a_max).filter
    (fun a => Y ≤ ((2 ^ a : ℕ) : ℝ) ∧ ((2 ^ a : ℕ) : ℝ) ≤ X)
  by_cases hne : F.Nonempty
  · set a₀ := F.min' hne
    set a₁ := F.max' hne
    have ha₀_le : a₀ ≤ a₁ := F.min'_le a₁ (F.max'_mem hne)
    have hsub : F ⊆ Finset.Icc a₀ a₁ := fun a ha =>
      Finset.mem_Icc.mpr ⟨F.min'_le a ha, F.le_max' a ha⟩
    have hcard_le : (#F : ℝ) ≤ (a₁ : ℝ) - (a₀ : ℝ) + 1 := by
      have h1 : #F ≤ #(Finset.Icc a₀ a₁) := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have h2 : ((a₁ + 1 - a₀ : ℕ) : ℝ) = (a₁ : ℝ) - (a₀ : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
      exact (Nat.cast_le.mpr h1).trans (le_of_eq h2)
    have hY_le : Y ≤ ((2 ^ a₀ : ℕ) : ℝ) := (Finset.mem_filter.mp (F.min'_mem hne)).2.1
    have hX_ge : ((2 ^ a₁ : ℕ) : ℝ) ≤ X := (Finset.mem_filter.mp (F.max'_mem hne)).2.2
    have hlogY : Real.log Y ≤ (a₀ : ℝ) * Real.log 2 := by
      have h := Real.log_le_log hY hY_le
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    have hlogX : (a₁ : ℝ) * Real.log 2 ≤ Real.log X := by
      have h := Real.log_le_log (by positivity) hX_ge
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    have hdiff_log : ((a₁ : ℝ) - (a₀ : ℝ)) * Real.log 2 ≤ Real.log (X / Y) := by
      rw [Real.log_div hX.ne' hY.ne']
      linarith
    have hlog2 := half_le_log_two
    have hdiff_le : (a₁ : ℝ) - (a₀ : ℝ) ≤ 2 * Real.log (X / Y) := by
      have hnn : 0 ≤ (a₁ : ℝ) - (a₀ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr ha₀_le)
      calc (a₁ : ℝ) - (a₀ : ℝ) = 2 * (((a₁ : ℝ) - (a₀ : ℝ)) * (1 / 2)) := by ring
        _ ≤ 2 * (((a₁ : ℝ) - (a₀ : ℝ)) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 hnn) (by norm_num)
        _ ≤ 2 * Real.log (X / Y) := mul_le_mul_of_nonneg_left hdiff_log (by norm_num)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

private lemma outerZShell_disjoint_two_pow {a₁ a₂ : ℕ} (hne : a₁ ≠ a₂) :
    Disjoint (outerZShell (2 ^ a₁)) (outerZShell (2 ^ a₂)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨_, hlo₁, hhi₁⟩ := mem_outerZShell.mp hz₁
  obtain ⟨_, hlo₂, hhi₂⟩ := mem_outerZShell.mp hz₂
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · have hp : 2 * 2 ^ a₁ ≤ 2 ^ a₂ := by
      calc 2 * 2 ^ a₁ = 2 ^ (a₁ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · exact hne heq
  · have hp : 2 * 2 ^ a₂ ≤ 2 ^ a₁ := by
      calc 2 * 2 ^ a₂ = 2 ^ (a₂ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by norm_num) hgt
    omega

/-- Points in `activeInnerPrimFiber` failing `heightCmp ch (height2 z) (height2 η)` contribute
`O_c(B)` across all good boxes. -/
private lemma sum_activeInner_not_heightCmp_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_nhc : ℝ, 0 < C_nhc ∧
      ∀ (ch : Bool) {B : ℝ}, B0Base c ≤ B →
        (∑ q ∈ goodBoxes c B,
          ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
            ∑ w₁ ∈ activeDivisors c B q z,
              ((#((activeInnerPrimFiber ch c B z w₁).filter
                  (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)) ≤
          C_nhc * B := by
  obtain ⟨C_τ2, hCτ2_pos, hsum_τ2⟩ := sum_tau2_cubic_le hc
  refine ⟨2 ^ 20 * C_τ2, by positivity, fun ch {B} hB => ?_⟩
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  set a_max : ℕ := Nat.log 2 (Nat.floor B) + 1
  -- Flatten sum over pairwise disjoint `boxFinset B q` (`q ∈ goodBoxes c B`)
  have hdisj_good : (goodBoxes c B : Set GridBox).PairwiseDisjoint
      (fun q => (boxFinset B q).filter (fun z => IsPrim2 z)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (boxFinset_disjoint (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₂).1 hne)
  -- Pointwise bound on each `(q, z, w₁)`: `≤ 20480 * B * L^(-238) / (height2 z)^2 * 4`
  let zTerm (z : ℤ × ℤ) : ℝ :=
    ((#((evalCubic c z.1 z.2).natAbs.divisors) : ℕ) : ℝ)
  have hq_pt : ∀ q ∈ goodBoxes c B, ∀ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
      (∑ w₁ ∈ activeDivisors c B q z,
        ((#((activeInnerPrimFiber ch c B z w₁).filter
            (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)) ≤
        5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z := by
    intro q hq z hz_f
    obtain ⟨hz_box, hz_p⟩ := Finset.mem_filter.mp hz_f
    obtain ⟨_, ⟨hY_lo, hY_hi⟩, _, _, _, _, ⟨hht_lo, hht_hi⟩, _⟩ :=
      goodBox_point_invariants hB hq hz_box
    set Y := boxYCenter B q
    have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
    have hht_pos : (0 : ℝ) < (height2 z : ℝ) := Nat.cast_pos.mpr (height2_pos_of_isPrim2 hz_p)
    have hY_ge : (height2 z : ℝ) / (4 * L ^ 13) ≤ Y :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [show (4 * L ^ 13) * Y = Y * (4 * L ^ 13) by ring])
    have hw_each : ∀ w₁ ∈ activeDivisors c B q z,
        ((#((activeInnerPrimFiber ch c B z w₁).filter
            (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ) ≤
          5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 := by
      intro w₁ hw₁
      obtain ⟨hw₁_div, hw₁_lo, _⟩ := activeDivisors_w1_bounds hB hq hz_box hw₁
      have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_mem_divisors hw₁_div
      have hsub : (activeInnerPrimFiber ch c B z w₁).filter
          (fun η => ¬ heightCmp ch (height2 z) (height2 η)) ⊆
          (innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
            (fun η => ¬ heightCmp ch (height2 z) (height2 η)) := fun η hη => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hη
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
      have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_small_inner_congruence_le ch hc hz_p hw₁_pos ((w₁ : ℝ) * B))
      have hw₁_Y4 : Y ^ 4 * L ^ 290 / B ≤ (w₁ : ℝ) := (le_max_right _ _).trans hw₁_lo
      have hw₁_Z4 : ((height2 z : ℝ) ^ 4 / (256 * L ^ 52)) * L ^ 290 / B ≤ (w₁ : ℝ) := by
        have h4 := pow_le_pow_left₀ (by positivity) hY_ge 4
        have h4_eq : ((height2 z : ℝ) / (4 * L ^ 13)) ^ 4 =
            (height2 z : ℝ) ^ 4 / (256 * L ^ 52) := by
          field_simp [hL_pos.ne']; ring
        rw [h4_eq] at h4
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity))
          hB_pos.le).trans hw₁_Y4
      calc ((#((activeInnerPrimFiber ch c B z w₁).filter
              (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)
          ≤ 20 * (height2 z : ℝ) ^ 2 / (w₁ : ℝ) := hcard
        _ ≤ 20 * (height2 z : ℝ) ^ 2 / (((height2 z : ℝ) ^ 4 / (256 * L ^ 52)) * L ^ 290 / B) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hw₁_Z4
        _ = 5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 := by
            rw [show (-238 : ℝ) = -((238 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
              Real.rpow_natCast]
            field_simp [hB_pos.ne', hL_pos.ne', hht_pos.ne']; ring
    have hact_sub : activeDivisors c B q z ⊆ (evalCubic c z.1 z.2).natAbs.divisors := by
      intro w₁ hw₁
      exact (activeDivisors_w1_bounds hB hq hz_box hw₁).1
    calc ∑ w₁ ∈ activeDivisors c B q z,
          ((#((activeInnerPrimFiber ch c B z w₁).filter
              (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)
        ≤ ∑ _w₁ ∈ activeDivisors c B q z, (5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2) :=
          Finset.sum_le_sum fun w₁ hw₁ => hw_each w₁ hw₁
      _ = ((#(activeDivisors c B q z) : ℕ) : ℝ) *
            (5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ zTerm z * (5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hact_sub))
            (by positivity)
      _ = 5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z := mul_comm _ _
  -- Embed `(goodBoxes c B).biUnion ...` into `(Finset.Icc 1 a_max).biUnion (fun a => outerZShell (2^a))`
  let U_good := (goodBoxes c B).biUnion (fun q => (boxFinset B q).filter (fun z => IsPrim2 z))
  have hU_sub : U_good ⊆ (Finset.Icc 1 a_max).biUnion (fun a => outerZShell (2 ^ a)) := by
    intro z hz
    obtain ⟨q, hq, hz_f⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hz_box, hz_p⟩ := Finset.mem_filter.mp hz_f
    obtain ⟨_, ⟨hY_lo, hY_hi⟩, _, _, _, _, ⟨hht_lo, hht_hi⟩, _⟩ :=
      goodBox_point_invariants hB hq hz_box
    have hZ_ge2 : 2 ≤ height2 z := by
      have h8_le : (8 : ℝ) ≤ L ^ 1200 := by
        calc (8 : ℝ) ≤ (100 : ℝ) * 1 := by norm_num
          _ ≤ L * L ^ 1199 :=
              mul_le_mul hL100 (one_le_pow₀ (by linarith)) zero_le_one hL_pos.le
          _ = L ^ 1200 := by ring
      have hY8 : (8 : ℝ) ≤ boxYCenter B q := h8_le.trans hY_lo
      have hr : (4 : ℝ) ≤ (height2 z : ℝ) := by linarith
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (height2 z : ℝ))
    have hZ_le_B : height2 z ≤ Nat.floor B := by
      refine Nat.le_floor ?_
      have h1 : 4 * L ^ 13 * (Real.sqrt B / L ^ 1200) ≤ Real.sqrt B := by
        have : 4 * L ^ 13 ≤ L ^ 1200 := by
          have h4 : (4 : ℝ) ≤ L ^ 7 := by
            calc (4 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
              _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
          calc 4 * L ^ 13 ≤ L ^ 7 * L ^ 13 := mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = L ^ 20 * 1 := by ring
            _ ≤ L ^ 20 * L ^ 1180 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
            _ = L ^ 1200 := by ring
        calc 4 * L ^ 13 * (Real.sqrt B / L ^ 1200)
            = Real.sqrt B * (4 * L ^ 13 / L ^ 1200) := by ring
          _ ≤ Real.sqrt B * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hL_pos 1200)).mpr this)
                (Real.sqrt_nonneg B)
          _ = Real.sqrt B := mul_one _
      have hsqrt_le : Real.sqrt B ≤ B := by
        have h1B : 1 ≤ Real.sqrt B := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        calc Real.sqrt B = Real.sqrt B * 1 := (mul_one _).symm
          _ ≤ Real.sqrt B * Real.sqrt B := mul_le_mul_of_nonneg_left h1B (Real.sqrt_nonneg B)
          _ = B := Real.mul_self_sqrt hB_pos.le
      calc (height2 z : ℝ) ≤ 4 * L ^ 13 * boxYCenter B q := hht_hi
        _ ≤ 4 * L ^ 13 * (Real.sqrt B / L ^ 1200) :=
            mul_le_mul_of_nonneg_left hY_hi (by positivity)
        _ ≤ Real.sqrt B := h1
        _ ≤ B := hsqrt_le
    set a := Nat.log 2 (height2 z)
    have ha_ge1 : 1 ≤ a := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using hZ_ge2)
    have ha_le : a ≤ a_max := (Nat.log_mono_right hZ_le_B).trans (Nat.le_add_right _ 1)
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha_ge1, ha_le⟩,
      mem_outerZShell.mpr ⟨hz_p, Nat.pow_log_le_self 2 (by omega),
        by simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (height2 z)⟩⟩
  have hsum1 :
      (∑ q ∈ goodBoxes c B,
        ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
          ∑ w₁ ∈ activeDivisors c B q z,
            ((#((activeInnerPrimFiber ch c B z w₁).filter
                (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)) ≤
      ∑ z ∈ U_good, 5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z := by
    rw [Finset.sum_biUnion hdisj_good]
    exact Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun z hz => hq_pt q hq z hz
  have hsum2 :
      ∑ z ∈ U_good, 5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z ≤
        ∑ a ∈ Finset.Icc 1 a_max,
          ∑ z ∈ outerZShell (2 ^ a),
            5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z := by
    have hdisj_sh : (Finset.Icc 1 a_max : Set ℕ).PairwiseDisjoint
        (fun a => outerZShell (2 ^ a)) := fun _ _ _ _ hne => outerZShell_disjoint_two_pow hne
    rw [← Finset.sum_biUnion hdisj_sh]
    exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ => by dsimp [zTerm]; positivity
  have ha_bd : ∀ a ∈ Finset.Icc 1 a_max,
      (∑ z ∈ outerZShell (2 ^ a),
        5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z) ≤
        81920 * C_τ2 * B * L ^ (-237 : ℝ) := by
    intro a ha
    obtain ⟨ha1, ha_hi⟩ := Finset.mem_Icc.mp ha
    have h2a_pos : 1 ≤ 2 * 2 ^ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2a_le_4B : ((2 * 2 ^ a : ℕ) : ℝ) ≤ 8 * B := by
      have hfl_pos : 1 ≤ Nat.floor B := Nat.le_floor (by push_cast; linarith)
      have ha_sub : a - 1 ≤ Nat.log 2 (Nat.floor B) := by dsimp [a_max] at ha_hi; omega
      have hpow_le : 2 ^ (a - 1) ≤ Nat.floor B := by
        calc 2 ^ (a - 1) ≤ 2 ^ Nat.log 2 (Nat.floor B) :=
              Nat.pow_le_pow_right (by norm_num) ha_sub
          _ ≤ Nat.floor B := Nat.pow_log_le_self 2 (by omega)
      have hmul4 : 2 * 2 ^ a = 4 * 2 ^ (a - 1) := by
        cases a with
        | zero => omega
        | succ n => simp [pow_succ]; ring
      rw [hmul4, Nat.cast_mul, Nat.cast_ofNat]
      have : ((2 ^ (a - 1) : ℕ) : ℝ) ≤ B :=
        (Nat.cast_le.mpr hpow_le).trans (Nat.floor_le hB_pos.le)
      linarith
    have hlog_2a : 1 + Real.log ((2 * 2 ^ a : ℕ) : ℝ) ≤ 4 * L := by
      have h1 : Real.log ((2 * 2 ^ a : ℕ) : ℝ) ≤ Real.log (8 * B) :=
        Real.log_le_log (by exact_mod_cast h2a_pos) h2a_le_4B
      rw [Real.log_mul (by norm_num) hB_pos.ne'] at h1
      have hlog8 : Real.log 8 ≤ L := by
        calc Real.log 8 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
          _ ≤ Real.log B := Real.log_le_log (by norm_num) hB16
      linarith
    have hz_pt : ∀ z ∈ outerZShell (2 ^ a),
        5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z ≤
          (5120 * B * L ^ (-238 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) * zTerm z := by
      intro z hz
      have hlo : ((2 ^ a : ℕ) : ℝ) ≤ (height2 z : ℝ) := Nat.cast_le.mpr (mem_outerZShell.mp hz).2.1
      have h2a_r_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h2a_r_pos)
          (pow_le_pow_left₀ h2a_r_pos.le hlo 2))
        (Nat.cast_nonneg _)
    calc ∑ z ∈ outerZShell (2 ^ a),
          5120 * B * L ^ (-238 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z
        ≤ ∑ z ∈ outerZShell (2 ^ a),
            (5120 * B * L ^ (-238 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) * zTerm z :=
          Finset.sum_le_sum hz_pt
      _ = (5120 * B * L ^ (-238 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            ∑ z ∈ outerZShell (2 ^ a), zTerm z := by rw [← Finset.mul_sum]
      _ ≤ (5120 * B * L ^ (-238 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            (C_τ2 * ((2 * 2 ^ a : ℕ) : ℝ) ^ 2 * (1 + Real.log ((2 * 2 ^ a : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hτ2 := hsum_τ2 (2 * 2 ^ a) h2a_pos
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
            (fun _ _ _ => Nat.cast_nonneg _)).trans hτ2
          obtain ⟨hp, _, hhi⟩ := mem_outerZShell.mp hz
          have h1 : z.1.natAbs ≤ 2 * 2 ^ a := (le_max_left _ _).trans hhi.le
          have h2 : z.2.natAbs ≤ 2 * 2 ^ a := (le_max_right _ _).trans hhi.le
          have hi1 : |z.1| ≤ ((2 * 2 ^ a : ℕ) : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast h1
          have hi2 : |z.2| ≤ ((2 * 2 ^ a : ℕ) : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast h2
          exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hi1),
              Finset.mem_Icc.mpr (abs_le.mp hi2)⟩, hp⟩
      _ ≤ (5120 * B * L ^ (-238 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            (C_τ2 * (4 * ((2 ^ a : ℕ) : ℝ) ^ 2) * (4 * L)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsq : ((2 * 2 ^ a : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ a : ℕ) : ℝ) ^ 2 := by
            push_cast; ring
          rw [hsq]
          exact mul_le_mul_of_nonneg_left hlog_2a (by positivity)
      _ = 81920 * C_τ2 * B * L ^ (-237 : ℝ) := by
          have h2a_ne : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show L ^ (-238 : ℝ) = L ^ (-237 : ℝ) * L⁻¹ by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hL_pos]; norm_num]
          field_simp [h2a_ne, hL_pos.ne']
          ring
  have hamax_le : (a_max : ℝ) ≤ 3 * L := by
    have hfl_pos : 1 ≤ Nat.floor B := Nat.le_floor (by push_cast; linarith)
    have hpow_le : ((2 ^ Nat.log 2 (Nat.floor B) : ℕ) : ℝ) ≤ B :=
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le hB_pos.le)
    have hlog_le : (Nat.log 2 (Nat.floor B) : ℝ) * Real.log 2 ≤ L := by
      have h := Real.log_le_log (by positivity) hpow_le
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    have hlog2 := half_le_log_two
    have hn_le : (Nat.log 2 (Nat.floor B) : ℝ) ≤ 2 * L := by
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (Nat.floor B) : ℝ) := Nat.cast_nonneg _
      calc (Nat.log 2 (Nat.floor B) : ℝ)
          = 2 * ((Nat.log 2 (Nat.floor B) : ℝ) * (1 / 2)) := by ring
        _ ≤ 2 * ((Nat.log 2 (Nat.floor B) : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 hnn) (by norm_num)
        _ ≤ 2 * L := mul_le_mul_of_nonneg_left hlog_le (by norm_num)
    dsimp [a_max]; push_cast; linarith
  have hcard_Icc : ((#(Finset.Icc 1 a_max) : ℕ) : ℝ) ≤ 3 * L := by
    rw [Nat.card_Icc]
    have : ((a_max + 1 - 1 : ℕ) : ℝ) = (a_max : ℝ) := by simp
    rw [this]; exact hamax_le
  calc ∑ q ∈ goodBoxes c B,
        ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
          ∑ w₁ ∈ activeDivisors c B q z,
            ((#((activeInnerPrimFiber ch c B z w₁).filter
                (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 a_max, 81920 * C_τ2 * B * L ^ (-237 : ℝ) :=
        hsum1.trans (hsum2.trans (Finset.sum_le_sum ha_bd))
    _ = ((#(Finset.Icc 1 a_max) : ℕ) : ℝ) * (81920 * C_τ2 * B * L ^ (-237 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * L) * (81920 * C_τ2 * B * L ^ (-237 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
    _ = 245760 * C_τ2 * B * L ^ (-236 : ℝ) := by
        rw [show L ^ (-237 : ℝ) = L⁻¹ * L ^ (-236 : ℝ) by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hL_pos]; norm_num]
        field_simp [hL_pos.ne']; ring
    _ ≤ 2 ^ 20 * C_τ2 * B := by
        have hr1 : L ^ (-236 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        calc 245760 * C_τ2 * B * L ^ (-236 : ℝ)
            ≤ 245760 * C_τ2 * B * 1 :=
              mul_le_mul_of_nonneg_left hr1 (by positivity)
          _ ≤ 2 ^ 20 * C_τ2 * B := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) hCτ2_pos.le) hB_pos.le

/-- Abstract 8-way injective cover cardinality bound avoiding `Finset.union` on concrete Sigma types. -/
private lemma card_le_sum_eight_of_inj {α β : Type*} (D : Finset α) (f : α → β)
    (hf : Function.Injective f) (K₁ K₂ K₃ K₄ K₅ K₆ K₇ K₈ : Finset β)
    (hcov : ∀ x ∈ D, f x ∈ K₁ ∨ f x ∈ K₂ ∨ f x ∈ K₃ ∨ f x ∈ K₄ ∨
      f x ∈ K₅ ∨ f x ∈ K₆ ∨ f x ∈ K₇ ∨ f x ∈ K₈) :
    ((#D : ℕ) : ℝ) ≤
      ((#K₁ : ℕ) : ℝ) + ((#K₂ : ℕ) : ℝ) + ((#K₃ : ℕ) : ℝ) + ((#K₄ : ℕ) : ℝ) +
      ((#K₅ : ℕ) : ℝ) + ((#K₆ : ℕ) : ℝ) + ((#K₇ : ℕ) : ℝ) + ((#K₈ : ℕ) : ℝ) := by
  classical
  have hnn : ∀ K : Finset β, ∀ x : α, (0 : ℝ) ≤ if f x ∈ K then (1 : ℝ) else 0 := by
    intro K x; split_ifs <;> norm_num
  have hpt : ∀ x ∈ D, (1 : ℝ) ≤
      (if f x ∈ K₁ then (1 : ℝ) else 0) + (if f x ∈ K₂ then 1 else 0) +
      (if f x ∈ K₃ then 1 else 0) + (if f x ∈ K₄ then 1 else 0) +
      (if f x ∈ K₅ then 1 else 0) + (if f x ∈ K₆ then 1 else 0) +
      (if f x ∈ K₇ then 1 else 0) + (if f x ∈ K₈ then 1 else 0) := by
    intro x hx
    have n1 := hnn K₁ x; have n2 := hnn K₂ x; have n3 := hnn K₃ x; have n4 := hnn K₄ x
    have n5 := hnn K₅ x; have n6 := hnn K₆ x; have n7 := hnn K₇ x; have n8 := hnn K₈ x
    rcases hcov x hx with h | h | h | h | h | h | h | h <;>
      simp only [h, ↓reduceIte] <;> linarith
  have hpiece : ∀ K : Finset β, (∑ x ∈ D, if f x ∈ K then (1 : ℝ) else 0) ≤ ((#K : ℕ) : ℝ) := by
    intro K
    rw [Finset.sum_boole]
    exact Nat.cast_le.mpr
      (Finset.card_le_card_of_injOn f (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x₁ _ x₂ _ h => hf h))
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  linarith [hpiece K₁, hpiece K₂, hpiece K₃, hpiece K₄,
    hpiece K₅, hpiece K₆, hpiece K₇, hpiece K₈]

private lemma max_one_mul_ratio_le (u v X : ℝ) (hv : 0 < v) (hvu : v ≤ u) (hX : 0 ≤ X) :
    1 ≤ max 1 (v * X) ∧ max 1 (v * X) ≤ max 1 (u * X) ∧
      max 1 (u * X) / max 1 (v * X) ≤ u / v := by
  have hu : 0 < u := hv.trans_le hvu
  refine ⟨le_max_left 1 _, max_le_max le_rfl (mul_le_mul_of_nonneg_right hvu hX), ?_⟩
  rcases le_total 1 (v * X) with hv1 | hv1
  · rw [max_eq_right hv1, max_eq_right (hv1.trans (mul_le_mul_of_nonneg_right hvu hX))]
    have hX_pos : 0 < X := by
      by_contra h0; push Not at h0
      have : v * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.le h0
      linarith
    rw [mul_div_mul_right u v hX_pos.ne']
  · rw [max_eq_left hv1, div_one]
    rcases le_total 1 (u * X) with hu1 | hu1
    · rw [max_eq_right hu1]
      have hX_le : X ≤ 1 / v := (le_div_iff₀ hv).mpr (by rwa [mul_comm])
      calc u * X ≤ u * (1 / v) := mul_le_mul_of_nonneg_left hX_le hu.le
        _ = u / v := mul_one_div u v
    · rw [max_eq_left hu1]
      exact (one_le_div hv).mpr hvu

private def goodChamberPos (ch : Bool) (c : CubicCoeffs) (B : ℝ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (primChamberPos ch c B).filter fun p =>
    ∃ q ∈ goodBoxes c B, p.1 ∈ boxFinset B q ∧ w1Nat c p.1 p.2 ∈ activeDivisors c B q p.1

private lemma abs_card_primChamberPos_sub_activeInner_le_diff {c : CubicCoeffs}
    (hc : NoRatRoot c) :
    ∃ C_nhc : ℝ, 0 < C_nhc ∧
      ∀ (ch : Bool) {B : ℝ}, B0Base c ≤ B →
        |((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B| ≤
          ((#((primChamberPos ch c B) \ goodChamberPos ch c B) : ℕ) : ℝ) + C_nhc * B := by
  obtain ⟨C_nhc, hCnhc_pos, hnhc_bd⟩ := sum_activeInner_not_heightCmp_le hc
  refine ⟨C_nhc, hCnhc_pos, fun ch {B} hB => ?_⟩
  let S_good : Finset (Σ _q : GridBox, Σ _z : ℤ × ℤ, Σ _w₁ : ℕ, ℤ × ℤ) :=
    (goodBoxes c B).sigma fun q =>
      ((boxFinset B q).filter (fun z => IsPrim2 z)).sigma fun z =>
        (activeDivisors c B q z).sigma fun w₁ =>
          (activeInnerPrimFiber ch c B z w₁).filter
            (fun η => heightCmp ch (height2 z) (height2 η))
  let P_good := goodChamberPos ch c B
  have hcard_good : #S_good = #P_good := by
    refine Finset.card_bij (fun x _ => (x.2.1, x.2.2.2))
      (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun p hp => ?_)
    · rcases x with ⟨q, z, w₁, η⟩
      obtain ⟨hq, hz_rest⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hz_f, hw_rest⟩ := Finset.mem_sigma.mp hz_rest
      obtain ⟨hw₁, hη_f⟩ := Finset.mem_sigma.mp hw_rest
      obtain ⟨hz_box, hz_p⟩ := Finset.mem_filter.mp hz_f
      obtain ⟨hη_act, hcmp⟩ := Finset.mem_filter.mp hη_f
      obtain ⟨hη_in, hη_p, hw1_eq⟩ := Finset.mem_filter.mp hη_act
      obtain ⟨hd_ne, _, hden⟩ := (mem_innerSublatticeFinset hc hz_p).mp hη_in
      obtain ⟨_, ⟨hY_lo, _⟩, ⟨hz2_lo, _, _⟩, _, _, _, _, _⟩ :=
        goodBox_point_invariants hB hq hz_box
      have hY_pos : 0 < boxYCenter B q :=
        lt_of_lt_of_le (pow_pos (by linarith [(log_ge_of_B0Base hB).1]) 1200) hY_lo
      have hz2_pos : 0 < z.2 := by
        have hr : (0 : ℝ) < (z.2 : ℝ) := lt_of_lt_of_le (by positivity) hz2_lo
        exact_mod_cast hr
      have hp_prim : (z, η) ∈ primChamber ch c B :=
        mem_primChamber.mpr ⟨hz_p, hη_p, hd_ne, hcmp, by rwa [hw1_eq]⟩
      exact Finset.mem_filter.mpr
        ⟨mem_primChamberPos.mpr ⟨hp_prim, hz2_pos⟩, ⟨q, hq, hz_box, by rwa [hw1_eq]⟩⟩
    · rcases x₁ with ⟨q₁, z₁, w₁, η₁⟩
      rcases x₂ with ⟨q₂, z₂, w₂, η₂⟩
      dsimp at heq
      have hz_eq : z₁ = z₂ := (Prod.mk.inj heq).1
      have hη_eq : η₁ = η₂ := (Prod.mk.inj heq).2
      subst hz_eq; subst hη_eq
      obtain ⟨hq₁, hz_rest₁⟩ := Finset.mem_sigma.mp hx₁
      obtain ⟨hz_f₁, hw_rest₁⟩ := Finset.mem_sigma.mp hz_rest₁
      obtain ⟨_, hη_f₁⟩ := Finset.mem_sigma.mp hw_rest₁
      obtain ⟨hq₂, hz_rest₂⟩ := Finset.mem_sigma.mp hx₂
      obtain ⟨hz_f₂, hw_rest₂⟩ := Finset.mem_sigma.mp hz_rest₂
      obtain ⟨_, hη_f₂⟩ := Finset.mem_sigma.mp hw_rest₂
      have hq_eq : q₁ = q₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (boxFinset_disjoint (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₂).1 hne)
          (Finset.mem_filter.mp hz_f₁).1 (Finset.mem_filter.mp hz_f₂).1
      subst hq_eq
      have hw₁_eq : w₁ = w1Nat c z₁ η₁ :=
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hη_f₁).1).2.2).symm
      have hw₂_eq : w₂ = w1Nat c z₁ η₁ :=
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hη_f₂).1).2.2).symm
      subst hw₁_eq; subst hw₂_eq; rfl
    · obtain ⟨hp_pos, q, hq, hz_box, hw_act⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_prim, _⟩ := mem_primChamberPos.mp hp_pos
      obtain ⟨hz_p, hη_p, _, hcmp, _⟩ := mem_primChamber.mp hp_prim
      have hapr := primChamber_apriori_bounds hc hp_prim
      have hη_in : p.2 ∈ innerSublatticeFinset ch c p.1 (w1Nat c p.1 p.2)
          ((w1Nat c p.1 p.2 : ℝ) * B) := (Finset.mem_filter.mp hapr.2.2.2.2.2.2).1
      refine ⟨⟨q, p.1, w1Nat c p.1 p.2, p.2⟩, ?_, by cases p; rfl⟩
      exact Finset.mem_sigma.mpr ⟨hq, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨hz_box, hz_p⟩, Finset.mem_sigma.mpr
          ⟨hw_act, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hη_in, hη_p, rfl⟩, hcmp⟩⟩⟩⟩
  have hP_eq : ((#(primChamberPos ch c B) : ℕ) : ℝ) =
      ((#P_good : ℕ) : ℝ) + ((#((primChamberPos ch c B) \ P_good) : ℕ) : ℝ) := by
    have hu : P_good ∪ ((primChamberPos ch c B) \ P_good) = primChamberPos ch c B :=
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    conv_lhs => rw [← hu]
    rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff, Nat.cast_add]
  have hS_eq : ((#S_good : ℕ) : ℝ) +
      (∑ q ∈ goodBoxes c B,
        ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
          ∑ w₁ ∈ activeDivisors c B q z,
            ((#((activeInnerPrimFiber ch c B z w₁).filter
                (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)) =
      activeInnerSum ch c B := by
    dsimp [S_good, activeInnerSum]
    simp only [Finset.card_sigma, Nat.cast_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (fun η => heightCmp ch (height2 z) (height2 η))
  rw [hcard_good] at hS_eq
  have hsub_eq : ((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B =
      ((#((primChamberPos ch c B) \ P_good) : ℕ) : ℝ) -
        (∑ q ∈ goodBoxes c B,
          ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
            ∑ w₁ ∈ activeDivisors c B q z,
              ((#((activeInnerPrimFiber ch c B z w₁).filter
                  (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)) := by
    linarith
  rw [hsub_eq]
  have hnn1 : (0 : ℝ) ≤ ((#((primChamberPos ch c B) \ P_good) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ ∑ q ∈ goodBoxes c B,
      ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
        ∑ w₁ ∈ activeDivisors c B q z,
          ((#((activeInnerPrimFiber ch c B z w₁).filter
              (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have habs_le : |((#((primChamberPos ch c B) \ P_good) : ℕ) : ℝ) -
      (∑ q ∈ goodBoxes c B,
        ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
          ∑ w₁ ∈ activeDivisors c B q z,
            ((#((activeInnerPrimFiber ch c B z w₁).filter
                (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ))| ≤
      ((#((primChamberPos ch c B) \ P_good) : ℕ) : ℝ) +
        (∑ q ∈ goodBoxes c B,
          ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
            ∑ w₁ ∈ activeDivisors c B q z,
              ((#((activeInnerPrimFiber ch c B z w₁).filter
                  (fun η => ¬ heightCmp ch (height2 z) (height2 η))) : ℕ) : ℝ)) := by
    rw [abs_le]; constructor <;> linarith
  exact habs_le.trans (add_le_add le_rfl (hnhc_bd ch hB))

/-- Shaving theorem from `primChamberPos ch c B` to `activeInnerSum ch c B` with discrepancy
`O_c(B (log B) log (log B))`. -/
theorem abs_card_primChamberPos_sub_activeInner_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ B₀ C_shave : ℝ, B0Base c ≤ B₀ ∧ 0 < C_shave ∧
      ∀ (ch : Bool) {B : ℝ}, B₀ ≤ B →
        |((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B| ≤
          C_shave * B * Real.log B * Real.log (Real.log B) := by
  obtain ⟨B₀, hB₀_base, hB₀_gap⟩ := exists_B0_full c
  obtain ⟨C_nhc, hCnhc_pos, hdiff_bd⟩ := abs_card_primChamberPos_sub_activeInner_le_diff hc
  obtain ⟨C_sm, hCsm_pos, hsm_bd⟩ := card_primChamber_small_z_le hc
  obtain ⟨C_sl, hCsl_pos, hsl_bd⟩ := sum_outerZShell_large_slope_le hc
  obtain ⟨C_zw, hCzw_pos, hzw_bd⟩ := sum_outerZShell_window_le hc
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  let r_m16 : ℝ := (2 : ℝ) ^ (-1 / 6 : ℝ)
  have hrm16_lt1 : r_m16 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrm16_nn : 0 ≤ r_m16 := Real.rpow_nonneg (by norm_num) _
  let C_geom : ℝ := 1 / (1 - r_m16)
  have hCg_pos : 0 < C_geom := div_pos (by norm_num) (by linarith)
  let C_shave : ℝ :=
    C_nhc + 64 * C_sm + C_sl * (C_geom + 12) +
      2 ^ 18 * C_zw * (1 + (8 * coeffSum c) ^ (1 / 3 : ℝ))
  refine ⟨B₀, C_shave, hB₀_base, by dsimp [C_shave]; positivity, fun ch {B} hB₀ => ?_⟩
  have hB : B0Base c ≤ B := hB₀_base.trans hB₀
  have hY_gap : (2 ^ 17 : ℝ) * (Real.log B) ^ 2400 ≤ Real.sqrt B := hB₀_gap hB₀
  obtain ⟨hL100, hcoeff, hll4⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hBLL_ge_B : B ≤ B * L * LL := by
    have : (1 : ℝ) ≤ L * LL := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ L * LL := mul_le_mul (by linarith) (by linarith) zero_le_one hL_pos.le
    calc B = B * 1 := (mul_one B).symm
      _ ≤ B * (L * LL) := mul_le_mul_of_nonneg_left this hB_pos.le
      _ = B * L * LL := by ring
  let P_good := goodChamberPos ch c B
  have hdiff_split := hdiff_bd ch hB
  -- Step 2: Classify `D = (primChamberPos ch c B) \ P_good` into `height2 z < 2` + dyadic `Z₁ = 2^a` pieces
  let D := (primChamberPos ch c B) \ P_good
  let D_sm := D.filter (fun p => height2 p.1 < 2)
  let D_ge2 := D.filter (fun p => 2 ≤ height2 p.1)
  have hD_split : ((#D : ℕ) : ℝ) ≤ ((#D_sm : ℕ) : ℝ) + ((#D_ge2 : ℕ) : ℝ) := by
    have hcov : D ⊆ D_sm ∪ D_ge2 := fun p hp => by
      rcases lt_or_ge (height2 p.1) 2 with h1 | h1
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, h1⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, h1⟩))
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hD_sm_le : ((#D_sm : ℕ) : ℝ) ≤ 64 * C_sm * B := by
    have hsub : D_sm ⊆ (primChamber ch c B).filter (fun p => height2 p.1 < 2) := fun p hp => by
      obtain ⟨hpD, hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(mem_primChamberPos.mp (Finset.mem_sdiff.mp hpD).1).1, hlt⟩
    calc ((#D_sm : ℕ) : ℝ)
        ≤ ((#((primChamber ch c B).filter (fun p => height2 p.1 < 2)) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ C_sm * ((2 : ℕ) : ℝ) ^ 6 * B := hsm_bd ch (by linarith) (by norm_num : 1 ≤ 2)
      _ = 64 * C_sm * B := by push_cast; ring
  -- Set up dyadic `Z₁ = 2^a` range `1 ≤ a ≤ a_top` (`2^a ≤ √B`)
  set a_top : ℕ := Nat.log 2 (Nat.floor (Real.sqrt B))
  have hfl_sqrt_pos : 1 ≤ Nat.floor (Real.sqrt B) :=
    Nat.le_floor (by
      push_cast
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith))
  have hatop_2pow_le : ∀ a ∈ Finset.Icc 1 a_top, ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt B := by
    intro a ha
    have ha_hi := (Finset.mem_Icc.mp ha).2
    have hp : 2 ^ a ≤ Nat.floor (Real.sqrt B) :=
      (Nat.pow_le_pow_right (by norm_num) ha_hi).trans (Nat.pow_log_le_self 2 (by omega))
    exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (Real.sqrt_nonneg B))
  have hIcc_top_card : ((#(Finset.Icc 1 a_top) : ℕ) : ℝ) ≤ 2 * L := by
    have hsub : Finset.Icc 1 a_top =
        (Finset.Icc 1 a_top).filter
          (fun a => (1 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) ∧ ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt B) := by
      ext a
      rw [Finset.mem_filter]
      exact ⟨fun ha => ⟨ha, by exact_mod_cast (Nat.one_le_two_pow (n := a)), hatop_2pow_le a ha⟩,
        fun h => h.1⟩
    rw [hsub]
    have hcd := card_dyadic_filter_le (a_max := a_top) zero_lt_one
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith) : (1 : ℝ) ≤ Real.sqrt B)
    rw [div_one, Real.log_sqrt hB_pos.le] at hcd
    linarith
  -- Inner fiber count for `(z, w₁)`
  let fib (z : ℤ × ℤ) (w₁ : ℕ) : Finset (ℤ × ℤ) :=
    (innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter (fun η => height2 z ≤ height2 η)
  let A_all := Finset.Icc 1 a_top
  let A_lo := A_all.filter
    (fun a => (1 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) ∧ ((2 ^ a : ℕ) : ℝ) ≤ (2 ^ 13 : ℝ) * L ^ 1213)
  let A_hi := A_all.filter
    (fun a => (1 / 16 : ℝ) * (Real.sqrt B / L ^ 1200) ≤ ((2 ^ a : ℕ) : ℝ) ∧
      ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt B)
  let M_full (a : ℕ) : ℝ := 8 * coeffSum c * ((2 ^ a : ℕ) : ℝ) ^ 3
  let M_cusp (a : ℕ) : ℝ := max 1 (16 * ((2 ^ a : ℕ) : ℝ) ^ 3 * L ^ (-12 : ℝ))
  let winSet (M_cut W_lo W_hi : ℝ) (a : ℕ) : Finset (Σ _z : ℤ × ℤ, ℕ) :=
    ((outerZShell (2 ^ a)).filter (fun z => ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ M_cut)).sigma
      fun z => ((evalCubic c z.1 z.2).natAbs.divisors).filter
        (fun w : ℕ => W_lo ≤ (w : ℝ) ∧ (w : ℝ) ≤ W_hi)
  let slSet (a : ℕ) : Finset (Σ _z : ℤ × ℤ, ℕ) :=
    ((outerZShell (2 ^ a)).filter
      (fun z => 0 < z.2 ∧ (1 / 2 : ℝ) * L ^ 13 < |(z.1 : ℝ) / (z.2 : ℝ)|)).sigma
      fun z => (evalCubic c z.1 z.2).natAbs.divisors
  -- Show every `p ∈ D_ge2` injects into the union of the 8 `(a, z, w₁, η)` pieces
  have hD_ge2_le :
      ((#D_ge2 : ℕ) : ℝ) ≤
        (∑ a ∈ A_all, ∑ zw ∈ slSet a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) +
        (∑ a ∈ A_lo, ∑ zw ∈ winSet (M_full a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) +
        (∑ a ∈ A_hi, ∑ zw ∈ winSet (M_full a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) +
        (∑ a ∈ A_all, ∑ zw ∈ winSet (M_cusp a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) +
        (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a) 1 (L ^ 240) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) +
        (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a)
            (max 1 (L ^ (-60 : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4 / B))
            (max 1 (L ^ 380 * ((2 ^ a : ℕ) : ℝ) ^ 4 / B)) a,
          ((#(fib zw.1 zw.2) : ℕ) : ℝ)) +
        (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a)
            (max 1 (((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ) / L ^ 780))
            (max 1 (((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ) * L ^ 820)) a,
          ((#(fib zw.1 zw.2) : ℕ) : ℝ)) +
        (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a)
            (max 1 (2 * B / L ^ 320)) (2 * B) a,
          ((#(fib zw.1 zw.2) : ℕ) : ℝ)) := by
    let mkPiece (A : Finset ℕ) (S : ℕ → Finset (Σ _z : ℤ × ℤ, ℕ)) :
        Finset (Σ _a : ℕ, Σ zw : (Σ _z : ℤ × ℤ, ℕ), ℤ × ℤ) :=
      A.sigma fun a => (S a).sigma fun zw => fib zw.1 zw.2
    let f_emb (p : (ℤ × ℤ) × (ℤ × ℤ)) :
        Σ _a : ℕ, Σ zw : (Σ _z : ℤ × ℤ, ℕ), ℤ × ℤ :=
      ⟨Nat.log 2 (height2 p.1), ⟨⟨p.1, w1Nat c p.1 p.2⟩, p.2⟩⟩
    have hf_inj : Function.Injective f_emb := fun p₁ p₂ h => by
      have h1 := (Sigma.mk.inj_iff.mp h).2
      have hzw := (Sigma.mk.inj_iff.mp (eq_of_heq h1)).1
      have hη := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h1)).2
      have hz := (Sigma.mk.inj_iff.mp hzw).1
      exact Prod.ext hz hη
    have hcard8 := card_le_sum_eight_of_inj D_ge2 f_emb hf_inj
      (mkPiece A_all slSet)
      (mkPiece A_lo (fun a => winSet (M_full a) 1 (2 * B) a))
      (mkPiece A_hi (fun a => winSet (M_full a) 1 (2 * B) a))
      (mkPiece A_all (fun a => winSet (M_cusp a) 1 (2 * B) a))
      (mkPiece A_all (fun a => winSet (M_full a) 1 (L ^ 240) a))
      (mkPiece A_all (fun a => winSet (M_full a)
        (max 1 (L ^ (-60 : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4 / B))
        (max 1 (L ^ 380 * ((2 ^ a : ℕ) : ℝ) ^ 4 / B)) a))
      (mkPiece A_all (fun a => winSet (M_full a)
        (max 1 (((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ) / L ^ 780))
        (max 1 (((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ) * L ^ 820)) a))
      (mkPiece A_all (fun a => winSet (M_full a) (max 1 (2 * B / L ^ 320)) (2 * B) a))
      (fun p hp => by
        obtain ⟨hpD, hz_ge2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_pos, hp_not_good⟩ := Finset.mem_sdiff.mp hpD
        obtain ⟨hp_prim, hz2_pos⟩ := mem_primChamberPos.mp hp_pos
        obtain ⟨hz_p, _, _, _, _⟩ := mem_primChamber.mp hp_prim
        obtain ⟨_, hZ_sq, hw1_pos, hw1_2B, hw1_apr, hw1_div, hη_fib⟩ :=
          primChamber_apriori_bounds hc hp_prim
        set z := p.1
        set η := p.2
        set w₁ := w1Nat c z η
        set a := Nat.log 2 (height2 z)
        have hZ_le_sqrt : (height2 z : ℝ) ≤ Real.sqrt B := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg (height2 z))]
          exact Real.sqrt_le_sqrt hZ_sq
        have hZ_le_fl : height2 z ≤ Nat.floor (Real.sqrt B) := Nat.le_floor hZ_le_sqrt
        have ha1 : 1 ≤ a :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using hz_ge2)
        have ha_hi : a ≤ a_top := Nat.log_mono_right hZ_le_fl
        have ha_all : a ∈ A_all := Finset.mem_Icc.mpr ⟨ha1, ha_hi⟩
        have hz_Z : z ∈ outerZShell (2 ^ a) :=
          mem_outerZShell.mpr ⟨hz_p, Nat.pow_log_le_self 2 (by omega),
            by simpa [pow_succ, mul_comm] using
              Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (height2 z)⟩
        have hw1_ge1_r : (1 : ℝ) ≤ (w₁ : ℝ) := by exact_mod_cast hw1_pos
        have hM_le_full : ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ M_full a := by
          have h1 : (evalCubic c z.1 z.2 : ℝ) = realCubic c (z.1 : ℝ) (z.2 : ℝ) := by
            unfold evalCubic realCubic; push_cast; ring
          have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
          simp only [Int.cast_abs, Int.cast_natCast] at h2
          rw [← h2, h1]
          have hht_lt : (height2 z : ℝ) ≤ 2 * ((2 ^ a : ℕ) : ℝ) := by
            exact_mod_cast (mem_outerZShell.mp hz_Z).2.2.le
          calc |realCubic c (z.1 : ℝ) (z.2 : ℝ)|
              ≤ coeffSum c * (max |(z.1 : ℝ)| |(z.2 : ℝ)|) ^ 3 :=
                abs_realCubic_le c (z.1, z.2)
            _ = coeffSum c * (height2 z : ℝ) ^ 3 := by rw [max_abs_intCast_eq_height2 z]
            _ ≤ coeffSum c * (2 * ((2 ^ a : ℕ) : ℝ)) ^ 3 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hht_lt 3) (coeffSum_pos c).le
            _ = M_full a := by dsimp [M_full]; ring
        by_cases hsl : (1 / 2 : ℝ) * L ^ 13 < |(z.1 : ℝ) / (z.2 : ℝ)|
        · exact Or.inl (Finset.mem_sigma.mpr ⟨ha_all, Finset.mem_sigma.mpr
            ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hz_Z, hz2_pos, hsl⟩, hw1_div⟩, hη_fib⟩⟩)
        · push Not at hsl
          by_cases hy_lo : z.2 < ((2 ^ kLo B : ℕ) : ℤ)
          · have hz2_r_pos : (0 : ℝ) < (z.2 : ℝ) := Int.cast_pos.mpr hz2_pos
            have hz2_le : (z.2 : ℝ) ≤ (2 ^ 13 : ℝ) * L ^ 1200 :=
              (by exact_mod_cast hy_lo.le : (z.2 : ℝ) ≤ ((2 ^ kLo B : ℕ) : ℝ)).trans
                (two_pow_kLo_bounds hL100).2
            have hz1_le : |(z.1 : ℝ)| ≤ (2 ^ 13 : ℝ) * L ^ 1213 := by
              have h1 : |(z.1 : ℝ)| ≤ (1 / 2 : ℝ) * L ^ 13 * (z.2 : ℝ) :=
                (div_le_iff₀ hz2_r_pos).mp (by
                  rw [← abs_of_pos hz2_r_pos, ← abs_div]
                  exact hsl)
              calc |(z.1 : ℝ)| ≤ (1 / 2 : ℝ) * L ^ 13 * ((2 ^ 13 : ℝ) * L ^ 1200) :=
                    h1.trans (mul_le_mul_of_nonneg_left hz2_le (by positivity))
                _ ≤ (2 ^ 13 : ℝ) * L ^ 1213 := by
                    have : (0 : ℝ) ≤ L ^ 1213 := by positivity
                    linarith [show (1 / 2 : ℝ) * L ^ 13 * ((2 ^ 13 : ℝ) * L ^ 1200) =
                      (1 / 2 : ℝ) * ((2 ^ 13 : ℝ) * L ^ 1213) by ring]
            have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ (2 ^ 13 : ℝ) * L ^ 1213 := by
              have hz2_abs : |(z.2 : ℝ)| ≤ (2 ^ 13 : ℝ) * L ^ 1213 := by
                rw [abs_of_pos hz2_r_pos]
                calc (z.2 : ℝ) ≤ (2 ^ 13 : ℝ) * L ^ 1200 * 1 := by rw [mul_one]; exact hz2_le
                  _ ≤ (2 ^ 13 : ℝ) * L ^ 1200 * L ^ 13 :=
                      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
                  _ = (2 ^ 13 : ℝ) * L ^ 1213 := by ring
              calc ((2 ^ a : ℕ) : ℝ) ≤ (height2 z : ℝ) :=
                    Nat.cast_le.mpr (mem_outerZShell.mp hz_Z).2.1
                _ = max |(z.1 : ℝ)| |(z.2 : ℝ)| := (max_abs_intCast_eq_height2 z).symm
                _ ≤ (2 ^ 13 : ℝ) * L ^ 1213 := max_le hz1_le hz2_abs
            have ha_lo : a ∈ A_lo := Finset.mem_filter.mpr
              ⟨ha_all, by exact_mod_cast (Nat.one_le_two_pow (n := a)), h2a_le⟩
            exact Or.inr (Or.inl (Finset.mem_sigma.mpr ⟨ha_lo, Finset.mem_sigma.mpr
              ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hz_Z, hM_le_full⟩,
                Finset.mem_filter.mpr ⟨hw1_div, hw1_ge1_r, hw1_2B⟩⟩, hη_fib⟩⟩))
          · push Not at hy_lo
            by_cases hy_hi : ((2 ^ (kHi B + 1) : ℕ) : ℤ) ≤ z.2
            · have h2a_ge : (1 / 16 : ℝ) * (Real.sqrt B / L ^ 1200) ≤ ((2 ^ a : ℕ) : ℝ) := by
                have hk_lo := (two_pow_kHi_succ_bounds hY_gap hL100).2.1
                have hy_r : ((2 ^ (kHi B + 1) : ℕ) : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hy_hi
                have hz_ht : (z.2 : ℝ) ≤ 2 * ((2 ^ a : ℕ) : ℝ) :=
                  ((le_abs_self _).trans (le_max_right |(z.1 : ℝ)| _)).trans
                    (by rw [max_abs_intCast_eq_height2 z]
                        exact_mod_cast (mem_outerZShell.mp hz_Z).2.2.le)
                linarith
              have ha_hi_mem : a ∈ A_hi :=
                Finset.mem_filter.mpr ⟨ha_all, h2a_ge, hatop_2pow_le a ha_all⟩
              exact Or.inr (Or.inr (Or.inl (Finset.mem_sigma.mpr ⟨ha_hi_mem, Finset.mem_sigma.mpr
                ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hz_Z, hM_le_full⟩,
                  Finset.mem_filter.mpr ⟨hw1_div, hw1_ge1_r, hw1_2B⟩⟩, hη_fib⟩⟩)))
            · push Not at hy_hi
              obtain ⟨q, hqk, hqj, hz_box, hi_imp⟩ :=
                exists_gridBox_of_mem_yBand hL100 hy_lo hy_hi
              have hqi : -boxIMax B ≤ q.i ∧ q.i ≤ boxIMax B := by
                by_contra hni
                have hgt := hi_imp hni
                have : (0 : ℝ) ≤ L ^ 13 := by positivity
                linarith
              have hq_band : q ∈ allBandBoxes B :=
                mem_allBandBoxes.mpr ⟨hqk, hqj, hqi.1, hqi.2⟩
              by_cases hq_good : q ∈ goodBoxes c B
              · have hw1_not : w₁ ∉ activeDivisors c B q z := fun hw_act =>
                  hp_not_good (Finset.mem_filter.mpr ⟨hp_pos, ⟨q, hq_good, hz_box, hw_act⟩⟩)
                have h2a_ge2 : 2 ≤ 2 ^ a := by
                  calc 2 = 2 ^ 1 := (pow_one 2).symm
                    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
                rcases not_mem_activeDivisors_four_windows hB hq_good h2a_ge2 hz_box hz_Z
                    hw1_div hw1_apr hw1_2B hw1_not with hw_c1 | hw_c2 | hw_c3 | hw_c4
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    (Finset.mem_sigma.mpr ⟨ha_all, Finset.mem_sigma.mpr
                      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hz_Z, hM_le_full⟩,
                        Finset.mem_filter.mpr ⟨hw1_div, hw_c1.1, hw_c1.2⟩⟩, hη_fib⟩⟩)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    (Finset.mem_sigma.mpr ⟨ha_all, Finset.mem_sigma.mpr
                      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hz_Z, hM_le_full⟩,
                        Finset.mem_filter.mpr ⟨hw1_div, hw_c2.1, hw_c2.2⟩⟩, hη_fib⟩⟩))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    (Finset.mem_sigma.mpr ⟨ha_all, Finset.mem_sigma.mpr
                      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hz_Z, hM_le_full⟩,
                        Finset.mem_filter.mpr ⟨hw1_div, hw_c3.1, hw_c3.2⟩⟩, hη_fib⟩⟩)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Finset.mem_sigma.mpr ⟨ha_all, Finset.mem_sigma.mpr
                      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hz_Z, hM_le_full⟩,
                        Finset.mem_filter.mpr ⟨hw1_div, hw_c4.1, hw_c4.2⟩⟩, hη_fib⟩⟩)))))))
              · have hcusp := bandBox_not_good_implies_cusp hB hq_band hq_good hz_box hz_Z hsl
                have hM_le_c : ((evalCubic c z.1 z.2).natAbs : ℝ) ≤ M_cusp a :=
                  hcusp.trans (le_max_right 1 _)
                exact Or.inr (Or.inr (Or.inr (Or.inl
                  (Finset.mem_sigma.mpr ⟨ha_all, Finset.mem_sigma.mpr
                    ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hz_Z, hM_le_c⟩,
                      Finset.mem_filter.mpr ⟨hw1_div, hw1_ge1_r, hw1_2B⟩⟩, hη_fib⟩⟩)))))
    have hmk_eq : ∀ (A : Finset ℕ) (S : ℕ → Finset (Σ _z : ℤ × ℤ, ℕ)),
        ((#(mkPiece A S) : ℕ) : ℝ) =
          ∑ a ∈ A, ∑ zw ∈ S a, ((#(fib zw.1 zw.2) : ℕ) : ℝ) := by
      intro A S; dsimp [mkPiece]; simp only [Finset.card_sigma, Nat.cast_sum]
    simpa only [hmk_eq] using hcard8
  -- Step 3: Bound each of the 8 dyadic sums by `O_c(B * L * LL)`
  have hwin_eval : ∀ (a : ℕ) (M_cut W_lo W_hi : ℝ),
      1 ≤ a → 1 ≤ M_cut → 1 ≤ W_lo → W_lo ≤ W_hi →
      (∑ zw ∈ winSet M_cut W_lo W_hi a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        C_zw * B * (1 + (M_cut ^ (1 / 3 : ℝ) / ((2 ^ a : ℕ) : ℝ)) * (1 + Real.log (W_hi / W_lo))) := by
    intro a M_cut W_lo W_hi ha1 hMc hWlo hWle
    dsimp [winSet, fib]
    rw [Finset.sum_sigma]
    have h2a : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    exact hzw_bd ch hB_pos.le h2a hMc hWlo hWle
  have hMfull_ratio : ∀ a : ℕ, 1 ≤ M_full a ∧
      (M_full a) ^ (1 / 3 : ℝ) / ((2 ^ a : ℕ) : ℝ) = (8 * coeffSum c) ^ (1 / 3 : ℝ) := by
    intro a
    have h2a_ge1 : (1 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow (n := a))
    have h2a_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := zero_lt_one.trans_le h2a_ge1
    have hM1 : (1 : ℝ) ≤ M_full a := by
      dsimp [M_full]
      calc (1 : ℝ) ≤ 8 * 1 * 1 := by norm_num
        _ ≤ 8 * coeffSum c * ((2 ^ a : ℕ) : ℝ) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK1 (by norm_num))
              (one_le_pow₀ h2a_ge1) zero_le_one (by positivity)
    refine ⟨hM1, ?_⟩
    dsimp [M_full]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((2 ^ a : ℕ) : ℝ) 3, ← Real.rpow_mul h2a_pos.le,
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
      mul_div_cancel_right₀ _ h2a_pos.ne']
  have h1_log2B : 1 + Real.log (2 * B / 1) ≤ 2 * L := by
    rw [div_one, Real.log_mul (by norm_num) hB_pos.ne']
    have : Real.log 2 ≤ 1 := by
      have := Real.add_one_le_exp 1
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
      have hl := Real.log_le_log (by norm_num) h2e
      rwa [Real.log_exp] at hl
    linarith
  let K3 : ℝ := (8 * coeffSum c) ^ (1 / 3 : ℝ)
  have hK3_nn : 0 ≤ K3 := Real.rpow_nonneg (by positivity) _
  -- Bound 1: Large slope `≤ C_sl * (C_geom + 12) * B`
  have hB1_sl :
      (∑ a ∈ A_all, ∑ zw ∈ slSet a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        C_sl * (C_geom + 12) * B := by
    have hUcut_ge : 2 * coeffSum c ≤ (1 / 2 : ℝ) * L ^ 13 := by
      have hL13 : L ≤ L ^ 13 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 13 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith [coeffBoundLb_pos c]
    have ha_each : ∀ a ∈ A_all,
        (∑ zw ∈ slSet a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
          C_sl * B * (r_m16 ^ a + 6 * L ^ (-7 : ℝ)) := by
      intro a ha
      obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
      dsimp [slSet, fib]
      rw [Finset.sum_sigma]
      have h2a : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
      have hbd := hsl_bd ch hB_pos.le h2a hUcut_ge
      refine hbd.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
      · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) a,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (a : ℝ) (-1 / 6 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast]
      · have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt B := hatop_2pow_le a ha
        have hlogZ : 1 + Real.log ((2 ^ a : ℕ) : ℝ) ≤ 2 * L := by
          have hl : Real.log ((2 ^ a : ℕ) : ℝ) ≤ Real.log (Real.sqrt B) :=
            Real.log_le_log (by positivity) h2a_le
          rw [Real.log_sqrt hB_pos.le] at hl
          linarith
        have hU_pow : ((1 / 2 : ℝ) * L ^ 13) ^ (-2 / 3 : ℝ) ≤ 3 * L ^ (-8 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          have h12 : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) ≤ 3 := by
            rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div, inv_rpow (by norm_num),
              inv_inv]
            calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ ≤ 3 := by rw [Real.rpow_one]; norm_num
          have hL_pow : (L ^ (13 : ℕ)) ^ (-2 / 3 : ℝ) ≤ L ^ (-8 : ℝ) := by
            rw [← Real.rpow_natCast L 13, ← Real.rpow_mul hL_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          exact mul_le_mul h12 hL_pow (by positivity) (by norm_num)
        calc ((1 / 2 : ℝ) * L ^ 13) ^ (-2 / 3 : ℝ) * (1 + Real.log ((2 ^ a : ℕ) : ℝ))
            ≤ (3 * L ^ (-8 : ℝ)) * (2 * L) :=
              mul_le_mul hU_pow hlogZ (by positivity) (by positivity)
          _ = 6 * L ^ (-7 : ℝ) := by
              rw [show 2 * L = 2 * L ^ (1 : ℝ) by rw [Real.rpow_one],
                show (3 * L ^ (-8 : ℝ)) * (2 * L ^ (1 : ℝ)) =
                  6 * (L ^ (-8 : ℝ) * L ^ (1 : ℝ)) by ring,
                ← Real.rpow_add hL_pos]
              norm_num
    have hgeom_sum : ∑ a ∈ A_all, r_m16 ^ a ≤ C_geom := by
      have hsub : A_all ⊆ Finset.range (a_top + 1) := fun a ha =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ha).2)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hrm16_nn _).trans ?_
      rw [geom_sum_eq hrm16_lt1.ne]
      have h1 : 1 - r_m16 ^ (a_top + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hrm16_nn _)
      have h2 : r_m16 ^ (a_top + 1) - 1 = -(1 - r_m16 ^ (a_top + 1)) := by ring
      have h3 : r_m16 - 1 = -(1 - r_m16) := by ring
      rw [h2, h3, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right h1 (by linarith)
    calc ∑ a ∈ A_all, ∑ zw ∈ slSet a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)
        ≤ ∑ a ∈ A_all, C_sl * B * (r_m16 ^ a + 6 * L ^ (-7 : ℝ)) :=
          Finset.sum_le_sum ha_each
      _ = C_sl * B * ((∑ a ∈ A_all, r_m16 ^ a) + ((#A_all : ℕ) : ℝ) * (6 * L ^ (-7 : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ C_sl * B * (C_geom + (2 * L) * (6 * L ^ (-7 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hgeom_sum (mul_le_mul_of_nonneg_right hIcc_top_card (by positivity)))
            (by positivity)
      _ ≤ C_sl * (C_geom + 12) * B := by
          have hL6 : (2 * L) * (6 * L ^ (-7 : ℝ)) ≤ 12 := by
            have heq : (2 * L) * (6 * L ^ (-7 : ℝ)) = 12 * L ^ (-6 : ℝ) := by
              rw [show 2 * L = 2 * L ^ (1 : ℝ) by rw [Real.rpow_one],
                show (2 * L ^ (1 : ℝ)) * (6 * L ^ (-7 : ℝ)) =
                  12 * (L ^ (1 : ℝ) * L ^ (-7 : ℝ)) by ring,
                ← Real.rpow_add hL_pos]
              norm_num
            rw [heq]
            have : L ^ (-6 : ℝ) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
            linarith
          calc C_sl * B * (C_geom + (2 * L) * (6 * L ^ (-7 : ℝ)))
              ≤ C_sl * B * (C_geom + 12) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = C_sl * (C_geom + 12) * B := by ring
  -- Bound 2 & 3: Small `y` (`A_lo`) and Large `y` (`A_hi`), each `≤ 4096 * C_zw * (1 + K3) * B * L * LL`
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hl := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at hl
  have hAlo_card : ((#A_lo : ℕ) : ℝ) ≤ 2500 * LL := by
    have hcd := card_dyadic_filter_le (a_max := a_top) zero_lt_one
      (by have : (1 : ℝ) ≤ L ^ 1213 := one_le_pow₀ (by linarith)
          linarith : (1 : ℝ) ≤ (2 ^ 13 : ℝ) * L ^ 1213)
    rw [div_one, Real.log_mul (by norm_num) (pow_pos hL_pos 1213).ne', Real.log_pow,
      Real.log_pow, show ((13 : ℕ) : ℝ) = 13 by norm_num,
      show ((1213 : ℕ) : ℝ) = 1213 by norm_num] at hcd
    dsimp [A_lo, A_all]; linarith
  have hAhi_card : ((#A_hi : ℕ) : ℝ) ≤ 2500 * LL := by
    have hlo_pos : 0 < (1 / 16 : ℝ) * (Real.sqrt B / L ^ 1200) := by positivity
    have hle_hi : (1 / 16 : ℝ) * (Real.sqrt B / L ^ 1200) ≤ Real.sqrt B := by
      have : (1 : ℝ) ≤ L ^ 1200 := one_le_pow₀ (by linarith)
      calc (1 / 16 : ℝ) * (Real.sqrt B / L ^ 1200)
          ≤ 1 * (Real.sqrt B / 1) :=
            mul_le_mul (by norm_num) (div_le_div_of_nonneg_left (Real.sqrt_nonneg B) zero_lt_one this)
              (by positivity) zero_le_one
        _ = Real.sqrt B := by ring
    have hcd := card_dyadic_filter_le (a_max := a_top) hlo_pos hle_hi
    have hdiv_eq : Real.sqrt B / ((1 / 16 : ℝ) * (Real.sqrt B / L ^ 1200)) = 16 * L ^ 1200 := by
      have hs_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      field_simp [hs_ne, hL_pos.ne']
    rw [hdiv_eq, Real.log_mul (by norm_num) (pow_pos hL_pos 1200).ne',
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_pow,
      show ((4 : ℕ) : ℝ) = 4 by norm_num,
      show ((1200 : ℕ) : ℝ) = 1200 by norm_num] at hcd
    dsimp [A_hi, A_all]; linarith
  have hfull_1_2B : ∀ a : ℕ, 1 ≤ a →
      (∑ zw ∈ winSet (M_full a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        2 * C_zw * (1 + K3) * B * L := by
    intro a ha1
    obtain ⟨hM1, hMr⟩ := hMfull_ratio a
    calc ∑ zw ∈ winSet (M_full a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)
        ≤ C_zw * B * (1 + (M_full a ^ (1 / 3 : ℝ) / ((2 ^ a : ℕ) : ℝ)) *
            (1 + Real.log (2 * B / 1))) :=
          hwin_eval a (M_full a) 1 (2 * B) ha1 hM1 le_rfl (by linarith)
      _ ≤ C_zw * B * (1 + K3 * (2 * L)) := by
          rw [hMr]
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1_log2B hK3_nn)) (by positivity)
      _ ≤ 2 * C_zw * (1 + K3) * B * L := by
          have : 1 + K3 * (2 * L) ≤ 2 * (1 + K3) * L := by
            have : (1 : ℝ) ≤ 2 * L := by linarith
            linarith
          calc C_zw * B * (1 + K3 * (2 * L))
              ≤ C_zw * B * (2 * (1 + K3) * L) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = 2 * C_zw * (1 + K3) * B * L := by ring
  have hB2_lo :
      (∑ a ∈ A_lo, ∑ zw ∈ winSet (M_full a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        5000 * C_zw * (1 + K3) * B * L * LL := by
    calc ∑ a ∈ A_lo, ∑ zw ∈ winSet (M_full a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)
        ≤ ∑ _a ∈ A_lo, 2 * C_zw * (1 + K3) * B * L :=
          Finset.sum_le_sum fun a ha => hfull_1_2B a (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      _ = ((#A_lo : ℕ) : ℝ) * (2 * C_zw * (1 + K3) * B * L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2500 * LL) * (2 * C_zw * (1 + K3) * B * L) :=
          mul_le_mul_of_nonneg_right hAlo_card (by positivity)
      _ = 5000 * C_zw * (1 + K3) * B * L * LL := by ring
  have hB3_hi :
      (∑ a ∈ A_hi, ∑ zw ∈ winSet (M_full a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        5000 * C_zw * (1 + K3) * B * L * LL := by
    calc ∑ a ∈ A_hi, ∑ zw ∈ winSet (M_full a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)
        ≤ ∑ _a ∈ A_hi, 2 * C_zw * (1 + K3) * B * L :=
          Finset.sum_le_sum fun a ha => hfull_1_2B a (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      _ = ((#A_hi : ℕ) : ℝ) * (2 * C_zw * (1 + K3) * B * L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2500 * LL) * (2 * C_zw * (1 + K3) * B * L) :=
          mul_le_mul_of_nonneg_right hAhi_card (by positivity)
      _ = 5000 * C_zw * (1 + K3) * B * L * LL := by ring
  -- Bound 4: Cusp boxes `≤ 20 * C_zw * B * L * LL`
  have hB4_cusp :
      (∑ a ∈ A_all, ∑ zw ∈ winSet (M_cusp a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        20 * C_zw * (1 + K3) * B * L * LL := by
    have ha_c : ∀ a ∈ A_all,
        (∑ zw ∈ winSet (M_cusp a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
          C_zw * B * (2 + 2 * L * ((1 / 2 : ℝ) ^ a)) := by
      intro a ha
      obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
      have h2a_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
      have hMc_ratio : (M_cusp a) ^ (1 / 3 : ℝ) / ((2 ^ a : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) ^ a + 3 * L ^ (-4 : ℝ) := by
        dsimp [M_cusp]
        rcases le_total 1 (16 * ((2 ^ a : ℕ) : ℝ) ^ 3 * L ^ (-12 : ℝ)) with hle | hle
        · rw [max_eq_right hle]
          have h16 : (16 * ((2 ^ a : ℕ) : ℝ) ^ 3 * L ^ (-12 : ℝ)) ^ (1 / 3 : ℝ) =
              (16 : ℝ) ^ (1 / 3 : ℝ) * ((2 ^ a : ℕ) : ℝ) * L ^ (-4 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_natCast ((2 ^ a : ℕ) : ℝ) 3, ← Real.rpow_mul h2a_pos.le,
              ← Real.rpow_mul hL_pos.le]
            norm_num
          rw [h16]
          have hdiv : ((16 : ℝ) ^ (1 / 3 : ℝ) * ((2 ^ a : ℕ) : ℝ) * L ^ (-4 : ℝ)) /
              ((2 ^ a : ℕ) : ℝ) = (16 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-4 : ℝ) := by
            field_simp [h2a_pos.ne']
          rw [hdiv]
          have h16_3 : (16 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
            have hle27 : (16 : ℝ) ^ (1 / 3 : ℝ) ≤ (27 : ℝ) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            have h27 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
              rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num,
                ← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
              norm_num
            linarith
          have hnn_2a : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
          have : (16 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-4 : ℝ) ≤ 3 * L ^ (-4 : ℝ) :=
            mul_le_mul_of_nonneg_right h16_3 (by positivity)
          linarith
        · rw [max_eq_left hle, Real.one_rpow]
          have h1 : 1 / ((2 ^ a : ℕ) : ℝ) = (1 / 2 : ℝ) ^ a := by
            rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow, one_div]
          rw [h1]
          linarith [show (0 : ℝ) ≤ 3 * L ^ (-4 : ℝ) by positivity]
      calc ∑ zw ∈ winSet (M_cusp a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)
          ≤ C_zw * B * (1 + ((M_cusp a) ^ (1 / 3 : ℝ) / ((2 ^ a : ℕ) : ℝ)) *
              (1 + Real.log (2 * B / 1))) :=
            hwin_eval a (M_cusp a) 1 (2 * B) ha1 (le_max_left 1 _) le_rfl (by linarith)
        _ ≤ C_zw * B * (1 + ((1 / 2 : ℝ) ^ a + 3 * L ^ (-4 : ℝ)) * (2 * L)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul hMc_ratio h1_log2B
                (add_nonneg zero_le_one (Real.log_nonneg (by linarith))) (by positivity)))
              (by positivity)
        _ ≤ C_zw * B * (2 + 2 * L * ((1 / 2 : ℝ) ^ a)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h6L : 3 * L ^ (-4 : ℝ) * (2 * L) ≤ 1 := by
              have heq : 3 * L ^ (-4 : ℝ) * (2 * L) = 6 * L ^ (-3 : ℝ) := by
                rw [show 2 * L = 2 * L ^ (1 : ℝ) by rw [Real.rpow_one],
                  show 3 * L ^ (-4 : ℝ) * (2 * L ^ (1 : ℝ)) =
                    6 * (L ^ (-4 : ℝ) * L ^ (1 : ℝ)) by ring,
                  ← Real.rpow_add hL_pos]
                norm_num
              rw [heq]
              have h100_3 : L ^ (-3 : ℝ) ≤ (100 : ℝ) ^ (-3 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hL100 (by norm_num)
              have h100_val : (100 : ℝ) ^ (-3 : ℝ) ≤ 1 / 6 := by
                rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
                  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100), Real.rpow_natCast]
                norm_num
              calc 6 * L ^ (-3 : ℝ) ≤ 6 * (1 / 6 : ℝ) :=
                    mul_le_mul_of_nonneg_left (h100_3.trans h100_val) (by norm_num)
                _ = 1 := by norm_num
            linarith
    have hhalf_sum : ∑ a ∈ A_all, (1 / 2 : ℝ) ^ a ≤ 2 := by
      have hsub : A_all ⊆ Finset.range (a_top + 1) := fun a ha =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ha).2)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a_top + 1) := by positivity
      have hdiv2 : ((1 / 2 : ℝ) ^ (a_top + 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (a_top + 1) := by ring
      rw [hdiv2]; linarith
    calc ∑ a ∈ A_all, ∑ zw ∈ winSet (M_cusp a) 1 (2 * B) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)
        ≤ ∑ a ∈ A_all, C_zw * B * (2 + 2 * L * ((1 / 2 : ℝ) ^ a)) :=
          Finset.sum_le_sum ha_c
      _ = C_zw * B * (((#A_all : ℕ) : ℝ) * 2 + 2 * L * ∑ a ∈ A_all, (1 / 2 : ℝ) ^ a) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ ≤ C_zw * B * ((2 * L) * 2 + 2 * L * 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hIcc_top_card (by norm_num))
              (mul_le_mul_of_nonneg_left hhalf_sum (by positivity))) (by positivity)
      _ = 8 * C_zw * B * L * 1 := by ring
      _ ≤ 20 * C_zw * (1 + K3) * B * L * LL := by
          calc 8 * C_zw * B * L * 1
              ≤ 8 * C_zw * B * L * LL :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ ≤ 20 * C_zw * (1 + K3) * B * L * LL := by
                have h1 : 8 * C_zw ≤ 20 * C_zw * (1 + K3) := by
                  calc 8 * C_zw ≤ 20 * C_zw * 1 := by linarith
                    _ ≤ 20 * C_zw * (1 + K3) :=
                        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK3_nn) (by positivity)
                calc 8 * C_zw * B * L * LL = (8 * C_zw) * (B * L * LL) := by ring
                  _ ≤ (20 * C_zw * (1 + K3)) * (B * L * LL) :=
                      mul_le_mul_of_nonneg_right h1 (by positivity)
                  _ = 20 * C_zw * (1 + K3) * B * L * LL := by ring
  -- Helper bounding a poly-log window `W_hi / W_lo ≤ L ^ E` (`E ≤ 1600`) across `A_all`
  have hpoly_win_sum : ∀ (W_lo W_hi : ℕ → ℝ),
      (∀ a ∈ A_all, 1 ≤ W_lo a ∧ W_lo a ≤ W_hi a ∧ W_hi a / W_lo a ≤ L ^ 1600) →
      (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a) (W_lo a) (W_hi a) a,
        ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        4000 * C_zw * (1 + K3) * B * L * LL := by
    intro W_lo W_hi hW
    have ha_w : ∀ a ∈ A_all,
        (∑ zw ∈ winSet (M_full a) (W_lo a) (W_hi a) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
          2000 * C_zw * (1 + K3) * B * LL := by
      intro a ha
      obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hM1, hMr⟩ := hMfull_ratio a
      obtain ⟨hW1, hW2, hW3⟩ := hW a ha
      have hlog_le : 1 + Real.log (W_hi a / W_lo a) ≤ 1601 * LL := by
        have hl : Real.log (W_hi a / W_lo a) ≤ Real.log (L ^ 1600) :=
          Real.log_le_log (div_pos (zero_lt_one.trans_le (hW1.trans hW2))
            (zero_lt_one.trans_le hW1)) hW3
        rw [Real.log_pow] at hl
        push_cast at hl; linarith
      calc ∑ zw ∈ winSet (M_full a) (W_lo a) (W_hi a) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)
          ≤ C_zw * B * (1 + ((M_full a) ^ (1 / 3 : ℝ) / ((2 ^ a : ℕ) : ℝ)) *
              (1 + Real.log (W_hi a / W_lo a))) :=
            hwin_eval a (M_full a) (W_lo a) (W_hi a) ha1 hM1 hW1 hW2
        _ ≤ C_zw * B * (1 + K3 * (1601 * LL)) := by
            rw [hMr]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le hK3_nn)) (by positivity)
        _ ≤ 2000 * C_zw * (1 + K3) * B * LL := by
            have : 1 + K3 * (1601 * LL) ≤ 2000 * (1 + K3) * LL := by
              have : (1 : ℝ) ≤ 2000 * LL := by linarith
              have : 1601 * K3 * LL ≤ 2000 * K3 * LL :=
                mul_le_mul_of_nonneg_right (by linarith) hLL_pos.le
              linarith
            calc C_zw * B * (1 + K3 * (1601 * LL))
                ≤ C_zw * B * (2000 * (1 + K3) * LL) :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = 2000 * C_zw * (1 + K3) * B * LL := by ring
    calc ∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a) (W_lo a) (W_hi a) a,
          ((#(fib zw.1 zw.2) : ℕ) : ℝ)
        ≤ ∑ _a ∈ A_all, 2000 * C_zw * (1 + K3) * B * LL := Finset.sum_le_sum ha_w
      _ = ((#A_all : ℕ) : ℝ) * (2000 * C_zw * (1 + K3) * B * LL) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * (2000 * C_zw * (1 + K3) * B * LL) :=
          mul_le_mul_of_nonneg_right hIcc_top_card (by positivity)
      _ = 4000 * C_zw * (1 + K3) * B * L * LL := by ring
  -- Bounds 5–8 via `hpoly_win_sum`
  have hB5 :
      (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a) 1 (L ^ 240) a, ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        4000 * C_zw * (1 + K3) * B * L * LL := by
    refine hpoly_win_sum (fun _ => 1) (fun _ => L ^ 240) fun a _ =>
      ⟨le_rfl, one_le_pow₀ (by linarith), ?_⟩
    rw [div_one]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hB6 :
      (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a)
          (max 1 (L ^ (-60 : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4 / B))
          (max 1 (L ^ 380 * ((2 ^ a : ℕ) : ℝ) ^ 4 / B)) a,
        ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        4000 * C_zw * (1 + K3) * B * L * LL := by
    refine hpoly_win_sum
      (fun a => max 1 (L ^ (-60 : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4 / B))
      (fun a => max 1 (L ^ 380 * ((2 ^ a : ℕ) : ℝ) ^ 4 / B)) fun a _ => ?_
    have hrw1 : ∀ u : ℝ, u * ((2 ^ a : ℕ) : ℝ) ^ 4 / B = u * (((2 ^ a : ℕ) : ℝ) ^ 4 / B) :=
      fun _ => mul_div_assoc _ _ _
    rw [hrw1, hrw1]
    have hvu : L ^ (-60 : ℝ) ≤ L ^ 380 := by
      calc L ^ (-60 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        _ ≤ L ^ 380 := one_le_pow₀ (by linarith)
    obtain ⟨h1, h2, h3⟩ := max_one_mul_ratio_le (L ^ 380) (L ^ (-60 : ℝ))
      (((2 ^ a : ℕ) : ℝ) ^ 4 / B) (by positivity) hvu (by positivity)
    refine ⟨h1, h2, h3.trans ?_⟩
    have hdiv : L ^ 380 / L ^ (-60 : ℝ) = L ^ 440 := by
      rw [show (-60 : ℝ) = -((60 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
        Real.rpow_natCast, div_inv_eq_mul, ← pow_add]
    rw [hdiv]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hB7 :
      (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a)
          (max 1 (((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ) / L ^ 780))
          (max 1 (((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ) * L ^ 820)) a,
        ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        4000 * C_zw * (1 + K3) * B * L * LL := by
    refine hpoly_win_sum
      (fun a => max 1 (((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ) / L ^ 780))
      (fun a => max 1 (((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ) * L ^ 820)) fun a _ => ?_
    set X := ((2 ^ a : ℕ) : ℝ) ^ (3 / 2 : ℝ)
    have hX_nn : 0 ≤ X := Real.rpow_nonneg (by positivity) _
    have hr1 : X / L ^ 780 = (L ^ 780)⁻¹ * X := by rw [div_eq_inv_mul]
    have hr2 : X * L ^ 820 = L ^ 820 * X := mul_comm _ _
    rw [hr1, hr2]
    have hvu : (L ^ 780)⁻¹ ≤ L ^ 820 :=
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))).trans (one_le_pow₀ (by linarith))
    obtain ⟨h1, h2, h3⟩ := max_one_mul_ratio_le (L ^ 820) (L ^ 780)⁻¹ X
      (by positivity) hvu hX_nn
    refine ⟨h1, h2, h3.trans ?_⟩
    rw [div_inv_eq_mul, ← pow_add]
  have hB8 :
      (∑ a ∈ A_all, ∑ zw ∈ winSet (M_full a)
          (max 1 (2 * B / L ^ 320)) (2 * B) a,
        ((#(fib zw.1 zw.2) : ℕ) : ℝ)) ≤
        4000 * C_zw * (1 + K3) * B * L * LL := by
    refine hpoly_win_sum
      (fun _ => max 1 (2 * B / L ^ 320))
      (fun _ => 2 * B) fun a _ => ?_
    have hlo_rw : max 1 (2 * B / L ^ 320) = max 1 ((L ^ 320)⁻¹ * (2 * B)) := by
      rw [div_eq_inv_mul]
    rw [hlo_rw]
    have h1 : 1 ≤ max 1 ((L ^ 320)⁻¹ * (2 * B)) := le_max_left 1 _
    have h2 : max 1 ((L ^ 320)⁻¹ * (2 * B)) ≤ 2 * B :=
      max_le (by linarith) (by
        calc (L ^ 320)⁻¹ * (2 * B) ≤ 1 * (2 * B) :=
              mul_le_mul_of_nonneg_right
                (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) (by positivity)
          _ = 2 * B := one_mul _)
    have h3 : 2 * B / max 1 ((L ^ 320)⁻¹ * (2 * B)) ≤ L ^ 1600 := by
      calc 2 * B / max 1 ((L ^ 320)⁻¹ * (2 * B))
          ≤ 2 * B / ((L ^ 320)⁻¹ * (2 * B)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right 1 _)
        _ = L ^ 320 := by
            have hB2_ne : 2 * B ≠ 0 := by positivity
            field_simp [hB2_ne, hL_pos.ne']
        _ ≤ L ^ 1600 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact ⟨h1, h2, h3⟩
  -- Combine all bounds!
  have h5000_sum :
      5000 + 5000 + 20 + 4000 + 4000 + 4000 + 4000 ≤ (2 ^ 18 : ℝ) := by norm_num
  have hD_ge2_tot :
      ((#D_ge2 : ℕ) : ℝ) ≤
        C_sl * (C_geom + 12) * B +
          2 ^ 18 * C_zw * (1 + K3) * B * L * LL := by
    have h8 := hD_ge2_le.trans
      (add_le_add
        (add_le_add
          (add_le_add
            (add_le_add
              (add_le_add
                (add_le_add (add_le_add hB1_sl hB2_lo) hB3_hi) hB4_cusp) hB5) hB6) hB7) hB8)
    refine h8.trans ?_
    have hmul_le :
        (5000 + 5000 + 20 + 4000 + 4000 + 4000 + 4000) * (C_zw * (1 + K3) * B * L * LL) ≤
          2 ^ 18 * C_zw * (1 + K3) * B * L * LL := by
      have := mul_le_mul_of_nonneg_right h5000_sum
        (show 0 ≤ C_zw * (1 + K3) * B * L * LL by positivity)
      linarith
    linarith
  calc |((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B|
      ≤ ((#D : ℕ) : ℝ) + C_nhc * B := hdiff_split
    _ ≤ (((#D_sm : ℕ) : ℝ) + ((#D_ge2 : ℕ) : ℝ)) + C_nhc * B := add_le_add hD_split le_rfl
    _ ≤ (64 * C_sm * B + (C_sl * (C_geom + 12) * B +
          2 ^ 18 * C_zw * (1 + K3) * B * L * LL)) + C_nhc * B :=
        add_le_add (add_le_add hD_sm_le hD_ge2_tot) le_rfl
    _ = (C_nhc + 64 * C_sm + C_sl * (C_geom + 12)) * B +
          2 ^ 18 * C_zw * (1 + K3) * (B * L * LL) := by ring
    _ ≤ (C_nhc + 64 * C_sm + C_sl * (C_geom + 12)) * (B * L * LL) +
          2 ^ 18 * C_zw * (1 + K3) * (B * L * LL) :=
        add_le_add (mul_le_mul_of_nonneg_left hBLL_ge_B (by positivity)) le_rfl
    _ = C_shave * B * L * LL := by dsimp [C_shave, K3]; ring

/-! ### Section 3A: Quantitative Regularity of `chamberKernelSlice` Across Good Boxes -/

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h1 : max a₁ b₁ - max a₂ b₂ ≤ |a₁ - a₂| + |b₁ - b₂| := by
    have ha : a₁ ≤ max a₂ b₂ + |a₁ - a₂| := by
      have : a₁ - a₂ ≤ |a₁ - a₂| := le_abs_self _
      linarith [le_max_left a₂ b₂]
    have hb : b₁ ≤ max a₂ b₂ + |b₁ - b₂| := by
      have : b₁ - b₂ ≤ |b₁ - b₂| := le_abs_self _
      linarith [le_max_right a₂ b₂]
    have hm : max a₁ b₁ ≤ max a₂ b₂ + |a₁ - a₂| + |b₁ - b₂| :=
      max_le (by linarith [abs_nonneg (b₁ - b₂)]) (by linarith [abs_nonneg (a₁ - a₂)])
    linarith
  have h2 : max a₂ b₂ - max a₁ b₁ ≤ |a₁ - a₂| + |b₁ - b₂| := by
    have ha : a₂ ≤ max a₁ b₁ + |a₁ - a₂| := by
      have : a₂ - a₁ ≤ |a₁ - a₂| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [le_max_left a₁ b₁]
    have hb : b₂ ≤ max a₁ b₁ + |b₁ - b₂| := by
      have : b₂ - b₁ ≤ |b₁ - b₂| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [le_max_right a₁ b₁]
    have hm : max a₂ b₂ ≤ max a₁ b₁ + |a₁ - a₂| + |b₁ - b₂| :=
      max_le (by linarith [abs_nonneg (b₁ - b₂)]) (by linarith [abs_nonneg (a₁ - a₂)])
    linarith
  rw [abs_le]; constructor <;> linarith

private lemma abs_pairDenom_affine_sub_le (c : CubicCoeffs) {x₁ y₁ x₂ y₂ M : ℝ}
    (hM : 1 ≤ M) (hx₁ : |x₁| ≤ M) (hy₁ : |y₁| ≤ M) (hx₂ : |x₂| ≤ M) (hy₂ : |y₂| ≤ M) :
    |pairDenom c (x₁, 1) (y₁, 1) - pairDenom c (x₂, 1) (y₂, 1)| ≤
      32 * coeffSum c * M ^ 3 * (|x₁ - x₂| + |y₁ - y₂|) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hK1 : 1 ≤ coeffSum c := one_le_coeffSum c
  have hK_pos : 0 < coeffSum c := coeffSum_pos c
  have hM2_ge1 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM_le_M2 : M ≤ M ^ 2 := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * M := mul_le_mul_of_nonneg_left hM hM_pos.le
      _ = M ^ 2 := (sq M).symm
  have hM2_le_M3 : M ^ 2 ≤ M ^ 3 := by
    calc M ^ 2 = M ^ 2 * 1 := (mul_one _).symm
      _ ≤ M ^ 2 * M := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = M ^ 3 := by ring
  let A (x y : ℝ) : ℝ := |y - x| * max |x| 1
  let Q (x y : ℝ) : ℝ :=
    y * x ^ 2 + ((c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x * 1 + (c.a3 : ℝ) * 1 ^ 2)
  let F (x y : ℝ) : ℝ := max (A x y) |Q x y|
  let G (y : ℝ) : ℝ := max |y| 1
  have hpd : ∀ x y : ℝ, pairDenom c (x, 1) (y, 1) = F x y * G y := by
    intro x y; unfold pairDenom; simp [F, A, Q, G]
  rw [hpd x₁ y₁, hpd x₂ y₂]
  have hG_le : ∀ {y : ℝ}, |y| ≤ M → 0 ≤ G y ∧ G y ≤ M := fun hy =>
    ⟨le_trans zero_le_one (le_max_right _ _), max_le hy hM⟩
  have hG_diff : |G y₁ - G y₂| ≤ |y₁ - y₂| := by
    have h1 := abs_max_sub_max_le |y₁| 1 |y₂| 1
    rw [sub_self, abs_zero, add_zero] at h1
    exact h1.trans (abs_abs_sub_abs_le y₁ y₂)
  have hA_le : ∀ {x y : ℝ}, |x| ≤ M → |y| ≤ M → A x y ≤ 2 * coeffSum c * M ^ 3 := by
    intro x y hx hy
    have h1 : |y - x| ≤ 2 * M := by
      calc |y - x| ≤ |y| + |x| := abs_sub _ _
        _ ≤ M + M := add_le_add hy hx
        _ = 2 * M := by ring
    calc A x y ≤ (2 * M) * M :=
          mul_le_mul h1 (max_le hx hM) (le_trans zero_le_one (le_max_right _ _)) (by positivity)
      _ = 2 * 1 * M ^ 2 := by ring
      _ ≤ 2 * coeffSum c * M ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK1 (by norm_num)) hM2_le_M3
            (by positivity) (by positivity)
  have hQ_le : ∀ {x y : ℝ}, |x| ≤ M → |y| ≤ M → |Q x y| ≤ 2 * coeffSum c * M ^ 3 := by
    intro x y hx hy
    have hx2 : |x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h1 : |y * x ^ 2| ≤ M ^ 3 := by
      rw [abs_mul, abs_pow]
      calc |y| * |x| ^ 2 ≤ M * M ^ 2 := mul_le_mul hy hx2 (by positivity) hM_pos.le
        _ = M ^ 3 := by ring
    have h2 : |(c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x * 1 + (c.a3 : ℝ) * 1 ^ 2| ≤
        coeffSum c * M ^ 3 := by
      calc |(c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x * 1 + (c.a3 : ℝ) * 1 ^ 2|
          ≤ |(c.a1 : ℝ) * x ^ 2| + |(c.a2 : ℝ) * x * 1| + |(c.a3 : ℝ) * 1 ^ 2| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |(c.a1 : ℝ)| * |x| ^ 2 + |(c.a2 : ℝ)| * |x| + |(c.a3 : ℝ)| := by
            simp [abs_mul, abs_pow]
        _ ≤ |(c.a1 : ℝ)| * M ^ 3 + |(c.a2 : ℝ)| * M ^ 3 + |(c.a3 : ℝ)| * M ^ 3 :=
            add_le_add
              (add_le_add
                (mul_le_mul_of_nonneg_left (hx2.trans hM2_le_M3) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hx.trans (hM_le_M2.trans hM2_le_M3)) (abs_nonneg _)))
              (by
                calc |(c.a3 : ℝ)| = |(c.a3 : ℝ)| * 1 := (mul_one _).symm
                  _ ≤ |(c.a3 : ℝ)| * M ^ 3 :=
                      mul_le_mul_of_nonneg_left (hM2_ge1.trans hM2_le_M3) (abs_nonneg _))
        _ = (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * M ^ 3 := by ring
        _ ≤ coeffSum c * M ^ 3 :=
            mul_le_mul_of_nonneg_right (by unfold coeffSum; linarith) (by positivity)
    calc |Q x y| ≤ |y * x ^ 2| + |(c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x * 1 + (c.a3 : ℝ) * 1 ^ 2| :=
          abs_add_le _ _
      _ ≤ 1 * M ^ 3 + coeffSum c * M ^ 3 := by rw [one_mul]; exact add_le_add h1 h2
      _ ≤ coeffSum c * M ^ 3 + coeffSum c * M ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right hK1 (by positivity)) le_rfl
      _ = 2 * coeffSum c * M ^ 3 := by ring
  have hF_le : F x₂ y₂ ≤ 2 * coeffSum c * M ^ 3 := max_le (hA_le hx₂ hy₂) (hQ_le hx₂ hy₂)
  have hA_diff : |A x₁ y₁ - A x₂ y₂| ≤ 4 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) := by
    have hsplit : A x₁ y₁ - A x₂ y₂ =
        (|y₁ - x₁| - |y₂ - x₂|) * max |x₁| 1 + |y₂ - x₂| * (max |x₁| 1 - max |x₂| 1) := by
      dsimp [A]; ring
    have hd1 : |(|y₁ - x₁| - |y₂ - x₂|)| ≤ |x₁ - x₂| + |y₁ - y₂| := by
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [show (y₁ - x₁) - (y₂ - x₂) = (y₁ - y₂) + (x₂ - x₁) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm x₂ x₁]; linarith
    have hd2 : |max |x₁| 1 - max |x₂| 1| ≤ |x₁ - x₂| := by
      have hm := abs_max_sub_max_le |x₁| 1 |x₂| 1
      rw [sub_self, abs_zero, add_zero] at hm
      exact hm.trans (abs_abs_sub_abs_le x₁ x₂)
    have hyx2 : |y₂ - x₂| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
    rw [hsplit]
    calc |(|y₁ - x₁| - |y₂ - x₂|) * max |x₁| 1 + |y₂ - x₂| * (max |x₁| 1 - max |x₂| 1)|
        ≤ |(|y₁ - x₁| - |y₂ - x₂|) * max |x₁| 1| + |(|y₂ - x₂| * (max |x₁| 1 - max |x₂| 1))| :=
          abs_add_le _ _
      _ = |(|y₁ - x₁| - |y₂ - x₂|)| * max |x₁| 1 + |y₂ - x₂| * |max |x₁| 1 - max |x₂| 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (le_trans zero_le_one (le_max_right |x₁| 1)), abs_abs]
      _ ≤ (|x₁ - x₂| + |y₁ - y₂|) * M + (2 * M) * |x₁ - x₂| :=
          add_le_add
            (mul_le_mul hd1 (max_le hx₁ hM) (by positivity) (by positivity))
            (mul_le_mul hyx2 hd2 (abs_nonneg _) (by positivity))
      _ ≤ 4 * 1 * M * (|x₁ - x₂| + |y₁ - y₂|) := by
          have : 0 ≤ M * |y₁ - y₂| := mul_nonneg hM_pos.le (abs_nonneg _)
          have : 0 ≤ M * |x₁ - x₂| := mul_nonneg hM_pos.le (abs_nonneg _)
          linarith
      _ ≤ 4 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hK1 (by norm_num)) hM_le_M2
              hM_pos.le (by positivity))
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hQ_diff : |Q x₁ y₁ - Q x₂ y₂| ≤ 6 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) := by
    have hsplit : Q x₁ y₁ - Q x₂ y₂ =
        (y₁ - y₂) * x₁ ^ 2 +
          (x₁ - x₂) * (y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ)) := by
      dsimp [Q]; ring
    have hx1_sq : |x₁ ^ 2| ≤ coeffSum c * M ^ 2 := by
      rw [abs_pow]
      calc |x₁| ^ 2 = 1 * |x₁| ^ 2 := (one_mul _).symm
        _ ≤ coeffSum c * M ^ 2 :=
            mul_le_mul hK1 (pow_le_pow_left₀ (abs_nonneg _) hx₁ 2) (by positivity) hK_pos.le
    have hcoef2 : |y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ)| ≤
        5 * coeffSum c * M ^ 2 := by
      have hxx : |x₁ + x₂| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
      have ha1 : |(c.a1 : ℝ)| ≤ coeffSum c := by
        unfold coeffSum; linarith [abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
      have ha2 : |(c.a2 : ℝ)| ≤ coeffSum c := by
        unfold coeffSum; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a3 : ℝ)]
      calc |y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ)|
          ≤ |y₂ * (x₁ + x₂)| + |(c.a1 : ℝ) * (x₁ + x₂)| + |(c.a2 : ℝ)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |y₂| * |x₁ + x₂| + |(c.a1 : ℝ)| * |x₁ + x₂| + |(c.a2 : ℝ)| := by
            simp [abs_mul]
        _ ≤ M * (2 * M) + coeffSum c * (2 * M) + coeffSum c :=
            add_le_add
              (add_le_add
                (mul_le_mul hy₂ hxx (abs_nonneg _) hM_pos.le)
                (mul_le_mul ha1 hxx (abs_nonneg _) hK_pos.le))
              ha2
        _ ≤ 2 * coeffSum c * M ^ 2 + 2 * coeffSum c * M ^ 2 + coeffSum c * M ^ 2 := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · calc M * (2 * M) = 2 * 1 * M ^ 2 := by ring
                _ ≤ 2 * coeffSum c * M ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1 (by norm_num))
                      (by positivity)
            · calc coeffSum c * (2 * M) = 2 * coeffSum c * M := by ring
                _ ≤ 2 * coeffSum c * M ^ 2 :=
                    mul_le_mul_of_nonneg_left hM_le_M2 (by positivity)
            · calc coeffSum c = coeffSum c * 1 := (mul_one _).symm
                _ ≤ coeffSum c * M ^ 2 := mul_le_mul_of_nonneg_left hM2_ge1 hK_pos.le
        _ = 5 * coeffSum c * M ^ 2 := by ring
    rw [hsplit]
    calc |(y₁ - y₂) * x₁ ^ 2 +
            (x₁ - x₂) * (y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ))|
        ≤ |(y₁ - y₂) * x₁ ^ 2| +
            |(x₁ - x₂) * (y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ))| :=
          abs_add_le _ _
      _ = |y₁ - y₂| * |x₁ ^ 2| +
            |x₁ - x₂| * |y₂ * (x₁ + x₂) + (c.a1 : ℝ) * (x₁ + x₂) + (c.a2 : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |y₁ - y₂| * (coeffSum c * M ^ 2) + |x₁ - x₂| * (5 * coeffSum c * M ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hx1_sq (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hcoef2 (abs_nonneg _))
      _ ≤ 6 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) := by
          have : 0 ≤ coeffSum c * M ^ 2 * |y₁ - y₂| := by positivity
          have : 0 ≤ coeffSum c * M ^ 2 * |x₁ - x₂| := by positivity
          linarith
  have hF_diff : |F x₁ y₁ - F x₂ y₂| ≤ 10 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|) := by
    have hm := abs_max_sub_max_le (A x₁ y₁) |Q x₁ y₁| (A x₂ y₂) |Q x₂ y₂|
    have hqa : |(|Q x₁ y₁| - |Q x₂ y₂|)| ≤ |Q x₁ y₁ - Q x₂ y₂| := abs_abs_sub_abs_le _ _
    linarith
  have hFG_split : F x₁ y₁ * G y₁ - F x₂ y₂ * G y₂ =
      (F x₁ y₁ - F x₂ y₂) * G y₁ + F x₂ y₂ * (G y₁ - G y₂) := by ring
  rw [hFG_split]
  have hF2_nn : 0 ≤ F x₂ y₂ := le_max_of_le_right (abs_nonneg _)
  calc |(F x₁ y₁ - F x₂ y₂) * G y₁ + F x₂ y₂ * (G y₁ - G y₂)|
      ≤ |(F x₁ y₁ - F x₂ y₂) * G y₁| + |F x₂ y₂ * (G y₁ - G y₂)| := abs_add_le _ _
    _ = |F x₁ y₁ - F x₂ y₂| * G y₁ + F x₂ y₂ * |G y₁ - G y₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hG_le hy₁).1, abs_of_nonneg hF2_nn]
    _ ≤ (10 * coeffSum c * M ^ 2 * (|x₁ - x₂| + |y₁ - y₂|)) * M +
          (2 * coeffSum c * M ^ 3) * |y₁ - y₂| :=
        add_le_add
          (mul_le_mul hF_diff (hG_le hy₁).2 (hG_le hy₁).1 (by positivity))
          (mul_le_mul hF_le hG_diff (abs_nonneg _) (by positivity))
    _ ≤ 32 * coeffSum c * M ^ 3 * (|x₁ - x₂| + |y₁ - y₂|) := by
        have : 0 ≤ coeffSum c * M ^ 3 * |x₁ - x₂| := by positivity
        have : 0 ≤ coeffSum c * M ^ 3 * |y₁ - y₂| := by positivity
        linarith

private lemma integrable_max_abs_one_inv_sq :
    Integrable (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) := by
  have hcont : Continuous (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) :=
    Continuous.rpow_const ((continuous_abs).max continuous_const)
      (fun _ => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))
  have hIcc : IntegrableOn (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) (Set.Icc (-1 : ℝ) 1) :=
    hcont.integrableOn_Icc
  have hIoi : IntegrableOn (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
      (fun u' hu' => ?_) measurableSet_Ioi
    have h1 : 1 ≤ |u'| := le_trans (le_of_lt hu') (le_abs_self _)
    rw [max_eq_left h1, abs_of_pos (zero_lt_one.trans hu')]
  have hIio : IntegrableOn (fun u' : ℝ => (max |u'| 1) ^ (-2 : ℝ)) (Set.Iio (-1 : ℝ)) := by
    have hneg : IntegrableOn (fun t : ℝ => (-t) ^ (-2 : ℝ)) (Set.Iio (-1 : ℝ)) := by
      have himg : (- ·) '' (Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      rw [← himg]
      refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
        (fun t : ℝ => (-t) ^ (-2 : ℝ))).mpr ?_
      simpa using integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine hneg.congr_fun (fun t ht => ?_) measurableSet_Iio
    have ht1 : t < -1 := ht
    rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
  have huniv : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 : Set ℝ) = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

/-- Quantitative variation of `chamberKernelSlice ch c` between `u = (z.1 : ℝ) / (z.2 : ℝ)` and
`u₀ = boxSlope B q` on any good box `q ∈ goodBoxes c B` (`z ∈ boxFinset B q`, `B ≥ B0Base c`):
`|chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ)) - chamberKernelSlice ch c (boxSlope B q)| ≤ 8 * (log B)^(-45)`. -/
theorem abs_chamberKernelSlice_sub_le (ch : Bool) {c : CubicCoeffs} {B : ℝ}
    (hB : B0Base c ≤ B) {q : GridBox} (hq : q ∈ goodBoxes c B)
    {z : ℤ × ℤ} (hz : z ∈ boxFinset B q) :
    |chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ)) - chamberKernelSlice ch c (boxSlope B q)| ≤
      8 * (Real.log B) ^ (-45 : ℝ) := by
  obtain ⟨hL100, hcoeff, _⟩ := log_ge_of_B0Base hB
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨_, _, _, ⟨hsl_diff, hu_le⟩, ⟨hfu_lo, _⟩, _, _, _⟩ :=
    goodBox_point_invariants hB hq hz
  obtain ⟨_, hu0_le1, hfu0_lo1⟩ := Finset.mem_filter.mp hq
  set u : ℝ := (z.1 : ℝ) / (z.2 : ℝ)
  set u₀ : ℝ := boxSlope B q
  have hu0_le : |u₀| ≤ 2 * L ^ 13 := hu0_le1.trans (by
    have : (0 : ℝ) ≤ L ^ 13 := by positivity
    linarith)
  have hfu0_lo : (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c u₀ 1| :=
    (by
      have : (0 : ℝ) ≤ L ^ (-12 : ℝ) := by positivity
      linarith : (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ L ^ (-12 : ℝ)).trans hfu0_lo1
  have hclb_pos : 0 < coeffBoundLb c := coeffBoundLb_pos c
  have hcs_pos : 0 < coeffSum c := coeffSum_pos c
  have h4clb_le : 4 * coeffBoundLb c ≤ L := by linarith
  have h64cs_le : 64 * coeffSum c ≤ 4 * L := by linarith
  set R : ℝ := L ^ 71
  have hR_ge1 : 1 ≤ R := one_le_pow₀ hL1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have h2L13_le_R : 2 * L ^ 13 ≤ R := by
    have h2 : (2 : ℝ) ≤ L ^ 58 := by
      calc (2 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
        _ ≤ L ^ 58 := pow_le_pow_right₀ hL1 (by norm_num)
    calc 2 * L ^ 13 ≤ L ^ 58 * L ^ 13 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = R := by dsimp [R]; ring
  -- Pointwise lower bound & inverse majorant for any `v` with `|v| ≤ 2 * L^13`, `(1/2) L^(-12) ≤ |f_c(v, 1)|`
  let kOf (v u' : ℝ) : ℝ := (chamberDenom ch c (v, 1) (u', 1))⁻¹
  have hk_slice : ∀ v : ℝ, chamberKernelSlice ch c v = ∫ u' : ℝ, kOf v u' := by
    intro v; cases ch <;> rfl
  have hk_bounds : ∀ {v : ℝ}, |v| ≤ 2 * L ^ 13 → (1 / 2 : ℝ) * L ^ (-12 : ℝ) ≤ |realCubic c v 1| →
      (∀ u' : ℝ, (L ^ 26)⁻¹ ≤ chamberDenom ch c (v, 1) (u', 1) ∧
        0 ≤ kOf v u' ∧ kOf v u' ≤ L ^ 26 * (max |u'| 1) ^ (-2 : ℝ)) ∧
      Integrable (kOf v) := by
    intro v hv_le hfv_lo
    have hmax_v : max |v| 1 ≤ 2 * L ^ 13 := max_le hv_le (by
      have : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ hL1
      linarith)
    have hpt : ∀ u' : ℝ, (L ^ 26)⁻¹ ≤ chamberDenom ch c (v, 1) (u', 1) ∧
        0 ≤ kOf v u' ∧ kOf v u' ≤ L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) := by
      intro u'
      have hU'1 : 1 ≤ max |u'| 1 := le_max_right _ _
      have hU'pos : 0 < max |u'| 1 := zero_lt_one.trans_le hU'1
      have hlb0 := norm_sq_mul_cubic_le_chamberDenom ch c (v, 1) (u', 1)
      dsimp only at hlb0
      rw [abs_one] at hlb0
      have h1 : (max |u'| 1) ^ 2 * ((1 / 2 : ℝ) * L ^ (-12 : ℝ)) ≤
          (4 * coeffBoundLb c * L ^ 13) * ((1 / 2 : ℝ) * chamberDenom ch c (v, 1) (u', 1)) := by
        have ha : (max |u'| 1) ^ 2 * ((1 / 2 : ℝ) * L ^ (-12 : ℝ)) ≤
            (max |u'| 1) ^ 2 * |realCubic c v 1| :=
          mul_le_mul_of_nonneg_left hfv_lo (by positivity)
        have hb : coeffBoundLb c * max |v| 1 * chamberDenom ch c (v, 1) (u', 1) ≤
            coeffBoundLb c * (2 * L ^ 13) * chamberDenom ch c (v, 1) (u', 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_v hclb_pos.le)
            (chamberDenom_nonneg ch c _ _)
        have hc_eq : coeffBoundLb c * (2 * L ^ 13) * chamberDenom ch c (v, 1) (u', 1) =
            (4 * coeffBoundLb c * L ^ 13) * ((1 / 2 : ℝ) * chamberDenom ch c (v, 1) (u', 1)) := by ring
        linarith
      have h2 : (max |u'| 1) ^ 2 * L ^ (-12 : ℝ) ≤ L ^ 14 * chamberDenom ch c (v, 1) (u', 1) := by
        have h4L : (4 * coeffBoundLb c * L ^ 13) ≤ L ^ 14 := by
          calc 4 * coeffBoundLb c * L ^ 13 ≤ L * L ^ 13 :=
                mul_le_mul_of_nonneg_right h4clb_le (by positivity)
            _ = L ^ 14 := by ring
        have hd_nn : 0 ≤ (1 / 2 : ℝ) * chamberDenom ch c (v, 1) (u', 1) :=
          mul_nonneg (by norm_num) (chamberDenom_nonneg ch c _ _)
        have hstep := h1.trans (mul_le_mul_of_nonneg_right h4L hd_nn)
        linarith
      have h3 : (max |u'| 1) ^ 2 / L ^ 26 ≤ chamberDenom ch c (v, 1) (u', 1) := by
        rw [div_le_iff₀ (pow_pos hL_pos 26)]
        calc (max |u'| 1) ^ 2
            = ((max |u'| 1) ^ 2 * L ^ (-12 : ℝ)) * L ^ 12 := by
              rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
                Real.rpow_natCast]
              field_simp [hL_pos.ne']
          _ ≤ (L ^ 14 * chamberDenom ch c (v, 1) (u', 1)) * L ^ 12 :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = chamberDenom ch c (v, 1) (u', 1) * L ^ 26 := by ring
      have hD_lb : (L ^ 26)⁻¹ ≤ chamberDenom ch c (v, 1) (u', 1) := by
        calc (L ^ 26)⁻¹ = 1 / L ^ 26 := (one_div _).symm
          _ ≤ (max |u'| 1) ^ 2 / L ^ 26 :=
              div_le_div_of_nonneg_right (one_le_pow₀ hU'1) (by positivity)
          _ ≤ chamberDenom ch c (v, 1) (u', 1) := h3
      have hkinv : kOf v u' ≤ L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) := by
        dsimp [kOf]
        have hinv := inv_anti₀ (by positivity : 0 < (max |u'| 1) ^ 2 / L ^ 26) h3
        rw [inv_div] at hinv
        have hrp : ((max |u'| 1) ^ 2)⁻¹ = (max |u'| 1) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hU'pos.le,
            Real.rpow_natCast]
        rwa [div_eq_mul_inv, hrp] at hinv
      exact ⟨hD_lb, inv_nonneg.mpr (chamberDenom_nonneg ch c _ _), hkinv⟩
    have hint : Integrable (kOf v) := by
      have hmeas : AEStronglyMeasurable (kOf v) volume := by
        dsimp [kOf]; cases ch <;>
          exact (show Continuous _ by unfold chamberDenom pairDenom; fun_prop).measurable.inv.aestronglyMeasurable
      exact (integrable_max_abs_one_inv_sq.const_mul (L ^ 26)).mono' hmeas
        (Filter.Eventually.of_forall fun u' => by
          rw [Real.norm_of_nonneg (hpt u').2.1]; exact (hpt u').2.2)
    exact ⟨hpt, hint⟩
  obtain ⟨hpt_u, hint_u⟩ := hk_bounds hu_le hfu_lo
  obtain ⟨hpt_0, hint_0⟩ := hk_bounds hu0_le hfu0_lo
  rw [hk_slice u, hk_slice u₀, ← integral_sub hint_u hint_0]
  have hint_diff : Integrable (fun u' : ℝ => |kOf u u' - kOf u₀ u'|) := (hint_u.sub hint_0).abs
  -- Split `ℝ = Iio (-R) ∪ Icc (-R) R ∪ Ioi R`
  have huniv : (Set.Iio (-R) ∪ Set.Icc (-R) R ∪ Set.Ioi R : Set ℝ) = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-R) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t R with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hd1 : Disjoint (Set.Iio (-R)) (Set.Icc (-R) R) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iio.mp h1, (Set.mem_Icc.mp h2).1]
  have hd2 : Disjoint (Set.Iio (-R) ∪ Set.Icc (-R) R) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun t h1 h2 => by
      rcases h1 with h | h
      · linarith [Set.mem_Iio.mp h, Set.mem_Ioi.mp h2]
      · linarith [(Set.mem_Icc.mp h).2, Set.mem_Ioi.mp h2]
  have habs_int : |∫ u' : ℝ, (kOf u u' - kOf u₀ u')| ≤ ∫ u' : ℝ, |kOf u u' - kOf u₀ u'| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u' : ℝ => kOf u u' - kOf u₀ u')
  refine habs_int.trans ?_
  rw [← setIntegral_univ, ← huniv,
    setIntegral_union hd2 measurableSet_Ioi hint_diff.integrableOn hint_diff.integrableOn,
    setIntegral_union hd1 measurableSet_Icc hint_diff.integrableOn hint_diff.integrableOn]
  -- Tail integral of `(max |t| 1)^(-2)` on `Ioi R` and `Iio (-R)` equals `R⁻¹`
  have htail_Ioi : (∫ t in Set.Ioi R, (max |t| 1) ^ (-2 : ℝ)) = R⁻¹ := by
    have heq_r : Set.EqOn (fun t : ℝ => (max |t| 1) ^ (-2 : ℝ))
        (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi R) := fun t ht => by
      have htR : R < t := ht
      dsimp only
      rw [abs_of_pos (hR_pos.trans htR), max_eq_left (hR_ge1.trans htR.le)]
    rw [setIntegral_congr_fun measurableSet_Ioi heq_r,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  have htail_Iio : (∫ t in Set.Iio (-R), (max |t| 1) ^ (-2 : ℝ)) = R⁻¹ := by
    have himg : (- ·) '' (Set.Ioi R) = Set.Iio (-R) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    simpa using htail_Ioi
  have hpt_tail : ∀ u' : ℝ, |kOf u u' - kOf u₀ u'| ≤
      2 * L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) := by
    intro u'
    calc |kOf u u' - kOf u₀ u'|
        ≤ |kOf u u'| + |kOf u₀ u'| := abs_sub _ _
      _ = kOf u u' + kOf u₀ u' := by
          rw [abs_of_nonneg (hpt_u u').2.1, abs_of_nonneg (hpt_0 u').2.1]
      _ ≤ L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) + L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) :=
          add_le_add (hpt_u u').2.2 (hpt_0 u').2.2
      _ = 2 * L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) := by ring
  have hIoi_bd : (∫ u' in Set.Ioi R, |kOf u u' - kOf u₀ u'|) ≤ 2 * L ^ (-45 : ℝ) := by
    calc (∫ u' in Set.Ioi R, |kOf u u' - kOf u₀ u'|)
        ≤ ∫ u' in Set.Ioi R, 2 * L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) :=
          setIntegral_mono_on hint_diff.integrableOn
            (integrable_max_abs_one_inv_sq.const_mul _).integrableOn measurableSet_Ioi
            (fun u' _ => hpt_tail u')
      _ = 2 * L ^ 26 * ∫ u' in Set.Ioi R, (max |u'| 1) ^ (-2 : ℝ) := integral_const_mul _ _
      _ = 2 * L ^ 26 * R⁻¹ := by rw [htail_Ioi]
      _ = 2 * L ^ (-45 : ℝ) := by
          dsimp [R]
          rw [show (-45 : ℝ) = -((45 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast]
          field_simp [hL_pos.ne']
  have hIio_bd : (∫ u' in Set.Iio (-R), |kOf u u' - kOf u₀ u'|) ≤ 2 * L ^ (-45 : ℝ) := by
    calc (∫ u' in Set.Iio (-R), |kOf u u' - kOf u₀ u'|)
        ≤ ∫ u' in Set.Iio (-R), 2 * L ^ 26 * (max |u'| 1) ^ (-2 : ℝ) :=
          setIntegral_mono_on hint_diff.integrableOn
            (integrable_max_abs_one_inv_sq.const_mul _).integrableOn measurableSet_Iio
            (fun u' _ => hpt_tail u')
      _ = 2 * L ^ 26 * ∫ u' in Set.Iio (-R), (max |u'| 1) ^ (-2 : ℝ) := integral_const_mul _ _
      _ = 2 * L ^ 26 * R⁻¹ := by rw [htail_Iio]
      _ = 2 * L ^ (-45 : ℝ) := by
          dsimp [R]
          rw [show (-45 : ℝ) = -((45 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast]
          field_simp [hL_pos.ne']
  -- Interior bound on `Icc (-R) R`
  have hIcc_bd : (∫ u' in Set.Icc (-R) R, |kOf u u' - kOf u₀ u'|) ≤ 4 * L ^ (-45 : ℝ) := by
    have hpt_mid : ∀ u' ∈ Set.Icc (-R) R,
        |kOf u u' - kOf u₀ u'| ≤ 32 * coeffSum c * R ^ 3 * L ^ 52 * L ^ (-385 : ℝ) := by
      intro u' hu'
      have hu'_abs : |u'| ≤ R := abs_le.mpr hu'
      have hu_R : |u| ≤ R := hu_le.trans h2L13_le_R
      have hu0_R : |u₀| ≤ R := hu0_le.trans h2L13_le_R
      set D₁ := chamberDenom ch c (u, 1) (u', 1)
      set D₂ := chamberDenom ch c (u₀, 1) (u', 1)
      have hD₁_lb : (L ^ 26)⁻¹ ≤ D₁ := (hpt_u u').1
      have hD₂_lb : (L ^ 26)⁻¹ ≤ D₂ := (hpt_0 u').1
      have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁_lb
      have hD₂_pos : 0 < D₂ := lt_of_lt_of_le (by positivity) hD₂_lb
      have hD_diff : |D₁ - D₂| ≤ 32 * coeffSum c * R ^ 3 * L ^ (-385 : ℝ) := by
        cases ch
        · dsimp [D₁, D₂, chamberDenom]
          have hpd := abs_pairDenom_affine_sub_le c hR_ge1 hu_R hu'_abs hu0_R hu'_abs
          rw [sub_self, abs_zero, add_zero] at hpd
          exact hpd.trans (mul_le_mul_of_nonneg_left hsl_diff (by positivity))
        · dsimp [D₁, D₂, chamberDenom]
          have hpd := abs_pairDenom_affine_sub_le c hR_ge1 hu'_abs hu_R hu'_abs hu0_R
          rw [sub_self, abs_zero, zero_add] at hpd
          exact hpd.trans (mul_le_mul_of_nonneg_left hsl_diff (by positivity))
      have hinv_diff : |D₁⁻¹ - D₂⁻¹| = |D₁ - D₂| / (D₁ * D₂) := by
        have h1 : D₁⁻¹ - D₂⁻¹ = (D₂ - D₁) / (D₁ * D₂) := by
          field_simp [hD₁_pos.ne', hD₂_pos.ne']
        rw [h1, abs_div, abs_sub_comm, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
      have hprod_lb : (L ^ 52)⁻¹ ≤ D₁ * D₂ := by
        calc (L ^ 52)⁻¹ = (L ^ 26)⁻¹ * (L ^ 26)⁻¹ := by
              rw [← mul_inv]; congr 1; ring
          _ ≤ D₁ * D₂ := mul_le_mul hD₁_lb hD₂_lb (by positivity) hD₁_pos.le
      dsimp [kOf]
      change |D₁⁻¹ - D₂⁻¹| ≤ _
      rw [hinv_diff]
      calc |D₁ - D₂| / (D₁ * D₂)
          ≤ (32 * coeffSum c * R ^ 3 * L ^ (-385 : ℝ)) / (L ^ 52)⁻¹ :=
            div_le_div₀ (by positivity) hD_diff (by positivity) hprod_lb
        _ = 32 * coeffSum c * R ^ 3 * L ^ 52 * L ^ (-385 : ℝ) := by
            rw [div_inv_eq_mul]; ring
    have hfin : volume (Set.Icc (-R) R) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    calc (∫ u' in Set.Icc (-R) R, |kOf u u' - kOf u₀ u'|)
        ≤ ∫ _ in Set.Icc (-R) R, (32 * coeffSum c * R ^ 3 * L ^ 52 * L ^ (-385 : ℝ)) :=
          setIntegral_mono_on hint_diff.integrableOn (integrableOn_const hfin)
            measurableSet_Icc hpt_mid
      _ = (2 * R) * (32 * coeffSum c * R ^ 3 * L ^ 52 * L ^ (-385 : ℝ)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          ring
      _ = (64 * coeffSum c) * R ^ 4 * L ^ 52 * L ^ (-385 : ℝ) := by ring
      _ ≤ (4 * L) * R ^ 4 * L ^ 52 * L ^ (-385 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h64cs_le (by positivity)) (by positivity))
            (by positivity)
      _ = 4 * L ^ (-48 : ℝ) := by
          dsimp [R]
          have hpow : (4 * L) * (L ^ 71) ^ 4 * L ^ 52 = 4 * L ^ (337 : ℕ) := by ring
          rw [hpow, mul_assoc, ← Real.rpow_natCast L 337, ← Real.rpow_add hL_pos]
          norm_num
      _ ≤ 4 * L ^ (-45 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by norm_num)
  linarith

/-! ### Section 3B: Double Möbius Inner Sieve and Reduction to `boxCenterSieveSum` -/

/-- Box-centered completed inner sieve sum over all good boxes `q ∈ goodBoxes c B`. -/
def boxCenterSieveSum (ch : Bool) (c : CubicCoeffs) (B : ℝ) : ℝ :=
  ∑ q ∈ goodBoxes c B,
    (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
      ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
        ∑ w₁ ∈ activeDivisors c B q z,
          innerSieveComplete w₁ ((evalCubic c z.1 z.2).natAbs / w₁)

private lemma sum_moebius_divisors_real {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ)) = if n = 1 then 1 else 0 := by
  have h_int : (∑ d ∈ n.divisors, (μ d : ℤ)) = if n = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at hmul
    by_cases h1 : n = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      simpa [ArithmeticFunction.one_apply, h1] using hmul
  have hr := congrArg (Int.cast : ℤ → ℝ) h_int
  rw [Int.cast_sum] at hr
  by_cases h1 : n = 1
  · subst h1; simp
  · simpa [h1] using hr

private lemma sum_harmonic_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ n hn ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      push_cast
      have hexp := Real.add_one_le_exp (-1 / ((n : ℝ) + 1))
      have hfrac : -1 / ((n : ℝ) + 1) + 1 = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp [hn1_pos.ne']; ring
      rw [hfrac] at hexp
      have hlog := Real.log_le_log (div_pos hn_pos hn1_pos) hexp
      rw [Real.log_exp, Real.log_div hn_pos.ne' hn1_pos.ne', neg_div] at hlog
      linarith
    linarith

private lemma sum_inv_sq_Icc_tail_le {A B_hi : ℕ} (hA : 1 ≤ A) :
    (∑ m ∈ Finset.Icc (A + 1) B_hi, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  by_cases hle : A + 1 ≤ B_hi
  · have htele : ∀ n : ℕ, A ≤ n →
        (∑ m ∈ Finset.Icc (A + 1) n, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (A : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hemp : Finset.Icc (A + 1) A = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, sub_self]
      | succ k hk ih =>
        have hsplit : Finset.Icc (A + 1) (k + 1) = insert (k + 1) (Finset.Icc (A + 1) k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hA.trans hk)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hterm : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          have h1 : (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          calc (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
              ≤ 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_left zero_le_one (mul_pos hk_pos hk1_pos) h1
            _ = 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
                push_cast; field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]
                ring
        linarith
    have hB := htele B_hi (by omega)
    have hB_nn : 0 ≤ 1 / (B_hi : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    positivity

private lemma sum_inv_sq_Icc_one_le (B_hi : ℕ) :
    (∑ m ∈ Finset.Icc 1 B_hi, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 2 := by
  by_cases h1 : 1 ≤ B_hi
  · have hsplit : Finset.Icc 1 B_hi = insert 1 (Finset.Icc 2 B_hi) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_Icc_tail_le (A := 1) (B_hi := B_hi) le_rfl
    norm_num at htail ⊢
    linarith
  · rw [Finset.Icc_eq_empty h1, Finset.sum_empty]; norm_num

private lemma sum_gcd_tail_inv_sq_le {w T K : ℕ} (hw : 1 ≤ w) (hT : 1 ≤ T) :
    (∑ k₂ ∈ Finset.Icc (T + 1) K, (Nat.gcd k₂ w : ℝ) / (k₂ : ℝ) ^ 2) ≤
      (2 / (T : ℝ)) * ((#(w.divisors) : ℕ) : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hpt : ∀ k₂ ∈ Finset.Icc (T + 1) K,
      (Nat.gcd k₂ w : ℝ) / (k₂ : ℝ) ^ 2 ≤
        ∑ d ∈ w.divisors, if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) ^ 2 else 0 := by
    intro k₂ _
    set g := Nat.gcd k₂ w
    have hg_mem : g ∈ w.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k₂ w, by omega⟩
    have hg_dvd : g ∣ k₂ := Nat.gcd_dvd_left k₂ w
    calc (g : ℝ) / (k₂ : ℝ) ^ 2
        = if g ∣ k₂ then (g : ℝ) / (k₂ : ℝ) ^ 2 else 0 := by simp only [hg_dvd, ↓reduceIte]
      _ ≤ ∑ d ∈ w.divisors, if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) ^ 2 else 0 :=
          Finset.single_le_sum (f := fun d => if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) ^ 2 else 0)
            (fun d _ => by split_ifs <;> positivity) hg_mem
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hd_bd : ∀ d ∈ w.divisors,
      (∑ k₂ ∈ Finset.Icc (T + 1) K, if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) ^ 2 else 0) ≤
        2 / (T : ℝ) := by
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    rw [← Finset.sum_filter]
    let emb : ℕ ↪ ℕ := ⟨fun m => d * m, fun m₁ m₂ h => Nat.eq_of_mul_eq_mul_left hd_pos h⟩
    have hsub : (Finset.Icc (T + 1) K).filter (fun k₂ => d ∣ k₂) ⊆
        (Finset.Icc (T / d + 1) (K / d)).map emb := by
      intro k₂ hk₂
      obtain ⟨hk_Icc, m, rfl⟩ := Finset.mem_filter.mp hk₂
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk_Icc
      have hm_lo : T / d + 1 ≤ m := by
        by_contra hlt; push Not at hlt
        have h1 : d * m ≤ d * (T / d) := Nat.mul_le_mul_left d (Nat.le_of_lt_succ hlt)
        have h2 : d * (T / d) ≤ T := Nat.mul_div_le T d
        omega
      have hm_hi : m ≤ K / d := Nat.le_div_iff_mul_le hd_pos |>.mpr (by rw [mul_comm]; exact hk_hi)
      exact Finset.mem_map.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_map]
    have hrew : ∀ m ∈ Finset.Icc (T / d + 1) (K / d),
        (d : ℝ) / ((emb m : ℕ) : ℝ) ^ 2 = (1 / (d : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
      intro m _
      change (d : ℝ) / ((d * m : ℕ) : ℝ) ^ 2 = (1 / (d : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2)
      push_cast; field_simp [hd_r_pos.ne']
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    by_cases hq : 1 ≤ T / d
    · have htail := sum_inv_sq_Icc_tail_le (B_hi := K / d) hq
      have hTd_ge : (T : ℝ) ≤ 2 * (d : ℝ) * ((T / d : ℕ) : ℝ) := by
        have h1 : T < d * (T / d + 1) := Nat.lt_mul_div_succ T hd_pos
        have h2 : d * (T / d + 1) ≤ 2 * d * (T / d) := by
          have : T / d + 1 ≤ 2 * (T / d) := by
            calc T / d + 1 ≤ T / d + T / d := Nat.add_le_add_left hq _
              _ = 2 * (T / d) := (two_mul _).symm
          calc d * (T / d + 1) ≤ d * (2 * (T / d)) := Nat.mul_le_mul_left d this
            _ = 2 * d * (T / d) := by ring
        exact_mod_cast (h1.le.trans h2)
      have hTd_pos : (0 : ℝ) < ((T / d : ℕ) : ℝ) := Nat.cast_pos.mpr hq
      calc (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc (T / d + 1) (K / d), (1 : ℝ) / (m : ℝ) ^ 2
          ≤ (1 / (d : ℝ)) * (1 / ((T / d : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 2 / (2 * (d : ℝ) * ((T / d : ℕ) : ℝ)) := by
            field_simp [hd_r_pos.ne', hTd_pos.ne']
        _ ≤ 2 / (T : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hT_pos hTd_ge
    · have hq0 : T / d = 0 := Nat.lt_one_iff.mp (lt_of_not_ge hq)
      have hT_lt_d : (T : ℝ) ≤ (d : ℝ) := by
        have : T < d := by
          by_contra hge; push Not at hge
          exact hq (Nat.div_pos hge hd_pos)
        exact_mod_cast this.le
      rw [hq0, zero_add]
      calc (1 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (K / d), (1 : ℝ) / (m : ℝ) ^ 2
          ≤ (1 / (d : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_one_le _) (by positivity)
        _ = 2 / (d : ℝ) := by ring
        _ ≤ 2 / (T : ℝ) := div_le_div_of_nonneg_left (by norm_num) hT_pos hT_lt_d
  calc ∑ d ∈ w.divisors, ∑ k₂ ∈ Finset.Icc (T + 1) K,
        (if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) ^ 2 else 0)
      ≤ ∑ _d ∈ w.divisors, (2 / (T : ℝ)) := Finset.sum_le_sum hd_bd
    _ = ((#(w.divisors) : ℕ) : ℝ) * (2 / (T : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 / (T : ℝ)) * ((#(w.divisors) : ℕ) : ℝ) := mul_comm _ _

private lemma sum_gcd_Icc_inv_le {w K : ℕ} (hw : 1 ≤ w) (hK : 1 ≤ K) :
    (∑ k₂ ∈ Finset.Icc 1 K, (Nat.gcd k₂ w : ℝ) / (k₂ : ℝ)) ≤
      (1 + Real.log (K : ℝ)) * ((#(w.divisors) : ℕ) : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  have hpt : ∀ k₂ ∈ Finset.Icc 1 K,
      (Nat.gcd k₂ w : ℝ) / (k₂ : ℝ) ≤
        ∑ d ∈ w.divisors, if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) else 0 := by
    intro k₂ _
    set g := Nat.gcd k₂ w
    have hg_mem : g ∈ w.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k₂ w, by omega⟩
    have hg_dvd : g ∣ k₂ := Nat.gcd_dvd_left k₂ w
    calc (g : ℝ) / (k₂ : ℝ)
        = if g ∣ k₂ then (g : ℝ) / (k₂ : ℝ) else 0 := by simp only [hg_dvd, ↓reduceIte]
      _ ≤ ∑ d ∈ w.divisors, if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) else 0 :=
          Finset.single_le_sum (f := fun d => if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) else 0)
            (fun d _ => by split_ifs <;> positivity) hg_mem
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hd_bd : ∀ d ∈ w.divisors,
      (∑ k₂ ∈ Finset.Icc 1 K, if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) else 0) ≤
        1 + Real.log (K : ℝ) := by
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_r_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    rw [← Finset.sum_filter]
    let emb : ℕ ↪ ℕ := ⟨fun m => d * m, fun m₁ m₂ h => Nat.eq_of_mul_eq_mul_left hd_pos h⟩
    have hsub : (Finset.Icc 1 K).filter (fun k₂ => d ∣ k₂) ⊆
        (Finset.Icc 1 (K / d)).map emb := by
      intro k₂ hk₂
      obtain ⟨hk_Icc, m, rfl⟩ := Finset.mem_filter.mp hk₂
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk_Icc
      have hm_lo : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        subst hm0; omega
      have hm_hi : m ≤ K / d := Nat.le_div_iff_mul_le hd_pos |>.mpr (by rw [mul_comm]; exact hk_hi)
      exact Finset.mem_map.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_map]
    have hrew : ∀ m ∈ Finset.Icc 1 (K / d),
        (d : ℝ) / ((emb m : ℕ) : ℝ) = (1 : ℝ) / (m : ℝ) := by
      intro m _
      change (d : ℝ) / ((d * m : ℕ) : ℝ) = (1 : ℝ) / (m : ℝ)
      push_cast; field_simp [hd_r_pos.ne']
    rw [Finset.sum_congr rfl hrew]
    by_cases hq : 1 ≤ K / d
    · refine (sum_harmonic_Icc_le hq).trans ?_
      have hKd_le : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.div_le_self K d)
      linarith [Real.log_le_log (Nat.cast_pos.mpr hq) hKd_le]
    · rw [Finset.Icc_eq_empty hq, Finset.sum_empty]; linarith
  calc ∑ d ∈ w.divisors, ∑ k₂ ∈ Finset.Icc 1 K,
        (if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) else 0)
      ≤ ∑ _d ∈ w.divisors, (1 + Real.log (K : ℝ)) := Finset.sum_le_sum hd_bd
    _ = ((#(w.divisors) : ℕ) : ℝ) * (1 + Real.log (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (1 + Real.log (K : ℝ)) * ((#(w.divisors) : ℕ) : ℝ) := mul_comm _ _

private lemma sum_divisors_quot_divisors {M : ℕ} (hM : 1 ≤ M) (g : ℕ → ℕ → ℝ) :
    (∑ w₁ ∈ M.divisors, ∑ k₁ ∈ (M / w₁).divisors, g (w₁ * k₁) k₁) =
      ∑ m ∈ M.divisors, ∑ k₁ ∈ m.divisors, g m k₁ := by
  rw [← Finset.sum_sigma (f := fun wk : Σ _ : ℕ, ℕ => g (wk.1 * wk.2) wk.2),
    ← Finset.sum_sigma (f := fun mk : Σ _ : ℕ, ℕ => g mk.1 mk.2)]
  refine Finset.sum_bij
    (fun wk _ => ⟨wk.1 * wk.2, wk.2⟩)
    (fun wk hwk => ?_)
    (fun wk₁ h₁ wk₂ h₂ heq => ?_)
    (fun mk hmk => ?_)
    (fun _ _ => rfl)
  · obtain ⟨hw₁, hk₁⟩ := Finset.mem_sigma.mp hwk
    have hw₁_dvd := Nat.dvd_of_mem_divisors hw₁
    have hk₁_dvd := Nat.dvd_of_mem_divisors hk₁
    have hwk_dvd : wk.1 * wk.2 ∣ M := by
      have := Nat.mul_dvd_mul_left wk.1 hk₁_dvd
      rwa [Nat.mul_div_cancel' hw₁_dvd] at this
    have hwk_ne : wk.1 * wk.2 ≠ 0 :=
      mul_ne_zero (Nat.pos_of_mem_divisors hw₁).ne' (Nat.pos_of_mem_divisors hk₁).ne'
    exact Finset.mem_sigma.mpr
      ⟨Nat.mem_divisors.mpr ⟨hwk_dvd, by omega⟩,
        Nat.mem_divisors.mpr ⟨Nat.dvd_mul_left wk.2 wk.1, hwk_ne⟩⟩
  · rcases wk₁ with ⟨w₁, k₁⟩
    rcases wk₂ with ⟨w₂, k₂⟩
    obtain ⟨hw₁, hk₁⟩ := Finset.mem_sigma.mp h₁
    have hk_eq : k₁ = k₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    subst hk_eq
    have hmul_eq : w₁ * k₁ = w₂ * k₁ := (Sigma.mk.inj_iff.mp heq).1
    have hw_eq : w₁ = w₂ := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors hk₁) hmul_eq
    subst hw_eq; rfl
  · rcases mk with ⟨m, k₁⟩
    obtain ⟨hm, hk₁⟩ := Finset.mem_sigma.mp hmk
    have hm_dvd := Nat.dvd_of_mem_divisors hm
    have hk₁_dvd := Nat.dvd_of_mem_divisors hk₁
    have hk₁_pos := Nat.pos_of_mem_divisors hk₁
    set w₁ := m / k₁
    have hmul : w₁ * k₁ = m := Nat.div_mul_cancel hk₁_dvd
    have hw₁_pos : 1 ≤ w₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hm) hk₁_dvd) hk₁_pos
    have hw₁_dvd : w₁ ∣ M := dvd_trans ⟨k₁, hmul.symm⟩ hm_dvd
    have hk₁_dvd_q : k₁ ∣ M / w₁ := by
      refine ⟨M / m, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hw₁_pos
      calc w₁ * (M / w₁) = M := Nat.mul_div_cancel' hw₁_dvd
        _ = m * (M / m) := (Nat.mul_div_cancel' hm_dvd).symm
        _ = (w₁ * k₁) * (M / m) := by rw [hmul]
        _ = w₁ * (k₁ * (M / m)) := by ring
    have hq_ne : M / w₁ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hM hw₁_dvd) hw₁_pos).ne'
    exact ⟨⟨w₁, k₁⟩, Finset.mem_sigma.mpr
      ⟨Nat.mem_divisors.mpr ⟨hw₁_dvd, by omega⟩, Nat.mem_divisors.mpr ⟨hk₁_dvd_q, hq_ne⟩⟩,
      by dsimp; rw [hmul]⟩

private lemma sum_divisors_card_quot_eq_tau3Nat {M : ℕ} (hM : 1 ≤ M) :
    (∑ w₁ ∈ M.divisors, ((#((M / w₁).divisors) : ℕ) : ℝ)) = (tau3Nat M : ℝ) := by
  have h1 : (∑ w₁ ∈ M.divisors, ((#((M / w₁).divisors) : ℕ) : ℝ)) =
      ∑ m ∈ M.divisors, ((#(m.divisors) : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun w₁ _ => M / w₁)
      (fun w₁ hw₁ => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun m hm => ?_) (fun _ _ => rfl)
    · have hd := Nat.dvd_of_mem_divisors hw₁
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, by omega⟩
    · have hd₁ := Nat.dvd_of_mem_divisors hw₁
      have hd₂ := Nat.dvd_of_mem_divisors hw₂
      have hm_pos : 1 ≤ M / w₁ :=
        Nat.div_pos (Nat.le_of_dvd hM hd₁) (Nat.pos_of_mem_divisors hw₁)
      apply Nat.eq_of_mul_eq_mul_right hm_pos
      rw [Nat.mul_div_cancel' hd₁, heq, Nat.mul_div_cancel' hd₂]
    · have hd := Nat.dvd_of_mem_divisors hm
      have hm_pos := Nat.pos_of_mem_divisors hm
      set w₁ := M / m
      have hw₁_dvd : w₁ ∣ M := Nat.div_dvd_of_dvd hd
      have hq_eq : M / w₁ = m := by
        have hw₁_pos : 1 ≤ w₁ := Nat.div_pos (Nat.le_of_dvd hM hd) hm_pos
        apply Nat.eq_of_mul_eq_mul_left hw₁_pos
        rw [Nat.mul_div_cancel' hw₁_dvd, Nat.div_mul_cancel hd]
      exact ⟨w₁, Nat.mem_divisors.mpr ⟨hw₁_dvd, by omega⟩, hq_eq⟩
  rw [h1]
  unfold tau3Nat
  push_cast
  rfl

private lemma div_gcd_dvd_iff_dvd_mul {a b d : ℕ} (ha : 1 ≤ a) :
    a / Nat.gcd b a ∣ d ↔ a ∣ b * d := by
  set g := Nat.gcd b a
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right b a) ha
  have ha_eq : (a / g) * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right b a)
  have hb_eq : (b / g) * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b a)
  have hcop : Nat.Coprime (a / g) (b / g) := by
    have h1 := Nat.gcd_div (Nat.gcd_dvd_left b a) (Nat.gcd_dvd_right b a)
    rw [Nat.div_self hg_pos] at h1
    exact Nat.coprime_comm.mp h1
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(b / g) * q, ?_⟩
    calc b * ((a / g) * q) = ((b / g) * g) * ((a / g) * q) := by rw [hb_eq]
      _ = ((a / g) * g) * ((b / g) * q) := by ring
      _ = a * ((b / g) * q) := by rw [ha_eq]
  · intro hdvd
    have h1 : (a / g) * g ∣ g * ((b / g) * d) := by
      have hr : g * ((b / g) * d) = b * d := by
        calc g * ((b / g) * d) = ((b / g) * g) * d := by ring
          _ = b * d := by rw [hb_eq]
      rwa [ha_eq, hr]
    rw [mul_comm (a / g) g] at h1
    exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp h1)

private lemma dvd_and_dvd_div_iff_mul_dvd {w₁ k₁ N : ℕ} (hw₁ : 1 ≤ w₁) :
    (w₁ ∣ N ∧ k₁ ∣ N / w₁) ↔ w₁ * k₁ ∣ N := by
  constructor
  · rintro ⟨hd1, q, hq⟩
    refine ⟨q, ?_⟩
    calc N = w₁ * (N / w₁) := (Nat.mul_div_cancel' hd1).symm
      _ = w₁ * (k₁ * q) := by rw [hq]
      _ = (w₁ * k₁) * q := by ring
  · rintro ⟨q, rfl⟩
    refine ⟨⟨k₁ * q, by ring⟩, ⟨q, ?_⟩⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ hw₁]

/-- Exact finite double Möbius decomposition of `#(activeInnerPrimFiber ch c B z w₁)`:
truncates `k₂` (`η = k₂ • ξ`) at `T` FIRST (leaving no `k₁`-expansion on `T < k₂ ≤ K`), and
expands `w1Nat c z η = w₁` over `k₁ ∣ (M_z / w₁)` ONLY on `1 ≤ k₂ ≤ T`. -/
private lemma activeInnerPrimFiber_moebius_split (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {B : ℝ} {z : ℤ × ℤ} (hz : IsPrim2 z)
    {w₁ T K : ℕ} (hw₁_div : w₁ ∈ (evalCubic c z.1 z.2).natAbs.divisors)
    (hTK : T ≤ K) (hK_ub : 2 * (w₁ : ℝ) * B ≤ (K : ℝ) ^ 2) :
    let w₂ := (evalCubic c z.1 z.2).natAbs / w₁
    ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ) =
      (∑ k₂ ∈ Finset.Icc 1 T, ((μ k₂ : ℤ) : ℝ) *
        ∑ k₁ ∈ w₂.divisors, ((μ k₁ : ℤ) : ℝ) *
          ((#(innerSublatticeFinset ch c z ((w₁ * k₁) / Nat.gcd k₂ (w₁ * k₁))
              (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)) : ℕ) : ℝ)) +
      (∑ k₂ ∈ Finset.Icc (T + 1) K, ((μ k₂ : ℤ) : ℝ) *
        ((#(((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
            (fun η => w1Nat c z η = w₁)).filter
            (fun η => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2)) : ℕ) : ℝ)) := by
  set M_z : ℕ := (evalCubic c z.1 z.2).natAbs
  set w₂ : ℕ := M_z / w₁
  have hM_pos : 1 ≤ M_z :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc
      (fun h0 => by rw [h0] at hz; exact absurd hz (by decide))))
  have hw₁_dvd : w₁ ∣ M_z := Nat.dvd_of_mem_divisors hw₁_div
  have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_mem_divisors hw₁_div
  have hw₂_pos : 1 ≤ w₂ := Nat.div_pos (Nat.le_of_dvd hM_pos hw₁_dvd) hw₁_pos
  have hw_mul : w₁ * w₂ = M_z := Nat.mul_div_cancel' hw₁_dvd
  let F_cop := (innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter (fun η => w1Nat c z η = w₁)
  -- Step 1: Möbius inversion on `IsPrim2 η` across `η ∈ F_cop`
  have hact_eq : activeInnerPrimFiber ch c B z w₁ = F_cop.filter (fun η => IsPrim2 η) := by
    ext η; simp only [activeInnerPrimFiber, F_cop, Finset.mem_filter]; tauto
  have hstep1 :
      ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ) =
        ∑ k₂ ∈ Finset.Icc 1 K, ((μ k₂ : ℤ) : ℝ) *
          ((#(F_cop.filter (fun η => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2)) : ℕ) : ℝ) := by
    rw [hact_eq]
    have hboole : ((#(F_cop.filter (fun η => IsPrim2 η)) : ℕ) : ℝ) =
        ∑ η ∈ F_cop, if IsPrim2 η then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    rw [hboole]
    have hη_sum : ∀ η ∈ F_cop,
        (if IsPrim2 η then (1 : ℝ) else 0) =
          ∑ k₂ ∈ Finset.Icc 1 K,
            if (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2 then ((μ k₂ : ℤ) : ℝ) else 0 := by
      intro η hη
      have hη_in := (Finset.mem_filter.mp hη).1
      obtain ⟨hd_ne, _, hden⟩ := (mem_innerSublatticeFinset hc hz).mp hη_in
      set g_η := Nat.gcd η.1.natAbs η.2.natAbs
      have hg_pos : 1 ≤ g_η := by
        refine Nat.pos_of_ne_zero fun h0 => hd_ne ?_
        have h1 : η.1.natAbs = 0 := Nat.gcd_eq_zero_iff.mp h0 |>.1
        have h2 : η.2.natAbs = 0 := Nat.gcd_eq_zero_iff.mp h0 |>.2
        have i1 : η.1 = 0 := Int.natAbs_eq_zero.mp h1
        have i2 : η.2 = 0 := Int.natAbs_eq_zero.mp h2
        unfold det2; rw [i1, i2]; ring
      have hprim_iff : IsPrim2 η ↔ g_η = 1 := Iff.rfl
      have hdiv_eq : g_η.divisors =
          (Finset.Icc 1 K).filter (fun k₂ : ℕ => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2) := by
        ext k₂
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hk_dvd, _⟩
          have hk_pos : 1 ≤ k₂ := Nat.pos_of_dvd_of_pos hk_dvd hg_pos
          have hd1 : (k₂ : ℤ) ∣ η.1 :=
            Int.natCast_dvd.mpr (hk_dvd.trans (Nat.gcd_dvd_left _ _))
          have hd2 : (k₂ : ℤ) ∣ η.2 :=
            Int.natCast_dvd.mpr (hk_dvd.trans (Nat.gcd_dvd_right _ _))
          have hk_dvd_det : k₂ ∣ (det2 z η).natAbs := by
            apply Int.natCast_dvd.mp
            unfold det2
            exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
          have hk_le_det : (k₂ : ℝ) ≤ |(det2 z η : ℝ)| := by
            have hle : k₂ ≤ (det2 z η).natAbs :=
              Nat.le_of_dvd (Int.natAbs_pos.mpr hd_ne) hk_dvd_det
            have habs := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (det2 z η))
            simp only [Int.cast_abs, Int.cast_natCast] at habs
            rw [habs]; exact Nat.cast_le.mpr hle
          have hk_sq : (k₂ : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
            have hdet_r : (det2 z η : ℝ) = (η.1 : ℝ) * (z.2 : ℝ) - (η.2 : ℝ) * (z.1 : ℝ) := by
              unfold det2; push_cast; ring
            calc (k₂ : ℝ) ^ 2 ≤ |(det2 z η : ℝ)| ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_det 2
              _ = ((η.1 : ℝ) * (z.2 : ℝ) - (η.2 : ℝ) * (z.1 : ℝ)) ^ 2 := by rw [sq_abs, hdet_r]
              _ ≤ 2 * chamberDenom ch c (z.1, z.2) (η.1, η.2) :=
                  det_sq_le_two_chamberDenom ch c (z.1, z.2) (η.1, η.2)
              _ ≤ 2 * ((w₁ : ℝ) * B) := mul_le_mul_of_nonneg_left hden zero_le_two
              _ = 2 * (w₁ : ℝ) * B := by ring
              _ ≤ (K : ℝ) ^ 2 := hK_ub
          have hk_le_K : k₂ ≤ K := by
            have hr : (k₂ : ℝ) ≤ (K : ℝ) :=
              le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.cast_nonneg K) hk_sq
            exact_mod_cast hr
          exact ⟨⟨hk_pos, hk_le_K⟩, hd1, hd2⟩
        · rintro ⟨_, hd1, hd2⟩
          exact ⟨Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2), by omega⟩
      calc (if IsPrim2 η then (1 : ℝ) else 0)
          = if g_η = 1 then (1 : ℝ) else 0 := by rfl
        _ = ∑ k₂ ∈ g_η.divisors, ((μ k₂ : ℤ) : ℝ) := (sum_moebius_divisors_real hg_pos).symm
        _ = ∑ k₂ ∈ (Finset.Icc 1 K).filter (fun k₂ : ℕ => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2),
              ((μ k₂ : ℤ) : ℝ) := by rw [hdiv_eq]
        _ = ∑ k₂ ∈ Finset.Icc 1 K,
              if (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2 then ((μ k₂ : ℤ) : ℝ) else 0 :=
            Finset.sum_filter _ _
    rw [Finset.sum_congr rfl hη_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split `Icc 1 K = Icc 1 T ∪ Icc (T + 1) K`
  have hIcc_split : Finset.Icc 1 K = Finset.Icc 1 T ∪ Finset.Icc (T + 1) K := by
    ext k₂; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 T) (Finset.Icc (T + 1) K) :=
    Finset.disjoint_left.mpr fun k₂ h1 h2 => by
      have a1 := (Finset.mem_Icc.mp h1).2
      have a2 := (Finset.mem_Icc.mp h2).1
      omega
  rw [hstep1, hIcc_split, Finset.sum_union hIcc_disj]
  congr 1
  -- Step 2: For each `k₂ ∈ Icc 1 T`, expand `#(F_cop.filter (k₂ ∣ η))` over `k₁ ∣ w₂`
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  congr 1
  have hk₂_pos : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
  have hk₂_r_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr hk₂_pos
  have hk₂_z_ne : (k₂ : ℤ) ≠ 0 := by omega
  set S_k2 := innerSublatticeFinset ch c z (w₁ / Nat.gcd k₂ w₁) (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)
  have hbij_k2 :
      #(F_cop.filter (fun η => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2)) =
        #(S_k2.filter (fun ξ => Nat.Coprime ((k₂ * (det2 z ξ).natAbs) / w₁) w₂)) := by
    refine Finset.card_bij
      (fun η _ => (η.1 / (k₂ : ℤ), η.2 / (k₂ : ℤ)))
      (fun η hη => ?_)
      (fun η₁ h₁ η₂ h₂ heq => ?_)
      (fun ξ hξ => ?_)
    · obtain ⟨hη_cop, hd1, hd2⟩ := Finset.mem_filter.mp hη
      obtain ⟨hη_in, hw1_eq⟩ := Finset.mem_filter.mp hη_cop
      obtain ⟨hd_ne, _, hden⟩ := (mem_innerSublatticeFinset hc hz).mp hη_in
      set ξ : ℤ × ℤ := (η.1 / (k₂ : ℤ), η.2 / (k₂ : ℤ))
      have hη1 : (k₂ : ℤ) * ξ.1 = η.1 := Int.mul_ediv_cancel' hd1
      have hη2 : (k₂ : ℤ) * ξ.2 = η.2 := Int.mul_ediv_cancel' hd2
      have hdet_eq : det2 z η = (k₂ : ℤ) * det2 z ξ := by
        unfold det2; rw [← hη1, ← hη2]; ring
      have hdξ_ne : det2 z ξ ≠ 0 := fun h0 => hd_ne (by rw [hdet_eq, h0, mul_zero])
      have habs_det : (det2 z η).natAbs = k₂ * (det2 z ξ).natAbs := by
        rw [hdet_eq, Int.natAbs_mul, Int.natAbs_natCast]
      have hw₁_dvd_kD : w₁ ∣ k₂ * (det2 z ξ).natAbs := by
        rw [← habs_det, ← hw1_eq]; exact Nat.gcd_dvd_left _ _
      have hL_dvd : ((w₁ / Nat.gcd k₂ w₁ : ℕ) : ℤ) ∣ det2 z ξ :=
        Int.natCast_dvd.mpr ((div_gcd_dvd_iff_dvd_mul hw₁_pos).mpr hw₁_dvd_kD)
      have hden_ξ : chamberDenom ch c (z.1, z.2) (ξ.1, ξ.2) ≤ ((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hk₂_r_pos)]
        have hsmul := chamberDenom_smul ch c 1 (k₂ : ℝ) (z.1, z.2) (ξ.1, ξ.2)
        simp only [one_mul, one_pow] at hsmul
        have hcast1 : (k₂ : ℝ) * (ξ.1 : ℝ) = (η.1 : ℝ) := by exact_mod_cast hη1
        have hcast2 : (k₂ : ℝ) * (ξ.2 : ℝ) = (η.2 : ℝ) := by exact_mod_cast hη2
        rw [hcast1, hcast2] at hsmul
        linarith
      have hcop_ξ : Nat.Coprime ((k₂ * (det2 z ξ).natAbs) / w₁) w₂ := by
        have hg1 : w₁ * Nat.gcd ((k₂ * (det2 z ξ).natAbs) / w₁) w₂ = w₁ * 1 := by
          rw [mul_one, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hw₁_dvd_kD, hw_mul, ← habs_det]
          exact hw1_eq
        exact Nat.eq_of_mul_eq_mul_left hw₁_pos hg1
      exact Finset.mem_filter.mpr
        ⟨(mem_innerSublatticeFinset hc hz).mpr ⟨hdξ_ne, hL_dvd, hden_ξ⟩, hcop_ξ⟩
    · obtain ⟨_, hd1₁, hd2₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨_, hd1₂, hd2₂⟩ := Finset.mem_filter.mp h₂
      have e1 := (Prod.mk.inj heq).1
      have e2 := (Prod.mk.inj heq).2
      apply Prod.ext
      · rw [← Int.mul_ediv_cancel' hd1₁, e1, Int.mul_ediv_cancel' hd1₂]
      · rw [← Int.mul_ediv_cancel' hd2₁, e2, Int.mul_ediv_cancel' hd2₂]
    · obtain ⟨hξ_in, hcop_ξ⟩ := Finset.mem_filter.mp hξ
      obtain ⟨hdξ_ne, hL_dvd, hden_ξ⟩ := (mem_innerSublatticeFinset hc hz).mp hξ_in
      set η : ℤ × ℤ := ((k₂ : ℤ) * ξ.1, (k₂ : ℤ) * ξ.2)
      have hdet_eq : det2 z η = (k₂ : ℤ) * det2 z ξ := by
        dsimp [η]; unfold det2; ring
      have hd_ne : det2 z η ≠ 0 := by rw [hdet_eq]; exact mul_ne_zero hk₂_z_ne hdξ_ne
      have habs_det : (det2 z η).natAbs = k₂ * (det2 z ξ).natAbs := by
        rw [hdet_eq, Int.natAbs_mul, Int.natAbs_natCast]
      have hw₁_dvd_kD : w₁ ∣ k₂ * (det2 z ξ).natAbs :=
        (div_gcd_dvd_iff_dvd_mul hw₁_pos).mp (Int.natCast_dvd.mp hL_dvd)
      have hw₁_dvd_det : (w₁ : ℤ) ∣ det2 z η := by
        apply Int.natCast_dvd.mpr; rw [habs_det]; exact hw₁_dvd_kD
      have hden_η : chamberDenom ch c (z.1, z.2) (η.1, η.2) ≤ (w₁ : ℝ) * B := by
        have hsmul := chamberDenom_smul ch c 1 (k₂ : ℝ) (z.1, z.2) (ξ.1, ξ.2)
        simp only [one_mul, one_pow] at hsmul
        have hcast : chamberDenom ch c (z.1, z.2) (η.1, η.2) =
            (k₂ : ℝ) ^ 2 * chamberDenom ch c (z.1, z.2) (ξ.1, ξ.2) := by
          dsimp [η]; push_cast; exact hsmul
        rw [hcast]
        calc (k₂ : ℝ) ^ 2 * chamberDenom ch c (z.1, z.2) (ξ.1, ξ.2)
            ≤ (k₂ : ℝ) ^ 2 * (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hden_ξ (sq_nonneg _)
          _ = (w₁ : ℝ) * B := mul_div_cancel₀ _ (sq_pos_of_pos hk₂_r_pos).ne'
      have hw1_eq : w1Nat c z η = w₁ := by
        unfold w1Nat
        change Nat.gcd (det2 z η).natAbs M_z = w₁
        rw [habs_det, ← hw_mul, ← Nat.mul_div_cancel' hw₁_dvd_kD, Nat.gcd_mul_left,
          hcop_ξ.gcd_eq_one, mul_one]
      refine ⟨η, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(mem_innerSublatticeFinset hc hz).mpr ⟨hd_ne, hw₁_dvd_det, hden_η⟩,
          hw1_eq⟩, ⟨ξ.1, rfl⟩, ⟨ξ.2, rfl⟩⟩, ?_⟩
      apply Prod.ext <;> dsimp [η] <;> exact Int.mul_ediv_cancel_left _ hk₂_z_ne
  rw [hbij_k2]
  have hboole2 :
      ((#(S_k2.filter (fun ξ => Nat.Coprime ((k₂ * (det2 z ξ).natAbs) / w₁) w₂)) : ℕ) : ℝ) =
        ∑ ξ ∈ S_k2, if Nat.Coprime ((k₂ * (det2 z ξ).natAbs) / w₁) w₂ then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [hboole2]
  have hξ_sum : ∀ ξ ∈ S_k2,
      (if Nat.Coprime ((k₂ * (det2 z ξ).natAbs) / w₁) w₂ then (1 : ℝ) else 0) =
        ∑ k₁ ∈ w₂.divisors,
          if k₁ ∣ ((k₂ * (det2 z ξ).natAbs) / w₁) then ((μ k₁ : ℤ) : ℝ) else 0 := by
    intro ξ _
    set g_ξ := Nat.gcd ((k₂ * (det2 z ξ).natAbs) / w₁) w₂
    have hgξ_pos : 1 ≤ g_ξ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hw₂_pos
    have hdiv_gξ : g_ξ.divisors =
        w₂.divisors.filter (fun k₁ => k₁ ∣ ((k₂ * (det2 z ξ).natAbs) / w₁)) := by
      ext k₁
      simp only [Nat.mem_divisors, Finset.mem_filter]
      exact ⟨fun ⟨hd, _⟩ => ⟨⟨hd.trans (Nat.gcd_dvd_right _ _), by omega⟩,
        hd.trans (Nat.gcd_dvd_left _ _)⟩,
        fun ⟨⟨hd2, _⟩, hd1⟩ => ⟨Nat.dvd_gcd hd1 hd2, by omega⟩⟩
    calc (if Nat.Coprime ((k₂ * (det2 z ξ).natAbs) / w₁) w₂ then (1 : ℝ) else 0)
        = if g_ξ = 1 then (1 : ℝ) else 0 := rfl
      _ = ∑ k₁ ∈ g_ξ.divisors, ((μ k₁ : ℤ) : ℝ) := (sum_moebius_divisors_real hgξ_pos).symm
      _ = ∑ k₁ ∈ w₂.divisors.filter (fun k₁ => k₁ ∣ ((k₂ * (det2 z ξ).natAbs) / w₁)),
            ((μ k₁ : ℤ) : ℝ) := by rw [hdiv_gξ]
      _ = ∑ k₁ ∈ w₂.divisors,
            if k₁ ∣ ((k₂ * (det2 z ξ).natAbs) / w₁) then ((μ k₁ : ℤ) : ℝ) else 0 :=
          Finset.sum_filter _ _
  rw [Finset.sum_congr rfl hξ_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  have hk₁_pos : 1 ≤ k₁ := Nat.pos_of_mem_divisors hk₁
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1; congr 1; congr 1
  ext ξ
  simp only [Finset.mem_filter, S_k2, mem_innerSublatticeFinset hc hz]
  constructor
  · rintro ⟨⟨hd_ne, hL_dvd, hden⟩, hk₁_dvd_q⟩
    have hw₁_dvd_kD : w₁ ∣ k₂ * (det2 z ξ).natAbs :=
      (div_gcd_dvd_iff_dvd_mul hw₁_pos).mp (Int.natCast_dvd.mp hL_dvd)
    have hwk_dvd : w₁ * k₁ ∣ k₂ * (det2 z ξ).natAbs :=
      (dvd_and_dvd_div_iff_mul_dvd hw₁_pos).mp ⟨hw₁_dvd_kD, hk₁_dvd_q⟩
    exact ⟨hd_ne, Int.natCast_dvd.mpr
      ((div_gcd_dvd_iff_dvd_mul (Nat.mul_pos hw₁_pos hk₁_pos)).mpr hwk_dvd), hden⟩
  · rintro ⟨hd_ne, hwk_sub, hden⟩
    have hwk_dvd : w₁ * k₁ ∣ k₂ * (det2 z ξ).natAbs :=
      (div_gcd_dvd_iff_dvd_mul (Nat.mul_pos hw₁_pos hk₁_pos)).mp (Int.natCast_dvd.mp hwk_sub)
    obtain ⟨hw₁_dvd_kD, hk₁_dvd_q⟩ := (dvd_and_dvd_div_iff_mul_dvd hw₁_pos).mpr hwk_dvd
    exact ⟨⟨hd_ne, Int.natCast_dvd.mpr ((div_gcd_dvd_iff_dvd_mul hw₁_pos).mpr hw₁_dvd_kD), hden⟩,
      hk₁_dvd_q⟩


private lemma abs_moebius_le_one_real (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  have h : |μ n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma abs_innerSieveComplete_le_divisors {w₁ w₂ : ℕ} (hw₁ : 1 ≤ w₁) :
    |innerSieveComplete w₁ w₂| ≤ ((#(w₂.divisors) : ℕ) : ℝ) := by
  rw [innerSieveComplete_eq_divisor_sum (by omega : w₁ ≠ 0), abs_mul,
    abs_of_pos (innerBase_pos w₁)]
  calc innerBase w₁ * |∑ d ∈ w₂.divisors, gammaInner w₁ d|
      ≤ 1 * ∑ d ∈ w₂.divisors, |gammaInner w₁ d| :=
        mul_le_mul (innerBase_le_one w₁) (Finset.abs_sum_le_sum_abs _ _)
          (abs_nonneg _) zero_le_one
    _ = ∑ d ∈ w₂.divisors, |gammaInner w₁ d| := one_mul _
    _ ≤ ∑ _d ∈ w₂.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        refine (abs_gammaInner_le_inv w₁ (by omega : d ≠ 0)).trans ?_
        exact div_le_one_of_le₀ (by exact_mod_cast hd_pos) (Nat.cast_nonneg d)
    _ = ((#(w₂.divisors) : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma card_filter_k2_dvd_le (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {B : ℝ} {z : ℤ × ℤ} (hz : IsPrim2 z)
    {w₁ k₂ : ℕ} (hw₁ : 1 ≤ w₁) (hk₂ : 1 ≤ k₂) :
    #(((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
        (fun η => w1Nat c z η = w₁)).filter
        (fun η => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2)) ≤
      #(innerSublatticeFinset ch c z (w₁ / Nat.gcd k₂ w₁) (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)) := by
  have hk₂_r_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr hk₂
  refine Finset.card_le_card_of_injOn
    (fun η => (η.1 / (k₂ : ℤ), η.2 / (k₂ : ℤ)))
    (fun η hη => ?_)
    (fun η₁ h₁ η₂ h₂ heq => ?_)
  · obtain ⟨hη_cop, hd1, hd2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hη)
    obtain ⟨hη_in, hw1_eq⟩ := Finset.mem_filter.mp hη_cop
    obtain ⟨hd_ne, _, hden⟩ := (mem_innerSublatticeFinset hc hz).mp hη_in
    set ξ : ℤ × ℤ := (η.1 / (k₂ : ℤ), η.2 / (k₂ : ℤ))
    have hη1 : (k₂ : ℤ) * ξ.1 = η.1 := Int.mul_ediv_cancel' hd1
    have hη2 : (k₂ : ℤ) * ξ.2 = η.2 := Int.mul_ediv_cancel' hd2
    have hdet_eq : det2 z η = (k₂ : ℤ) * det2 z ξ := by
      unfold det2; rw [← hη1, ← hη2]; ring
    have hdξ_ne : det2 z ξ ≠ 0 := fun h0 => hd_ne (by rw [hdet_eq, h0, mul_zero])
    have habs_det : (det2 z η).natAbs = k₂ * (det2 z ξ).natAbs := by
      rw [hdet_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have hw₁_dvd_kD : w₁ ∣ k₂ * (det2 z ξ).natAbs := by
      rw [← habs_det, ← hw1_eq]; exact Nat.gcd_dvd_left _ _
    have hL_dvd : ((w₁ / Nat.gcd k₂ w₁ : ℕ) : ℤ) ∣ det2 z ξ :=
      Int.natCast_dvd.mpr ((div_gcd_dvd_iff_dvd_mul hw₁).mpr hw₁_dvd_kD)
    have hden_ξ : chamberDenom ch c (z.1, z.2) (ξ.1, ξ.2) ≤ ((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hk₂_r_pos)]
      have hsmul := chamberDenom_smul ch c 1 (k₂ : ℝ) (z.1, z.2) (ξ.1, ξ.2)
      simp only [one_mul, one_pow] at hsmul
      have hcast1 : (k₂ : ℝ) * (ξ.1 : ℝ) = (η.1 : ℝ) := by exact_mod_cast hη1
      have hcast2 : (k₂ : ℝ) * (ξ.2 : ℝ) = (η.2 : ℝ) := by exact_mod_cast hη2
      rw [hcast1, hcast2] at hsmul
      linarith
    exact Finset.mem_coe.mpr ((mem_innerSublatticeFinset hc hz).mpr ⟨hdξ_ne, hL_dvd, hden_ξ⟩)
  · obtain ⟨_, hd1₁, hd2₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
    obtain ⟨_, hd1₂, hd2₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
    have e1 := (Prod.mk.inj heq).1
    have e2 := (Prod.mk.inj heq).2
    apply Prod.ext
    · rw [← Int.mul_ediv_cancel' hd1₁, e1, Int.mul_ediv_cancel' hd1₂]
    · rw [← Int.mul_ediv_cancel' hd2₁, e2, Int.mul_ediv_cancel' hd2₂]

private lemma chamberKernelSlice_goodBox_le (ch : Bool) {c : CubicCoeffs} {B : ℝ}
    (hB : B0Base c ≤ B) {u C_slice : ℝ} (hCs_pos : 0 < C_slice)
    (hslice_main : ∀ {u' : ℝ}, realCubic c u' 1 ≠ 0 →
      chamberKernelSlice ch c u' ≤
        C_slice * |realCubic c u' 1| ^ (-2 / 3 : ℝ) * (max |u'| 1) ^ (1 / 3 : ℝ))
    (hu_le : |u| ≤ 2 * (Real.log B) ^ 13)
    (hfu_lo : (1 / 2 : ℝ) * (Real.log B) ^ (-12 : ℝ) ≤ |realCubic c u 1|) :
    chamberKernelSlice ch c u ≤ 4 * C_slice * (Real.log B) ^ 21 := by
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlo_pos : 0 < (1 / 2 : ℝ) * L ^ (-12 : ℝ) := by positivity
  have hfu_pos : 0 < |realCubic c u 1| := hlo_pos.trans_le hfu_lo
  have hfu_ne : realCubic c u 1 ≠ 0 := abs_pos.mp hfu_pos
  have h1 : |realCubic c u 1| ^ (-2 / 3 : ℝ) ≤ 2 * L ^ 8 := by
    have hr1 : |realCubic c u 1| ^ (-2 / 3 : ℝ) ≤
        ((1 / 2 : ℝ) * L ^ (-12 : ℝ)) ^ (-2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hlo_pos hfu_lo (by norm_num)
    have hr2 : ((1 / 2 : ℝ) * L ^ (-12 : ℝ)) ^ (-2 / 3 : ℝ) =
        (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) * (L ^ (-12 : ℝ)) ^ (-2 / 3 : ℝ) :=
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL_pos.le _)
    have hr3 : (L ^ (-12 : ℝ)) ^ (-2 / 3 : ℝ) = L ^ 8 := by
      rw [← Real.rpow_mul hL_pos.le, show (-12 : ℝ) * (-2 / 3 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hr4 : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) ≤ 2 := by
      have h2 : (1 / 2 : ℝ) ^ (-2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg_one,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h2]
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [hr2, hr3] at hr1
    exact hr1.trans (mul_le_mul_of_nonneg_right hr4 (by positivity))
  have h2 : (max |u| 1) ^ (1 / 3 : ℝ) ≤ 2 * L ^ 13 := by
    have h2L_ge1 : (1 : ℝ) ≤ 2 * L ^ 13 := by
      have : (1 : ℝ) ≤ L ^ 13 := one_le_pow₀ hL1
      linarith
    have hmax_le : max |u| 1 ≤ 2 * L ^ 13 := max_le hu_le h2L_ge1
    calc (max |u| 1) ^ (1 / 3 : ℝ)
        ≤ (2 * L ^ 13) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (le_trans zero_le_one (le_max_right _ _)) hmax_le (by norm_num)
      _ ≤ (2 * L ^ 13) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2L_ge1 (by norm_num)
      _ = 2 * L ^ 13 := Real.rpow_one _
  calc chamberKernelSlice ch c u
      ≤ C_slice * |realCubic c u 1| ^ (-2 / 3 : ℝ) * (max |u| 1) ^ (1 / 3 : ℝ) :=
        hslice_main hfu_ne
    _ ≤ C_slice * (2 * L ^ 8) * (2 * L ^ 13) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hCs_pos.le) h2
          (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _) (by positivity)
    _ = 4 * C_slice * L ^ 21 := by ring

private lemma abs_innerSublattice_sub_vol_any_le (ch : Bool) {c : CubicCoeffs}
    (hc : NoRatRoot c) {B : ℝ} (hB : B0Base c ≤ B) {q : GridBox} (hq : q ∈ goodBoxes c B)
    {z : ℤ × ℤ} (hz_box : z ∈ boxFinset B q) (hz_p : IsPrim2 z)
    {w₁ k₁ k₂ : ℕ} (hw₁ : w₁ ∈ activeDivisors c B q z) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {C_slice : ℝ} (hCs_pos : 0 < C_slice)
    (hslice_u : chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ)) ≤
      4 * C_slice * (Real.log B) ^ 21) :
    |((#(innerSublatticeFinset ch c z ((w₁ * k₁) / Nat.gcd k₂ (w₁ * k₁))
          (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)) : ℕ) : ℝ) -
        ((B / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c ((z.1 : ℝ) / (z.2 : ℝ))) *
          ((1 : ℝ) / (k₁ : ℝ)) * ((Nat.gcd k₂ (w₁ * k₁) : ℝ) / (k₂ : ℝ) ^ 2)| ≤
      132 * (B / (boxYCenter B q) ^ 2) * (Real.log B) ^ (-145 : ℝ) +
        (4800 + 32 * C_slice) * (B / (boxYCenter B q) ^ 2) * (Real.log B) ^ (-89 : ℝ) *
          ((1 : ℝ) / (k₂ : ℝ)) := by
  obtain ⟨hL100, hcoeff, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  set Y : ℝ := boxYCenter B q
  set u : ℝ := (z.1 : ℝ) / (z.2 : ℝ)
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨_, ⟨hY_lo, _⟩, ⟨hz2_lo, _, _⟩, _, ⟨hfu_lo, _⟩, ⟨hMz_lo, _⟩, ⟨hht_lo, _⟩, _⟩ :=
    goodBox_point_invariants hB hq hz_box
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  have hz2_pos : (0 : ℝ) < (z.2 : ℝ) := lt_of_lt_of_le (by positivity) hz2_lo
  have hfu_ne : realCubic c u 1 ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) hfu_lo)
  obtain ⟨hw₁_div, hw₁_lo_max, hw₁_hi⟩ := activeDivisors_w1_bounds hB hq hz_box hw₁
  have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_mem_divisors hw₁_div
  have hw₁_r_pos : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁_pos
  have hk₁_r_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
  have hk₂_r_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr hk₂
  set m : ℕ := w₁ * k₁
  have hm_pos : 1 ≤ m := Nat.mul_pos hw₁_pos hk₁
  set g : ℕ := Nat.gcd k₂ m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right k₂ m
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd_m hm_pos
  have hg_r_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  set L_sub : ℕ := m / g
  have hL_sub_pos : 1 ≤ L_sub := Nat.div_pos (Nat.le_of_dvd hm_pos hg_dvd_m) hg_pos
  have hL_sub_r_pos : (0 : ℝ) < (L_sub : ℝ) := Nat.cast_pos.mpr hL_sub_pos
  have hL_sub_cast : (L_sub : ℝ) = ((w₁ : ℝ) * (k₁ : ℝ)) / (g : ℝ) := by
    rw [eq_div_iff hg_r_pos.ne']
    have hmul : L_sub * g = w₁ * k₁ := Nat.div_mul_cancel hg_dvd_m
    exact_mod_cast hmul
  set R_sub : ℝ := ((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2
  have hR_sub_pos : 0 < R_sub := by dsimp [R_sub]; positivity
  have hvol_eq :
      (volume {η : ℝ × ℝ | chamberDenom ch c (z.1, z.2) η ≤ R_sub}).toReal / (L_sub : ℝ) =
        ((B / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c u) *
          ((1 : ℝ) / (k₁ : ℝ)) * ((g : ℝ) / (k₂ : ℝ) ^ 2) := by
    have hv := volume_chamberStar_vec ch c (z := ((z.1 : ℝ), (z.2 : ℝ))) (R := R_sub)
      hz2_pos.ne' hfu_ne hR_sub_pos.le
    rw [hv, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (chamberKernelSlice_nonneg ch c u)),
      hL_sub_cast]
    dsimp [R_sub, u]
    field_simp [hz2_pos.ne', hw₁_r_pos.ne', hk₁_r_pos.ne', hk₂_r_pos.ne', hg_r_pos.ne']
  rw [← hvol_eq]
  have hw₁_le_2B : (w₁ : ℝ) ≤ 2 * B := by
    have h1 : (1 : ℝ) ≤ L ^ 220 := one_le_pow₀ hL1
    exact hw₁_hi.trans (div_le_self (by positivity) h1)
  have hsqrt_R_le : Real.sqrt R_sub ≤ 2 * B / (L ^ 110 * (k₂ : ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    dsimp [R_sub]
    calc ((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2
        ≤ ((2 * B / L ^ 220) * B) / (k₂ : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw₁_hi hB_pos.le) (sq_nonneg _)
      _ ≤ (2 * B / (L ^ 110 * (k₂ : ℝ))) ^ 2 := by
          have hden : (L ^ 110 * (k₂ : ℝ)) ^ 2 = L ^ 220 * (k₂ : ℝ) ^ 2 := by ring
          rw [div_pow, hden]
          have hnum : (2 * B / L ^ 220) * B / (k₂ : ℝ) ^ 2 =
              (2 * B ^ 2) / (L ^ 220 * (k₂ : ℝ) ^ 2) := by
            field_simp [hL_pos.ne', hk₂_r_pos.ne']
          rw [hnum]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ B ^ 2 := sq_nonneg B
          linarith
  have hz2_sq_lo : (1 / 4 : ℝ) * Y ^ 2 ≤ (z.2 : ℝ) ^ 2 := by
    calc (1 / 4 : ℝ) * Y ^ 2 = ((1 / 2 : ℝ) * Y) ^ 2 := by ring
      _ ≤ (z.2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hz2_lo 2
  by_cases hgt : 2 * R_sub < (L_sub : ℝ) ^ 2
  · rw [card_innerSublatticeFinset_eq_zero_of_gt ch hc hz_p hgt, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hL_sub_r_pos.le)]
    have hsqrt_le_L : Real.sqrt (2 * R_sub) ≤ (L_sub : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hL_sub_r_pos.le, hgt.le⟩
    have hv := volume_chamberStar_vec ch c (z := ((z.1 : ℝ), (z.2 : ℝ))) (R := R_sub)
      hz2_pos.ne' hfu_ne hR_sub_pos.le
    rw [hv, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (chamberKernelSlice_nonneg ch c u))]
    have hvol_le : (R_sub / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c u ≤
        16 * C_slice * L ^ 21 * (R_sub / Y ^ 2) := by
      have h1 : R_sub / (z.2 : ℝ) ^ 2 ≤ 4 * (R_sub / Y ^ 2) := by
        calc R_sub / (z.2 : ℝ) ^ 2 ≤ R_sub / ((1 / 4 : ℝ) * Y ^ 2) :=
              div_le_div_of_nonneg_left hR_sub_pos.le (by positivity) hz2_sq_lo
          _ = 4 * (R_sub / Y ^ 2) := by field_simp [hY_pos.ne']
      calc (R_sub / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c u
          ≤ (4 * (R_sub / Y ^ 2)) * (4 * C_slice * L ^ 21) :=
            mul_le_mul h1 hslice_u (chamberKernelSlice_nonneg ch c u) (by positivity)
        _ = 16 * C_slice * L ^ 21 * (R_sub / Y ^ 2) := by ring
    have hR_div_sqrt : R_sub / Real.sqrt (2 * R_sub) ≤ Real.sqrt R_sub := by
      have h2R_pos : 0 < Real.sqrt (2 * R_sub) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ h2R_pos]
      calc R_sub = Real.sqrt R_sub * Real.sqrt R_sub := (Real.mul_self_sqrt hR_sub_pos.le).symm
        _ ≤ Real.sqrt R_sub * Real.sqrt (2 * R_sub) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    have hmain_B : ((R_sub / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c u) / (L_sub : ℝ) ≤
        32 * C_slice * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ)) := by
      calc ((R_sub / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c u) / (L_sub : ℝ)
          ≤ (16 * C_slice * L ^ 21 * (R_sub / Y ^ 2)) / Real.sqrt (2 * R_sub) :=
            div_le_div₀ (by positivity) hvol_le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le_L
        _ = (16 * C_slice * L ^ 21 / Y ^ 2) * (R_sub / Real.sqrt (2 * R_sub)) := by ring
        _ ≤ (16 * C_slice * L ^ 21 / Y ^ 2) * (2 * B / (L ^ 110 * (k₂ : ℝ))) :=
            mul_le_mul_of_nonneg_left (hR_div_sqrt.trans hsqrt_R_le) (by positivity)
        _ = 32 * C_slice * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ)) := by
            rw [show (-89 : ℝ) = -((89 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
              Real.rpow_natCast]
            field_simp [hY_pos.ne', hL_pos.ne', hk₂_r_pos.ne']
            ring
    have h1_nn : 0 ≤ 132 * (B / Y ^ 2) * L ^ (-145 : ℝ) := by positivity
    have h2_nn : 0 ≤ 4800 * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ)) := by positivity
    linarith
  · push Not at hgt
    refine (abs_card_innerSublatticeFinset_sub_volume_le ch hc hz_p hL_sub_pos hR_sub_pos.le hgt).trans ?_
    -- Bound Sub-error A1: `66 * √(2 R_sub) / L_sub ≤ 132 * (B / Y²) * L^(-145)`
    have herr1 : 66 * Real.sqrt (2 * R_sub) / (L_sub : ℝ) ≤
        132 * (B / Y ^ 2) * L ^ (-145 : ℝ) := by
      have hw₁_lo_Y : Y ^ 4 * L ^ 290 / B ≤ (w₁ : ℝ) := (le_max_right _ _).trans hw₁_lo_max
      have hg_le_k1k2 : (g : ℝ) ≤ (k₁ : ℝ) * (k₂ : ℝ) := by
        have hg_le_k2 : g ≤ k₂ := Nat.le_of_dvd hk₂ (Nat.gcd_dvd_left k₂ m)
        calc (g : ℝ) ≤ 1 * (k₂ : ℝ) := by rw [one_mul]; exact_mod_cast hg_le_k2
          _ ≤ (k₁ : ℝ) * (k₂ : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk₁) (by positivity)
      have hsqrt_2R : Real.sqrt (2 * R_sub) ≤
          2 * (w₁ : ℝ) * (B / Y ^ 2) * L ^ (-145 : ℝ) / (k₂ : ℝ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        dsimp [R_sub]
        have hY4 : 2 * (w₁ : ℝ) * B ≤
            (2 * (w₁ : ℝ) * (B / Y ^ 2) * L ^ (-145 : ℝ)) ^ 2 := by
          rw [show (-145 : ℝ) = -((145 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
            Real.rpow_natCast]
          have hrhs : (2 * (w₁ : ℝ) * (B / Y ^ 2) * (L ^ 145)⁻¹) ^ 2 =
              4 * (w₁ : ℝ) * B * ((w₁ : ℝ) / (Y ^ 4 * L ^ 290 / B)) := by
            field_simp [hY_pos.ne', hL_pos.ne', hB_pos.ne']
            ring
          rw [hrhs]
          have hrat : (1 : ℝ) ≤ (w₁ : ℝ) / (Y ^ 4 * L ^ 290 / B) :=
            (one_le_div (by positivity)).mpr hw₁_lo_Y
          calc 2 * (w₁ : ℝ) * B ≤ 4 * (w₁ : ℝ) * B * 1 := by
                rw [mul_one]; linarith [mul_pos hw₁_r_pos hB_pos]
            _ ≤ 4 * (w₁ : ℝ) * B * ((w₁ : ℝ) / (Y ^ 4 * L ^ 290 / B)) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
        calc 2 * (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)
            = (2 * (w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2 := by ring
          _ ≤ (2 * (w₁ : ℝ) * (B / Y ^ 2) * L ^ (-145 : ℝ)) ^ 2 / (k₂ : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hY4 (sq_nonneg _)
          _ = (2 * (w₁ : ℝ) * (B / Y ^ 2) * L ^ (-145 : ℝ) / (k₂ : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      rw [hL_sub_cast]
      calc 66 * Real.sqrt (2 * R_sub) / (((w₁ : ℝ) * (k₁ : ℝ)) / (g : ℝ))
          ≤ 66 * (2 * (w₁ : ℝ) * (B / Y ^ 2) * L ^ (-145 : ℝ) / (k₂ : ℝ)) /
              (((w₁ : ℝ) * (k₁ : ℝ)) / (g : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_2R (by norm_num))
              (by positivity)
        _ = 132 * (B / Y ^ 2) * L ^ (-145 : ℝ) * ((g : ℝ) / ((k₁ : ℝ) * (k₂ : ℝ))) := by
            field_simp [hw₁_r_pos.ne', hk₁_r_pos.ne', hk₂_r_pos.ne', hg_r_pos.ne']
            ring
        _ ≤ 132 * (B / Y ^ 2) * L ^ (-145 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hg_le_k1k2) (by positivity)
        _ = 132 * (B / Y ^ 2) * L ^ (-145 : ℝ) := mul_one _
    -- Bound Sub-error A2
    have herr2 :
        6 * Real.sqrt (coeffBoundLb c * R_sub /
            ((height2 z : ℝ) * |realCubic c (z.1 : ℝ) (z.2 : ℝ)|)) *
            (1 + Real.log (2 + 2 * R_sub)) ≤
          4800 * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ)) := by
      have hcub_eq : |realCubic c (z.1 : ℝ) (z.2 : ℝ)| = ((evalCubic c z.1 z.2).natAbs : ℝ) := by
        have h1 : realCubic c (z.1 : ℝ) (z.2 : ℝ) = (evalCubic c z.1 z.2 : ℝ) := by
          unfold realCubic evalCubic; push_cast; ring
        rw [h1]
        have habs := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (evalCubic c z.1 z.2))
        simp only [Int.cast_abs, Int.cast_natCast] at habs
        exact habs
      rw [hcub_eq]
      have hden_lo : (1 / 32 : ℝ) * L ^ (-12 : ℝ) * Y ^ 4 ≤
          (height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ) := by
        calc (1 / 32 : ℝ) * L ^ (-12 : ℝ) * Y ^ 4
            = ((1 / 2 : ℝ) * Y) * ((1 / 16 : ℝ) * L ^ (-12 : ℝ) * Y ^ 3) := by ring
          _ ≤ (height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ) :=
              mul_le_mul hht_lo hMz_lo (by positivity) (Nat.cast_nonneg _)
      have hclb_le : coeffBoundLb c ≤ L := by
        have := coeffSum_pos c; linarith
      have hsqrt_q :
          Real.sqrt (coeffBoundLb c * R_sub /
            ((height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ))) ≤
            8 * (B / Y ^ 2) * L ^ (-103 : ℝ) * ((1 : ℝ) / (k₂ : ℝ)) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hnum_le : coeffBoundLb c * R_sub ≤
            L * ((2 * B / L ^ 220) * B) / (k₂ : ℝ) ^ 2 := by
          dsimp [R_sub]
          calc coeffBoundLb c * (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)
              = (coeffBoundLb c * ((w₁ : ℝ) * B)) / (k₂ : ℝ) ^ 2 := by ring
            _ ≤ (L * ((2 * B / L ^ 220) * B)) / (k₂ : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hclb_le (mul_le_mul_of_nonneg_right hw₁_hi hB_pos.le)
                    (by positivity) hL_pos.le) (sq_nonneg _)
            _ = L * ((2 * B / L ^ 220) * B) / (k₂ : ℝ) ^ 2 := by ring
        calc coeffBoundLb c * R_sub /
              ((height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ))
            ≤ (L * ((2 * B / L ^ 220) * B) / (k₂ : ℝ) ^ 2) /
                ((1 / 32 : ℝ) * L ^ (-12 : ℝ) * Y ^ 4) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_lo
          _ = 64 * (B / Y ^ 2) ^ 2 * L ^ (-207 : ℝ) / (k₂ : ℝ) ^ 2 := by
              rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num,
                show (-207 : ℝ) = -((207 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg hL_pos.le, Real.rpow_neg hL_pos.le,
                Real.rpow_natCast, Real.rpow_natCast]
              field_simp [hY_pos.ne', hL_pos.ne', hk₂_r_pos.ne']
              ring
          _ ≤ 64 * (B / Y ^ 2) ^ 2 * L ^ (-206 : ℝ) / (k₂ : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by positivity)
          _ = (8 * (B / Y ^ 2) * L ^ (-103 : ℝ) * ((1 : ℝ) / (k₂ : ℝ))) ^ 2 := by
              have hpow : (L ^ (-103 : ℝ)) ^ 2 = L ^ (-206 : ℝ) := by
                rw [← Real.rpow_natCast (L ^ (-103 : ℝ)) 2, ← Real.rpow_mul hL_pos.le]; norm_num
              calc 64 * (B / Y ^ 2) ^ 2 * L ^ (-206 : ℝ) / (k₂ : ℝ) ^ 2
                  = 64 * (B / Y ^ 2) ^ 2 * (L ^ (-103 : ℝ)) ^ 2 / (k₂ : ℝ) ^ 2 := by rw [hpow]
                _ = (8 * (B / Y ^ 2) * L ^ (-103 : ℝ) * ((1 : ℝ) / (k₂ : ℝ))) ^ 2 := by
                    field_simp [hk₂_r_pos.ne']; ring
      have hlog_R : 1 + Real.log (2 + 2 * R_sub) ≤ 100 * L := by
        have hR_le : R_sub ≤ 2 * B ^ 2 := by
          dsimp [R_sub]
          have hk2_ge1 : (1 : ℝ) ≤ (k₂ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk₂)
          calc ((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2 ≤ (w₁ : ℝ) * B :=
                div_le_self (by positivity) hk2_ge1
            _ ≤ (2 * B) * B := mul_le_mul_of_nonneg_right hw₁_le_2B hB_pos.le
            _ = 2 * B ^ 2 := by ring
        have h2R_le : 2 + 2 * R_sub ≤ B ^ 3 := by
          have hB2_ge : (256 : ℝ) ≤ B ^ 2 := by
            calc (256 : ℝ) = 16 ^ 2 := by norm_num
              _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB16 2
          calc 2 + 2 * R_sub ≤ 2 + 4 * B ^ 2 := by linarith
            _ ≤ B ^ 2 + 4 * B ^ 2 := by linarith
            _ = 5 * B ^ 2 := by ring
            _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
            _ = B ^ 3 := by ring
        have hlog1 : Real.log (2 + 2 * R_sub) ≤ 3 * L := by
          have h := Real.log_le_log (by positivity) h2R_le
          rw [Real.log_pow] at h
          dsimp [L]; push_cast at h; exact h
        linarith
      calc 6 * Real.sqrt (coeffBoundLb c * R_sub /
              ((height2 z : ℝ) * ((evalCubic c z.1 z.2).natAbs : ℝ))) *
              (1 + Real.log (2 + 2 * R_sub))
          ≤ 6 * (8 * (B / Y ^ 2) * L ^ (-103 : ℝ) * ((1 : ℝ) / (k₂ : ℝ))) * (100 * L) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hsqrt_q (by norm_num))
              hlog_R
              (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 2 * R_sub)])
              (by positivity)
        _ = 4800 * (B / Y ^ 2) * (L ^ (-103 : ℝ) * L) * ((1 : ℝ) / (k₂ : ℝ)) := by ring
        _ ≤ 4800 * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ)) := by
            have hLp : L ^ (-103 : ℝ) * L ≤ L ^ (-89 : ℝ) := by
              calc L ^ (-103 : ℝ) * L = L ^ (-103 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = L ^ (-102 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
                _ ≤ L ^ (-89 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLp (by positivity)) (by positivity)
    have hCs_nn : 0 ≤ 32 * C_slice * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ)) := by
      positivity
    linarith

set_option maxHeartbeats 800000 in
/-- Pointwise inner double Möbius sieve + box-centering comparison at `(q, z)` (`q ∈ goodBoxes c B`,
`z ∈ (boxFinset B q).filter IsPrim2`): replaces `∑_{w₁ ∈ activeDivisors} #activeInnerPrimFiber` by
`(B / Y²) * chamberKernelSlice ch c (boxSlope B q) * ∑_{w₁ ∈ activeDivisors} innerSieveComplete w₁ (|f_c(z)| / w₁)`
with error `O_c((B / Y²) * (log B)^(-32) * τ₃(|f_c(z)|))`. -/
theorem abs_activeInner_z_sub_sieve_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_pt : ℝ, 0 < C_pt ∧
      ∀ (ch : Bool) {B : ℝ}, B0Base c ≤ B →
        ∀ {q : GridBox}, q ∈ goodBoxes c B →
          ∀ {z : ℤ × ℤ}, z ∈ (boxFinset B q).filter (fun z => IsPrim2 z) →
            |(∑ w₁ ∈ activeDivisors c B q z,
                ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
              (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
                (∑ w₁ ∈ activeDivisors c B q z,
                  innerSieveComplete w₁ ((evalCubic c z.1 z.2).natAbs / w₁))| ≤
              C_pt * (B / (boxYCenter B q) ^ 2) * (Real.log B) ^ (-32 : ℝ) *
                (tau3Nat (evalCubic c z.1 z.2).natAbs : ℝ) := by
  obtain ⟨C_slice, hCs_pos, hslice_main, _⟩ := exists_chamberKernelSlice_le c
  let C_pt : ℝ := 500000 + 50000 * C_slice
  refine ⟨C_pt, by dsimp [C_pt]; positivity, fun ch {B} hB {q} hq {z} hz_filt => ?_⟩
  obtain ⟨hz_box, hz_p⟩ := Finset.mem_filter.mp hz_filt
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  set Y : ℝ := boxYCenter B q
  set S : ℝ := (boxSide B q.k : ℝ)
  set u : ℝ := (z.1 : ℝ) / (z.2 : ℝ)
  set u₀ : ℝ := boxSlope B q
  set M_z : ℕ := (evalCubic c z.1 z.2).natAbs
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨⟨_, hS_le_Y⟩, ⟨hY_lo, hY_hi⟩, ⟨hz2_lo, hz2_hi, hz2_diff⟩, ⟨_, hu_le⟩,
    ⟨hfu_lo, _⟩, ⟨hMz_lo, hMz_hi⟩, _, _⟩ := goodBox_point_invariants hB hq hz_box
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  have hz2_pos : (0 : ℝ) < (z.2 : ℝ) := lt_of_lt_of_le (by positivity) hz2_lo
  have hfu_ne : realCubic c u 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hfu_lo)
  have hM_pos : 1 ≤ M_z :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (evalCubic_ne_zero_of_noRatRoot hc
      (fun h0 => by rw [h0] at hz_p; exact absurd hz_p (by decide))))
  have hslice_u : chamberKernelSlice ch c u ≤ 4 * C_slice * L ^ 21 :=
    chamberKernelSlice_goodBox_le ch hB hCs_pos (fun hf => hslice_main ch hf) hu_le hfu_lo
  set V_z : ℝ := (B / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c u
  set V_0 : ℝ := (B / Y ^ 2) * chamberKernelSlice ch c u₀
  have hVz_nn : 0 ≤ V_z := mul_nonneg (by positivity) (chamberKernelSlice_nonneg ch c u)
  have hz2_sq_lo : (1 / 4 : ℝ) * Y ^ 2 ≤ (z.2 : ℝ) ^ 2 := by
    calc (1 / 4 : ℝ) * Y ^ 2 = ((1 / 2 : ℝ) * Y) ^ 2 := by ring
      _ ≤ (z.2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hz2_lo 2
  have hVz_le : V_z ≤ 16 * C_slice * (B / Y ^ 2) * L ^ 21 := by
    have h1 : B / (z.2 : ℝ) ^ 2 ≤ 4 * (B / Y ^ 2) := by
      calc B / (z.2 : ℝ) ^ 2 ≤ B / ((1 / 4 : ℝ) * Y ^ 2) :=
            div_le_div_of_nonneg_left hB_pos.le (by positivity) hz2_sq_lo
        _ = 4 * (B / Y ^ 2) := by field_simp [hY_pos.ne']
    calc V_z ≤ (4 * (B / Y ^ 2)) * (4 * C_slice * L ^ 21) :=
          mul_le_mul h1 hslice_u (chamberKernelSlice_nonneg ch c u) (by positivity)
      _ = 16 * C_slice * (B / Y ^ 2) * L ^ 21 := by ring
  -- Truncation scales `T = max 1 ⌊L^110⌋₊`, `K = max T (⌊2 B⌋₊ + 1)`
  set T : ℕ := max 1 (Nat.floor (L ^ 110))
  set K : ℕ := max T (Nat.floor (2 * B) + 1)
  have hT_pos : 1 ≤ T := le_max_left 1 _
  have hTK : T ≤ K := le_max_left T _
  have hK_pos : 1 ≤ K := hT_pos.trans hTK
  have hT_le : (T : ℝ) ≤ L ^ 110 := by
    have h1 : (1 : ℝ) ≤ L ^ 110 := one_le_pow₀ hL1
    have hfl : ((Nat.floor (L ^ 110) : ℕ) : ℝ) ≤ L ^ 110 := Nat.floor_le (by positivity)
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le h1 hfl
  have hT_ge : (1 / 2 : ℝ) * L ^ 110 ≤ (T : ℝ) := by
    have h2 : (2 : ℝ) ≤ L ^ 110 := by
      calc (2 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
        _ ≤ L ^ 110 := pow_le_pow_right₀ hL1 (by norm_num)
    have hlt := (Nat.lt_floor_add_one (L ^ 110)).le
    have hle_T : ((Nat.floor (L ^ 110) : ℕ) : ℝ) ≤ (T : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hT_rpow_inv : (T : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * L ^ (-55 : ℝ) := by
    have hlo_pos : 0 < (1 / 2 : ℝ) * L ^ 110 := by positivity
    calc (T : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ((1 / 2 : ℝ) * L ^ 110) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hlo_pos hT_ge (by norm_num)
      _ = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (L ^ (110 : ℕ)) ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * L ^ (-55 : ℝ) := by
          have h1 : (L ^ (110 : ℕ)) ^ (-(1 / 2 : ℝ)) = L ^ (-55 : ℝ) := by
            rw [← Real.rpow_natCast L 110, ← Real.rpow_mul hL_pos.le]; norm_num
          have h2 : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
            have heq : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg_one,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            rw [heq]
            calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          rw [h1]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hlog_K : 1 + Real.log (K : ℝ) ≤ 111 * L := by
    have hK_le : (K : ℝ) ≤ max (L ^ 110) (2 * B + 2) := by
      rw [Nat.cast_max]
      refine max_le_max hT_le ?_
      push_cast
      have := Nat.floor_le (by positivity : 0 ≤ 2 * B)
      linarith
    have h2B_le : 2 * B + 2 ≤ B ^ 2 := by
      have : 16 * B ≤ B ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hB16 hB_pos.le
      linarith
    have hmax_le : max (L ^ 110) (2 * B + 2) ≤ max (L ^ 110) (B ^ 2) :=
      max_le_max le_rfl h2B_le
    rcases le_total (L ^ 110) (B ^ 2) with hcase | hcase
    · have hKB : (K : ℝ) ≤ B ^ 2 := (hK_le.trans hmax_le).trans (max_eq_right hcase).le
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hK_pos) hKB
      rw [Real.log_pow] at hlog; dsimp [L] at *; linarith
    · have hKL : (K : ℝ) ≤ L ^ 110 := (hK_le.trans hmax_le).trans (max_eq_left hcase).le
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hK_pos) hKL
      rw [Real.log_pow] at hlog
      have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
      have h110 : ((110 : ℕ) : ℝ) * Real.log L ≤ 110 * L := by push_cast; linarith
      linarith
  have hlog_T : 1 + Real.log (T : ℝ) ≤ 111 * L := by
    have := Real.log_le_log (Nat.cast_pos.mpr hT_pos) (Nat.cast_le.mpr hTK)
    linarith
  have hlog_Mz : 1 + Real.log (M_z : ℝ) ≤ 45 * L := by
    have hY_le_sqB : Y ≤ Real.sqrt B :=
      hY_hi.trans (div_le_self (Real.sqrt_nonneg B) (one_le_pow₀ hL1))
    have hY3_le : Y ^ 3 ≤ B ^ 2 := by
      have hY_le_B : Y ≤ B := hY_le_sqB.trans (by
        have h1 : 1 ≤ Real.sqrt B := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        calc Real.sqrt B ≤ Real.sqrt B * Real.sqrt B := by
              conv_lhs => rw [← mul_one (Real.sqrt B)]
              exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg B)
          _ = B := Real.mul_self_sqrt hB_pos.le)
      calc Y ^ 3 = Y ^ 2 * Y := by ring
        _ ≤ (Real.sqrt B) ^ 2 * B :=
            mul_le_mul (pow_le_pow_left₀ hY_pos.le hY_le_sqB 2) hY_le_B hY_pos.le (by positivity)
        _ = B ^ 2 := by rw [Real.sq_sqrt hB_pos.le, sq]
    have h8_le : 8 * L ^ 41 ≤ B ^ 42 := by
      have hL_le_B : L ≤ B := (Real.log_le_sub_one_of_pos hB_pos).trans (by linarith)
      calc 8 * L ^ 41 ≤ B * B ^ 41 :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ hL_pos.le hL_le_B 41) (by positivity) hB_pos.le
        _ = B ^ 42 := by ring
    have hMz_le_B44 : (M_z : ℝ) ≤ B ^ 44 := by
      calc (M_z : ℝ) ≤ 8 * L ^ 41 * Y ^ 3 := hMz_hi
        _ ≤ B ^ 42 * B ^ 2 := mul_le_mul h8_le hY3_le (by positivity) (by positivity)
        _ = B ^ 44 := by ring
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hM_pos) hMz_le_B44
    rw [Real.log_pow] at hlog; dsimp [L] at *; linarith
  have hact_sub : activeDivisors c B q z ⊆ M_z.divisors := fun w₁ hw₁ =>
    (activeDivisors_w1_bounds hB hq hz_box hw₁).1
  -- Pointwise inner sieve comparison for each `w₁ ∈ activeDivisors c B q z`
  have hw₁_pt : ∀ w₁ ∈ activeDivisors c B q z,
      |((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ) -
          V_z * innerSieveComplete w₁ (M_z / w₁)| ≤
        (16000 + 200 * C_slice) * (B / Y ^ 2) * L ^ (-45 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) +
          (600000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-35 : ℝ) *
            ((#((M_z / w₁).divisors) : ℕ) : ℝ) +
          64 * C_slice * (B / Y ^ 2) * L ^ (-34 : ℝ) *
            (∑ k₁ ∈ (M_z / w₁).divisors,
              (1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ)) := by
    intro w₁ hw₁
    obtain ⟨hw₁_div, hw₁_lo_max, hw₁_hi⟩ := activeDivisors_w1_bounds hB hq hz_box hw₁
    have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_mem_divisors hw₁_div
    have hw₁_r_pos : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁_pos
    have hw₁_le_2B : (w₁ : ℝ) ≤ 2 * B :=
      hw₁_hi.trans (div_le_self (by positivity) (one_le_pow₀ hL1))
    have hK_ub : 2 * (w₁ : ℝ) * B ≤ (K : ℝ) ^ 2 := by
      have h2B_le_K : 2 * B ≤ (K : ℝ) := by
        have h1 : 2 * B ≤ ((Nat.floor (2 * B) + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.lt_floor_add_one (2 * B)).le
        exact h1.trans (Nat.cast_le.mpr (le_max_right T _))
      calc 2 * (w₁ : ℝ) * B ≤ 2 * (2 * B) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₁_le_2B zero_le_two) hB_pos.le
        _ = (2 * B) ^ 2 := by ring
        _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2B_le_K 2
    rw [activeInnerPrimFiber_moebius_split ch hc hz_p hw₁_div hTK hK_ub]
    set w₂ : ℕ := M_z / w₁
    set MainSum : ℝ :=
      ∑ k₂ ∈ Finset.Icc 1 T, ((μ k₂ : ℤ) : ℝ) *
        ∑ k₁ ∈ w₂.divisors, ((μ k₁ : ℤ) : ℝ) *
          ((#(innerSublatticeFinset ch c z ((w₁ * k₁) / Nat.gcd k₂ (w₁ * k₁))
              (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)) : ℕ) : ℝ)
    set TailK2 : ℝ :=
      ∑ k₂ ∈ Finset.Icc (T + 1) K, ((μ k₂ : ℤ) : ℝ) *
        ((#(((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
            (fun η => w1Nat c z η = w₁)).filter
            (fun η => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2)) : ℕ) : ℝ)
    set MainVol : ℝ :=
      ∑ k₂ ∈ Finset.Icc 1 T, ((μ k₂ : ℤ) : ℝ) *
        ∑ k₁ ∈ w₂.divisors, ((μ k₁ : ℤ) : ℝ) *
          (V_z * ((1 : ℝ) / (k₁ : ℝ)) * ((Nat.gcd k₂ (w₁ * k₁) : ℝ) / (k₂ : ℝ) ^ 2))
    -- 1. Bound `|TailK2|`
    have hTail_le : |TailK2| ≤
        (16000 + 200 * C_slice) * (B / Y ^ 2) * L ^ (-45 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) := by
      have hw₁_lo_Y : Y ^ 4 * L ^ 290 / B ≤ (w₁ : ℝ) := (le_max_right _ _).trans hw₁_lo_max
      have hsqrt_w1 : Real.sqrt (2 * (w₁ : ℝ) * B) / (w₁ : ℝ) ≤
          2 * (B / Y ^ 2) * L ^ (-145 : ℝ) := by
        rw [div_le_iff₀ hw₁_r_pos, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [show (-145 : ℝ) = -((145 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
          Real.rpow_natCast]
        have hrhs : (2 * (B / Y ^ 2) * (L ^ 145)⁻¹ * (w₁ : ℝ)) ^ 2 =
            4 * (w₁ : ℝ) * B * ((w₁ : ℝ) / (Y ^ 4 * L ^ 290 / B)) := by
          field_simp [hY_pos.ne', hL_pos.ne', hB_pos.ne']; ring
        rw [hrhs]
        have hrat : (1 : ℝ) ≤ (w₁ : ℝ) / (Y ^ 4 * L ^ 290 / B) :=
          (one_le_div (by positivity)).mpr hw₁_lo_Y
        calc 2 * (w₁ : ℝ) * B ≤ 4 * (w₁ : ℝ) * B * 1 := by
              rw [mul_one]; linarith [mul_pos hw₁_r_pos hB_pos]
          _ ≤ 4 * (w₁ : ℝ) * B * ((w₁ : ℝ) / (Y ^ 4 * L ^ 290 / B)) :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
      have hk2_tail_pt : ∀ k₂ ∈ Finset.Icc (T + 1) K,
          |((μ k₂ : ℤ) : ℝ) *
            ((#(((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
                (fun η => w1Nat c z η = w₁)).filter
                (fun η => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2)) : ℕ) : ℝ)| ≤
            2 * V_z * ((Nat.gcd k₂ w₁ : ℝ) / (k₂ : ℝ) ^ 2) +
              132 * (B / Y ^ 2) * L ^ (-145 : ℝ) * ((Nat.gcd k₂ w₁ : ℝ) / (k₂ : ℝ)) := by
        intro k₂ hk₂
        have hk₂_pos : 1 ≤ k₂ := by have := (Finset.mem_Icc.mp hk₂).1; omega
        have hk₂_r_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr hk₂_pos
        rw [abs_mul, Nat.abs_cast]
        refine (mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_moebius_le_one_real k₂)).trans ?_
        have hcard1 :
            ((#(((innerSublatticeFinset ch c z w₁ ((w₁ : ℝ) * B)).filter
                (fun η => w1Nat c z η = w₁)).filter
                (fun η => (k₂ : ℤ) ∣ η.1 ∧ (k₂ : ℤ) ∣ η.2)) : ℕ) : ℝ) ≤
              ((#(innerSublatticeFinset ch c z (w₁ / Nat.gcd k₂ w₁)
                (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_filter_k2_dvd_le ch hc hz_p hw₁_pos hk₂_pos)
        set g₀ := Nat.gcd k₂ w₁
        have hg₀_dvd : g₀ ∣ w₁ := Nat.gcd_dvd_right k₂ w₁
        have hg₀_pos : 1 ≤ g₀ := Nat.pos_of_dvd_of_pos hg₀_dvd hw₁_pos
        have hg₀_r_pos : (0 : ℝ) < (g₀ : ℝ) := Nat.cast_pos.mpr hg₀_pos
        set L₀ := w₁ / g₀
        have hL₀_pos : 1 ≤ L₀ := Nat.div_pos (Nat.le_of_dvd hw₁_pos hg₀_dvd) hg₀_pos
        have hL₀_cast : (L₀ : ℝ) = (w₁ : ℝ) / (g₀ : ℝ) := by
          rw [eq_div_iff hg₀_r_pos.ne']
          exact_mod_cast Nat.div_mul_cancel hg₀_dvd
        set R₀ : ℝ := ((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2
        have hcard2 := card_innerSublatticeFinset_le ch hc hz_p hL₀_pos (R := R₀) (by positivity)
        have hv := volume_chamberStar_vec ch c (z := ((z.1 : ℝ), (z.2 : ℝ))) (R := R₀)
          hz2_pos.ne' hfu_ne (by positivity)
        rw [hv, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (chamberKernelSlice_nonneg ch c u)),
          hL₀_cast] at hcard2
        have hrew1 : 2 * ((R₀ / (z.2 : ℝ) ^ 2) * chamberKernelSlice ch c u) /
            ((w₁ : ℝ) / (g₀ : ℝ)) = 2 * V_z * ((g₀ : ℝ) / (k₂ : ℝ) ^ 2) := by
          dsimp [R₀, V_z, u]
          field_simp [hz2_pos.ne', hw₁_r_pos.ne', hk₂_r_pos.ne', hg₀_r_pos.ne']
        have hrew2 : 66 * Real.sqrt (2 * R₀) / ((w₁ : ℝ) / (g₀ : ℝ)) =
            66 * (Real.sqrt (2 * (w₁ : ℝ) * B) / (w₁ : ℝ)) * ((g₀ : ℝ) / (k₂ : ℝ)) := by
          dsimp [R₀]
          rw [show 2 * (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2) = (2 * (w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2 by ring,
            Real.sqrt_div (by positivity), Real.sqrt_sq hk₂_r_pos.le]
          field_simp [hw₁_r_pos.ne', hk₂_r_pos.ne', hg₀_r_pos.ne']
        rw [hrew1, hrew2] at hcard2
        have h2_le : 66 * (Real.sqrt (2 * (w₁ : ℝ) * B) / (w₁ : ℝ)) * ((g₀ : ℝ) / (k₂ : ℝ)) ≤
            132 * (B / Y ^ 2) * L ^ (-145 : ℝ) * ((g₀ : ℝ) / (k₂ : ℝ)) := by
          calc 66 * (Real.sqrt (2 * (w₁ : ℝ) * B) / (w₁ : ℝ)) * ((g₀ : ℝ) / (k₂ : ℝ))
              ≤ 66 * (2 * (B / Y ^ 2) * L ^ (-145 : ℝ)) * ((g₀ : ℝ) / (k₂ : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsqrt_w1 (by norm_num)) (by positivity)
            _ = 132 * (B / Y ^ 2) * L ^ (-145 : ℝ) * ((g₀ : ℝ) / (k₂ : ℝ)) := by ring
        exact (hcard1.trans hcard2).trans (add_le_add le_rfl h2_le)
      have hsum_tail := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk2_tail_pt)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_tail
      have hsub_Icc : Finset.Icc (T + 1) K ⊆ Finset.Icc 1 K :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      have h1_sum : (∑ k₂ ∈ Finset.Icc (T + 1) K, (Nat.gcd k₂ w₁ : ℝ) / (k₂ : ℝ) ^ 2) ≤
          4 * L ^ (-110 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) := by
        refine (sum_gcd_tail_inv_sq_le hw₁_pos hT_pos).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        calc 2 / (T : ℝ) ≤ 2 / ((1 / 2 : ℝ) * L ^ 110) :=
              div_le_div_of_nonneg_left zero_le_two (by positivity) hT_ge
          _ = 4 * L ^ (-110 : ℝ) := by
              rw [show (-110 : ℝ) = -((110 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
                Real.rpow_natCast]
              field_simp [hL_pos.ne']; ring
      have h2_sum : (∑ k₂ ∈ Finset.Icc (T + 1) K, (Nat.gcd k₂ w₁ : ℝ) / (k₂ : ℝ)) ≤
          111 * L * ((#(w₁.divisors) : ℕ) : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity).trans ?_
        exact (sum_gcd_Icc_inv_le hw₁_pos hK_pos).trans
          (mul_le_mul_of_nonneg_right hlog_K (Nat.cast_nonneg _))
      refine hsum_tail.trans ?_
      have ht1 : 2 * V_z * (4 * L ^ (-110 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ)) ≤
          200 * C_slice * (B / Y ^ 2) * L ^ (-45 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) := by
        have hLp : L ^ 21 * L ^ (-110 : ℝ) ≤ L ^ (-45 : ℝ) := by
          rw [← Real.rpow_natCast L 21, ← Real.rpow_add hL_pos]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        calc 2 * V_z * (4 * L ^ (-110 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ))
            ≤ 2 * (16 * C_slice * (B / Y ^ 2) * L ^ 21) *
                (4 * L ^ (-110 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVz_le zero_le_two) (by positivity)
          _ = 128 * C_slice * (B / Y ^ 2) * (L ^ 21 * L ^ (-110 : ℝ)) *
                ((#(w₁.divisors) : ℕ) : ℝ) := by ring
          _ ≤ 200 * C_slice * (B / Y ^ 2) * L ^ (-45 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) := by
              have h128 : 128 * C_slice ≤ 200 * C_slice := by linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul
                  (mul_le_mul_of_nonneg_right h128 (by positivity))
                  hLp (by positivity) (by positivity))
                (Nat.cast_nonneg _)
      have ht2 : 132 * (B / Y ^ 2) * L ^ (-145 : ℝ) * (111 * L * ((#(w₁.divisors) : ℕ) : ℝ)) ≤
          16000 * (B / Y ^ 2) * L ^ (-45 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) := by
        have hLp : L ^ (-145 : ℝ) * L ≤ L ^ (-45 : ℝ) := by
          calc L ^ (-145 : ℝ) * L = L ^ (-145 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = L ^ (-144 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
            _ ≤ L ^ (-45 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        calc 132 * (B / Y ^ 2) * L ^ (-145 : ℝ) * (111 * L * ((#(w₁.divisors) : ℕ) : ℝ))
            = 14652 * (B / Y ^ 2) * (L ^ (-145 : ℝ) * L) * ((#(w₁.divisors) : ℕ) : ℝ) := by ring
          _ ≤ 16000 * (B / Y ^ 2) * L ^ (-45 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul
                  (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                  hLp (by positivity) (by positivity))
                (Nat.cast_nonneg _)
      calc 2 * V_z * ∑ k₂ ∈ Finset.Icc (T + 1) K, (Nat.gcd k₂ w₁ : ℝ) / (k₂ : ℝ) ^ 2 +
            132 * (B / Y ^ 2) * L ^ (-145 : ℝ) *
              ∑ k₂ ∈ Finset.Icc (T + 1) K, (Nat.gcd k₂ w₁ : ℝ) / (k₂ : ℝ)
          ≤ 2 * V_z * (4 * L ^ (-110 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ)) +
              132 * (B / Y ^ 2) * L ^ (-145 : ℝ) *
                (111 * L * ((#(w₁.divisors) : ℕ) : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1_sum (by positivity))
              (mul_le_mul_of_nonneg_left h2_sum (by positivity))
        _ ≤ 200 * C_slice * (B / Y ^ 2) * L ^ (-45 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) +
              16000 * (B / Y ^ 2) * L ^ (-45 : ℝ) * ((#(w₁.divisors) : ℕ) : ℝ) :=
            add_le_add ht1 ht2
        _ = (16000 + 200 * C_slice) * (B / Y ^ 2) * L ^ (-45 : ℝ) *
              ((#(w₁.divisors) : ℕ) : ℝ) := by ring
    -- 2. Bound `|MainSum - MainVol|`
    have hMain_diff : |MainSum - MainVol| ≤
        (600000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-35 : ℝ) * ((#(w₂.divisors) : ℕ) : ℝ) := by
      have hdiff_eq : MainSum - MainVol =
          ∑ k₂ ∈ Finset.Icc 1 T, ((μ k₂ : ℤ) : ℝ) *
            ∑ k₁ ∈ w₂.divisors, ((μ k₁ : ℤ) : ℝ) *
              (((#(innerSublatticeFinset ch c z ((w₁ * k₁) / Nat.gcd k₂ (w₁ * k₁))
                  (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)) : ℕ) : ℝ) -
                (V_z * ((1 : ℝ) / (k₁ : ℝ)) * ((Nat.gcd k₂ (w₁ * k₁) : ℝ) / (k₂ : ℝ) ^ 2))) := by
        dsimp [MainSum, MainVol]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        ring
      rw [hdiff_eq]
      have hk2_pt : ∀ k₂ ∈ Finset.Icc 1 T,
          |((μ k₂ : ℤ) : ℝ) *
            ∑ k₁ ∈ w₂.divisors, ((μ k₁ : ℤ) : ℝ) *
              (((#(innerSublatticeFinset ch c z ((w₁ * k₁) / Nat.gcd k₂ (w₁ * k₁))
                  (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)) : ℕ) : ℝ) -
                (V_z * ((1 : ℝ) / (k₁ : ℝ)) * ((Nat.gcd k₂ (w₁ * k₁) : ℝ) / (k₂ : ℝ) ^ 2)))| ≤
            ((#(w₂.divisors) : ℕ) : ℝ) *
              (132 * (B / Y ^ 2) * L ^ (-145 : ℝ) +
                (4800 + 32 * C_slice) * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ))) := by
        intro k₂ hk₂
        have hk₂_pos : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one_real k₂)).trans ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k₁ ∈ w₂.divisors,
              |((μ k₁ : ℤ) : ℝ) *
                (((#(innerSublatticeFinset ch c z ((w₁ * k₁) / Nat.gcd k₂ (w₁ * k₁))
                    (((w₁ : ℝ) * B) / (k₂ : ℝ) ^ 2)) : ℕ) : ℝ) -
                  (V_z * ((1 : ℝ) / (k₁ : ℝ)) *
                    ((Nat.gcd k₂ (w₁ * k₁) : ℝ) / (k₂ : ℝ) ^ 2)))|
            ≤ ∑ _k₁ ∈ w₂.divisors,
                (132 * (B / Y ^ 2) * L ^ (-145 : ℝ) +
                  (4800 + 32 * C_slice) * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ))) := by
              refine Finset.sum_le_sum fun k₁ hk₁ => ?_
              rw [abs_mul]
              refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one_real k₁)).trans ?_
              exact abs_innerSublattice_sub_vol_any_le ch hc hB hq hz_box hz_p hw₁
                (Nat.pos_of_mem_divisors hk₁) hk₂_pos hCs_pos hslice_u
          _ = ((#(w₂.divisors) : ℕ) : ℝ) *
                (132 * (B / Y ^ 2) * L ^ (-145 : ℝ) +
                  (4800 + 32 * C_slice) * (B / Y ^ 2) * L ^ (-89 : ℝ) * ((1 : ℝ) / (k₂ : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk2_pt)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
      have h1 : (T : ℝ) * (132 * (B / Y ^ 2) * L ^ (-145 : ℝ)) ≤
          132 * (B / Y ^ 2) * L ^ (-35 : ℝ) := by
        calc (T : ℝ) * (132 * (B / Y ^ 2) * L ^ (-145 : ℝ))
            ≤ L ^ 110 * (132 * (B / Y ^ 2) * L ^ (-145 : ℝ)) :=
              mul_le_mul_of_nonneg_right hT_le (by positivity)
          _ = 132 * (B / Y ^ 2) * (L ^ (110 : ℕ) * L ^ (-145 : ℝ)) := by ring
          _ = 132 * (B / Y ^ 2) * L ^ (-35 : ℝ) := by
              rw [← Real.rpow_natCast L 110, ← Real.rpow_add hL_pos]; norm_num
      have h2 : ((4800 + 32 * C_slice) * (B / Y ^ 2) * L ^ (-89 : ℝ)) *
          (∑ k₂ ∈ Finset.Icc 1 T, (1 : ℝ) / (k₂ : ℝ)) ≤
          (540000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-35 : ℝ) := by
        have hharm := (sum_harmonic_Icc_le hT_pos).trans hlog_T
        have hLp : L ^ (-89 : ℝ) * L ≤ L ^ (-35 : ℝ) := by
          calc L ^ (-89 : ℝ) * L = L ^ (-89 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = L ^ (-88 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
            _ ≤ L ^ (-35 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        calc ((4800 + 32 * C_slice) * (B / Y ^ 2) * L ^ (-89 : ℝ)) *
              (∑ k₂ ∈ Finset.Icc 1 T, (1 : ℝ) / (k₂ : ℝ))
            ≤ ((4800 + 32 * C_slice) * (B / Y ^ 2) * L ^ (-89 : ℝ)) * (111 * L) :=
              mul_le_mul_of_nonneg_left hharm (by positivity)
          _ = (532800 + 3552 * C_slice) * (B / Y ^ 2) * (L ^ (-89 : ℝ) * L) := by ring
          _ ≤ (540000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-35 : ℝ) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                hLp (by positivity) (by positivity)
      calc ((#(w₂.divisors) : ℕ) : ℝ) *
            ((T : ℝ) * (132 * (B / Y ^ 2) * L ^ (-145 : ℝ)) +
              (4800 + 32 * C_slice) * (B / Y ^ 2) * L ^ (-89 : ℝ) *
                ∑ k₂ ∈ Finset.Icc 1 T, (1 : ℝ) / (k₂ : ℝ))
          ≤ ((#(w₂.divisors) : ℕ) : ℝ) *
              (132 * (B / Y ^ 2) * L ^ (-35 : ℝ) +
                (540000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-35 : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg _)
        _ = (132 + (540000 + 4000 * C_slice)) *
              ((B / Y ^ 2) * L ^ (-35 : ℝ) * ((#(w₂.divisors) : ℕ) : ℝ)) := by ring
        _ ≤ (600000 + 4000 * C_slice) *
              ((B / Y ^ 2) * L ^ (-35 : ℝ) * ((#(w₂.divisors) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (600000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-35 : ℝ) *
              ((#(w₂.divisors) : ℕ) : ℝ) := by ring
    -- 3. Bound `|MainVol - V_z * innerSieveComplete w₁ w₂|` (`k₂ > T` completion)
    have hVol_comp : |MainVol - V_z * innerSieveComplete w₁ w₂| ≤
        64 * C_slice * (B / Y ^ 2) * L ^ (-34 : ℝ) *
          (∑ k₁ ∈ w₂.divisors, (1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ)) := by
      have hMainVol_eq : MainVol =
          V_z * ∑ k₁ ∈ w₂.divisors,
            (((μ k₁ : ℤ) : ℝ) / (k₁ : ℝ)) *
              (∑ k₂ ∈ Finset.Icc 1 T, innerK2Term (w₁ * k₁) k₂) := by
        dsimp [MainVol]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
        have hk₂_ne : k₂ ≠ 0 := by have := (Finset.mem_Icc.mp hk₂).1; omega
        unfold innerK2Term
        simp only [hk₂_ne, ↓reduceIte]
        ring
      have hSieve_eq : innerSieveComplete w₁ w₂ =
          ∑ k₁ ∈ w₂.divisors,
            (((μ k₁ : ℤ) : ℝ) / (k₁ : ℝ)) * innerK2Complete (w₁ * k₁) := by
        rw [innerSieveComplete_eq_divisor_sum (by omega : w₁ ≠ 0), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        exact (innerK2Complete_term_eq_gammaInner (by omega : w₁ ≠ 0)
          (Nat.pos_of_mem_divisors hk₁).ne').symm
      rw [hMainVol_eq, hSieve_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg hVz_nn]
      have hk1_comp : ∀ k₁ ∈ w₂.divisors,
          |(((μ k₁ : ℤ) : ℝ) / (k₁ : ℝ)) * (∑ k₂ ∈ Finset.Icc 1 T, innerK2Term (w₁ * k₁) k₂) -
            (((μ k₁ : ℤ) : ℝ) / (k₁ : ℝ)) * innerK2Complete (w₁ * k₁)| ≤
            4 * L ^ (-55 : ℝ) * ((1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ)) := by
        intro k₁ hk₁
        have hk₁_pos : 1 ≤ k₁ := Nat.pos_of_mem_divisors hk₁
        rw [← mul_sub, abs_mul, abs_div, abs_of_pos (Nat.cast_pos.mpr hk₁_pos : (0 : ℝ) < (k₁ : ℝ))]
        have hmoeb : |((μ k₁ : ℤ) : ℝ)| / (k₁ : ℝ) ≤ 1 / (k₁ : ℝ) :=
          div_le_div_of_nonneg_right (abs_moebius_le_one_real k₁) (Nat.cast_nonneg _)
        have hk2_tail := abs_sum_innerK2_sub_le (Nat.mul_pos hw₁_pos hk₁_pos) hT_pos
        have hd_sum : (∑ d ∈ (w₁ * k₁).divisors, (d : ℝ) ^ (-(1 / 2 : ℝ))) ≤
            ((#((w₁ * k₁).divisors) : ℕ) : ℝ) := by
          calc ∑ d ∈ (w₁ * k₁).divisors, (d : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ ∑ _d ∈ (w₁ * k₁).divisors, (1 : ℝ) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
                exact (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans
                  (by simp)
            _ = ((#((w₁ * k₁).divisors) : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        calc (|((μ k₁ : ℤ) : ℝ)| / (k₁ : ℝ)) *
              |(∑ k₂ ∈ Finset.Icc 1 T, innerK2Term (w₁ * k₁) k₂) - innerK2Complete (w₁ * k₁)|
            ≤ (1 / (k₁ : ℝ)) *
                (2 * (2 * L ^ (-55 : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ)) :=
              mul_le_mul hmoeb
                (hk2_tail.trans (mul_le_mul
                  (mul_le_mul_of_nonneg_left hT_rpow_inv zero_le_two)
                  hd_sum (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
                  (by positivity)))
                (abs_nonneg _) (by positivity)
          _ = 4 * L ^ (-55 : ℝ) * ((1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ)) := by ring
      calc V_z * |∑ k₁ ∈ w₂.divisors,
              ((((μ k₁ : ℤ) : ℝ) / (k₁ : ℝ)) * (∑ k₂ ∈ Finset.Icc 1 T, innerK2Term (w₁ * k₁) k₂) -
                (((μ k₁ : ℤ) : ℝ) / (k₁ : ℝ)) * innerK2Complete (w₁ * k₁))|
          ≤ (16 * C_slice * (B / Y ^ 2) * L ^ 21) *
              (4 * L ^ (-55 : ℝ) *
                ∑ k₁ ∈ w₂.divisors, (1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ)) := by
            refine mul_le_mul hVz_le ?_ (abs_nonneg _) (by positivity)
            rw [Finset.mul_sum]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk1_comp)
        _ = 64 * C_slice * (B / Y ^ 2) * (L ^ (21 : ℕ) * L ^ (-55 : ℝ)) *
              ∑ k₁ ∈ w₂.divisors, (1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ) := by ring
        _ = 64 * C_slice * (B / Y ^ 2) * L ^ (-34 : ℝ) *
              ∑ k₁ ∈ w₂.divisors, (1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast L 21, ← Real.rpow_add hL_pos]; norm_num
    -- Combine the 3 bounds at `w₁`
    have htri : |(MainSum + TailK2) - V_z * innerSieveComplete w₁ w₂| ≤
        |TailK2| + |MainSum - MainVol| + |MainVol - V_z * innerSieveComplete w₁ w₂| := by
      have hsplit : (MainSum + TailK2) - V_z * innerSieveComplete w₁ w₂ =
          TailK2 + (MainSum - MainVol) + (MainVol - V_z * innerSieveComplete w₁ w₂) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    exact htri.trans (add_le_add (add_le_add hTail_le hMain_diff) hVol_comp)
  -- Sum `hw₁_pt` over `w₁ ∈ activeDivisors c B q z ⊆ M_z.divisors`
  have hsum_sieve :
      |(∑ w₁ ∈ activeDivisors c B q z, ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
        V_z * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁))| ≤
      (490000 + 35000 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hw₁_pt)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at h1
    have hs1 : (∑ w₁ ∈ activeDivisors c B q z, ((#(w₁.divisors) : ℕ) : ℝ)) ≤ (tau3Nat M_z : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun _ _ _ => Nat.cast_nonneg _).trans ?_
      unfold tau3Nat; push_cast; exact le_rfl
    have hs2 : (∑ w₁ ∈ activeDivisors c B q z, ((#((M_z / w₁).divisors) : ℕ) : ℝ)) ≤
        (tau3Nat M_z : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun _ _ _ => Nat.cast_nonneg _).trans ?_
      exact (sum_divisors_card_quot_eq_tau3Nat hM_pos).le
    have hs3 : (∑ w₁ ∈ activeDivisors c B q z,
        ∑ k₁ ∈ (M_z / w₁).divisors, (1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ)) ≤
        45 * L * (tau3Nat M_z : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hact_sub
        fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity).trans ?_
      rw [sum_divisors_quot_divisors hM_pos
        (fun m k₁ => (1 / (k₁ : ℝ)) * ((#(m.divisors) : ℕ) : ℝ))]
      have hm_pt : ∀ m ∈ M_z.divisors,
          (∑ k₁ ∈ m.divisors, (1 / (k₁ : ℝ)) * ((#(m.divisors) : ℕ) : ℝ)) ≤
            45 * L * ((#(m.divisors) : ℕ) : ℝ) := by
        intro m hm
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hm_sub : m.divisors ⊆ Finset.Icc 1 M_z := by
          intro k₁ hk₁
          have hk1_pos := Nat.pos_of_mem_divisors hk₁
          have hk1_le : k₁ ≤ M_z :=
            Nat.le_of_dvd hM_pos ((Nat.dvd_of_mem_divisors hk₁).trans (Nat.dvd_of_mem_divisors hm))
          exact Finset.mem_Icc.mpr ⟨hk1_pos, hk1_le⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hm_sub fun _ _ _ => by positivity).trans
          ((sum_harmonic_Icc_le hM_pos).trans hlog_Mz)
      calc ∑ m ∈ M_z.divisors, ∑ k₁ ∈ m.divisors, (1 / (k₁ : ℝ)) * ((#(m.divisors) : ℕ) : ℝ)
          ≤ ∑ m ∈ M_z.divisors, 45 * L * ((#(m.divisors) : ℕ) : ℝ) := Finset.sum_le_sum hm_pt
        _ = 45 * L * ∑ m ∈ M_z.divisors, ((#(m.divisors) : ℕ) : ℝ) := by rw [← Finset.mul_sum]
        _ = 45 * L * (tau3Nat M_z : ℝ) := by unfold tau3Nat; push_cast; rfl
    have hL45 : L ^ (-45 : ℝ) ≤ L ^ (-33 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hL35 : L ^ (-35 : ℝ) ≤ L ^ (-33 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hL34 : L ^ (-34 : ℝ) * L = L ^ (-33 : ℝ) := by
      calc L ^ (-34 : ℝ) * L = L ^ (-34 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (-33 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    refine h1.trans ?_
    have hb1 : (16000 + 200 * C_slice) * (B / Y ^ 2) * L ^ (-45 : ℝ) *
        (∑ w₁ ∈ activeDivisors c B q z, ((#(w₁.divisors) : ℕ) : ℝ)) ≤
        (16000 + 200 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL45 (by positivity)) hs1
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    have hb2 : (600000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-35 : ℝ) *
        (∑ w₁ ∈ activeDivisors c B q z, ((#((M_z / w₁).divisors) : ℕ) : ℝ)) ≤
        (60000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) := by
      -- Note: 600000 * L^(-35) ≤ 60000 * L^(-33) since L ≥ 100!
      have h600 : 600000 * L ^ (-35 : ℝ) ≤ 60000 * L ^ (-33 : ℝ) := by
        have h10 : (10 : ℝ) * L ^ (-35 : ℝ) ≤ L ^ (-33 : ℝ) := by
          calc (10 : ℝ) * L ^ (-35 : ℝ) ≤ L * L ^ (-35 : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = L ^ (1 : ℝ) * L ^ (-35 : ℝ) := by rw [Real.rpow_one]
            _ = L ^ (-34 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
            _ ≤ L ^ (-33 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        calc 600000 * L ^ (-35 : ℝ) = 60000 * (10 * L ^ (-35 : ℝ)) := by ring
          _ ≤ 60000 * L ^ (-33 : ℝ) := mul_le_mul_of_nonneg_left h10 (by norm_num)
      have hcoef : (600000 + 4000 * C_slice) * L ^ (-35 : ℝ) ≤
          (60000 + 4000 * C_slice) * L ^ (-33 : ℝ) := by
        have hc2 : 4000 * C_slice * L ^ (-35 : ℝ) ≤ 4000 * C_slice * L ^ (-33 : ℝ) :=
          mul_le_mul_of_nonneg_left hL35 (by positivity)
        linarith
      calc (600000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-35 : ℝ) *
            (∑ w₁ ∈ activeDivisors c B q z, ((#((M_z / w₁).divisors) : ℕ) : ℝ))
          = ((600000 + 4000 * C_slice) * L ^ (-35 : ℝ)) * (B / Y ^ 2) *
              (∑ w₁ ∈ activeDivisors c B q z, ((#((M_z / w₁).divisors) : ℕ) : ℝ)) := by ring
        _ ≤ ((60000 + 4000 * C_slice) * L ^ (-33 : ℝ)) * (B / Y ^ 2) * (tau3Nat M_z : ℝ) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right hcoef (by positivity))
              hs2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = (60000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) := by ring
    have hb3 : 64 * C_slice * (B / Y ^ 2) * L ^ (-34 : ℝ) *
        (∑ w₁ ∈ activeDivisors c B q z,
          ∑ k₁ ∈ (M_z / w₁).divisors, (1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ)) ≤
        2880 * C_slice * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) := by
      calc 64 * C_slice * (B / Y ^ 2) * L ^ (-34 : ℝ) *
            (∑ w₁ ∈ activeDivisors c B q z,
              ∑ k₁ ∈ (M_z / w₁).divisors, (1 / (k₁ : ℝ)) * ((#((w₁ * k₁).divisors) : ℕ) : ℝ))
          ≤ 64 * C_slice * (B / Y ^ 2) * L ^ (-34 : ℝ) * (45 * L * (tau3Nat M_z : ℝ)) :=
            mul_le_mul_of_nonneg_left hs3 (by positivity)
        _ = 2880 * C_slice * (B / Y ^ 2) * (L ^ (-34 : ℝ) * L) * (tau3Nat M_z : ℝ) := by ring
        _ = 2880 * C_slice * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) := by rw [hL34]
    have hpos_f : (0 : ℝ) ≤ (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) := by positivity
    calc _ ≤ (16000 + 200 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) +
            (60000 + 4000 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) +
            2880 * C_slice * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) :=
          add_le_add (add_le_add hb1 hb2) hb3
      _ ≤ (490000 + 35000 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) := by
          linarith [mul_nonneg hCs_pos.le hpos_f]
  -- 4. Box-centering error `|(V_z - V_0) * ∑ innerSieveComplete|`
  have hbox_center :
      |V_z * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁)) -
        V_0 * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁))| ≤
      (16 + 16 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) := by
    rw [← sub_mul, abs_mul]
    have hs_abs : |∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁)| ≤
        (tau3Nat M_z : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle1 : (∑ w₁ ∈ activeDivisors c B q z, |innerSieveComplete w₁ (M_z / w₁)|) ≤
          ∑ w₁ ∈ activeDivisors c B q z, ((#((M_z / w₁).divisors) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun w₁ hw₁ =>
          abs_innerSieveComplete_le_divisors (Nat.pos_of_mem_divisors (hact_sub hw₁))
      exact hle1.trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun _ _ _ => Nat.cast_nonneg _).trans
          (sum_divisors_card_quot_eq_tau3Nat hM_pos).le)
    have hV_diff : |V_z - V_0| ≤ (16 + 16 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) := by
      have hv_split : V_z - V_0 =
          (B / (z.2 : ℝ) ^ 2 - B / Y ^ 2) * chamberKernelSlice ch c u +
            (B / Y ^ 2) * (chamberKernelSlice ch c u - chamberKernelSlice ch c u₀) := by
        dsimp [V_z, V_0]; ring
      have hy_diff : |B / (z.2 : ℝ) ^ 2 - B / Y ^ 2| ≤ 4 * (B / Y ^ 2) * L ^ (-400 : ℝ) := by
        have h1 : B / (z.2 : ℝ) ^ 2 - B / Y ^ 2 =
            B * ((Y - (z.2 : ℝ)) * (Y + (z.2 : ℝ))) / ((z.2 : ℝ) ^ 2 * Y ^ 2) := by
          field_simp [hz2_pos.ne', hY_pos.ne']; ring
        have hdiff_y : |Y - (z.2 : ℝ)| ≤ Y / (8 * L ^ 400) := by
          rw [abs_sub_comm]
          calc |(z.2 : ℝ) - Y| ≤ S / 2 := hz2_diff
            _ ≤ (Y / (4 * L ^ 400)) / 2 := div_le_div_of_nonneg_right hS_le_Y zero_le_two
            _ = Y / (8 * L ^ 400) := by ring
        have hsum_y : |Y + (z.2 : ℝ)| ≤ 3 * Y := by
          rw [abs_of_pos (by linarith)]; linarith
        have hden_pos : 0 < (z.2 : ℝ) ^ 2 * Y ^ 2 := by positivity
        rw [h1, abs_div, abs_mul, abs_mul, abs_of_pos hB_pos, abs_of_pos hden_pos]
        calc B * (|Y - (z.2 : ℝ)| * |Y + (z.2 : ℝ)|) / ((z.2 : ℝ) ^ 2 * Y ^ 2)
            ≤ B * ((Y / (8 * L ^ 400)) * (3 * Y)) / (((1 / 4 : ℝ) * Y ^ 2) * Y ^ 2) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul hdiff_y hsum_y (abs_nonneg _) (by positivity)) hB_pos.le)
                (by positivity)
                (mul_le_mul_of_nonneg_right hz2_sq_lo (sq_nonneg Y))
          _ ≤ 4 * (B / Y ^ 2) * L ^ (-400 : ℝ) := by
              rw [show (-400 : ℝ) = -((400 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
                Real.rpow_natCast]
              have hrew : B * ((Y / (8 * L ^ 400)) * (3 * Y)) / (((1 / 4 : ℝ) * Y ^ 2) * Y ^ 2) =
                  (3 / 2 : ℝ) * (B / Y ^ 2) * (L ^ 400)⁻¹ := by
                field_simp [hY_pos.ne', hL_pos.ne']; ring
              rw [hrew]
              have : (0 : ℝ) ≤ (B / Y ^ 2) * (L ^ 400)⁻¹ := by positivity
              linarith
      have hsl_sub := abs_chamberKernelSlice_sub_le ch hB hq hz_box
      rw [hv_split]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (chamberKernelSlice_nonneg ch c u),
        abs_of_pos (by positivity : 0 < B / Y ^ 2)]
      have hterm1 : |B / (z.2 : ℝ) ^ 2 - B / Y ^ 2| * chamberKernelSlice ch c u ≤
          16 * C_slice * (B / Y ^ 2) * L ^ (-33 : ℝ) := by
        have hLp : L ^ (-400 : ℝ) * L ^ 21 ≤ L ^ (-33 : ℝ) := by
          rw [← Real.rpow_natCast L 21, ← Real.rpow_add hL_pos]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        calc |B / (z.2 : ℝ) ^ 2 - B / Y ^ 2| * chamberKernelSlice ch c u
            ≤ (4 * (B / Y ^ 2) * L ^ (-400 : ℝ)) * (4 * C_slice * L ^ 21) :=
              mul_le_mul hy_diff hslice_u (chamberKernelSlice_nonneg ch c u) (by positivity)
          _ = 16 * C_slice * (B / Y ^ 2) * (L ^ (-400 : ℝ) * L ^ 21) := by ring
          _ ≤ 16 * C_slice * (B / Y ^ 2) * L ^ (-33 : ℝ) :=
              mul_le_mul_of_nonneg_left hLp (by positivity)
      have hterm2 : (B / Y ^ 2) * |chamberKernelSlice ch c u - chamberKernelSlice ch c u₀| ≤
          16 * (B / Y ^ 2) * L ^ (-33 : ℝ) := by
        have hL45 : L ^ (-45 : ℝ) ≤ L ^ (-33 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        calc (B / Y ^ 2) * |chamberKernelSlice ch c u - chamberKernelSlice ch c u₀|
            ≤ (B / Y ^ 2) * (8 * L ^ (-45 : ℝ)) :=
              mul_le_mul_of_nonneg_left hsl_sub (by positivity)
          _ = 8 * (B / Y ^ 2) * L ^ (-45 : ℝ) := by ring
          _ ≤ 16 * (B / Y ^ 2) * L ^ (-33 : ℝ) :=
              mul_le_mul (by linarith [show (0 : ℝ) < B / Y ^ 2 by positivity]) hL45
                (by positivity) (by positivity)
      linarith
    exact mul_le_mul hV_diff hs_abs (abs_nonneg _) (by positivity)
  -- Final triangle inequality at `(q, z)`
  have hfinal_tri :
      |(∑ w₁ ∈ activeDivisors c B q z, ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
        V_0 * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁))| ≤
      |(∑ w₁ ∈ activeDivisors c B q z, ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
        V_z * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁))| +
      |V_z * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁)) -
        V_0 * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁))| := by
    have hsplit :
        (∑ w₁ ∈ activeDivisors c B q z, ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
          V_0 * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁)) =
        ((∑ w₁ ∈ activeDivisors c B q z, ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
          V_z * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁))) +
        (V_z * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁)) -
          V_0 * (∑ w₁ ∈ activeDivisors c B q z, innerSieveComplete w₁ (M_z / w₁))) := by ring
    rw [hsplit]; exact abs_add_le _ _
  have hL33_le_32 : L ^ (-33 : ℝ) ≤ L ^ (-32 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  refine hfinal_tri.trans ((add_le_add hsum_sieve hbox_center).trans ?_)
  dsimp [C_pt]
  have hcoef : (490016 + 35016 * C_slice) * L ^ (-33 : ℝ) ≤
      (500000 + 50000 * C_slice) * L ^ (-32 : ℝ) :=
    mul_le_mul (by linarith) hL33_le_32 (by positivity) (by positivity)
  calc (490000 + 35000 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ) +
        (16 + 16 * C_slice) * (B / Y ^ 2) * L ^ (-33 : ℝ) * (tau3Nat M_z : ℝ)
      = ((490016 + 35016 * C_slice) * L ^ (-33 : ℝ)) * (B / Y ^ 2) * (tau3Nat M_z : ℝ) := by ring
    _ ≤ ((500000 + 50000 * C_slice) * L ^ (-32 : ℝ)) * (B / Y ^ 2) * (tau3Nat M_z : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
          (Nat.cast_nonneg _)
    _ = (500000 + 50000 * C_slice) * (B / Y ^ 2) * L ^ (-32 : ℝ) * (tau3Nat M_z : ℝ) := by ring

/-- Global inner sieve comparison over all `q ∈ goodBoxes c B` and `z ∈ (boxFinset B q).filter IsPrim2`:
`|activeInnerSum ch c B - boxCenterSieveSum ch c B| ≤ C_in * B * (log B)^(-3)`. -/
theorem abs_activeInner_sub_boxCenterSieve_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_in : ℝ, 0 < C_in ∧
      ∀ (ch : Bool) {B : ℝ}, B0Base c ≤ B →
        |activeInnerSum ch c B - boxCenterSieveSum ch c B| ≤
          C_in * B * (Real.log B) ^ (-3 : ℝ) := by
  obtain ⟨C_pt, hCpt_pos, hpt_bd⟩ := abs_activeInner_z_sub_sieve_le hc
  obtain ⟨C_τ3, hCτ3_pos, hsum_τ3⟩ := sum_tau3_cubic_le hc
  refine ⟨3072 * C_pt * C_τ3, by positivity, fun ch {B} hB => ?_⟩
  obtain ⟨hL100, _, _⟩ := log_ge_of_B0Base hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hB
  have hB_pos : 0 < B := by linarith
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hdiff : activeInnerSum ch c B - boxCenterSieveSum ch c B =
      ∑ q ∈ goodBoxes c B,
        ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
          ((∑ w₁ ∈ activeDivisors c B q z, ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
            (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
              (∑ w₁ ∈ activeDivisors c B q z,
                innerSieveComplete w₁ ((evalCubic c z.1 z.2).natAbs / w₁))) := by
    unfold activeInnerSum boxCenterSieveSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdiff]
  let zTerm (z : ℤ × ℤ) : ℝ := (tau3Nat (evalCubic c z.1 z.2).natAbs : ℝ)
  have hq_pt : ∀ q ∈ goodBoxes c B,
      ∀ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
        |(∑ w₁ ∈ activeDivisors c B q z, ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
          (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
            (∑ w₁ ∈ activeDivisors c B q z,
              innerSieveComplete w₁ ((evalCubic c z.1 z.2).natAbs / w₁))| ≤
          16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z := by
    intro q hq z hz
    obtain ⟨hz_box, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, ⟨hY_lo, _⟩, _, _, _, _, ⟨_, hht_hi⟩, _⟩ := goodBox_point_invariants hB hq hz_box
    have hY_pos : 0 < boxYCenter B q := lt_of_lt_of_le (by positivity) hY_lo
    have hht_pos : 0 < (height2 z : ℝ) := by
      have ⟨_, _, _, _, _, _, ⟨hlo, _⟩, _⟩ := goodBox_point_invariants hB hq hz_box
      exact lt_of_lt_of_le (by positivity) hlo
    have hY_inv : 1 / (boxYCenter B q) ^ 2 ≤ 16 * L ^ 26 / (height2 z : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hY_pos) (sq_pos_of_pos hht_pos)]
      calc 1 * (height2 z : ℝ) ^ 2 = (height2 z : ℝ) ^ 2 := one_mul _
        _ ≤ (4 * L ^ 13 * boxYCenter B q) ^ 2 := pow_le_pow_left₀ hht_pos.le hht_hi 2
        _ = 16 * L ^ 26 * (boxYCenter B q) ^ 2 := by ring
    refine (hpt_bd ch hB hq hz).trans ?_
    dsimp [zTerm]
    have h1 : C_pt * (B / (boxYCenter B q) ^ 2) * L ^ (-32 : ℝ) ≤
        16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 := by
      calc C_pt * (B / (boxYCenter B q) ^ 2) * L ^ (-32 : ℝ)
          = C_pt * B * L ^ (-32 : ℝ) * (1 / (boxYCenter B q) ^ 2) := by ring
        _ ≤ C_pt * B * L ^ (-32 : ℝ) * (16 * L ^ 26 / (height2 z : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hY_inv (by positivity)
        _ = 16 * C_pt * B * (L ^ (-32 : ℝ) * L ^ (26 : ℕ)) / (height2 z : ℝ) ^ 2 := by ring
        _ = 16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast L 26, ← Real.rpow_add hL_pos]; norm_num
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hdisj_good : (goodBoxes c B : Set GridBox).PairwiseDisjoint
      (fun q => (boxFinset B q).filter (fun z => IsPrim2 z)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (boxFinset_disjoint (Finset.mem_of_mem_filter q₁ hq₁) (Finset.mem_of_mem_filter q₂ hq₂) hne)
  set a_max : ℕ := Nat.log 2 (Nat.floor B) + 1
  let U_good := (goodBoxes c B).biUnion (fun q => (boxFinset B q).filter (fun z => IsPrim2 z))
  have hU_sub : U_good ⊆ (Finset.Icc 1 a_max).biUnion (fun a => outerZShell (2 ^ a)) := by
    intro z hz
    obtain ⟨q, hq, hz_f⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hz_box, hz_p⟩ := Finset.mem_filter.mp hz_f
    obtain ⟨_, ⟨hY_lo, hY_hi⟩, _, _, _, _, ⟨hht_lo, hht_hi⟩, _⟩ :=
      goodBox_point_invariants hB hq hz_box
    have hY_pos : 0 < boxYCenter B q := lt_of_lt_of_le (by positivity) hY_lo
    have hZ_ge2 : 2 ≤ height2 z := by
      have : (2 : ℝ) ≤ (height2 z : ℝ) := by
        have : (4 : ℝ) ≤ L ^ 1200 := by
          calc (4 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
            _ ≤ L ^ 1200 := pow_le_pow_right₀ hL1 (by norm_num)
        linarith
      exact_mod_cast this
    have hZ_le_B : height2 z ≤ Nat.floor B := by
      refine Nat.le_floor ?_
      have h1 : 4 * L ^ 13 * (Real.sqrt B / L ^ 1200) ≤ Real.sqrt B := by
        have : 4 * L ^ 13 ≤ L ^ 1200 := by
          have h4 : (4 : ℝ) ≤ L ^ 7 := by
            calc (4 : ℝ) ≤ L ^ 1 := by rw [pow_one]; linarith
              _ ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
          calc 4 * L ^ 13 ≤ L ^ 7 * L ^ 13 := mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = L ^ 20 * 1 := by ring
            _ ≤ L ^ 20 * L ^ 1180 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
            _ = L ^ 1200 := by ring
        calc 4 * L ^ 13 * (Real.sqrt B / L ^ 1200)
            = Real.sqrt B * (4 * L ^ 13 / L ^ 1200) := by ring
          _ ≤ Real.sqrt B * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hL_pos 1200)).mpr this)
                (Real.sqrt_nonneg B)
          _ = Real.sqrt B := mul_one _
      have hsqrt_le : Real.sqrt B ≤ B := by
        have h1B : 1 ≤ Real.sqrt B := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        calc Real.sqrt B = Real.sqrt B * 1 := (mul_one _).symm
          _ ≤ Real.sqrt B * Real.sqrt B := mul_le_mul_of_nonneg_left h1B (Real.sqrt_nonneg B)
          _ = B := Real.mul_self_sqrt hB_pos.le
      calc (height2 z : ℝ) ≤ 4 * L ^ 13 * boxYCenter B q := hht_hi
        _ ≤ 4 * L ^ 13 * (Real.sqrt B / L ^ 1200) :=
            mul_le_mul_of_nonneg_left hY_hi (by positivity)
        _ ≤ Real.sqrt B := h1
        _ ≤ B := hsqrt_le
    set a := Nat.log 2 (height2 z)
    have ha_ge1 : 1 ≤ a :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using hZ_ge2)
    have ha_le : a ≤ a_max := (Nat.log_mono_right hZ_le_B).trans (Nat.le_add_right _ 1)
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha_ge1, ha_le⟩,
      mem_outerZShell.mpr ⟨hz_p, Nat.pow_log_le_self 2 (by omega),
        by simpa [pow_succ, mul_comm] using
          Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (height2 z)⟩⟩
  have hsum1 :
      |∑ q ∈ goodBoxes c B,
        ∑ z ∈ (boxFinset B q).filter (fun z => IsPrim2 z),
          ((∑ w₁ ∈ activeDivisors c B q z, ((#(activeInnerPrimFiber ch c B z w₁) : ℕ) : ℝ)) -
            (B / (boxYCenter B q) ^ 2) * chamberKernelSlice ch c (boxSlope B q) *
              (∑ w₁ ∈ activeDivisors c B q z,
                innerSieveComplete w₁ ((evalCubic c z.1 z.2).natAbs / w₁)))| ≤
      ∑ z ∈ U_good, 16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun q _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [Finset.sum_biUnion hdisj_good]
    exact Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun z hz => hq_pt q hq z hz
  have hsum2 :
      ∑ z ∈ U_good, 16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z ≤
        ∑ a ∈ Finset.Icc 1 a_max,
          ∑ z ∈ outerZShell (2 ^ a),
            16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z := by
    have hdisj_sh : (Finset.Icc 1 a_max : Set ℕ).PairwiseDisjoint
        (fun a => outerZShell (2 ^ a)) := fun _ _ _ _ hne => outerZShell_disjoint_two_pow hne
    rw [← Finset.sum_biUnion hdisj_sh]
    exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ => by dsimp [zTerm]; positivity
  have ha_bd : ∀ a ∈ Finset.Icc 1 a_max,
      (∑ z ∈ outerZShell (2 ^ a),
        16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z) ≤
        1024 * C_pt * C_τ3 * B * L ^ (-4 : ℝ) := by
    intro a ha
    obtain ⟨ha1, ha_hi⟩ := Finset.mem_Icc.mp ha
    have h2a_pos : 1 ≤ 2 * 2 ^ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2a_le_8B : ((2 * 2 ^ a : ℕ) : ℝ) ≤ 8 * B := by
      have hfl_pos : 1 ≤ Nat.floor B := Nat.le_floor (by push_cast; linarith)
      have ha_sub : a - 1 ≤ Nat.log 2 (Nat.floor B) := by dsimp [a_max] at ha_hi; omega
      have hpow_le : 2 ^ (a - 1) ≤ Nat.floor B :=
        (Nat.pow_le_pow_right (by norm_num) ha_sub).trans (Nat.pow_log_le_self 2 (by omega))
      have hmul4 : 2 * 2 ^ a = 4 * 2 ^ (a - 1) := by
        cases a with
        | zero => omega
        | succ n => simp [pow_succ]; ring
      rw [hmul4, Nat.cast_mul, Nat.cast_ofNat]
      have : ((2 ^ (a - 1) : ℕ) : ℝ) ≤ B :=
        (Nat.cast_le.mpr hpow_le).trans (Nat.floor_le hB_pos.le)
      linarith
    have hlog_2a : 1 + Real.log ((2 * 2 ^ a : ℕ) : ℝ) ≤ 4 * L := by
      have h1 : Real.log ((2 * 2 ^ a : ℕ) : ℝ) ≤ Real.log (8 * B) :=
        Real.log_le_log (by exact_mod_cast h2a_pos) h2a_le_8B
      rw [Real.log_mul (by norm_num) hB_pos.ne'] at h1
      have hlog8 : Real.log 8 ≤ L := by
        calc Real.log 8 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
          _ ≤ Real.log B := Real.log_le_log (by norm_num) hB16
      linarith
    have hz_pt : ∀ z ∈ outerZShell (2 ^ a),
        16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z ≤
          (16 * C_pt * B * L ^ (-6 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) * zTerm z := by
      intro z hz
      have hlo : ((2 ^ a : ℕ) : ℝ) ≤ (height2 z : ℝ) :=
        Nat.cast_le.mpr (mem_outerZShell.mp hz).2.1
      have h2a_r_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h2a_r_pos)
          (pow_le_pow_left₀ h2a_r_pos.le hlo 2))
        (Nat.cast_nonneg _)
    calc ∑ z ∈ outerZShell (2 ^ a),
          16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z
        ≤ ∑ z ∈ outerZShell (2 ^ a),
            (16 * C_pt * B * L ^ (-6 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) * zTerm z :=
          Finset.sum_le_sum hz_pt
      _ = (16 * C_pt * B * L ^ (-6 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            ∑ z ∈ outerZShell (2 ^ a), zTerm z := by rw [← Finset.mul_sum]
      _ ≤ (16 * C_pt * B * L ^ (-6 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            (C_τ3 * ((2 * 2 ^ a : ℕ) : ℝ) ^ 2 *
              (1 + Real.log ((2 * 2 ^ a : ℕ) : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hτ3 := hsum_τ3 (2 * 2 ^ a) h2a_pos
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
            (fun _ _ _ => Nat.cast_nonneg _)).trans hτ3
          obtain ⟨hp, _, hhi⟩ := mem_outerZShell.mp hz
          have h1 : z.1.natAbs ≤ 2 * 2 ^ a := (le_max_left _ _).trans hhi.le
          have h2 : z.2.natAbs ≤ 2 * 2 ^ a := (le_max_right _ _).trans hhi.le
          have hi1 : |z.1| ≤ ((2 * 2 ^ a : ℕ) : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast h1
          have hi2 : |z.2| ≤ ((2 * 2 ^ a : ℕ) : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast h2
          exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hi1),
              Finset.mem_Icc.mpr (abs_le.mp hi2)⟩, hp⟩
      _ ≤ (16 * C_pt * B * L ^ (-6 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) *
            (C_τ3 * (4 * ((2 ^ a : ℕ) : ℝ) ^ 2) * (4 * L) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsq : ((2 * 2 ^ a : ℕ) : ℝ) ^ 2 = 4 * ((2 ^ a : ℕ) : ℝ) ^ 2 := by
            push_cast; ring
          rw [hsq]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀
              (by linarith [Real.log_nonneg (by exact_mod_cast h2a_pos : (1 : ℝ) ≤ ((2 * 2 ^ a : ℕ) : ℝ))])
              hlog_2a 2)
            (by positivity)
      _ = 1024 * C_pt * C_τ3 * B * L ^ (-4 : ℝ) := by
          have h2a_ne : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
          have hLp : L ^ (-6 : ℝ) * L ^ 2 = L ^ (-4 : ℝ) := by
            rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]; norm_num
          calc (16 * C_pt * B * L ^ (-6 : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) *
                (C_τ3 * (4 * ((2 ^ a : ℕ) : ℝ) ^ 2) * (4 * L) ^ 2)
              = 1024 * C_pt * C_τ3 * B * (L ^ (-6 : ℝ) * L ^ 2) := by
                field_simp [h2a_ne]; ring
            _ = 1024 * C_pt * C_τ3 * B * L ^ (-4 : ℝ) := by rw [hLp]
  have hamax_le : (a_max : ℝ) ≤ 3 * L := by
    have hfl_pos : 1 ≤ Nat.floor B := Nat.le_floor (by push_cast; linarith)
    have hpow_le : ((2 ^ Nat.log 2 (Nat.floor B) : ℕ) : ℝ) ≤ B :=
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le hB_pos.le)
    have hlog_le : (Nat.log 2 (Nat.floor B) : ℝ) * Real.log 2 ≤ L := by
      have h := Real.log_le_log (by positivity) hpow_le
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    have hlog2 := half_le_log_two
    have hn_le : (Nat.log 2 (Nat.floor B) : ℝ) ≤ 2 * L := by
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (Nat.floor B) : ℝ) := Nat.cast_nonneg _
      calc (Nat.log 2 (Nat.floor B) : ℝ)
          = 2 * ((Nat.log 2 (Nat.floor B) : ℝ) * (1 / 2)) := by ring
        _ ≤ 2 * ((Nat.log 2 (Nat.floor B) : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 hnn) zero_le_two
        _ ≤ 2 * L := mul_le_mul_of_nonneg_left hlog_le zero_le_two
    dsimp [a_max]; push_cast; linarith
  calc _ ≤ ∑ a ∈ Finset.Icc 1 a_max,
          ∑ z ∈ outerZShell (2 ^ a),
            16 * C_pt * B * L ^ (-6 : ℝ) / (height2 z : ℝ) ^ 2 * zTerm z := hsum1.trans hsum2
    _ ≤ ∑ _a ∈ Finset.Icc 1 a_max, (1024 * C_pt * C_τ3 * B * L ^ (-4 : ℝ)) :=
        Finset.sum_le_sum ha_bd
    _ = (a_max : ℝ) * (1024 * C_pt * C_τ3 * B * L ^ (-4 : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (3 * L) * (1024 * C_pt * C_τ3 * B * L ^ (-4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hamax_le (by positivity)
    _ = 3072 * C_pt * C_τ3 * B * (L ^ (1 : ℝ) * L ^ (-4 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 3072 * C_pt * C_τ3 * B * L ^ (-3 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num

/-- Master reduction of `#(primChamber ch c B)` to `2 * boxCenterSieveSum ch c B` within
`O_c(B (log B) log (log B))`. -/
theorem abs_card_primChamber_sub_two_boxCenterSieve_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ B₀ C_red : ℝ, B0Base c ≤ B₀ ∧ 0 < C_red ∧
      ∀ (ch : Bool) {B : ℝ}, B₀ ≤ B →
        |((#(primChamber ch c B) : ℕ) : ℝ) - 2 * boxCenterSieveSum ch c B| ≤
          C_red * B * Real.log B * Real.log (Real.log B) := by
  obtain ⟨C_pos, hCpos_pos, hpos_bd⟩ := abs_card_primChamber_sub_two_pos_le hc
  obtain ⟨B₀, C_shave, hB0_base, hCsh_pos, hshave_bd⟩ :=
    abs_card_primChamberPos_sub_activeInner_le hc
  obtain ⟨C_in, hCin_pos, hin_bd⟩ := abs_activeInner_sub_boxCenterSieve_le hc
  refine ⟨B₀, C_pos + 2 * C_shave + 2 * C_in, hB0_base, by positivity, fun ch {B} hB => ?_⟩
  have hBB : B0Base c ≤ B := hB0_base.trans hB
  have hB16 : 16 ≤ B := (sixteen_le_B0Base c).trans hBB
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  obtain ⟨hL100, _, hLL4⟩ := log_ge_of_B0Base hBB
  set L : ℝ := Real.log B
  set LL : ℝ := Real.log (Real.log B)
  have hL_pos : 0 < L := by linarith
  have h1_le_LLL : 1 ≤ L * LL := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ L * LL := mul_le_mul (by linarith) (by linarith) zero_le_one hL_pos.le
  have hLm3_le_LLL : L ^ (-3 : ℝ) ≤ L * LL :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) (by norm_num : (-3 : ℝ) ≤ 0)).trans
      (by simpa using h1_le_LLL)
  have hsplit :
      ((#(primChamber ch c B) : ℕ) : ℝ) - 2 * boxCenterSieveSum ch c B =
        (((#(primChamber ch c B) : ℕ) : ℝ) - 2 * ((#(primChamberPos ch c B) : ℕ) : ℝ)) +
          2 * (((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B) +
          2 * (activeInnerSum ch c B - boxCenterSieveSum ch c B) := by ring
  rw [hsplit]
  have htri :
      |(((#(primChamber ch c B) : ℕ) : ℝ) - 2 * ((#(primChamberPos ch c B) : ℕ) : ℝ)) +
          2 * (((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B) +
          2 * (activeInnerSum ch c B - boxCenterSieveSum ch c B)| ≤
        |((#(primChamber ch c B) : ℕ) : ℝ) - 2 * ((#(primChamberPos ch c B) : ℕ) : ℝ)| +
          2 * |((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B| +
          2 * |activeInnerSum ch c B - boxCenterSieveSum ch c B| := by
    have h2abs : ∀ x : ℝ, |2 * x| = 2 * |x| := fun x => by
      rw [abs_mul, abs_of_pos zero_lt_two]
    refine (abs_add_le _ _).trans ?_
    rw [h2abs]
    refine add_le_add ?_ le_rfl
    refine (abs_add_le _ _).trans ?_
    rw [h2abs]
  refine htri.trans ?_
  have hb1 : |((#(primChamber ch c B) : ℕ) : ℝ) - 2 * ((#(primChamberPos ch c B) : ℕ) : ℝ)| ≤
      C_pos * B * L * LL := by
    calc |((#(primChamber ch c B) : ℕ) : ℝ) - 2 * ((#(primChamberPos ch c B) : ℕ) : ℝ)|
        ≤ C_pos * B * 1 := by rw [mul_one]; exact hpos_bd ch hB1
      _ ≤ C_pos * B * (L * LL) := mul_le_mul_of_nonneg_left h1_le_LLL (by positivity)
      _ = C_pos * B * L * LL := by ring
  have hb2 : 2 * |((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B| ≤
      2 * C_shave * B * L * LL := by
    have h := hshave_bd ch hB
    calc 2 * |((#(primChamberPos ch c B) : ℕ) : ℝ) - activeInnerSum ch c B|
        ≤ 2 * (C_shave * B * L * LL) := mul_le_mul_of_nonneg_left h zero_le_two
      _ = 2 * C_shave * B * L * LL := by ring
  have hb3 : 2 * |activeInnerSum ch c B - boxCenterSieveSum ch c B| ≤
      2 * C_in * B * L * LL := by
    have h := hin_bd ch hBB
    calc 2 * |activeInnerSum ch c B - boxCenterSieveSum ch c B|
        ≤ 2 * (C_in * B * L ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left h zero_le_two
      _ ≤ 2 * (C_in * B * (L * LL)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm3_le_LLL (by positivity))
            zero_le_two
      _ = 2 * C_in * B * L * LL := by ring
  calc _ ≤ C_pos * B * L * LL + 2 * C_shave * B * L * LL + 2 * C_in * B * L * LL :=
        add_le_add (add_le_add hb1 hb2) hb3
    _ = (C_pos + 2 * C_shave + 2 * C_in) * B * L * LL := by ring

end QuinticDelPezzoOneThreeManin
