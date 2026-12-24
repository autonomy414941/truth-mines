module

public import TruthMines.Results.FanoThreefold43Manin.ShavingAssembly

/-!
# Symmetry Folding and Truncated Möbius Reduction for Smooth Fano Threefold No. 4-3

This module combines the four boundary shaving theorems from `LatticeShaving` and `ShavingAssembly`
with pointwise Möbius inversion on `gcd(F₁(x, y), F₂(x, y, z))` truncated at
`K_mob B = ⌊(log B)²⁰⌋₊`, reducing `(openTriplesFinset B).card` (`B ≥ exp 32`) up to
`O(B (log B)² (log log B)²)` to `2` times the truncated congruence sum over
`mainCongruenceTriples B e k`.
-/

open Finset
open scoped Classical

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

/-! ### Subsection 4a: `x ↔ y` Symmetry Folding onto `mainShavedTriples B` -/

private def swapXYTriple (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
    (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  (t.2.1, (t.1, t.2.2))

private lemma swapXYTriple_involutive (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
    swapXYTriple (swapXYTriple t) = t := by
  cases t with | mk x yz => cases yz; rfl

private lemma swapXYTriple_injective : Function.Injective swapXYTriple :=
  Function.Involutive.injective swapXYTriple_involutive

private lemma swapXYTriple_mem_openTriplesFinset {B : ℝ}
    {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)} (ht : t ∈ openTriplesFinset B) :
    swapXYTriple t ∈ openTriplesFinset B := by
  obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hH⟩ := mem_openTriplesFinset_iff.mp ht
  refine mem_openTriplesFinset_iff.mpr ⟨⟨hy, hx, hz, ?_, hnsq⟩, ?_⟩
  · dsimp [swapXYTriple]
    rw [F1Int_swap]
    exact neg_ne_zero.mpr hF1
  · dsimp [swapXYTriple]
    rwa [chartHeightNat_swap]

private lemma K_diag_ge_one {B : ℝ} (hB : Real.exp 32 ≤ B) : 1 ≤ K_diag B := by
  unfold K_diag
  refine Nat.floor_pos.mpr ?_
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]
    exact Real.log_le_log (Real.exp_pos 32) hB
  have h1 : (1 : ℝ) ≤ Real.log B := by linarith
  exact one_le_pow₀ h1

private lemma K_mob_ge_one {B : ℝ} (hB : Real.exp 32 ≤ B) : 1 ≤ K_mob B := by
  unfold K_mob
  refine Nat.floor_pos.mpr ?_
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]
    exact Real.log_le_log (Real.exp_pos 32) hB
  exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B)

private lemma abs_openTriples_sub_two_mainShaved_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      |((openTriplesFinset B).card : ℝ) - 2 * ((mainShavedTriples B).card : ℝ)| ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := card_small_z_cut_folded_le
  obtain ⟨C₂, hC₂, h2⟩ := card_small_x_cut_folded_le
  obtain ⟨C₃, hC₃, h3⟩ := card_near_diag_folded_le
  obtain ⟨C₄, hC₄, h4⟩ := card_small_f1_folded_le
  refine ⟨2 * (C₁ + C₂ + C₃ + C₄), by positivity, ?_⟩
  intro B hB
  have hK1 : 1 ≤ K_diag B := K_diag_ge_one hB
  let S := mainShavedTriples B
  let S_sw := S.image swapXYTriple
  have hS_lt : ∀ t ∈ S, MaxNorm2 t.1 < MaxNorm2 t.2.1 := by
    intro t ht
    obtain ⟨ht_op, _, _, hdiag, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨hx, _, _, _, _⟩, _⟩ := mem_openTriplesFinset_iff.mp ht_op
    have hle : MaxNorm2 t.1 ≤ K_diag B * MaxNorm2 t.1 :=
      le_mul_of_one_le_left (Nat.zero_le _) hK1
    exact lt_of_le_of_lt hle hdiag
  have hS_sub : S ⊆ openTriplesFinset B := Finset.filter_subset _ _
  have hSsw_sub : S_sw ⊆ openTriplesFinset B := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact swapXYTriple_mem_openTriplesFinset (hS_sub hu)
  have hdisj : Disjoint S S_sw := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht2
    have hlt1 := hS_lt (swapXYTriple u) ht1
    have hlt2 := hS_lt u hu
    dsimp [swapXYTriple] at hlt1
    omega
  have hcard_sw : S_sw.card = S.card := Finset.card_image_of_injective S swapXYTriple_injective
  have hunion_sub : S ∪ S_sw ⊆ openTriplesFinset B := Finset.union_subset hS_sub hSsw_sub
  have hcard_union : (S ∪ S_sw).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_sw, two_mul]
  let E₁ := (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ MaxNorm2 t.2.2 ≤ Z_cut B
  let E₂ := (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ Z_cut B < MaxNorm2 t.2.2 ∧ MaxNorm2 t.1 ≤ X_cut B
  let E₃ := (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ Z_cut B < MaxNorm2 t.2.2 ∧
      MaxNorm2 t.2.1 ≤ K_diag B * MaxNorm2 t.1
  let E₄ := (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧ Z_cut B < MaxNorm2 t.2.2 ∧
      (F1Int t.1 t.2.1).natAbs ≤
        K_w B * Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
  let E_fold := E₁ ∪ E₂ ∪ E₃ ∪ E₄
  have hfolded_dichotomy :
      ∀ t ∈ openTriplesFinset B, MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 → t ∉ S → t ∈ E_fold := by
    intro t ht_op hxy hnotS
    by_cases hz : MaxNorm2 t.2.2 ≤ Z_cut B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ht_op, hxy, hz⟩)))
    have hz' : Z_cut B < MaxNorm2 t.2.2 := Nat.lt_of_not_le hz
    by_cases hx : MaxNorm2 t.1 ≤ X_cut B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ht_op, hxy, hz', hx⟩)))
    have hx' : X_cut B < MaxNorm2 t.1 := Nat.lt_of_not_le hx
    by_cases hd : MaxNorm2 t.2.1 ≤ K_diag B * MaxNorm2 t.1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ht_op, hxy, hz', hd⟩))
    have hd' : K_diag B * MaxNorm2 t.1 < MaxNorm2 t.2.1 := Nat.lt_of_not_le hd
    by_cases hf : (F1Int t.1 t.2.1).natAbs ≤
        K_w B * Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht_op, hxy, hz', hf⟩)
    have hf' := Nat.lt_of_not_le hf
    exact False.elim (hnotS (Finset.mem_filter.mpr ⟨ht_op, hz', hx', hd', hf'⟩))
  have hsdiff_sub :
      (openTriplesFinset B) \ (S ∪ S_sw) ⊆ E_fold ∪ E_fold.image swapXYTriple := by
    intro t ht
    obtain ⟨ht_op, hnotU⟩ := Finset.mem_sdiff.mp ht
    have hnotS : t ∉ S := fun h => hnotU (Finset.mem_union_left _ h)
    have hnotSw : t ∉ S_sw := fun h => hnotU (Finset.mem_union_right _ h)
    rcases le_or_gt (MaxNorm2 t.1) (MaxNorm2 t.2.1) with hxy | hyx
    · exact Finset.mem_union_left _ (hfolded_dichotomy t ht_op hxy hnotS)
    · have htsw_op : swapXYTriple t ∈ openTriplesFinset B :=
        swapXYTriple_mem_openTriplesFinset ht_op
      have htsw_le : MaxNorm2 (swapXYTriple t).1 ≤ MaxNorm2 (swapXYTriple t).2.1 := hyx.le
      have htsw_notS : swapXYTriple t ∉ S := fun h =>
        hnotSw (Finset.mem_image.mpr ⟨swapXYTriple t, h, swapXYTriple_involutive t⟩)
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨swapXYTriple t,
          hfolded_dichotomy (swapXYTriple t) htsw_op htsw_le htsw_notS,
          swapXYTriple_involutive t⟩)
  have hdiff_nat :
      (openTriplesFinset B).card - 2 * S.card ≤
        2 * (E₁.card + E₂.card + E₃.card + E₄.card) := by
    have hsc : ((openTriplesFinset B) \ (S ∪ S_sw)).card =
        (openTriplesFinset B).card - 2 * S.card := by
      rw [Finset.card_sdiff_of_subset hunion_sub, hcard_union]
    rw [← hsc]
    have hu1 : ((openTriplesFinset B) \ (S ∪ S_sw)).card ≤
        (E_fold ∪ E_fold.image swapXYTriple).card := Finset.card_le_card hsdiff_sub
    have hu2 : (E_fold ∪ E_fold.image swapXYTriple).card ≤ 2 * E_fold.card := by
      calc (E_fold ∪ E_fold.image swapXYTriple).card
          ≤ E_fold.card + (E_fold.image swapXYTriple).card := Finset.card_union_le _ _
        _ ≤ E_fold.card + E_fold.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * E_fold.card := (two_mul _).symm
    have hu3 : E_fold.card ≤ E₁.card + E₂.card + E₃.card + E₄.card := by
      dsimp [E_fold]
      calc (E₁ ∪ E₂ ∪ E₃ ∪ E₄).card
          ≤ (E₁ ∪ E₂ ∪ E₃).card + E₄.card := Finset.card_union_le _ _
        _ ≤ ((E₁ ∪ E₂).card + E₃.card) + E₄.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (E₁.card + E₂.card + E₃.card) + E₄.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    exact hu1.trans (hu2.trans (Nat.mul_le_mul_left 2 hu3))
  have hge_2S : 2 * S.card ≤ (openTriplesFinset B).card := by
    rw [← hcard_union]; exact Finset.card_le_card hunion_sub
  have habs_eq :
      |((openTriplesFinset B).card : ℝ) - 2 * (S.card : ℝ)| =
        (((openTriplesFinset B).card - 2 * S.card : ℕ) : ℝ) := by
    have hge_r : 2 * (S.card : ℝ) ≤ ((openTriplesFinset B).card : ℝ) := by exact_mod_cast hge_2S
    rw [abs_of_nonneg (sub_nonneg.mpr hge_r), Nat.cast_sub hge_2S, Nat.cast_mul, Nat.cast_ofNat]
  rw [habs_eq]
  calc (((openTriplesFinset B).card - 2 * S.card : ℕ) : ℝ)
      ≤ ((2 * (E₁.card + E₂.card + E₃.card + E₄.card) : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
    _ = 2 * ((E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) + (E₄.card : ℝ)) := by push_cast; ring
    _ ≤ 2 * (C₁ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
            C₂ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
            C₃ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
            C₄ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2) := by
        have b1 := h1 B hB; have b2 := h2 B hB; have b3 := h3 B hB; have b4 := h4 B hB
        linarith
    _ = 2 * (C₁ + C₂ + C₃ + C₄) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by ring

/-! ### Subsection 4b: Pointwise Möbius Cancellation and Tail Reduction -/

private def mobiusTailSet (B : ℝ) (r : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (openTriplesFinset B).filter fun t =>
    MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 ∧
    Z_cut B < MaxNorm2 t.2.2 ∧
    r ∣ Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) ∧
    r * chartHeightNat t.1 t.2.1 t.2.2 ≤ Nat.floor B

private lemma sum_moebius_divisors_eq_zero_of_ge_two {r : ℕ} (hr : 2 ≤ r) :
    (∑ k ∈ r.divisors, (ArithmeticFunction.moebius k : ℝ)) = 0 := by
  have hmz :=
    congrArg (fun f : ArithmeticFunction ℤ => f r) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
  have hr_ne1 : r ≠ 1 := by omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hr_ne1)] at hmz
  have hc := congrArg (Int.cast (R := ℝ)) hmz
  simpa using hc

private lemma abs_mainShaved_sub_mobius_trunc_le_tailSum {B : ℝ} (hB : Real.exp 32 ≤ B) :
    |(∑ e ∈ Finset.Icc 1 (4 * Nat.floor B),
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          (ArithmeticFunction.moebius k : ℝ) * ((mainCongruenceTriples B e k).card : ℝ)) -
      ((mainShavedTriples B).card : ℝ)| ≤
      ∑ r ∈ Finset.Ioc (K_mob B) (Nat.floor B),
        (r.divisors.card : ℝ) * ((mobiusTailSet B r).card : ℝ) := by
  let B_nat := Nat.floor B
  let E_range := Finset.Icc 1 (4 * B_nat)
  let K_range := Finset.Icc 1 (K_mob B)
  let R_tail := Finset.Ioc (K_mob B) B_nat
  have hK1 : 1 ≤ K_diag B := K_diag_ge_one hB
  have hKmob1 : 1 ≤ K_mob B := K_mob_ge_one hB
  have hcard_as_sum (S : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)))
      (hS : S ⊆ openTriplesFinset B) :
      (S.card : ℝ) = ∑ t ∈ openTriplesFinset B, (if t ∈ S then (1 : ℝ) else 0) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
    simp
  have hlhs_swap :
      (∑ e ∈ E_range, ∑ k ∈ K_range,
          (ArithmeticFunction.moebius k : ℝ) * ((mainCongruenceTriples B e k).card : ℝ)) -
        ((mainShavedTriples B).card : ℝ) =
      ∑ t ∈ openTriplesFinset B,
        ((∑ e ∈ E_range, ∑ k ∈ K_range,
            (ArithmeticFunction.moebius k : ℝ) *
              (if t ∈ mainCongruenceTriples B e k then (1 : ℝ) else 0)) -
          (if t ∈ mainShavedTriples B then (1 : ℝ) else 0)) := by
    rw [hcard_as_sum (mainShavedTriples B) (Finset.filter_subset _ _)]
    have h1 :
        (∑ e ∈ E_range, ∑ k ∈ K_range,
          (ArithmeticFunction.moebius k : ℝ) * ((mainCongruenceTriples B e k).card : ℝ)) =
        ∑ t ∈ openTriplesFinset B,
          ∑ e ∈ E_range, ∑ k ∈ K_range,
            (ArithmeticFunction.moebius k : ℝ) *
              (if t ∈ mainCongruenceTriples B e k then (1 : ℝ) else 0) := by
      calc (∑ e ∈ E_range, ∑ k ∈ K_range,
              (ArithmeticFunction.moebius k : ℝ) * ((mainCongruenceTriples B e k).card : ℝ))
          = ∑ e ∈ E_range, ∑ k ∈ K_range,
              ∑ t ∈ openTriplesFinset B,
                (ArithmeticFunction.moebius k : ℝ) *
                  (if t ∈ mainCongruenceTriples B e k then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hcard_as_sum (mainCongruenceTriples B e k) (Finset.filter_subset _ _),
              Finset.mul_sum]
        _ = ∑ e ∈ E_range, ∑ t ∈ openTriplesFinset B,
              ∑ k ∈ K_range,
                (ArithmeticFunction.moebius k : ℝ) *
                  (if t ∈ mainCongruenceTriples B e k then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun e _ => Finset.sum_comm
        _ = ∑ t ∈ openTriplesFinset B, ∑ e ∈ E_range,
              ∑ k ∈ K_range,
                (ArithmeticFunction.moebius k : ℝ) *
                  (if t ∈ mainCongruenceTriples B e k then (1 : ℝ) else 0) :=
            Finset.sum_comm
    rw [h1, ← Finset.sum_sub_distrib]
  have hrhs_swap :
      (∑ r ∈ R_tail, (r.divisors.card : ℝ) * ((mobiusTailSet B r).card : ℝ)) =
      ∑ t ∈ openTriplesFinset B,
        ∑ r ∈ R_tail, (if t ∈ mobiusTailSet B r then (r.divisors.card : ℝ) else 0) := by
    calc (∑ r ∈ R_tail, (r.divisors.card : ℝ) * ((mobiusTailSet B r).card : ℝ))
        = ∑ r ∈ R_tail, ∑ t ∈ openTriplesFinset B,
            (if t ∈ mobiusTailSet B r then (r.divisors.card : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hcard_as_sum (mobiusTailSet B r) (Finset.filter_subset _ _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      _ = _ := Finset.sum_comm
  rw [hlhs_swap, hrhs_swap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht_op => ?_)
  obtain ⟨⟨hx, hy, hz, hF1, _⟩, hH_r⟩ := mem_openTriplesFinset_iff.mp ht_op
  have hH : chartHeightNat t.1 t.2.1 t.2.2 ≤ B_nat := Nat.le_floor hH_r
  have hH_pos : 1 ≤ chartHeightNat t.1 t.2.1 t.2.2 := by
    have hp := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
    have h1 : 1 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hx.maxNorm2_pos hy.maxNorm2_pos) (Nat.one_le_pow 2 _ hz.maxNorm2_pos)
    exact h1.trans hp
  let g := Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
  have hg_bounds := gcd_and_F1Int_le_two_chartHeightNat hz hF1
  have hg_pos : 1 ≤ g := hg_bounds.1
  have hg_le_4B : g ≤ 4 * B_nat := by
    have : g ≤ 2 * chartHeightNat t.1 t.2.1 t.2.2 := hg_bounds.2.1.trans hg_bounds.2.2
    omega
  let inner (e : ℕ) : ℝ :=
    ∑ k ∈ K_range,
      (ArithmeticFunction.moebius k : ℝ) *
        (if t ∈ mainCongruenceTriples B e k then (1 : ℝ) else 0)
  have hdiv_sub : g.divisors ⊆ E_range := by
    intro e he
    obtain ⟨heg, hg0⟩ := Nat.mem_divisors.mp he
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos heg hg_pos,
      (Nat.le_of_dvd hg_pos heg).trans hg_le_4B⟩
  have hsum_div : (∑ e ∈ E_range, inner e) = ∑ e ∈ g.divisors, inner e := by
    symm
    refine Finset.sum_subset hdiv_sub fun e heE he_ndiv => ?_
    dsimp [inner]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : t ∉ mainCongruenceTriples B e k := by
      intro hmem
      obtain ⟨_, _, _, _, _, _, hek_dvd⟩ := Finset.mem_filter.mp hmem
      exact he_ndiv (Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right e k) hek_dvd, by omega⟩)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
  have hg_mem_div : g ∈ g.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hinner_g : inner g = if t ∈ mainShavedTriples B then (1 : ℝ) else 0 := by
    dsimp [inner]
    have h1_mem : 1 ∈ K_range := Finset.mem_Icc.mpr ⟨le_rfl, hKmob1⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have herase_zero :
        (∑ k ∈ K_range.erase 1,
          (ArithmeticFunction.moebius k : ℝ) *
            (if t ∈ mainCongruenceTriples B g k then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      obtain ⟨hk_ne1, hk_mem⟩ := Finset.mem_erase.mp hk
      have hk_ge2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk_mem).1; omega
      have hnot : t ∉ mainCongruenceTriples B g k := by
        intro hmem
        obtain ⟨_, _, _, _, _, _, hgk_dvd⟩ := Finset.mem_filter.mp hmem
        have hle := Nat.le_of_dvd hg_pos hgk_dvd
        have hgt : g < g * k := lt_mul_of_one_lt_right hg_pos (by omega)
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
    rw [herase_zero, add_zero, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul]
    have hiff : t ∈ mainCongruenceTriples B g 1 ↔ t ∈ mainShavedTriples B := by
      simp only [mainCongruenceTriples, mainShavedTriples, Finset.mem_filter]
      refine ⟨fun ⟨hop, h1, h2, h3, h4, _, _⟩ => ⟨hop, h1, h2, h3, h4⟩,
        fun ⟨hop, h1, h2, h3, h4⟩ => ⟨hop, h1, h2, h3, h4, ?_, by dsimp [g]; simp⟩⟩
      rw [chartHeightNumer_eq_gcd_mul]
      exact Nat.mul_le_mul_left g hH
    by_cases hS : t ∈ mainShavedTriples B
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hS)),
          ite_eq_left_of_eq_true _ _ (eq_true hS)]
    · have hnotC : t ∉ mainCongruenceTriples B g 1 := fun hc => hS (hiff.mp hc)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnotC),
          ite_eq_right_of_eq_false _ _ (eq_false hS)]
  rw [hsum_div, ← Finset.add_sum_erase _ _ hg_mem_div, hinner_g, add_sub_cancel_left]
  -- Bound remaining sum over e ∈ g.divisors.erase g by reindexing e ↦ r = g / e
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let f_tail (r : ℕ) : ℝ := if t ∈ mobiusTailSet B r then (r.divisors.card : ℝ) else 0
  have hterm_le : ∀ e ∈ g.divisors.erase g, |inner e| ≤
      (if g / e ∈ R_tail then f_tail (g / e) else 0) := by
    intro e he_er
    obtain ⟨he_ne_g, he_div⟩ := Finset.mem_erase.mp he_er
    obtain ⟨heg, _⟩ := Nat.mem_divisors.mp he_div
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos heg hg_pos
    have he_lt_g : e < g := lt_of_le_of_ne (Nat.le_of_dvd hg_pos heg) he_ne_g
    let r := g / e
    have her : e * r = g := Nat.mul_div_cancel' heg
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt; have : r ≤ 1 := by omega
      have : e * r ≤ e * 1 := Nat.mul_le_mul_left e this
      omega
    let P_base : Prop :=
      Z_cut B < MaxNorm2 t.2.2 ∧
      X_cut B < MaxNorm2 t.1 ∧
      K_diag B * MaxNorm2 t.1 < MaxNorm2 t.2.1 ∧
      K_w B * e < (F1Int t.1 t.2.1).natAbs ∧
      chartHeightNumer t.1 t.2.1 t.2.2 ≤ e * B_nat
    have hinner_eq :
        inner e = (if P_base then (1 : ℝ) else 0) *
          (∑ k ∈ r.divisors.filter (fun k => k ≤ K_mob B),
            (ArithmeticFunction.moebius k : ℝ)) := by
      dsimp [inner]
      rw [Finset.mul_sum]
      have hK_filt :
          K_range.filter (fun k => k ∣ r) = r.divisors.filter (fun k => k ≤ K_mob B) := by
        ext k
        simp only [K_range, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨fun ⟨⟨_, hk_hi⟩, hkr⟩ => ⟨⟨hkr, by omega⟩, hk_hi⟩,
          fun ⟨⟨hkr, _⟩, hk_hi⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hkr (by omega), hk_hi⟩, hkr⟩⟩
      rw [← hK_filt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hmem_iff : t ∈ mainCongruenceTriples B e k ↔ P_base ∧ k ∣ r := by
        simp only [mainCongruenceTriples, Finset.mem_filter, P_base]
        have hdvd_iff : (e * k) ∣ g ↔ k ∣ r := by
          rw [← her]; exact mul_dvd_mul_iff_left (by omega : e ≠ 0)
        exact ⟨fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3, h4, h5⟩, hdvd_iff.mp h6⟩,
          fun ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ => ⟨ht_op, h1, h2, h3, h4, h5, hdvd_iff.mpr h6⟩⟩
      by_cases hP : P_base <;> by_cases hkr : k ∣ r
      · have hm : t ∈ mainCongruenceTriples B e k := hmem_iff.mpr ⟨hP, hkr⟩
        simp [hP, hkr, hm]
      · have hm : t ∉ mainCongruenceTriples B e k := fun h => hkr (hmem_iff.mp h).2
        simp [hkr, hm]
      · have hm : t ∉ mainCongruenceTriples B e k := fun h => hP (hmem_iff.mp h).1
        simp [hP, hm]
      · have hm : t ∉ mainCongruenceTriples B e k := fun h => hP (hmem_iff.mp h).1
        simp [hkr, hm]
    rw [hinner_eq]
    by_cases hP : P_base
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hP), one_mul]
      by_cases hr_le : r ≤ K_mob B
      · have hfilt_all : r.divisors.filter (fun k => k ≤ K_mob B) = r.divisors := by
          refine Finset.filter_true_of_mem fun k hk => ?_
          exact (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hk).1).trans hr_le
        rw [hfilt_all, sum_moebius_divisors_eq_zero_of_ge_two hr_ge2, abs_zero]
        have hnotR : r ∉ R_tail := fun h => by have := (Finset.mem_Ioc.mp h).1; omega
        dsimp [r] at hnotR ⊢
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnotR)]
      · have hr_gt : K_mob B < r := Nat.lt_of_not_le hr_le
        obtain ⟨hz_c, _, hdiag_c, _, hnum_c⟩ := hP
        have hrH_le : r * chartHeightNat t.1 t.2.1 t.2.2 ≤ B_nat := by
          have h1 : e * (r * chartHeightNat t.1 t.2.1 t.2.2) ≤ e * B_nat := by
            calc e * (r * chartHeightNat t.1 t.2.1 t.2.2)
                = (e * r) * chartHeightNat t.1 t.2.1 t.2.2 := (mul_assoc _ _ _).symm
              _ = g * chartHeightNat t.1 t.2.1 t.2.2 := by rw [her]
              _ = chartHeightNumer t.1 t.2.1 t.2.2 := (chartHeightNumer_eq_gcd_mul _ _ _).symm
              _ ≤ e * B_nat := hnum_c
          exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < e)
        have hr_le_B : r ≤ B_nat := by
          calc r = r * 1 := (mul_one r).symm
            _ ≤ r * chartHeightNat t.1 t.2.1 t.2.2 := Nat.mul_le_mul_left r hH_pos
            _ ≤ B_nat := hrH_le
        have hr_in_R : r ∈ R_tail := Finset.mem_Ioc.mpr ⟨hr_gt, hr_le_B⟩
        have hxy_le : MaxNorm2 t.1 ≤ MaxNorm2 t.2.1 :=
          (le_mul_of_one_le_left (Nat.zero_le _) hK1).trans hdiag_c.le
        have hr_dvd_g : r ∣ g := ⟨e, by rw [mul_comm, her]⟩
        have ht_tail : t ∈ mobiusTailSet B r :=
          Finset.mem_filter.mpr ⟨ht_op, hxy_le, hz_c, hr_dvd_g, hrH_le⟩
        dsimp [r] at hr_in_R ht_tail ⊢
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr_in_R)]
        dsimp [f_tail]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ht_tail)]
        calc |(∑ k ∈ (g / e).divisors.filter (fun k => k ≤ K_mob B),
                (ArithmeticFunction.moebius k : ℝ))|
            ≤ ∑ k ∈ (g / e).divisors.filter (fun k => k ≤ K_mob B),
                |(ArithmeticFunction.moebius k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ (g / e).divisors.filter (fun k => k ≤ K_mob B), (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
          _ = (((g / e).divisors.filter (fun k => k ≤ K_mob B)).card : ℝ) := by simp
          _ ≤ ((g / e).divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hP), zero_mul, abs_zero]
      split_ifs with hR
      · dsimp [f_tail]; split_ifs <;> positivity
      · exact le_rfl
  calc (∑ e ∈ g.divisors.erase g, |inner e|)
      ≤ ∑ e ∈ g.divisors.erase g, (if g / e ∈ R_tail then f_tail (g / e) else 0) :=
        Finset.sum_le_sum hterm_le
    _ ≤ ∑ r ∈ R_tail, f_tail r := by
        have hinj : Set.InjOn (fun e => g / e) (g.divisors.erase g : Set ℕ) := by
          intro e₁ he₁ e₂ he₂ heq
          have hd₁ := (Nat.mem_divisors.mp (Finset.mem_erase.mp (Finset.mem_coe.mp he₁)).2).1
          have hd₂ := (Nat.mem_divisors.mp (Finset.mem_erase.mp (Finset.mem_coe.mp he₂)).2).1
          have h1 : e₁ * (g / e₁) = g := Nat.mul_div_cancel' hd₁
          have h2 : e₂ * (g / e₂) = g := Nat.mul_div_cancel' hd₂
          have hpos : 0 < g / e₂ := by
            have he2_pos := Nat.pos_of_dvd_of_pos hd₂ hg_pos
            exact Nat.div_pos (Nat.le_of_dvd hg_pos hd₂) he2_pos
          dsimp at heq
          rw [heq] at h1
          exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
        rw [← Finset.sum_filter, ← Finset.sum_image (f := f_tail) (g := fun e => g / e)
          (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => by
          dsimp [f_tail]; split_ifs <;> positivity)
        intro r hr
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
        exact (Finset.mem_filter.mp he).2

/-! ### Subsection 4c: Multiple-of-`r` 5-Tuple Count (`s5MultTriples`) -/

private def s5MultTriples (r X₀ Z₀ E₀ A₀ : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
  (((intBox2 (2 * X₀)).filter fun x =>
      IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀) ×ˢ
    ((intBox2 (2 * Z₀)).filter fun z =>
      IsCanon2 z ∧ ¬ IsSquare (z.1 * z.2) ∧ Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀) ×ˢ
    Finset.Ico E₀ (2 * E₀)).filter fun t =>
      (r * t.2.2) ∣ (sQuad t.2.1 t.1).natAbs ∧
      A₀ ≤ (sQuad t.2.1 t.1).natAbs / (r * t.2.2) ∧
      (sQuad t.2.1 t.1).natAbs / (r * t.2.2) < 2 * A₀

private def s5MultMinTriples (r X₀ Z₀ E₀ A₀ : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
  let D₀ := min E₀ A₀
  (((intBox2 (2 * X₀)).filter fun x =>
      Int.gcd x.1 x.2 = 1 ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀) ×ˢ
    ((intBox2 (2 * Z₀)).filter fun z =>
      Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ ¬ IsSquare (z.1 * z.2) ∧
        Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀) ×ˢ
    Finset.Ico D₀ (2 * D₀)).filter fun t =>
      ((r * t.2.2 : ℕ) : ℤ) ∣ sQuad t.2.1 t.1 ∧
      (sQuad t.2.1 t.1).natAbs ≤ 4 * (r * E₀) * A₀

private lemma card_s5MultTriples_le_two_min {r : ℕ} (hr : 1 ≤ r) (X₀ Z₀ E₀ A₀ : ℕ) :
    (s5MultTriples r X₀ Z₀ E₀ A₀).card ≤ 2 * (s5MultMinTriples r X₀ Z₀ E₀ A₀).card := by
  let fib (u : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
    {(u.1, u.2.1, u.2.2), (u.1, u.2.1, (sQuad u.2.1 u.1).natAbs / (r * u.2.2))}
  have hsub : s5MultTriples r X₀ Z₀ E₀ A₀ ⊆ (s5MultMinTriples r X₀ Z₀ E₀ A₀).biUnion fib := by
    intro ⟨x, z, e⟩ ht
    obtain ⟨hprod, hre_dvd, ha_lo, ha_hi⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hz_f, he_ico⟩ := Finset.mem_product.mp hprod2
    obtain ⟨hx_box, hx_can, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx_f
    obtain ⟨hz_box, hz_can, hnsq, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz_f
    obtain ⟨he_lo, he_hi⟩ := Finset.mem_Ico.mp he_ico
    dsimp only at hre_dvd ha_lo ha_hi he_lo he_hi hz_can hnsq hx_can hx_lo hx_hi hz_lo hz_hi
    have he_pos : 1 ≤ e := by omega
    have ha_pos : 1 ≤ (sQuad z x).natAbs / (r * e) := by omega
    have hz12 : z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      obtain ⟨h1, h2⟩ := canon2_z_signs_of_not_isSquare hz_can hnsq
      exact ⟨h1, h2.ne'⟩
    let a' := (sQuad z x).natAbs / (r * e)
    have hmul_eq : (r * e) * a' = (sQuad z x).natAbs := Nat.mul_div_cancel' hre_dvd
    have hS_le : (sQuad z x).natAbs ≤ 4 * (r * E₀) * A₀ := by
      rw [← hmul_eq]
      calc (r * e) * a' ≤ (r * (2 * E₀)) * (2 * A₀) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left r (le_of_lt he_hi)) (le_of_lt ha_hi)
        _ = 4 * (r * E₀) * A₀ := by ring
    have hx_min : x ∈ (intBox2 (2 * X₀)).filter
        (fun x => Int.gcd x.1 x.2 = 1 ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀) :=
      Finset.mem_filter.mpr ⟨hx_box, hx_can.1, hx_lo, hx_hi⟩
    have hz_min : z ∈ (intBox2 (2 * Z₀)).filter
        (fun z => Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ ¬ IsSquare (z.1 * z.2) ∧
          Z₀ ≤ MaxNorm2 z ∧ MaxNorm2 z < 2 * Z₀) :=
      Finset.mem_filter.mpr ⟨hz_box, hz_can.1, hz12.1, hz12.2, hnsq, hz_lo, hz_hi⟩
    rcases le_total E₀ A₀ with hEA | hAE
    · have hmin_eq : min E₀ A₀ = E₀ := min_eq_left hEA
      have hu_mem : (x, z, e) ∈ s5MultMinTriples r X₀ Z₀ E₀ A₀ := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx_min, Finset.mem_product.mpr ⟨hz_min, ?_⟩⟩,
           Int.ofNat_dvd_left.mpr hre_dvd, hS_le⟩
        rw [hmin_eq]; exact he_ico
      exact Finset.mem_biUnion.mpr ⟨(x, z, e), hu_mem, by dsimp [fib]; simp⟩
    · have hmin_eq : min E₀ A₀ = A₀ := min_eq_right hAE
      have hra_mul : (r * a') * e = (sQuad z x).natAbs := by
        calc (r * a') * e = (r * e) * a' := by ring
          _ = (sQuad z x).natAbs := hmul_eq
      have hra_dvd : (r * a') ∣ (sQuad z x).natAbs := ⟨e, hra_mul.symm⟩
      have hu_mem : (x, z, a') ∈ s5MultMinTriples r X₀ Z₀ E₀ A₀ := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx_min, Finset.mem_product.mpr ⟨hz_min, ?_⟩⟩,
           Int.ofNat_dvd_left.mpr hra_dvd, hS_le⟩
        rw [hmin_eq]; exact Finset.mem_Ico.mpr ⟨ha_lo, ha_hi⟩
      have hdiv_back : (sQuad z x).natAbs / (r * a') = e := by
        rw [← hra_mul]
        exact Nat.mul_div_right e (Nat.mul_pos hr ha_pos)
      exact Finset.mem_biUnion.mpr ⟨(x, z, a'), hu_mem, by dsimp [fib]; simp [hdiv_back]⟩
  calc (s5MultTriples r X₀ Z₀ E₀ A₀).card
      ≤ ((s5MultMinTriples r X₀ Z₀ E₀ A₀).biUnion fib).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ s5MultMinTriples r X₀ Z₀ E₀ A₀, (fib u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ s5MultMinTriples r X₀ Z₀ E₀ A₀, 2 :=
        Finset.sum_le_sum fun u _ => (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * (s5MultMinTriples r X₀ Z₀ E₀ A₀).card := by simp [mul_comm]

private lemma card_s5MultTriples_le_linear_z {r X₀ Z₀ E₀ A₀ : ℕ}
    (hr : 1 ≤ r) (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀) (hE₀ : 1 ≤ E₀) (hA₀ : 1 ≤ A₀) :
    ((s5MultTriples r X₀ Z₀ E₀ A₀).card : ℝ) ≤
      13824 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
        288 * (X₀ : ℝ) ^ 2 * (min E₀ A₀ : ℝ) := by
  set D₀ := min E₀ A₀
  have hD₀ : 1 ≤ D₀ := le_min hE₀ hA₀
  let S_min := s5MultMinTriples r X₀ Z₀ E₀ A₀
  let S_x2 := S_min.filter fun t => X₀ ≤ t.1.2.natAbs
  let S_x1 := S_min.filter fun t => ¬ X₀ ≤ t.1.2.natAbs
  have hpart : S_min.card = S_x2.card + S_x1.card :=
    (Finset.card_filter_add_card_filter_not (s := S_min) (fun t => X₀ ≤ t.1.2.natAbs)).symm
  have hx1_le_x2 : S_x1.card ≤ S_x2.card := by
    refine Finset.card_le_card_of_injOn
      (fun t => ((t.1.2, t.1.1), (t.2.1.2, t.2.1.1), t.2.2)) ?_ ?_
    · intro ⟨x, z, m⟩ ht
      obtain ⟨htM, hnot2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨hprod, hd_dvd, hS_le⟩ := Finset.mem_filter.mp htM
      obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hz_f, hm_ico⟩ := Finset.mem_product.mp hprod2
      obtain ⟨hx_box, hx_cop, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx_f
      obtain ⟨hz_box, hz_cop, hz1, hz2, hnsq, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz_f
      dsimp only at hnot2 hd_dvd hS_le hx_lo hx_hi hz_lo hz_hi
      have hx1_ge : X₀ ≤ x.1.natAbs := by
        unfold MaxNorm2 at hx_lo
        rcases max_choice x.1.natAbs x.2.natAbs with hm' | hm' <;> omega
      have hMx : MaxNorm2 (x.2, x.1) = MaxNorm2 x := max_comm _ _
      have hMz : MaxNorm2 (z.2, z.1) = MaxNorm2 z := max_comm _ _
      have hs_sw : sQuad (z.2, z.1) (x.2, x.1) = -sQuad z x := by
        unfold sQuad; dsimp; ring
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, hm_ico⟩⟩, ?_, ?_⟩, hx1_ge⟩)
      · refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
        · rw [mem_intBox2_iff] at hx_box ⊢; rwa [hMx]
        · dsimp; rw [Int.gcd_comm]; exact hx_cop
        · rwa [hMx]
        · rwa [hMx]
      · refine Finset.mem_filter.mpr ⟨?_, ?_, hz2, hz1, ?_, ?_, ?_⟩
        · rw [mem_intBox2_iff] at hz_box ⊢; rwa [hMz]
        · dsimp; rw [Int.gcd_comm]; exact hz_cop
        · dsimp; rw [mul_comm]; exact hnsq
        · rwa [hMz]
        · rwa [hMz]
      · dsimp; rw [hs_sw]; exact dvd_neg.mpr hd_dvd
      · dsimp; rw [hs_sw, Int.natAbs_neg]; exact hS_le
    · intro ⟨⟨x₁, x₂⟩, ⟨z₁, z₂⟩, m₁⟩ _ ⟨⟨y₁, y₂⟩, ⟨w₁, w₂⟩, m₂⟩ _ heq
      dsimp at heq
      rcases Prod.mk.inj heq with ⟨hx_eq, hzm_eq⟩
      rcases Prod.mk.inj hx_eq with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hzm_eq with ⟨hz_eq, rfl⟩
      rcases Prod.mk.inj hz_eq with ⟨rfl, rfl⟩
      rfl
  have hS_le_4 : (s5MultTriples r X₀ Z₀ E₀ A₀).card ≤ 4 * S_x2.card := by
    have h2 := card_s5MultTriples_le_two_min hr X₀ Z₀ E₀ A₀
    change (s5MultTriples r X₀ Z₀ E₀ A₀).card ≤ 2 * S_min.card at h2
    omega
  let X_set := (intBox2 (2 * X₀)).filter fun x => Int.gcd x.1 x.2 = 1 ∧ X₀ ≤ x.2.natAbs
  let M_set := Finset.Ico D₀ (2 * D₀)
  let Z_fib (x : ℤ × ℤ) (m : ℕ) : Finset (ℤ × ℤ) :=
    (intBox2 (2 * Z₀)).filter fun z =>
      Int.gcd z.1 z.2 = 1 ∧ ((r * m : ℕ) : ℤ) ∣ sQuad z x ∧
        (sQuad z x).natAbs ≤ 4 * (r * E₀) * A₀
  have hS_x2_sub : S_x2 ⊆
      X_set.biUnion fun x => M_set.biUnion fun m =>
        (Z_fib x m).image fun z => (x, z, m) := by
    intro ⟨x, z, m⟩ ht
    obtain ⟨htM, hx2_ge⟩ := Finset.mem_filter.mp ht
    obtain ⟨hprod, hd_dvd, hS_le⟩ := Finset.mem_filter.mp htM
    obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hz_f, hm_ico⟩ := Finset.mem_product.mp hprod2
    obtain ⟨hx_box, hx_cop, _, _⟩ := Finset.mem_filter.mp hx_f
    obtain ⟨hz_box, hz_cop, _, _, _, _, _⟩ := Finset.mem_filter.mp hz_f
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_box, hx_cop, hx2_ge⟩,
      Finset.mem_biUnion.mpr ⟨m, hm_ico, Finset.mem_image.mpr
        ⟨z, Finset.mem_filter.mpr ⟨hz_box, hz_cop, hd_dvd, hS_le⟩, rfl⟩⟩⟩
  have hX₀_pos_r : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
  have hX₀_sq_pos : (0 : ℝ) < (X₀ : ℝ) ^ 2 := sq_pos_of_pos hX₀_pos_r
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hZ_fib_bound : ∀ x ∈ X_set, ∀ m ∈ M_set,
      ((Z_fib x m).card : ℝ) ≤
        (96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2 := by
    intro x hx m hm
    obtain ⟨_, hx_cop, hx2_ge⟩ := Finset.mem_filter.mp hx
    obtain ⟨hm_lo, _⟩ := Finset.mem_Ico.mp hm
    have hm_pos : 1 ≤ m := hD₀.trans hm_lo
    let d := r * m
    have hd_pos : 1 ≤ d := Nat.mul_pos hr hm_pos
    let α : ℝ := ((x.1 : ℝ) ^ 2) / ((x.2 : ℝ) ^ 2)
    let W₁ : ℝ := (4 * (r : ℝ) * (E₀ : ℝ) * (A₀ : ℝ)) / ((X₀ : ℝ) ^ 2)
    let W₂ : ℝ := 2 * (Z₀ : ℝ)
    have hW₁_pos : 0 < W₁ := by
      dsimp [W₁]
      have : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE₀
      have : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
      positivity
    have hW₂_pos : 0 < W₂ := by
      dsimp [W₂]
      have : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
      positivity
    let L_sub : Set (ℤ × ℤ) := { z | (d : ℤ) ∣ sQuad z x }
    have hsub_shear : Z_fib x m ⊆
        (intShearRect2 α W₁ W₂).filter fun z => z ∈ L_sub ∧ Int.gcd z.1 z.2 = 1 := by
      intro z hz
      obtain ⟨hz_box, hz_cop, hd_dvd, hS_le⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨mem_intShearRect2_iff.mpr ⟨?_, ?_⟩, hd_dvd, hz_cop⟩
      · have hx2_r : (X₀ : ℝ) ≤ (x.2.natAbs : ℝ) := by exact_mod_cast hx2_ge
        have hx2_sq_ge : (X₀ : ℝ) ^ 2 ≤ (x.2 : ℝ) ^ 2 := by
          have habs_sq : (x.2.natAbs : ℝ) ^ 2 = (x.2 : ℝ) ^ 2 := by
            rw [← sq_abs]; simp
          rw [← habs_sq]
          exact pow_le_pow_left₀ (by positivity) hx2_r 2
        have hx2_sq_pos : (0 : ℝ) < (x.2 : ℝ) ^ 2 := lt_of_lt_of_le hX₀_sq_pos hx2_sq_ge
        have hx2_ne : (x.2 : ℝ) ≠ 0 := fun h0 => by simp [h0] at hx2_sq_pos
        have hid : (z.1 : ℝ) - α * (z.2 : ℝ) = -((sQuad z x : ℝ) / ((x.2 : ℝ) ^ 2)) := by
          dsimp [α]; unfold sQuad; field_simp [hx2_ne]; push_cast; ring
        have hS_r : |(sQuad z x : ℝ)| ≤ 4 * (r : ℝ) * (E₀ : ℝ) * (A₀ : ℝ) := by
          have h1 : ((sQuad z x).natAbs : ℝ) = |(sQuad z x : ℝ)| := by simp
          rw [← h1]
          have hc : ((sQuad z x).natAbs : ℝ) ≤ ((4 * (r * E₀) * A₀ : ℕ) : ℝ) := by
            exact_mod_cast hS_le
          push_cast at hc
          linarith
        rw [hid, abs_neg, abs_div, abs_of_pos hx2_sq_pos]
        calc |(sQuad z x : ℝ)| / ((x.2 : ℝ) ^ 2)
            ≤ (4 * (r : ℝ) * (E₀ : ℝ) * (A₀ : ℝ)) / ((x.2 : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hS_r hx2_sq_pos.le
          _ ≤ (4 * (r : ℝ) * (E₀ : ℝ) * (A₀ : ℝ)) / ((X₀ : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) hX₀_sq_pos hx2_sq_ge
      · have hz2_le : z.2.natAbs ≤ 2 * Z₀ :=
          (le_max_right _ _).trans (mem_intBox2_iff.mp hz_box)
        have h1 : |(z.2 : ℝ)| = (z.2.natAbs : ℝ) := by simp
        rw [h1]; dsimp [W₂]; exact_mod_cast hz2_le
    have hlat := card_prim_sublattice_shear_le (L := L_sub) (α := α) hW₁_pos hW₂_pos hd_pos
      (by simp [L_sub, sQuad])
      (fun {u w} hu hw => by
        show (d : ℤ) ∣ sQuad (u.1 + w.1, u.2 + w.2) x
        have : sQuad (u.1 + w.1, u.2 + w.2) x = sQuad u x + sQuad w x := by
          unfold sQuad; dsimp; ring
        rw [this]; exact dvd_add hu hw)
      (fun {u w} hu hw => by
        show (d : ℤ) ∣ sQuad (u.1 - w.1, u.2 - w.2) x
        have : sQuad (u.1 - w.1, u.2 - w.2) x = sQuad u x - sQuad w x := by
          unfold sQuad; dsimp; ring
        rw [this]; exact dvd_sub hu hw)
      (fun {u w} hu hw => sQuad_sublattice_det_dvd hx_cop hu hw)
    have hd_ge_r : (r : ℝ) * (D₀ : ℝ) ≤ (d : ℝ) := by
      dsimp [d]; push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm_lo) hr_pos_r.le
    have hD₀_pos_r : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos_r.ne'
    calc ((Z_fib x m).card : ℝ)
        ≤ (((intShearRect2 α W₁ W₂).filter fun z => z ∈ L_sub ∧ Int.gcd z.1 z.2 = 1).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_shear
      _ ≤ (12 * W₁ * W₂) / (d : ℝ) + 2 := by convert hlat
      _ ≤ (12 * W₁ * W₂) / ((r : ℝ) * (D₀ : ℝ)) + 2 :=
          add_le_add_left
            (div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (by norm_num) hW₁_pos.le) hW₂_pos.le)
              (mul_pos hr_pos_r hD₀_pos_r) hd_ge_r) 2
      _ = (96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2 := by
          dsimp [W₁, W₂]
          have hD₀_ne : (D₀ : ℝ) ≠ 0 := hD₀_pos_r.ne'
          have hX₀_ne : (X₀ : ℝ) ≠ 0 := hX₀_pos_r.ne'
          field_simp [hr_ne, hD₀_ne, hX₀_ne]
          ring
  have hX_card : (X_set.card : ℝ) ≤ 36 * (X₀ : ℝ) ^ 2 := by
    have h1 : X_set.card ≤ (intBox2 (2 * X₀)).card := Finset.card_filter_le _ _
    have h2 : (intBox2 (2 * X₀)).card ≤ 9 * (2 * X₀) ^ 2 := card_intBox2_le_nine_sq (by omega)
    have h3 : X_set.card ≤ 36 * X₀ ^ 2 := by nlinarith
    exact_mod_cast h3
  have hM_card : (M_set.card : ℝ) = (D₀ : ℝ) := by
    dsimp [M_set]; rw [Nat.card_Ico, show 2 * D₀ - D₀ = D₀ by omega]
  have hSx2_r : (S_x2.card : ℝ) ≤
      ∑ x ∈ X_set, ∑ m ∈ M_set, ((Z_fib x m).card : ℝ) := by
    have hnat : S_x2.card ≤ ∑ x ∈ X_set, ∑ m ∈ M_set, (Z_fib x m).card := by
      calc S_x2.card
          ≤ (X_set.biUnion fun x => M_set.biUnion fun m =>
              (Z_fib x m).image fun z => (x, z, m)).card := Finset.card_le_card hS_x2_sub
        _ ≤ ∑ x ∈ X_set, (M_set.biUnion fun m =>
              (Z_fib x m).image fun z => (x, z, m)).card := Finset.card_biUnion_le
        _ ≤ ∑ x ∈ X_set, ∑ m ∈ M_set, ((Z_fib x m).image fun z => (x, z, m)).card :=
            Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
        _ ≤ ∑ x ∈ X_set, ∑ m ∈ M_set, (Z_fib x m).card :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ => Finset.card_image_le
    exact_mod_cast hnat
  have hD₀_ne : (D₀ : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
    exact this.ne'
  have hX₀_ne : (X₀ : ℝ) ≠ 0 := hX₀_pos_r.ne'
  calc ((s5MultTriples r X₀ Z₀ E₀ A₀).card : ℝ)
      ≤ 4 * (S_x2.card : ℝ) := by exact_mod_cast hS_le_4
    _ ≤ 4 * (∑ x ∈ X_set, ∑ m ∈ M_set, ((Z_fib x m).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hSx2_r (by norm_num)
    _ ≤ 4 * (∑ _x ∈ X_set, ∑ _m ∈ M_set,
          ((96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun m hm => hZ_fib_bound x hx m hm)
          (by norm_num)
    _ = 4 * ((X_set.card : ℝ) * ((D₀ : ℝ) *
          ((96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hM_card]
    _ ≤ 4 * ((36 * (X₀ : ℝ) ^ 2) * ((D₀ : ℝ) *
          ((96 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) / ((D₀ : ℝ) * (X₀ : ℝ) ^ 2) + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hX_card (by positivity)) (by norm_num)
    _ = 13824 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
          288 * (X₀ : ℝ) ^ 2 * (D₀ : ℝ) := by
        field_simp [hD₀_ne, hX₀_ne]; ring
    _ = 13824 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
          288 * (X₀ : ℝ) ^ 2 * (min E₀ A₀ : ℝ) := by
        dsimp [D₀]; rw [Nat.cast_min]

private lemma card_s5MultTriples_le_four_half {r : ℕ} (hr : 1 ≤ r) (X₀ Z₀ E₀ A₀ : ℕ) :
    ((s5MultTriples r X₀ Z₀ E₀ A₀).card : ℝ) ≤
      4 * ∑ z ∈ zHalfSet Z₀,
        ∑ m ∈ Finset.Ico (min E₀ A₀) (2 * min E₀ A₀),
          (((intBox2 (2 * X₀)).filter fun x =>
              Int.gcd x.1 x.2 = 1 ∧ ((r * m : ℕ) : ℤ) ∣ sQuad z x ∧
                (sQuad z x).natAbs ≤ 4 * (r * E₀) * A₀).card : ℝ) := by
  let D₀ := min E₀ A₀
  let X_fib (z : ℤ × ℤ) (m : ℕ) : Finset (ℤ × ℤ) :=
    (intBox2 (2 * X₀)).filter fun x =>
      Int.gcd x.1 x.2 = 1 ∧ ((r * m : ℕ) : ℤ) ∣ sQuad z x ∧
        (sQuad z x).natAbs ≤ 4 * (r * E₀) * A₀
  let Half : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
    (zHalfSet Z₀).biUnion fun z =>
      (Finset.Ico D₀ (2 * D₀)).biUnion fun m =>
        (X_fib z m).image fun x => (x, z, m)
  let swap3 (u : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) × ℕ :=
    ((u.1.2, u.1.1), (u.2.1.2, u.2.1.1), u.2.2)
  have hsub_min : s5MultMinTriples r X₀ Z₀ E₀ A₀ ⊆ Half.biUnion (fun u => {u, swap3 u}) := by
    intro ⟨x, z, m⟩ ht
    obtain ⟨hprod, hd_dvd, hS_le⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hz_f, hm_ico⟩ := Finset.mem_product.mp hprod2
    obtain ⟨hx_box, hx_cop, _, _⟩ := Finset.mem_filter.mp hx_f
    obtain ⟨hz_box, hz_cop, hz1, hz2, hnsq, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz_f
    dsimp only at hd_dvd hS_le
    rcases le_or_gt z.1.natAbs z.2.natAbs with hz_le | hz_gt
    · have hmax_z : MaxNorm2 z = z.2.natAbs := max_eq_right hz_le
      have hz_half : z ∈ zHalfSet Z₀ := Finset.mem_filter.mpr
        ⟨hz_box, hz_cop, hz1, hz2, hnsq, hz_le, hmax_z ▸ hz_lo, hmax_z ▸ hz_hi⟩
      have hx_mem : x ∈ X_fib z m := Finset.mem_filter.mpr ⟨hx_box, hx_cop, hd_dvd, hS_le⟩
      have hu_mem : (x, z, m) ∈ Half := Finset.mem_biUnion.mpr ⟨z, hz_half,
        Finset.mem_biUnion.mpr ⟨m, hm_ico, Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨(x, z, m), hu_mem, by simp⟩
    · let x' : ℤ × ℤ := (x.2, x.1)
      let z' : ℤ × ℤ := (z.2, z.1)
      have hz'_le : z'.1.natAbs ≤ z'.2.natAbs := hz_gt.le
      have hmax_z : MaxNorm2 z = z.1.natAbs := max_eq_left hz_gt.le
      have hz'_box : z' ∈ intBox2 (2 * Z₀) := by
        rw [mem_intBox2_iff] at hz_box ⊢
        unfold MaxNorm2 at hz_box ⊢; dsimp [z']; rw [max_comm]; exact hz_box
      have hx'_box : x' ∈ intBox2 (2 * X₀) := by
        rw [mem_intBox2_iff] at hx_box ⊢
        unfold MaxNorm2 at hx_box ⊢; dsimp [x']; rw [max_comm]; exact hx_box
      have hz'_cop : Int.gcd z'.1 z'.2 = 1 := by dsimp [z']; rw [Int.gcd_comm]; exact hz_cop
      have hx'_cop : Int.gcd x'.1 x'.2 = 1 := by dsimp [x']; rw [Int.gcd_comm]; exact hx_cop
      have hnsq' : ¬ IsSquare (z'.1 * z'.2) := by dsimp [z']; rw [mul_comm]; exact hnsq
      have hsQuad_neg : sQuad z' x' = -sQuad z x := by unfold sQuad; dsimp [z', x']; ring
      have hd_dvd' : ((r * m : ℕ) : ℤ) ∣ sQuad z' x' := by
        rw [hsQuad_neg]; exact dvd_neg.mpr hd_dvd
      have hS_le' : (sQuad z' x').natAbs ≤ 4 * (r * E₀) * A₀ := by
        rw [hsQuad_neg, Int.natAbs_neg]; exact hS_le
      have hz'_half : z' ∈ zHalfSet Z₀ := Finset.mem_filter.mpr
        ⟨hz'_box, hz'_cop, hz2, hz1, hnsq', hz'_le, hmax_z ▸ hz_lo, hmax_z ▸ hz_hi⟩
      have hx'_mem : x' ∈ X_fib z' m := Finset.mem_filter.mpr ⟨hx'_box, hx'_cop, hd_dvd', hS_le'⟩
      have hu'_mem : (x', z', m) ∈ Half := Finset.mem_biUnion.mpr ⟨z', hz'_half,
        Finset.mem_biUnion.mpr ⟨m, hm_ico, Finset.mem_image.mpr ⟨x', hx'_mem, rfl⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨(x', z', m), hu'_mem, by dsimp [swap3, x', z']; simp⟩
  have hmin_le : (s5MultMinTriples r X₀ Z₀ E₀ A₀).card ≤ 2 * Half.card := by
    calc (s5MultMinTriples r X₀ Z₀ E₀ A₀).card
        ≤ (Half.biUnion (fun u => {u, swap3 u})).card := Finset.card_le_card hsub_min
      _ ≤ ∑ u ∈ Half, ({u, swap3 u} : Finset _).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Half, 2 := Finset.sum_le_sum fun u _ =>
          (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * Half.card := by simp [mul_comm]
  have hHalf_le : Half.card ≤
      ∑ z ∈ zHalfSet Z₀, ∑ m ∈ Finset.Ico D₀ (2 * D₀), (X_fib z m).card := by
    calc Half.card
        ≤ ∑ z ∈ zHalfSet Z₀,
            ((Finset.Ico D₀ (2 * D₀)).biUnion fun m =>
              (X_fib z m).image fun x => (x, z, m)).card := Finset.card_biUnion_le
      _ ≤ ∑ z ∈ zHalfSet Z₀, ∑ m ∈ Finset.Ico D₀ (2 * D₀),
            ((X_fib z m).image fun x => (x, z, m)).card :=
          Finset.sum_le_sum fun z _ => Finset.card_biUnion_le
      _ ≤ ∑ z ∈ zHalfSet Z₀, ∑ m ∈ Finset.Ico D₀ (2 * D₀), (X_fib z m).card :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun m _ => Finset.card_image_le
  have hnat : (s5MultTriples r X₀ Z₀ E₀ A₀).card ≤
      4 * ∑ z ∈ zHalfSet Z₀, ∑ m ∈ Finset.Ico D₀ (2 * D₀), (X_fib z m).card := by
    calc (s5MultTriples r X₀ Z₀ E₀ A₀).card
        ≤ 2 * (s5MultMinTriples r X₀ Z₀ E₀ A₀).card :=
          card_s5MultTriples_le_two_min hr X₀ Z₀ E₀ A₀
      _ ≤ 2 * (2 * Half.card) := Nat.mul_le_mul_left 2 hmin_le
      _ = 4 * Half.card := by ring
      _ ≤ 4 * ∑ z ∈ zHalfSet Z₀, ∑ m ∈ Finset.Ico D₀ (2 * D₀), (X_fib z m).card :=
          Nat.mul_le_mul_left 4 hHalf_le
  exact_mod_cast hnat

private lemma coprime_eBad_of_coprime {M : ℕ} (hM : 1 ≤ M) (a : ℕ) {g : ℕ}
    (hg : Nat.Coprime g M) : Nat.Coprime (eBad M a) g := by
  refine Nat.coprime_of_dvd fun p hp hpa hpg => ?_
  have hb_pos : 1 ≤ eBad M a := eBad_pos M a
  have hp_mem : p ∈ (eBad M a).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
  have hpM : p ∣ M :=
    Nat.dvd_of_mem_primeFactors (primeFactors_eBad_subset hM hp_mem)
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd hpg hpM)

private lemma eBad_and_eGood_mul {M r m : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    eBad M (r * m) = eBad M r * eBad M m ∧
    eGood M (r * m) = eGood M r * eGood M m := by
  let b₁ := eBad M r * eBad M m
  let g₁ := eGood M r * eGood M m
  let b₂ := eBad M (r * m)
  let g₂ := eGood M (r * m)
  have hprod : b₁ * g₁ = b₂ * g₂ := by
    calc b₁ * g₁
        = (eBad M r * eGood M r) * (eBad M m * eGood M m) := by dsimp [b₁, g₁]; ring
      _ = r * m := by rw [eBad_mul_eGood hr, eBad_mul_eGood hm]
      _ = b₂ * g₂ := (eBad_mul_eGood (Nat.mul_pos hr hm)).symm
  have hcop_b1_g2 : Nat.Coprime b₁ g₂ :=
    (coprime_eBad_of_coprime hM r (coprime_eGood M (r * m))).mul_left
      (coprime_eBad_of_coprime hM m (coprime_eGood M (r * m)))
  have hcop_g1_M : Nat.Coprime g₁ M :=
    (coprime_eGood M r).mul_left (coprime_eGood M m)
  have hcop_b2_g1 : Nat.Coprime b₂ g₁ :=
    coprime_eBad_of_coprime hM (r * m) hcop_g1_M
  have hb1_dvd : b₁ ∣ b₂ := by
    have : b₁ ∣ b₂ * g₂ := ⟨g₁, hprod.symm⟩
    exact hcop_b1_g2.dvd_of_dvd_mul_right this
  have hb2_dvd : b₂ ∣ b₁ := by
    have : b₂ ∣ b₁ * g₁ := ⟨g₂, hprod⟩
    exact hcop_b2_g1.dvd_of_dvd_mul_right this
  have hb_eq : b₂ = b₁ := Nat.dvd_antisymm hb2_dvd hb1_dvd
  have hg_eq : g₂ = g₁ := by
    rw [hb_eq] at hprod
    have hb1_pos : 0 < b₁ := Nat.mul_pos (eBad_pos M r) (eBad_pos M m)
    exact (Nat.eq_of_mul_eq_mul_left hb1_pos hprod).symm
  exact ⟨hb_eq, hg_eq⟩

private lemma wBad_mul_wGood_mult_le {zz : ℤ} {r m : ℕ}
    (hzz : zz ≠ 0) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    let N := zz.natAbs
    (r : ℝ) * wBad N (eBad (2 * N) (r * m)) * wGood zz (eGood (2 * N) (r * m)) ≤
      Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
        wBad N (eBad (2 * N) m) *
        (((eGood (2 * N) m).divisors.card : ℝ) / ((eGood (2 * N) m : ℕ) : ℝ)) := by
  intro N
  have hN : 1 ≤ N := Int.natAbs_pos.mpr hzz
  have h2N : 1 ≤ 2 * N := by omega
  obtain ⟨hb_mul, hg_mul⟩ := eBad_and_eGood_mul (M := 2 * N) h2N hr hm
  set b_r := eBad (2 * N) r
  set b_m := eBad (2 * N) m
  set g_r := eGood (2 * N) r
  set g_m := eGood (2 * N) m
  have hbr_pos : 1 ≤ b_r := eBad_pos (2 * N) r
  have hbm_pos : 1 ≤ b_m := eBad_pos (2 * N) m
  have hgr_pos : 1 ≤ g_r := eGood_pos (2 * N) r
  have hgm_pos : 1 ≤ g_m := eGood_pos (2 * N) m
  have hr_eq : b_r * g_r = r := eBad_mul_eGood hr
  have hwB_le : wBad N (b_r * b_m) ≤
      ((b_r.divisors.card : ℝ) / Real.sqrt (b_r : ℝ)) * wBad N b_m := by
    unfold wBad
    have hdiv : ((b_r * b_m).divisors.card : ℝ) ≤
        (b_r.divisors.card : ℝ) * (b_m.divisors.card : ℝ) := by
      exact_mod_cast card_divisors_mul_le b_r b_m
    have hgcd_le : Nat.gcd (b_r * b_m) N ≤ b_r * Nat.gcd b_m N := by
      have hdvd : Nat.gcd (b_r * b_m) N ∣ Nat.gcd (b_r * b_m) (b_r * N) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left N b_r))
      rw [Nat.gcd_mul_left] at hdvd
      exact Nat.le_of_dvd (Nat.mul_pos hbr_pos (Nat.gcd_pos_of_pos_right _ hN)) hdvd
    have hsqrt_le : Real.sqrt (Nat.gcd (b_r * b_m) N : ℝ) ≤
        Real.sqrt (b_r : ℝ) * Real.sqrt (Nat.gcd b_m N : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg b_r)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le)
    have hbr_pos_r : (0 : ℝ) < (b_r : ℝ) := by exact_mod_cast hbr_pos
    have hbm_pos_r : (0 : ℝ) < (b_m : ℝ) := by exact_mod_cast hbm_pos
    have hsbr_pos : 0 < Real.sqrt (b_r : ℝ) := Real.sqrt_pos.mpr hbr_pos_r
    have hnum := mul_le_mul hdiv hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    calc (((b_r * b_m).divisors.card : ℝ) * Real.sqrt (Nat.gcd (b_r * b_m) N : ℝ)) /
            ((b_r * b_m : ℕ) : ℝ)
        ≤ (((b_r.divisors.card : ℝ) * (b_m.divisors.card : ℝ)) *
            (Real.sqrt (b_r : ℝ) * Real.sqrt (Nat.gcd b_m N : ℝ))) /
            ((b_r : ℝ) * (b_m : ℝ)) := by
          rw [Nat.cast_mul]
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((b_r.divisors.card : ℝ) * (Real.sqrt (b_r : ℝ)) ^ 2 /
            ((b_r : ℝ) * Real.sqrt (b_r : ℝ))) *
          (((b_m.divisors.card : ℝ) * Real.sqrt (Nat.gcd b_m N : ℝ)) / (b_m : ℝ)) := by
          have hbr_ne : (b_r : ℝ) ≠ 0 := hbr_pos_r.ne'
          have hbm_ne : (b_m : ℝ) ≠ 0 := hbm_pos_r.ne'
          have hsbr_ne : Real.sqrt (b_r : ℝ) ≠ 0 := hsbr_pos.ne'
          field_simp [hbr_ne, hbm_ne, hsbr_ne]
      _ = ((b_r.divisors.card : ℝ) / Real.sqrt (b_r : ℝ)) *
          (((b_m.divisors.card : ℝ) * Real.sqrt (Nat.gcd b_m N : ℝ)) / (b_m : ℝ)) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg b_r)]
          have hbr_ne : (b_r : ℝ) ≠ 0 := hbr_pos_r.ne'
          have hsbr_ne : Real.sqrt (b_r : ℝ) ≠ 0 := hsbr_pos.ne'
          congr 1
          field_simp [hbr_ne, hsbr_ne]
  have hwG_nn : 0 ≤ wGood zz (g_r * g_m) := wGood_nonneg zz (Nat.mul_pos hgr_pos hgm_pos)
  have hwG_le : wGood zz (g_r * g_m) ≤
      ((g_r.divisors.card : ℝ) / (g_r : ℝ)) * ((g_m.divisors.card : ℝ) / (g_m : ℝ)) := by
    unfold wGood
    have hsum_le : ((∑ u ∈ (g_r * g_m).divisors, chiZ zz u : ℤ) : ℝ) ≤
        ((g_r * g_m).divisors.card : ℝ) := by
      push_cast
      calc (∑ u ∈ (g_r * g_m).divisors, (chiZ zz u : ℝ))
          ≤ ∑ u ∈ (g_r * g_m).divisors, |(chiZ zz u : ℝ)| :=
            (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _u ∈ (g_r * g_m).divisors, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => abs_chiZ_le_one zz u
        _ = ((g_r * g_m).divisors.card : ℝ) := by simp
    have hdiv : ((g_r * g_m).divisors.card : ℝ) ≤
        (g_r.divisors.card : ℝ) * (g_m.divisors.card : ℝ) := by
      exact_mod_cast card_divisors_mul_le g_r g_m
    calc ((∑ u ∈ (g_r * g_m).divisors, chiZ zz u : ℤ) : ℝ) / ((g_r * g_m : ℕ) : ℝ)
        ≤ ((g_r.divisors.card : ℝ) * (g_m.divisors.card : ℝ)) / ((g_r : ℝ) * (g_m : ℝ)) := by
          rw [Nat.cast_mul]
          exact div_le_div_of_nonneg_right (hsum_le.trans hdiv) (by positivity)
      _ = ((g_r.divisors.card : ℝ) / (g_r : ℝ)) * ((g_m.divisors.card : ℝ) / (g_m : ℝ)) :=
          (div_mul_div_comm _ _ _ _).symm
  rw [hb_mul, hg_mul]
  have hprod_le :
      wBad N (b_r * b_m) * wGood zz (g_r * g_m) ≤
        (((b_r.divisors.card : ℝ) / Real.sqrt (b_r : ℝ)) * wBad N b_m) *
          (((g_r.divisors.card : ℝ) / (g_r : ℝ)) * ((g_m.divisors.card : ℝ) / (g_m : ℝ))) :=
    mul_le_mul hwB_le hwG_le hwG_nn (mul_nonneg (by positivity) (wBad_nonneg N b_m))
  have hbr_pos_r : (0 : ℝ) < (b_r : ℝ) := by exact_mod_cast hbr_pos
  have hgr_pos_r : (0 : ℝ) < (g_r : ℝ) := by exact_mod_cast hgr_pos
  have hsbr_pos : 0 < Real.sqrt (b_r : ℝ) := Real.sqrt_pos.mpr hbr_pos_r
  have hr_cast : (r : ℝ) = (b_r : ℝ) * (g_r : ℝ) := by rw [← hr_eq, Nat.cast_mul]
  have hdiv_r : (b_r.divisors.card : ℝ) * (g_r.divisors.card : ℝ) = (r.divisors.card : ℝ) := by
    have hnat : b_r.divisors.card * g_r.divisors.card = r.divisors.card := by
      rw [← hr_eq]; exact ((coprime_eBad_eGood (2 * N) r).card_divisors_mul).symm
    exact_mod_cast hnat
  have hsbr_le : Real.sqrt (b_r : ℝ) ≤ Real.sqrt (r : ℝ) :=
    Real.sqrt_le_sqrt (by
      have : b_r ≤ r := hr_eq ▸ Nat.le_mul_of_pos_right b_r hgr_pos
      exact_mod_cast this)
  calc (r : ℝ) * wBad N (b_r * b_m) * wGood zz (g_r * g_m)
      = (r : ℝ) * (wBad N (b_r * b_m) * wGood zz (g_r * g_m)) := mul_assoc _ _ _
    _ ≤ (r : ℝ) *
          ((((b_r.divisors.card : ℝ) / Real.sqrt (b_r : ℝ)) * wBad N b_m) *
            (((g_r.divisors.card : ℝ) / (g_r : ℝ)) * ((g_m.divisors.card : ℝ) / (g_m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg r)
    _ = (((b_r : ℝ) / Real.sqrt (b_r : ℝ)) * ((b_r.divisors.card : ℝ) * (g_r.divisors.card : ℝ))) *
          wBad N b_m * ((g_m.divisors.card : ℝ) / (g_m : ℝ)) := by
        rw [hr_cast]
        have hgr_ne : (g_r : ℝ) ≠ 0 := hgr_pos_r.ne'
        have hsbr_ne : Real.sqrt (b_r : ℝ) ≠ 0 := hsbr_pos.ne'
        field_simp [hgr_ne, hsbr_ne]
    _ = (Real.sqrt (b_r : ℝ) * (r.divisors.card : ℝ)) *
          wBad N b_m * ((g_m.divisors.card : ℝ) / (g_m : ℝ)) := by
        have hsq : (b_r : ℝ) / Real.sqrt (b_r : ℝ) = Real.sqrt (b_r : ℝ) := by
          have hsbr_ne : Real.sqrt (b_r : ℝ) ≠ 0 := hsbr_pos.ne'
          rw [div_eq_iff hsbr_ne, ← sq, Real.sq_sqrt (Nat.cast_nonneg b_r)]
        rw [hsq, hdiv_r]
    _ ≤ (Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) *
          wBad N b_m * ((g_m.divisors.card : ℝ) / (g_m : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsbr_le (Nat.cast_nonneg _))
            (wBad_nonneg N b_m))
          (by positivity)
    _ = Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
          wBad N b_m * ((g_m.divisors.card : ℝ) / (g_m : ℝ)) := by ring

private lemma sum_divisors_card_div_Icc_le {R : ℕ} (_hR : 1 ≤ R) :
    (∑ g ∈ Finset.Icc 1 R, (g.divisors.card : ℝ) / (g : ℝ)) ≤
      ((Nat.log 2 R + 1 : ℕ) : ℝ) ^ 2 := by
  have hharm : (∑ u ∈ Finset.Icc 1 R, (1 : ℝ) / (u : ℝ)) ≤ ((Nat.log 2 R + 1 : ℕ) : ℝ) := by
    let K := Nat.log 2 R + 1
    let Sh (k : ℕ) : Finset ℕ :=
      (Finset.Icc 1 R).filter fun u => 2 ^ k ≤ u ∧ u < 2 * 2 ^ k
    have hcov : Finset.Icc 1 R ⊆ (Finset.range K).biUnion Sh := by
      intro u hu
      obtain ⟨hu1, huR⟩ := Finset.mem_Icc.mp hu
      let k := Nat.log 2 u
      have hk_lt : k < K := Nat.lt_succ_of_le (Nat.log_mono_right huR)
      have hk_hi : u < 2 * 2 ^ k := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) u
        rwa [pow_succ, mul_comm] at this
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hk_lt,
         Finset.mem_filter.mpr ⟨hu, Nat.pow_log_le_self 2 (by omega), hk_hi⟩⟩
    calc (∑ u ∈ Finset.Icc 1 R, (1 : ℝ) / (u : ℝ))
        ≤ ∑ u ∈ (Finset.range K).biUnion Sh, (1 : ℝ) / (u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.range K, ∑ u ∈ Sh k, (1 : ℝ) / (u : ℝ) :=
          sum_biUnion_nonneg_le _ _ _ fun _ => by positivity
      _ ≤ ∑ _k ∈ Finset.range K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
          have hcard_sh : ((Sh k).card : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
            have hsub : Sh k ⊆ Finset.Ico (2 ^ k) (2 * 2 ^ k) := fun u hu =>
              Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2
            have hc : (Sh k).card ≤ 2 ^ k :=
              (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
            exact_mod_cast hc
          calc (∑ u ∈ Sh k, (1 : ℝ) / (u : ℝ))
              ≤ ∑ _u ∈ Sh k, (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun u hu => ?_
                have hlo : ((2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) := by
                  exact_mod_cast (Finset.mem_filter.mp hu).2.1
                exact div_le_div_of_nonneg_left (by norm_num) h2k_pos hlo
            _ = ((Sh k).card : ℝ) * ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard_sh (by positivity)
            _ = 1 := mul_one_div_cancel h2k_pos.ne'
      _ = ((K : ℕ) : ℝ) := by simp
  have htau_le :
      (∑ g ∈ Finset.Icc 1 R, (g.divisors.card : ℝ) / (g : ℝ)) ≤
        (∑ u ∈ Finset.Icc 1 R, (1 : ℝ) / (u : ℝ)) ^ 2 := by
    let Sig := (Finset.Icc 1 R).sigma (fun g => g.divisors)
    let f_prod (p : ℕ × ℕ) : ℝ := ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))
    let φ (x : Σ _ : ℕ, ℕ) : ℕ × ℕ := (x.2, x.1 / x.2)
    have hrewrite :
        (∑ g ∈ Finset.Icc 1 R, (g.divisors.card : ℝ) / (g : ℝ)) =
          ∑ x ∈ Sig, f_prod (φ x) := by
      dsimp [Sig]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
      have hterm : ∀ u ∈ g.divisors, f_prod (φ ⟨g, u⟩) = (1 : ℝ) / (g : ℝ) := by
        intro u hu
        have hug : u * (g / u) = g := Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1
        dsimp [f_prod, φ]
        rw [one_div_mul_one_div, ← Nat.cast_mul, hug]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hinj : Set.InjOn φ (Sig : Set (Σ _ : ℕ, ℕ)) := by
      intro ⟨g₁, u₁⟩ h₁ ⟨g₂, u₂⟩ h₂ heq
      obtain ⟨_, hu₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp h₁)
      obtain ⟨_, hu₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp h₂)
      dsimp only at hu₁ hu₂
      dsimp [φ] at heq
      rcases Prod.mk.inj heq with ⟨rfl, hdiv_eq⟩
      have hg_eq : g₁ = g₂ := by
        rw [← Nat.mul_div_cancel' (Nat.mem_divisors.mp hu₁).1, hdiv_eq,
          Nat.mul_div_cancel' (Nat.mem_divisors.mp hu₂).1]
      subst hg_eq; rfl
    have himg_sub : Sig.image φ ⊆ Finset.Icc 1 R ×ˢ Finset.Icc 1 R := by
      intro p hp
      obtain ⟨⟨g, u⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hg_mem, hu_div⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hg1, hgR⟩ := Finset.mem_Icc.mp hg_mem
      have hug := (Nat.mem_divisors.mp hu_div).1
      have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hug hg1
      have huR : u ≤ R := (Nat.le_of_dvd hg1 hug).trans hgR
      have hq1 : 1 ≤ g / u := Nat.div_pos (Nat.le_of_dvd hg1 hug) hu1
      have hqR : g / u ≤ R := (Nat.div_le_self g u).trans hgR
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huR⟩, Finset.mem_Icc.mpr ⟨hq1, hqR⟩⟩
    rw [hrewrite, ← Finset.sum_image hinj]
    calc (∑ p ∈ Sig.image φ, f_prod p)
        ≤ ∑ p ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 R, f_prod p :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by dsimp [f_prod]; positivity
      _ = (∑ u ∈ Finset.Icc 1 R, (1 : ℝ) / (u : ℝ)) ^ 2 := by
          dsimp [f_prod]
          rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  exact htau_le.trans (pow_le_pow_left₀ (by positivity) hharm 2)

private lemma reindex_m_to_bad_good_le {M R : ℕ} (hM : 1 ≤ M) (_hR : 1 ≤ R)
    (fB fG : ℕ → ℝ) (hfB : ∀ b, 0 ≤ fB b) (hfG : ∀ g, 0 ≤ fG g) :
    (∑ m ∈ Finset.Icc 1 R, fB (eBad M m) * fG (eGood M m)) ≤
      (∑ b ∈ (Finset.Icc 1 R).filter (fun b => b.primeFactors ⊆ M.primeFactors), fB b) *
        (∑ g ∈ Finset.Icc 1 R, fG g) := by
  let B_set := (Finset.Icc 1 R).filter (fun b => b.primeFactors ⊆ M.primeFactors)
  let G_set := Finset.Icc 1 R
  let φ (m : ℕ) : ℕ × ℕ := (eBad M m, eGood M m)
  have hinj : Set.InjOn φ (Finset.Icc 1 R : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hm₁)).1
    have h2 : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hm₂)).1
    dsimp [φ] at heq
    rcases Prod.mk.inj heq with ⟨hb, hg⟩
    rw [← eBad_mul_eGood (M := M) h1, hb, hg, eBad_mul_eGood (M := M) h2]
  have himg_sub : (Finset.Icc 1 R).image φ ⊆ B_set ×ˢ G_set := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hm1, hmR⟩ := Finset.mem_Icc.mp hm
    have hprod := eBad_mul_eGood (M := M) hm1
    have hb1 : 1 ≤ eBad M m := eBad_pos M m
    have hg1 : 1 ≤ eGood M m := eGood_pos M m
    have hbR : eBad M m ≤ R := (hprod ▸ Nat.le_mul_of_pos_right _ hg1).trans hmR
    have hgR : eGood M m ≤ R := (hprod ▸ Nat.le_mul_of_pos_left _ hb1).trans hmR
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbR⟩, primeFactors_eBad_subset hM⟩,
       Finset.mem_Icc.mpr ⟨hg1, hgR⟩⟩
  have hrewrite :
      (∑ m ∈ Finset.Icc 1 R, fB (eBad M m) * fG (eGood M m)) =
        ∑ p ∈ (Finset.Icc 1 R).image φ, fB p.1 * fG p.2 :=
    (Finset.sum_image (f := fun p : ℕ × ℕ => fB p.1 * fG p.2) hinj).symm
  rw [hrewrite]
  calc (∑ p ∈ (Finset.Icc 1 R).image φ, fB p.1 * fG p.2)
      ≤ ∑ p ∈ B_set ×ˢ G_set, fB p.1 * fG p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p _ _ => mul_nonneg (hfB p.1) (hfG p.2)
    _ = (∑ b ∈ B_set, fB b) * (∑ g ∈ G_set, fG g) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']

private def s5MultConst : ℝ :=
  max (309657600 * divisorsPow16Const) 13824

private lemma s5MultConst_pos : 0 < s5MultConst := by
  unfold s5MultConst
  have := divisorsPow16Const_ge_one
  positivity

private lemma card_s5MultTriples_dyadic_le {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {r X₀ Z₀ E₀ A₀ : ℕ} (hr : 1 ≤ r) (hX₀ : 1 ≤ X₀) (hZ₀ : 1 ≤ Z₀)
    (hE₀ : 1 ≤ E₀) (hA₀ : 1 ≤ A₀)
    (hX_B : (X₀ : ℝ) ≤ 2 * B) (hZ_B : (Z₀ : ℝ) ≤ 2 * B)
    (hE_B : (E₀ : ℝ) ≤ 2 * B) :
    ((s5MultTriples r X₀ Z₀ E₀ A₀).card : ℝ) ≤
      s5MultConst * (Real.log B) ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
          (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
        51840 * (Real.log B) ^ 2 * (r.divisors.card : ℝ) *
          ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ) := by
  let L := Real.log B
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  have h4_le_B : (4 : ℝ) ≤ B := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have hr_div_ge1 : (1 : ℝ) ≤ (r.divisors.card : ℝ) := by
    have hmem : 1 ∈ r.divisors := Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, hmem⟩
  have hsr_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
  rcases lt_or_ge X₀ Z₀ with hXZ | hZX
  · -- Case 1: X₀ < Z₀ (use card_s5MultTriples_le_linear_z)
    have hmin_XZ : min X₀ Z₀ = X₀ := min_eq_left hXZ.le
    have hlin := card_s5MultTriples_le_linear_z hr hX₀ hZ₀ hE₀ hA₀
    have h1 : 13824 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) ≤
        s5MultConst * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
          (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) := by
      have hc : (13824 : ℝ) ≤ s5MultConst := le_max_right _ _
      have hfac : (1 : ℝ) ≤ L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) := by
        have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL_ge1
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) :=
              mul_le_mul (mul_le_mul hL3 hsr_ge1 zero_le_one (by positivity))
                hr_div_ge1 zero_le_one (by positivity)
      have hprod_le : (13824 : ℝ) * 1 ≤
          s5MultConst * (L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) :=
        mul_le_mul hc hfac zero_le_one s5MultConst_pos.le
      calc 13824 * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)
          = (13824 * 1) * ((E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) := by ring
        _ ≤ (s5MultConst * (L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ))) *
              ((E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = s5MultConst * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
              (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) := by ring
    have h2 : 288 * (X₀ : ℝ) ^ 2 * (min E₀ A₀ : ℝ) ≤
        51840 * L ^ 2 * (r.divisors.card : ℝ) *
          ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ) := by
      rw [hmin_XZ, Nat.cast_min]
      have hfac : (288 : ℝ) ≤ 51840 * L ^ 2 * (r.divisors.card : ℝ) := by
        have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL_ge1
        nlinarith
      calc 288 * (X₀ : ℝ) ^ 2 * (min (E₀ : ℝ) (A₀ : ℝ))
          = 288 * ((X₀ : ℝ) ^ 2 * min (E₀ : ℝ) (A₀ : ℝ)) := by ring
        _ ≤ (51840 * L ^ 2 * (r.divisors.card : ℝ)) *
              ((X₀ : ℝ) ^ 2 * min (E₀ : ℝ) (A₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = _ := by ring
    linarith
  · -- Case 2: Z₀ ≤ X₀ (use card_s5MultTriples_le_four_half + hyperbola bound)
    have hmin_XZ : min X₀ Z₀ = Z₀ := min_eq_right hZX
    let D₀ := min E₀ A₀
    have hD₀ : 1 ≤ D₀ := le_min hE₀ hA₀
    have hD_B : (D₀ : ℝ) ≤ 2 * B := (Nat.cast_le.mpr (min_le_left E₀ A₀)).trans hE_B
    let R := 2 * D₀
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hR_le_4B : (R : ℝ) ≤ 4 * B := by dsimp [R]; push_cast; linarith
    have hlog2R_le : ((Nat.log 2 R + 1 : ℕ) : ℝ) ≤ 5 * L := by
      have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hp := Real.exp_pos (1 / 2 : ℝ)
        have hm := mul_le_mul_of_nonneg_left h1 hp.le
        rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
      have hexp_K : Real.exp ((Nat.log 2 R : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp (2 * L) := by
        rw [Real.exp_nat_mul]
        calc (Real.exp (1 / 2 : ℝ)) ^ (Nat.log 2 R)
            ≤ (2 : ℝ) ^ (Nat.log 2 R) :=
              pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half (Nat.log 2 R)
          _ ≤ (R : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : R ≠ 0)
          _ ≤ 4 * B := hR_le_4B
          _ ≤ B * B := by nlinarith
          _ = Real.exp (2 * L) := by dsimp [L]; rw [two_mul, Real.exp_add, Real.exp_log hB_pos]
      have := Real.exp_le_exp.mp hexp_K
      push_cast; linarith
    have h9L : 9 + 2 * Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) /
        (((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ))) 1) ≤ 9 * L := by
      have hden_ge1 : (1 : ℝ) ≤ ((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ) := by
        have : 1 ≤ (r * E₀) * A₀ := Nat.mul_pos (Nat.mul_pos hr hE₀) hA₀
        exact_mod_cast this
      have hu_le : (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / (((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ)) ≤ B ^ 4 := by
        calc (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / (((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ))
            ≤ (32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge1
          _ ≤ 32 * (2 * B) ^ 2 * (2 * B) := by
              rw [div_one]
              exact mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg X₀) hX_B 2) (by norm_num))
                hZ_B (Nat.cast_nonneg Z₀) (by positivity)
          _ = 256 * B ^ 3 := by ring
          _ ≤ B ^ 4 := by
              have h256 : (256 : ℝ) ≤ B := by
                have hp : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 32 :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                have he32 : (2 : ℝ) ^ 32 ≤ Real.exp 32 := by
                  calc (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 :=
                        pow_le_pow_left₀ (by norm_num) h2e 32
                    _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
                norm_num at hp; linarith
              calc 256 * B ^ 3 ≤ B * B ^ 3 := mul_le_mul_of_nonneg_right h256 (by positivity)
                _ = B ^ 4 := by ring
      have hmax_le : max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) /
          (((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ))) 1 ≤ B ^ 4 :=
        max_le hu_le (one_le_pow₀ (by linarith))
      have hlog_le : Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) /
          (((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ))) 1) ≤ 4 * L := by
        calc Real.log (max _ 1)
            ≤ Real.log (B ^ 4) := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
          _ = 4 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
      linarith
    have h1_logR : 1 + Real.log (R : ℝ) ≤ 4 * L := by
      have hR_le_B2 : (R : ℝ) ≤ B ^ 2 := by nlinarith
      have hR_pos_r : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      have hlogR : Real.log (R : ℝ) ≤ 2 * L := by
        calc Real.log (R : ℝ) ≤ Real.log (B ^ 2) := Real.log_le_log hR_pos_r hR_le_B2
          _ = 2 * L := by dsimp [L]; rw [Real.log_pow]; norm_num
      linarith
    let X_fib (z : ℤ × ℤ) (m : ℕ) : Finset (ℤ × ℤ) :=
      (intBox2 (2 * X₀)).filter fun x =>
        Int.gcd x.1 x.2 = 1 ∧ ((r * m : ℕ) : ℤ) ∣ sQuad z x ∧
          (sQuad z x).natAbs ≤ 4 * (r * E₀) * A₀
    have hpt : ∀ z ∈ zHalfSet Z₀,
        (∑ m ∈ Finset.Ico D₀ (2 * D₀), ((X_fib z m).card : ℝ)) ≤
          9 * L *
            ((4800 * L ^ 2 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
                (E₀ : ℝ) * (A₀ : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
              (∑ b ∈ (Finset.Icc 1 R).filter
                  (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
                wBad (z.1 * z.2).natAbs b) +
            32 * L * (r.divisors.card : ℝ) * (D₀ : ℝ)) := by
      intro z hz
      obtain ⟨_, hz_cop, hz1, hz2, _, hz_le, _, hz2_hi⟩ := Finset.mem_filter.mp hz
      have hzz : z.1 * z.2 ≠ 0 := mul_ne_zero hz1 hz2
      let N := (z.1 * z.2).natAbs
      have hN : 1 ≤ N := Int.natAbs_pos.mpr hzz
      have h2N : 1 ≤ 2 * N := by omega
      have hrE_pos : 1 ≤ r * E₀ := Nat.mul_pos hr hE₀
      have hico_sub : Finset.Ico D₀ (2 * D₀) ⊆ Finset.Icc 1 R := fun m hm => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
        exact Finset.mem_Icc.mpr ⟨hD₀.trans hlo, by dsimp [R]; omega⟩
      have hm_bound : ∀ m ∈ Finset.Icc 1 R,
          ((X_fib z m).card : ℝ) ≤
            9 * L *
              (((192 * (E₀ : ℝ) * (A₀ : ℝ) * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) /
                  Real.sqrt (N : ℝ)) *
                wBad N (eBad (2 * N) m) *
                (((eGood (2 * N) m).divisors.card : ℝ) / ((eGood (2 * N) m : ℕ) : ℝ)) +
              4 * (r.divisors.card : ℝ) * (m.divisors.card : ℝ)) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hrm1 : 1 ≤ r * m := Nat.mul_pos hr hm1
        have hyp := card_prim_sQuad_dvd_hyperbola_pointwise_le
          (z := z) (X₀ := X₀) (Z₀ := Z₀) (E₀ := r * E₀) (A₀ := A₀) (d := r * m)
          hz_cop hz1 hz2 hz_le hz2_hi hX₀ hZ₀ hrE_pos hA₀ hrm1
        have hinner_nn : 0 ≤
            (((192 * ((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ)) / Real.sqrt (N : ℝ)) *
              wBad N (eBad (2 * N) (r * m)) *
              wGood (z.1 * z.2) (eGood (2 * N) (r * m)) +
            4 * ((r * m).divisors.card : ℝ)) :=
          add_nonneg
            (mul_nonneg (mul_nonneg (by positivity) (wBad_nonneg N _))
              (wGood_nonneg _ (eGood_pos _ _)))
            (by positivity)
        have hmult := wBad_mul_wGood_mult_le hzz hr hm1
        have hdiv_rm : ((r * m).divisors.card : ℝ) ≤
            (r.divisors.card : ℝ) * (m.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_mul_le r m
        have hinner_le :
            (((192 * ((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ)) / Real.sqrt (N : ℝ)) *
              wBad N (eBad (2 * N) (r * m)) *
              wGood (z.1 * z.2) (eGood (2 * N) (r * m)) +
            4 * ((r * m).divisors.card : ℝ)) ≤
            (((192 * (E₀ : ℝ) * (A₀ : ℝ) * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) /
                Real.sqrt (N : ℝ)) *
              wBad N (eBad (2 * N) m) *
              (((eGood (2 * N) m).divisors.card : ℝ) / ((eGood (2 * N) m : ℕ) : ℝ)) +
            4 * (r.divisors.card : ℝ) * (m.divisors.card : ℝ)) := by
          refine add_le_add ?_ (by nlinarith)
          have hrew :
              ((192 * ((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ)) / Real.sqrt (N : ℝ)) *
                wBad N (eBad (2 * N) (r * m)) *
                wGood (z.1 * z.2) (eGood (2 * N) (r * m)) =
              ((192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (N : ℝ)) *
                ((r : ℝ) * wBad N (eBad (2 * N) (r * m)) *
                  wGood (z.1 * z.2) (eGood (2 * N) (r * m))) := by
            push_cast; ring
          rw [hrew]
          calc ((192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (N : ℝ)) *
                ((r : ℝ) * wBad N (eBad (2 * N) (r * m)) *
                  wGood (z.1 * z.2) (eGood (2 * N) (r * m)))
              ≤ ((192 * (E₀ : ℝ) * (A₀ : ℝ)) / Real.sqrt (N : ℝ)) *
                  (Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
                    wBad N (eBad (2 * N) m) *
                    (((eGood (2 * N) m).divisors.card : ℝ) / ((eGood (2 * N) m : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hmult (by positivity)
            _ = _ := by ring
        calc ((X_fib z m).card : ℝ)
            ≤ (9 + 2 * Real.log (max ((32 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ)) /
                (((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ))) 1)) *
              (((192 * ((r * E₀ : ℕ) : ℝ) * (A₀ : ℝ)) / Real.sqrt (N : ℝ)) *
                wBad N (eBad (2 * N) (r * m)) *
                wGood (z.1 * z.2) (eGood (2 * N) (r * m)) +
              4 * ((r * m).divisors.card : ℝ)) := hyp
          _ ≤ (9 * L) *
              (((192 * (E₀ : ℝ) * (A₀ : ℝ) * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) /
                  Real.sqrt (N : ℝ)) *
                wBad N (eBad (2 * N) m) *
                (((eGood (2 * N) m).divisors.card : ℝ) / ((eGood (2 * N) m : ℕ) : ℝ)) +
              4 * (r.divisors.card : ℝ) * (m.divisors.card : ℝ)) :=
            mul_le_mul h9L hinner_le hinner_nn (by positivity)
      have hreind := reindex_m_to_bad_good_le (M := 2 * N) (R := R) h2N hR1
        (wBad N) (fun g => (g.divisors.card : ℝ) / (g : ℝ))
        (wBad_nonneg N) (fun _ => by positivity)
      have hg_sum : (∑ g ∈ Finset.Icc 1 R, (g.divisors.card : ℝ) / (g : ℝ)) ≤ 25 * L ^ 2 := by
        calc (∑ g ∈ Finset.Icc 1 R, (g.divisors.card : ℝ) / (g : ℝ))
            ≤ ((Nat.log 2 R + 1 : ℕ) : ℝ) ^ 2 := sum_divisors_card_div_Icc_le hR1
          _ ≤ (5 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog2R_le 2
          _ = 25 * L ^ 2 := by ring
      have hm_div_sum : (∑ m ∈ Finset.Icc 1 R, (m.divisors.card : ℝ)) ≤ 8 * L * (D₀ : ℝ) := by
        calc (∑ m ∈ Finset.Icc 1 R, (m.divisors.card : ℝ))
            ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) := sum_divisors_card_Icc_le hR1
          _ ≤ (R : ℝ) * (4 * L) := mul_le_mul_of_nonneg_left h1_logR (Nat.cast_nonneg R)
          _ = 8 * L * (D₀ : ℝ) := by dsimp [R]; push_cast; ring
      calc (∑ m ∈ Finset.Ico D₀ (2 * D₀), ((X_fib z m).card : ℝ))
          ≤ ∑ m ∈ Finset.Icc 1 R, ((X_fib z m).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hico_sub fun _ _ _ => Nat.cast_nonneg _
        _ ≤ ∑ m ∈ Finset.Icc 1 R,
              9 * L *
                (((192 * (E₀ : ℝ) * (A₀ : ℝ) * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) /
                    Real.sqrt (N : ℝ)) *
                  wBad N (eBad (2 * N) m) *
                  (((eGood (2 * N) m).divisors.card : ℝ) / ((eGood (2 * N) m : ℕ) : ℝ)) +
                4 * (r.divisors.card : ℝ) * (m.divisors.card : ℝ)) :=
            Finset.sum_le_sum hm_bound
        _ = 9 * L *
              (((192 * (E₀ : ℝ) * (A₀ : ℝ) * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) /
                  Real.sqrt (N : ℝ)) *
                (∑ m ∈ Finset.Icc 1 R,
                  wBad N (eBad (2 * N) m) *
                    (((eGood (2 * N) m).divisors.card : ℝ) / ((eGood (2 * N) m : ℕ) : ℝ))) +
              4 * (r.divisors.card : ℝ) * (∑ m ∈ Finset.Icc 1 R, (m.divisors.card : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            refine congrArg₂ (· + ·) ?_ ?_
            · symm; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
            · symm; rw [Finset.mul_sum]
        _ ≤ 9 * L *
              (((192 * (E₀ : ℝ) * (A₀ : ℝ) * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) /
                  Real.sqrt (N : ℝ)) *
                ((∑ b ∈ (Finset.Icc 1 R).filter
                    (fun b => b.primeFactors ⊆ (2 * N).primeFactors), wBad N b) *
                  (25 * L ^ 2)) +
              4 * (r.divisors.card : ℝ) * (8 * L * (D₀ : ℝ))) := by
            refine mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left
                  (hreind.trans
                    (mul_le_mul_of_nonneg_left hg_sum
                      (Finset.sum_nonneg fun _ _ => wBad_nonneg N _)))
                  (by positivity))
                (mul_le_mul_of_nonneg_left hm_div_sum (by positivity)))
              (by positivity)
        _ = 9 * L *
              ((4800 * L ^ 2 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
                  (E₀ : ℝ) * (A₀ : ℝ) / Real.sqrt (N : ℝ)) *
                (∑ b ∈ (Finset.Icc 1 R).filter
                    (fun b => b.primeFactors ⊆ (2 * N).primeFactors), wBad N b) +
              32 * L * (r.divisors.card : ℝ) * (D₀ : ℝ)) := by ring
    let Z_box := (intBox2 (2 * Z₀)).filter fun z =>
      Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0
    have hhalf_sub : zHalfSet Z₀ ⊆ Z_box := fun z hz => by
      obtain ⟨hb, hc, h1, h2, _⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hb, hc, h1, h2⟩
    have hZ_card : ((zHalfSet Z₀).card : ℝ) ≤ 36 * (Z₀ : ℝ) ^ 2 := by
      have h1 : (zHalfSet Z₀).card ≤ (intBox2 (2 * Z₀)).card := Finset.card_filter_le _ _
      have h2 : (intBox2 (2 * Z₀)).card ≤ 9 * (2 * Z₀) ^ 2 := card_intBox2_le_nine_sq (by omega)
      have h3 : (zHalfSet Z₀).card ≤ 36 * Z₀ ^ 2 := by nlinarith
      exact_mod_cast h3
    have hwBad_full := sum_z_b_wBad_full_le Z₀ R
    have hsum_z_wBad :
        (∑ z ∈ zHalfSet Z₀,
          ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
            (∑ b ∈ (Finset.Icc 1 R).filter
                (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
              wBad (z.1 * z.2).natAbs b)) ≤
        1792 * divisorsPow16Const * (Z₀ : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hhalf_sub fun z _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => wBad_nonneg _ _)).trans hwBad_full
    have hfour := card_s5MultTriples_le_four_half hr X₀ Z₀ E₀ A₀
    have hc_max : 309657600 * divisorsPow16Const ≤ s5MultConst := le_max_left _ _
    calc ((s5MultTriples r X₀ Z₀ E₀ A₀).card : ℝ)
        ≤ 4 * ∑ z ∈ zHalfSet Z₀, ∑ m ∈ Finset.Ico D₀ (2 * D₀), ((X_fib z m).card : ℝ) := hfour
      _ ≤ 4 * ∑ z ∈ zHalfSet Z₀,
            9 * L *
              ((4800 * L ^ 2 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
                  (E₀ : ℝ) * (A₀ : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ (Finset.Icc 1 R).filter
                    (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
                  wBad (z.1 * z.2).natAbs b) +
              32 * L * (r.divisors.card : ℝ) * (D₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
      _ = (172800 * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
              (E₀ : ℝ) * (A₀ : ℝ)) *
            (∑ z ∈ zHalfSet Z₀,
              ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                (∑ b ∈ (Finset.Icc 1 R).filter
                    (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
                  wBad (z.1 * z.2).natAbs b)) +
          1152 * L ^ 2 * (r.divisors.card : ℝ) * (D₀ : ℝ) * ((zHalfSet Z₀).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hpull :
              (∑ z ∈ zHalfSet Z₀,
                (4800 * L ^ 2 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
                    (E₀ : ℝ) * (A₀ : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                  (∑ b ∈ (Finset.Icc 1 R).filter
                      (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
                    wBad (z.1 * z.2).natAbs b)) =
              (4800 * L ^ 2 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
                  (E₀ : ℝ) * (A₀ : ℝ)) *
                (∑ z ∈ zHalfSet Z₀,
                  ((1 : ℝ) / Real.sqrt (((z.1 * z.2).natAbs : ℝ))) *
                    (∑ b ∈ (Finset.Icc 1 R).filter
                        (fun b => b.primeFactors ⊆ (2 * (z.1 * z.2).natAbs).primeFactors),
                      wBad (z.1 * z.2).natAbs b)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
          rw [hpull]
          ring
      _ ≤ (172800 * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
              (E₀ : ℝ) * (A₀ : ℝ)) *
            (1792 * divisorsPow16Const * (Z₀ : ℝ)) +
          1152 * L ^ 2 * (r.divisors.card : ℝ) * (D₀ : ℝ) * (36 * (Z₀ : ℝ) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hsum_z_wBad (by positivity))
            (mul_le_mul_of_nonneg_left hZ_card (by positivity))
      _ = (309657600 * divisorsPow16Const) * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
              (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
          41472 * L ^ 2 * (r.divisors.card : ℝ) * (Z₀ : ℝ) ^ 2 * (D₀ : ℝ) := by ring
      _ ≤ s5MultConst * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
              (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
          51840 * L ^ 2 * (r.divisors.card : ℝ) *
            ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ) := by
          rw [hmin_XZ]
          dsimp [D₀]
          refine add_le_add ?_ ?_
          · calc (309657600 * divisorsPow16Const) * L ^ 3 * Real.sqrt (r : ℝ) *
                    (r.divisors.card : ℝ) * (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)
                = (309657600 * divisorsPow16Const) *
                    (L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
                      (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) := by ring
              _ ≤ s5MultConst *
                    (L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
                      (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc_max (by positivity)
              _ = _ := by ring
          · have hnn : 0 ≤ L ^ 2 * (r.divisors.card : ℝ) * (Z₀ : ℝ) ^ 2 *
                ((min E₀ A₀ : ℕ) : ℝ) := by positivity
            nlinarith

/-! ### Subsection 4d: Tail Bound and Main Truncated Möbius Reduction Theorem -/

private lemma le_of_pow_32_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 32 ≤ b ^ 32) :
    a ≤ b := by
  have step : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u ^ 2 ≤ v ^ 2 → u ≤ v := fun hu hv huv => by
    have hs := Real.sqrt_le_sqrt huv
    rwa [Real.sqrt_sq hu, Real.sqrt_sq hv] at hs
  have h16 : a ^ 16 ≤ b ^ 16 := step (by positivity) (by positivity) (by convert h using 1 <;> ring)
  have h8 : a ^ 8 ≤ b ^ 8 := step (by positivity) (by positivity) (by convert h16 using 1 <;> ring)
  have h4 : a ^ 4 ≤ b ^ 4 := step (by positivity) (by positivity) (by convert h8 using 1 <;> ring)
  have h2 : a ^ 2 ≤ b ^ 2 := step (by positivity) (by positivity) (by convert h4 using 1 <;> ring)
  exact step ha hb h2

private lemma divisors_sq_le_q32 {r : ℕ} (hr : 1 ≤ r) :
    ((r.divisors.card : ℝ) ^ 2) ≤ divisorsPow128Const * q32 (r : ℝ) := by
  have hspec := (exists_divisors_pow_le_real 128 (by omega)).choose_spec.2 r hr
  change ((r.divisors.card : ℝ) ^ 128) ≤ divisorsPow128Const * (r : ℝ) at hspec
  have hC1 : 1 ≤ divisorsPow128Const := divisorsPow128Const_ge_one
  have hq_pow : (q32 (r : ℝ)) ^ 32 = (r : ℝ) := q32_pow_32 (Nat.cast_nonneg r)
  have hq_ge1 : (1 : ℝ) ≤ q32 (r : ℝ) := by
    refine le_of_pow_32_le zero_le_one (q32_nonneg _) ?_
    rw [one_pow, hq_pow]
    exact_mod_cast hr
  have h64 : (((r.divisors.card : ℝ) ^ 2) ^ 2) ^ 32 ≤
      ((divisorsPow128Const * q32 (r : ℝ)) ^ 2) ^ 32 := by
    calc (((r.divisors.card : ℝ) ^ 2) ^ 2) ^ 32
        = (r.divisors.card : ℝ) ^ 128 := by ring
      _ ≤ divisorsPow128Const * (r : ℝ) := hspec
      _ = (divisorsPow128Const * 1) * ((q32 (r : ℝ)) ^ 32 * 1) := by rw [hq_pow]; ring
      _ ≤ (divisorsPow128Const * divisorsPow128Const ^ 63) *
            ((q32 (r : ℝ)) ^ 32 * (q32 (r : ℝ)) ^ 32) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (one_le_pow₀ hC1) (by linarith))
            (mul_le_mul_of_nonneg_left (one_le_pow₀ hq_ge1) (by positivity))
            (by positivity) (by positivity)
      _ = ((divisorsPow128Const * q32 (r : ℝ)) ^ 2) ^ 32 := by ring
  have h2 := le_of_pow_32_le (by positivity) (by positivity) h64
  have hs := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hs

private lemma sum_tail_divisors_sq_div_mul_sqrt_le {B : ℝ} (hB_large : Real.exp 32 ≤ B) :
    (Real.log B) ^ 8 *
        (∑ r ∈ Finset.Ioc (K_mob B) (Nat.floor B),
          ((r.divisors.card : ℝ) ^ 2) / ((r : ℝ) * Real.sqrt (r : ℝ))) ≤
      130 * divisorsPow128Const := by
  let L := Real.log B
  let B_nat := Nat.floor B
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  have hC1 : 1 ≤ divisorsPow128Const := divisorsPow128Const_ge_one
  have hpt : ∀ r ∈ Finset.Ioc (K_mob B) B_nat,
      L ^ 8 * (((r.divisors.card : ℝ) ^ 2) / ((r : ℝ) * Real.sqrt (r : ℝ))) ≤
        divisorsPow128Const / ((r : ℝ) * q32 (r : ℝ)) := by
    intro r hr_mem
    obtain ⟨hr_gt, _⟩ := Finset.mem_Ioc.mp hr_mem
    have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hq_pow32 : (q32 (r : ℝ)) ^ 32 = (r : ℝ) := q32_pow_32 hr_pos.le
    have hq_pos : 0 < q32 (r : ℝ) := by
      by_contra hle
      have h0 : q32 (r : ℝ) = 0 := le_antisymm (not_lt.mp hle) (q32_nonneg _)
      rw [h0] at hq_pow32; norm_num at hq_pow32; linarith
    have hq_pow16 : (q32 (r : ℝ)) ^ 16 = Real.sqrt (r : ℝ) := by
      have h8 := q32_pow_8 (r : ℝ)
      calc (q32 (r : ℝ)) ^ 16 = ((q32 (r : ℝ)) ^ 8) ^ 2 := by ring
        _ = (Real.sqrt (Real.sqrt (r : ℝ))) ^ 2 := by rw [h8]
        _ = Real.sqrt (r : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hr_gt_L20 : L ^ 20 ≤ (r : ℝ) := by
      have h1 : K_mob B + 1 ≤ r := hr_gt
      have h2 : L ^ 20 < (K_mob B : ℝ) + 1 := Nat.lt_floor_add_one (L ^ 20)
      have h3 : (K_mob B : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
      linarith
    have hL8_le : L ^ 8 ≤ (q32 (r : ℝ)) ^ 14 := by
      refine le_of_pow_32_le (by positivity) (by positivity) ?_
      calc (L ^ 8) ^ 32 = L ^ 256 := by ring
        _ ≤ L ^ 280 := pow_le_pow_right₀ hL_ge1 (by omega)
        _ = (L ^ 20) ^ 14 := by ring
        _ ≤ (r : ℝ) ^ 14 := pow_le_pow_left₀ (by positivity) hr_gt_L20 14
        _ = ((q32 (r : ℝ)) ^ 32) ^ 14 := by rw [hq_pow32]
        _ = ((q32 (r : ℝ)) ^ 14) ^ 32 := by ring
    have hdiv_sq := divisors_sq_le_q32 hr1
    calc L ^ 8 * (((r.divisors.card : ℝ) ^ 2) / ((r : ℝ) * Real.sqrt (r : ℝ)))
        ≤ (q32 (r : ℝ)) ^ 14 * ((divisorsPow128Const * q32 (r : ℝ)) /
            ((r : ℝ) * (q32 (r : ℝ)) ^ 16)) := by
          rw [← hq_pow16]
          exact mul_le_mul hL8_le
            (div_le_div_of_nonneg_right hdiv_sq (by positivity))
            (by positivity) (by positivity)
      _ = (divisorsPow128Const * (q32 (r : ℝ)) ^ 15) /
            (((r : ℝ) * q32 (r : ℝ)) * (q32 (r : ℝ)) ^ 15) := by ring
      _ = divisorsPow128Const / ((r : ℝ) * q32 (r : ℝ)) := by
          exact mul_div_mul_right _ _ (pow_ne_zero 15 hq_pos.ne')
  have hsub_icc : Finset.Ioc (K_mob B) B_nat ⊆ Finset.Icc 1 B_nat := fun r hr => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hr
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  let K := Nat.log 2 B_nat + 1
  let Sh (k : ℕ) : Finset ℕ :=
    (Finset.Icc 1 B_nat).filter fun n => 2 ^ k ≤ n ∧ n < 2 * 2 ^ k
  have hcov : Finset.Icc 1 B_nat ⊆ (Finset.range K).biUnion Sh := by
    intro n hn
    obtain ⟨hn1, hnB⟩ := Finset.mem_Icc.mp hn
    let k := Nat.log 2 n
    have hk_hi : n < 2 * 2 ^ k := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rwa [pow_succ, mul_comm] at this
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnB)),
       Finset.mem_filter.mpr ⟨hn, Nat.pow_log_le_self 2 (by omega), hk_hi⟩⟩
  have h65_pow : ((65 / 64 : ℝ) ^ 32) ≤ 2 := by norm_num
  have hsh_bound : ∀ k ∈ Finset.range K,
      (∑ n ∈ Sh k, divisorsPow128Const / ((n : ℝ) * q32 (n : ℝ))) ≤
        2 * divisorsPow128Const * ((64 / 65 : ℝ) ^ k) := by
    intro k _
    have hcard_sh : ((Sh k).card : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have hs : Sh k ⊆ Finset.Ico (2 ^ k) (2 * 2 ^ k) := fun n hn =>
        Finset.mem_Ico.mpr (Finset.mem_filter.mp hn).2
      have hc : (Sh k).card ≤ 2 * 2 ^ k :=
        (Finset.card_le_card hs).trans (by rw [Nat.card_Ico]; omega)
      have hcr : ((Sh k).card : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hc
      push_cast at hcr; exact hcr
    have hq_2k : ((65 / 64 : ℝ) ^ k) ≤ q32 ((2 ^ k : ℕ) : ℝ) := by
      refine le_of_pow_32_le (by positivity) (q32_nonneg _) ?_
      rw [q32_pow_32 (Nat.cast_nonneg _), ← pow_mul, mul_comm k 32, pow_mul]
      have hc : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
      rw [← hc]
      exact pow_le_pow_left₀ (by positivity) h65_pow k
    have hterm_sh : ∀ n ∈ Sh k,
        divisorsPow128Const / ((n : ℝ) * q32 (n : ℝ)) ≤
          divisorsPow128Const / ((2 : ℝ) ^ k * ((65 / 64 : ℝ) ^ k)) := by
      intro n hn
      obtain ⟨_, hlo, _⟩ := Finset.mem_filter.mp hn
      have hlo_r : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      have hq_mono : q32 ((2 ^ k : ℕ) : ℝ) ≤ q32 (n : ℝ) := by
        unfold q32
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
          (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlo_r))))
      refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
      have hc : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
      rw [hc]
      exact mul_le_mul hlo_r (hq_2k.trans hq_mono) (by positivity) (Nat.cast_nonneg n)
    calc (∑ n ∈ Sh k, divisorsPow128Const / ((n : ℝ) * q32 (n : ℝ)))
        ≤ ∑ _n ∈ Sh k, divisorsPow128Const / ((2 : ℝ) ^ k * ((65 / 64 : ℝ) ^ k)) :=
          Finset.sum_le_sum hterm_sh
      _ = ((Sh k).card : ℝ) * (divisorsPow128Const / ((2 : ℝ) ^ k * ((65 / 64 : ℝ) ^ k))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (2 : ℝ) ^ k) * (divisorsPow128Const / ((2 : ℝ) ^ k * ((65 / 64 : ℝ) ^ k))) :=
          mul_le_mul_of_nonneg_right hcard_sh (by positivity)
      _ = 2 * divisorsPow128Const * ((64 / 65 : ℝ) ^ k) := by
          have h2_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          have h65_ne : ((65 / 64 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [h2_ne, h65_ne]
          rw [← mul_pow]; norm_num
  have hgeom_65 : (∑ k ∈ Finset.range K, ((64 / 65 : ℝ) ^ k)) ≤ 65 := by
    have hid : ∀ m : ℕ, (1 / 65 : ℝ) * (∑ k ∈ Finset.range m, ((64 / 65 : ℝ) ^ k)) =
        1 - (64 / 65 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring
    have h1 := hid K
    have hnn : (0 : ℝ) ≤ (64 / 65 : ℝ) ^ K := by positivity
    linarith
  rw [Finset.mul_sum]
  calc (∑ r ∈ Finset.Ioc (K_mob B) B_nat,
          L ^ 8 * (((r.divisors.card : ℝ) ^ 2) / ((r : ℝ) * Real.sqrt (r : ℝ))))
      ≤ ∑ r ∈ Finset.Ioc (K_mob B) B_nat, divisorsPow128Const / ((r : ℝ) * q32 (r : ℝ)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ r ∈ Finset.Icc 1 B_nat, divisorsPow128Const / ((r : ℝ) * q32 (r : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun _ _ _ =>
          div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (q32_nonneg _))
    _ ≤ ∑ r ∈ (Finset.range K).biUnion Sh, divisorsPow128Const / ((r : ℝ) * q32 (r : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ =>
          div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (q32_nonneg _))
    _ ≤ ∑ k ∈ Finset.range K, ∑ r ∈ Sh k, divisorsPow128Const / ((r : ℝ) * q32 (r : ℝ)) :=
        sum_biUnion_nonneg_le _ _ _ fun _ =>
          div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (q32_nonneg _))
    _ ≤ ∑ k ∈ Finset.range K, (2 * divisorsPow128Const * ((64 / 65 : ℝ) ^ k)) :=
        Finset.sum_le_sum hsh_bound
    _ = (2 * divisorsPow128Const) * (∑ k ∈ Finset.range K, ((64 / 65 : ℝ) ^ k)) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * divisorsPow128Const) * 65 :=
        mul_le_mul_of_nonneg_left hgeom_65 (by linarith)
    _ = 130 * divisorsPow128Const := by ring

private def mobiusTailShell5 (B : ℝ) (r X₀ Y₀ Z₀ E₀ A₀ : ℕ) :
    Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (mobiusTailSet B r).filter fun t =>
    X₀ ≤ MaxNorm2 t.1 ∧ MaxNorm2 t.1 < 2 * X₀ ∧
    Y₀ ≤ MaxNorm2 t.2.1 ∧ MaxNorm2 t.2.1 < 2 * Y₀ ∧
    Z₀ ≤ MaxNorm2 t.2.2 ∧ MaxNorm2 t.2.2 < 2 * Z₀ ∧
    E₀ ≤ (Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)) / r ∧
    (Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)) / r < 2 * E₀ ∧
    A₀ ≤ (sQuad t.2.2 t.1).natAbs / Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) ∧
    (sQuad t.2.2 t.1).natAbs / Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2) < 2 * A₀

private lemma card_mobiusTailShell5_le {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {r X₀ Y₀ Z₀ E₀ A₀ : ℕ}
    (hr : 1 ≤ r) (hX₀ : 1 ≤ X₀) (hY₀ : 1 ≤ Y₀) (hZ₀ : 1 ≤ Z₀)
    (hE₀ : 1 ≤ E₀) (hA₀ : 1 ≤ A₀)
    (hX_B : (X₀ : ℝ) ≤ 2 * B) (hZ_B : (Z₀ : ℝ) ≤ 2 * B) (hE_B : (E₀ : ℝ) ≤ 2 * B) :
    ((mobiusTailShell5 B r X₀ Y₀ Z₀ E₀ A₀).card : ℝ) ≤
      (96 * s5MultConst + 2488320) * B * (Real.log B) ^ 3 * (r.divisors.card : ℝ) /
        ((r : ℝ) * Real.sqrt (r : ℝ)) := by
  let L := Real.log B
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  let B_nat := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  let B_r := B_nat / r
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos_r
  have hBr_le : (B_r : ℝ) ≤ B / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos_r]
    have hnat : B_r * r ≤ B_nat := Nat.div_mul_le_self B_nat r
    have hc : ((B_r * r : ℕ) : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul] at hc
    exact hc.trans hBnat_le
  by_cases hne : (mobiusTailShell5 B r X₀ Y₀ Z₀ E₀ A₀).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨ht₀_tl, hx₀_lo, hx₀_hi, hy₀_lo, _, hz₀_lo, hz₀_hi, he₀_lo, _, ha₀_lo, _⟩ :=
      Finset.mem_filter.mp ht₀
    obtain ⟨ht₀_op, _, _, hr_dvd₀, hrH₀⟩ := Finset.mem_filter.mp ht₀_tl
    obtain ⟨⟨hx₀, hy₀, _, hF1₀, _⟩, _⟩ := mem_openTriplesFinset_iff.mp ht₀_op
    have hH₀_Br : chartHeightNat t₀.1 t₀.2.1 t₀.2.2 ≤ B_r :=
      (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; exact hrH₀)
    have hAYZ_le : (A₀ : ℝ) * (Y₀ : ℝ) ^ 2 * (Z₀ : ℝ) ≤ (2 * B) / (r : ℝ) := by
      have hb := sQuad_div_gcd_mul_sq_maxNorm2_right_le (z := t₀.2.2) hx₀.1 hy₀.1 hF1₀
      have hnat : A₀ * Y₀ ^ 2 * Z₀ ≤ 2 * B_r := by
        calc A₀ * Y₀ ^ 2 * Z₀
            ≤ ((sQuad t₀.2.2 t₀.1).natAbs /
                Int.gcd (F1Int t₀.1 t₀.2.1) (F2Int t₀.1 t₀.2.1 t₀.2.2)) *
              (MaxNorm2 t₀.2.1) ^ 2 * MaxNorm2 t₀.2.2 :=
              Nat.mul_le_mul (Nat.mul_le_mul ha₀_lo (Nat.pow_le_pow_left hy₀_lo 2)) hz₀_lo
          _ ≤ 2 * chartHeightNat t₀.1 t₀.2.1 t₀.2.2 := hb
          _ ≤ 2 * B_r := Nat.mul_le_mul_left 2 hH₀_Br
      have hc : ((A₀ * Y₀ ^ 2 * Z₀ : ℕ) : ℝ) ≤ ((2 * B_r : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc
      calc (A₀ : ℝ) * (Y₀ : ℝ) ^ 2 * (Z₀ : ℝ)
          ≤ 2 * (B_r : ℝ) := hc
        _ ≤ 2 * (B / (r : ℝ)) := mul_le_mul_of_nonneg_left hBr_le (by norm_num)
        _ = (2 * B) / (r : ℝ) := by ring
    have hrEA_le : r * E₀ * A₀ ≤ 16 * X₀ ^ 2 * Z₀ := by
      let g₀ := Int.gcd (F1Int t₀.1 t₀.2.1) (F2Int t₀.1 t₀.2.1 t₀.2.2)
      have hg₀_dvd : g₀ ∣ (sQuad t₀.2.2 t₀.1).natAbs := by
        have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := t₀.2.2) hx₀.1 hy₀.1
        change g₀ = Int.gcd (F1Int t₀.1 t₀.2.1) (sQuad t₀.2.2 t₀.1) at hgcd
        rw [hgcd]; exact Nat.gcd_dvd_right _ _
      have hs_le : (sQuad t₀.2.2 t₀.1).natAbs ≤ 16 * X₀ ^ 2 * Z₀ := by
        unfold sQuad
        have hz1_le : t₀.2.2.1.natAbs ≤ 2 * Z₀ := (le_max_left _ _).trans hz₀_hi.le
        have hz2_le : t₀.2.2.2.natAbs ≤ 2 * Z₀ := (le_max_right _ _).trans hz₀_hi.le
        have hx1_le : t₀.1.1.natAbs ≤ 2 * X₀ := (le_max_left _ _).trans hx₀_hi.le
        have hx2_le : t₀.1.2.natAbs ≤ 2 * X₀ := (le_max_right _ _).trans hx₀_hi.le
        calc (t₀.2.2.2 * t₀.1.1 ^ 2 - t₀.2.2.1 * t₀.1.2 ^ 2).natAbs
            ≤ (t₀.2.2.2 * t₀.1.1 ^ 2).natAbs + (t₀.2.2.1 * t₀.1.2 ^ 2).natAbs :=
              Int.natAbs_sub_le _ _
          _ = t₀.2.2.2.natAbs * t₀.1.1.natAbs ^ 2 + t₀.2.2.1.natAbs * t₀.1.2.natAbs ^ 2 := by
              simp [Int.natAbs_mul, Int.natAbs_pow]
          _ ≤ (2 * Z₀) * (2 * X₀) ^ 2 + (2 * Z₀) * (2 * X₀) ^ 2 :=
              Nat.add_le_add
                (Nat.mul_le_mul hz2_le (Nat.pow_le_pow_left hx1_le 2))
                (Nat.mul_le_mul hz1_le (Nat.pow_le_pow_left hx2_le 2))
          _ = 16 * X₀ ^ 2 * Z₀ := by ring
      calc r * E₀ * A₀
          ≤ (r * (g₀ / r)) * ((sQuad t₀.2.2 t₀.1).natAbs / g₀) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left r he₀_lo) ha₀_lo
        _ = g₀ * ((sQuad t₀.2.2 t₀.1).natAbs / g₀) := by rw [Nat.mul_div_cancel' hr_dvd₀]
        _ = (sQuad t₀.2.2 t₀.1).natAbs := Nat.mul_div_cancel' hg₀_dvd
        _ ≤ 16 * X₀ ^ 2 * Z₀ := hs_le
    let Y_fib (s : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : Finset (ℤ × ℤ) :=
      (yFiberFoldedDiv s.1 s.2.1 B_r (r * s.2.2)).filter
        (fun y => Y₀ ≤ MaxNorm2 y ∧ MaxNorm2 y < 2 * Y₀)
    have hfib_sub :
        mobiusTailShell5 B r X₀ Y₀ Z₀ E₀ A₀ ⊆ (s5MultTriples r X₀ Z₀ E₀ A₀).biUnion
          (fun s => (Y_fib s).image (fun y => (s.1, (y, s.2.1)))) := by
      intro t ht
      obtain ⟨ht_tl, hx_lo, hx_hi, hy_lo, hy_hi, hz_lo, hz_hi, he_lo, he_hi, ha_lo, ha_hi⟩ :=
        Finset.mem_filter.mp ht
      obtain ⟨ht_op, hxy_le, _, hr_dvd, hrH⟩ := Finset.mem_filter.mp ht_tl
      obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, _⟩ := mem_openTriplesFinset_iff.mp ht_op
      have hH_Br : chartHeightNat t.1 t.2.1 t.2.2 ≤ B_r :=
        (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; exact hrH)
      let g := Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
      let e := g / r
      have hre_eq : r * e = g := Nat.mul_div_cancel' hr_dvd
      have hg_dvd_s : g ∣ (sQuad t.2.2 t.1).natAbs := by
        have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := t.2.2) hx.1 hy.1
        change g = Int.gcd (F1Int t.1 t.2.1) (sQuad t.2.2 t.1) at hgcd
        rw [hgcd]; exact Nat.gcd_dvd_right _ _
      have hx_box : t.1 ∈ intBox2 (2 * X₀) := mem_intBox2_iff.mpr hx_hi.le
      have hz_box : t.2.2 ∈ intBox2 (2 * Z₀) := mem_intBox2_iff.mpr hz_hi.le
      have hy_box : t.2.1 ∈ intBox2 B_r := by
        refine mem_intBox2_iff.mpr ?_
        have hp := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
        have h1 : MaxNorm2 t.2.1 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
          calc MaxNorm2 t.2.1 = (1 * MaxNorm2 t.2.1) * 1 := by ring
            _ ≤ (MaxNorm2 t.1 * MaxNorm2 t.2.1) * (MaxNorm2 t.2.2) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul hx.maxNorm2_pos le_rfl)
                  (Nat.one_le_pow 2 _ hz.maxNorm2_pos)
        exact h1.trans (hp.trans hH_Br)
      have hs5_mem : (t.1, (t.2.2, e)) ∈ s5MultTriples r X₀ Z₀ E₀ A₀ := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hx_box, hx, hx_lo, hx_hi⟩,
             Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hz_box, hz, hnsq, hz_lo, hz_hi⟩,
               Finset.mem_Ico.mpr ⟨he_lo, he_hi⟩⟩⟩,
           ?_, ?_, ?_⟩
        · dsimp; rwa [hre_eq]
        · dsimp; rwa [hre_eq]
        · dsimp; rwa [hre_eq]
      have hy_mem : t.2.1 ∈ Y_fib (t.1, (t.2.2, e)) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hy_box, hy, hxy_le, hF1, hre_eq.symm, hH_Br⟩, hy_lo, hy_hi⟩
      exact Finset.mem_biUnion.mpr ⟨(t.1, (t.2.2, e)), hs5_mem,
        Finset.mem_image.mpr ⟨t.2.1, hy_mem, by cases t with | mk x yz => cases yz; rfl⟩⟩
    let M_r : ℝ :=
      min ((48 * (Y₀ : ℝ) ^ 2) / ((r : ℝ) * (E₀ : ℝ)))
          ((12 * B) / ((r : ℝ) * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2))
    have hMr_nn : 0 ≤ M_r := le_min (by positivity) (by positivity)
    have hy_bound : ∀ s ∈ s5MultTriples r X₀ Z₀ E₀ A₀, ((Y_fib s).card : ℝ) ≤ M_r := by
      intro ⟨x, z, e⟩ hs
      obtain ⟨hprod, hre_dvd, _, _⟩ := Finset.mem_filter.mp hs
      obtain ⟨hx_f, hprod2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hz_f, he_ico⟩ := Finset.mem_product.mp hprod2
      obtain ⟨_, hx_can, hx_lo, _⟩ := Finset.mem_filter.mp hx_f
      obtain ⟨_, hz_can, hnsq, hz_lo, _⟩ := Finset.mem_filter.mp hz_f
      have he_lo := (Finset.mem_Ico.mp he_ico).1
      dsimp only at hre_dvd hx_can hx_lo hz_can hnsq hz_lo he_lo
      have hsx : sQuad z x ≠ 0 := sQuad_ne_zero_of_not_isSquare hx_can.ne_zero hnsq
      obtain ⟨hb1, hb2, _⟩ :=
        card_yFiberFoldedDiv_dyadic_le (B_nat := B_r) (e := r * e) (Y₀ := Y₀)
          hx_can hz_can hsx hre_dvd hY₀
      refine le_min ?_ ?_
      · have hre_ge : (r : ℝ) * (E₀ : ℝ) ≤ ((r * e : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast he_lo) (Nat.cast_nonneg r)
        have hE_pos_r : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE₀
        calc ((Y_fib (x, z, e)).card : ℝ)
            ≤ (48 / ((r * e : ℕ) : ℝ)) * (Y₀ : ℝ) ^ 2 := hb1
          _ = (48 * (Y₀ : ℝ) ^ 2) / ((r * e : ℕ) : ℝ) := by ring
          _ ≤ (48 * (Y₀ : ℝ) ^ 2) / ((r : ℝ) * (E₀ : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hr_pos_r hE_pos_r) hre_ge
      · have hX_pos_r : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast hX₀
        have hZ_pos_r : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
        have hxz_ge : (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2 ≤
            (MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2 :=
          mul_le_mul
            (pow_le_pow_left₀ (Nat.cast_nonneg X₀) (by exact_mod_cast hx_lo) 2)
            (pow_le_pow_left₀ (Nat.cast_nonneg Z₀) (by exact_mod_cast hz_lo) 2)
            (by positivity) (by positivity)
        calc ((Y_fib (x, z, e)).card : ℝ)
            ≤ (12 * (B_r : ℝ)) / ((MaxNorm2 x : ℝ) ^ 2 * (MaxNorm2 z : ℝ) ^ 2) := hb2
          _ ≤ (12 * (B / (r : ℝ))) / ((X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hBr_le (by norm_num))
                (by positivity) hxz_ge
          _ = (12 * B) / ((r : ℝ) * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := by ring
    have hcard_prod : ((mobiusTailShell5 B r X₀ Y₀ Z₀ E₀ A₀).card : ℝ) ≤
        ((s5MultTriples r X₀ Z₀ E₀ A₀).card : ℝ) * M_r := by
      have hnat : (mobiusTailShell5 B r X₀ Y₀ Z₀ E₀ A₀).card ≤
          ∑ s ∈ s5MultTriples r X₀ Z₀ E₀ A₀, (Y_fib s).card :=
        (Finset.card_le_card hfib_sub).trans
          (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun s _ => Finset.card_image_le))
      calc ((mobiusTailShell5 B r X₀ Y₀ Z₀ E₀ A₀).card : ℝ)
          ≤ ∑ s ∈ s5MultTriples r X₀ Z₀ E₀ A₀, ((Y_fib s).card : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ _s ∈ s5MultTriples r X₀ Z₀ E₀ A₀, M_r := Finset.sum_le_sum hy_bound
        _ = ((s5MultTriples r X₀ Z₀ E₀ A₀).card : ℝ) * M_r := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hs5 := card_s5MultTriples_dyadic_le hB_large hr hX₀ hZ₀ hE₀ hA₀ hX_B hZ_B hE_B
    have hE_ne : (E₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : E₀ ≠ 0)
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos_r.ne'
    have hsr_ne : Real.sqrt (r : ℝ) ≠ 0 := hsr_pos.ne'
    have hpart1 :
        (s5MultConst * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
          (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) * M_r ≤
        96 * s5MultConst * B * L ^ 3 * (r.divisors.card : ℝ) /
          ((r : ℝ) * Real.sqrt (r : ℝ)) := by
      have hMr1 : M_r ≤ (48 * (Y₀ : ℝ) ^ 2) / ((r : ℝ) * (E₀ : ℝ)) := min_le_left _ _
      have hEAZ_Mr : ((E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) * M_r ≤ (96 * B) / ((r : ℝ) ^ 2) := by
        calc ((E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) * M_r
            ≤ ((E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) *
                ((48 * (Y₀ : ℝ) ^ 2) / ((r : ℝ) * (E₀ : ℝ))) :=
              mul_le_mul_of_nonneg_left hMr1 (by positivity)
          _ = (48 / (r : ℝ)) * ((A₀ : ℝ) * (Y₀ : ℝ) ^ 2 * (Z₀ : ℝ)) := by
              field_simp [hr_ne, hE_ne]
          _ ≤ (48 / (r : ℝ)) * ((2 * B) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_left hAYZ_le (by positivity)
          _ = (96 * B) / ((r : ℝ) ^ 2) := by ring
      calc (s5MultConst * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
              (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) * M_r
          = (s5MultConst * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) *
              (((E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ)) * M_r) := by ring
        _ ≤ (s5MultConst * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ)) *
              ((96 * B) / ((r : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hEAZ_Mr (by have := s5MultConst_pos; positivity)
        _ = (96 * s5MultConst * B * L ^ 3 * (r.divisors.card : ℝ) * (Real.sqrt (r : ℝ)) ^ 2) /
              ((r : ℝ) ^ 2 * Real.sqrt (r : ℝ)) := by
            field_simp [hr_ne, hsr_ne]
        _ = 96 * s5MultConst * B * L ^ 3 * (r.divisors.card : ℝ) /
              ((r : ℝ) * Real.sqrt (r : ℝ)) := by
            rw [Real.sq_sqrt hr_pos_r.le]
            field_simp [hr_ne, hsr_ne]
    have hpart2 :
        (51840 * L ^ 2 * (r.divisors.card : ℝ) *
          ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ)) * M_r ≤
        2488320 * B * L ^ 3 * (r.divisors.card : ℝ) /
          ((r : ℝ) * Real.sqrt (r : ℝ)) := by
      have hmin_XZ : ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 ≤ (X₀ : ℝ) * (Z₀ : ℝ) := by
        have : (min X₀ Z₀) ^ 2 ≤ X₀ * Z₀ := by
          rw [sq]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
        exact_mod_cast this
      have hmin_EA :
          ((min E₀ A₀ : ℕ) : ℝ) ≤
            (4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) / Real.sqrt (r : ℝ) := by
        rw [le_div_iff₀ hsr_pos]
        have h1 : r * (min E₀ A₀) ^ 2 ≤ 16 * X₀ ^ 2 * Z₀ := by
          calc r * (min E₀ A₀) ^ 2
              = r * (min E₀ A₀ * min E₀ A₀) := by rw [sq]
            _ ≤ r * (E₀ * A₀) := Nat.mul_le_mul_left r
                (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _))
            _ = r * E₀ * A₀ := (mul_assoc _ _ _).symm
            _ ≤ 16 * X₀ ^ 2 * Z₀ := hrEA_le
        have hcr : (r : ℝ) * ((min E₀ A₀ : ℕ) : ℝ) ^ 2 ≤ 16 * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) := by
          have hc : ((r * (min E₀ A₀) ^ 2 : ℕ) : ℝ) ≤ ((16 * X₀ ^ 2 * Z₀ : ℕ) : ℝ) := by
            exact_mod_cast h1
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat] at hc
          exact hc
        have hsq_le : (((min E₀ A₀ : ℕ) : ℝ) * Real.sqrt (r : ℝ)) ^ 2 ≤
            (4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr_pos_r.le, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg Z₀)]
          linarith
        have hsq := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsq
      have hMr2 : M_r ≤ (12 * B) / ((r : ℝ) * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2) := min_le_right _ _
      have hsZ_ge1 : (1 : ℝ) ≤ Real.sqrt (Z₀ : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hZ₀)
      have hX_ne : (X₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : X₀ ≠ 0)
      have hZ_pos_r : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
      have hsZ_pos : 0 < Real.sqrt (Z₀ : ℝ) := Real.sqrt_pos.mpr hZ_pos_r
      have hsZ_ne : Real.sqrt (Z₀ : ℝ) ≠ 0 := hsZ_pos.ne'
      have hL2_le_L3 : L ^ 2 ≤ L ^ 3 := by
        calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
          _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
          _ = L ^ 3 := by ring
      calc (51840 * L ^ 2 * (r.divisors.card : ℝ) *
              ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ)) * M_r
          ≤ (51840 * L ^ 2 * (r.divisors.card : ℝ) * ((X₀ : ℝ) * (Z₀ : ℝ)) *
              ((4 * (X₀ : ℝ) * Real.sqrt (Z₀ : ℝ)) / Real.sqrt (r : ℝ))) *
            ((12 * B) / ((r : ℝ) * (X₀ : ℝ) ^ 2 * (Z₀ : ℝ) ^ 2)) :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_left hmin_XZ (by positivity))
                hmin_EA (Nat.cast_nonneg _) (by positivity))
              hMr2 hMr_nn (by positivity)
        _ = ((2488320 * B * L ^ 2 * (r.divisors.card : ℝ)) /
              ((r : ℝ) * Real.sqrt (r : ℝ))) / Real.sqrt (Z₀ : ℝ) := by
            have hZ2 : (Z₀ : ℝ) ^ 2 = (Z₀ : ℝ) * (Real.sqrt (Z₀ : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt hZ_pos_r.le]; ring
            rw [hZ2]
            field_simp [hX_ne, hZ_pos_r.ne', hsZ_ne, hr_ne, hsr_ne]; ring
        _ ≤ ((2488320 * B * L ^ 2 * (r.divisors.card : ℝ)) /
              ((r : ℝ) * Real.sqrt (r : ℝ))) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hsZ_ge1
        _ ≤ 2488320 * B * L ^ 3 * (r.divisors.card : ℝ) /
              ((r : ℝ) * Real.sqrt (r : ℝ)) := by
            rw [div_one]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hnn : 0 ≤ 2488320 * B * (r.divisors.card : ℝ) := by positivity
            calc 2488320 * B * L ^ 2 * (r.divisors.card : ℝ)
                = (2488320 * B * (r.divisors.card : ℝ)) * L ^ 2 := by ring
              _ ≤ (2488320 * B * (r.divisors.card : ℝ)) * L ^ 3 :=
                  mul_le_mul_of_nonneg_left hL2_le_L3 hnn
              _ = _ := by ring
    calc ((mobiusTailShell5 B r X₀ Y₀ Z₀ E₀ A₀).card : ℝ)
        ≤ ((s5MultTriples r X₀ Z₀ E₀ A₀).card : ℝ) * M_r := hcard_prod
      _ ≤ (s5MultConst * L ^ 3 * Real.sqrt (r : ℝ) * (r.divisors.card : ℝ) *
            (E₀ : ℝ) * (A₀ : ℝ) * (Z₀ : ℝ) +
          51840 * L ^ 2 * (r.divisors.card : ℝ) *
            ((min X₀ Z₀ : ℕ) : ℝ) ^ 2 * ((min E₀ A₀ : ℕ) : ℝ)) * M_r :=
          mul_le_mul_of_nonneg_right hs5 hMr_nn
      _ ≤ 96 * s5MultConst * B * L ^ 3 * (r.divisors.card : ℝ) /
            ((r : ℝ) * Real.sqrt (r : ℝ)) +
          2488320 * B * L ^ 3 * (r.divisors.card : ℝ) /
            ((r : ℝ) * Real.sqrt (r : ℝ)) := by
          rw [add_mul]; exact add_le_add hpart1 hpart2
      _ = (96 * s5MultConst + 2488320) * B * L ^ 3 * (r.divisors.card : ℝ) /
            ((r : ℝ) * Real.sqrt (r : ℝ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have := s5MultConst_pos
    positivity

private def mobiusTailConst : ℝ :=
  3125 * (96 * s5MultConst + 2488320)

private lemma mobiusTailConst_pos : 0 < mobiusTailConst := by
  unfold mobiusTailConst
  have := s5MultConst_pos
  positivity

private lemma card_mobiusTailSet_le {B : ℝ} (hB_large : Real.exp 32 ≤ B)
    {r : ℕ} (hr : 1 ≤ r) :
    ((mobiusTailSet B r).card : ℝ) ≤
      mobiusTailConst * B * (Real.log B) ^ 8 * (r.divisors.card : ℝ) /
        ((r : ℝ) * Real.sqrt (r : ℝ)) := by
  let L := Real.log B
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB_large
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB_large
  let B_nat := Nat.floor B
  have hBnat_le : (B_nat : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have h2_le_B : (2 : ℝ) ≤ B := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2e 32
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have hBnat_pos : 1 ≤ B_nat := Nat.floor_pos.mpr (by linarith)
  let K₁ := Nat.log 2 B_nat
  let K₂ := Nat.log 2 (2 * B_nat)
  have hK1_le : ((K₁ + 1 : ℕ) : ℝ) ≤ 5 * L := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have hexp_K : Real.exp ((K₁ : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp L := by
      rw [Real.exp_nat_mul, Real.exp_log hB_pos]
      have hk2 : (2 : ℝ) ^ K₁ ≤ (B_nat : ℝ) := by
        have hnat := Nat.pow_log_le_self 2 (by omega : B_nat ≠ 0)
        have hc : ((2 ^ K₁ : ℕ) : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hnat
        push_cast at hc; exact hc
      exact (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half K₁).trans (hk2.trans hBnat_le)
    have := Real.exp_le_exp.mp hexp_K
    push_cast; linarith
  have hK2_le : ((K₂ + 1 : ℕ) : ℝ) ≤ 5 * L := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have hexp_K : Real.exp ((K₂ : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp (2 * L) := by
      rw [Real.exp_nat_mul]
      calc (Real.exp (1 / 2 : ℝ)) ^ K₂
          ≤ (2 : ℝ) ^ K₂ := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half K₂
        _ ≤ ((2 * B_nat : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        _ ≤ 2 * B := by push_cast; linarith
        _ ≤ B * B := by nlinarith
        _ = Real.exp (2 * L) := by dsimp [L]; rw [two_mul, Real.exp_add, Real.exp_log hB_pos]
    have := Real.exp_le_exp.mp hexp_K
    push_cast; linarith
  let Idx5 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Finset.range (K₁ + 1) ×ˢ Finset.range (K₁ + 1) ×ˢ Finset.range (K₁ + 1) ×ˢ
      Finset.range (K₂ + 1) ×ˢ Finset.range (K₂ + 1)
  let Sh5 (idx : ℕ × ℕ × ℕ × ℕ × ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
    mobiusTailShell5 B r (2 ^ idx.1) (2 ^ idx.2.1) (2 ^ idx.2.2.1)
      (2 ^ idx.2.2.2.1) (2 ^ idx.2.2.2.2)
  have hcov : mobiusTailSet B r ⊆ Idx5.biUnion Sh5 := by
    intro t ht
    obtain ⟨ht_op, _, _, hr_dvd, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨hx, hy, hz, hF1, hnsq⟩, hH_r⟩ := mem_openTriplesFinset_iff.mp ht_op
    have hH : chartHeightNat t.1 t.2.1 t.2.2 ≤ B_nat := Nat.le_floor hH_r
    have hp := prod_maxNorm2_le_chartHeightNat (x := t.1) (y := t.2.1) (z := t.2.2) hF1
    have hx_pos := hx.maxNorm2_pos
    have hy_pos := hy.maxNorm2_pos
    have hz_pos := hz.maxNorm2_pos
    have hx_le_B : MaxNorm2 t.1 ≤ B_nat := by
      have h1 : MaxNorm2 t.1 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
        calc MaxNorm2 t.1 = (MaxNorm2 t.1 * 1) * 1 := by ring
          _ ≤ (MaxNorm2 t.1 * MaxNorm2 t.2.1) * (MaxNorm2 t.2.2) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul le_rfl hy_pos) (Nat.one_le_pow 2 _ hz_pos)
      exact h1.trans (hp.trans hH)
    have hy_le_B : MaxNorm2 t.2.1 ≤ B_nat := by
      have h1 : MaxNorm2 t.2.1 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
        calc MaxNorm2 t.2.1 = (1 * MaxNorm2 t.2.1) * 1 := by ring
          _ ≤ (MaxNorm2 t.1 * MaxNorm2 t.2.1) * (MaxNorm2 t.2.2) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hx_pos le_rfl) (Nat.one_le_pow 2 _ hz_pos)
      exact h1.trans (hp.trans hH)
    have hz_le_B : MaxNorm2 t.2.2 ≤ B_nat := by
      have h1 : MaxNorm2 t.2.2 ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by
        calc MaxNorm2 t.2.2 = 1 * 1 * (1 * MaxNorm2 t.2.2) := by ring
          _ ≤ MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2 * MaxNorm2 t.2.2) :=
              Nat.mul_le_mul (Nat.mul_le_mul hx_pos hy_pos) (Nat.mul_le_mul hz_pos le_rfl)
          _ = MaxNorm2 t.1 * MaxNorm2 t.2.1 * (MaxNorm2 t.2.2) ^ 2 := by ring
      exact h1.trans (hp.trans hH)
    let g := Int.gcd (F1Int t.1 t.2.1) (F2Int t.1 t.2.1 t.2.2)
    have hg_bds := gcd_and_F1Int_le_two_chartHeightNat hz hF1
    let e := g / r
    have he_pos : 1 ≤ e := Nat.div_pos (Nat.le_of_dvd hg_bds.1 hr_dvd) hr
    have he_le : e ≤ 2 * B_nat :=
      (Nat.div_le_self g r).trans ((hg_bds.2.1.trans hg_bds.2.2).trans (Nat.mul_le_mul_left 2 hH))
    let a' := (sQuad t.2.2 t.1).natAbs / g
    have hg_dvd_s : g ∣ (sQuad t.2.2 t.1).natAbs := by
      have hgcd := gcd_F1Int_F2Int_eq_sQuad_left (z := t.2.2) hx.1 hy.1
      change g = Int.gcd (F1Int t.1 t.2.1) (sQuad t.2.2 t.1) at hgcd
      rw [hgcd]; exact Nat.gcd_dvd_right _ _
    have hsx : sQuad t.2.2 t.1 ≠ 0 := sQuad_ne_zero_of_not_isSquare hx.ne_zero hnsq
    have ha'_pos : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hsx) hg_dvd_s) hg_bds.1
    have ha'_le : a' ≤ 2 * B_nat := by
      have hbez := sQuad_div_gcd_mul_sq_maxNorm2_right_le (z := t.2.2) hx.1 hy.1 hF1
      have hy2_pos : 1 ≤ (MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2 :=
        Nat.mul_pos (Nat.one_le_pow 2 _ hy_pos) hz_pos
      calc a' = a' * 1 := (mul_one _).symm
        _ ≤ a' * ((MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2) := Nat.mul_le_mul_left a' hy2_pos
        _ = a' * (MaxNorm2 t.2.1) ^ 2 * MaxNorm2 t.2.2 := by ring
        _ ≤ 2 * chartHeightNat t.1 t.2.1 t.2.2 := hbez
        _ ≤ 2 * B_nat := Nat.mul_le_mul_left 2 hH
    let i := Nat.log 2 (MaxNorm2 t.1)
    let m := Nat.log 2 (MaxNorm2 t.2.1)
    let k := Nat.log 2 (MaxNorm2 t.2.2)
    let l := Nat.log 2 e
    let j := Nat.log 2 a'
    have hi_hi : MaxNorm2 t.1 < 2 * 2 ^ i := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 t.1)
      rwa [pow_succ, mul_comm] at this
    have hm_hi : MaxNorm2 t.2.1 < 2 * 2 ^ m := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 t.2.1)
      rwa [pow_succ, mul_comm] at this
    have hk_hi : MaxNorm2 t.2.2 < 2 * 2 ^ k := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (MaxNorm2 t.2.2)
      rwa [pow_succ, mul_comm] at this
    have hl_hi : e < 2 * 2 ^ l := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) e
      rwa [pow_succ, mul_comm] at this
    have hj_hi : a' < 2 * 2 ^ j := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a'
      rwa [pow_succ, mul_comm] at this
    have hidx_mem : (i, m, k, l, j) ∈ Idx5 :=
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hx_le_B)),
         Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hy_le_B)),
           Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hz_le_B)),
             Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) he_le)),
               Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) ha'_le))⟩⟩⟩⟩
    have ht_sh : t ∈ Sh5 (i, m, k, l, j) :=
      Finset.mem_filter.mpr
        ⟨ht,
         Nat.pow_log_le_self 2 (by omega), hi_hi,
         Nat.pow_log_le_self 2 (by omega), hm_hi,
         Nat.pow_log_le_self 2 (by omega), hk_hi,
         Nat.pow_log_le_self 2 (by omega), hl_hi,
         Nat.pow_log_le_self 2 (by omega), hj_hi⟩
    exact Finset.mem_biUnion.mpr ⟨(i, m, k, l, j), hidx_mem, ht_sh⟩
  have hpow_K1 : ∀ u ∈ Finset.range (K₁ + 1), ((2 ^ u : ℕ) : ℝ) ≤ 2 * B := fun u hu => by
    have hu_le : u ≤ K₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hn : 2 ^ u ≤ B_nat :=
      (Nat.pow_le_pow_right (by norm_num) hu_le).trans (Nat.pow_log_le_self 2 (by omega))
    have hc : ((2 ^ u : ℕ) : ℝ) ≤ (B_nat : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_K2 : ∀ u ∈ Finset.range (K₂ + 1), ((2 ^ u : ℕ) : ℝ) ≤ 2 * B := fun u hu => by
    have hu_le : u ≤ K₂ := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hn : 2 ^ u ≤ 2 * B_nat :=
      (Nat.pow_le_pow_right (by norm_num) hu_le).trans (Nat.pow_log_le_self 2 (by omega))
    have hc : ((2 ^ u : ℕ) : ℝ) ≤ ((2 * B_nat : ℕ) : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_mul, Nat.cast_ofNat] at hc
    linarith
  have hsh_bound : ∀ idx ∈ Idx5,
      ((Sh5 idx).card : ℝ) ≤
        (96 * s5MultConst + 2488320) * B * L ^ 3 * (r.divisors.card : ℝ) /
          ((r : ℝ) * Real.sqrt (r : ℝ)) := by
    intro ⟨i, m, k, l, j⟩ hidx
    obtain ⟨hi_r, hm_r, hk_r, hl_r, _⟩ :=
      show i ∈ Finset.range (K₁ + 1) ∧ m ∈ Finset.range (K₁ + 1) ∧
           k ∈ Finset.range (K₁ + 1) ∧ l ∈ Finset.range (K₂ + 1) ∧
           j ∈ Finset.range (K₂ + 1) by
        simpa [Idx5] using hidx
    exact card_mobiusTailShell5_le hB_large hr
      (Nat.one_le_pow i 2 (by norm_num))
      (Nat.one_le_pow m 2 (by norm_num))
      (Nat.one_le_pow k 2 (by norm_num))
      (Nat.one_le_pow l 2 (by norm_num))
      (Nat.one_le_pow j 2 (by norm_num))
      (hpow_K1 i hi_r) (hpow_K1 k hk_r) (hpow_K2 l hl_r)
  have hIdx_card : (Idx5.card : ℝ) ≤ 3125 * L ^ 5 := by
    have hc : (Idx5.card : ℝ) =
        ((K₁ + 1 : ℕ) : ℝ) * ((K₁ + 1 : ℕ) : ℝ) * ((K₁ + 1 : ℕ) : ℝ) *
          ((K₂ + 1 : ℕ) : ℝ) * ((K₂ + 1 : ℕ) : ℝ) := by
      dsimp [Idx5]
      simp only [Finset.card_product, Finset.card_range, Nat.cast_mul]
      ring
    rw [hc]
    calc ((K₁ + 1 : ℕ) : ℝ) * ((K₁ + 1 : ℕ) : ℝ) * ((K₁ + 1 : ℕ) : ℝ) *
            ((K₂ + 1 : ℕ) : ℝ) * ((K₂ + 1 : ℕ) : ℝ)
        ≤ (5 * L) * (5 * L) * (5 * L) * (5 * L) * (5 * L) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul
                (mul_le_mul hK1_le hK1_le (Nat.cast_nonneg _) (by positivity))
                hK1_le (Nat.cast_nonneg _) (by positivity))
              hK2_le (Nat.cast_nonneg _) (by positivity))
            hK2_le (Nat.cast_nonneg _) (by positivity)
      _ = 3125 * L ^ 5 := by ring
  have hnat_cov : (mobiusTailSet B r).card ≤ ∑ idx ∈ Idx5, (Sh5 idx).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hs5M_pos := s5MultConst_pos
  calc ((mobiusTailSet B r).card : ℝ)
      ≤ ∑ idx ∈ Idx5, ((Sh5 idx).card : ℝ) := by exact_mod_cast hnat_cov
    _ ≤ ∑ _idx ∈ Idx5,
          ((96 * s5MultConst + 2488320) * B * L ^ 3 * (r.divisors.card : ℝ) /
            ((r : ℝ) * Real.sqrt (r : ℝ))) := Finset.sum_le_sum hsh_bound
    _ = (Idx5.card : ℝ) *
          ((96 * s5MultConst + 2488320) * B * L ^ 3 * (r.divisors.card : ℝ) /
            ((r : ℝ) * Real.sqrt (r : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3125 * L ^ 5) *
          ((96 * s5MultConst + 2488320) * B * L ^ 3 * (r.divisors.card : ℝ) /
            ((r : ℝ) * Real.sqrt (r : ℝ))) :=
        mul_le_mul_of_nonneg_right hIdx_card (by positivity)
    _ = mobiusTailConst * B * L ^ 8 * (r.divisors.card : ℝ) /
          ((r : ℝ) * Real.sqrt (r : ℝ)) := by
        unfold mobiusTailConst; ring

/-- **Main Truncated Möbius Congruence Reduction**:
For `B ≥ exp 32`, `(openTriplesFinset B).card` equals `2` times the truncated Möbius congruence
sum over `1 ≤ e ≤ 4 ⌊B⌋₊` and `1 ≤ k ≤ ⌊(log B)²⁰⌋₊` up to `O(B (log B)² (log log B)²)`. -/
theorem abs_openTriples_sub_two_mobius_main_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      |((openTriplesFinset B).card : ℝ) -
        2 * (∑ e ∈ Finset.Icc 1 (4 * Nat.floor B),
              ∑ k ∈ Finset.Icc 1 (K_mob B),
                (ArithmeticFunction.moebius k : ℝ) *
                  ((mainCongruenceTriples B e k).card : ℝ))| ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  obtain ⟨C_sh, hC_sh, hsh⟩ := abs_openTriples_sub_two_mainShaved_le
  let C_tl : ℝ := 260 * divisorsPow128Const * mobiusTailConst
  have hCtl_pos : 0 < C_tl := by
    dsimp [C_tl]
    have := divisorsPow128Const_ge_one
    have := mobiusTailConst_pos
    positivity
  refine ⟨C_sh + C_tl, by positivity, ?_⟩
  intro B hB
  let L := Real.log B
  let LL := Real.log L
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL_ge32 : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hLL_ge1 : (1 : ℝ) ≤ LL := by
    dsimp [LL]
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
    have he1_le_4 : Real.exp 1 ≤ 4 := by
      calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
        _ ≤ 2 * 2 := mul_le_mul he_half he_half (Real.exp_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have h1 := hsh B hB
  have h2 := abs_mainShaved_sub_mobius_trunc_le_tailSum hB
  have htail :
      (∑ r ∈ Finset.Ioc (K_mob B) (Nat.floor B),
        (r.divisors.card : ℝ) * ((mobiusTailSet B r).card : ℝ)) ≤
      130 * divisorsPow128Const * mobiusTailConst * B := by
    have hpt : ∀ r ∈ Finset.Ioc (K_mob B) (Nat.floor B),
        (r.divisors.card : ℝ) * ((mobiusTailSet B r).card : ℝ) ≤
          (mobiusTailConst * B) *
            (L ^ 8 * (((r.divisors.card : ℝ) ^ 2) / ((r : ℝ) * Real.sqrt (r : ℝ)))) := by
      intro r hr_mem
      have hr_gt := (Finset.mem_Ioc.mp hr_mem).1
      have hcard := card_mobiusTailSet_le hB (by omega : 1 ≤ r)
      calc (r.divisors.card : ℝ) * ((mobiusTailSet B r).card : ℝ)
          ≤ (r.divisors.card : ℝ) *
              (mobiusTailConst * B * L ^ 8 * (r.divisors.card : ℝ) /
                ((r : ℝ) * Real.sqrt (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)
        _ = (mobiusTailConst * B) *
              (L ^ 8 * (((r.divisors.card : ℝ) ^ 2) / ((r : ℝ) * Real.sqrt (r : ℝ)))) := by
            ring
    calc (∑ r ∈ Finset.Ioc (K_mob B) (Nat.floor B),
            (r.divisors.card : ℝ) * ((mobiusTailSet B r).card : ℝ))
        ≤ ∑ r ∈ Finset.Ioc (K_mob B) (Nat.floor B),
            (mobiusTailConst * B) *
              (L ^ 8 * (((r.divisors.card : ℝ) ^ 2) / ((r : ℝ) * Real.sqrt (r : ℝ)))) :=
          Finset.sum_le_sum hpt
      _ = (mobiusTailConst * B) *
            (L ^ 8 *
              (∑ r ∈ Finset.Ioc (K_mob B) (Nat.floor B),
                ((r.divisors.card : ℝ) ^ 2) / ((r : ℝ) * Real.sqrt (r : ℝ)))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (mobiusTailConst * B) * (130 * divisorsPow128Const) :=
          mul_le_mul_of_nonneg_left (sum_tail_divisors_sq_div_mul_sqrt_le hB)
            (by have := mobiusTailConst_pos; positivity)
      _ = 130 * divisorsPow128Const * mobiusTailConst * B := by ring
  have hB_le_err : B ≤ B * L ^ 2 * LL ^ 2 := by
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    have hLL2 : (1 : ℝ) ≤ LL ^ 2 := one_le_pow₀ hLL_ge1
    have hfac : (1 : ℝ) ≤ L ^ 2 * LL ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ L ^ 2 * LL ^ 2 := mul_le_mul hL2 hLL2 zero_le_one (by positivity)
    calc B = B * 1 := (mul_one B).symm
      _ ≤ B * (L ^ 2 * LL ^ 2) := mul_le_mul_of_nonneg_left hfac hB_pos.le
      _ = B * L ^ 2 * LL ^ 2 := by ring
  let M_sum : ℝ :=
    ∑ e ∈ Finset.Icc 1 (4 * Nat.floor B),
      ∑ k ∈ Finset.Icc 1 (K_mob B),
        (ArithmeticFunction.moebius k : ℝ) * ((mainCongruenceTriples B e k).card : ℝ)
  have htri :
      |((openTriplesFinset B).card : ℝ) - 2 * M_sum| ≤
        |((openTriplesFinset B).card : ℝ) - 2 * ((mainShavedTriples B).card : ℝ)| +
          2 * |M_sum - ((mainShavedTriples B).card : ℝ)| := by
    have hid :
        ((openTriplesFinset B).card : ℝ) - 2 * M_sum =
          (((openTriplesFinset B).card : ℝ) - 2 * ((mainShavedTriples B).card : ℝ)) -
            2 * (M_sum - ((mainShavedTriples B).card : ℝ)) := by ring
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc |((openTriplesFinset B).card : ℝ) - 2 * M_sum|
      ≤ |((openTriplesFinset B).card : ℝ) - 2 * ((mainShavedTriples B).card : ℝ)| +
          2 * |M_sum - ((mainShavedTriples B).card : ℝ)| := htri
    _ ≤ C_sh * B * L ^ 2 * LL ^ 2 +
          2 * (130 * divisorsPow128Const * mobiusTailConst * B) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left (h2.trans htail) (by norm_num))
    _ = C_sh * B * L ^ 2 * LL ^ 2 + C_tl * B := by dsimp [C_tl]; ring
    _ ≤ C_sh * B * L ^ 2 * LL ^ 2 + C_tl * (B * L ^ 2 * LL ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hB_le_err hCtl_pos.le)
    _ = (C_sh + C_tl) * B * L ^ 2 * LL ^ 2 := by ring

end TruthMines.Results.FanoThreefold43Manin

end
