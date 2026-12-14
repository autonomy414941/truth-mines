import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TruthMines.LittlewoodConjecture.Definitions

/-!
# Structural & Homogeneous-Dynamics Reductions for Littlewood's 1930 Conjecture

This module establishes the foundational reductions for the classical 1930 homogeneous
Littlewood conjecture (`LittlewoodStatement : ∀ x y : ℝ, LittlewoodPair x y`, i.e.,
`liminf_{q → ∞} q · ‖q x‖ · ‖q y‖ = 0`):

1. **Reduction to `Bad(ℝ)²`** (`littlewoodStatement_iff_badlyApprox`): any `x ∉ Bad(ℝ)` forms
   a `LittlewoodPair` with *every* `y ∈ ℝ`, so `LittlewoodStatement` on `ℝ²` is equivalent to
   `LittlewoodPair x y` for all `x, y ∈ Bad(ℝ)`.
2. **Independent `Aff₁(ℚ) × Aff₁(ℚ)` rational affine invariance**
   (`littlewoodPair_rat_affine_iff`): `LittlewoodPair (r₁ x + s₁) (r₂ y + s₂) ↔ LittlewoodPair x y`
   for all `r₁, r₂ ∈ ℚ \ {0}` and `s₁, s₂ ∈ ℚ`, reducing arbitrary pairs in `ℚ(√a) × ℚ(√b)` to
   `LittlewoodPair √a √b`.
3. **Convergent / Pell cross-evaluation criterion** (`littlewoodPair_of_convergent_orbit`):
   along any unbounded denominator sequence `q_k ≥ 1` with `q_k ‖q_k x‖ ≤ C`, accumulation of
   `‖q_k y‖` at `0` implies `LittlewoodPair x y`.
4. **Dani–Margulis positive diagonal `SL₃(ℝ) / SL₃(ℤ)` cone equivalence**
   (`littlewoodPair_iff_sl3_positive_cone`, `littlewoodStatement_iff_sl3_positive_cone`):
   full equivalence between `LittlewoodStatement` on `ℝ²` and the existence of arbitrarily short
   nonzero `ℤ³`-covectors under the positive two-parameter diagonal semigroup
   `diag(e^{-(t₁+t₂)}, e^{t₁}, e^{t₂}) u_{x,y}` (`t₁, t₂ ≥ 0`) for `(x, y) ∈ Bad(ℝ)²`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-- A real number `x ∈ ℝ` is **badly approximable** (`x ∈ Bad(ℝ)`) if
`inf_{q ≥ 1} q · ‖q x‖ > 0`. -/
def IsBadlyApproxReal (x : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → c ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * x)

/-- Positive two-parameter diagonal `SL₃(ℝ) / SL₃(ℤ)` short-covector property (Dani 1985;
Margulis 2000; Einsiedler–Katok–Lindenstrauss 2006): for every `δ > 0`, there exist `t₁, t₂ ≥ 0`
and `(q, p₁, p₂) ∈ ℤ³ \ {0}` such that `diag(e^{-(t₁+t₂)}, e^{t₁}, e^{t₂}) u_{x,y} (q, p₁, p₂)ᵀ`
has supremum norm `< δ`. -/
def HasSL3PositiveConeShortVectors (x y : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (t₁ t₂ : ℝ) (q p₁ p₂ : ℤ),
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧
      (q ≠ 0 ∨ p₁ ≠ 0 ∨ p₂ ≠ 0) ∧
      Real.exp (-(t₁ + t₂)) * |(q : ℝ)| < δ ∧
      Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x| < δ ∧
      Real.exp t₂ * |(p₂ : ℝ) - (q : ℝ) * y| < δ

theorem isBadlyApproxReal_nearestIntDist_ne_zero {x : ℝ} (hx : IsBadlyApproxReal x)
    {q : ℕ} (hq1 : 1 ≤ q) :
    nearestIntDist ((q : ℝ) * x) ≠ 0 := by
  rcases hx with ⟨c, hc, hbad⟩
  intro h0
  have hle := hbad q hq1
  rw [h0, mul_zero] at hle
  linarith

theorem littlewoodPair_comm {x y : ℝ} (h : LittlewoodPair x y) : LittlewoodPair y x := by
  intro ε hε N
  rcases h ε hε N with ⟨q, hqN, hq1, hlt⟩
  refine ⟨q, hqN, hq1, ?_⟩
  linarith [show (q : ℝ) * nearestIntDist ((q : ℝ) * y) * nearestIntDist ((q : ℝ) * x) =
    (q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y) by ring]

/-- Any real number outside `Bad(ℝ)` (whether rational or well-approximable irrational) forms a
`LittlewoodPair` with **every** real number `y ∈ ℝ`. -/
theorem littlewoodPair_of_not_isBadlyApproxReal_left {x : ℝ}
    (hx : ¬ IsBadlyApproxReal x) (y : ℝ) :
    LittlewoodPair x y := by
  intro ε hε N
  by_cases hzero : ∃ q₀ : ℕ, 1 ≤ q₀ ∧ nearestIntDist ((q₀ : ℝ) * x) = 0
  · rcases hzero with ⟨q₀, hq₀1, hq₀_eq⟩
    let k : ℕ := max N 1
    have hkN : N ≤ k := le_max_left N 1
    let q : ℕ := k * q₀
    have hqN : N ≤ q := le_trans hkN (Nat.le_mul_of_pos_right k (by omega))
    have hq1 : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
    have hqx0 : nearestIntDist ((q : ℝ) * x) = 0 := by
      apply le_antisymm _ (nearestIntDist_nonneg _)
      have hcast : (q : ℝ) * x = (k : ℝ) * ((q₀ : ℝ) * x) := by
        dsimp [q]; push_cast; ring
      rw [hcast]
      calc nearestIntDist ((k : ℝ) * ((q₀ : ℝ) * x))
          ≤ (k : ℝ) * nearestIntDist ((q₀ : ℝ) * x) := nearestIntDist_nat_mul_le k _
        _ = 0 := by rw [hq₀_eq, mul_zero]
    refine ⟨q, hqN, hq1, ?_⟩
    rw [hqx0, mul_zero, zero_mul]
    exact hε
  · have hpos : ∀ q₀ : ℕ, 1 ≤ q₀ → 0 < nearestIntDist ((q₀ : ℝ) * x) := by
      intro q₀ hq₀1
      have hne : nearestIntDist ((q₀ : ℝ) * x) ≠ 0 := fun h0 => hzero ⟨q₀, hq₀1, h0⟩
      exact lt_of_le_of_ne (nearestIntDist_nonneg _) (Ne.symm hne)
    by_cases hN2 : 2 ≤ N
    · let S : Finset ℕ := Finset.Ico 1 N
      have hS_ne : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      let f : ℕ → ℝ := fun q => (q : ℝ) * nearestIntDist ((q : ℝ) * x)
      have hm_pos : 0 < S.inf' hS_ne f := by
        rw [Finset.lt_inf'_iff]
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        exact mul_pos hq_pos (hpos q hq1)
      let c : ℝ := min ε (S.inf' hS_ne f)
      have hc_pos : 0 < c := lt_min hε hm_pos
      have hex : ∃ q : ℕ, 1 ≤ q ∧ f q < c := by
        by_contra hall
        apply hx
        refine ⟨c, hc_pos, fun q hq1 => ?_⟩
        by_contra hlt
        exact hall ⟨q, hq1, lt_of_not_ge hlt⟩
      rcases hex with ⟨q, hq1, hfq_lt⟩
      have hqN : N ≤ q := by
        by_contra hltN
        have hmem : q ∈ S := Finset.mem_Ico.mpr ⟨hq1, Nat.lt_of_not_le hltN⟩
        have hle : S.inf' hS_ne f ≤ f q := Finset.inf'_le f hmem
        have hc_le : c ≤ S.inf' hS_ne f := min_le_right _ _
        linarith
      refine ⟨q, hqN, hq1, ?_⟩
      have hfq_nonneg : 0 ≤ f q :=
        mul_nonneg (Nat.cast_nonneg q) (nearestIntDist_nonneg _)
      have hy_le : nearestIntDist ((q : ℝ) * y) ≤ 1 :=
        le_trans (nearestIntDist_le_half _) (by norm_num)
      calc (q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y)
          ≤ f q * 1 := mul_le_mul_of_nonneg_left hy_le hfq_nonneg
        _ = f q := mul_one _
        _ < c := hfq_lt
        _ ≤ ε := min_le_left _ _
    · have hex : ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) * nearestIntDist ((q : ℝ) * x) < ε := by
        by_contra hall
        apply hx
        refine ⟨ε, hε, fun q hq1 => ?_⟩
        by_contra hlt
        exact hall ⟨q, hq1, lt_of_not_ge hlt⟩
      rcases hex with ⟨q, hq1, hfq_lt⟩
      have hqN : N ≤ q := by omega
      refine ⟨q, hqN, hq1, ?_⟩
      have hfq_nonneg : 0 ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * x) :=
        mul_nonneg (Nat.cast_nonneg q) (nearestIntDist_nonneg _)
      have hy_le : nearestIntDist ((q : ℝ) * y) ≤ 1 :=
        le_trans (nearestIntDist_le_half _) (by norm_num)
      calc (q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y)
          ≤ ((q : ℝ) * nearestIntDist ((q : ℝ) * x)) * 1 :=
            mul_le_mul_of_nonneg_left hy_le hfq_nonneg
        _ = (q : ℝ) * nearestIntDist ((q : ℝ) * x) := mul_one _
        _ < ε := hfq_lt

theorem littlewoodPair_of_not_isBadlyApproxReal_right (x : ℝ) {y : ℝ}
    (hy : ¬ IsBadlyApproxReal y) :
    LittlewoodPair x y :=
  littlewoodPair_comm (littlewoodPair_of_not_isBadlyApproxReal_left hy x)

/-- **Badly Approximable Reduction of Littlewood's 1930 Conjecture**:
`LittlewoodStatement` holds on all of `ℝ²` if and only if `LittlewoodPair x y` holds for all
badly approximable real numbers `x, y ∈ Bad(ℝ)`. -/
theorem littlewoodStatement_iff_badlyApprox :
    LittlewoodStatement ↔
      ∀ x y : ℝ, IsBadlyApproxReal x → IsBadlyApproxReal y → LittlewoodPair x y := by
  constructor
  · intro h x y _ _
    exact h x y
  · intro h x y
    by_cases hx : IsBadlyApproxReal x
    · by_cases hy : IsBadlyApproxReal y
      · exact h x y hx hy
      · exact littlewoodPair_of_not_isBadlyApproxReal_right x hy
    · exact littlewoodPair_of_not_isBadlyApproxReal_left hx y

/-- Non-zero rational affine invariance in the first coordinate:
`LittlewoodPair x y → LittlewoodPair (r x + s) y` for all `r ∈ ℚ \ {0}` and `s ∈ ℚ`. -/
theorem littlewoodPair_rat_affine_left {x y : ℝ} (hxy : LittlewoodPair x y)
    {r : ℚ} (hr : r ≠ 0) (s : ℚ) :
    LittlewoodPair ((r : ℝ) * x + (s : ℝ)) y := by
  intro ε hε N
  let a : ℤ := r.num
  let b : ℕ := r.den
  let c : ℤ := s.num
  let d : ℕ := s.den
  have ha_ne : a ≠ 0 := Rat.num_ne_zero.mpr hr
  have hb_pos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr r.den_nz
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr s.den_nz
  let M : ℕ := b * d
  have hM_pos : 1 ≤ M := Nat.mul_pos hb_pos hd_pos
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have had_ne : ((a * (d : ℤ) : ℤ) : ℝ) ≠ 0 := by
    have hd_z : (d : ℤ) ≠ 0 := by omega
    exact_mod_cast mul_ne_zero ha_ne hd_z
  let K : ℝ := (M : ℝ) ^ 2 * |((a * (d : ℤ) : ℤ) : ℝ)|
  have hK_pos : 0 < K := mul_pos (sq_pos_of_pos hM_real_pos) (abs_pos.mpr had_ne)
  rcases hxy (ε / K) (div_pos hε hK_pos) N with ⟨q, hqN, hq1, hq_lt⟩
  let q' : ℕ := M * q
  have hq'1 : 1 ≤ q' := Nat.mul_pos hM_pos hq1
  have hq'N : N ≤ q' := le_trans hqN (Nat.le_mul_of_pos_left q hM_pos)
  refine ⟨q', hq'N, hq'1, ?_⟩
  have hr_cast : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    dsimp [a, b]
    exact Rat.cast_def r
  have hs_cast : (s : ℝ) = (c : ℝ) / (d : ℝ) := by
    dsimp [c, d]
    exact Rat.cast_def s
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast s.den_nz
  have hlin :
      (q' : ℝ) * ((r : ℝ) * x + (s : ℝ)) =
        ((a * (d : ℤ) : ℤ) : ℝ) * ((q : ℝ) * x) +
          (((b : ℤ) * c * (q : ℤ) : ℤ) : ℝ) := by
    dsimp [q', M]
    rw [hr_cast, hs_cast]
    push_cast
    field_simp [hb_ne, hd_ne]
  have hx_bound :
      nearestIntDist ((q' : ℝ) * ((r : ℝ) * x + (s : ℝ))) ≤
        |((a * (d : ℤ) : ℤ) : ℝ)| * nearestIntDist ((q : ℝ) * x) := by
    rw [hlin, nearestIntDist_add_int]
    exact nearestIntDist_int_mul_le (a * (d : ℤ)) ((q : ℝ) * x)
  have hy_bound :
      nearestIntDist ((q' : ℝ) * y) ≤ (M : ℝ) * nearestIntDist ((q : ℝ) * y) := by
    have hq'y : (q' : ℝ) * y = (M : ℝ) * ((q : ℝ) * y) := by
      dsimp [q']; push_cast; ring
    rw [hq'y]
    exact nearestIntDist_nat_mul_le M ((q : ℝ) * y)
  have hprod_le :
      (q' : ℝ) * nearestIntDist ((q' : ℝ) * ((r : ℝ) * x + (s : ℝ))) *
        nearestIntDist ((q' : ℝ) * y) ≤
      K * ((q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y)) := by
    have hm1 :
        (q' : ℝ) * nearestIntDist ((q' : ℝ) * ((r : ℝ) * x + (s : ℝ))) ≤
          (q' : ℝ) * (|((a * (d : ℤ) : ℤ) : ℝ)| * nearestIntDist ((q : ℝ) * x)) :=
      mul_le_mul_of_nonneg_left hx_bound (Nat.cast_nonneg q')
    have hm2 :
        (q' : ℝ) * nearestIntDist ((q' : ℝ) * ((r : ℝ) * x + (s : ℝ))) *
          nearestIntDist ((q' : ℝ) * y) ≤
        (q' : ℝ) * (|((a * (d : ℤ) : ℤ) : ℝ)| * nearestIntDist ((q : ℝ) * x)) *
          ((M : ℝ) * nearestIntDist ((q : ℝ) * y)) :=
      mul_le_mul hm1 hy_bound (nearestIntDist_nonneg _) (mul_nonneg (Nat.cast_nonneg q') (mul_nonneg (abs_nonneg _) (nearestIntDist_nonneg _)))
    refine le_trans hm2 (le_of_eq ?_)
    dsimp [q', K]
    push_cast
    ring
  calc (q' : ℝ) * nearestIntDist ((q' : ℝ) * ((r : ℝ) * x + (s : ℝ))) *
        nearestIntDist ((q' : ℝ) * y)
      ≤ K * ((q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y)) := hprod_le
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hq_lt hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- **Independent `Aff₁(ℚ) × Aff₁(ℚ)` Invariance of `LittlewoodPair`**:
For all `r₁, r₂ ∈ ℚ \ {0}` and `s₁, s₂ ∈ ℚ`,
`LittlewoodPair (r₁ x + s₁) (r₂ y + s₂) ↔ LittlewoodPair x y`. -/
theorem littlewoodPair_rat_affine_iff {x y : ℝ}
    {r₁ r₂ : ℚ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (s₁ s₂ : ℚ) :
    LittlewoodPair ((r₁ : ℝ) * x + (s₁ : ℝ)) ((r₂ : ℝ) * y + (s₂ : ℝ)) ↔
      LittlewoodPair x y := by
  constructor
  · intro h
    have h1 := littlewoodPair_rat_affine_left h (inv_ne_zero hr₁) (-r₁⁻¹ * s₁)
    have hinv₁ : ((r₁⁻¹ : ℚ) : ℝ) * ((r₁ : ℝ) * x + (s₁ : ℝ)) + ((-r₁⁻¹ * s₁ : ℚ) : ℝ) = x := by
      have hr₁_ne : (r₁ : ℝ) ≠ 0 := by exact_mod_cast hr₁
      push_cast
      field_simp [hr₁_ne]
      ring
    rw [hinv₁] at h1
    have h2 := littlewoodPair_rat_affine_left (littlewoodPair_comm h1) (inv_ne_zero hr₂) (-r₂⁻¹ * s₂)
    have hinv₂ : ((r₂⁻¹ : ℚ) : ℝ) * ((r₂ : ℝ) * y + (s₂ : ℝ)) + ((-r₂⁻¹ * s₂ : ℚ) : ℝ) = y := by
      have hr₂_ne : (r₂ : ℝ) ≠ 0 := by exact_mod_cast hr₂
      push_cast
      field_simp [hr₂_ne]
      ring
    rw [hinv₂] at h2
    exact littlewoodPair_comm h2
  · intro h
    have h1 := littlewoodPair_rat_affine_left h hr₁ s₁
    exact littlewoodPair_comm (littlewoodPair_rat_affine_left (littlewoodPair_comm h1) hr₂ s₂)

/-- **Convergent / Pell Orbit Accumulation Criterion**:
If `(q_k)` is an unbounded sequence of positive integer denominators satisfying `q_k · ‖q_k x‖ ≤ C`
and `inf_{k ≥ K} ‖q_k y‖ = 0` for every `K`, then `LittlewoodPair x y` holds. -/
theorem littlewoodPair_of_convergent_orbit {x y C : ℝ} {qSeq : ℕ → ℕ}
    (hC : 0 < C)
    (hq_pos : ∀ k : ℕ, 1 ≤ qSeq k)
    (hq_unbounded : ∀ N : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → N ≤ qSeq k)
    (hx_conv : ∀ k : ℕ, (qSeq k : ℝ) * nearestIntDist ((qSeq k : ℝ) * x) ≤ C)
    (hy_acc : ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      nearestIntDist ((qSeq k : ℝ) * y) < δ) :
    LittlewoodPair x y := by
  intro ε hε N
  rcases hq_unbounded N with ⟨K, hK⟩
  rcases hy_acc (ε / C) (div_pos hε hC) K with ⟨k, hkK, hy_lt⟩
  refine ⟨qSeq k, hK k hkK, hq_pos k, ?_⟩
  have h1 : (qSeq k : ℝ) * nearestIntDist ((qSeq k : ℝ) * x) *
      nearestIntDist ((qSeq k : ℝ) * y) ≤ C * nearestIntDist ((qSeq k : ℝ) * y) :=
    mul_le_mul_of_nonneg_right (hx_conv k) (nearestIntDist_nonneg _)
  calc (qSeq k : ℝ) * nearestIntDist ((qSeq k : ℝ) * x) * nearestIntDist ((qSeq k : ℝ) * y)
      ≤ C * nearestIntDist ((qSeq k : ℝ) * y) := h1
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hy_lt hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma int_eq_zero_of_cast_abs_lt_half {z : ℤ} (h : |(z : ℝ)| < 1 / 2) : z = 0 := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hz : (1 : ℤ) ≤ |z| := Int.one_le_abs hne
    exact_mod_cast hz
  linarith

theorem littlewoodPair_of_sl3_positive_cone {x y : ℝ}
    (hx_irr : ∀ q : ℕ, 1 ≤ q → nearestIntDist ((q : ℝ) * x) ≠ 0)
    (hcone : HasSL3PositiveConeShortVectors x y) :
    LittlewoodPair x y := by
  intro ε hε N
  let m_N : ℝ :=
    if hN : 2 ≤ N then
      (Finset.Ico 1 N).inf' (Finset.nonempty_Ico.mpr (by omega))
        (fun m => nearestIntDist ((m : ℝ) * x))
    else 1
  have hm_pos : 0 < m_N := by
    by_cases hN : 2 ≤ N
    · simp only [m_N, hN, ↓reduceDIte, Finset.lt_inf'_iff]
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      exact lt_of_le_of_ne (nearestIntDist_nonneg _) (Ne.symm (hx_irr m hm1))
    · simp [m_N, hN]
  let δ : ℝ := min (1 / 2) (min 1 (min ε m_N))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min one_pos (lt_min hε hm_pos))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_ε : δ ≤ ε :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_le_m : δ ≤ m_N :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ3_le : δ ^ 3 ≤ ε := by
    calc δ ^ 3 = δ * δ * δ := by ring
      _ ≤ 1 * 1 * ε := by
          have h1 : δ * δ ≤ 1 * 1 := mul_le_mul hδ_le1 hδ_le1 hδ_pos.le zero_le_one
          exact mul_le_mul h1 hδ_le_ε hδ_pos.le (by norm_num)
      _ = ε := by ring
  rcases hcone δ hδ_pos with ⟨t₁, t₂, q, p₁, p₂, ht₁, ht₂, hnz, h0, h1, h2⟩
  have hexp₁ : (1 : ℝ) ≤ Real.exp t₁ := Real.one_le_exp ht₁
  have hexp₂ : (1 : ℝ) ≤ Real.exp t₂ := Real.one_le_exp ht₂
  have hdx_lt : |(p₁ : ℝ) - (q : ℝ) * x| < δ := by
    calc |(p₁ : ℝ) - (q : ℝ) * x|
        = 1 * |(p₁ : ℝ) - (q : ℝ) * x| := (one_mul _).symm
      _ ≤ Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x| :=
          mul_le_mul_of_nonneg_right hexp₁ (abs_nonneg _)
      _ < δ := h1
  have hdy_lt : |(p₂ : ℝ) - (q : ℝ) * y| < δ := by
    calc |(p₂ : ℝ) - (q : ℝ) * y|
        = 1 * |(p₂ : ℝ) - (q : ℝ) * y| := (one_mul _).symm
      _ ≤ Real.exp t₂ * |(p₂ : ℝ) - (q : ℝ) * y| :=
          mul_le_mul_of_nonneg_right hexp₂ (abs_nonneg _)
      _ < δ := h2
  have hq_ne : q ≠ 0 := by
    intro hq0
    subst hq0
    simp only [Int.cast_zero, zero_mul, sub_zero] at hdx_lt hdy_lt
    have hp₁0 : p₁ = 0 := int_eq_zero_of_cast_abs_lt_half (lt_of_lt_of_le hdx_lt hδ_half)
    have hp₂0 : p₂ = 0 := int_eq_zero_of_cast_abs_lt_half (lt_of_lt_of_le hdy_lt hδ_half)
    rcases hnz with h | h | h
    · exact h rfl
    · exact h hp₁0
    · exact h hp₂0
  let Q : ℕ := q.natAbs
  have hQ1 : 1 ≤ Q := Int.natAbs_pos.mpr hq_ne
  have hQ_cast : (Q : ℝ) = |(q : ℝ)| := by
    dsimp [Q]
    rw [← Int.cast_natCast, ← Int.cast_abs]
    exact_mod_cast Int.natCast_natAbs q
  have hQx_le : nearestIntDist ((Q : ℝ) * x) ≤ |(p₁ : ℝ) - (q : ℝ) * x| := by
    dsimp [Q]
    rw [nearestIntDist_natAbs_mul, abs_sub_comm]
    exact nearestIntDist_le_abs_sub_int ((q : ℝ) * x) p₁
  have hQy_le : nearestIntDist ((Q : ℝ) * y) ≤ |(p₂ : ℝ) - (q : ℝ) * y| := by
    dsimp [Q]
    rw [nearestIntDist_natAbs_mul, abs_sub_comm]
    exact nearestIntDist_le_abs_sub_int ((q : ℝ) * y) p₂
  have hQN : N ≤ Q := by
    by_contra hltN
    have hN2 : 2 ≤ N := by omega
    have hmem : Q ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hQ1, Nat.lt_of_not_le hltN⟩
    have hm_le : m_N ≤ nearestIntDist ((Q : ℝ) * x) := by
      simp only [m_N, hN2, ↓reduceDIte]
      exact Finset.inf'_le _ hmem
    linarith
  refine ⟨Q, hQN, hQ1, ?_⟩
  have hexp_cancel :
      (Real.exp (-(t₁ + t₂)) * |(q : ℝ)|) *
        (Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x|) *
        (Real.exp t₂ * |(p₂ : ℝ) - (q : ℝ) * y|) =
      |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| * |(p₂ : ℝ) - (q : ℝ) * y| := by
    have he : Real.exp (-(t₁ + t₂)) * Real.exp t₁ * Real.exp t₂ = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : -(t₁ + t₂) + t₁ + t₂ = 0 := by ring
      rw [this, Real.exp_zero]
    calc (Real.exp (-(t₁ + t₂)) * |(q : ℝ)|) *
          (Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x|) *
          (Real.exp t₂ * |(p₂ : ℝ) - (q : ℝ) * y|)
        = (Real.exp (-(t₁ + t₂)) * Real.exp t₁ * Real.exp t₂) *
            (|(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| * |(p₂ : ℝ) - (q : ℝ) * y|) := by ring
      _ = |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| * |(p₂ : ℝ) - (q : ℝ) * y| := by
          rw [he, one_mul]
  have hprod_lt :
      |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| * |(p₂ : ℝ) - (q : ℝ) * y| < δ ^ 3 := by
    rw [← hexp_cancel]
    have ha_pos : 0 < Real.exp (-(t₁ + t₂)) * |(q : ℝ)| :=
      mul_pos (Real.exp_pos _) (abs_pos.mpr (by exact_mod_cast hq_ne))
    have hb_nonneg : 0 ≤ Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x| :=
      mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
    have hc_nonneg : 0 ≤ Real.exp t₂ * |(p₂ : ℝ) - (q : ℝ) * y| :=
      mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
    have h01 :
        (Real.exp (-(t₁ + t₂)) * |(q : ℝ)|) * (Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x|) <
          δ * δ := by
      rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
      · rw [← hb0, mul_zero]; exact mul_pos hδ_pos hδ_pos
      · exact mul_lt_mul'' h0 h1 ha_pos.le hb_nonneg
    have h01_nonneg :
        0 ≤ (Real.exp (-(t₁ + t₂)) * |(q : ℝ)|) * (Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x|) :=
      mul_nonneg ha_pos.le hb_nonneg
    calc (Real.exp (-(t₁ + t₂)) * |(q : ℝ)|) *
          (Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x|) *
          (Real.exp t₂ * |(p₂ : ℝ) - (q : ℝ) * y|)
        < (δ * δ) * δ := by
          rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
          · rw [← hc0, mul_zero]; positivity
          · exact mul_lt_mul'' h01 h2 h01_nonneg hc_nonneg
      _ = δ ^ 3 := by ring
  have hle_abs :
      (Q : ℝ) * nearestIntDist ((Q : ℝ) * x) * nearestIntDist ((Q : ℝ) * y) ≤
        |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| * |(p₂ : ℝ) - (q : ℝ) * y| := by
    have hm1 :
        (Q : ℝ) * nearestIntDist ((Q : ℝ) * x) ≤ |(q : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| := by
      nth_rw 1 [hQ_cast]
      exact mul_le_mul_of_nonneg_left hQx_le (abs_nonneg _)
    exact mul_le_mul hm1 hQy_le (nearestIntDist_nonneg _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact lt_of_le_of_lt hle_abs (lt_of_lt_of_le hprod_lt hδ3_le)

/-- **Dani–Margulis Positive Cone Equivalence on `Bad(ℝ)²`**:
For `x, y ∈ Bad(ℝ)`, `LittlewoodPair x y ↔ HasSL3PositiveConeShortVectors x y`. -/
theorem littlewoodPair_iff_sl3_positive_cone {x y : ℝ}
    (hx : IsBadlyApproxReal x) (hy : IsBadlyApproxReal y) :
    LittlewoodPair x y ↔ HasSL3PositiveConeShortVectors x y := by
  constructor
  · intro hxy δ hδ
    rcases hx with ⟨c₁, hc₁, hbad₁⟩
    rcases hy with ⟨c₂, hc₂, hbad₂⟩
    let η : ℝ := min (δ / 2) (min 1 (min c₁ c₂))
    have hη_pos : 0 < η :=
      lt_min (half_pos hδ) (lt_min one_pos (lt_min hc₁ hc₂))
    have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hη_le1 : η ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_le_c₁ : η ≤ c₁ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hη_le_c₂ : η ≤ c₂ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hη2_c₁ : η ^ 2 ≤ c₁ := by
      calc η ^ 2 = η * η := by ring
        _ ≤ 1 * c₁ := mul_le_mul hη_le1 hη_le_c₁ hη_pos.le zero_le_one
        _ = c₁ := one_mul c₁
    have hη2_c₂ : η ^ 2 ≤ c₂ := by
      calc η ^ 2 = η * η := by ring
        _ ≤ 1 * c₂ := mul_le_mul hη_le1 hη_le_c₂ hη_pos.le zero_le_one
        _ = c₂ := one_mul c₂
    rcases hxy (η ^ 3) (pow_pos hη_pos 3) 1 with ⟨q, _, hq1, hprod⟩
    let dx : ℝ := nearestIntDist ((q : ℝ) * x)
    let dy : ℝ := nearestIntDist ((q : ℝ) * y)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hqdx : c₁ ≤ (q : ℝ) * dx := hbad₁ q hq1
    have hqdy : c₂ ≤ (q : ℝ) * dy := hbad₂ q hq1
    have hdx_pos : 0 < dx := by
      by_contra hle
      have h0 : dx ≤ 0 := le_of_not_gt hle
      have : (q : ℝ) * dx ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le h0
      linarith
    have hdy_pos : 0 < dy := by
      by_contra hle
      have h0 : dy ≤ 0 := le_of_not_gt hle
      have : (q : ℝ) * dy ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le h0
      linarith
    have hdy_le_η : dy ≤ η := by
      by_contra hgt
      have hη_lt : η < dy := lt_of_not_ge hgt
      have h1 : c₁ * η < (q : ℝ) * dx * dy := by
        calc c₁ * η ≤ ((q : ℝ) * dx) * η := mul_le_mul_of_nonneg_right hqdx hη_pos.le
          _ < ((q : ℝ) * dx) * dy := mul_lt_mul_of_pos_left hη_lt (mul_pos hq_pos hdx_pos)
      have h2 : η ^ 3 ≤ c₁ * η := by
        calc η ^ 3 = η ^ 2 * η := by ring
          _ ≤ c₁ * η := mul_le_mul_of_nonneg_right hη2_c₁ hη_pos.le
      change (q : ℝ) * dx * dy < η ^ 3 at hprod
      linarith
    have hdx_le_η : dx ≤ η := by
      by_contra hgt
      have hη_lt : η < dx := lt_of_not_ge hgt
      have h1 : c₂ * η < (q : ℝ) * dx * dy := by
        calc c₂ * η ≤ ((q : ℝ) * dy) * η := mul_le_mul_of_nonneg_right hqdy hη_pos.le
          _ < ((q : ℝ) * dy) * dx := mul_lt_mul_of_pos_left hη_lt (mul_pos hq_pos hdy_pos)
          _ = (q : ℝ) * dx * dy := by ring
      have h2 : η ^ 3 ≤ c₂ * η := by
        calc η ^ 3 = η ^ 2 * η := by ring
          _ ≤ c₂ * η := mul_le_mul_of_nonneg_right hη2_c₂ hη_pos.le
      change (q : ℝ) * dx * dy < η ^ 3 at hprod
      linarith
    let t₁ : ℝ := Real.log (η / dx)
    let t₂ : ℝ := Real.log (η / dy)
    have hr₁_pos : 0 < η / dx := div_pos hη_pos hdx_pos
    have hr₂_pos : 0 < η / dy := div_pos hη_pos hdy_pos
    have ht₁ : 0 ≤ t₁ := Real.log_nonneg ((one_le_div hdx_pos).mpr hdx_le_η)
    have ht₂ : 0 ≤ t₂ := Real.log_nonneg ((one_le_div hdy_pos).mpr hdy_le_η)
    let p₁ : ℤ := round ((q : ℝ) * x)
    let p₂ : ℤ := round ((q : ℝ) * y)
    refine ⟨t₁, t₂, (q : ℤ), p₁, p₂, ht₁, ht₂,
      Or.inl (by omega), ?_, ?_, ?_⟩
    · have hexp_neg :
          Real.exp (-(t₁ + t₂)) = (dx * dy) / (η ^ 2) := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log hr₁_pos, Real.exp_log hr₂_pos]
        field_simp [hη_pos.ne', hdx_pos.ne', hdy_pos.ne']
      have hq_abs : |((q : ℤ) : ℝ)| = (q : ℝ) := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg q)]
      rw [hexp_neg, hq_abs]
      have hdiv_lt : ((dx * dy) / (η ^ 2)) * (q : ℝ) < η := by
        have hrew : ((dx * dy) / (η ^ 2)) * (q : ℝ) = ((q : ℝ) * dx * dy) / (η ^ 2) := by ring
        rw [hrew, div_lt_iff₀ (sq_pos_of_pos hη_pos)]
        calc (q : ℝ) * dx * dy < η ^ 3 := hprod
          _ = η * η ^ 2 := by ring
      exact lt_trans hdiv_lt hη_lt_δ
    · rw [Real.exp_log hr₁_pos]
      have habs₁ : |(p₁ : ℝ) - ((q : ℤ) : ℝ) * x| = dx := by
        rw [Int.cast_natCast, abs_sub_comm]
        rfl
      rw [habs₁, div_mul_cancel₀ η hdx_pos.ne']
      exact hη_lt_δ
    · rw [Real.exp_log hr₂_pos]
      have habs₂ : |(p₂ : ℝ) - ((q : ℤ) : ℝ) * y| = dy := by
        rw [Int.cast_natCast, abs_sub_comm]
        rfl
      rw [habs₂, div_mul_cancel₀ η hdy_pos.ne']
      exact hη_lt_δ
  · exact littlewoodPair_of_sl3_positive_cone (fun _ hq1 =>
      isBadlyApproxReal_nearestIntDist_ne_zero hx hq1)

/-- **Full Homogeneous-Dynamics Equivalence for Littlewood's 1930 Conjecture**:
`LittlewoodStatement` holds on all of `ℝ²` if and only if every pair `(x, y) ∈ Bad(ℝ)²` admits
arbitrarily short nonzero `ℤ³`-covectors along the positive diagonal semigroup in `SL₃(ℝ)`. -/
theorem littlewoodStatement_iff_sl3_positive_cone :
    LittlewoodStatement ↔
      ∀ x y : ℝ, IsBadlyApproxReal x → IsBadlyApproxReal y →
        HasSL3PositiveConeShortVectors x y := by
  rw [littlewoodStatement_iff_badlyApprox]
  exact ⟨fun h x y hx hy => (littlewoodPair_iff_sl3_positive_cone hx hy).mp (h x y hx hy),
    fun h x y hx hy => (littlewoodPair_iff_sl3_positive_cone hx hy).mpr (h x y hx hy)⟩

end TruthMines.LittlewoodConjecture
