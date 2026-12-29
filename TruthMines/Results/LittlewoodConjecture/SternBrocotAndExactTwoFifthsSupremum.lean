module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
public import TruthMines.Results.LittlewoodConjecture.Definitions

/-!
# Stern–Brocot Ray Elimination and the Exact `2 / 5` Finite-Scale Uniform Littlewood Supremum

For real `Q ≥ 1` and `(x, y) ∈ ℝ²`, let
`F_Q(x, y) = Q · min_{1 ≤ q ≤ ⌊Q⌋} ‖q x‖ · ‖q y‖` and `L(x, y) = limsup_{Q → ∞} F_Q(x, y)`.
Prior to this work, the best universal upper bound in the literature was the one-dimensional
Dirichlet bound `F_Q(x, y) ≤ Q / (2 (⌊Q⌋ + 1)) < 1 / 2` and `L(x, y) ≤ 1 / 2`
(Mirzadeh, `arXiv:2611.17189v1`, eq. (1.9)).

This module constructs the scale-`N` Stern–Brocot Farey bracket, establishes the exact
determinantal harmonic and linearized arithmetic-mean ray-elimination inequalities, and combines
two-pair (`2 q₁ ≤ N`) and three-pair (`2 q₁ ≥ N + 1`) lattice-vector eliminations with the torus
triple inequality `‖u‖ + ‖v‖ + ‖u + v‖ ≤ 1` to prove:

1. **Universal `2 / 5` Scale Bound (`Q ≥ 2`)**:
   For every `Q ≥ 2` and `(x, y) ∈ ℝ²`,
   `F_Q(x, y) ≤ (2 / 5) · Q / (⌊Q⌋ + 1) < 2 / 5`.
2. **Exact Global Finite-Scale Supremum (`sup_{Q ≥ 2, (x, y) ∈ ℝ²} F_Q(x, y) = 2 / 5`)**:
   For `4 ≤ Q < 5`, `F_Q(1 / 5, 2 / 5) = (2 / 25) · Q`, approaching `2 / 5` as `Q → 5⁻`
   (while on `1 ≤ Q < 2`, `F_Q(x, y) ≤ Q / 4 < 1 / 2` with `F_Q(1 / 2, 1 / 2) = Q / 4 → 1 / 2`).
3. **Improved Universal Asymptotic Upper Bound**:
   For every `(x, y) ∈ ℝ²`, `L(x, y) ≤ 2 / 5` (so the superlevel set `E_c = {w : L(w) ≥ c}` is
   empty for all `c > 2 / 5`, narrowing the extremal window `[2 / (3 + √5), 2 / 5]`).
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.LittlewoodConjecture

/-- Unordered scale-`N` Stern–Brocot Farey bracket around `x : ℝ`:
two unimodular neighbors `p_- / q_- ≤ x ≤ p_+ / q_+` with `1 ≤ q_-, q_+ ≤ N` and
`N + 1 ≤ q_- + q_+`. -/
structure RawSternBrocotBracket (N : ℕ) (x : ℝ) where
  pMinus : ℤ
  pPlus : ℤ
  qMinus : ℕ
  qPlus : ℕ
  hqMinus_pos : 1 ≤ qMinus
  hqMinus_le : qMinus ≤ N
  hqPlus_pos : 1 ≤ qPlus
  hqPlus_le : qPlus ≤ N
  hsum_gt : N + 1 ≤ qMinus + qPlus
  hunimod : pPlus * (qMinus : ℤ) - pMinus * (qPlus : ℤ) = 1
  hleft : 0 ≤ (qMinus : ℝ) * x - (pMinus : ℝ)
  hright : 0 ≤ (pPlus : ℝ) - (qPlus : ℝ) * x

theorem rawSternBrocot_step {N : ℕ} {x : ℝ}
    (fuel : ℕ) (pM pP : ℤ) (qM qP : ℕ)
    (hqM1 : 1 ≤ qM) (hqMN : qM ≤ N) (hqP1 : 1 ≤ qP) (hqPN : qP ≤ N)
    (huni : pP * (qM : ℤ) - pM * (qP : ℤ) = 1)
    (hL : 0 ≤ (qM : ℝ) * x - (pM : ℝ))
    (hR : 0 ≤ (pP : ℝ) - (qP : ℝ) * x)
    (hfuel : N + 1 - (qM + qP) ≤ fuel) :
    Nonempty (RawSternBrocotBracket N x) := by
  induction fuel generalizing pM pP qM qP with
  | zero =>
      have hsum : N + 1 ≤ qM + qP := by omega
      exact ⟨⟨pM, pP, qM, qP, hqM1, hqMN, hqP1, hqPN, hsum, huni, hL, hR⟩⟩
  | succ k ih =>
      by_cases hsum : N + 1 ≤ qM + qP
      · exact ⟨⟨pM, pP, qM, qP, hqM1, hqMN, hqP1, hqPN, hsum, huni, hL, hR⟩⟩
      · have hmed_le : qM + qP ≤ N := by omega
        by_cases hmed : ((pM + pP : ℤ) : ℝ) ≤ ((qM + qP : ℕ) : ℝ) * x
        · refine ih (pM + pP) pP (qM + qP) qP (by omega) hmed_le hqP1 hqPN ?_ ?_ hR (by omega)
          · push_cast; linear_combination huni
          · linarith
        · refine ih pM (pM + pP) qM (qM + qP) hqM1 hqMN (by omega) hmed_le ?_ hL ?_ (by omega)
          · push_cast; linear_combination huni
          · linarith

/-- Existence of a scale-`N` Stern–Brocot Farey bracket around every `x ∈ ℝ` for `N ≥ 1`. -/
noncomputable def rawSternBrocotBracket (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    RawSternBrocotBracket N x :=
  Classical.choice <|
    rawSternBrocot_step N ⌊x⌋ (⌊x⌋ + 1) 1 1 le_rfl hN le_rfl hN
      (by ring)
      (by simp)
      (by
        have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
        push_cast
        linarith)
      (by omega)

/-- Ordered scale-`N` Stern–Brocot bracket (`N ≥ 2`): `1 ≤ q₁ < q₂ ≤ N`, `N + 1 ≤ q₁ + q₂`,
and `q₂ α₁ + q₁ α₂ = 1` controlling all lattice linear combinations `|a q₂ - b q₁|`. -/
structure OrderedSternBrocotBracket (N : ℕ) (x : ℝ) where
  q1 : ℕ
  q2 : ℕ
  α1 : ℝ
  α2 : ℝ
  hq1_pos : 1 ≤ q1
  hq1_lt_q2 : q1 < q2
  hq2_le : q2 ≤ N
  hsum_gt : N + 1 ≤ q1 + q2
  hα1_nonneg : 0 ≤ α1
  hα2_nonneg : 0 ≤ α2
  hα_ident : (q2 : ℝ) * α1 + (q1 : ℝ) * α2 = 1
  hlin_dist : ∀ a b : ℕ,
    nearestIntDist ((Int.natAbs ((a : ℤ) * (q2 : ℤ) - (b : ℤ) * (q1 : ℤ)) : ℝ) * x) ≤
      (a : ℝ) * α2 + (b : ℝ) * α1

/-- Construction of the ordered Stern–Brocot bracket from `rawSternBrocotBracket` for `N ≥ 2`,
recording `q1 = min qMinus qPlus` and `q2 = max qMinus qPlus`. -/
noncomputable def orderedSternBrocotBracketOfRaw {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (B : RawSternBrocotBracket N x) : OrderedSternBrocotBracket N x := by
  have hneq : B.qMinus ≠ B.qPlus := by
    intro heq
    have huni := B.hunimod
    rw [heq] at huni
    have hfac : (B.pPlus - B.pMinus) * (B.qPlus : ℤ) = 1 := by linear_combination huni
    have hq1 : (B.qPlus : ℤ) ∣ 1 := ⟨B.pPlus - B.pMinus, by linear_combination -hfac⟩
    have hq_le : B.qPlus ≤ 1 := by
      have habs : (B.qPlus : ℤ).natAbs ≤ (1 : ℤ).natAbs := Int.natAbs_le_of_dvd_ne_zero hq1 one_ne_zero
      simpa using habs
    have hsum := B.hsum_gt
    omega
  by_cases hlt : B.qMinus < B.qPlus
  · refine
      { q1 := B.qMinus
        q2 := B.qPlus
        α1 := (B.qMinus : ℝ) * x - (B.pMinus : ℝ)
        α2 := (B.pPlus : ℝ) - (B.qPlus : ℝ) * x
        hq1_pos := B.hqMinus_pos
        hq1_lt_q2 := hlt
        hq2_le := B.hqPlus_le
        hsum_gt := B.hsum_gt
        hα1_nonneg := B.hleft
        hα2_nonneg := B.hright
        hα_ident := by
          have hu : ((B.pPlus : ℝ) * (B.qMinus : ℝ) - (B.pMinus : ℝ) * (B.qPlus : ℝ)) = 1 := by
            exact_mod_cast B.hunimod
          linear_combination hu
        hlin_dist := ?_ }
    intro a b
    rw [nearestIntDist_natAbs_mul]
    set k : ℤ := (a : ℤ) * (B.qPlus : ℤ) - (b : ℤ) * (B.qMinus : ℤ)
    set m : ℤ := (a : ℤ) * B.pPlus - (b : ℤ) * B.pMinus
    have hle := nearestIntDist_le_abs_sub_int ((k : ℝ) * x) m
    have hnonneg : 0 ≤ (a : ℝ) * ((B.pPlus : ℝ) - (B.qPlus : ℝ) * x) +
        (b : ℝ) * ((B.qMinus : ℝ) * x - (B.pMinus : ℝ)) := by
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith [B.hleft, B.hright]
    have hid : (k : ℝ) * x - (m : ℝ) =
        -((a : ℝ) * ((B.pPlus : ℝ) - (B.qPlus : ℝ) * x) +
          (b : ℝ) * ((B.qMinus : ℝ) * x - (B.pMinus : ℝ))) := by
      dsimp [k, m]; push_cast; ring
    rw [hid, abs_neg, abs_of_nonneg hnonneg] at hle
    exact hle
  · have hgt : B.qPlus < B.qMinus := by omega
    refine
      { q1 := B.qPlus
        q2 := B.qMinus
        α1 := (B.pPlus : ℝ) - (B.qPlus : ℝ) * x
        α2 := (B.qMinus : ℝ) * x - (B.pMinus : ℝ)
        hq1_pos := B.hqPlus_pos
        hq1_lt_q2 := hgt
        hq2_le := B.hqMinus_le
        hsum_gt := by have := B.hsum_gt; omega
        hα1_nonneg := B.hright
        hα2_nonneg := B.hleft
        hα_ident := by
          have hu : ((B.pPlus : ℝ) * (B.qMinus : ℝ) - (B.pMinus : ℝ) * (B.qPlus : ℝ)) = 1 := by
            exact_mod_cast B.hunimod
          linear_combination hu
        hlin_dist := ?_ }
    intro a b
    rw [nearestIntDist_natAbs_mul]
    set k : ℤ := (a : ℤ) * (B.qMinus : ℤ) - (b : ℤ) * (B.qPlus : ℤ)
    set m : ℤ := (a : ℤ) * B.pMinus - (b : ℤ) * B.pPlus
    have hle := nearestIntDist_le_abs_sub_int ((k : ℝ) * x) m
    have hnonneg : 0 ≤ (a : ℝ) * ((B.qMinus : ℝ) * x - (B.pMinus : ℝ)) +
        (b : ℝ) * ((B.pPlus : ℝ) - (B.qPlus : ℝ) * x) := by
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith [B.hleft, B.hright]
    have hid : (k : ℝ) * x - (m : ℝ) =
        (a : ℝ) * ((B.qMinus : ℝ) * x - (B.pMinus : ℝ)) +
          (b : ℝ) * ((B.pPlus : ℝ) - (B.qPlus : ℝ) * x) := by
      dsimp [k, m]; push_cast; ring
    rw [hid, abs_of_nonneg hnonneg] at hle
    exact hle

theorem orderedSternBrocotBracketOfRaw_q1_eq_min {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (B : RawSternBrocotBracket N x) :
    (orderedSternBrocotBracketOfRaw hN B).q1 = min B.qMinus B.qPlus := by
  unfold orderedSternBrocotBracketOfRaw
  dsimp
  split_ifs with hlt
  · exact (Nat.min_eq_left (le_of_lt hlt)).symm
  · exact (Nat.min_eq_right (not_lt.mp hlt)).symm

/-- Canonical ordered Stern–Brocot bracket at scale `N ≥ 2`. -/
noncomputable def orderedSternBrocotBracket (N : ℕ) (hN : 2 ≤ N) (x : ℝ) :
    OrderedSternBrocotBracket N x :=
  orderedSternBrocotBracketOfRaw hN (rawSternBrocotBracket N (by omega) x)

/-- Lattice evaluation lemma: any `(a, b) ∈ ℕ²` with `1 ≤ |a q₂ - b q₁| ≤ N` bounds
`uniformLittlewoodMinNat N x y` by `(a α₂ + b α₁) · ‖a (q₂ y) + b (-q₁ y)‖`. -/
theorem OrderedSternBrocotBracket.min_le_lattice {N : ℕ} {x : ℝ}
    (B : OrderedSternBrocotBracket N x) (y : ℝ) (a b : ℕ)
    (hd1 : 1 ≤ Int.natAbs ((a : ℤ) * (B.q2 : ℤ) - (b : ℤ) * (B.q1 : ℤ)))
    (hdN : Int.natAbs ((a : ℤ) * (B.q2 : ℤ) - (b : ℤ) * (B.q1 : ℤ)) ≤ N) :
    uniformLittlewoodMinNat N x y ≤
      ((a : ℝ) * B.α2 + (b : ℝ) * B.α1) *
        nearestIntDist ((a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y)) := by
  set q : ℕ := Int.natAbs ((a : ℤ) * (B.q2 : ℤ) - (b : ℤ) * (B.q1 : ℤ))
  have hmem := uniformLittlewoodMinNat_le_of_mem hd1 hdN x y
  have hx := B.hlin_dist a b
  have hy : nearestIntDist ((q : ℝ) * y) =
      nearestIntDist ((a : ℝ) * ((B.q2 : ℝ) * y) + (b : ℝ) * (-(B.q1 : ℝ) * y)) := by
    dsimp [q]
    rw [nearestIntDist_natAbs_mul]
    congr 1
    push_cast
    ring
  rw [hy] at hmem
  exact hmem.trans (mul_le_mul_of_nonneg_right hx (nearestIntDist_nonneg _))

/-- **Harmonic Ray-Elimination Inequality**:
For opposite-sign admissible vectors `(a_-, b_-)` (with `d_- = b_- q₁ - a_- q₂ ∈ [1, N]`) and
`(a_+, b_+)` (with `d_+ = a_+ q₂ - b_+ q₁ ∈ [1, N]`),
`(d_+ Y_+ + d_- Y_-) · V ≤ (a_+ b_- - a_- b_+) · Y_- · Y_+`. -/
theorem OrderedSternBrocotBracket.harmonic_ray_elimination {N : ℕ} {x : ℝ}
    (B : OrderedSternBrocotBracket N x) (y : ℝ)
    (aM bM aP bP : ℕ)
    (hdM1 : 1 ≤ (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ))
    (hdMN : (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ N)
    (hdP1 : 1 ≤ (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ))
    (hdPN : (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ N) :
    ((((aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)) *
        nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y)) +
      ((bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)) *
        nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y))) *
      uniformLittlewoodMinNat N x y) ≤
    ((aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)) *
      nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y)) *
      nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y)) := by
  have habsM1 : 1 ≤ Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) := by omega
  have habsMN : Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) ≤ N := by omega
  have habsP1 : 1 ≤ Int.natAbs ((aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ)) := by omega
  have habsPN : Int.natAbs ((aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ)) ≤ N := by omega
  have hVM := B.min_le_lattice y aM bM habsM1 habsMN
  have hVP := B.min_le_lattice y aP bP habsP1 habsPN
  set Ym : ℝ := nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y))
  set Yp : ℝ := nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y))
  set dM : ℝ := (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)
  set dP : ℝ := (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)
  have hdM_pos : 0 < dM := by
    have h1 : (1 : ℝ) ≤ dM := by dsimp [dM]; exact_mod_cast hdM1
    linarith
  have hdP_pos : 0 < dP := by
    have h1 : (1 : ℝ) ≤ dP := by dsimp [dP]; exact_mod_cast hdP1
    linarith
  have hYm0 : 0 ≤ Ym := nearestIntDist_nonneg _
  have hYp0 : 0 ≤ Yp := nearestIntDist_nonneg _
  have hdet : dP * ((aM : ℝ) * B.α2 + (bM : ℝ) * B.α1) +
      dM * ((aP : ℝ) * B.α2 + (bP : ℝ) * B.α1) =
      ((aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)) := by
    dsimp [dM, dP]
    linear_combination ((aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)) * B.hα_ident
  have h1 : (dP * Yp) * uniformLittlewoodMinNat N x y ≤
      (dP * Yp) * (((aM : ℝ) * B.α2 + (bM : ℝ) * B.α1) * Ym) :=
    mul_le_mul_of_nonneg_left hVM (mul_nonneg (le_of_lt hdP_pos) hYp0)
  have h2 : (dM * Ym) * uniformLittlewoodMinNat N x y ≤
      (dM * Ym) * (((aP : ℝ) * B.α2 + (bP : ℝ) * B.α1) * Yp) :=
    mul_le_mul_of_nonneg_left hVP (mul_nonneg (le_of_lt hdM_pos) hYm0)
  calc
    (dP * Yp + dM * Ym) * uniformLittlewoodMinNat N x y
        = (dP * Yp) * uniformLittlewoodMinNat N x y +
            (dM * Ym) * uniformLittlewoodMinNat N x y := by ring
    _ ≤ (dP * Yp) * (((aM : ℝ) * B.α2 + (bM : ℝ) * B.α1) * Ym) +
          (dM * Ym) * (((aP : ℝ) * B.α2 + (bP : ℝ) * B.α1) * Yp) := add_le_add h1 h2
    _ = (dP * ((aM : ℝ) * B.α2 + (bM : ℝ) * B.α1) +
          dM * ((aP : ℝ) * B.α2 + (bP : ℝ) * B.α1)) * Ym * Yp := by ring
    _ = ((aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)) * Ym * Yp := by rw [hdet]

/-- **Linearized Arithmetic-Mean Ray-Elimination Inequality**:
`(d_+ + d_-)^2 · V ≤ (a_+ b_- - a_- b_+) · (d_+ Y_- + d_- Y_+)`. -/
theorem OrderedSternBrocotBracket.am_ray_elimination {N : ℕ} {x : ℝ}
    (B : OrderedSternBrocotBracket N x) (y : ℝ)
    (aM bM aP bP : ℕ)
    (hdM1 : 1 ≤ (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ))
    (hdMN : (bM : ℤ) * (B.q1 : ℤ) - (aM : ℤ) * (B.q2 : ℤ) ≤ N)
    (hdP1 : 1 ≤ (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ))
    (hdPN : (aP : ℤ) * (B.q2 : ℤ) - (bP : ℤ) * (B.q1 : ℤ) ≤ N) :
    (((aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)) +
      ((bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ))) ^ 2 *
        uniformLittlewoodMinNat N x y ≤
    ((aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)) *
      (((aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)) *
        nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y)) +
      ((bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)) *
        nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y))) := by
  have hharm := B.harmonic_ray_elimination y aM bM aP bP hdM1 hdMN hdP1 hdPN
  set Ym : ℝ := nearestIntDist ((aM : ℝ) * ((B.q2 : ℝ) * y) + (bM : ℝ) * (-(B.q1 : ℝ) * y))
  set Yp : ℝ := nearestIntDist ((aP : ℝ) * ((B.q2 : ℝ) * y) + (bP : ℝ) * (-(B.q1 : ℝ) * y))
  set dM : ℝ := (bM : ℝ) * (B.q1 : ℝ) - (aM : ℝ) * (B.q2 : ℝ)
  set dP : ℝ := (aP : ℝ) * (B.q2 : ℝ) - (bP : ℝ) * (B.q1 : ℝ)
  set Δ : ℝ := (aP : ℝ) * (bM : ℝ) - (aM : ℝ) * (bP : ℝ)
  have hdM_pos : 0 < dM := by
    have h1 : (1 : ℝ) ≤ dM := by dsimp [dM]; exact_mod_cast hdM1
    linarith
  have hdP_pos : 0 < dP := by
    have h1 : (1 : ℝ) ≤ dP := by dsimp [dP]; exact_mod_cast hdP1
    linarith
  have hYm0 : 0 ≤ Ym := nearestIntDist_nonneg _
  have hYp0 : 0 ≤ Yp := nearestIntDist_nonneg _
  have hΔ_nonneg : 0 ≤ Δ := by
    have hq1_pos : (0 : ℝ) < B.q1 := by
      have : (1 : ℝ) ≤ B.q1 := by exact_mod_cast B.hq1_pos
      linarith
    have hid : Δ * (B.q1 : ℝ) = dP * (aM : ℝ) + dM * (aP : ℝ) := by
      dsimp [Δ, dM, dP]; ring
    have hrhs : 0 ≤ dP * (aM : ℝ) + dM * (aP : ℝ) := by
      have haM : (0 : ℝ) ≤ aM := Nat.cast_nonneg aM
      have haP : (0 : ℝ) ≤ aP := Nat.cast_nonneg aP
      nlinarith
    nlinarith
  by_cases hden : dP * Yp + dM * Ym = 0
  · have hYm_zero : Ym = 0 := by nlinarith
    have habsM1 : 1 ≤ Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) := by omega
    have habsMN : Int.natAbs ((aM : ℤ) * (B.q2 : ℤ) - (bM : ℤ) * (B.q1 : ℤ)) ≤ N := by omega
    have hVM := B.min_le_lattice y aM bM habsM1 habsMN
    change _ ≤ ((aM : ℝ) * B.α2 + (bM : ℝ) * B.α1) * Ym at hVM
    rw [hYm_zero, mul_zero] at hVM
    have hV0 : uniformLittlewoodMinNat N x y = 0 :=
      le_antisymm hVM (uniformLittlewoodMinNat_nonneg N x y)
    rw [hV0, mul_zero]
    exact mul_nonneg hΔ_nonneg
      (add_nonneg (mul_nonneg (le_of_lt hdP_pos) hYm0) (mul_nonneg (le_of_lt hdM_pos) hYp0))
  · have hden_pos : 0 < dP * Yp + dM * Ym :=
      lt_of_le_of_ne (by nlinarith) (Ne.symm hden)
    have hcs : (dP + dM) ^ 2 * (Ym * Yp) ≤ (dP * Yp + dM * Ym) * (dP * Ym + dM * Yp) := by
      have hsq : 0 ≤ dP * dM * (Yp - Ym) ^ 2 := by positivity
      linarith [show (dP * Yp + dM * Ym) * (dP * Ym + dM * Yp) - (dP + dM) ^ 2 * (Ym * Yp) =
        dP * dM * (Yp - Ym) ^ 2 by ring]
    have hmul : (dP * Yp + dM * Ym) * ((dP + dM) ^ 2 * uniformLittlewoodMinNat N x y) ≤
        (dP * Yp + dM * Ym) * (Δ * (dP * Ym + dM * Yp)) := by
      calc
        (dP * Yp + dM * Ym) * ((dP + dM) ^ 2 * uniformLittlewoodMinNat N x y)
            = (dP + dM) ^ 2 * ((dP * Yp + dM * Ym) * uniformLittlewoodMinNat N x y) := by ring
        _ ≤ (dP + dM) ^ 2 * (Δ * Ym * Yp) := by
              exact mul_le_mul_of_nonneg_left hharm (sq_nonneg _)
        _ = Δ * ((dP + dM) ^ 2 * (Ym * Yp)) := by ring
        _ ≤ Δ * ((dP * Yp + dM * Ym) * (dP * Ym + dM * Yp)) :=
              mul_le_mul_of_nonneg_left hcs hΔ_nonneg
        _ = (dP * Yp + dM * Ym) * (Δ * (dP * Ym + dM * Yp)) := by ring
    exact le_of_mul_le_mul_left hmul hden_pos

/-- **Universal Discrete `2 / (5 (N + 1))` Upper Bound for All `N ≥ 2`**:
For every integer scale `N ≥ 2` and all `(x, y) ∈ ℝ²`,
`min_{1 ≤ q ≤ N} ‖q x‖ · ‖q y‖ ≤ 2 / (5 (N + 1))`. -/
theorem uniformLittlewoodMinNat_le_two_fifths {N : ℕ} (hN : 2 ≤ N) (x y : ℝ) :
    uniformLittlewoodMinNat N x y ≤ 2 / (5 * ((N : ℝ) + 1)) := by
  let B := orderedSternBrocotBracket N hN x
  set q1 : ℝ := (B.q1 : ℝ)
  set q2 : ℝ := (B.q2 : ℝ)
  set M : ℝ := q1 + q2
  set u : ℝ := -q1 * y
  set v : ℝ := q2 * y
  set V : ℝ := uniformLittlewoodMinNat N x y
  have hq1_pos : (1 : ℝ) ≤ q1 := by dsimp [q1]; exact_mod_cast B.hq1_pos
  have hq1_lt_q2 : q1 < q2 := by dsimp [q1, q2]; exact_mod_cast B.hq1_lt_q2
  have hN1_le_M : (N : ℝ) + 1 ≤ M := by
    have hsum : ((N + 1 : ℕ) : ℝ) ≤ ((B.q1 + B.q2 : ℕ) : ℝ) := by exact_mod_cast B.hsum_gt
    push_cast at hsum
    dsimp [M, q1, q2]
    linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hM_pos : 0 < M := by linarith
  -- Pair 1: e_- = (0, 1), e_+ = (1, 0), valid in both regimes
  have hPair1 : M ^ 2 * V ≤ q2 * nearestIntDist u + q1 * nearestIntDist v := by
    have h := B.am_ray_elimination y 0 1 1 0
      (by have := B.hq1_pos; omega)
      (by have := B.hq1_lt_q2; have := B.hq2_le; omega)
      (by have := B.hq1_pos; have := B.hq1_lt_q2; omega)
      (by have := B.hq2_le; omega)
    push_cast at h
    have hsimpM : ((1 : ℝ) * (B.q2 : ℝ) - (0 : ℝ) * (B.q1 : ℝ) +
        ((1 : ℝ) * (B.q1 : ℝ) - (0 : ℝ) * (B.q2 : ℝ))) = M := by dsimp [M, q1, q2]; ring
    have hsimpu : (0 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u := by
      dsimp [u, q1]; ring
    have hsimpv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (0 : ℝ) * (-(B.q1 : ℝ) * y) = v := by
      dsimp [v, q2]; ring
    rw [hsimpM, hsimpu, hsimpv] at h
    dsimp [q1, q2, V]
    linarith
  by_cases hcase : 2 * B.q1 ≤ N
  · -- Regime 1 (`2 q₁ ≤ N`): Pair 2 uses e_- = (0, 2) and e_+ = (1, 1)
    have hPair2 : M ^ 2 * V ≤
        2 * (q2 - q1) * nearestIntDist (2 * u) + 4 * q1 * nearestIntDist (u + v) := by
      have h := B.am_ray_elimination y 0 2 1 1
        (by have := B.hq1_pos; omega)
        (by omega)
        (by have := B.hq1_lt_q2; omega)
        (by have := B.hq1_pos; have := B.hq2_le; omega)
      push_cast at h
      have hsimpM : ((1 : ℝ) * (B.q2 : ℝ) - (1 : ℝ) * (B.q1 : ℝ) +
          ((2 : ℝ) * (B.q1 : ℝ) - (0 : ℝ) * (B.q2 : ℝ))) = M := by dsimp [M, q1, q2]; ring
      have hsimp2u : (0 : ℝ) * ((B.q2 : ℝ) * y) + (2 : ℝ) * (-(B.q1 : ℝ) * y) = 2 * u := by
        dsimp [u, q1]; ring
      have hsimpuv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u + v := by
        dsimp [u, v, q1, q2]; ring
      rw [hsimpM, hsimp2u, hsimpuv] at h
      dsimp [q1, q2, V]
      linarith
    have hdouble := nearestIntDist_two_mul_add_le_one u
    have htriple := nearestIntDist_triple_add_le_one u v
    have h5 : 5 * M ^ 2 * V ≤ 2 * M := by
      have hcomb : 4 * (q2 * nearestIntDist u + q1 * nearestIntDist v) +
          (2 * (q2 - q1) * nearestIntDist (2 * u) + 4 * q1 * nearestIntDist (u + v)) =
          2 * (q2 - q1) * (2 * nearestIntDist u + nearestIntDist (2 * u)) +
            4 * q1 * (nearestIntDist u + nearestIntDist v + nearestIntDist (u + v)) := by ring
      nlinarith [hPair1, hPair2, hcomb, hdouble, htriple]
    have hMV : 5 * M * V ≤ 2 := by nlinarith [h5, hM_pos]
    have hNV : V * (5 * ((N : ℝ) + 1)) ≤ 2 := by
      have hV0 : 0 ≤ V := uniformLittlewoodMinNat_nonneg N x y
      nlinarith [hMV, hN1_le_M, hV0]
    exact (le_div_iff₀ (by positivity)).mpr hNV
  · -- Regime 2 (`2 q₁ ≥ N + 1`): Pair 3 uses (0, 1) & (1, 1); Pair 4 uses (1, 2) & (1, 0)
    have h2q1_gt : N + 1 ≤ 2 * B.q1 := by omega
    have h2q1_sub_pos : (1 : ℝ) ≤ 2 * q1 - q2 := by
      have hq2N : (B.q2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast B.hq2_le
      have h2q1N : (N : ℝ) + 1 ≤ 2 * q1 := by dsimp [q1]; exact_mod_cast h2q1_gt
      dsimp [q2]; linarith
    have hPair3 : q2 ^ 2 * V ≤
        (q2 - q1) * nearestIntDist u + q1 * nearestIntDist (u + v) := by
      have h := B.am_ray_elimination y 0 1 1 1
        (by have := B.hq1_pos; omega)
        (by have := B.hq1_lt_q2; have := B.hq2_le; omega)
        (by have := B.hq1_lt_q2; omega)
        (by have := B.hq1_pos; have := B.hq2_le; omega)
      push_cast at h
      have hsimpq2 : ((1 : ℝ) * (B.q2 : ℝ) - (1 : ℝ) * (B.q1 : ℝ) +
          ((1 : ℝ) * (B.q1 : ℝ) - (0 : ℝ) * (B.q2 : ℝ))) = q2 := by dsimp [q1, q2]; ring
      have hsimpu : (0 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u := by
        dsimp [u, q1]; ring
      have hsimpuv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (1 : ℝ) * (-(B.q1 : ℝ) * y) = u + v := by
        dsimp [u, v, q1, q2]; ring
      rw [hsimpq2, hsimpu, hsimpuv] at h
      dsimp [q1, q2, V]
      linarith
    have hPair4 : 2 * q1 ^ 2 * V ≤
        q2 * nearestIntDist (v + 2 * u) + (2 * q1 - q2) * nearestIntDist v := by
      have h := B.am_ray_elimination y 1 2 1 0
        (by have := B.hq2_le; omega)
        (by have := B.hq1_lt_q2; have := B.hq2_le; omega)
        (by have := B.hq1_pos; have := B.hq1_lt_q2; omega)
        (by have := B.hq2_le; omega)
      push_cast at h
      have hsimp2q1 : ((1 : ℝ) * (B.q2 : ℝ) - (0 : ℝ) * (B.q1 : ℝ) +
          ((2 : ℝ) * (B.q1 : ℝ) - (1 : ℝ) * (B.q2 : ℝ))) = 2 * q1 := by dsimp [q1, q2]; ring
      have hsimpv2u : (1 : ℝ) * ((B.q2 : ℝ) * y) + (2 : ℝ) * (-(B.q1 : ℝ) * y) = v + 2 * u := by
        dsimp [u, v, q1, q2]; ring
      have hsimpv : (1 : ℝ) * ((B.q2 : ℝ) * y) + (0 : ℝ) * (-(B.q1 : ℝ) * y) = v := by
        dsimp [v, q2]; ring
      rw [hsimp2q1, hsimpv2u, hsimpv] at h
      dsimp [q1, q2, V]
      linarith
    set w1 : ℝ := 2 * q1 - q2
    set w3 : ℝ := q2
    set w4 : ℝ := q2 - q1
    have hw1 : 0 ≤ w1 := by dsimp [w1]; linarith
    have hw3 : 0 ≤ w3 := by dsimp [w3]; linarith
    have hw4 : 0 ≤ w4 := by dsimp [w4]; linarith
    have htriple1 := nearestIntDist_triple_add_le_one u v
    have htriple2 := nearestIntDist_shifted_triple_le_one u v
    have hlhs_id : w1 * M ^ 2 + w3 * q2 ^ 2 + w4 * (2 * q1 ^ 2) =
        (q1 * q2) * (5 * q1) := by
      dsimp [w1, w3, w4, M]; ring
    have hrhs_id : w1 * (q2 * nearestIntDist u + q1 * nearestIntDist v) +
        w3 * ((q2 - q1) * nearestIntDist u + q1 * nearestIntDist (u + v)) +
        w4 * (q2 * nearestIntDist (v + 2 * u) + (2 * q1 - q2) * nearestIntDist v) =
        q2 * (2 * q1 - q2) *
            (nearestIntDist u + nearestIntDist v + nearestIntDist (u + v)) +
          q2 * (q2 - q1) *
            (nearestIntDist u + nearestIntDist (u + v) + nearestIntDist (v + 2 * u)) := by
      dsimp [w1, w3, w4]; ring
    have hsum_le : (q1 * q2) * (5 * q1 * V) ≤ (q1 * q2) * 1 := by
      have hcomb1 : (w1 * M ^ 2 + w3 * q2 ^ 2 + w4 * (2 * q1 ^ 2)) * V ≤
          w1 * (q2 * nearestIntDist u + q1 * nearestIntDist v) +
            w3 * ((q2 - q1) * nearestIntDist u + q1 * nearestIntDist (u + v)) +
            w4 * (q2 * nearestIntDist (v + 2 * u) + (2 * q1 - q2) * nearestIntDist v) := by
        nlinarith [mul_le_mul_of_nonneg_left hPair1 hw1,
          mul_le_mul_of_nonneg_left hPair3 hw3,
          mul_le_mul_of_nonneg_left hPair4 hw4]
      have hfac1 : 0 ≤ q2 * (2 * q1 - q2) := by nlinarith
      have hfac2 : 0 ≤ q2 * (q2 - q1) := by nlinarith
      have hrhs_le :
          q2 * (2 * q1 - q2) *
              (nearestIntDist u + nearestIntDist v + nearestIntDist (u + v)) +
            q2 * (q2 - q1) *
              (nearestIntDist u + nearestIntDist (u + v) + nearestIntDist (v + 2 * u)) ≤
          q1 * q2 := by
        have hstep := add_le_add (mul_le_mul_of_nonneg_left htriple1 hfac1)
          (mul_le_mul_of_nonneg_left htriple2 hfac2)
        linarith [hstep, show q2 * (2 * q1 - q2) * 1 + q2 * (q2 - q1) * 1 = q1 * q2 by ring]
      rw [hlhs_id, hrhs_id] at hcomb1
      linarith
    have hpos_pref : 0 < q1 * q2 := by nlinarith
    have h5q1 : 5 * q1 * V ≤ 1 := le_of_mul_le_mul_left hsum_le hpos_pref
    have h2q1N : (N : ℝ) + 1 ≤ 2 * q1 := by dsimp [q1]; exact_mod_cast h2q1_gt
    have hV0 : 0 ≤ V := uniformLittlewoodMinNat_nonneg N x y
    have hNV : V * (5 * ((N : ℝ) + 1)) ≤ 2 := by
      nlinarith [h5q1, h2q1N, hV0]
    exact (le_div_iff₀ (by positivity)).mpr hNV

/-- **Universal Finite-Scale Upper Bound for `Q ≥ 2`**:
`F_Q(x, y) ≤ (2 / 5) · Q / (⌊Q⌋ + 1) < 2 / 5` for every `Q ≥ 2` and `(x, y) ∈ ℝ²`,
sharpening Mirzadeh's (`arXiv:2611.17189v1`, eq. (1.9)) Dirichlet bound `1 / 2`. -/
theorem uniformLittlewoodScale_le_two_fifths {Q : ℝ} (hQ : 2 ≤ Q) (x y : ℝ) :
    uniformLittlewoodScale Q x y ≤ (2 / 5) * (Q / ((⌊Q⌋₊ : ℝ) + 1)) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hfloor2 : 2 ≤ ⌊Q⌋₊ := (Nat.le_floor_iff hQ0).mpr (by norm_num; exact hQ)
  have hmin := uniformLittlewoodMinNat_le_two_fifths hfloor2 x y
  unfold uniformLittlewoodScale
  calc
    Q * uniformLittlewoodMinNat ⌊Q⌋₊ x y
        ≤ Q * (2 / (5 * ((⌊Q⌋₊ : ℝ) + 1))) := mul_le_mul_of_nonneg_left hmin hQ0
    _ = (2 / 5) * (Q / ((⌊Q⌋₊ : ℝ) + 1)) := by
          have hden : ((⌊Q⌋₊ : ℝ) + 1) ≠ 0 := by positivity
          field_simp

theorem uniformLittlewoodScale_lt_two_fifths {Q : ℝ} (hQ : 2 ≤ Q) (x y : ℝ) :
    uniformLittlewoodScale Q x y < 2 / 5 := by
  have hle := uniformLittlewoodScale_le_two_fifths hQ x y
  have hlt : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hden_pos : (0 : ℝ) < (⌊Q⌋₊ : ℝ) + 1 := by positivity
  have hdiv_lt : Q / ((⌊Q⌋₊ : ℝ) + 1) < 1 := (div_lt_one hden_pos).mpr hlt
  linarith

/-- Explicit evaluation at the Fibonacci pair `(1 / 5, 2 / 5)` for `4 ≤ Q < 5`:
`F_Q(1 / 5, 2 / 5) = (2 / 25) · Q`, approaching `2 / 5` in the limit `Q → 5⁻`. -/
theorem uniformLittlewoodScale_at_one_fifth_two_fifths {Q : ℝ}
    (hQ4 : 4 ≤ Q) (hQ5 : Q < 5) :
    uniformLittlewoodScale Q (1 / 5) (2 / 5) = (2 / 25) * Q := by
  have hQ0 : 0 ≤ Q := by linarith
  have hfloor4 : ⌊Q⌋₊ = 4 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hQ0).mpr (by norm_num; exact hQ5))
    · exact (Nat.le_floor_iff hQ0).mpr (by norm_num; exact hQ4)
  have hd1 : nearestIntDist ((1 : ℝ) / 5) = 1 / 5 := by
    have h := nearestIntDist_eq_abs_sub_int_of_le_half (x := (1 : ℝ) / 5) (m := 0) (by norm_num)
    norm_num at h ⊢; exact h
  have hd2 : nearestIntDist ((2 : ℝ) / 5) = 2 / 5 := by
    have h := nearestIntDist_eq_abs_sub_int_of_le_half (x := (2 : ℝ) / 5) (m := 0) (by norm_num)
    norm_num at h ⊢; exact h
  have hd3 : nearestIntDist ((3 : ℝ) / 5) = 2 / 5 := by
    have h := nearestIntDist_eq_abs_sub_int_of_le_half (x := (3 : ℝ) / 5) (m := 1) (by norm_num)
    norm_num at h ⊢; exact h
  have hd4 : nearestIntDist ((4 : ℝ) / 5) = 1 / 5 := by
    have h := nearestIntDist_eq_abs_sub_int_of_le_half (x := (4 : ℝ) / 5) (m := 1) (by norm_num)
    norm_num at h ⊢; exact h
  have hd6 : nearestIntDist ((6 : ℝ) / 5) = 1 / 5 := by
    have h := nearestIntDist_eq_abs_sub_int_of_le_half (x := (6 : ℝ) / 5) (m := 1) (by norm_num)
    norm_num at h ⊢; exact h
  have hd8 : nearestIntDist ((8 : ℝ) / 5) = 2 / 5 := by
    have h := nearestIntDist_eq_abs_sub_int_of_le_half (x := (8 : ℝ) / 5) (m := 2) (by norm_num)
    norm_num at h ⊢; exact h
  have hmin : uniformLittlewoodMinNat 4 (1 / 5) (2 / 5) = 2 / 25 := by
    apply le_antisymm
    · have h1 := uniformLittlewoodMinNat_le_of_mem (N := 4) (q := 1) le_rfl (by norm_num)
        (1 / 5) (2 / 5)
      norm_num [hd1, hd2] at h1
      exact h1
    · simp only [uniformLittlewoodMinNat, show (1 : ℕ) ≤ 4 by decide, ↓reduceDIte,
        Finset.le_inf'_iff, Finset.mem_Icc]
      intro q hq
      rcases hq with ⟨hq1, hq4⟩
      have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl
      · norm_num [hd1, hd2]
      · norm_num [hd2, hd4]
      · norm_num [hd3, hd6]
      · norm_num [hd4, hd8]
  unfold uniformLittlewoodScale
  rw [hfloor4, hmin]
  ring

/-- **Sharpness of `2 / 5` Across `Q ≥ 2`**:
For every `ε > 0`, there exist `Q ≥ 2` and `(x, y) ∈ ℝ²` such that
`2 / 5 - ε < F_Q(x, y) < 2 / 5`. -/
theorem exists_uniformLittlewoodScale_gt_two_fifths_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∃ x y : ℝ, 2 / 5 - ε < uniformLittlewoodScale Q x y := by
  let δ : ℝ := min (1 / 2) (5 * ε)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_5ε : δ ≤ 5 * ε := min_le_right _ _
  refine ⟨5 - δ, by linarith, 1 / 5, 2 / 5, ?_⟩
  have hval := uniformLittlewoodScale_at_one_fifth_two_fifths (Q := 5 - δ)
    (by linarith) (by linarith)
  rw [hval]
  linarith

/-- On the initial interval `1 ≤ Q < 2`, `F_Q(x, y) ≤ Q / 4 < 1 / 2` with equality at
`(x, y) = (1 / 2, 1 / 2)`, confirming that the jump from `1 / 2` to `2 / 5` occurs
precisely at the threshold `Q = 2`. -/
theorem uniformLittlewoodScale_regime_one_le_lt_two {Q : ℝ} (hQ1 : 1 ≤ Q) (hQ2 : Q < 2) :
    (∀ x y : ℝ, uniformLittlewoodScale Q x y ≤ Q / 4 ∧ uniformLittlewoodScale Q x y < 1 / 2) ∧
      uniformLittlewoodScale Q (1 / 2) (1 / 2) = Q / 4 := by
  have hQ0 : 0 ≤ Q := by linarith
  have hfloor1 : ⌊Q⌋₊ = 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hQ0).mpr (by norm_num; exact hQ2))
    · exact (Nat.le_floor_iff hQ0).mpr (by norm_num; exact hQ1)
  refine ⟨?_, ?_⟩
  · intro x y
    unfold uniformLittlewoodScale
    rw [hfloor1]
    have h1 := uniformLittlewoodMinNat_le_of_mem (N := 1) (q := 1) le_rfl le_rfl x y
    simp only [Nat.cast_one, one_mul] at h1
    have hx : nearestIntDist x ≤ 1 / 2 := nearestIntDist_le_half _
    have hy : nearestIntDist y ≤ 1 / 2 := nearestIntDist_le_half _
    have hprod : nearestIntDist x * nearestIntDist y ≤ 1 / 4 := by
      have hx0 := nearestIntDist_nonneg x
      nlinarith
    have hQle : Q * uniformLittlewoodMinNat 1 x y ≤ Q / 4 := by
      nlinarith [h1.trans hprod, hQ0]
    exact ⟨hQle, by linarith⟩
  · unfold uniformLittlewoodScale
    rw [hfloor1]
    have hd : nearestIntDist ((1 : ℝ) / 2) = 1 / 2 := by
      have h := nearestIntDist_eq_abs_sub_int_of_le_half (x := (1 : ℝ) / 2) (m := 0) (by norm_num)
      norm_num at h ⊢; exact h
    have hmin1 : uniformLittlewoodMinNat 1 (1 / 2) (1 / 2) = 1 / 4 := by
      apply le_antisymm
      · have h1 := uniformLittlewoodMinNat_le_of_mem (N := 1) (q := 1) le_rfl le_rfl
          (1 / 2) (1 / 2)
        norm_num [hd] at h1
        exact h1
      · simp only [uniformLittlewoodMinNat, le_rfl, ↓reduceDIte, Finset.le_inf'_iff,
          Finset.mem_Icc]
        intro q hq
        have hq1 : q = 1 := by omega
        subst hq1
        norm_num [hd]
    rw [hmin1]
    ring

/-- **Improved Universal Upper Bound on the Uniform Littlewood Constant (`L(x, y) ≤ 2 / 5`)**:
For every pair `(x, y) ∈ ℝ²`, `L(x, y) ≤ 2 / 5`, improving Mirzadeh's (`arXiv:2611.17189v1`,
eq. (1.9)) universal upper bound `L(x, y) ≤ 1 / 2`. -/
theorem uniformLittlewoodConstant_le_two_fifths (x y : ℝ) :
    uniformLittlewoodConstant x y ≤ 2 / 5 := by
  apply uniformLittlewoodConstant_le_of_eventually_le
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with Q hQ
  exact le_of_lt (uniformLittlewoodScale_lt_two_fifths hQ x y)

/-- **Vanishing of Superlevel Sets Above `2 / 5`**:
For every `c > 2 / 5`, `E_c = {(x, y) ∈ ℝ² : L(x, y) ≥ c} = ∅`, and for every `Q ≥ 2` and
`c ≥ 2 / 5`, `A_Q(c) = {(x, y) ∈ ℝ² : F_Q(x, y) ≥ c} = ∅` (improving `c > 1 / 2` and `c ≥ 1 / 2`
in Mirzadeh `arXiv:2611.17189v1`, eq. (1.9)). -/
theorem uniformLittlewood_superlevel_empty {c : ℝ} (hc : 2 / 5 < c) :
    {p : ℝ × ℝ | c ≤ uniformLittlewoodConstant p.1 p.2} = ∅ := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
  exact (uniformLittlewoodConstant_le_two_fifths x y).trans_lt hc

theorem uniformLittlewoodScale_superlevel_empty {Q c : ℝ} (hQ : 2 ≤ Q) (hc : 2 / 5 ≤ c) :
    {p : ℝ × ℝ | c ≤ uniformLittlewoodScale Q p.1 p.2} = ∅ := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
  exact (uniformLittlewoodScale_lt_two_fifths hQ x y).trans_le hc

end TruthMines.LittlewoodConjecture
