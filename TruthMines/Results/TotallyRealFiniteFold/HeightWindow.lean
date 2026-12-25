module

public import TruthMines.Core.NumberTheory.SingleFold.QuadraticHeight
public import Mathlib.Analysis.Real.Sqrt

/-!
# Detecting height by finitely many translations

A Northcott quadratic height on a group with finite quotient by doubling can
be tested using a fixed finite set of directions. A bound on the increase
under these translations bounds the square root of the height itself.
We use binary descent, so neither a Mordell–Weil basis nor a lower bound for
its regulator is needed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open TruthMines.Core.NumberTheory.SingleFold

universe u

variable {A : Type u} [AddCommGroup A]

structure Quadratic (q : A → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ q X
  zero : q 0 = 0
  para : ∀ X Y, q (X + Y) + q (X - Y) = 2 * (q X + q Y)
  nsmul : ∀ X (n : ℕ), q (n • X) = (n : ℝ) ^ 2 * q X

namespace Quadratic

variable {q : A → ℝ} (h : Quadratic q)

include h in
lemma neg (X : A) : q (-X) = q X := by
  have t := h.para 0 X
  rw [zero_add, zero_sub, h.zero] at t
  linarith

/-- Twice the associated bilinear pairing. -/
def polar (P : A) : A →+ ℝ where
  toFun X := q (P + X) - q P - q X
  map_zero' := by simp [h.zero]
  map_add' X Y := by
    have hu := h.para (P + X) Y
    have hv := h.para (P + Y) X
    have hw := h.para P (X - Y)
    rw [add_assoc, add_sub_assoc] at hu
    rw [add_assoc, add_comm Y X, add_sub_assoc, ← neg_sub X Y, ← sub_eq_add_neg] at hv
    linarith only [hu, hv, hw, h.para X Y]

lemma polar_apply (P X : A) : h.polar P X = q (P + X) - q P - q X := rfl

lemma polar_swap (P X : A) : h.polar P X = h.polar X P := by
  rw [polar_apply, polar_apply, add_comm P]
  ring

lemma translate_nsmul (P X : A) (n : ℕ) :
    q (n • P + X) = (n : ℝ) ^ 2 * q P + q X + n * h.polar P X := by
  have e := h.polar_swap (n • P) X
  rw [polar_apply, h.nsmul, map_nsmul, nsmul_eq_mul, h.polar_swap X P] at e
  linarith

include h in
/-- A coarse triangle inequality with a uniform additive constant for
translations by points of bounded height. -/
lemma sqrt_sub_le (X R : A) (B : ℝ) (hb : 1 ≤ B) (hr : q R ≤ B) :
    Real.sqrt (q (X - R)) ≤ Real.sqrt (q X) + 2 * B := by
  let s := Real.sqrt (q X)
  let n := ⌊s⌋₊ + 1
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = q X := Real.sq_sqrt (h.nonneg X)
  have hlo : s < (n : ℝ) := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one s
  have hhi : (n : ℝ) ≤ s + 1 := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le hs
  have ht := h.nonneg (n • R + X)
  rw [h.translate_nsmul, h.polar_swap R, h.polar_apply] at ht
  have hu : q X - q (X + R) + q R ≤ s + (s + 1) * B := by
    apply le_of_mul_le_mul_left _ (hs.trans_lt hlo)
    nlinarith only [ht, hs2, mul_le_mul_of_nonneg_right hlo.le hs,
      mul_le_mul_of_nonneg_left hr (sq_nonneg (n : ℝ)),
      mul_le_mul_of_nonneg_right hhi (mul_nonneg (hs.trans hlo.le) (by linarith : 0 ≤ B))]
  apply Real.sqrt_le_iff.mpr
  change 0 ≤ s + 2 * B ∧ q (X - R) ≤ (s + 2 * B) ^ 2
  constructor
  · linarith
  · nlinarith [h.para X R, mul_le_mul_of_nonneg_right hb hs, mul_le_mul_of_nonneg_right hb
      (show 0 ≤ B by linarith)]

include h in
private lemma bound_additive [Northcott q] {B : ℝ} (hb : 1 ≤ B)
    (reps : ∀ X, ∃ R, q R ≤ B ∧ ∃ Y, X = R + (2 : ℕ) • Y)
    {t : ℝ} (ht : 0 ≤ t) (f : A →+ ℝ)
    (small : ∀ X, q X ≤ (2 * B + 4) ^ 2 → |f X| ≤ t) (X : A) :
    |f X| ≤ max 1 (Real.sqrt (q X) - (2 * B + 1)) * t := by
  let L (Y : A) := max 1 (Real.sqrt (q Y) - (2 * B + 1))
  have base (Y : A) (hy : q Y ≤ (2 * B + 4) ^ 2) : |f Y| ≤ L Y * t := by
    exact (small Y hy).trans (le_mul_of_one_le_left ht (le_max_left _ _))
  by_contra hx
  obtain ⟨U, hU, hmin⟩ := Northcott.exists_min_image q {Y | ¬ |f Y| ≤ L Y * t} ⟨X, hx⟩
  have hbig : 2 * B + 4 < Real.sqrt (q U) := by
    apply (Real.lt_sqrt (by linarith)).mpr
    exact lt_of_not_ge (fun hh => hU (base U hh))
  obtain ⟨R, hr, Y, he⟩ := reps U
  have hY : 2 * Real.sqrt (q Y) ≤ Real.sqrt (q U) + 2 * B := by
    have e : U - R = (2 : ℕ) • Y := by rw [he]; abel
    have hh := h.sqrt_sub_le U R B hb hr
    rw [e, h.nsmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hh
    norm_num at hh
    exact hh
  have hy : q Y < q U := by
    by_contra! hle
    linarith [Real.sqrt_le_sqrt hle]
  have ih : |f Y| ≤ L Y * t := by
    by_contra hy'
    exact (not_le_of_gt hy) (hmin Y hy')
  have hl : 1 + 2 * L Y ≤ L U := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [L]
    rcases max_choice (1 : ℝ) (Real.sqrt (q Y) - (2 * B + 1)) with hh | hh <;>
      rw [hh] <;> linarith
  apply hU
  calc
    |f U| = |f R + 2 * f Y| := by rw [he, map_add, map_nsmul, nsmul_eq_mul]; norm_num
    _ ≤ |f R| + 2 * |f Y| := by simpa [abs_mul] using abs_add_le (f R) (2 * f Y)
    _ ≤ (1 + 2 * L Y) * t := by nlinarith only [ih, small R (by nlinarith)]
    _ ≤ L U * t := mul_le_mul_of_nonneg_right hl ht

include h in
/-- Finite translation test for a quadratic height. -/
theorem finite_test [Northcott q] (F : Finset A)
    (hf : ∀ X, ∃ R ∈ F, ∃ Y, X = R + (2 : ℕ) • Y) :
    ∃ S : Finset A, ∀ P (t : ℝ), 0 ≤ t → (∀ X ∈ S, q (P + X) ≤ q P + t) →
      Real.sqrt (q P) ≤ 1 + t := by
  classical
  obtain ⟨b, hb⟩ := (F.finite_toSet.image q).bddAbove
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left _ _
  have reps (X : A) : ∃ R, q R ≤ B ∧ ∃ Y, X = R + (2 : ℕ) • Y := by
    obtain ⟨R, hr, hs⟩ := hf X
    exact ⟨R, (hb ⟨R, hr, rfl⟩).trans (le_max_right _ _), hs⟩
  let S := Northcott.finite_le (h := q) ((2 * B + 4) ^ 2)
  refine ⟨S.toFinset, ?_⟩
  intro P t ht htest
  have small (X : A) (hx : q X ≤ (2 * B + 4) ^ 2) : |h.polar P X| ≤ t := by
    have hh (Y : A) (hy : q Y ≤ (2 * B + 4) ^ 2) : h.polar P Y ≤ t := by
      rw [polar_apply]
      linarith [htest Y (S.mem_toFinset.mpr hy), h.nonneg Y]
    exact abs_le.mpr ⟨by
      have hn := hh (-X) (by rwa [h.neg])
      rw [map_neg] at hn
      linarith, hh X hx⟩
  have huv := h.bound_additive hB reps ht (h.polar P) small P
  by_contra! hbig
  have hu : max 1 (Real.sqrt (q P) - (2 * B + 1)) ≤ Real.sqrt (q P) :=
    max_le (by linarith) (by linarith)
  have hp := h.nsmul P 2
  rw [two_smul] at hp
  norm_num at hp
  have hl := (le_trans (le_abs_self _) huv).trans (mul_le_mul_of_nonneg_right hu ht)
  rw [polar_apply] at hl
  nlinarith [Real.sq_sqrt (h.nonneg P), h.nonneg P, Real.sqrt_nonneg (q P)]

end Quadratic

/-- For an approximately quadratic height, the test gives a quadratic upper
bound. Along any infinite cyclic subgroup, it admits points of quadratic
height with just a linear increase in each prescribed direction. -/
theorem height_window (h : A → ℝ) [Northcott h] (hz : h 0 = 0)
    (hn : ∀ X, 0 ≤ h X)
    (hp : ∃ c : ℝ, ∀ X Y, |h (X + Y) + h (X - Y) - 2 * (h X + h Y)| ≤ c)
    (hf : ∃ F : Finset A, ∀ X, ∃ R ∈ F, ∃ Y, X = R + (2 : ℕ) • Y)
    (G : A) (hg : (Set.range fun n : ℕ => n • G).Infinite) :
    ∃ (S : Finset A) (a C : ℝ), 0 < a ∧ 1 ≤ C ∧
      (∀ P (t : ℝ), 0 ≤ t → (∀ X ∈ S, h (P + X) ≤ h P + t) → h P ≤ (C + t) ^ 2) ∧
      ∀ n : ℕ, a * n ^ 2 - C ≤ h (n • G) ∧
        ∀ X ∈ S, h (n • G + X) ≤ h (n • G) + C * (n + 1) := by
  classical
  obtain ⟨c, hc⟩ := hp
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 0)
  let q := QuadraticLimit.limit h
  have hq : Quadratic q :=
    ⟨QuadraticLimit.limit_nonneg h c hz hc hn, QuadraticLimit.limit_zero h c hz hc,
      QuadraticLimit.limit_parallelogram h c hz hc, QuadraticLimit.limit_nsmul h c hz hc⟩
  have err (X : A) : |h X - q X| ≤ c / 3 := QuadraticLimit.error_bound h c hz hc X
  have : Northcott q := by
    constructor
    intro B
    ·
      apply (Northcott.finite_le (h := h) (B + c / 3)).subset
      intro X hx
      change h X ≤ _
      change q X ≤ B at hx
      linarith [(abs_le.mp (err X)).2]
  have hG : 0 < q G := by
    by_contra! hge
    apply hg
    apply (Northcott.finite_le (h := q) 0).subset
    rintro _ ⟨n, rfl⟩
    exact (hq.nsmul G n).trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hge)
  obtain ⟨F, hF⟩ := hf
  obtain ⟨S, hS⟩ := hq.finite_test F hF
  obtain ⟨b, hb⟩ := (S.finite_toSet.image (fun X => max (q X) (hq.polar G X))).bddAbove
  let C := 2 + c + max b 0
  have hC : 2 + c ≤ C := le_add_of_nonneg_right (le_max_right _ _)
  have hCb : b + c ≤ C := by dsimp [C]; linarith [le_max_left b (0 : ℝ)]
  refine ⟨S, q G, C, hG, by linarith, ?_, ?_⟩
  · intro P t ht htest
    have hu := hS P (t + 2 * c / 3) (by linarith) fun X hx => by
      linarith [(abs_le.mp (err (P + X))).1, (abs_le.mp (err P)).2, htest X hx]
    have hs : Real.sqrt (q P) + (1 + c / 3) ≤ C + t := by linarith
    have hu' := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (q P) + (1 + c / 3)) hs 2
    nlinarith [(abs_le.mp (err P)).2, Real.sq_sqrt (hq.nonneg P),
      Real.sqrt_nonneg (q P), mul_nonneg hc0 (Real.sqrt_nonneg (q P))]
  · intro n
    have he := abs_le.mp (err (n • G))
    rw [hq.nsmul] at he
    refine ⟨by linarith, ?_⟩
    intro X hx
    have hb' : max (q X) (hq.polar G X) ≤ b := hb ⟨X, hx, rfl⟩
    have hlo := (abs_le.mp (err (n • G + X))).2
    rw [hq.translate_nsmul] at hlo
    have hp' : hq.polar G X ≤ C := by linarith [(max_le_iff.mp hb').2]
    nlinarith [(max_le_iff.mp hb').1, mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n)]

end TruthMines.Results.TotallyRealFiniteFold
