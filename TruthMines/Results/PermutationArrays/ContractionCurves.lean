module

public import TruthMines.Results.PermutationArrays.Contraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Replacement points on parabolas and hyperbolas

For each coefficient c, take all nonzero v and contract the affine
permutation with intercepts v and c v² (or c/v). Testing whether the
lines through these intercepts miss a second curve reduces to one
quadratic discriminant per ordered pair of coefficients.
-/

@[expose] public section

open Function Fintype

namespace TruthMines.Results.PermutationArrays.Contraction

variable {K I J : Type*} [Field K]

/-- Every solution of a = c t(t - 1) makes c(c + 4a) a square. -/
private theorem discriminant {a c : K} (h : ¬ IsSquare (c * (c + 4 * a))) (t : K) :
    a ≠ c * t * (t - 1) := by
  intro he
  apply h
  exact ⟨c * (2 * t - 1), by rw [he]; ring⟩

theorem misses_parabola {a c : K} (h : ¬ IsSquare (c * (c + 4 * a))) (v x : Kˣ) :
    a * x.val ^ 2 ≠ line (c * v.val ^ 2) v x := by
  intro he
  apply discriminant h (v.val / x.val)
  apply mul_right_cancel₀ (pow_ne_zero 2 x.ne_zero)
  rw [he, line]
  have hv := v.ne_zero
  have hx := x.ne_zero
  field_simp

theorem misses_hyperbola {a c : K} (h : ¬ IsSquare (c * (c - 4 * a))) (v x : Kˣ) :
    a / x.val ≠ line (c / v.val) v x := by
  intro he
  have hd : ¬ IsSquare (c * (c + 4 * -a)) := by rwa [mul_neg, ← sub_eq_add_neg]
  apply discriminant hd (x.val / v.val)
  rw [line, div_eq_iff x.ne_zero] at he
  rw [he]
  have hv := v.ne_zero
  field_simp
  ring

variable [Fintype K] [Fintype I] [Fintype J]

/-- Each parabola contributes a full block of contracted rows. When -1 is
a nonsquare, use two further rows per spare parabola. On one input class
they trace the parabola, and on the complementary class they are linear. -/
theorem parabola_bound {h : ℕ} (hk : 3 ≤ card K) (hh : 2 * h = card K - 1)
    (ho : (-1 : K) ≠ 1) (hs : (-1 : K) ^ h = -1)
    (c : I → K) (hn : ∀ i, c i ≠ 0) (hi : Injective c) (hc : ∀ i, c i ^ h = 1)
    (hd : ∀ i j, ¬ IsSquare (c i * (c i + 4 * c j)))
    (a : J → K) (an : ∀ j, a j ≠ 0) (ai : Injective a) (ha : ∀ j, a j ^ h = 1)
    (ac : ∀ i j, c i ≠ a j) (ad : ∀ i j, ¬ IsSquare (c i * (c i + 4 * a j))) :
    HasArray (card K - 1) (card I * (card K - 1) + 2 * card J) := by
  classical
  let S : Scheme K (I × Kˣ) :=
    { pos := Prod.snd
      value := fun p => c p.1 * p.2.val ^ 2
      nz := fun p => mul_ne_zero (hn _) (pow_ne_zero 2 p.2.ne_zero)
      distinct := by
        rintro ⟨i, v⟩ ⟨j, w⟩ (rfl : v = w) he
        exact Prod.ext (hi (mul_right_cancel₀ (pow_ne_zero 2 v.ne_zero) he)) rfl
      avoids := fun p q => misses_parabola (hd q.1 p.1) q.2 p.2 }
  let sign (b : Bool) : K := if b then 1 else -1
  let slope (p : Bool × J) := sign p.1 * a p.2
  let f (p : Bool × J) (x : Kˣ) :=
    if x.val ^ h = sign p.1 then a p.2 * x.val ^ 2 else slope p * x.val
  have sn (b : Bool) : sign b ≠ 0 := by cases b <;> simp [sign]
  have nz (p : Bool × J) : slope p ≠ 0 := mul_ne_zero (sn p.1) (an p.2)
  have even (x : Kˣ) : (x.val ^ 2) ^ h = 1 := by
    rw [← pow_mul, hh, FiniteField.pow_card_sub_one_eq_one _ x.ne_zero]
  have color (p : Bool × J) (x : Kˣ) : (f p x) ^ h = 1 ↔ x.val ^ h = sign p.1 := by
    unfold f
    split
    · rename_i hx
      simp [hx, mul_pow, ha, even]
    · rename_i ne
      have pow : (sign p.1) ^ h = sign p.1 := by unfold sign; split <;> simp [hs]
      have unit : sign p.1 * sign p.1 = 1 := by unfold sign; split <;> simp
      simp only [slope, mul_pow, pow, ha, mul_one]
      exact ⟨fun e => mul_left_cancel₀ (sn _) (e.trans unit.symm), fun e => (ne e).elim⟩
  have inj (p : Bool × J) : Injective (f p) := by
    intro x y he
    have same := (color p x).symm.trans ((congrArg (fun z => z ^ h = 1) he).to_iff.trans (color p y))
    unfold f at he
    by_cases hx : x.val ^ h = sign p.1
    · have hy := same.mp hx
      rw [ite_eq_left hx, ite_eq_left hy] at he
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (an _) he) with e | e
      · exact Units.ext e
      · rw [e, ← neg_one_mul, mul_pow, hs, hy] at hx
        exact (ho (mul_right_cancel₀ (sn _) (hx.trans (one_mul _).symm))).elim
    · rw [ite_eq_right hx, ite_eq_right (mt same.mpr hx)] at he
      exact Units.ext (mul_left_cancel₀ (nz _) he)
  have disjoint (x : Kˣ) : Injective (fun p => f p x) := by
    rintro ⟨b, i⟩ ⟨d, j⟩ he
    change f (b, i) x = f (d, j) x at he
    have same : x.val ^ h = sign b ↔ x.val ^ h = sign d := by
      rw [← show (f (b, i) x) ^ h = 1 ↔ x.val ^ h = sign b from color _ _, he]
      exact color _ _
    have eq : b = d := by
      have cases : x.val ^ h = 1 ∨ x.val ^ h = -1 := by
        apply sq_eq_one_iff.mp
        rw [← pow_mul, mul_comm h, pow_mul, even]
      cases b <;> cases d <;> simp [sign] at same ⊢ <;> grind
    subst d
    refine Prod.ext rfl ?_
    simp only [f, slope] at he
    split at he
    · exact ai (mul_right_cancel₀ (pow_ne_zero 2 x.ne_zero) he)
    · exact ai (mul_left_cancel₀ (sn b) (mul_right_cancel₀ x.ne_zero he))
  have mixed (p : I × Kˣ) (q : Bool × J) :
      AtMostOne (fun x => (row (S.nz p) (S.pos p) x).val) (f q) := by
    apply S.mixed_linear p (slope q) (f q)
    · change c p.1 * p.2.val ^ 2 ≠ f q p.2
      intro he
      have eq : (f q p.2) ^ h = 1 := by rw [← he, mul_pow, hc, even, mul_one]
      unfold f at he
      rw [ite_eq_left ((color q p.2).mp eq)] at he
      exact ac _ _ (mul_right_cancel₀ (pow_ne_zero 2 p.2.ne_zero) he)
    · intro x he
      unfold f at he ⊢
      split
      · rename_i hq
        rw [ite_eq_left hq] at he
        exact (misses_parabola (ad p.1 q.2) p.2 x he.symm).elim
      · rfl
  have fn (p : Bool × J) (x : Kˣ) : f p x ≠ 0 := by
    unfold f
    split
    · exact mul_ne_zero (an _) (pow_ne_zero 2 x.ne_zero)
    · exact mul_ne_zero (nz _) x.ne_zero
  simpa only [card_prod, card_units, card_bool] using S.augment hk f fn inj disjoint mixed

/-- Every further allowed hyperbola is already the graph of a permutation.
The coefficients in the two lists may overlap. -/
theorem hyperbola_bound (hk : 3 ≤ card K)
    (c : I → K) (hn : ∀ i, c i ≠ 0) (hi : Injective c)
    (hd : ∀ i j, ¬ IsSquare (c i * (c i - 4 * c j)))
    (a : J → K) (an : ∀ j, a j ≠ 0) (ai : Injective a)
    (ad : ∀ i j, ¬ IsSquare (c i * (c i - 4 * a j))) :
    HasArray (card K - 1) (card I * (card K - 1) + card J) := by
  classical
  let S : Scheme K (I × Kˣ) :=
    { pos := Prod.snd
      value := fun p => c p.1 / p.2.val
      nz := fun p => div_ne_zero (hn _) p.2.ne_zero
      distinct := by
        rintro ⟨i, v⟩ ⟨j, w⟩ (rfl : v = w) he
        exact Prod.ext (hi ((div_left_inj' v.ne_zero).mp he)) rfl
      avoids := fun p q => misses_hyperbola (hd q.1 p.1) q.2 p.2 }
  have inj (j : J) : Injective (fun x : Kˣ => a j / x.val) := by
    intro x y he
    rw [div_eq_div_iff x.ne_zero y.ne_zero] at he
    exact Units.ext (mul_left_cancel₀ (an j) he.symm)
  simpa only [card_prod, card_units] using S.complete hk (fun j x => a j / x.val)
    (fun j x => div_ne_zero (an j) x.ne_zero) inj
    (fun x _ _ he => ai ((div_left_inj' x.ne_zero).mp he))
    (fun p j x => misses_hyperbola (ad p.1 j) p.2 x)

end TruthMines.Results.PermutationArrays.Contraction
