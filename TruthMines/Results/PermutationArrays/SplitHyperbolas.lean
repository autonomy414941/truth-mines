module

public import TruthMines.Results.PermutationArrays.Contraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Affine contraction by quadratic character

Use a different list of hyperbolas on each of the two square classes of
nonzero inputs. An intersection with a line forces two expressions to be
squares. The character of either one can therefore rule out the intersection.
-/

@[expose] public section

open Function Fintype

namespace TruthMines.Results.PermutationArrays.Contraction

variable {K I J : Type*} [Field K] [Fintype K] {h : ℕ}

/-- An elementary form of the nonsquare test, including the exclusion of zero. -/
theorem nonsquare_of_pow (hn : 2 * h = card K - 1) (ho : (-1 : K) ≠ 1)
    {d : K} (hd : d ^ h = -1) : ¬ IsSquare d := by
  rintro ⟨z, rfl⟩
  rw [← sq, ← pow_mul, hn] at hd
  by_cases hz : z = 0
  · subst z
    have hc : 1 < card K := Fintype.one_lt_card
    rw [zero_pow (by omega : card K - 1 ≠ 0)] at hd
    exact neg_ne_zero.mpr one_ne_zero hd.symm
  · exact ho (hd.symm.trans (FiniteField.pow_card_sub_one_eq_one z hz))

private theorem sign_cases (hn : 2 * h = card K - 1) (x : Kˣ) :
    x.val ^ h = 1 ∨ x.val ^ h = -1 := by
  apply sq_eq_one_iff.mp
  rw [← pow_mul, mul_comm h, hn, FiniteField.pow_card_sub_one_eq_one _ x.ne_zero]

/-- Multiplication by g exchanges the two square classes. -/
private theorem half_card [DecidableEq K] (hn : 2 * h = card K - 1)
    (ho : (-1 : K) ≠ 1) (g : Kˣ) (hg : g.val ^ h = -1)
    (s : K) (hs : s = 1 ∨ s = -1) : card {x : Kˣ // x.val ^ h = s} = h := by
  let P (x : Kˣ) := x.val ^ h = s
  have eq (x : Kˣ) : P x ↔ ¬ P (Equiv.mulLeft g x) := by
    change x.val ^ h = s ↔ ¬ (g * x).val ^ h = s
    rw [Units.val_mul, mul_pow, hg, neg_one_mul]
    rcases sign_cases hn x with e | e <;> rcases hs with rfl | rfl <;>
      simp [e, ho, Ne.symm ho]
  have hc : card {x // P x} = card {x // ¬P x} :=
    card_congr (Equiv.subtypeEquiv (Equiv.mulLeft g) eq)
  rw [card_subtype_compl, card_units] at hc
  change card {x // P x} = h
  omega

/-- Here s is the character of the line's intercept v, and t is the
character of the input x on the candidate hyperbola. -/
abbrev Blocks (h : ℕ) (s t c a : K) : Prop :=
  t * (c * (c + 2 * a)) ^ h = -s ∨ t * (c * (c + 2 * -a)) ^ h = -s

private theorem misses_signed (hn : 2 * h = card K - 1) (ho : (-1 : K) ≠ 1)
    {c a : K} {v x : Kˣ} (hd : Blocks h (v.val ^ h) (x.val ^ h) c a) :
    a ^ 2 / x.val ≠ line (c ^ 2 / v.val) v x := by
  intro he
  let r := x.val / v.val
  have hr : a ^ 2 = c ^ 2 * r * (1 - r) := by
    rw [line, div_eq_iff x.ne_zero] at he
    rw [he]
    unfold r
    have hv := v.ne_zero
    field_simp
  have bad (b : K) (hb : b ^ 2 = a ^ 2)
      (test : x.val ^ h * (c * (c + 2 * b)) ^ h = -(v.val ^ h)) : False := by
    have hp : (r * (c * (c + 2 * b))) ^ h = -1 := by
      unfold r
      rw [mul_pow, div_pow, div_mul_eq_mul_div, test, neg_div, div_self (pow_ne_zero h v.ne_zero)]
    apply nonsquare_of_pow hn ho hp
    refine ⟨c * r + b, ?_⟩
    calc
      _ = c ^ 2 * r ^ 2 + 2 * c * r * b + c ^ 2 * r * (1 - r) := by ring
      _ = _ := by rw [← hr, ← hb]; ring
  exact hd.elim (bad a rfl) (bad (-a) (neg_sq a))

/-- Each signed coefficient contributes half a block. For each additional row
use one square coefficient on each of the two input classes. The square
coefficients ensure that a row maps each class into itself. This leaves
room for every linear map of nonsquare slope, adding another half block. -/
theorem split_hyperbola_bound [Fintype I] [Fintype J]
    (hk : 3 ≤ card K) (hn : 2 * h = card K - 1) (ho : (-1 : K) ≠ 1)
    (g : K) (hg : g ^ h = -1)
    (s c : I → K) (hs : ∀ i, s i = 1 ∨ s i = -1) (hc : ∀ i, c i ≠ 0)
    (hi : ∀ i j, s i = s j → c i ^ 2 = c j ^ 2 → i = j)
    (hd : ∀ i j, Blocks h (s i) (s j) (c i) (c j))
    (a : Bool → J → K) (ha : ∀ b j, a b j ≠ 0)
    (ai : ∀ b j k, a b j ^ 2 = a b k ^ 2 → j = k)
    (ad : ∀ i b j, Blocks h (s i) (if b then 1 else -1) (c i) (a b j)) :
    HasArray (card K - 1) (card I * h + (card J + h)) := by
  classical
  have gn : g ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : h ≠ 0)] at hg
    exact neg_ne_zero.mpr one_ne_zero hg.symm
  let T (i : I) := {v : Kˣ // v.val ^ h = s i}
  have size : card (Σ i, T i) = card I * h := by
    have ht (i : I) : card (T i) = h :=
      half_card hn ho (Units.mk0 g gn) hg (s i) (hs i)
    simp only [card_sigma, ht, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let S : Scheme K (Σ i, T i) :=
    { pos := fun p => p.2.val
      value := fun p => c p.1 ^ 2 / p.2.val.val
      nz := fun p => div_ne_zero (pow_ne_zero 2 (hc p.1)) p.2.val.ne_zero
      distinct := by
        rintro ⟨i, ⟨v, hv⟩⟩ ⟨j, ⟨w, hw⟩⟩ (rfl : v = w) he
        have eq := hi i j (hv.symm.trans hw) ((div_left_inj' v.ne_zero).mp he)
        subst j
        rfl
      avoids := by
        rintro ⟨i, ⟨v, hv⟩⟩ ⟨j, ⟨w, hw⟩⟩
        exact misses_signed hn ho (v := w) (x := v) (c := c j) (a := c i)
          (by rw [hw, hv]; exact hd j i) }
  let sign (x : Kˣ) := decide (x.val ^ h = 1)
  let f (j : J) (x : Kˣ) := a (sign x) j ^ 2 / x.val
  have inj (j : J) : Injective (f j) := by
    intro x y he
    have pow (z : Kˣ) : (f j z) ^ h = 1 / z.val ^ h := by
      unfold f
      rw [div_pow, ← pow_mul, hn, FiniteField.pow_card_sub_one_eq_one _ (ha _ _)]
    have eq := congrArg (fun z => z ^ h) he
    rw [pow, pow, one_div, one_div, inv_inj] at eq
    have es : sign x = sign y := by simp only [sign, eq]
    unfold f at he
    rw [es, div_eq_div_iff x.ne_zero y.ne_zero] at he
    exact Units.ext (mul_left_cancel₀ (pow_ne_zero 2 (ha _ _)) he.symm)
  have miss (p : Σ i, T i) (j : J) (x : Kˣ) :
      f j x ≠ line (S.value p) (S.pos p) x := by
    obtain ⟨i, ⟨v, hv⟩⟩ := p
    apply misses_signed hn ho (v := v) (x := x) (c := c i) (a := a (sign x) j)
    have ex : (if sign x then (1 : K) else -1) = x.val ^ h := by
      rcases sign_cases hn x with he | he <;> simp [sign, he, ho]
    rw [hv, ← ex]
    exact ad i _ j
  let M := {m : Kˣ // m.val ^ h = -1}
  have count : card M = h := half_card hn ho (Units.mk0 g gn) hg _ (.inr rfl)
  let linear (m : M) (x : Kˣ) := m.val.val * x.val
  have off (m : M) (x : Kˣ) (z : K) : z ^ 2 / x.val ≠ linear m x := by
    intro he
    apply nonsquare_of_pow hn ho m.property
    refine ⟨z / x.val, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 x.ne_zero), sq, ← mul_assoc]
    exact ((div_eq_iff x.ne_zero).mp he).symm
  have bound : HasArray (card K - 1) (card (Σ i, T i) + card (J ⊕ M)) := by
    refine S.augment hk (Sum.elim f linear) ?_ ?_ ?_ ?_
    · rintro (j | m) x
      · exact div_ne_zero (pow_ne_zero 2 (ha _ _)) x.ne_zero
      · exact mul_ne_zero m.val.ne_zero x.ne_zero
    · rintro (j | m)
      · exact inj j
      · exact fun _ _ he => Units.ext (mul_left_cancel₀ m.val.ne_zero he)
    · rintro x (j | m) (k | r) he
      · exact congrArg Sum.inl (ai (sign x) j k ((div_left_inj' x.ne_zero).mp he))
      · exact (off r x (a (sign x) j) he).elim
      · exact (off m x (a (sign x) k) he.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (Units.ext (mul_right_cancel₀ x.ne_zero he)))
    · rintro p (j | m)
      · exact S.mixed_miss p (f j) (miss p j)
      · exact S.mixed_linear p m.val.val (linear m) (off m p.2.val (c p.1)) (fun _ _ => rfl)
  rwa [card_sum, size, count] at bound

end TruthMines.Results.PermutationArrays.Contraction
