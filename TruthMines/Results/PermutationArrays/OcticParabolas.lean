module

public import TruthMines.Results.PermutationArrays.Contraction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# Piecewise quadratic rows at length 232

Over the field of order 233 the map x ↦ x^29 partitions the nonzero
inputs into eight classes. The contracted rows use two lists of seven
parabolas, according to the fourth power of the class. Each additional
permutation uses a different coefficient function on the eight classes.
Normalizing by the zero of the affine row reduces the mixed agreement
test to eight cases for each pair of coefficient functions.
-/

@[expose] public section

open Function Fintype

namespace TruthMines.Results.PermutationArrays.Contraction

namespace Octic

private local instance : Fact (Nat.Prime 233) := ⟨by decide +kernel⟩

private abbrev F := ZMod 233

private def roots : Fin 8 → F := ![1, 221, 144, 136, 232, 12, 89, 97]

private theorem classify (x : Fˣ) : ∃ k, x.val ^ 29 = roots k := by
  have h : ∀ t : Fin 233, t ≠ 0 → ∃ k, (t : F) ^ 29 = roots k := by decide +kernel
  exact h x.val x.ne_zero

private def parabolas (sign : F) : Fin 7 → F :=
  if sign = 1 then ![1, 49, 102, 105, 195, 16, 85]
  else ![210, 38, 217, 148, 232, 184, 131]

private def base (s : F) : Fin 7 → F := parabolas (s ^ 4)

private def coeff (j : Fin 9) (s : F) : F :=
  if s = 1 ∨ s = 144 then ![105, 49, 195, 85, 102, 1, 16, 152, 225] j
  else if s = 221 ∨ s = 136 then ![81, 128, 38, 131, 148, 184, 210, 217, 232] j
  else if s = 232 ∨ s = 89 then ![11, 24, 185, 43, 69, 118, 99, 154, 186] j
  else ![43, 209, 44, 24, 185, 11, 186, 47, 79] j

-- For t = x/v the possible incidences only depend on t and the sign of v.
set_option maxHeartbeats 1500000 in
private theorem avoids : ∀ (r : Fin 233) (b : Bool) i j,
    let t : F := r
    let s : F := if b then 1 else -1
    parabolas ((t ^ 29) ^ 4 * s) i * t ^ 2 ≠ parabolas s j * (1 - t) := by
  decide +kernel

private def scheme : Scheme F (Fin 7 × Fˣ) where
  pos := Prod.snd
  value := fun p => base (p.2.val ^ 29) p.1 * p.2.val ^ 2
  nz := by
    rintro ⟨i, v⟩
    have nz : ∀ k j, base (roots k) j ≠ 0 := by decide +kernel
    obtain ⟨k, hk⟩ := classify v
    exact mul_ne_zero (hk.symm ▸ nz k i) (pow_ne_zero 2 v.ne_zero)
  distinct := by
    rintro ⟨i, v⟩ ⟨j, w⟩ (rfl : v = w) he
    have inj : ∀ k i j, base (roots k) i = base (roots k) j → i = j := by decide +kernel
    obtain ⟨k, hk⟩ := classify v
    have eq : base (v.val ^ 29) i = base (v.val ^ 29) j :=
      mul_right_cancel₀ (pow_ne_zero 2 v.ne_zero) he
    rw [hk] at eq
    exact Prod.ext (inj k i j eq) rfl
  avoids := by
    rintro ⟨i, x⟩ ⟨j, v⟩ he
    change base (x.val ^ 29) i * x.val ^ 2 =
      base (v.val ^ 29) j * v.val ^ 2 * (1 - x.val / v.val) at he
    obtain ⟨k, hk⟩ := classify v
    generalize ht : x.val / v.val = t at he
    rw [(div_eq_iff v.ne_zero).mp ht, mul_pow, mul_pow, hk] at he
    have signs : ∀ k, ∃ b : Bool, roots k ^ 4 = if b then 1 else -1 := by decide +kernel
    obtain ⟨b, hb⟩ := signs k
    unfold base at he
    rw [mul_pow, hb] at he
    apply avoids t b i j
    apply mul_right_cancel₀ (pow_ne_zero 2 v.ne_zero)
    linear_combination he

private def twist (b : Bool) (s : F) : F := if b then -s else s

private def extra (p : Bool × Fin 9) (x : Fˣ) : F :=
  coeff p.2 (twist p.1 (x.val ^ 29)) * x.val ^ 2

private theorem coeff_nz (b : Bool) (j : Fin 9) (x : Fˣ) :
    coeff j (twist b (x.val ^ 29)) ≠ 0 := by
  have nz : ∀ b k j, coeff j (twist b (roots k)) ≠ 0 := by decide +kernel
  obtain ⟨k, hk⟩ := classify x
  rw [hk]
  exact nz b k j

private def imageClass (p : Bool × Fin 9) (s : F) : F :=
  coeff p.2 (twist p.1 s) ^ 29 * s ^ 2

private theorem extra_inj (p : Bool × Fin 9) : Injective (extra p) := by
  have inj : ∀ b j k l,
      imageClass (b, j) (roots k) = imageClass (b, j) (roots l) → k = l := by decide +kernel
  have power (x : Fˣ) : extra p x ^ 29 = imageClass p (x.val ^ 29) := by
    rw [extra, imageClass, mul_pow, ← pow_mul, mul_comm 2, pow_mul]
  intro x y he
  have same : x.val ^ 29 = y.val ^ 29 := by
    have h := congrArg (fun z => z ^ 29) he
    obtain ⟨k, hk⟩ := classify x
    obtain ⟨l, hl⟩ := classify y
    rw [power, power, hk, hl] at h
    rw [hk, hl, inj p.1 p.2 k l h]
  rw [extra, extra, same] at he
  have eq := mul_left_cancel₀ (coeff_nz p.1 p.2 y) he
  have hpow (z : F) : z ^ 29 = (z ^ 2) ^ 14 * z := by rw [← pow_mul, ← pow_succ]
  rw [hpow, hpow, eq] at same
  exact Units.ext (mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ y.ne_zero)) same)

private theorem apart (x : Fˣ) : Injective (fun p => extra p x) := by
  have inj : ∀ k b d i j, coeff i (twist b (roots k)) = coeff j (twist d (roots k)) →
      b = d ∧ i = j := by decide +kernel
  rintro ⟨b, i⟩ ⟨d, j⟩ he
  have eq : coeff i (twist b (x.val ^ 29)) = coeff j (twist d (x.val ^ 29)) :=
    mul_right_cancel₀ (pow_ne_zero 2 x.ne_zero) he
  obtain ⟨k, hk⟩ := classify x
  rw [hk] at eq
  exact Prod.ext (inj k b d i j eq).1 (inj k b d i j eq).2

private def hits (s : F) (i : Fin 7) (j : Fin 9) : List F :=
  (List.finRange 233).filter (fun t : F =>
    decide (base s i * (if t = 1 then 1 else 1 - t) = coeff j (t ^ 29 * s) * t ^ 2))

set_option maxHeartbeats 6000000 in
private theorem few : ∀ k i j, (hits (roots k) i j).length ≤ 1 := by decide +kernel

private theorem unique {l : List F} {x y : F} (h : l.length ≤ 1) (hx : x ∈ l) (hy : y ∈ l) :
    x = y := by
  match l with
  | [] => simp at hx
  | [_] => simp at hx hy; exact hx.trans hy.symm
  | _ :: _ :: _ => simp at h

private theorem mixed (p : Fin 7 × Fˣ) (q : Bool × Fin 9) :
    AtMostOne (fun x => (row (scheme.nz p) (scheme.pos p) x).val) (extra q) := by
  obtain ⟨i, v⟩ := p
  obtain ⟨b, j⟩ := q
  obtain ⟨k, hk⟩ := classify v
  have closed : ∀ b k, ∃ l, twist b (roots k) = roots l := by decide +kernel
  obtain ⟨l, hl⟩ := closed b k
  have signs : base (twist b (roots k)) = base (roots k) := by
    cases b <;> simp [base, twist, show ∀ z : F, (-z) ^ 4 = z ^ 4 from fun z => by ring]
  have mem {x : Fˣ} (he : (row (scheme.nz (i, v)) v x).val = extra (b, j) x) :
      x.val / v.val ∈ hits (roots l) i j := by
    rw [row_val] at he
    change base (v.val ^ 29) i * v.val ^ 2 * (if x.val / v.val = 1 then 1 else 1 - x.val / v.val) =
      coeff j (twist b (x.val ^ 29)) * x.val ^ 2 at he
    generalize ht : x.val / v.val = t at he ⊢
    rw [(div_eq_iff v.ne_zero).mp ht, mul_pow, mul_pow, hk] at he
    have mul : twist b (t ^ 29 * roots k) = t ^ 29 * twist b (roots k) := by
      cases b <;> simp [twist]
    rw [mul] at he
    refine List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true ?_⟩
    rw [← hl, signs]
    apply mul_right_cancel₀ (pow_ne_zero 2 v.ne_zero)
    linear_combination he
  intro x y hx hy
  exact Units.ext ((div_left_inj' v.ne_zero).mp (unique (few l i j) (mem hx) (mem hy)))

theorem bound : HasArray 232 1642 := by
  have hk : 3 ≤ card F := by rw [ZMod.card]; decide
  simpa only [card_prod, card_bool, card_fin, card_units, ZMod.card] using
    scheme.augment hk extra (fun p x => mul_ne_zero (coeff_nz p.1 p.2 x) (pow_ne_zero 2 x.ne_zero))
      extra_inj apart mixed

end Octic

end TruthMines.Results.PermutationArrays.Contraction
