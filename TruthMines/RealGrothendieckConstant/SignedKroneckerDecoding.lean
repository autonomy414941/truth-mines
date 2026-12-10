import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.RealGrothendieckConstant.SignedKroneckerEngine

/-!
# Soundness of Balanced Signed Kronecker Decoding and Skip-Zero Hadamard Trees

Formal proofs connecting the pure-kernel bitwise operations in `SignedKroneckerEngine.lean`
to exact integer polynomial arithmetic:
1. `signedDecodePow2_eq`: balanced signed carry-propagated base-`2^w` decoding recovers
   `coeffs : List Int` with exact equality from any `z : Nat` congruent modulo `(2^w)^L`
   to `evalRadixInt (2^w) coeffs` whenever every coefficient satisfies `|c| < 2^(w - 1)`.
2. `hadamardSignedQuadTree_sound`, `toTwosMod_sub_dvd`, and `accVecMod_sub_dvd`:
   exact soundness of skip-zero quad-tree Hadamard evaluation and modular accumulation.
3. `intPolyL1_quartic_even_odd_le`: submultiplicative `ℓ¹` polynomial bound proving
   `‖4 A D (A² + X D²)‖₁ + ‖(A² + X D²)² + 4 X A² D²‖₁ ≤ (‖A‖₁ + ‖D‖₁)⁴`.
-/

open scoped BigOperators

namespace TruthMines.RealGrothendieckConstant

/-! ## 1. Balanced Signed Carry-Propagated Radix-`2^w` Decoding -/

lemma nat_and_two_pow_sub_one (z K : ℕ) :
    z &&& (2 ^ K - 1) = z % 2 ^ K :=
  Nat.and_two_pow_sub_one_eq_mod z K

lemma nat_shiftRight_eq_div_pow (z K : ℕ) :
    z >>> K = z / 2 ^ K :=
  Nat.shiftRight_eq_div_pow z K

lemma signedStepPow2_decomp (w : ℕ) (z : ℕ) :
    (z : ℤ) =
      (signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) z).1 +
        ((2 ^ w : ℕ) : ℤ) *
          ((signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) z).2 : ℤ) := by
  unfold signedStepPow2
  dsimp only
  rw [nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
  have hdiv : 2 ^ w * (z / 2 ^ w) + z % 2 ^ w = z := Nat.div_add_mod z (2 ^ w)
  have hdiv_z : ((2 ^ w : ℕ) : ℤ) * ((z / 2 ^ w : ℕ) : ℤ) + ((z % 2 ^ w : ℕ) : ℤ) = (z : ℤ) := by
    exact_mod_cast hdiv
  split_ifs
  · dsimp only; linarith
  · dsimp only; push_cast; linarith

lemma signedStepPow2_bounds {w : ℕ} (hw : 0 < w) (z : ℕ) :
    -(((2 ^ (w - 1) : ℕ) : ℤ)) ≤
        (signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) z).1 ∧
      (signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) z).1 <
        ((2 ^ (w - 1) : ℕ) : ℤ) := by
  unfold signedStepPow2
  dsimp only
  rw [nat_and_two_pow_sub_one]
  have htwo : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ m =>
        simp only [Nat.succ_sub_one, pow_succ]
        ring
  have hmod_lt : z % 2 ^ w < 2 ^ w := Nat.mod_lt z (by positivity)
  have htwo_z : ((2 ^ w : ℕ) : ℤ) = 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by
    exact_mod_cast htwo
  split_ifs with hlt
  · dsimp only
    have hlt_z : ((z % 2 ^ w : ℕ) : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast hlt
    have hnn_z : (0 : ℤ) ≤ ((z % 2 ^ w : ℕ) : ℤ) := Nat.cast_nonneg _
    have hhalf_pos : (0 : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) := by positivity
    constructor <;> linarith
  · dsimp only
    have hge : 2 ^ (w - 1) ≤ z % 2 ^ w := Nat.le_of_not_lt hlt
    have hge_z : ((2 ^ (w - 1) : ℕ) : ℤ) ≤ ((z % 2 ^ w : ℕ) : ℤ) := by exact_mod_cast hge
    have hmod_z : ((z % 2 ^ w : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast hmod_lt
    have hhalf_pos : (0 : ℤ) < ((2 ^ (w - 1) : ℕ) : ℤ) := by positivity
    constructor <;> linarith

private lemma int_eq_zero_of_dvd_of_abs_lt {B x : ℤ} (hB : 0 < B) (hdvd : B ∣ x)
    (hlo : -B < x) (hhi : x < B) : x = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have h1 : B * (-1) < B * k := by linarith
  have h2 : B * k < B * 1 := by linarith
  have hk_gt : (-1 : ℤ) < k := lt_of_mul_lt_mul_left h1 (le_of_lt hB)
  have hk_lt : k < 1 := lt_of_mul_lt_mul_left h2 (le_of_lt hB)
  have hk0 : k = 0 := by omega
  simp [hk0]

/-- **Exact Balanced Signed Radix-`2^w` Decoding Theorem**:
If every coefficient `c ∈ coeffs` satisfies `|c| < 2^(w - 1)` and `z` is congruent modulo
`(2^w)^(coeffs.length)` to `evalRadixInt (2^w) coeffs`, then `signedDecodePow2` recovers
`coeffs` with exact equality. -/
theorem signedDecodePow2_eq {w : ℕ} (hw : 0 < w) :
    ∀ (coeffs : List ℤ) (z : ℕ),
      (∀ c ∈ coeffs, |c| < ((2 ^ (w - 1) : ℕ) : ℤ)) →
      ((((2 ^ w : ℕ) : ℤ) ^ coeffs.length) ∣
        ((z : ℤ) - evalRadixInt ((2 ^ w : ℕ) : ℤ) coeffs)) →
      signedDecodePow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) coeffs.length z = coeffs
  | [], _, _, _ => rfl
  | c :: cs, z, hbd, hdvd => by
      simp only [List.length_cons, signedDecodePow2, evalRadixInt] at hdvd ⊢
      set step := signedStepPow2 w (2 ^ w - 1) (2 ^ (w - 1)) ((2 ^ w : ℕ) : ℤ) z
      set B : ℤ := ((2 ^ w : ℕ) : ℤ)
      set H : ℤ := ((2 ^ (w - 1) : ℕ) : ℤ)
      have hB_eq : B = 2 * H := by
        have htwo : 2 ^ w = 2 * 2 ^ (w - 1) := by
          cases w with
          | zero => omega
          | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
        dsimp [B, H]; exact_mod_cast htwo
      have hH_pos : 0 < H := by dsimp [H]; positivity
      have hB_pos : 0 < B := by linarith
      have hdecomp : (z : ℤ) = step.1 + B * (step.2 : ℤ) := signedStepPow2_decomp w z
      have hstep_bd : -H ≤ step.1 ∧ step.1 < H := signedStepPow2_bounds hw z
      have hc_bd : |c| < H := hbd c List.mem_cons_self
      have hc_lo : -H < c := (abs_lt.mp hc_bd).1
      have hc_hi : c < H := (abs_lt.mp hc_bd).2
      have hpow : B ^ (cs.length + 1) = B * B ^ cs.length := by rw [pow_succ']
      rw [hpow, hdecomp] at hdvd
      have hB_dvd_all : B ∣ (step.1 + B * (step.2 : ℤ) - (c + B * evalRadixInt B cs)) :=
        dvd_trans (dvd_mul_right B (B ^ cs.length)) hdvd
      have hrew : step.1 + B * (step.2 : ℤ) - (c + B * evalRadixInt B cs) =
          (step.1 - c) + B * ((step.2 : ℤ) - evalRadixInt B cs) := by ring
      rw [hrew] at hB_dvd_all
      have hB_dvd_diff : B ∣ (step.1 - c) :=
        (Int.dvd_add_left (dvd_mul_right B _)).mp hB_dvd_all
      have hdiff_eq : step.1 - c = 0 :=
        int_eq_zero_of_dvd_of_abs_lt hB_pos hB_dvd_diff (by linarith) (by linarith)
      have hd_eq : step.1 = c := sub_eq_zero.mp hdiff_eq
      rw [hrew, hd_eq, sub_self, zero_add] at hdvd
      have htail_dvd : B ^ cs.length ∣ ((step.2 : ℤ) - evalRadixInt B cs) :=
        (mul_dvd_mul_iff_left (ne_of_gt hB_pos)).mp hdvd
      have hcs_bd : ∀ x ∈ cs, |x| < H := fun x hx => hbd x (List.mem_cons_of_mem c hx)
      rw [hd_eq, signedDecodePow2_eq hw cs step.2 hcs_bd htail_dvd]

lemma evalRadixInt_eq_sum_getD (base : ℤ) :
    ∀ (coeffs : List ℤ),
      evalRadixInt base coeffs =
        ∑ i ∈ Finset.range coeffs.length, coeffs.getD i 0 * base ^ i
  | [] => by simp [evalRadixInt]
  | c :: cs => by
      rw [List.length_cons, Finset.sum_range_succ', pow_zero, mul_one]
      simp only [evalRadixInt, List.getD_cons_zero, List.getD_cons_succ]
      rw [evalRadixInt_eq_sum_getD base cs, Finset.mul_sum]
      have hterm : ∀ x ∈ Finset.range cs.length,
          base * (cs.getD x 0 * base ^ x) = cs.getD x 0 * base ^ (x + 1) := by
        intro x _; rw [pow_succ]; ring
      rw [Finset.sum_congr rfl hterm]
      ring

/-! ## 2. Unconditional Modular Two's-Complement & Quad-Tree Hadamard Soundness -/

private lemma nat_mod_sub_cast_dvd (M x : ℕ) :
    ((M : ℤ)) ∣ (((x % M : ℕ) : ℤ) - (x : ℤ)) := by
  have hdiv : M * (x / M) + x % M = x := Nat.div_add_mod x M
  refine ⟨-((x / M : ℕ) : ℤ), ?_⟩
  have hz : (M : ℤ) * ((x / M : ℕ) : ℤ) + ((x % M : ℕ) : ℤ) = (x : ℤ) := by
    exact_mod_cast hdiv
  linarith

lemma toTwosMod_sub_dvd {K : ℕ} (pn : ℕ × ℕ) :
    (((2 ^ K : ℕ) : ℤ)) ∣
      ((toTwosMod (2 ^ K) (2 ^ K - 1) pn : ℤ) - ((pn.1 : ℤ) - (pn.2 : ℤ))) := by
  unfold toTwosMod
  set M : ℕ := 2 ^ K
  have hM_pos : 0 < M := by positivity
  rw [nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
  set r2 : ℕ := pn.2 % M
  have hr2_le : r2 ≤ M := le_of_lt (Nat.mod_lt pn.2 hM_pos)
  have hcast_sub : ((pn.1 + (M - r2) : ℕ) : ℤ) = (pn.1 : ℤ) + ((M : ℤ) - (r2 : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_sub hr2_le]
  have hmod1 : (M : ℤ) ∣ ((((pn.1 + (M - r2)) % M : ℕ) : ℤ) - ((pn.1 + (M - r2) : ℕ) : ℤ)) :=
    nat_mod_sub_cast_dvd M (pn.1 + (M - r2))
  have hmod2 : (M : ℤ) ∣ ((pn.2 : ℤ) - (r2 : ℤ)) := by
    have h := dvd_neg.mpr (nat_mod_sub_cast_dvd M pn.2)
    have heq : -(((pn.2 % M : ℕ) : ℤ) - (pn.2 : ℤ)) = (pn.2 : ℤ) - (r2 : ℤ) := by
      dsimp [r2]; ring
    rwa [heq] at h
  have hcomb : (((pn.1 + (M - r2)) % M : ℕ) : ℤ) - ((pn.1 : ℤ) - (pn.2 : ℤ)) =
      ((((pn.1 + (M - r2)) % M : ℕ) : ℤ) - ((pn.1 + (M - r2) : ℕ) : ℤ)) +
        (M : ℤ) + ((pn.2 : ℤ) - (r2 : ℤ)) := by
    rw [hcast_sub]; ring
  rw [hcomb]
  exact dvd_add (dvd_add hmod1 (dvd_refl (M : ℤ))) hmod2

lemma accVecMod_sub_dvd {K : ℕ} (mVal : ℕ) :
    ∀ (vs : List (Bool × ℕ)) (accs : List ℕ) (idx : ℕ),
      idx < vs.length → idx < accs.length →
      (((2 ^ K : ℕ) : ℤ)) ∣
        (((accVecMod (2 ^ K) (2 ^ K - 1) mVal vs accs).getD idx 0 : ℤ) -
          ((accs.getD idx 0 : ℤ) +
            evalSignedLit (vs.getD idx (false, 0)).1 (vs.getD idx (false, 0)).2 * (mVal : ℤ)))
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | (s, v) :: vs, acc :: accs, 0, _, _ => by
      set M : ℕ := 2 ^ K
      have hM_pos : 0 < M := by positivity
      cases s with
      | false =>
          simp only [accVecMod, List.getD_cons_zero, evalSignedLit]
          rw [nat_and_two_pow_sub_one]
          have h := nat_mod_sub_cast_dvd M (acc + v * mVal)
          have hcast : ((acc + v * mVal : ℕ) : ℤ) = (acc : ℤ) + (v : ℤ) * (mVal : ℤ) := by
            push_cast; ring
          rwa [hcast] at h
      | true =>
          simp only [accVecMod, List.getD_cons_zero, evalSignedLit]
          have h := toTwosMod_sub_dvd (K := K) (acc, v * mVal)
          unfold toTwosMod at h
          have hcast : ((acc : ℤ) - ((v * mVal : ℕ) : ℤ)) =
              (acc : ℤ) + -(v : ℤ) * (mVal : ℤ) := by
            push_cast; ring
          rwa [hcast] at h
  | (s, v) :: vs, acc :: accs, idx + 1, hv, ha => by
      have hv' : idx < vs.length := Nat.lt_of_succ_lt_succ hv
      have ha' : idx < accs.length := Nat.lt_of_succ_lt_succ ha
      cases s <;>
        simpa [accVecMod, List.getD_cons_succ] using accVecMod_sub_dvd mVal vs accs idx hv' ha'

/-- Structural well-formedness of a depth-`d` `SignedQuadTree` at limb width `w`. -/
def WellFormedQuadTree (w : ℕ) : ℕ → SignedQuadTree → Prop
  | 0, .zero => True
  | 0, .quad _ _ _ _ _ _ _ _ => True
  | 0, .node _ _ _ => False
  | _ + 1, .zero => True
  | _ + 1, .quad _ _ _ _ _ _ _ _ => False
  | d + 1, .node sh lo hi =>
      sh = (4 * (1 <<< d)) * w ∧ WellFormedQuadTree w d lo ∧ WellFormedQuadTree w d hi

private lemma single_limb_step (s u : Bool) (a b sh p q : ℕ) :
    (((if s == u then p + ((a * b) <<< sh) else p : ℕ) : ℤ) -
      ((if s == u then q else q + ((a * b) <<< sh) : ℕ) : ℤ)) =
      ((p : ℤ) - (q : ℤ)) +
        (evalSignedLit s a * evalSignedLit u b) * ((2 ^ sh : ℕ) : ℤ) := by
  rw [Nat.shiftLeft_eq]
  cases s <;> cases u <;> simp [evalSignedLit] <;> ring

lemma hadamardSignedQuadTree_sound (w : ℕ) :
    ∀ (d : ℕ) (t1 t2 : SignedQuadTree),
      WellFormedQuadTree w d t1 →
      WellFormedQuadTree w d t2 →
      (((hadamardSignedQuadTree w (2 * w) (3 * w) t1 t2).1 : ℤ) -
        ((hadamardSignedQuadTree w (2 * w) (3 * w) t1 t2).2 : ℤ)) =
        ∑ i ∈ Finset.range (4 * 2 ^ d),
          (quadTreeCoeff d t1 i * quadTreeCoeff d t2 i) * ((2 ^ w : ℕ) : ℤ) ^ i
  | 0, t1, t2, h1, h2 => by
      have hr4 : Finset.range (4 * 2 ^ 0) = {0, 1, 2, 3} := by decide
      rw [hr4]
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
        Finset.sum_singleton]
      cases t1 with
      | zero =>
          simp [hadamardSignedQuadTree, quadTreeCoeff]
      | node _ _ _ => cases h1
      | quad s0 a0 s1 a1 s2 a2 s3 a3 =>
          cases t2 with
          | zero =>
              simp [hadamardSignedQuadTree, quadTreeCoeff]
          | node _ _ _ => cases h2
          | quad u0 b0 u1 b1 u2 b2 u3 b3 =>
              simp only [hadamardSignedQuadTree, quadTreeCoeff]
              have h0 := single_limb_step s0 u0 a0 b0 0 0 0
              simp only [Nat.shiftLeft_zero, zero_add, pow_zero, Nat.cast_one, mul_one,
                sub_self] at h0
              rw [single_limb_step s3 u3 a3 b3 (3 * w),
                  single_limb_step s2 u2 a2 b2 (2 * w),
                  single_limb_step s1 u1 a1 b1 w, h0]
              have hw2 : ((2 ^ (2 * w) : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) ^ 2 := by
                push_cast; rw [← pow_mul]; ring
              have hw3 : ((2 ^ (3 * w) : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) ^ 3 := by
                push_cast; rw [← pow_mul]; ring
              simp only [ ↓reduceIte, (by decide : (1 == (0 : ℕ)) = false),
                (by decide : (2 == (0 : ℕ)) = false), (by decide : (2 == (1 : ℕ)) = false),
                (by decide : (3 == (0 : ℕ)) = false), (by decide : (3 == (1 : ℕ)) = false),
                (by decide : (3 == (2 : ℕ)) = false),
                (by decide : ((0 : ℕ) == 0) = true), (by decide : ((1 : ℕ) == 1) = true),
                (by decide : ((2 : ℕ) == 2) = true), (by decide : ((3 : ℕ) == 3) = true),
                Bool.false_eq_true, pow_zero, pow_one, hw2, hw3 ]
              ring
  | d + 1, t1, t2, h1, h2 => by
      have hsh_eq : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      cases t1 with
      | zero =>
          rw [Finset.sum_eq_zero (fun i _ => by simp [quadTreeCoeff])]
          simp [hadamardSignedQuadTree]
      | quad _ _ _ _ _ _ _ _ => cases h1
      | node sh1 lo1 hi1 =>
          rcases h1 with ⟨rfl, hlo1, hhi1⟩
          cases t2 with
          | zero =>
              rw [Finset.sum_eq_zero (fun i _ => by simp [quadTreeCoeff])]
              simp [hadamardSignedQuadTree]
          | quad _ _ _ _ _ _ _ _ => cases h2
          | node sh2 lo2 hi2 =>
              rcases h2 with ⟨rfl, hlo2, hhi2⟩
              simp only [hadamardSignedQuadTree]
              set rlo := hadamardSignedQuadTree w (2 * w) (3 * w) lo1 lo2
              set rhi := hadamardSignedQuadTree w (2 * w) (3 * w) hi1 hi2
              have ih_lo := hadamardSignedQuadTree_sound w d lo1 lo2 hlo1 hlo2
              have ih_hi := hadamardSignedQuadTree_sound w d hi1 hi2 hhi1 hhi2
              have hp_eq : ((if rhi.1 == 0 then rlo.1 else rlo.1 + (rhi.1 <<< (4 * (1 <<< d) * w)) : ℕ) : ℤ) =
                  (rlo.1 : ℤ) + (rhi.1 : ℤ) * ((2 ^ (4 * 2 ^ d * w) : ℕ) : ℤ) := by
                by_cases h0 : rhi.1 = 0
                · simp [h0]
                · have hb : (rhi.1 == 0) = false := beq_false_of_ne h0
                  simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_eq, hsh_eq]
                  push_cast; ring
              have hn_eq : ((if rhi.2 == 0 then rlo.2 else rlo.2 + (rhi.2 <<< (4 * (1 <<< d) * w)) : ℕ) : ℤ) =
                  (rlo.2 : ℤ) + (rhi.2 : ℤ) * ((2 ^ (4 * 2 ^ d * w) : ℕ) : ℤ) := by
                by_cases h0 : rhi.2 = 0
                · simp [h0]
                · have hb : (rhi.2 == 0) = false := beq_false_of_ne h0
                  simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_eq, hsh_eq]
                  push_cast; ring
              rw [hp_eq, hn_eq]
              have hsplit_len : 4 * 2 ^ (d + 1) = 4 * 2 ^ d + 4 * 2 ^ d := by
                rw [pow_succ]; ring
              rw [hsplit_len, Finset.sum_range_add]
              have hlo_sum : ∑ x ∈ Finset.range (4 * 2 ^ d),
                  (quadTreeCoeff (d + 1) (.node (4 * (1 <<< d) * w) lo1 hi1) x *
                    quadTreeCoeff (d + 1) (.node (4 * (1 <<< d) * w) lo2 hi2) x) *
                      ((2 ^ w : ℕ) : ℤ) ^ x =
                  ∑ x ∈ Finset.range (4 * 2 ^ d),
                    (quadTreeCoeff d lo1 x * quadTreeCoeff d lo2 x) * ((2 ^ w : ℕ) : ℤ) ^ x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hlt : x < 4 * (1 <<< d) := by rw [hsh_eq]; exact Finset.mem_range.mp hx
                simp [quadTreeCoeff, hlt]
              have hhi_sum : ∑ x ∈ Finset.range (4 * 2 ^ d),
                  (quadTreeCoeff (d + 1) (.node (4 * (1 <<< d) * w) lo1 hi1) (4 * 2 ^ d + x) *
                    quadTreeCoeff (d + 1) (.node (4 * (1 <<< d) * w) lo2 hi2) (4 * 2 ^ d + x)) *
                      ((2 ^ w : ℕ) : ℤ) ^ (4 * 2 ^ d + x) =
                  (∑ x ∈ Finset.range (4 * 2 ^ d),
                    (quadTreeCoeff d hi1 x * quadTreeCoeff d hi2 x) * ((2 ^ w : ℕ) : ℤ) ^ x) *
                      ((2 ^ (4 * 2 ^ d * w) : ℕ) : ℤ) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hnlt : ¬(4 * 2 ^ d + x < 4 * (1 <<< d)) := by rw [hsh_eq]; omega
                have hsub : 4 * 2 ^ d + x - 4 * (1 <<< d) = x := by rw [hsh_eq]; omega
                simp only [quadTreeCoeff, hnlt, ↓reduceIte, hsub]
                have hpow_add : ((2 ^ w : ℕ) : ℤ) ^ (4 * 2 ^ d + x) =
                    ((2 ^ w : ℕ) : ℤ) ^ x * ((2 ^ (4 * 2 ^ d * w) : ℕ) : ℤ) := by
                  rw [pow_add]
                  have hpm : ((2 ^ (4 * 2 ^ d * w) : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) ^ (4 * 2 ^ d) := by
                    push_cast; rw [← pow_mul]; ring
                  rw [hpm]; ring
                rw [hpow_add]; ring
              rw [hlo_sum, hhi_sum, ← ih_lo, ← ih_hi]
              ring

/-! ## 3. Submultiplicative Integer Polynomial `ℓ¹` Norm & Quartic Bound -/

/-- `ℓ¹` norm of an integer polynomial `∑_{i ∈ P.support} |P.coeff i|`. -/
def intPolyL1 (P : Polynomial ℤ) : ℤ :=
  ∑ i ∈ P.support, |P.coeff i|

lemma intPolyL1_nonneg (P : Polynomial ℤ) : 0 ≤ intPolyL1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_coeff_le_intPolyL1 (P : Polynomial ℤ) (i : ℕ) :
    |P.coeff i| ≤ intPolyL1 P := by
  unfold intPolyL1
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun j => |P.coeff j|) (fun j _ => abs_nonneg (P.coeff j)) hi
  · rw [Polynomial.notMem_support_iff.mp hi, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma intPolyL1_sum_of_subset (P : Polynomial ℤ) {S : Finset ℕ} (hS : P.support ⊆ S) :
    intPolyL1 P = ∑ i ∈ S, |P.coeff i| := by
  unfold intPolyL1
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

lemma intPolyL1_add_le (P Q : Polynomial ℤ) :
    intPolyL1 (P + Q) ≤ intPolyL1 P + intPolyL1 Q := by
  let S := P.support ∪ Q.support
  have hPQ : (P + Q).support ⊆ S := Polynomial.support_add
  rw [intPolyL1_sum_of_subset (P + Q) hPQ,
    intPolyL1_sum_of_subset P Finset.subset_union_left,
    intPolyL1_sum_of_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

lemma intPolyL1_X_mul_le (P : Polynomial ℤ) :
    intPolyL1 (Polynomial.X * P) ≤ intPolyL1 P := by
  let S := P.support.image (· + 1)
  have hsub : (Polynomial.X * P).support ⊆ S := by
    intro k hk
    have hne := Polynomial.mem_support_iff.mp hk
    cases k with
    | zero =>
        rw [mul_comm, Polynomial.coeff_mul_X_zero] at hne
        exact False.elim (hne rfl)
    | succ m =>
        rw [mul_comm, Polynomial.coeff_mul_X] at hne
        exact Finset.mem_image.mpr ⟨m, Polynomial.mem_support_iff.mpr hne, rfl⟩
  rw [intPolyL1_sum_of_subset (Polynomial.X * P) hsub]
  rw [Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
  have heq : ∑ x ∈ P.support, |(Polynomial.X * P).coeff (x + 1)| = intPolyL1 P := by
    unfold intPolyL1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, Polynomial.coeff_mul_X]
  linarith

lemma intPolyL1_C_mul (c : ℤ) (P : Polynomial ℤ) :
    intPolyL1 (Polynomial.C c * P) ≤ |c| * intPolyL1 P := by
  have hsub : (Polynomial.C c * P).support ⊆ P.support := by
    intro k hk
    have hne := Polynomial.mem_support_iff.mp hk
    rw [Polynomial.coeff_C_mul] at hne
    exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [intPolyL1_sum_of_subset (Polynomial.C c * P) hsub]
  unfold intPolyL1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_C_mul, abs_mul]

lemma intPolyL1_mul_le (P Q : Polynomial ℤ) :
    intPolyL1 (P * Q) ≤ intPolyL1 P * intPolyL1 Q := by
  let S := (P.support ×ˢ Q.support).image fun ij => ij.1 + ij.2
  have hsub : (P * Q).support ⊆ S := by
    intro k hk
    have hne := Polynomial.mem_support_iff.mp hk
    rw [Polynomial.coeff_mul] at hne
    obtain ⟨ij, hij_anti, hij_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine Finset.mem_image.mpr ⟨ij, Finset.mem_product.mpr ⟨?_, ?_⟩,
      Finset.mem_antidiagonal.mp hij_anti⟩
    · exact Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hij_ne)
    · exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hij_ne)
  rw [intPolyL1_sum_of_subset (P * Q) hsub]
  calc ∑ k ∈ S, |(P * Q).coeff k|
      ≤ ∑ k ∈ S, ∑ ij ∈ (P.support ×ˢ Q.support).filter (fun ij => ij.1 + ij.2 = k),
          |P.coeff ij.1| * |Q.coeff ij.2| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Polynomial.coeff_mul]
        have hsum_eq : ∑ ij ∈ Finset.antidiagonal k, P.coeff ij.1 * Q.coeff ij.2 =
            ∑ ij ∈ (P.support ×ˢ Q.support).filter (fun ij => ij.1 + ij.2 = k),
              P.coeff ij.1 * Q.coeff ij.2 := by
          symm
          refine Finset.sum_subset ?_ fun ij hij hnot => ?_
          · intro ij hij
            exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2
          · have hsum_k := Finset.mem_antidiagonal.mp hij
            by_cases h1 : P.coeff ij.1 = 0
            · simp [h1]
            · by_cases h2 : Q.coeff ij.2 = 0
              · simp [h2]
              · exfalso; apply hnot
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Polynomial.mem_support_iff.mpr h1, Polynomial.mem_support_iff.mpr h2⟩, hsum_k⟩
        rw [hsum_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun ij _ => by rw [abs_mul]
    _ = ∑ ij ∈ P.support ×ˢ Q.support, |P.coeff ij.1| * |Q.coeff ij.2| := by
        exact Finset.sum_fiberwise_of_maps_to
          (fun ij hij => Finset.mem_image_of_mem _ hij) _
    _ = intPolyL1 P * intPolyL1 Q := by
        unfold intPolyL1
        rw [Finset.sum_mul_sum, ← Finset.sum_product']

/-- **Quartic Even/Odd `ℓ¹` Domination Bound**:
For any integer polynomials `A, D : ℤ[X]`, the positive even-channel quartic
`4 A D (A² + X D²)` and odd-channel quartic `(A² + X D²)² + 4 X A² D²` have combined
`ℓ¹` coefficient sum at most `(‖A‖₁ + ‖D‖₁)⁴`. -/
theorem intPolyL1_quartic_even_odd_le (A D : Polynomial ℤ) :
    intPolyL1 (Polynomial.C 4 * (A * (D * (A * A + Polynomial.X * (D * D))))) +
      intPolyL1 ((A * A + Polynomial.X * (D * D)) * (A * A + Polynomial.X * (D * D)) +
        Polynomial.C 4 * (Polynomial.X * ((A * A) * (D * D)))) ≤
      (intPolyL1 A + intPolyL1 D) ^ 4 := by
  set a := intPolyL1 A
  set d := intPolyL1 D
  have ha : 0 ≤ a := intPolyL1_nonneg A
  have hd : 0 ≤ d := intPolyL1_nonneg D
  have hAA : intPolyL1 (A * A) ≤ a * a := intPolyL1_mul_le A A
  have hDD : intPolyL1 (D * D) ≤ d * d := intPolyL1_mul_le D D
  have hXDD : intPolyL1 (Polynomial.X * (D * D)) ≤ d * d :=
    (intPolyL1_X_mul_le (D * D)).trans hDD
  have hsum : intPolyL1 (A * A + Polynomial.X * (D * D)) ≤ a * a + d * d :=
    (intPolyL1_add_le _ _).trans (add_le_add hAA hXDD)
  have hsum_nn : 0 ≤ intPolyL1 (A * A + Polynomial.X * (D * D)) := intPolyL1_nonneg _
  have hDsum : intPolyL1 (D * (A * A + Polynomial.X * (D * D))) ≤ d * (a * a + d * d) :=
    (intPolyL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left hsum hd)
  have hADsum : intPolyL1 (A * (D * (A * A + Polynomial.X * (D * D)))) ≤
      a * (d * (a * a + d * d)) :=
    (intPolyL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left hDsum ha)
  have hev : intPolyL1 (Polynomial.C 4 * (A * (D * (A * A + Polynomial.X * (D * D))))) ≤
      4 * (a * (d * (a * a + d * d))) := by
    have hc4 := intPolyL1_C_mul 4 (A * (D * (A * A + Polynomial.X * (D * D))))
    have habs4 : |(4 : ℤ)| = 4 := rfl
    rw [habs4] at hc4
    exact hc4.trans (mul_le_mul_of_nonneg_left hADsum (by norm_num))
  have hsq : intPolyL1 ((A * A + Polynomial.X * (D * D)) * (A * A + Polynomial.X * (D * D))) ≤
      (a * a + d * d) * (a * a + d * d) :=
    (intPolyL1_mul_le _ _).trans (mul_le_mul hsum hsum hsum_nn (add_nonneg (mul_nonneg ha ha) (mul_nonneg hd hd)))
  have hAADD : intPolyL1 ((A * A) * (D * D)) ≤ (a * a) * (d * d) :=
    (intPolyL1_mul_le _ _).trans (mul_le_mul hAA hDD (intPolyL1_nonneg _) (mul_nonneg ha ha))
  have hXAADD : intPolyL1 (Polynomial.X * ((A * A) * (D * D))) ≤ (a * a) * (d * d) :=
    (intPolyL1_X_mul_le _).trans hAADD
  have h4XAADD : intPolyL1 (Polynomial.C 4 * (Polynomial.X * ((A * A) * (D * D)))) ≤
      4 * ((a * a) * (d * d)) := by
    have hc4 := intPolyL1_C_mul 4 (Polynomial.X * ((A * A) * (D * D)))
    have habs4 : |(4 : ℤ)| = 4 := rfl
    rw [habs4] at hc4
    exact hc4.trans (mul_le_mul_of_nonneg_left hXAADD (by norm_num))
  have hod : intPolyL1 ((A * A + Polynomial.X * (D * D)) * (A * A + Polynomial.X * (D * D)) +
      Polynomial.C 4 * (Polynomial.X * ((A * A) * (D * D)))) ≤
      (a * a + d * d) * (a * a + d * d) + 4 * ((a * a) * (d * d)) :=
    (intPolyL1_add_le _ _).trans (add_le_add hsq h4XAADD)
  have halg : 4 * (a * (d * (a * a + d * d))) +
      ((a * a + d * d) * (a * a + d * d) + 4 * ((a * a) * (d * d))) =
      (a + d) ^ 4 := by ring
  linarith

end TruthMines.RealGrothendieckConstant
