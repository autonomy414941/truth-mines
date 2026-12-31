module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import TruthMines.Results.AlpernRendezvous.Defs
public import TruthMines.Results.AlpernRendezvous.LowerCertData
public import TruthMines.Core.Verification.KroneckerPackingSoundness

/-!
# Directed-Line Cholesky Certificate Soundness

This file proves the soundness infrastructure for the pure-kernel `n = 9` (`K = 256`,
`f = 4199 / 1000`, `B = 100000`) exact integer Cholesky lower-bound certificate by instantiating
`TruthMines.Core.Verification.KroneckerPackingSoundness`:

* `alpernSpec_valid`: verifies `TruthMines.Core.Verification.KroneckerPacking.ValidSpec alpernSpec`.
* `dirHalf_trajOf_eq`, `dirHalf_negTrajOf_eq`: equivalence between the fast shifted-`List ℕ`
  path evaluator and `Defs.dirHalfNat`, `Defs.dirA4`, `Defs.dirC4`.
* `dirA4_symm`, `dirC4_symm`: symmetry of the finite-horizon directed-line matrices.
* `checkPair_sound`, `checkUpperRange_indexedRows_sound`: soundness of the pure-`ℕ`
  upper-triangular pair checker for both matrix inequalities `A` and `C`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

private lemma nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  rw [Nat.beq_eq]

private lemma nat_beq_eq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, nat_beq_eq_true]

/-- Validity of the `n = 9` Alpern Kronecker packing parameters (`K = 256`, `C = 2^20`,
`R = 2^49`). -/
theorem alpernSpec_valid : TruthMines.Core.Verification.KroneckerPacking.ValidSpec alpernSpec where
  dim_pos := by norm_num [alpernSpec, K_DIM]
  bias_lt := by norm_num [alpernSpec, M_BIAS, C_BASE]
  radix_gt := by norm_num [alpernSpec, K_DIM, C_BASE, R_BASE]
  shift_eq := rfl

/-! ## Trajectory Equivalence with `Defs.dirHalfNat`, `dirA4`, `dirC4` -/

private def shiftedPosList (g : Fin 9 → Bool) (start : ℕ) (p : ℤ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    if h : start < 9 then
      let p' := p + stepInt (g ⟨start, h⟩)
      ((OFF : ℤ) + p').toNat :: shiftedPosList g (start + 1) p' k
    else []

private lemma trajGo_eq_shiftedPosList (idx k : ℕ) (hk : k ≤ 8) (p : ℤ)
    (hp : -((9 - k : ℕ) : ℤ) ≤ p ∧ p ≤ ((9 - k : ℕ) : ℤ)) (acc : List ℕ) :
    trajGo k idx ((OFF : ℤ) + p).toNat acc =
      acc.reverse ++ shiftedPosList (dirPrefixOfNat 9 idx) (9 - k) p k := by
  induction k generalizing p acc with
  | zero =>
    simp [trajGo, shiftedPosList]
  | succ k ih =>
    have hlt : 9 - (k + 1) < 9 := by omega
    have hneZero : 9 - (k + 1) ≠ 0 := by omega
    have hbit : dirPrefixOfNat 9 idx ⟨9 - (k + 1), hlt⟩ =
        Nat.beq (Nat.mod (Nat.div idx (Nat.pow 2 k)) 2) 1 := by
      unfold dirPrefixOfNat
      simp only [hneZero, ite_false]
      have hexp : 9 - 1 - (9 - (k + 1)) = k := by omega
      rw [hexp]
    have hp_lo : -9 ≤ p := by omega
    have hp_hi : p ≤ 9 := by omega
    let p' := p + stepInt (dirPrefixOfNat 9 idx ⟨9 - (k + 1), hlt⟩)
    have hpos' : (if Nat.beq (Nat.mod (Nat.div idx (Nat.pow 2 k)) 2) 1 then
        Nat.add ((OFF : ℤ) + p).toNat 1 else Nat.sub ((OFF : ℤ) + p).toNat 1) =
        ((OFF : ℤ) + p').toNat := by
      dsimp [p']
      rw [hbit]
      cases Nat.beq (Nat.mod (Nat.div idx (Nat.pow 2 k)) 2) 1
      · simp [stepInt, OFF]; omega
      · simp [stepInt, OFF]; omega
    have hp'_bounds : -((9 - k : ℕ) : ℤ) ≤ p' ∧ p' ≤ ((9 - k : ℕ) : ℤ) := by
      dsimp [p']
      cases dirPrefixOfNat 9 idx ⟨9 - (k + 1), hlt⟩ <;> simp [stepInt] <;> omega
    simp only [trajGo]
    rw [hpos', ih (by omega) p' hp'_bounds (((OFF : ℤ) + p').toNat :: acc)]
    simp only [shiftedPosList, hlt, dite_true, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    have hnext : 9 - (k + 1) + 1 = 9 - k := by omega
    rw [hnext]

private lemma trajOf_eq_shiftedPosList (idx : ℕ) :
    trajOf idx = shiftedPosList (dirPrefixOfNat 9 idx) 0 0 9 := by
  unfold trajOf
  have hfirst : dirPrefixOfNat 9 idx ⟨0, by decide⟩ = true := by simp [dirPrefixOfNat]
  have hinit : (12 : ℕ) = ((OFF : ℤ) + 1).toNat := by decide
  rw [hinit, trajGo_eq_shiftedPosList idx 8 le_rfl 1 (by omega) [((OFF : ℤ) + 1).toNat]]
  conv_rhs => unfold shiftedPosList
  simp only [Nat.zero_lt_succ, dite_true, hfirst, stepInt, ite_true, zero_add,
    List.reverse_singleton, List.singleton_append]

private lemma map_sub_shiftedPosList (g : Fin 9 → Bool) (start k : ℕ) (hsk : start + k ≤ 9)
    (p : ℤ) (hp : -(start : ℤ) ≤ p ∧ p ≤ (start : ℤ)) :
    (shiftedPosList g start p k).map (fun v => Nat.sub 22 v) =
      shiftedPosList (fun i => !(g i)) start (-p) k := by
  induction k generalizing start p with
  | zero => simp [shiftedPosList]
  | succ k ih =>
    have hlt : start < 9 := by omega
    simp only [shiftedPosList, hlt, dite_true, List.map_cons]
    let p' := p + stepInt (g ⟨start, hlt⟩)
    have hneg_step : -p + stepInt (!(g ⟨start, hlt⟩)) = -p' := by
      dsimp [p']
      cases g ⟨start, hlt⟩ <;> simp [stepInt] <;> omega
    have hhead :
        Nat.sub 22 ((OFF : ℤ) + p').toNat = ((OFF : ℤ) + (-p + stepInt (!(g ⟨start, hlt⟩)))).toNat := by
      rw [hneg_step, nat_sub_eq]
      dsimp [p', OFF]
      cases g ⟨start, hlt⟩ <;> simp [stepInt] <;> omega
    have hp'_bounds : -((start + 1 : ℕ) : ℤ) ≤ p' ∧ p' ≤ ((start + 1 : ℕ) : ℤ) := by
      dsimp [p']
      cases g ⟨start, hlt⟩ <;> simp [stepInt] <;> omega
    rw [hhead, hneg_step, ih (start + 1) (by omega) p' hp'_bounds]

private lemma negTrajOf_eq_shiftedPosList (idx : ℕ) :
    (trajOf idx).map (fun v => Nat.sub 22 v) = shiftedPosList (dirPrefixNeg 9 idx) 0 0 9 := by
  rw [trajOf_eq_shiftedPosList, map_sub_shiftedPosList _ 0 9 (by omega) 0 (by omega)]
  rfl

private lemma dirHalfGo_shiftedPosList (gLeft gRight : Fin 9 → Bool) (t k : ℕ) (htk : t + k = 9)
    (pLeft pRight : ℤ)
    (hpLeft : -(t : ℤ) ≤ pLeft ∧ pLeft ≤ (t : ℤ))
    (hpRight : -(t : ℤ) ≤ pRight ∧ pRight ≤ (t : ℤ)) :
    dirHalfGo (t + 1) ((OFF : ℤ) + pLeft).toNat ((OFF : ℤ) + pRight).toNat
      (shiftedPosList gLeft t pLeft k) (shiftedPosList gRight t pRight k) =
      dirHalfNat.go 9 gLeft gRight t pLeft pRight := by
  induction k generalizing t pLeft pRight with
  | zero =>
    have ht : t = 9 := by omega
    subst ht
    simp only [shiftedPosList, dirHalfGo, nat_add_eq, nat_sub_eq]
    unfold dirHalfNat.go
    simp only [lt_irrefl, dite_false]
    simp only [OFF]
    omega
  | succ k ih =>
    have hlt : t < 9 := by omega
    simp only [shiftedPosList, hlt, dite_true, dirHalfGo, nat_add_eq, nat_mul_eq]
    unfold dirHalfNat.go
    simp only [hlt, dite_true]
    set pLeft' := pLeft + stepInt (gLeft ⟨t, hlt⟩)
    set pRight' := pRight + stepInt (gRight ⟨t, hlt⟩)
    have hpLeft' : -((t + 1 : ℕ) : ℤ) ≤ pLeft' ∧ pLeft' ≤ ((t + 1 : ℕ) : ℤ) := by
      dsimp [pLeft']; cases gLeft ⟨t, hlt⟩ <;> simp [stepInt] <;> omega
    have hpRight' : -((t + 1 : ℕ) : ℤ) ≤ pRight' ∧ pRight' ≤ ((t + 1 : ℕ) : ℤ) := by
      dsimp [pRight']; cases gRight ⟨t, hlt⟩ <;> simp [stepInt] <;> omega
    have hcond : Nat.beq ((OFF : ℤ) + pLeft').toNat (((OFF : ℤ) + pRight').toNat + 2) =
        decide (pLeft' = 2 + pRight') := by
      by_cases heq : pLeft' = 2 + pRight'
      · simp only [heq, decide_true, nat_beq_eq_true, OFF]
        omega
      · simp only [heq, decide_false, nat_beq_eq_false, OFF]
        omega
    rw [hcond]
    by_cases heq : pLeft' = 2 + pRight'
    · simp [heq]
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (t + 1) (by omega) pLeft' pRight' hpLeft' hpRight'

/-- Fast shifted-list `dirHalf` on `trajOf` agrees with `Defs.dirHalfNat`. -/
theorem dirHalf_trajOf_eq (i j : ℕ) :
    dirHalf (trajOf i) (trajOf j) =
      dirHalfNat 9 (dirPrefixOfNat 9 i) (dirPrefixOfNat 9 j) := by
  unfold dirHalf dirHalfNat
  rw [trajOf_eq_shiftedPosList, trajOf_eq_shiftedPosList]
  simpa [OFF] using dirHalfGo_shiftedPosList (dirPrefixOfNat 9 i) (dirPrefixOfNat 9 j)
    0 9 rfl 0 0 (by omega) (by omega)

/-- Fast shifted-list `dirHalf` on `(negTrajOf j, trajOf i)` agrees with `Defs.dirHalfNat`. -/
theorem dirHalf_negTrajOf_eq (j i : ℕ) :
    dirHalf ((trajOf j).map (fun v => Nat.sub 22 v)) (trajOf i) =
      dirHalfNat 9 (dirPrefixNeg 9 j) (dirPrefixOfNat 9 i) := by
  unfold dirHalf dirHalfNat
  rw [negTrajOf_eq_shiftedPosList, trajOf_eq_shiftedPosList]
  simpa [OFF] using dirHalfGo_shiftedPosList (dirPrefixNeg 9 j) (dirPrefixOfNat 9 i)
    0 9 rfl 0 0 (by omega) (by omega)

/-! ## Symmetry and First-Step Meeting Properties of `dirHalfNat`, `dirA4`, `dirC4` -/

private lemma dirHalfNat_go_neg_neg (n : ℕ) (gLeft gRight : Fin n → Bool) (t : ℕ)
    (pLeft pRight : ℤ) :
    dirHalfNat.go n (fun k => !(gRight k)) (fun k => !(gLeft k)) t (-pRight) (-pLeft) =
      dirHalfNat.go n gLeft gRight t pLeft pRight := by
  generalize hm : n - t = m
  induction m generalizing t pLeft pRight with
  | zero =>
    have hnot : ¬ t < n := by omega
    unfold dirHalfNat.go
    simp only [hnot, dite_false]
    congr 1
    omega
  | succ m ih =>
    have hlt : t < n := by omega
    unfold dirHalfNat.go
    simp only [hlt, dite_true]
    have hstepRight : -pRight + stepInt (!(gRight ⟨t, hlt⟩)) = -(pRight + stepInt (gRight ⟨t, hlt⟩)) := by
      cases gRight ⟨t, hlt⟩ <;> simp [stepInt] <;> omega
    have hstepLeft : -pLeft + stepInt (!(gLeft ⟨t, hlt⟩)) = -(pLeft + stepInt (gLeft ⟨t, hlt⟩)) := by
      cases gLeft ⟨t, hlt⟩ <;> simp [stepInt] <;> omega
    rw [hstepRight, hstepLeft]
    have hcond : (-(pRight + stepInt (gRight ⟨t, hlt⟩)) = 2 + -(pLeft + stepInt (gLeft ⟨t, hlt⟩))) ↔
        (pLeft + stepInt (gLeft ⟨t, hlt⟩) = 2 + (pRight + stepInt (gRight ⟨t, hlt⟩))) := by omega
    by_cases hmeet : pLeft + stepInt (gLeft ⟨t, hlt⟩) = 2 + (pRight + stepInt (gRight ⟨t, hlt⟩))
    · rw [ite_eq_left hmeet, ite_eq_left (hcond.mpr hmeet)]
    · have hmeet' : ¬ (-(pRight + stepInt (gRight ⟨t, hlt⟩)) = 2 + -(pLeft + stepInt (gLeft ⟨t, hlt⟩))) :=
        fun h => hmeet (hcond.mp h)
      rw [ite_eq_right hmeet, ite_eq_right hmeet']
      exact ih (t + 1) (pLeft + stepInt (gLeft ⟨t, hlt⟩)) (pRight + stepInt (gRight ⟨t, hlt⟩)) (by omega)

/-- Negating both paths and swapping the two players preserves `dirHalfNat`. -/
private theorem dirHalfNat_neg_neg (n : ℕ) (gLeft gRight : Fin n → Bool) :
    dirHalfNat n (fun k => !(gRight k)) (fun k => !(gLeft k)) = dirHalfNat n gLeft gRight := by
  unfold dirHalfNat
  simpa using dirHalfNat_go_neg_neg n gLeft gRight 0 0 0

/-- Opposite-starting prefixes meet at time `t = 1`, giving `dirHalfNat = 2`. -/
theorem dirHalfNat_pos_neg_eq_two {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    dirHalfNat n (dirPrefixOfNat n i) (dirPrefixNeg n j) = 2 := by
  unfold dirHalfNat
  unfold dirHalfNat.go
  have hpos : 0 < n := hn
  simp only [hpos, dite_true]
  have hleft : dirPrefixOfNat n i ⟨0, hpos⟩ = true := by simp [dirPrefixOfNat]
  have hright : dirPrefixNeg n j ⟨0, hpos⟩ = false := by simp [dirPrefixNeg, dirPrefixOfNat]
  simp [hleft, hright, stepInt]

theorem dirA4_symm (n : ℕ) (i j : Fin (2 ^ (n - 1))) :
    dirA4 n i j = dirA4 n j i := by
  unfold dirA4
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', add_comm]

theorem dirC4_symm (n : ℕ) (i j : Fin (2 ^ (n - 1))) :
    dirC4 n i j = dirC4 n j i := by
  unfold dirC4
  have hneg_inv : ∀ idx : ℕ, (fun k => !(dirPrefixNeg n idx k)) = dirPrefixOfNat n idx := by
    intro idx; funext k; simp [dirPrefixNeg]
  have hposNeg : dirHalfNat n (dirPrefixOfNat n j.1) (dirPrefixNeg n i.1) =
      dirHalfNat n (dirPrefixOfNat n i.1) (dirPrefixNeg n j.1) := by
    have hsym := dirHalfNat_neg_neg n (dirPrefixOfNat n i.1) (dirPrefixNeg n j.1)
    rw [hneg_inv] at hsym
    exact hsym
  have hnegPos : dirHalfNat n (dirPrefixNeg n i.1) (dirPrefixOfNat n j.1) =
      dirHalfNat n (dirPrefixNeg n j.1) (dirPrefixOfNat n i.1) := by
    have hsym := dirHalfNat_neg_neg n (dirPrefixNeg n j.1) (dirPrefixOfNat n i.1)
    rw [hneg_inv] at hsym
    exact hsym
  rw [hposNeg, hnegPos]

/-! ## Pair-Checker Soundness -/

private lemma pair_ineq_A_of_nat (same : Bool) (gp gm sp sm a4 : ℕ)
    (h : TWO_Q * (gp + gm) + TWO_Q_2KM2 + (if same then 0 else B2_4P) ≤
         B2_Q * a4 + TWO_Q_M * (sp + sm)) :
    2 * (1000 : ℤ) *
      (((gp + K_DIM * (M_BIAS * M_BIAS) : ℕ) : ℤ) - ((M_BIAS * sp : ℕ) : ℤ) +
       (((gm + K_DIM * (M_BIAS * M_BIAS) : ℕ) : ℤ) - ((M_BIAS * sm : ℕ) : ℤ))) ≤
    (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (a4 : ℤ) - if same then 0 else 4 * (4199 : ℤ)) := by
  have hz : ((TWO_Q * (gp + gm) + TWO_Q_2KM2 + (if same then 0 else B2_4P) : ℕ) : ℤ) ≤
      ((B2_Q * a4 + TWO_Q_M * (sp + sm) : ℕ) : ℤ) := Int.ofNat_le.mpr h
  cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢ <;>
    push_cast at hz ⊢ <;>
    norm_num [TWO_Q, TWO_Q_M, TWO_Q_2KM2, B2_Q, B2_4P, M_BIAS, K_DIM] at hz ⊢ <;> linarith

private lemma pair_ineq_C_of_nat (gp gm sp sm c4 : ℕ)
    (h : TWO_Q * gp + TWO_Q_M * sm + B2_4P ≤
         B2_Q * c4 + (TWO_Q * gm + TWO_Q_M * sp)) :
    2 * (1000 : ℤ) *
      ((((gp + K_DIM * (M_BIAS * M_BIAS) : ℕ) : ℤ) - ((M_BIAS * sp : ℕ) : ℤ)) -
       (((gm + K_DIM * (M_BIAS * M_BIAS) : ℕ) : ℤ) - ((M_BIAS * sm : ℕ) : ℤ))) ≤
    (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (c4 : ℤ) - 4 * (4199 : ℤ)) := by
  have hz : ((TWO_Q * gp + TWO_Q_M * sm + B2_4P : ℕ) : ℤ) ≤
      ((B2_Q * c4 + (TWO_Q * gm + TWO_Q_M * sp) : ℕ) : ℤ) := Int.ofNat_le.mpr h
  push_cast at hz ⊢
  norm_num [TWO_Q, TWO_Q_M, B2_Q, B2_4P, M_BIAS, K_DIM] at hz ⊢
  linarith

/-- Soundness of `checkPair`: if `checkPair (mkRow i.1 cp_i cm_i) (mkRow j.1 cp_j cm_j) = true`,
then BOTH integer Cholesky matrix inequalities (`A` and `C`) hold for `(i, j)` and `(j, i)`. -/
theorem checkPair_sound (i j : Fin (2 ^ (9 - 1))) (cp_i cm_i cp_j cm_j : ℕ)
    (hchk : checkPair (mkRow i.1 cp_i cm_i) (mkRow j.1 cp_j cm_j) = true) :
    let Lp_i := TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_i (i.1 + 1)
    let Lp_j := TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_j (j.1 + 1)
    let Lm_i := TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_i (i.1 + 1)
    let Lm_j := TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_j (j.1 + 1)
    (2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), Lp_i k * Lp_j k +
                       ∑ k : Fin (2 ^ (9 - 1)), Lm_i k * Lm_j k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirA4 9 i j : ℤ) - if i = j then 0 else 4 * (4199 : ℤ))) ∧
    (2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), Lp_j k * Lp_i k +
                       ∑ k : Fin (2 ^ (9 - 1)), Lm_j k * Lm_i k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirA4 9 j i : ℤ) - if j = i then 0 else 4 * (4199 : ℤ))) ∧
    (2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), Lp_i k * Lp_j k -
                       ∑ k : Fin (2 ^ (9 - 1)), Lm_i k * Lm_j k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirC4 9 i j : ℤ) - 4 * (4199 : ℤ))) ∧
    (2 * (1000 : ℤ) * (∑ k : Fin (2 ^ (9 - 1)), Lp_j k * Lp_i k -
                       ∑ k : Fin (2 ^ (9 - 1)), Lm_j k * Lm_i k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirC4 9 j i : ℤ) - 4 * (4199 : ℤ))) := by
  have hi_le : i.1 + 1 ≤ alpernSpec.dim := i.2
  have hj_le : j.1 + 1 ≤ alpernSpec.dim := j.2
  have hpartsP := TruthMines.Core.Verification.KroneckerPacking.kdotSignedParts_eq alpernSpec_valid
    cp_i (i.1 + 1) cp_j (j.1 + 1) hi_le hj_le
  have hpartsM := TruthMines.Core.Verification.KroneckerPacking.kdotSignedParts_eq alpernSpec_valid
    cm_i (i.1 + 1) cm_j (j.1 + 1) hi_le hj_le
  dsimp only [TruthMines.Core.Verification.KroneckerPacking.kdotSignedParts] at hpartsP hpartsM
  simp only [nat_add_eq, nat_mul_eq] at hpartsP hpartsM
  have hsame_eq : Nat.beq (mkRow i.1 cp_i cm_i).idx (mkRow j.1 cp_j cm_j).idx = decide (i = j) := by
    simp only [mkRow]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Nat.beq i.1 j.1 = false :=
        (nat_beq_eq_false i.1 j.1).mpr (fun h => hij (Fin.ext h))
      simp [hne, hij]
  have ha4 : (if Nat.beq (mkRow i.1 cp_i cm_i).idx (mkRow j.1 cp_j cm_j).idx then 36
      else Nat.add (dirHalf (mkRow i.1 cp_i cm_i).tr (mkRow j.1 cp_j cm_j).tr)
                   (dirHalf (mkRow j.1 cp_j cm_j).tr (mkRow i.1 cp_i cm_i).tr)) =
      dirA4 9 i j := by
    rw [hsame_eq]
    simp only [mkRow, dirA4]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte, dirHalf_trajOf_eq, nat_add_eq]
  have hc4 : Nat.add 2 (dirHalf (mkRow j.1 cp_j cm_j).ntr (mkRow i.1 cp_i cm_i).tr) =
      dirC4 9 i j := by
    simp only [mkRow, dirC4, dirHalf_negTrajOf_eq, dirHalfNat_pos_neg_eq_two (by decide : 1 ≤ 9),
      nat_add_eq]
  simp only [checkPair, Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨hleA_nat, hleC_nat⟩ := hchk
  rw [ha4, hsame_eq] at hleA_nat
  rw [hc4] at hleC_nat
  simp only [mkRow, nat_add_eq, nat_mul_eq] at hleA_nat hleC_nat
  have hA_ij :
      2 * (1000 : ℤ) *
        (∑ k : Fin (2 ^ (9 - 1)),
            TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_i (i.1 + 1) k *
            TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_j (j.1 + 1) k +
         ∑ k : Fin (2 ^ (9 - 1)),
            TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_i (i.1 + 1) k *
            TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_j (j.1 + 1) k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirA4 9 i j : ℤ) - if i = j then 0 else 4 * (4199 : ℤ)) := by
    change 2 * (1000 : ℤ) *
      (∑ k : Fin alpernSpec.dim,
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_i (i.1 + 1) k *
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_j (j.1 + 1) k +
       ∑ k : Fin alpernSpec.dim,
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_i (i.1 + 1) k *
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_j (j.1 + 1) k) ≤ _
    rw [← hpartsP, ← hpartsM]
    have h := pair_ineq_A_of_nat (decide (i = j)) _ _ _ _ _ hleA_nat
    simp only [decide_eq_true_eq] at h
    exact h
  have hC_ij :
      2 * (1000 : ℤ) *
        (∑ k : Fin (2 ^ (9 - 1)),
            TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_i (i.1 + 1) k *
            TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_j (j.1 + 1) k -
         ∑ k : Fin (2 ^ (9 - 1)),
            TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_i (i.1 + 1) k *
            TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_j (j.1 + 1) k) ≤
      (100000 : ℤ) ^ 2 * ((1000 : ℤ) * (dirC4 9 i j : ℤ) - 4 * (4199 : ℤ)) := by
    change 2 * (1000 : ℤ) *
      (∑ k : Fin alpernSpec.dim,
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_i (i.1 + 1) k *
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_j (j.1 + 1) k -
       ∑ k : Fin alpernSpec.dim,
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_i (i.1 + 1) k *
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_j (j.1 + 1) k) ≤ _
    rw [← hpartsP, ← hpartsM]
    exact pair_ineq_C_of_nat _ _ _ _ _ hleC_nat
  have hcommP :
      ∑ k : Fin (2 ^ (9 - 1)),
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_j (j.1 + 1) k *
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_i (i.1 + 1) k =
      ∑ k : Fin (2 ^ (9 - 1)),
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_i (i.1 + 1) k *
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cp_j (j.1 + 1) k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hcommM :
      ∑ k : Fin (2 ^ (9 - 1)),
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_j (j.1 + 1) k *
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_i (i.1 + 1) k =
      ∑ k : Fin (2 ^ (9 - 1)),
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_i (i.1 + 1) k *
          TruthMines.Core.Verification.KroneckerPacking.unpackEntry alpernSpec cm_j (j.1 + 1) k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨hA_ij, ?_, hC_ij, ?_⟩
  · rw [hcommP, hcommM, dirA4_symm 9 j i]
    by_cases hij : i = j
    · subst hij; simpa using hA_ij
    · have hji : j ≠ i := Ne.symm hij
      simpa [hij, hji] using hA_ij
  · rw [hcommP, hcommM, dirC4_symm 9 j i]
    exact hC_ij

/-! ## Range-Checker Soundness for Sharded Upper-Triangular Verification -/

private lemma indexedRows_length (s : ℕ) (xs : List (ℕ × ℕ)) :
    (indexedRows s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih => simp [indexedRows, ih]

private lemma indexedRows_getElem (s : ℕ) (xs : List (ℕ × ℕ)) (m : ℕ) (hm : m < xs.length) :
    (indexedRows s xs)[m]'(by rw [indexedRows_length]; exact hm) =
      mkRow (s + m) xs[m].1 xs[m].2 := by
  induction xs generalizing s m with
  | nil => cases hm
  | cons x rest ih =>
    cases m with
    | zero => simp [indexedRows]
    | succ rem =>
      simp only [indexedRows, List.getElem_cons_succ, nat_add_eq]
      rw [ih (s + 1) rem (Nat.lt_of_succ_lt_succ hm)]
      have hshift : s + 1 + rem = s + (rem + 1) := by omega
      rw [hshift]

/-- Soundness of sharded `KroneckerPacking.checkUpperRange` over `indexedRows 0 data`. -/
theorem checkUpperRange_indexedRows_sound (data : List (ℕ × ℕ)) (lo hi : ℕ)
    (hchk : TruthMines.Core.Verification.KroneckerPacking.checkUpperRange RowData.idx checkPair lo hi
      (indexedRows 0 data) = true)
    {i j : ℕ} (hi_lo : lo ≤ i) (hi_hi : i < hi) (hij : i ≤ j) (hj : j < data.length) :
    checkPair (mkRow i (data.getD i (0, 0)).1 (data.getD i (0, 0)).2)
              (mkRow j (data.getD j (0, 0)).1 (data.getD j (0, 0)).2) = true := by
  have hi_lt : i < data.length := Nat.lt_of_le_of_lt hij hj
  have hidx : ∀ m (hm : m < (indexedRows 0 data).length), (indexedRows 0 data)[m].idx = m := by
    intro m hm
    have hm' : m < data.length := by rwa [indexedRows_length] at hm
    rw [indexedRows_getElem 0 data m hm']
    simp [mkRow]
  have hpair := TruthMines.Core.Verification.KroneckerPacking.checkUpperRange_sound RowData.idx checkPair lo hi
    (indexedRows 0 data) hidx hchk hi_lo hi_hi hij (by rw [indexedRows_length]; exact hj)
  rw [indexedRows_getElem 0 data i hi_lt, indexedRows_getElem 0 data j hj] at hpair
  simp only [Nat.zero_add] at hpair
  have hdi : data.getD i (0, 0) = data[i] := by simp [List.getD_eq_getElem?_getD, hi_lt]
  have hdj : data.getD j (0, 0) = data[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hdi, hdj]
  exact hpair

end TruthMines.Results.AlpernRendezvous
