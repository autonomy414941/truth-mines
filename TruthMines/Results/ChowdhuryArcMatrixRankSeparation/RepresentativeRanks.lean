module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.SparseRank
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Orbits9
import Mathlib.Tactic.FinCases

/-! # Nonsingular minors of the two representative eight-arcs -/

@[expose] public section

open Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

private structure FastFactor (n : ℕ) where
  rows : Array (Fin 256)
  cols : Array (Fin 8 × Fin 256)
  lower : Array (List (Fin n × ℕ))
  upper : Array ℕ

namespace FastFactor

variable {n : ℕ}

private def toRankFactor (f : FastFactor n) : RankFactor n where
  rows := f.rows
  cols := f.cols
  lower := f.lower.map (fun l => l.map fun p => (p.1, decodeK9 p.2))
  upper := f.upper

private def validIndicesFast (f : FastFactor n) : Bool :=
  (f.lower.size == n) &&
  (List.finRange n).all fun i =>
    let R := f.rows[i.val]!
    let c := f.cols[i.val]!
    (popcount8 R.val == 4) && (popcount8 c.2.val == 3) && !(c.2.val.testBit c.1.val)

private def upperRowOk (f : FastFactor n) (i : Fin n) : Bool :=
  let u := f.upper[i.val]!
  let d := (u >>> (4 * i.val)) &&& 15
  (u % (1 <<< (4 * i.val)) == 0) && (0 < d && d < 9) &&
    (List.finRange n).all fun j => ((u >>> (4 * j.val)) &&& 15) < 9

private def upperOk (f : FastFactor n) : Bool :=
  (List.finRange n).all (upperRowOk f)

private def diagCode (i : Fin n) : List (Fin n × ℕ) → ℕ
  | [] => 0
  | p :: ps => if p.1 == i then addCode9Nat p.2 (diagCode i ps) else diagCode i ps

private def dotCodeRow (upper : Array ℕ) (j : ℕ) : List (Fin n × ℕ) → ℕ
  | [] => 0
  | p :: ps =>
    addCode9Nat (mulCode9Nat p.2 ((upper[p.1.val]! >>> (4 * j)) &&& 15)) (dotCodeRow upper j ps)

private def evalRowMinors (a b : Fin 5 → ℕ) (R : Fin 256) : Array ℕ :=
  #[if R.val.testBit 0 then 0 else MinorExpr.evalCode9 a b (MinorExpr.formula R 0),
    if R.val.testBit 1 then 0 else MinorExpr.evalCode9 a b (MinorExpr.formula R 1),
    if R.val.testBit 2 then 0 else MinorExpr.evalCode9 a b (MinorExpr.formula R 2),
    if R.val.testBit 3 then 0 else MinorExpr.evalCode9 a b (MinorExpr.formula R 3),
    if R.val.testBit 4 then 0 else MinorExpr.evalCode9 a b (MinorExpr.formula R 4),
    if R.val.testBit 5 then 0 else MinorExpr.evalCode9 a b (MinorExpr.formula R 5),
    if R.val.testBit 6 then 0 else MinorExpr.evalCode9 a b (MinorExpr.formula R 6),
    if R.val.testBit 7 then 0 else MinorExpr.evalCode9 a b (MinorExpr.formula R 7)]

private def validRowFast (f : FastFactor n) (a b : Fin 5 → ℕ) (i : Fin n) : Bool :=
  let l := f.lower[i.val]!
  let R := f.rows[i.val]!
  let rm := evalRowMinors a b R
  l.all (fun p => p.1.val ≤ i.val && p.2 < 9) &&
  (diagCode i l != 0) &&
  (List.finRange n).all fun j =>
    let c := f.cols[j.val]!
    let rhs := if (c.2.val &&& R.val == c.2.val) && !(R.val.testBit c.1.val) then
      rm[c.1.val]! else 0
    dotCodeRow f.upper j.val l == rhs

private theorem decodeK9_zero : decodeK9 0 = 0 := by decide

private theorem diagCode_lt9 (i : Fin n) : ∀ l : List (Fin n × ℕ),
    diagCode i l < 9
  | [] => Nat.zero_lt_succ 8
  | p :: ps => by
    unfold diagCode
    split_ifs
    · exact addCode9Nat_lt _ _
    · exact diagCode_lt9 i ps

private theorem sparseRow_eq_diagCode (i : Fin n) : ∀ (l : List (Fin n × ℕ)),
    (∀ p ∈ l, p.2 < 9) →
    RankFactor.sparseRow (l.map fun p => (p.1, decodeK9 p.2)) i = decodeK9 (diagCode i l)
  | [], _ => decodeK9_zero.symm
  | p :: ps, hl => by
    have hp : p.2 < 9 := hl p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.2 < 9 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [RankFactor.sparseRow, List.map_cons, List.sum_cons, Pi.add_apply, diagCode]
    rw [← RankFactor.sparseRow, sparseRow_eq_diagCode i ps hps]
    by_cases hpi : p.1 = i
    · subst hpi
      simp only [beq_self_eq_true, ↓reduceIte, Pi.single_eq_same]
      exact (decodeK9_addCode9Nat hp (diagCode_lt9 p.1 ps)).symm
    · have hne : (p.1 == i) = false := beq_false_of_ne hpi
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hpi), zero_add]

private theorem sparseRow_eq_zero_of_lt {i j : Fin n} (hij : i < j) :
    ∀ (l : List (Fin n × ℕ)), (∀ p ∈ l, p.1.val ≤ i.val) →
    RankFactor.sparseRow (l.map fun p => (p.1, decodeK9 p.2)) j = 0
  | [], _ => rfl
  | p :: ps, hl => by
    have hp : p.1.val ≤ i.val := hl p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1.val ≤ i.val := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hne : j ≠ p.1 := fun h => by subst h; exact absurd hij (Nat.not_lt.mpr hp)
    simp only [RankFactor.sparseRow, List.map_cons, List.sum_cons, Pi.add_apply,
      Pi.single_eq_of_ne hne, zero_add]
    exact sparseRow_eq_zero_of_lt hij ps hps

private theorem dotCodeRow_lt9 (upper : Array ℕ) (j : ℕ) :
    ∀ l : List (Fin n × ℕ), dotCodeRow upper j l < 9
  | [] => Nat.zero_lt_succ 8
  | _ :: _ => addCode9Nat_lt _ _

private theorem decodeK9_dotCodeRow (f : FastFactor n) (j : Fin n)
    (hup : ∀ k : Fin n, ((f.upper[k.val]! >>> (4 * j.val)) &&& 15) < 9) :
    ∀ (l : List (Fin n × ℕ)), (∀ p ∈ l, p.2 < 9) →
      decodeK9 (dotCodeRow f.upper j.val l) =
        ((l.map fun p => (p.1, decodeK9 p.2)).map fun p =>
          p.2 * f.toRankFactor.U p.1 j).sum
  | [], _ => decodeK9_zero
  | p :: ps, hl => by
    have hp : p.2 < 9 := hl p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.2 < 9 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [dotCodeRow, List.map_cons, List.sum_cons]
    rw [decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (dotCodeRow_lt9 f.upper j.val ps),
        decodeK9_mulCode9Nat hp (hup p.1), decodeK9_dotCodeRow f j hup ps hps]
    rfl

private theorem digit_zero_of_mod_pow {u i j : ℕ} (hji : j < i) (hmod : u % (1 <<< (4 * i)) = 0) :
    (u >>> (4 * j)) &&& 15 = 0 := by
  have hdvd : 2 ^ (4 * i) ∣ u := by
    rw [Nat.shiftLeft_eq, one_mul] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have h16 : 2 ^ (4 * j + 4) ∣ 2 ^ (4 * i) := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨k, hk⟩ := dvd_trans h16 hdvd
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod (n := 4)]
  have hdiv : u / 2 ^ (4 * j) = 16 * k := by
    rw [hk, Nat.pow_add, mul_assoc]
    exact Nat.mul_div_right _ (Nat.pos_of_ne_zero (by positivity))
  rw [hdiv]
  omega

private theorem evalRowMinors_get (a b : Fin 5 → ℕ) (R : Fin 256) (u : Fin 8)
    (hu : ¬ R.val.testBit u.val) :
    (evalRowMinors a b R)[u.val]! = MinorExpr.evalCode9 a b (MinorExpr.formula R u) := by
  have hbit : R.val.testBit u.val = false := by
    cases h : R.val.testBit u.val
    · rfl
    · exact absurd h hu
  fin_cases u <;> simp [evalRowMinors, hbit]

private theorem validIndices_of_fast (f : FastFactor n) (h : f.validIndicesFast = true) :
    ∀ i, f.toRankFactor.validIndices i := by
  simp only [validIndicesFast, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  intro i
  have hi := h.2 i (List.mem_finRange i)
  simp only [RankFactor.validIndices, RankFactor.rowMask, RankFactor.colCode, toRankFactor,
    admissibleTerm, decide_eq_true_eq, card_labelSet, mem_label]
  exact ⟨hi.1.1, hi.1.2, by simp [hi.2]⟩

private theorem validRow_of_fast (f : FastFactor n) (a b : Fin 5 → ℕ)
    (ha : ∀ k, a k < 9) (hb : ∀ k, b k < 9)
    (hsz : f.lower.size = n) (hup : f.upperOk = true)
    (i : Fin n) (hi : f.validRowFast a b i = true) :
    f.toRankFactor.validRow (fun k => decodeK9 (a k)) (fun k => decodeK9 (b k)) i := by
  have hlower_get : f.toRankFactor.lower[i.val]! =
      f.lower[i.val]!.map (fun p => (p.1, decodeK9 p.2)) := by
    have hlt : i.val < f.lower.size := by rw [hsz]; exact i.isLt
    simp [toRankFactor, hlt]
  have hup_row : ∀ k : Fin n, upperRowOk f k = true := fun k =>
    List.all_eq_true.mp hup k (List.mem_finRange k)
  have hup_lt : ∀ k j : Fin n, ((f.upper[k.val]! >>> (4 * j.val)) &&& 15) < 9 := by
    intro k j
    have hk := hup_row k
    simp only [upperRowOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
    exact hk.2 j (List.mem_finRange j)
  have hup_i := hup_row i
  simp only [upperRowOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hup_i
  simp only [validRowFast, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, decide_eq_true_eq] at hi
  obtain ⟨⟨hl_ok, hdiag_ne⟩, hdots⟩ := hi
  have hl_le : ∀ p ∈ f.lower[i.val]!, p.1.val ≤ i.val := fun p hp => (hl_ok p hp).1
  have hl_lt : ∀ p ∈ f.lower[i.val]!, p.2 < 9 := fun p hp => (hl_ok p hp).2
  refine ⟨?_, ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · change RankFactor.sparseRow f.toRankFactor.lower[i.val]! i ≠ 0
    rw [hlower_get, sparseRow_eq_diagCode i _ hl_lt]
    intro hz
    have h0 := congrArg encodeK9 hz
    rw [encodeK9_decodeK9 ⟨_, diagCode_lt9 i _⟩] at h0
    exact hdiag_ne (congrArg Fin.val h0)
  · change decodeK9 ((f.upper[i.val]! >>> (4 * i.val)) &&& 15) ≠ 0
    intro hz
    have h0 := congrArg encodeK9 hz
    rw [encodeK9_decodeK9 ⟨_, hup_i.1.2.2⟩] at h0
    have hval : ((f.upper[i.val]! >>> (4 * i.val)) &&& 15) = 0 := congrArg Fin.val h0
    omega
  · intro hij
    change RankFactor.sparseRow f.toRankFactor.lower[i.val]! j = 0
    rw [hlower_get]
    exact sparseRow_eq_zero_of_lt hij _ hl_le
  · intro hji
    change decodeK9 ((f.upper[i.val]! >>> (4 * j.val)) &&& 15) = 0
    rw [digit_zero_of_mod_pow hji hup_i.1.1]
    rfl
  · have hdj := hdots j (List.mem_finRange j)
    have hprod : f.toRankFactor.productEntry i j =
        decodeK9 (dotCodeRow f.upper j.val f.lower[i.val]!) := by
      unfold RankFactor.productEntry
      rw [hlower_get, decodeK9_dotCodeRow f j (fun k => hup_lt k j) _ hl_lt]
    rw [hprod, hdj]
    unfold systematicContribution
    by_cases hcond : ((f.cols[j.val]!).2.val &&& (f.rows[i.val]!).val = (f.cols[j.val]!).2.val) ∧
        ¬ (f.rows[i.val]!).val.testBit (f.cols[j.val]!).1.val
    · have hbit : (f.rows[i.val]!).val.testBit (f.cols[j.val]!).1.val = false := by
        cases h : (f.rows[i.val]!).val.testBit (f.cols[j.val]!).1.val
        · rfl
        · exact absurd h hcond.2
      simp only [hcond.1, hbit, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, not_false_eq_true, and_self, mul_one, RankFactor.rowMask,
        RankFactor.colCode, toRankFactor]
      rw [evalRowMinors_get a b _ _ hcond.2, MinorExpr.decodeK9_evalCode9 ha hb]
    · have hneg : ¬ ((f.cols[j.val]!).2.val &&& (f.rows[i.val]!).val = (f.cols[j.val]!).2.val ∧
          (!(f.rows[i.val]!).val.testBit (f.cols[j.val]!).1.val) = true) := by
        by_cases h1 : (f.cols[j.val]!).2.val &&& (f.rows[i.val]!).val = (f.cols[j.val]!).2.val <;>
        by_cases h2 : (f.rows[i.val]!).val.testBit (f.cols[j.val]!).1.val <;>
        simp_all
      simp only [hneg, hcond, ↓reduceIte, RankFactor.rowMask, RankFactor.colCode, toRankFactor]
      exact decodeK9_zero

end FastFactor

private def fullFast : FastFactor 70 where
  rows := #[15, 23, 27, 51, 83, 147, 29, 53, 85, 149, 57, 89, 153, 113, 177, 209, 30, 54, 86, 150, 58, 90, 154, 114, 178, 210, 60, 92, 156, 116, 180, 212, 120, 184, 216, 240, 39, 71, 135, 105, 169, 225, 45, 77, 141, 101, 165, 197, 201, 102, 43, 75, 139, 166, 195, 142, 172, 170, 232, 46, 204, 163, 202, 106, 108, 226, 78, 228, 198, 99]
  cols := #[(4,7), (3,7), (2,11), (2,35), (2,67), (2,131), (1,13), (1,37), (1,69), (1,133), (1,41), (1,73), (1,137), (1,97), (1,161), (1,193), (0,14), (0,38), (0,70), (0,134), (0,42), (0,74), (0,138), (0,98), (0,162), (0,194), (0,44), (0,76), (0,140), (0,100), (0,164), (0,196), (0,104), (0,168), (0,200), (0,224), (3,35), (3,67), (3,131), (1,104), (1,168), (1,224), (1,44), (1,76), (1,140), (1,100), (1,164), (1,196), (1,200), (1,84), (2,42), (2,74), (2,138), (2,162), (2,194), (3,134), (2,161), (1,176), (0,176), (6,52), (2,208), (2,146), (6,152), (1,81), (2,88), (2,112), (1,49), (0,88), (0,22), (2,19)]
  lower := #[
    [(0,1)],
    [(1,1)],
    [(2,1)],
    [(3,1)],
    [(4,1)],
    [(5,1)],
    [(6,1)],
    [(7,1)],
    [(8,1)],
    [(9,1)],
    [(10,1)],
    [(11,1)],
    [(12,1)],
    [(13,1)],
    [(14,1)],
    [(15,1)],
    [(16,1)],
    [(17,1)],
    [(18,1)],
    [(19,1)],
    [(20,1)],
    [(21,1)],
    [(22,1)],
    [(23,1)],
    [(24,1)],
    [(25,1)],
    [(26,1)],
    [(27,1)],
    [(28,1)],
    [(29,1)],
    [(30,1)],
    [(31,1)],
    [(32,1)],
    [(33,1)],
    [(34,1)],
    [(35,1)],
    [(0,1), (1,1), (36,1)],
    [(0,4), (1,5), (37,1)],
    [(0,5), (1,6), (38,1)],
    [(10,1), (11,5), (13,1), (39,1)],
    [(10,7), (12,3), (14,7), (40,1)],
    [(13,3), (14,3), (15,6), (41,1)],
    [(6,1), (7,2), (10,1), (42,1)],
    [(6,5), (8,3), (11,8), (43,1)],
    [(6,6), (9,4), (12,7), (44,1)],
    [(7,2), (8,4), (13,1), (45,1)],
    [(7,8), (9,5), (14,4), (46,1)],
    [(8,5), (9,4), (15,3), (47,1)],
    [(11,4), (12,3), (15,5), (48,1)],
    [(17,2), (18,4), (23,1), (29,6), (45,8), (49,1)],
    [(2,1), (3,2), (36,2), (50,1)],
    [(2,5), (4,3), (37,7), (51,1)],
    [(2,6), (5,4), (38,5), (52,1)],
    [(17,8), (19,5), (24,4), (30,3), (46,3), (53,1)],
    [(4,5), (5,4), (37,4), (38,6), (54,1)],
    [(16,6), (19,4), (22,7), (28,7), (44,8), (52,8), (55,1)],
    [(26,2), (28,8), (30,5), (33,4), (40,6), (42,7), (44,6), (46,4), (56,1)],
    [(20,7), (22,3), (24,7), (33,6), (40,5), (50,3), (52,5), (53,7), (57,1)],
    [(32,4), (33,8), (34,7), (35,4), (39,8), (40,4), (41,4), (48,5), (56,6), (58,1)],
    [(16,1), (17,2), (20,1), (26,2), (42,2), (50,1), (59,1)],
    [(27,6), (28,7), (31,2), (34,2), (43,3), (44,5), (47,2), (48,2), (60,1)],
    [(3,8), (5,5), (36,1), (38,3), (53,8), (55,1), (56,3), (57,8), (61,1)],
    [(21,4), (22,3), (25,5), (34,4), (48,7), (51,5), (52,8), (54,1), (55,1), (60,7), (61,3), (62,1)],
    [(20,1), (21,5), (23,1), (32,8), (39,3), (50,5), (51,8), (63,1)],
    [(26,6), (27,3), (29,8), (32,5), (39,8), (42,1), (43,2), (45,6), (59,5), (64,1)],
    [(23,3), (24,3), (25,6), (35,5), (41,4), (53,8), (54,2), (57,2), (58,4), (60,4), (62,7), (65,1)],
    [(16,5), (18,3), (21,8), (27,5), (43,1), (49,3), (51,5), (66,1)],
    [(29,8), (30,1), (31,1), (35,5), (41,3), (45,2), (46,8), (47,8), (56,2), (58,7), (59,6), (63,8), (64,4), (67,1)],
    [(18,5), (19,4), (25,3), (31,2), (47,5), (49,8), (54,2), (55,2), (61,4), (68,1)],
    [(3,2), (4,4), (36,1), (37,8), (69,1)]]
  upper := #[
    0x1,
    0x20,
    0x1000000000000000000000000000000000000000000000000000000000000000000100,
    0x2000000000000000000000000000000001000000000000000000000000000000002000,
    0x8000000000000000000000000000000030000000000000000000000000000000080000,
    0x7000000070000000000000000000000400000000000000000000000000000000700000,
    0x2000000,
    0x1000000700000000000000000000000000000000000000000000000000010000000,
    0x4000000000000040000000000000000000000000000000000000000400000000,
    0x5000000000,
    0x2000000000000000000000000000000000000000000000000000000020000000000,
    0x26000000000000000000000000000000000000000000000000000600000000000,
    0x600000000000000000000000000000000000000000000000008000000000000,
    0x2502000000000000000000000000000000000000000000000000020000000000000,
    0x2000000002600000000000000000000000000000000000000000200000000000000,
    0x1006000000000000000000000000000000000000000000001000000000000000,
    0x100000000000000000000000000000000000000000000000000010000000000000000,
    0x200000000300000000000000000000000000000000000000000200000000000000000,
    0x800000000000000000000000000000000000000000000000008000000000000000000,
    0x700000000000010000000000000000000000000000000000070000000000000000000,
    0x200000000000000000000000000000100000000000000000000,
    0x30020000000000002000000000000000000000000000003000000000000000000000,
    0x120000000020000000000000000000000000000040000000000000000000000,
    0x600000000000000000000000000000000000000000100000000000000000000000,
    0x80010000800000000000000000000000000001000000000000000000000000,
    0x22000002000000000000000000000000000020000000000000000000000000,
    0x100000000000000001000000000000000200000000000000000000000000,
    0x10000000000000000010000010000000000000001000000000000000000000000000,
    0x300000000000000000100000000000000040000000000000000000000000000,
    0x30003000000000000000700000000000000000000000000000,
    0x534000000000040000000000000003000000000000000000000000000000,
    0x10100000000000000030000000000000000000000000000000,
    0x40110000000000000000000000007000000400000000000000000000000000000000,
    0x100086000000000000000060000008000000000000000000000000000000000,
    0x30060006000000000002000000000000030000000000000000000000000000000000,
    0x700007042000000000000000200000400000000000000000000000000000000000,
    0x2000000000000000000000000000000000000,
    0x70000000000000000000000000000000000000,
    0x30000000000000000300000000000000000000000000000000000000,
    0x2752000000000000000000000002000000000000000000000000000000000000000,
    0x5000400007100000000000000050000000000000000000000000000000000000000,
    0x6206008003100000000000000600000000000000000000000000000000000000000,
    0x2000000700000000000000002000000000000000000000000000000000000000000,
    0x87000000000000050000070000000000000000000000000000000000000000000,
    0x200000000000000000300000000000000000000000000000000000000000000,
    0x2702000700000000010002000000000000000000000000000000000000000000000,
    0x8000000604700000000080000000000000000000000000000000000000000000000,
    0x3004000000000060300000000000000000000000000000000000000000000000,
    0x45401000000000005000000000000000000000000000000000000000000000000,
    0x108008000000000000080000000000000000000000000000000000000000000000000,
    0x1000000000000000000100000000000000000000000000000000000000000000000000,
    0x5000000000000000005000000000000000000000000000000000000000000000000000,
    0x6000000030000020060000000000000000000000000000000000000000000000000000,
    0x407000020147120200000000000000000000000000000000000000000000000000000,
    0x6000000030000046000000000000000000000000000000000000000000000000000000,
    0x5600000250000040000000000000000000000000000000000000000000000000000000,
    0x7000700414600000000000000000000000000000000000000000000000000000000,
    0x7308000660518000000000000000000000000000000000000000000000000000000000,
    0x22077102750000000000000000000000000000000000000000000000000000000000,
    0x2102000000200000000000000000000000000000000000000000000000000000000000,
    0x60086702000000000000000000000000000000000000000000000000000000000000,
    0x8008000440000000000000000000000000000000000000000000000000000000000000,
    0x5367027700000000000000000000000000000000000000000000000000000000000000,
    0x1013883000000000000000000000000000000000000000000000000000000000000000,
    0x5738360000000000000000000000000000000000000000000000000000000000000000,
    0x318400000000000000000000000000000000000000000000000000000000000000000,
    0x4257000000000000000000000000000000000000000000000000000000000000000000,
    0x7640000000000000000000000000000000000000000000000000000000000000000000,
    0x1700000000000000000000000000000000000000000000000000000000000000000000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000]

private def deficientFast : FastFactor 69 where
  rows := #[15, 23, 27, 51, 83, 147, 29, 53, 85, 149, 57, 89, 153, 113, 177, 209, 30, 54, 86, 150, 58, 90, 154, 114, 178, 210, 60, 92, 156, 116, 180, 212, 120, 184, 216, 240, 39, 71, 135, 77, 141, 105, 169, 101, 165, 197, 225, 45, 201, 43, 75, 139, 46, 78, 166, 198, 99, 163, 195, 102, 142, 106, 108, 204, 202, 228, 226, 232, 170]
  cols := #[(4,7), (3,7), (2,11), (2,35), (2,67), (2,131), (1,13), (1,37), (1,69), (1,133), (1,41), (1,73), (1,137), (1,97), (1,161), (1,193), (0,14), (0,38), (0,70), (0,134), (0,42), (0,74), (0,138), (0,98), (0,162), (0,194), (0,44), (0,76), (0,140), (0,100), (0,164), (0,196), (0,104), (0,168), (0,200), (0,224), (3,35), (3,67), (3,131), (1,76), (1,140), (1,104), (1,168), (1,100), (1,164), (1,196), (1,224), (1,44), (1,200), (2,42), (2,74), (2,138), (6,56), (5,28), (2,162), (2,194), (2,98), (2,161), (2,193), (3,112), (5,152), (0,56), (0,88), (1,25), (0,28), (7,52), (3,37), (2,49), (0,22)]
  lower := #[
    [(0,1)],
    [(1,1)],
    [(2,1)],
    [(3,1)],
    [(4,1)],
    [(5,1)],
    [(6,1)],
    [(7,1)],
    [(8,1)],
    [(9,1)],
    [(10,1)],
    [(11,1)],
    [(12,1)],
    [(13,1)],
    [(14,1)],
    [(15,1)],
    [(16,1)],
    [(17,1)],
    [(18,1)],
    [(19,1)],
    [(20,1)],
    [(21,1)],
    [(22,1)],
    [(23,1)],
    [(24,1)],
    [(25,1)],
    [(26,1)],
    [(27,1)],
    [(28,1)],
    [(29,1)],
    [(30,1)],
    [(31,1)],
    [(32,1)],
    [(33,1)],
    [(34,1)],
    [(35,1)],
    [(0,1), (1,1), (36,1)],
    [(0,4), (1,5), (37,1)],
    [(0,3), (1,7), (38,1)],
    [(6,5), (8,3), (11,8), (39,1)],
    [(6,7), (9,8), (12,6), (40,1)],
    [(10,1), (11,5), (13,1), (41,1)],
    [(10,1), (12,4), (14,6), (42,1)],
    [(7,2), (8,4), (13,1), (43,1)],
    [(7,8), (9,6), (14,5), (44,1)],
    [(8,1), (9,3), (15,6), (45,1)],
    [(13,6), (14,4), (15,2), (46,1)],
    [(6,1), (7,2), (10,1), (47,1)],
    [(11,4), (12,6), (15,4), (48,1)],
    [(2,1), (3,2), (36,2), (49,1)],
    [(2,5), (4,3), (37,7), (50,1)],
    [(2,7), (5,8), (38,3), (51,1)],
    [(16,1), (17,2), (20,1), (26,2), (47,2), (49,1), (52,1)],
    [(16,5), (18,3), (21,8), (27,5), (39,1), (50,5), (53,1)],
    [(17,8), (19,6), (24,5), (30,8), (44,7), (54,1)],
    [(18,1), (19,3), (25,6), (31,3), (45,5), (55,1)],
    [(3,2), (4,4), (36,1), (37,8), (56,1)],
    [(3,8), (5,6), (36,7), (38,4), (54,2), (57,1)],
    [(4,1), (5,3), (37,5), (38,1), (55,6), (58,1)],
    [(17,2), (18,4), (23,1), (29,6), (43,8), (56,3), (59,1)],
    [(16,7), (19,8), (22,6), (28,1), (40,6), (51,4), (53,7), (60,1)],
    [(20,1), (21,5), (23,1), (32,8), (41,3), (49,5), (50,8), (56,7), (61,1)],
    [(26,6), (27,3), (29,8), (32,5), (39,2), (41,8), (43,6), (47,1), (52,4), (53,1), (59,8), (61,2), (62,1)],
    [(27,6), (28,4), (31,1), (34,2), (39,6), (40,4), (45,2), (48,1), (58,2), (60,5), (63,1)],
    [(21,4), (22,6), (25,4), (34,4), (48,4), (50,8), (51,3), (55,5), (60,8), (62,4), (63,7), (64,1)],
    [(29,1), (30,5), (31,8), (35,8), (43,1), (44,5), (45,8), (46,4), (57,2), (58,8), (59,8), (65,1)],
    [(23,6), (24,4), (25,2), (35,1), (46,1), (54,4), (55,6), (56,3), (59,3), (65,8), (66,1)],
    [(32,4), (33,7), (34,7), (35,5), (41,2), (42,6), (46,6), (48,6), (52,5), (57,5), (58,3), (59,7), (60,6), (61,6), (62,5), (67,1)],
    [(20,1), (22,4), (24,6), (33,5), (42,8), (49,7), (51,6), (52,3), (54,1), (61,7), (62,7), (63,4), (64,5), (66,6), (68,1)]]
  upper := #[
    0x1,
    0x20,
    0x100,
    0x20000000000000000000000000000001000000000000000000000000000000002000,
    0x30000000000000000000000000000000080000,
    0x800000000000000000000000000000000600000,
    0x2000000000200000000000000000000000000000000000000000000002000000,
    0x2200000000000000000000000000000000000000000000000000000000010000000,
    0x400000000,
    0x3000000000,
    0x10002000000000040000000000000000000000000000000000000000020000000000,
    0x6000000000000000000000000000000000000000000000000000600000000000,
    0x4006000000000000000000000000000000000000000000000004000000000000,
    0x50000000800000000000000000000000000000000000000000000020000000000000,
    0x10000000001000000000000000000000000000000000000000000500000000000000,
    0x30000000000000000000000000000000000000000006000000000000000,
    0x100010000000000100000000000000000000000000000000000010000000000000000,
    0x200500000000000000000000000000000000000000000000000200000000000000000,
    0x800000000000000000000000000000000000000000000000008000000000000000000,
    0x600000000000000000000000000000000000000000000000060000000000000000000,
    0x10000000070020000000000000000000000000000100000000000000000000,
    0x300000000000200000000000000000000000000003000000000000000000000,
    0x7000000002000000000000000000000000000080000000000000000000000,
    0x500600000000000000000000000000000000100000000000000000000000,
    0x7000000000000000000000000000007000000000000000000000000,
    0x10000000000000000000000000000030000000000000000000000000,
    0x420020000000010000100000000000000000000200000000000000000000000000,
    0x10100000000200000000000001000000000001000000000000000000000000000,
    0x70008000000800000000000010000000000070000000000000000000000000000,
    0x500000200000000000000030000000000000700000000000000000000000000000,
    0x500000000000002000000000000000000000000000000,
    0x2000000000000060000000000000000000000000000000,
    0x440000000000000000000700000000400000000000000000000000000000000,
    0x30000000080000000005000000003000000000000000000000000000000000,
    0x304000000000007000000000000030000000000000000000000000000000000,
    0x400000000000060000000000600000000000000000000000000000000000,
    0x2000000000000000000000000000002000000000000000000000000000000000000,
    0x70000000000000000000000000000000000000,
    0x500000000000000000000000000000000000000,
    0x7000000000500000000000007000000000000000000000000000000000000000,
    0x5008000000700000000000050000000000000000000000000000000000000000,
    0x60002000400000080000000000200000000000000000000000000000000000000000,
    0x50002007001000080000000002000000000000000000000000000000000000000000,
    0x75200000400000000000000020000000000000000000000000000000000000000000,
    0x71800000007000000000000800000000000000000000000000000000000000000000,
    0x40000000000004000000000000000000000000000000000000000000000,
    0x60000000581000000000030000000000000000000000000000000000000000000000,
    0x22202000000000180000200000000000000000000000000000000000000000000000,
    0x5008080000000005000000000000000000000000000000000000000000000000,
    0x22000000000000000010000000000000000000000000000000000000000000000000,
    0x500000000000000000000000000000000000000000000000000,
    0x7000000000000000000000000000000000000000000000000000,
    0x100812010000000020000000000000000000000000000000000000000000000000000,
    0x500055500000000700000000000000000000000000000000000000000000000000000,
    0x445000000004008000000000000000000000000000000000000000000000000000000,
    0x800000000060030000000000000000000000000000000000000000000000000000000,
    0x21000000000100000000000000000000000000000000000000000000000000000000,
    0x400000000008000000000000000000000000000000000000000000000000000000000,
    0x500000000040000000000000000000000000000000000000000000000000000000000,
    0x100200000300000000000000000000000000000000000000000000000000000000000,
    0x300036808000000000000000000000000000000000000000000000000000000000000,
    0x47003110000000000000000000000000000000000000000000000000000000000000,
    0x766366200000000000000000000000000000000000000000000000000000000000000,
    0x400084000000000000000000000000000000000000000000000000000000000000000,
    0x777520000000000000000000000000000000000000000000000000000000000000000,
    0x285700000000000000000000000000000000000000000000000000000000000000000,
    0x886000000000000000000000000000000000000000000000000000000000000000000,
    0x820000000000000000000000000000000000000000000000000000000000000000000,
    0x800000000000000000000000000000000000000000000000000000000000000000000]

private def firstTailCode (r : Fin 2) (i : Fin 5) : ℕ := ((orbitRep r)[i.val]!).1.val
private def secondTailCode (r : Fin 2) (i : Fin 5) : ℕ := ((orbitRep r)[i.val]!).2.val

private theorem fullIndicesFast : fullFast.validIndicesFast = true := by decide
private theorem fullUpperOk : fullFast.upperOk = true := by decide

private def fullRowSlice (k : ℕ) : List (Fin 70) :=
  ((List.finRange 70).drop (10 * k)).take 10

private theorem fullRows0 : (fullRowSlice 0).all (fullFast.validRowFast (firstTailCode 0) (secondTailCode 0)) = true := by decide
private theorem fullRows1 : (fullRowSlice 1).all (fullFast.validRowFast (firstTailCode 0) (secondTailCode 0)) = true := by decide
private theorem fullRows2 : (fullRowSlice 2).all (fullFast.validRowFast (firstTailCode 0) (secondTailCode 0)) = true := by decide
private theorem fullRows3 : (fullRowSlice 3).all (fullFast.validRowFast (firstTailCode 0) (secondTailCode 0)) = true := by decide
private theorem fullRows4 : (fullRowSlice 4).all (fullFast.validRowFast (firstTailCode 0) (secondTailCode 0)) = true := by decide
private theorem fullRows5 : (fullRowSlice 5).all (fullFast.validRowFast (firstTailCode 0) (secondTailCode 0)) = true := by decide
private theorem fullRows6 : (fullRowSlice 6).all (fullFast.validRowFast (firstTailCode 0) (secondTailCode 0)) = true := by decide

private theorem fullRowSlice_cover :
    List.finRange 70 =
      fullRowSlice 0 ++ fullRowSlice 1 ++ fullRowSlice 2 ++ fullRowSlice 3 ++
      fullRowSlice 4 ++ fullRowSlice 5 ++ fullRowSlice 6 := by decide

private theorem fullRowsFast : ∀ i : Fin 70,
    fullFast.validRowFast (firstTailCode 0) (secondTailCode 0) i = true := by
  have hall : (List.finRange 70).all (fullFast.validRowFast (firstTailCode 0) (secondTailCode 0)) = true := by
    rw [fullRowSlice_cover]
    simp only [List.all_append, fullRows0, fullRows1, fullRows2, fullRows3, fullRows4, fullRows5, fullRows6, Bool.and_self]
  exact fun i => List.all_eq_true.mp hall i (List.mem_finRange i)

private theorem deficientIndicesFast : deficientFast.validIndicesFast = true := by decide
private theorem deficientUpperOk : deficientFast.upperOk = true := by decide

private def defRowSlice (k : ℕ) : List (Fin 69) :=
  ((List.finRange 69).drop (10 * k)).take 10

private theorem defRows0 : (defRowSlice 0).all (deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1)) = true := by decide
private theorem defRows1 : (defRowSlice 1).all (deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1)) = true := by decide
private theorem defRows2 : (defRowSlice 2).all (deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1)) = true := by decide
private theorem defRows3 : (defRowSlice 3).all (deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1)) = true := by decide
private theorem defRows4 : (defRowSlice 4).all (deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1)) = true := by decide
private theorem defRows5 : (defRowSlice 5).all (deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1)) = true := by decide
private theorem defRows6 : (defRowSlice 6).all (deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1)) = true := by decide

private theorem defRowSlice_cover :
    List.finRange 69 =
      defRowSlice 0 ++ defRowSlice 1 ++ defRowSlice 2 ++ defRowSlice 3 ++
      defRowSlice 4 ++ defRowSlice 5 ++ defRowSlice 6 := by decide

private theorem deficientRowsFast : ∀ i : Fin 69,
    deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1) i = true := by
  have hall : (List.finRange 69).all (deficientFast.validRowFast (firstTailCode 1) (secondTailCode 1)) = true := by
    rw [defRowSlice_cover]
    simp only [List.all_append, defRows0, defRows1, defRows2, defRows3, defRows4, defRows5, defRows6, Bool.and_self]
  exact fun i => List.all_eq_true.mp hall i (List.mem_finRange i)

/-- The two representative Chowdhury matrices have rank at least 70 and 69,
as certified by square submatrices of those sizes. -/
theorem orbitRep_rank_lower (r : Fin 2) :
    (if r = 0 then 70 else 69) ≤ (chowdhury (b:=4) (orbitFrame (orbitRep r)) 1).rank := by
  fin_cases r
  · exact fullFast.toRankFactor.rank_lower _ _
      (fullFast.validIndices_of_fast fullIndicesFast)
      (fun i => fullFast.validRow_of_fast (firstTailCode 0) (secondTailCode 0)
        (fun k => ((orbitRep 0)[k.val]!).1.isLt) (fun k => ((orbitRep 0)[k.val]!).2.isLt)
        rfl fullUpperOk i (fullRowsFast i))
  · exact deficientFast.toRankFactor.rank_lower _ _
      (deficientFast.validIndices_of_fast deficientIndicesFast)
      (fun i => deficientFast.validRow_of_fast (firstTailCode 1) (secondTailCode 1)
        (fun k => ((orbitRep 1)[k.val]!).1.isLt) (fun k => ((orbitRep 1)[k.val]!).2.isLt)
        rfl deficientUpperOk i (deficientRowsFast i))

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
