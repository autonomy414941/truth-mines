module

public import TruthMines.Results.MolsSmallOrderBounds.LinearProjection

/-!
# 16 mutually orthogonal Latin squares from pairs of field labels

Give each column two labels in the prime field. In the signed construction the
labels are opposites and the character of a difference reads one endpoint's
bit. Here we also allow the character to read the XOR of the two bits. This
works even when -1 is a square, as in the certificates below.

For each pair we check every nonzero vector in the kernel of the coarse
difference. Along such a vector the two bits change by known amounts.
Testing four starting bit pairs suffices to prove that the character separates
all collisions. See PairedLabels.md for the search and comparison with earlier bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MolsSmallOrderBounds.Paired

open Signed

variable {q : ℕ} [Fact (Nat.Prime q)]

/-- The first and second labels of a column correspond to bits zero and one. -/
abbrev Labels (q : ℕ) := Fin 18 → ZMod q × ZMod q

def label (a : Labels q) (i : Fin 18) (b : Bool) : ZMod q :=
  if b then (a i).2 else (a i).1

def character (a : Labels q) (i j : Fin 18) (b c : Bool) : ZMod q :=
  (label a i b - label a j c) ^ (q / 2)

variable (P : LinearProjection) (a : Labels q)

/-- Test the fine differences and the effect of every possible coarse collision. -/
def checkPair (i j : Fin 18) : Bool :=
  decide (∀ b c : Bool, label a i b ≠ label a j c) &&
    (List.range 32).all fun n =>
      let d := unpack n
      n == 0 || decide (P.coarse i d ≠ P.coarse j d) ||
        decide (∀ b c : Bool,
          character a i j b c ≠ character a i j (b ^^ P.bit i d) (c ^^ P.bit j d))

def check (P : LinearProjection) (a : Labels q) : Bool :=
  (List.finRange 18).all fun i =>
    (List.finRange 18).all fun j => if i < j then checkPair P a i j else true

def entry (p : Bits × Fin (q / 2)) (i : Fin 18) : High × ZMod q :=
  (P.coarse i p.1, scale p.2 * label a i (P.bit i p.1))

private lemma character_of_difference (hm : 2 * (q / 2) = q - 1)
    (p : Bits × Fin (q / 2)) (i j : Fin 18) :
    ((entry P a p i).2 - (entry P a p j).2) ^ (q / 2) =
      character a i j (P.bit i p.1) (P.bit j p.1) := by
  dsimp only [entry, character]
  rw [← mul_sub, mul_pow, scale_power hm, one_mul]

private lemma pair (hm : 2 * (q / 2) = q - 1) {i j : Fin 18} (h : checkPair P a i j = true) :
    (∀ p, (entry P a p i).2 - (entry P a p j).2 ≠ 0) ∧
    Function.Injective (fun p => entry P a p i - entry P a p j) := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn (r : Bits) : label a i (P.bit i r) - label a j (P.bit j r) ≠ 0 :=
    sub_ne_zero.mpr (h.1 _ _)
  constructor
  · rintro ⟨r,t⟩
    dsimp only [entry]
    rw [← mul_sub]
    refine mul_ne_zero ?_ (hn r)
    intro he
    have hp := (Fact.out : Nat.Prime q).two_le
    have ht := scale_power hm t
    rw [he, zero_pow (show q / 2 ≠ 0 by omega)] at ht
    exact zero_ne_one ht
  rintro ⟨r,t⟩ ⟨s,v⟩ he
  have hc : P.coarse i r - P.coarse j r = P.coarse i s - P.coarse j s :=
    congrArg Prod.fst he
  have hf : (entry P a (r,t) i).2 - (entry P a (r,t) j).2 =
      (entry P a (s,v) i).2 - (entry P a (s,v) j).2 := congrArg Prod.snd he
  have hrs : r = s := by
    by_contra hne
    have hz : P.coarse i (r - s) = P.coarse j (r - s) := by
      rw [P.coarse_sub, P.coarse_sub, ← sub_eq_zero, sub_sub_sub_comm, hc, sub_self]
    obtain ⟨hl,hu⟩ := LinearProjection.unpack_pack (r - s)
    have hd : pack (r - s) ≠ 0 := by
      intro heq
      rw [heq] at hu
      exact hne (sub_eq_zero.mp hu.symm)
    have test := List.all_eq_true.mp h.2 _ (List.mem_range.mpr hl)
    simp only [Bool.or_eq_true, beq_iff_eq, hd, hu, hz, decide_eq_true_eq, ne_eq,
      not_true_eq_false, false_or] at test
    have hx := test (P.bit i r) (P.bit j r)
    have cancel : ∀ b c : Bool, (b ^^ (b ^^ c)) = c := by decide
    rw [P.bit_sub, P.bit_sub, cancel, cancel] at hx
    have hp := congrArg (fun z => z ^ (q / 2)) hf
    rw [character_of_difference P a hm, character_of_difference P a hm] at hp
    exact hx hp
  subst s
  dsimp only [entry] at hf
  rw [← mul_sub, ← mul_sub] at hf
  exact Prod.ext rfl (scale_inj hm (mul_right_cancel₀ (hn r) hf))

/-- Develop by the nonzero squares, translate, and fill the holes of size 17. -/
theorem lower_bound (hq : q % 2 = 1) (ha : check P a = true) :
    16 ≤ maxMOLS (16 * q + 1) := by
  have hp := (Fact.out : Nat.Prime q).two_le
  have hm : 2 * (q / 2) = q - 1 := by omega
  have ordered (i j : Fin 18) (hij : i < j) : checkPair P a i j = true := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp ha i (List.mem_finRange i))
      j (List.mem_finRange j)
    simpa only [hij, ↓reduceIte] using h
  have good (i j : Fin 18) (hij : i ≠ j) :
      (∀ p, (entry P a p j).2 - (entry P a p i).2 ≠ 0) ∧
      Function.Injective (fun p => entry P a p j - entry P a p i) := by
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨hn,hi⟩ := pair P a hm (ordered i j h)
      refine ⟨fun p he => hn p (sub_eq_zero.mpr (sub_eq_zero.mp he).symm), ?_⟩
      intro p t he
      apply hi
      simpa only [neg_sub] using congrArg Neg.neg he
    · exact pair P a hm (ordered j i h)
  let eK : High ≃ Fin 16 := Fintype.equivFinOfCardEq (by
    simp [High, Fintype.card_prod, ZMod.card])
  let eF := Fintype.equivFinOfCardEq (ZMod.card q)
  have hr : Fintype.card (Bits × Fin (q / 2)) = 16 * (q - 1) := by
    simp only [Bits, High, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega
  let A := rdmPuncturedHoleOA (by omega) eK eF hr (entry P a)
    (fun i j hij => (good i j hij).1) (fun i j hij => (good i j hij).2)
    hole (0,0) hole_zero
  exact A.le_maxMOLS (by omega)

private def projection461 : LinearProjection where
  rows := ![(15, 24, 17, 3), (22, 23, 14, 29), (3, 22, 12, 24), (9, 6, 13, 26),
           (11, 2, 5, 10), (21, 1, 2, 5), (4, 26, 20, 9), (25, 15, 31, 30),
           (31, 17, 3, 7), (0, 0, 0, 0), (19, 31, 30, 28), (10, 16, 1, 2),
           (6, 30, 28, 25), (5, 8, 16, 1), (20, 19, 6, 13), (12, 14, 29, 27),
           (14, 10, 21, 11), (13, 28, 25, 19)]
  mask := ![29, 7, 11, 15, 28, 26, 3, 12, 30, 31, 23, 10, 11, 21, 29, 7, 6, 22]

set_option maxHeartbeats 4000000 in
theorem maxMOLS_7377_ge_16_aux : 16 ≤ maxMOLS 7377 := by
  let : Fact (Nat.Prime 461) := ⟨by decide +kernel⟩
  exact lower_bound (q := 461) projection461
    ![(67, 289), (19, 364), (64, 425), (121, 381), (158, 213), (141, 376),
      (296, 366), (6, 77), (61, 393), (378, 411), (211, 260), (131, 183),
      (185, 309), (261, 325), (176, 406), (278, 330), (101, 283), (35, 382)]
    (by decide) (by decide +kernel)

private def projection521 : LinearProjection where
  rows := ![(2, 4, 8, 16), (7, 12, 24, 17), (3, 22, 12, 24), (30, 3, 7, 15),
           (16, 9, 18, 4), (8, 20, 9, 18), (23, 5, 10, 21), (21, 1, 2, 5),
           (5, 8, 16, 1), (10, 16, 1, 2), (11, 2, 5, 10), (24, 29, 27, 22),
           (26, 25, 19, 6), (4, 26, 20, 9), (12, 14, 29, 27), (14, 10, 21, 11),
           (29, 21, 11, 23), (31, 0, 23, 25)]
  mask := ![5, 18, 16, 8, 4, 11, 24, 19, 25, 8, 10, 1, 2, 11, 29, 20, 30, 15]

set_option maxHeartbeats 4000000 in
theorem maxMOLS_8337_ge_16_aux : 16 ≤ maxMOLS 8337 := by
  let : Fact (Nat.Prime 521) := ⟨by decide +kernel⟩
  exact lower_bound (q := 521) projection521
    ![(151, 452), (263, 313), (128, 289), (231, 415), (51, 378), (333, 424),
      (161, 233), (283, 440), (166, 317), (163, 179), (173, 259), (54, 357),
      (164, 467), (264, 298), (387, 486), (241, 374), (30, 330), (293, 71)]
    (by decide) (by decide +kernel)

end TruthMines.Results.MolsSmallOrderBounds.Paired
