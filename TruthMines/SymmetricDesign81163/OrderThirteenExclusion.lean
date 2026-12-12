/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TruthMines.SymmetricDesign81163.OrderThirteenOrbit
import TruthMines.SymmetricDesign81163.OrderThirteenKernelSoundness
import Mathlib.Data.Nat.Factorization.Basic
import TruthMines.SymmetricDesign81163.OrderThirteenPairZeroThree
import TruthMines.SymmetricDesign81163.OrderThirteenPairZeroThirteenJoin
import TruthMines.SymmetricDesign81163.OrderThirteenPairZeroSeventeenJoin
import TruthMines.SymmetricDesign81163.OrderThirteenPairZeroEighteenRowFourHigh
import TruthMines.SymmetricDesign81163.OrderThirteenPairOneThreeJoinHigh
import TruthMines.SymmetricDesign81163.OrderThirteenPairOneSevenJoinHigh
import TruthMines.SymmetricDesign81163.OrderThirteenPairOneThirteenJoin
import TruthMines.SymmetricDesign81163.OrderThirteenPairOneFourteenJoin
import TruthMines.SymmetricDesign81163.OrderThirteenPairTwoThirteenJoinHigh

set_option autoImplicit false

/-!
# Exclusion of Order-`13` Automorphisms and Exact `2^α · 3^β · 5^γ` Group Order Spectrum

Combines the `6 × 6` cyclic `ZMod 13` orbit matrix reduction (`OrderThirteenOrbit`), the
zero-Mathlib pure-kernel radix-trie soundness proof (`OrderThirteenKernelSoundness`), and the `9`
pure-kernel `decide +kernel` pair certificates covering all `490` canonical Row-`3` orbits across
`9` shared `(p₁, p₂)` column pairs to prove unconditionally:

* `not_isOrder13OrbitMatrix`: no `6 × 6` subset matrix over `ZMod 13` satisfies
  `IsOrder13OrbitMatrix`.
* `no_order_thirteen_automorphism` and `not_thirteen_dvd_card_aut`: `13 ∤ |Aut(D)|` for every
  symmetric `2-(81, 16, 3)` design `D`.
* `prime_dvd_card_aut_iff`: every prime dividing `|Aut(D)|` belongs to `{2, 3, 5}`.
* `card_aut_eq_two_pow_mul_three_pow_mul_five_pow`: `|Aut(D)| = 2^α · 3^β · 5^γ` with `γ ≤ 1`,
  sharpening Theorem 1.4 of Abdollahi, Maimani, and Torabi (*Utilitas Mathematica* **78**, 2009,
  243–250; `arXiv:0705.0194`) by eliminating the prime `13` (`σ = 0`).
-/

namespace TruthMines.SymmetricDesign81163

open scoped BigOperators
open KernelEngine

private theorem ite_pos' {α : Sort _} {P : Prop} [hdec : Decidable P] (h : P) (a b : α) :
    ite P a b = a := by
  cases hdec with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_neg' {α : Sort _} {P : Prop} [hdec : Decidable P] (h : ¬ P) (a b : α) :
    ite P a b = b := by
  cases hdec with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

section CertifiedBatchDispatch

private def hasOrbit (i0 j3 i4 : Nat) : BTree (Nat × Nat × Nat) → Bool
  | .empty => false
  | .leaf (x0, xj3, xi4) => (x0 == i0) && (xj3 == j3) && (xi4 == i4)
  | .branch l r =>
      match hasOrbit i0 j3 i4 l with
      | true => true
      | false => hasOrbit i0 j3 i4 r

private theorem hasOrbit_iff (i0 j3 i4 : Nat)
    (t : BTree (Nat × Nat × Nat)) :
    hasOrbit i0 j3 i4 t = true ↔ t.Mem (i0, j3, i4) := by
  induction t with
  | empty =>
      simp [hasOrbit, BTree.Mem]
  | leaf e =>
      rcases e with ⟨x0, xj3, xi4⟩
      dsimp [hasOrbit, BTree.Mem]
      constructor
      · intro h
        rcases Bool.and_eq_true_iff.1 h with ⟨h12, h3⟩
        rcases Bool.and_eq_true_iff.1 h12 with ⟨h1, h2⟩
        rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3]
      · intro heq
        cases heq
        simp
  | branch l r ihl ihr =>
      dsimp [hasOrbit, BTree.Mem]
      cases hl : hasOrbit i0 j3 i4 l with
      | true =>
          simp only [true_iff]
          exact Or.inl (ihl.1 hl)
      | false =>
          rw [ihr]
          constructor
          · exact Or.inr
          · rintro (hml | hmr)
            · have ht := ihl.2 hml
              rw [hl] at ht
              contradiction
            · exact hmr

def allCertifiedBatches : List (Nat × Nat × BTree (Nat × Nat × Nat)) :=
  [
    (0, 3, PairZeroThree.orbitsTree),
    (0, 13, PairZeroThirteen.orbitsTree),
    (0, 17, PairZeroSeventeen.orbitsTree),
    (0, 18, PairZeroEighteen.orbitsTree),
    (1, 3, PairOneThree.orbitsTree),
    (1, 7, PairOneSeven.orbitsTree),
    (1, 13, PairOneThirteen.orbitsTree),
    (1, 14, PairOneFourteen.orbitsTree),
    (2, 13, PairTwoThirteen.orbitsTree)]

private theorem certified_batch_refuted
    {p1 p2 : Nat} {orbT : BTree (Nat × Nat × Nat)}
    (hmem : (p1, p2, orbT) ∈ allCertifiedBatches)
    {i0 j3 i4 : Nat} (horb : orbT.Mem (i0, j3, i4))
    (c : OrbitCompletion) (hc : ValidOrbitCompletion i0 p1 p2 j3 i4 c) : False := by
  simp only [allCertifiedBatches, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rcases h0 with ⟨rfl, rfl, rfl⟩
    exact PairZeroThree.pair_refuted horb c hc
  · rcases h1 with ⟨rfl, rfl, rfl⟩
    exact PairZeroThirteen.pair_refuted horb c hc
  · rcases h2 with ⟨rfl, rfl, rfl⟩
    exact PairZeroSeventeen.pair_refuted horb c hc
  · rcases h3 with ⟨rfl, rfl, rfl⟩
    exact PairZeroEighteen.pair_refuted horb c hc
  · rcases h4 with ⟨rfl, rfl, rfl⟩
    exact PairOneThree.pair_refuted horb c hc
  · rcases h5 with ⟨rfl, rfl, rfl⟩
    exact PairOneSeven.pair_refuted horb c hc
  · rcases h6 with ⟨rfl, rfl, rfl⟩
    exact PairOneThirteen.pair_refuted horb c hc
  · rcases h7 with ⟨rfl, rfl, rfl⟩
    exact PairOneFourteen.pair_refuted horb c hc
  · rcases h8 with ⟨rfl, rfl, rfl⟩
    exact PairTwoThirteen.pair_refuted horb c hc

private theorem assignedOrbits_covered_check :
    assignedOrbits.all (fun (i0, p1, p2, j3, i4) =>
      allCertifiedBatches.any (fun (q1, q2, orbT) =>
        (q1 == p1) && (q2 == p2) && hasOrbit i0 j3 i4 orbT)) = true := by
  decide +kernel

theorem assignedOrbit_refuted {i0 p1 p2 j3 i4 : Nat}
    (hm : (i0, p1, p2, j3, i4) ∈ assignedOrbits)
    (c : OrbitCompletion) : ¬ ValidOrbitCompletion i0 p1 p2 j3 i4 c := by
  intro hc
  have hany := (List.all_eq_true.1 assignedOrbits_covered_check) (i0, p1, p2, j3, i4) hm
  obtain ⟨⟨q1, q2, orbT⟩, hbatch_mem, hmatch⟩ := List.any_eq_true.1 hany
  dsimp only at hmatch
  rcases Bool.and_eq_true_iff.1 hmatch with ⟨hq12, hhas⟩
  rcases Bool.and_eq_true_iff.1 hq12 with ⟨hq1, hq2⟩
  have eq1 : q1 = p1 := eq_of_beq hq1
  have eq2 : q2 = p2 := eq_of_beq hq2
  subst eq1; subst eq2
  exact certified_batch_refuted hbatch_mem ((hasOrbit_iff i0 j3 i4 orbT).1 hhas) c hc

end CertifiedBatchDispatch

section PureMaskBridge

private def pow2 (k : Nat) : Nat := 2 ^ k

private def bitAt (m k : Nat) : Nat := (m / pow2 k) % 2

private def packBits13 (f : Nat → Nat) : Nat :=
  f 0 + 2 * (f 1 + 2 * (f 2 + 2 * (f 3 + 2 * (f 4 + 2 * (f 5 + 2 * (f 6 +
    2 * (f 7 + 2 * (f 8 + 2 * (f 9 + 2 * (f 10 + 2 * (f 11 + 2 * f 12)))))))))))

private theorem bitAt_packBits13 (f : Nat → Nat) (hf : ∀ k < 13, f k ≤ 1) :
    packBits13 f < 8192 ∧ ∀ k < 13, bitAt (packBits13 f) k = f k := by
  have h0 := hf 0 (by decide); have h1 := hf 1 (by decide); have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide); have h4 := hf 4 (by decide); have h5 := hf 5 (by decide)
  have h6 := hf 6 (by decide); have h7 := hf 7 (by decide); have h8 := hf 8 (by decide)
  have h9 := hf 9 (by decide); have h10 := hf 10 (by decide); have h11 := hf 11 (by decide)
  have h12 := hf 12 (by decide)
  refine ⟨by unfold packBits13; omega, ?_⟩
  intro k hk
  match k with
  | 0 => change (packBits13 f / 1) % 2 = f 0; unfold packBits13; omega
  | 1 => change (packBits13 f / 2) % 2 = f 1; unfold packBits13; omega
  | 2 => change (packBits13 f / 4) % 2 = f 2; unfold packBits13; omega
  | 3 => change (packBits13 f / 8) % 2 = f 3; unfold packBits13; omega
  | 4 => change (packBits13 f / 16) % 2 = f 4; unfold packBits13; omega
  | 5 => change (packBits13 f / 32) % 2 = f 5; unfold packBits13; omega
  | 6 => change (packBits13 f / 64) % 2 = f 6; unfold packBits13; omega
  | 7 => change (packBits13 f / 128) % 2 = f 7; unfold packBits13; omega
  | 8 => change (packBits13 f / 256) % 2 = f 8; unfold packBits13; omega
  | 9 => change (packBits13 f / 512) % 2 = f 9; unfold packBits13; omega
  | 10 => change (packBits13 f / 1024) % 2 = f 10; unfold packBits13; omega
  | 11 => change (packBits13 f / 2048) % 2 = f 11; unfold packBits13; omega
  | 12 => change (packBits13 f / 4096) % 2 = f 12; unfold packBits13; omega
  | _ + 13 => omega

private def setOfMask (m : Nat) : Finset (ZMod 13) :=
  Finset.univ.filter (fun x : ZMod 13 => bitAt m x.val == 1)

private def maskOfSet (A : Finset (ZMod 13)) : Nat :=
  packBits13 (fun k => if (k : ZMod 13) ∈ A then 1 else 0)

def listToSet (xs : List Nat) : Finset (ZMod 13) :=
  (xs.map (fun n : Nat => (n : ZMod 13))).toFinset

private def listMask (xs : List Nat) : Nat :=
  packBits13 (fun k => if xs.contains k then 1 else 0)

private def shiftMask (m c : Nat) : Nat :=
  packBits13 (fun k => bitAt m ((k + 13 - c) % 13))

private def scaleMask (m uInv : Nat) : Nat :=
  packBits13 (fun k => bitAt m ((uInv * k) % 13))

private def maskPopcount (m : Nat) : Nat :=
  bitAt m 0 + bitAt m 1 + bitAt m 2 + bitAt m 3 + bitAt m 4 + bitAt m 5 + bitAt m 6 +
    bitAt m 7 + bitAt m 8 + bitAt m 9 + bitAt m 10 + bitAt m 11 + bitAt m 12

private theorem maskOfSet_lt (A : Finset (ZMod 13)) : maskOfSet A < 8192 :=
  (bitAt_packBits13 _ (fun _ _ => by split <;> omega)).1

private theorem setOfMask_eq_of_bits {m₁ m₂ : Nat}
    (h : ∀ k < 13, bitAt m₁ k = bitAt m₂ k) : setOfMask m₁ = setOfMask m₂ := by
  ext x
  have hx : x.val < 13 := ZMod.val_lt x
  simp [setOfMask, h x.val hx]

private theorem mem_setOfMask_iff (m : Nat) (x : ZMod 13) :
    x ∈ setOfMask m ↔ (bitAt m x.val == 1) = true := by
  simp [setOfMask]

private theorem setOfMask_maskOfSet (A : Finset (ZMod 13)) :
    setOfMask (maskOfSet A) = A := by
  have hbits := (bitAt_packBits13 (fun k => if (k : ZMod 13) ∈ A then 1 else 0)
    (fun _ _ => by split <;> omega)).2
  ext x
  have hx_lt : x.val < 13 := ZMod.val_lt x
  rw [mem_setOfMask_iff]
  dsimp only [maskOfSet]
  rw [hbits x.val hx_lt, ZMod.natCast_zmod_val x]
  by_cases hmem : x ∈ A <;> simp [hmem]

private theorem setOfMask_listMask {xs : List Nat} (hxs : ∀ n ∈ xs, n < 13) :
    setOfMask (listMask xs) = listToSet xs := by
  have hbits := (bitAt_packBits13 (fun k => if xs.contains k then 1 else 0)
    (fun _ _ => by split <;> omega)).2
  ext x
  have hx_lt : x.val < 13 := ZMod.val_lt x
  rw [mem_setOfMask_iff]
  simp only [listToSet, List.mem_toFinset, List.mem_map]
  dsimp only [listMask]
  rw [hbits x.val hx_lt]
  constructor
  · intro h
    have hc : xs.contains x.val = true := by
      cases hcon : xs.contains x.val with
      | true => rfl
      | false => rw [hcon] at h; contradiction
    have hmem : x.val ∈ xs := List.contains_iff_mem.1 hc
    exact ⟨x.val, hmem, ZMod.natCast_zmod_val x⟩
  · rintro ⟨n, hn, rfl⟩
    have hn_lt : n < 13 := hxs n hn
    have hval : ((n : ZMod 13)).val = n := Nat.mod_eq_of_lt hn_lt
    rw [hval, ite_pos' (List.contains_iff_mem.2 hn)]
    rfl

private theorem zmod_sub_val {k c : Nat} (hk : k < 13) (hc : c < 13) :
    ((k : ZMod 13) - (c : ZMod 13)).val = (k + 13 - c) % 13 := by
  have h1 : (k : ZMod 13) - (c : ZMod 13) = (((k + 13 - c : Nat) : ZMod 13)) := by
    have hle : c ≤ k + 13 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
    have h13 : ((13 : Nat) : ZMod 13) = 0 := by decide
    rw [h13, add_zero]
  rw [h1, ZMod.val_natCast]

private theorem setOfMask_shiftMask (m : Nat) {c : Nat} (hc : c < 13) :
    setOfMask (shiftMask m c) = shiftFinset (setOfMask m) (c : ZMod 13) := by
  have hbits := (bitAt_packBits13 (fun k => bitAt m ((k + 13 - c) % 13))
    (fun k _ => by unfold bitAt; omega)).2
  ext x
  have hx_lt : x.val < 13 := ZMod.val_lt x
  rw [mem_setOfMask_iff, mem_shiftFinset_iff, mem_setOfMask_iff]
  dsimp only [shiftMask]
  rw [hbits x.val hx_lt]
  have hsub : (x - (c : ZMod 13)).val = (x.val + 13 - c) % 13 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact zmod_sub_val hx_lt hc
  rw [hsub]

private theorem setOfMask_scaleMask (m : Nat) (u : (ZMod 13)ˣ) {uInv : Nat}
    (huInv : ((uInv : ZMod 13)) = (↑u⁻¹ : ZMod 13)) :
    setOfMask (scaleMask m uInv) = scaleFinset (setOfMask m) u := by
  have hbits := (bitAt_packBits13 (fun k => bitAt m ((uInv * k) % 13))
    (fun k _ => by unfold bitAt; omega)).2
  ext x
  have hx_lt : x.val < 13 := ZMod.val_lt x
  rw [mem_setOfMask_iff, mem_scaleFinset_iff, mem_setOfMask_iff]
  dsimp only [scaleMask]
  rw [hbits x.val hx_lt]
  have hmul : ((↑u⁻¹ : ZMod 13) * x).val = (uInv * x.val) % 13 := by
    conv_lhs => rw [← huInv, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast]
  rw [hmul]

private theorem card_setOfMask (m : Nat) : (setOfMask m).card = maskPopcount m := by
  unfold setOfMask
  rw [Finset.card_filter]
  have huniv : (Finset.univ : Finset (ZMod 13)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hb : ∀ k : Nat, (if bitAt m k == 1 then (1 : Nat) else 0) = bitAt m k := by
    intro k; unfold bitAt
    have hlt : (m / pow2 k) % 2 < 2 := Nat.mod_lt _ (by decide)
    match (m / pow2 k) % 2, hlt with
    | 0, _ => rfl
    | 1, _ => rfl
  change (if bitAt m 0 == 1 then 1 else 0) +
    ((if bitAt m 1 == 1 then 1 else 0) +
    ((if bitAt m 2 == 1 then 1 else 0) +
    ((if bitAt m 3 == 1 then 1 else 0) +
    ((if bitAt m 4 == 1 then 1 else 0) +
    ((if bitAt m 5 == 1 then 1 else 0) +
    ((if bitAt m 6 == 1 then 1 else 0) +
    ((if bitAt m 7 == 1 then 1 else 0) +
    ((if bitAt m 8 == 1 then 1 else 0) +
    ((if bitAt m 9 == 1 then 1 else 0) +
    ((if bitAt m 10 == 1 then 1 else 0) +
    ((if bitAt m 11 == 1 then 1 else 0) +
     (if bitAt m 12 == 1 then 1 else 0)))))))))))) = maskPopcount m
  simp only [hb, maskPopcount]
  omega

private def canon3Mask : Nat → Nat
  | 0 => 7
  | 1 => 11
  | 2 => 19
  | 3 => 35
  | 4 => 67
  | 5 => 131
  | 6 => 259
  | 7 => 515
  | 8 => 1027
  | 9 => 2051
  | 10 => 21
  | 11 => 37
  | 12 => 69
  | 13 => 133
  | 14 => 261
  | 15 => 517
  | 16 => 1029
  | 17 => 73
  | 18 => 137
  | 19 => 265
  | 20 => 521
  | 21 => 273
  | _ => 0

private def canon4Mask : Nat → Nat
  | 0 => 15
  | 1 => 23
  | 2 => 39
  | 3 => 71
  | 4 => 135
  | 5 => 263
  | 6 => 519
  | 7 => 1031
  | 8 => 2055
  | 9 => 27
  | 10 => 43
  | 11 => 75
  | 12 => 139
  | 13 => 267
  | 14 => 523
  | 15 => 1035
  | 16 => 2059
  | 17 => 51
  | 18 => 83
  | 19 => 147
  | 20 => 275
  | 21 => 531
  | 22 => 1043
  | 23 => 2067
  | 24 => 99
  | 25 => 163
  | 26 => 291
  | 27 => 547
  | 28 => 1059
  | 29 => 2083
  | 30 => 195
  | 31 => 323
  | 32 => 579
  | 33 => 1091
  | 34 => 2115
  | 35 => 643
  | 36 => 1155
  | 37 => 2179
  | 38 => 1283
  | 39 => 2307
  | 40 => 2563
  | 41 => 85
  | 42 => 149
  | 43 => 277
  | 44 => 533
  | 45 => 1045
  | 46 => 165
  | 47 => 293
  | 48 => 549
  | 49 => 1061
  | 50 => 325
  | 51 => 581
  | 52 => 1093
  | 53 => 1157
  | 54 => 585
  | _ => 0

private theorem canon3Mask_eq_check :
    (List.range 22).all (fun k =>
      (canon3Mask k == listMask (canon3Set k)) &&
      (canon3Set k).all (· < 13)) = true := by
  decide +kernel

private theorem canon4Mask_eq_check :
    (List.range 55).all (fun q =>
      (canon4Mask q == listMask (canon4Set q)) &&
      (canon4Set q).all (· < 13)) = true := by
  decide +kernel

private theorem all3Set_lt13 {a : Nat} : ∀ n ∈ all3Set a, n < 13 := by
  intro n hn
  unfold all3Set shiftSet at hn
  rcases List.mem_map.1 hn with ⟨x, _, rfl⟩
  exact Nat.mod_lt _ (by decide)

private theorem all2Set_lt13 {b : Nat} : ∀ n ∈ all2Set b, n < 13 := by
  intro n hn
  unfold all2Set shiftSet at hn
  rcases List.mem_map.1 hn with ⟨x, _, rfl⟩
  exact Nat.mod_lt _ (by decide)

private theorem shiftSet_lt13 {A : List Nat} {t : Nat} :
    ∀ n ∈ shiftSet A t, n < 13 := by
  intro n hn
  unfold shiftSet at hn
  rcases List.mem_map.1 hn with ⟨x, _, rfl⟩
  exact Nat.mod_lt _ (by decide)

private theorem canon3Set_lt13 {k : Nat} (hk : k < 22) :
    ∀ n ∈ canon3Set k, n < 13 := by
  have h := (List.all_eq_true.1 canon3Mask_eq_check) k (List.mem_range.2 hk)
  intro n hn
  exact of_decide_eq_true ((List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2) n hn)

private theorem canon4Set_lt13 {q : Nat} (hq : q < 55) :
    ∀ n ∈ canon4Set q, n < 13 := by
  have h := (List.all_eq_true.1 canon4Mask_eq_check) q (List.mem_range.2 hq)
  intro n hn
  exact of_decide_eq_true ((List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2) n hn)

private theorem setOfMask_canon3Mask {k : Nat} (hk : k < 22) :
    setOfMask (canon3Mask k) = listToSet (canon3Set k) := by
  have h := (List.all_eq_true.1 canon3Mask_eq_check) k (List.mem_range.2 hk)
  rw [eq_of_beq (Bool.and_eq_true_iff.1 h).1]
  exact setOfMask_listMask (canon3Set_lt13 hk)

private theorem setOfMask_canon4Mask {q : Nat} (hq : q < 55) :
    setOfMask (canon4Mask q) = listToSet (canon4Set q) := by
  have h := (List.all_eq_true.1 canon4Mask_eq_check) q (List.mem_range.2 hq)
  rw [eq_of_beq (Bool.and_eq_true_iff.1 h).1]
  exact setOfMask_listMask (canon4Set_lt13 hq)

-- Pure-Nat classification over all 8192 masks (split via BTree so recursion depth <= 13!)
private def maskRange : BTree Nat := buildRangeTree 14 0 8192

private theorem mem_buildRangeTree :
    ∀ (fuel lo hi m : Nat), hi - lo ≤ 2 ^ fuel → lo ≤ m → m < hi →
      (buildRangeTree fuel lo hi).Mem m
  | 0, lo, hi, m, hspan, hlo, hhi => by
      have hm : m = lo := by change hi - lo ≤ 1 at hspan; omega
      simp [buildRangeTree, BTree.Mem, hm]
  | fuel + 1, lo, hi, m, hspan, hlo, hhi => by
      unfold buildRangeTree
      have hnot1 : ¬ hi ≤ lo := by omega
      rw [ite_neg' hnot1]
      by_cases h1 : hi = lo + 1
      · rw [ite_pos' (beq_iff_eq.2 h1)]
        have hm : m = lo := by omega
        simp [BTree.Mem, hm]
      · have hneq : ¬ ((hi == lo + 1) = true) := fun h => h1 (eq_of_beq h)
        rw [ite_neg' hneq]
        dsimp [BTree.Mem]
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        by_cases hmid : m < (lo + hi) / 2
        · exact Or.inl (mem_buildRangeTree fuel lo ((lo + hi) / 2) m (by omega) hlo hmid)
        · exact Or.inr (mem_buildRangeTree fuel ((lo + hi) / 2) hi m (by omega) (by omega) hhi)

private theorem mem_maskRange {m : Nat} (hm : m < 8192) : maskRange.Mem m :=
  mem_buildRangeTree 14 0 8192 m (by decide) (Nat.zero_le m) hm

private def setBits13 (m : Nat) : List Nat :=
  (if bitAt m 0 == 1 then [0] else []) ++
  (if bitAt m 1 == 1 then [1] else []) ++
  (if bitAt m 2 == 1 then [2] else []) ++
  (if bitAt m 3 == 1 then [3] else []) ++
  (if bitAt m 4 == 1 then [4] else []) ++
  (if bitAt m 5 == 1 then [5] else []) ++
  (if bitAt m 6 == 1 then [6] else []) ++
  (if bitAt m 7 == 1 then [7] else []) ++
  (if bitAt m 8 == 1 then [8] else []) ++
  (if bitAt m 9 == 1 then [9] else []) ++
  (if bitAt m 10 == 1 then [10] else []) ++
  (if bitAt m 11 == 1 then [11] else []) ++
  (if bitAt m 12 == 1 then [12] else [])

private theorem mask_pop3_check :
    maskRange.allTrue (fun m =>
      if maskPopcount m == 3 then
        (setBits13 m).any (fun x =>
          let c := (13 - x) % 13
          let sm := shiftMask m c
          (List.range 22).any (fun k =>
            let a := k * 13 + x
            (sm == canon3Mask k) && (c < 13) && (a < 286) && (listMask (all3Set a) == m)))
      else true) = true := by
  decide +kernel

private theorem mask_pop4_check :
    maskRange.allTrue (fun m =>
      if maskPopcount m == 4 then
        (setBits13 m).any (fun x =>
          let c := (13 - x) % 13
          let sm := shiftMask m c
          (List.range 55).any (fun q =>
            (sm == canon4Mask q) && (c < 13) && (x < 13) &&
            (listMask (shiftSet (canon4Set q) x) == m)))
      else true) = true := by
  decide +kernel

private theorem mask_pop2_check :
    maskRange.allTrue (fun m =>
      if maskPopcount m == 2 then
        (setBits13 m).any (fun x =>
          let c := (13 - x) % 13
          let sm := shiftMask m c
          (List.range 6).any (fun d0 =>
            let b := x * 6 + d0
            (sm == 1 + pow2 (d0 + 1)) && (c < 13) && (b < 78) &&
            (sm == listMask [0, d0 + 1]) && (listMask (all2Set b) == m)))
      else true) = true := by
  decide +kernel

private theorem exists_all3_of_card_three {A : Finset (ZMod 13)} (hA : A.card = 3) :
    ∃ a : Nat, a < 286 ∧ A = listToSet (all3Set a) := by
  let m := maskOfSet A
  have hm_lt : m < 8192 := maskOfSet_lt A
  have hm_eq : setOfMask m = A := setOfMask_maskOfSet A
  have hpop : (maskPopcount m == 3) = true := by
    rw [← card_setOfMask, hm_eq, hA]; rfl
  have hchk := (BTree.allTrue_iff _ maskRange).1 mask_pop3_check m (mem_maskRange hm_lt)
  dsimp only at hchk
  rw [ite_pos' hpop] at hchk
  obtain ⟨x, _, hx_any⟩ := List.any_eq_true.1 hchk
  obtain ⟨k, _, hok⟩ := List.any_eq_true.1 hx_any
  rcases Bool.and_eq_true_iff.1 hok with ⟨h123, ha_eq⟩
  rcases Bool.and_eq_true_iff.1 h123 with ⟨_, ha_lt⟩
  refine ⟨k * 13 + x, of_decide_eq_true ha_lt, ?_⟩
  rw [← hm_eq, ← eq_of_beq ha_eq, setOfMask_listMask all3Set_lt13]

private theorem exists_canon3_shift_of_card_three {A : Finset (ZMod 13)}
    (hA : A.card = 3) :
    ∃ k : Nat, ∃ c : ZMod 13, k < 22 ∧ shiftFinset A c = listToSet (canon3Set k) := by
  let m := maskOfSet A
  have hm_lt : m < 8192 := maskOfSet_lt A
  have hm_eq : setOfMask m = A := setOfMask_maskOfSet A
  have hpop : (maskPopcount m == 3) = true := by
    rw [← card_setOfMask, hm_eq, hA]; rfl
  have hchk := (BTree.allTrue_iff _ maskRange).1 mask_pop3_check m (mem_maskRange hm_lt)
  dsimp only at hchk
  rw [ite_pos' hpop] at hchk
  obtain ⟨x, _, hx_any⟩ := List.any_eq_true.1 hchk
  obtain ⟨k, hk_mem, hok⟩ := List.any_eq_true.1 hx_any
  rcases Bool.and_eq_true_iff.1 hok with ⟨h123, _⟩
  rcases Bool.and_eq_true_iff.1 h123 with ⟨h12, _⟩
  rcases Bool.and_eq_true_iff.1 h12 with ⟨hc_eq, hc_b⟩
  have hk_lt : k < 22 := List.mem_range.1 hk_mem
  have hc_lt : (13 - x) % 13 < 13 := of_decide_eq_true hc_b
  refine ⟨k, (((13 - x) % 13 : Nat) : ZMod 13), hk_lt, ?_⟩
  rw [← hm_eq, ← setOfMask_shiftMask m hc_lt, eq_of_beq hc_eq, setOfMask_canon3Mask hk_lt]

private theorem exists_canon4_shift_of_card_four {A : Finset (ZMod 13)}
    (hA : A.card = 4) :
    ∃ q : Nat, ∃ c : ZMod 13, q < 55 ∧ shiftFinset A c = listToSet (canon4Set q) := by
  let m := maskOfSet A
  have hm_lt : m < 8192 := maskOfSet_lt A
  have hm_eq : setOfMask m = A := setOfMask_maskOfSet A
  have hpop : (maskPopcount m == 4) = true := by
    rw [← card_setOfMask, hm_eq, hA]; rfl
  have hchk := (BTree.allTrue_iff _ maskRange).1 mask_pop4_check m (mem_maskRange hm_lt)
  dsimp only at hchk
  rw [ite_pos' hpop] at hchk
  obtain ⟨x, _, hx_any⟩ := List.any_eq_true.1 hchk
  obtain ⟨q, hq_mem, hok⟩ := List.any_eq_true.1 hx_any
  rcases Bool.and_eq_true_iff.1 hok with ⟨h123, _⟩
  rcases Bool.and_eq_true_iff.1 h123 with ⟨h12, _⟩
  rcases Bool.and_eq_true_iff.1 h12 with ⟨hc_eq, hc_b⟩
  have hq_lt : q < 55 := List.mem_range.1 hq_mem
  have hc_lt : (13 - x) % 13 < 13 := of_decide_eq_true hc_b
  refine ⟨q, (((13 - x) % 13 : Nat) : ZMod 13), hq_lt, ?_⟩
  rw [← hm_eq, ← setOfMask_shiftMask m hc_lt, eq_of_beq hc_eq, setOfMask_canon4Mask hq_lt]

private theorem exists_canon4_unshifted_of_card_four {A : Finset (ZMod 13)}
    (hA : A.card = 4) :
    ∃ q t : Nat, q < 55 ∧ t < 13 ∧ A = listToSet (shiftSet (canon4Set q) t) := by
  let m := maskOfSet A
  have hm_lt : m < 8192 := maskOfSet_lt A
  have hm_eq : setOfMask m = A := setOfMask_maskOfSet A
  have hpop : (maskPopcount m == 4) = true := by
    rw [← card_setOfMask, hm_eq, hA]; rfl
  have hchk := (BTree.allTrue_iff _ maskRange).1 mask_pop4_check m (mem_maskRange hm_lt)
  dsimp only at hchk
  rw [ite_pos' hpop] at hchk
  obtain ⟨x, _, hx_any⟩ := List.any_eq_true.1 hchk
  obtain ⟨q, hq_mem, hok⟩ := List.any_eq_true.1 hx_any
  rcases Bool.and_eq_true_iff.1 hok with ⟨h123, ht_eq⟩
  rcases Bool.and_eq_true_iff.1 h123 with ⟨_, hx_b⟩
  refine ⟨q, x, List.mem_range.1 hq_mem, of_decide_eq_true hx_b, ?_⟩
  rw [← hm_eq, ← eq_of_beq ht_eq, setOfMask_listMask shiftSet_lt13]

private theorem exists_all2_of_card_two {A : Finset (ZMod 13)} (hA : A.card = 2) :
    ∃ b : Nat, b < 78 ∧ A = listToSet (all2Set b) := by
  let m := maskOfSet A
  have hm_lt : m < 8192 := maskOfSet_lt A
  have hm_eq : setOfMask m = A := setOfMask_maskOfSet A
  have hpop : (maskPopcount m == 2) = true := by
    rw [← card_setOfMask, hm_eq, hA]; rfl
  have hchk := (BTree.allTrue_iff _ maskRange).1 mask_pop2_check m (mem_maskRange hm_lt)
  dsimp only at hchk
  rw [ite_pos' hpop] at hchk
  obtain ⟨x, _, hx_any⟩ := List.any_eq_true.1 hchk
  obtain ⟨d0, _, hok⟩ := List.any_eq_true.1 hx_any
  rcases Bool.and_eq_true_iff.1 hok with ⟨h1234, hb_eq⟩
  rcases Bool.and_eq_true_iff.1 h1234 with ⟨h123, _⟩
  rcases Bool.and_eq_true_iff.1 h123 with ⟨_, hb_b⟩
  refine ⟨x * 6 + d0, of_decide_eq_true hb_b, ?_⟩
  rw [← hm_eq, ← eq_of_beq hb_eq, setOfMask_listMask all2Set_lt13]

private theorem exists_zero_pair_shift_of_card_two {A : Finset (ZMod 13)}
    (hA : A.card = 2) :
    ∃ r : Nat, ∃ c : ZMod 13, 1 ≤ r ∧ r < 13 ∧ shiftFinset A c = listToSet [0, r] := by
  let m := maskOfSet A
  have hm_lt : m < 8192 := maskOfSet_lt A
  have hm_eq : setOfMask m = A := setOfMask_maskOfSet A
  have hpop : (maskPopcount m == 2) = true := by
    rw [← card_setOfMask, hm_eq, hA]; rfl
  have hchk := (BTree.allTrue_iff _ maskRange).1 mask_pop2_check m (mem_maskRange hm_lt)
  dsimp only at hchk
  rw [ite_pos' hpop] at hchk
  obtain ⟨x, _, hx_any⟩ := List.any_eq_true.1 hchk
  obtain ⟨d0, hd_mem, hok⟩ := List.any_eq_true.1 hx_any
  rcases Bool.and_eq_true_iff.1 hok with ⟨h1234, _⟩
  rcases Bool.and_eq_true_iff.1 h1234 with ⟨h123, hsm_eq⟩
  rcases Bool.and_eq_true_iff.1 h123 with ⟨h12, _⟩
  rcases Bool.and_eq_true_iff.1 h12 with ⟨_, hc_b⟩
  have hd_lt : d0 < 6 := List.mem_range.1 hd_mem
  have hc_lt : (13 - x) % 13 < 13 := of_decide_eq_true hc_b
  refine ⟨d0 + 1, (((13 - x) % 13 : Nat) : ZMod 13), by omega, by omega, ?_⟩
  have hlt13 : ∀ n ∈ ([0, d0 + 1] : List Nat), n < 13 := by
    intro n hn; simp at hn; rcases hn with rfl | rfl <;> omega
  rw [← hm_eq, ← setOfMask_shiftMask m hc_lt, eq_of_beq hsm_eq, setOfMask_listMask hlt13]

-- Units of ZMod 13 and S_3 permutations for Row-3 canonicalization
private def mkUnit13 (u uInv : ZMod 13) (h : u * uInv = 1) : (ZMod 13)ˣ :=
  ⟨u, uInv, h, by rw [mul_comm]; exact h⟩

private def unit13OfIdx : Nat → (ZMod 13)ˣ
  | 0 => mkUnit13 1 1 (by decide)
  | 1 => mkUnit13 2 7 (by decide)
  | 2 => mkUnit13 3 9 (by decide)
  | 3 => mkUnit13 4 10 (by decide)
  | 4 => mkUnit13 5 8 (by decide)
  | 5 => mkUnit13 6 11 (by decide)
  | 6 => mkUnit13 7 2 (by decide)
  | 7 => mkUnit13 8 5 (by decide)
  | 8 => mkUnit13 9 3 (by decide)
  | 9 => mkUnit13 10 4 (by decide)
  | 10 => mkUnit13 11 6 (by decide)
  | _ => mkUnit13 12 12 (by decide)

private def unit13InvNat : Nat → Nat
  | 0 => 1 | 1 => 7 | 2 => 9 | 3 => 10 | 4 => 8 | 5 => 11
  | 6 => 2 | 7 => 5 | 8 => 3 | 9 => 4 | 10 => 6 | _ => 12

private theorem unit13InvNat_cast {uIdx : Nat} (hu : uIdx < 12) :
    ((unit13InvNat uIdx : ZMod 13)) = (↑(unit13OfIdx uIdx)⁻¹ : ZMod 13) := by
  match uIdx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | _ + 12 => omega

private def perm3OfIdx : Nat → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 0 2
  | 4 => Equiv.swap 0 2 * Equiv.swap 0 1
  | _ => Equiv.swap 0 2

private def applyPerm3Tuple {α : Type*} (pIdx : Nat) (a b c : α) : α × α × α :=
  match pIdx with
  | 0 => (a, b, c)
  | 1 => (a, c, b)
  | 2 => (b, a, c)
  | 3 => (c, a, b)
  | 4 => (b, c, a)
  | _ => (c, b, a)

private theorem applyPerm3Tuple_lt {pIdx a b c n : Nat}
    (ha : a < n) (hb : b < n) (hc : c < n) :
    (applyPerm3Tuple pIdx a b c).1 < n ∧
      (applyPerm3Tuple pIdx a b c).2.1 < n ∧
      (applyPerm3Tuple pIdx a b c).2.2 < n := by
  unfold applyPerm3Tuple
  split <;> exact ⟨‹_›, ‹_›, ‹_›⟩

private theorem applyPerm3Tuple_map {α β : Type*} (g : α → β) (pIdx : Nat) (a b c : α) :
    applyPerm3Tuple pIdx (g a) (g b) (g c) =
      (g (applyPerm3Tuple pIdx a b c).1,
       g (applyPerm3Tuple pIdx a b c).2.1,
       g (applyPerm3Tuple pIdx a b c).2.2) := by
  unfold applyPerm3Tuple
  split <;> rfl

private def scale3Chunk : Nat → Nat
  | 0 => 0x1501401301201101000f00e00d00c00b00a009008007006005004003002001000
  | 1 => 0x132060110040452542472880020430d201500f00d00b2c900004101000e00c00a
  | 2 => 0x8000710a14321524f00408e1cd20600c04501228800108b0132902c9042014011
  | 3 => 0x1104904504108000614b1cd00e0901840132470020d224f00a08c254288043015
  | 4 => 0x500c00000f00a0c10d40081020d204919129008d20600321524704420e00b0d3
  | 5 => 0x10a00b2152900d30470410480420490430800041cd00c1d20110d424f08e206045
  | 6 => 0xa09001514b01300300900200800100700004620e08f25419101218c00d184005
  | 7 => 0x4508f08008c10a2c901204228801400101114b00e1840470151430061cd090013
  | 8 => 0x19100100500900004429020e08d00b2060d314304801418c10a00f1d2102007215
  | 9 => 0x4300a24701518c04600d20e18408f0050d41020490100d314b0c10080d2191
  | 10 => 0xd31841910460051d214310204800701421508c08e0900c108000908b08d08f10a
  | 11 => 0x2150d20d30d419108b08c08d08e08f09010a041042043044045046047048049080
  | _ => 0

private def scale4Chunk : Nat → Nat
  | 0 => 0x3603503403303203103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
  | 1 => 0x5e01305a0580512762602a40161a125529c01405b0302e52dd00600400204f04d04b0490401120350312e700705015919f02f2e200504e16e0331e32262d700304c03403202c02a2682c800104a02d02b029
  | 2 => 0x1b26c24601821f0290030ab03205904408506305e00c0b02a61a029c00d2ad28700a0ae2b12dd2c80002e82e22d00540510410820550520491b32a100e12a15a2b42e50561e428f00b0af1f52272d7053036
  | 3 => 0xc00050270d01ee19e18b1c419f00d16f1f52e20b126024601226800102d2630170cc0b20a924e0132761e502a0b32870092a428f2c82a629605804205d05904a08305a05125501417026c02b0b41a129c05b
  | 4 => 0x291010cc2730160c00650481090cf1d302411727622700a01d2b412c21428726324601125b05208405e0430610582ad23220501922b24e05f2d00aa22600203026804b02e2b50cd21a01c11526006222f031
  | 5 => 0x3105506805010905b04a05c0510870810880820c000302015d00b1f52d70211ea0341160f601226c02927028f2730221ee0ab12d0af0ce0b201820d22621422721a24621f04406304c06405306505908505e
  | 6 => 0xb101c00a01000901b02801511100200800100700008605a24e06722f0cf0542ad0b02961b606622b1a91b41171b304d02e0ac02a0352dd1b21981a21921a118b1a018319f04501902501302400c02300419e
  | 7 => 0x1a92c82e51b305600000c0410092d71e405328f03618b06804e17002b1a114215918315115b02600519e0460141581ea0321c406326c15d01f0d00ad1920870b414a0271ee16f2e21a005529c15a00d1f50b1
  | 8 => 0x8404b2d002e05e22720521f0622b522f0cd03115a18306614a08812a15904f2e51b212915d0640361cc12d03314210911311710111211615804700e02302800602011115c0612b422b12c03021411501b
  | 9 => 0x5b22b18319819f1a90860ac23202304500401919e06503411221a1150621ea14206816e1710ce1010c00ca0cd0d002111104800701c0260c927311405d02d2601700cc0161d311706703522f18b0cf024276
  | 10 => 0x19e06402015811103615a11305621415c11506101b0b40cc0ce0830850870170220270c90802a60af0b10cb08201026321f0b50cd08401d0ae0b31d91920cf0860250b023212b12d14a10108802812a12c1a9
  | 11 => 0x2760af0b00b32320b10b40b51ee12a12b12c12d1a904a04b05204c05305904d05405a05f1de04e05505b06006319804f05605c06106406615105005705d0620650670681090810820830840850860870880c0
  | _ => 0

private def scaleCanon3Table (uIdx k : Nat) : Nat × Nat :=
  let w := ((scale3Chunk uIdx) / (2 ^ (k * 12))) % 4096
  (w % 64, w / 64)

private def scaleCanon4Table (uIdx q : Nat) : Nat × Nat :=
  let w := ((scale4Chunk uIdx) / (2 ^ (q * 12))) % 4096
  (w % 64, w / 64)

private theorem scaleCanon3Table_check :
    (List.range 12).all (fun uIdx =>
      (List.range 22).all (fun k =>
        let (kp, c) := scaleCanon3Table uIdx k
        (kp < 22) && (c < 13) &&
        (shiftMask (scaleMask (canon3Mask k) (unit13InvNat uIdx)) c == canon3Mask kp))) = true := by
  decide +kernel

private theorem scaleCanon4Table_check :
    (List.range 12).all (fun uIdx =>
      (List.range 55).all (fun q =>
        let (qp, c) := scaleCanon4Table uIdx q
        (qp < 55) && (c < 13) &&
        (shiftMask (scaleMask (canon4Mask q) (unit13InvNat uIdx)) c == canon4Mask qp))) = true := by
  decide +kernel

private theorem scaleCanon3Table_spec {uIdx k : Nat} (hu : uIdx < 12) (hk : k < 22) :
    let (kp, c) := scaleCanon3Table uIdx k
    kp < 22 ∧ c < 13 ∧
      shiftFinset (scaleFinset (listToSet (canon3Set k)) (unit13OfIdx uIdx)) (c : ZMod 13) =
        listToSet (canon3Set kp) := by
  have h1 := (List.all_eq_true.1
    ((List.all_eq_true.1 scaleCanon3Table_check) uIdx (List.mem_range.2 hu)))
    k (List.mem_range.2 hk)
  dsimp only at h1 ⊢
  rcases Bool.and_eq_true_iff.1 h1 with ⟨hbounds, hmask⟩
  rcases Bool.and_eq_true_iff.1 hbounds with ⟨hkp_b, hc_b⟩
  have hkp : (scaleCanon3Table uIdx k).1 < 22 := of_decide_eq_true hkp_b
  have hc : (scaleCanon3Table uIdx k).2 < 13 := of_decide_eq_true hc_b
  refine ⟨hkp, hc, ?_⟩
  rw [← setOfMask_canon3Mask hk, ← setOfMask_scaleMask _ _ (unit13InvNat_cast hu),
    ← setOfMask_shiftMask _ hc, eq_of_beq hmask, setOfMask_canon3Mask hkp]

private theorem scaleCanon4Table_spec {uIdx q : Nat} (hu : uIdx < 12) (hq : q < 55) :
    let (qp, c) := scaleCanon4Table uIdx q
    qp < 55 ∧ c < 13 ∧
      shiftFinset (scaleFinset (listToSet (canon4Set q)) (unit13OfIdx uIdx)) (c : ZMod 13) =
        listToSet (canon4Set qp) := by
  have h1 := (List.all_eq_true.1
    ((List.all_eq_true.1 scaleCanon4Table_check) uIdx (List.mem_range.2 hu)))
    q (List.mem_range.2 hq)
  dsimp only at h1 ⊢
  rcases Bool.and_eq_true_iff.1 h1 with ⟨hbounds, hmask⟩
  rcases Bool.and_eq_true_iff.1 hbounds with ⟨hqp_b, hc_b⟩
  have hqp : (scaleCanon4Table uIdx q).1 < 55 := of_decide_eq_true hqp_b
  have hc : (scaleCanon4Table uIdx q).2 < 13 := of_decide_eq_true hc_b
  refine ⟨hqp, hc, ?_⟩
  rw [← setOfMask_canon4Mask hq, ← setOfMask_scaleMask _ _ (unit13InvNat_cast hu),
    ← setOfMask_shiftMask _ hc, eq_of_beq hmask, setOfMask_canon4Mask hqp]

private def packOrbit5 (i0 p1 p2 j3 i4 : Nat) : Nat :=
  i0 + 64 * (p1 + 64 * (p2 + 64 * (j3 + 64 * i4)))

private def rawOrbitChunk : Nat → Nat
  | 0 => 0xf58d0130c58d0131590d0101484d0101284d0101450d0101250d010154cd0101170d00f1358d00f1154d00f1170d00c1358d00c1154d00c1590d00b1484d00b1284d00b1450d00b1250d00b154cd00b11d0d00711c0d00711d0d00311c0d00314d4300f12d4300f14bc300f12bc300f14d4300c12d4300c14bc300c12bc300c
  | 1 => 0x12b9200313c920020e9910150d9910150f8910150c8910150e7510150d7510151589100f0e71100f0d71100f0e55100f0d55100f1535100f07d1100e03d1100e07c1100e03c1100e1599100e1575100e0f71100e0c71100e0f55100e0c55100e1549100e1539100e158d100b1565100b15b5100615a9100608ccd01302ccd013
  | 2 => 0x6d1200b04d1200b06c1200b04c1200b0e85200b0d85200b0f81200b0c81200b0f69200b0c69200b0e51200b0d51200b13c920080fd520070cd520070fbd20070cbd200714b9200712b9200710d120060bd1200610c120060bc1200610d120040bd1200410c120040bc120040fd520030cd520030fbd20030cbd200314b92003
  | 3 => 0x1399200f1081200f0b81200f1375200f1069200f0b69200f1349200f1339200f159d200e1085200e0b85200e1051200e0b51200e152d200e159d200d1085200d0b85200d1051200d0b51200d152d200d07d5200c03d5200c07bd200c03bd200c1399200c1081200c0b81200c1375200c1069200c0b69200c1349200c1339200c
  | 4 => 0xd9d20150e2d20150d2d201507b9201408c9201302c920130f9920130c9920130f7520130c7520130f4920130c4920130f3920130c39201307b9201203b9201206d1201004d1201006c1201004c120100e8520100d8520100f8120100c8120100f6920100c6920100e5120100d51201007d5200f03d5200f07bd200f03bd200f
  | 5 => 0x1234304c1330304c05d0304b06cc304b04cc304b05c0304b148c304b128c304b1464304b1264304b10cc30460bcc304614b4304612b4304611b0304611ac304614a8304612a8304610d030450bd0304510c030450bc0304510cc30440bcc304414b4304412b4304411b0304411ac304414a8304412a8304411c830430e9d2015
  | 6 => 0x14643050126430501394304f1488304f1288304f1434304f1234304f1330304f1498304e1298304e1474304e1274304e0e58304e0d58304e1448304e1248304e1438304e1238304e1498304d1298304d1474304d1274304d0e58304d0d58304d1448304d1248304d1438304d1238304d1394304c1488304c1288304c1434304c
  | 7 => 0x11c8704710cc70460bcc704614b4704612b4704611b0704611ac704614a8704612a8704610d070450bd0704510c070450bc0704510cc70440bcc704414b4704412b4704411b0704411ac704414a8704412a8704411c870430f9430530c9430530f3030530c30305305d0305006cc305004cc305005c03050148c3050128c3050
  | 8 => 0x1474704e1274704e0e58704e0d58704e1448704e1248704e1438704e1238704e1498704d1298704d1474704d1274704d0e58704d0d58704d1448704d1248704d1438704d1238704d1394704c1488704c1288704c1434704c1234704c1330704c05d0704b06cc704b04cc704b05c0704b148c704b128c704b1464704b1264704b
  | 9 => 0xe9870520d987052108c70520b8c70520f8870520c8870520e7470520d747052106470520b6470520e4870520d4870520e3870520d3870520f3470520c34705205d0705006cc705004cc705005c07050148c7050128c705014647050126470501394704f1488704f1288704f1434704f1234704f1330704f1498704e1298704e
  | 10 => 0x8d0d04602d0d04608c0d04602c0d046155cd046153cd04608d0d04402d0d04408c0d04402c0d044155cd044153cd04406b4705404b470540e9870540d987054108c70540b8c70540e7470540d7470540e4870540d4870540e3870540d3870540f9470530c9470530f3070530c30705306b4705204b4705206a8705204a87052
  | 11 => 0x155ce046153ce04608d0e04402d0e04408c0e04402c0e044155ce044153ce0440880d04f0280d04f0868d04f0268d04f0884d04e0284d04e0758d04e0358d04e0850d04e0250d04e1444d04e1244d04e0884d04d0284d04d0758d04d0358d04d0850d04d0250d04d1444d04d1244d04d0880d04c0280d04c0868d04c0268d04c
  | 12 => 0x6b4d08204b4d0820e98d0820d98d082108cd0820b8cd0820e74d0820d74d0820e48d0820d48d0820e38d0820d38d0820880e04f0280e04f0868e04f0268e04f0884e04e0284e04e0758e04e0358e04e0850e04e0250e04e1444e04e1244e04e0880e04c0280e04c0868e04c0268e04c08d0e04602d0e04608c0e04602c0e046
  | 13 => 0x108cd0880b8cd0880e74d0880d74d0880e48d0880d48d0880e38d0880d38d0880f9cd0870c9cd0871094d0870b94d0870e5cd0870d5cd0870e3cd0870d3cd0871030d0870b30d0870f2cd0870c2cd08709d0d08601d0d08609c0d08601c0d08608b4d08602b4d08608a8d08602a8d08614a0d08612a0d0861428d0861228d086
  | 14 => 0x234d08f072cd08f032cd08f0898d08d0298d08d0874d08d0274d08d0848d08d0248d08d073cd08d033cd08d0838d08d0238d08d1408d08d1208d08d1160d08a06d0d08904d0d08906c0d08904c0d0890e84d0890d84d0890f80d0890c80d0890f68d0890c68d0890e50d0890d50d08906b4d08804b4d0880e98d0880d98d088
  | 15 => 0x540d095079cd08f039cd08f0888d08f0288d08f0980d08f0180d08f0968d08f0168d08f0834d08f
  | _ => 0

private def rawEntry (pos : Nat) : Nat :=
  ((rawOrbitChunk (pos / 32)) / (2 ^ ((pos % 32) * 32))) % 4294967296

private def checkRawList : List (Nat × Nat × Nat × Nat × Nat) → Nat → Bool
  | [], pos => pos == 490
  | (a0, a1, a2, a3, a4) :: rest, pos =>
      (a0 < 64) && (a1 < 64) && (a2 < 64) && (a3 < 64) &&
      (rawEntry pos == packOrbit5 a0 a1 a2 a3 a4) &&
      checkRawList rest (pos + 1)

private theorem rawOrbits_sound_check :
    checkRawList assignedOrbits 0 = true := by
  decide +kernel

private theorem mem_of_checkRawList :
    ∀ (xs : List (Nat × Nat × Nat × Nat × Nat)) (base pos : Nat),
      checkRawList xs base = true → base ≤ pos → pos < 490 →
      ∃ e ∈ xs,
        e.1 < 64 ∧ e.2.1 < 64 ∧ e.2.2.1 < 64 ∧ e.2.2.2.1 < 64 ∧
        packOrbit5 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 = rawEntry pos
  | [], base, pos, hok, hle, hlt => by
      dsimp only [checkRawList] at hok
      have hb : base = 490 := eq_of_beq hok
      omega
  | (a0, a1, a2, a3, a4) :: rest, base, pos, hok, hle, hlt => by
      dsimp only [checkRawList] at hok
      rcases Bool.and_eq_true_iff.1 hok with ⟨h12345, hrest⟩
      rcases Bool.and_eq_true_iff.1 h12345 with ⟨h1234, hraw⟩
      rcases Bool.and_eq_true_iff.1 h1234 with ⟨h123, hb3⟩
      rcases Bool.and_eq_true_iff.1 h123 with ⟨h12, hb2⟩
      rcases Bool.and_eq_true_iff.1 h12 with ⟨hb0, hb1⟩
      by_cases heq : pos = base
      · subst heq
        exact ⟨(a0, a1, a2, a3, a4), List.mem_cons_self,
          of_decide_eq_true hb0, of_decide_eq_true hb1,
          of_decide_eq_true hb2, of_decide_eq_true hb3,
          (eq_of_beq hraw).symm⟩
      · obtain ⟨e, he_mem, hbounds⟩ :=
          mem_of_checkRawList rest (base + 1) pos hrest (by omega) hlt
        exact ⟨e, List.mem_cons_of_mem _ he_mem, hbounds⟩

private theorem packOrbit5_inj {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat}
    (ha0 : a0 < 64) (ha1 : a1 < 64) (ha2 : a2 < 64) (ha3 : a3 < 64)
    (hb0 : b0 < 64) (hb1 : b1 < 64) (hb2 : b2 < 64) (hb3 : b3 < 64)
    (heq : packOrbit5 a0 a1 a2 a3 a4 = packOrbit5 b0 b1 b2 b3 b4) :
    (a0, a1, a2, a3, a4) = (b0, b1, b2, b3, b4) := by
  unfold packOrbit5 at heq
  have e0 : a0 = b0 := by omega
  have e1 : a1 = b1 := by omega
  have e2 : a2 = b2 := by omega
  have e3 : a3 = b3 := by omega
  have e4 : a4 = b4 := by omega
  subst e0; subst e1; subst e2; subst e3; subst e4; rfl

private def sd3Fast : Nat → Nat
  | 0 => 0x210000000012
  | 1 => 0x111000000111
  | 2 => 0x101100001101
  | 3 => 0x100110011001
  | 4 => 0x100011110001
  | 5 => 0x100002200001
  | 6 => 0x100011110001
  | 7 => 0x100110011001
  | 8 => 0x101100001101
  | 9 => 0x111000000111
  | 10 => 0x20100001020
  | 11 => 0x11010010110
  | 12 => 0x10101101010
  | 13 => 0x10011110010
  | 14 => 0x10011110010
  | 15 => 0x10101101010
  | 16 => 0x11010010110
  | 17 => 0x2001100200
  | 18 => 0x1101101100
  | 19 => 0x1020020100
  | 20 => 0x1101101100
  | 21 => 0x210012000
  | _ => 0

private def sd4Fast : Nat → Nat
  | 0 => 0x321000000123
  | 1 => 0x221100001122
  | 2 => 0x211110011112
  | 3 => 0x210111111012
  | 4 => 0x210012210012
  | 5 => 0x210012210012
  | 6 => 0x210111111012
  | 7 => 0x211110011112
  | 8 => 0x221100001122
  | 9 => 0x212100001212
  | 10 => 0x121110011121
  | 11 => 0x112011110211
  | 12 => 0x111102201111
  | 13 => 0x111021120111
  | 14 => 0x111111111111
  | 15 => 0x112101101211
  | 16 => 0x122010010221
  | 17 => 0x201210012102
  | 18 => 0x111111111111
  | 19 => 0x102102201201
  | 20 => 0x101211112101
  | 21 => 0x101220022101
  | 22 => 0x102201102201
  | 23 => 0x112101101211
  | 24 => 0x200121121002
  | 25 => 0x110112211011
  | 26 => 0x101121121101
  | 27 => 0x100320023001
  | 28 => 0x101220022101
  | 29 => 0x111111111111
  | 30 => 0x200013310002
  | 31 => 0x110022220011
  | 32 => 0x101121121101
  | 33 => 0x101211112101
  | 34 => 0x111021120111
  | 35 => 0x110112211011
  | 36 => 0x102102201201
  | 37 => 0x111102201111
  | 38 => 0x111111111111
  | 39 => 0x112011110211
  | 40 => 0x121110011121
  | 41 => 0x30201102030
  | 42 => 0x21111111120
  | 43 => 0x20211112020
  | 44 => 0x20211112020
  | 45 => 0x21111111120
  | 46 => 0x21021120120
  | 47 => 0x12021120210
  | 48 => 0x11211112110
  | 49 => 0x12030030210
  | 50 => 0x20112211020
  | 51 => 0x11202202110
  | 52 => 0x11211112110
  | 53 => 0x12021120210
  | 54 => 0x3102201300
  | _ => 0

private theorem sd3Fast_eq_check :
    (List.range 22).all (fun k => sd3Fast k == sd3 k) = true := by
  decide +kernel

private theorem sd4Fast_eq_check :
    (List.range 55).all (fun q => sd4Fast q == sd4 q) = true := by
  decide +kernel

private theorem sd3Fast_eq {k : Nat} (hk : k < 22) : sd3Fast k = sd3 k :=
  eq_of_beq ((List.all_eq_true.1 sd3Fast_eq_check) k (List.mem_range.2 hk))

private theorem sd4Fast_eq {q : Nat} (hq : q < 55) : sd4Fast q = sd4 q :=
  eq_of_beq ((List.all_eq_true.1 sd4Fast_eq_check) q (List.mem_range.2 hq))

private def row3WitnessChunk : Nat → Nat
  | 0 => 0x90c86e54df22a330000000000000b4962a55000007943b15000000009bb066c8000026150000d38b233a0000c2228bc800000000bba954ba00007eb10000000025150000be17000000000000c11700000000e8a968c8c1200000000000002ca05bc800008dc8000067c8c0200000000080c8369678c300008cc800002ba0
  | 1 => 0x36c9c098a1936f17c5200000a9930000cc4600003481000043a0f1413d4938425a430000c211e7a0c32000005f81f241ae9825c63845b730c31100010000680100000000ab8bc220ae8b0000000000000000dd46c511d1156fc86f0159170000264200000694074794c8b2179eb0000022c929c9000000000000e89500000000
  | 2 => 0x5d296321000000000000ea97000000000000000011ab00000000271700002017ec23abc84e30000051479417ca4600000000111500000000000000008b1700000000000013950000d15a389677c75b21930a00002542244237c950a0000000001b958b8a23c924c9c798f1d4000000003b4294aa0000e638b5ab44a00000818a
  | 3 => 0xcd410000cfc70000f028df4af4b03bc6000000001a578047064a5b47aa5a0000db4629927129dfd17b53c79100001f120000e1c716c63b20112047d6862a00006ca1e34500000000482bc4170000d52230c2000040a1b6479047f21a6b471f493fc9000038200000f42b00000000f11a810200003e490000bfd10221b8c690aa
  | 4 => 0x162b000000000000000024953249aea000000a18000072a9000000000000000000008d22000005980000d2a000007da20000b596e4454b300000adb1371665a9d422000000000000231600000000eb2b88224d140000aca06ba9cd4ae85600001d88e928872224160000aba06aa9838211c65ea90000e92308ca3cc9e154
  | 5 => 0xc10b3a46b0c63fc2000013ab0000000000000000000030c9188182b50000d62372360000000077a20000d146000057a900000000000000000000234973a9000013a000000000e68b63a94d97192b00005dd5b0a2132000000000e78b0000000000003a9582020a939602091373b016ab000000000000e18b00000413afa03c42
  | 6 => 0x178100000000172a000000000000000039c2c7960000000000000000252bb9c63849000074a9c3960000000024492549262ba2b000001f203ac2c82b0000d3a21ba00000000000003749b1a000003b4900000000ca41bbc6b3a016a025461094ec2000005630bd0bb0a0c00b000031d400000000ea203a495530264637c5
  | 7 => 0x31c900000000000000008e81000000000000000022c2000000000000c2960c5598210000f19a0000000008d6000012d6b316000000000000f09a0000ab1600000000232b0000a20200000000bac6000000000000eb17242b0000ac16000000000000000000000000000000001408158300009e4800000000000000000000ee20
  | 8 => 0x30a00000000051ba00007db100000000000000003020000029a000005e4854b0282b640a3f2b7cbaf1d752b18348a7480000000000000000000071430000292b00000000000000000000d15100000000000011310000d632000000000000000000000ad73ec2182a000047010000000000000000
  | 9 => 0x2e213ca00000000031abc14600000000a217222b00003c2000006e57b746724800000000e70b332b33a000007731974800000000cf0bcd00000000005d439a48e10b0f3b0000be160000692a9c5789a199a199480000000074179ddb00000000460100009fa10000cf880000731700000fb0382b0000000000000000eaa80000
  | 10 => 0xa530000000000000000000000000b1bb00000000a430d8d13fa0c0510000c8300000f2b0000000000000000049b0bb30000000000000000000000000c3bb03c4000000470000000000000000ba30dba3000055539f4800000000d0c6000000000000995700009ca1000000000000212b0000ae460000a317e422
  | 11 => 0xeeb06b8100000000bbd700005657d594000000000000ee95a0d700009ba19a22cf82a83000009fdb00000000da080000c495992284d4000000004cb000000000a1d70000acdada20ea95d7080000000000000000e1a8000000000000000000000000000000000000000000000000d2b9000000000000bdba0000e25600000000
  | 12 => 0xe5b34bb1918ae8a300000181533000000000cf4700000000dfca000000000000bda0f12900000000000000000000dbc6000076c3df5100000000d932e5ca79c845ab52430000000000000000e456000000000000000000000000beba0000ae31610100000fb19cc8678100000000d7d1000000000000f3ab0000
  | 13 => 0xea91f2831783e32000000000d808e222b2956295bb295995d5954a3ab6952cc90000749700007a54000046810000870a00006b95a6b073970000d5390000000000008d2a49abe3560000c0a000000000000000000000000000000000000000002fa10000eaabd8c7dad1000000000000cdca0000f3b0000000000000d7ca0000
  | 14 => 0x6929cbc67229c3a002990000d8b20000dc510000b7b0000000004494dec600000000493ae051ae0b00002c9400002814ddc600000000ac0b9bc86a9500000000000044c97894a39700002ea19ca265a103a14cc9995bb29a0000a297eec100005e29584301124bc9e4201d1700001417c8570000000084aa0000f3c1ba570000
  | 15 => 0xa9020000000000002e49de20000000002b174a120000c3d400000000000069c8431700002197491200004a94de518ec80000d9885a440000dcc6cb8000000000000000000000d2140000308164c8ca80711764299682d9200000000089c8f2d70000eda30000c5a05414422b0000efab000000000000ba2b89a2d9ca0000d820
  | 16 => 0x6ca00002a2b000000003ca100000000000000000000000060b00000000000004c170000000000002d0a000046494c128e9400000000000000000000efc100007181000000000000e520a14800000000000091160000ce8000008416000091d700006cd70000292a00000000000000000000000096175095d21564b00000eb91
  | 17 => 0xcfc614c900004eaa0000a948e72200002f92ea114792d3954749e91a0000dda00000dfd40000ee11972a00005da1e1c6cd88dca000000000000089b000000000452a00000000000000000000699400000000000053b0000082470000830a000000005ac8000000000000442b0000000000007f482f490000
  | 18 => 0x57b1000054c80000e62200002e9200004692829479480000bb9a000000000000b1b9000010daaa1600009da2ba9a0000000021c21d97ed11149700000000a716000028491514ba32b59a00000000c3b95315000000000000aa96695b1542000059158e5b0000b615671500009a3ae2a0eb16000089c400006154000086540000
  | 19 => 0xf446cd8bef1a0000000000000000df8b000000001031000021d600000000000000000000dfa8000000004c2bf0950000e7b3000079965d9400000000f1574b2b000000000000000000007e960000998501d47a96025728c200007896d6a0d0d100009f857b4821490000dbb200002b2b000000002c1400002794000077ba0000
  | 20 => 0xbfc67201000000000000bc16adc62d49d09400000000b31af19571c49e3a96c4a14436aba05700009b210000000086b00000000000002a4900000000bc964a2be38900009b3a0000dba00000a157c69439abe917e1030000000000000000f41a000043970000a6b139aa533a4a147c310000000000000000
  | 21 => 0xd4140000f430e6d7648a000000000eda0000000000009d850000a944000000000000000000000000d6d5828a1a49000000000000f2324549d7a00000000098850000a7b10000000000006c5b00007faa0000915b0000d4b900000000000061300000e4d68e014c970000000000000000000000000000000000000000
  | 22 => 0xa7961c835f01000000004db10000d7a3000000001a036a061a8851060000bc4469aa65068921992150496806daa3b4940000cd8300006306d546b8940000f31ad2c7000000002d920000e38b00000000ee16e3d60000000000000000000000000000275500001fd6e48b000000000000000096aada515e21
  | 23 => 0x6181c8b00000f330780538c800000000f046bbb0878541137e0535137b1600008c850000791600008b85000029ab0e5a938a000090850000f34667060000000000006cdb0000620600001ac20000000000000000000000000000000008980000000000000b9a000000001ac9000000000000000000001e83000000000000b41a
  | 24 => 0xd3c61a4200000000000000000000e9960655504200000000f22886aa0ed6c61463301a8300001a0800004d3a00008a85e28b69b06230ca8300008f85aa1438c30000dc83000039480000d23900000000000036430000e58900003bc80000d88b0000c9b0000000000000ef9abf440000b13bec9636480000d85106437a16
  | 25 => 0x3fab0000f12800000000000000000000842a09203e2b00001f2b2b4900005ab0000000001cb076ba00005ec8000000000000000000000000000083c800006630000000009b57000098a1ad22000000004f30bca9000000000000000000000000000000000000000000000000000000000000588600001f55000029d600000000
  | 26 => 0xb4146bdb00008b306386322bb814000000000000645b6adb000000003cab8fdb7d31000000000000d12000000000000097c8000026d50000205600000000434900007fa55030000050a600000000d04700000000ce030000e50be7110000d694e003000000000000cc038830000000000000ea9a4fbb00007c8500008eb08730
  | 27 => 0xf920000678600000000000000000000668af488370af246cf410000000068db6faa00000b1a58b0000006a05c8a4492000000000000000000000000000010180000d147e6110000db94000000000000000000005b8a00000000848157860000e3c40000000000004ebb000002860000cb03000001c333ab00000000dd030000
  | 28 => 0x62b029183a2a8f050218f14612c20fd5000000000000000000000f564ad5b4154c5600000000000001aa14c22256d5c78821000000000000a256000000000000000000000000000000005e140000000000000f1900000000154900000000e18900007d850000db0b12498c05000000001db08b050000000070aa000080216e0a
  | 29 => 0x1dc20000593066b0000000008e140000000007431a15000000000000000000000000000021420000000058c874d5000000001b1528c99eba97447d4800000000000000000d1300000000000000000000e789000000000000d60b0000000026b10000f1a800000000612a63b091a1000000000798000000008a0500000000
  | 30 => 0x43430000000008a12cc8000000000000d13313c20000000000000000e65711c20000e79145aa1342000000009d050000a9c488b01ac600000c190000e409d65516c90000da0b87b02093f1b238c91d4949c819c69805000021c9000000000000c515000000000e8100000e920000000000000000eec6a3b500003bc9e811
  | 31 => 0x44c800000000c2450000aaa04812e6910000db1400001149000084574e495f5700000000bab200000000e344c339000016c2c9450000d5280000994400000000bc1341c9000052c800009aba6b5b9f448bb08944905b774800004cc8000013c96a5b27c3000000008f5b22484f2a00000000d1a0000000000000000000000000
  | 32 => 0x77a9c0950000000000005494b6da00005eb60000000018420000000000000000000072d500009905ada0a431bf430000000000000000000000009f05b315a8315b82000017c90000b715000099ba0000ad2000000000000000000000cfc100000c81685b00007914b6018d5b00000720c8b22b4395290000b139
  | 33 => 0x5094b813388a1f318c290000aaa928aa17420000000000000000bc0b7714bf0b6c54360a91540000000000000000c4aac613b2211f56000093d40000000018c90000bc8b000092a99c05bb15a631000000000000e6ca4819000000006830c7957f942c43000000000000c19500000000673097b50000000091a9c345000057a2
  | 34 => 0x4cc3000021aa00004a486e2258c400007d4484a9f08300000cda000049480000000000008d300000000079200000000000000000000000008c3000000000e7ca5294000000000000000000000bab000059b06aa29ec40000000087290000062050a20000000000007fa90000000000000000000051a200006b3000007da90000
  | 35 => 0xd08b4401000001430000414900000000000000000000ba93acc5b09300000000ab936043da460000000028430000b593b99321c80000abc5000066dbb59590300000bdc5c8930000b99543c37f20bd9300002c48af956d2200002a560000c793d64700000000000000000000000000000000ae9500000000000000000000
  | 36 => 0xbb93b9dab19300000000000000002b210000174900000000000000000000000000002c2100000000000003430000b00177202c5644c30000000000002b48aec37520b10100006d434448e81a00000000e1510000489263db00000000df46b70100000e2b4e12000000000000000043010000000000000000000034c2f183
  | 37 => 0x7843000018497fa00000000000000000860140c2009800008c81e64ac7aa0f5544d568b02b5600002cc30fd69081000043487643851367b00000000000008c1494c39b0900000000a2d6000000000000c98a7d20000000000000000000000000000018c2c88a00000000000000000000000000000000000000000000
  | 38 => 0x6a1400008744e74a0000a3353520000077a0000066442da18b4400000000000000000000000062c30e4834200000000000000000b981f48380c30000020a650a745500008cc300005bc30000000000000000630a67c3000017c200008f1400000000408a671400000000272a00000000b293b693000045816b1400000000
  | 39 => 0x4120665b000090b0ef548b5b0000000000000000e4b8655b000065440000402034aa78a9932106d6d6c759c30000000000007da0000000000000000000000000a343000000006f44000094447c430000744300000000b75a620af10357c3d10b000000000000000000008db0682a00008ba100000000000000000000
  | 40 => 0xe3b8000000000000000000001f17bf20000054a2b881000000007ea900000000635b00002f20dfc6885b00000dab000000000000000000002e200000318129c40000bca00000f2030000d00b40480000330100000000000000000000d73900000000f3a900000000d4dabc203a01dac600000000be44672ab5a18aa1002a
  | 41 => 0xad8b00005db03a946e9500000000ac149b893f21000032470000b7143c442255000027d600000000000030c7000000003cc800001daa00000000b85a0000c144b51435933c480000da390000b914000000000000d5da0000bdc40000000037210000000000000000bfa0000000007a4b000034480000f4540000cdc600000000
  | 42 => 0x505500004ed600000000000000000000aa325e0a000000000eab0000000000003f930000339300000000000000000000000030473e13000032130000000000004720000000006db0239400003fc800001a8a00004620c62aad0bb4a10000000000000000000000003048000000009681000000000000000000003794aa8b3da1
  | 43 => 0x1ca100000000bf1500000000c49492b01a210000ad47000000000000000074c300000000000081d600000a3b000000004f141a4600002317000000003c93251730930000000031c70000381782b000000e010000000000850ab0000078200285000082a11c560000ae94adb90000000033c80000199500001ea1000037170000
  | 44 => 0x559500002ea000005a950000000000000000000000000000000050146f5500000000519400004f97819400000000855b00000000d45a410a5fc38d94000000000000000000000000000000000000000000000000bf95781400000000000000000000e4385eb000005a220000975b0000a1210000075600005d30000000007614
  | 45 => 0x5560000000021b1b1da00004e97dab900000455000000000000d55ab0da05d6bc1700000000000083b000001dd50000a016000000000000f4b9000082300000435559c4e8577e445c94000000000000000000001d5600006cc368940000569500007f29c851e8545cb657c42fa07c440000f4b254955394c9510000
  | 46 => 0x753a0000845b4714b61347a03d4800006e303d9300002f1477c30000000046a0000000000000000053430000ba314e31000000000000aa459701000095c40000bb31bc45715b32c8919375c3965b5e300000000000000000944351430000000097db000093b000006f430000b29400002ec8ad150000352ab69463c4000088c4
  | 47 => 0x33130000000000000000000046970c1700000000000083300000000000000000000535a00000000002050000874300003148000000000000000000006243000034a00000000018170000000000008043000017940000000000008c435d8a4d3000000000000046c800006743000000000000000000000000000000005f5b0000
  | 48 => 0xab1339810000bf980000481500001815b9136c570000000041a000000000000000000000c8133496c21300001715bd1300007dc3ad9840a0000084010000c7130000594397d60000482a5c2900000000000000000000000093308e1600000000000000007bc38916a81648969f16000000000000574350aa00007fa13f130000
  | 49 => 0x152082352543090172b6000023c80000c31300003545000040c618c61114c04395a9bcc81197000000005615868114ab00000000000000005d55000094820000541500000000000055150000000000003101000000000000000000006e8a000000000000328100000000000070295fdb00000000ba1384dbb013000081a9
  | 50 => 0x6c06000000003d215f06000060a20000bc5142c392293e57b4982d485f43000086d47829000021d50000285600006da933d40ec412170000000061c3000006470000912112946c0a000016970000000034470000bb131394b11383b5000000006ca95b0200006f02000011940000089400001117
  | 51 => 0x50a92f8a00005fa9000093850000a394189700002ac3000000007ecb17140000000000007e2900006522b893000000008ca900000000000046aa000000005f2aadda93a132548fa2000000006c4362290000000075224501c6930000753900000000501800001b2b76226ec300009329592900008aa2b8c80000000067290000
  | 52 => 0x6ca20000000000008629541bc3185a1bc9180000ef28c1187d96000045437394000047aac518b74877964e939d89901600006da20000000091138b16841378cb00000000af180000000000002dd5919642563dd7b318849632d4869319a09889aa3100000000000000000000000000000000000000002d217fa2a29400008596
  | 53 => 0xd43300000000000056060000e4572d4354060000438142c80000000000007ccb2bd59b3019ab00004481000000007f9bbe48ac48d520000085c8eeb2000000000000000000000000d420000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0ba00009dc40000
  | 54 => 0x7a05000000007bc8cfc5a11300007e3a521b5131b2182cd5e6c5f2a81b200000000000007696609823c36d98000000002548000000002ba198c81ad7a013000000001d5576cb098100002ca1083b58970000e3110000d7140000000000000000000000000000e4110000da1455060000a9319e30c2180000c8180cb00000
  | 55 => 0x40ab000059ba000075b136c30000000000003b480000000047948f48000041ab00000000000000002f9400001b0a0000720200000000000039c300009548d320384852c7000000008a4800000000d1da000000000000000000000000000000002e0a7b05c418b6480000000000000000f2547d1700005748754be7c5e6b8
  | 56 => 0xe2c400008b9600000000b522d2284e942e177f22998935ab9216542900000cd6461775c80000764b0000a3c8000000000000e5c40000000073c8000085573aa060571cd653480000a2c80000d22200009556000014a01e21a3140000e5919d30d8944f560000000000004dab37a0000000000000000000000000000000000000
  | 57 => 0x50170000ef320000000000005a29000000001581000046ab00000a12000000000000000000000000c5ab47ab00002c200000000000000000b5200000ae22a03a00009d44bea900000000eca02b2046c30000000054c32f480000f3d70000b322000000007314c7a9472a19a1000078160000579b34ab00007414a793
  | 58 => 0x9848142a00000000168109490bc2000000005e9407bb00000000000000000000b0d70000bed10000000059979f0900000000000055861388a9b100000a5acf009c090d30eed700000000d4b31603000000005686e644e4d79c30548600000000d12800000000d4513f8a00000a9983940000d7b24f940000d7550000
  | 59 => 0x72c469c397c40514000099b08b970000bdd116010000409500000000784764223814079900008ea97c1733aa7a857431a2312eab000000004dc90000000000000000788500002fab00007985071200007e177e851908138300001d2a000000007f437a5734014057432000004f17190a5ac33516081213010e12a4930000
  | 60 => 0x7348132a000000000000000000009f13a2489fb00000a81395d6c4970000000073ba3697a331b6c71f2aa613a1890c30bb540000af5a009200004db0c95400000000000089c300000000a70200000000afc7000064c329aa0000000000000000000034c5000041461788acb10000241469228ec376479ab089a994970000
  | 61 => 0x3c15d25a212000000000000000005b55000000003f950000acc7e3b30000000000000000f354f45710994520000000005430a51300002aa02042511b0000571b00008996a896000026c90000e4ca000001190000abb1101200007ea232160000e3ca54a924970d5600005bc7314775cb3797a34800000000b15700005654
  | 62 => 0x9da00000000e4b3bad40000cf80f3830000ef57c8d4a9a90000000000003e150000ee83b317d58b000000000000000000000000d4d100002b55000044d67330d732000000000000000000000000304586483e460000000000005aa90000274270b633c5462b3cc62220c19700001fc90000dac7000098b0472b301600000000
  | 63 => 0x3a150000a23000003d9557c8c4a200002f2b0000b229000000007c4800000000cdc7000000000000b2982c550000292022310000f12b3554ae47611859c86e18dbcab6290000000000005cc82820dfc742a0f22b60d7a757000081c83796d6ca0000000032960a471801112a3c460000b517000000000000000000000000
  | 64 => 0xab47c517d84a00006b010000aba9b74700000000402b0000d28b000037456ac83ac62420a3db00000000a32900008fc80000412b00002320000000000000000070c80000000000000000000065c8000095c8170131c50000311600008ac8000074820000000000000000000000000b310000000000000000c498b6c82e2b
  | 65 => 0xaca9b7c8000088170000342b00001097920a0000c72201018a8abb98b3a900007bbab9a953b10000352b0000888a0000c322000076480000baa9000000000000000018aac71126203345b7a93d466517c0170000000053c800002520b9470000000063170000784800006d5460819254000000006701e1a0f32b00003f15
  | 66 => 0x13c66da10000112b38c50000394600008717f1a90fbb70a9332000007831d646000000008d473720684700000000db390000000032c931a0b3ab62210000724300000f3000000000c7208daa0000662100000000000000000000ce46f0d40000000000000000b7abe738c3989517c522000035818a17b9300000c022ddd10000
  | 67 => 0xb8ab493000001346c29185a23f20bf51b8306d290344000000c793c80992000053a983430000381611a03da00000331641a15e43000000009148000000000000000000000000000000000000000000008caac2986521c89800005c470000000080020000940200000000e6c4000000000000000000003a200000e896852a
  | 68 => 0x4934c300a1375a200000000000059a900008a22b8483145000031960000122000000000000000000000aada1bab05181fa00a98000086c80000000000000000000039950000000000003d150000000084a2c62b844800006e29c620000000000000b4a000004a301d03000000000000f32810140000
  | 69 => 0x335426a000000000074a162000000000e544000032c500003dc60000d3a8e245a0c80000000092a20d97d2a2192060296e98bd293e420000132be5110000d81400000000304900004d2b5f18b3966c18bcbaa1c8ad310000ab960c97cd090000000000003f490000df0900003b468f2200000000000012a00000059300000000
  | 70 => 0xc52b00000000122b0000000000000000a9c80000aea2cb4100000000be2900000000ed200000000000000000000000004d94eea80000b3a212ab00000000c729000000000000f3a800000000b1a2000000000000c8290000000000000000b5a2d2a80000000074b0000091a2000000003d5761290000
  | 71 => 0xd7940000783a00009bdb9b485b300000e4910000071406c700000ed500000000000000000000065600000000c59600004d17afc600000000a3b09edb0000000000000000bd960814000015081483000000000000000000000000000000009ed7d5a0be9600000000a730000000003d4200000000d4a0b1460000000000003349
  | 72 => 0x2020b946000000000000c31600000000d13900004d49000000000000e6568302e74597020000b22200000000d022cf4500000000e73300001d83bb460000e645f0d797c3000000000000d122735b0000201472c3a25b5c30c4910000db51000007c7d0510954b046f0b000000000db320bd7000011b10000e3910000
  | 73 => 0xc2160000d9d19c480000000050930000efb069959f570000c0b900000000000081300000cd8900000000000000009257372b6d5700000000000083c300000000000000000000000026975ec31f9776b1a9828030322000000000000000003a2b000000000000000000000000000000000000000000000000c716e3227bb1
  | 74 => 0xab321019cd08d494c1b900000000f3950000000000000000000000000000000043ab0000000000000000000000000000109252306fdb5a480000000094db44ab0000000000002720000000000000000000004d9200000000000000000000e55600005653a1a2aeb90000000098db95db00000000c81600000000
  | 75 => 0xb416c8d700000000000000000000bad70000c1d10000000000009ac8f22900000000000000000000d6c60000000099c80000000000000000000000000000000060d4000085d4a630000000000000bd32000000000000afb900000000e7a24bb000000000000000000000000000000000000000000000
  | 76 => 0xa4b00000000042ab0000000079d77f934bab00008922b82b0000000069a97513800a51305cb05648d83200000000d6200000000077437ac868810000000000002bab000052c300000000000000000000000000006f815bb00000e6a200002caba33a000073b178c89c2200000000000099db0000000000000000000070810000
  | 77 => 0x149400006e150000a8b000009f5b000000001708188364304aab0000000039209c5b9ec86015b1540000ac5a6d1500000000c35400000000000069480000000000000000952a00005ba1928a3620d90800000000a23acb00d9c7a2b18b0a0000afb1000000008e226448ca00a5b064a95ca100000719df288948f3574cabf115
  | 78 => 0x30016f5b00002214e34a945b0000c3a23ba000003381ba29d3d149c9820a2aab2bc9d8c65a309a5bb729452b0000000000000000705b00006d210000955b38a000000000be3a0000aeb1000072974c3a000000005795f2ab0000639558c30012c957d8ca00006895d01481b0bb570000f21502a1b846d20b728163a10000
  | 79 => 0x5fb0cc8026c2c2d4e2200000000000004417000020490000da47e5a23201000000000000c7a000000000e9a3d747000044aa0000e991cec6d315000000000000dd20b72b43c90000ed91c5a2000000000000b529dc20c0a2dd5127ab8930ac2949947101e0c60000a7c8e5335ea100009797c7a24c94efd7b7b2b3290000
  | 80 => 0xf1200000000000007ca00000000000000002a0a000000000000000020ab0000000000000000000000002c12000073290000d40b00000000000021ab282a2d2b00006dd78696d50bb49aec9158953fa14b1700004b12e02000005ec700000000000098ba4a179b440000d888e2a269db00000000b0d4f2c1
  | 81 => 0xd394000000000000f3150000000000000000000024ab000000000000742900000000000000000000d294000000001442f015d5470000422ad9a0b2a90000000000000000000084b000000000000000000000a3820f97003000003e2115c90000d8a000000000db4a51b000000000000049170000df470000f1ab0000
  | 82 => 0x2bb000000001d4200000000378a0000690675ba055a59b100000000571503bb00009ac400009b160000e5a000002dc9000000000000b39a22ab2949a2820000000060950000141400006d9523ab00000000000000002ac9da88d29560546e5b855400000000935b5f305f95dea0000000006c950000d78800000000
  | 83 => 0x3aaa05da0000000004b189853d2b00007e31000000008e859a853aaba5b10000d0c7e6b3b0b9000000003eab4914f257e55782c88430000000000000000000004c1400000f14e4890000bb320000da8bd1d127c20000d2b31dc90000d6b2efb23e8a224955c82b1400000000000000000000000000d40000035700000000ef46
  | 84 => 0x312b00001b49e7d7105aef4100000000ba1ad1c7000071c800000000000032ab4b97000071b096c8f4410000b51acd800000312a4a9700000000e122000029552a1220d642124b140000603000000000000093db000000000000449700000000cf080000d41500002d1237ab451200000000492b00000000000000000000
  | 85 => 0x1060000000001b0f01a000000000000ed1600008530000000000000000000000000000000b00000000000000000272be109000000000000db8b00000000499700001d30000000000000000000000000000000000000000000000000000000000000000000000000f1c60000000000000000043100000000e4a20000d0b3bb1a
  | 86 => 0x6180000000072b0d51400000000835bef1500000000000000007130dfa0000019c241c8e709000000000000ea1600004fc2489892dbbcc42ec90000000000001b03eb15198800004dba00000000e128693000000000000000000000f0c60000000000000000000000000000000096b00000000000000000030610b100000000
  | 87 => 0xcc8393050000000000000000503b4013000019c98e300000000000000d5a0c4800008505000004202fc99205000078a00000d33900000000000000001c30e5d6000035c80000ae390000023b00005906000000000000000046c9000000005306d95164156b060a9a033b0000f03069156606202bc039000000000000
  | 88 => 0x83db4f3b4f4200009da1cb8308d50000000000004fc92c490c5600000000000000000000045600000000f29ad24764db00000000bdb289db00000000ed9600000000d2c6ad942f120000471297b047c9000000007ea07c050000000088854fb09630abb2000000008d85c1390000ce834813e58b000000004e48e083bfc4
  | 89 => 0xdbd100000000000000000000f1300000000000000000f2c6000000000000000000000000000000001b4200000000000000005d48444900004612000000000000000082484c495831b21a000000000000000000001e0305a04b490000ada25d5b000000006530825b723005200000000000005edb00000000
  | 90 => 0x26987f98000000000000e8974a920000000000000000f39ae20b00008581ca03499200008c0100002b92dc034392000071480000ee9a000097300000d1b9e509964803867cb1d80be6d63c2b000000000000000000007d050000d0b900000000000000000000e7d64a49d6d10000d90b0a2000000000efc626ab000000000000
  | 91 => 0xc6a90000000000003d8a0000eaa200000000000002c30000000000005986000000000000380a00004c9200005830000000006b860000000000000000000066861fab00000000028a658a000067db00005ddb6d068cdb000082db1d3b638a00000000000000000000d34600000000000000c300000000000000006e06d4a80000
  | 92 => 0x67aae30b144900aa2818000000000698000075853b2a000000000000e89a0000e40b7b8556b100008805a356602a000092a100008d0500000000000000000000000000000000000020130000c4ab00009285000049d500004b5612c9b220000000000000628a0000872107a04a560000848500003f0a0000918500008b210000
  | 93 => 0x50980000000000001142394955b1d03375480000573000007b31e757000073d500000000000058480000224208430cc8d4c7332a65b07cc8000027c9db55000000000000d72331aaf0b2000000000000d4c628d515c2215600000000000027430000da2300001fc8ea9600000000d5c600004956df030000000000001242
  | 94 => 0x494300007a31c115df0b000013490000000017200000000042aa00000000000000000000c01500000000000017ab0000000000000000000000000000000000003bab00000000000000001bc900003bc2294200000000000009a0000000000e9920c90899000000000000a2b50000000074360000000000002a8a000019490000
  | 95 => 0x9fba00009a44362b00009429000000000000000000001bc20000000015958c5b0000000000000000000000000f98000000000000392b00003542e44400000000000052480000d42840c9cf8300000000000076c80000e1830000000000001642000000000000802928c300000000000021480000000000000000c715cd0b1820
  | 96 => 0xb03900000000000000001446e5d7ae1500000000c42b0000000046d500002f560000c8c5b2a0bbb2000000000000c23900000820000000002c0af0320000e2d7b4a200000000c595c62900002b0a052b58a20000eb220d8176a9000000000000d85519420000000000000000f33258226986000000007729000000001495
  | 97 => 0x68a20000000000008b290000f4ca042b0000000067a20000000000006a300000000004ab0000000000000000ac4563a20000000000009029be450000000052a2000062a200007ca927988f2900000000442a00000000bd4534c90000b9158905000000007d29adc3af158e059a0507a1a531000047d5
  | 98 => 0x9735000000005db6a10508a07a200000000000007ba9000000002213000000000000000000006ba20dda0aab0000882900000000b795725500000000ba950000000042d500002d5600000000000000000000000066a20000000000008d29000057b0584400007cc4b801000027aa000000000000000000000000000000000000
  | 99 => 0x35c2004362db00000000000087db0000404927180000b393b79300000000000000000a460000c6aaef29b4210000bb9529436143d746000020c8000000000000094600000000c59349c30000000000004b48000000000000000000000000c3c520aa000000000000000000008f3000000000000000007b20000000000000
  | 100 => 0x4ad60000c622b6ab00000ac6b4a90000000000007947b630cfca000000000000000000000d2b000002430000000000000000b8320000000076a0dfd500000000000000000000e1ca7f17000000000000afc3b901000000006e43000000000000000000000000000000000000000000000000000000000f180000000000000000
  | 101 => 0x94814b550000418a00008d146bc36417c5aa0198b5210398000041c2000000006ac3000000007794958134490000000000007a3a00009e0900000a95a3d654b1000093130000861300000000000075940a1500000000b2ab0b957ca0c4140000000000000000495500000bc60000000000000000b7da000000004c550000
  | 102 => 0xa130000074b600000d55660a0000000000000b2b07d6b08159446f2a79a95c14000075a024ba5c0a2aa1b18100007ab168145a3a891779310000000000000000574407c37bc4b7810000000053145b0a8bc30000850100000000000095c3000066c3030a8ac38d810000000070c300006ab0000065c3000000008114204890c3
  | 103 => 0xd7c600000000c72a55a2b3a1000095447aa918a056ba000079b1000000000000a729012ab89517a0978188a10000000000000000000000008fb0c90a0000b214172b000080567ba035aab6146344c80a884481c3182b0000000000000000000000005cc3000000000000b95a88c350210000702abd4480a16d8a000063c3a235
  | 104 => 0xb829000000005b36ab140000e14a141500009717712a000083a1482000007f4b0000000000000000000000001515000000000000f4c770d5c04400000000000000000000000041485d0a0000625b000000000000875b4818000000003b01000060aa0000922114010000000000007217eea900000000000000000000
  | 105 => 0x9e890000822100000000000000000000549bc5945a9b000048aa000000001f184e1300000000e8030000000000006cb0c4a00000b417e83940930000349300000000f4d6c794000000000000c6a2382100000000b429912915aa00000000b6b0cf4a0000f4d50000000000000cab0000e83221551d2128d60000b8b20000
  | 106 => 0xad39000002300000000000000000000000000000000000000000324800000000000000000000aab2000000000000bf392417000000005f2226170000000093a9000000000000000000000000000000000000198a00000000bec4000033c7000000003cc4000000000000000000005f150000000000003e4800000000
  | 107 => 0xb79401854f55adc7093b0385b65a80d6615b000000001b21865b6c30000000000000b847c1c4b5940000000000001e561f43b99400000bb029c8000000003d44000000000c2b00000000a1b0000026d600000cd50000000000000000000008560d01000000007a29b681033076203013000084290000000091b00000bcb20000
  | 108 => 0x705500000000000000005b9400000998400a679400000000000000000000000000000000c42a6b94b2a10000000000bb00000000000000002a940000000000000000045a60c300000000000001bb55229d570000a0217b2986a94594000098930000000000008094af942d9400008c94ac9400000000000000000000
  | 109 => 0xb49786db461400000000000000000000000010bb2e14bc97000000000000bf9700002d1700000000000000001b4420b104da6a94000087c4000000000000000010300000000066c400008bc400009535000000002a17000000000000000000000000913042170000099300006dc3000000000000000000000000000000000000
  | 110 => 0x7043890a0000000065434797000000000000904300000000000000000000000005316b4300008f4300000000000000000000000000006a430000000000000000000000000000000000000000000065c47f3a8ac454310000929346438593698100002fc8000000000000000000000000a9160000a116000000006d30000094c4
  | 111 => 0x8843000024c8b05a00000e9700000000634300001fd500002756000000000b30425564a12dd600000000000000008d430000000003b00000253a0000000068430000923000005aba000078b10000c8d12e4302b00000000047c80000000000000000c9d18b430000000000000000000095430000664300008a432f9700000000
  | 112 => 0x7197000000003a4380a9ac13bab137c800000000013b00009dd74015a0a10000bbb10000000000000000000000000000000000000000a416be1399160000000000000000171701050000000000000305189400005b2900000000c69785db0000814300000000b8c7000009bbb15a00005c430000000035960000
  | 113 => 0x35477002b216bcd120d5000029560a012ed51214a9d726439d161314000022c800001397000014200000969700001694c14348a00000000000000000000000000000000000007d2200008182000052290000000015ab00000000000000003743000048177ca23ac84e444e9852a9000041c600003a81b313b7130000003b4f98
  | 114 => 0x83a90000618600007e220000000000008ca2000082c700005dc70000000000000000105547550000ad5a88a26f3010d650136b29161445c30c44772200002a48000058294f136a290000000000000000000000000000000076a21faa0000000058a937a1391400000000a72a000098162fd5000006140000000000005c02
  | 115 => 0x782200008da9881657290000000000000000899700000000000090a20000000000006329000097a900005e5500002dc3000068220000424800008ba900005922000000001a2bbf3a8ba2aab100008aa93b940000000000000000000038970000632200000000420190a900003fd76497000030d4622200000000000070305e82
  | 116 => 0x8c1642430000551b00002dc8871600000000179781db00000000561b0000181400000000c01891c8000000008ec74dd569c74d56000000001aa0481400000000000095303617000031544fa16b2200003f48ae1888a900007b96000071d500000000c4168f1679cb759600000000b6468a168405943000008d167acb0000
  | 117 => 0xa10945c800000000000000000000000000000000d53300000000000000000000e3570000000000007d4b000023a0000000004e17a3a90000000000003dc8000022a03d13bd483113000000001aabf3b20000000000000000000000005bdb0000a1ba000080db0000000074020000000000000000000033480000000000000000
  | 118 => 0x884800006248000000000000073bab20000000008748529b0000589b000000000000264800002e947c3a9dc85331329300005ab1000019d77d160db0000050971a200000000000007716774bb29625a0000073029e850000a7850000000031c8000024a0000000000000000000007e9700000000000000002a4300002631
  | 119 => 0x39a00000000000000dd600000000664855297e4b0000000022ba000000008b4857ba000077b1543a00007f3100003a48000000001a0a96c3000021a0000031200000d0da684871c39830cd44000000005b4800008d48eb2820a000003748000080480000390100008c48000000000000e7b86348000000006fb00000ac200000
  | 120 => 0x23ba5629eba0000000009ba2cec1c08b0000a0db3ea00000e9a00000000027a00000c18b00006157000082c3c4968f9615a03d20784b9456b6c65dc3244894b00000be516f48000000009f89000088960000362194480000000000000000142b000000000000a929000076c70000904838a1a930b022000000000755c9a9
  | 121 => 0xc0ba0000ac314214da55000000004e2b5d14ccc1f4322a14000000000000eda03e0a5b5b9930a13a0000bd5100000000000000003c8a0000451400000000000000000b99000000008c960000000000000fda00008796000000000000815b4ed5d32250569a892e480000c7ab821400001aa100000000cac17a22b320
  | 122 => 0x7144152a1608120a00001ac441570000459734d41103b1d700007097000011889e05d688a7050000a95700009d960000054904c2a89348ab00000000d5a26cd43c0a42970f31095aa69300006c2900000000cd820000000012884c310000d5b346487b570a4956d70000e3d700000000000000000000000081b5000000006f36
  | 123 => 0x302a000048950000189500000000000000000000d8b900000000000000000000d2da0000e4c5179500000000000084221b8a000000006ea90000000069019597000013813501cf44044700000000e238a593e8a82a2005c206bb8897e744128a00004b31322a2514d02800001108c1ba103bab3100009d4830aa990900000000
  | 124 => 0x77cb67c7412100000494b0570594d19535c5a59640469a9600000000000000000000d095ba540000000081c700005cc7c85416aa03920000000000000000a9b0b3979cb0419506d504c905420000000000000e5600000000000055a97dcb93a2898a879725975f290000000005470000000000004aba8dc7000068c755541221
  | 125 => 0x64a20000000000008e2900009729000000000000e5b8000099960000000000000000339600000000063b00000000000000000000000092480000000000000000a08991220000531b09c661a9f0c10000aec7001999130eb0e72032c70219c411f1c100000000000042201921e620000019571746000049bac257
  | 126 => 0xdb080000000000000000000000009db0000025b100000b4630c50000cd02abc7c5970000c9d40000000000000d1700000000000000000000af4700006443000000008135000000006fb600003c950000000000000000000069a28e4300005d82854871820000000000006943d35a000000000000000000002da0000000000000
  | 127 => 0x2296df5463c85443d84700000000e14645a0000088c8a99662c8a19600002396000000009d09000087c80000a713000000000000be20000000000000000000007430793a00005a31bd20601800006d18000011aa41d79809000034540995000000000947e54a0000000084d7c0975fd700000000000000000e1700000000
  | 128 => 0x7d430000000000000000000000000000950100000000b2970000d9c6b5130000000021140000000000000000000000000000b8b0000000000000000000000000000099a2000000000000000000000000000000000000000000001688000000000000000000000000000000000000000000000000
  | 129 => 0x8943000000002b120000000000000000000000000000514800000000c4200000000000000000000000000000d3a000000000a12200000000000000000000000000009aa2b7320000000000000000000000004ac9000000008fc70000000038ab128374c8000000000000000000000000000032a0880a00007343
  | 130 => 0x72aa000000007c229401000000000000000083d68da2000000000000000000000000000000005548000000000000000000009adb0000000000008d960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a0a0bc40000e2090000e8a2
  | 131 => 0x6b480000000000002445745b0000000000000000000000000000993a0612000000000000000005ab0000000000000000000000005d360000000000000000d914000000000000000000004ec9000000000000000000000000000054c700008630000093570000000000000000465600000000000000000000000000000000
  | 132 => 0x8dc3000000000000000015c600000000000000000000131700000000675b0000b632b21549d682a95bb60000374200000000ad43000000000000e91600000000000000000000000000000000000000002f1700000000000000000000000000001503523a00000000000004d500000000000000000000
  | 133 => 0x9d3a0000000053220000000070b0000033c200004899922200000000000000000000000000000000d3b3ab480000000000000000000000000000a782743a0000000000000000000000000000600100000000000000000000000000000000000000006ea10000000000005a060000000000000000cf020000000000000000
  | 134 => 0x44961220000151700000414000000000000000000000000000000000000000000004dd6000000009fa24c480000000000000000000000006f290d1239948cc72a21000000000000000000000000000010130000000002120000cdc50000000000001488000000000000000000000000e289000000000000000000000000
  | 135 => 0x5386000000000000000000000000000000000000000000006baa00000000000000000000000000008605e914e21100000000000000000000000000004f49000000000000000000000000bc32c23b00000000000000000000000085d700000000000000000000000000000000000000000000000000000000
  | 136 => 0x5286000000000000000000001fb1a3b10000000000004931000040d7000000000000000000004bc3000000000000b5a900000000000000000000000000000000000000000000000000000000d68b000000000000ad4600000000000000000000000000000000c04600000000d3b9
  | 137 => 0xb22b0000000000000000000000002f0a5bd50000f49400000000000000008a290000000000000000000000000000000000000000000000004ac80000000000000000000000002fc30000000000000000000000000000000000000000a2c3000000000000000000000000502a0000e609000000000000000000005c210000
  | 138 => 0x27144d55581700000000d94a9f220000000005130000000035d4000000004949000069149a16000000000000000000000000000000000000000000000000000000000000d18b0000000009c700000e9300000000000000004f2100000000000000000000000000000000
  | 139 => 0x9c160000000000000000000000000000000096db000000000000000085b000000000000000000000000000000000000000000000000000003ec8000000000000000000005557000000004ab1
  | 140 => 0xefa900000000000000000000000000000000733a000000005d470000000000000000ccc6000000000000000000000000000000000000000043d6aa4700000000000062c400000000000000000000000000000000000000000000000000000000af0b000000000000000000000000c0c60000000000000000000000000000
  | 141 => 0x5222000000000000000000000000000085a92c97000000000000000000000000000000000000000000000000a0b000000f5a0000000000001b880000000000000000000000009756000000000000000000000000000000000000000000001a95000036a000000000cbc187a90000000000000321000000000000
  | 142 => 0x4ac3000000002649000000000000000000000000000000003ac3a516000000000000000056a900000000000000004548000000000000253100009ea122b1000051b100000000984400000000ce0000860000000000007f16000000000000000000000000000000000000acc8
  | 143 => 0xec110000000000000000c6a000000000000000000000a6160000dfa20000000000000000000000003dc2000000000000bc290000000000007aa200000000000000000000000000000000000000000000000095aa000000000000000000000000000000000000000017c600000000
  | 144 => 0x519b0000000000004294000000000000000000004b43000000000000000000009c130000000000000000e92000000000000000008a5b000000008f810000c616000000000000c618b120d1c6000000000000000000000000000000000000000074db0000bec8000000001ed6
  | 145 => 0x7e430000cac6213100000000000000000000000000000000000080149e1300004c430000391700000000000000000000190300000000000000000000008179d4000000000000000000000000a243ab0b00000000000000000000000000000000c6910000c916000000000000000000003dc9000000000915000000000000
  | 146 => 0x71a9000000009e5b000095b590050000000055b03694000000000000000000004cd50000000036c800000000000000006eb0611500000000000000000000000057317dba0000c2d7000000004592000000006548000000000b150000000000000000000000000000000000000000000000000000000000000000
  | 147 => 0xc422091800000000000056b03a429d5b0000e89400000000000000000000069900000000000071db00000000000000000000000000000000000000000000000032aa86570000962a000000002e5600000000000000000000000000000000000000000000000000000000000000003c490000000057170000
  | 148 => 0xbfba0000000000000000000000009c930000000000000000234800000000000000000000bf460000429200000000c72b00000000583a000000000000000000000000c5910000000000000000000000000000000000000000000061db000000000000
  | 149 => 0x2c170000000000000000c1c30000de4600000000000000000000a03000009f9300000000000000000000000000000000000000000000cf03000000004456f1b000002cd60000000000000000000000006a223fc43347c99600000000c413000000000000000000000000c514154600000000000000000000
  | 150 => 0xbbab4a430000000025c9000000009a130000000000000000b7c74eb0000079a200000000000000000000000000000000b03bba980000000000000b4400000000000000000000000098c40000d0a200000006000012a10000000000000000000021131ba128940000000000000000000000000000000000009f96000028a0
  | 151 => 0xeca300000000000000000912958223c2000000000c9900000000000039430000e2440000000000000000000000000000000000007b22ef300000de030000000000004e1500000000000000000000000079290000000000000000000000000000000056c8000000000000000000000000000000000000f02b2694
  | 152 => 0xf4154bd50000812900000000000000000000000000000000000000003bc30000000000000000000000002e126244e8a000000000000000008adb2a920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 153 => 0xd99000000000000000036a18a4400009f2100000000000000005e4700000000000000008bdb00000000000000000000000000000000404478bad0460000000000000000000000000000000000000000000000000000000000008035000011c90000000000000000d9460000000000000000
  | 154 => 0x7521000000009a93000000000000e2ca00003b43000000000000000000000818000000000000b0987ec40000000000000399000000000000000000000000000000000000d48b0000000000000000000000000000000000002194000000000000000000000000000000000000000000000000000000006fd5000000000000
  | 155 => 0xd72070db00003614e915000000000000d994000056310000000000000000725b130343c800006ed7000000001203878a0000000000003e44de83000000000000000005d5000000000000000000000000000000000000000000000000000000000000000000000000000070360000000000001f9400000000dc46000000000000
  | 156 => 0x4356000025c32bd6000000000000000000000000000000000000c896c4150000d6a30000000000000000000000000000000000000000000000000000000081a100007556000000005b430000000035498282000000000000000000000000000027310000a022
  | 157 => 0x9e93000037c30000000000009ad7bf17000000006b15834700002f430000d2d1acb2000000000000000000008356000008c3000015010000000000000000000000000000c61100000000000000000000000000000000000000000000000074940000000000000000000000000000000000000000000000000000
  | 158 => 0x9cd700000000000088db649500000000000000009157109300000000000000000000afa22331c9309fc8000000000206000000000000ad95000000009bc4900100000000344500000000291400000000000000000000eba30000d515000000000000000000000000000000000000000000000000
  | 159 => 0x6bc70000e291000000000000000000000000000000000000000093d70000000000000000c2bb00000000000000000000562235c700000000000000000000000000000000000000009b9600000000000000000000000000000000c2c5b9b00000000000005797000000006ea2000000000000000000000000000000000000bc3a
  | 160 => 0x4455392a000000000000000065db00000000000000000000c8ab0000000000007cc300000000000040c80000b4930000000000000000000000005122000000001056000000005faa0000ae43f4280000000000008705f041b42b00000000bd173a97000000009c21a15bac47
  | 161 => 0x474800000000939339c80000000000000000dd83000000000000d2510ac40000d6510000000000000000000000000000000040c46a48000000004faa0000000032c20000000000000000000000009f3a00000000000080b5000000000000000000000000000000000000000000000000000000000000e0d1000000000000
  | 162 => 0xc9d7000000000000000000000000000000000000000000000000000000000000000000002dab00000000000000007f0500000000983ae92200000000000000000000000000009e440000000000000000000000000000000000004cd62217000000001bd7000000000000dcd1000000000000000000000000
  | 163 => 0xf94000000000000000000000000000000000000d7510000000000000000000008bb0000000066a10000ad18000000000000000000000000a92a000000000000000032420000000000000000bec500000000afda00003b140000000000000000000000000b93000096a900000000a75b000000000000000000000000
  | 164 => 0xcd0300007244000000000000df830199000000000000000000000000000062a18f010000c696000000000000af8b0000299300000000000000000000518600000000f0a9000000000000000000000000000035c900000000000000000000000000001c03bd97000099d70000000090c76a150000cb4600000000
  | 165 => 0x312000000001403563a00003616000091db000000000000000000000000000000000000db23e53800000000000000000000000000000000000008920000000000000000c49300000000202a00005a150000f029000000002d14000000000000152b0000000000000000b6b20000000000000000000000002e55000000000000
  | 166 => 0x6795000000000000000000000000000000000000029200000000c529000000000000000000000000000000000000000000000000000065a2b213000000009dba0000000053a20000000000000000909600004a5529170000000000000000000000002d970000000000000000000000000000f3c600000000000074ba
  | 167 => 0x158800000000000000000000000000000000000000000000000000000000000056a20000000000000000000000005aa200000000000000000000d0a0000000000000c2a20000000000000000f2b2000000000000ded100000000234200000000000000000000a8b1000000000000000042d60000000000000000000000000000
  | 168 => 0x5fa200000000000000000000000000000000000000008f2a0000eb200000000000000000ac8b000000000000000000000000000000007ad700000000000000000000000000004fd600000000000000000000000000000000000000000000a4b100009e22a0a200000000a1db000000000000000000007082000000000000
  | 169 => 0x43d50000018600000000000000007eba000000003342000061aa00001da1000000000000000000007e160000000000009435000000007b4b7c9700000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 170 => 0x56d300000000000000003245895bc913000000000000e33800000000164600000000000000000000000008c700005206000085290000d2330000000047810000000000001eb0000000000000000000000000000000000000000083c700000000000000000000000000002ec30000000000003843000066150000000000000c93
  | 171 => 0xc1300000000000000000d4461d7000000000000cc00084727d50000000000004e460000000000000000c9b2a9aa0000000000000000000055d7000000004a310000000000000f9900000000000082295c360000000000000000a093d34700005c5b00002d550000000000000000000062150000000000000000000039150000
  | 172 => 0xe233beb200000000000000000000000000000000dad500000000000000000000000000000000000000007048c15110d50000c2b99c890000738200000000000000000000000000000000000000004bc800000000000000000000a4130000000000009b130000000000005c8200000000af39000096430000000000000000
  | 173 => 0x925b19c4000000000000f05496d60000000000000000000000000000000000000000000000000000000000000000000000000000000000004fd5000000000000000000000000000000007f96000000000000000000000000000000000000aac70000000000000000000000000000000000000000000000000000000000000000
  | 174 => 0xb0bbba1800000000000000000000000000000000bda900009a0900000000000000000000000077c80000000000000000000000000000000000001e3000000000000000000000289700000000000000000000000000002749000000006c98368ac617000045170000694700000000000000000000000000008c2a00000000
  | 175 => 0x86d7000000000000000000000000000000000000000000000000bcc5000000000000000000000000a7c4d02000000000000000000000a096000000000000e4a0000000007d970000000000009d22000000000000d3c70000000000000000000000000000402100007ad3000000000000000000000000c3570000000000000000
  | 176 => 0xb7c639c6000000000000000000000000000000000000bf220000c698000000000000000006190000341326140000000081210000715500000000000000000000581b00000000000000000000b4abe120000065159ea2ed235b140000000000000000a95b0000000079ba000000000000000000000000d9b20000d4a200000000
  | 177 => 0xefd400000000000000000000000000000000000000000000000087c300000000000000000000000000000000000000000b9800009c857b970000000094b500000000000000000000000000000000ee230000000000000000000064440000000000000000000000002fd60000000000000000593100000000e2b300000000
  | 178 => 0x790500000000bf1800000000000003c300000000a7b00000000000005a17000000000000000000003ec9000000000000000000000000000000000000000000000000000000000000000000005f98000000000000000000008e470000000000006695000000000000000000000000000000000000000000000000
  | 179 => 0x419300000000000030c8000000000000bc93000000000000a00500000000000000000000d8d500000000000000000000000000000000000000000000000000000000000000000000000000005cdb0000000000000000000000000000e24a000000000000000000005e5bc3d70000000000000000b018000000000000
  | 180 => 0xe3c50000d3da000000000000000000000000621700000000000000000000000000000000000000004042ba15000000000000000000000000e820ea9400004b3a00000000000000000000000080c70000773a0000000000000000000000000000000000000000000000000000000000000000000000000000965600000000d639
  | 181 => 0xdf550000000000000000a0090000000000000000000000000000000000000000000000000000000000007616000000000000000000000000000000000000000079a0000000000000000000000000000000000000bab0000046550000aa9411950000763a0000000000000000000094d653c30000000000000000
  | 182 => 0x6bb000000000000000000000bf8b000000000000e2570000000000000000c0c3000000000000000000007aa000000000000000000000000000000000000000000000000000000000000000009a57000000006d5b000000000000000000000000ac320000000000000000
  | 183 => 0xb495000000000000000000000000000000000000000003d700000000000000000000000000000000000000000000000000000000000000000000000000000000000007d5a7dbc0c4d70b0000000000002ad60000000000000000000000000000000000000000cfc400000000f3d400000000000000000000af22
  | 184 => 0xe929b0950000000000001017000000000000ae20e046000000000000e44a4ec25e02000099934f18000065950000000000009d939b9300000000a9db0000000000000000000000000000000000000000000000000000000000000cc40000000000001d1400000000
  | 185 => 0xf0ab000000000000000000000000000000000000000000000000000000000000af2000000ab100000000000000000000000000000000000028310000000000000000000000000000000007180000000000000000000000008522000000000000c51600000000000000000000000000000000000018460000eaa00000
  | 186 => 0x3193000000000000000000000000314200000000000000000000000000006397000000000000000000000000000052470000bea0000000000000000000000000000000000000000000003416d5b90000000000000000000000000000000000000000000000000000544800000000000022c5af460000b8da4420000000000000
  | 187 => 0x5400003ed700006597000000000000000000000000eb9600000000000000000000000000000000af140000000000000000000000000000000045550000000000000000000000000000d30b000000004144000000000000000000000000000000000319000000000000000000005806
  | 188 => 0x57060000000000000000000000000000b01500000000000000000000000000000000f34100008082eb140000000000000000000033c90000000000000000000000000000000000000000000000000000000000000000000000000000019200000000000000000000000000007631000017aa0000aac52855000000000000
  | 189 => 0x7694000000009a21000000009644be97000000000000000024c3000000000000000000000000000006c30000000000000ec80000000000000000000000000000d9390000000000008faa78a2000000000000000000000000
  | 190 => 0xdb200000b32b000000000000000000000000000000000000000000000000000000001fc200000000000000000000000000000000000000000000b1c6000000000000000000000000000000000000000000000000e433000000000000000000007ec30721000000000000000082d600009e960000219300000000
  | 191 => 0xb81500000000000000000000f1320000000000000000000000000000ec160000000000000000000000000000000030ab70c40000e309085551a900000000000000000000000000000000cf890000000000000000000000000000000000000000f429000000000000c3930000c5a9000000000000441434c8000000000000
  | 192 => 0xb41300000000000000000000da94000000000000f4c10000000000005347a05b0000000000000b180000000000004ab0000000003b17000000009d13000048a100005231000000000000d35100000000000000000000b5986e860000e2b800000000593a0000000000001d9400000000b1950000000005b10000000000000000
  | 193 => 0x1297a229000000000000000023140000000000000000000000000000000000009fd700000000000068150000000000000000581545d6000000000000000000000000475604c700000000000034c700000000205500000000000000000000d9b9648600000000000000000000000000000000000000000000629700000000
  | 194 => 0x95b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086a2000000000000000000000000000000008d010000000023450000000000000000000000000000000000000000000000000000d1b30000
  | 195 => 0x21170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002595000000000000000000000000000000000000f057000041c400000000d439000000000000c9930000000000000000000014c6000000000000aa939322000000000000000031c2
  | 196 => 0xd19400000000000000000000000000000000000000008147000000000000000000000000b42200000000000000007d3a00000000009900000000c4a9000000003b953fc6000000000000000053ba000000000000000082560000000000000000b11500000000000000000000000000000000c93200000000
  | 197 => 0x7c16c13a909400000000ef9500000000000000000000000000000000000000000000838a000000000000c33b00000000000000000000000000000000000000000000000000000000000000000000000000000000be320000cdc1000013aa000000007922e8aba0c4000000000000000000000000000000000000000000000000
  | 198 => 0x75c7d015000000000000000000000000000000000000000000000000000000000000000000000000e54500000000c92b0000000000000000000000000000000000000000000023b10000000000001a440000162a00000000000000000000000000009e16000000000000000000000000e15500000000000000000000
  | 199 => 0x48940000000000000000000000000000000000000000000000000000000000000dd500000000a3c30000000000000000000073b60000000000000000000036c5000000000000000000005ba9a1c4aa290000000000006106000000000000000000000000ab5a031800000000000076850000
  | 200 => 0x9b220000000000000000000000000000000000006f820000000000000000ab94e2d6000000000d93000000000000000000000000000000006ddb00000000d05a00000000000000000000000000000000d6b90000000000000000000000000000000000000f17000000000000000028170000000096350000f295
  | 201 => 0x9629000000000000000000000000000000002d200ac23b97000000000000000072c864c400000000000000000000000000000000000000006022000000000000000000000000000000000000000060069bba00000000000000003649e9110000000000000a54000000000000cd470000000000000000
  | 202 => 0x1f440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000243a0000b1d4c1c60000e3a20000000000000000000038c2000000000000000000000000000000000000d61400000000000000000000750500002e8a00000000
  | 203 => 0x1dbb0000569b0000000000000000000000000000000000000000704400000000000055d30000d78b000000000000902a00000000cf090dc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118abda0000000000000000000000000000000097820000
  | 204 => 0x53c73cc23d0a00000000000000000000000000000000000000000000000004a00000482100000000000000000000000000000000000064210000000000000000000000000000000000000000000000000000000087a10000000000008f94a9050000b92b0000dbd57c96000020970000000000000000000000000000
  | 205 => 0x6315000000000000000000000000000000000000000000000000000055ba00003f4400000000000029b10000000000000000d7d5000004d6000000000000000000000000038a0000000086850000e92b0000542200000000000000000000000000000000000000000000000000000000000000000000cf46559b
  | 206 => 0x849300000000000000000000000000000000000096010000000000000000000000000000513a000000000000b0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab29760500000000000000008314000000000000000000000000000000000000
  | 207 => 0x79d3d0a80000c69568a94b9200000000000000000e557629000000000000000000000000000000000000b9c8000000005fd400000000f2a90000bfa200000000000000000000000000006086000000000000000000000000000000000000000000000000000000000000222a000051c7000000000000
  | 208 => 0xa7a9000000000000000000000000000000000000000000001803f0a80000000000000000ce41000000008eaaf2d400000000000000000000c51300000000000000000000000000006a2a000000000000000000001dd600000000daca000000002797d314a74400000000000000000b19000000000000000000000000
  | 209 => 0x52150000000000007e480000000000000000000000000000d94700003645000000000000000000000000000000000000000000000000000000000000000014aa000093965f8600000000000000000000000000000b570000000000000000df2000000000000025940000432bd1140000c23a910aac96511500000000
  | 210 => 0x29d50000b198000000000000da32000061a20000000000000000000000000000000006a1000000006617000000000000c714000000000000000000000000000000000000000000000000000000009014c33a000000000000000058b1000000000000
  | 211 => 0x2c92000000000000000000000000000000002bc30000000045d5000000000000cf8b000000000000c39100001f9300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a9700006198000000000000000000000000000000001808511400000000
  | 212 => 0xae14000000000000000000000000000000000000000000000000000000000000d1a20000000000000000000000000000e1d17bcb000000000000000000000000000000000000000000000000414200000000000000000000a0850000000000000000ea230000a7d70000000000000000000000000b13000000000000
  | 213 => 0x52b0e828000000000000000000000000000000000000aa480000000000000000a04400009b5b000000000000eb230000000000003b812f2112d5000000000000000000000000c2ba000000000000000000000000000000004bba
  | 214 => 0xcc410000000073550000000000000000000000000000000000000c0100000000000000000000243100000000000000000000000000000000029800000000000000000000c1a2000000000000000000000000000000004694a2a90000000000000000c3ba000000000000000000000000000000000000000000009aa1
  | 215 => 0xd923191500000000000000000000000000000000000048930000f3037336000000000000000000000000000000000000b321bc482b9400006d86000000000000000000000000000000007b540000000000000000ae5a00000000000000000000000000000000000000000000000000000000000000005d2100000000
  | 216 => 0x700128980000000000000e1300000000e63300000000000000000000b420000000000000b518000000000000000000000000000000000000000000000000000000000000baab9896000000000000000086160000be0b619500000000e6a000000000000000000000000000000000000000000000000000008b2200000000
  | 217 => 0xd48455600000000000066a982430000000000000555f1548fa9000000000000000000008ab00000000000006c8664060000000002d7000000000000000000000000000000000000000000000bb10000794b0000b9c70000000000000000000000000000000051952b8ac1a000000000000000000000000000000000
  | 218 => 0x1944000000000000000000000000dab20000159474b116490000263a0000bbd4000000000000000000000000000000000000efa800000418000085160000000000000000000000008a97000000000000000000000000774700002c8a000000000000000000000000000000000000000027b10000
  | 219 => 0x2c2b0000000085aa0000af9800000000000000000000d839000000000000000000000000000000000000000091d4000000000000d84600000000000000000000000056d4b52b000047c3000000000000aeda00000000000029310000432a9e570c5a72820000000000000000000097aa00000000000000000000000000000000
  | 220 => 0x5e367c4b0000000000000000000000000000000000004dc8a7aa00000000e855000000000000244300000000000000003f5700000000000000000000000000005214342ae7c400006fc4000000007a5300000e3000000000d9a30000
  | 221 => 0x553a0000000000000000c9984b94000000000000d95500000000605b000000000000000000000000000001546f97000098a209d40000000000000000e891000000000000c83200000000305400003997000000000000000000007ec8000000000000302b0000000000001481000000000000000000000000000000000000
  | 222 => 0xc9abb398d5d10000082100000000573a000000009b0500000000000000000000000000000000000000008e9666970000000000000000000000000000000000007c2022970000000000000000000000000000000000000000000000000000000000004249000000000000ad140000000000000000000000002ad500000000
  | 223 => 0x5c700000000000000000000000000000000000000004314000000000000000000000000cd4600000000aa130000000000000000000000000000000000000000000000000000000000000000000000000000dbc700000000000000000000000000009bd700000000000000000000000000000000000000000000e5c50000
  | 224 => 0xb9290000000000000000e147000093160000da4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef83000000000000df89512900000000
  | 225 => 0x5ed5000000008a3000000000000000000000000000000000000000000000000090db0000000000000000c7170000000000000000000000000000000000000000000000000000000000009813000000000000000000000000000000000000000000000000d328000000008c220000
  | 226 => 0xc254000000000000000000005c55000096b500000000000000000000000000000000000000000000000077850000000000000000544771020000000000003cd700000000000046d6000000002294000000000000000000003baa42c9000000000000000000007ba252ba7dc8000000000000000000000000000000000000
  | 227 => 0xeeabeaa900000000000000000000be9300000d9200003894591b68aa000000000000000055310000000000000000eb1a00002a970000000000000000000000000000118300000000000092130000000000000000000000000000000000000000000026aa000000000000e75600000000
  | 228 => 0xc429000000000000000000000000b515000000000000000000000000000000004d436aaa00000000000000000000000000000000b9ab0000462a000000000000000000000000000000000000000045c900000000014700000000000000000000000000004412c615000000000000000000004e2a0000aa20000000000000
  | 229 => 0x9cba000000009105658600007a488a216fa90c923a140000e0a000000000bfc3000000000000a1a10000000000000000c797805b31490000000000000000000012560000000000000000000000000000000000000000810a0000000000008e4800000000000000000000000000000000000000000000000000000000
  | 230 => 0x9b854cb16c2200000000000000008ddb00000000000000000000b9b2000000000000000078c75d02000000000000e1d50000000000002f550000e4c4000000007dc400000000000000000000000000000000000000000000c8a900000000000025ab000000000000000000000000c84500000000000000000000
  | 231 => 0x49b1b94800004394000000000000f3290000d74a0792000000000000000000000000000000007b3a00000000000000007517000000000000000000000000084a0000db470000000000000000000000000000000000009022c929b5a000000000000000000000000000000000000000009c440000d551000000000000bb18
  | 232 => 0x80b00000770500003c57000000000000d495a3020000929600000000000000006a81000000000000000000000000000000000000000002c400000000000000000000000000000000000000006622d24600000000000000003442000000000000000000006c8a5ca984540000
  | 233 => 0x692000000000000000025c2000000000000000098d7000000003c21000000000000000000000000000000000000000000000000000000000000000000003e950000000000000000c9c500000000d1a80000000000000000000000000e44000000000000c6ab0000000000000000dbb9000000008e2a
  | 234 => 0x25ba000000000000000000180000000000000000000061b000000000000000001b089a30000000000000000000000000249400003ea100000000000000000000000000000000000000000000000000000000000000000000bd16000000000000000000000000000000000000000000000000000000000000c718
  | 235 => 0xeb290000000000000000000000000000000000000000599b000000000000f4bb000000007f97000000000000000000000000b516000000000000000000000000000000000000299700000000000000008ea20000000000000000000000000000000000000000c1980000000062860000b118000061d43642000000005cd5
  | 236 => 0xeb1100000000000000002b97e1a20000000000000000000000001d08a9850000000000005dc800000000000000000000000000000000000000000f93000000000000000000000000000000000000000000000000000000006edb000000000000d6080000832100003c135f54000000009348815600000000d64a
  | 237 => 0x7017000000000000000000000000000000000000e3a0bd3a0000af310000000000002bc800000000000000000000000000008cb000000000000000000442000000000000000067a900003e20000000000000000000005e8a0000000000004115000000004d1200000000b2a20000000000000000d333000000000000000071b6
  | 238 => 0xe1d400000000000000000000000000000000c1221983000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1223dc400000000000000000000000000000000a2db814800000000000000003ec40000000000000000000093540000daa000000000c2a00000
  | 239 => 0x9f30539b000000000000000000000000000000000000474300000000bfb90000000020c2000000000000000005c9000000000000000000000000000000000000000000000000000000000000d039000000000000b054000000000000000000000000eed40000bdc80000000000000000000000000000
  | 240 => 0x13022c300000000000000000000212a6c150000a185000000006a470000000000000000be8b00001b833dab0000000000000000000000000000000001c730960000000000000000000000000000000068290000c0d100000000c59871aa75a90000000000000000000000000000000060db000000000000000000000000
  | 241 => 0x982239c9985700000000000000000000000000000000bd8b000000000000000000000000000000000000000000004ea1cdc4000017030000000000000000000000000000000000000000000051c81b460000000000000000672200000000000024c20000688600000000000000000000000000000000
  | 242 => 0xa73100000000000000000000000000000000000000000000000000000000000000000b42000000000000000000002ed6000000000000000000000000594800000000000000000000000000000000572258ba51c30000000000000000000087a2000000001c2100006a86000000000000000000003714aac80000ab4500000000
  | 243 => 0x3ac9000000000000000073311255000000000000000000000000000000000000529500004717489700000000000000000000000000000000188800006bc80000d44600000000000000003f4600000000892900000000000000000000db88000000006b2a0000000050a1713683350000000000000000000000000000ac939c96
  | 244 => 0x25c8000000004d48000055d48f470000000000000000000009c90000f2300000aa0b000000000000000000000f13024400000000000000000000d8230000000000000000000000006e2100000000000068c30000000000000000b8a9203100005da900000000000000000000ef2b0000000000000000000000000000
  | 245 => 0x3f424443000000000000eaa3000000000000000000000000000000005395000000000000000000000000000016954f9300000000a048000000000000000000000000000000000dc40000000000004d31000000000000000000000000000000000000000000000000000000000819000000001b5700000000
  | 246 => 0x8edb0000000000000000109800000000000092d700000000000072db00000000000000000000000000001315000000000000d7c78622000000000000000073db00000000000000000000000000000000e33300000000000000000000000000000000d9d500000000000000000000000000000000000094a900006747
  | 247 => 0x7aba000000007ad4239700004cba00000000000000000000000000000000000000009d21000000000000000000000000000000000000808a000000000000000000000000a214000000000000e5220000000000000000000000000000c293000000000000950200000000a6960d19000000008a9600000000
  | 248 => 0xb3940000000000007448000000000000000000000000000000001683481673c300000000e82b0000942a0000d8a30000000000000000f00300000000000059a200000000722a0000c52a000000002094000000000000000083290000000000000000000000000000509b00000000000000000000a3ba
  | 249 => 0x7f440000a9130000000000002842000000000000000000000000000000000000130800000000000000000000000000000000000000001bc4000000000000e2c500000000000000000000062100000000652900000000000000000000000010b000009fc40e19985b0000000000000000000000000000d22000000000
  | 250 => 0xd5a82e9700000000000000001208000000000000000000000000000000000000000028ab00003e9300000000000000001bc6000000000000b62b532900001146000000000000000066290000000000003942000092d40000000099c40000000000000000000037c2000084c88c47000000000000000000000000
  | 251 => 0x161500000000000028b1000043aa0000000000000000000000000000000000000000000023c5000000003ec60000a35b000000000000000000000000000000000000000000000000000000006ed4b3950000000004980000000000000000000000000000000000002ac82d8a00000000
  | 252 => 0xb3146ac70000000000006a0100009743000000005a860000ef033b2b00000000e68962a90000000019460000000000000000000000000000000000000000000000000000000000000000000000006d0a0000a49692c800000000b6a9000036c2000000000000000000000000000000000000000000009cdb000042810000
  | 253 => 0x24b1cd459e210000000000003a177943f4030000000000000000000000000000d98b00006c21000000000000000043120000000000007c290000b5976748000000000000000060a9000000000000000000000000000000000000000000000000000000000000000023430000d4474dc30000000000000000000018ab
  | 254 => 0x75440000000000000000000000000000000000000000ba4600000000b41800000000000000000000000035485c4800000000159700000000000000000000000000006fc3000026c38fc3d7b9bb2b6dd4000000009c3a000000000000000000000000000000000000000000000000000000000000000000005ac40000c03a0000
  | 255 => 0xe60b000000000000000000000000000000000000aec624c6000000000000000000000000000000009cc40c120000000000000000000030420000a2baaf431617858500000000000000007e204bd60000000000000000b9320000000000000000000000000000
  | _ => 0

private def row3WitnessSlot (idx : Nat) : Nat :=
  ((row3WitnessChunk (idx / 64)) / (2 ^ ((idx % 64) * 16))) % 65536

private def row3HashA (k0 k1 k2 j3 k4 : Nat) : Nat :=
  (k0 + 23 * k1 + 547 * k2 + 12289 * j3 + 675899 * k4) % 8191

private def row3HashB (k0 k1 k2 j3 k4 : Nat) : Nat :=
  8192 + ((k0 * 131 + k1 * 977 + k2 * 3571 + j3 * 6151 + k4 * 7919) % 8179)

private def verifyRow3Witness (k0 k1 k2 j3 k4 w : Nat) : Bool :=
  let uIdx := w % 16
  let pIdx := (w / 16) % 8
  let pos := w / 128
  (uIdx < 12) && (pIdx < 6) && (pos < 490) &&
  (let s0 := (scaleCanon3Table uIdx k0).1
   let s1 := (scaleCanon3Table uIdx k1).1
   let s2 := (scaleCanon3Table uIdx k2).1
   let sj3 := (scaleCanon4Table uIdx j3).1
   let si4 := (scaleCanon3Table uIdx k4).1
   let t := applyPerm3Tuple pIdx s0 s1 s2
   rawEntry pos == packOrbit5 t.1 t.2.1 t.2.2 sj3 si4)

private def hasRow3Witness (k0 k1 k2 j3 k4 : Nat) : Bool :=
  verifyRow3Witness k0 k1 k2 j3 k4 (row3WitnessSlot (row3HashA k0 k1 k2 j3 k4)) ||
  verifyRow3Witness k0 k1 k2 j3 k4 (row3WitnessSlot (row3HashB k0 k1 k2 j3 k4))

private theorem verifyRow3Witness_sound {k0 k1 k2 j3 a4 w : Nat}
    (hk0 : k0 < 22) (hk1 : k1 < 22) (hk2 : k2 < 22) (hj3 : j3 < 55)
    (h : verifyRow3Witness k0 k1 k2 j3 a4 w = true) :
    ∃ uIdx < 12, ∃ pIdx < 6,
      let s0 := (scaleCanon3Table uIdx k0).1
      let s1 := (scaleCanon3Table uIdx k1).1
      let s2 := (scaleCanon3Table uIdx k2).1
      let sj3 := (scaleCanon4Table uIdx j3).1
      let i4 := (scaleCanon3Table uIdx a4).1
      let t := applyPerm3Tuple pIdx s0 s1 s2
      (t.1, t.2.1, t.2.2, sj3, i4) ∈ assignedOrbits := by
  dsimp only [verifyRow3Witness] at h
  rcases Bool.and_eq_true_iff.1 h with ⟨h123, hraw_b⟩
  rcases Bool.and_eq_true_iff.1 h123 with ⟨h12, hpos_b⟩
  rcases Bool.and_eq_true_iff.1 h12 with ⟨hu_b, hp_b⟩
  have hu : w % 16 < 12 := of_decide_eq_true hu_b
  have hp : (w / 16) % 8 < 6 := of_decide_eq_true hp_b
  have hpos : w / 128 < 490 := of_decide_eq_true hpos_b
  refine ⟨w % 16, hu, (w / 16) % 8, hp, ?_⟩
  dsimp only
  have hs0 : (scaleCanon3Table (w % 16) k0).1 < 22 := (scaleCanon3Table_spec hu hk0).1
  have hs1 : (scaleCanon3Table (w % 16) k1).1 < 22 := (scaleCanon3Table_spec hu hk1).1
  have hs2 : (scaleCanon3Table (w % 16) k2).1 < 22 := (scaleCanon3Table_spec hu hk2).1
  have hsj3 : (scaleCanon4Table (w % 16) j3).1 < 55 := (scaleCanon4Table_spec hu hj3).1
  have ht := applyPerm3Tuple_lt (pIdx := (w / 16) % 8) hs0 hs1 hs2
  obtain ⟨⟨a0, a1, a2, a3, a4'⟩, hmem, hb0, hb1, hb2, hb3, hpack⟩ :=
    mem_of_checkRawList assignedOrbits 0 (w / 128) rawOrbits_sound_check (Nat.zero_le _) hpos
  have heq_tup := packOrbit5_inj hb0 hb1 hb2 hb3
    (Nat.lt_trans ht.1 (by decide)) (Nat.lt_trans ht.2.1 (by decide))
    (Nat.lt_trans ht.2.2 (by decide)) (Nat.lt_trans hsj3 (by decide))
    (hpack.trans (eq_of_beq hraw_b))
  rw [← heq_tup]
  exact hmem

private theorem hasRow3Witness_sound {k0 k1 k2 j3 a4 : Nat}
    (hk0 : k0 < 22) (hk1 : k1 < 22) (hk2 : k2 < 22) (hj3 : j3 < 55)
    (h : hasRow3Witness k0 k1 k2 j3 a4 = true) :
    ∃ uIdx < 12, ∃ pIdx < 6,
      let s0 := (scaleCanon3Table uIdx k0).1
      let s1 := (scaleCanon3Table uIdx k1).1
      let s2 := (scaleCanon3Table uIdx k2).1
      let sj3 := (scaleCanon4Table uIdx j3).1
      let i4 := (scaleCanon3Table uIdx a4).1
      let t := applyPerm3Tuple pIdx s0 s1 s2
      (t.1, t.2.1, t.2.2, sj3, i4) ∈ assignedOrbits := by
  dsimp only [hasRow3Witness] at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact verifyRow3Witness_sound hk0 hk1 hk2 hj3 h1
  · exact verifyRow3Witness_sound hk0 hk1 hk2 hj3 h2

private def checkRow3Slice (k0 : Nat) : Bool :=
  let s0_sd := sd3Fast k0
  u22Range.allTrue (fun k1 =>
    let s01 := s0_sd + sd3Fast k1
    if k0 <= k1 && allDigitsLe s01 3 12 then
      u22Range.allTrue (fun k2 =>
        let s012 := s01 + sd3Fast k2
        if k1 <= k2 && allDigitsLe s012 3 12 then
          q55Range.allTrue (fun j3 =>
            let s0123 := s012 + sd4Fast j3
            if allDigitsLe s0123 3 12 then
              let rem := ALL3_12 - s0123
              u22Range.allTrue (fun k4 =>
                if sd3Fast k4 == rem then
                  hasRow3Witness k0 k1 k2 j3 k4
                else true)
            else true)
        else true)
    else true)

private theorem checkRow3FirstSixth :
    (List.range 4).all (fun i => checkRow3Slice i) = true := by
  decide +kernel

private theorem checkRow3SecondSixth :
    (List.range 4).all (fun i => checkRow3Slice (i + 4)) = true := by
  decide +kernel

private theorem checkRow3ThirdSixth :
    (List.range 4).all (fun i => checkRow3Slice (i + 8)) = true := by
  decide +kernel

private theorem checkRow3FourthSixth :
    (List.range 4).all (fun i => checkRow3Slice (i + 12)) = true := by
  decide +kernel

private theorem checkRow3FifthSixth :
    (List.range 3).all (fun i => checkRow3Slice (i + 16)) = true := by
  decide +kernel

private theorem checkRow3SixthSixth :
    (List.range 3).all (fun i => checkRow3Slice (i + 19)) = true := by
  decide +kernel

private theorem sorted_row3_reaches_assigned_check {k0 : Nat} (hk0 : k0 < 22) :
    checkRow3Slice k0 = true := by
  by_cases h4 : k0 < 4
  · exact (List.all_eq_true.1 checkRow3FirstSixth) k0 (List.mem_range.2 h4)
  · by_cases h8 : k0 < 8
    · have h := (List.all_eq_true.1 checkRow3SecondSixth) (k0 - 4) (List.mem_range.2 (by omega))
      have heq : k0 - 4 + 4 = k0 := by omega
      rwa [heq] at h
    · by_cases h12 : k0 < 12
      · have h := (List.all_eq_true.1 checkRow3ThirdSixth) (k0 - 8) (List.mem_range.2 (by omega))
        have heq : k0 - 8 + 8 = k0 := by omega
        rwa [heq] at h
      · by_cases h16 : k0 < 16
        · have h := (List.all_eq_true.1 checkRow3FourthSixth) (k0 - 12) (List.mem_range.2 (by omega))
          have heq : k0 - 12 + 12 = k0 := by omega
          rwa [heq] at h
        · by_cases h19 : k0 < 19
          · have h := (List.all_eq_true.1 checkRow3FifthSixth) (k0 - 16) (List.mem_range.2 (by omega))
            have heq : k0 - 16 + 16 = k0 := by omega
            rwa [heq] at h
          · have h := (List.all_eq_true.1 checkRow3SixthSixth) (k0 - 19) (List.mem_range.2 (by omega))
            have heq : k0 - 19 + 19 = k0 := by omega
            rwa [heq] at h

end PureMaskBridge


section PackedDifferenceAndMomentBridge

private def packVec13 (f : Nat → Nat) : Nat :=
  f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * (f 4 + 16 * (f 5 + 16 * (f 6 +
    16 * (f 7 + 16 * (f 8 + 16 * (f 9 + 16 * (f 10 + 16 * (f 11 + 16 * f 12)))))))))))

private def packVec12 (f : Nat → Nat) : Nat :=
  f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * (f 4 + 16 * (f 5 + 16 * (f 6 +
    16 * (f 7 + 16 * (f 8 + 16 * (f 9 + 16 * (f 10 + 16 * f 11))))))))))

private theorem packVec13_congr {f g : Nat → Nat} (h : ∀ d < 13, f d = g d) :
    packVec13 f = packVec13 g := by
  unfold packVec13
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide), h 11 (by decide), h 12 (by decide)]

private theorem packVec12_congr {f g : Nat → Nat} (h : ∀ k < 12, f k = g k) :
    packVec12 f = packVec12 g := by
  unfold packVec12
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide), h 11 (by decide)]

private theorem packVec13_add (f g : Nat → Nat) :
    packVec13 f + packVec13 g = packVec13 (fun d => f d + g d) := by
  dsimp only [packVec13]; ring

private theorem packVec12_add (f g : Nat → Nat) :
    packVec12 f + packVec12 g = packVec12 (fun k => f k + g k) := by
  dsimp only [packVec12]; ring

private theorem packVec13_eq_ALL3_13 {f : Nat → Nat} (hf : ∀ d < 13, f d = 3) :
    packVec13 f = ALL3_13 := by
  rw [packVec13_congr (g := fun _ => 3) (fun d hd => hf d hd)]
  decide

private theorem packVec12_eq_ALL3_12 {f : Nat → Nat} (hf : ∀ k < 12, f k = 3) :
    packVec12 f = ALL3_12 := by
  rw [packVec12_congr (g := fun _ => 3) (fun k hk => hf k hk)]
  decide

private theorem packVec12_eq_ALL2_12 {f : Nat → Nat} (hf : ∀ k < 12, f k = 2) :
    packVec12 f = ALL2_12 := by
  rw [packVec12_congr (g := fun _ => 2) (fun k hk => hf k hk)]
  decide

private theorem allDigitsLe_step {x d b k : Nat} (hd_lt : d < 16) (hd_le : d ≤ b)
    (hx : allDigitsLe x b k = true) :
    allDigitsLe (d + 16 * x) b (k + 1) = true := by
  dsimp [allDigitsLe]
  have hmod : (d + 16 * x) % 16 = d := by omega
  have hdiv : (d + 16 * x) / 16 = x := by omega
  rw [hmod, hdiv]
  exact Bool.and_eq_true_iff.2 ⟨decide_eq_true hd_le, hx⟩

private theorem allDigitsLe_packVec13 {f : Nat → Nat} {b : Nat} (hb : b < 16)
    (hf : ∀ d < 13, f d ≤ b) :
    allDigitsLe (packVec13 f) b 13 = true := by
  have h0 := hf 0 (by decide); have h1 := hf 1 (by decide); have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide); have h4 := hf 4 (by decide); have h5 := hf 5 (by decide)
  have h6 := hf 6 (by decide); have h7 := hf 7 (by decide); have h8 := hf 8 (by decide)
  have h9 := hf 9 (by decide); have h10 := hf 10 (by decide); have h11 := hf 11 (by decide)
  have h12 := hf 12 (by decide)
  have hhorner : packVec13 f =
      f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * (f 4 + 16 * (f 5 + 16 * (f 6 +
        16 * (f 7 + 16 * (f 8 + 16 * (f 9 + 16 * (f 10 + 16 * (f 11 + 16 * (f 12 + 16 * 0)))))))))))) := by
    dsimp only [packVec13]; ring
  rw [hhorner]
  refine allDigitsLe_step (by omega) h0 ?_
  refine allDigitsLe_step (by omega) h1 ?_
  refine allDigitsLe_step (by omega) h2 ?_
  refine allDigitsLe_step (by omega) h3 ?_
  refine allDigitsLe_step (by omega) h4 ?_
  refine allDigitsLe_step (by omega) h5 ?_
  refine allDigitsLe_step (by omega) h6 ?_
  refine allDigitsLe_step (by omega) h7 ?_
  refine allDigitsLe_step (by omega) h8 ?_
  refine allDigitsLe_step (by omega) h9 ?_
  refine allDigitsLe_step (by omega) h10 ?_
  refine allDigitsLe_step (by omega) h11 ?_
  exact allDigitsLe_step (by omega) h12 rfl

private theorem allDigitsLe_packVec12 {f : Nat → Nat} {b : Nat} (hb : b < 16)
    (hf : ∀ k < 12, f k ≤ b) :
    allDigitsLe (packVec12 f) b 12 = true := by
  have h0 := hf 0 (by decide); have h1 := hf 1 (by decide); have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide); have h4 := hf 4 (by decide); have h5 := hf 5 (by decide)
  have h6 := hf 6 (by decide); have h7 := hf 7 (by decide); have h8 := hf 8 (by decide)
  have h9 := hf 9 (by decide); have h10 := hf 10 (by decide); have h11 := hf 11 (by decide)
  have hhorner : packVec12 f =
      f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * (f 4 + 16 * (f 5 + 16 * (f 6 +
        16 * (f 7 + 16 * (f 8 + 16 * (f 9 + 16 * (f 10 + 16 * (f 11 + 16 * 0))))))))))) := by
    dsimp only [packVec12]; ring
  rw [hhorner]
  refine allDigitsLe_step (by omega) h0 ?_
  refine allDigitsLe_step (by omega) h1 ?_
  refine allDigitsLe_step (by omega) h2 ?_
  refine allDigitsLe_step (by omega) h3 ?_
  refine allDigitsLe_step (by omega) h4 ?_
  refine allDigitsLe_step (by omega) h5 ?_
  refine allDigitsLe_step (by omega) h6 ?_
  refine allDigitsLe_step (by omega) h7 ?_
  refine allDigitsLe_step (by omega) h8 ?_
  refine allDigitsLe_step (by omega) h9 ?_
  refine allDigitsLe_step (by omega) h10 ?_
  exact allDigitsLe_step (by omega) h11 rfl

private def maskDiffAt (mA mB d : Nat) : Nat :=
  bitAt mA 0 * bitAt mB ((0 + 13 - d) % 13) +
    bitAt mA 1 * bitAt mB ((1 + 13 - d) % 13) +
    bitAt mA 2 * bitAt mB ((2 + 13 - d) % 13) +
    bitAt mA 3 * bitAt mB ((3 + 13 - d) % 13) +
    bitAt mA 4 * bitAt mB ((4 + 13 - d) % 13) +
    bitAt mA 5 * bitAt mB ((5 + 13 - d) % 13) +
    bitAt mA 6 * bitAt mB ((6 + 13 - d) % 13) +
    bitAt mA 7 * bitAt mB ((7 + 13 - d) % 13) +
    bitAt mA 8 * bitAt mB ((8 + 13 - d) % 13) +
    bitAt mA 9 * bitAt mB ((9 + 13 - d) % 13) +
    bitAt mA 10 * bitAt mB ((10 + 13 - d) % 13) +
    bitAt mA 11 * bitAt mB ((11 + 13 - d) % 13) +
    bitAt mA 12 * bitAt mB ((12 + 13 - d) % 13)

private def maskSumNat (m : Nat) : Nat :=
  0 * bitAt m 0 + 1 * bitAt m 1 + 2 * bitAt m 2 + 3 * bitAt m 3 + 4 * bitAt m 4 +
    5 * bitAt m 5 + 6 * bitAt m 6 + 7 * bitAt m 7 + 8 * bitAt m 8 + 9 * bitAt m 9 +
    10 * bitAt m 10 + 11 * bitAt m 11 + 12 * bitAt m 12

private theorem diffCount_setOfMask (mA mB : Nat) {d : Nat} (hd : d < 13) :
    diffCount (setOfMask mA) (setOfMask mB) (d : ZMod 13) = maskDiffAt mA mB d := by
  unfold diffCount
  have hflt :
      (setOfMask mA).filter (fun x : ZMod 13 => x - (d : ZMod 13) ∈ setOfMask mB) =
        Finset.univ.filter (fun x : ZMod 13 =>
          (bitAt mA x.val == 1) && (bitAt mB ((x.val + 13 - d) % 13) == 1)) := by
    ext x
    have hx_lt : x.val < 13 := ZMod.val_lt x
    have hsub : (x - (d : ZMod 13)).val = (x.val + 13 - d) % 13 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact zmod_sub_val hx_lt hd
    simp [setOfMask, hsub]
  rw [hflt, Finset.card_filter]
  have hterm : ∀ x : ZMod 13,
      (if ((bitAt mA x.val == 1) && (bitAt mB ((x.val + 13 - d) % 13) == 1)) = true then (1 : Nat) else 0) =
        bitAt mA x.val * bitAt mB ((x.val + 13 - d) % 13) := by
    intro x
    unfold bitAt
    have h1 : (mA / pow2 x.val) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : (mB / pow2 ((x.val + 13 - d) % 13)) % 2 < 2 := Nat.mod_lt _ (by decide)
    match (mA / pow2 x.val) % 2, h1, (mB / pow2 ((x.val + 13 - d) % 13)) % 2, h2 with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have huniv : (Finset.univ : Finset (ZMod 13)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have v0 : ((0 : ZMod 13)).val = 0 := by decide
  have v1 : ((1 : ZMod 13)).val = 1 := by decide
  have v2 : ((2 : ZMod 13)).val = 2 := by decide
  have v3 : ((3 : ZMod 13)).val = 3 := by decide
  have v4 : ((4 : ZMod 13)).val = 4 := by decide
  have v5 : ((5 : ZMod 13)).val = 5 := by decide
  have v6 : ((6 : ZMod 13)).val = 6 := by decide
  have v7 : ((7 : ZMod 13)).val = 7 := by decide
  have v8 : ((8 : ZMod 13)).val = 8 := by decide
  have v9 : ((9 : ZMod 13)).val = 9 := by decide
  have v10 : ((10 : ZMod 13)).val = 10 := by decide
  have v11 : ((11 : ZMod 13)).val = 11 := by decide
  have v12 : ((12 : ZMod 13)).val = 12 := by decide
  rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
  unfold maskDiffAt; omega

private theorem sum_setOfMask (m : Nat) :
    (∑ x ∈ setOfMask m, x) = ((maskSumNat m : Nat) : ZMod 13) := by
  unfold setOfMask
  rw [Finset.sum_filter]
  have hterm : ∀ x : ZMod 13,
      (if (bitAt m x.val == 1) = true then x else 0) = ((x.val * bitAt m x.val : Nat) : ZMod 13) := by
    intro x
    unfold bitAt
    have hlt : (m / pow2 x.val) % 2 < 2 := Nat.mod_lt _ (by decide)
    match (m / pow2 x.val) % 2, hlt with
    | 0, _ => simp
    | 1, _ => simp
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have huniv : (Finset.univ : Finset (ZMod 13)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have v0 : ((0 : ZMod 13)).val = 0 := by decide
  have v1 : ((1 : ZMod 13)).val = 1 := by decide
  have v2 : ((2 : ZMod 13)).val = 2 := by decide
  have v3 : ((3 : ZMod 13)).val = 3 := by decide
  have v4 : ((4 : ZMod 13)).val = 4 := by decide
  have v5 : ((5 : ZMod 13)).val = 5 := by decide
  have v6 : ((6 : ZMod 13)).val = 6 := by decide
  have v7 : ((7 : ZMod 13)).val = 7 := by decide
  have v8 : ((8 : ZMod 13)).val = 8 := by decide
  have v9 : ((9 : ZMod 13)).val = 9 := by decide
  have v10 : ((10 : ZMod 13)).val = 10 := by decide
  have v11 : ((11 : ZMod 13)).val = 11 := by decide
  have v12 : ((12 : ZMod 13)).val = 12 := by decide
  rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
  unfold maskSumNat
  push_cast
  ring

private def nodupLt13 : List Nat → Bool
  | [] => true
  | x :: xs => (x < 13) && (!xs.contains x) && nodupLt13 xs

private theorem nodupLt13_lt13 {xs : List Nat} (h : nodupLt13 xs = true) :
    ∀ n ∈ xs, n < 13 := by
  induction xs with
  | nil => intros _ hm; exact False.elim (List.not_mem_nil hm)
  | cons x rest ih =>
      dsimp [nodupLt13] at h
      rcases Bool.and_eq_true_iff.1 h with ⟨h12, hrest⟩
      rcases Bool.and_eq_true_iff.1 h12 with ⟨hx_lt, _⟩
      intro n hn
      rcases List.mem_cons.1 hn with rfl | hm
      · exact of_decide_eq_true hx_lt
      · exact ih hrest n hm

private theorem bitAt_listMask_nil {k : Nat} (hk : k < 13) :
    bitAt (listMask []) k = 0 := by
  have hb := (bitAt_packBits13 (fun j => if ([] : List Nat).contains j then 1 else 0)
    (fun _ _ => by split <;> omega)).2 k hk
  simpa [listMask] using hb

private theorem bitAt_listMask_cons {x : Nat} {xs : List Nat}
    (hx : x < 13) (hnot : xs.contains x = false) {k : Nat} (hk : k < 13) :
    bitAt (listMask (x :: xs)) k = (if k == x then 1 else 0) + bitAt (listMask xs) k := by
  have hb1 := (bitAt_packBits13 (fun j => if (x :: xs).contains j then 1 else 0)
    (fun _ _ => by split <;> omega)).2 k hk
  have hb2 := (bitAt_packBits13 (fun j => if xs.contains j then 1 else 0)
    (fun _ _ => by split <;> omega)).2 k hk
  dsimp [listMask] at *
  rw [hb1, hb2]
  by_cases hkx : k = x
  · subst hkx
    have hmem : k ∈ k :: xs := List.mem_cons_self
    rw [ite_pos' (List.contains_iff_mem.2 hmem), ite_pos' (beq_iff_eq.2 rfl), hnot]
    simp
  · have hbeq : (k == x) = false := Bool.eq_false_iff.2 (fun h => hkx (eq_of_beq h))
    have hnot_beq : ¬ ((k == x) = true) := by rw [hbeq]; decide
    rw [ite_neg' hnot_beq]
    have hiff : (x :: xs).contains k = xs.contains k := by
      cases hc : xs.contains k with
      | true =>
          exact List.contains_iff_mem.2 (List.mem_cons_of_mem x (List.contains_iff_mem.1 hc))
      | false =>
          apply Bool.eq_false_iff.2
          intro hcon
          rcases List.mem_cons.1 (List.contains_iff_mem.1 hcon) with heq | hm
          · exact hkx heq
          · have ht := List.contains_iff_mem.2 hm
            rw [hc] at ht
            contradiction
    rw [hiff]
    omega

private theorem pow16_sub_eq_packVec13_check :
    (List.range 13).all (fun a =>
      (List.range 13).all (fun b =>
        pow16 ((a + 13 - b) % 13) ==
          packVec13 (fun d => if (a + 13 - d) % 13 == b then 1 else 0))) = true := by
  decide +kernel

private theorem inner_crossFold_eq {a : Nat} (ha : a < 13) :
    ∀ {ys : List Nat}, nodupLt13 ys = true → ∀ (acc : Nat),
      ys.foldr (fun b acc2 => pow16 ((a + 13 - b) % 13) + acc2) acc =
        packVec13 (fun d => bitAt (listMask ys) ((a + 13 - d) % 13)) + acc
  | [], _, acc => by
      have hz : packVec13 (fun d => bitAt (listMask []) ((a + 13 - d) % 13)) = 0 := by
        rw [packVec13_congr (g := fun _ => 0)]
        · rfl
        · intro d _; exact bitAt_listMask_nil (Nat.mod_lt _ (by decide))
      simp [hz]
  | b :: ys, hnd, acc => by
      dsimp [nodupLt13] at hnd
      rcases Bool.and_eq_true_iff.1 hnd with ⟨h12, hys⟩
      rcases Bool.and_eq_true_iff.1 h12 with ⟨hb_b, hnot_b⟩
      have hb : b < 13 := of_decide_eq_true hb_b
      have hnot : ys.contains b = false := by cases h : ys.contains b <;> [rfl; (rw [h] at hnot_b; contradiction)]
      have hpow : pow16 ((a + 13 - b) % 13) =
          packVec13 (fun d => if (a + 13 - d) % 13 == b then 1 else 0) :=
        eq_of_beq ((List.all_eq_true.1
          ((List.all_eq_true.1 pow16_sub_eq_packVec13_check) a (List.mem_range.2 ha)))
          b (List.mem_range.2 hb))
      dsimp only [List.foldr]
      rw [inner_crossFold_eq ha hys acc, ← Nat.add_assoc, hpow, packVec13_add]
      refine congrArg (· + acc) (packVec13_congr (fun d _ => ?_))
      exact (bitAt_listMask_cons hb hnot (Nat.mod_lt _ (by decide))).symm

private theorem maskDiffAt_cons {a : Nat} {xs : List Nat}
    (ha : a < 13) (hnot : xs.contains a = false) (mB d : Nat) :
    maskDiffAt (listMask (a :: xs)) mB d =
      bitAt mB ((a + 13 - d) % 13) + maskDiffAt (listMask xs) mB d := by
  have c0 := bitAt_listMask_cons ha hnot (k := 0) (by decide)
  have c1 := bitAt_listMask_cons ha hnot (k := 1) (by decide)
  have c2 := bitAt_listMask_cons ha hnot (k := 2) (by decide)
  have c3 := bitAt_listMask_cons ha hnot (k := 3) (by decide)
  have c4 := bitAt_listMask_cons ha hnot (k := 4) (by decide)
  have c5 := bitAt_listMask_cons ha hnot (k := 5) (by decide)
  have c6 := bitAt_listMask_cons ha hnot (k := 6) (by decide)
  have c7 := bitAt_listMask_cons ha hnot (k := 7) (by decide)
  have c8 := bitAt_listMask_cons ha hnot (k := 8) (by decide)
  have c9 := bitAt_listMask_cons ha hnot (k := 9) (by decide)
  have c10 := bitAt_listMask_cons ha hnot (k := 10) (by decide)
  have c11 := bitAt_listMask_cons ha hnot (k := 11) (by decide)
  have c12 := bitAt_listMask_cons ha hnot (k := 12) (by decide)
  unfold maskDiffAt
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp; ring
  | _ + 13 => omega

private theorem crossDiffPacked_eq_packVec13 {xs ys : List Nat}
    (hxs : nodupLt13 xs = true) (hys : nodupLt13 ys = true) :
    crossDiffPacked xs ys =
      packVec13 (fun d => diffCount (listToSet xs) (listToSet ys) (d : ZMod 13)) := by
  have hmask : crossDiffPacked xs ys =
      packVec13 (fun d => maskDiffAt (listMask xs) (listMask ys) d) := by
    unfold crossDiffPacked
    induction xs with
    | nil =>
        dsimp only [List.foldr]
        symm
        rw [packVec13_congr (g := fun _ => 0)]
        · rfl
        · intro d _
          have b0 := bitAt_listMask_nil (k := 0) (by decide)
          have b1 := bitAt_listMask_nil (k := 1) (by decide)
          have b2 := bitAt_listMask_nil (k := 2) (by decide)
          have b3 := bitAt_listMask_nil (k := 3) (by decide)
          have b4 := bitAt_listMask_nil (k := 4) (by decide)
          have b5 := bitAt_listMask_nil (k := 5) (by decide)
          have b6 := bitAt_listMask_nil (k := 6) (by decide)
          have b7 := bitAt_listMask_nil (k := 7) (by decide)
          have b8 := bitAt_listMask_nil (k := 8) (by decide)
          have b9 := bitAt_listMask_nil (k := 9) (by decide)
          have b10 := bitAt_listMask_nil (k := 10) (by decide)
          have b11 := bitAt_listMask_nil (k := 11) (by decide)
          have b12 := bitAt_listMask_nil (k := 12) (by decide)
          unfold maskDiffAt
          rw [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]; simp
    | cons a rest ih =>
        dsimp [nodupLt13] at hxs
        rcases Bool.and_eq_true_iff.1 hxs with ⟨h12, hrest⟩
        rcases Bool.and_eq_true_iff.1 h12 with ⟨ha_b, hnot_b⟩
        have ha : a < 13 := of_decide_eq_true ha_b
        have hnot : rest.contains a = false := by cases h : rest.contains a <;> [rfl; (rw [h] at hnot_b; contradiction)]
        dsimp only [List.foldr]
        rw [ih hrest, inner_crossFold_eq ha hys _, packVec13_add]
        exact packVec13_congr (fun d _ => (maskDiffAt_cons ha hnot (listMask ys) d).symm)
  rw [hmask, ← setOfMask_listMask (nodupLt13_lt13 hxs), ← setOfMask_listMask (nodupLt13_lt13 hys)]
  exact packVec13_congr (fun d hd => (diffCount_setOfMask _ _ hd).symm)

private def listCatalogOk (xs : List Nat) : Bool :=
  nodupLt13 xs &&
    (selfDiffPacked xs == packVec12 (fun k => maskDiffAt (listMask xs) (listMask xs) (k + 1))) &&
    (setSumMod13 xs == maskSumNat (listMask xs) % 13)

private theorem catalog_pair0_check :
    (List.range 12).all (fun r0 => listCatalogOk [0, r0 + 1]) = true := by
  decide +kernel

private theorem catalog_all2_check :
    (List.range 78).all (fun b => listCatalogOk (all2Set b)) = true := by
  decide +kernel

private theorem catalog_all3_check :
    (List.range 286).all (fun a => listCatalogOk (all3Set a)) = true := by
  decide +kernel

private theorem catalog_canon3_check :
    (List.range 22).all (fun k => listCatalogOk (canon3Set k)) = true := by
  decide +kernel

private theorem catalog_canon4_check :
    (List.range 55).all (fun q => listCatalogOk (canon4Set q)) = true := by
  decide +kernel

private theorem catalog_shift4_check :
    (List.range 55).all (fun q =>
      (List.range 13).all (fun t => nodupLt13 (shiftSet (canon4Set q) t))) = true := by
  decide +kernel

private theorem listCatalogOk_spec {xs : List Nat} (hok : listCatalogOk xs = true) :
    nodupLt13 xs = true ∧
      selfDiffPacked xs =
        packVec12 (fun k => diffCount (listToSet xs) (listToSet xs) ((k + 1 : Nat) : ZMod 13)) ∧
      ((setSumMod13 xs : Nat) : ZMod 13) = ∑ x ∈ listToSet xs, x := by
  unfold listCatalogOk at hok
  rcases Bool.and_eq_true_iff.1 hok with ⟨h12, hsum_b⟩
  rcases Bool.and_eq_true_iff.1 h12 with ⟨hnd, hsd_b⟩
  have hlt := nodupLt13_lt13 hnd
  refine ⟨hnd, ?_, ?_⟩
  · rw [eq_of_beq hsd_b, ← setOfMask_listMask hlt]
    exact packVec12_congr (fun k hk => (diffCount_setOfMask _ _ (by omega)).symm)
  · rw [eq_of_beq hsum_b, ← setOfMask_listMask hlt, sum_setOfMask]
    have h13 : (13 : ZMod 13) = 0 := by decide
    have hdiv := (Nat.div_add_mod (maskSumNat (listMask xs)) 13).symm
    conv_rhs => rw [hdiv]
    push_cast
    rw [h13, zero_mul, zero_add]

private theorem pair0_spec {r : Nat} (hr1 : 1 ≤ r) (hr2 : r < 13) :
    nodupLt13 [0, r] = true ∧
      selfDiffPacked [0, r] =
        packVec12 (fun k => diffCount (listToSet [0, r]) (listToSet [0, r]) ((k + 1 : Nat) : ZMod 13)) := by
  have hr_eq : r - 1 + 1 = r := by omega
  have hok := (List.all_eq_true.1 catalog_pair0_check) (r - 1) (List.mem_range.2 (by omega))
  change listCatalogOk [0, r - 1 + 1] = true at hok
  rw [hr_eq] at hok
  exact ⟨(listCatalogOk_spec hok).1, (listCatalogOk_spec hok).2.1⟩

private theorem all2Set_spec {b : Nat} (hb : b < 78) :
    nodupLt13 (all2Set b) = true ∧
      sdAll2 b =
        packVec12 (fun k => diffCount (listToSet (all2Set b)) (listToSet (all2Set b)) ((k + 1 : Nat) : ZMod 13)) := by
  have hok := (List.all_eq_true.1 catalog_all2_check) b (List.mem_range.2 hb)
  exact ⟨(listCatalogOk_spec hok).1, (listCatalogOk_spec hok).2.1⟩

private theorem all3Set_spec {a : Nat} (ha : a < 286) :
    nodupLt13 (all3Set a) = true ∧
      sdAll3 a =
        packVec12 (fun k => diffCount (listToSet (all3Set a)) (listToSet (all3Set a)) ((k + 1 : Nat) : ZMod 13)) ∧
      ((setSumMod13 (all3Set a) : Nat) : ZMod 13) = ∑ x ∈ listToSet (all3Set a), x :=
  listCatalogOk_spec ((List.all_eq_true.1 catalog_all3_check) a (List.mem_range.2 ha))

private theorem canon3Set_spec {k : Nat} (hk : k < 22) :
    nodupLt13 (canon3Set k) = true ∧
      sd3 k =
        packVec12 (fun d => diffCount (listToSet (canon3Set k)) (listToSet (canon3Set k)) ((d + 1 : Nat) : ZMod 13)) ∧
      ((setSumMod13 (canon3Set k) : Nat) : ZMod 13) = ∑ x ∈ listToSet (canon3Set k), x :=
  listCatalogOk_spec ((List.all_eq_true.1 catalog_canon3_check) k (List.mem_range.2 hk))

private theorem canon4Set_spec {q : Nat} (hq : q < 55) :
    nodupLt13 (canon4Set q) = true ∧
      sd4 q =
        packVec12 (fun d => diffCount (listToSet (canon4Set q)) (listToSet (canon4Set q)) ((d + 1 : Nat) : ZMod 13)) ∧
      ((setSumMod13 (canon4Set q) : Nat) : ZMod 13) = ∑ x ∈ listToSet (canon4Set q), x :=
  listCatalogOk_spec ((List.all_eq_true.1 catalog_canon4_check) q (List.mem_range.2 hq))

private theorem shiftCanon4_nodup {q t : Nat} (hq : q < 55) (ht : t < 13) :
    nodupLt13 (shiftSet (canon4Set q) t) = true :=
  (List.all_eq_true.1 ((List.all_eq_true.1 catalog_shift4_check) q (List.mem_range.2 hq)))
    t (List.mem_range.2 ht)

private theorem diffCount_empty_left (B : Finset (ZMod 13)) (d : ZMod 13) :
    diffCount ∅ B d = 0 := by
  simp [diffCount]

private theorem diffCount_empty_right (A : Finset (ZMod 13)) (d : ZMod 13) :
    diffCount A ∅ d = 0 := by
  simp [diffCount]

private theorem sum_fin6_expand {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ j : Fin 6, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

private theorem zmod13_sum_id_eq_zero : (∑ d : ZMod 13, d) = 0 := by
  decide

/-- First-moment cyclic difference identity over `ZMod 13`:
`∑ d, d · diffCount A B d = |B| · (∑_{a ∈ A} a) - |A| · (∑_{b ∈ B} b)`. -/
private theorem zmod13_weighted_diffCount_sum (A B : Finset (ZMod 13)) :
    (∑ d : ZMod 13, d * (diffCount A B d : ZMod 13)) =
      (B.card : ZMod 13) * (∑ a ∈ A, a) - (A.card : ZMod 13) * (∑ b ∈ B, b) := by
  have hpoint : ∀ d : ZMod 13,
      d * (diffCount A B d : ZMod 13) =
        ∑ a ∈ A, (if a - d ∈ B then d else 0) := by
    intro d
    unfold diffCount
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ZMod 13,
      (∑ d : ZMod 13, if a - d ∈ B then d else 0) =
        (B.card : ZMod 13) * a - (∑ b ∈ B, b) := by
    intro a
    let e : ZMod 13 ≃ ZMod 13 :=
      { toFun := fun b => a - b
        invFun := fun d => a - d
        left_inv := fun b => by ring
        right_inv := fun d => by ring }
    rw [← Equiv.sum_comp e (fun d => if a - d ∈ B then d else 0)]
    have hsimp : ∀ b : ZMod 13,
        (if a - e b ∈ B then e b else 0) = (if b ∈ B then a - b else 0) := by
      intro b
      have he : a - e b = b := by dsimp [e]; ring
      rw [he]; rfl
    rw [Finset.sum_congr rfl (fun b _ => hsimp b), ← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun b : ZMod 13 => b ∈ B) = B := by ext b; simp
    rw [hflt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]

private theorem mod13_eq_of_zmod13_eq {x y : Nat} (h : (x : ZMod 13) = (y : ZMod 13)) :
    x % 13 = y % 13 := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast] using hv

private theorem nat_mod_sub13_cast {x y : Nat} (hy : y < 13) :
    (((x % 13 + 13 - y) % 13 : Nat) : ZMod 13) = (x : ZMod 13) - (y : ZMod 13) := by
  have h13 : (13 : ZMod 13) = 0 := by decide
  have h13c : ((13 : Nat) : ZMod 13) = 0 := by decide
  have hx_mod : (((x % 13 : Nat) : ZMod 13)) = (x : ZMod 13) := by
    have hdiv := (Nat.div_add_mod x 13).symm
    conv_rhs => rw [hdiv]
    push_cast
    rw [h13, zero_mul, zero_add]
  have houter : ∀ n : Nat, (((n % 13 : Nat) : ZMod 13)) = (n : ZMod 13) := by
    intro n
    have hdiv := (Nat.div_add_mod n 13).symm
    conv_rhs => rw [hdiv]
    push_cast
    rw [h13, zero_mul, zero_add]
  rw [houter, Nat.cast_sub (by omega), Nat.cast_add, hx_mod, h13c, add_zero]

private theorem exists_sort_perm3 (a b c : Nat) :
    ∃ sIdx : Nat, sIdx < 6 ∧
      let (k0, k1, k2) := applyPerm3Tuple sIdx a b c
      k0 ≤ k1 ∧ k1 ≤ k2 := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact ⟨0, by decide, hab, hbc⟩
    · by_cases hac : a ≤ c
      · exact ⟨1, by decide, hac, by omega⟩
      · exact ⟨3, by decide, by omega, hab⟩
  · by_cases hac : a ≤ c
    · exact ⟨2, by decide, by omega, hac⟩
    · by_cases hbc : b ≤ c
      · exact ⟨4, by decide, hbc, by omega⟩
      · exact ⟨5, by decide, by omega, by omega⟩

private theorem permLeftCols_row_apply {X : Type*} (f : Fin 6 → X) {pIdx : Nat} (hp : pIdx < 6) :
    f (liftLeftPerm (perm3OfIdx pIdx) 0) = (applyPerm3Tuple pIdx (f 0) (f 1) (f 2)).1 ∧
      f (liftLeftPerm (perm3OfIdx pIdx) 1) = (applyPerm3Tuple pIdx (f 0) (f 1) (f 2)).2.1 ∧
      f (liftLeftPerm (perm3OfIdx pIdx) 2) = (applyPerm3Tuple pIdx (f 0) (f 1) (f 2)).2.2 ∧
      f (liftLeftPerm (perm3OfIdx pIdx) 3) = f 3 ∧
      f (liftLeftPerm (perm3OfIdx pIdx) 4) = f 4 ∧
      f (liftLeftPerm (perm3OfIdx pIdx) 5) = f 5 := by
  have h0 : ∀ p < 6, (liftLeftPerm (perm3OfIdx p) 0 : Fin 6) =
      match p with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1 | _ => 2 := by decide
  have h1 : ∀ p < 6, (liftLeftPerm (perm3OfIdx p) 1 : Fin 6) =
      match p with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 2 | _ => 1 := by decide
  have h2 : ∀ p < 6, (liftLeftPerm (perm3OfIdx p) 2 : Fin 6) =
      match p with | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 0 | _ => 0 := by decide
  have h3 : ∀ p < 6, (liftLeftPerm (perm3OfIdx p) 3 : Fin 6) = 3 := by decide
  have h4 : ∀ p < 6, (liftLeftPerm (perm3OfIdx p) 4 : Fin 6) = 4 := by decide
  have h5 : ∀ p < 6, (liftLeftPerm (perm3OfIdx p) 5 : Fin 6) = 5 := by decide
  rw [h0 pIdx hp, h1 pIdx hp, h2 pIdx hp, h3 pIdx hp, h4 pIdx hp, h5 pIdx hp]
  match pIdx with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ + 6 => omega

private theorem shiftFinset_zero (A : Finset (ZMod 13)) : shiftFinset A 0 = A := by
  ext x
  simp [mem_shiftFinset_iff]

private theorem shiftFinset_empty (c : ZMod 13) : shiftFinset ∅ c = ∅ := by
  simp [shiftFinset]

private theorem scaleFinset_empty (u : (ZMod 13)ˣ) : scaleFinset ∅ u = ∅ := by
  simp [scaleFinset]

private theorem k1_add_one_ne_zero {k : Nat} (hk : k < 12) :
    (((k + 1 : Nat) : ZMod 13)) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- No `6 × 6` subset matrix over `ZMod 13` satisfies `IsOrder13OrbitMatrix`. -/
theorem not_isOrder13OrbitMatrix (S : Fin 6 → Fin 6 → Finset (ZMod 13)) :
    ¬ IsOrder13OrbitMatrix S := by
  intro hS
  -- Step 1: Column-shift Row 3 to shift-canonical 3-sets and 4-set
  obtain ⟨a0, c30, ha0, h30⟩ :=
    exists_canon3_shift_of_card_three (hS.bot_left_card 3 0 (by decide) (by decide))
  obtain ⟨a1, c31, ha1, h31⟩ :=
    exists_canon3_shift_of_card_three (hS.bot_left_card 3 1 (by decide) (by decide))
  obtain ⟨a2, c32, ha2, h32⟩ :=
    exists_canon3_shift_of_card_three (hS.bot_left_card 3 2 (by decide) (by decide))
  obtain ⟨j3, c33, hj3, h33⟩ :=
    exists_canon4_shift_of_card_four hS.bot_right_row3.1
  obtain ⟨a4, c34, ha4, h34⟩ :=
    exists_canon3_shift_of_card_three hS.bot_right_row3.2.1
  let colVec1 : Fin 6 → ZMod 13 := fun j =>
    match j.val with
    | 0 => c30 | 1 => c31 | 2 => c32 | 3 => c33 | 4 => c34 | _ => 0
  let S₁ := colTranslateAll S colVec1
  have hS₁ : IsOrder13OrbitMatrix S₁ := hS.colTranslateAll colVec1
  have hS₁_30 : S₁ 3 0 = listToSet (canon3Set a0) := h30
  have hS₁_31 : S₁ 3 1 = listToSet (canon3Set a1) := h31
  have hS₁_32 : S₁ 3 2 = listToSet (canon3Set a2) := h32
  have hS₁_33 : S₁ 3 3 = listToSet (canon4Set j3) := h33
  have hS₁_34 : S₁ 3 4 = listToSet (canon3Set a4) := h34
  have hS₁_35 : S₁ 3 5 = ∅ := Finset.card_eq_zero.1 hS₁.bot_right_row3.2.2
  -- Step 2: Sort left three columns of Row 3 so k0 ≤ k1 ≤ k2
  obtain ⟨sIdx, hsIdx, hk01, hk12⟩ := exists_sort_perm3 a0 a1 a2
  let k0 := (applyPerm3Tuple sIdx a0 a1 a2).1
  let k1 := (applyPerm3Tuple sIdx a0 a1 a2).2.1
  let k2 := (applyPerm3Tuple sIdx a0 a1 a2).2.2
  have hk0_lt : k0 < 22 := (applyPerm3Tuple_lt ha0 ha1 ha2).1
  have hk1_lt : k1 < 22 := (applyPerm3Tuple_lt ha0 ha1 ha2).2.1
  have hk2_lt : k2 < 22 := (applyPerm3Tuple_lt ha0 ha1 ha2).2.2
  let S₂ := permLeftCols S₁ (perm3OfIdx sIdx)
  have hS₂ : IsOrder13OrbitMatrix S₂ := hS₁.permLeftCols (perm3OfIdx sIdx)
  have hp_row1 := permLeftCols_row_apply (S₁ 3) hsIdx
  have hmap_perm :
      applyPerm3Tuple sIdx (S₁ 3 0) (S₁ 3 1) (S₁ 3 2) =
        (listToSet (canon3Set k0), listToSet (canon3Set k1), listToSet (canon3Set k2)) := by
    rw [hS₁_30, hS₁_31, hS₁_32]
    exact applyPerm3Tuple_map (fun x => listToSet (canon3Set x)) sIdx a0 a1 a2
  have hS₂_30 : S₂ 3 0 = listToSet (canon3Set k0) := by
    change S₁ 3 (liftLeftPerm (perm3OfIdx sIdx) 0) = _
    rw [hp_row1.1, hmap_perm]
  have hS₂_31 : S₂ 3 1 = listToSet (canon3Set k1) := by
    change S₁ 3 (liftLeftPerm (perm3OfIdx sIdx) 1) = _
    rw [hp_row1.2.1, hmap_perm]
  have hS₂_32 : S₂ 3 2 = listToSet (canon3Set k2) := by
    change S₁ 3 (liftLeftPerm (perm3OfIdx sIdx) 2) = _
    rw [hp_row1.2.2.1, hmap_perm]
  have hS₂_33 : S₂ 3 3 = listToSet (canon4Set j3) := by
    change S₁ 3 (liftLeftPerm (perm3OfIdx sIdx) 3) = _
    rw [hp_row1.2.2.2.1, hS₁_33]
  have hS₂_34 : S₂ 3 4 = listToSet (canon3Set a4) := by
    change S₁ 3 (liftLeftPerm (perm3OfIdx sIdx) 4) = _
    rw [hp_row1.2.2.2.2.1, hS₁_34]
  have hS₂_35 : S₂ 3 5 = ∅ := by
    change S₁ 3 (liftLeftPerm (perm3OfIdx sIdx) 5) = _
    rw [hp_row1.2.2.2.2.2, hS₁_35]
  -- Row 3 self-difference sum in S₂ implies sorted_row3_reaches_assigned_check conditions
  have hr3_self : ∀ k < 12,
      diffCount (S₂ 3 0) (S₂ 3 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (S₂ 3 1) (S₂ 3 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (S₂ 3 2) (S₂ 3 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (S₂ 3 3) (S₂ 3 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (S₂ 3 4) (S₂ 3 4) ((k + 1 : Nat) : ZMod 13) = 3 := by
    intro k hk
    have hsum := hS₂.row_self_bot 3 (by decide) ((k + 1 : Nat) : ZMod 13) (k1_add_one_ne_zero hk)
    rw [sum_fin6_expand, hS₂_35, diffCount_empty_left] at hsum
    omega
  have hsd_k01 : allDigitsLe (sd3 k0 + sd3 k1) 3 12 = true := by
    rw [(canon3Set_spec hk0_lt).2.1, (canon3Set_spec hk1_lt).2.1, packVec12_add]
    refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
    have h := hr3_self k hk
    rw [hS₂_30, hS₂_31] at h; omega
  have hsd_k012 : allDigitsLe (sd3 k0 + sd3 k1 + sd3 k2) 3 12 = true := by
    rw [(canon3Set_spec hk0_lt).2.1, (canon3Set_spec hk1_lt).2.1, (canon3Set_spec hk2_lt).2.1,
      packVec12_add, packVec12_add]
    refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
    have h := hr3_self k hk
    rw [hS₂_30, hS₂_31, hS₂_32] at h; omega
  have hsd_r3_total : sd3 k0 + sd3 k1 + sd3 k2 + sd4 j3 + sd3 a4 = ALL3_12 := by
    rw [(canon3Set_spec hk0_lt).2.1, (canon3Set_spec hk1_lt).2.1, (canon3Set_spec hk2_lt).2.1,
      (canon4Set_spec hj3).2.1, (canon3Set_spec ha4).2.1,
      packVec12_add, packVec12_add, packVec12_add, packVec12_add]
    refine packVec12_eq_ALL3_12 (fun k hk => ?_)
    have h := hr3_self k hk
    simpa [hS₂_30, hS₂_31, hS₂_32, hS₂_33, hS₂_34] using h
  have hsd_k01_f : allDigitsLe (sd3Fast k0 + sd3Fast k1) 3 12 = true := by
    rw [sd3Fast_eq hk0_lt, sd3Fast_eq hk1_lt]; exact hsd_k01
  have hsd_k012_f : allDigitsLe (sd3Fast k0 + sd3Fast k1 + sd3Fast k2) 3 12 = true := by
    rw [sd3Fast_eq hk0_lt, sd3Fast_eq hk1_lt, sd3Fast_eq hk2_lt]; exact hsd_k012
  have hsd_k0123 : allDigitsLe (sd3 k0 + sd3 k1 + sd3 k2 + sd4 j3) 3 12 = true := by
    rw [(canon3Set_spec hk0_lt).2.1, (canon3Set_spec hk1_lt).2.1, (canon3Set_spec hk2_lt).2.1,
      (canon4Set_spec hj3).2.1, packVec12_add, packVec12_add, packVec12_add]
    refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
    have h := hr3_self k hk
    rw [hS₂_30, hS₂_31, hS₂_32, hS₂_33] at h; omega
  have hsd_k0123_f :
      allDigitsLe (sd3Fast k0 + sd3Fast k1 + sd3Fast k2 + sd4Fast j3) 3 12 = true := by
    rw [sd3Fast_eq hk0_lt, sd3Fast_eq hk1_lt, sd3Fast_eq hk2_lt, sd4Fast_eq hj3]
    exact hsd_k0123
  have ha4_eq_f :
      (sd3Fast a4 == ALL3_12 - (sd3Fast k0 + sd3Fast k1 + sd3Fast k2 + sd4Fast j3)) = true := by
    apply beq_iff_eq.2
    rw [sd3Fast_eq ha4, sd3Fast_eq hk0_lt, sd3Fast_eq hk1_lt, sd3Fast_eq hk2_lt, sd4Fast_eq hj3]
    omega
  -- Step 3: Extract unit multiplier uIdx < 12 and left permutation pIdx < 6 reaching assignedOrbits
  have hk01' : k0 ≤ k1 := hk01
  have hk12' : k1 ≤ k2 := hk12
  have hr_k0 := sorted_row3_reaches_assigned_check hk0_lt
  unfold checkRow3Slice at hr_k0
  have hr_k1 := (BTree.allTrue_iff _ u22Range).1 hr_k0 k1 (mem_u22Range hk1_lt)
  dsimp only at hr_k1
  rw [ite_pos' (Bool.and_eq_true_iff.2 ⟨decide_eq_true hk01', hsd_k01_f⟩)] at hr_k1
  have hr_k2 := (BTree.allTrue_iff _ u22Range).1 hr_k1 k2 (mem_u22Range hk2_lt)
  rw [ite_pos' (Bool.and_eq_true_iff.2 ⟨decide_eq_true hk12', hsd_k012_f⟩)] at hr_k2
  have hr_j3 := (BTree.allTrue_iff _ q55Range).1 hr_k2 j3 (mem_q55Range hj3)
  rw [ite_pos' hsd_k0123_f] at hr_j3
  have hr_a4 := (BTree.allTrue_iff _ u22Range).1 hr_j3 a4 (mem_u22Range ha4)
  rw [ite_pos' ha4_eq_f] at hr_a4
  obtain ⟨uIdx, huIdx, pIdx, hpIdx, hmem_assigned_raw⟩ :=
    hasRow3Witness_sound hk0_lt hk1_lt hk2_lt hj3 hr_a4
  have hsc0 := scaleCanon3Table_spec huIdx hk0_lt
  have hsc1 := scaleCanon3Table_spec huIdx hk1_lt
  have hsc2 := scaleCanon3Table_spec huIdx hk2_lt
  have hsc3 := scaleCanon4Table_spec huIdx hj3
  have hsc4 := scaleCanon3Table_spec huIdx ha4
  let s0 := (scaleCanon3Table uIdx k0).1
  let sc0 := (scaleCanon3Table uIdx k0).2
  let s1 := (scaleCanon3Table uIdx k1).1
  let sc1 := (scaleCanon3Table uIdx k1).2
  let s2 := (scaleCanon3Table uIdx k2).1
  let sc2 := (scaleCanon3Table uIdx k2).2
  let sj3 := (scaleCanon4Table uIdx j3).1
  let sc3 := (scaleCanon4Table uIdx j3).2
  let i4 := (scaleCanon3Table uIdx a4).1
  let sc4 := (scaleCanon3Table uIdx a4).2
  let i0 := (applyPerm3Tuple pIdx s0 s1 s2).1
  let p1 := (applyPerm3Tuple pIdx s0 s1 s2).2.1
  let p2 := (applyPerm3Tuple pIdx s0 s1 s2).2.2
  have hs0 : s0 < 22 := hsc0.1
  have hs1 : s1 < 22 := hsc1.1
  have hs2 : s2 < 22 := hsc2.1
  have hsj3 : sj3 < 55 := hsc3.1
  have hi4 : i4 < 22 := hsc4.1
  have hi0 : i0 < 22 := (applyPerm3Tuple_lt hs0 hs1 hs2).1
  have hp1 : p1 < 22 := (applyPerm3Tuple_lt hs0 hs1 hs2).2.1
  have hp2 : p2 < 22 := (applyPerm3Tuple_lt hs0 hs1 hs2).2.2
  have hmem_assigned : (i0, p1, p2, sj3, i4) ∈ assignedOrbits := hmem_assigned_raw
  -- Transform S₂ by unit scaling, column shifts, and left-column permutation
  let S₃ := scaleMatrix S₂ (unit13OfIdx uIdx)
  have hS₃ : IsOrder13OrbitMatrix S₃ := hS₂.scaleMatrix (unit13OfIdx uIdx)
  let colVec2 : Fin 6 → ZMod 13 := fun j =>
    match j.val with
    | 0 => (sc0 : ZMod 13) | 1 => (sc1 : ZMod 13) | 2 => (sc2 : ZMod 13)
    | 3 => (sc3 : ZMod 13) | 4 => (sc4 : ZMod 13) | _ => 0
  let S₄ := colTranslateAll S₃ colVec2
  have hS₄ : IsOrder13OrbitMatrix S₄ := hS₃.colTranslateAll colVec2
  have hS₄_30 : S₄ 3 0 = listToSet (canon3Set s0) := by
    change shiftFinset (scaleFinset (S₂ 3 0) (unit13OfIdx uIdx)) (sc0 : ZMod 13) = _
    rw [hS₂_30]; exact hsc0.2.2
  have hS₄_31 : S₄ 3 1 = listToSet (canon3Set s1) := by
    change shiftFinset (scaleFinset (S₂ 3 1) (unit13OfIdx uIdx)) (sc1 : ZMod 13) = _
    rw [hS₂_31]; exact hsc1.2.2
  have hS₄_32 : S₄ 3 2 = listToSet (canon3Set s2) := by
    change shiftFinset (scaleFinset (S₂ 3 2) (unit13OfIdx uIdx)) (sc2 : ZMod 13) = _
    rw [hS₂_32]; exact hsc2.2.2
  have hS₄_33 : S₄ 3 3 = listToSet (canon4Set sj3) := by
    change shiftFinset (scaleFinset (S₂ 3 3) (unit13OfIdx uIdx)) (sc3 : ZMod 13) = _
    rw [hS₂_33]; exact hsc3.2.2
  have hS₄_34 : S₄ 3 4 = listToSet (canon3Set i4) := by
    change shiftFinset (scaleFinset (S₂ 3 4) (unit13OfIdx uIdx)) (sc4 : ZMod 13) = _
    rw [hS₂_34]; exact hsc4.2.2
  have hS₄_35 : S₄ 3 5 = ∅ := Finset.card_eq_zero.1 hS₄.bot_right_row3.2.2
  let S₅ := permLeftCols S₄ (perm3OfIdx pIdx)
  have hS₅ : IsOrder13OrbitMatrix S₅ := hS₄.permLeftCols (perm3OfIdx pIdx)
  have hp_row2 := permLeftCols_row_apply (S₄ 3) hpIdx
  have hmap_perm2 :
      applyPerm3Tuple pIdx (S₄ 3 0) (S₄ 3 1) (S₄ 3 2) =
        (listToSet (canon3Set i0), listToSet (canon3Set p1), listToSet (canon3Set p2)) := by
    rw [hS₄_30, hS₄_31, hS₄_32]
    exact applyPerm3Tuple_map (fun x => listToSet (canon3Set x)) pIdx s0 s1 s2
  have hS₅_30 : S₅ 3 0 = listToSet (canon3Set i0) := by
    change S₄ 3 (liftLeftPerm (perm3OfIdx pIdx) 0) = _; rw [hp_row2.1, hmap_perm2]
  have hS₅_31 : S₅ 3 1 = listToSet (canon3Set p1) := by
    change S₄ 3 (liftLeftPerm (perm3OfIdx pIdx) 1) = _; rw [hp_row2.2.1, hmap_perm2]
  have hS₅_32 : S₅ 3 2 = listToSet (canon3Set p2) := by
    change S₄ 3 (liftLeftPerm (perm3OfIdx pIdx) 2) = _; rw [hp_row2.2.2.1, hmap_perm2]
  have hS₅_33 : S₅ 3 3 = listToSet (canon4Set sj3) := by
    change S₄ 3 (liftLeftPerm (perm3OfIdx pIdx) 3) = _; rw [hp_row2.2.2.2.1, hS₄_33]
  have hS₅_34 : S₅ 3 4 = listToSet (canon3Set i4) := by
    change S₄ 3 (liftLeftPerm (perm3OfIdx pIdx) 4) = _; rw [hp_row2.2.2.2.2.1, hS₄_34]
  have hS₅_35 : S₅ 3 5 = ∅ := by
    change S₄ 3 (liftLeftPerm (perm3OfIdx pIdx) 5) = _; rw [hp_row2.2.2.2.2.2, hS₄_35]
  -- Step 4: Normalize Rows 0, 1, 2, 4, 5 by row shifts (leaving Row 3 untouched) and Col 5 by shift
  obtain ⟨r0, tr0, hr0_ge, hr0_lt, htr0⟩ :=
    exists_zero_pair_shift_of_card_two (hS₅.top_left_card 0 0 (by decide) (by decide))
  obtain ⟨r1, tr1, hr1_ge, hr1_lt, htr1⟩ :=
    exists_zero_pair_shift_of_card_two (hS₅.top_left_card 1 0 (by decide) (by decide))
  obtain ⟨r2, tr2, hr2_ge, hr2_lt, htr2⟩ :=
    exists_zero_pair_shift_of_card_two (hS₅.top_left_card 2 0 (by decide) (by decide))
  obtain ⟨u4, tr4, hu4, htr4⟩ :=
    exists_canon4_shift_of_card_four hS₅.bot_right_row4.2.1
  obtain ⟨u5, tr5, hu5, htr5⟩ :=
    exists_canon3_shift_of_card_three hS₅.bot_right_row5.1
  let rowVec : Fin 6 → ZMod 13 := fun i =>
    match i.val with
    | 0 => tr0 | 1 => tr1 | 2 => tr2 | 3 => 0 | 4 => tr4 | _ => tr5
  let S₆ := rowTranslateAll S₅ rowVec
  have hS₆ : IsOrder13OrbitMatrix S₆ := hS₅.rowTranslateAll rowVec
  obtain ⟨v4, tc5, hv4, htc5⟩ :=
    exists_canon3_shift_of_card_three hS₆.bot_right_row4.2.2
  let colVec5 : Fin 6 → ZMod 13 := fun j => if j.val == 5 then tc5 else 0
  let T := colTranslateAll S₆ colVec5
  have hT : IsOrder13OrbitMatrix T := hS₆.colTranslateAll colVec5
  -- Identify all normalized cells of T
  have hT_30 : T 3 0 = listToSet (canon3Set i0) := by
    change shiftFinset (shiftFinset (S₅ 3 0) 0) 0 = _; simp [shiftFinset_zero, hS₅_30]
  have hT_31 : T 3 1 = listToSet (canon3Set p1) := by
    change shiftFinset (shiftFinset (S₅ 3 1) 0) 0 = _; simp [shiftFinset_zero, hS₅_31]
  have hT_32 : T 3 2 = listToSet (canon3Set p2) := by
    change shiftFinset (shiftFinset (S₅ 3 2) 0) 0 = _; simp [shiftFinset_zero, hS₅_32]
  have hT_33 : T 3 3 = listToSet (canon4Set sj3) := by
    change shiftFinset (shiftFinset (S₅ 3 3) 0) 0 = _; simp [shiftFinset_zero, hS₅_33]
  have hT_34 : T 3 4 = listToSet (canon3Set i4) := by
    change shiftFinset (shiftFinset (S₅ 3 4) 0) 0 = _; simp [shiftFinset_zero, hS₅_34]
  have hT_35 : T 3 5 = ∅ := Finset.card_eq_zero.1 hT.bot_right_row3.2.2
  have hT_00 : T 0 0 = listToSet [0, r0] := by
    change shiftFinset (shiftFinset (S₅ 0 0) tr0) 0 = _; rw [shiftFinset_zero, htr0]
  have hT_10 : T 1 0 = listToSet [0, r1] := by
    change shiftFinset (shiftFinset (S₅ 1 0) tr1) 0 = _; rw [shiftFinset_zero, htr1]
  have hT_20 : T 2 0 = listToSet [0, r2] := by
    change shiftFinset (shiftFinset (S₅ 2 0) tr2) 0 = _; rw [shiftFinset_zero, htr2]
  have hT_43 : T 4 3 = ∅ := Finset.card_eq_zero.1 hT.bot_right_row4.1
  have hT_44 : T 4 4 = listToSet (canon4Set u4) := by
    change shiftFinset (shiftFinset (S₅ 4 4) tr4) 0 = _; rw [shiftFinset_zero, htr4]
  have hT_45 : T 4 5 = listToSet (canon3Set v4) := htc5
  have hT_53 : T 5 3 = listToSet (canon3Set u5) := by
    change shiftFinset (shiftFinset (S₅ 5 3) tr5) 0 = _; rw [shiftFinset_zero, htr5]
  have hT_54 : T 5 4 = ∅ := Finset.card_eq_zero.1 hT.bot_right_row5.2.1
  obtain ⟨q55, t55, hq55, ht55, hT_55⟩ :=
    exists_canon4_unshifted_of_card_four hT.bot_right_row5.2.2
  obtain ⟨b01, hb01, hT_01⟩ :=
    exists_all2_of_card_two (hT.top_left_card 0 1 (by decide) (by decide))
  obtain ⟨b11, hb11, hT_11⟩ :=
    exists_all2_of_card_two (hT.top_left_card 1 1 (by decide) (by decide))
  obtain ⟨b21, hb21, hT_21⟩ :=
    exists_all2_of_card_two (hT.top_left_card 2 1 (by decide) (by decide))
  obtain ⟨b02, hb02, hT_02⟩ :=
    exists_all2_of_card_two (hT.top_left_card 0 2 (by decide) (by decide))
  obtain ⟨b12, hb12, hT_12⟩ :=
    exists_all2_of_card_two (hT.top_left_card 1 2 (by decide) (by decide))
  obtain ⟨b22, hb22, hT_22⟩ :=
    exists_all2_of_card_two (hT.top_left_card 2 2 (by decide) (by decide))
  obtain ⟨b03, hb03, hT_03⟩ :=
    exists_all3_of_card_three (hT.top_right_card 0 3 (by decide) (by decide))
  obtain ⟨b04, hb04, hT_04⟩ :=
    exists_all3_of_card_three (hT.top_right_card 0 4 (by decide) (by decide))
  obtain ⟨a40, ha40, hT_40⟩ :=
    exists_all3_of_card_three (hT.bot_left_card 4 0 (by decide) (by decide))
  obtain ⟨a41, ha41, hT_41⟩ :=
    exists_all3_of_card_three (hT.bot_left_card 4 1 (by decide) (by decide))
  obtain ⟨a42, ha42, hT_42⟩ :=
    exists_all3_of_card_three (hT.bot_left_card 4 2 (by decide) (by decide))
  obtain ⟨a50, ha50, hT_50⟩ :=
    exists_all3_of_card_three (hT.bot_left_card 5 0 (by decide) (by decide))
  obtain ⟨a51, ha51, hT_51⟩ :=
    exists_all3_of_card_three (hT.bot_left_card 5 1 (by decide) (by decide))
  obtain ⟨a52, ha52, hT_52⟩ :=
    exists_all3_of_card_three (hT.bot_left_card 5 2 (by decide) (by decide))
  -- Pointwise row/column difference identities on T
  have hcsl0 : ∀ k < 12,
      diffCount (T 0 0) (T 0 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 1 0) (T 1 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 2 0) (T 2 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 3 0) (T 3 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 0) (T 4 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 0) (T 5 0) ((k + 1 : Nat) : ZMod 13) = 2 := by
    intro k hk; simpa [sum_fin6_expand] using hT.col_self_left 0 (by decide) _ (k1_add_one_ne_zero hk)
  have hcsl1 : ∀ k < 12,
      diffCount (T 0 1) (T 0 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 1 1) (T 1 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 2 1) (T 2 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 3 1) (T 3 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 1) (T 4 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 1) (T 5 1) ((k + 1 : Nat) : ZMod 13) = 2 := by
    intro k hk; simpa [sum_fin6_expand] using hT.col_self_left 1 (by decide) _ (k1_add_one_ne_zero hk)
  have hcsl2 : ∀ k < 12,
      diffCount (T 0 2) (T 0 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 1 2) (T 1 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 2 2) (T 2 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 3 2) (T 3 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 2) (T 4 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 2) (T 5 2) ((k + 1 : Nat) : ZMod 13) = 2 := by
    intro k hk; simpa [sum_fin6_expand] using hT.col_self_left 2 (by decide) _ (k1_add_one_ne_zero hk)
  have hcsr3 : ∀ k < 12,
      diffCount (T 0 3) (T 0 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 1 3) (T 1 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 2 3) (T 2 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 3 3) (T 3 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 3) (T 4 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 3) (T 5 3) ((k + 1 : Nat) : ZMod 13) = 3 := by
    intro k hk; simpa [sum_fin6_expand] using hT.col_self_right 3 (by decide) _ (k1_add_one_ne_zero hk)
  have hcsr4 : ∀ k < 12,
      diffCount (T 0 4) (T 0 4) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 1 4) (T 1 4) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 2 4) (T 2 4) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 3 4) (T 3 4) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 4) (T 4 4) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 4) (T 5 4) ((k + 1 : Nat) : ZMod 13) = 3 := by
    intro k hk; simpa [sum_fin6_expand] using hT.col_self_right 4 (by decide) _ (k1_add_one_ne_zero hk)
  have hcsr5 : ∀ k < 12,
      diffCount (T 0 5) (T 0 5) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 1 5) (T 1 5) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 2 5) (T 2 5) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 3 5) (T 3 5) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 5) (T 4 5) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 5) (T 5 5) ((k + 1 : Nat) : ZMod 13) = 3 := by
    intro k hk; simpa [sum_fin6_expand] using hT.col_self_right 5 (by decide) _ (k1_add_one_ne_zero hk)
  have hrst0 : ∀ k < 12,
      diffCount (T 0 0) (T 0 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 0 1) (T 0 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 0 2) (T 0 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 0 3) (T 0 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 0 4) (T 0 4) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 0 5) (T 0 5) ((k + 1 : Nat) : ZMod 13) = 2 := by
    intro k hk; simpa [sum_fin6_expand] using hT.row_self_top 0 (by decide) _ (k1_add_one_ne_zero hk)
  have hrsb4 : ∀ k < 12,
      diffCount (T 4 0) (T 4 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 1) (T 4 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 2) (T 4 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 3) (T 4 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 4) (T 4 4) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 4 5) (T 4 5) ((k + 1 : Nat) : ZMod 13) = 3 := by
    intro k hk; simpa [sum_fin6_expand] using hT.row_self_bot 4 (by decide) _ (k1_add_one_ne_zero hk)
  have hrsb5 : ∀ k < 12,
      diffCount (T 5 0) (T 5 0) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 1) (T 5 1) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 2) (T 5 2) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 3) (T 5 3) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 4) (T 5 4) ((k + 1 : Nat) : ZMod 13) +
      diffCount (T 5 5) (T 5 5) ((k + 1 : Nat) : ZMod 13) = 3 := by
    intro k hk; simpa [sum_fin6_expand] using hT.row_self_bot 5 (by decide) _ (k1_add_one_ne_zero hk)
  -- First-moment ZMod 13 identities for Row 5 (row_cross 3 5) and Row 4 (row_cross 3 4)
  have hr5_moment :
      (setSumMod13 (all3Set a51) + setSumMod13 (all3Set a52)) % 13 =
        ((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
          setSumMod13 (canon3Set p2) + setSumMod13 (canon4Set sj3) +
          3 * setSumMod13 (canon3Set u5)) % 13 + 13 -
          setSumMod13 (all3Set a50)) % 13 := by
    have hrc35 : ∀ d : ZMod 13,
        diffCount (T 3 0) (T 5 0) d + diffCount (T 3 1) (T 5 1) d +
        diffCount (T 3 2) (T 5 2) d + diffCount (T 3 3) (T 5 3) d = 3 := by
      intro d
      have h := hT.row_cross 3 5 (by decide) d
      rw [sum_fin6_expand, hT_54, hT_35, diffCount_empty_right, diffCount_empty_left] at h
      omega
    have hw : (∑ d : ZMod 13, d *
        (((diffCount (T 3 0) (T 5 0) d + diffCount (T 3 1) (T 5 1) d +
          diffCount (T 3 2) (T 5 2) d + diffCount (T 3 3) (T 5 3) d : Nat) : ZMod 13))) = 0 := by
      simp_rw [hrc35]
      have h3 : ∀ d : ZMod 13, d * ((3 : Nat) : ZMod 13) = (3 : ZMod 13) * d := fun d => by ring
      simp_rw [h3]
      rw [← Finset.mul_sum, zmod13_sum_id_eq_zero, mul_zero]
    push_cast at hw
    simp_rw [mul_add] at hw
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      zmod13_weighted_diffCount_sum, zmod13_weighted_diffCount_sum,
      zmod13_weighted_diffCount_sum, zmod13_weighted_diffCount_sum] at hw
    rw [hT.bot_left_card 3 0 (by decide) (by decide), hT.bot_left_card 5 0 (by decide) (by decide),
      hT.bot_left_card 3 1 (by decide) (by decide), hT.bot_left_card 5 1 (by decide) (by decide),
      hT.bot_left_card 3 2 (by decide) (by decide), hT.bot_left_card 5 2 (by decide) (by decide),
      hT.bot_right_row3.1, hT.bot_right_row5.1,
      hT_30, hT_31, hT_32, hT_33, hT_50, hT_51, hT_52, hT_53,
      ← (canon3Set_spec hi0).2.2, ← (canon3Set_spec hp1).2.2, ← (canon3Set_spec hp2).2.2,
      ← (canon4Set_spec hsj3).2.2, ← (all3Set_spec ha50).2.2, ← (all3Set_spec ha51).2.2,
      ← (all3Set_spec ha52).2.2, ← (canon3Set_spec hu5).2.2] at hw
    have hmul9 := congrArg (fun z : ZMod 13 => (9 : ZMod 13) * z) hw
    have hlin :
        ((setSumMod13 (all3Set a51) + setSumMod13 (all3Set a52) : Nat) : ZMod 13) =
          (((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
            setSumMod13 (canon3Set p2) + setSumMod13 (canon4Set sj3) +
            3 * setSumMod13 (canon3Set u5) : Nat) : ZMod 13) -
            (setSumMod13 (all3Set a50) : ZMod 13)) := by
      push_cast at hmul9 ⊢
      have h0 :
          (9 : ZMod 13) * (
            3 * (setSumMod13 (canon3Set i0) : ZMod 13) - 3 * (setSumMod13 (all3Set a50) : ZMod 13) +
            (3 * (setSumMod13 (canon3Set p1) : ZMod 13) - 3 * (setSumMod13 (all3Set a51) : ZMod 13)) +
            (3 * (setSumMod13 (canon3Set p2) : ZMod 13) - 3 * (setSumMod13 (all3Set a52) : ZMod 13)) +
            (3 * (setSumMod13 (canon4Set sj3) : ZMod 13) - 4 * (setSumMod13 (canon3Set u5) : ZMod 13))) = 0 := by
        simpa using hmul9
      have h13z : ((13 : ZMod 13)) = 0 := by decide
      calc ((setSumMod13 (all3Set a51) : ZMod 13) + (setSumMod13 (all3Set a52) : ZMod 13))
          = ((setSumMod13 (canon3Set i0) : ZMod 13) + (setSumMod13 (canon3Set p1) : ZMod 13) +
              (setSumMod13 (canon3Set p2) : ZMod 13) + (setSumMod13 (canon4Set sj3) : ZMod 13) +
              3 * (setSumMod13 (canon3Set u5) : ZMod 13) - (setSumMod13 (all3Set a50) : ZMod 13)) -
            (9 * (3 * (setSumMod13 (canon3Set i0) : ZMod 13) - 3 * (setSumMod13 (all3Set a50) : ZMod 13) +
              (3 * (setSumMod13 (canon3Set p1) : ZMod 13) - 3 * (setSumMod13 (all3Set a51) : ZMod 13)) +
              (3 * (setSumMod13 (canon3Set p2) : ZMod 13) - 3 * (setSumMod13 (all3Set a52) : ZMod 13)) +
              (3 * (setSumMod13 (canon4Set sj3) : ZMod 13) - 4 * (setSumMod13 (canon3Set u5) : ZMod 13))) -
            (2 * 13 * ((setSumMod13 (canon3Set i0) : ZMod 13) + (setSumMod13 (canon3Set p1) : ZMod 13) +
              (setSumMod13 (canon3Set p2) : ZMod 13) + (setSumMod13 (canon4Set sj3) : ZMod 13) -
              (setSumMod13 (all3Set a50) : ZMod 13) - (setSumMod13 (all3Set a51) : ZMod 13) -
              (setSumMod13 (all3Set a52) : ZMod 13)) -
              3 * 13 * (setSumMod13 (canon3Set u5) : ZMod 13))) := by ring
        _ = _ := by rw [h0, h13z]; ring
    have ha50_lt : setSumMod13 (all3Set a50) < 13 := Nat.mod_lt _ (by decide)
    have hcast_rhs := nat_mod_sub13_cast
      (x := setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
        setSumMod13 (canon3Set p2) + setSumMod13 (canon4Set sj3) +
        3 * setSumMod13 (canon3Set u5)) ha50_lt
    have heq_z :
        ((setSumMod13 (all3Set a51) + setSumMod13 (all3Set a52) : Nat) : ZMod 13) =
          ((((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
            setSumMod13 (canon3Set p2) + setSumMod13 (canon4Set sj3) +
            3 * setSumMod13 (canon3Set u5)) % 13 + 13 -
            setSumMod13 (all3Set a50)) % 13 : Nat) : ZMod 13) :=
      hlin.trans hcast_rhs.symm
    have hmod_eq := mod13_eq_of_zmod13_eq heq_z
    rw [Nat.mod_mod] at hmod_eq
    exact hmod_eq
  have hr4_moment :
      (setSumMod13 (all3Set a41) + setSumMod13 (all3Set a42)) % 13 =
        ((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
          setSumMod13 (canon3Set p2) + 10 * setSumMod13 (canon3Set i4) + 13 -
          setSumMod13 (canon4Set u4)) % 13 + 13 -
          setSumMod13 (all3Set a40)) % 13 := by
    have hrc34 : ∀ d : ZMod 13,
        diffCount (T 3 0) (T 4 0) d + diffCount (T 3 1) (T 4 1) d +
        diffCount (T 3 2) (T 4 2) d + diffCount (T 3 4) (T 4 4) d = 3 := by
      intro d
      have h := hT.row_cross 3 4 (by decide) d
      rw [sum_fin6_expand, hT_43, hT_35, diffCount_empty_right, diffCount_empty_left] at h
      omega
    have hw : (∑ d : ZMod 13, d *
        (((diffCount (T 3 0) (T 4 0) d + diffCount (T 3 1) (T 4 1) d +
          diffCount (T 3 2) (T 4 2) d + diffCount (T 3 4) (T 4 4) d : Nat) : ZMod 13))) = 0 := by
      simp_rw [hrc34]
      have h3 : ∀ d : ZMod 13, d * ((3 : Nat) : ZMod 13) = (3 : ZMod 13) * d := fun d => by ring
      simp_rw [h3]
      rw [← Finset.mul_sum, zmod13_sum_id_eq_zero, mul_zero]
    push_cast at hw
    simp_rw [mul_add] at hw
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      zmod13_weighted_diffCount_sum, zmod13_weighted_diffCount_sum,
      zmod13_weighted_diffCount_sum, zmod13_weighted_diffCount_sum] at hw
    rw [hT.bot_left_card 3 0 (by decide) (by decide), hT.bot_left_card 4 0 (by decide) (by decide),
      hT.bot_left_card 3 1 (by decide) (by decide), hT.bot_left_card 4 1 (by decide) (by decide),
      hT.bot_left_card 3 2 (by decide) (by decide), hT.bot_left_card 4 2 (by decide) (by decide),
      hT.bot_right_row3.2.1, hT.bot_right_row4.2.1,
      hT_30, hT_31, hT_32, hT_34, hT_40, hT_41, hT_42, hT_44,
      ← (canon3Set_spec hi0).2.2, ← (canon3Set_spec hp1).2.2, ← (canon3Set_spec hp2).2.2,
      ← (canon3Set_spec hi4).2.2, ← (all3Set_spec ha40).2.2, ← (all3Set_spec ha41).2.2,
      ← (all3Set_spec ha42).2.2, ← (canon4Set_spec hu4).2.2] at hw
    have hmul9 := congrArg (fun z : ZMod 13 => (9 : ZMod 13) * z) hw
    have hu4_lt : setSumMod13 (canon4Set u4) < 13 := Nat.mod_lt _ (by decide)
    have ha40_lt : setSumMod13 (all3Set a40) < 13 := Nat.mod_lt _ (by decide)
    have hlin :
        ((setSumMod13 (all3Set a41) + setSumMod13 (all3Set a42) : Nat) : ZMod 13) =
          (((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
            setSumMod13 (canon3Set p2) + 10 * setSumMod13 (canon3Set i4) + 13 -
            setSumMod13 (canon4Set u4) : Nat) : ZMod 13) -
            (setSumMod13 (all3Set a40) : ZMod 13)) := by
      rw [Nat.cast_sub (by omega)]
      push_cast at hmul9 ⊢
      have h0 :
          (9 : ZMod 13) * (
            3 * (setSumMod13 (canon3Set i0) : ZMod 13) - 3 * (setSumMod13 (all3Set a40) : ZMod 13) +
            (3 * (setSumMod13 (canon3Set p1) : ZMod 13) - 3 * (setSumMod13 (all3Set a41) : ZMod 13)) +
            (3 * (setSumMod13 (canon3Set p2) : ZMod 13) - 3 * (setSumMod13 (all3Set a42) : ZMod 13)) +
            (4 * (setSumMod13 (canon3Set i4) : ZMod 13) - 3 * (setSumMod13 (canon4Set u4) : ZMod 13))) = 0 := by
        simpa using hmul9
      have h13z : ((13 : ZMod 13)) = 0 := by decide
      calc ((setSumMod13 (all3Set a41) : ZMod 13) + (setSumMod13 (all3Set a42) : ZMod 13))
          = ((setSumMod13 (canon3Set i0) : ZMod 13) + (setSumMod13 (canon3Set p1) : ZMod 13) +
              (setSumMod13 (canon3Set p2) : ZMod 13) + 10 * (setSumMod13 (canon3Set i4) : ZMod 13) +
              13 - (setSumMod13 (canon4Set u4) : ZMod 13) - (setSumMod13 (all3Set a40) : ZMod 13)) -
            (9 * (3 * (setSumMod13 (canon3Set i0) : ZMod 13) - 3 * (setSumMod13 (all3Set a40) : ZMod 13) +
              (3 * (setSumMod13 (canon3Set p1) : ZMod 13) - 3 * (setSumMod13 (all3Set a41) : ZMod 13)) +
              (3 * (setSumMod13 (canon3Set p2) : ZMod 13) - 3 * (setSumMod13 (all3Set a42) : ZMod 13)) +
              (4 * (setSumMod13 (canon3Set i4) : ZMod 13) - 3 * (setSumMod13 (canon4Set u4) : ZMod 13))) -
            (2 * 13 * ((setSumMod13 (canon3Set i0) : ZMod 13) + (setSumMod13 (canon3Set p1) : ZMod 13) +
              (setSumMod13 (canon3Set p2) : ZMod 13) + (setSumMod13 (canon3Set i4) : ZMod 13) -
              (setSumMod13 (canon4Set u4) : ZMod 13) -
              (setSumMod13 (all3Set a40) : ZMod 13) - (setSumMod13 (all3Set a41) : ZMod 13) -
              (setSumMod13 (all3Set a42) : ZMod 13)) - 13)) := by ring
        _ = _ := by rw [h0, h13z]; ring
    have hcast_rhs := nat_mod_sub13_cast
      (x := setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
        setSumMod13 (canon3Set p2) + 10 * setSumMod13 (canon3Set i4) + 13 -
        setSumMod13 (canon4Set u4)) ha40_lt
    have heq_z :
        ((setSumMod13 (all3Set a41) + setSumMod13 (all3Set a42) : Nat) : ZMod 13) =
          ((((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
            setSumMod13 (canon3Set p2) + 10 * setSumMod13 (canon3Set i4) + 13 -
            setSumMod13 (canon4Set u4)) % 13 + 13 -
            setSumMod13 (all3Set a40)) % 13 : Nat) : ZMod 13) :=
      hlin.trans hcast_rhs.symm
    have hmod_eq := mod13_eq_of_zmod13_eq heq_z
    rw [Nat.mod_mod] at hmod_eq
    exact hmod_eq
  -- Step 5: Assemble OrbitCompletion and prove ValidOrbitCompletion, contradicting assignedOrbit_refuted
  let comp : OrbitCompletion :=
    { r0 := r0, r1 := r1, r2 := r2
      b01 := b01, b11 := b11, b21 := b21
      b02 := b02, b12 := b12, b22 := b22
      b03 := b03, b04 := b04
      a40 := a40, a41 := a41, a42 := a42, u4 := u4, v4 := v4
      a50 := a50, a51 := a51, a52 := a52, u5 := u5, q55 := q55, t55 := t55 }
  have hnd_i0 := (canon3Set_spec hi0).1
  have hnd_p1 := (canon3Set_spec hp1).1
  have hnd_p2 := (canon3Set_spec hp2).1
  have hnd_j3 := (canon4Set_spec hsj3).1
  have hnd_i4 := (canon3Set_spec hi4).1
  have hnd_r0 := (pair0_spec hr0_ge hr0_lt).1
  have hnd_r1 := (pair0_spec hr1_ge hr1_lt).1
  have hnd_r2 := (pair0_spec hr2_ge hr2_lt).1
  have hnd_b01 := (all2Set_spec hb01).1
  have hnd_b11 := (all2Set_spec hb11).1
  have hnd_b21 := (all2Set_spec hb21).1
  have hnd_b02 := (all2Set_spec hb02).1
  have hnd_b12 := (all2Set_spec hb12).1
  have hnd_b22 := (all2Set_spec hb22).1
  have hnd_b03 := (all3Set_spec hb03).1
  have hnd_b04 := (all3Set_spec hb04).1
  have hnd_a40 := (all3Set_spec ha40).1
  have hnd_a41 := (all3Set_spec ha41).1
  have hnd_a42 := (all3Set_spec ha42).1
  have hnd_u4 := (canon4Set_spec hu4).1
  have hnd_v4 := (canon3Set_spec hv4).1
  have hnd_a50 := (all3Set_spec ha50).1
  have hnd_a51 := (all3Set_spec ha51).1
  have hnd_a52 := (all3Set_spec ha52).1
  have hnd_u5 := (canon3Set_spec hu5).1
  have hnd_55 := shiftCanon4_nodup hq55 ht55
  have hsd_i0 := (canon3Set_spec hi0).2.1
  have hsd_p1 := (canon3Set_spec hp1).2.1
  have hsd_p2 := (canon3Set_spec hp2).2.1
  have hsd_j3 := (canon4Set_spec hsj3).2.1
  have hsd_i4 := (canon3Set_spec hi4).2.1
  have hsd_r0 := (pair0_spec hr0_ge hr0_lt).2
  have hsd_r1 := (pair0_spec hr1_ge hr1_lt).2
  have hsd_r2 := (pair0_spec hr2_ge hr2_lt).2
  have hsd_b01 := (all2Set_spec hb01).2
  have hsd_b11 := (all2Set_spec hb11).2
  have hsd_b21 := (all2Set_spec hb21).2
  have hsd_b02 := (all2Set_spec hb02).2
  have hsd_b12 := (all2Set_spec hb12).2
  have hsd_b22 := (all2Set_spec hb22).2
  have hsd_b03 := (all3Set_spec hb03).2.1
  have hsd_b04 := (all3Set_spec hb04).2.1
  have hsd_a40 := (all3Set_spec ha40).2.1
  have hsd_a41 := (all3Set_spec ha41).2.1
  have hsd_a42 := (all3Set_spec ha42).2.1
  have hsd_u4 := (canon4Set_spec hu4).2.1
  have hsd_v4 := (canon3Set_spec hv4).2.1
  have hsd_a50 := (all3Set_spec ha50).2.1
  have hsd_a51 := (all3Set_spec ha51).2.1
  have hsd_a52 := (all3Set_spec ha52).2.1
  have hsd_u5 := (canon3Set_spec hu5).2.1
  have hsd_q55_shift :
      packVec12 (fun k => diffCount (T 5 5) (T 5 5) ((k + 1 : Nat) : ZMod 13)) = sd4 q55 := by
    have hsh_eq : T 5 5 = shiftFinset (listToSet (canon4Set q55)) (t55 : ZMod 13) := by
      rw [hT_55, ← setOfMask_listMask shiftSet_lt13, ← setOfMask_listMask (canon4Set_lt13 hq55),
        ← setOfMask_shiftMask _ ht55]
      refine setOfMask_eq_of_bits (fun k hk => ?_)
      have hb1 := (bitAt_packBits13 (fun j => if (shiftSet (canon4Set q55) t55).contains j then 1 else 0)
        (fun _ _ => by split <;> omega)).2 k hk
      have hb2 := (bitAt_packBits13 (fun j => bitAt (listMask (canon4Set q55)) ((j + 13 - t55) % 13))
        (fun _ _ => by unfold bitAt; omega)).2 k hk
      have hb3 := (bitAt_packBits13 (fun j => if (canon4Set q55).contains j then 1 else 0)
        (fun _ _ => by split <;> omega)).2 ((k + 13 - t55) % 13) (Nat.mod_lt _ (by decide))
      dsimp [listMask, shiftMask] at *
      rw [hb1, hb2, hb3]
      have hmem_iff : k ∈ shiftSet (canon4Set q55) t55 ↔ (k + 13 - t55) % 13 ∈ canon4Set q55 := by
        unfold shiftSet
        rw [List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx_lt : x < 13 := canon4Set_lt13 hq55 x hx
          have heq : ((x + t55) % 13 + 13 - t55) % 13 = x := by omega
          simpa [heq] using hx
        · intro hx
          refine ⟨(k + 13 - t55) % 13, hx, ?_⟩
          omega
      by_cases hm : (k + 13 - t55) % 13 ∈ canon4Set q55
      · rw [ite_pos' (List.contains_iff_mem.2 (hmem_iff.2 hm)), ite_pos' (List.contains_iff_mem.2 hm)]
      · have hn1 : ¬ ((shiftSet (canon4Set q55) t55).contains k = true) :=
          fun hc => hm (hmem_iff.1 (List.contains_iff_mem.1 hc))
        have hn2 : ¬ ((canon4Set q55).contains ((k + 13 - t55) % 13) = true) :=
          fun hc => hm (List.contains_iff_mem.1 hc)
        rw [ite_neg' hn1, ite_neg' hn2]
    rw [(canon4Set_spec hq55).2.1, hsh_eq]
    refine packVec12_congr (fun k _ => ?_)
    rw [diffCount_shiftFinset, sub_add_cancel]
  have hvalid : ValidOrbitCompletion i0 p1 p2 sj3 i4 comp :=
    { hi0 := hi0, hp1 := hp1, hp2 := hp2, hj3 := hsj3, hi4 := hi4
      hr0 := ⟨hr0_ge, hr0_lt⟩, hr1 := ⟨hr1_ge, hr1_lt⟩, hr2 := ⟨hr2_ge, hr2_lt⟩
      hb01 := hb01, hb11 := hb11, hb21 := hb21
      hb02 := hb02, hb12 := hb12, hb22 := hb22
      hb03 := hb03, hb04 := hb04
      ha40 := ha40, ha41 := ha41, ha42 := ha42, hu4 := hu4, hv4 := hv4
      ha50 := ha50, ha51 := ha51, ha52 := ha52, hu5 := hu5, hq55 := hq55, ht55 := ht55
      r5_csl0 := by
        dsimp [comp]; rw [hsd_i0, hsd_a50, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl0 k hk; rw [hT_30, hT_50] at h; omega
      r5_csl1 := by
        dsimp [comp]; rw [hsd_p1, hsd_a51, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl1 k hk; rw [hT_31, hT_51] at h; omega
      r5_csl2 := by
        dsimp [comp]; rw [hsd_p2, hsd_a52, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl2 k hk; rw [hT_32, hT_52] at h; omega
      r5_csr3 := by
        dsimp [comp]; rw [hsd_j3, hsd_u5, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsr3 k hk; rw [hT_33, hT_53] at h; omega
      r5_cross35 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_i0 hnd_a50,
          crossDiffPacked_eq_packVec13 hnd_j3 hnd_u5,
          crossDiffPacked_eq_packVec13 hnd_p1 hnd_a51,
          crossDiffPacked_eq_packVec13 hnd_p2 hnd_a52,
          packVec13_add, packVec13_add, packVec13_add]
        refine packVec13_eq_ALL3_13 (fun d hd => ?_)
        have h := hT.row_cross 3 5 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_30, hT_31, hT_32, hT_33, hT_50, hT_51, hT_52, hT_53,
          hT_54, hT_35, diffCount_empty_right, diffCount_empty_left] at h
        omega
      r5_mod13 := hr5_moment
      r5_self := by
        dsimp [comp]
        rw [hsd_a50, hsd_a51, hsd_a52, hsd_u5, ← hsd_q55_shift,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine packVec12_eq_ALL3_12 (fun k hk => ?_)
        have h := hrsb5 k hk
        rw [hT_50, hT_51, hT_52, hT_53, hT_54, diffCount_empty_left] at h
        omega
      r4_csl0 := by
        dsimp [comp]; rw [hsd_i0, hsd_a40, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl0 k hk; rw [hT_30, hT_40] at h; omega
      r4_csl1 := by
        dsimp [comp]; rw [hsd_p1, hsd_a41, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl1 k hk; rw [hT_31, hT_41] at h; omega
      r4_csl2 := by
        dsimp [comp]; rw [hsd_p2, hsd_a42, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl2 k hk; rw [hT_32, hT_42] at h; omega
      r4_csr4 := by
        dsimp [comp]; rw [hsd_i4, hsd_u4, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsr4 k hk; rw [hT_34, hT_44] at h; omega
      r4_cross34 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_i0 hnd_a40,
          crossDiffPacked_eq_packVec13 hnd_i4 hnd_u4,
          crossDiffPacked_eq_packVec13 hnd_p1 hnd_a41,
          crossDiffPacked_eq_packVec13 hnd_p2 hnd_a42,
          packVec13_add, packVec13_add, packVec13_add]
        refine packVec13_eq_ALL3_13 (fun d hd => ?_)
        have h := hT.row_cross 3 4 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_30, hT_31, hT_32, hT_34, hT_40, hT_41, hT_42, hT_43,
          hT_44, hT_35, diffCount_empty_right, diffCount_empty_left] at h
        omega
      r4_mod13 := hr4_moment
      r4_self := by
        dsimp [comp]
        rw [hsd_a40, hsd_a41, hsd_a42, hsd_u4, hsd_v4,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine packVec12_eq_ALL3_12 (fun k hk => ?_)
        have h := hrsb4 k hk
        rw [hT_40, hT_41, hT_42, hT_43, hT_44, hT_45, diffCount_empty_left] at h
        omega
      r45_csl0 := by
        dsimp [comp]; rw [hsd_i0, hsd_a40, hsd_a50, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl0 k hk; rw [hT_30, hT_40, hT_50] at h; omega
      r45_csl1 := by
        dsimp [comp]; rw [hsd_p1, hsd_a41, hsd_a51, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl1 k hk; rw [hT_31, hT_41, hT_51] at h; omega
      r45_csl2 := by
        dsimp [comp]; rw [hsd_p2, hsd_a42, hsd_a52, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl2 k hk; rw [hT_32, hT_42, hT_52] at h; omega
      r45_csr5 := by
        dsimp [comp]; rw [hsd_v4, ← hsd_q55_shift, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsr5 k hk; rw [hT_45] at h; omega
      r45_cross45_part := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_a40 hnd_a50,
          crossDiffPacked_eq_packVec13 hnd_a41 hnd_a51,
          crossDiffPacked_eq_packVec13 hnd_a42 hnd_a52,
          packVec13_add, packVec13_add]
        refine allDigitsLe_packVec13 (by decide) (fun d _ => ?_)
        have h := hT.row_cross 4 5 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_40, hT_41, hT_42, hT_50, hT_51, hT_52] at h; omega
      r45_cross45 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_a40 hnd_a50,
          crossDiffPacked_eq_packVec13 hnd_a41 hnd_a51,
          crossDiffPacked_eq_packVec13 hnd_a42 hnd_a52,
          crossDiffPacked_eq_packVec13 hnd_v4 hnd_55,
          packVec13_add, packVec13_add, packVec13_add]
        refine packVec13_eq_ALL3_13 (fun d _ => ?_)
        have h := hT.row_cross 4 5 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_40, hT_41, hT_42, hT_43, hT_54, hT_45, hT_50, hT_51, hT_52, hT_55,
          diffCount_empty_left, diffCount_empty_right] at h
        omega
      c0_p0 := by
        dsimp [comp]
        rw [hsd_r0, hsd_i0, hsd_a40, hsd_a50, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl0 k hk; rw [hT_00, hT_30, hT_40, hT_50] at h; omega
      c0_p1 := by
        dsimp [comp]
        rw [hsd_r0, hsd_r1, hsd_i0, hsd_a40, hsd_a50,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl0 k hk; rw [hT_00, hT_10, hT_30, hT_40, hT_50] at h; omega
      c0_eq := by
        dsimp [comp]
        rw [hsd_r0, hsd_r1, hsd_r2, hsd_i0, hsd_a40, hsd_a50,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine packVec12_eq_ALL2_12 (fun k hk => ?_)
        have h := hcsl0 k hk; rw [hT_00, hT_10, hT_20, hT_30, hT_40, hT_50] at h; omega
      c1_sd_p0 := by
        dsimp [comp]
        rw [hsd_b01, hsd_p1, hsd_a41, hsd_a51, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl1 k hk; rw [hT_01, hT_31, hT_41, hT_51] at h; omega
      c1_sd_p1 := by
        dsimp [comp]
        rw [hsd_b01, hsd_b11, hsd_p1, hsd_a41, hsd_a51,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl1 k hk; rw [hT_01, hT_11, hT_31, hT_41, hT_51] at h; omega
      c1_sd_eq := by
        dsimp [comp]
        rw [hsd_b01, hsd_b11, hsd_b21, hsd_p1, hsd_a41, hsd_a51,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine packVec12_eq_ALL2_12 (fun k hk => ?_)
        have h := hcsl1 k hk; rw [hT_01, hT_11, hT_21, hT_31, hT_41, hT_51] at h; omega
      c01_cd_p0 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_b01,
          crossDiffPacked_eq_packVec13 hnd_i0 hnd_p1,
          crossDiffPacked_eq_packVec13 hnd_a40 hnd_a41,
          crossDiffPacked_eq_packVec13 hnd_a50 hnd_a51,
          packVec13_add, packVec13_add, packVec13_add]
        refine allDigitsLe_packVec13 (by decide) (fun d _ => ?_)
        have h := hT.col_cross 0 1 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_01, hT_30, hT_31, hT_40, hT_41, hT_50, hT_51] at h; omega
      c01_cd_p1 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_b01,
          crossDiffPacked_eq_packVec13 hnd_r1 hnd_b11,
          crossDiffPacked_eq_packVec13 hnd_i0 hnd_p1,
          crossDiffPacked_eq_packVec13 hnd_a40 hnd_a41,
          crossDiffPacked_eq_packVec13 hnd_a50 hnd_a51,
          packVec13_add, packVec13_add, packVec13_add, packVec13_add]
        refine allDigitsLe_packVec13 (by decide) (fun d _ => ?_)
        have h := hT.col_cross 0 1 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_01, hT_10, hT_11, hT_30, hT_31, hT_40, hT_41, hT_50, hT_51] at h; omega
      c01_cd_eq := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_b01,
          crossDiffPacked_eq_packVec13 hnd_r1 hnd_b11,
          crossDiffPacked_eq_packVec13 hnd_r2 hnd_b21,
          crossDiffPacked_eq_packVec13 hnd_i0 hnd_p1,
          crossDiffPacked_eq_packVec13 hnd_a40 hnd_a41,
          crossDiffPacked_eq_packVec13 hnd_a50 hnd_a51,
          packVec13_add, packVec13_add, packVec13_add, packVec13_add, packVec13_add]
        refine packVec13_eq_ALL3_13 (fun d _ => ?_)
        have h := hT.col_cross 0 1 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_01, hT_10, hT_11, hT_20, hT_21, hT_30, hT_31, hT_40, hT_41, hT_50, hT_51] at h
        omega
      c2_sd_p0 := by
        dsimp [comp]
        rw [hsd_b02, hsd_p2, hsd_a42, hsd_a52, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl2 k hk; rw [hT_02, hT_32, hT_42, hT_52] at h; omega
      c2_sd_p1 := by
        dsimp [comp]
        rw [hsd_b02, hsd_b12, hsd_p2, hsd_a42, hsd_a52,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsl2 k hk; rw [hT_02, hT_12, hT_32, hT_42, hT_52] at h; omega
      c2_sd_eq := by
        dsimp [comp]
        rw [hsd_b02, hsd_b12, hsd_b22, hsd_p2, hsd_a42, hsd_a52,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine packVec12_eq_ALL2_12 (fun k hk => ?_)
        have h := hcsl2 k hk; rw [hT_02, hT_12, hT_22, hT_32, hT_42, hT_52] at h; omega
      c02_cd_p0 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_b02,
          crossDiffPacked_eq_packVec13 hnd_i0 hnd_p2,
          crossDiffPacked_eq_packVec13 hnd_a40 hnd_a42,
          crossDiffPacked_eq_packVec13 hnd_a50 hnd_a52,
          packVec13_add, packVec13_add, packVec13_add]
        refine allDigitsLe_packVec13 (by decide) (fun d _ => ?_)
        have h := hT.col_cross 0 2 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_02, hT_30, hT_32, hT_40, hT_42, hT_50, hT_52] at h; omega
      c02_cd_p1 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_b02,
          crossDiffPacked_eq_packVec13 hnd_r1 hnd_b12,
          crossDiffPacked_eq_packVec13 hnd_i0 hnd_p2,
          crossDiffPacked_eq_packVec13 hnd_a40 hnd_a42,
          crossDiffPacked_eq_packVec13 hnd_a50 hnd_a52,
          packVec13_add, packVec13_add, packVec13_add, packVec13_add]
        refine allDigitsLe_packVec13 (by decide) (fun d _ => ?_)
        have h := hT.col_cross 0 2 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_02, hT_10, hT_12, hT_30, hT_32, hT_40, hT_42, hT_50, hT_52] at h; omega
      c02_cd_eq := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_b02,
          crossDiffPacked_eq_packVec13 hnd_r1 hnd_b12,
          crossDiffPacked_eq_packVec13 hnd_r2 hnd_b22,
          crossDiffPacked_eq_packVec13 hnd_i0 hnd_p2,
          crossDiffPacked_eq_packVec13 hnd_a40 hnd_a42,
          crossDiffPacked_eq_packVec13 hnd_a50 hnd_a52,
          packVec13_add, packVec13_add, packVec13_add, packVec13_add, packVec13_add]
        refine packVec13_eq_ALL3_13 (fun d _ => ?_)
        have h := hT.col_cross 0 2 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_02, hT_10, hT_12, hT_20, hT_22, hT_30, hT_32, hT_40, hT_42, hT_50, hT_52] at h
        omega
      c12_cd_eq := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_b01 hnd_b02,
          crossDiffPacked_eq_packVec13 hnd_b11 hnd_b12,
          crossDiffPacked_eq_packVec13 hnd_b21 hnd_b22,
          crossDiffPacked_eq_packVec13 hnd_p1 hnd_p2,
          crossDiffPacked_eq_packVec13 hnd_a41 hnd_a42,
          crossDiffPacked_eq_packVec13 hnd_a51 hnd_a52,
          packVec13_add, packVec13_add, packVec13_add, packVec13_add, packVec13_add]
        refine packVec13_eq_ALL3_13 (fun d _ => ?_)
        have h := hT.col_cross 1 2 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_01, hT_02, hT_11, hT_12, hT_21, hT_22, hT_31, hT_32, hT_41, hT_42, hT_51, hT_52] at h
        omega
      r0_sd_b3 := by
        dsimp [comp]
        rw [hsd_r0, hsd_b01, hsd_b02, hsd_b03, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hrst0 k hk; rw [hT_00, hT_01, hT_02, hT_03] at h; omega
      r0_sd_b4 := by
        dsimp [comp]
        rw [hsd_r0, hsd_b01, hsd_b02, hsd_b04, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hrst0 k hk; rw [hT_00, hT_01, hT_02, hT_04] at h; omega
      r0_sd_b34 := by
        dsimp [comp]
        rw [hsd_r0, hsd_b01, hsd_b02, hsd_b03, hsd_b04,
          packVec12_add, packVec12_add, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hrst0 k hk; rw [hT_00, hT_01, hT_02, hT_03, hT_04] at h; omega
      r0_csr3 := by
        dsimp [comp]
        rw [hsd_b03, hsd_j3, hsd_u5, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsr3 k hk; rw [hT_03, hT_33, hT_53] at h; omega
      r0_csr4 := by
        dsimp [comp]
        rw [hsd_b04, hsd_i4, hsd_u4, packVec12_add, packVec12_add]
        refine allDigitsLe_packVec12 (by decide) (fun k hk => ?_)
        have h := hcsr4 k hk; rw [hT_04, hT_34, hT_44] at h; omega
      r03_cd_b3 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_i0,
          crossDiffPacked_eq_packVec13 hnd_b01 hnd_p1,
          crossDiffPacked_eq_packVec13 hnd_b02 hnd_p2,
          crossDiffPacked_eq_packVec13 hnd_b03 hnd_j3,
          packVec13_add, packVec13_add, packVec13_add]
        refine allDigitsLe_packVec13 (by decide) (fun d _ => ?_)
        have h := hT.row_cross 0 3 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_01, hT_02, hT_03, hT_30, hT_31, hT_32, hT_33] at h; omega
      r03_cd_b4 := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_i0,
          crossDiffPacked_eq_packVec13 hnd_b01 hnd_p1,
          crossDiffPacked_eq_packVec13 hnd_b02 hnd_p2,
          crossDiffPacked_eq_packVec13 hnd_b04 hnd_i4,
          packVec13_add, packVec13_add, packVec13_add]
        refine allDigitsLe_packVec13 (by decide) (fun d _ => ?_)
        have h := hT.row_cross 0 3 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_01, hT_02, hT_04, hT_30, hT_31, hT_32, hT_34] at h; omega
      r03_cd_eq := by
        dsimp [comp]
        rw [crossDiffPacked_eq_packVec13 hnd_r0 hnd_i0,
          crossDiffPacked_eq_packVec13 hnd_b01 hnd_p1,
          crossDiffPacked_eq_packVec13 hnd_b02 hnd_p2,
          crossDiffPacked_eq_packVec13 hnd_b03 hnd_j3,
          crossDiffPacked_eq_packVec13 hnd_b04 hnd_i4,
          packVec13_add, packVec13_add, packVec13_add, packVec13_add]
        refine packVec13_eq_ALL3_13 (fun d _ => ?_)
        have h := hT.row_cross 0 3 (by decide) (d : ZMod 13)
        rw [sum_fin6_expand, hT_00, hT_01, hT_02, hT_03, hT_04, hT_30, hT_31, hT_32, hT_33, hT_34,
          hT_35, diffCount_empty_right] at h
        omega }
  exact assignedOrbit_refuted hmem_assigned comp hvalid

end PackedDifferenceAndMomentBridge

section AutomorphismGroupExclusion

variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]

/-- No symmetric `2-(81, 16, 3)` design admits an automorphism of order `13`. -/
theorem no_order_thirteen_automorphism
    (D : Triplane81163 V B) (α : DesignAutomorphism D) :
    orderOf α ≠ 13 := by
  intro hord
  obtain ⟨S, hS⟩ := exists_order13OrbitMatrix_of_order_thirteen D α hord
  exact not_isOrder13OrbitMatrix S hS

/-- `13` does not divide `|Aut(D)|` for any symmetric `2-(81, 16, 3)` design `D`. -/
theorem not_thirteen_dvd_card_aut (D : Triplane81163 V B) :
    ¬ 13 ∣ Fintype.card (DesignAutomorphism D) := by
  intro hdvd
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨α, hord⟩ := exists_prime_orderOf_dvd_card 13 hdvd
  exact no_order_thirteen_automorphism D α hord

/-- Every prime divisor of `|Aut(D)|` for a symmetric `2-(81, 16, 3)` design belongs to
`{2, 3, 5}`. -/
theorem prime_dvd_card_aut_mem (D : Triplane81163 V B) {p : Nat}
    (hp : Nat.Prime p) (hdvd : p ∣ Fintype.card (DesignAutomorphism D)) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨α, hord⟩ := exists_prime_orderOf_dvd_card p hdvd
  by_cases hp17 : 17 ≤ p
  · exact False.elim (no_prime_ge_seventeen_automorphism D α hp hp17 hord)
  · have hge2 : 2 ≤ p := hp.two_le
    match p with
    | 2 => exact Or.inl rfl
    | 3 => exact Or.inr (Or.inl rfl)
    | 4 => exact False.elim (by revert hp; decide)
    | 5 => exact Or.inr (Or.inr rfl)
    | 6 => exact False.elim (by revert hp; decide)
    | 7 => exact False.elim (no_order_seven_automorphism D α hord)
    | 8 => exact False.elim (by revert hp; decide)
    | 9 => exact False.elim (by revert hp; decide)
    | 10 => exact False.elim (by revert hp; decide)
    | 11 => exact False.elim (no_order_eleven_automorphism D α hord)
    | 12 => exact False.elim (by revert hp; decide)
    | 13 => exact False.elim (no_order_thirteen_automorphism D α hord)
    | 14 => exact False.elim (by revert hp; decide)
    | 15 => exact False.elim (by revert hp; decide)
    | 16 => exact False.elim (by revert hp; decide)
    | _ + 17 => omega

private theorem smooth_235_of_prime_divisors :
    ∀ (n : Nat), 0 < n →
      (∀ p : Nat, Nat.Prime p → p ∣ n → p = 2 ∨ p = 3 ∨ p = 5) →
      ∃ a b c : Nat, n = 2 ^ a * 3 ^ b * 5 ^ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn hprimes
      by_cases h1 : n = 1
      · subst h1; exact ⟨0, 0, 0, by decide⟩
      · let p := n.minFac
        have hp_prime : Nat.Prime p := Nat.minFac_prime h1
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        let m := n / p
        have hnm : p * m = n := Nat.mul_div_cancel' hp_dvd
        have hp_gt1 : 1 < p := hp_prime.one_lt
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · rw [hm0, mul_zero] at hnm; omega
          · exact hmp
        have hm_lt : m < n := by
          have hlt : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right hp_gt1 hm_pos
          simpa [hnm] using hlt
        obtain ⟨a, b, c, hm_eq⟩ := ih m hm_lt hm_pos (fun q hq hqm =>
          hprimes q hq (dvd_trans hqm ⟨p, by rw [mul_comm]; exact hnm.symm⟩))
        rcases hprimes p hp_prime hp_dvd with hp2 | hp3 | hp5
        · refine ⟨a + 1, b, c, ?_⟩
          rw [← hnm, hp2, hm_eq, pow_succ']; ring
        · refine ⟨a, b + 1, c, ?_⟩
          rw [← hnm, hp3, hm_eq, pow_succ']; ring
        · refine ⟨a, b, c + 1, ?_⟩
          rw [← hnm, hp5, hm_eq, pow_succ']; ring

/-- Main structure theorem on the automorphism group order of a putative symmetric `2-(81, 16, 3)`
design: `|Aut(D)| = 2^α · 3^β · 5^γ` with `γ ≤ 1` (eliminating `13` from Theorem 1.4 of
Abdollahi, Maimani, and Torabi, *Utilitas Mathematica* **78**, 2009, 243–250). -/
theorem card_aut_eq_two_pow_mul_three_pow_mul_five_pow (D : Triplane81163 V B) :
    ∃ α β γ : Nat, γ ≤ 1 ∧
      Fintype.card (DesignAutomorphism D) = 2 ^ α * 3 ^ β * 5 ^ γ := by
  obtain ⟨a, b, c, heq⟩ :=
    smooth_235_of_prime_divisors (Fintype.card (DesignAutomorphism D)) Fintype.card_pos
      (fun p hp hdvd => prime_dvd_card_aut_mem D hp hdvd)
  have hc_le : c ≤ 1 := by
    by_contra hgt
    have hc2 : 2 ≤ c := by omega
    have hpow : 5 ^ c = 25 * 5 ^ (c - 2) := by
      have hsplit : c = (c - 2) + 2 := by omega
      conv_lhs => rw [hsplit, pow_add]
      ring
    have hdvd25 : 25 ∣ Fintype.card (DesignAutomorphism D) := by
      refine ⟨2 ^ a * 3 ^ b * 5 ^ (c - 2), ?_⟩
      rw [heq, hpow]; ring
    exact not_twentyfive_dvd_card_aut D hdvd25
  exact ⟨a, b, c, hc_le, heq⟩

end AutomorphismGroupExclusion

end TruthMines.SymmetricDesign81163
