/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SymmetricDesign81163.OrderThirteenKernelEngine

set_option autoImplicit false

/-!
# Soundness and Completeness of the Pure-Kernel Hybrid Bloom–Cuckoo Refutation Engine

Zero-Mathlib pure Lean 4 core (`Init`) proofs establishing that whenever a pair's static Bloom +
`4`-choice Cuckoo table passes `verifyP1Lookup`, `verifyP2Lookup`, and `verifyTableAll`, and a
canonical Row-`3` orbit `(i0, p1, p2, j3, i4)` passes `verifyR5`, `verifyR4`, and `verifyOrbitJoin`,
that orbit admits no `ValidOrbitCompletion`.
-/

namespace TruthMines.SymmetricDesign81163.KernelEngine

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

private theorem nat_beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

section TreeSoundness

theorem BTree.allTrue_iff {α : Type} (p : α → Bool) (t : BTree α) :
    t.allTrue p = true ↔ ∀ x, t.Mem x → p x = true := by
  induction t with
  | empty =>
      simp [BTree.allTrue, BTree.Mem]
  | leaf y =>
      constructor
      · intro h x hx; subst hx; exact h
      · intro h; exact h y rfl
  | branch l r ihl ihr =>
      dsimp [BTree.allTrue, BTree.Mem]
      cases hl : l.allTrue p with
      | false =>
          simp only [Bool.false_eq_true, false_iff]
          intro hall
          have hl' : l.allTrue p = true := ihl.2 (fun x hx => hall x (Or.inl hx))
          rw [hl] at hl'
          contradiction
      | true =>
          rw [ihr]
          constructor
          · intro hr x hx
            rcases hx with hxl | hxr
            · exact (ihl.1 hl) x hxl
            · exact hr x hxr
          · intro hall x hxr
            exact hall x (Or.inr hxr)

theorem BTree.containsNat_iff (x : Nat) (t : BTree Nat) :
    t.containsNat x = true ↔ t.Mem x := by
  induction t with
  | empty =>
      simp [BTree.containsNat, BTree.Mem]
  | leaf y =>
      dsimp [BTree.containsNat, BTree.Mem]
      exact beq_iff_eq
  | branch l r ihl ihr =>
      dsimp [BTree.containsNat, BTree.Mem]
      cases hl : l.containsNat x with
      | true =>
          simp only [true_iff]
          exact Or.inl (ihl.1 hl)
      | false =>
          rw [ihr]
          constructor
          · exact Or.inr
          · rintro (hxl | hxr)
            · have ht := ihl.2 hxl
              rw [hl] at ht
              contradiction
            · exact hxr

private theorem u22Range_check : (List.range 22).all (fun u => u22Range.containsNat u) = true := by
  decide +kernel

private theorem q55Range_check : (List.range 55).all (fun q => q55Range.containsNat q) = true := by
  decide +kernel

private theorem t13Range_check : (List.range 13).all (fun t => t13Range.containsNat t) = true := by
  decide +kernel

private theorem r12Range_check :
    (List.range 12).all (fun k => r12Range.containsNat (k + 1)) = true := by
  decide +kernel

private theorem b78Range_check : (List.range 78).all (fun b => b78Range.containsNat b) = true := by
  decide +kernel

private theorem all3Range_check :
    (List.range 286).all (fun a => all3Range.containsNat a) = true := by
  decide +kernel

theorem mem_u22Range {u : Nat} (hu : u < 22) : u22Range.Mem u :=
  (BTree.containsNat_iff u u22Range).1 ((List.all_eq_true.1 u22Range_check) u (List.mem_range.2 hu))

theorem mem_q55Range {q : Nat} (hq : q < 55) : q55Range.Mem q :=
  (BTree.containsNat_iff q q55Range).1 ((List.all_eq_true.1 q55Range_check) q (List.mem_range.2 hq))

theorem mem_t13Range {t : Nat} (ht : t < 13) : t13Range.Mem t :=
  (BTree.containsNat_iff t t13Range).1 ((List.all_eq_true.1 t13Range_check) t (List.mem_range.2 ht))

theorem mem_r12Range {r : Nat} (h1 : 1 ≤ r) (h2 : r < 13) : r12Range.Mem r := by
  have hk : r - 1 < 12 := by omega
  have hc := (List.all_eq_true.1 r12Range_check) (r - 1) (List.mem_range.2 hk)
  rw [show r - 1 + 1 = r from by omega] at hc
  exact (BTree.containsNat_iff r r12Range).1 hc

theorem mem_b78Range {b : Nat} (hb : b < 78) : b78Range.Mem b :=
  (BTree.containsNat_iff b b78Range).1 ((List.all_eq_true.1 b78Range_check) b (List.mem_range.2 hb))

theorem mem_all3Range {a : Nat} (ha : a < 286) : all3Range.Mem a :=
  (BTree.containsNat_iff a all3Range).1
    ((List.all_eq_true.1 all3Range_check) a (List.mem_range.2 ha))

theorem BTree.not_mem_empty {α : Type} (x : α) : ¬ (BTree.empty : BTree α).Mem x :=
  fun h => h

theorem BTree.mem_filterMap {α β : Type} (f : α → Option β) (t : BTree α) {x : α} {y : β}
    (hx : t.Mem x) (hf : f x = some y) : (t.filterMap f).Mem y := by
  induction t with
  | empty => exact False.elim hx
  | leaf z =>
      dsimp [BTree.Mem] at hx
      subst hx
      simp [BTree.filterMap, hf, BTree.Mem]
  | branch l r ihl ihr =>
      dsimp [BTree.filterMap]
      rcases hx with hxl | hxr
      · have hml := ihl hxl
        cases hfl : l.filterMap f with
        | empty => rw [hfl] at hml; exact False.elim hml
        | leaf a =>
            rw [hfl] at hml; dsimp [BTree.Mem] at hml
            cases r.filterMap f <;> simp [BTree.Mem, hml]
        | branch a b =>
            rw [hfl] at hml; dsimp [BTree.Mem] at hml
            cases r.filterMap f <;> (dsimp [BTree.Mem]; first | exact hml | exact Or.inl hml)
      · have hmr := ihr hxr
        cases hfr : r.filterMap f with
        | empty => rw [hfr] at hmr; exact False.elim hmr
        | leaf c =>
            rw [hfr] at hmr; dsimp [BTree.Mem] at hmr
            cases l.filterMap f <;> simp [BTree.Mem, hmr]
        | branch c d =>
            rw [hfr] at hmr; dsimp [BTree.Mem] at hmr
            cases l.filterMap f <;> (dsimp [BTree.Mem]; first | exact hmr | exact Or.inr hmr)

theorem BTree.mem_fold_branch {α β : Type} (lf : α → BTree β) (t : BTree α) {x : α} {y : β}
    (hx : t.Mem x) (hy : (lf x).Mem y) : (t.fold .empty lf .branch).Mem y := by
  induction t with
  | empty => exact False.elim hx
  | leaf z =>
      dsimp [BTree.Mem] at hx
      subst hx
      exact hy
  | branch l r ihl ihr =>
      rcases hx with hxl | hxr
      · exact Or.inl (ihl hxl)
      · exact Or.inr (ihr hxr)

theorem BTree.mem_collectLists {α β : Type} (fe : β → Bool) (f : α → List β) (t : BTree α)
    {x : α} {y : β} (hx : t.Mem x) (hy : y ∈ f x) : y ∈ t.collectLists fe f := by
  induction t with
  | empty => exact False.elim hx
  | leaf z =>
      dsimp [BTree.Mem] at hx
      subst hx
      simp [BTree.collectLists, withForce_eq, hy]
  | branch l r ihl ihr =>
      simp only [BTree.collectLists, withForce_eq, List.mem_append]
      rcases hx with hxl | hxr
      · exact Or.inl (ihl hxl)
      · exact Or.inr (ihr hxr)

end TreeSoundness

section CarryFreeMasks

def ovMask : Nat → Nat
  | 0 => 0
  | k + 1 => 12 + 16 * ovMask k

def onesMask : Nat → Nat
  | 0 => 0
  | k + 1 => 1 + 16 * onesMask k

def lowDigitsEqThree : Nat → Nat → Prop
  | 0, _ => True
  | d + 1, n => n % 16 = 3 ∧ lowDigitsEqThree d (n / 16)

private theorem all3_13_low13 : lowDigitsEqThree 13 ALL3_13 := by
  unfold lowDigitsEqThree ALL3_13
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

private theorem all3_12_low12 : lowDigitsEqThree 12 ALL3_12 := by
  unfold lowDigitsEqThree ALL3_12
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

private theorem div2_four (n : Nat) : n / 2 / 2 / 2 / 2 = n / 16 := by omega

private theorem bitwise_and_div2 (x y : Nat) :
    (Nat.bitwise and x y) / 2 = Nat.bitwise and (x / 2) (y / 2) := by
  rw [Nat.bitwise.eq_1]
  by_cases hx : x = 0
  · subst hx; simp; symm; rw [Nat.bitwise.eq_1]; simp
  · by_cases hy : y = 0
    · subst hy; simp; symm; rw [Nat.bitwise.eq_1]; simp
    · simp [hx, hy]
      by_cases h1 : x % 2 = 1 <;> by_cases h2 : y % 2 = 1 <;> simp [h1, h2] <;> omega

private theorem bitwise_and_mod2 (x y : Nat) :
    (Nat.bitwise and x y) % 2 =
      if Bool.and (decide (x % 2 = 1)) (decide (y % 2 = 1)) then 1 else 0 := by
  rw [Nat.bitwise.eq_1]
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · simp [hx, hy]
      by_cases h1 : x % 2 = 1 <;> by_cases h2 : y % 2 = 1 <;> simp [h1, h2] <;> omega

private theorem land_div16 (x y : Nat) : (Nat.land x y) / 16 = Nat.land (x / 16) (y / 16) := by
  change (Nat.bitwise and x y) / 16 = Nat.bitwise and (x / 16) (y / 16)
  rw [← div2_four, bitwise_and_div2, bitwise_and_div2, bitwise_and_div2, bitwise_and_div2,
    div2_four, div2_four]

private theorem land_twelve_mod16_of_le3 (x y : Nat) (hx : x % 16 ≤ 3) :
    (Nat.land x (12 + 16 * y)) % 16 = 0 := by
  have hbit0 : (Nat.bitwise and x (12 + 16 * y)) % 2 = 0 := by
    rw [bitwise_and_mod2]; have h : (12 + 16 * y) % 2 = 0 := by omega
    simp [h]
  have hbit1 : (Nat.bitwise and (x / 2) ((12 + 16 * y) / 2)) % 2 = 0 := by
    rw [bitwise_and_mod2]; have h : ((12 + 16 * y) / 2) % 2 = 0 := by omega
    simp [h]
  have hbit2 : (Nat.bitwise and (x / 2 / 2) ((12 + 16 * y) / 2 / 2)) % 2 = 0 := by
    rw [bitwise_and_mod2]; have h : (x / 2 / 2) % 2 = 0 := by omega
    simp [h]
  have hbit3 : (Nat.bitwise and (x / 2 / 2 / 2) ((12 + 16 * y) / 2 / 2 / 2)) % 2 = 0 := by
    rw [bitwise_and_mod2]; have h : (x / 2 / 2 / 2) % 2 = 0 := by omega
    simp [h]
  change (Nat.bitwise and x (12 + 16 * y)) % 16 = 0
  rw [← bitwise_and_div2] at hbit1
  rw [← bitwise_and_div2, ← bitwise_and_div2] at hbit2
  rw [← bitwise_and_div2, ← bitwise_and_div2, ← bitwise_and_div2] at hbit3
  omega

theorem land_ovMask_eq_zero :
    ∀ (d x : Nat), allDigitsLe x 3 d = true → Nat.land x (ovMask d) = 0
  | 0, x, _ => by change Nat.bitwise and x 0 = 0; rw [Nat.bitwise.eq_1]; split <;> rfl
  | d + 1, x, hx => by
      dsimp [allDigitsLe] at hx
      rcases Bool.and_eq_true_iff.1 hx with ⟨h0, hd⟩
      have hle : x % 16 ≤ 3 := of_decide_eq_true h0
      have hmod : (Nat.land x (12 + 16 * ovMask d)) % 16 = 0 :=
        land_twelve_mod16_of_le3 x (ovMask d) hle
      have hdiv : (Nat.land x (12 + 16 * ovMask d)) / 16 = 0 := by
        rw [land_div16, show (12 + 16 * ovMask d) / 16 = ovMask d from by omega]
        exact land_ovMask_eq_zero d (x / 16) hd
      have hdm := Nat.div_add_mod (Nat.land x (12 + 16 * ovMask d)) 16
      rw [hdiv, hmod] at hdm
      simpa [ovMask] using hdm.symm

theorem land_ov13_eq_zero {x : Nat} (hx : allDigitsLe x 3 13 = true) :
    Nat.land x OV13 = 0 := by
  simpa [show ovMask 13 = OV13 from rfl] using land_ovMask_eq_zero 13 x hx

theorem land_ov12_eq_zero {x : Nat} (hx : allDigitsLe x 3 12 = true) :
    Nat.land x OV12 = 0 := by
  simpa [show ovMask 12 = OV12 from rfl] using land_ovMask_eq_zero 12 x hx

private theorem allDigitsLe_two_add_ones :
    ∀ (d x : Nat), allDigitsLe x 2 d = true → allDigitsLe (x + onesMask d) 3 d = true
  | 0, _, _ => rfl
  | d + 1, x, hx => by
      dsimp [allDigitsLe, onesMask] at hx ⊢
      rcases Bool.and_eq_true_iff.1 hx with ⟨h0, hd⟩
      have hle : x % 16 ≤ 2 := of_decide_eq_true h0
      have hmod : (x + (1 + 16 * onesMask d)) % 16 ≤ 3 := by omega
      have hquot : (x + (1 + 16 * onesMask d)) / 16 = x / 16 + onesMask d := by omega
      rw [hquot]
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true hmod, allDigitsLe_two_add_ones d (x / 16) hd⟩

theorem land_add_ones12_ov12_eq_zero {x : Nat} (hx : allDigitsLe x 2 12 = true) :
    Nat.land (Nat.add x ONES12) OV12 = 0 :=
  land_ov12_eq_zero (by simpa [show onesMask 12 = ONES12 from rfl] using
    allDigitsLe_two_add_ones 12 x hx)

private theorem allDigitsLe_add_noCarry {b1 b2 : Nat} (hb : b1 + b2 < 16) :
    ∀ (d x y : Nat),
      allDigitsLe x b1 d = true → allDigitsLe y b2 d = true →
      allDigitsLe (x + y) (b1 + b2) d = true
  | 0, _, _, _, _ => rfl
  | d + 1, x, y, hx, hy => by
      dsimp [allDigitsLe] at hx hy ⊢
      rcases Bool.and_eq_true_iff.1 hx with ⟨hx0, hx'⟩
      rcases Bool.and_eq_true_iff.1 hy with ⟨hy0, hy'⟩
      have hx_le : x % 16 ≤ b1 := of_decide_eq_true hx0
      have hy_le : y % 16 ≤ b2 := of_decide_eq_true hy0
      have hmod : (x + y) % 16 ≤ b1 + b2 := by omega
      have hquot : (x + y) / 16 = x / 16 + y / 16 := by omega
      rw [hquot]
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true hmod,
        allDigitsLe_add_noCarry hb d (x / 16) (y / 16) hx' hy'⟩

private theorem digits_le3_of_noCarry_sum :
    ∀ (d x y s : Nat),
      x + y = s →
      allDigitsLe x 7 d = true →
      allDigitsLe y 8 d = true →
      lowDigitsEqThree d s →
      allDigitsLe x 3 d = true ∧ allDigitsLe y 3 d = true
  | 0, _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | d + 1, x, y, s, hsum, hx, hy, ⟨hs0, hs'⟩ => by
      dsimp [allDigitsLe] at hx hy ⊢
      rcases Bool.and_eq_true_iff.1 hx with ⟨hx0, hx'⟩
      rcases Bool.and_eq_true_iff.1 hy with ⟨hy0, hy'⟩
      have hx_le : x % 16 ≤ 7 := of_decide_eq_true hx0
      have hy_le : y % 16 ≤ 8 := of_decide_eq_true hy0
      have hquot_sum : x / 16 + y / 16 = s / 16 := by omega
      have hx3 : x % 16 ≤ 3 := by omega
      have hy3 : y % 16 ≤ 3 := by omega
      obtain ⟨hxd, hyd⟩ := digits_le3_of_noCarry_sum d (x / 16) (y / 16) (s / 16)
        hquot_sum hx' hy' hs'
      exact ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true hx3, hxd⟩,
        Bool.and_eq_true_iff.2 ⟨decide_eq_true hy3, hyd⟩⟩

private theorem allDigitsLe_mono {b1 b2 : Nat} (hle : b1 ≤ b2) :
    ∀ (d x : Nat), allDigitsLe x b1 d = true → allDigitsLe x b2 d = true
  | 0, _, _ => rfl
  | d + 1, x, hx => by
      dsimp [allDigitsLe] at hx ⊢
      rcases Bool.and_eq_true_iff.1 hx with ⟨hx0, hx'⟩
      have hx_le : x % 16 ≤ b1 := of_decide_eq_true hx0
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (by omega),
        allDigitsLe_mono hle d (x / 16) hx'⟩

private theorem allDigitsLe_left_of_add_le3 :
    ∀ (d x y : Nat),
      allDigitsLe x 7 d = true →
      allDigitsLe y 7 d = true →
      allDigitsLe (x + y) 3 d = true →
      allDigitsLe x 3 d = true
  | 0, _, _, _, _, _ => rfl
  | d + 1, x, y, hx, hy, hxy => by
      dsimp [allDigitsLe] at hx hy hxy ⊢
      rcases Bool.and_eq_true_iff.1 hx with ⟨hx0, hx'⟩
      rcases Bool.and_eq_true_iff.1 hy with ⟨hy0, hy'⟩
      rcases Bool.and_eq_true_iff.1 hxy with ⟨hxy0, hxy'⟩
      have hx_le : x % 16 ≤ 7 := of_decide_eq_true hx0
      have hy_le : y % 16 ≤ 7 := of_decide_eq_true hy0
      have hxy_le : (x + y) % 16 ≤ 3 := of_decide_eq_true hxy0
      have hquot : (x + y) / 16 = x / 16 + y / 16 := by omega
      rw [hquot] at hxy'
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (by omega),
        allDigitsLe_left_of_add_le3 d (x / 16) (y / 16) hx' hy' hxy'⟩

private theorem cd_c3_all3_le3_13_check :
    (List.range 22).all (fun i =>
      (List.range 286).all (fun a =>
        allDigitsLe (crossDiffPacked (canon3Set i) (all3Set a)) 3 13)) = true := by
  decide +kernel

private theorem cd_c4_c3_le3_13_check :
    (List.range 55).all (fun j =>
      (List.range 22).all (fun u =>
        allDigitsLe (crossDiffPacked (canon4Set j) (canon3Set u)) 3 13)) = true := by
  decide +kernel

private theorem cd_c3_c4_le3_13_check :
    (List.range 22).all (fun i =>
      (List.range 55).all (fun u =>
        allDigitsLe (crossDiffPacked (canon3Set i) (canon4Set u)) 3 13)) = true := by
  decide +kernel

private theorem sd_all3_le2_12_check :
    (List.range 286).all (fun a => allDigitsLe (sdAll3 a) 2 12) = true := by
  decide +kernel

private theorem sd_c3_le2_12_check :
    (List.range 22).all (fun u => allDigitsLe (sd3 u) 2 12) = true := by
  decide +kernel

private theorem sd_c4_le3_12_check :
    (List.range 55).all (fun q => allDigitsLe (sd4 q) 3 12) = true := by
  decide +kernel

private theorem cd_c3_all3_le3_13 {i a : Nat} (hi : i < 22) (ha : a < 286) :
    allDigitsLe (crossDiffPacked (canon3Set i) (all3Set a)) 3 13 = true :=
  (List.all_eq_true.1 ((List.all_eq_true.1 cd_c3_all3_le3_13_check) i (List.mem_range.2 hi)))
    a (List.mem_range.2 ha)

private theorem cd_c4_c3_le3_13 {j u : Nat} (hj : j < 55) (hu : u < 22) :
    allDigitsLe (crossDiffPacked (canon4Set j) (canon3Set u)) 3 13 = true :=
  (List.all_eq_true.1 ((List.all_eq_true.1 cd_c4_c3_le3_13_check) j (List.mem_range.2 hj)))
    u (List.mem_range.2 hu)

private theorem cd_c3_c4_le3_13 {i u : Nat} (hi : i < 22) (hu : u < 55) :
    allDigitsLe (crossDiffPacked (canon3Set i) (canon4Set u)) 3 13 = true :=
  (List.all_eq_true.1 ((List.all_eq_true.1 cd_c3_c4_le3_13_check) i (List.mem_range.2 hi)))
    u (List.mem_range.2 hu)

private theorem sd_all3_le2_12 {a : Nat} (ha : a < 286) : allDigitsLe (sdAll3 a) 2 12 = true :=
  (List.all_eq_true.1 sd_all3_le2_12_check) a (List.mem_range.2 ha)

private theorem sd_c3_le2_12 {u : Nat} (hu : u < 22) : allDigitsLe (sd3 u) 2 12 = true :=
  (List.all_eq_true.1 sd_c3_le2_12_check) u (List.mem_range.2 hu)

private theorem sd_c4_le3_12 {q : Nat} (hq : q < 55) : allDigitsLe (sd4 q) 3 12 = true :=
  (List.all_eq_true.1 sd_c4_le3_12_check) q (List.mem_range.2 hq)

end CarryFreeMasks

section ChunkCompleteness

private theorem sdAll3Fast_check :
    (List.range 286).all (fun a => sdAll3Fast a == sdAll3 a) = true := by
  decide +kernel

private theorem sdAll3Fast_eq {a : Nat} (ha : a < 286) : sdAll3Fast a = sdAll3 a :=
  eq_of_beq ((List.all_eq_true.1 sdAll3Fast_check) a (List.mem_range.2 ha))

def unpackChunkList (rem cur blob : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  match rem with
  | 0 => []
  | n + 1 =>
      (cur, unpackA blob, unpackCa blob, unpackSa blob, unpackSm blob) ::
        unpackChunkList n (Nat.add cur 1) (Nat.shiftRight blob 128)

def unpackChunksList (idx : Nat) (chunks : List (Nat × Nat)) :
    List (Nat × Nat × Nat × Nat × Nat) :=
  match chunks with
  | [] => []
  | (cnt, blob) :: rest =>
      unpackChunkList cnt idx blob ++ unpackChunksList (Nat.add idx cnt) rest

def matchCompatStream (c3i : List Nat) (sdi a rem : Nat)
    (rows : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  match rem with
  | 0 => true
  | n + 1 =>
      let sda := sdAll3Fast a
      if Nat.beq (((sdi + sda + ONES12) &&& OV12)) 0 then
        match rows with
        | [] => false
        | (idx, a', ca, sa, sm) :: tail =>
            let sh := all3Set a
            if (idx < 256) && (a' == a) && (ca == crossDiffPacked c3i sh) &&
                (sa == sda) && (sm == setSumMod13 sh) then
              matchCompatStream c3i sdi (a + 1) n tail
            else false
      else
        matchCompatStream c3i sdi (a + 1) n rows

def matchU5Stream (c4j : List Nat) (sdj u rem : Nat)
    (rows : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  match rem with
  | 0 => true
  | n + 1 =>
      let cu := canon3Set u
      let sdu := sd3 u
      if Nat.beq (((sdj + sdu) &&& OV12)) 0 then
        match rows with
        | [] => false
        | (_, u', cd, sd, sm) :: tail =>
            if (u' == u) && (cd == crossDiffPacked c4j cu) &&
                (sd == sdu) && (sm == setSumMod13 cu) then
              matchU5Stream c4j sdj (u + 1) n tail
            else false
      else
        matchU5Stream c4j sdj (u + 1) n rows

def matchU4Stream (c3i : List Nat) (sdi u rem : Nat)
    (rows : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  match rem with
  | 0 => true
  | n + 1 =>
      let cu := canon4Set u
      let sdu := sd4 u
      if Nat.beq (((sdi + sdu) &&& OV12)) 0 then
        match rows with
        | [] => false
        | (_, u', cd, sd, sm) :: tail =>
            if (u' == u) && (cd == crossDiffPacked c3i cu) &&
                (sd == sdu) && (sm == setSumMod13 cu) then
              matchU4Stream c3i sdi (u + 1) n tail
            else false
      else
        matchU4Stream c3i sdi (u + 1) n rows

private theorem cChunks_complete_check :
    (List.range 22).all (fun i =>
      matchCompatStream (canon3Set i) (sd3 i) 0 286 (unpackChunksList 0 (cChunks i))) = true := by
  decide +kernel

private theorem u5Blob_complete_check :
    (List.range 55).all (fun j3 =>
      matchU5Stream (canon4Set j3) (sd4 j3) 0 22
        (unpackChunkList (u5Cnt j3) 0 (u5Blob j3))) = true := by
  decide +kernel

private theorem u4Chunks_complete_check :
    (List.range 22).all (fun i4 =>
      matchU4Stream (canon3Set i4) (sd3 i4) 0 55
        (unpackChunksList 0 (u4Chunks i4))) = true := by
  decide +kernel

private theorem mem_of_matchCompatStream (c3i : List Nat) (sdi : Nat) {target : Nat}
    (hcond : Nat.beq (((sdi + sdAll3Fast target + ONES12) &&& OV12)) 0 = true) :
    ∀ (rem a : Nat) (rows : List (Nat × Nat × Nat × Nat × Nat)),
      a ≤ target → target < a + rem →
      matchCompatStream c3i sdi a rem rows = true →
      ∃ idx, idx < 256 ∧
        (idx, target, crossDiffPacked c3i (all3Set target),
          sdAll3Fast target, setSumMod13 (all3Set target)) ∈ rows
  | 0, a, _, hle, hlt, _ => by omega
  | n + 1, a, rows, hle, hlt, hm => by
      dsimp [matchCompatStream] at hm
      by_cases heq : a = target
      · subst heq
        rw [ite_pos' hcond] at hm
        cases rows with
        | nil => contradiction
        | cons hd tl =>
            rcases hd with ⟨idx, a', ca, sa, sm⟩
            dsimp only at hm
            by_cases hok :
                ((idx < 256) && (a' == a) && (ca == crossDiffPacked c3i (all3Set a)) &&
                  (sa == sdAll3Fast a) && (sm == setSumMod13 (all3Set a))) = true
            · rcases Bool.and_eq_true_iff.1 hok with ⟨h1234, h5⟩
              rcases Bool.and_eq_true_iff.1 h1234 with ⟨h123, h4⟩
              rcases Bool.and_eq_true_iff.1 h123 with ⟨h12, h3⟩
              rcases Bool.and_eq_true_iff.1 h12 with ⟨h1, h2⟩
              rw [eq_of_beq h2, eq_of_beq h3, eq_of_beq h4, eq_of_beq h5]
              exact ⟨idx, of_decide_eq_true h1, List.mem_cons_self⟩
            · rw [ite_neg' hok] at hm; contradiction
      · have hgt : a + 1 ≤ target := by omega
        have hlt' : target < (a + 1) + n := by omega
        by_cases hc : Nat.beq (((sdi + sdAll3Fast a + ONES12) &&& OV12)) 0 = true
        · rw [ite_pos' hc] at hm
          cases rows with
          | nil => contradiction
          | cons hd tl =>
              rcases hd with ⟨idx, a', ca, sa, sm⟩
              dsimp only at hm
              split at hm
              · obtain ⟨hit, hlt256, hmem⟩ :=
                  mem_of_matchCompatStream c3i sdi hcond n (a + 1) tl hgt hlt' hm
                exact ⟨hit, hlt256, List.mem_cons_of_mem _ hmem⟩
              · contradiction
        · rw [ite_neg' hc] at hm
          exact mem_of_matchCompatStream c3i sdi hcond n (a + 1) rows hgt hlt' hm

private theorem mem_of_matchU5Stream (c4j : List Nat) (sdj : Nat) {target : Nat}
    (hcond : Nat.beq (((sdj + sd3 target) &&& OV12)) 0 = true) :
    ∀ (rem u : Nat) (rows : List (Nat × Nat × Nat × Nat × Nat)),
      u ≤ target → target < u + rem →
      matchU5Stream c4j sdj u rem rows = true →
      ∃ idx, (idx, target, crossDiffPacked c4j (canon3Set target),
        sd3 target, setSumMod13 (canon3Set target)) ∈ rows
  | 0, u, _, hle, hlt, _ => by omega
  | n + 1, u, rows, hle, hlt, hm => by
      dsimp [matchU5Stream] at hm
      by_cases heq : u = target
      · subst heq
        rw [ite_pos' hcond] at hm
        cases rows with
        | nil => contradiction
        | cons hd tl =>
            rcases hd with ⟨idx, u', cd, sd, sm⟩
            dsimp only at hm
            by_cases hok :
                ((u' == u) && (cd == crossDiffPacked c4j (canon3Set u)) &&
                  (sd == sd3 u) && (sm == setSumMod13 (canon3Set u))) = true
            · rcases Bool.and_eq_true_iff.1 hok with ⟨h123, h4⟩
              rcases Bool.and_eq_true_iff.1 h123 with ⟨h12, h3⟩
              rcases Bool.and_eq_true_iff.1 h12 with ⟨h1, h2⟩
              rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4]
              exact ⟨idx, List.mem_cons_self⟩
            · rw [ite_neg' hok] at hm; contradiction
      · have hgt : u + 1 ≤ target := by omega
        have hlt' : target < (u + 1) + n := by omega
        by_cases hc : Nat.beq (((sdj + sd3 u) &&& OV12)) 0 = true
        · rw [ite_pos' hc] at hm
          cases rows with
          | nil => contradiction
          | cons hd tl =>
              rcases hd with ⟨idx, u', cd, sd, sm⟩
              dsimp only at hm
              split at hm
              · obtain ⟨hit, hmem⟩ :=
                  mem_of_matchU5Stream c4j sdj hcond n (u + 1) tl hgt hlt' hm
                exact ⟨hit, List.mem_cons_of_mem _ hmem⟩
              · contradiction
        · rw [ite_neg' hc] at hm
          exact mem_of_matchU5Stream c4j sdj hcond n (u + 1) rows hgt hlt' hm

private theorem mem_of_matchU4Stream (c3i : List Nat) (sdi : Nat) {target : Nat}
    (hcond : Nat.beq (((sdi + sd4 target) &&& OV12)) 0 = true) :
    ∀ (rem u : Nat) (rows : List (Nat × Nat × Nat × Nat × Nat)),
      u ≤ target → target < u + rem →
      matchU4Stream c3i sdi u rem rows = true →
      ∃ idx, (idx, target, crossDiffPacked c3i (canon4Set target),
        sd4 target, setSumMod13 (canon4Set target)) ∈ rows
  | 0, u, _, hle, hlt, _ => by omega
  | n + 1, u, rows, hle, hlt, hm => by
      dsimp [matchU4Stream] at hm
      by_cases heq : u = target
      · subst heq
        rw [ite_pos' hcond] at hm
        cases rows with
        | nil => contradiction
        | cons hd tl =>
            rcases hd with ⟨idx, u', cd, sd, sm⟩
            dsimp only at hm
            by_cases hok :
                ((u' == u) && (cd == crossDiffPacked c3i (canon4Set u)) &&
                  (sd == sd4 u) && (sm == setSumMod13 (canon4Set u))) = true
            · rcases Bool.and_eq_true_iff.1 hok with ⟨h123, h4⟩
              rcases Bool.and_eq_true_iff.1 h123 with ⟨h12, h3⟩
              rcases Bool.and_eq_true_iff.1 h12 with ⟨h1, h2⟩
              rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4]
              exact ⟨idx, List.mem_cons_self⟩
            · rw [ite_neg' hok] at hm; contradiction
      · have hgt : u + 1 ≤ target := by omega
        have hlt' : target < (u + 1) + n := by omega
        by_cases hc : Nat.beq (((sdi + sd4 u) &&& OV12)) 0 = true
        · rw [ite_pos' hc] at hm
          cases rows with
          | nil => contradiction
          | cons hd tl =>
              rcases hd with ⟨idx, u', cd, sd, sm⟩
              dsimp only at hm
              split at hm
              · obtain ⟨hit, hmem⟩ :=
                  mem_of_matchU4Stream c3i sdi hcond n (u + 1) tl hgt hlt' hm
                exact ⟨hit, List.mem_cons_of_mem _ hmem⟩
              · contradiction
        · rw [ite_neg' hc] at hm
          exact mem_of_matchU4Stream c3i sdi hcond n (u + 1) rows hgt hlt' hm

private theorem mem_cChunks {i a : Nat} (hi : i < 22) (ha : a < 286)
    (hsd : allDigitsLe (sd3 i + sdAll3 a) 2 12 = true) :
    ∃ idx, idx < 256 ∧
      (idx, a, crossDiffPacked (canon3Set i) (all3Set a),
        sdAll3 a, setSumMod13 (all3Set a)) ∈ unpackChunksList 0 (cChunks i) := by
  have hm := (List.all_eq_true.1 cChunks_complete_check) i (List.mem_range.2 hi)
  have hfast : sdAll3Fast a = sdAll3 a := sdAll3Fast_eq ha
  have hcond : Nat.beq (((sd3 i + sdAll3Fast a + ONES12) &&& OV12)) 0 = true := by
    rw [hfast]
    exact nat_beq_true (land_add_ones12_ov12_eq_zero hsd)
  obtain ⟨idx, hlt, hmem⟩ :=
    mem_of_matchCompatStream (canon3Set i) (sd3 i) hcond 286 0 _ (Nat.zero_le a) (by omega) hm
  rw [hfast] at hmem
  exact ⟨idx, hlt, hmem⟩

private theorem mem_u5Blob {j3 u5 : Nat} (hj3 : j3 < 55) (hu5 : u5 < 22)
    (hsd : allDigitsLe (sd4 j3 + sd3 u5) 3 12 = true) :
    ∃ idx, (idx, u5, crossDiffPacked (canon4Set j3) (canon3Set u5),
      sd3 u5, setSumMod13 (canon3Set u5)) ∈ unpackChunkList (u5Cnt j3) 0 (u5Blob j3) := by
  have hm := (List.all_eq_true.1 u5Blob_complete_check) j3 (List.mem_range.2 hj3)
  have hcond : Nat.beq (((sd4 j3 + sd3 u5) &&& OV12)) 0 = true :=
    nat_beq_true (land_ov12_eq_zero hsd)
  exact mem_of_matchU5Stream (canon4Set j3) (sd4 j3) hcond 22 0 _ (Nat.zero_le u5) (by omega) hm

private theorem mem_u4Chunks {i4 u4 : Nat} (hi4 : i4 < 22) (hu4 : u4 < 55)
    (hsd : allDigitsLe (sd3 i4 + sd4 u4) 3 12 = true) :
    ∃ idx, (idx, u4, crossDiffPacked (canon3Set i4) (canon4Set u4),
      sd4 u4, setSumMod13 (canon4Set u4)) ∈ unpackChunksList 0 (u4Chunks i4) := by
  have hm := (List.all_eq_true.1 u4Chunks_complete_check) i4 (List.mem_range.2 hi4)
  have hcond : Nat.beq (((sd3 i4 + sd4 u4) &&& OV12)) 0 = true :=
    nat_beq_true (land_ov12_eq_zero hsd)
  exact mem_of_matchU4Stream (canon3Set i4) (sd3 i4) hcond 55 0 _ (Nat.zero_le u4) (by omega) hm

private theorem scanChunk_of_mem_unpack {hit a ca sa sm : Nat} :
    ∀ (rem cur blob : Nat)
      (f : Nat → Nat → Nat → Nat → Bool)
      (g : Nat → Nat → Nat → Nat → Bool)
      (hfull : Nat → Nat → Nat → Nat → Nat → Bool),
      (hit, a, ca, sa, sm) ∈ unpackChunkList rem cur blob →
      (scanChunk rem blob f = true → f a ca sa sm = true) ∧
      (scanChunkIdx rem cur blob g = true → g hit ca sa sm = true) ∧
      (scanChunkFullIdx rem cur blob hfull = true → hfull hit a ca sa sm = true)
  | 0, _, _, _, _, _, hm => False.elim (List.not_mem_nil hm)
  | n + 1, cur, blob, f, g, hfull, hm => by
      dsimp [unpackChunkList] at hm
      rcases List.mem_cons.1 hm with heq | htail
      · cases heq
        refine ⟨?_, ?_, ?_⟩
        · intro hs; dsimp [scanChunk] at hs
          cases hv : f (unpackA blob) (unpackCa blob) (unpackSa blob) (unpackSm blob) with
          | false => rw [hv] at hs; contradiction
          | true => rfl
        · intro hs; dsimp [scanChunkIdx] at hs
          cases hv : g hit (unpackCa blob) (unpackSa blob) (unpackSm blob) with
          | false => rw [hv] at hs; contradiction
          | true => rfl
        · intro hs; dsimp [scanChunkFullIdx] at hs
          cases hv : hfull hit (unpackA blob) (unpackCa blob) (unpackSa blob) (unpackSm blob) with
          | false => rw [hv] at hs; contradiction
          | true => rfl
      · obtain ⟨ih1, ih2, ih3⟩ := scanChunk_of_mem_unpack n (Nat.add cur 1)
          (Nat.shiftRight blob 128) f g hfull htail
        refine ⟨?_, ?_, ?_⟩
        · intro hs; dsimp [scanChunk] at hs
          cases hv : f (unpackA blob) (unpackCa blob) (unpackSa blob) (unpackSm blob) with
          | false => rw [hv] at hs; contradiction
          | true => rw [hv] at hs; exact ih1 hs
        · intro hs; dsimp [scanChunkIdx] at hs
          cases hv : g cur (unpackCa blob) (unpackSa blob) (unpackSm blob) with
          | false => rw [hv] at hs; contradiction
          | true => rw [hv] at hs; exact ih2 hs
        · intro hs; dsimp [scanChunkFullIdx] at hs
          cases hv : hfull cur (unpackA blob) (unpackCa blob) (unpackSa blob) (unpackSm blob) with
          | false => rw [hv] at hs; contradiction
          | true => rw [hv] at hs; exact ih3 hs

private theorem scanChunks_of_mem_unpack {hit a ca sa sm : Nat} :
    ∀ (idx : Nat) (chunks : List (Nat × Nat))
      (f : Nat → Nat → Nat → Nat → Bool)
      (g : Nat → Nat → Nat → Nat → Bool)
      (hfull : Nat → Nat → Nat → Nat → Nat → Bool),
      (hit, a, ca, sa, sm) ∈ unpackChunksList idx chunks →
      (scanChunks chunks f = true → f a ca sa sm = true) ∧
      (scanChunksIdx idx chunks g = true → g hit ca sa sm = true) ∧
      (scanChunksFullIdx idx chunks hfull = true → hfull hit a ca sa sm = true)
  | _, [], _, _, _, hm => False.elim (List.not_mem_nil hm)
  | idx, (cnt, blob) :: rest, f, g, hfull, hm => by
      dsimp [unpackChunksList] at hm
      rcases List.mem_append.1 hm with hfront | hback
      · obtain ⟨c1, c2, c3⟩ := scanChunk_of_mem_unpack cnt idx blob f g hfull hfront
        refine ⟨?_, ?_, ?_⟩
        · intro hs; dsimp [scanChunks] at hs
          cases hc : scanChunk cnt blob f with
          | false => rw [hc] at hs; contradiction
          | true => exact c1 hc
        · intro hs; dsimp [scanChunksIdx] at hs
          cases hc : scanChunkIdx cnt idx blob g with
          | false => rw [hc] at hs; contradiction
          | true => exact c2 hc
        · intro hs; dsimp [scanChunksFullIdx] at hs
          cases hc : scanChunkFullIdx cnt idx blob hfull with
          | false => rw [hc] at hs; contradiction
          | true => exact c3 hc
      · obtain ⟨ih1, ih2, ih3⟩ := scanChunks_of_mem_unpack (Nat.add idx cnt)
          rest f g hfull hback
        refine ⟨?_, ?_, ?_⟩
        · intro hs; dsimp [scanChunks] at hs
          cases hc : scanChunk cnt blob f with
          | false => rw [hc] at hs; contradiction
          | true => rw [hc] at hs; exact ih1 hs
        · intro hs; dsimp [scanChunksIdx] at hs
          cases hc : scanChunkIdx cnt idx blob g with
          | false => rw [hc] at hs; contradiction
          | true => rw [hc] at hs; exact ih2 hs
        · intro hs; dsimp [scanChunksFullIdx] at hs
          cases hc : scanChunkFullIdx cnt idx blob hfull with
          | false => rw [hc] at hs; contradiction
          | true => rw [hc] at hs; exact ih3 hs

private theorem verifyTableAll_eq_scanChunksIdx (T : PairTable) :
    ∀ (idx : Nat) (chunks : List (Nat × Nat)),
      verifyTableAll T idx chunks =
        scanChunksIdx idx chunks (fun idx1 ca1 sa1 sm1 =>
          scanChunksIdx 0 (cChunks T.p2) (fun idx2 ca2 sa2 sm2 =>
            verifyTableEntry T idx1 ca1 sa1 sm1 idx2 ca2 sa2 sm2))
  | _, [] => rfl
  | idx, (cnt, blob) :: rest => by
      dsimp [verifyTableAll, verifyTableChunk, scanChunksIdx]
      cases scanChunkIdx cnt idx blob (fun idx1 ca1 sa1 sm1 =>
        scanChunksIdx 0 (cChunks T.p2) (fun idx2 ca2 sa2 sm2 =>
          verifyTableEntry T idx1 ca1 sa1 sm1 idx2 ca2 sa2 sm2)) with
      | false => rfl
      | true => exact verifyTableAll_eq_scanChunksIdx T (Nat.add idx cnt) rest

private theorem mem_of_hasPackedHit {target : Nat} :
    ∀ (xs : List Nat), hasPackedHit target xs = true → target ∈ xs
  | [], h => by simp [hasPackedHit] at h
  | x :: xs, h => by
      dsimp [hasPackedHit] at h
      cases hb : Nat.beq x target with
      | true =>
          have heq : x = target := Nat.eq_of_beq_eq_true hb
          subst heq
          exact List.mem_cons_self
      | false =>
          rw [hb] at h
          exact List.mem_cons_of_mem x (mem_of_hasPackedHit xs h)

private theorem hasPackedHit_of_allListHit {a0 a1 a2 u q : Nat} {allow : List Nat} :
    ∀ (qs : List Nat),
      allListHit a0 a1 a2 u allow qs = true →
      q ∈ qs →
      pack5 a0 a1 a2 u q ∈ allow
  | [], _, hm => False.elim (List.not_mem_nil hm)
  | x :: xs, hall, hm => by
      dsimp [allListHit] at hall
      cases hh : hasPackedHit (pack5 a0 a1 a2 u x) allow with
      | false => rw [hh] at hall; contradiction
      | true =>
          rw [hh] at hall
          rcases List.mem_cons.1 hm with rfl | hrest
          · exact mem_of_hasPackedHit allow hh
          · exact hasPackedHit_of_allListHit xs hall hrest

end ChunkCompleteness

section TopHalfAndOrbitSoundness

private theorem mem_matchSd3 {v target : Nat} (hv : v < 22) (heq : sd3 v = target) :
    v ∈ matchSd3 target := by
  unfold matchSd3
  refine BTree.mem_collectLists _ _ u22Range (mem_u22Range hv) ?_
  rw [ite_pos' (beq_iff_eq.2 heq)]
  exact List.mem_singleton.2 rfl

private theorem mem_matchSd4 {q target : Nat} (hq : q < 55) (heq : sd4 q = target) :
    q ∈ matchSd4 target := by
  unfold matchSd4
  refine BTree.mem_collectLists _ _ q55Range (mem_q55Range hq) ?_
  rw [ite_pos' (beq_iff_eq.2 heq)]
  exact List.mem_singleton.2 rfl

/-- Full set of packed cyclic-difference and modular-sum constraints satisfied by a normalized
`6 × 6` `ZMod 13` orbit matrix with Row `3` equal to `(i0, p1, p2, j3, i4)`. -/
structure OrbitCompletion where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  b01 : Nat
  b11 : Nat
  b21 : Nat
  b02 : Nat
  b12 : Nat
  b22 : Nat
  b03 : Nat
  b04 : Nat
  a40 : Nat
  a41 : Nat
  a42 : Nat
  u4 : Nat
  v4 : Nat
  a50 : Nat
  a51 : Nat
  a52 : Nat
  u5 : Nat
  q55 : Nat
  t55 : Nat

structure ValidOrbitCompletion (i0 p1 p2 j3 i4 : Nat) (c : OrbitCompletion) : Prop where
  hi0 : i0 < 22
  hp1 : p1 < 22
  hp2 : p2 < 22
  hj3 : j3 < 55
  hi4 : i4 < 22
  hr0 : 1 ≤ c.r0 ∧ c.r0 < 13
  hr1 : 1 ≤ c.r1 ∧ c.r1 < 13
  hr2 : 1 ≤ c.r2 ∧ c.r2 < 13
  hb01 : c.b01 < 78
  hb11 : c.b11 < 78
  hb21 : c.b21 < 78
  hb02 : c.b02 < 78
  hb12 : c.b12 < 78
  hb22 : c.b22 < 78
  hb03 : c.b03 < 286
  hb04 : c.b04 < 286
  ha40 : c.a40 < 286
  ha41 : c.a41 < 286
  ha42 : c.a42 < 286
  hu4 : c.u4 < 55
  hv4 : c.v4 < 22
  ha50 : c.a50 < 286
  ha51 : c.a51 < 286
  ha52 : c.a52 < 286
  hu5 : c.u5 < 22
  hq55 : c.q55 < 55
  ht55 : c.t55 < 13
  -- Row 5 constraints
  r5_csl0 : allDigitsLe (sd3 i0 + sdAll3 c.a50) 2 12 = true
  r5_csl1 : allDigitsLe (sd3 p1 + sdAll3 c.a51) 2 12 = true
  r5_csl2 : allDigitsLe (sd3 p2 + sdAll3 c.a52) 2 12 = true
  r5_csr3 : allDigitsLe (sd4 j3 + sd3 c.u5) 3 12 = true
  r5_cross35 :
    (crossDiffPacked (canon3Set i0) (all3Set c.a50) +
      crossDiffPacked (canon4Set j3) (canon3Set c.u5)) +
    (crossDiffPacked (canon3Set p1) (all3Set c.a51) +
      crossDiffPacked (canon3Set p2) (all3Set c.a52)) = ALL3_13
  r5_mod13 :
    (setSumMod13 (all3Set c.a51) + setSumMod13 (all3Set c.a52)) % 13 =
      ((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
        setSumMod13 (canon3Set p2) + setSumMod13 (canon4Set j3) +
        3 * setSumMod13 (canon3Set c.u5)) % 13 + 13 -
        setSumMod13 (all3Set c.a50)) % 13
  r5_self : sdAll3 c.a50 + (sdAll3 c.a51 + sdAll3 c.a52) + sd3 c.u5 + sd4 c.q55 = ALL3_12
  -- Row 4 constraints
  r4_csl0 : allDigitsLe (sd3 i0 + sdAll3 c.a40) 2 12 = true
  r4_csl1 : allDigitsLe (sd3 p1 + sdAll3 c.a41) 2 12 = true
  r4_csl2 : allDigitsLe (sd3 p2 + sdAll3 c.a42) 2 12 = true
  r4_csr4 : allDigitsLe (sd3 i4 + sd4 c.u4) 3 12 = true
  r4_cross34 :
    (crossDiffPacked (canon3Set i0) (all3Set c.a40) +
      crossDiffPacked (canon3Set i4) (canon4Set c.u4)) +
    (crossDiffPacked (canon3Set p1) (all3Set c.a41) +
      crossDiffPacked (canon3Set p2) (all3Set c.a42)) = ALL3_13
  r4_mod13 :
    (setSumMod13 (all3Set c.a41) + setSumMod13 (all3Set c.a42)) % 13 =
      ((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set p1) +
        setSumMod13 (canon3Set p2) + 10 * setSumMod13 (canon3Set i4) + 13 -
        setSumMod13 (canon4Set c.u4)) % 13 + 13 -
        setSumMod13 (all3Set c.a40)) % 13
  r4_self : sdAll3 c.a40 + (sdAll3 c.a41 + sdAll3 c.a42) + sd4 c.u4 + sd3 c.v4 = ALL3_12
  -- Joint Row 4 + Row 5 constraints
  r45_csl0 : allDigitsLe (sd3 i0 + sdAll3 c.a40 + sdAll3 c.a50) 2 12 = true
  r45_csl1 : allDigitsLe (sd3 p1 + sdAll3 c.a41 + sdAll3 c.a51) 2 12 = true
  r45_csl2 : allDigitsLe (sd3 p2 + sdAll3 c.a42 + sdAll3 c.a52) 2 12 = true
  r45_csr5 : allDigitsLe (sd3 c.v4 + sd4 c.q55) 3 12 = true
  r45_cross45_part :
    allDigitsLe (crossDiffPacked (all3Set c.a40) (all3Set c.a50) +
      crossDiffPacked (all3Set c.a41) (all3Set c.a51) +
      crossDiffPacked (all3Set c.a42) (all3Set c.a52)) 3 13 = true
  r45_cross45 :
    crossDiffPacked (all3Set c.a40) (all3Set c.a50) +
      crossDiffPacked (all3Set c.a41) (all3Set c.a51) +
      crossDiffPacked (all3Set c.a42) (all3Set c.a52) +
      crossDiffPacked (canon3Set c.v4) (shiftSet (canon4Set c.q55) c.t55) = ALL3_13
  -- Top-left 3x3 2-set block A constraints (with prefix partial bounds)
  c0_p0 : allDigitsLe (selfDiffPacked [0, c.r0] + (sd3 i0 + sdAll3 c.a40 + sdAll3 c.a50)) 2 12 = true
  c0_p1 : allDigitsLe (selfDiffPacked [0, c.r0] + selfDiffPacked [0, c.r1] +
    (sd3 i0 + sdAll3 c.a40 + sdAll3 c.a50)) 2 12 = true
  c0_eq : selfDiffPacked [0, c.r0] + selfDiffPacked [0, c.r1] + selfDiffPacked [0, c.r2] +
    (sd3 i0 + sdAll3 c.a40 + sdAll3 c.a50) = ALL2_12
  c1_sd_p0 : allDigitsLe (sdAll2 c.b01 + (sd3 p1 + sdAll3 c.a41 + sdAll3 c.a51)) 2 12 = true
  c1_sd_p1 : allDigitsLe (sdAll2 c.b01 + sdAll2 c.b11 +
    (sd3 p1 + sdAll3 c.a41 + sdAll3 c.a51)) 2 12 = true
  c1_sd_eq : sdAll2 c.b01 + sdAll2 c.b11 + sdAll2 c.b21 +
    (sd3 p1 + sdAll3 c.a41 + sdAll3 c.a51) = ALL2_12
  c01_cd_p0 : allDigitsLe (crossDiffPacked [0, c.r0] (all2Set c.b01) +
    (crossDiffPacked (canon3Set i0) (canon3Set p1) +
      crossDiffPacked (all3Set c.a40) (all3Set c.a41) +
      crossDiffPacked (all3Set c.a50) (all3Set c.a51))) 3 13 = true
  c01_cd_p1 : allDigitsLe (crossDiffPacked [0, c.r0] (all2Set c.b01) +
    crossDiffPacked [0, c.r1] (all2Set c.b11) +
    (crossDiffPacked (canon3Set i0) (canon3Set p1) +
      crossDiffPacked (all3Set c.a40) (all3Set c.a41) +
      crossDiffPacked (all3Set c.a50) (all3Set c.a51))) 3 13 = true
  c01_cd_eq : crossDiffPacked [0, c.r0] (all2Set c.b01) +
    crossDiffPacked [0, c.r1] (all2Set c.b11) +
    crossDiffPacked [0, c.r2] (all2Set c.b21) +
    (crossDiffPacked (canon3Set i0) (canon3Set p1) +
      crossDiffPacked (all3Set c.a40) (all3Set c.a41) +
      crossDiffPacked (all3Set c.a50) (all3Set c.a51)) = ALL3_13
  c2_sd_p0 : allDigitsLe (sdAll2 c.b02 + (sd3 p2 + sdAll3 c.a42 + sdAll3 c.a52)) 2 12 = true
  c2_sd_p1 : allDigitsLe (sdAll2 c.b02 + sdAll2 c.b12 +
    (sd3 p2 + sdAll3 c.a42 + sdAll3 c.a52)) 2 12 = true
  c2_sd_eq : sdAll2 c.b02 + sdAll2 c.b12 + sdAll2 c.b22 +
    (sd3 p2 + sdAll3 c.a42 + sdAll3 c.a52) = ALL2_12
  c02_cd_p0 : allDigitsLe (crossDiffPacked [0, c.r0] (all2Set c.b02) +
    (crossDiffPacked (canon3Set i0) (canon3Set p2) +
      crossDiffPacked (all3Set c.a40) (all3Set c.a42) +
      crossDiffPacked (all3Set c.a50) (all3Set c.a52))) 3 13 = true
  c02_cd_p1 : allDigitsLe (crossDiffPacked [0, c.r0] (all2Set c.b02) +
    crossDiffPacked [0, c.r1] (all2Set c.b12) +
    (crossDiffPacked (canon3Set i0) (canon3Set p2) +
      crossDiffPacked (all3Set c.a40) (all3Set c.a42) +
      crossDiffPacked (all3Set c.a50) (all3Set c.a52))) 3 13 = true
  c02_cd_eq : crossDiffPacked [0, c.r0] (all2Set c.b02) +
    crossDiffPacked [0, c.r1] (all2Set c.b12) +
    crossDiffPacked [0, c.r2] (all2Set c.b22) +
    (crossDiffPacked (canon3Set i0) (canon3Set p2) +
      crossDiffPacked (all3Set c.a40) (all3Set c.a42) +
      crossDiffPacked (all3Set c.a50) (all3Set c.a52)) = ALL3_13
  c12_cd_eq : crossDiffPacked (all2Set c.b01) (all2Set c.b02) +
    crossDiffPacked (all2Set c.b11) (all2Set c.b12) +
    crossDiffPacked (all2Set c.b21) (all2Set c.b22) +
    (crossDiffPacked (canon3Set p1) (canon3Set p2) +
      crossDiffPacked (all3Set c.a41) (all3Set c.a42) +
      crossDiffPacked (all3Set c.a51) (all3Set c.a52)) = ALL3_13
  -- Row 0 (B03, B04) constraints
  r0_sd_b3 : allDigitsLe ((selfDiffPacked [0, c.r0] + sdAll2 c.b01 + sdAll2 c.b02) +
    sdAll3 c.b03) 2 12 = true
  r0_sd_b4 : allDigitsLe ((selfDiffPacked [0, c.r0] + sdAll2 c.b01 + sdAll2 c.b02) +
    sdAll3 c.b04) 2 12 = true
  r0_sd_b34 : allDigitsLe ((selfDiffPacked [0, c.r0] + sdAll2 c.b01 + sdAll2 c.b02) +
    sdAll3 c.b03 + sdAll3 c.b04) 2 12 = true
  r0_csr3 : allDigitsLe (sdAll3 c.b03 + (sd4 j3 + sd3 c.u5)) 3 12 = true
  r0_csr4 : allDigitsLe (sdAll3 c.b04 + (sd3 i4 + sd4 c.u4)) 3 12 = true
  r03_cd_b3 : allDigitsLe ((crossDiffPacked [0, c.r0] (canon3Set i0) +
    crossDiffPacked (all2Set c.b01) (canon3Set p1) +
    crossDiffPacked (all2Set c.b02) (canon3Set p2)) +
    crossDiffPacked (all3Set c.b03) (canon4Set j3)) 3 13 = true
  r03_cd_b4 : allDigitsLe ((crossDiffPacked [0, c.r0] (canon3Set i0) +
    crossDiffPacked (all2Set c.b01) (canon3Set p1) +
    crossDiffPacked (all2Set c.b02) (canon3Set p2)) +
    crossDiffPacked (all3Set c.b04) (canon3Set i4)) 3 13 = true
  r03_cd_eq : (crossDiffPacked [0, c.r0] (canon3Set i0) +
    crossDiffPacked (all2Set c.b01) (canon3Set p1) +
    crossDiffPacked (all2Set c.b02) (canon3Set p2)) +
    crossDiffPacked (all3Set c.b03) (canon4Set j3) +
    crossDiffPacked (all3Set c.b04) (canon3Set i4) = ALL3_13

def matchTwoSetStream (r b rem : Nat)
    (rows : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  if r < 13 then
    match rem with
    | 0 => true
    | n + 1 =>
        match rows with
        | [] => false
        | (_, b', cd, sd, _) :: tail =>
            if (b' == b) && (cd == crossDiffPacked [0, r] (all2Set b)) &&
                (sd == sdAll2 b) then
              matchTwoSetStream r (b + 1) n tail
            else false
  else false

private theorem twoSetChunks_complete_check :
    (List.range 13).all (fun r =>
      matchTwoSetStream r 0 78 (unpackChunksList 0 (twoSetChunks r))) = true := by
  decide +kernel

private theorem mem_of_matchTwoSetStream (r : Nat) (hr : r < 13) {target : Nat} :
    ∀ (rem b : Nat) (rows : List (Nat × Nat × Nat × Nat × Nat)),
      b ≤ target → target < b + rem →
      matchTwoSetStream r b rem rows = true →
      ∃ idx sm, (idx, target, crossDiffPacked [0, r] (all2Set target),
        sdAll2 target, sm) ∈ rows
  | 0, b, _, hle, hlt, _ => by omega
  | n + 1, b, rows, hle, hlt, hm => by
      unfold matchTwoSetStream at hm
      rw [ite_pos' hr] at hm
      dsimp only at hm
      cases rows with
      | nil => contradiction
      | cons hd tl =>
          rcases hd with ⟨idx, b', cd, sd, sm⟩
          dsimp only at hm
          by_cases hok :
              ((b' == b) && (cd == crossDiffPacked [0, r] (all2Set b)) &&
                (sd == sdAll2 b)) = true
          · rw [ite_pos' hok] at hm
            by_cases heq : b = target
            · subst heq
              rcases Bool.and_eq_true_iff.1 hok with ⟨h12, h3⟩
              rcases Bool.and_eq_true_iff.1 h12 with ⟨h1, h2⟩
              rw [eq_of_beq h1, eq_of_beq h2, eq_of_beq h3]
              exact ⟨idx, sm, List.mem_cons_self⟩
            · obtain ⟨hit, sm', hmem⟩ :=
                mem_of_matchTwoSetStream r hr (target := target) n (b + 1) tl (by omega) (by omega) hm
              exact ⟨hit, sm', List.mem_cons_of_mem _ hmem⟩
          · rw [ite_neg' hok] at hm; contradiction

private theorem mem_twoSetChunks {r b : Nat} (_hr1 : 1 ≤ r) (hr2 : r < 13) (hb : b < 78) :
    ∃ idx sm, (idx, b, crossDiffPacked [0, r] (all2Set b),
      sdAll2 b, sm) ∈ unpackChunksList 0 (twoSetChunks r) := by
  have hc := (List.all_eq_true.1 twoSetChunks_complete_check) r (List.mem_range.2 hr2)
  exact mem_of_matchTwoSetStream r hr2 78 0 _ (Nat.zero_le b) (by omega) hc

private theorem scan2SetCol_of_mem {ch0 ch1c ch2c : List (Nat × Nat)}
    {cdb0 sdb0 cdb1 sdb1 cdb2 sdb2 sdBase cdBase b0 b1 b2 idx0 sm0 idx1 sm1 idx2 sm2 : Nat}
    {k : Nat → Nat → Nat → Bool}
    (hm0 : (idx0, b0, cdb0, sdb0, sm0) ∈ unpackChunksList 0 ch0)
    (hm1 : (idx1, b1, cdb1, sdb1, sm1) ∈ unpackChunksList 0 ch1c)
    (hm2 : (idx2, b2, cdb2, sdb2, sm2) ∈ unpackChunksList 0 ch2c)
    (hs0 : (Nat.beq (Nat.land (Nat.add (sdb0 + sdBase) ONES12) OV12) 0 &&
      Nat.beq (Nat.land (cdb0 + cdBase) OV13) 0) = true)
    (hs1 : (Nat.beq (Nat.land (Nat.add (sdb0 + sdb1 + sdBase) ONES12) OV12) 0 &&
      Nat.beq (Nat.land (cdb0 + cdb1 + cdBase) OV13) 0) = true)
    (hs2 : ((sdb0 + sdb1 + sdb2 + sdBase == ALL2_12) &&
      (cdb0 + cdb1 + cdb2 + cdBase == ALL3_13)) = true)
    (hscan : scan2SetCol ch0 ch1c ch2c sdBase cdBase k = true) :
    k b0 b1 b2 = true := by
  unfold scan2SetCol at hscan
  have s1 := (scanChunks_of_mem_unpack 0 ch0 _
    (fun _ _ _ _ => true) (fun _ _ _ _ _ => true) hm0).1 hscan
  rw [ite_pos' hs0] at s1
  have s2 := (scanChunks_of_mem_unpack 0 ch1c _
    (fun _ _ _ _ => true) (fun _ _ _ _ _ => true) hm1).1 s1
  rw [ite_pos' hs1] at s2
  have s3 := (scanChunks_of_mem_unpack 0 ch2c _
    (fun _ _ _ _ => true) (fun _ _ _ _ _ => true) hm2).1 s2
  rw [ite_pos' hs2] at s3
  exact s3

private theorem scan2SetCol_hit {r0 r1 r2 sdBase cdBase b0 b1 b2 : Nat}
    {k : Nat → Nat → Nat → Bool}
    (hr0 : 1 ≤ r0 ∧ r0 < 13) (hr1 : 1 ≤ r1 ∧ r1 < 13) (hr2 : 1 ≤ r2 ∧ r2 < 13)
    (hb0 : b0 < 78) (hb1 : b1 < 78) (hb2 : b2 < 78)
    (hs0 : allDigitsLe (sdAll2 b0 + sdBase) 2 12 = true)
    (hc0 : allDigitsLe (crossDiffPacked [0, r0] (all2Set b0) + cdBase) 3 13 = true)
    (hs1 : allDigitsLe (sdAll2 b0 + sdAll2 b1 + sdBase) 2 12 = true)
    (hc1 : allDigitsLe (crossDiffPacked [0, r0] (all2Set b0) +
      crossDiffPacked [0, r1] (all2Set b1) + cdBase) 3 13 = true)
    (hs2 : sdAll2 b0 + sdAll2 b1 + sdAll2 b2 + sdBase = ALL2_12)
    (hc2 : crossDiffPacked [0, r0] (all2Set b0) + crossDiffPacked [0, r1] (all2Set b1) +
      crossDiffPacked [0, r2] (all2Set b2) + cdBase = ALL3_13)
    (hscan : scan2SetCol (twoSetChunks r0) (twoSetChunks r1) (twoSetChunks r2)
      sdBase cdBase k = true) :
    k b0 b1 b2 = true := by
  obtain ⟨_, _, hm0⟩ := mem_twoSetChunks hr0.1 hr0.2 hb0
  obtain ⟨_, _, hm1⟩ := mem_twoSetChunks hr1.1 hr1.2 hb1
  obtain ⟨_, _, hm2⟩ := mem_twoSetChunks hr2.1 hr2.2 hb2
  exact scan2SetCol_of_mem hm0 hm1 hm2
    (Bool.and_eq_true_iff.2 ⟨nat_beq_true (land_add_ones12_ov12_eq_zero hs0),
      nat_beq_true (land_ov13_eq_zero hc0)⟩)
    (Bool.and_eq_true_iff.2 ⟨nat_beq_true (land_add_ones12_ov12_eq_zero hs1),
      nat_beq_true (land_ov13_eq_zero hc1)⟩)
    (Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 hs2, beq_iff_eq.2 hc2⟩)
    hscan

private theorem refuteTopHalf_sound {i0 p1 p2 j3 i4 : Nat} {c : OrbitCompletion}
    (href : refuteTopHalf i0 p1 p2 j3 i4 c.a40 c.a41 c.a42 c.u4 c.a50 c.a51 c.a52 c.u5 = true)
    (hc : ValidOrbitCompletion i0 p1 p2 j3 i4 c) : False := by
  unfold refuteTopHalf at href
  have h1 := (BTree.allTrue_iff _ r12Range).1 href c.r0 (mem_r12Range hc.hr0.1 hc.hr0.2)
  have hc0_p0 : allDigitsLe (selfDiffPacked [0, c.r0] +
      (selfDiffPacked (canon3Set i0) + selfDiffPacked (all3Set c.a40) +
        selfDiffPacked (all3Set c.a50))) 2 12 = true := hc.c0_p0
  have hc0_p1 : allDigitsLe (selfDiffPacked [0, c.r0] + selfDiffPacked [0, c.r1] +
      (selfDiffPacked (canon3Set i0) + selfDiffPacked (all3Set c.a40) +
        selfDiffPacked (all3Set c.a50))) 2 12 = true := hc.c0_p1
  have hc0_eq : selfDiffPacked [0, c.r0] + selfDiffPacked [0, c.r1] + selfDiffPacked [0, c.r2] +
      (selfDiffPacked (canon3Set i0) + selfDiffPacked (all3Set c.a40) +
        selfDiffPacked (all3Set c.a50)) = ALL2_12 := hc.c0_eq
  rw [ite_pos' hc0_p0] at h1
  have h2 := (BTree.allTrue_iff _ r12Range).1 h1 c.r1 (mem_r12Range hc.hr1.1 hc.hr1.2)
  rw [ite_pos' hc0_p1] at h2
  have h3 := (BTree.allTrue_iff _ r12Range).1 h2 c.r2 (mem_r12Range hc.hr2.1 hc.hr2.2)
  rw [ite_pos' (beq_iff_eq.2 hc0_eq)] at h3
  have h4 := scan2SetCol_hit hc.hr0 hc.hr1 hc.hr2 hc.hb01 hc.hb11 hc.hb21
    hc.c1_sd_p0 hc.c01_cd_p0 hc.c1_sd_p1 hc.c01_cd_p1 hc.c1_sd_eq hc.c01_cd_eq h3
  have h5 := scan2SetCol_hit hc.hr0 hc.hr1 hc.hr2 hc.hb02 hc.hb12 hc.hb22
    hc.c2_sd_p0 hc.c02_cd_p0 hc.c2_sd_p1 hc.c02_cd_p1 hc.c2_sd_eq hc.c02_cd_eq h4
  rw [ite_pos' (beq_iff_eq.2 hc.c12_cd_eq)] at h5
  have hb3_mem : c.b03 ∈ all3Range.collectLists forceNat (fun b3 =>
      let sb3 := all3Set b3
      let sdb3 := selfDiffPacked sb3
      let cdb3 := crossDiffPacked sb3 (canon4Set j3)
      if allDigitsLe ((selfDiffPacked [0, c.r0] + sdAll2 c.b01 + sdAll2 c.b02) + sdb3) 2 12 &&
          allDigitsLe (sdb3 + (sd4 j3 + sd3 c.u5)) 3 12 &&
          allDigitsLe ((crossDiffPacked [0, c.r0] (canon3Set i0) +
            crossDiffPacked (all2Set c.b01) (canon3Set p1) +
            crossDiffPacked (all2Set c.b02) (canon3Set p2)) + cdb3) 3 13 then [b3] else []) := by
    refine BTree.mem_collectLists _ _ all3Range (mem_all3Range hc.hb03) ?_
    have hcond :
        (allDigitsLe ((selfDiffPacked [0, c.r0] + sdAll2 c.b01 + sdAll2 c.b02) +
            sdAll3 c.b03) 2 12 &&
          allDigitsLe (sdAll3 c.b03 + (sd4 j3 + sd3 c.u5)) 3 12 &&
          allDigitsLe ((crossDiffPacked [0, c.r0] (canon3Set i0) +
            crossDiffPacked (all2Set c.b01) (canon3Set p1) +
            crossDiffPacked (all2Set c.b02) (canon3Set p2)) +
            crossDiffPacked (all3Set c.b03) (canon4Set j3)) 3 13) = true := by
      rw [hc.r0_sd_b3, hc.r0_csr3, hc.r03_cd_b3]; rfl
    dsimp only [sdAll3] at hcond
    rw [ite_pos' hcond]
    exact List.mem_singleton.2 rfl
  have hb4_mem : c.b04 ∈ all3Range.collectLists forceNat (fun b4 =>
      let sb4 := all3Set b4
      let sdb4 := selfDiffPacked sb4
      let cdb4 := crossDiffPacked sb4 (canon3Set i4)
      if allDigitsLe ((selfDiffPacked [0, c.r0] + sdAll2 c.b01 + sdAll2 c.b02) + sdb4) 2 12 &&
          allDigitsLe (sdb4 + (sd3 i4 + sd4 c.u4)) 3 12 &&
          allDigitsLe ((crossDiffPacked [0, c.r0] (canon3Set i0) +
            crossDiffPacked (all2Set c.b01) (canon3Set p1) +
            crossDiffPacked (all2Set c.b02) (canon3Set p2)) + cdb4) 3 13 then [b4] else []) := by
    refine BTree.mem_collectLists _ _ all3Range (mem_all3Range hc.hb04) ?_
    have hcond :
        (allDigitsLe ((selfDiffPacked [0, c.r0] + sdAll2 c.b01 + sdAll2 c.b02) +
            sdAll3 c.b04) 2 12 &&
          allDigitsLe (sdAll3 c.b04 + (sd3 i4 + sd4 c.u4)) 3 12 &&
          allDigitsLe ((crossDiffPacked [0, c.r0] (canon3Set i0) +
            crossDiffPacked (all2Set c.b01) (canon3Set p1) +
            crossDiffPacked (all2Set c.b02) (canon3Set p2)) +
            crossDiffPacked (all3Set c.b04) (canon3Set i4)) 3 13) = true := by
      rw [hc.r0_sd_b4, hc.r0_csr4, hc.r03_cd_b4]; rfl
    dsimp only [sdAll3] at hcond
    rw [ite_pos' hcond]
    exact List.mem_singleton.2 rfl
  have h6 := (List.all_eq_true.1 h5) c.b03 hb3_mem
  have h7 := (List.all_eq_true.1 h6) c.b04 hb4_mem
  have hr0_sd_b34 : allDigitsLe ((selfDiffPacked [0, c.r0] + sdAll2 c.b01 + sdAll2 c.b02) +
      selfDiffPacked (all3Set c.b03) + selfDiffPacked (all3Set c.b04)) 2 12 = true :=
    hc.r0_sd_b34
  dsimp only at h7
  rw [hr0_sd_b34, beq_iff_eq.2 hc.r03_cd_eq] at h7
  exact Bool.noConfusion h7


end TopHalfAndOrbitSoundness

section HybridCertSoundness

private theorem checkSlotWith_hit {T : PairTable} {matchLast : Nat → List Nat}
    {k s0u idx1 a1 ca1 sa1 idx2 a2 ca2 sa2 a0 u q : Nat} {allow : List Nat}
    (hidx1 : idx1 < 256)
    (hr1 : unpackA (T.getP1Row idx1) = a1 ∧
      unpackCa (T.getP1Row idx1) = ca1 ∧ unpackSa (T.getP1Row idx1) = sa1)
    (hr2 : unpackA (T.getP2Row idx2) = a2 ∧
      unpackCa (T.getP2Row idx2) = ca2 ∧ unpackSa (T.getP2Row idx2) = sa2)
    (hk_eq : ca1 + ca2 = k)
    (hs_le : s0u + (sa1 + sa2) ≤ ALL3_12)
    (hq_mem : q ∈ matchLast (ALL3_12 - (s0u + (sa1 + sa2))))
    (hslot : checkSlotWith T matchLast k (Nat.mod k 16381) s0u
      (makeCuckooEntry k idx1 idx2) allow a0 u = true) :
    pack5 a0 a1 a2 u q ∈ allow := by
  dsimp [checkSlotWith] at hslot
  have hentry_ne : Nat.beq (makeCuckooEntry k idx1 idx2) 0 = false := by
    unfold makeCuckooEntry
    exact nat_beq_false (by omega)
  have hentry_tag :
      Nat.beq ((makeCuckooEntry k idx1 idx2) % 16384) (Nat.mod k 16381) = true := by
    unfold makeCuckooEntry
    have hlt : k % 16381 < 16381 := Nat.mod_lt k (by decide)
    exact nat_beq_true (by change (k % 16381 + 16384 * (1 + idx1 + 256 * idx2)) % 16384 = k % 16381; omega)
  have hcode : (makeCuckooEntry k idx1 idx2) / 16384 - 1 = idx1 + 256 * idx2 := by
    unfold makeCuckooEntry
    omega
  have hmod256 : (idx1 + 256 * idx2) % 256 = idx1 := by omega
  have hdiv256 : (idx1 + 256 * idx2) / 256 = idx2 := by omega
  rw [hentry_ne] at hslot
  dsimp only at hslot
  rw [hentry_tag] at hslot
  dsimp only at hslot
  rw [hcode, hmod256, hdiv256, hr1.2.1, hr2.2.1] at hslot
  have hca_beq : Nat.beq (ca1 + ca2) k = true := nat_beq_true hk_eq
  rw [hca_beq] at hslot
  dsimp only at hslot
  rw [hr1.2.2, hr2.2.2] at hslot
  have hble : Nat.ble (s0u + (sa1 + sa2)) ALL3_12 = true :=
    Nat.ble_eq.mpr hs_le
  rw [hble] at hslot
  dsimp only at hslot
  rw [hr1.1, hr2.1] at hslot
  exact hasPackedHit_of_allListHit _ hslot hq_mem

private theorem table_lookup_hit {T : PairTable}
    (hp1 : T.p1 < 22) (hp2 : T.p2 < 22)
    (hp1_lut : verifyP1Lookup T = true)
    (hp2_lut : verifyP2Lookup T = true)
    (htbl : verifyTableAll T 0 (cChunks T.p1) = true)
    {a1 a2 : Nat} (ha1 : a1 < 286) (ha2 : a2 < 286)
    (hsd1 : allDigitsLe (sd3 T.p1 + sdAll3 a1) 2 12 = true)
    (hsd2 : allDigitsLe (sd3 T.p2 + sdAll3 a2) 2 12 = true)
    (hk_ov : Nat.land (crossDiffPacked (canon3Set T.p1) (all3Set a1) +
      crossDiffPacked (canon3Set T.p2) (all3Set a2)) OV13 = 0)
    (hs_ov : Nat.land (sdAll3 a1 + sdAll3 a2) OV12 = 0) :
    let ca1 := crossDiffPacked (canon3Set T.p1) (all3Set a1)
    let ca2 := crossDiffPacked (canon3Set T.p2) (all3Set a2)
    let k := ca1 + ca2
    let m := (setSumMod13 (all3Set a1) + setSumMod13 (all3Set a2)) % 13
    ∃ idx1 idx2 : Nat,
      idx1 < 256 ∧
      (unpackA (T.getP1Row idx1) = a1 ∧
        unpackCa (T.getP1Row idx1) = ca1 ∧ unpackSa (T.getP1Row idx1) = sdAll3 a1) ∧
      (unpackA (T.getP2Row idx2) = a2 ∧
        unpackCa (T.getP2Row idx2) = ca2 ∧ unpackSa (T.getP2Row idx2) = sdAll3 a2) ∧
      T.probeBloom m k = true ∧
      (T.getCuckoo (ch1 m k) = makeCuckooEntry k idx1 idx2 ∨
        T.getCuckoo (ch2 m k) = makeCuckooEntry k idx1 idx2 ∨
        T.getCuckoo (ch3 m k) = makeCuckooEntry k idx1 idx2 ∨
        T.getCuckoo (ch4 m k) = makeCuckooEntry k idx1 idx2 ∨
        T.getCuckoo (ch5 m k) = makeCuckooEntry k idx1 idx2) := by
  dsimp only
  obtain ⟨idx1, hidx1_lt, hfind1⟩ := mem_cChunks hp1 ha1 hsd1
  obtain ⟨idx2, _, hfind2⟩ := mem_cChunks hp2 ha2 hsd2
  have hlut1 := (scanChunks_of_mem_unpack 0 (cChunks T.p1)
    (fun _ _ _ _ => true) (fun _ _ _ _ => true) _ hfind1).2.2 hp1_lut
  have hlut2 := (scanChunks_of_mem_unpack 0 (cChunks T.p2)
    (fun _ _ _ _ => true) (fun _ _ _ _ => true) _ hfind2).2.2 hp2_lut
  dsimp only at hlut1 hlut2
  rcases Bool.and_eq_true_iff.1 hlut1 with ⟨h1a, h1sa⟩
  rcases Bool.and_eq_true_iff.1 h1a with ⟨h1b, h1ca⟩
  rcases Bool.and_eq_true_iff.1 h1b with ⟨_, h1id⟩
  rcases Bool.and_eq_true_iff.1 hlut2 with ⟨h2a, h2sa⟩
  rcases Bool.and_eq_true_iff.1 h2a with ⟨h2b, h2ca⟩
  rcases Bool.and_eq_true_iff.1 h2b with ⟨_, h2id⟩
  have hscan1 := verifyTableAll_eq_scanChunksIdx T 0 (cChunks T.p1) ▸ htbl
  have hrow1 := (scanChunks_of_mem_unpack 0 (cChunks T.p1)
    (fun _ _ _ _ => true) _ (fun _ _ _ _ _ => true) hfind1).2.1 hscan1
  have hentry := (scanChunks_of_mem_unpack 0 (cChunks T.p2)
    (fun _ _ _ _ => true) _ (fun _ _ _ _ _ => true) hfind2).2.1 hrow1
  dsimp only [verifyTableEntry] at hentry
  have hkov_b : Nat.beq (Nat.land (Nat.add
      (crossDiffPacked (canon3Set T.p1) (all3Set a1))
      (crossDiffPacked (canon3Set T.p2) (all3Set a2))) OV13) 0 = true :=
    nat_beq_true hk_ov
  have hsov_b : Nat.beq (Nat.land (Nat.add (sdAll3 a1) (sdAll3 a2)) OV12) 0 = true :=
    nat_beq_true hs_ov
  rw [hkov_b] at hentry
  dsimp only at hentry
  rw [hsov_b] at hentry
  dsimp only at hentry
  let m := Nat.mod (Nat.add (setSumMod13 (all3Set a1)) (setSumMod13 (all3Set a2))) 13
  let k := Nat.add (crossDiffPacked (canon3Set T.p1) (all3Set a1))
    (crossDiffPacked (canon3Set T.p2) (all3Set a2))
  cases hpb : T.probeBloom m k with
  | false => rw [hpb] at hentry; contradiction
  | true =>
      rw [hpb] at hentry
      dsimp only at hentry
      have hor :
          T.getCuckoo (ch1 m k) = makeCuckooEntry k idx1 idx2 ∨
          T.getCuckoo (ch2 m k) = makeCuckooEntry k idx1 idx2 ∨
          T.getCuckoo (ch3 m k) = makeCuckooEntry k idx1 idx2 ∨
          T.getCuckoo (ch4 m k) = makeCuckooEntry k idx1 idx2 ∨
          T.getCuckoo (ch5 m k) = makeCuckooEntry k idx1 idx2 := by
        cases hc1 : Nat.beq (T.getCuckoo (ch1 m k)) (makeCuckooEntry k idx1 idx2) with
        | true => exact Or.inl (Nat.eq_of_beq_eq_true hc1)
        | false =>
            rw [hc1] at hentry; dsimp only at hentry
            cases hc2 : Nat.beq (T.getCuckoo (ch2 m k)) (makeCuckooEntry k idx1 idx2) with
            | true => exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true hc2))
            | false =>
                rw [hc2] at hentry; dsimp only at hentry
                cases hc3 : Nat.beq (T.getCuckoo (ch3 m k)) (makeCuckooEntry k idx1 idx2) with
                | true => exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true hc3)))
                | false =>
                    rw [hc3] at hentry; dsimp only at hentry
                    cases hc4 : Nat.beq (T.getCuckoo (ch4 m k)) (makeCuckooEntry k idx1 idx2) with
                    | true => exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true hc4))))
                    | false =>
                        rw [hc4] at hentry; dsimp only at hentry
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.eq_of_beq_eq_true hentry))))
      exact ⟨idx1, idx2, hidx1_lt,
        ⟨eq_of_beq h1id, eq_of_beq h1ca, eq_of_beq h1sa⟩,
        ⟨eq_of_beq h2id, eq_of_beq h2ca, eq_of_beq h2sa⟩,
        rfl, hor⟩

private theorem mem_allow5_of_verifyR5 {T : PairTable} {i0 j3 i4 : Nat} {allow5 : List Nat}
    {c : OrbitCompletion}
    (hp1_lut : verifyP1Lookup T = true)
    (hp2_lut : verifyP2Lookup T = true)
    (htbl : verifyTableAll T 0 (cChunks T.p1) = true)
    (hr5 : verifyR5 T i0 j3 allow5 = true)
    (hc : ValidOrbitCompletion i0 T.p1 T.p2 j3 i4 c) :
    pack5 c.a50 c.a51 c.a52 c.u5 c.q55 ∈ allow5 := by
  unfold verifyR5 at hr5
  obtain ⟨_, hu5_mem⟩ := mem_u5Blob hc.hj3 hc.hu5 hc.r5_csr3
  have hstep1 := (scanChunk_of_mem_unpack (u5Cnt j3) 0 (u5Blob j3) _ (fun _ _ _ _ => true) (fun _ _ _ _ _ => true) hu5_mem).1 hr5
  obtain ⟨_, _, hfind0⟩ := mem_cChunks hc.hi0 hc.ha50 hc.r5_csl0
  have hstep2 := (scanChunks_of_mem_unpack 0 (cChunks i0) _
    (fun _ _ _ _ => true) (fun _ _ _ _ _ => true) hfind0).1 hstep1
  dsimp only at hstep2
  let ca0 := crossDiffPacked (canon3Set i0) (all3Set c.a50)
  let cu5 := crossDiffPacked (canon4Set j3) (canon3Set c.u5)
  let ca1 := crossDiffPacked (canon3Set T.p1) (all3Set c.a51)
  let ca2 := crossDiffPacked (canon3Set T.p2) (all3Set c.a52)
  have hw7 : allDigitsLe (ca0 + cu5) 7 13 = true :=
    allDigitsLe_mono (by decide : 6 ≤ 7) 13 _
      (allDigitsLe_add_noCarry (by decide : 3 + 3 < 16) 13 _ _
        (cd_c3_all3_le3_13 hc.hi0 hc.ha50) (cd_c4_c3_le3_13 hc.hj3 hc.hu5))
  have hk8 : allDigitsLe (ca1 + ca2) 8 13 = true :=
    allDigitsLe_mono (by decide : 6 ≤ 8) 13 _
      (allDigitsLe_add_noCarry (by decide : 3 + 3 < 16) 13 _ _
        (cd_c3_all3_le3_13 hc.hp1 hc.ha51) (cd_c3_all3_le3_13 hc.hp2 hc.ha52))
  obtain ⟨hw3, hk3⟩ := digits_le3_of_noCarry_sum 13 (ca0 + cu5) (ca1 + ca2) ALL3_13
    hc.r5_cross35 hw7 hk8 all3_13_low13
  have hs0u_7 : allDigitsLe (sdAll3 c.a50 + sd3 c.u5) 7 12 = true :=
    allDigitsLe_mono (by decide : 4 ≤ 7) 12 _
      (allDigitsLe_add_noCarry (by decide : 2 + 2 < 16) 12 _ _
        (sd_all3_le2_12 hc.ha50) (sd_c3_le2_12 hc.hu5))
  have hs12_4 : allDigitsLe (sdAll3 c.a51 + sdAll3 c.a52) 4 12 = true :=
    allDigitsLe_add_noCarry (by decide : 2 + 2 < 16) 12 _ _
      (sd_all3_le2_12 hc.ha51) (sd_all3_le2_12 hc.ha52)
  have hrest_8 : allDigitsLe ((sdAll3 c.a51 + sdAll3 c.a52) + sd4 c.q55) 8 12 = true :=
    allDigitsLe_mono (by decide : 7 ≤ 8) 12 _
      (allDigitsLe_add_noCarry (by decide : 4 + 3 < 16) 12 _ _ hs12_4 (sd_c4_le3_12 hc.hq55))
  have hr5_reassoc :
      (sdAll3 c.a50 + sd3 c.u5) + ((sdAll3 c.a51 + sdAll3 c.a52) + sd4 c.q55) = ALL3_12 := by
    have h := hc.r5_self; omega
  obtain ⟨hs0u_3, hrest_3⟩ := digits_le3_of_noCarry_sum 12
    (sdAll3 c.a50 + sd3 c.u5) ((sdAll3 c.a51 + sdAll3 c.a52) + sd4 c.q55) ALL3_12
    hr5_reassoc hs0u_7 hrest_8 all3_12_low12
  have hs12_3 : allDigitsLe (sdAll3 c.a51 + sdAll3 c.a52) 3 12 = true :=
    allDigitsLe_left_of_add_le3 12 _ _
      (allDigitsLe_mono (by decide : 4 ≤ 7) 12 _ hs12_4)
      (allDigitsLe_mono (by decide : 3 ≤ 7) 12 _ (sd_c4_le3_12 hc.hq55))
      hrest_3
  have hw_ov : Nat.beq (Nat.land (Nat.add ca0 cu5) OV13) 0 = true :=
    nat_beq_true (land_ov13_eq_zero hw3)
  have hs0u_ov : Nat.beq (Nat.land (Nat.add (sdAll3 c.a50) (sd3 c.u5)) OV12) 0 = true :=
    nat_beq_true (land_ov12_eq_zero hs0u_3)
  rw [hw_ov] at hstep2; dsimp only at hstep2
  rw [hs0u_ov] at hstep2; dsimp only at hstep2
  have hneed_eq : Nat.sub ALL3_13 (Nat.add ca0 cu5) = ca1 + ca2 := by
    change ALL3_13 - (ca0 + cu5) = ca1 + ca2; have h := hc.r5_cross35; omega
  have htm_eq :
      Nat.mod (Nat.sub (Nat.add
        (Nat.mod (Nat.add ((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set T.p1) +
          setSumMod13 (canon3Set T.p2) + setSumMod13 (canon4Set j3)) % 13)
          (Nat.mul 3 (setSumMod13 (canon3Set c.u5)))) 13) 13)
        (setSumMod13 (all3Set c.a50))) 13 =
      (setSumMod13 (all3Set c.a51) + setSumMod13 (all3Set c.a52)) % 13 := by
    have h := hc.r5_mod13
    change (((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set T.p1) +
      setSumMod13 (canon3Set T.p2) + setSumMod13 (canon4Set j3)) % 13 +
      3 * setSumMod13 (canon3Set c.u5)) % 13 + 13 - setSumMod13 (all3Set c.a50)) % 13 = _
    have hmod_add :
        ((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set T.p1) +
          setSumMod13 (canon3Set T.p2) + setSumMod13 (canon4Set j3)) % 13 +
          3 * setSumMod13 (canon3Set c.u5)) % 13 =
        (setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set T.p1) +
          setSumMod13 (canon3Set T.p2) + setSumMod13 (canon4Set j3) +
          3 * setSumMod13 (canon3Set c.u5)) % 13 := by omega
    rw [hmod_add, h]
  obtain ⟨idx1, idx2, hidx1, hr1, hr2, hpb, hslots⟩ :=
    table_lookup_hit hc.hp1 hc.hp2 hp1_lut hp2_lut htbl hc.ha51 hc.ha52
      hc.r5_csl1 hc.r5_csl2 (land_ov13_eq_zero hk3) (land_ov12_eq_zero hs12_3)
  rw [hneed_eq, htm_eq, hpb] at hstep2
  dsimp only at hstep2
  have hs_le : (sdAll3 c.a50 + sd3 c.u5) + (sdAll3 c.a51 + sdAll3 c.a52) ≤ ALL3_12 := by
    have h := hc.r5_self; omega
  have hq_mem : c.q55 ∈ matchSd4 (ALL3_12 -
      ((sdAll3 c.a50 + sd3 c.u5) + (sdAll3 c.a51 + sdAll3 c.a52))) :=
    mem_matchSd4 hc.hq55 (by have h := hc.r5_self; omega)
  let m := (setSumMod13 (all3Set c.a51) + setSumMod13 (all3Set c.a52)) % 13
  let k := ca1 + ca2
  have h5slots :
      checkSlotWith T matchSd4 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a50) (sd3 c.u5))
        (T.getCuckoo (ch1 m k)) allow5 c.a50 c.u5 = true ∧
      checkSlotWith T matchSd4 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a50) (sd3 c.u5))
        (T.getCuckoo (ch2 m k)) allow5 c.a50 c.u5 = true ∧
      checkSlotWith T matchSd4 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a50) (sd3 c.u5))
        (T.getCuckoo (ch3 m k)) allow5 c.a50 c.u5 = true ∧
      checkSlotWith T matchSd4 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a50) (sd3 c.u5))
        (T.getCuckoo (ch4 m k)) allow5 c.a50 c.u5 = true ∧
      checkSlotWith T matchSd4 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a50) (sd3 c.u5))
        (T.getCuckoo (ch5 m k)) allow5 c.a50 c.u5 = true := by
    cases h1 : checkSlotWith T matchSd4 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a50) (sd3 c.u5))
        (T.getCuckoo (ch1 m k)) allow5 c.a50 c.u5 with
    | false => rw [h1] at hstep2; contradiction
    | true =>
        rw [h1] at hstep2; dsimp only at hstep2
        cases h2 : checkSlotWith T matchSd4 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a50) (sd3 c.u5))
            (T.getCuckoo (ch2 m k)) allow5 c.a50 c.u5 with
        | false => rw [h2] at hstep2; contradiction
        | true =>
            rw [h2] at hstep2; dsimp only at hstep2
            cases h3 : checkSlotWith T matchSd4 k (Nat.mod k 16381)
                (Nat.add (sdAll3 c.a50) (sd3 c.u5))
                (T.getCuckoo (ch3 m k)) allow5 c.a50 c.u5 with
            | false => rw [h3] at hstep2; contradiction
            | true =>
                rw [h3] at hstep2; dsimp only at hstep2
                cases h4 : checkSlotWith T matchSd4 k (Nat.mod k 16381)
                    (Nat.add (sdAll3 c.a50) (sd3 c.u5))
                    (T.getCuckoo (ch4 m k)) allow5 c.a50 c.u5 with
                | false => rw [h4] at hstep2; contradiction
                | true =>
                    rw [h4] at hstep2; dsimp only at hstep2
                    exact ⟨rfl, rfl, rfl, rfl, hstep2⟩
  rcases hslots with hs1 | hs2 | hs3 | hs4 | hs5
  · have hc1 := h5slots.1; rw [hs1] at hc1
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hq_mem hc1
  · have hc2 := h5slots.2.1; rw [hs2] at hc2
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hq_mem hc2
  · have hc3 := h5slots.2.2.1; rw [hs3] at hc3
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hq_mem hc3
  · have hc4 := h5slots.2.2.2.1; rw [hs4] at hc4
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hq_mem hc4
  · have hc5 := h5slots.2.2.2.2; rw [hs5] at hc5
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hq_mem hc5

private theorem mem_allow4_of_verifyR4 {T : PairTable} {i0 j3 i4 : Nat} {allow4 : List Nat}
    {c : OrbitCompletion}
    (hp1_lut : verifyP1Lookup T = true)
    (hp2_lut : verifyP2Lookup T = true)
    (htbl : verifyTableAll T 0 (cChunks T.p1) = true)
    (hr4 : verifyR4 T i0 i4 allow4 = true)
    (hc : ValidOrbitCompletion i0 T.p1 T.p2 j3 i4 c) :
    pack5 c.a40 c.a41 c.a42 c.u4 c.v4 ∈ allow4 := by
  unfold verifyR4 at hr4
  obtain ⟨_, hu4_mem⟩ := mem_u4Chunks hc.hi4 hc.hu4 hc.r4_csr4
  have hstep1 := (scanChunks_of_mem_unpack 0 (u4Chunks i4) _ (fun _ _ _ _ => true) (fun _ _ _ _ _ => true) hu4_mem).1 hr4
  obtain ⟨_, _, hfind0⟩ := mem_cChunks hc.hi0 hc.ha40 hc.r4_csl0
  have hstep2 := (scanChunks_of_mem_unpack 0 (cChunks i0) _
    (fun _ _ _ _ => true) (fun _ _ _ _ _ => true) hfind0).1 hstep1
  dsimp only at hstep2
  let ca0 := crossDiffPacked (canon3Set i0) (all3Set c.a40)
  let cu4 := crossDiffPacked (canon3Set i4) (canon4Set c.u4)
  let ca1 := crossDiffPacked (canon3Set T.p1) (all3Set c.a41)
  let ca2 := crossDiffPacked (canon3Set T.p2) (all3Set c.a42)
  have hw7 : allDigitsLe (ca0 + cu4) 7 13 = true :=
    allDigitsLe_mono (by decide : 6 ≤ 7) 13 _
      (allDigitsLe_add_noCarry (by decide : 3 + 3 < 16) 13 _ _
        (cd_c3_all3_le3_13 hc.hi0 hc.ha40) (cd_c3_c4_le3_13 hc.hi4 hc.hu4))
  have hk8 : allDigitsLe (ca1 + ca2) 8 13 = true :=
    allDigitsLe_mono (by decide : 6 ≤ 8) 13 _
      (allDigitsLe_add_noCarry (by decide : 3 + 3 < 16) 13 _ _
        (cd_c3_all3_le3_13 hc.hp1 hc.ha41) (cd_c3_all3_le3_13 hc.hp2 hc.ha42))
  obtain ⟨hw3, hk3⟩ := digits_le3_of_noCarry_sum 13 (ca0 + cu4) (ca1 + ca2) ALL3_13
    hc.r4_cross34 hw7 hk8 all3_13_low13
  have hs0u_7 : allDigitsLe (sdAll3 c.a40 + sd4 c.u4) 7 12 = true :=
    allDigitsLe_mono (by decide : 5 ≤ 7) 12 _
      (allDigitsLe_add_noCarry (by decide : 2 + 3 < 16) 12 _ _
        (sd_all3_le2_12 hc.ha40) (sd_c4_le3_12 hc.hu4))
  have hs12_4 : allDigitsLe (sdAll3 c.a41 + sdAll3 c.a42) 4 12 = true :=
    allDigitsLe_add_noCarry (by decide : 2 + 2 < 16) 12 _ _
      (sd_all3_le2_12 hc.ha41) (sd_all3_le2_12 hc.ha42)
  have hrest_8 : allDigitsLe ((sdAll3 c.a41 + sdAll3 c.a42) + sd3 c.v4) 8 12 = true :=
    allDigitsLe_mono (by decide : 6 ≤ 8) 12 _
      (allDigitsLe_add_noCarry (by decide : 4 + 2 < 16) 12 _ _ hs12_4 (sd_c3_le2_12 hc.hv4))
  have hr4_reassoc :
      (sdAll3 c.a40 + sd4 c.u4) + ((sdAll3 c.a41 + sdAll3 c.a42) + sd3 c.v4) = ALL3_12 := by
    have h := hc.r4_self; omega
  obtain ⟨hs0u_3, hrest_3⟩ := digits_le3_of_noCarry_sum 12
    (sdAll3 c.a40 + sd4 c.u4) ((sdAll3 c.a41 + sdAll3 c.a42) + sd3 c.v4) ALL3_12
    hr4_reassoc hs0u_7 hrest_8 all3_12_low12
  have hs12_3 : allDigitsLe (sdAll3 c.a41 + sdAll3 c.a42) 3 12 = true :=
    allDigitsLe_left_of_add_le3 12 _ _
      (allDigitsLe_mono (by decide : 4 ≤ 7) 12 _ hs12_4)
      (allDigitsLe_mono (by decide : 2 ≤ 7) 12 _ (sd_c3_le2_12 hc.hv4))
      hrest_3
  have hw_ov : Nat.beq (Nat.land (Nat.add ca0 cu4) OV13) 0 = true :=
    nat_beq_true (land_ov13_eq_zero hw3)
  have hs0u_ov : Nat.beq (Nat.land (Nat.add (sdAll3 c.a40) (sd4 c.u4)) OV12) 0 = true :=
    nat_beq_true (land_ov12_eq_zero hs0u_3)
  rw [hw_ov] at hstep2; dsimp only at hstep2
  rw [hs0u_ov] at hstep2; dsimp only at hstep2
  have hneed_eq : Nat.sub ALL3_13 (Nat.add ca0 cu4) = ca1 + ca2 := by
    change ALL3_13 - (ca0 + cu4) = ca1 + ca2; have h := hc.r4_cross34; omega
  have hsu4_lt : setSumMod13 (canon4Set c.u4) < 13 := Nat.mod_lt _ (by decide)
  have htm_eq :
      Nat.mod (Nat.sub (Nat.add
        (Nat.mod (Nat.sub (Nat.add ((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set T.p1) +
          setSumMod13 (canon3Set T.p2) + 10 * setSumMod13 (canon3Set i4)) % 13) 13)
          (setSumMod13 (canon4Set c.u4))) 13) 13)
        (setSumMod13 (all3Set c.a40))) 13 =
      (setSumMod13 (all3Set c.a41) + setSumMod13 (all3Set c.a42)) % 13 := by
    have h := hc.r4_mod13
    change (((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set T.p1) +
      setSumMod13 (canon3Set T.p2) + 10 * setSumMod13 (canon3Set i4)) % 13 + 13 -
      setSumMod13 (canon4Set c.u4)) % 13 + 13 - setSumMod13 (all3Set c.a40)) % 13 = _
    have hmod_sub :
        ((setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set T.p1) +
          setSumMod13 (canon3Set T.p2) + 10 * setSumMod13 (canon3Set i4)) % 13 + 13 -
          setSumMod13 (canon4Set c.u4)) % 13 =
        (setSumMod13 (canon3Set i0) + setSumMod13 (canon3Set T.p1) +
          setSumMod13 (canon3Set T.p2) + 10 * setSumMod13 (canon3Set i4) + 13 -
          setSumMod13 (canon4Set c.u4)) % 13 := by omega
    rw [hmod_sub, h]
  obtain ⟨idx1, idx2, hidx1, hr1, hr2, hpb, hslots⟩ :=
    table_lookup_hit hc.hp1 hc.hp2 hp1_lut hp2_lut htbl hc.ha41 hc.ha42
      hc.r4_csl1 hc.r4_csl2 (land_ov13_eq_zero hk3) (land_ov12_eq_zero hs12_3)
  rw [hneed_eq, htm_eq, hpb] at hstep2
  dsimp only at hstep2
  have hs_le : (sdAll3 c.a40 + sd4 c.u4) + (sdAll3 c.a41 + sdAll3 c.a42) ≤ ALL3_12 := by
    have h := hc.r4_self; omega
  have hv_mem : c.v4 ∈ matchSd3 (ALL3_12 -
      ((sdAll3 c.a40 + sd4 c.u4) + (sdAll3 c.a41 + sdAll3 c.a42))) :=
    mem_matchSd3 hc.hv4 (by have h := hc.r4_self; omega)
  let m := (setSumMod13 (all3Set c.a41) + setSumMod13 (all3Set c.a42)) % 13
  let k := ca1 + ca2
  have h5slots :
      checkSlotWith T matchSd3 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a40) (sd4 c.u4))
        (T.getCuckoo (ch1 m k)) allow4 c.a40 c.u4 = true ∧
      checkSlotWith T matchSd3 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a40) (sd4 c.u4))
        (T.getCuckoo (ch2 m k)) allow4 c.a40 c.u4 = true ∧
      checkSlotWith T matchSd3 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a40) (sd4 c.u4))
        (T.getCuckoo (ch3 m k)) allow4 c.a40 c.u4 = true ∧
      checkSlotWith T matchSd3 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a40) (sd4 c.u4))
        (T.getCuckoo (ch4 m k)) allow4 c.a40 c.u4 = true ∧
      checkSlotWith T matchSd3 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a40) (sd4 c.u4))
        (T.getCuckoo (ch5 m k)) allow4 c.a40 c.u4 = true := by
    cases h1 : checkSlotWith T matchSd3 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a40) (sd4 c.u4))
        (T.getCuckoo (ch1 m k)) allow4 c.a40 c.u4 with
    | false => rw [h1] at hstep2; contradiction
    | true =>
        rw [h1] at hstep2; dsimp only at hstep2
        cases h2 : checkSlotWith T matchSd3 k (Nat.mod k 16381) (Nat.add (sdAll3 c.a40) (sd4 c.u4))
            (T.getCuckoo (ch2 m k)) allow4 c.a40 c.u4 with
        | false => rw [h2] at hstep2; contradiction
        | true =>
            rw [h2] at hstep2; dsimp only at hstep2
            cases h3 : checkSlotWith T matchSd3 k (Nat.mod k 16381)
                (Nat.add (sdAll3 c.a40) (sd4 c.u4))
                (T.getCuckoo (ch3 m k)) allow4 c.a40 c.u4 with
            | false => rw [h3] at hstep2; contradiction
            | true =>
                rw [h3] at hstep2; dsimp only at hstep2
                cases h4 : checkSlotWith T matchSd3 k (Nat.mod k 16381)
                    (Nat.add (sdAll3 c.a40) (sd4 c.u4))
                    (T.getCuckoo (ch4 m k)) allow4 c.a40 c.u4 with
                | false => rw [h4] at hstep2; contradiction
                | true =>
                    rw [h4] at hstep2; dsimp only at hstep2
                    exact ⟨rfl, rfl, rfl, rfl, hstep2⟩
  rcases hslots with hs1 | hs2 | hs3 | hs4 | hs5
  · have hc1 := h5slots.1; rw [hs1] at hc1
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hv_mem hc1
  · have hc2 := h5slots.2.1; rw [hs2] at hc2
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hv_mem hc2
  · have hc3 := h5slots.2.2.1; rw [hs3] at hc3
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hv_mem hc3
  · have hc4 := h5slots.2.2.2.1; rw [hs4] at hc4
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hv_mem hc4
  · have hc5 := h5slots.2.2.2.2; rw [hs5] at hc5
    exact checkSlotWith_hit hidx1 hr1 hr2 rfl hs_le hv_mem hc5

private theorem unpack_pack5 (a0 a1 a2 u q : Nat)
    (h0 : a0 < 512) (h1 : a1 < 512) (h2 : a2 < 512) (hu : u < 64) :
    let p := pack5 a0 a1 a2 u q
    p % 512 = a0 ∧
    (p / 512) % 512 = a1 ∧
    (p / 512 / 512) % 512 = a2 ∧
    (p / 512 / 512 / 512) % 64 = u ∧
    (p / 512 / 512 / 512 / 64) = q := by
  dsimp only [pack5]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Master certificate soundness theorem: if `T` passes `verifyP1Lookup`, `verifyP2Lookup`, and
`verifyTableAll`, and `(i0, T.p1, T.p2, j3, i4)` passes `verifyR5`, `verifyR4`, and
`verifyOrbitJoin`, then no `ValidOrbitCompletion` exists for `(i0, T.p1, T.p2, j3, i4)`. -/
theorem orbit_refuted_of_hybrid_cert
    {T : PairTable} {i0 j3 i4 : Nat} {allow4 allow5 : List Nat}
    (hp1_lut : verifyP1Lookup T = true)
    (hp2_lut : verifyP2Lookup T = true)
    (htbl : verifyTableAll T 0 (cChunks T.p1) = true)
    (hr5 : verifyR5 T i0 j3 allow5 = true)
    (hr4 : verifyR4 T i0 i4 allow4 = true)
    (hjoin : verifyOrbitJoin i0 T.p1 T.p2 j3 i4 allow4 allow5 = true)
    (c : OrbitCompletion) :
    ¬ ValidOrbitCompletion i0 T.p1 T.p2 j3 i4 c := by
  intro hc
  have hm5 := mem_allow5_of_verifyR5 hp1_lut hp2_lut htbl hr5 hc
  have hm4 := mem_allow4_of_verifyR4 hp1_lut hp2_lut htbl hr4 hc
  unfold verifyOrbitJoin at hjoin
  have hj1 := (List.all_eq_true.1 hjoin) (pack5 c.a40 c.a41 c.a42 c.u4 c.v4) hm4
  have hj2 := (List.all_eq_true.1 hj1) (pack5 c.a50 c.a51 c.a52 c.u5 c.q55) hm5
  dsimp only at hj2
  obtain ⟨u4_0, u4_1, u4_2, u4_3, u4_4⟩ := unpack_pack5 c.a40 c.a41 c.a42 c.u4 c.v4
    (by have := hc.ha40; omega) (by have := hc.ha41; omega)
    (by have := hc.ha42; omega) (by have := hc.hu4; omega)
  obtain ⟨u5_0, u5_1, u5_2, u5_3, u5_4⟩ := unpack_pack5 c.a50 c.a51 c.a52 c.u5 c.q55
    (by have := hc.ha50; omega) (by have := hc.ha51; omega)
    (by have := hc.ha52; omega) (by have := hc.hu5; omega)
  rw [u4_0, u4_1, u4_2, u4_3, u4_4, u5_0, u5_1, u5_2, u5_3, u5_4] at hj2
  rw [sdAll3Fast_eq hc.ha40, sdAll3Fast_eq hc.ha41, sdAll3Fast_eq hc.ha42,
    sdAll3Fast_eq hc.ha50, sdAll3Fast_eq hc.ha51, sdAll3Fast_eq hc.ha52] at hj2
  have hcol :
      (Nat.beq (Nat.land (Nat.add (sd3 i0 + sdAll3 c.a40 + sdAll3 c.a50) ONES12) OV12) 0 &&
        Nat.beq (Nat.land (Nat.add (sd3 T.p1 + sdAll3 c.a41 + sdAll3 c.a51) ONES12) OV12) 0 &&
        Nat.beq (Nat.land (Nat.add (sd3 T.p2 + sdAll3 c.a42 + sdAll3 c.a52) ONES12) OV12) 0 &&
        Nat.beq (Nat.land (sd3 c.v4 + sd4 c.q55) OV12) 0) = true := by
    rw [nat_beq_true (land_add_ones12_ov12_eq_zero hc.r45_csl0),
      nat_beq_true (land_add_ones12_ov12_eq_zero hc.r45_csl1),
      nat_beq_true (land_add_ones12_ov12_eq_zero hc.r45_csl2),
      nat_beq_true (land_ov12_eq_zero hc.r45_csr5)]
    rfl
  rw [ite_pos' hcol] at hj2
  have hcd45 :
      Nat.beq (Nat.land (crossDiffPacked (all3Set c.a40) (all3Set c.a50) +
        crossDiffPacked (all3Set c.a41) (all3Set c.a51) +
        crossDiffPacked (all3Set c.a42) (all3Set c.a52)) OV13) 0 = true :=
    nat_beq_true (land_ov13_eq_zero hc.r45_cross45_part)
  rw [ite_pos' hcd45] at hj2
  have hj3 := (BTree.allTrue_iff _ t13Range).1 hj2 c.t55 (mem_t13Range hc.ht55)
  rw [ite_pos' (beq_iff_eq.2 hc.r45_cross45)] at hj3
  exact refuteTopHalf_sound hj3 hc

end HybridCertSoundness

end TruthMines.SymmetricDesign81163.KernelEngine
