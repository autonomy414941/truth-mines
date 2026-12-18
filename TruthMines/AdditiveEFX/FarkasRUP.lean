/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.OneZeroM1Eq4Farkas

@[expose] public section

set_option autoImplicit false

namespace TruthMines.AdditiveEFX

/-!
# Pure-`Init` Sparse Integer Farkas + Persistent-Level-0 Hinted-RUP (`PMap8`) Verifier

Provides a fast, zero-Mathlib, kernel-reducible refutation theorem (`farkas_rup_direct_contra`)
for `D`-cleared homogeneous integer linear systems:
- Read-only 8-way octal tries (`PMap8`) for `O(log₈ N)` (`≤ 4`-step) lookups in `atoms`, `subs`,
  and the read-only clause database `db`;
- Direct `Bool.casesOn` binary tries (`PMap Unit`) for local and persistent global (`F0`) falsified
  literal sets;
- Sparse index-sorted vectors (`List (Nat × Int)`) for `O(nnz)` integer Farkas verification;
- Persistent level-0 global unit learning (`RupTree.learnG`) and chunked bounded-prefix (`hid < cid`)
  LRAT checking.
-/

/-! ## Strict Call-By-Value Helpers for Kernel `whnf` -/

def strictInt (x : Int) : Int :=
  match x with
  | .ofNat 0 => .ofNat 0
  | .ofNat (n + 1) => .ofNat (Nat.succ n)
  | .negSucc 0 => .negSucc 0
  | .negSucc (n + 1) => .negSucc (Nat.succ n)

theorem strictInt_eq (x : Int) : strictInt x = x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

@[inline] def withNextCid {α : Type} (cid : Nat) (f : Nat → α) : α :=
  match cid + 1 with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

theorem withNextCid_eq {α : Type} (cid : Nat) (f : Nat → α) :
    withNextCid cid f = f (cid + 1) := by
  unfold withNextCid
  cases cid + 1 <;> rfl

/-! ## Read-Only 8-Way Octal Trie (`PMap8`) & Mutable Unit Set (`PMap Unit`) -/

inductive PMap8 (α : Type) where
  | empty
  | node (val : Option α) (c0 c1 c2 c3 c4 c5 c6 c7 : PMap8 α)

def PMap8.get? {α : Type} : PMap8 α → Nat → Option α
  | .empty, _ => none
  | .node v _ _ _ _ _ _ _ _, 0 => v
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7, k + 1 =>
      let r := Nat.mod k 8
      let q := Nat.div k 8
      match Nat.ble r 3 with
      | true =>
          match Nat.ble r 1 with
          | true =>
              match Nat.beq r 0 with
              | true => c0.get? q
              | false => c1.get? q
          | false =>
              match Nat.beq r 2 with
              | true => c2.get? q
              | false => c3.get? q
      | false =>
          match Nat.ble r 5 with
          | true =>
              match Nat.beq r 4 with
              | true => c4.get? q
              | false => c5.get? q
          | false =>
              match Nat.beq r 6 with
              | true => c6.get? q
              | false => c7.get? q

inductive PMap (α : Type) where
  | empty
  | node (val : Option α) (l r : PMap α)

@[inline] def PMap.mkNode {α : Type} (val : Option α) (l r : PMap α) : PMap α :=
  match l, r with
  | .empty, .empty => .node val .empty .empty
  | .empty, .node rv rl rr => .node val .empty (.node rv rl rr)
  | .node lv ll lr, .empty => .node val (.node lv ll lr) .empty
  | .node lv ll lr, .node rv rl rr => .node val (.node lv ll lr) (.node rv rl rr)

theorem PMap.mkNode_eq {α : Type} (val : Option α) (l r : PMap α) :
    PMap.mkNode val l r = .node val l r := by
  cases l <;> cases r <;> rfl

@[inline] def withStrictPMap {α β : Type} (m : PMap α) (f : PMap α → β) : β :=
  match m with
  | .empty => f .empty
  | .node v l r => f (.node v l r)

theorem withStrictPMap_eq {α β : Type} (m : PMap α) (f : PMap α → β) :
    withStrictPMap m f = f m := by
  cases m <;> rfl

def PMap.get? {α : Type} : PMap α → Nat → Option α
  | .empty, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, k + 1 =>
      match Nat.beq (Nat.mod k 2) 0 with
      | true => l.get? (Nat.div k 2)
      | false => r.get? (Nat.div k 2)

def PMap.insertUnitFuel : Nat → PMap Unit → Nat → PMap Unit
  | 0, m, _ => m
  | _ + 1, .empty, 0 => .node (some ()) .empty .empty
  | fuel + 1, .empty, k + 1 =>
      match Nat.beq (Nat.mod k 2) 0 with
      | true => PMap.mkNode none (PMap.insertUnitFuel fuel .empty (Nat.div k 2)) .empty
      | false => PMap.mkNode none .empty (PMap.insertUnitFuel fuel .empty (Nat.div k 2))
  | _ + 1, .node _ l r, 0 => .node (some ()) l r
  | fuel + 1, .node v l r, k + 1 =>
      match Nat.beq (Nat.mod k 2) 0 with
      | true => PMap.mkNode v (PMap.insertUnitFuel fuel l (Nat.div k 2)) r
      | false => PMap.mkNode v l (PMap.insertUnitFuel fuel r (Nat.div k 2))

@[inline] def PMap.insertUnit (m : PMap Unit) (k : Nat) : PMap Unit :=
  PMap.insertUnitFuel 16 m k

private theorem nat_eq_of_div_mod_two {k i : Nat} {b : Bool}
    (hk : Nat.beq (Nat.mod k 2) 0 = b) (hi : Nat.beq (Nat.mod i 2) 0 = b)
    (hd : Nat.div k 2 = Nat.div i 2) : k = i := by
  have hk' : (k % 2 == 0) = b := hk
  have hi' : (i % 2 == 0) = b := hi
  have hd' : k / 2 = i / 2 := hd
  cases b <;> simp only [beq_iff_eq, beq_eq_false_iff_ne] at hk' hi' <;> omega

theorem PMap.get?_insertUnitFuel_cases :
    ∀ (fuel : Nat) (m : PMap Unit) (k i : Nat),
      (PMap.insertUnitFuel fuel m k).get? i = some () → i = k ∨ m.get? i = some ()
  | 0, _, _, _, h => Or.inr h
  | _ + 1, .empty, 0, 0, _ => Or.inl rfl
  | _ + 1, .empty, 0, i + 1, h => by
      unfold PMap.insertUnitFuel PMap.get? at h
      cases hi : Nat.beq (Nat.mod i 2) 0 <;> (rw [hi] at h; dsimp only at h; nomatch h)
  | _ + 1, .node _ _ _, 0, 0, _ => Or.inl rfl
  | _ + 1, .node _ _ _, 0, _ + 1, h => Or.inr h
  | fuel + 1, .empty, k + 1, 0, h => by
      unfold PMap.insertUnitFuel at h
      cases hk : Nat.beq (Nat.mod k 2) 0 <;>
        (rw [hk] at h; dsimp only at h; rw [PMap.mkNode_eq] at h; unfold PMap.get? at h; nomatch h)
  | fuel + 1, .empty, k + 1, i + 1, h => by
      unfold PMap.insertUnitFuel at h
      cases hk : Nat.beq (Nat.mod k 2) 0
      · rw [hk] at h; dsimp only at h; rw [PMap.mkNode_eq] at h; unfold PMap.get? at h
        cases hi : Nat.beq (Nat.mod i 2) 0
        · rw [hi] at h; dsimp only at h
          rcases PMap.get?_insertUnitFuel_cases fuel .empty (Nat.div k 2) (Nat.div i 2) h with
            heq | hemp
          · have := nat_eq_of_div_mod_two hk hi heq.symm; exact Or.inl (by omega)
          · unfold PMap.get? at hemp; nomatch hemp
        · rw [hi] at h; dsimp only at h; unfold PMap.get? at h; nomatch h
      · rw [hk] at h; dsimp only at h; rw [PMap.mkNode_eq] at h; unfold PMap.get? at h
        cases hi : Nat.beq (Nat.mod i 2) 0
        · rw [hi] at h; dsimp only at h; unfold PMap.get? at h; nomatch h
        · rw [hi] at h; dsimp only at h
          rcases PMap.get?_insertUnitFuel_cases fuel .empty (Nat.div k 2) (Nat.div i 2) h with
            heq | hemp
          · have := nat_eq_of_div_mod_two hk hi heq.symm; exact Or.inl (by omega)
          · unfold PMap.get? at hemp; nomatch hemp
  | fuel + 1, .node _ _ _, k + 1, 0, h => by
      unfold PMap.insertUnitFuel at h
      cases hk : Nat.beq (Nat.mod k 2) 0 <;>
        (rw [hk] at h; dsimp only at h; rw [PMap.mkNode_eq] at h; exact Or.inr h)
  | fuel + 1, .node v l r, k + 1, i + 1, h => by
      unfold PMap.insertUnitFuel at h
      cases hk : Nat.beq (Nat.mod k 2) 0
      · rw [hk] at h; dsimp only at h; rw [PMap.mkNode_eq] at h; unfold PMap.get? at h
        cases hi : Nat.beq (Nat.mod i 2) 0
        · rw [hi] at h; dsimp only at h
          rcases PMap.get?_insertUnitFuel_cases fuel r (Nat.div k 2) (Nat.div i 2) h with
            heq | hmem
          · have := nat_eq_of_div_mod_two hk hi heq.symm; exact Or.inl (by omega)
          · exact Or.inr (by unfold PMap.get?; rw [hi]; exact hmem)
        · rw [hi] at h; dsimp only at h
          exact Or.inr (by unfold PMap.get?; rw [hi]; exact h)
      · rw [hk] at h; dsimp only at h; rw [PMap.mkNode_eq] at h; unfold PMap.get? at h
        cases hi : Nat.beq (Nat.mod i 2) 0
        · rw [hi] at h; dsimp only at h
          exact Or.inr (by unfold PMap.get?; rw [hi]; exact h)
        · rw [hi] at h; dsimp only at h
          rcases PMap.get?_insertUnitFuel_cases fuel l (Nat.div k 2) (Nat.div i 2) h with
            heq | hmem
          · have := nat_eq_of_div_mod_two hk hi heq.symm; exact Or.inl (by omega)
          · exact Or.inr (by unfold PMap.get?; rw [hi]; exact hmem)

/-! ## Sparse Linear Vectors (`SVec = List (Nat × Int)`) -/

def svecDenote (env : List Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, c) :: rest => c * env.getD i 0 + svecDenote env rest

theorem svecDenote_append (env : List Int) :
    ∀ (xs ys : List (Nat × Int)), svecDenote env (xs ++ ys) = svecDenote env xs + svecDenote env ys
  | [], ys => by simp [svecDenote]
  | (_, _) :: xs, ys => by
      simp only [List.cons_append, svecDenote, svecDenote_append env xs ys]; omega

def svecScale (k : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (i, c) :: rest =>
      match k == 0 with
      | true => []
      | false =>
          let kc := strictInt (k * c)
          match kc == 0 with
          | true => svecScale k rest
          | false =>
              match kc with
              | .ofNat a => (i, .ofNat a) :: svecScale k rest
              | .negSucc a => (i, .negSucc a) :: svecScale k rest

theorem svecDenote_scale (env : List Int) (k : Int) :
    ∀ (xs : List (Nat × Int)), svecDenote env (svecScale k xs) = k * svecDenote env xs
  | [] => by simp [svecScale, svecDenote]
  | (i, c) :: rest => by
      unfold svecScale
      cases hk : (k == 0)
      · dsimp only
        have hkc_eq : strictInt (k * c) = k * c := strictInt_eq (k * c)
        cases hkc0 : (strictInt (k * c) == 0)
        · dsimp only
          cases hmatch : strictInt (k * c) <;>
          · simp only [svecDenote, svecDenote_scale env k rest]
            rw [← hmatch, hkc_eq, Int.mul_add, Int.mul_assoc]
        · dsimp only
          rw [svecDenote_scale env k rest, svecDenote]
          simp only [beq_iff_eq, hkc_eq] at hkc0
          rw [Int.mul_add, ← Int.mul_assoc, hkc0, Int.zero_mul, Int.zero_add]
      · dsimp only; simp only [beq_iff_eq] at hk; subst hk; simp [svecDenote]

def svecAddFuel : Nat → List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, (i, a) :: xs, (j, b) :: ys =>
      match Nat.ble (Nat.succ i) j with
      | true => (i, a) :: svecAddFuel fuel xs ((j, b) :: ys)
      | false =>
          match Nat.ble (Nat.succ j) i with
          | true => (j, b) :: svecAddFuel fuel ((i, a) :: xs) ys
          | false =>
              let s := strictInt (a + b)
              match s == 0 with
              | true => svecAddFuel fuel xs ys
              | false =>
                  match s with
                  | .ofNat n => (i, .ofNat n) :: svecAddFuel fuel xs ys
                  | .negSucc n => (i, .negSucc n) :: svecAddFuel fuel xs ys

@[inline] def svecAdd (xs ys : List (Nat × Int)) : List (Nat × Int) :=
  svecAddFuel 64 xs ys

theorem svecDenote_addFuel (env : List Int) :
    ∀ (fuel : Nat) (xs ys : List (Nat × Int)),
      svecDenote env (svecAddFuel fuel xs ys) = svecDenote env xs + svecDenote env ys
  | 0, xs, ys => svecDenote_append env xs ys
  | _ + 1, [], ys => by simp [svecAddFuel, svecDenote]
  | _ + 1, (_, _) :: _, [] => by simp [svecAddFuel, svecDenote]
  | fuel + 1, (i, a) :: xs, (j, b) :: ys => by
      unfold svecAddFuel
      cases hij : Nat.ble (Nat.succ i) j
      · dsimp only
        cases hji : Nat.ble (Nat.succ j) i
        · dsimp only
          have h1 : ¬(i + 1 ≤ j) := by
            intro hle; have := Nat.ble_eq_true_of_le hle; rw [this] at hij; nomatch hij
          have h2 : ¬(j + 1 ≤ i) := by
            intro hle; have := Nat.ble_eq_true_of_le hle; rw [this] at hji; nomatch hji
          have heq : i = j := by omega
          subst heq
          have hs_eq : strictInt (a + b) = a + b := strictInt_eq (a + b)
          cases hs0 : (strictInt (a + b) == 0)
          · dsimp only
            cases hmatch : strictInt (a + b) <;>
            · simp only [svecDenote, svecDenote_addFuel env fuel xs ys]
              rw [← hmatch, hs_eq, Int.add_mul]; omega
          · dsimp only
            rw [svecDenote_addFuel env fuel xs ys]
            simp only [svecDenote]
            simp only [beq_iff_eq, hs_eq] at hs0
            have hsum0 : a * env.getD i 0 + b * env.getD i 0 = 0 := by
              rw [← Int.add_mul, hs0, Int.zero_mul]
            omega
        · simp only [svecDenote, svecDenote_addFuel env fuel ((i, a) :: xs) ys]; omega
      · simp only [svecDenote, svecDenote_addFuel env fuel xs ((j, b) :: ys)]; omega

theorem svecDenote_add (env : List Int) (xs ys : List (Nat × Int)) :
    svecDenote env (svecAdd xs ys) = svecDenote env xs + svecDenote env ys :=
  svecDenote_addFuel env 64 xs ys

def svecIsZero : List (Nat × Int) → Bool
  | [] => true
  | (_, c) :: rest => (c == 0) && svecIsZero rest

theorem svecDenote_of_isZero (env : List Int) :
    ∀ {xs : List (Nat × Int)}, svecIsZero xs = true → svecDenote env xs = 0
  | [], _ => rfl
  | (_, c) :: rest, h => by
      simp only [svecIsZero, Bool.and_eq_true, beq_iff_eq] at h
      rw [svecDenote, h.1, Int.zero_mul, Int.zero_add]
      exact svecDenote_of_isZero env h.2

def LExpr.snorm : LExpr → Int × List (Nat × Int)
  | .const k => (strictInt k, [])
  | .var i => (0, [(i, 1)])
  | .add a b =>
      let (ca, va) := a.snorm
      let (cb, vb) := b.snorm
      (strictInt (ca + cb), svecAdd va vb)
  | .sub a b =>
      let (ca, va) := a.snorm
      let (cb, vb) := b.snorm
      (strictInt (ca - cb), svecAdd va (svecScale (-1) vb))
  | .scale k a =>
      let (ca, va) := a.snorm
      (strictInt (k * ca), svecScale k va)

theorem LExpr.snorm_sound (env : List Int) :
    ∀ (e : LExpr), e.denote env = (e.snorm).1 + svecDenote env (e.snorm).2
  | .const _ => by simp [LExpr.denote, LExpr.snorm, strictInt_eq, svecDenote]
  | .var _ => by simp [LExpr.denote, LExpr.snorm, svecDenote]
  | .add a b => by
      simp only [LExpr.denote, LExpr.snorm, strictInt_eq, svecDenote_add,
        LExpr.snorm_sound env a, LExpr.snorm_sound env b]; omega
  | .sub a b => by
      simp only [LExpr.denote, LExpr.snorm, strictInt_eq, svecDenote_add, svecDenote_scale,
        LExpr.snorm_sound env a, LExpr.snorm_sound env b]; omega
  | .scale _ a => by
      simp only [LExpr.denote, LExpr.snorm, strictInt_eq, svecDenote_scale,
        LExpr.snorm_sound env a, Int.mul_add]

/-! ## Literal, Tseitin, and Clause Semantics -/

def satomEval (env : List Int) (atoms : PMap8 (Int × List (Nat × Int))) (vid : Nat) : Bool :=
  match atoms.get? vid with
  | some (k, cs) => decide (0 ≤ k + svecDenote env cs)
  | none => false

def arithLitEval (av : Nat → Bool) (lit : Int) : Bool :=
  if 0 < lit then av lit.natAbs else !(av lit.natAbs)

def fullLitEval (av : Nat → Bool) (subs : PMap8 (List Int)) (nArith : Nat) (lit : Int) : Bool :=
  let v := lit.natAbs
  if v ≤ nArith then
    if 0 < lit then av v else !(av v)
  else
    let sv := match subs.get? v with
      | some lits => lits.all (arithLitEval av)
      | none => false
    if 0 < lit then sv else !sv

theorem fullLitEval_eq_arith (av : Nat → Bool) (subs : PMap8 (List Int)) (nArith : Nat)
    {lit : Int} (hle : lit.natAbs ≤ nArith) :
    fullLitEval av subs nArith lit = arithLitEval av lit := by
  simp [fullLitEval, arithLitEval, hle]

theorem fullLitEval_neg (av : Nat → Bool) (subs : PMap8 (List Int)) (nArith : Nat)
    {lit : Int} (_hne : lit ≠ 0) :
    fullLitEval av subs nArith (-lit) = !(fullLitEval av subs nArith lit) := by
  unfold fullLitEval; dsimp only; rw [Int.natAbs_neg]
  by_cases hv : lit.natAbs ≤ nArith
  · simp only [hv, ↓reduceIte]
    by_cases hp : 0 < lit
    · have hnp : ¬(0 < -lit) := by omega
      simp only [hp, hnp, ↓reduceIte]
    · have hpp : 0 < -lit := by omega
      simp only [hp, hpp, ↓reduceIte, Bool.not_not]
  · simp only [hv, ↓reduceIte]
    by_cases hp : 0 < lit
    · have hnp : ¬(0 < -lit) := by omega
      simp only [hp, hnp, ↓reduceIte]
    · have hpp : 0 < -lit := by omega
      simp only [hp, hpp, ↓reduceIte, Bool.not_not]

def evalClause (fev : Int → Bool) : List Int → Bool
  | [] => false
  | l :: ls => fev l || evalClause fev ls

def DbPrefixValid (fev : Int → Bool) (db : PMap8 (List Int)) (cid : Nat) : Prop :=
  ∀ k, k < cid → ∀ c, db.get? k = some c → evalClause fev c = true

theorem dbPrefixValid_zero (fev : Int → Bool) (db : PMap8 (List Int)) :
    DbPrefixValid fev db 0 :=
  fun _ hk => nomatch hk

theorem dbPrefixValid_step {fev : Int → Bool} {db : PMap8 (List Int)} {cid : Nat} {cl : List Int}
    (hprev : DbPrefixValid fev db cid) (hget : db.get? cid = some cl)
    (hcl : evalClause fev cl = true) : DbPrefixValid fev db (cid + 1) := by
  intro k hk c hc
  by_cases hlt : k < cid
  · exact hprev k hlt c hc
  · have heq : k = cid := by omega
    subst heq; rw [hget] at hc; injection hc with h; subst h; exact hcl

/-! ## Hypothesis Specs and Zero-Cost `Prop` Combinators -/

inductive LitSpec where
  | le (lit : Int) (g : Nat) (la lb : LExpr)
  | lt (lit : Int) (g : Nat) (la lb : LExpr)

def LitSpec.lit : LitSpec → Int
  | .le l _ _ _ => l
  | .lt l _ _ _ => l

def LitSpec.holds (env : List Int) : LitSpec → Prop
  | .le _ _ la lb => la.denote env ≤ lb.denote env
  | .lt _ _ la lb => la.denote env < lb.denote env

theorem ls_le {env : List Int} (lit : Int) (g : Nat) (la lb : LExpr)
    (h : la.denote env ≤ lb.denote env) : (LitSpec.le lit g la lb).holds env := h

theorem ls_lt {env : List Int} (lit : Int) (g : Nat) (la lb : LExpr)
    (h : la.denote env < lb.denote env) : (LitSpec.lt lit g la lb).holds env := h

theorem ls_eq1 {env : List Int} (lit : Int) (g : Nat) (la lb : LExpr)
    (h : la.denote env = lb.denote env) : (LitSpec.le lit g la lb).holds env := by
  dsimp [LitSpec.holds]; rw [h]; exact Int.le_refl _

theorem ls_eq2 {env : List Int} (lit : Int) (g : Nat) (la lb : LExpr)
    (h : la.denote env = lb.denote env) : (LitSpec.le lit g lb la).holds env := by
  dsimp [LitSpec.holds]; rw [h]; exact Int.le_refl _

def LitListHolds (env : List Int) : List LitSpec → Prop
  | [] => True
  | s :: ss => s.holds env ∧ LitListHolds env ss

theorem ll_nil {env : List Int} : LitListHolds env [] := trivial
theorem ll_cons {env : List Int} {s : LitSpec} {ss : List LitSpec}
    (hs : s.holds env) (hss : LitListHolds env ss) : LitListHolds env (s :: ss) := ⟨hs, hss⟩

def AnyBranchHolds (env : List Int) : List (Int × List LitSpec) → Prop
  | [] => False
  | (_, ss) :: brs => LitListHolds env ss ∨ AnyBranchHolds env brs

theorem AnyBranchHolds_append {env : List Int} :
    ∀ {b1 b2 : List (Int × List LitSpec)},
      (AnyBranchHolds env b1 ∨ AnyBranchHolds env b2) → AnyBranchHolds env (b1 ++ b2)
  | [], _, Or.inl h => False.elim h
  | [], _, Or.inr h => h
  | _ :: _, _, Or.inl (Or.inl h) => Or.inl h
  | _ :: _, _, Or.inl (Or.inr h) => Or.inr (AnyBranchHolds_append (Or.inl h))
  | _ :: _, _, Or.inr h => Or.inr (AnyBranchHolds_append (Or.inr h))

theorem ab_single {env : List Int} (bl : Int) {ss : List LitSpec}
    (h : LitListHolds env ss) : AnyBranchHolds env [(bl, ss)] := Or.inl h

theorem ab_or {env : List Int} {P Q : Prop} {b1 b2 : List (Int × List LitSpec)}
    (h : P ∨ Q) (f1 : P → AnyBranchHolds env b1) (f2 : Q → AnyBranchHolds env b2) :
    AnyBranchHolds env (b1 ++ b2) :=
  match h with
  | Or.inl hp => AnyBranchHolds_append (Or.inl (f1 hp))
  | Or.inr hq => AnyBranchHolds_append (Or.inr (f2 hq))

inductive ClauseSpec where
  | unit (s : LitSpec)
  | disj (branches : List (Int × List LitSpec))

def AllSpecsHold (env : List Int) : List ClauseSpec → Prop
  | [] => True
  | .unit s :: cs => s.holds env ∧ AllSpecsHold env cs
  | .disj brs :: cs => AnyBranchHolds env brs ∧ AllSpecsHold env cs

theorem cs_nil {env : List Int} : AllSpecsHold env [] := trivial
theorem cs_unit {env : List Int} {s : LitSpec} {cs : List ClauseSpec}
    (hs : s.holds env) (hc : AllSpecsHold env cs) : AllSpecsHold env (.unit s :: cs) := ⟨hs, hc⟩
theorem cs_disj {env : List Int} {brs : List (Int × List LitSpec)} {cs : List ClauseSpec}
    (hb : AnyBranchHolds env brs) (hc : AllSpecsHold env cs) : AllSpecsHold env (.disj brs :: cs) :=
  ⟨hb, hc⟩

/-! ## Checking `LitSpec`, `ClauseSpec`, Tseitin, and Farkas Against Read-Only `PMap8` -/

def checkSLitSpec (nArith : Nat) (atoms : PMap8 (Int × List (Nat × Int))) : LitSpec → Bool
  | .le lit g la lb =>
      decide (0 < g) && decide (0 < lit) && decide (lit.natAbs ≤ nArith) &&
      match atoms.get? lit.natAbs with
      | some (k, cs) =>
          let (dk, dcs) := (LExpr.sub lb la).snorm
          decide (dk = (g : Int) * k) && svecIsZero (svecAdd dcs (svecScale (-(g : Int)) cs))
      | none => false
  | .lt lit g la lb =>
      decide (0 < g) && decide (lit < 0) && decide (lit.natAbs ≤ nArith) &&
      match atoms.get? lit.natAbs with
      | some (k, cs) =>
          let (dk, dcs) := (LExpr.sub la lb).snorm
          decide (dk = (g : Int) * k) && svecIsZero (svecAdd dcs (svecScale (-(g : Int)) cs))
      | none => false

private theorem mul_nonneg_cancel_pos {g : Nat} {x : Int} (hg : 0 < g)
    (h : 0 ≤ (g : Int) * x) : 0 ≤ x := by
  by_cases hge : 0 ≤ x
  · exact hge
  · have hx : x ≤ -1 := by omega
    have hm : (g : Int) * x ≤ (g : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hx (by omega)
    omega

theorem checkSLitSpec_sound (env : List Int) (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int))) (subs : PMap8 (List Int))
    {s : LitSpec} (hs : s.holds env) (hok : checkSLitSpec nArith atoms s = true) :
    arithLitEval (satomEval env atoms) s.lit = true ∧
    fullLitEval (satomEval env atoms) subs nArith s.lit = true := by
  cases s with
  | le lit g la lb =>
      dsimp only [LitSpec.lit]
      simp only [checkSLitSpec, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hg, hpos⟩, hle⟩, hm⟩
      cases hget : atoms.get? lit.natAbs with
      | none => simp [hget] at hm
      | some val =>
          rcases val with ⟨k, cs⟩
          simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hm
          have hns := LExpr.snorm_sound env (.sub lb la)
          simp only [LExpr.denote] at hns
          have hvd := svecDenote_of_isZero env hm.2
          rw [svecDenote_add, svecDenote_scale, Int.neg_mul] at hvd
          simp only [LitSpec.holds] at hs
          have hge : 0 ≤ (g : Int) * (k + svecDenote env cs) := by
            rw [Int.mul_add, ← hm.1]; omega
          have hkc : 0 ≤ k + svecDenote env cs := mul_nonneg_cancel_pos hg hge
          have hav : arithLitEval (satomEval env atoms) lit = true := by
            simp [arithLitEval, hpos, satomEval, hget, hkc]
          exact ⟨hav, by rw [fullLitEval_eq_arith _ _ _ hle]; exact hav⟩
  | lt lit g la lb =>
      dsimp only [LitSpec.lit]
      simp only [checkSLitSpec, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hg, hneg⟩, hle⟩, hm⟩
      cases hget : atoms.get? lit.natAbs with
      | none => simp [hget] at hm
      | some val =>
          rcases val with ⟨k, cs⟩
          simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hm
          have hns := LExpr.snorm_sound env (.sub la lb)
          simp only [LExpr.denote] at hns
          have hvd := svecDenote_of_isZero env hm.2
          rw [svecDenote_add, svecDenote_scale, Int.neg_mul] at hvd
          simp only [LitSpec.holds] at hs
          have hnkc : ¬(0 ≤ k + svecDenote env cs) := by
            intro hkc
            have hgp : 0 ≤ (g : Int) := by omega
            have hm1 : 0 ≤ (g : Int) * (k + svecDenote env cs) := Int.mul_nonneg hgp hkc
            rw [Int.mul_add, ← hm.1] at hm1; omega
          have hnp : ¬(0 < lit) := by omega
          have hav : arithLitEval (satomEval env atoms) lit = true := by
            simp [arithLitEval, hnp, satomEval, hget, hnkc]
          exact ⟨hav, by rw [fullLitEval_eq_arith _ _ _ hle]; exact hav⟩

def checkSLitList (nArith : Nat) (atoms : PMap8 (Int × List (Nat × Int))) : List LitSpec → Bool
  | [] => true
  | s :: ss => checkSLitSpec nArith atoms s && checkSLitList nArith atoms ss

theorem checkSLitList_all_true (env : List Int) (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int))) (subs : PMap8 (List Int)) :
    ∀ {ss : List LitSpec}, LitListHolds env ss → checkSLitList nArith atoms ss = true →
      (ss.map LitSpec.lit).all (arithLitEval (satomEval env atoms)) = true
  | [], _, _ => rfl
  | s :: ss, ⟨hs, hss⟩, hok => by
      simp only [checkSLitList, Bool.and_eq_true] at hok
      have h1 := (checkSLitSpec_sound env nArith atoms subs hs hok.1).1
      have h2 := checkSLitList_all_true env nArith atoms subs hss hok.2
      simp [h1, h2]

def checkSBranch (nArith : Nat) (atoms : PMap8 (Int × List (Nat × Int))) (subs : PMap8 (List Int)) :
    Int × List LitSpec → Bool
  | (bl, [s]) => decide (bl = s.lit) && checkSLitSpec nArith atoms s
  | (bl, ss) =>
      decide (0 < bl) && decide (nArith < bl.natAbs) &&
      checkSLitList nArith atoms ss &&
      match subs.get? bl.natAbs with
      | some lits => decide (lits = ss.map LitSpec.lit)
      | none => false

theorem checkSBranch_sound (env : List Int) (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int))) (subs : PMap8 (List Int))
    {br : Int × List LitSpec} (hh : LitListHolds env br.2)
    (hok : checkSBranch nArith atoms subs br = true) :
    fullLitEval (satomEval env atoms) subs nArith br.1 = true := by
  rcases br with ⟨bl, ss⟩
  cases ss with
  | nil =>
      simp only [checkSBranch, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hpos, hgt⟩, _⟩, hm⟩
      cases hget : subs.get? bl.natAbs with
      | none => simp [hget] at hm
      | some lits =>
          simp only [hget, decide_eq_true_eq] at hm
          have hnot : ¬(bl.natAbs ≤ nArith) := by omega
          unfold fullLitEval; dsimp only
          simp only [hnot, hpos, hget, hm, ↓reduceIte]; rfl
  | cons s1 rest =>
      cases rest with
      | nil =>
          simp only [checkSBranch, Bool.and_eq_true, decide_eq_true_eq] at hok
          dsimp only at hh ⊢; rw [hok.1]
          exact (checkSLitSpec_sound env nArith atoms subs hh.1 hok.2).2
      | cons s2 tail =>
          simp only [checkSBranch, Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨⟨hpos, hgt⟩, hll⟩, hm⟩
          cases hget : subs.get? bl.natAbs with
          | none => simp [hget] at hm
          | some lits =>
              simp only [hget, decide_eq_true_eq] at hm
              dsimp only at hh ⊢
              have hall := checkSLitList_all_true env nArith atoms subs hh hll
              have hnot : ¬(bl.natAbs ≤ nArith) := by omega
              unfold fullLitEval; dsimp only
              simp only [hnot, hpos, hget, hm, hall, ↓reduceIte]

def checkSBranches (nArith : Nat) (atoms : PMap8 (Int × List (Nat × Int)))
    (subs : PMap8 (List Int)) : List (Int × List LitSpec) → Bool
  | [] => true
  | b :: bs => checkSBranch nArith atoms subs b && checkSBranches nArith atoms subs bs

theorem checkSBranches_sound (env : List Int) (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int))) (subs : PMap8 (List Int)) :
    ∀ {brs : List (Int × List LitSpec)},
      AnyBranchHolds env brs → checkSBranches nArith atoms subs brs = true →
      evalClause (fullLitEval (satomEval env atoms) subs nArith) (brs.map Prod.fst) = true
  | [], h, _ => False.elim h
  | b :: bs, h, hok => by
      simp only [checkSBranches, Bool.and_eq_true] at hok
      cases h with
      | inl hb =>
          have h1 := checkSBranch_sound env nArith atoms subs hb hok.1
          simp [evalClause, h1]
      | inr hbs =>
          have h2 := checkSBranches_sound env nArith atoms subs hbs hok.2
          simp [evalClause, h2]

def verifySpecsAt (nArith : Nat) (atoms : PMap8 (Int × List (Nat × Int)))
    (subs : PMap8 (List Int)) (db : PMap8 (List Int)) :
    List ClauseSpec → Nat → Option Nat
  | [], cid => some cid
  | .unit s :: cs, cid =>
      match db.get? cid with
      | some cl =>
          if decide (cl = [s.lit]) && checkSLitSpec nArith atoms s then
            withNextCid cid fun cid' => verifySpecsAt nArith atoms subs db cs cid'
          else none
      | none => none
  | .disj brs :: cs, cid =>
      match db.get? cid with
      | some cl =>
          if decide (cl = brs.map Prod.fst) && checkSBranches nArith atoms subs brs then
            withNextCid cid fun cid' => verifySpecsAt nArith atoms subs db cs cid'
          else none
      | none => none

theorem verifySpecsAt_sound (env : List Int) (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int))) (subs : PMap8 (List Int)) (db : PMap8 (List Int)) :
    ∀ {cs : List ClauseSpec} {cid cid' : Nat},
      AllSpecsHold env cs →
      DbPrefixValid (fullLitEval (satomEval env atoms) subs nArith) db cid →
      verifySpecsAt nArith atoms subs db cs cid = some cid' →
      DbPrefixValid (fullLitEval (satomEval env atoms) subs nArith) db cid'
  | [], _, _, _, hdb, hok => by simp [verifySpecsAt] at hok; subst hok; exact hdb
  | .unit s :: cs, cid, _, ⟨hs, hcs⟩, hdb, hok => by
      unfold verifySpecsAt at hok
      cases hget : db.get? cid with
      | none => simp [hget] at hok
      | some cl =>
          simp only [hget] at hok
          split at hok
          · rename_i hchk
            rw [withNextCid_eq] at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            have h1 := (checkSLitSpec_sound env nArith atoms subs hs hchk.2).2
            have hcl : evalClause (fullLitEval (satomEval env atoms) subs nArith) cl = true := by
              rw [hchk.1]; simp [evalClause, h1]
            exact verifySpecsAt_sound env nArith atoms subs db hcs
              (dbPrefixValid_step hdb hget hcl) hok
          · simp at hok
  | .disj brs :: cs, cid, _, ⟨hb, hcs⟩, hdb, hok => by
      unfold verifySpecsAt at hok
      cases hget : db.get? cid with
      | none => simp [hget] at hok
      | some cl =>
          simp only [hget] at hok
          split at hok
          · rename_i hchk
            rw [withNextCid_eq] at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            have h1 := checkSBranches_sound env nArith atoms subs hb hchk.2
            rw [← hchk.1] at h1
            exact verifySpecsAt_sound env nArith atoms subs db hcs
              (dbPrefixValid_step hdb hget h1) hok
          · simp at hok

private theorem list_all_mem_true {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {a : α}, xs.all p = true → a ∈ xs → p a = true
  | [], _, _, hm => nomatch hm
  | _ :: _, _, hall, hm => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      cases hm with
      | head => exact hall.1
      | tail _ hmem => exact list_all_mem_true p hall.2 hmem

inductive TimpTree where
  | nil
  | leaf (tv : Nat) (alit : Int)
  | node (l r : TimpTree)

def verifyTimpDirect (nArith : Nat) (subs : PMap8 (List Int)) (db : PMap8 (List Int)) :
    TimpTree → Nat → Option Nat
  | .nil, cid => some cid
  | .node l r, cid =>
      match verifyTimpDirect nArith subs db l cid with
      | some cid1 => verifyTimpDirect nArith subs db r cid1
      | none => none
  | .leaf tv alit, cid =>
      if decide (nArith < tv) && decide (alit.natAbs ≤ nArith) then
        match db.get? cid, subs.get? tv with
        | some cl, some lits =>
            if decide (cl = [-(tv : Int), alit]) && decide (alit ∈ lits) then
              withNextCid cid fun cid' => some cid'
            else none
        | _, _ => none
      else none

theorem verifyTimpDirect_sound (av : Nat → Bool) (nArith : Nat)
    (subs : PMap8 (List Int)) (db : PMap8 (List Int)) :
    ∀ (t : TimpTree) {cid cid' : Nat},
      DbPrefixValid (fullLitEval av subs nArith) db cid →
      verifyTimpDirect nArith subs db t cid = some cid' →
      DbPrefixValid (fullLitEval av subs nArith) db cid'
  | .nil, _, _, hdb, hok => by simp [verifyTimpDirect] at hok; subst hok; exact hdb
  | .node l r, cid, _, hdb, hok => by
      simp only [verifyTimpDirect] at hok
      cases hl : verifyTimpDirect nArith subs db l cid with
      | none => simp [hl] at hok
      | some cid1 =>
          simp only [hl] at hok
          exact verifyTimpDirect_sound av nArith subs db r
            (verifyTimpDirect_sound av nArith subs db l hdb hl) hok
  | .leaf tv alit, cid, _, hdb, hok => by
      unfold verifyTimpDirect at hok
      split at hok
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨htv, halit⟩
        cases hget : db.get? cid with
        | none => simp [hget] at hok
        | some cl =>
            cases hsub : subs.get? tv with
            | none => simp [hget, hsub] at hok
            | some lits =>
                simp only [hget, hsub] at hok
                split at hok
                · rename_i hchk
                  rw [withNextCid_eq] at hok
                  simp only [Option.some.injEq] at hok; subst hok
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
                  have hcl : evalClause (fullLitEval av subs nArith) cl = true := by
                    rw [hchk.1]; simp only [evalClause, Bool.or_false]
                    have habs : (-(tv : Int)).natAbs = tv := by
                      rw [Int.natAbs_neg, Int.natAbs_natCast]
                    have hnot_le : ¬(tv ≤ nArith) := by omega
                    have hnot_pos : ¬(0 < -(tv : Int)) := by omega
                    have h1 : fullLitEval av subs nArith (-(tv : Int)) =
                        !(lits.all (arithLitEval av)) := by
                      unfold fullLitEval; dsimp only; rw [habs]
                      simp only [hnot_le, hsub, hnot_pos, ↓reduceIte]
                    rw [h1, fullLitEval_eq_arith av subs nArith halit]
                    cases hall : lits.all (arithLitEval av) with
                    | false => rfl
                    | true =>
                        have hpa := list_all_mem_true (arithLitEval av) hall hchk.2
                        simp [hpa]
                  exact dbPrefixValid_step hdb hget hcl
                · simp at hok
      · simp at hok

def accumSFarkas (nArith : Nat) (atoms : PMap8 (Int × List (Nat × Int))) :
    List Int → List Nat → Int → List (Nat × Int) → Option (Int × List (Nat × Int))
  | [], [], kAcc, vAcc => some (kAcc, vAcc)
  | lit :: ls, w :: ws, kAcc, vAcc =>
      match lit == 0, Nat.ble lit.natAbs nArith with
      | false, true =>
          match atoms.get? lit.natAbs with
          | some (k, cs) =>
              match lit with
              | .ofNat _ =>
                  let kNext := strictInt (kAcc + (w : Int) * (-k - 1))
                  let vNext := svecAdd vAcc (svecScale (-(w : Int)) cs)
                  accumSFarkas nArith atoms ls ws kNext vNext
              | .negSucc _ =>
                  let kNext := strictInt (kAcc + (w : Int) * k)
                  let vNext := svecAdd vAcc (svecScale (w : Int) cs)
                  accumSFarkas nArith atoms ls ws kNext vNext
          | none => none
      | _, _ => none
  | _, _, _, _ => none

theorem accumSFarkas_sound (env : List Int) (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int))) (subs : PMap8 (List Int)) :
    ∀ {cl : List Int} {ws : List Nat} {kAcc kOut : Int} {vAcc vOut : List (Nat × Int)},
      evalClause (fullLitEval (satomEval env atoms) subs nArith) cl = false →
      0 ≤ kAcc + svecDenote env vAcc →
      accumSFarkas nArith atoms cl ws kAcc vAcc = some (kOut, vOut) →
      0 ≤ kOut + svecDenote env vOut
  | [], [], _, _, _, _, _, hacc, hok => by
      simp [accumSFarkas] at hok; rcases hok with ⟨rfl, rfl⟩; exact hacc
  | [], _ :: _, _, _, _, _, _, _, hok => by simp [accumSFarkas] at hok
  | _ :: _, [], _, _, _, _, _, _, hok => by simp [accumSFarkas] at hok
  | lit :: ls, w :: ws, kAcc, _, vAcc, _, hcl, hacc, hok => by
      simp only [evalClause, Bool.or_eq_false_iff] at hcl
      unfold accumSFarkas at hok
      cases h0 : (lit == 0)
      · cases hble : Nat.ble lit.natAbs nArith
        · simp [h0, hble] at hok
        · simp only [h0, hble] at hok
          have hle : lit.natAbs ≤ nArith := Nat.le_of_ble_eq_true hble
          have hfl := hcl.1
          rw [fullLitEval_eq_arith _ _ _ hle] at hfl
          cases hget : atoms.get? lit.natAbs with
          | none => simp [hget] at hok
          | some val =>
              rcases val with ⟨k, cs⟩
              simp only [hget] at hok
              cases lit with
              | ofNat n =>
                  dsimp only at hok
                  have hn0 : n ≠ 0 := by simp [beq_eq_false_iff_ne] at h0; exact h0
                  have hpos : 0 < (Int.ofNat n) := by simp; omega
                  simp only [arithLitEval, hpos, ↓reduceIte, satomEval, hget,
                    decide_eq_false_iff_not] at hfl
                  have hneg_ineq : 0 ≤ (-k - 1) - svecDenote env cs := by omega
                  have hmul : 0 ≤ (w : Int) * ((-k - 1) - svecDenote env cs) :=
                    Int.mul_nonneg (Int.natCast_nonneg w) hneg_ineq
                  rw [Int.mul_sub] at hmul
                  have hstep : 0 ≤ strictInt (kAcc + (w : Int) * (-k - 1)) +
                      svecDenote env (svecAdd vAcc (svecScale (-(w : Int)) cs)) := by
                    rw [strictInt_eq, svecDenote_add, svecDenote_scale, Int.neg_mul]; omega
                  exact accumSFarkas_sound env nArith atoms subs hcl.2 hstep hok
              | negSucc n =>
                  dsimp only at hok
                  have hnot_pos : ¬(0 < Int.negSucc n) := by omega
                  simp only [arithLitEval, hnot_pos, ↓reduceIte, Bool.not_eq_false',
                    satomEval, hget, decide_eq_true_eq] at hfl
                  have hmul : 0 ≤ (w : Int) * (k + svecDenote env cs) :=
                    Int.mul_nonneg (Int.natCast_nonneg w) hfl
                  rw [Int.mul_add] at hmul
                  have hstep : 0 ≤ strictInt (kAcc + (w : Int) * k) +
                      svecDenote env (svecAdd vAcc (svecScale (w : Int) cs)) := by
                    rw [strictInt_eq, svecDenote_add, svecDenote_scale]; omega
                  exact accumSFarkas_sound env nArith atoms subs hcl.2 hstep hok
      · simp [h0] at hok

inductive FkTree where
  | nil
  | leaf (ws : List Nat)
  | node (l r : FkTree)

def verifyFkDirect (nArith : Nat) (atoms : PMap8 (Int × List (Nat × Int)))
    (db : PMap8 (List Int)) : FkTree → Nat → Option Nat
  | .nil, cid => some cid
  | .node l r, cid =>
      match verifyFkDirect nArith atoms db l cid with
      | some cid1 => verifyFkDirect nArith atoms db r cid1
      | none => none
  | .leaf ws, cid =>
      match db.get? cid with
      | some cl =>
          match accumSFarkas nArith atoms cl ws 0 [] with
          | some (kOut, vOut) =>
              match kOut with
              | .negSucc _ =>
                  match svecIsZero vOut with
                  | true => withNextCid cid fun cid' => some cid'
                  | false => none
              | .ofNat _ => none
          | none => none
      | none => none

theorem verifyFkDirect_sound (env : List Int) (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int))) (subs : PMap8 (List Int)) (db : PMap8 (List Int)) :
    ∀ (t : FkTree) {cid cid' : Nat},
      DbPrefixValid (fullLitEval (satomEval env atoms) subs nArith) db cid →
      verifyFkDirect nArith atoms db t cid = some cid' →
      DbPrefixValid (fullLitEval (satomEval env atoms) subs nArith) db cid'
  | .nil, _, _, hdb, hok => by simp [verifyFkDirect] at hok; subst hok; exact hdb
  | .node l r, cid, _, hdb, hok => by
      simp only [verifyFkDirect] at hok
      cases hl : verifyFkDirect nArith atoms db l cid with
      | none => simp [hl] at hok
      | some cid1 =>
          simp only [hl] at hok
          exact verifyFkDirect_sound env nArith atoms subs db r
            (verifyFkDirect_sound env nArith atoms subs db l hdb hl) hok
  | .leaf ws, cid, _, hdb, hok => by
      unfold verifyFkDirect at hok
      cases hget : db.get? cid with
      | none => simp [hget] at hok
      | some cl =>
          simp only [hget] at hok
          cases hacc : accumSFarkas nArith atoms cl ws 0 [] with
          | none => simp [hacc] at hok
          | some kv =>
              rcases kv with ⟨kOut, vOut⟩
              simp only [hacc] at hok
              cases kOut with
              | ofNat _ => simp at hok
              | negSucc n =>
                  dsimp only at hok
                  cases hz : svecIsZero vOut
                  · simp [hz] at hok
                  · simp only [hz, withNextCid_eq, Option.some.injEq] at hok; subst hok
                    have hcl : evalClause (fullLitEval (satomEval env atoms) subs nArith) cl = true := by
                      cases hev : evalClause (fullLitEval (satomEval env atoms) subs nArith) cl with
                      | true => rfl
                      | false =>
                          have hnn := accumSFarkas_sound env nArith atoms subs hev
                            (by simp [svecDenote]) hacc
                          rw [svecDenote_of_isZero env hz] at hnn
                          omega
                    exact dbPrefixValid_step hdb hget hcl

/-! ## Persistent-Level-0 (`F0`) Bounded-Prefix Hinted-RUP Against `PMap8` -/

def litKey : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * (n + 1) + 1

theorem litKey_inj {l1 l2 : Int} (_h1 : l1 ≠ 0) (_h2 : l2 ≠ 0)
    (heq : litKey l1 = litKey l2) : l1 = l2 := by
  cases l1 <;> cases l2 <;>
    simp only [litKey, Int.ofNat_eq_natCast, Int.negSucc_eq] at heq ⊢ <;> omega

def FSetValid (fev : Int → Bool) (F : PMap Unit) : Prop :=
  ∀ lit : Int, lit ≠ 0 → F.get? (litKey lit) = some () → fev lit = false

theorem fsetValid_empty (fev : Int → Bool) : FSetValid fev PMap.empty := by
  intro _ _ h; simp [PMap.get?] at h

theorem fsetValid_insert {fev : Int → Bool} {F : PMap Unit}
    (hF : FSetValid fev F) {u : Int} (hu0 : u ≠ 0) (hfu : fev u = false) :
    FSetValid fev (F.insertUnit (litKey u)) := by
  intro lit hlit hget
  rcases PMap.get?_insertUnitFuel_cases 16 F (litKey u) (litKey lit) hget with heq | hmem
  · rw [litKey_inj hlit hu0 heq]; exact hfu
  · exact hF lit hlit hmem

def negIntStrict : Int → Int
  | .ofNat 0 => .ofNat 0
  | .ofNat (n + 1) => .negSucc n
  | .negSucc n => .ofNat (Nat.succ n)

theorem negIntStrict_eq (u : Int) : negIntStrict u = -u := by
  cases u with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

def insertFalsifiedUnit : List Int → PMap Unit → Option (PMap Unit)
  | [], F => some F
  | l :: ls, F =>
      match l == 0 with
      | true => none
      | false =>
          withStrictPMap (F.insertUnit (litKey l)) fun F' => insertFalsifiedUnit ls F'

theorem insertFalsifiedUnit_sound (fev : Int → Bool) :
    ∀ (cl : List Int) {F F' : PMap Unit},
      evalClause fev cl = false →
      FSetValid fev F →
      insertFalsifiedUnit cl F = some F' →
      FSetValid fev F'
  | [], _, _, _, hF, hok => by simp [insertFalsifiedUnit] at hok; subst hok; exact hF
  | l :: ls, F, _, hcl, hF, hok => by
      simp only [evalClause, Bool.or_eq_false_iff] at hcl
      unfold insertFalsifiedUnit at hok
      cases h0 : (l == 0)
      · simp only [h0, withStrictPMap_eq] at hok
        have hne : l ≠ 0 := by simp [beq_eq_false_iff_ne] at h0; exact h0
        exact insertFalsifiedUnit_sound fev ls hcl.2 (fsetValid_insert hF hne hcl.1) hok
      · simp [h0] at hok

def scanUnitClause (F : PMap Unit) : List Int → Option Int → Option (Option Int)
  | [], acc => some acc
  | l :: ls, acc =>
      match l == 0 with
      | true => none
      | false =>
          match F.get? (litKey l) with
          | some () => scanUnitClause F ls acc
          | none =>
              match acc with
              | none => scanUnitClause F ls (some l)
              | some _ => none

def ScanInv (fev : Int → Bool) (c : List Int) : Option Int → Prop
  | none => evalClause fev c = true
  | some u => u ≠ 0 ∧ (fev u = true ∨ evalClause fev c = true)

def ScanOut (fev : Int → Bool) : Option Int → Prop
  | none => False
  | some u => u ≠ 0 ∧ fev u = true

theorem scanUnitClause_sound {fev : Int → Bool} {F : PMap Unit} (hF : FSetValid fev F) :
    ∀ (c : List Int) (acc : Option Int) {out : Option Int},
      ScanInv fev c acc →
      scanUnitClause F c acc = some out →
      ScanOut fev out
  | [], none, _, hinv, hok => by
      simp [scanUnitClause] at hok; subst hok; simp [ScanInv, evalClause] at hinv
  | [], some _, _, hinv, hok => by
      simp [scanUnitClause] at hok; subst hok; simp [ScanInv, evalClause] at hinv; exact hinv
  | l :: ls, acc, _, hinv, hok => by
      unfold scanUnitClause at hok
      cases h0 : (l == 0)
      · simp only [h0] at hok
        have hne : l ≠ 0 := by simp [beq_eq_false_iff_ne] at h0; exact h0
        cases hget : F.get? (litKey l) with
        | some u =>
            cases u; simp only [hget] at hok
            have hfl := hF l hne hget
            have hinv' : ScanInv fev ls acc := by
              cases acc <;> (simp [ScanInv, evalClause, hfl] at hinv ⊢; exact hinv)
            exact scanUnitClause_sound hF ls acc hinv' hok
        | none =>
            simp only [hget] at hok
            cases acc with
            | some _ => simp at hok
            | none =>
                simp only [ScanInv, evalClause, Bool.or_eq_true] at hinv
                exact scanUnitClause_sound hF ls (some l) ⟨hne, hinv⟩ hok
      · simp [h0] at hok

inductive HintBatchRes where
  | failed
  | cont (F : PMap Unit)
  | provedFalse

def HintBatchValid (fev : Int → Bool) : HintBatchRes → Prop
  | .failed => True
  | .cont F' => FSetValid fev F'
  | .provedFalse => False

def runHintNats (db : PMap8 (List Int)) (cid : Nat) : List Nat → PMap Unit → HintBatchRes
  | [], F => .cont F
  | hid :: hids, F =>
      match Nat.ble (Nat.succ hid) cid with
      | false => .failed
      | true =>
          match db.get? hid with
          | none => .failed
          | some c =>
              match scanUnitClause F c none with
              | some none => .provedFalse
              | some (some u) =>
                  withStrictPMap (F.insertUnit (litKey (negIntStrict u))) fun F' =>
                    runHintNats db cid hids F'
              | none => .failed

theorem runHintNats_sound (av : Nat → Bool) (subs : PMap8 (List Int)) (nArith : Nat)
    {db : PMap8 (List Int)} {cid : Nat}
    (hdb : DbPrefixValid (fullLitEval av subs nArith) db cid) :
    ∀ (hids : List Nat) {F : PMap Unit},
      FSetValid (fullLitEval av subs nArith) F →
      HintBatchValid (fullLitEval av subs nArith) (runHintNats db cid hids F)
  | [], _, hF => hF
  | hid :: hids, F, hF => by
      unfold runHintNats
      cases hble : Nat.ble (Nat.succ hid) cid
      · trivial
      · have hlt : hid < cid := Nat.le_of_ble_eq_true hble
        cases hget : db.get? hid with
        | none => trivial
        | some c =>
            dsimp only
            have hc_true := hdb hid hlt c hget
            cases hscan : scanUnitClause F c none with
            | none => trivial
            | some res =>
                have hs := scanUnitClause_sound hF c none hc_true hscan
                cases res with
                | none => exact hs
                | some u =>
                    dsimp only; rw [withStrictPMap_eq, negIntStrict_eq]
                    have hnu0 : -u ≠ 0 := by have := hs.1; omega
                    have hnu : fullLitEval av subs nArith (-u) = false := by
                      rw [fullLitEval_neg av subs nArith hs.1, hs.2]; rfl
                    exact runHintNats_sound av subs nArith hdb hids
                      (fsetValid_insert hF hnu0 hnu)

inductive RupState where
  | failed
  | idle (cid : Nat) (F0 : PMap Unit)
  | inClause (cid : Nat) (F0 : PMap Unit) (F : PMap Unit)
  | inFinal (cid : Nat) (F : PMap Unit)
  | provedGlobalFalse

def RupStateValid (fev : Int → Bool) (db : PMap8 (List Int)) : RupState → Prop
  | .failed => True
  | .idle cid F0 => DbPrefixValid fev db cid ∧ FSetValid fev F0
  | .inClause cid F0 F =>
      DbPrefixValid fev db cid ∧ FSetValid fev F0 ∧
      ∃ cl, db.get? cid = some cl ∧ (evalClause fev cl = true ∨ FSetValid fev F)
  | .inFinal cid F =>
      DbPrefixValid fev db cid ∧ FSetValid fev F
  | .provedGlobalFalse => False

inductive RupTree where
  | learnG (hids : List Nat)
  | step1 (hids : List Nat)
  | startCl
  | contH (hids : List Nat)
  | endCl (hids : List Nat)
  | startFin
  | endFin (hids : List Nat)
  | node (l r : RupTree)

def verifyRupDirect (db : PMap8 (List Int)) : RupTree → RupState → RupState
  | .node l r, st =>
      match verifyRupDirect db l st with
      | .failed => .failed
      | .provedGlobalFalse => .provedGlobalFalse
      | .idle cid F0 => verifyRupDirect db r (.idle cid F0)
      | .inClause cid F0 F => verifyRupDirect db r (.inClause cid F0 F)
      | .inFinal cid F => verifyRupDirect db r (.inFinal cid F)
  | .learnG hids, .idle cid F0 =>
      match runHintNats db cid hids F0 with
      | .cont F0' => .idle cid F0'
      | .provedFalse => .provedGlobalFalse
      | .failed => .failed
  | .step1 hids, .idle cid F0 =>
      match db.get? cid with
      | some cl =>
          match insertFalsifiedUnit cl F0 with
          | some F =>
              match runHintNats db cid hids F with
              | .provedFalse => withNextCid cid fun cid' => .idle cid' F0
              | _ => .failed
          | none => .failed
      | none => .failed
  | .startCl, .idle cid F0 =>
      match db.get? cid with
      | some cl =>
          match insertFalsifiedUnit cl F0 with
          | some F => .inClause cid F0 F
          | none => .failed
      | none => .failed
  | .contH hids, .inClause cid F0 F =>
      match runHintNats db cid hids F with
      | .cont F' => .inClause cid F0 F'
      | .provedFalse => withNextCid cid fun cid' => .idle cid' F0
      | .failed => .failed
  | .contH hids, .inFinal cid F =>
      match runHintNats db cid hids F with
      | .cont F' => .inFinal cid F'
      | .provedFalse => .provedGlobalFalse
      | .failed => .failed
  | .endCl hids, .inClause cid F0 F =>
      match runHintNats db cid hids F with
      | .provedFalse => withNextCid cid fun cid' => .idle cid' F0
      | _ => .failed
  | .startFin, .idle cid F0 => .inFinal cid F0
  | .endFin hids, .inFinal cid F =>
      match runHintNats db cid hids F with
      | .provedFalse => .provedGlobalFalse
      | _ => .failed
  | _, _ => .failed

theorem verifyRupDirect_sound (av : Nat → Bool) (subs : PMap8 (List Int)) (nArith : Nat)
    (db : PMap8 (List Int)) :
    ∀ (t : RupTree) (st : RupState),
      RupStateValid (fullLitEval av subs nArith) db st →
      RupStateValid (fullLitEval av subs nArith) db (verifyRupDirect db t st)
  | .node l r, st, hst => by
      simp only [verifyRupDirect]
      have hl := verifyRupDirect_sound av subs nArith db l st hst
      cases hrl : verifyRupDirect db l st with
      | failed => trivial
      | provedGlobalFalse => rw [hrl] at hl; exact hl
      | idle cid F0 => rw [hrl] at hl; exact verifyRupDirect_sound av subs nArith db r _ hl
      | inClause cid F0 F => rw [hrl] at hl; exact verifyRupDirect_sound av subs nArith db r _ hl
      | inFinal cid F => rw [hrl] at hl; exact verifyRupDirect_sound av subs nArith db r _ hl
  | .learnG hids, .idle cid F0, ⟨hdb, hF0⟩ => by
      unfold verifyRupDirect
      have hs := runHintNats_sound av subs nArith hdb hids hF0
      cases hrb : runHintNats db cid hids F0 with
      | failed => trivial
      | cont F0' => dsimp only; rw [hrb] at hs; exact ⟨hdb, hs⟩
      | provedFalse => dsimp only; rw [hrb] at hs; exact hs
  | .learnG _, .failed, _ => trivial
  | .learnG _, .inClause _ _ _, _ => trivial
  | .learnG _, .inFinal _ _, _ => trivial
  | .learnG _, .provedGlobalFalse, _ => trivial
  | .step1 hids, .idle cid F0, ⟨hdb, hF0⟩ => by
      let fev := fullLitEval av subs nArith
      unfold verifyRupDirect
      cases hget : db.get? cid with
      | none => trivial
      | some cl =>
          dsimp only
          cases hins : insertFalsifiedUnit cl F0 with
          | none => trivial
          | some F =>
              dsimp only
              cases hrb : runHintNats db cid hids F with
              | failed => trivial
              | cont _ => trivial
              | provedFalse =>
                  dsimp only; rw [withNextCid_eq]
                  have hcl : evalClause fev cl = true := by
                    cases hev : evalClause fev cl with
                    | true => rfl
                    | false =>
                        have hF := insertFalsifiedUnit_sound fev cl hev hF0 hins
                        have hs := runHintNats_sound av subs nArith hdb hids hF
                        rw [hrb] at hs; exact False.elim hs
                  exact ⟨dbPrefixValid_step hdb hget hcl, hF0⟩
  | .step1 _, .failed, _ => trivial
  | .step1 _, .inClause _ _ _, _ => trivial
  | .step1 _, .inFinal _ _, _ => trivial
  | .step1 _, .provedGlobalFalse, _ => trivial
  | .startCl, .idle cid F0, ⟨hdb, hF0⟩ => by
      let fev := fullLitEval av subs nArith
      unfold verifyRupDirect
      cases hget : db.get? cid with
      | none => trivial
      | some cl =>
          dsimp only
          cases hins : insertFalsifiedUnit cl F0 with
          | none => trivial
          | some F =>
              dsimp only
              have hdisj : evalClause fev cl = true ∨ FSetValid fev F := by
                cases hev : evalClause fev cl with
                | true => exact Or.inl rfl
                | false => exact Or.inr (insertFalsifiedUnit_sound fev cl hev hF0 hins)
              exact ⟨hdb, hF0, cl, hget, hdisj⟩
  | .startCl, .failed, _ => trivial
  | .startCl, .inClause _ _ _, _ => trivial
  | .startCl, .inFinal _ _, _ => trivial
  | .startCl, .provedGlobalFalse, _ => trivial
  | .contH hids, .inClause cid F0 F, ⟨hdb, hF0, cl, hget, hdisj⟩ => by
      let fev := fullLitEval av subs nArith
      unfold verifyRupDirect
      cases hrb : runHintNats db cid hids F with
      | failed => trivial
      | cont F' =>
          dsimp only
          have hdisj' : evalClause fev cl = true ∨ FSetValid fev F' := by
            cases hdisj with
            | inl ht => exact Or.inl ht
            | inr hF =>
                have hs := runHintNats_sound av subs nArith hdb hids hF
                rw [hrb] at hs; exact Or.inr hs
          exact ⟨hdb, hF0, cl, hget, hdisj'⟩
      | provedFalse =>
          dsimp only; rw [withNextCid_eq]
          have hcl : evalClause fev cl = true := by
            cases hdisj with
            | inl ht => exact ht
            | inr hF =>
                have hs := runHintNats_sound av subs nArith hdb hids hF
                rw [hrb] at hs; exact False.elim hs
          exact ⟨dbPrefixValid_step hdb hget hcl, hF0⟩
  | .contH hids, .inFinal cid F, ⟨hdb, hF⟩ => by
      unfold verifyRupDirect
      have hs := runHintNats_sound av subs nArith hdb hids hF
      cases hrb : runHintNats db cid hids F with
      | failed => trivial
      | cont F' => dsimp only; rw [hrb] at hs; exact ⟨hdb, hs⟩
      | provedFalse => dsimp only; rw [hrb] at hs; exact hs
  | .contH _, .failed, _ => trivial
  | .contH _, .idle _ _, _ => trivial
  | .contH _, .provedGlobalFalse, _ => trivial
  | .endCl hids, .inClause cid F0 F, ⟨hdb, hF0, cl, hget, hdisj⟩ => by
      let fev := fullLitEval av subs nArith
      unfold verifyRupDirect
      cases hrb : runHintNats db cid hids F with
      | failed => trivial
      | cont _ => trivial
      | provedFalse =>
          dsimp only; rw [withNextCid_eq]
          have hcl : evalClause fev cl = true := by
            cases hdisj with
            | inl ht => exact ht
            | inr hF =>
                have hs := runHintNats_sound av subs nArith hdb hids hF
                rw [hrb] at hs; exact False.elim hs
          exact ⟨dbPrefixValid_step hdb hget hcl, hF0⟩
  | .endCl _, .failed, _ => trivial
  | .endCl _, .idle _ _, _ => trivial
  | .endCl _, .inFinal _ _, _ => trivial
  | .endCl _, .provedGlobalFalse, _ => trivial
  | .startFin, .idle cid F0, ⟨hdb, hF0⟩ => ⟨hdb, hF0⟩
  | .startFin, .failed, _ => trivial
  | .startFin, .inClause _ _ _, _ => trivial
  | .startFin, .inFinal _ _, _ => trivial
  | .startFin, .provedGlobalFalse, _ => trivial
  | .endFin hids, .inFinal cid F, ⟨hdb, hF⟩ => by
      unfold verifyRupDirect
      have hs := runHintNats_sound av subs nArith hdb hids hF
      cases hrb : runHintNats db cid hids F with
      | failed => trivial
      | cont _ => trivial
      | provedFalse => dsimp only; rw [hrb] at hs; exact hs
  | .endFin _, .failed, _ => trivial
  | .endFin _, .idle _ _, _ => trivial
  | .endFin _, .inClause _ _ _, _ => trivial
  | .endFin _, .provedGlobalFalse, _ => trivial

def checkDirectCert (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int)))
    (subs db : PMap8 (List Int))
    (timpsT : TimpTree) (fksT : FkTree) (rupsT : RupTree)
    (specs : List ClauseSpec) : Bool :=
  match verifySpecsAt nArith atoms subs db specs 0 with
  | none => false
  | some cid1 =>
      match verifyTimpDirect nArith subs db timpsT cid1 with
      | none => false
      | some cid2 =>
          match verifyFkDirect nArith atoms db fksT cid2 with
          | none => false
          | some cid3 =>
              match verifyRupDirect db rupsT (.idle cid3 PMap.empty) with
              | .provedGlobalFalse => true
              | _ => false

theorem farkas_rup_direct_contra
    {env : List Int}
    {specs : List ClauseSpec}
    (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int)))
    (subs db : PMap8 (List Int))
    (timpsT : TimpTree) (fksT : FkTree) (rupsT : RupTree)
    (h_hyps : AllSpecsHold env specs)
    (h_ok : checkDirectCert nArith atoms subs db timpsT fksT rupsT specs = true := by rfl) :
    False := by
  unfold checkDirectCert at h_ok
  cases h1 : verifySpecsAt nArith atoms subs db specs 0 with
  | none => simp [h1] at h_ok
  | some cid1 =>
      simp only [h1] at h_ok
      have hdb1 := verifySpecsAt_sound env nArith atoms subs db h_hyps (dbPrefixValid_zero _ db) h1
      cases h2 : verifyTimpDirect nArith subs db timpsT cid1 with
      | none => simp [h2] at h_ok
      | some cid2 =>
          simp only [h2] at h_ok
          have hdb2 := verifyTimpDirect_sound (satomEval env atoms) nArith subs db timpsT hdb1 h2
          cases h3 : verifyFkDirect nArith atoms db fksT cid2 with
          | none => simp [h3] at h_ok
          | some cid3 =>
              simp only [h3] at h_ok
              have hdb3 := verifyFkDirect_sound env nArith atoms subs db fksT hdb2 h3
              have h4 := verifyRupDirect_sound (satomEval env atoms) subs nArith db rupsT
                (.idle cid3 PMap.empty) ⟨hdb3, fsetValid_empty _⟩
              cases hr : verifyRupDirect db rupsT (.idle cid3 PMap.empty) with
              | provedGlobalFalse => rw [hr] at h4; exact h4
              | _ => simp [hr] at h_ok

/-! ## Linear Checkpoint Chunking Extensions (`O(1)` Peak RSS Per Chunk, Zero Hint Overhead) -/

def pmapUnitEq : PMap Unit → PMap Unit → Bool
  | .empty, .empty => true
  | .node none l1 r1, .node none l2 r2 => pmapUnitEq l1 l2 && pmapUnitEq r1 r2
  | .node (some _) l1 r1, .node (some _) l2 r2 => pmapUnitEq l1 l2 && pmapUnitEq r1 r2
  | _, _ => false

theorem pmapUnitEq_sound {m1 m2 : PMap Unit} (h : pmapUnitEq m1 m2 = true) : m1 = m2 := by
  induction m1 generalizing m2 with
  | empty =>
      cases m2 with
      | empty => rfl
      | node _ _ _ => simp [pmapUnitEq] at h
  | node v1 l1 r1 ihl ihr =>
      cases m2 with
      | empty => simp [pmapUnitEq] at h
      | node v2 l2 r2 =>
          cases v1 with
          | none =>
              cases v2 with
              | none =>
                  simp only [pmapUnitEq, Bool.and_eq_true] at h
                  rw [ihl h.1, ihr h.2]
              | some _ => simp [pmapUnitEq] at h
          | some u1 =>
              cases v2 with
              | none => simp [pmapUnitEq] at h
              | some u2 =>
                  cases u1
                  cases u2
                  simp only [pmapUnitEq, Bool.and_eq_true] at h
                  rw [ihl h.1, ihr h.2]

def checkInitPrefix (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int)))
    (subs db : PMap8 (List Int))
    (timpsT : TimpTree) (fksT : FkTree)
    (specs : List ClauseSpec) (cidOut : Nat) : Bool :=
  match verifySpecsAt nArith atoms subs db specs 0 with
  | none => false
  | some cid1 =>
      match verifyTimpDirect nArith subs db timpsT cid1 with
      | none => false
      | some cid2 =>
          match verifyFkDirect nArith atoms db fksT cid2 with
          | none => false
          | some cid3 => Nat.beq cid3 cidOut

theorem checkInitPrefix_idle (env : List Int)
    {specs : List ClauseSpec}
    (nArith : Nat)
    (atoms : PMap8 (Int × List (Nat × Int)))
    (subs db : PMap8 (List Int))
    (timpsT : TimpTree) (fksT : FkTree) (cidOut : Nat)
    (h_hyps : AllSpecsHold env specs)
    (h_ok : checkInitPrefix nArith atoms subs db timpsT fksT specs cidOut = true := by rfl) :
    RupStateValid (fullLitEval (satomEval env atoms) subs nArith) db (.idle cidOut PMap.empty) := by
  refine ⟨?_, fsetValid_empty _⟩
  unfold checkInitPrefix at h_ok
  cases h1 : verifySpecsAt nArith atoms subs db specs 0 with
  | none => simp [h1] at h_ok
  | some cid1 =>
      simp only [h1] at h_ok
      have hdb1 := verifySpecsAt_sound env nArith atoms subs db h_hyps (dbPrefixValid_zero _ db) h1
      cases h2 : verifyTimpDirect nArith subs db timpsT cid1 with
      | none => simp [h2] at h_ok
      | some cid2 =>
          simp only [h2] at h_ok
          have hdb2 := verifyTimpDirect_sound (satomEval env atoms) nArith subs db timpsT hdb1 h2
          cases h3 : verifyFkDirect nArith atoms db fksT cid2 with
          | none => simp [h3] at h_ok
          | some cid3 =>
              simp only [h3, Nat.beq_eq] at h_ok
              subst h_ok
              exact verifyFkDirect_sound env nArith atoms subs db fksT hdb2 h3

def checkRupChunk (db : PMap8 (List Int)) (rupsT : RupTree)
    (cidIn : Nat) (F0In : PMap Unit) (cidOut : Nat) (F0Out : PMap Unit) : Bool :=
  match verifyRupDirect db rupsT (.idle cidIn F0In) with
  | .idle c' F' => Nat.beq c' cidOut && pmapUnitEq F' F0Out
  | _ => false

theorem checkRupChunk_sound {av : Nat → Bool} {subs : PMap8 (List Int)} {nArith : Nat}
    {db : PMap8 (List Int)} {rupsT : RupTree}
    {cidIn : Nat} {F0In : PMap Unit} {cidOut : Nat} {F0Out : PMap Unit}
    (hst : RupStateValid (fullLitEval av subs nArith) db (.idle cidIn F0In))
    (hok : checkRupChunk db rupsT cidIn F0In cidOut F0Out = true) :
    RupStateValid (fullLitEval av subs nArith) db (.idle cidOut F0Out) := by
  unfold checkRupChunk at hok
  have hs := verifyRupDirect_sound av subs nArith db rupsT (.idle cidIn F0In) hst
  cases hvr : verifyRupDirect db rupsT (.idle cidIn F0In) with
  | idle c' F' =>
      rw [hvr] at hok hs
      simp only [Bool.and_eq_true, Nat.beq_eq] at hok
      rw [← hok.1, ← pmapUnitEq_sound hok.2]
      exact hs
  | failed => rw [hvr] at hok; nomatch hok
  | inClause _ _ _ => rw [hvr] at hok; nomatch hok
  | inFinal _ _ => rw [hvr] at hok; nomatch hok
  | provedGlobalFalse => rw [hvr] at hok; nomatch hok

def checkRupFinChunk (db : PMap8 (List Int)) (rupsT : RupTree)
    (cidIn : Nat) (F0In : PMap Unit) : Bool :=
  match verifyRupDirect db rupsT (.idle cidIn F0In) with
  | .provedGlobalFalse => true
  | _ => false

theorem checkRupFinChunk_contra {av : Nat → Bool} {subs : PMap8 (List Int)} {nArith : Nat}
    {db : PMap8 (List Int)} {rupsT : RupTree} {cidIn : Nat} {F0In : PMap Unit}
    (hst : RupStateValid (fullLitEval av subs nArith) db (.idle cidIn F0In))
    (hok : checkRupFinChunk db rupsT cidIn F0In = true) : False := by
  unfold checkRupFinChunk at hok
  have hs := verifyRupDirect_sound av subs nArith db rupsT (.idle cidIn F0In) hst
  cases hvr : verifyRupDirect db rupsT (.idle cidIn F0In) with
  | provedGlobalFalse => rw [hvr] at hs; exact hs
  | failed => rw [hvr] at hok; nomatch hok
  | idle _ _ => rw [hvr] at hok; nomatch hok
  | inClause _ _ _ => rw [hvr] at hok; nomatch hok
  | inFinal _ _ => rw [hvr] at hok; nomatch hok

end TruthMines.AdditiveEFX
