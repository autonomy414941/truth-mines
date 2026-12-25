-- SPDX-License-Identifier: MIT
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Shared Vocabulary for the Boolean-Closure Oracle Separation

Defines the clocked binary stack model, coherent query machines, complete bounded
computation languages, complexity class presentations, and the oracle world predicates
used by `TruthMines.Results.BooleanOracle.Statement`.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle

open Finset Filter
open scoped BigOperators
noncomputable section

def yes (b : Bool) : ℝ := if b then 1 else 0

/-- Reading at most `T` bits of `u` suffices to force the answer of `f` at `u`. -/
def WitnessAt {U : Type*} (T : ℕ) (f : (U → Bool) → Bool) (u : U → Bool) : Prop :=
  ∃ s : Finset U, s.card ≤ T ∧
    ∀ v : U → Bool, (∀ a ∈ s, u a = v a) → f u = f v

def PositiveQuery {U : Type*} (T : ℕ) (f : (U → Bool) → Bool) : Prop :=
  ∀ u, f u = true → WitnessAt T f u

def FullQuery {U : Type*} (T : ℕ) (f : (U → Bool) → Bool) : Prop :=
  ∀ u, WitnessAt T f u

/-- Feed short existential tests and direct bits to a deterministic header. -/
def augment {U Q : Type*} (checks : Q → (U → Bool) → Bool) (w : U → Bool) :
    U ⊕ Q → Bool := Sum.elim w (fun q ↦ checks q w)

def accepts {U Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → (U → Bool) → Bool) (u : U → Bool) : ℝ :=
  𝔼 a, yes (f a u)

namespace Switch

abbrev Cube (A : Type) := A → Bool
abbrev Row (n : ℕ) := Bool × Cube (Fin (n - 1))

end Switch

namespace Coherent

abbrev Basis (U Z : Type) := U × Bool × Z
abbrev Vector (A : Type) := A → ℝ

def flip {U Z : Type} (b : U → Bool) (a : Basis U Z) : Basis U Z :=
  (a.1, a.2.1 ^^ b a.1, a.2.2)

def read {U Z : Type} (b : U → Bool) (x : Vector (Basis U Z)) : Vector (Basis U Z) :=
  fun a ↦ x (flip b a)

def weight {A : Type} [Fintype A] (x : Vector A) : ℝ := ∑ a, (x a) ^ 2
def sqDist {A : Type} [Fintype A] (x y : Vector A) : ℝ := ∑ a, (x a - y a) ^ 2

/-- Accept on a fixed subset of the final basis. -/
def measure {A : Type} [Fintype A] (s : Finset A) (x : Vector A) : ℝ := ∑ a ∈ s, (x a) ^ 2

structure Machine (U Z : Type) [Fintype U] [Fintype Z] where
  start : Vector (Basis U Z)
  unit : weight start = 1
  mix : ℕ → Vector (Basis U Z) → Vector (Basis U Z)
  length : ∀ t x, weight (mix t x) = weight x
  distance : ∀ t x y, sqDist (mix t x) (mix t y) = sqDist x y
  accept : Finset (Basis U Z)

namespace Machine

def run {U Z : Type} [Fintype U] [Fintype Z] (M : Machine U Z) (b : U → Bool) :
    ℕ → Vector (Basis U Z)
  | 0 => M.start
  | n + 1 => M.mix n (read b (run M b n))

def probability {U Z : Type} [Fintype U] [Fintype Z] (M : Machine U Z) (n : ℕ) (b : U → Bool) :
    ℝ :=
  measure M.accept (M.run b n)

end Machine
end Coherent

namespace Rates

abbrev Seq := ℕ → ℕ

def Poly (f : Seq) : Prop := ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ n ^ d

end Rates

namespace Oracle
open Switch Rates

abbrev Key := Σ s : ℕ, Cube (Fin s)
abbrev Room := (Σ n : ℕ, Row n) ⊕ (Key × Bool)
abbrev Point := Room × ℕ
abbrev Table := Cube Point
abbrev Query := Point ⊕ Key

def raw (n : ℕ) (i : Row n) : Room := .inl ⟨n, i⟩
def slot (z : Key) (q : Bool) : Room := .inr (z, q)

def pad (s : ℕ) := (s + 10) ^ 2

def height : Room → ℕ
  | .inl ⟨n, _⟩ => 2 * n + 1
  | .inr (z, _) => pad z.1

def capacity : Room → ℕ
  | .inl ⟨n, _⟩ => if n = 0 then 0 else 2 ^ n
  | .inr (z, _) => 2 ^ (pad z.1 - 2 * z.1 - 3)

def length : Query → ℕ
  | .inl x => height x.1
  | .inr z => z.1

def Agree (t : ℕ) (A B : Table) : Prop := ∀ a : Point, height a.1 ≤ t → A a = B a

def Bounded {V : Type} (t : ℕ) (f : Cube Query → V) : Prop :=
  ∀ u v, (∀ a : Query, length a ≤ t → u a = v a) → f u = f v

/-- The two families may be chosen arbitrarily subject to the local
certificate and length conditions. The intended examples are bounded
nondeterministic acceptance and bounded deterministic header computations. -/
structure Library where
  check : Key → Table → Bool
  head : Key → Cube Query → Bool
  positive : ∀ z, PositiveQuery z.1 (check z)
  full : ∀ z, FullQuery z.1 (head z)
  check_dep : ∀ z A B, Agree z.1 A B → check z A = check z B
  head_dep : ∀ z, Bounded z.1 (head z)

namespace Library

def see (P : Library) (A : Table) : Cube Query := augment P.check A

def answer (P : Library) (z : Key) (A : Table) := P.head z (P.see A)

end Library

def Occupied (A : Table) (b : Room) : Prop := ∃ l, A (b, l) = true

def Orderly (A : Table) (b : Room) : Prop :=
  (∀ l, A (b, l) = true → l < capacity b) ∧
  ∀ l m, A (b, l) = true → A (b, m) = true → l = m

def Missing (A : Table) (n : ℕ) (i : Row n) : Prop :=
  ∀ j : Row n, Occupied A (raw n j) ↔ j ≠ i

def Decodes (P : Library) (A : Table) (z : Key) : Prop :=
  P.answer z A = true ↔ Occupied A (slot z false) ∧ ¬ Occupied A (slot z true)

structure Prefix (P : Library) (t : ℕ) (A : Table) : Prop where
  clean : ∀ b, height b ≤ t → Orderly A b
  rows : ∀ n, 1 ≤ n → 2 * n + 1 ≤ t → ∃ i : Row n, Missing A n i
  codes : ∀ z : Key, pad z.1 ≤ t → Decodes P A z

def word (l : List Bool) : Key := ⟨l.length, l.get⟩
def bits (x : Key) := List.ofFn x.2
def ones (n : ℕ) : Key := ⟨n, fun _ ↦ true⟩
def nilKey : Key := word []

def quoteBits : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: quoteBits l

def unpack : List Bool → List Bool × List Bool
  | true :: b :: l => let z := unpack l; (b :: z.1, z.2)
  | false :: l => ([], l)
  | _ => ([], [])

def join (x y : Key) : Key := word (quoteBits (bits x) ++ bits y)
def separate (x : Key) : Key × Key :=
  let z := unpack (bits x)
  (word z.1, word z.2)

/-- Tags for the inner language. -/
inductive Request where
  | empty
  | base (z : Key)
  | cell (z : Key) (b : Bool)
  | row (b : Bool) (x y : Key)

namespace Request

def encode : Request → Key
  | .empty => nilKey
  | .base z => word (false :: bits z)
  | .cell z b =>
      word (true :: false :: b :: (quoteBits (bits z) ++ List.replicate (pad z.1) false))
  | .row b x y => word (true :: true :: b :: bits (join x y))

def parse (z : Key) : Request :=
  match bits z with
  | false :: l => .base (word l)
  | true :: false :: b :: l => .cell (word (unpack l).1) b
  | true :: true :: b :: l => .row b (separate (word l)).1 (separate (word l)).2
  | _ => .empty

def need : Request → ℕ
  | .empty => 0
  | .base z => z.1
  | .cell z _ => pad z.1
  | .row _ x _ => 2 * x.1 + 1

end Request

/-- The second header form computes a difference when the flag is false.
When true it computes the NAND of two differences. -/
inductive Command where
  | base (z : Key)
  | gate (flag : Bool) (a b c d : Key)

namespace Command

def encode : Command → Key
  | .base z => word (false :: bits z)
  | .gate f a b c d => word (true :: f :: bits (join a (join b (join c d))))

def parse (z : Key) : Command :=
  match bits z with
  | true :: f :: l =>
    let u := separate (word l)
    let v := separate u.2
    let w := separate v.2
    .gate f u.1 v.1 w.1 w.2
  | false :: l => .base (word l)
  | _ => .base nilKey

def need : Command → ℕ
  | .base z => z.1
  | .gate _ a b c d => 4 + a.1 + b.1 + c.1 + d.1

end Command

def unary (x : Key) : Prop := 1 ≤ x.1 ∧ ∀ j, x.2 j = true

instance (x : Key) : Decidable (unary x) := by unfold unary; infer_instance

def resize (y : Key) (m : ℕ) : Cube (Fin m) :=
  fun i ↦ if h : i.val < y.1 then y.2 ⟨i.val, h⟩ else false

def mark (b : Room) (A : Table) : Bool :=
  decide (∃ l : Fin (capacity b), A (b, l.val) = true)

/-- The negative answers for a given `b` should select the missing row if
its first bit is `b`. Off the nonempty unary inputs, only `b = false` and the
empty suffix have negative answer. -/
def askRow (b : Bool) (x y : Key) (A : Table) : Bool :=
  if unary x then
    if y.1 = x.1 - 1 then mark (raw x.1 (b, resize y (x.1 - 1))) A else true
  else b || decide (y.1 ≠ 0)

def Request.eval (P : Library) : Request → Table → Bool
  | .empty => fun _ ↦ false
  | .base z => P.check z
  | .cell z b => mark (slot z b)
  | .row b x y => askRow b x y

def inner (P : Library) (z : Key) : Table → Bool :=
  if (Request.parse z).need ≤ z.1 then (Request.parse z).eval P else fun _ ↦ false

def Valid (P : Library) (A : Table) : Prop := ∀ t, Prefix P t A

open Classical in
/-- The first bit of the unique missing row, with value false at zero. -/
def target (A : Table) (n : ℕ) : Bool :=
  decide (1 ≤ n ∧ ∃ i : Row n, Missing A n i ∧ i.1 = true)

def diff (x y : Bool) := x && !y

def joinDiff (f x y : Bool) : Bool := if f then !(x && y) else x

def Command.eval (P : Library) : Command → Cube Query → Bool
  | .base z => P.head z
  | .gate f a b c d => fun u ↦
    joinDiff f (diff (u (.inr a)) (u (.inr b))) (diff (u (.inr c)) (u (.inr d)))

def outer (P : Library) (z : Key) : Cube Query → Bool :=
  if (Command.parse z).need ≤ z.1 then (Command.parse z).eval P else fun _ ↦ false

def tagged (P : Library) : Library where
  check := inner P
  head := outer P
  positive z := by
    have hmark (b : Room) : PositiveQuery 1 (mark b) := by
      intro A ha
      rw [mark, decide_eq_true_eq] at ha
      obtain ⟨l, hl⟩ := ha
      refine ⟨{(b, l.val)}, by simp, fun B hB ↦ ?_⟩
      have hA : mark b A = true := by rw [mark, decide_eq_true_eq]; exact ⟨l, hl⟩
      have hB' : mark b B = true := by
        rw [mark, decide_eq_true_eq]
        exact ⟨l, (hB _ (by simp)).symm.trans hl⟩
      exact hA.trans hB'.symm
    have hup {k m : ℕ} {f : Table → Bool}
        (h : PositiveQuery k f) (hk : k ≤ m) : PositiveQuery m f := by
      intro u hu
      obtain ⟨s, hs, hc⟩ := h u hu
      exact ⟨s, hs.trans hk, hc⟩
    have hconst (k : ℕ) (b : Bool) {f : Table → Bool}
        (he : ∀ u, f u = b) : PositiveQuery k f :=
      fun u _ ↦ ⟨∅, by simp, fun v _ ↦ (he u).trans (he v).symm⟩
    unfold inner
    split
    · rename_i hz
      generalize hq : Request.parse z = q at hz ⊢
      refine hup ?_ hz
      cases q with
      | empty => exact hconst _ false (fun _ ↦ rfl)
      | base a => exact P.positive a
      | cell a b =>
        have hpad : 1 ≤ pad a.1 := by
          unfold pad
          exact Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < a.1 + 10))
        exact hup (hmark _) hpad
      | row b x y =>
        by_cases hx : unary x
        · by_cases hy : y.1 = x.1 - 1
          · have he : Request.eval P (.row b x y) = mark (raw x.1 (b, resize y (x.1 - 1))) := by
              funext A; simp [Request.eval, askRow, hx, hy]
            rw [he]
            exact hup (hmark _) (Nat.succ_pos _)
          · exact hconst _ true (fun _ ↦ by simp [Request.eval, askRow, hx, hy])
        · exact hconst _ (b || decide (y.1 ≠ 0)) (fun _ ↦ by simp [Request.eval, askRow, hx])
    · exact hconst _ false (fun _ ↦ rfl)
  check_dep z A B h := by
    have hmark_dep {t : ℕ} (hAB : Agree t A B) {b : Room} (hb : height b ≤ t) :
        mark b A = mark b B := by
      unfold mark
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hAB (b, _) hb]
    unfold inner
    split
    · rename_i hz
      have hd : Agree (Request.parse z).need A B := fun a ha ↦ h a (ha.trans hz)
      generalize hq : Request.parse z = q at hd ⊢
      cases q with
      | empty => rfl
      | base a => exact P.check_dep a A B hd
      | cell a b => exact hmark_dep hd le_rfl
      | row b x y =>
        have he := hmark_dep hd (b := raw x.1 (b, resize y (x.1 - 1))) le_rfl
        simp only [Request.eval, askRow, he]
    · rfl
  full z := by
    unfold outer
    split
    · rename_i hz
      generalize hq : Command.parse z = q at hz ⊢
      cases q with
      | base a =>
        intro u
        obtain ⟨s, hs, hc⟩ := P.full a u
        exact ⟨s, hs.trans hz, hc⟩
      | gate f a b c d =>
        classical
        intro u
        refine ⟨{Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d}, ?_, fun v hv ↦ ?_⟩
        · have hc : ({Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d} : Finset Query).card ≤ 4 := by
            calc ({Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d} : Finset Query).card
                ≤ ({Sum.inr b, Sum.inr c, Sum.inr d} : Finset Query).card + 1 := card_insert_le _ _
              _ ≤ ({Sum.inr c, Sum.inr d} : Finset Query).card + 1 + 1 :=
                  Nat.add_le_add_right (card_insert_le _ _) 1
              _ ≤ ({Sum.inr d} : Finset Query).card + 1 + 1 + 1 :=
                  Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1
              _ = 4 := by simp
          simp only [Command.need] at hz
          omega
        · simp only [Command.eval]
          rw [hv (Sum.inr a) (by simp), hv (Sum.inr b) (by simp),
              hv (Sum.inr c) (by simp), hv (Sum.inr d) (by simp)]
    · exact fun u ↦ ⟨∅, by simp, fun _ _ ↦ rfl⟩
  head_dep z := by
    unfold outer
    split
    · rename_i hz
      intro u v h
      generalize hq : Command.parse z = q at hz ⊢
      cases q with
      | base a => exact P.head_dep a u v fun r hr ↦ h r (hr.trans hz)
      | gate f a b c d =>
        simp only [Command.need] at hz
        simp only [Command.eval]
        rw [h (Sum.inr a) (by simp only [length]; omega),
            h (Sum.inr b) (by simp only [length]; omega),
            h (Sum.inr c) (by simp only [length]; omega),
            h (Sum.inr d) (by simp only [length]; omega)]
    · exact fun _ _ _ ↦ rfl
abbrev Language := Key → Bool

def tally (A : Table) (x : Key) := if unary x then target A x.1 else false

/-- The fall-through paths are deterministic, using witness zero. -/
def rowAccept (b : Bool) (x y : Key) (A : Table) (l : ℕ) : Prop :=
  if unary x then
    if y.1 = x.1 - 1 then
      l < 2 ^ x.1 ∧ A (raw x.1 (b, resize y (x.1 - 1)), l) = true
    else l = 0
  else l = 0 ∧ (b = true ∨ y.1 ≠ 0)

structure Seeds where
  run : ℕ → Key → Key
  size : ℕ → Seq
  poly : ∀ e, Poly (size e)
  bound : ∀ e x, (run e x).1 ≤ size e x.1

inductive MapExpr where
  | basic (e : ℕ)
  | ident
  | empty
  | cell (z : MapExpr) (b : Bool)
  | gate (f : Bool) (a b c d : MapExpr)

def MapExpr.apply (F : Seeds) : MapExpr → Key → Key
  | .basic e => F.run e
  | .ident => id
  | .empty => fun _ ↦ Request.empty.encode
  | .cell z b => fun x ↦ (Request.cell (apply F z x) b).encode
  | .gate f a b c d => fun x ↦
    (Command.gate f (apply F a x) (apply F b x) (apply F c x) (apply F d x)).encode

abbrev Family := Set Language

def nand (X Y : Language) : Language := fun x ↦ !(X x && Y x)
def complement (X : Language) : Language := fun x ↦ !X x
def minus (X Y : Language) : Language := fun x ↦ diff (X x) (Y x)

def Co (C : Family) : Family := {X | complement X ∈ C}
def Difference (C : Family) : Family := {Z | ∃ X ∈ C, ∃ Y ∈ C, minus X Y = Z}

/-- Closure under the single functionally complete binary connective NAND. -/
inductive Built (C : Family) : Language → Prop
  | basic {X} (h : X ∈ C) : Built C X
  | gate {X Y} (hx : Built C X) (hy : Built C Y) : Built C (nand X Y)

def boolean (C : Family) : Family := {X | Built C X}

def innerClass (F : Seeds) (P : Library) (A : Table) : Family :=
  {X | ∃ e : MapExpr, ∀ x, X x = inner P (e.apply F x) A}

def headerClass (F : Seeds) (P : Library) (A : Table) : Family :=
  {X | ∃ e : MapExpr, ∀ x, X x = (tagged P).answer (e.apply F x) A}

inductive Quantified (C : Family) : Language → Prop
  | basic {X} (h : X ∈ C) : Quantified C X
  | gate {X Y} (hx : Quantified C X) (hy : Quantified C Y) : Quantified C (nand X Y)
  | project {X Y} (hx : Quantified C X) (b : Bool) (d : ℕ)
      (h : ∀ x : Key, Y x = true ↔ ∃ y : Key, y.1 ≤ (x.1 + 1) ^ d ∧
        X (Request.row b x y).encode = true) : Quantified C Y

def hierarchy (C : Family) : Family := {X | Quantified C X}

def digit (b : Bool) : ℕ := if b then 1 else 0

def binary : {n : ℕ} → Cube (Fin n) → ℕ
  | 0, _ => 0
  | _ + 1, x => digit (x 0) + 2 * binary (fun j ↦ x j.succ)

abbrev Block (n : ℕ) := Cube (Fin n)

def payloadLen (z : Key) := pad z.1 - 2 * z.1 - 3

def location (l : List Bool) := binary (word l).2

def decodeRaw (b : Bool) (l : List Bool) : Point :=
  let k := l.length / 2
  (raw (k + 1) (b, resize (word (l.take k)) k), location (l.drop k))

def parseBits : List Bool → Option Point
  | false :: b :: l => some (decodeRaw b l)
  | true :: l =>
    let u := unpack l
    match u.2 with
    | b :: w =>
      if w.length = payloadLen (word u.1) then some (slot (word u.1) b, location w)
      else none
    | [] => none
  | _ => none

def address (x : Key) : Option Point :=
  (parseBits (bits x)).bind fun p ↦ if height p.1 = x.1 then some p else none

def readBit (A : Table) (x : Key) := ((address x).map A).getD false

namespace Stack

structure Line where
  op : ℕ
  reg : ℕ
  zero : ℕ
  one : ℕ

def parseLine (z : Key) : Line :=
  let x := separate z
  let y := separate x.2
  let w := separate y.2
  ⟨x.1.1, y.1.1, w.1.1, w.2.1⟩

def fetch (z : Key) : ℕ → Line
  | 0 => parseLine (separate z).1
  | i + 1 => fetch (separate z).2 i

structure Config where
  pc : ℕ
  mem : ℕ → List Bool

def initial (x : Key) : Config := ⟨0, fun i ↦ if i = 0 then bits x else []⟩

def Config.set (s : Config) (i : ℕ) (l : List Bool) : ℕ → List Bool :=
  fun j ↦ if j = i then l else s.mem j

def Line.jump (l : Line) (b : Bool) := if b then l.one else l.zero

/-- `0` and `1` halt. `2` and `3` push. `4` pops and tests the bit (`false` on empty).
`5` branches on emptiness. `6` reads a guess or a coin. `7` and `8` use the
direct and the inner oracle respectively. Other opcodes halt rejecting. -/
def advance (l : Line) (s : Config) (coin reply : Bool) : Config :=
  match l.op with
  | 2 => ⟨l.zero, s.set l.reg (false :: s.mem l.reg)⟩
  | 3 => ⟨l.zero, s.set l.reg (true :: s.mem l.reg)⟩
  | 4 => ⟨l.jump ((s.mem l.reg).headD false), s.set l.reg (s.mem l.reg).tail⟩
  | 5 => ⟨l.jump (s.mem l.reg).isEmpty, s.mem⟩
  | 6 => ⟨l.jump coin, s.mem⟩
  | 7 | 8 => ⟨l.jump reply, s.mem⟩
  | _ => s

abbrev Replies := Bool → Key → Bool
abbrev Tape := ℕ → Bool

def step (r : Replies) (z : Key) (coin : Bool) (s : Config) : Config :=
  let l := fetch z s.pc
  advance l s coin (r (decide (l.op = 8)) (word (s.mem l.reg)))

def run (r : Replies) (z x : Key) (c : Tape) : ℕ → Config
  | 0 => initial x
  | t + 1 => step r z (c t) (run r z x c t)

def acceptsAt (r : Replies) (z x : Key) (c : Tape) (t : ℕ) : Bool :=
  decide ((fetch z (run r z x c t).pc).op = 1)

def output (z x : Key) (t : ℕ) : Key :=
  word ((run (fun _ _ ↦ false) z x (fun _ ↦ false) t).mem 0)

def direct (A : Table) (_ : Bool) (x : Key) := readBit A x

def nested (u : Cube Query) (b : Bool) (x : Key) :=
  if b then u (.inr x) else readBit (fun p ↦ u (.inl p)) x

def tape {t : ℕ} (a : Block t) : Tape := fun i ↦ if h : i < t then a ⟨i, h⟩ else false

def nondet (z x : Key) (t : ℕ) (A : Table) : Bool :=
  @decide (∃ a : Block t, acceptsAt (direct A) z x (tape a) t = true) (Classical.propDecidable _)

structure Job where
  machine : Key
  input : Key
  time : ℕ

namespace Job

def encode (j : Job) : Key := join j.machine (join j.input (ones j.time))

def fields (z : Key) : Job :=
  let u := separate z
  let v := separate u.2
  ⟨u.1, v.1, v.2.1⟩

def parse (z : Key) : Job :=
  let j := fields z
  if j.input.1 + j.time ≤ z.1 then j else ⟨nilKey, nilKey, 0⟩

def innerTest (j : Job) := nondet j.machine j.input j.time
def headerTest (j : Job) (u : Cube Query) :=
  acceptsAt (nested u) j.machine j.input (fun _ ↦ false) j.time

end Job

def universal : Library where
  check z := (Job.parse z).innerTest
  head z := (Job.parse z).headerTest
  positive z := by
    have hfits : (Job.parse z).input.1 + (Job.parse z).time ≤ z.1 := by
      unfold Job.parse; dsimp only; split <;> [assumption; exact Nat.zero_le _]
    have hsingle (w : Key) : FullQuery 1 (fun A : Table ↦ readBit A w) := by
      intro A
      unfold readBit
      cases h : address w with
      | none => exact ⟨∅, by simp, fun _ _ ↦ rfl⟩
      | some p => exact ⟨{p}, by simp, fun B hB ↦ by simp [hB p (by simp)]⟩
    have htrans (z₀ x₀ : Key) (c : Tape) (t : ℕ) (A : Table) :
        ∃ s : Finset Point, s.card ≤ t ∧ ∀ B, (∀ i ∈ s, A i = B i) →
          run (direct A) z₀ x₀ c t = run (direct B) z₀ x₀ c t := by
      classical
      induction t with
      | zero => exact ⟨∅, le_rfl, fun _ _ ↦ rfl⟩
      | succ t ih =>
        obtain ⟨s, hs, he⟩ := ih
        let a := run (direct A) z₀ x₀ c t
        let l := fetch z₀ a.pc
        obtain ⟨q, hq, hf⟩ := hsingle (word (a.mem l.reg)) A
        refine ⟨s ∪ q, (card_union_le _ _).trans (Nat.add_le_add hs hq), fun B hB ↦ ?_⟩
        rw [run, run, ← he B fun i hi ↦ hB i (mem_union_left _ hi)]
        exact congrArg (advance l a (c t)) (hf B fun i hi ↦ hB i (mem_union_right _ hi))
    intro A hA
    have hiff : ∀ {z₀ x₀ : Key} {t : ℕ} {B : Table},
        nondet z₀ x₀ t B = true ↔ ∃ a : Block t, acceptsAt (direct B) z₀ x₀ (tape a) t = true :=
      fun {_ _ _ _} ↦ Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
    obtain ⟨a, ha⟩ := hiff.mp hA
    obtain ⟨s, hs, he⟩ := htrans (Job.parse z).machine (Job.parse z).input
      (tape a) (Job.parse z).time A
    refine ⟨s, hs.trans ((Nat.le_add_left _ _).trans hfits), fun B hB ↦ ?_⟩
    have hB' : (Job.parse z).innerTest B = true :=
      hiff.mpr ⟨a, by
        unfold acceptsAt at ha ⊢
        rwa [← he B hB]⟩
    exact hA.trans hB'.symm
  full z := by
    have hfits : (Job.parse z).input.1 + (Job.parse z).time ≤ z.1 := by
      unfold Job.parse; dsimp only; split <;> [assumption; exact Nat.zero_le _]
    have hnested (b : Bool) (w : Key) : FullQuery 1 (fun u : Cube Query ↦ nested u b w) := by
      intro u
      cases b with
      | true => exact ⟨{.inr w}, by simp, fun v hv ↦ hv (.inr w) (by simp)⟩
      | false =>
        unfold nested readBit
        cases h : address w with
        | none => exact ⟨∅, by simp, fun _ _ ↦ rfl⟩
        | some p => exact ⟨{.inl p}, by simp, fun v hv ↦ by simp [hv (.inl p) (by simp)]⟩
    have htrans (z₀ x₀ : Key) (c : Tape) (t : ℕ) (u : Cube Query) :
        ∃ s : Finset Query, s.card ≤ t ∧ ∀ v, (∀ i ∈ s, u i = v i) →
          run (nested u) z₀ x₀ c t = run (nested v) z₀ x₀ c t := by
      classical
      induction t with
      | zero => exact ⟨∅, le_rfl, fun _ _ ↦ rfl⟩
      | succ t ih =>
        obtain ⟨s, hs, he⟩ := ih
        let a := run (nested u) z₀ x₀ c t
        let l := fetch z₀ a.pc
        obtain ⟨q, hq, hf⟩ := hnested (decide (l.op = 8)) (word (a.mem l.reg)) u
        refine ⟨s ∪ q, (card_union_le _ _).trans (Nat.add_le_add hs hq), fun v hv ↦ ?_⟩
        rw [run, run, ← he v fun i hi ↦ hv i (mem_union_left _ hi)]
        exact congrArg (advance l a (c t)) (hf v fun i hi ↦ hv i (mem_union_right _ hi))
    intro u
    obtain ⟨s, hs, he⟩ := htrans (Job.parse z).machine (Job.parse z).input
      (fun _ ↦ false) (Job.parse z).time u
    refine ⟨s, hs.trans ((Nat.le_add_left _ _).trans hfits), fun v hv ↦ ?_⟩
    simp only [Job.headerTest, acceptsAt, he v hv]
  check_dep z A B h := by
    have hfits : (Job.parse z).input.1 + (Job.parse z).time ≤ z.1 := by
      unfold Job.parse; dsimp only; split <;> [assumption; exact Nat.zero_le _]
    have hshort (r : Replies) (z₀ x₀ : Key) (c : Tape) (t : ℕ) :
        ∀ i, ((run r z₀ x₀ c t).mem i).length ≤ x₀.1 + t := by
      induction t with
      | zero =>
        intro i; simp only [run, initial]; split <;> simp [bits]
      | succ t ih =>
        intro i
        have hi := ih i
        have hr := ih (fetch z₀ (run r z₀ x₀ c t).pc).reg
        rw [run, step]
        dsimp only [advance]
        split <;> simp [Config.set] <;> first | omega | split <;> (try simp) <;> omega
    have hread {w : Key} (hw : w.1 ≤ z.1) : readBit A w = readBit B w := by
      unfold readBit
      cases e : address w with
      | none => rfl
      | some p =>
        obtain ⟨q, _, hq⟩ := Option.bind_eq_some_iff.mp e
        have hp : height p.1 = w.1 := by split at hq <;> [cases hq; contradiction]; assumption
        exact h p (hp.le.trans hw)
    have hstable (z₀ x₀ : Key) (c : Tape) (t : ℕ) (ht : x₀.1 + t ≤ z.1) :
        run (direct A) z₀ x₀ c t = run (direct B) z₀ x₀ c t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [run, run, ih (by omega)]
        unfold step; dsimp only
        exact congrArg (advance _ _ _) (hread ((hshort (direct B) z₀ x₀ c t _).trans (by omega)))
    apply Bool.eq_iff_iff.mpr
    have hiff (C : Table) : (Job.parse z).innerTest C = true ↔
        ∃ a : Block (Job.parse z).time,
          acceptsAt (direct C) (Job.parse z).machine (Job.parse z).input
            (tape a) (Job.parse z).time = true :=
      Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
    simp only [hiff, acceptsAt, hstable _ _ _ _ hfits]
  head_dep z := by
    have hfits : (Job.parse z).input.1 + (Job.parse z).time ≤ z.1 := by
      unfold Job.parse; dsimp only; split <;> [assumption; exact Nat.zero_le _]
    have hshort (r : Replies) (z₀ x₀ : Key) (c : Tape) (t : ℕ) :
        ∀ i, ((run r z₀ x₀ c t).mem i).length ≤ x₀.1 + t := by
      induction t with
      | zero =>
        intro i; simp only [run, initial]; split <;> simp [bits]
      | succ t ih =>
        intro i
        have hi := ih i
        have hr := ih (fetch z₀ (run r z₀ x₀ c t).pc).reg
        rw [run, step]
        dsimp only [advance]
        split <;> simp [Config.set] <;> first | omega | split <;> (try simp) <;> omega
    intro u v h
    have hread (b : Bool) (w : Key) (hw : w.1 ≤ z.1) : nested u b w = nested v b w := by
      cases b with
      | true => exact h (.inr w) hw
      | false =>
        unfold nested readBit
        cases e : address w with
        | none => rfl
        | some p =>
          obtain ⟨q, _, hq⟩ := Option.bind_eq_some_iff.mp e
          have hp : height p.1 = w.1 := by split at hq <;> [cases hq; contradiction]; assumption
          exact h (.inl p) (hp.le.trans hw)
    have hstable (z₀ x₀ : Key) (c : Tape) (t : ℕ) (ht : x₀.1 + t ≤ z.1) :
        run (nested u) z₀ x₀ c t = run (nested v) z₀ x₀ c t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [run, run, ih (by omega)]
        unfold step; dsimp only
        exact congrArg (advance _ _ _) (hread _ _ ((hshort (nested v) z₀ x₀ c t _).trans (by omega)))
    simp only [Job.headerTest, acceptsAt, hstable _ _ _ _ hfits]

def K (A : Table) (x : Key) : Bool := (tagged universal).check x A

def view (A : Table) : Replies := nested ((tagged universal).see A)

/-- The same tagged reduction works for both complete languages. -/
def bundle (z x : Key) (t : ℕ) := (Request.base (Job.mk z x t).encode).encode

def duration (d n : ℕ) := (n + 2) ^ d

def index (z : Key) (d : ℕ) := Nat.pair (Encodable.encode (bits z)) d

def machineAt (e : ℕ) : Key :=
  word ((Encodable.decode (Nat.unpair e).1).getD [])

def exponent (e : ℕ) := (Nat.unpair e).2

/-- Include both clocked word transducers and the syntactic map to a
bounded computation. The latter does not require running the computation. -/
def transform (i : ℕ) (x : Key) : Key :=
  let e := (Nat.unpair i).2
  let z := machineAt e
  let t := duration (exponent e) x.1
  if (Nat.unpair i).1 = 0 then output z x t else bundle z x t

def seeds : Seeds where
  run := transform
  size i n :=
    let e := (Nat.unpair i).2
    2 * (machineAt e).1 + 2 * n + duration (exponent e) n + 3
  poly i := by
    let e := (Nat.unpair i).2
    let c := 2 * (machineAt e).1 + 3
    let d := exponent e
    refine ⟨d + 2, ?_⟩
    filter_upwards [eventually_ge_atTop (max (c + 4) (2 ^ d + 3))] with n hn
    have hn1 : c + 4 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ^ d + 3 ≤ n := le_trans (le_max_right _ _) hn
    have hdur : duration d n ≤ 2 ^ d * n ^ d := by
      unfold duration
      calc (n + 2) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ d * n ^ d := mul_pow 2 n d
    have h3 : duration d n ≤ 2 ^ d * n ^ (d + 1) :=
      hdur.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have h4 : 2 * (machineAt e).1 + 2 * n + 3 ≤ 3 * n ^ (d + 1) := by
      have hlin : 2 * (machineAt e).1 + 2 * n + 3 ≤ 3 * n := by omega
      have hnp : n ≤ n ^ (d + 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (Nat.succ_pos d)
      omega
    calc 2 * (machineAt e).1 + 2 * n + duration d n + 3
        ≤ 3 * n ^ (d + 1) + 2 ^ d * n ^ (d + 1) := by omega
      _ = (2 ^ d + 3) * n ^ (d + 1) := by rw [Nat.add_comm, ← Nat.add_mul]
      _ ≤ n * n ^ (d + 1) := Nat.mul_le_mul_right _ hn2
      _ = n ^ (d + 2) := by rw [← pow_succ']
  bound i x := by
    have hq (l : List Bool) : (quoteBits l).length = 2 * l.length + 1 := by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [quoteBits, ih]; omega
    have hshort (r : Replies) (z₀ x₀ : Key) (c : Tape) (t : ℕ) :
        ∀ k, ((run r z₀ x₀ c t).mem k).length ≤ x₀.1 + t := by
      induction t with
      | zero =>
        intro k; simp only [run, initial]; split <;> simp [bits]
      | succ t ih =>
        intro k
        have hi := ih k
        have hr := ih (fetch z₀ (run r z₀ x₀ c t).pc).reg
        rw [run, step]
        dsimp only [advance]
        split <;> simp [Config.set] <;> first | omega | split <;> (try simp) <;> omega
    unfold transform
    dsimp only
    split
    · have h := hshort (fun _ _ ↦ false) (machineAt (Nat.unpair i).2) x (fun _ ↦ false)
        (duration (exponent (Nat.unpair i).2) x.1) 0
      change ((run (fun _ _ ↦ false) _ x (fun _ ↦ false) _).mem 0).length ≤ _
      omega
    · simp only [bundle, Request.encode, Job.encode, join, word, bits, ones,
        List.length_cons, List.length_append, List.length_ofFn, hq]
      omega

def used (z : Key) (s : Config) : Prop := (fetch z s.pc).op = 6
instance (z : Key) (s : Config) : Decidable (used z s) := by unfold used; infer_instance

def canonical (r : Replies) (z x : Key) (c : Tape) (t : ℕ) : Prop :=
  ∀ k, k < t → ¬ used z (run r z x c k) → c k = false

/-- The complete bounded machine problem, with paths in canonical form. -/
def path (j : Job) (A : Table) (w : Key) : Prop :=
  w.1 = j.time ∧
  canonical (direct A) j.machine j.input (tape w.2) j.time ∧
  acceptsAt (direct A) j.machine j.input (tape w.2) j.time = true

/-- The location is encoded by its full bit string. The corresponding
address can be obtained using `rawKey` or `slotKey`. -/
def witness (A : Table) : Request → Key → Prop
  | .empty => fun _ ↦ False
  | .base z => path (Job.parse z) A
  | .cell z b => fun w ↦ w.1 = payloadLen z ∧ A (slot z b, binary w.2) = true
  | .row b x y => fun w ↦ w.1 = x.1 ∧ rowAccept b x y A (binary w.2)

def cert (A : Table) (x w : Key) : Prop :=
  (Request.parse x).need ≤ x.1 ∧ witness A (Request.parse x) w

def Unambiguous (p : Key → Prop) : Prop := ∀ u v, p u → p v → u = v

/-- Unambiguity concerns the fixed verifier on the image of the reduction.
For program requests it requires a zero at each unused choice position. -/
def UP (A : Table) : Family := {X | ∃ e : MapExpr, ∀ x,
  X x = K A (e.apply seeds x) ∧ Unambiguous (cert A (e.apply seeds x))}

def OneProjection (A : Table) (X : Language) : Prop :=
  ∃ b : Bool, ∀ x : Key,
    (∀ y, Unambiguous (cert A (Request.row b x y).encode)) ∧
    (X x = true ↔ ∃ y : Key, y.1 ≤ x.1 ∧ K A (Request.row b x y).encode = false) ∧
    Unambiguous (fun y ↦ K A (Request.row b x y).encode = false)

def random (z x : Key) (t : ℕ) (u : Cube Query) : ℝ :=
  accepts (fun a : Block t ↦ fun v ↦ acceptsAt (nested v) z x (tape a) t) u

/-- Addresses in the query register are interpreted as finite binary words
together with the choice of oracle. Padding, aliases and unused addresses
are allowed. Unused addresses can be sent to the malformed empty word. -/
structure Trial where
  letters : ℕ
  space : ℕ
  label : Fin letters → Bool × Key
  steps : ℕ
  machine : Coherent.Machine (Fin letters) (Fin space)

namespace Trial

def wires (D : Trial) (u : Cube Query) (i : Fin D.letters) :=
  nested u (D.label i).1 (D.label i).2

def chance (D : Trial) (u : Cube Query) := D.machine.probability D.steps (D.wires u)

end Trial

structure CircuitFamily where
  trial : ℕ → Trial
  time : Seq
  poly : Poly time
  gates : ∀ n, (trial n).steps ≤ time n
  words : ∀ n i, ((trial n).label i).2.1 ≤ time n

def NP (A : Table) := innerClass seeds universal A
def PNP (A : Table) := headerClass seeds universal A

def randomRate (A : Table) (z : Key) (d : ℕ) (x : Key) : ℝ :=
  random z x (duration d x.1) ((tagged universal).see A)

def BPPNP (A : Table) : Family := {X | ∃ (z : Key) (d : ℕ), ∀ x,
  |randomRate A z d x - yes (X x)| ≤ 1 / 3}

/-- This statement has no library, enumeration, circuit or approximation
parameters. All classes share the same direct oracle. -/
structure World (A : Table) : Prop where
  valid : Valid (tagged universal) A
  binaryAccess : ∀ p : Point, A p = true ↔ ∃ x, address x = some p ∧ readBit A x = true
  certificates : ∀ x, K A x = true ↔ ∃ w : Key, w.1 ≤ x.1 ∧ cert A x w
  machines : ∀ z d, (fun x ↦ nondet z x (duration d x.1) A) ∈ NP A
  maps : ∀ z d, (fun x ↦ K A (output z x (duration d x.1))) ∈ NP A
  deterministic : ∀ z d, (fun x ↦ acceptsAt (view A) z x (fun _ ↦ false)
    (duration d x.1)) ∈ Difference (UP A)
  collapse : boolean (NP A) = PNP A ∧ Difference (NP A) = PNP A ∧
    Co (Difference (NP A)) = PNP A ∧ Difference (UP A) = PNP A
  strict : boolean (NP A) ⊂ hierarchy (NP A)
  witness : tally A ∈ hierarchy (NP A) ∧ tally A ∉ boolean (NP A)
  unique : OneProjection A (tally A) ∧ OneProjection A (complement (tally A))
  errors : ∀ z d m, ∃ n, m < n ∧
    1 / 3 < |randomRate A z d (ones n) - yes (tally A (ones n))|
  separation : tally A ∉ BPPNP A

def quantumRate (A : Table) (C : CircuitFamily) (n : ℕ) :=
  (C.trial n).chance ((tagged universal).see A)

def HardFor (A : Table) (C : ℕ → CircuitFamily) (δ : ℝ) : Prop :=
  ∀ i m, ∃ n, m < n ∧ δ < |quantumRate A (C i) n - yes (tally A (ones n))|

end Stack
end Oracle

end
end TruthMines.Results.BooleanOracle
