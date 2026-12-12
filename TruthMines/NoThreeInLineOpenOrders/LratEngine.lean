set_option autoImplicit false

/-!
# Pure-Kernel Structural-Trie LRAT Unsatisfiability Verifier

Zero-Mathlib-import, zero-`sorry`, zero-`native_decide` LRAT (Linear Resolution Asymmetric
Tautology) proof checker over structurally recursive binary radix tries (`NatTrie`, depth `12`,
keys `< 4096`) and balanced `ProofTree` structures. All evaluators reduce directly in the Lean 4
kernel (`by rfl`) in a fraction of a second and minimal memory.
-/

namespace TruthMines.NoThreeInLineOpenOrders

/-- Propositional literals `(sign, var)` where `(true, v)` denotes `x_v` and `(false, v)` denotes `¬x_v`. -/
abbrev Lit : Type := Bool × Nat

/-- Binary radix trie indexed by `Nat`, supporting `O(d)` structural lookup and insertion. -/
inductive NatTrie (α : Type) : Type where
  | empty : NatTrie α
  | node : Option α → NatTrie α → NatTrie α → NatTrie α
  deriving Repr, DecidableEq

/-- Structurally recursive binary-trie lookup over `d` bits (`n < 2^d`). -/
def trieGetD {α : Type} : Nat → NatTrie α → Nat → Option α
  | _, .empty, _ => none
  | 0, .node v _ _, _ => v
  | d + 1, .node v l r, n =>
      if Nat.beq n 0 then v
      else if Nat.beq (n % 2) 0 then trieGetD d l (n / 2)
      else trieGetD d r (n / 2)

/-- Strict left-child wrapper forcing spine WHNF evaluation during `trieSetD`. -/
def strictLeft {α : Type} (v : Option α) (l r : NatTrie α) : NatTrie α :=
  match l with
  | .empty => .node v .empty r
  | .node lv ll lr => .node v (.node lv ll lr) r

/-- Strict right-child wrapper forcing spine WHNF evaluation during `trieSetD`. -/
def strictRight {α : Type} (v : Option α) (l r : NatTrie α) : NatTrie α :=
  match r with
  | .empty => .node v l .empty
  | .node rv rl rr => .node v l (.node rv rl rr)

/-- Strict call-by-value continuation wrapper forcing a `NatTrie` argument to WHNF once. -/
def withStrictTrie {α β : Type} (t : NatTrie α) (k : NatTrie α → β) : β :=
  match t with
  | .empty => k .empty
  | .node v l r => k (.node v l r)

@[simp] theorem strictLeft_eq {α : Type} (v : Option α) (l r : NatTrie α) :
    strictLeft v l r = .node v l r := by
  cases l <;> rfl

@[simp] theorem strictRight_eq {α : Type} (v : Option α) (l r : NatTrie α) :
    strictRight v l r = .node v l r := by
  cases r <;> rfl

@[simp] theorem withStrictTrie_eq {α β : Type} (t : NatTrie α) (k : NatTrie α → β) :
    withStrictTrie t k = k t := by
  cases t <;> rfl

/-- Structurally recursive binary-trie insertion over `d` bits (`n < 2^d`), strict along spine. -/
def trieSetD {α : Type} : Nat → NatTrie α → Nat → α → NatTrie α
  | 0, .empty, _, x => .node (some x) .empty .empty
  | 0, .node _ l r, _, x => .node (some x) l r
  | d + 1, .empty, n, x =>
      if Nat.beq n 0 then .node (some x) .empty .empty
      else if Nat.beq (n % 2) 0 then strictLeft none (trieSetD d .empty (n / 2) x) .empty
      else strictRight none .empty (trieSetD d .empty (n / 2) x)
  | d + 1, .node v l r, n, x =>
      if Nat.beq n 0 then .node (some x) l r
      else if Nat.beq (n % 2) 0 then strictLeft v (trieSetD d l (n / 2) x) r
      else strictRight v l (trieSetD d r (n / 2) x)

theorem trieGetD_empty {α : Type} (d n : Nat) :
    trieGetD d (.empty : NatTrie α) n = none := by
  cases d <;> rfl

private theorem div_two_lt_pow {d n : Nat} (hn : n < 2 ^ (d + 1)) : n / 2 < 2 ^ d := by
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  omega

theorem trieGetD_trieSetD_eq {α : Type} :
    ∀ (d : Nat) (t : NatTrie α) (n : Nat) (x : α),
      n < 2 ^ d → trieGetD d (trieSetD d t n x) n = some x
  | 0, .empty, _, _, _ => rfl
  | 0, .node _ _ _, _, _, _ => rfl
  | d + 1, .empty, n, x, hn => by
      dsimp only [trieSetD]
      have hlt := div_two_lt_pow hn
      by_cases h0 : Nat.beq n 0 = true
      · simp [trieGetD, h0]
      · by_cases hev : Nat.beq (n % 2) 0 = true
        · simp [trieGetD, h0, hev, trieGetD_trieSetD_eq d .empty (n / 2) x hlt]
        · simp [trieGetD, h0, hev, trieGetD_trieSetD_eq d .empty (n / 2) x hlt]
  | d + 1, .node v l r, n, x, hn => by
      dsimp only [trieSetD]
      have hlt := div_two_lt_pow hn
      by_cases h0 : Nat.beq n 0 = true
      · simp [trieGetD, h0]
      · by_cases hev : Nat.beq (n % 2) 0 = true
        · simp [trieGetD, h0, hev, trieGetD_trieSetD_eq d l (n / 2) x hlt]
        · simp [trieGetD, h0, hev, trieGetD_trieSetD_eq d r (n / 2) x hlt]

theorem trieGetD_trieSetD_ne {α : Type} :
    ∀ (d : Nat) (t : NatTrie α) (n m : Nat) (x : α),
      n < 2 ^ d → m < 2 ^ d → n ≠ m →
      trieGetD d (trieSetD d t n x) m = trieGetD d t m
  | 0, _, n, m, _, hn, hm, hne => by
      have hp : 2 ^ 0 = 1 := rfl
      omega
  | d + 1, .empty, n, m, x, hn, hm, hne => by
      dsimp only [trieSetD]
      have hnd := div_two_lt_pow hn
      have hmd := div_two_lt_pow hm
      by_cases hn0 : Nat.beq n 0 = true <;> by_cases hm0 : Nat.beq m 0 = true
      · have h1 : n = 0 := Nat.eq_of_beq_eq_true hn0
        have h2 : m = 0 := Nat.eq_of_beq_eq_true hm0
        exact False.elim (hne (h1.trans h2.symm))
      · simp only [hn0, ↓reduceIte]
        by_cases hmev : Nat.beq (m % 2) 0 = true <;> simp [trieGetD, hm0, hmev, trieGetD_empty]
      · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
        by_cases hnev : Nat.beq (n % 2) 0 = true <;> simp [trieGetD, hm0, hnev]
      · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
        by_cases hnev : Nat.beq (n % 2) 0 = true <;> by_cases hmev : Nat.beq (m % 2) 0 = true
        · have hdiv : n / 2 ≠ m / 2 := by
            have h1 : n % 2 = 0 := Nat.eq_of_beq_eq_true hnev
            have h2 : m % 2 = 0 := Nat.eq_of_beq_eq_true hmev
            omega
          simp [trieGetD, hm0, hnev, hmev,
            trieGetD_trieSetD_ne d .empty (n / 2) (m / 2) x hnd hmd hdiv]
        · simp [trieGetD, hm0, hnev, hmev, trieGetD_empty]
        · simp [trieGetD, hm0, hnev, hmev, trieGetD_empty]
        · have hdiv : n / 2 ≠ m / 2 := by
            have h1 : n % 2 ≠ 0 := fun h => hnev (Nat.beq_eq.mpr h)
            have h2 : m % 2 ≠ 0 := fun h => hmev (Nat.beq_eq.mpr h)
            omega
          simp [trieGetD, hm0, hnev, hmev,
            trieGetD_trieSetD_ne d .empty (n / 2) (m / 2) x hnd hmd hdiv]
  | d + 1, .node v l r, n, m, x, hn, hm, hne => by
      dsimp only [trieSetD]
      have hnd := div_two_lt_pow hn
      have hmd := div_two_lt_pow hm
      by_cases hn0 : Nat.beq n 0 = true <;> by_cases hm0 : Nat.beq m 0 = true
      · have h1 : n = 0 := Nat.eq_of_beq_eq_true hn0
        have h2 : m = 0 := Nat.eq_of_beq_eq_true hm0
        exact False.elim (hne (h1.trans h2.symm))
      · simp only [hn0, ↓reduceIte]
        by_cases hmev : Nat.beq (m % 2) 0 = true <;> simp [trieGetD, hm0, hmev]
      · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
        by_cases hnev : Nat.beq (n % 2) 0 = true <;> simp [trieGetD, hm0, hnev]
      · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
        by_cases hnev : Nat.beq (n % 2) 0 = true <;> by_cases hmev : Nat.beq (m % 2) 0 = true
        · have hdiv : n / 2 ≠ m / 2 := by
            have h1 : n % 2 = 0 := Nat.eq_of_beq_eq_true hnev
            have h2 : m % 2 = 0 := Nat.eq_of_beq_eq_true hmev
            omega
          simp [trieGetD, hm0, hnev, hmev,
            trieGetD_trieSetD_ne d l (n / 2) (m / 2) x hnd hmd hdiv]
        · simp [trieGetD, hm0, hnev, hmev]
        · simp [trieGetD, hm0, hnev, hmev]
        · have hdiv : n / 2 ≠ m / 2 := by
            have h1 : n % 2 ≠ 0 := fun h => hnev (Nat.beq_eq.mpr h)
            have h2 : m % 2 ≠ 0 := fun h => hmev (Nat.beq_eq.mpr h)
            omega
          simp [trieGetD, hm0, hnev, hmev,
            trieGetD_trieSetD_ne d r (n / 2) (m / 2) x hnd hmd hdiv]

/-- Default 12-bit (`< 4096`) trie lookup and insertion for LRAT variables and clause IDs. -/
abbrev trieCap : Nat := 4096

def trieGet {α : Type} (t : NatTrie α) (n : Nat) : Option α :=
  trieGetD 12 t n

def trieSet {α : Type} (t : NatTrie α) (n : Nat) (x : α) : NatTrie α :=
  trieSetD 12 t n x

theorem trieGet_empty {α : Type} (n : Nat) : trieGet (.empty : NatTrie α) n = none :=
  trieGetD_empty 12 n

theorem trieGet_trieSet_eq {α : Type} (t : NatTrie α) {n : Nat} (hn : n < trieCap) (x : α) :
    trieGet (trieSet t n x) n = some x :=
  trieGetD_trieSetD_eq 12 t n x hn

theorem trieGet_trieSet_ne {α : Type} (t : NatTrie α) {n m : Nat}
    (hn : n < trieCap) (hm : m < trieCap) (x : α) (hne : n ≠ m) :
    trieGet (trieSet t n x) m = trieGet t m :=
  trieGetD_trieSetD_ne 12 t n m x hn hm hne

/-- Balanced binary tree for `O(log N)` kernel traversal of large clause/certificate tables. -/
inductive ProofTree (α : Type) : Type where
  | leaf : α → ProofTree α
  | node : ProofTree α → ProofTree α → ProofTree α
  deriving Repr

def proofTreeAll {α : Type} (p : α → Bool) : ProofTree α → Bool
  | .leaf x => p x
  | .node l r => proofTreeAll p l && proofTreeAll p r

def proofTreeFold {α β : Type} (f : β → α → β) (init : β) : ProofTree α → β
  | .leaf x => f init x
  | .node l r => proofTreeFold f (proofTreeFold f init l) r

/-- Predicate that a `ProofTree` satisfies `P` at every leaf. -/
def ProofTreeForall {α : Type} (P : α → Prop) : ProofTree α → Prop
  | .leaf x => P x
  | .node l r => ProofTreeForall P l ∧ ProofTreeForall P r

theorem proofTreeForall_of_all {α : Type} {p : α → Bool} {P : α → Prop}
    (hp : ∀ x, p x = true → P x) :
    ∀ {t : ProofTree α}, proofTreeAll p t = true → ProofTreeForall P t
  | .leaf x, h => hp x h
  | .node l r, h => by
      simp only [proofTreeAll, Bool.and_eq_true] at h
      exact ⟨proofTreeForall_of_all hp h.1, proofTreeForall_of_all hp h.2⟩

/-- Boolean evaluation of a `(Bool × Nat)` literal (`(true, v)` positive, `(false, v)` negative). -/
def evalLit (a : Nat → Bool) (l : Lit) : Bool :=
  if l.1 then a l.2 else !(a l.2)

/-- Semantic satisfaction of a clause `c : List Lit` under assignment `a`. -/
def ClauseSat (a : Nat → Bool) (c : List Lit) : Prop :=
  ∃ l ∈ c, evalLit a l = true

theorem not_clauseSat_nil (a : Nat → Bool) : ¬ClauseSat a [] := by
  rintro ⟨l, hl, _⟩
  cases hl

/-- Consistency of a boolean assignment `a` with a partial assignment trie `m` on `< 4096`. -/
def TrieConsistent (a : Nat → Bool) (m : NatTrie Bool) : Prop :=
  ∀ v, v < trieCap → ∀ b, trieGet m v = some b → a v = b

theorem trieConsistent_empty (a : Nat → Bool) : TrieConsistent a .empty := by
  intro v _ b h
  rw [trieGet_empty] at h
  cases h

theorem trieConsistent_set {a : Nat → Bool} {m : NatTrie Bool} {v : Nat} {b : Bool}
    (hv_lt : v < trieCap) (hm : TrieConsistent a m) (hv : a v = b) :
    TrieConsistent a (trieSet m v b) := by
  intro w hw_lt bw hw
  by_cases hvw : v = w
  · subst hvw
    rw [trieGet_trieSet_eq m hv_lt b] at hw
    injection hw with hbw
    exact hbw ▸ hv
  · rw [trieGet_trieSet_ne m hv_lt hw_lt b hvw] at hw
    exact hm w hw_lt bw hw

/-- Typeclass-free equality test on `Bool`. -/
def boolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

/-- Typeclass-free equality test on `Lit = Bool × Nat`. -/
def litEq (u l : Lit) : Bool :=
  boolEq u.1 l.1 && Nat.beq u.2 l.2

theorem boolEq_iff (a b : Bool) : boolEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem litEq_iff (u l : Lit) : litEq u l = true ↔ u = l := by
  rcases u with ⟨ub, uv⟩
  rcases l with ⟨lb, lv⟩
  simp [litEq, boolEq_iff, Nat.beq_eq]

/-- Assume literal `l` is FALSE in partial assignment `m`. Returns `none` if contradictory,
and returns `some m` (conservative no-op) if `l.2 ≥ 4096`. -/
def assumeFalseLit (m : NatTrie Bool) (l : Lit) : Option (NatTrie Bool) :=
  if Nat.ble (l.2 + 1) trieCap then
    let needed := !l.1
    match trieGet m l.2 with
    | none => some (trieSet m l.2 needed)
    | some b => if boolEq b needed then some m else none
  else some m

theorem assumeFalseLit_sound {a : Nat → Bool} {m : NatTrie Bool} {l : Lit}
    (hm : TrieConsistent a m) (hl : evalLit a l = false) :
    ∃ m', assumeFalseLit m l = some m' ∧ TrieConsistent a m' := by
  unfold assumeFalseLit
  cases hcap : Nat.ble (l.2 + 1) trieCap
  · simp; exact hm
  · simp only [↓reduceIte]
    have hlt : l.2 < trieCap := by
      have hle := Nat.ble_eq.mp hcap
      omega
    have ha : a l.2 = !l.1 := by
      unfold evalLit at hl
      cases hl1 : l.1 <;> simp [hl1] at hl ⊢ <;> exact hl
    cases hget : trieGet m l.2 with
    | none =>
        exact ⟨trieSet m l.2 (!l.1), rfl, trieConsistent_set hlt hm ha⟩
    | some b =>
        have hb : b = a l.2 := (hm l.2 hlt b hget).symm
        have hbeq : boolEq b (!l.1) = true := (boolEq_iff b (!l.1)).mpr (hb.trans ha)
        simp only [hbeq, ↓reduceIte]
        exact ⟨m, rfl, hm⟩

def assumeFalseClause (m : NatTrie Bool) : List Lit → Option (NatTrie Bool)
  | [] => some m
  | l :: ls =>
      match assumeFalseLit m l with
      | none => none
      | some m' => withStrictTrie m' (fun mStrict => assumeFalseClause mStrict ls)

theorem assumeFalseClause_sound {a : Nat → Bool} :
    ∀ (c : List Lit) (m : NatTrie Bool),
      TrieConsistent a m → ¬ClauseSat a c →
      ∃ m', assumeFalseClause m c = some m' ∧ TrieConsistent a m'
  | [], m, hm, _ => ⟨m, rfl, hm⟩
  | l :: ls, m, hm, hnsat => by
      have hl_false : evalLit a l = false := by
        cases hev : evalLit a l with
        | false => rfl
        | true => exact False.elim (hnsat ⟨l, List.Mem.head ls, hev⟩)
      rcases assumeFalseLit_sound hm hl_false with ⟨m', hm', hcons'⟩
      have hnsat_tail : ¬ClauseSat a ls := fun ⟨x, hx, hsat⟩ =>
        hnsat ⟨x, List.Mem.tail l hx, hsat⟩
      dsimp only [assumeFalseClause]
      rw [hm']
      dsimp only
      rw [withStrictTrie_eq]
      exact assumeFalseClause_sound ls m' hcons' hnsat_tail

/-- Result of inspecting a hint clause under partial assignment `m`. -/
inductive HintScan : Type where
  | satisfied : HintScan
  | conflict : HintScan
  | unit : Lit → HintScan
  | notUnit : HintScan
  deriving DecidableEq

/-- Scan a hint clause `c` under `m` to see if it is satisfied, conflicting, or unit. -/
def scanHintAux (m : NatTrie Bool) (unitCand : Option Lit) : List Lit → HintScan
  | [] => match unitCand with | none => .conflict | some u => .unit u
  | l :: ls =>
      if !(Nat.ble (l.2 + 1) trieCap) then .notUnit
      else
        match trieGet m l.2 with
        | some b =>
            if boolEq b l.1 then .satisfied
            else scanHintAux m unitCand ls
        | none =>
            match unitCand with
            | none => scanHintAux m (some l) ls
            | some u => if litEq u l then scanHintAux m (some u) ls else .notUnit

theorem scanHintAux_some_ne_conflict (m : NatTrie Bool) :
    ∀ (c : List Lit) (u : Lit), scanHintAux m (some u) c ≠ .conflict
  | [], _ => by simp [scanHintAux]
  | l :: ls, u => by
      unfold scanHintAux
      cases hcap : Nat.ble (l.2 + 1) trieCap
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hget : trieGet m l.2 with
        | some b =>
            by_cases hbw : boolEq b l.1 = true
            · simp [hbw]
            · simp [hbw]; exact scanHintAux_some_ne_conflict m ls u
        | none =>
            by_cases hul : litEq u l = true
            · simp [hul]; exact scanHintAux_some_ne_conflict m ls u
            · simp [hul]

theorem scanHintAux_some_unit_eq (m : NatTrie Bool) :
    ∀ (c : List Lit) (u w : Lit), scanHintAux m (some u) c = .unit w → w = u
  | [], u, w, h => by
      simp [scanHintAux] at h
      exact h.symm
  | l :: ls, u, w, h => by
      unfold scanHintAux at h
      cases hcap : Nat.ble (l.2 + 1) trieCap
      · simp [hcap] at h
      · simp only [hcap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hget : trieGet m l.2 with
        | some b =>
            rw [hget] at h
            cases hbw : boolEq b l.1
            · simp [hbw] at h; exact scanHintAux_some_unit_eq m ls u w h
            · simp [hbw] at h
        | none =>
            rw [hget] at h
            cases hul : litEq u l
            · simp [hul] at h
            · simp [hul] at h; exact scanHintAux_some_unit_eq m ls u w h

theorem scanHintAux_some_sat {a : Nat → Bool} {m : NatTrie Bool} (hm : TrieConsistent a m) :
    ∀ (c : List Lit) (u : Lit),
      (∃ x ∈ c, evalLit a x = true) →
      evalLit a u = false →
      scanHintAux m (some u) c ≠ .unit u
  | [], _, ⟨_, hx, _⟩, _ => by cases hx
  | l :: ls, u, ⟨x, hx, hx_true⟩, hu_false => by
      unfold scanHintAux
      cases hcap : Nat.ble (l.2 + 1) trieCap
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hlt : l.2 < trieCap := by have := Nat.ble_eq.mp hcap; omega
        cases hget : trieGet m l.2 with
        | some b =>
            have hb : a l.2 = b := hm l.2 hlt b hget
            by_cases hbw : boolEq b l.1 = true
            · simp [hbw]
            · have hl_false : evalLit a l = false := by
                unfold evalLit
                cases hl1 : l.1 <;> cases b <;> simp [boolEq, hl1, hb] at hbw ⊢
              have hsat' : ∃ y ∈ ls, evalLit a y = true := by
                rcases List.mem_cons.mp hx with rfl | hmem
                · rw [hl_false] at hx_true; cases hx_true
                · exact ⟨x, hmem, hx_true⟩
              simp [hbw]
              exact scanHintAux_some_sat hm ls u hsat' hu_false
        | none =>
            by_cases hul : litEq u l = true
            · have heq : u = l := (litEq_iff u l).mp hul
              have hsat' : ∃ y ∈ ls, evalLit a y = true := by
                rcases List.mem_cons.mp hx with rfl | hmem
                · rw [← heq, hu_false] at hx_true; cases hx_true
                · exact ⟨x, hmem, hx_true⟩
              simp [hul]
              exact scanHintAux_some_sat hm ls u hsat' hu_false
            · simp [hul]

theorem scanHintAux_none_sound {a : Nat → Bool} {m : NatTrie Bool} (hm : TrieConsistent a m) :
    ∀ (c : List Lit),
      (∃ l ∈ c, evalLit a l = true) →
      scanHintAux m none c ≠ .conflict ∧
      (∀ w, scanHintAux m none c = .unit w → w.2 < trieCap ∧ evalLit a w = true)
  | [], ⟨_, hl, _⟩ => by cases hl
  | l :: ls, ⟨x, hx, hx_true⟩ => by
      unfold scanHintAux
      cases hcap : Nat.ble (l.2 + 1) trieCap
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hlt : l.2 < trieCap := by have := Nat.ble_eq.mp hcap; omega
        cases hget : trieGet m l.2 with
        | some b =>
            have hb : a l.2 = b := hm l.2 hlt b hget
            by_cases hbw : boolEq b l.1 = true
            · simp [hbw]
            · have hl_false : evalLit a l = false := by
                unfold evalLit
                cases hl1 : l.1 <;> cases b <;> simp [boolEq, hl1, hb] at hbw ⊢
              have hsat' : ∃ y ∈ ls, evalLit a y = true := by
                rcases List.mem_cons.mp hx with rfl | hmem
                · rw [hl_false] at hx_true; cases hx_true
                · exact ⟨x, hmem, hx_true⟩
              simp only [hbw, Bool.false_eq_true, ↓reduceIte]
              exact scanHintAux_none_sound hm ls hsat'
        | none =>
            refine ⟨scanHintAux_some_ne_conflict m ls l, ?_⟩
            intro w hw
            have hwl : w = l := scanHintAux_some_unit_eq m ls l w hw
            subst hwl
            refine ⟨hlt, ?_⟩
            cases hl_ev : evalLit a w with
            | true => rfl
            | false =>
                have hsat' : ∃ y ∈ ls, evalLit a y = true := by
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · rw [hl_ev] at hx_true; cases hx_true
                  · exact ⟨x, hmem, hx_true⟩
                exact False.elim (scanHintAux_some_sat hm ls w hsat' hl_ev hw)

/-- Semantic soundness of `ClauseDB` at assignment `a` on clause IDs `< 4096`. -/
def DBValid (a : Nat → Bool) (db : NatTrie (List Lit)) : Prop :=
  ∀ cid, cid < trieCap → ∀ c, trieGet db cid = some c → ClauseSat a c

theorem dbValid_empty (a : Nat → Bool) : DBValid a .empty := by
  intro cid _ c h
  rw [trieGet_empty] at h
  cases h

theorem dbValid_set {a : Nat → Bool} {db : NatTrie (List Lit)} {cid : Nat} {c : List Lit}
    (hcid : cid < trieCap) (hdb : DBValid a db) (hc : ClauseSat a c) :
    DBValid a (trieSet db cid c) := by
  intro k hk ck hget
  by_cases hck : cid = k
  · subst hck
    rw [trieGet_trieSet_eq db hcid c] at hget
    injection hget with heq
    exact heq ▸ hc
  · rw [trieGet_trieSet_ne db hcid hk c hck] at hget
    exact hdb k hk ck hget

/-- Propagate hint clause IDs under partial assignment `m`. Returns `true` iff a conflict is derived. -/
def checkHints (db : NatTrie (List Lit)) (m : NatTrie Bool) : List Nat → Bool
  | [] => false
  | hid :: rest =>
      if !(Nat.ble (hid + 1) trieCap) then false
      else
        match trieGet db hid with
        | none => false
        | some hc =>
            match scanHintAux m none hc with
            | .conflict => true
            | .unit u => withStrictTrie (trieSet m u.2 u.1) (fun m' => checkHints db m' rest)
            | .satisfied => checkHints db m rest
            | .notUnit => false

theorem checkHints_sound {a : Nat → Bool} {db : NatTrie (List Lit)} (hdb : DBValid a db) :
    ∀ (hints : List Nat) (m : NatTrie Bool),
      TrieConsistent a m →
      checkHints db m hints = true → False
  | [], _, _, h => by simp [checkHints] at h
  | hid :: rest, m, hm, h => by
      unfold checkHints at h
      cases hcap : Nat.ble (hid + 1) trieCap
      · simp [hcap] at h
      · simp only [hcap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hlt : hid < trieCap := by have := Nat.ble_eq.mp hcap; omega
        cases hget : trieGet db hid with
        | none => simp [hget] at h
        | some hc =>
            rw [hget] at h
            dsimp only at h
            have hsat : ClauseSat a hc := hdb hid hlt hc hget
            have ⟨hne_conf, hunit⟩ := scanHintAux_none_sound hm hc hsat
            cases hscan : scanHintAux m none hc with
            | conflict => exact hne_conf hscan
            | satisfied =>
                rw [hscan] at h
                exact checkHints_sound hdb rest m hm h
            | notUnit => rw [hscan] at h; cases h
            | unit u =>
                rw [hscan] at h
                dsimp only at h
                rw [withStrictTrie_eq] at h
                rcases hunit u hscan with ⟨hu_lt, hu_true⟩
                have ha_u : a u.2 = u.1 := by
                  unfold evalLit at hu_true
                  cases hu1 : u.1 <;> simp [hu1] at hu_true ⊢ <;> exact hu_true
                exact checkHints_sound hdb rest (trieSet m u.2 u.1)
                  (trieConsistent_set hu_lt hm ha_u) h

/-- Verify a single RUP derivation step `(clause, hints)`. -/
def checkRupStep (db : NatTrie (List Lit)) (c : List Lit) (hints : List Nat) : Bool :=
  match assumeFalseClause .empty c with
  | none => true
  | some m0 => checkHints db m0 hints

theorem checkRupStep_sound {a : Nat → Bool} {db : NatTrie (List Lit)}
    (hdb : DBValid a db) {c : List Lit} {hints : List Nat}
    (hok : checkRupStep db c hints = true) :
    ClauseSat a c :=
  Classical.byContradiction fun hnsat => by
    rcases assumeFalseClause_sound c .empty (trieConsistent_empty a) hnsat with ⟨m0, hm0, hcons0⟩
    unfold checkRupStep at hok
    rw [hm0] at hok
    exact checkHints_sound hdb hints m0 hcons0 hok

/-- Single LRAT step: `(newCid, derivedClause, hintCids)`. -/
structure LratStep : Type where
  cid : Nat
  clause : List Lit
  hints : List Nat
  deriving Repr

/-- Tree-structured LRAT execution so proofs of arbitrary length have `O(log N)` AST depth. -/
def runLratTree (db : NatTrie (List Lit)) : ProofTree LratStep → Option (NatTrie (List Lit) × Bool)
  | .leaf s =>
      if !(Nat.ble (s.cid + 1) trieCap) then none
      else if checkRupStep db s.clause s.hints then
        if s.clause.isEmpty then some (db, true)
        else withStrictTrie (trieSet db s.cid s.clause) (fun db' => some (db', false))
      else none
  | .node l r =>
      match runLratTree db l with
      | none => none
      | some (db', true) => some (db', true)
      | some (db', false) => runLratTree db' r

def checkLratTree (db : NatTrie (List Lit)) (steps : ProofTree LratStep) : Bool :=
  withStrictTrie db (fun dbStrict =>
    match runLratTree dbStrict steps with
    | some (_, true) => true
    | _ => false)

theorem runLratTree_sound {a : Nat → Bool} :
    ∀ (steps : ProofTree LratStep) (db db' : NatTrie (List Lit)) (done : Bool),
      DBValid a db →
      runLratTree db steps = some (db', done) →
      DBValid a db' ∧ (done = true → False)
  | .leaf s, db, db', done, hdb, h => by
      unfold runLratTree at h
      cases hcap : Nat.ble (s.cid + 1) trieCap
      · simp [hcap] at h
      · simp only [hcap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hcid : s.cid < trieCap := by have := Nat.ble_eq.mp hcap; omega
        cases hrup : checkRupStep db s.clause s.hints
        · simp [hrup] at h
        · simp only [hrup, ↓reduceIte] at h
          have hsat : ClauseSat a s.clause := checkRupStep_sound hdb hrup
          cases hemp : s.clause.isEmpty
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte, withStrictTrie_eq,
              Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨dbValid_set hcid hdb hsat, fun hd => by cases hd⟩
          · simp only [hemp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨hdb, fun _ => ?_⟩
            have hnil : s.clause = [] := List.isEmpty_iff.mp hemp
            rw [hnil] at hsat
            exact not_clauseSat_nil a hsat
  | .node l r, db, db', done, hdb, h => by
      unfold runLratTree at h
      cases hl : runLratTree db l with
      | none => simp [hl] at h
      | some resL =>
          rw [hl] at h
          rcases resL with ⟨dbM, doneL⟩
          have ⟨hdbM, hfalseL⟩ := runLratTree_sound l db dbM doneL hdb hl
          cases doneL
          · exact runLratTree_sound r dbM db' done hdbM h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨hdbM, hfalseL⟩

/-- Build a clause `NatTrie` from a `ProofTree` of `(cid, clause)` entries (ignoring `cid ≥ 4096`). -/
def insertClauseEntry (db : NatTrie (List Lit)) (entry : Nat × List Lit) : NatTrie (List Lit) :=
  withStrictTrie db (fun dbS =>
    if Nat.ble (entry.1 + 1) trieCap then trieSet dbS entry.1 entry.2 else dbS)

def buildClauseDB (t : ProofTree (Nat × List Lit)) : NatTrie (List Lit) :=
  proofTreeFold insertClauseEntry .empty t

theorem buildClauseDB_aux_sound {a : Nat → Bool} :
    ∀ (t : ProofTree (Nat × List Lit)) (db : NatTrie (List Lit)),
      DBValid a db →
      ProofTreeForall (fun entry => ClauseSat a entry.2) t →
      DBValid a (proofTreeFold insertClauseEntry db t)
  | .leaf entry, db, hdb, ht => by
      dsimp only [proofTreeFold, insertClauseEntry]
      rw [withStrictTrie_eq]
      cases hcap : Nat.ble (entry.1 + 1) trieCap
      · simp; exact hdb
      · simp only [↓reduceIte]
        have hlt : entry.1 < trieCap := by have := Nat.ble_eq.mp hcap; omega
        exact dbValid_set hlt hdb ht
  | .node l r, db, hdb, ⟨hl, hr⟩ =>
      buildClauseDB_aux_sound r _ (buildClauseDB_aux_sound l db hdb hl) hr

theorem buildClauseDB_sound {a : Nat → Bool} (t : ProofTree (Nat × List Lit))
    (ht : ProofTreeForall (fun entry => ClauseSat a entry.2) t) :
    DBValid a (buildClauseDB t) :=
  buildClauseDB_aux_sound t .empty (dbValid_empty a) ht

/-- Master LRAT refutation theorem: if every initial clause in `clauses` is satisfied by `a` and
`checkLratTree (buildClauseDB clauses) steps = true`, we obtain `False`. -/
theorem verifyLratTree_unsat {a : Nat → Bool}
    (clauses : ProofTree (Nat × List Lit)) (steps : ProofTree LratStep)
    (hclauses : ProofTreeForall (fun entry => ClauseSat a entry.2) clauses)
    (hproof : checkLratTree (buildClauseDB clauses) steps = true) :
    False := by
  unfold checkLratTree at hproof
  rw [withStrictTrie_eq] at hproof
  cases hrun : runLratTree (buildClauseDB clauses) steps with
  | none => simp [hrun] at hproof
  | some res =>
      rw [hrun] at hproof
      rcases res with ⟨db', done⟩
      cases done
      · simp at hproof
      · exact (runLratTree_sound steps _ db' true (buildClauseDB_sound clauses hclauses) hrun).2 rfl

/-- Insert already-verified step clauses into `db` without re-checking their hints. -/
def insertStepClauses (db : NatTrie (List Lit)) (steps : ProofTree LratStep) : NatTrie (List Lit) :=
  proofTreeFold (fun d s => insertClauseEntry d (s.cid, s.clause)) db steps

theorem insertStepClauses_sound {a : Nat → Bool} :
    ∀ (steps : ProofTree LratStep) (db : NatTrie (List Lit)),
      DBValid a db →
      ProofTreeForall (fun s => ClauseSat a s.clause) steps →
      DBValid a (insertStepClauses db steps)
  | .leaf s, db, hdb, hs => by
      dsimp only [insertStepClauses, proofTreeFold, insertClauseEntry]
      rw [withStrictTrie_eq]
      cases hcap : Nat.ble (s.cid + 1) trieCap
      · simp; exact hdb
      · simp only [↓reduceIte]
        have hlt : s.cid < trieCap := by have := Nat.ble_eq.mp hcap; omega
        exact dbValid_set hlt hdb hs
  | .node l r, db, hdb, ⟨hl, hr⟩ =>
      insertStepClauses_sound r _ (insertStepClauses_sound l db hdb hl) hr

/-- Execute a non-terminal batch of RUP steps, returning the updated clause database. -/
def runStepBatch (db : NatTrie (List Lit)) : ProofTree LratStep → Option (NatTrie (List Lit))
  | .leaf s =>
      if !(Nat.ble (s.cid + 1) trieCap) then none
      else if checkRupStep db s.clause s.hints then
        withStrictTrie (trieSet db s.cid s.clause) some
      else none
  | .node l r =>
      match runStepBatch db l with
      | none => none
      | some db' => runStepBatch db' r

def checkStepBatch (db : NatTrie (List Lit)) (steps : ProofTree LratStep) : Bool :=
  withStrictTrie db (fun dbS =>
    match runStepBatch dbS steps with
    | some _ => true
    | none => false)

theorem runStepBatch_sound {a : Nat → Bool} :
    ∀ (steps : ProofTree LratStep) (db db' : NatTrie (List Lit)),
      DBValid a db →
      runStepBatch db steps = some db' →
      DBValid a db' ∧ ProofTreeForall (fun s => ClauseSat a s.clause) steps
  | .leaf s, db, db', hdb, h => by
      unfold runStepBatch at h
      cases hcap : Nat.ble (s.cid + 1) trieCap
      · simp [hcap] at h
      · simp only [hcap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hcid : s.cid < trieCap := by have := Nat.ble_eq.mp hcap; omega
        cases hrup : checkRupStep db s.clause s.hints
        · simp [hrup] at h
        · simp only [hrup, ↓reduceIte, withStrictTrie_eq, Option.some.injEq] at h
          subst h
          have hsat : ClauseSat a s.clause := checkRupStep_sound hdb hrup
          exact ⟨dbValid_set hcid hdb hsat, hsat⟩
  | .node l r, db, db', hdb, h => by
      unfold runStepBatch at h
      cases hl : runStepBatch db l with
      | none => simp [hl] at h
      | some dbM =>
          rw [hl] at h
          have ⟨hdbM, hsatL⟩ := runStepBatch_sound l db dbM hdb hl
          have ⟨hdb', hsatR⟩ := runStepBatch_sound r dbM db' hdbM h
          exact ⟨hdb', hsatL, hsatR⟩

theorem checkStepBatch_sound {a : Nat → Bool}
    {db : NatTrie (List Lit)} {steps : ProofTree LratStep}
    (hdb : DBValid a db) (hok : checkStepBatch db steps = true) :
    ProofTreeForall (fun s => ClauseSat a s.clause) steps := by
  unfold checkStepBatch at hok
  rw [withStrictTrie_eq] at hok
  cases hrun : runStepBatch db steps with
  | none => simp [hrun] at hok
  | some db' => exact (runStepBatch_sound steps db db' hdb hrun).2

/-- Three-stage batched LRAT refutation theorem for large proofs split across separate checkpoints. -/
theorem verifyLratThreeBatches_unsat {a : Nat → Bool}
    (clauses : ProofTree (Nat × List Lit))
    (stepsA stepsB stepsC : ProofTree LratStep)
    (hclauses : ProofTreeForall (fun entry => ClauseSat a entry.2) clauses)
    (hA : checkStepBatch (buildClauseDB clauses) stepsA = true)
    (hB : checkStepBatch (insertStepClauses (buildClauseDB clauses) stepsA) stepsB = true)
    (hC : checkLratTree
      (insertStepClauses (insertStepClauses (buildClauseDB clauses) stepsA) stepsB)
      stepsC = true) :
    False := by
  have hdbZero := buildClauseDB_sound clauses hclauses
  have hsatA := checkStepBatch_sound hdbZero hA
  have hdbOne := insertStepClauses_sound stepsA _ hdbZero hsatA
  have hsatB := checkStepBatch_sound hdbOne hB
  have hdbTwo := insertStepClauses_sound stepsB _ hdbOne hsatB
  unfold checkLratTree at hC
  rw [withStrictTrie_eq] at hC
  cases hrun : runLratTree
      (insertStepClauses (insertStepClauses (buildClauseDB clauses) stepsA) stepsB) stepsC with
  | none => simp [hrun] at hC
  | some res =>
      rw [hrun] at hC
      rcases res with ⟨db', done⟩
      cases done
      · simp at hC
      · exact (runLratTree_sound stepsC _ db' true hdbTwo hrun).2 rfl

end TruthMines.NoThreeInLineOpenOrders
