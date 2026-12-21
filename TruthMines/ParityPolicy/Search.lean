import TruthMines.ParityPolicy.Pencils

/-!
Count the polynomial matrix and scalar tests of the adaptive search.
A test asks for the rank of one contraction or the value (zero or
nonzero) of one word. A single bound controls both word lengths and
the polynomial degrees allowed in the directions.
-/

open Matrix Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

abbrev Vec (ι : Type) := ι → Poly
abbrev Word (ι : Type) := List (Vec ι)

variable {ι α β : Type}

def Small (H : ℕ) (l : Word ι) : Prop :=
  ∀ v ∈ l, ∀ i, (v i).natDegree ≤ H

@[simp] theorem small_cons {H : ℕ} {a : Vec ι} {l : Word ι} :
    Small H (a::l) ↔ (∀ i, (a i).natDegree ≤ H) ∧ Small H l := by
  simp [Small]

@[simp] theorem small_append {H : ℕ} {l r : Word ι} :
    Small H (l ++ r) ↔ Small H l ∧ Small H r := by
  simp [Small, or_imp, forall_and]

inductive Test (ι : Type) where
  | rank (l : Word ι)
  | signal (l : Word ι)

def Test.word : Test ι → Word ι
  | .rank l | .signal l => l

inductive Search (ι α : Type) where
  | done (a : α)
  | ask (q : Test ι) (next : ℕ → Search ι α)

namespace Search

def bind : Search ι α → (α → Search ι β) → Search ι β
  | .done a, k => k a
  | .ask q next, k => .ask q (fun i => (next i).bind k)

def measure (l : Word ι) : Search ι ℕ := .ask (.rank l) .done

def signal (l : Word ι) : Search ι ℕ := .ask (.signal l) .done

/-- Linear scan with early exit. -/
def scan (p : α → Search ι Bool) : List α → Search ι (Option α)
  | [] => .done none
  | x :: xs => (p x).bind (fun b => if b then .done (some x) else scan p xs)

def pick (s : Finset α) (p : α → Search ι Bool) := scan p s.toList

end Search

variable [Fintype ι] [DecidableEq ι]

def matrix (f : Bits ι → Bit) (l : Word ι) := gram (C ∘ f) l

def score (f : Bits ι → Bit) (l : Word ι) := ((matrix f l).map up).rank

def active (f : Bits ι → Bit) (l : Word ι) : Prop :=
  applyList l (C ∘ f) 0 ≠ 0

def reply (f : Bits ι → Bit) : Test ι → ℕ := by
  classical
  exact fun q => match q with
    | .rank l => score f l
    | .signal l => if active f l then 1 else 0

namespace Search

variable {f : Bits ι → Bit} {b c d H : ℕ}

def eval (f : Bits ι → Bit) : Search ι α → α
  | .done a => a
  | .ask q next => (next (reply f q)).eval f

@[simp] theorem eval_done (a : α) : (done a).eval f = a := rfl

@[simp] theorem eval_bind (s : Search ι α) (k : α → Search ι β) :
    (s.bind k).eval f = (k (s.eval f)).eval f := by
  induction s with
  | done => rfl
  | ask q next ih => rw [bind, eval, ih, eval]

@[simp] theorem eval_measure (l : Word ι) : (measure l).eval f = score f l := rfl

@[simp] theorem eval_signal (l : Word ι) :
    (signal l).eval f ≠ 0 ↔ active f l := by
  classical
  simp [signal, eval, reply]

theorem pick_some {s : Finset α} {p : α → Search ι Bool} {x : α}
    (h : (pick s p).eval f = some x) : x ∈ s ∧ (p x).eval f = true := by
  rw [← Finset.mem_toList]
  unfold pick at h
  generalize s.toList = l at *
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [scan,eval_bind] at h
    split at h
    · simp only [eval_done,Option.some.injEq] at h
      subst y
      exact ⟨List.mem_cons_self, by assumption⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

theorem pick_none {s : Finset α} {p : α → Search ι Bool}
    (h : (pick s p).eval f = none) (x : α) (hx : x ∈ s) :
    (p x).eval f ≠ true := by
  rw [← Finset.mem_toList] at hx
  unfold pick at h
  generalize s.toList = l at *
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [scan,eval_bind] at h
    split at h
    · cases h
    · rcases List.mem_cons.mp hx with rfl | hx
      · assumption
      · exact ih h hx

/-- Along the path on this input, count all tests and limit their sizes. -/
def Within (f : Bits ι → Bit) (d H : ℕ) : Search ι α → ℕ → Prop
  | .done _, _ => True
  | .ask _ _, 0 => False
  | .ask q next, b+1 => q.word.length ≤ d ∧ Small H q.word ∧
      (next (reply f q)).Within f d H b

theorem Within.mono {s : Search ι α} (h : s.Within f d H b) (hbc : b ≤ c) :
    s.Within f d H c := by
  induction s generalizing b c with
  | done => exact True.intro
  | ask q next ih =>
    cases b with
    | zero => exact False.elim h
    | succ b =>
      cases c with
      | zero => omega
      | succ c => exact ⟨h.1,h.2.1,ih _ h.2.2 (by omega)⟩

theorem Within.bind {s : Search ι α} {k : α → Search ι β}
    (h : s.Within f d H b) (hk : (k (s.eval f)).Within f d H c) :
    (s.bind k).Within f d H (b+c) := by
  induction s generalizing b with
  | done => exact hk.mono (Nat.le_add_left _ _)
  | ask q next ih =>
    cases b with
    | zero => exact False.elim h
    | succ b =>
      rw [Nat.succ_add]
      exact ⟨h.1,h.2.1,ih _ h.2.2 hk⟩

theorem within_measure {l : Word ι} (hl : l.length ≤ d) (hs : Small H l) :
    (measure l).Within f d H 1 := ⟨hl,hs,True.intro⟩

theorem within_signal {l : Word ι} (hl : l.length ≤ d) (hs : Small H l) :
    (signal l).Within f d H 1 := ⟨hl,hs,True.intro⟩

theorem within_pick {s : Finset α} {p : α → Search ι Bool}
    (h : ∀ x ∈ s, (p x).Within f d H b) :
    (pick s p).Within f d H (s.card * b) := by
  have ha : ∀ x ∈ s.toList, (p x).Within f d H b :=
    fun x hx => h _ (Finset.mem_toList.mp hx)
  unfold pick
  rw [← Finset.length_toList]
  generalize s.toList = l at *
  induction l with
  | nil => exact True.intro
  | cons x l ih =>
    rw [scan,List.length_cons,Nat.succ_mul,add_comm]
    apply Within.bind (ha x List.mem_cons_self)
    split
    · exact True.intro
    · exact ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))

end Search

end

end TruthMines.ParityPolicy
