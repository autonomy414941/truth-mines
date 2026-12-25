module

public import TruthMines.Results.StrictStability.Complete

/-! Each row of the binary tree stores a vector of unary counters.
To increment, place a token in the first right child. To decrement,
suppress the copy of the first token. Only one prefix bit per register
is needed. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability.Rows

structure Action (Q J : Type) where
  dest : Q
  inc : J → Bool
  dec : J → Bool

structure Process (Q J : Type) where
  initial : Q
  action : Bool → Q → (J → Bool) → Action Q J
  live : Bool → Q → Prop

structure Row (Q J : Type) where
  state : Q
  word : ℕ → J → Bool

variable {Q J : Type}

def count (w : ℕ → J → Bool) (j : J) : ℕ → ℕ
  | 0 => 0
  | n+1 => count w j n + (w n j).toNat

def seen (w : ℕ → J → Bool) (n : ℕ) (j : J) := decide (0 < count w j n)

theorem seen_succ (w : ℕ → J → Bool) (n : ℕ) (j : J) :
    seen w (n+1) j = (seen w n j || w n j) := by
  by_cases hw : w n j = true <;> simp [seen,count,hw]

def left (p : Action Q J) (seen' token : J → Bool) (j : J) : Bool :=
  token j && (!p.dec j || seen' j)

def right (p : Action Q J) (first : Bool) (j : J) : Bool := first && p.inc j

def grow (p : Action Q J) (w : ℕ → J → Bool) (k : ℕ) : J → Bool :=
  if k%2=0 then left p (seen w (k/2)) (w (k/2)) else right p (decide (k/2=0))

theorem grow_left (p : Action Q J) (w : ℕ → J → Bool) (n : ℕ) :
    grow p w (2*n) = left p (seen w n) (w n) := by simp [grow]

theorem grow_right (p : Action Q J) (w : ℕ → J → Bool) (n : ℕ) :
    grow p w (2*n+1) = right p (decide (n=0)) := by
  simp only [grow,show (2*n+1)%2=1 by omega,one_ne_zero,↓reduceIte]
  simp [show (2*n+1)/2=n by omega]

theorem count_grow (p : Action Q J) (w : ℕ → J → Bool) (j : J) (n : ℕ) :
    count (grow p w) j (2*n) =
      (count w j n - (p.dec j).toNat) + (if n=0 then 0 else (p.inc j).toNat) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,count,count,ih,grow_right,grow_left,count]
    simp only [left,right,seen]
    by_cases hn : n=0
    · subst n
      cases w 0 j <;> cases p.dec j <;> cases p.inc j <;> simp [count]
    · cases w n j <;> cases p.dec j <;> by_cases hh : 0 < count w j n <;>
        simp [hn,hh] <;> omega

def active (n r : ℕ) := decide (r<n)

def op (P : Process Q J) (n r : ℕ) (x : Row Q J) :=
  P.action (active n r) x.state (seen x.word (2^r))

def rows (P : Process Q J) (n : ℕ) : ℕ → Row Q J
  | 0 => ⟨P.initial,fun _ _ => false⟩
  | r+1 =>
      let x := rows P n r
      let p := op P n r x
      ⟨p.dest, grow p x.word⟩

def val (P : Process Q J) (n r : ℕ) (j : J) := count (rows P n r).word j (2^r)

def stepAt (P : Process Q J) (n r : ℕ) := op P n r (rows P n r)

theorem stepAt_eq (P : Process Q J) (n r : ℕ) :
    stepAt P n r = P.action (active n r) (rows P n r).state
      (fun j => decide (0 < val P n r j)) := rfl

theorem val_zero (P : Process Q J) (n : ℕ) (j : J) : val P n 0 j = 0 := by
  simp [val,rows,count]

theorem val_step (P : Process Q J) (n r : ℕ) (j : J) :
    val P n (r+1) j = val P n r j - ((stepAt P n r).dec j).toNat +
      ((stepAt P n r).inc j).toNat := by
  unfold val
  rw [pow_succ',rows]
  exact (count_grow (stepAt P n r) (rows P n r).word j (2^r)).trans
    (by simp)

def Forever (P : Process Q J) (n : ℕ) :=
  ∀ r, P.live (active n r) (rows P n r).state

structure Cell (Q J : Type) where
  first : Bool
  last : Bool
  mark : Bool
  state : Q
  present : J → Bool
  prefixSeen : J → Bool
  token : J → Bool

open scoped Classical

set_option synthInstance.maxSize 1024 in
deriving instance Fintype for Cell

def paint (P : Process Q J) (n r i : ℕ) : Cell Q J where
  first := decide (i=0)
  last := decide (i+1=2^r)
  mark := active n r
  state := (rows P n r).state
  present := seen (rows P n r).word (2^r)
  prefixSeen := seen (rows P n r).word i
  token := (rows P n r).word i

def after (a : Cell Q J) (j : J) := a.prefixSeen j || a.token j

def across (P : Process Q J) (a b : Cell Q J) : Prop :=
  P.live a.mark a.state ∧
  (a.first = true → a.prefixSeen = fun _ => false) ∧
  (a.last = true → a.present = after a) ∧
  (a.last = false → b.prefixSeen = after a ∧ b.present = a.present)

def below (P : Process Q J) (a b c : Cell Q J) : Prop :=
  let p := P.action a.mark a.state a.present
  b.first = a.first ∧ c.first = false ∧ b.last = false ∧ c.last = a.last ∧
  b.state = p.dest ∧ c.state = p.dest ∧
  b.token = left p a.prefixSeen a.token ∧ c.token = right p a.first

theorem paint_after (P : Process Q J) (n r i : ℕ) :
    after (paint P n r i) = seen (rows P n r).word (i+1) := by
  funext j
  exact (seen_succ _ _ _).symm

theorem paint_across {P : Process Q J} {n : ℕ} (h : Forever P n) (r i : ℕ) (b : Cell Q J)
    (hb : i+1≠2^r → b=paint P n r (i+1)) :
    across P (paint P n r i) b := by
  refine ⟨h r,?_,?_,?_⟩
  · intro hi
    have hu : i=0 := by simpa [paint] using hi
    subst i
    funext j
    simp [paint,seen,count]
  · intro hi
    have hu : i+1=2^r := by simpa [paint] using hi
    rw [paint_after,hu]
    rfl
  · intro hi
    rw [hb (by simpa [paint] using hi),paint_after]
    exact ⟨rfl,rfl⟩

theorem paint_below (P : Process Q J) (n r i : ℕ) :
    below P (paint P n r i) (paint P n (r+1) (2*i)) (paint P n (r+1) (2*i+1)) := by
  refine ⟨?_,?_,?_,?_,rfl,rfl,?_,?_⟩
  · simp [paint]
  · simp [paint]
  · simp only [paint,decide_eq_false_iff_not,pow_succ]
    omega
  · simp only [paint,pow_succ,decide_eq_decide]
    omega
  · exact grow_left (stepAt P n r) (rows P n r).word i
  · exact grow_right (stepAt P n r) (rows P n r).word i

end TruthMines.Results.StrictStability.Rows
