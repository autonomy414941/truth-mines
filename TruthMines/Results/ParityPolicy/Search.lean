module

public import TruthMines.Results.ParityPolicy.Pencils

/-!
Count the polynomial matrix and scalar tests of the adaptive search.
A test asks for the rank of one contraction or the value (zero or
nonzero) of one word. A single bound controls both word lengths and
the polynomial degrees allowed in the directions.
-/

@[expose] public section

open Matrix Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι α β : Type}

@[simp] theorem small_cons {H : ℕ} {a : Vec ι} {l : Word ι} :
    Small H (a::l) ↔ (∀ i, (a i).natDegree ≤ H) ∧ Small H l := by
  simp [Small]

@[simp] theorem small_append {H : ℕ} {l r : Word ι} :
    Small H (l ++ r) ↔ Small H l ∧ Small H r := by
  simp [Small, or_imp, forall_and]

variable [Fintype ι] [DecidableEq ι]

namespace Search

variable {f : Bits ι → Bit} {b c d H : ℕ}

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
