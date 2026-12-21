-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Universal

/-!
# An unambiguous verifier convention

A transcript has one position per time step. Only an instruction that
actually guesses may have a nonzero choice. Thus unused positions in a
padded computation do not introduce extra accepting witnesses.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle.Stack
open Switch
noncomputable section

def used (z : Key) (s : Config) : Prop := (fetch z s.pc).op = 6
instance (z : Key) (s : Config) : Decidable (used z s) := by unfold used; infer_instance

def canonical (r : Replies) (z x : Key) (c : Tape) (t : ℕ) : Prop :=
  ∀ k, k < t → ¬used z (run r z x c k) → c k = false

variable {t : ℕ}

def trim (r : Replies) (z x : Key) (a : Block t) : Block t :=
  fun i ↦ if used z (run r z x (tape a) i.val) then a i else false

lemma unused (r : Replies) (z : Key) (s : Config) (h : ¬ used z s) (b c : Bool) :
    step r z b s = step r z c s := by
  unfold used at h
  dsimp only [step,advance]
  split <;> first | rfl | contradiction

lemma trimmed (r : Replies) (z x : Key) (a : Block t) {k : ℕ} (hk : k ≤ t) :
    run r z x (tape (trim r z x a)) k = run r z x (tape a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,run,ih (by omega)]
    by_cases h : used z (run r z x (tape a) k)
    · have he : tape (trim r z x a) k = tape a k := by
        simp [tape,trim,show k < t by omega,h]
      rw [he]
    · exact unused _ _ _ h _ _

lemma canonical_trim (r : Replies) (z x : Key) (a : Block t) :
    canonical r z x (tape (trim r z x a)) t := by
  intro i hi h
  rw [trimmed _ _ _ _ hi.le] at h
  simp [tape,trim,hi,h]

/-- The complete bounded machine problem, with paths in canonical form. -/
def path (j : Job) (A : Table) (w : Key) : Prop :=
  w.1 = j.time ∧
  canonical (direct A) j.machine j.input (tape w.2) j.time ∧
  acceptsAt (direct A) j.machine j.input (tape w.2) j.time = true

theorem path_iff (j : Job) (A : Table) :
    j.innerTest A = true ↔ ∃ w, path j A w := by
  rcases j with ⟨z,x,k⟩
  rw [Job.innerTest,nondet_iff]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨⟨k,trim (direct A) z x a⟩,rfl,canonical_trim _ _ _ _,?_⟩
    change acceptsAt (direct A) z x (tape (trim (direct A) z x a)) k = true
    unfold acceptsAt
    rw [trimmed _ _ _ _ le_rfl]
    exact ha
  · rintro ⟨⟨m,a⟩,hm,_,ha⟩
    change m = k at hm
    subst m
    exact ⟨a,ha⟩

lemma serial_eq {u v : Key} (h : u.1 = v.1) (he : binary u.2 = binary v.2) : u = v := by
  rcases u with ⟨k,a⟩
  rcases v with ⟨m,b⟩
  change k = m at h
  subst m
  rw [show a = b from binary_inj he]

/-- The location is encoded by its full bit string. The corresponding
address can be obtained using rawKey or slotKey. -/
def witness (A : Table) : Request → Key → Prop
  | .empty => fun _ ↦ False
  | .base z => path (Job.parse z) A
  | .cell z b => fun w ↦ w.1 = payloadLen z ∧ A (slot z b,binary w.2) = true
  | .row b x y => fun w ↦ w.1 = x.1 ∧ rowAccept b x y A (binary w.2)

theorem witness_iff {A : Table} (ha : Valid (tagged universal) A) (q : Request) :
    q.eval universal A = true ↔ ∃ w, witness A q w := by
  cases q with
  | empty => simp [Request.eval,witness]
  | base z => exact path_iff _ _
  | cell z b =>
    rw [Request.eval,mark_iff]
    constructor
    · rintro ⟨l,hl,he⟩
      obtain ⟨w,rfl⟩ := binary_onto (n := payloadLen z) hl
      exact ⟨⟨_,w⟩,rfl,he⟩
    · rintro ⟨⟨m,v⟩,hm,he⟩
      change m = payloadLen z at hm
      subst m
      exact ⟨_,binary_lt v,he⟩
  | row b x y =>
    obtain ⟨h,hb,_⟩ := ha.row_accept b x y
    rw [Request.eval,h]
    constructor
    · rintro ⟨l,he⟩
      obtain ⟨w,rfl⟩ := binary_onto (hb _ he)
      exact ⟨⟨_,w⟩,rfl,he⟩
    · rintro ⟨w,_,he⟩
      exact ⟨_,he⟩

lemma witness_length (A : Table) (q : Request) {w : Key}
    (h : witness A q w) : w.1 ≤ q.need := by
  cases q with
  | empty => contradiction
  | base z => exact h.1.le.trans ((Nat.le_add_left _ _).trans (Job.fits z))
  | cell z b =>
    have he : w.1 = payloadLen z := h.1
    simp only [he,Request.need,payloadLen]; omega
  | row b x y =>
    have he : w.1 = x.1 := h.1
    simp only [Request.need]; omega

end
end TruthMines.BooleanOracle.Oracle.Stack
