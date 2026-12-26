module

public import TruthMines.Results.SubConsensus.Rounds

/-!
# Publication precedes every use of a candidate
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory

variable {P D : Type}

namespace Reduce

variable {L : Log P D} {p : P} {g : Triple P} {a b k : ℕ}

variable {l : List (Triple P)} {u out : P → D}

theorem separate (l : List (Triple P)) :
    ¬rounds l .pub ∧ ¬rounds l .fetch := by
  induction l with
  | nil => exact ⟨id,id⟩
  | cons g l ih => simp [rounds,ih.1,ih.2]

theorem stages (h : L.Did p (run l (p : P) (u p)) 0 L.len (out p)) :
    ∃ (i : P) (a b : ℕ), L.Part p tag (· = .pub) (put p (u p)) 0 a p ∧
      L.Part p tag (rounds l) (reduce l p) a b i ∧
      L.Did p (get (u p) i) b L.len (out p) := by
  have hh : L.Part p tag (fun t => t = .pub ∨ rounds l t ∨ t = .fetch)
      (run l p (u p)) 0 L.len (out p) :=
    ⟨h,fun _ _ e _ _ _ => ⟨Nat.zero_le _,e.1⟩⟩
  have he := separate l
  obtain ⟨j,a,hp,hr⟩ := hh.split (put_cost p (u p)).uses
    (fun q => ((reduce_cost l q).bind (get_cost (u p))).uses)
    (by rintro _ rfl; simp [he.1])
  obtain ⟨t,_,_,_,_,hr'⟩ := hp.did.step
  obtain rfl : p = j := hr'.ret.1
  obtain ⟨i,b,hm,hq⟩ := hr.split (reduce_cost l p).uses
    (fun i => (get_cost (u p) i).uses) (by rintro _ h rfl; exact he.2 h)
  exact ⟨i,a,b,hp,hm,hq.did⟩

abbrev Put (L : Log P D) (u : P → D) (A : P → ℕ) :=
  ∀ p, L.Part p tag (· = .pub) (put p (u p)) 0 (A p) p

variable {A : P → ℕ}

theorem writer (h : Put L u A) {q : P} {d : Option D}
    (e : L.At p k (.write q d)) : q = p ∧ d = some (u p) := by
  obtain ⟨_,hk⟩ := (h p).own k _ e .pub rfl rfl
  obtain ⟨t,_,_,ht,hq,hw⟩ := (h p).did.step
  rcases lt_trichotomy k t with he | rfl | he
  · exact (hq k (Nat.zero_le _) he _ e).elim
  · exact Call.write.inj (e.unique ht).2
  · exact (hw.ret.2 k he hk _ e).elim

theorem stored (h : Put L u A) (ha : A p ≤ b) (hb : b ≤ L.len) :
    (L.mem b).regs p = some (u p) := by
  obtain ⟨t,_,ht,e,_,_⟩ := (h p).did.step
  have hh := ht.trans_le ha
  clear ha
  induction b,hh using Nat.le_induction with
  | base =>
    rw [L.step t e.1,e.2]
    exact update_self _ _ _
  | succ b _ ih =>
    rw [L.step b hb]
    specialize ih (by omega)
    cases ev : L.evt b with
    | none => exact ih
    | some z =>
      obtain ⟨q,x⟩ := z
      cases x with
      | read | use => exact ih
      | post => simp [Call.eval]; split <;> exact ih
      | write j v =>
        by_cases hj : p = j
        · subst j
          obtain ⟨rfl,rfl⟩ := writer h (p := q) (q := p) (d := v) ⟨hb,ev⟩
          exact update_self _ _ _
        · simp only [Call.eval,update_of_ne hj]; exact ih

theorem complete [Fintype P] [Nonempty P] (hf : Fresh L)
    (h : ∀ p, L.Did p (run (all P) p (u p)) 0 L.len (out p)) :
    Two out ∧ ∀ p, ∃ q, out p = u q := by
  choose w A B hp hm hg using fun p => stages (u := u) (out := out) (h p)
  obtain ⟨ho,hl⟩ := reduce_spec hf (Finset.nodup_toList _) hm
  obtain ⟨x,y,hxy⟩ := survivors hl
  have eq (p : P) : out p = u (w p) := by
    obtain ⟨t,ha,_,he,_,hs⟩ := (hg p).step
    obtain ⟨q,hq,hb⟩ := ho p
    have hr := stored hp (hb.trans ha) he.1.le
    have hv : ((L.mem t).regs (w p)).getD (u p) = out p := hs.ret.1
    change q = w p at hq
    rw [hq] at hr
    rw [hr] at hv
    exact hv.symm
  exact ⟨⟨u x,u y,fun p => by rw [eq]; exact (hxy p).imp (congrArg u) (congrArg u)⟩,
    fun p => ⟨w p,eq p⟩⟩

end Reduce

end TruthMines.Results.SubConsensus
