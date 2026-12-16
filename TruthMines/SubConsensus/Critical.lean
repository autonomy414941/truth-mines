module

public import TruthMines.TwoShot.Consensus
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Critical configurations without access quotas
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open TwoShot

variable {P : Type} {K : Kit}

/-- Binary consensus with an arbitrary finite local depth bound. There
is no limit on how many times a process may use a particular instance. -/
structure Consensus (M : Protocol P K) : Prop where
  bounded : ∃ n, ∀ u, (M.start u).Bound n
  safe : ∀ u, (M.start u).Safe
  valid : ∀ u d, (M.start u).Possible d → ∃ p, u p = d

variable [Fintype P] {x : Config P K Bool} {n : ℕ}

def Fuel (x : Config P K Bool) (n : ℕ) :=
  ∃ r : P → ℕ, (∑ p, r p) = n ∧ ∀ p, (x.pc p).Short (r p)

theorem fuel (h : x.Bound n) : ∃ m, Fuel x m := ⟨_,fun _ => n,rfl,h⟩

theorem Fuel.bound (h : Fuel x n) : x.Bound n := by
  obtain ⟨r,rfl,hr⟩ := h
  exact fun p => (hr p).mono (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ p))

theorem Fuel.step {p : P} {c : Call P K} {f : c.Result → Tree P K Bool}
    (h : Fuel x n) (hp : x.pc p = .ask c f) : ∃ m < n, Fuel (x.move p) m := by
  obtain ⟨r,rfl,hr⟩ := h
  have hh := hr p
  rw [hp] at hh
  obtain ⟨v,hv,ht⟩ := hh
  let t := update r p v
  refine ⟨∑ j, t j,?_,t,rfl,?_⟩
  · apply Finset.sum_lt_sum
    · intro i _
      by_cases e : i = p
      · subst i; simpa [t] using hv.le
      · exact le_of_eq (update_of_ne e _ _)
    · exact ⟨p,Finset.mem_univ p,by simpa [t] using hv⟩
  · intro j
    by_cases e : j = p
    · subst j
      rw [Config.moved hp]
      simp only [t,update_self]
      exact ht _
    · rw [Config.other e,show t j = r j from update_of_ne e _ _]
      exact hr j

theorem split_of_both (h : x.Both) (hs : x.Safe) (hf : Fuel x n) :
    ∃ (y : Config P K Bool) (m : ℕ) (team : P → Bool), Fuel y m ∧ y.Split team := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases last : ∀ i, ¬(x.move i).Both
    · obtain ⟨t,ht⟩ := h.split hs hf.bound last
      exact ⟨x,n,t,hf,ht⟩
    push Not at last
    obtain ⟨p,hp⟩ := last
    obtain ⟨c,f,e⟩ := h.awake hs p
    obtain ⟨m,hm,hf'⟩ := hf.step e
    exact ih m hm hp (hs.next _) hf'

/-- Two processes can run alone from a mixed input, each returning its
own proposal just as in an execution with unanimous inputs. -/
theorem critical [Nontrivial P] {M : Protocol P K} (h : Consensus M) :
    ∃ (y : Config P K Bool) (m : ℕ) (team : P → Bool), Fuel y m ∧ y.Split team := by
  obtain ⟨p,q,hpq⟩ := exists_pair_ne P
  let u := fun i : P => decide (i = q)
  have onto : Surjective u := by
    rintro (_|_)
    · exact ⟨p,by simp [u,hpq]⟩
    · exact ⟨q,by simp [u]⟩
  obtain ⟨n,hb⟩ := h.bounded
  obtain ⟨m,hm⟩ := fuel (hb u)
  refine split_of_both ?_ (h.safe u) hm
  intro d
  obtain ⟨i,hi⟩ := onto d
  have he : (M.start u).pc i = (M.start fun _ => d).pc i := by
    simp [Protocol.start,hi]
  obtain ⟨e,hl,hr⟩ := Config.common (x := M.start u) (y := M.start fun _ => d) rfl he (hb u i)
  obtain ⟨_,hd⟩ := h.valid _ _ hr
  rwa [hd]

end TruthMines.SubConsensus
