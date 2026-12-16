module

public import TruthMines.Interference.Lower
public import TruthMines.Interference.Groups
public import Mathlib.Data.Fintype.Prod

/-!
# Exact simultaneous contention thresholds for wait-free k-set agreement

The least possible peak is zero for n ≤ r k and ⌈n/k⌉ otherwise,
where r = 1 for changing nonblind calls and r = 2 for violations of
global pairwise interference. Here there are more than k input values and
k is positive. The inequality formulation also covers k = 0.
-/

@[expose] public section

namespace TruthMines.Interference

open Finset Function

namespace RMW

namespace Groups

variable {P D : Type} [DecidableEq P] {k L : ℕ}
  {g : P ↪ Fin k × Fin L}
  {x : State P D (Phase D) (Fin k → Option D)}
  {winner : Fin k → Option D}
  {i j : P} {d : D}

variable {t : Test} {a : Fin k} {I : Finset P}

omit [DecidableEq P] in
theorem poised {q : Request (Phase D) (Fin k) (Option D)}
    (h : (program D g).Poised x i q) : ∃ d, q = call g i d := by
  simp only [Program.Poised,program] at h
  split at h
  next d _ => exact ⟨d,(Instruction.call.inj h).symm⟩
  contradiction

omit [DecidableEq P] in
private theorem size (h : (program D g).Racing t x a I) : I.card ≤ L := by
  have site_eq (p : P) (hp : p ∈ I) : site g p = a := by
    obtain ⟨q,hq,eq⟩ := (h p hp).1
    obtain ⟨d,rfl⟩ := poised hq
    exact eq
  rw [← Fintype.card_fin L,← card_univ]
  exact card_le_card_of_injOn (fun p => (g p).2) (fun _ _ => mem_univ _)
    (fun p hp q hq eq => g.injective
      (Prod.ext ((site_eq p hp).trans (site_eq q hq).symm) eq))

omit [DecidableEq P] in
theorem small (h : (program D g).Racing t x a I) (le : L ≤ t.cost) : I = ∅ := by
  by_contra hn
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨j,hj,ne,q,r,hq,hr,g'⟩ := (h p hp).2
  cases t with
  | changing =>
    exact ne (card_le_one.mp ((size h).trans le) p hp j hj)
  | algebraic =>
    obtain ⟨u,rfl⟩ := poised hq
    obtain ⟨v,rfl⟩ := poised hr
    change L ≤ 2 at le
    apply g'.2
    exact .inr (.inl (show Erases (call g p u).post (call g j v).post from
      fun _ => by simp [call,le]))

theorem limited (D : Type) (t : Test) (c : ℕ) (g : P ↪ Fin k × Fin (max t.cost c)) :
    (program D g).Limited t c := by
  intro x _ a I h
  rcases le_total t.cost c with l | l
  · exact (size h).trans (max_le l le_rfl)
  rw [small h (max_le le_rfl l),card_empty]
  exact Nat.zero_le _

end Groups

/-- Existence of a deterministic wait-free k-set agreement protocol
with at most c simultaneous racers at any one location. There is no
bound on the number of locations or the size of their state spaces. -/
def Achievable (P D : Type) [DecidableEq P] (k : ℕ) (t : Test) (c : ℕ) :=
  ∃ (S A W : Type) (_ : DecidableEq A) (M : Program P D S A W),
    M.Safe k ∧ M.WaitFree ∧ M.Limited t c

/-- The matching upper and lower bounds for both tests. -/
theorem capacity {P D : Type} [Fintype P] [LinearOrder P] [Fintype D]
    {k : ℕ} (many : k < Fintype.card D) (t : Test) (c : ℕ) :
    Achievable P D k t c ↔ Fintype.card P ≤ k * max t.cost c := by
  constructor
  · rintro ⟨S,A,W,inst,M,hs,hw,hc⟩
    exact Program.lower hs hw many hc
  intro h
  obtain ⟨g⟩ : Nonempty (P ↪ Fin k × Fin (max t.cost c)) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact h)
  exact ⟨_,_,_,inferInstance,Groups.program D g,Groups.safe D g,Groups.waitFree D g,
    Groups.limited D t c g⟩

end RMW

end TruthMines.Interference
