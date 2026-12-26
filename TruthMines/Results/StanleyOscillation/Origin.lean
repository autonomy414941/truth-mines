module

public import TruthMines.Results.StanleyOscillation.Planes

/-!
# Two forced rays reserve the origin

If each of two points can increase only in the same two coordinates,
a partition of depth at least two must place them in the same space.
The space then contains their coordinatewise minimum.
-/

@[expose] public section

namespace TruthMines.Results.StanleyOscillation

open Core.Combinatorics Finset

def inc (x : Exp) (i : V) : Exp := fun j => if i = j then x j + 1 else x j

def Forced (D : Set Exp) (T : Finset V) (x : Exp) :=
  x ∈ D ∧ ∀ i, i ∉ T → inc x i ∉ D

variable {D : Set Exp} {T : Finset V} {P : Finset (Space V)}

private theorem fixed_free (hp : Decomposes D P) (hd : ∀ s ∈ P, 2 ≤ s.free.card)
    (ht : T.card = 2) {x : Exp} (h : Forced D T x) {s : Space V}
    (hs : s ∈ P) (hx : s.contains x) : s.free = T := by
  refine eq_of_subset_of_card_le ?_ (ht.le.trans (hd s hs))
  intro i hi
  by_contra hn
  apply h.2 i hn
  apply hp.1 s hs
  intro j
  by_cases he : i = j
  · subst j
    simp [inc, hi, (hx i).1.trans (Nat.le_succ _)]
  simpa [inc, he] using hx j

theorem reserve (hp : Decomposes D P) (hd : ∀ s ∈ P, 2 ≤ s.free.card)
    (ht : T.card = 2) {x y o : Exp} (hx : Forced D T x) (hy : Forced D T y)
    (he : ∀ i, i ∉ T → x i = y i) (ho : ∀ i, min (x i) (y i) = o i) :
    ∃ s ∈ P, s.contains o ∧ s.free = T := by
  obtain ⟨s, ⟨hs, hsx⟩, _⟩ := hp.2 x hx.1
  obtain ⟨t, ⟨ht', hty⟩, _⟩ := hp.2 y hy.1
  have es := fixed_free hp hd ht hx hs hsx
  have et := fixed_free hp hd ht hy ht' hty
  obtain ⟨_, hmin⟩ := hp.eq_and_contains_min hs ht' hsx hty
    (fun i hlt => by_contra fun hi => hlt.ne (he i (es ▸ hi)))
    (fun i hlt => by_contra fun hi => hlt.ne (he i (et ▸ hi)).symm)
  exact ⟨s, hs, (funext ho) ▸ hmin, es⟩

end TruthMines.Results.StanleyOscillation
