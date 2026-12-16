module

public import TruthMines.StanleyOscillation.Planes

/-!
# Two forced rays reserve the origin

If each of two points can increase only in the same two coordinates,
a partition of depth at least two must place them in the same space.
The space then contains their coordinatewise minimum.
-/

@[expose] public section

namespace TruthMines.StanleyOscillation

open StanleyDeficit AnalyticSpread Finset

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
  obtain ⟨s,⟨hs,hsx⟩,_⟩ := hp.2 x hx.1
  obtain ⟨t,⟨ht',hty⟩,_⟩ := hp.2 y hy.1
  have es := fixed_free hp hd ht hx hs hsx
  have et := fixed_free hp hd ht hy ht' hty
  let z : Exp := fun i => max (x i) (y i)
  have hz : s.contains z := by
    intro i
    refine ⟨(hsx i).1.trans (le_max_left _ _), fun hi => ?_⟩
    simpa [z, ← he i (es ▸ hi)] using (hsx i).2 hi
  have hz' : t.contains z := by
    intro i
    refine ⟨(hty i).1.trans (le_max_right _ _), fun hi => ?_⟩
    simpa [z, he i (et ▸ hi)] using (hty i).2 hi
  have eq := (hp.2 z (hp.1 _ hs _ hz)).unique ⟨ht',hz'⟩ ⟨hs,hz⟩
  subst t
  refine ⟨s,hs,fun i => ?_,es⟩
  rw [← ho i]
  exact ⟨le_min (hsx i).1 (hty i).1, fun hi => by rw [(hsx i).2 hi, (hty i).2 hi, min_self]⟩

end TruthMines.StanleyOscillation
