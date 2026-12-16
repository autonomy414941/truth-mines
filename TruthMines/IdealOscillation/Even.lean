module

public import TruthMines.IdealOscillation.Pair

/-!
# Counting the possible anchor pairs

For a fixed side and a fixed squarefree marker, two distinct boundary
pairs cannot both have spaces free on u and v. Their coordinatewise
maximum forces intersection, but their minimum has too small an
anchor sum.
-/

@[expose] public section

namespace TruthMines.IdealOscillation

open Slot StanleyDeficit StanleyPowers AnalyticSpread Finset

variable {W : Type} {k : ℕ}

private theorem to_anchor {f : Finset (Vars W)} (hf : both f) (i j : Fin k)
    (t : Bool) (x : W → ℕ) (z : Vars W) (h : sample i t x z < sample j t x z) :
    z ∈ f := by
  rcases z with z | z
  · cases t <;> simp [sample,site,point] at h
  cases z
  · exact mem_toRight.mp hf.1
  · exact mem_toRight.mp hf.2
  · cases t <;> simp [sample,site,point,edge,coord] at h
  cases t <;> simp [sample,site,point,edge,coord] at h

variable [Fintype W] [DecidableEq W] {J : Marker W} {P : Finset (Space (Vars W))}

private theorem same_anchor (hp : Decomposes (ordinary (ideal J) k) P) {i j : Fin k}
    {t : Bool} (c : Pick J P i t) (d : Pick J P j t)
    (hc : both c.space.free) (hd : both d.space.free) (he : c.mark = d.mark) :
    i = j := by
  have hh := c.hit
  rw [he] at hh
  have hx := crossing hp c.mem d.mem hh d.hit (to_anchor hc i j t _) (to_anchor hd j i t _)
  have hl := ((power_iff J _ _).mp hx).1.1
  have := i.isLt
  have := j.isLt
  apply Fin.ext
  cases t <;> simp [sample,site,point,right,edge,coord] at hl <;> omega

theorem even_bound (hk : k%2 = 0) (h : Deep (ordinary (ideal J) k) (threshold J)) :
    k ≤ 2 * 2^Fintype.card W := by
  classical
  obtain ⟨P,hp,hd⟩ := h
  let f (i : Fin k) (t : Bool) := Classical.choice (pick_exists hp hk i t)
  choose g hg using fun i => pair_cost hp hd i (f i)
  let code (i : Fin k) := (g i, (f i (g i)).mark)
  have hi : Function.Injective code := by
    intro i j he
    have ht : g i = g j := congrArg Prod.fst he
    have hm : (f i (g i)).mark = (f j (g j)).mark := congrArg Prod.snd he
    have h₁ := hg i
    rw [ht] at hm h₁
    exact same_anchor hp (f i _) (f j _) h₁ (hg j) hm
  simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_finset]
    using Fintype.card_le_of_injective code hi

end TruthMines.IdealOscillation
