module

public import TruthMines.Results.TwoShotSeparation.Matches

/-!
# Extracting a tournament round from the scheduled local program
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

variable {L : Log P} {c p i j : P} {l : List P} {a b k : ℕ} {d : Bool}

inductive Hit (c p : P) (l : List P) (v side : Bool) (g f : ℕ) (u : P → ℕ)
    (s : ℕ) : ℕ → Cmd P → Prop
  | pub : Hit c p l v side g f u s g (put c (team c p) v)
  | mark : Hit c p l v side g f u s f (act c (.mark (team c p)))
  | play (i : P) (hi : i ∈ l) (hp : p = c ∨ p = i) :
      Hit c p l v side g f u s (u i) (vote c i (team c p))
  | probe : Hit c p l v side g f u s s (act c (.probe side))

structure Trace (L : Log P) (c p : P) (l : List P) (a b : ℕ) (v out side : Bool)
    (g f : ℕ) (u : P → ℕ) (s e : ℕ) : Prop where
  times : a ≤ g ∧ g < f ∧ f < s ∧ s < e ∧ e < b ∧ e < L.len
  pub : L.At p g (put c (team c p) v)
  mark : L.At p f (act c (.mark (team c p)))
  games : Matches L c p l (f+1) s side u
  probe : L.At p s (act c (.probe side))
  verdict : out = (L.mem e).regs (c,(gateStep (.probe side) (stage L c s)).2)
  only : ∀ k x, L.At p k x → a ≤ k → k < b → tag x = some c →
    Hit c p l v side g f u s k x

theorem round_spec {v : Bool} (hl : l.Nodup) (h : L.Did p (round c l p v) a b d) :
    ∃ side g f u s e, Trace L c p l a b v d side g f u s e := by
  obtain ⟨g,ag,_,hg,q₁,h⟩ := h.step
  obtain ⟨f,gf,_,hf,q₂,h⟩ := h.step
  obtain ⟨side,m,h₀,h⟩ := h.split
  obtain ⟨s,ms,_,hs,q₃,h⟩ := h.step
  obtain ⟨e,se,eb,he,q₄,h⟩ := h.step
  obtain ⟨u,hu⟩ := poll_spec hl h₀
  have hf' := h₀.le
  refine ⟨side,g,f,u,s,e,?_,hg,hf,?_,hs,h.ret.1.symm,?_⟩
  · have := he.1
    omega
  · refine ⟨?_,hu.result,?_⟩
    · intro i hi hp
      obtain ⟨r,k,hx⟩ := hu.played i hi hp
      exact ⟨r,k.trans_le ms,hx⟩
    · intro k x hx ha hb
      by_cases hm : k < m
      · exact hu.only _ _ hx ha hm
      · exact (q₃ k (by omega) hb x hx).elim
  · intro k x hx ha hb htag
    rcases lt_trichotomy k g with hkg | rfl | hkg
    · exact (q₁ k ha hkg _ hx).elim
    · rw [(hx.unique hg).2]; exact .pub
    rcases lt_trichotomy k f with hkf | rfl | hkf
    · exact (q₂ k hkg hkf _ hx).elim
    · rw [(hx.unique hf).2]; exact .mark
    by_cases hkm : k < m
    · obtain ⟨i,hi,hp,rfl,rfl⟩ := hu.only _ _ hx hkf hkm
      exact .play _ hi hp
    rcases lt_trichotomy k s with hks | rfl | hks
    · exact (q₃ k (by omega) hks _ hx).elim
    · rw [(hx.unique hs).2]; exact .probe
    rcases lt_trichotomy k e with hke | rfl | hke
    · exact (q₄ k hks hke _ hx).elim
    · rw [(hx.unique he).2] at htag; contradiction
    · exact (h.ret.2 k hke hb _ hx).elim

end Bank

end TruthMines.Results.TwoShotSeparation
