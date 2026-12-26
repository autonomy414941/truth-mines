module

public import TruthMines.Results.EqualPower.Election

/-!
# A bivalent configuration with less remaining work
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Joint

variable {I K V : Type}

variable {x y : C I K V} {p q : Bool} {i : I} {s t : Dor} {n : ℕ}
  {a b : Ticket} {f g : Letter → Code I K V}

open Plan

variable {u : Plan} {h : Flags}

theorem shorter (ne : p ≠ q) (h : Ready x i p q) (hf : Fuel x n) :
    ∃ y : C I K V, Fuel y n ∧ y.Safe ∧ y.Both := by
  obtain ⟨a,ho,hp,hq,ha⟩ := h
  let z : Plan := ⟨p,decide (a = .t4)⟩
  let y : C I K V := ⟨(setD x i (mock empty)).mem,fun j => project i z j (x.pc j)⟩
  have fresh : ∀ j, Pending x i j (z.first j) := by
    intro j
    by_cases hj : j = p
    · subst j; simpa [z,first] using hp
    · have eq : j = q := by cases j <;> cases p <;> cases q <;> trivial
      subst j
      have e : z.first q = a := by
        rcases ha with rfl | rfl <;> simp [z,first,hj]
      rwa [e]
  have m : Mirror i z n y x empty :=
    ⟨hf.bound,ho,rfl,fun _ => .inl rfl,fun j _ => fresh j⟩
  have hy : Fuel y n := by
    obtain ⟨r,hk,hl⟩ := hf
    exact ⟨r,hk,fun j => project_short (hl j)⟩
  exact ⟨y,hy,m.safe,m.solo hy.bound⟩

theorem descent {v : Bool} (ne : p ≠ q) (hp : x.pc p = .ask (put i a) f)
    (hq : x.pc q = .ask (put i b) g) (l : Fixed (x.move p) v)
    (r : Fixed (x.move q) (!v)) (hf : Fuel x n) :
    ∃ (y : C I K V) (m : ℕ), m < n ∧ Fuel y m ∧ y.Safe ∧ y.Both := by
  obtain ⟨z,k,j,t,e,hk,hz,h⟩ := contest ne hp hq l r hf
  obtain ⟨y,hy,hs,hb⟩ := shorter e h hz
  exact ⟨y,k,hk,hy,hs,hb⟩

end Joint

end TruthMines.Results.EqualPower
