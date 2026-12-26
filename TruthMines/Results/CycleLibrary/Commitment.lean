module

public import TruthMines.Results.CycleLibrary.Lock

/-!
# The early label is independent of every later request
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : OpeningPlay S I R V} {u v : Pt} {f : Test b}

def Opened (x : OpeningPlay S I R V) := ∃ p ∈ markers, ∃ t, x.pc p = .done t

def Joint (b : ℕ) (x : OpeningPlay S I R V) (u : Pt) :=
  ∀ e : Test b, Fixed e (request x e) u

structure Sound (b : ℕ) (x : OpeningPlay S I R V) (k : ℕ) : Prop where
  bound : x.Bound k
  plain : ∀ l, Only markers l → ∀ p ∈ markers, ∀ q v f,
    (x.run l).pc p ≠ .ask (.post q v) f
  queries : ∀ l, Only markers l → ∀ e : Test b, (request (x.run l) e).Bound k
  legal : ∀ l, Only markers l → Opened (x.run l) → ∀ e : Test b, Legal e (request (x.run l) e) k

theorem Sound.next (h : Sound b x k) (hp : p ∈ markers) : Sound b (x.move p) k :=
  ⟨h.bound.next p,fun l hl => h.plain (p::l) (hl.cons hp),
    fun l hl => h.queries (p::l) (hl.cons hp),fun l hl => h.legal (p::l) (hl.cons hp)⟩

theorem Sound.run (h : Sound b x k) (hl : Only markers l) : Sound b (x.run l) k := by
  induction l generalizing x with
  | nil => exact h
  | cons p l ih => exact ih (h.next (hl p (by simp))) (fun j hj => hl j (by simp [hj]))

theorem agree_tests (h : Fixed e (request x e) u) (h' : Fixed f (request x f) v)
    (hx : (request x e).Bound k) (hp : e.line p = none)
    (hr : e.role p = f.role p) (ht : e.vertex p = f.vertex p) : u = v := by
  have hf : f.line p = none := by unfold Test.line; rw [←hr]; exact hp
  have hm : (request x e).mem = (request x f).mem := rfl
  have he : (request x e).pc p = (request x f).pc p := by simp [request,appendCode,hr,ht]
  by_contra ne
  let W := ({p} : Finset Reader)
  have bad : Dist W W (request x e) (request x f) := by
    intro l r _ _ q hq s hs hout
    obtain rfl : q = p := mem_singleton.mp hq
    exact ne ((h l _ ((e.plain_iff _).mpr hp) s hs).symm.trans
      (h' r _ ((f.plain_iff _).mpr hf) s hout))
  exact bad.same (mem_singleton_self _) (mem_singleton_self _) (hx p) hm he

theorem joint (hb : 0 < b) (h : ∀ e : Test b, Legal e (request x e) k) : ∃ u, Joint b x u := by
  choose t ht using fun e => (h e).fixed
  have extra (e f : Test b) (htg : e.requests 1 = f.requests 1) : t e = t f :=
    agree_tests (ht e) (ht f) (h e).bound e.line_none (e.fixed.trans f.fixed.symm)
      (by simpa only [Test.vertex_none] using htg)
  have same (j : ℕ) : t (Test.standard hb 0) = t (Test.standard hb j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let w : Test b := ⟨Equiv.refl _,rfl,_,cross_ok hb j⟩
      refine ih.trans (Eq.trans ?_ (extra w _ (by change crossing b j 1 = Tag.make b (j+1); simp [crossing])))
      apply agree_tests (p := some (markName 0)) (ht _) (ht _) (h _).bound
      · exact plain _
      · rfl
      · simp [Test.vertex,Test.index,Test.standard,w,crossing,monochrome]
  refine ⟨t (Test.standard hb 0),fun e => ?_⟩
  have eq : e.requests 1 = (Test.standard hb (e.requests 1).index).requests 1 := by
    have hh := e.valid.good 1
    change (e.requests 1).size = b ∧ _ at hh
    change e.requests 1 = Tag.make b (e.requests 1).index
    generalize e.requests 1 = a at hh ⊢
    rw [Tag.make,←hh.1,Nat.mod_eq_of_lt hh.2]
  rw [same (e.requests 1).index,←extra _ _ eq]; exact ht e

end TruthMines.Results.CycleLibrary
