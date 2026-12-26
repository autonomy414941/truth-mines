module

public import TruthMines.Results.CycleLibrary.Everyone

/-!
# No reservation can return before a source reservation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : Queries S I R V} {s : Trials} {w : Keys} {g : Pt → Pt}

def After (e : Test b) (k : ℕ) (g : Pt → Pt) (l : Pt) (x : Queries S I R V) :=
  Legal e x k ∧ Fixed e x (g l)

theorem after_contrast (e : Test b) (k : ℕ) (hg : Varies g) :
    Contrast univ (After (I := I) (R := R) (V := V) (S := S) e k g) := by
  refine ⟨fun _ _ h p _ => ⟨h.1.next p,Emits.next h.2 p⟩,?_⟩
  obtain ⟨l,v,ne⟩ := hg
  refine ⟨l,v,fun x y hx hy hm p q he => ?_⟩
  obtain ⟨j,hj,_,_,_,jp,jq,_⟩ :=
    (show Audience univ e.plainReaders from ⟨subset_univ _,e.large⟩).two p q
  exact ne (Emits.align hx.2 hy.2 hx.1.bound hj hm (he j jp jq))

theorem unopened (hg : Varies g) (h : Wave (After e k g) x i s w) (p : Reader)
    (r : Slip S I R V) (hr : x.pc p = .done r) : False := by
  obtain ⟨a,b,ne⟩ := hg
  obtain ⟨d,hd⟩ := separate (e.line p) (e.vertex p).color ne
  let F := e.decode p r.seen d
  let t (j : Pt) := e.fineAt p d (g j)
  have hw : Wave (Common F t k) (launch x d) i s w := by
    refine ⟨h.dead,h.blank,fun l z hz => ?_⟩
    obtain ⟨hy,hf⟩ := h.has l z hz
    exact ⟨hy.lasts [] d,(hf.reached hy).face hy hr d⟩
  exact common_false hw ⟨a,b,hd⟩

theorem Fixed.alone {u : Pt} (h : Fixed e x u) (hx : Legal e x k) (p : Reader) (d : Hue) :
    Observes (launch x d) {p} (fun _ => Prod.snd) (e.fineAt p d u) := by
  intro l hl q hq v hv
  obtain rfl : q = p := mem_singleton.mp hq
  induction l generalizing x with
  | nil =>
    cases he : x.pc q with
    | done r =>
      have hh := ((h.reached hx).face hx he d) [] q (mem_univ _) _ hv
      obtain ⟨y,hb,hy⟩ := hx.extend he [] d
      have hy' := (hy _ _ hv)
      rw [Test.decoded hb (congrArg Prod.snd hy')] at hh
      exact (congrArg Prod.snd hy').trans hh
    | ask => simp [launch,appendCode,he] at hv
  | cons j l ih =>
    obtain rfl : j = q := mem_singleton.mp (hl j (by simp))
    cases he : x.pc j with
    | done r =>
      have hh := ((h.reached hx).face hx he d) _ j (mem_univ _) _ hv
      obtain ⟨y,hb,hy⟩ := hx.extend he (j::l) d
      have hy' := hy _ _ hv
      rw [Test.decoded hb (congrArg Prod.snd hy')] at hh
      exact (congrArg Prod.snd hy').trans hh
    | ask =>
      rw [run_cons,launch,append_step he] at hv
      exact ih (Emits.next h j) (hx.next j) hv (fun u hu => hl u (by simp [hu]))

theorem start_wave {y : OpeningPlay S I R V} (hb : 0 < b)
    (h : Wave (Before b k g) y i s w) (ho : Opened y) (e : Test b) :
    Wave (After e k g) (request y e) i s w := by
  refine ⟨h.dead,h.blank,fun l z hz => ?_⟩
  obtain ⟨hs,he⟩ := h.has l z hz
  exact ⟨hs.legal [] (.nil _) ho e,he.joint hb hs ho e⟩

end TruthMines.Results.CycleLibrary
