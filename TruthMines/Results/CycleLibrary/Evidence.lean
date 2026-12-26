module

public import TruthMines.Results.CycleLibrary.Scripts

/-!
# Recovering a face of a known block from any observer
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : Queries S I R V} {s : Slip S I R V} {u : Pt}

theorem Legal.run (h : Legal e x k) (w : List Reader) : Legal e (x.run w) k :=
  ⟨bound_run h.bound _,fun l d => by rw [←run_append]; exact h.lasts _ _,
    fun l d r => by rw [←run_append]; exact h.valid _ _ _⟩

theorem Legal.next (h : Legal e x k) (p : Reader) : Legal e (x.move p) k := h.run [p]

theorem retained {z : Finals S I R V} {B : Set Pt}
    (h : ∃ t : Words Reader S I R V (Set Pt), z.pc p = t.bind (fun a => .done (B,a)))
    (l : List Reader) {v : Evidence} (hv : (z.run l).pc p = .done v) : v.1 = B := by
  induction l generalizing z with
  | nil =>
    obtain ⟨t,ht⟩ := h
    rw [run_nil,ht] at hv
    cases t with
    | done => exact congrArg Prod.fst (Tree.done.inj hv.symm)
    | ask => contradiction
  | cons q l ih =>
    refine ih ?_ hv
    by_cases ne : p = q
    · subst q
      obtain ⟨t,ht⟩ := h
      cases t with
      | done a => rw [frozen (show z.pc p = .done (B,a) from ht)]; exact ⟨.done a,ht⟩
      | ask c f =>
        rw [Tree.bind_ask] at ht
        rw [moved ht]; simp only [update_self]; exact ⟨_,rfl⟩
    · rw [other ne]; exact h

theorem seen (hs : x.pc p = .done s) {v : Evidence}
    (hv : ((launch x d).run l).pc p = .done v) : v.1 = s.seen :=
  retained (z := launch x d) (p := p) ⟨s.more d,by simp [launch,appendCode,hs,respond]⟩ _ hv

def Test.decode (e : Test b) (p : Reader) (B : Set Pt) (d : Hue) (q : Reader)
    (v : Evidence) : Set Pt :=
  {z | ∃ y, B = e.coarseAt p y ∧ v.2 = e.fineAt q d y ∧ z ∈ e.fineAt p d y}

theorem Test.decoded {B : Set Pt} {v : Evidence}
    (hb : B = e.coarseAt p u) (hv : v.2 = e.fineAt q d u) :
    e.decode p B d q v = e.fineAt p d u := by
  ext z
  constructor
  · rintro ⟨y,hy,hv',hz⟩
    rwa [e.project (hy.symm.trans hb) (hv'.symm.trans hv)] at hz
  · exact fun hz => ⟨u,hb,hv,hz⟩

theorem Legal.finish (h : Legal e x k) (l : List Reader) (d : Hue) :
    ∃ r, ((launch x d).run (l++r)).Finished ∧ TrueRun e d ((launch x d).run (l++r)) := by
  obtain ⟨r,hr⟩ := Config.finish (bound_run (h.lasts [] d) l)
  exact ⟨r,by rwa [run_append],h.valid [] d _⟩

theorem Legal.extend (h : Legal e x k) (hs : x.pc p = .done s) (l : List Reader) (d : Hue) :
    ∃ u, s.seen = e.coarseAt p u ∧
      ∀ q v, ((launch x d).run l).pc q = .done v → v = (e.coarseAt q u,e.fineAt q d u) := by
  obtain ⟨r,hr,u,hu⟩ := h.finish l d
  obtain ⟨v,hv⟩ := hr p
  refine ⟨u,(seen hs hv).symm.trans (congrArg Prod.fst (hu p v hv)),fun q v hv => ?_⟩
  exact hu _ _ (by rw [run_append]; exact retain hv r)

theorem Legal.locked (h : Legal e x k) (hs : x.pc p = .done s) (d : Hue) :
    ∃ B, Emits (launch x d) univ (e.decode p s.seen d) B := by
  apply uniform more many (h.lasts [] d)
  rintro l ⟨q,v,hv⟩
  refine ⟨e.decode p s.seen d q v,?_⟩
  intro r j _ w hw
  obtain ⟨u,hb,hu⟩ := h.extend hs (l++r) d
  rw [run_append] at hu
  exact (Test.decoded hb (congrArg Prod.snd (hu _ _ hw))).trans
    (Test.decoded hb (congrArg Prod.snd (hu _ _ (retain hv r)))).symm

end TruthMines.Results.CycleLibrary
