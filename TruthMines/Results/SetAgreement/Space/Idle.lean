module

public import TruthMines.Results.SetAgreement.Space.Relative

/-!
# The base of the slot induction

Select the distinguished process, or any process if there is none.
The other processes have no writable slots. On fixing the selected
factor, their domain requires compatibility with *every* available
state in that factor.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {p i : P} {b : ℕ}

structure Idle (W : Scene P A V S) (p : P) : Prop where
  mem : p ∈ W.team
  empty : W.slots = ∅
  only : ∀ i ∈ W.probe, i = p

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem Idle.deny (e : W.Idle p) (h : i ≠ p) (a : A) : ¬ W.Allow i a :=
  fun he => he.elim (fun h => by simp [e.empty] at h) (fun g => h (e.only _ g.1))

omit [DecidableEq P] [DecidableEq A] in
theorem Idle.quiet (e : W.Idle p) (h : W.Fit M x) (hi : i ∈ W.team) (hn : i ≠ p) :
    x.act i = none := by
  cases hu : x.act i with
  | none => rfl
  | some v => exact (e.deny hn v.slot (h.valid _ hi v hu).2.2.2.1).elim

theorem Idle.cut (e : W.Idle p) (h : W.Fit M x) {a : Disk.Place P S}
    (hi : a.1 ∈ W.team) (hn : a.1 ≠ p) :
    (x.cut a).mem = x.mem ∧ (x.cut a).Same x p := by
  have hh : x.hit a = none := by simp [Disk.hit,e.quiet h hi hn]
  exact ⟨by simp [Disk.cut,hh],Disk.cut_away (Ne.symm hn),
    by rw [Disk.cut_other (Ne.symm hn),hh,Post.none_trim]⟩

def rest (W : Scene P A V S) (p : P) (x : Disk P A V S) : Scene P A V S where
  team := W.team.erase p
  probe := ∅
  slots := ∅
  extra := ∅
  floor := W.floor
  cap := W.cap
  back := x
  ok m f := ∀ s, x.select p s → W.ok m (update f p s)

omit [DecidableEq P] [DecidableEq A] in
theorem Fit.select (h : W.Fit M x) (hp : p ∈ W.team) : ∃ t, x.select p t := by
  cases he : x.act p with
  | none =>
    obtain ⟨t,ht⟩ := h.full p hp
    exact ⟨t,by simpa [Disk.select,he] using ht⟩
  | some v => exact ⟨v.src,by simp [Disk.select,he]⟩

theorem Idle.good (e : W.Idle p) (g : W.Good M) (h : W.Fit M x) :
    (W.rest p x).Good M := by
  refine ⟨g.fresh,empty_subset _,by simp [rest],empty_subset _,g.pos,?_,?_,?_,?_⟩
  · intro i _ u _
    simp [rest]
  · intro m f hf j hj r hr s hs
    obtain ⟨hne,hi⟩ := mem_erase.mp hj
    rw [update_comm hne]
    exact g.read _ _ (hf s hs) j hi r (by rw [update_of_ne hne,hr])
  · intro m f hf j hj a v t hr s hs
    obtain ⟨hne,hi⟩ := mem_erase.mp hj
    rw [update_comm hne]
    exact g.post _ _ (hf s hs) j hi a v t (by rw [update_of_ne hne,hr])
  intro m f hf j hj
  obtain ⟨hne,hi⟩ := mem_erase.mp hj
  obtain ⟨s,hs⟩ := h.select e.mem
  simpa only [update_of_ne hne] using g.solo _ _ (hf s hs) j hi

omit [DecidableEq A] in
theorem Idle.lower (e : W.Idle p) (h : W.Fit M x) (k : W.Fit M y)
    (same : y.Same x p) : (W.rest p x).Fit M y := by
  refine ⟨?_,fun _ hi => k.full _ (mem_erase.mp hi).2,?_,?_,?_⟩
  · intro j hj
    by_cases hn : j = p
    · subst j; exact same
    have hu : j ∉ W.team := fun ht => hj (mem_erase.mpr ⟨hn,ht⟩)
    exact (k.outside _ hu).trans (h.outside _ hu).symm
  · intro j hj v hv
    obtain ⟨hn,ht⟩ := mem_erase.mp hj
    rw [e.quiet k ht hn] at hv
    contradiction
  · intro j hj l hl
    exact k.distinct _ (mem_erase.mp hj).2 _ (mem_erase.mp hl).2
  intro f hf s hs
  apply k.joint
  intro j hj
  by_cases hn : j = p
  · subst j; rw [update_self]; exact (same.select _).mpr hs
  rw [update_of_ne hn]
  exact hf _ (mem_erase.mpr ⟨hn,hj⟩)

omit [DecidableEq A] in
theorem same_rest (h : (W.rest p x).Fit M y) : y.Same x p :=
  h.outside _ (notMem_erase _ _)

omit [DecidableEq A] in
theorem Idle.lift (e : W.Idle p) (h : W.Fit M x) (k : (W.rest p x).Fit M y) :
    W.Fit M y := by
  have hs := same_rest k
  have quiet (j) (hj : j ∈ W.team) (hn : j ≠ p) : y.act j = none := by
    cases hv : y.act j with
    | none => rfl
    | some v =>
      have he := (k.valid _ (mem_erase.mpr ⟨hn,hj⟩) _ hv).2.2.2.1
      simp [rest,Allow] at he
  refine ⟨fun j hj => (k.outside _ fun he => hj (mem_erase.mp he).2).trans
    (h.outside _ hj),?_,?_,?_,?_⟩
  · intro j hj
    by_cases hn : j = p
    · subst j; rw [hs.1]; exact h.full _ hj
    exact k.full _ (mem_erase.mpr ⟨hn,hj⟩)
  · intro j hj v hv
    by_cases hn : j = p
    · subst j
      unfold Valid
      rw [hs.1]
      exact h.valid _ hj _ (hs.2.symm.trans hv)
    rw [quiet _ hj hn] at hv
    contradiction
  · intro j hj l hl ne u v hu hv
    by_cases hn : j = p
    · rw [quiet _ hl (hn ▸ Ne.symm ne : l ≠ p)] at hv
      contradiction
    rw [quiet _ hj hn] at hu
    contradiction
  intro f hf
  have hh := k.joint f (fun _ hj => hf _ (mem_erase.mp hj).2) (f p)
    ((hs.select _).mp (hf _ e.mem))
  rwa [update_eq_self] at hh

omit [DecidableEq A] [DecidableEq S] in
theorem Idle.dead (e : W.Idle p) (hc : 1 < (x.box p).card) (same : y.Same x p) :
    W.Dead M y ↔ (W.rest p x).Dead M y := by
  constructor
  · rintro ⟨j,hj,t,ht,hq⟩
    have hn : j ≠ p := by
      rintro rfl
      rw [← same.1,ht,card_singleton] at hc
      omega
    refine ⟨j,mem_erase.mpr ⟨hn,hj⟩,t,ht,hq.imp_right ?_⟩
    exact fun ⟨a,ha,_⟩ => ⟨a,ha,by simp [Allow,rest]⟩
  rintro ⟨j,hj,t,ht,hq⟩
  obtain ⟨hn,hm⟩ := mem_erase.mp hj
  exact ⟨j,hm,t,ht,hq.imp_right fun ⟨a,ha,_⟩ => ⟨a,ha,e.deny hn a⟩⟩

omit [DecidableEq A] [DecidableEq S] in
theorem Idle.dim (e : W.Idle p) (y : Disk P A V S) :
    y.dim W.team = y.dim (W.team.erase p) + ((y.box p).card - 1) :=
  (sum_erase_add _ (fun j => (y.box j).card - 1) e.mem).symm

theorem Idle.split (e : W.Idle p) {Q : Disk P A V S → Prop}
    {z : Ch (Disk P A V S)} (hz : On Q z) :
    bind z (Disk.bd W.team) = bind z (Disk.bd (W.team.erase p)) + bind z (Disk.bd {p}) := by
  rw [← hz.distrib]
  exact hz.cong fun y _ => by
    rw [← Disk.bd_union (disjoint_singleton_right.mpr (notMem_erase p W.team)),
      union_singleton,insert_erase e.mem]

end TruthMines.Results.SetAgreement.Space.Scene
