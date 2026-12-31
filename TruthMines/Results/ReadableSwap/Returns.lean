module

public import TruthMines.Results.ReadableSwap.Cells

/-!
# Realizing hidden swaps

On committing a swap we might have to realize one lower live return.
It must be first at that address. The remaining hidden targets retire
their workers and impose no private constraint, so their steps may be
omitted. The final swap then restores the required bank.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

variable {m : A → V} {f g : P → Local D S} {b : Tag D S}

omit [Fintype P] [DecidableEq S] [DecidableEq D] in
theorem Possible.drop (h : Possible M B m f) (hg : ∀ i, g i = none ∨ g i = f i) :
    Possible M B m g := by
  obtain ⟨d,w,hd,hm,hw⟩ := h
  refine ⟨d,w,hd,hm,fun i b hi => hw i b ?_⟩
  rcases hg i with he|he
  · rw [he] at hi; contradiction
  exact he.symm.trans hi

omit [Fintype P] [DecidableEq S] [DecidableEq D] in
theorem Possible.read (h : Possible M B m f) (hi : f i = some b)
    {r : (A → V) → S} (hr : M.next b.2.2 = .read r) :
    Possible M B m (update f i (some (advance b (r m)))) := by
  obtain ⟨d,w,hd,hm,hw⟩ := h
  refine ⟨d,w ++ [i],hd,?_,?_⟩
  · rw [Model.run_append]; simp [Model.run,Model.tick,hw i b hi,hr,hm]
  intro j u hj
  rw [Model.run_append]
  by_cases e : j = i
  · subst j
    rw [update_self] at hj
    cases Option.some.inj hj
    simp [Model.run,Model.tick,hw i b hi,hr,hm,advance]
  rw [update_of_ne e] at hj
  simp [Model.run,Model.tick,hw i b hi,hr,e,hw j u hj]

omit [Fintype P] [DecidableEq S] [DecidableEq D] in
theorem Possible.swap (h : Possible M B m f) (hi : f i = some b)
    {v : V} {r : V → S} (hr : M.next b.2.2 = .swap a v r)
    (ht : t = none ∨ t = some (advance b (r (m a)))) :
    Possible M B (update m a v) (update f i t) := by
  obtain ⟨d,w,hd,hm,hw⟩ := h
  refine ⟨d,w ++ [i],hd,?_,?_⟩
  · rw [Model.run_append]; simp [Model.run,Model.tick,hw i b hi,hr,hm]
  intro j u hj
  rw [Model.run_append]
  by_cases e : j = i
  · subst j
    rw [update_self] at hj
    rcases ht with rfl|rfl
    · contradiction
    cases Option.some.inj hj
    simp [Model.run,Model.tick,hw i b hi,hr,hm,advance]
  rw [update_of_ne e] at hj
  simp [Model.run,Model.tick,hw i b hi,hr,e,hw j u hj]

variable {u v : Write A V S D}

/-- Two active live swaps at one address would each have to be first. -/
theorem Fits.unique (h : Fits M B x) (hi : x.act i = some u) (hp : x.act p = some v)
    (hs : u.slot = v.slot) (hu : u.dst ≠ none) (hv : v.dst ≠ none) : i = p := by
  by_contra hn
  obtain ⟨_,_,_,_,_,_,ha⟩ := h.valid _ _ hi
  obtain ⟨_,_,_,_,_,_,hb⟩ := h.valid _ _ hp
  rcases lt_or_gt_of_ne (h.shape.dist _ (mem_univ _) _ (mem_univ _) hn u v hi hp hs) with hl | hl
  · exact (hb.resolve_left hv).2 _ _ hi ⟨hs,hl⟩
  exact (ha.resolve_left hu).2 _ _ hp ⟨hs.symm,hl⟩

/-- All changes below the winner are compatible. In the case of a
live winner the returned bank must also be unchanged at its slot. -/
theorem Fits.hidden (h : Fits M B x) (hi : x.act i = some u)
    (ho : Possible M B x.mem f)
    (chg : ∀ j, g j = none ∨ g j = f j ∨ ∃ v, x.act j = some v ∧ v.Below u ∧
      f j = v.src ∧ g j = v.dst) :
    ∃ m, Possible M B m g ∧ update m u.slot u.val = update x.mem u.slot u.val ∧
      (u.dst ≠ none → m u.slot = x.mem u.slot) := by
  by_cases done : ∀ j, g j = none ∨ g j = f j
  · exact ⟨_,ho.drop done,rfl,fun _ => rfl⟩
  obtain ⟨j,hj⟩ := not_forall.mp done
  obtain ⟨hn,hne⟩ := not_or.mp hj
  obtain ⟨v,hv,hl,hs,ht⟩ := ((chg j).resolve_left hn).resolve_left hne
  have hd : v.dst ≠ none := fun e => hn (ht.trans e)
  obtain ⟨_,_,b,r,hb,hr,ret⟩ := h.valid _ _ hv
  have H := ho.swap (hs.trans hb) hr (t := v.dst) (Or.inr (ret.resolve_left hd).1)
  refine ⟨_,H.drop ?_,?_,?_⟩
  · intro l
    by_cases e : l = j
    · subst l; exact .inr (by rw [update_self,ht])
    rw [update_of_ne e]
    rcases chg l with hg|hg|⟨w,hw,hb,_,he⟩
    · exact .inl hg
    · exact .inr hg
    by_cases hz : g l = none
    · exact .inl hz
    exact (e (h.unique hw hv (hb.1.trans hl.1.symm) (fun z => hz (he.trans z)) hd)).elim
  · rw [hl.1,update_idem]
  intro hne'
  obtain ⟨_,_,_,_,_,_,ret'⟩ := h.valid _ _ hi
  exact ((ret'.resolve_left hne').2 _ _ hv hl).elim

end TruthMines.Results.ReadableSwap
