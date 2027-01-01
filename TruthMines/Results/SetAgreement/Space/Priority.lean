module

public import TruthMines.Results.SetAgreement.Space.Relative
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Choosing a distinguished process

With unrestricted priorities, first remove terms where the chosen
process has an active post. Freeze it and the higher priority writers
to the same slot. Every remaining writer there has exactly the open
interval of priorities below the frozen post available. The smaller
team therefore has the same kind of execution complex.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {p i : P} {u : Post A V S} {b : ℕ}

noncomputable def above (W : Scene P A V S) (p : P) (x : Disk P A V S) : Finset P := by
  classical
  exact W.team.filter fun i => ∃ u v, x.act p = some u ∧ x.act i = some v ∧
    u.slot = v.slot ∧ u.rank ≤ v.rank

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem mem_above : i ∈ W.above p x ↔ i ∈ W.team ∧
    ∃ u v, x.act p = some u ∧ x.act i = some v ∧ u.slot = v.slot ∧ u.rank ≤ v.rank :=
  by classical exact mem_filter

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem above_self (hp : p ∈ W.team) (hu : x.act p = some u) : p ∈ W.above p x :=
  mem_above.mpr ⟨hp,u,u,hu,hu,rfl,le_rfl⟩

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem above_active (h : i ∈ W.above p x) : ∃ v, x.act i = some v := by
  obtain ⟨_,_,v,_,he,_⟩ := mem_above.mp h
  exact ⟨v,he⟩

theorem above_mono (W : Scene P A V S) (p : P) (x : Disk P A V S)
    (a : Disk.Place P S) : W.above p (x.cut a) ⊆ W.above p x := by
  intro i hi
  obtain ⟨ht,v,w,hv,hw,he⟩ := mem_above.mp hi
  exact mem_above.mpr ⟨ht,v,w,(Disk.act_cut.mp hv).2.1,(Disk.act_cut.mp hw).2.1,he⟩

def focus (W : Scene P A V S) (p : P) (r : ℚ) : Scene P A V S :=
  { W with probe := {p}, extra := W.slots, floor := r }

omit [DecidableEq S] in
theorem Good.focus (g : W.Good M) (hp : p ∈ W.team)
    {r : ℚ} (hr : ∀ a, r < W.cap a) : (W.focus p r).Good M := by
  refine ⟨g.fresh,singleton_subset_iff.mpr hp,(card_singleton p).le,Subset.rfl,
    hr,?_,g.read,g.post,g.solo⟩
  intro j hj v hv
  have he := (g.safe _ hj _ hv).2
  exact ⟨fun h => le_trans (hr _).le (he h),he⟩

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem allow_focus (ho : W.probe = ∅) (p : P) (r : ℚ) (a : A) :
    (W.focus p r).Allow i a ↔ W.Allow i a :=
  ⟨fun h => .inl (h.elim id fun e => e.2),
    fun h => .inl (h.resolve_right fun he => by simpa [ho] using he.1)⟩

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem dead_focus (ho : W.probe = ∅) (p : P) (r : ℚ) :
    (W.focus p r).Dead M x ↔ W.Dead M x := by
  unfold Dead Stop
  simp only [allow_focus ho]
  rfl

omit [DecidableEq P] [DecidableEq A] in
theorem Fit.focus (h : W.Fit M x) (ho : W.probe = ∅) (hn : x.act p = none)
    {r : ℚ} (hr : ∀ j ∈ W.team, ∀ v, x.act j = some v → r < v.rank) :
    (W.focus p r).Fit M x := by
  refine ⟨h.outside,h.full,?_,h.distinct,h.joint⟩
  intro j hj v hv
  obtain ⟨a,c,d,e,f⟩ := h.valid _ hj _ hv
  have he : j ≠ p := fun eq => by rw [eq,hn] at hv; contradiction
  exact ⟨a,c,d,(allow_focus ho p r _).mpr e,fun hm => (he (mem_singleton.mp hm)).elim,
    fun _ => ⟨hr _ hj _ hv,(f.2 (by simp [ho])).2⟩⟩

omit [DecidableEq P] [DecidableEq A] in
theorem unfocus (ho : W.probe = ∅) {r : ℚ} (hl : W.floor < r)
    (hr : ∀ a, r < W.cap a) (h : (W.focus p r).Fit M x) : W.Fit M x := by
  refine ⟨h.outside,h.full,?_,h.distinct,h.joint⟩
  intro j hj v hv
  obtain ⟨a,c,d,e,f⟩ := h.valid _ hj _ hv
  refine ⟨a,c,d,(allow_focus ho p r _).mp e,fun hm => by simp [ho] at hm,fun _ => ?_⟩
  by_cases ep : j ∈ (W.focus p r).probe
  · rw [f.1 ep]
    exact ⟨hl,hr _⟩
  exact ⟨lt_trans hl (f.2 ep).1,(f.2 ep).2⟩

/-- A common rational in the gap below a finite collection of ranks. -/
theorem between_all {X : Type} (s : Finset X) (l : ℚ) (r : X → ℚ)
    (h : ∀ x ∈ s, l < r x) : ∃ t, l < t ∧ ∀ x ∈ s, t < r x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨l+1,lt_add_one _,by simp⟩
  | @insert x s hn ih =>
    obtain ⟨u,hl,hr⟩ := ih fun _ he => h _ (mem_insert_of_mem he)
    obtain ⟨t,ht,hu⟩ := exists_between (lt_min hl (h x (mem_insert_self ..)))
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
    exact ⟨t,ht,fun y hy => (mem_insert.mp hy).elim (fun e => e.symm ▸ h2)
      fun e => lt_trans h1 (hr y e)⟩

theorem focus_kill [Fintype A] (g : W.Good M) (ho : W.probe = ∅)
    (hp : p ∈ W.team)
    (solve : ∀ r, (W.focus p r).Good M → (W.focus p r).Vanish M b) :
    Move (Disk.bd W.team) (W.Within M b (fun x => x.act p = none))
      (W.Level M (b+1)) (W.Dead M) := by
  classical
  intro z hz hd
  obtain ⟨s,hs⟩ := hz.finite
  obtain ⟨q,hq,hc⟩ := between_all univ W.floor W.cap fun a _ => g.pos a
  let rank (x : Disk P A V S) (j : P) :=
    if W.floor < ((x.act j).map Post.rank).getD q then
      ((x.act j).map Post.rank).getD q else q
  have he (x : Disk P A V S) (j : P) : W.floor < rank x j := by
    unfold rank
    split <;> assumption
  obtain ⟨r,hl,hr⟩ := between_all (s ×ˢ W.team) W.floor
    (fun z => min q (rank z.1 z.2)) fun z _ => lt_min hq (he _ _)
  let t := min r ((W.floor + q) / 2)
  have ht : W.floor < t := lt_min hl (left_lt_add_div_two.mpr hq)
  have hc' (a) : t < W.cap a :=
    lt_trans (lt_of_le_of_lt (min_le_right ..) (add_div_two_lt_right.mpr hq)) (hc _ (mem_univ a))
  have lev : On ((W.focus p t).Level M b) z := by
    apply hs.mono
    rintro x ⟨⟨⟨hx,hb⟩,hn⟩,hm⟩
    refine ⟨hx.focus ho hn ?_,hb⟩
    intro j hj v hv
    have H := (lt_min_iff.mp (hr (x,j) (mem_product.mpr ⟨hm,hj⟩))).2
    have hpos := ((hx.valid _ hj _ hv).2.2.2.2.2 (by simp [ho])).1
    have : r < v.rank := by simpa [rank,hv,hpos] using H
    exact lt_of_le_of_lt (min_le_left ..) this
  obtain ⟨w,hw,hw'⟩ := solve t (g.focus hp hc') z lev
    (hd.mono fun _ h => (dead_focus ho _ _).mpr h)
  exact ⟨w,hw.mono fun _ h => ⟨unfocus ho ht hc' h.1,h.2⟩,
    hw'.mono fun _ h => (dead_focus ho _ _).mp h⟩

def ceiling (W : Scene P A V S) (u : Post A V S) (a : A) : ℚ :=
  if a = u.slot then u.rank else W.cap a

theorem above_limits (g : W.Good M) (ho : W.probe = ∅) (h : W.Fit M x)
    (hp : p ∈ W.team) (hu : x.act p = some u) :
    W.Limits x (W.above p x) W.slots (W.ceiling u) := by
  have hv := (h.valid _ hp _ hu).2.2.2.2.2 (by simp [ho])
  refine ⟨Subset.rfl,fun a => ?_,fun a => ?_,?_⟩
  · unfold ceiling
    split
    · exact hv.1
    exact g.pos _
  · unfold ceiling
    split
    · subst a; exact hv.2.le
    exact le_rfl
  intro j hj v he _
  obtain ⟨_,w,z,hw,hz,hs,hr⟩ := mem_above.mp hj
  rw [hu] at hw
  rw [he] at hz
  cases hw
  cases hz
  simpa [ceiling,hs.symm] using hr

theorem above_lower (ho : W.probe = ∅) (h : W.Level M b y)
    (hp : p ∈ W.team) (hu : x.act p = some u)
    (pin : W.Pins M x (W.above p x)) (e : Piece (W.above p) x y) :
    (W.freeze x (W.above p x) W.slots (W.ceiling u)).Level M
      (b - (W.above p x).card) y := by
  apply pin.lower_level h e.2
  intro j hj v hv
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
  obtain ⟨_,_,_,ha,hr⟩ := h.1.valid _ ht _ hv
  have hf : j ∉ W.probe := by simp [ho]
  have hs := ha.resolve_right fun he => hf he.1
  refine ⟨.inl hs,fun he => (hf (mem_sdiff.mp he).1).elim,
    fun _ => ⟨(hr.2 hf).1,?_⟩⟩
  change v.rank < W.ceiling u v.slot
  unfold ceiling
  split
  · rename_i he
    by_contra! hle
    have hpu := (e.2 _ (above_self hp hu)).2.trans hu
    exact hn (e.1 ▸ mem_above.mpr ⟨ht,u,v,hpu,hv,he.symm,hle⟩)
  exact (hr.2 hf).2

end TruthMines.Results.SetAgreement.Space.Scene
