module

public import TruthMines.Results.SetAgreement.Space.Faces

/-!
# Products with vertical factors

An inner team supplies a bank and its factors. All other factors are
taken from a surrounding cell. When the exterior workers have no
active posts, the boundary separates into inner and exterior cuts.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Disk

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y z : Disk P A V S}
  {i : P} {a : Place P S} {R T U : Finset P}

def graft (R : Finset P) (x y : Disk P A V S) : Disk P A V S :=
  ⟨y.mem,fun i => if i ∈ R then y.box i else x.box i,
    fun i => if i ∈ R then y.act i else x.act i⟩

def restrict (R : Finset P) (x : Disk P A V S) : Disk P A V S :=
  ⟨x.mem,fun i => if i ∈ R then x.box i else ∅,fun i => if i ∈ R then x.act i else none⟩

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem ext_same (hm : x.mem = y.mem) (h : ∀ i, x.Same y i) : x = y := by
  cases x
  cases y
  congr 1
  · exact funext fun i => (h i).1
  exact funext fun i => (h i).2

omit [DecidableEq A] [DecidableEq S] in
theorem graft_in (hi : i ∈ R) (x y : Disk P A V S) : (graft R x y).Same y i :=
  ⟨ite_eq_left hi,ite_eq_left hi⟩

omit [DecidableEq A] [DecidableEq S] in
theorem graft_out (hi : i ∉ R) (x y : Disk P A V S) : (graft R x y).Same x i :=
  ⟨ite_eq_right hi,ite_eq_right hi⟩

omit [DecidableEq A] [DecidableEq S] in
theorem restrict_in (hi : i ∈ R) (x : Disk P A V S) : (restrict R x).Same x i :=
  ⟨ite_eq_left hi,ite_eq_left hi⟩

omit [DecidableEq A] [DecidableEq S] in
theorem restrict_eq (hm : x.mem = y.mem) (h : ∀ i ∈ R, x.Same y i) :
    restrict R x = restrict R y := by
  refine ext_same hm fun j => ?_
  by_cases hj : j ∈ R
  · exact ((restrict_in hj x).trans (h _ hj)).trans (restrict_in hj y).symm
  simp [Same,restrict,hj]

omit [DecidableEq A] [DecidableEq S] in
theorem graft_restrict (R : Finset P) (x : Disk P A V S) :
    graft R x (restrict R x) = x := by
  refine ext_same (x := graft R x (restrict R x)) (y := x) rfl ?_
  intro j
  by_cases hj : j ∈ R
  · exact (graft_in hj _ _).trans (restrict_in hj _)
  exact graft_out hj _ _

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem dim_same (h : ∀ i ∈ R, x.Same y i) : x.dim R = y.dim R :=
  sum_congr rfl fun _ hi => by rw [(h _ hi).1]

omit [DecidableEq A] [DecidableEq S] in
theorem dim_graft (hs : R ⊆ T) (x y : Disk P A V S) :
    (graft R x y).dim T = x.dim (T \ R) + y.dim R := by
  have he := dim_union (T := T \ R) (U := R) sdiff_disjoint (graft R x y)
  rw [sdiff_union_of_subset hs,dim_same (y := x) (R := T \ R)
    (fun _ hi => graft_out (mem_sdiff.mp hi).2 _ _),
    dim_same (y := y) (R := R) (fun _ hi => graft_in hi _ _)] at he
  exact he

omit [DecidableEq A] [DecidableEq S] in
theorem cuts_same (h : ∀ i ∈ R, x.Same y i) : x.cuts R = y.cuts R := by
  ext a
  by_cases ha : a.1 ∈ R
  · simp only [mem_cuts,(h _ ha).1]
  simp [mem_cuts,ha]

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem cuts_mono (h : R ⊆ T) (x : Disk P A V S) : x.cuts R ⊆ x.cuts T :=
  fun _ ha => mem_cuts.mpr ⟨h (mem_cuts.mp ha).1,(mem_cuts.mp ha).2⟩

theorem same_cut (h : x.Same y a.1) (hi : x.Same y i) : (x.cut a).Same (y.cut a) i := by
  by_cases e : i = a.1
  · subst i
    simp [Same,h.1]
  simp only [Same,cut_away e,cut_other e,hit,hi.1,hi.2,h.2,and_self]

theorem cut_mem (hm : x.mem = y.mem) (h : x.Same y a.1) :
    (x.cut a).mem = (y.cut a).mem := by simp [cut,hit,hm,h.2]

theorem cut_idle (h : x.act a.1 = none) (hn : i ≠ a.1) : (x.cut a).Same x i := by
  simp only [Same,cut_away hn,cut_other hn,hit,h,Post.none_fire,Post.none_trim,and_self]

theorem cut_outside (g : W.Good M) (h : W.Fit M x)
    (hs : R ⊆ W.team) (hv : ∀ i ∈ W.team, i ∉ R → x.act i = none)
    (ha : a ∈ x.cuts R) (hi : i ∉ R) : (x.cut a).Same x i := by
  by_cases ht : i ∈ W.team
  · have hn : i ≠ a.1 := fun e => hi (e.symm ▸ (mem_cuts.mp ha).1)
    exact ⟨cut_away hn,by rw [cut_other hn,hv i ht hi,Post.trim_none]⟩
  exact (h.out_cut g (cuts_mono hs x ha) ht).trans (h.outside _ ht).symm

theorem graft_cut_in (g : W.Good M) (h : W.Fit M (graft R x y))
    (hs : R ⊆ W.team) (hv : ∀ i ∈ W.team, i ∉ R → x.act i = none)
    (ha : a ∈ y.cuts R) : (graft R x y).cut a = graft R x (y.cut a) := by
  have hi := (mem_cuts.mp ha).1
  refine ext_same (cut_mem (a := a) (y := y) rfl (graft_in hi x y)) fun j => ?_
  by_cases hj : j ∈ R
  · exact (same_cut (graft_in hi x y) (graft_in hj x y)).trans (graft_in hj _ _).symm
  have hf : ∀ i ∈ W.team, i ∉ R → (graft R x y).act i = none :=
    fun k hk he => (graft_out he _ _).2.trans (hv k hk he)
  have he := cuts_same (R := R) (fun _ h => graft_in h x y)
  exact ((cut_outside g h hs hf (he.symm ▸ ha) hj).trans (graft_out hj x y)).trans
    (graft_out hj _ _).symm

theorem graft_cut_out (ha : a.1 ∉ R) (hv : x.act a.1 = none) :
    (graft R x y).cut a = graft R (x.cut a) y := by
  have hh := graft_out ha x y
  have he := hh.2.trans hv
  apply ext_same
  · change Post.apply (Post.fire a.2 ((graft R x y).act a.1)) y.mem = y.mem
    rw [he]; rfl
  intro j
  by_cases hj : j ∈ R
  · have hn : j ≠ a.1 := fun e => ha (e ▸ hj)
    exact ((cut_idle he hn).trans (graft_in hj _ _)).trans (graft_in hj _ _).symm
  exact (same_cut hh (graft_out hj x y)).trans (graft_out hj _ _).symm

theorem bd_graft (g : W.Good M) (h : W.Fit M (graft R x y))
    (hs : R ⊆ W.team) (hv : ∀ i ∈ W.team, i ∉ R → x.act i = none) :
    bd W.team (graft R x y) =
      bind (bd R y) (fun z => pt (graft R x z)) +
      ∑ a ∈ x.cuts (W.team \ R), pt (graft R (x.cut a) y) := by
  have he := bd_union (T := W.team \ R) (U := R) sdiff_disjoint (graft R x y)
  rw [sdiff_union_of_subset hs] at he
  rw [he,add_comm]
  congr 1
  · unfold bd
    rw [cuts_same (R := R) (fun _ h => graft_in h x y),sum_bind]
    exact sum_congr rfl fun _ ha => congrArg pt (graft_cut_in g h hs hv ha)
  unfold bd
  rw [cuts_same (R := W.team \ R) (fun _ hi => graft_out (mem_sdiff.mp hi).2 x y)]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ht,hn⟩ := mem_sdiff.mp (mem_cuts.mp ha).1
  rw [graft_cut_out hn (hv _ ht hn)]

end TruthMines.Results.SetAgreement.Space.Disk
