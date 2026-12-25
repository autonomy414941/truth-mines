module

public import TruthMines.Results.Nonrobust.Stop

/-!
# Once a block is committed its matching class cannot vary
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify

/-- Induction hypothesis below the last split, without access quotas. -/
def Stable (I R V : Type) (n : ℕ) :=
  ∀ x : Run .X I R V, x.Bound n → x.Safe → ¬x.Both

def Realizes (x : Run .X I R V) (i : I) (d : Bool) (l : Label) :=
  ∀ D, ∃ r, (test x i D).Possible (D r (face r d l))

theorem Position.total (h : Position x i d c) (hx : x.Bound n) (w : List Actor)
    {D : Decoder} (ht : ((test x i D).run w).Finished) :
    ∃ (l : Label) (role : Actor → Actor), Fits c l ∧ Realizes x i d l ∧
      ∀ p, ((test x i D).run w).pc p = .done (D (role p) (face (role p) d l)) := by
  obtain ⟨y,c',hy,hb,hs,eq⟩ := h.trace hx w
  rw [eq] at ht
  obtain ⟨E,out⟩ := hy.endpoints hb ht
  obtain ⟨_,l,hl,e⟩ := hy.gap.paid hb E
  refine ⟨l,E.role,fun z hz => hl z (hs hz),fun D' => ⟨E.role normal,w,normal,?_⟩,fun p => ?_⟩
  · rw [eq,out,e]
  · rw [eq,out,e]

theorem Position.exists_label (h : Position x i d c) (hx : x.Bound n) :
    ∃ l, Fits c l ∧ Realizes x i d l := by
  obtain ⟨w,hw⟩ := finish (testing hx i (fun _ _ => false))
  obtain ⟨l,_,hl,ha,_⟩ := h.total hx w hw
  exact ⟨l,hl,ha⟩

theorem Position.extend (h : Position x i d c) (hx : x.Bound n) {D : Decoder}
    {b : Bool} (hd : (test x i D).Possible b) :
    ∃ l, Fits c l ∧ Realizes x i d l ∧ ∃ r, D r (face r d l) = b := by
  obtain ⟨w,p,hp⟩ := hd
  obtain ⟨v,hv⟩ := finish (bound_run (testing hx i D) w)
  rw [← run_append] at hv
  obtain ⟨l,E,hl,ha,out⟩ := h.total hx _ hv
  have he := out p
  rw [run_append,retain hp] at he
  exact ⟨l,hl,ha,E p,(Tree.done.inj he).symm⟩

/-- If all final payments on each individual run decode to one bit, that
bit must be independent of the run. -/
theorem Position.uniform (h : Position x i d c) (hx : x.Bound n) (st : Stable I R V n)
    (D : Decoder) (agree : ∀ l, Fits c l → ∀ r j, D r (face r d l) = D j (face j d l))
    {l l' : Label} (a : Realizes x i d l) (b : Realizes x i d l')
    (hl : Fits c l) (hl' : Fits c l') :
    D normal (face normal d l) = D normal (face normal d l') := by
  have hs : (test x i D).Safe := by
    intro w p q m m' hp hq
    obtain ⟨v,hv⟩ := finish (bound_run (testing hx i D) w)
    rw [← run_append] at hv
    obtain ⟨z,E,hz,_,he⟩ := h.total hx _ hv
    have ep := he p
    have eq := he q
    rw [run_append,retain hp] at ep
    rw [run_append,retain hq] at eq
    exact (Tree.done.inj ep).trans ((agree z hz _ _).trans (Tree.done.inj eq).symm)
  obtain ⟨r,ar⟩ := a D
  obtain ⟨j,bj⟩ := b D
  rw [agree _ hl r normal] at ar
  rw [agree _ hl' j normal] at bj
  by_contra ne
  apply st _ (testing hx i D) hs
  intro u
  generalize D normal (face normal d l) = z at *
  generalize D normal (face normal d l') = z' at *
  cases z <;> cases z' <;> cases u <;> first | exact ar | exact bj | contradiction

theorem Position.locked (h : Position x i d c) (hx : x.Bound n) (st : Stable I R V n)
    (hr : Reserved c r) {l l' : Label} (a : Realizes x i d l) (b : Realizes x i d l')
    (hl : Fits c l) (hl' : Fits c l') :
    face r d l = face r d l' := by
  let D : Decoder := fun j u => decide (∃ z, Fits c z ∧ face j d z = u ∧ face r d z = face r d l)
  have read (z : Label) (hz : Fits c z) (j : Actor) :
      D j (face j d z) = decide (face r d z = face r d l) := by
    obtain ⟨v,hv⟩ := hr
    simp only [D,decide_eq_decide]
    constructor
    · rintro ⟨y,hy,he,eq⟩
      exact (common_face r j d z y ((hz _ hv).trans (hy _ hv).symm) he.symm).trans eq
    · exact fun he => ⟨z,hz,rfl,he⟩
  have eq := h.uniform hx st D (fun z hz j k => (read z hz j).trans (read z hz k).symm)
    a b hl hl'
  rw [read _ hl,read _ hl'] at eq
  exact (of_decide_eq_true (by simpa using eq.symm : decide (face r d l' = face r d l) = true)).symm

end Verify

end TruthMines.Results.Nonrobust
