module

public import TruthMines.Results.Nonrobust.Lone

/-!
# The checking type cannot solve consensus
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify
variable {f : Actor ≃ Actor} {o : Opening x i f}

theorem Lone.outcome (h : Lone o p y c) (hy : y.Bound n) (D : Decoder) :
    ∃ r, (test y i D).Possible (D r (face r (f p).rest.1 (f p).rest.2.1)) := by
  obtain ⟨k,hk⟩ := fuel hy
  induction k using Nat.strong_induction_on generalizing y c with
  | h k ih =>
    obtain ⟨g,t,hp⟩ := h.pos.gap.active p
    obtain ⟨m,hm,hf⟩ := hk.step hp
    by_cases hg : g.Here i
    · obtain ⟨z,rfl⟩ := hg
      change Op at z
      cases z with
      | mark a => exact (h.pos.gap.mark hy hp).elim
      | reserve r u =>
        obtain ⟨j,hj⟩ := ih _ hm (h.add hy hp) (hy.next _) hf
        exact ⟨j,Possible.of_next (p := p) (by rwa [test_move hp (at_res ..)])⟩
      | redeem r u j k =>
        refine ⟨r,[],p,?_⟩
        rw [h.valid hy hp]
        simp only [run_nil,test,hp,stop,at_pay]
    obtain ⟨j,hj⟩ := ih _ hm (h.away hp hg) (hy.next _) hf
    exact ⟨j,Possible.of_next (p := p) (by rwa [test_move hp (no_pay hg)])⟩

theorem cutoff (hx : x.Bound (n+1)) (st : Stable I R V n) {t : Actor → Bool}
    (hs : x.Split t) : False := by
  obtain ⟨i,f,g,⟨o⟩,hne,e⟩ := binary (split_fork hs hx)
  have forced (a : Actor) (b : Bool) (hb : (put o.after i (full a)).Possible b) :
      b = g a.win := by
    have h := o.full_fixed hs f.injective (f.symm a) b
    rw [e,f.apply_symm_apply] at h; exact h hb
  have early : Early o.after i := by
    intro d a b ha hb _ _ y hy hy'
    have v := forced _ y hy
    have w := forced _ y hy'
    rw [ha] at v; rw [hb] at w
    exact hne (v.symm.trans w)
  have ht := o.shorter hx
  obtain ⟨l,hl⟩ := uniform ht st early
  obtain ⟨v,hv⟩ := exists_ne l
  obtain ⟨d,far⟩ := separate hv.symm
  let p := f.symm (name true d v)
  have ep : f p = name true d v := f.apply_symm_apply _
  have bad : Lone o p (base o.after i (f p).rest.1) ∅ := by
    refine ⟨early.basePos _,fun _ _ => rfl,fun b hb h' => ?_⟩
    have w := forced (name false (f p).rest.1 0) b h'
    have eq : o.partialRun (base o.after i (f p).rest.1) p {p} ∅ ∅ = x.move p := by
      rw [o.first,pending_one,pending_one,base,held_put,put_put]
    rw [eq] at hb
    have e' := hs.fixed p b hb
    rw [e,ep] at e'
    exact hne (w.symm.trans e')
  obtain ⟨r,hr⟩ := bad.outcome ht (reading d l)
  have bit := read_near hl ht st early (d := d) (bit := reading d l r (face r d v))
    (by rw [ep] at hr; exact hr)
  obtain ⟨z,hz,he⟩ := (of_decide_eq_true bit : Allows d l r (face r d v))
  exact far (three d l z v v hz ((face_eq ..).mp he).2 (near_self _ _))

theorem below (x : Run .X I R V) {k : ℕ} (both : x.Both) (hs : x.Safe)
    (hx : x.Bound n) (hk : Fuel x k) :
    ∃ (y : Run .X I R V) (t : Actor → Bool), y.Bound n ∧ y.Split t := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases last : ∀ p, ¬(x.move p).Both
    · obtain ⟨t,ht⟩ := both.split hs hx last
      exact ⟨x,t,hx,ht⟩
    push Not at last
    obtain ⟨p,hp⟩ := last
    obtain ⟨_,_,e⟩ := both.awake hs p
    obtain ⟨j,hj,hf⟩ := hk.step e
    exact ih _ hj _ hp (hs.next _) (hx.next _) hf

theorem unique_outcome (I R V : Type) (n : ℕ) : Stable I R V n := by
  induction n with
  | zero =>
    intro x hx hs both
    obtain ⟨_,_,e⟩ := both.awake hs normal
    have h := hx normal; rw [e] at h
    obtain ⟨_,hn,_⟩ := h; omega
  | succ n st =>
    intro x hx hs both
    obtain ⟨_,hf⟩ := fuel hx
    obtain ⟨_,_,hy,split⟩ := below x both hs hx hf
    exact cutoff hy st split

theorem impossible {Z : Type} (M : System Actor (hom .X I R V) Z Bool) : ¬ M.Solves := by
  intro h
  obtain ⟨n,hf⟩ := h.compile
  let : Nontrivial Actor := Fintype.one_lt_card_iff_nontrivial.mp (lt_trans (by decide) many)
  obtain ⟨_,k,_,hx,hs⟩ := critical hf
  exact split_impossible hx.bound (unique_outcome _ _ _ k) hs

end Verify

end TruthMines.Results.Nonrobust
