module

public import TruthMines.Results.Nonrobust.PrivateChoice

/-!
# The partial-information type cannot solve consensus
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .Y I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book} {k : Keys} {t : Label → Bool}
namespace Oracle

theorem inject (H : Paint x i t s k) (hx : x.Bound n) (E : Reservations x i) :
    Injective E.role := by
  intro p q eq
  by_contra ne
  obtain ⟨l,u,diff⟩ := H.diff
  have adv := (H.apart diff).next p p |>.next q q
  have hh := ((show (put x i (.live (secret l k) Set.univ ∅ s)).Bound n from hx).next p).next q
  rw [E.duplicate ne eq] at hh
  rw [E.duplicate ne eq,E.duplicate ne eq] at adv
  exact adv.not_same (p := q) hh rfl (by simp only [put_pc,update_self])

theorem local_choice (H : Paint x i t s k) (hx : x.Bound n) (E : Reservations x i) :
    LocalChoice t := by
  have he := inject H hx E
  intro r
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective he (special r)
  let U := {l | block (special r) l = 0}
  let y := {x with pc := fun _ => E.cont p (k r,0)}
  have hy : Focus y i p t r U E.book s k := by
    intro l hl h ag hh
    obtain ⟨w,run⟩ := E.complete he (secret l h) s p
    have kn : Knows (put (E.advance (secret l h) Set.univ) i
        (.live (secret l h) Set.univ E.book s)) p (t l) := by
      intro j d hd
      exact H.fixed l h ag d (back (l := p :: w) (by rw [run]; exact ⟨_,p,hd⟩))
    refine kn.copy rfl ?_
    change block (special r) l = 0 at hl
    simp only [put_pc,Reservations.advance,Set.mem_univ,ite_true,hp,offer,square_special,
      secret,name,hh,hl,y]
  have hs : (y.pc p).Short n := by
    have hw := hx p; rw [E.ready p] at hw
    obtain ⟨j,hj,hf⟩ := hw; exact (hf (k r,0)).mono hj.le
  obtain ⟨d,out⟩ := one_choice hy (E.all_reserved he) hs
  exact ⟨d,fun a b ha hb eq => out a ha b hb (fun _ => eq)⟩

theorem no_paint (H : Paint x i t s k) (hx : x.Bound n) : False := by
  obtain ⟨_,hf⟩ := fuel hx
  obtain ⟨_,_,_,_,hy,hb,⟨E⟩⟩ := prepare H hf
  obtain ⟨a,b,ne⟩ := H.diff
  exact ne (connected (local_choice hy hb E) _ _)

theorem no_split (hx : x.Bound n) {g : Actor → Bool} (h : x.Split g) : False := by
  obtain ⟨i,f,⟨o⟩,he⟩ := (split_fork h hx).classification
  let t (a : Label) := g (f.symm (secret a (fun _ => false)))
  have ht (a : Actor) : g (f.symm a) = t a.rest.2.1 := by
    apply he; rw [f.apply_symm_apply,f.apply_symm_apply]; rfl
  have diff : ∃ a b, t a ≠ t b := by
    obtain ⟨p,q,ne⟩ := (split_fork h hx).varies
    have h' (p : Actor) : g p = t (f p).rest.2.1 := by simpa using ht (f p)
    exact ⟨_,_,by rwa [h' p,h' q] at ne⟩
  refine no_paint (i := i) (t := t) (s := ∅) (k := fun _ => false) ?_ (o.bounded hx)
  refine ⟨diff,fun l k _ d hd => ?_⟩
  have u := o.full_fixed h f.injective (f.symm (secret l k)) d
  rw [f.apply_symm_apply] at u
  exact (u hd).trans (ht _)

theorem impossible {Z : Type} (M : System Actor (hom .Y I R V) Z Bool) : ¬ M.Solves := by
  intro h
  obtain ⟨n,hf⟩ := h.compile
  let : Nontrivial Actor := Fintype.one_lt_card_iff_nontrivial.mp (lt_trans (by decide) many)
  obtain ⟨_,_,_,hx,hs⟩ := critical hf
  exact no_split hx.bound hs

end Oracle

end TruthMines.Results.Nonrobust
