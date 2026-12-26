module

public import TruthMines.Results.CycleLibrary.Observe

/-!
# Only one perfect matching can be used along a line
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V D E : Type} {S : Set ℕ} {x y : Run Reader S I R V D} {i : I} {p q : Reader}
  {A : Finset Reader} {F : Reader → D → E} {t : Pt → E} {v : E} {m : ℕ} {U : Set Pt}
  {c : Book} {s : Trials} {a r : Pt} {j d u : Hue} {k w : Keys} {g : Bool}

theorem Focus.one (h : Focus x i c s k a U A F t) (hc : Color S c a u) (hx : Budget x m) :
    ∃ d : Hue, ∀ l ∈ U, ∀ v ∈ U, Equivalent s a u d l v → t l = t v := by
  induction m using Nat.strong_induction_on generalizing x c s k U A with
  | h m ih =>
    obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le _).trans_lt h.spare)
    cases ex : x.pc p with
    | done b =>
      exact ⟨0,fun l hl v hv _ =>
        ((h.forces l hl k (agrees _ _) rfl) [] (.nil _) p hp b ex).symm.trans
          ((h.forces v hv k (agrees _ _) rfl) [] (.nil _) p hp b ex)⟩
    | ask o f =>
      by_cases hg : Touch i o
      · obtain ⟨o,rfl⟩ := hg
        have killed (he : ∀ b, act S o (.live b Set.univ c s) = failed) :
            ∀ l ∈ U, ∀ v ∈ U, t l = t v := by
          have hd (l : Pt) (hl : l ∈ U) :
              Observes (put (change x p (f (0,false,∅))) i .dead) A F (t l) := by
            have := (h.forces l hl k (agrees _ _) rfl).step hp
            rw [live,put_moved ex,he] at this; exact this
          obtain ⟨_,_,hb⟩ := hx.shrink ex (0,false,∅)
          exact fun l hl v hv => (hd l hl).unique (hd v hv) hp (hb.bound p)
        cases o with
        | mark b => exact ⟨0,fun l hl v hv _ => killed (by simp [act]) _ hl _ hv⟩
        | reserve q z =>
          by_cases hq : Reserved c q
          · exact ⟨0,fun l hl v hv _ => killed (by simp [act,hq]) _ hl _ hv⟩
          let y := change x p (f (0,false,∅))
          have hy : Focus y i (insert (q,z) c) s k a U (A.erase p) F t := by
            refine ⟨h.denied,?_,fun l hl w hw he => ?_⟩
            · have := h.spare
              have := missing_drop (z := z) hq
              rw [card_erase_of_mem hp]; omega
            · have ha := (h.forces l hl w hw he).step hp
              rw [live,put_moved ex] at ha
              simp only [act,ite_eq_right hq] at ha
              refine ha.copy (erase_subset ..) rfl (fun j hj => ?_)
              simp only [live,put_pc,change,y]
              simp [Function.update,(mem_erase.mp hj).1]
          obtain ⟨r,hr,hb⟩ := hx.shrink ex (0,false,∅)
          exact ih _ hr hy (hc.more (Set.subset_insert ..)) hb
        | trial r j d g =>
          by_cases hj : Spent s r j
          · exact ⟨0,fun l hl v hv _ => killed (by simp [act,hj]) _ hl _ hv⟩
          by_cases er : r = a
          · subst r
            refine ⟨d,fun l hl v hv eq => ?_⟩
            let L : Set Pt := {z | z ∈ U ∧ Equivalent s a u d z l}
            let res := answer S ⟨l,k⟩ c s a j d g
            let y := change x p (f (0,res))
            have hy : Focus y i c (add s a j d g) k a L A F t := by
              refine ⟨fun r ne => (h.denied r ne).elsewhere ne rfl,h.spare,?_⟩
              rintro z ⟨hz,he⟩ w hw hh
              have ha := (h.forces z hz w hw.earlier hh).step hp
              rw [live,put_moved ex] at ha
              simp only [act,ite_eq_right hj,reply hc he hh j g] at ha
              exact ha
            obtain ⟨r,hr,hb⟩ := hx.shrink ex (0,res)
            obtain ⟨D,out⟩ := ih _ hr hy hc hb
            refine out l ⟨hl,fun _ => rfl⟩ v ⟨hv,fun H => (eq H).symm⟩ (fun H => ?_)
            obtain rfl : d = D := H j d g (.inl rfl)
            exact eq (fun j e b h => H j e b (.inr h))
          · obtain ⟨k',eq,hd,hw⟩ := wrong (h.denied r er) j d g
            let y := change x p (f (0,false,∅))
            have hy : Focus y i c (add s r j d g) k' a U A F t := by
              refine ⟨?_,h.spare,?_⟩
              · intro b ne
                by_cases he : b = r
                · subst b; exact hd
                · exact (h.denied b ne).elsewhere he (eq b he)
              · intro l hl w ha hh
                have ht := (h.forces l hl w (hw w ha).1 (hh.trans (eq a (Ne.symm er)))).step hp
                rw [live,put_moved ex] at ht
                simp only [act,ite_eq_right hj,(hw w ha).2] at ht
                exact ht
            obtain ⟨r,hr,hb⟩ := hx.shrink ex (0,false,∅)
            obtain ⟨D,out⟩ := ih _ hr hy hc hb
            exact ⟨D,fun l hl v hv e => out l hl v hv (fun H => e (fun j f y h => H j f y (.inr h)))⟩
      · have hy : Focus (x.move p) i c s k a U A F t := by
          refine ⟨h.denied,h.spare,fun l hl w hw hh => ?_⟩
          have ha := (h.forces l hl w hw hh).step hp
          rw [live,put_other ex hg] at ha; exact ha
        obtain ⟨r,hr,hb⟩ := hx.step ex
        exact ih _ hr hy hc hb

theorem Focus.matched (h : Focus x i c s k a {v | On a v} A F t)
    (hc : Color S c a u) (hx : x.Bound m) :
    ∃ d, ∀ j, t (pt a (mate u d j)) = t (pt a j) := by
  obtain ⟨_,ht⟩ := budget hx
  obtain ⟨d,hd⟩ := h.one hc ht
  refine ⟨d,fun j => hd _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ (fun _ => ?_)⟩
  rw [←turn_pt,face_turn]

end TruthMines.Results.CycleLibrary
