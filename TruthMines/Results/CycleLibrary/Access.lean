module

public import TruthMines.Results.CycleLibrary.Bundle

/-!
# How simultaneous reservations constrain possible outputs
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V D : Type} {S : Set ℕ} {x y : Run Reader S I R V D} {i : I} {p q : Reader}
  {A : Finset Reader} {H : Pt → Run Reader S I R V D → Prop} {s : Trials} {k w : Keys}
  {m : ℕ}

namespace Bundle
variable (B : Bundle A x i)

theorem private_eq {a : Pt} {l v : Pt} {j : Reader} (h : patch (B.role j) = some a)
    (hu : j ∈ A) (hl : On a l) (hv : On a v) (hw : w a = k a) :
    (B.issue ⟨l,w⟩ ↑A).pc j = (B.issue ⟨v,k⟩ ↑A).pc j := by
  obtain ⟨r,rfl⟩ := hl
  obtain ⟨t,rfl⟩ := hv
  simp [issue,hu,offer,h,hw]

theorem matched {E G : Type} {a : Pt} {u : Hue} {U : Finset Reader}
    {F : Reader → E → G} {t : Pt → G}
    (h : Wave H x i s k) (hc : Contrast A H) (color : Color S (B.record ↑A) a u)
    (hu : U ⊆ A) (hh : ∀ j ∈ U, patch (B.role j) = some a)
    (more : (missing (B.record ↑A)).card < U.card)
    (Y : Run Reader S I R V D → Run Reader S I R V E)
    (locality : ∀ y z j, y.pc j = z.pc j → (Y y).pc j = (Y z).pc j)
    (mem : ∀ y, (Y y).mem = y.mem)
    (knows : ∀ l y, H l y → (Y y).Bound m ∧ Observes (Y y) U F (t l)) :
    ∃ d, ∀ j, t (pt a (mate u d j)) = t (pt a j) := by
  let base : Name := ⟨pt a 0,k⟩
  let y := B.placed base s ↑A
  have hold (l w) (hw : Agrees s k w) := knows _ _ (B.deliver hc (h.has l w hw))
  have hy : (Y y).Bound m := (hold _ _ (agrees _ _)).1
  refine Focus.matched (x := Y y) (i := i) (s := s) (k := k) (F := F)
    (A := U) ⟨fun r _ => h.blank r,more,?_⟩ color hy
  intro l hl w hw he
  refine (hold l w hw).2.copy Subset.rfl ?_ (fun j hj => ?_)
  · simp only [live,put,mem,y,placed,issue,kit,EqualPower.kit,library,update_self,update_idem]
  · exact locality _ y j (B.private_eq (hh j hj) (hu hj) hl ⟨0,rfl⟩ he)

theorem held {a : Pt} {j : Hue} (hr : Reserved (B.record ↑A) (copy a j)) :
    ∃ p ∈ A, B.role p = copy a j := (B.reserved ..).mp hr

theorem two_copies {x : Run Reader S I R V D} (B : Bundle markers x i) (a : Pt) :
    ∃ p ∈ markers, ∃ q ∈ markers, p ≠ q ∧
      patch (B.role p) = some a ∧ patch (B.role q) = some a := by
  let C := (univ : Finset Hue).filter (fun j => Reserved (B.record ↑markers) (copy a j))
  have hc : 1 < C.card := by
    have low : (missing (B.record ↑markers)).card = 1 := by
      have := B.misses; rw [marker_count,readers] at this; omega
    have sub : Cᶜ.image (copy a) ⊆ missing (B.record ↑markers) := by
      intro j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      simpa [C,missing] using hu
    have hi : Injective (copy a) := fun _ _ e => (copy_eq e).2
    have size := card_le_card sub
    rw [card_image_of_injective _ hi,card_compl,Fintype.card_fin,low] at size
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp hc
  obtain ⟨p,hp,ep⟩ := B.held (mem_filter.mp hu).2
  obtain ⟨q,hq,eq⟩ := B.held (mem_filter.mp hv).2
  refine ⟨p,hp,q,hq,?_,by rw [ep,patch_copy],by rw [eq,patch_copy]⟩
  exact fun e => ne (copy_eq (ep.symm.trans ((congrArg B.role e).trans eq))).2

end Bundle

end TruthMines.Results.CycleLibrary
