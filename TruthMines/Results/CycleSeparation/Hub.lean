module

public import TruthMines.Results.CycleSeparation.LongSide

/-! # The central block together with its exchanges -/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

abbrev Job (I : Type) := Fin 96 × I

namespace Design

variable {G I : Type} [AddCommGroup G]
    (d : Design) (p : Word G) (f : Job I → G)

def work (j : Job I) : Room G := (d.strip j.1).patch p (f j)

def hub : Room G := fun w => large p w ∨ ∃ j, d.work p f j w

def front (i : Fin 96) := (d.strip i).crossSection p ((d.strip i).headLetter p)

omit [AddCommGroup G] in
theorem at_front {i : Fin 96} {w} (h : d.front p i w) :
    ∃ b, w = put p (point (d.strip i).tip b) := by
  obtain ⟨b,c,rfl⟩ := h
  exact ⟨_,(d.strip i).head_eq p b c⟩

omit [AddCommGroup G] in
theorem front_large {i : Fin 96} {w} (h : d.front p i w) : large p w := by
  obtain ⟨b,rfl⟩ := d.at_front p h
  exact ⟨_,d.tips _ _,rfl⟩

private def reserve : Room G := fun w => large p w ∧ ∀ i, ¬ d.front p i w

omit [AddCommGroup G] in
private theorem reserve_rate : Rate (d.reserve p) 34 := by
  let R : Region D Small := fun u => ∃ i b, u = point (d.cubes.box i) b
  let s : Supply R 34 :=
    ⟨d.cubes.box, fun i b => ⟨i,b,rfl⟩, d.cubes.sep⟩
  have t := s.transport (Q := d.reserve p) (Equiv.refl _) (place p)
    (place_inj p) (by
      rintro w ⟨i,b,rfl⟩
      refine ⟨⟨_,d.cubes.fits _ _,rfl⟩,fun j h => ?_⟩
      obtain ⟨z,e⟩ := d.at_front p h
      exact d.apart i j b z (put_inj (p := p) (u := point (d.cubes.box i) b) e))
  norm_num at t
  exact t

private def bunch (i : Fin 96) :=
  (d.strip i).extended p (fun b => f (i,b))

theorem hub_rate [Fintype I] (char : ∀ x : G, x+x = 0)
    (nz : ∀ i, f i ≠ 0) (inj : Function.Injective f)
    (dis : ∀ i j w, d.work p f i w → d.work p f j w → i = j)
    (avoid : ∀ i w, large p w → d.work p f i w → False)
    {q : ℝ} (rate : Full (Option (I × Bool)) q) :
    Rate (d.hub p f) (34 + 96 * (q + Fintype.card I * 143)) := by
  have ds (i j : Fin 96) (w) (hi : d.bunch p f i w) (hj : d.bunch p f j w) : i = j := by
    rcases hi with a|⟨b,hb⟩ <;> rcases hj with c|⟨e,he⟩
    · obtain ⟨x,hx⟩ := d.at_front p a
      obtain ⟨y,hy⟩ := d.at_front p c
      exact d.separate _ _ _ _ (put_inj (hx.symm.trans hy))
    · exact (avoid (j,e) w (d.front_large p a) he).elim
    · exact (avoid (i,b) w (d.front_large p c) hb).elim
    · exact congrArg Prod.fst (dis (i,b) (j,e) w hb he)
  let R : Room G := fun w => ∃ i, d.bunch p f i w
  have hr : Rate R (96 * (q + Fintype.card I * 143)) := by
    simpa [mul_add] using mix_rates (d.bunch p f) R ds (fun i _ h => ⟨i,h⟩)
      (fun _ => q + Fintype.card I * 143) (fun i =>
        (d.strip i).extended_rate p (fun b => f (i,b)) char (fun b => nz (i,b))
          (fun _ _ h => congrArg Prod.snd (inj h))
          (fun a b w ha hb => congrArg Prod.snd (dis (i,a) (i,b) w ha hb))
          (fun a w h => avoid (i,a) w (d.front_large p h)) rate)
  refine plus_rates (d.reserve_rate p) hr ?_ (fun _ h => Or.inl h.1) ?_
  · rintro w h ⟨i,hi|⟨j,hj⟩⟩
    · exact h.2 i hi
    · exact avoid (i,j) w h.1 hj
  · rintro w ⟨i,hi|⟨j,hj⟩⟩
    · exact .inl (d.front_large p hi)
    · exact .inr ⟨(i,j),hj⟩

end Design

end TruthMines.Results.CycleSeparation
