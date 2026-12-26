module

public import TruthMines.Results.CycleSeparation.Spare

/-!
# The large alphabet of remaining sum layers

All nonzero low sums over high sum zero are reserved, as are all
the low sums over every step. The remaining layers include the
zero layer. Their pairwise tilings come from the binary orbit lemma.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

namespace Plan

variable {G I : Type} [AddCommGroup G] (a : Plan G I)

abbrev Blocked (I : Type) := {v : V // v ≠ 0} ⊕ Job I × V

def stop : Blocked I → G × V
  | .inl v => (0,v.val)
  | .inr (j,v) => (a.step j,v)

theorem stop_inj : Function.Injective a.stop := by
  rintro (x|⟨j,v⟩) (y|⟨k,w⟩) e
  · exact congrArg Sum.inl (Subtype.ext (congrArg (@Prod.snd G V) e))
  · exact (a.nz k (congrArg Prod.fst e.symm)).elim
  · exact (a.nz j (congrArg Prod.fst e)).elim
  · exact congrArg Sum.inr (Prod.ext (a.inj (congrArg Prod.fst e)) (congrArg (@Prod.snd G V) e))

abbrev Labels := LeftOver a.stop

theorem label_count [Fintype I] [Fintype G] :
    Fintype.card a.Labels + (7 + Fintype.card (Job I) * 8) = Fintype.card G * 8 := by
  have hc : Fintype.card {v : V // v ≠ 0} = 7 := by
    simp
  have h := left_count _ a.stop_inj
  unfold Blocked at h
  rw [Fintype.card_sum,Fintype.card_prod (Job I) V,Fintype.card_prod G V,hc,cardV] at h
  exact h

def wordSum (w : Word (Letter G)) := ∑ i, (w i).getD 0

def core : Room G := fun w => Plain w ∧ ¬∃ j, a.stop j = wordSum w

theorem disjoint {w} (h : a.border w) (k : a.core w) : False := by
  have eq (p : Word G) (u : Word Small) (e : w = put p u) :
      Plain u ∧ wordSum w = (tot p,∑ i, (u i).getD 0) := by
    have hu (i : D) : u i ≠ none := by
      intro hi
      apply k.1 i
      simp [e,put,place,hi]
    have hw (i) : (w i).getD 0 = (p i,(u i).getD 0) := by
      have := hu i
      cases h' : u i <;> simp [e,put,place,h'] at this ⊢
    refine ⟨hu, ?_⟩
    simp only [wordSum, hw, tot, sum_tri]
    rfl
  apply k.2
  rcases h with ⟨p,hp,u,hu,e⟩|⟨p,⟨j,hj⟩,u,_,e⟩
  · obtain ⟨pl,H⟩ := eq p u e
    exact ⟨.inl ⟨_,hu.2 pl⟩,by rw [H,hp]; rfl⟩
  · exact ⟨.inr (j,∑ i, (u i).getD 0),by rw [(eq p u e).2,hj]; rfl⟩

variable [Fintype G]

omit [Fintype G] in
include a in
theorem twice (x : G × V) : x+x = 0 := Prod.ext (a.char _) (twiceV _)

def tile (u : Bool → a.Labels) (i : Orbits (G × V) 2) : Brick (Letter G) :=
  fun j b => some (orbit a.twice (u false).val ((u true).val-(u false).val) i j b)

theorem uses (u : Bool → a.Labels) (i : Orbits (G × V) 2) (w : Word Bool) :
    ∃ b, wordSum (point (a.tile u i) w) = (u b).val := by
  rcases orbit_sum a.twice (u false).val ((u true).val-(u false).val) i w with h|h
  · exact ⟨false,h⟩
  · rw [add_sub_cancel] at h
    exact ⟨true,h⟩

def layers : Layers a.core a.Labels (G × V) (Orbits (G × V) 2) where
  label := wordSum
  embed := Subtype.val
  inj := Subtype.val_injective
  tile := a.tile
  uses u _ := a.uses u
  fits := by
    intro u _ i w
    obtain ⟨b,hb⟩ := a.uses u i w
    refine ⟨fun _ => by simp [tile,point], ?_⟩
    rw [hb]
    exact (u b).property
  sep := by
    intro u hu i j w z h
    have ne : (u true).val - (u false).val ≠ 0 :=
      sub_ne_zero.mpr (Subtype.val_injective.ne (hu.ne (by decide)))
    exact orbit_sep a.twice (u false).val _ ne i j w z
      (funext fun t => Option.some.inj (congrFun h t))

end Plan

end TruthMines.Results.CycleSeparation
