module

public import TruthMines.Results.BlackwellInterleave.Cells

/-!
# A pair matched to a singleton

There is exactly one right heavy symbol across the two eligible spots.
The independent reference law is uniform on the letters and carries
a right-private label. Three labels put the heavy in the singleton,
two in the pair.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

abbrev Arms := (Big × Hub) × (Hub × Big)
abbrev Data := Arms × Hole
abbrev Tag := Fin 3 ⊕ Fin 2
abbrev Trio := Tag × Data
abbrev Match := Bool × Data

def combine (w : Match) : Cell × Spot :=
  if w.1 then ((w.2.1.1,.inl w.2.1.2),.inr w.2.2)
  else ((w.2.1.1,.inr w.2.2),.inl w.2.1.2)

theorem combine_inj : Function.Injective combine := by
  rintro ⟨_|_,⟨a,b⟩,g⟩ ⟨_|_,⟨c,d⟩,h⟩ he <;>
    simp [combine] at he ⊢ <;> tauto

theorem combine_left (w : Match) : inPair (combine w).1 ↔ w.1 := by
  rcases w with ⟨_|_,z⟩ <;> simp [combine,inPair,inSpot]

theorem combine_right (w : Match) : inSpot (combine w).2 ↔ ¬ w.1 := by
  rcases w with ⟨_|_,z⟩ <;> simp [combine,inSpot]

theorem combine_cover (p : Cell) (v : Spot) (hp : inPair p ↔ ¬inSpot v) :
    ∃ w, combine w = (p,v) := by
  rcases p with ⟨a,b|g⟩ <;> cases v with
    | inl c => first | exact ⟨(false,(a,c),g),rfl⟩ | simp [inPair,inSpot] at hp
    | inr h => first | exact ⟨(true,(a,b),h),rfl⟩ | simp [inPair,inSpot] at hp

def cx (w : Match) := Prod.map px nx (combine w)
def cy (w : Match) := Prod.map py ny (combine w)

theorem joint_match : Joint cx cy := by
  intro w v hw
  exact combine_inj (joint_pair.product joint_light hw)

def inside (w : Match) : Prop := w.1

theorem local_inside : Local cy inside := by
  intro w z h
  exact propext (((combine_left w).symm.trans
    (Iff.of_eq (local_pair _ _ (congrArg Prod.fst h)))).trans (combine_left z))

def strip (w : Trio) : Match := (w.1.isRight,w.2)

def tx (w : Trio) := cx (strip w)
def ty (w : Trio) := (w.1,cy (strip w))

theorem joint_trio : Joint tx ty := by
  intro w v h
  have hx : cx (strip w) = cx (strip v) := congrArg Prod.fst h
  have hy : cy (strip w) = cy (strip v) := congrArg Prod.snd (congrArg Prod.snd h)
  have hh : strip w = strip v := joint_match (Prod.ext hx hy)
  have h₁ := congrArg Prod.fst (congrArg Prod.snd h)
  have h₂ := congrArg Prod.snd hh
  exact Prod.ext h₁ h₂

def paired (w : Trio) := inside (strip w)

theorem tag_rate : portion paired = 2/5 := by
  have hc : avg (fun z : Tag ↦ ind (z.isRight = true)) = 2/5 := by
    norm_num [Fintype.expect_eq_sum_div_card,Fintype.sum_sum_type,Tag]
  rw [portion,avg_prod]
  change avg (fun z : Tag ↦ avg (fun _ : Data ↦ ind (z.isRight = true))) = _
  simpa only [avg_const] using hc

def test (w : Trio) := w.2.2.isLeft

def maySend (v : (Big × Small) × Small) := v.1.2.isRight && v.2.isRight

def notThin : Glyph → Bool
  | .inr (.inl _) => false
  | _ => true

def canSend (v : Tag × (Glyph × Glyph) × Glyph) :=
  notThin v.2.1.1 && notThin v.2.1.2 && notThin v.2.2

theorem first_answer (w : Trio) : (maySend (tx w) && canSend (ty w)) = test w := by
  rcases w with ⟨a|a,⟨⟨d|d,u⟩,b⟩,g|g|g⟩ <;> rfl

end TruthMines.BMC.Corner.Interleave
