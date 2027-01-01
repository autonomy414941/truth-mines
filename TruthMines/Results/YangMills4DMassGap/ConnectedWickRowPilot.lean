/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ConnectedWickPairEnumeration

/-! # Small explicit first-partner Wick row.
Only three matchings occur in the pilot. The cut predicate is reduced
to the actual boundary edge image, not a quantifier over the gigantic
type of all sets of sets of Gaussian legs. -/

@[expose] public section

set_option autoImplicit false
open Finset
open TruthMines.Core.Probability.GaussianWick
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap

variable {α β : Type*} [LinearOrder α] [LinearOrder β] [Fintype β]

def boundaryEdgeImage (l : α→β) (Q : Finset (Finset α)) :
    Finset (Finset β) := Q.image (Finset.image l)

def vertexCutCrossed (E : Finset (Finset β)) : Prop :=
  ∀ S : Finset β,S.Nonempty→S≠univ→∃ B∈E,∃ a∈B,∃ b∈B,a∈S ∧ b∉S

instance (E : Finset (Finset β)) : Decidable (vertexCutCrossed E) := by
  unfold vertexCutCrossed
  infer_instance

omit [LinearOrder α] in
theorem pairCutCrossed_iff_vertexCutCrossed [DecidableEq α]
    (l : α→β) (Q : Finset (Finset α)) :
    pairCutCrossed l Q ↔ vertexCutCrossed (boundaryEdgeImage l Q) := by
  classical
  constructor
  · intro h S hs hne
    obtain ⟨B,hB,a,ha,b,hb,haS,hbS⟩ := h S hs hne
    exact ⟨B.image l,mem_image_of_mem _ hB,l a,mem_image_of_mem _ ha,
      l b,mem_image_of_mem _ hb,haS,hbS⟩
  · intro h S hs hne
    obtain ⟨B,hB,a,ha,b,hb,haS,hbS⟩ := h S hs hne
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact ⟨C,hC,u,hu,v,hv,haS,hbS⟩

def pilotLegVertex (i : Fin 6) : Fin 3 := ⟨i.val/2,by omega⟩

def pilotRawRow : Finset (Finset (Finset (Fin 6))) :=
  (enumeratePartPairs 4 ({1,3,4,5}:Finset (Fin 6))).image (insert {0,2})

def pilotExplicitRow : Finset (Finset (Finset (Fin 6))) :=
  {{{0,2},{1,3},{4,5}},{{0,2},{1,4},{3,5}},{{0,2},{1,5},{3,4}}}

theorem pilotRawRow_exact : pilotRawRow=pilotExplicitRow := by
  decide +kernel

def pilotConnectedExplicitRow : Finset (Finset (Finset (Fin 6))) :=
  {{{0,2},{1,4},{3,5}},{{0,2},{1,5},{3,4}}}

theorem pilotConnected_exact :
    pilotExplicitRow.filter (fun Q=>vertexCutCrossed (boundaryEdgeImage pilotLegVertex Q)) =
      pilotConnectedExplicitRow := by
  decide +kernel

end TruthMines.Results.YangMills4DMassGap
