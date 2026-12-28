module

public import TruthMines.Results.SquarefulTriples.AxisExpansion
public import TruthMines.Results.SquarefulTriples.OffAxisUpper

/-!
# Inclusion-exclusion for the two axes of labels
-/

open Filter Finset Real Topology TruthMines.Core.NumberTheory ABC.Effective

@[expose] public noncomputable section

namespace SquarefulTriples

open Hyperbola

def exchange (a : RawTriple) : RawTriple := (a.2.1,a.1,a.2.2)

def otherAxis (B : ℝ) :=
  (triples B).filter fun a => (key a).a = 1 ∧ (key a).c = 1

open scoped Classical in
def outside (B : ℝ) := (triples B).filter fun a => (key a).OffAxis

def intersectionLabel : Form := ⟨1,1,1,by decide,by decide,by decide⟩

lemma exchange_mem {a : RawTriple} {B : ℝ} (ha : a ∈ triples B) : exchange a ∈ triples B := by
  obtain ⟨⟨⟨hx,hy,he,hc⟩,h₁,h₂,h₃⟩,ht⟩ := mem_triples.mp ha
  exact mem_triples.mpr ⟨⟨⟨hy,hx,(add_comm _ _).trans he,hc.symm⟩,h₂,h₁,h₃⟩,ht⟩

lemma otherAxis_card (B : ℝ) : #(otherAxis B) = #(axis B) := by
  apply card_nbij' exchange exchange
  · intro a ha
    obtain ⟨h,h'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨exchange_mem h,h'⟩
  · intro a ha
    obtain ⟨h,h'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨exchange_mem h,h'⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

lemma axes_inter (B : ℝ) :
    axis B ∩ otherAxis B = intersectionLabel.fiber B := by
  ext a
  rw [mem_inter,axis,otherAxis,Form.fiber,mem_filter,mem_filter,mem_filter]
  constructor
  · exact fun ⟨⟨ha,hb,hc⟩,_,hd,_⟩ => ⟨ha,Form.ext hd hb hc⟩
  · rintro ⟨ha,he⟩
    rw [he]
    exact ⟨⟨ha,rfl,rfl⟩,ha,rfl,rfl⟩

lemma partition_count (B : ℝ) :
    #(triples B) + #(intersectionLabel.fiber B) = #(outside B) + 2 * #(axis B) := by
  classical
  have he : ((triples B).filter fun a => ¬(key a).OffAxis) = axis B ∪ otherAxis B := by
    ext a
    rw [mem_filter]
    simp only [axis,otherAxis,mem_union,mem_filter,Form.OffAxis]
    tauto
  have ha := card_filter_add_card_filter_not (s:=triples B) (fun a => (key a).OffAxis)
  rw [he] at ha
  have hb := card_union_add_card_inter (axis B) (otherAxis B)
  rw [axes_inter,otherAxis_card] at hb
  unfold outside
  omega

end SquarefulTriples
