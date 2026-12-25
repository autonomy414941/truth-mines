module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.LocalCancellation
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.RootedWalk
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# An occupied winding component contains an area-sized rooted witness

A component meeting every translated stack surjects onto the product of the
two normal cyclic coordinates. A closed walk on the ambient plaquette graph
records the necessary number of distinct occupied faces. Different boundary
occurrences are counted separately on thin tori only to upper-bound degree.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open SimpleGraph WilsonGradient
open scoped BigOperators

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Each of the four boundary slots meets at most five other faces; erasing the face itself is valid also on one-site periods. -/
theorem degree_face_le (p : Plaquette4D L) [DecidableRel (faceGraph L).Adj] :
    (faceGraph L).degree p ≤ 20 := by
  classical
  let raw (i : Fin 4) := (incidentSlots (plaquetteEdge p i)).image Prod.fst
  let F (i : Fin 4) := (raw i).erase p
  have bound (i : Fin 4) : (F i).card ≤ 5 := by
    have mem : p ∈ raw i := Finset.mem_image.mpr ⟨(p,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
    have le : (raw i).card ≤ 6 := Finset.card_image_le.trans (incidentSlots_card_le_six _)
    rw [show F i = (raw i).erase p by rfl, Finset.card_erase_of_mem mem]
    omega
  have sub : (faceGraph L).neighborFinset p ⊆ Finset.univ.biUnion F := by
    intro q hq
    obtain ⟨hne,i,j,h⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hq
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_erase.mpr
    refine ⟨hne.symm,?_⟩
    exact Finset.mem_image.mpr ⟨(q,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩,rfl⟩
  change ((faceGraph L).neighborFinset p).card ≤ 20
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ i : Fin 4, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin 4, 5 := Finset.sum_le_sum fun i _ => bound i
    _ = 20 := by decide

/-- Any failure of sheet avoidance has a canonical-stack root and an
occupied tour through one normal area of distinct plaquettes. -/
theorem winding_witness (d : Fin 4) (A : Finset (Plaquette4D L))
    (hA : ¬ AvoidsSheet d A) :
    ∃ r : Plaquette4D L, stack d 0 0 r = true ∧
      ∃ w : (faceGraph L).Walk r r, w.length = 2 * (L d * L 0 - 1) ∧
        w.support.toFinset.card = L d * L 0 ∧ w.support.toFinset ⊆ A := by
  classical
  let G := occupiedGraph A
  obtain ⟨c,hc⟩ := Classical.not_forall.mp hA
  have chooseAt (z : ZMod (L d) × ZMod (L 0)) :
      ∃ p : A, G.connectedComponentMk p = c ∧ stack d z.1 z.2 p.1 = true := by
    by_contra! hh
    apply hc
    exact ⟨z.1,z.2,fun p hp => by simpa using hh p hp⟩
  choose f fc fs using chooseAt
  let proj (p : A) := (p.1.1.1 d, p.1.1.1 0)
  have projf (z : ZMod (L d) × ZMod (L 0)) : proj (f z) = z := by
    have hz := of_decide_eq_true (fs z)
    exact Prod.ext hz.2.2.2 hz.2.2.1
  let r := f (0,0)
  have reach (z : ZMod (L d) × ZMod (L 0)) : G.Reachable r (f z) := by
    apply SimpleGraph.ConnectedComponent.exact
    exact (fc (0,0)).trans (fc z).symm
  have hcard : L d * L 0 ≤ (Finset.univ.filter (G.Reachable r)).card := by
    have hh := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ZMod (L d) × ZMod (L 0))))
      (t := Finset.univ.filter (G.Reachable r)) f
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,reach z⟩)
      (fun x _ y _ e => (projf x).symm.trans ((congrArg proj e).trans (projf y)))
    simpa using hh
  have pos : 0 < L d * L 0 := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  obtain ⟨w,wl,wc⟩ := exists_rooted_tour G r (L d*L 0 - 1) (by omega)
  let emb : G ↪g faceGraph L := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  let u := w.map emb.toHom
  have supp : u.support.toFinset = w.support.toFinset.image Subtype.val := by
    ext x
    simp [u, Walk.support_map, emb]
  refine ⟨r.1,fs (0,0),u,by simpa [u] using wl,?_,?_⟩
  · rw [supp, Finset.card_image_of_injective _ Subtype.val_injective]
    omega
  · rw [supp]
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact p.2

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
