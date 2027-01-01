module

public import TruthMines.Results.SignedBall.Statement
import TruthMines.Results.SignedBall.Cycle
import TruthMines.Results.SignedBall.Charge
import TruthMines.Results.SignedBall.Faces
import TruthMines.Results.NonpartitionableBall.Ridges
import TruthMines.Results.NonpartitionableBall.Construction

/-!
# A signed measure on a triangulated ball

A negative answer to Adiprasito's question on interval sums. The
combinatorial ball certificate uses constructibility, ridge degrees at
most two and the existence of a ridge of degree one. The topological
interpretation is Frohmader, Theorem 2.4.
-/

namespace TruthMines.Results.SignedBall

open Finset AmpleObstruction NonpartitionableBall
open scoped Classical

section Helpers

variable {X : Type} [Fintype X] [DecidableEq X] {D A : Family X}

private theorem hit_positive (hd : D.Nonempty) : 0 < ∑ q, hit (family D) q := by
  obtain ⟨x,hx⟩ := hd
  refine lt_of_lt_of_le ?_ (single_le_sum (f := hit (family D))
    (fun q _ => by unfold hit; split <;> simp) (mem_univ (∅,∅ ∩ supp x)))
  rw [hit_row (by simpa using hx)]
  exact zero_lt_one

private theorem fan_witness (hsub : D ⊆ A) (hd : D.Nonempty)
    (h : ∀ c, ¬Cover (family A) (family D) c) :
    ∃ (n : ℕ) (w : Pair (Fin (n+1) × X) → ℝ),
      (∀ s x, x ∈ family (fan (Fin (n+1)) A D) → 0 ≤ ∑ t with s ⊆ t, w (t,t ∩ x)) ∧
      score (hit (family (fan (Fin (n+1)) A D))) w < 0 := by
  obtain ⟨w, hw, hn⟩ := dual_witness h
  obtain ⟨p, _, hp⟩ := exists_max_image univ w univ_nonempty
  have neg : (∑ q, rel A D w q) < 0 := by
    simpa only [rel, sum_sub_distrib, score] using hn
  obtain ⟨n, hneg⟩ := negative_total (w p) (hit_positive hd) neg
  refine ⟨n, weight A D (w p) w, ?_, ?_⟩
  · exact interval_weight (fun q => hp q (mem_univ _)) hw
  rwa [total_weight hsub]

private theorem members (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hsub : D ⊆ A) (hd : D.Nonempty) (hp : Aᶜ.Nonempty) :
    (family (fan I A D)).Nonempty ∧ family (fan I A D) ≠ univ := by
  obtain ⟨x, hx⟩ := hd
  obtain ⟨z, hz⟩ := hp
  have mem : rows (fun _ : I => x) ∈ fan I A D :=
    ⟨fun _ => hsub hx, fun _ _ h _ => (h hx).elim⟩
  refine ⟨⟨_, mem_family.mpr (by rw [mask_supp]; exact mem)⟩, ?_⟩
  intro he
  let y := rows (fun _ : I => z)
  have hy : supp y ∈ family (fan I A D) := he.symm ▸ mem_univ _
  have bad := mem_family.mp hy
  rw [mask_supp] at bad
  exact hz (bad.1 (Classical.arbitrary I))

private theorem small_nonempty : small.Nonempty := by
  have hx : word 1 ∈ firstClass := (mem_encoded firstCode 1).mpr (by decide)
  refine ⟨plant 0 (word 1) base, one_arm (i := 0) (fun _ h => from_live (first_live h))
    (by simpa using hx) ?_⟩
  intro j hj
  rw [plant_other hj]
  exact inactive _

private theorem large_proper : largeᶜ.Nonempty := by
  have hx : word 18 ∈ secondClass := (mem_encoded secondCode 18).mpr (by decide)
  rw [large, compl_compl]
  refine ⟨plant 0 (word 18) base, one_arm (i := 0) (fun _ h => from_live (second_live h))
    (by simpa using hx) ?_⟩
  intro j hj
  rw [plant_other hj]
  exact inactive _

end Helpers

/-- A finite constructible simplicial complex satisfying the ball
criterion, with a real weight on each face including the empty one.
Every interval ending at a facet has nonnegative weight but the whole
complex has strictly negative weight. -/
public theorem signed_ball : Claim.signed_ball := by
  obtain ⟨n,w,hw,hn⟩ := fan_witness nested small_nonempty impossible
  let I := Fin (n+1)
  let C := family (fan I large small)
  have hc : C.card = C.shatterer.card :=
    Ample.card _ (fan_ample I large_ample small_ample nested)
  obtain ⟨hne,hp⟩ := members I nested small_nonempty large_proper
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I × Site)).ne'
  refine ⟨(I × Site) × Bool, inferInstance, inferInstance, generated univ C, d,
    fun u => w (readFace u), generated_complex _ hne, ?_, ?_,
    boundary_generated hne hp hd, ?_, ?_⟩
  · intro f hf
    obtain ⟨x,_,rfl⟩ := facet_iff.mp hf
    simpa only [card_signed, card_univ] using hd
  · simpa only [card_univ, hd] using constructible_generated hc hne univ
  · intro f hf g hg
    obtain ⟨x,hx,rfl⟩ := facet_iff.mp hf
    rw [sum_interval hg]
    exact hw _ x hx
  rwa [sum_faces]

end TruthMines.Results.SignedBall
