module
public import TruthMines.Results.DistributedReadoutBarrier.ClockOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Each maximal chain has uniform edge marginals without assuming radial data. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Clock

variable {d t : ℕ}

private abbrev Edge (d : ℕ) := Σ _ : Subsets d, Fin d

private def edges (d t : ℕ) : Finset (Edge d) := (layer d t).sigma fun S => Sᶜ

private def edge (ht : t < d) (σ : Orders d) : Edge d := ⟨front σ t,σ ⟨t,ht⟩⟩

private theorem card_edges (d t : ℕ) : #(edges d t) = d.choose t * (d-t) := by
  rw [edges,card_sigma]
  have he : #(layer d t) = d.choose t := by rw [layer,card_powersetCard,card_fin]
  rw [← he,← smul_eq_mul]
  apply sum_eq_card_nsmul
  intro S hS
  rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hS).2]

private theorem mem_edges (ht : t < d) (σ : Orders d) : edge ht σ ∈ edges d t := by
  refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,front_size σ ht⟩,?_⟩
  simp [edge,front,in_start]

private theorem translate {S T : Subsets d} (hs : #S = #T) {i j : Fin d}
    (hi : i ∈ Sᶜ) (hj : j ∈ Tᶜ) : ∃ ρ : Orders d, S.map ρ.toEmbedding = T ∧ ρ i = j := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq S T hs
  have hs' : π i ∉ T := by
    rw [← hπ,mem_map_equiv,Equiv.symm_apply_apply]
    exact mem_compl.mp hi
  let τ := Equiv.swap (π i) j
  refine ⟨π.trans τ,?_,Equiv.swap_apply_left ..⟩
  change S.map (π.toEmbedding.trans τ.toEmbedding) = T
  rw [← map_map,hπ,map_eq_image]
  exact Finset.image_congr (g:=id) (s:=T) (fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hs')
      (ne_of_mem_of_not_mem hx (mem_compl.mp hj))) |>.trans image_id

private theorem edge_symm (ht : t < d) (a : Edge d) (ha : a ∈ edges d t)
    (b : Edge d) (hb : b ∈ edges d t) :
    ∃ e : Equiv.Perm (Orders d), ∀ σ, edge ht σ = a ↔ edge ht (e σ) = b := by
  obtain ⟨S,i⟩ := a
  obtain ⟨T,j⟩ := b
  obtain ⟨hS,hi⟩ := mem_sigma.mp ha
  obtain ⟨hT,hj⟩ := mem_sigma.mp hb
  obtain ⟨ρ,hρ,hij⟩ := translate
    ((mem_powersetCard.mp hS).2.trans (mem_powersetCard.mp hT).2.symm) hi hj
  refine ⟨Equiv.mulLeft ρ,fun σ => ?_⟩
  change (Sigma.mk (front σ t) (σ ⟨t,ht⟩) : Edge d) = ⟨S,i⟩ ↔
    (Sigma.mk (front ((Equiv.mulLeft ρ) σ) t) (ρ (σ ⟨t,ht⟩)) : Edge d) = ⟨T,j⟩
  dsimp at hρ hij
  rw [moved,← hρ,← hij]
  simp only [Sigma.mk.injEq,heq_eq_eq,(map_injective _).eq_iff,ρ.injective.eq_iff]

public theorem by_edge (ht : t < d) (g : Subsets d → Subsets d → ℝ) :
    average (fun σ : Orders d => g (front σ t) (front σ (t+1))) =
      (∑ S ∈ layer d t, ∑ i ∈ Sᶜ, g S (insert i S)) / (d.choose t * ((d-t:ℕ):ℝ)) := by
  have hu := uniform (edge ht) (edges d t) (mem_edges ht) (edge_symm ht)
    (fun e => g e.1 (insert e.2 e.1))
  rw [card_edges,Nat.cast_mul,edges,Finset.sum_sigma] at hu
  simpa only [edge,next_step _ ht] using hu

end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
