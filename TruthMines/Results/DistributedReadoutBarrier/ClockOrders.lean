module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Uniform random orders see all subsets and all directed edges at a fixed level equally. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Clock

variable {d t : ℕ}

@[expose] public section

abbrev Orders (d : ℕ) := Equiv.Perm (Fin d)

def average {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ w, f w) / Fintype.card Ω

theorem uniform {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
    (F : Ω → ι) (s : Finset ι) (mem : ∀ w, F w ∈ s)
    (symm : ∀ i ∈ s, ∀ j ∈ s, ∃ e : Equiv.Perm Ω, ∀ w, F w = i ↔ F (e w) = j)
    (g : ι → ℝ) :
    average (fun w => g (F w)) = (∑ i ∈ s, g i) / s.card := by
  let a := F (Classical.arbitrary Ω)
  let C : ℝ := ∑ w, if F w = a then 1 else 0
  have hf (i : ι) (hi : i ∈ s) : (∑ w, if F w = i then (1:ℝ) else 0) = C := by
    obtain ⟨e, he⟩ := symm i hi a (mem _)
    unfold C
    rw [← Equiv.sum_comp e (fun w => if F w = a then (1:ℝ) else 0)]
    exact sum_congr rfl fun w _ => by simp only [he w]
  have ht (f : ι → ℝ) : (∑ w, f (F w)) = C * ∑ i ∈ s, f i := by
    calc
      _ = ∑ w, ∑ i ∈ s, (if F w = i then 1 else 0) * f i := by
        refine sum_congr rfl fun w _ => ?_
        simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,ite_eq_left (mem w)]
      _ = _ := by
        rw [sum_comm,mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_mul,hf i hi]
  have hΩ : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hs : 0 < #s := card_pos.mpr ⟨a,mem _⟩
  have hc : (Fintype.card Ω:ℝ) = C * #s := by
    simpa using ht (fun _ => 1)
  rw [average,div_eq_div_iff hΩ.ne' (by positivity),ht,hc]
  ring

def initial (d t : ℕ) : Subsets d :=
  if ht : t < d then Iio (⟨t,ht⟩ : Fin d) else univ

theorem in_start (u : Fin d) : u ∈ initial d t ↔ u.val < t := by
  unfold initial
  split
  · exact mem_Iio
  · simp only [mem_univ,true_iff]
    omega

def front (σ : Orders d) (t : ℕ) := (initial d t).map σ.toEmbedding

theorem front_zero (σ : Orders d) : front σ 0 = ∅ := by
  ext i
  simp [front,mem_map_equiv,in_start]

theorem front_end (σ : Orders d) : front σ d = univ := by
  simp [front,initial]

theorem front_size (σ : Orders d) (ht : t < d) : #(front σ t) = t := by
  simp [front,initial,ht,Fin.card_Iio]

theorem next_step (σ : Orders d) (ht : t < d) :
    front σ (t+1) = insert (σ ⟨t,ht⟩) (front σ t) := by
  have h : initial d (t+1) = insert (⟨t,ht⟩ : Fin d) (initial d t) := by
    ext i
    simp only [in_start,mem_insert,Fin.ext_iff]
    omega
  rw [front,front,h,map_insert]
  rfl

theorem moved (σ ρ : Orders d) (j : ℕ) :
    front ((Equiv.mulLeft ρ) σ) j = (front σ j).map ρ.toEmbedding := by
  rw [front,front,map_map]
  rfl

theorem by_layer (ht : t < d) (g : Subsets d → ℝ) :
    average (fun σ : Orders d => g (front σ t)) = (∑ S ∈ layer d t, g S) / d.choose t := by
  have mem (σ : Orders d) : front σ t ∈ layer d t :=
    mem_powersetCard.mpr ⟨subset_univ _,front_size σ ht⟩
  have hs : #(layer d t) = d.choose t := by rw [layer,card_powersetCard,card_fin]
  rw [← hs]
  refine uniform (fun σ => front σ t) _ mem ?_ g
  intro S hS T hT
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_map_finset_eq S T
    ((mem_powersetCard.mp hS).2.trans (mem_powersetCard.mp hT).2.symm)
  refine ⟨Equiv.mulLeft ρ,fun σ => ?_⟩
  rw [moved,← hρ]
  exact (map_injective _).eq_iff.symm

end
end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
