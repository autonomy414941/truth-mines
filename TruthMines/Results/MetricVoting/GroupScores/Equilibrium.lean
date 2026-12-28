module

public import TruthMines.Results.MetricVoting.GroupScores.Partition
public import TruthMines.Results.MetricVoting.GroupScores.FixedPoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous inequalities for every nonempty group

Each name maximizes over groups that contain it. Inclusion-maximal
maximizing groups of positive mass cover the support and are disjoint.
The partition inequality rules out a positive maximum.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {C V : Type} [Fintype C] [Fintype V] {f : Tables} {P : V → C → ℕ}

/-- Uncrossing a family closed under unions of intersecting members. -/
private theorem extract_cover (p : Lottery C) (good : Finset C → Prop)
    (hu : ∀ S T, good S → good T → (S ∩ T).Nonempty → good (S ∪ T))
    (hs : ∀ i, 0 < p.prob i → ∃ S, i ∈ S ∧ good S) :
    ∃ D : Finset (Finset C), Cover p D ∧ ∀ S ∈ D, good S := by
  let D := univ.filter fun S : Finset C => good S ∧ 0 < mass p.prob S ∧
    ∀ T, good T → S ⊆ T → T ⊆ S
  have hd (S : Finset C) : S ∈ D ↔ good S ∧ 0 < mass p.prob S ∧
      ∀ T, good T → S ⊆ T → T ⊆ S := by simp only [D, mem_filter, mem_univ, true_and]
  refine ⟨D, ⟨?_, fun S hS => ((hd S).mp hS).2.1, ?_⟩, fun S hS => ((hd S).mp hS).1⟩
  · intro S hS T hT hne
    obtain ⟨gs, _, ms⟩ := (hd S).mp hS
    obtain ⟨gt, _, mt⟩ := (hd T).mp hT
    change Disjoint S T
    by_contra hn
    have hg := hu S T gs gt (not_disjoint_iff_nonempty_inter.mp hn)
    exact hne (Subset.antisymm (subset_union_left.trans (mt _ hg subset_union_right))
      (subset_union_right.trans (ms _ hg subset_union_left)))
  · intro i hi
    let A := univ.filter fun S : Finset C => i ∈ S ∧ good S
    have ha (S : Finset C) : S ∈ A ↔ i ∈ S ∧ good S := by simp [A]
    obtain ⟨S, hS⟩ := hs i hi
    obtain ⟨T, ht, hm⟩ := A.exists_max_image card ⟨S, (ha S).mpr hS⟩
    obtain ⟨hit, gt⟩ := (ha T).mp ht
    refine ⟨T, (hd T).mpr ⟨gt, lt_of_lt_of_le hi (single_le_sum
      (fun j _ => p.nonneg j) hit), ?_⟩, hit⟩
    intro U gu htu
    exact (eq_of_subset_of_card_le htu (hm U ((ha U).mpr ⟨htu hit, gu⟩))).ge

private theorem score_sum_nonpos (p : Lottery C) (hf : f.Checks) (hp : Valid P)
    (D : Finset (Finset C)) (h : Cover p D) :
    ∃ S ∈ D, ∑ v, f.score p.prob (P v) S ≤ 0 := by
  obtain ⟨w, hw, ⟨S, hS, hpos⟩, hballot⟩ := partition_weights h hf
  by_contra! hgt
  have hh : 0 < ∑ T ∈ D, w T * ∑ v, f.score p.prob (P v) T :=
    sum_pos' (fun T hT => mul_nonneg (hw T hT) (hgt T hT).le)
      ⟨S, hS, mul_pos hpos (hgt S hS)⟩
  simp only [mul_sum] at hh
  rw [sum_comm] at hh
  exact hh.not_ge (sum_nonpos fun v _ => hballot (P v) (hp v).1)

/-- The group half of (3). Sums over voters avoid normalization. -/
theorem exists_equilibrium [Nonempty C] (fp : CubeFP C) (hf : f.Checks) (hp : Valid P) :
    ∃ p : Lottery C, ∀ S : Finset C, S.Nonempty → ∑ v, f.score p.prob (P v) S ≤ 0 := by
  let a (S : Finset C) (x : C → ℝ) := ∑ v, f.score x (P v) S
  let sets (i : C) := univ.filter fun S : Finset C => i ∈ S
  have hn (i : C) : (sets i).Nonempty := ⟨{i}, by simp [sets]⟩
  let g (x : C → ℝ) (i : C) := (sets i).sup' (hn i) fun S => a S x
  have hc (i : C) : Continuous fun x => g x i :=
    Continuous.finset_sup'_apply (f := a) (hn i) fun S _ =>
      continuous_finsetSum univ fun v _ => continuous_score hf (P v) S
  obtain ⟨p, hmax⟩ := supported_max fp g hc
  let good (S : Finset C) := S.Nonempty ∧ ∀ T : Finset C, T.Nonempty → a T p.prob ≤ a S p.prob
  have hs (i : C) (hi : 0 < p.prob i) : ∃ S, i ∈ S ∧ good S := by
    obtain ⟨S, hS, he⟩ := exists_mem_eq_sup' (hn i) (fun S => a S p.prob)
    have his : i ∈ S := (mem_filter.mp hS).2
    refine ⟨S, his, ⟨i, his⟩, fun T hT => ?_⟩
    obtain ⟨j, hj⟩ := hT
    have hj' : T ∈ sets j := mem_filter.mpr ⟨mem_univ _,hj⟩
    exact (le_sup' (fun S => a S p.prob) hj').trans ((hmax i hi j).trans_eq he)
  have hu (S T : Finset C) (gs : good S) (gt : good T) (hi : (S ∩ T).Nonempty) :
      good (S ∪ T) := by
    refine ⟨gs.1.mono subset_union_left, fun U hU => ?_⟩
    have h := sum_le_sum (s := univ) fun v _ => score_supermodular hf p (hp v).1 S T
    rw [sum_add_distrib, sum_add_distrib] at h
    change a S p.prob + a T p.prob ≤ a (S ∪ T) p.prob + a (S ∩ T) p.prob at h
    linarith only [h, gs.2 U hU, gt.2 _ hi]
  obtain ⟨D, hD, hgood⟩ := extract_cover p good hu hs
  obtain ⟨S, hS, hle⟩ := score_sum_nonpos p hf hp D hD
  exact ⟨p, fun T hT => ((hgood S hS).2 T hT).trans hle⟩

/-- Singleton scores imply the individual half of (3), even off support. -/
theorem anchor_sum (hf : f.Checks) (p : Lottery C)
    (h : ∀ S : Finset C, S.Nonempty → ∑ v, f.score p.prob (P v) S ≤ 0) (i : C) :
    ∑ v, f.A (rank p.prob (P v) i) ≤ 0 := by
  have hh := (sum_le_sum (s := univ) fun v _ => singleton_le p (P v) hf i).trans
    (h {i} (singleton_nonempty i))
  rw [← mul_sum] at hh
  have hi := p.nonneg i
  exact nonpos_of_mul_nonpos_right hh (by positivity)

end TruthMines.MetricVoting.GroupScores
