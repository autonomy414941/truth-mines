module

public import TruthMines.Results.AnalyticSpread.Energy
import Mathlib.Tactic.Linarith

/-!
# Projecting a point onto the lower faces

First minimize the nonnegative shift along the all-ones vector needed
to dominate a point of the generator hull. At that shift pick the point
of smallest squared length. The shift can be capped by the largest
exponent, since all inputs are nonnegative.
-/

@[expose] public section

namespace TruthMines.Results.AnalyticSpread

open Set

variable {W : Type} [Fintype W]

abbrev Pair (W : Type) := ℝ × (W → ℝ)

def feasible (G : Finset (W → ℕ)) (y : W → ℝ) : Set (Pair W) :=
  {p | p.1 ∈ Icc 0 (cap G : ℝ) ∧ p.2 ∈ hull G ∧ ∀ i, p.2 i ≤ y i + p.1}

structure Best (G : Finset (W → ℕ)) (y : W → ℝ) (p : Pair W) : Prop where
  mem : p ∈ feasible G y
  first : ∀ q ∈ feasible G y, p.1 ≤ q.1
  second : ∀ q ∈ feasible G y, q.1 = p.1 → energy p.2 ≤ energy q.2

variable {G : Finset (W → ℕ)} {y : W → ℝ} {p : Pair W}

private theorem feasible_compact (G : Finset (W → ℕ)) (y : W → ℝ) :
    IsCompact (feasible G y) := by
  let L := {p : Pair W | ∀ i, p.2 i ≤ y i + p.1}
  have hl : IsClosed L := by
    unfold L
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp continuous_snd)
      (continuous_const.add continuous_fst)
  have he : feasible G y = (Icc (0 : ℝ) (cap G) ×ˢ hull G) ∩ L := by
    ext x
    exact and_assoc.symm
  rw [he]
  exact (isCompact_Icc.prod (hull_compact G)).inter_right hl

theorem exists_best (hG : G.Nonempty) (hy : 0 ≤ y) : ∃ p, Best G y p := by
  have hc := feasible_compact G y
  have hn : (feasible G y).Nonempty := by
    obtain ⟨u, hu⟩ := hull_nonempty hG
    exact ⟨(cap G, u), ⟨Nat.cast_nonneg _, le_rfl⟩, hu, fun i =>
      ((hull_box G hu).2 i).trans (le_add_of_nonneg_left (hy i))⟩
  obtain ⟨q, hq, ht⟩ := hc.exists_isMinOn hn continuous_fst.continuousOn
  have hk := hc.inter_right (isClosed_eq continuous_fst (continuous_const (y := q.1)))
  obtain ⟨p, ⟨hp, he⟩, hv⟩ := hk.exists_isMinOn ⟨q, hq, rfl⟩
    (energy_continuous.comp continuous_snd).continuousOn
  change p.1 = q.1 at he
  refine ⟨p, hp, fun r hr => ?_, fun r hr he' => ?_⟩
  · rw [he]
    exact ht hr
  exact hv (show r ∈ _ from ⟨hr, he'.trans he⟩)

theorem Best.minimal (h : Best G y p) :
    ∀ v ∈ hull G, v ≤ p.2 → v = p.2 := by
  intro v hv hl
  by_contra hn
  exact (energy_mono (hull_box G hv).1 hl hn).not_ge (h.second (p.1, v)
    ⟨h.mem.1, hv, fun i => (hl i).trans (h.mem.2.2 i)⟩ rfl)

theorem Best.zero_iff (h : Best G y p) : p.1 = 0 ↔ y ∈ newton G := by
  constructor
  · intro he
    exact ⟨_, h.mem.2.1, fun i => by simpa [he] using h.mem.2.2 i⟩
  rintro ⟨v, hv, hl⟩
  refine le_antisymm (h.first (0, v) ?_) h.mem.1.1
  exact ⟨⟨le_rfl, Nat.cast_nonneg _⟩, hv, fun i => (hl i).trans (le_of_eq (add_zero _).symm)⟩

end TruthMines.Results.AnalyticSpread
