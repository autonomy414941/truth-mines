module

public import TruthMines.AnalyticSpread.Generic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-!
# Preserving all lattice memberships

One finite box suffices. Outside the box, clamping each coordinate
at the largest generator coordinate preserves domination of every hull
point. The Newton polyhedron is closed by compact projection.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AnalyticSpread

open Set Filter Topology

variable {W : Type}

theorem newton_closed (G : Finset (W → ℕ)) : IsClosed (newton G) := by
  let : CompactSpace (hull G) := isCompact_iff_compactSpace.mp (hull_compact G)
  let A := {p : (W → ℝ) × hull G | (p.2 : W → ℝ) ≤ p.1}
  have ha : IsClosed A :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_fst
  have he : newton G = Prod.fst '' A := by
    ext x
    constructor
    · rintro ⟨u, hu, hl⟩
      exact ⟨(x,⟨u,hu⟩), hl, rfl⟩
    rintro ⟨⟨x,u⟩, h, rfl⟩
    exact ⟨u, u.property, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ha

variable [Fintype W]

def cap (G : Finset (W → ℕ)) := G.sup fun g => Finset.univ.sup g

theorem hull_box (G : Finset (W → ℕ)) :
    hull G ⊆ Icc (0 : W → ℝ) (fun _ => (cap G : ℝ)) := by
  apply convexHull_min _ (convex_Icc _ _)
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨fun i => Nat.cast_nonneg _, fun i => Nat.cast_le.mpr ?_⟩
  exact Finset.le_sup_of_le (f := fun g : W → ℕ => Finset.univ.sup g) hg
    (Finset.le_sup (Finset.mem_univ _))

theorem finite_box (M : ℕ) : {x : W → ℕ | ∀ i, x i ≤ M}.Finite := by
  refine (finite_range (fun x : W → Fin (M + 1) => fun i => (x i).val)).subset ?_
  exact fun x hx => ⟨fun i => ⟨x i, Nat.lt_succ_of_le (hx i)⟩, rfl⟩

/-- All lattice memberships survive the same strictly positive translation. -/
structure Perturbation (G : Finset (W → ℕ)) (δ : W → ℝ) : Prop where
  positive : ∀ i, 0 < δ i
  generic : Generic δ
  stable : ∀ x, point x + δ ∈ newton G ↔ x ∈ integralClosure G

theorem perturb (G : Finset (W → ℕ)) : ∃ δ, Perturbation G δ := by
  let E := {x : W → ℕ | ∀ i, x i ≤ cap G} \ integralClosure G
  let U := ⋂ x ∈ E, (fun δ => point x + δ) ⁻¹' (newton G)ᶜ
  have ho : IsOpen U := (show E.Finite from (finite_box (W := W) (cap G)).sdiff).isOpen_biInter
    (fun _ _ => (newton_closed G).isOpen_compl.preimage (continuous_const.add continuous_id))
  have hz : (0 : W → ℝ) ∈ U := by
    refine mem_iInter₂.mpr fun x hx => ?_
    change point x + 0 ∉ newton G
    rw [add_zero]
    exact hx.2
  let V := {δ : W → ℝ | ∀ i, 0 < δ i}
  have hv : IsOpen V := by
    unfold V
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hn : (U ∩ V).Nonempty := by
    have hc : Continuous (fun t : ℝ => fun _ : W => t) := continuous_pi fun _ => continuous_id
    have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, (fun _ : W => t) ∈ U :=
      (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)).eventually (ho.eventually_mem hz)
    obtain ⟨t, ht, ht'⟩ := (h₀.and (eventually_mem_nhdsWithin)).exists
    exact ⟨_, ht, fun _ => ht'⟩
  obtain ⟨δ, ⟨hd,hv'⟩, hg⟩ := generic_dense.inter_open_nonempty _ (ho.inter hv) hn
  refine ⟨δ, hv', hg, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, hl⟩
    let y := fun i => min (x i) (cap G)
    by_contra hx
    have hy : y ∈ E := by
      refine ⟨fun _ => min_le_right _ _, ?_⟩
      rintro ⟨v, h, hle⟩
      exact hx ⟨v, h, fun i => (hle i).trans (Nat.cast_le.mpr (min_le_left _ _))⟩
    refine mem_iInter₂.mp hd y hy ⟨u, hu, ?_⟩
    intro i
    change u i ≤ (↑(min (x i) (cap G)) : ℝ) + δ i
    rcases le_total (x i) (cap G) with h | h
    · rw [min_eq_left h]
      exact hl i
    rw [min_eq_right h]
    exact ((hull_box G hu).2 i).trans (le_add_of_nonneg_right (hv' i).le)
  rintro ⟨u, hu, hl⟩
  exact ⟨_, hu, fun i => (hl i).trans (le_add_of_nonneg_right (hv' i).le)⟩

end TruthMines.AnalyticSpread
