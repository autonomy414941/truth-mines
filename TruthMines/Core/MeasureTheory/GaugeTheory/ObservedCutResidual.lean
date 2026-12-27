module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCutEnergy
import Mathlib.Tactic

/-!
# Passing a fitted rank-one kernel through an observation

When the trial is observable, its energy is preserved. The two
orders of removing a fitted rank-one kernel and compressing have
the same quadratic forms and cubic traces.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

namespace Cut

variable {μ} {K : Form X} (c : Cut μ K)

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem section_rank (u v : C(X, ℝ)) (x : X) :
    sectionAt (rank u v) x = u x • v := rfl

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem rev_sub_rank (B : Form X) (u v : C(X, ℝ)) :
    revForm (B - rank u v) = revForm B - rank v u := by
  ext ⟨x,y⟩
  simp only [revForm_apply, ContinuousMap.sub_apply, rank_apply, mul_comm]

def remove (u : C(X, ℝ)) : Cut μ (K-rank u u) where
  Q := c.Q
  adj := c.adj
  idem := c.idem
  right := c.right - rank u (c.Q u)
  visible := c.visible - rank (c.Q u) (c.Q u)
  first x := by rw [section_sub, section_sub, section_rank, section_rank, c.first, map_sub, map_smul]
  second x := by
    rw [rev_sub_rank, section_sub, section_sub, section_rank, section_rank,
      c.second, map_sub, map_smul]
  sym := c.sym.sub (rank_sym _)
  both := c.both.sub (rank_sym _)

variable {g : C(X, ℝ)}

theorem fit_visible (hg : c.Q g = g) (f : C(X, ℝ)) :
    dot μ (c.Q (fit μ K g)) f = dot μ (fit μ c.visible g) f := by
  rw [c.adj, fit_dot, fit_dot, c.visible_energy, hg, c.act_eq c.second, hg,
    adjoint_flip, c.act_eq c.first, transpose μ c.sym (c.Q f) g]

theorem fit_energy (hg : c.Q g = g) (f : C(X, ℝ)) :
    energy μ ((c.remove (fit μ K g)).visible) f = energy μ (rest μ c.visible g) f := by
  change energy μ (c.visible - rank (c.Q (fit μ K g)) (c.Q (fit μ K g))) f = _
  rw [energy_sub, rank_energy, c.fit_visible hg, rest, energy_sub, rank_energy]

theorem fit_cube (hg : c.Q g = g) :
    cube μ ((c.remove (fit μ K g)).visible) = cube μ (rest μ c.visible g) := by
  have h₁ := (c.remove (fit μ K g)).both
  have h₂ := rest_sym μ c.both g
  exact le_antisymm
    (order h₂ h₁ fun f => by rw [energy_sub,c.fit_energy hg,sub_self])
    (order h₁ h₂ fun f => by rw [energy_sub,c.fit_energy hg,sub_self])

def loss (g : C(X, ℝ)) := (c.remove (fit μ K g)).variance

theorem residual (hg : c.Q g = g) (hp : Positive μ K) (ha : 0 < energy μ K g) :
    cube μ (rest μ c.visible g) + c.loss g ≤ cube μ (rest μ K g) ∧
    cube μ (rest μ K g) ≤ cube μ (rest μ c.visible g) + 3*c.loss g := by
  have hr := (c.remove (fit μ K g)).losses (rest_positive μ c.sym hp ha)
  rw [c.fit_cube hg] at hr
  exact hr

end Cut


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
