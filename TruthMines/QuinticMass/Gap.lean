module

public import TruthMines.QuinticMass.Pairing

/-!
# The mixed-period gap for the square of an integral (2,2)-class
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open TruthMines.Core.Geometry.Hodge
open scoped ComplexConjugate
open Module
open TorusLefschetzFrame TorusHodgeRiemann

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]


open TorusIntegration

/-- Weak positivity tests every complex two-plane with its complex orientation. -/
def WeakPositive (w : Cov V) : Prop :=
  ∀ x y, 0 ≤ val4 w x (Complex.I • x) y (Complex.I • y)

theorem Whole.one_le {x : ℝ} (hx : Whole x) (hp : 0 < x) : 1 ≤ x := by
  obtain ⟨k,rfl⟩ := hx
  have e : (0:ℤ) < k := by exact_mod_cast hp
  exact_mod_cast (show (1:ℤ) ≤ k by omega)

namespace WeakPositive
variable {w : Cov V} (hw : WeakPositive w) (B : Basis (Fin 4) ℂ V)
include hw

theorem axes (i j : Fin 4) :
    0 ≤ minor B w (pairIndex 4 (i,false)) (pairIndex 4 (i,true))
      (pairIndex 4 (j,false)) (pairIndex 4 (j,true)) := by
  have e := hw (frame B (pairIndex 4 (i,false))) (frame B (pairIndex 4 (j,false)))
  rw [frame, ← TorusHodge.Slots.J_apply, ← TorusHodge.Slots.J_apply, J_frame_left,
    J_frame_left] at e
  exact e

theorem first : 0 ≤ minor B w 0 1 2 3 := hw.axes B 0 1

theorem second : 0 ≤ minor B w 4 5 6 7 := hw.axes B 2 3

theorem coeff_nonneg {s : Blocks V} {θ : V → V → ℝ} (f : s.Adapted θ B) :
    0 ≤ f.unitAreas.coeff w := by
  rw [f.coeff]
  exact hw.axes B 0 2

end WeakPositive

variable {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : Blocks V} {θ : V → V → ℝ} {B : Basis (Fin 4) ℂ V}

/-- The restriction to the alternating square of each real summand is nonzero. -/
def Blocks.HasMixed (s : Blocks V) (w : Cov V) : Prop :=
  ∃ x y z t, val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) ≠ 0

omit [IsScalarTower ℝ ℂ V] in
theorem Blocks.Data.coeff_ne {w : Cov V} (h : s.Data L θ w) (u : s.Units θ) (m : s.HasMixed w) :
    u.coeff w ≠ 0 := by
  obtain ⟨x,y,z,t,e⟩ := m
  intro hz
  apply e
  rw [h.factor u]
  unfold Blocks.Units.coeff at hz
  rw [hz,zero_mul,zero_mul]

namespace Integral22

variable [FiniteDimensional ℝ V] {q : TorusDeRhamCohomology L 4}

/-- A uniform gap, expressed directly in terms of the Hodge pairing of the class. -/
theorem gap (hq : Integral22 q) (v : Basis (Fin 8) ℤ L)
    (pol : s.Polarized L θ) (ρ : PicardLeTwo L) (f : s.Adapted θ B)
    (prim : s.Primitive θ L) (hT : Fixed (rep q) s.T) (hw : WeakPositive (rep q))
    (m : s.HasMixed (rep q)) :
    4 * cellVolume L B v ≤ (torusHodgePairing B L v 4 (by decide) q q).re := by
  have h := hq.data pol ρ hT
  have e := h.coeff_whole f.unitAreas prim
  have hpos := lt_of_le_of_ne (hw.coeff_nonneg B f) (h.coeff_ne f.unitAreas m).symm
  have h2 := one_le_pow₀ (e.one_le hpos) (n := 2)
  rw [hq.pairing v pol ρ f hT,Complex.ofReal_re,mul_comm 4 (cellVolume L B v)]
  apply mul_le_mul_of_nonneg_left _ (cellVolume_pos L B v).le
  have hp := mul_nonneg (hw.first B) (hw.second B)
  linear_combination 2 * hp + 4 * h2

end Integral22

end

end TruthMines.QuinticMass
