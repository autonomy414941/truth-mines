module

public import TruthMines.QuinticMass.Evaluate

/-!
# The geometric Hodge–Riemann pairing of an invariant integral four-class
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

variable [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

/-- The unique invariant representative of the degree-four de Rham class. -/
abbrev rep (q : TorusDeRhamCohomology L 4) : Cov V := (torusDeRhamEquiv L 4).symm q

/-- Integral periods in the real de Rham convention with type (2,2). -/
structure Integral22 (q : TorusDeRhamCohomology L 4) : Prop where
  real : torusConjCohom L q = q
  periods : Integral L (rep q)
  type : q ∈ torusPureClasses L 2

private theorem evaluate_volume (B : Basis (Fin 4) ℂ V) (v : Basis (Fin 8) ℤ L)
    (a : V [⋀^Fin 8]→L[ℝ] ℂ) :
    topIntegral L B v (TorusSmoothForm.constant L (4*2) a) =
    (cellVolume L B v : ℂ) * a (frame B) := by
  rw [topIntegral_constant]

namespace Integral22
variable {q : TorusDeRhamCohomology L 4} {s : Blocks V} {θ : V → V → ℝ}
  {B : Basis (Fin 4) ℂ V}
  (hq : Integral22 q)

theorem real_rep_of_conjugation {a : TorusDeRhamCohomology L 4} (ha : torusConjCohom L a = a) :
    RealCov (rep a) := by
  intro v
  have e := torusDeRhamEquiv_symm_conj_apply L a v
  rw [ha] at e
  exact Complex.conj_eq_iff_re.mp e.symm

include hq

theorem data (pol : s.Polarized L θ) (ρ : PicardLeTwo L) (hT : Fixed (rep q) s.T) :
    s.Data L θ (rep q) :=
  ⟨pol,ρ,hq.periods,hT,pure_of_class L hq.type⟩

/-- No formality assumption on the de Rham ring is needed. This uses
the actual integrated top wedge of the invariant representatives. -/
theorem pairing (v : Basis (Fin 8) ℤ L)
    (pol : s.Polarized L θ) (ρ : PicardLeTwo L) (f : s.Adapted θ B)
    (hT : Fixed (rep q) s.T) :
    torusHodgePairing B L v 4 (by decide) q q =
      ((cellVolume L B v * (2 * minor B (rep q) 0 1 2 3 * minor B (rep q) 4 5 6 7 +
        4 * (f.unitAreas.coeff (rep q))^2) : ℝ) : ℂ) := by
  have e := Selection.top_eval f (hq.data pol ρ hT) (real_rep_of_conjugation hq.real)
  change (-1 : ℂ)^(4*(4-1)/2 : ℕ) * topIntegral L B v
    (TorusSmoothForm.constant L (4*2) (wedgeCovector (rep q) (rep q))) = _
  rw [evaluate_volume B v, mul_left_comm ((-1 : ℂ)^(4*(4-1)/2 : ℕ))
    (cellVolume L B v : ℂ), e, Complex.ofReal_mul (cellVolume L B v)]

end Integral22

end

end TruthMines.QuinticMass
