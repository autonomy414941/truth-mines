module

public import TruthMines.Results.VacuumHarmonicContinuation.StripCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realization of the common scale on a compact prefix -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k C : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

def scaleCost (g : Sym2Field4) (t : ℝ) := spent g 4 3 t + Real.sqrt (spent g 5 6 t)

theorem Patch.realize (b : Patch g U R Λ) (he : T' ∈ times R) :
    ∃ A, Capacity g R T' A ∧
      ∃ t ∈ Icc (-R) T', A^4 = (2+R)^4 + scaleCost g t := by
  have hc : ContinuousOn (scaleCost g) (Icc (-R) T') :=
    (b.spent_cont he 4 3).add (b.spent_cont he 5 6).sqrt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr he.1) hc
  let v := (2+R)^4 + scaleCost g s
  have hu : 0 ≤ scaleCost g s :=
    add_nonneg (spent_nn _ (in_times he hs) _ _) (Real.sqrt_nonneg _)
  have hv : 0 ≤ v := add_nonneg (by positivity) hu
  let A := Real.sqrt (Real.sqrt v)
  have hA : A^4 = v := by
    rw [show 4 = 2*2 from rfl,pow_mul,show A^2 = Real.sqrt v from
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hv]
  have hb : 2+R ≤ A := by
    have hr := b.positive
    apply (pow_le_pow_iff_left₀ (by positivity) (show 0 ≤ A from Real.sqrt_nonneg _)
      (by decide : 4 ≠ 0)).mp
    rw [hA]
    exact le_add_of_nonneg_right hu
  have hi (t : ℝ) (ht : t ∈ Icc (-R) T') : scaleCost g t ≤ A^4 :=
    (hm ht).trans (hA.symm ▸ (show scaleCost g s ≤ v from le_add_of_nonneg_left (by positivity)))
  refine ⟨A,⟨he,hb,?_,?_⟩,s,hs,hA⟩
  · exact fun t ht => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hi t ht)
  intro t ht
  have hn := spent_nn g (in_times he ht) 4 3
  have hl := spent_nn g (in_times he ht) 5 6
  have hh : Real.sqrt (spent g 5 6 t) ≤ A^4 := (le_add_of_nonneg_left hn).trans (hi t ht)
  exact (Real.sqrt_le_iff.mp hh).2.trans_eq (by ring)

def Closes (g : Sym2Field4) (R : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ ⦃T' A⦄, Capacity g R T' A → ∀ t ∈ Icc (-R) T',
    Real.sqrt A * spent g 5 6 t ≤ K*A^8

def Uniform (g : Sym2Field4) (R M : ℝ) : Prop :=
  1 ≤ M ∧ ∀ T' ∈ times R, Capacity g R T' M

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
