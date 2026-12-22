module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UnitInterval

/-!
# The logarithmic Hamiltonian resolvent as an interval homeomorphism

The functions r(λ)=(1−log λ)⁻¹ and g(r)=exp(1−r⁻¹) are inverse on the strictly
positive half of the unit interval and send zero to zero. Their order equivalence
supplies continuity at the singular endpoint without extending an unbounded
logarithm as a bounded observable.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

open Set

/-- Resolvent coordinate, including its continuous extension to the transfer zero. -/
def energyResolventVal (t : unitInterval) : ℝ :=
  if (t:ℝ) = 0 then 0 else (1-Real.log (t:ℝ))⁻¹

/-- Inverse transfer coordinate, including its continuous extension to zero. -/
def heatFromResolventVal (s : unitInterval) : ℝ :=
  if (s:ℝ) = 0 then 0 else Real.exp (1-(s:ℝ)⁻¹)

private theorem denom_one_le (t : unitInterval) : 1 ≤ 1-Real.log (t:ℝ) := by
  linarith [Real.log_nonpos t.property.1 t.property.2]

private theorem denom_pos (t : unitInterval) : 0 < 1-Real.log (t:ℝ) :=
  lt_of_lt_of_le zero_lt_one (denom_one_le t)

def resolventPoint (t : unitInterval) : unitInterval :=
  ⟨energyResolventVal t, by
    by_cases h : (t:ℝ) = 0
    · simp [energyResolventVal, h]
    · simp only [energyResolventVal, ite_eq_right h, Set.mem_Icc]
      exact ⟨inv_nonneg.mpr (denom_pos t).le, inv_le_one_of_one_le₀ (denom_one_le t)⟩⟩

def heatPoint (s : unitInterval) : unitInterval :=
  ⟨heatFromResolventVal s, by
    by_cases h : (s:ℝ) = 0
    · simp [heatFromResolventVal, h]
    · have hs : (0:ℝ)<s := lt_of_le_of_ne s.property.1 (Ne.symm h)
      simp only [heatFromResolventVal, ite_eq_right h, Set.mem_Icc]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
        have := (one_le_inv₀ hs).mpr s.property.2
        linarith)⟩⟩

theorem resolventPoint_heatPoint (s : unitInterval) : resolventPoint (heatPoint s) = s := by
  apply Subtype.ext
  by_cases h : (s:ℝ) = 0
  · simp [resolventPoint, heatPoint, energyResolventVal, heatFromResolventVal, h]
  · have hg : (heatPoint s : ℝ) ≠ 0 := by simp [heatPoint, heatFromResolventVal, h, Real.exp_ne_zero]
    change (if (heatPoint s:ℝ) = 0 then 0 else (1-Real.log (heatPoint s:ℝ))⁻¹) = _
    rw [ite_eq_right hg]
    simp [heatPoint, heatFromResolventVal, h]

theorem heatPoint_resolventPoint (t : unitInterval) : heatPoint (resolventPoint t) = t := by
  apply Subtype.ext
  by_cases h : (t:ℝ) = 0
  · simp [resolventPoint, heatPoint, energyResolventVal, heatFromResolventVal, h]
  · have hr : (resolventPoint t : ℝ) ≠ 0 := by simp [resolventPoint, energyResolventVal, h, (denom_pos t).ne']
    change (if (resolventPoint t:ℝ) = 0 then 0 else Real.exp (1-(resolventPoint t:ℝ)⁻¹)) = _
    rw [ite_eq_right hr]
    simpa [resolventPoint, energyResolventVal, h] using Real.exp_log (lt_of_le_of_ne t.property.1 (Ne.symm h))

theorem strictMono_resolventPoint : StrictMono resolventPoint := by
  intro a b hab
  have hb : (0:ℝ) < b := lt_of_le_of_lt a.property.1 hab
  change energyResolventVal a < energyResolventVal b
  by_cases ha : (a:ℝ) = 0
  · simp [energyResolventVal, ha, hb.ne', denom_pos b]
  · simp only [energyResolventVal, ite_eq_right ha, ite_eq_right hb.ne']
    apply (inv_lt_inv₀ (denom_pos a) (denom_pos b)).mpr
    have hl := Real.strictMonoOn_log (show (0:ℝ)<a from lt_of_le_of_ne a.property.1 (Ne.symm ha)) hb hab
    linarith

/-- Homeomorphism of [0,1] from the transfer to the bounded Hamiltonian resolvent coordinate. -/
def logarithmicCoordinates : unitInterval ≃ₜ unitInterval :=
  let e : unitInterval ≃o unitInterval :=
    { toEquiv := ⟨resolventPoint, heatPoint, heatPoint_resolventPoint, resolventPoint_heatPoint⟩
      map_rel_iff' := strictMono_resolventPoint.le_iff_le }
  e.toHomeomorph

@[simp] theorem logarithmicCoordinates_val (t : unitInterval) :
    ((logarithmicCoordinates t : unitInterval) : ℝ) = energyResolventVal t := rfl

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
