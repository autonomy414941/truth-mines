module

public import TruthMines.Results.VacuumCurvatureContinuation.Bridge
public import TruthMines.Results.VacuumShrinkingEndContinuation.ModelChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Kasner window in the statement coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.Results.VacuumCumulativeContinuation
namespace Kasner

abbrev scale := kasnerWindowScale4
abbrev gK := diagonalTimeMetric4 scale

theorem positive (a : Idx) (s : ℝ) : 0 < scale a s := by
  unfold scale kasnerWindowScale4
  split_ifs <;> positivity

theorem diff (a : Idx) : ContDiff ℝ ∞ (scale a) := by
  unfold scale
  change ContDiff ℝ ∞ (fun t => kasnerWindowScale4 a t)
  unfold kasnerWindowScale4
  split_ifs <;> fun_prop

theorem time_deriv {f : ℝ → ℝ} {d : ℝ} (p : V) (h : HasDerivAt f d (p 0)) (i : Idx) :
    dx i (fun q => f (q 0)) p = if i = 0 then d else 0 := by
  change fderiv ℝ (f ∘ coordCLM4 0) p (basisE4 i) = _
  rw [(h.hasFDerivAt.comp p (coordCLM4 0).hasFDerivAt).fderiv]
  simp [coordCLM4,basisE4,eq_comm]

theorem clock (p : V) : kasnerWindowMap4 p 0 = 1/2+1/30*p 0 := by
  simp [kasnerWindowMap4,basisE4]
  ring

theorem jac (p : V) (i a : Idx) :
    pderivE4 i (fun q => kasnerWindowMap4 q a) p =
      if a = i then (if a = 0 then (1/30:ℝ) else 1) else 0 := by
  by_cases ha : a = 0
  · subst a
    rw [funext clock]
    have h := ((hasDerivAt_id' (p 0)).const_mul (1/30:ℝ)).const_add (1/2:ℝ)
    simpa [eq_comm] using! time_deriv p h i
  have h : (fun q => kasnerWindowMap4 q a) = (fun q : V => q a) := by
    funext q
    simp [kasnerWindowMap4,basisE4,ha]
  rw [h,pderivE4_coord_self,ite_eq_right ha]

theorem metric : form (present kasnerDevelopment4) kasnerWindowMap4 = gK := by
  change kasnerDevelopment4.pullbackMetric kasnerWindowMap4 = _
  funext q
  have he : Classical.choose (kasnerDevelopment4.atlas.covers (kasnerWindowMap4 q)) =
      OpenPartialHomeomorph.refl V :=
    Set.mem_singleton_iff.mp (Classical.choose_spec
      (singleChartAtlas4.covers (kasnerWindowMap4 q))).1
  ext i j
  dsimp only [VacuumDevelopment4.pullbackMetric,pullbackMetricAtlas4,Matrix.of_apply]
  rw [he]
  change ∑ a : Idx, ∑ b : Idx, kasnerLogMetric4 (kasnerWindowMap4 q) a b *
    pderivE4 i (fun p => kasnerWindowMap4 p a) q *
    pderivE4 j (fun p => kasnerWindowMap4 p b) q = gK q i j
  simp only [jac,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
    ite_mul,zero_mul]
  by_cases hij : i = j
  · subst j
    simp only [kasnerLogMetric4,gK,diagonalTimeMetric4,Matrix.diagonal_apply_eq,
      clock,scale,kasnerWindowScale4,kasnerScale4]
    by_cases hi : i = 0
    · subst i
      norm_num
      ring
    simp [hi]
  simp [gK,kasnerLogMetric4,diagonalTimeMetric4,Matrix.diagonal_apply_ne _ hij]

end Kasner

end TruthMines.Results.VacuumCurvatureContinuation
