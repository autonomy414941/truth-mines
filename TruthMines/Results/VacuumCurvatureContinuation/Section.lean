module

public import TruthMines.Results.VacuumCurvatureContinuation.Along
public import TruthMines.Results.VacuumCurvatureContinuation.Sobolev
public import TruthMines.Results.VacuumCumulativeContinuation.FourthNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling spatial differences without a boundary extension -/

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
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

def gradient (g : Tensor) (E : Tetrad) (Λ : ℝ) (j : ℕ) (t : ℝ) (x : Space) :=
  4*kato Λ j*(-t) * (profile (amplitude g E (j+1)) t x +
    profile (connection g E) t x * profile (amplitude g E j) t x)

variable {g : Tensor} {E : Tetrad} {R Λ t : ℝ}

theorem gradient_cont (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ) :
    ContinuousOn (gradient g E Λ j t) ball :=
  ((profile_cont (h.amp_cont (j+1)) ht).add
    ((profile_cont (connection_cont h) ht).mul (profile_cont (h.amp_cont j) ht))).const_mul _

theorem coeff_nn (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ) :
    0 ≤ 4*kato Λ j*(-t) :=
  mul_nonneg (mul_pos (by norm_num) (kato_pos h.positive _)).le (neg_pos.mpr ht.2).le

theorem gradient_nn (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ) (x : Space) :
    0 ≤ gradient g E Λ j t x := by
  unfold gradient profile
  exact mul_nonneg (coeff_nn h ht _) (add_nonneg (amp_nn _ _ _ _)
    (mul_nonneg (connection_nn _ _ _) (amp_nn _ _ _ _)))

theorem compared (h : Data g E R Λ) (ht : t ∈ Time.span R) (j : ℕ) :
    comparison (profile (amplitude g E j) t) (gradient g E Λ j t) := by
  intro x hx b hb
  let q (s : ℝ) := location t (mix s x b)
  let v := base b (location t x) - location t x
  let G (s : ℝ) := gradient g E Λ j t (mix s x b)
  have hm : MapsTo q (Icc 0 1) (cone R) :=
    fun _ hs => scaled_mem ht (mix_ball hx hb hs)
  have hd (s : ℝ) : HasDerivAt q v s := segment s
  have hc : Continuous q := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hg : ContinuousOn G (Icc 0 1) :=
    (gradient_cont h ht j).comp (f := fun s => mix s x b) (by unfold Average.mix;fun_prop)
      (fun _ hs => mix_ball hx hb hs)
  have he (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) :
      kato Λ j * ‖v‖ * (amplitude g E (j+1) (q s) + connection g E (q s) * amplitude g E j (q s)) ≤
      1 * (G s + 0 * amplitude g E j (q s)) := by
    rw [zero_mul,add_zero,one_mul]
    have hv : ‖v‖ ≤ 4*(-t) := by unfold v;rw [norm_sub_rev];exact distance_bound hx hb ht.2
    have hh := (mul_le_mul_of_nonneg_left hv (kato_pos h.positive j).le).trans_eq
      (by ring : kato Λ j * (4*(-t)) = 4 * kato Λ j * (-t))
    exact mul_le_mul_of_nonneg_right hh (add_nonneg (amp_nn _ _ _ _)
      (mul_nonneg (connection_nn _ _ _) (amp_nn _ _ _ _)))
  have hs := along h j zero_le_one zero_le_one hc.continuousOn (fun s _ => hd s) hm hg
    (continuousOn_const (c := (0:ℝ))) (fun s _ => ⟨gradient_nn h ht j _,le_rfl⟩) he
  have hv := hs.once (B := 1) (fun _ _ => by simp [rayFactor])
  simpa only [q,Average.mix,profile,sub_zero,one_smul,zero_smul,add_zero,sub_self,zero_add,one_mul,G] using hv

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
