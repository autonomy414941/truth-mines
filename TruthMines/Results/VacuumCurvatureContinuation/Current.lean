module

public import TruthMines.Results.VacuumCurvatureContinuation.Context
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ranked vacuum current for a corrected observer -/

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
namespace Energy

def normAt (g : Tensor) (u : V → Col) (j : ℕ) (p : V) :=
  genObserverNorm4 g p (u p) (iteratedCovRiemannGen4 g j p)

def current (g : Tensor) (u : V → Col) (j : ℕ) (i : Idx) (p : V) :=
  density g p * rankedCurvCurrent4 g u j p i

def adjust (j : ℕ) := (8:ℝ)^(j+4)

def ratio (Λ : ℝ) (j : ℕ) := Λ^2 * ((2*Λ) * ((2*4) * (4 * adjust j ^ 2)))

theorem adjust_pos (j : ℕ) : 0 < adjust j := by unfold adjust; positivity
theorem ratio_pos {Λ : ℝ} (hl : 0 < Λ) (j : ℕ) : 0 < ratio Λ j := by
  have hh := adjust_pos j
  unfold ratio
  positivity

variable {g : Tensor} {E : Tetrad} {u : V → Col} {R Λ z : ℝ} {p : V}

theorem norm_nn (g : Tensor) (u : V → Col) (j : ℕ) (p : V) : 0 ≤ normAt g u j p :=
  Real.sqrt_nonneg _

theorem compare_norm (h : Data g E R Λ) (hp : p ∈ cone R) (f : Fit g E p u z) (j : ℕ) :
    Comparable (adjust j) (normAt g u j p) (amplitude g E j p) := by
  have hb := f.tilt
  have hc : -Frame.inner g p (E p 0) (u p) ∈ Ioc 0 4 := by rw [h.symm hp];exact hb
  have he {x : ℝ} (hx : x ∈ Ioc 0 (4:ℝ)) : (2*x)^(j+4) ≤ adjust j :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hx.1.le) (by linarith [hx.2] : 2*x ≤ 8) _
  refine ⟨adjust_pos j,norm_nn _ _ _ _,amp_nn _ _ _ _,?_,?_⟩
  · exact (two_observer_genObserverNormSq4_le h.reg.vacuum.lorentzian (h.sub hp)
      f.unit (h.unit hp) hb.1 (iteratedCovRiemannGen4 g j p)).2.trans
      (mul_le_mul_of_nonneg_right (he hb) (amp_nn _ _ _ _))
  · exact (two_observer_genObserverNormSq4_le h.reg.vacuum.lorentzian (h.sub hp)
      (h.unit hp) f.unit hc.1 (iteratedCovRiemannGen4 g j p)).2.trans
      (mul_le_mul_of_nonneg_right (he hc) (norm_nn _ _ _ _))

theorem Comparable.squared {c x y : ℝ} (h : Comparable c x y) :
    Comparable (c^2) (x^2) (y^2) := by
  refine ⟨sq_pos_of_pos h.pos,sq_nonneg _,sq_nonneg _,?_,?_⟩
  · rw [← mul_pow]; exact pow_le_pow_left₀ h.left h.forward 2
  rw [← mul_pow]; exact pow_le_pow_left₀ h.right h.back 2

theorem unit_flux (h : Data g E R Λ) (hp : p ∈ cone R) (f : Fit g E p u z) (j : ℕ) :
    Comparable 4 (flux g p (rankedCurvCurrent4 g u j p) (u p)) (normAt g u j p ^ 2) := by
  have hl := h.reg.vacuum.lorentzian
  have he : flux g p (rankedCurvCurrent4 g u j p) (u p) = (1/4) * normAt g u j p ^ 2 := by
    rw [normAt,genObserverNorm4_sq hl (h.sub hp) f.unit]
    exact (rankedCurvCurrent4_energy_and_causal hl (h.sub hp) (u := u) f.unit j).2
  rw [he]
  exact comparable_mul (by norm_num) (by norm_num) (sq_nonneg _)

theorem Context.flux_bound (h : Context g E R Λ) (hp : p ∈ cone R) (f : Fit g E p u z) (j : ℕ) :
    IsFutureCausalRel4 g p (admObserverVec4 g p) (rankedCurvCurrent4 g u j p) ∧
    Comparable (ratio Λ j) (current g u j 0 p) (amplitude g E j p ^ 2) := by
  have hl := h.reg.vacuum.lorentzian
  have hj := (rankedCurvCurrent4_energy_and_causal hl (h.sub hp) (u := u) f.unit j).1
  obtain ⟨hr,hi⟩ := change_flux hl (h.sub hp) f.unit (h.toData.unit hp) f.tilt hj
  have hb : flux g p (E p 0) (admObserverVec4 g p) ∈ Ioc 0 Λ :=
    ⟨zero_lt_one.trans_le (h.frame.boost p hp).1,(h.frame.boost p hp).2⟩
  obtain ⟨ht,he⟩ := change_flux hl (h.sub hp) (h.toData.unit hp) (h.normal_unit p hp) hb hr
  refine ⟨ht,?_⟩
  rw [current,h.time p hp]
  exact (comparable_mul (sq_pos_of_pos h.toData.positive) (h.mass_le p hp) he.left).trans
    (he.trans (hi.trans ((unit_flux h.toData hp f j).trans (compare_norm h.toData hp f j).squared)))

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
