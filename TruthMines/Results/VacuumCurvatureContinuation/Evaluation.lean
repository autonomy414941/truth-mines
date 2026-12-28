module

public import TruthMines.Results.VacuumCurvatureContinuation.Amplitude
public import TruthMines.Results.VacuumCurvatureContinuation.Lengths
public import TruthMines.Results.VacuumCurvatureContinuation.Array
public import TruthMines.Results.VacuumCurvatureContinuation.Covariance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Curvature entries and the observer norm -/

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
namespace Frame

def take {r : ℕ} (x : Col) (T : GenTensorVal4 (r+1)) : GenTensorVal4 r :=
  fun J => ∑ i, x i * T (Fin.cons i J)

def entry (g : Tensor) (E : Tetrad) (p : V) (μ ν a b : Idx) : GenTensorVal4 0 :=
  take (e ν) (take (e μ) (take (E p b) (take (E p a) (riemannGen4 g p))))

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem take_e {r : ℕ} (T : GenTensorVal4 (r+1)) (μ : Idx) (J : Fin r → Idx) :
    take (e μ) T J = T (Fin.cons μ J) := by simp [take]

theorem unfold_entry (g : Tensor) (E : Tetrad) (p : V) (μ ν a b : Idx) :
    entry g E p μ ν a b Fin.elim0 =
    ∑ j, E p b j * ∑ i, E p a i * ∑ k, g p i k * curvature g p k j μ ν := by
  rw [entry,take_e,take_e]
  rfl

theorem Data.entry_id (h : Data g E R Λ) (hp : p ∈ cone R) (μ ν a b : Idx) :
    field (gauge g E) p (d μ) (d ν) (e b) a = sgn a * entry g E p μ ν a b Fin.elim0 := by
  rw [← h.inverse hp (field _ _ _ _ _),h.covariance hp,legs_e,project_apply,
    h.lower_field hp,unfold_entry]

theorem Data.take_bound (h : Data g E R Λ) (hp : p ∈ cone R) {x : Col}
    (hx : lengthSq g E p x ≤ (scale Λ)^2) {r : ℕ} (T : GenTensorVal4 (r+1)) :
    genObserverNorm4 g p (E p 0) (take x T) ≤ scale Λ * genObserverNorm4 g p (E p 0) T := by
  have hl := h.reg.vacuum.lorentzian
  have hu := h.unit hp
  apply le_of_sq_le_sq _ (mul_nonneg (scale_pos h.positive).le (genObserverNorm4_nonneg _ _ _ _))
  rw [genObserverNorm4_sq hl (h.sub hp) hu, mul_pow,genObserverNorm4_sq hl (h.sub hp) hu]
  exact (genObserverNormSq4_contractHead_le hl (h.sub hp) hu x T).trans
    (mul_le_mul_of_nonneg_right hx (genObserverNormSq4_nonneg hl (h.sub hp) hu T))

theorem norm_scalar (g : Tensor) (p : V) (u : Col) (T : GenTensorVal4 0) :
    genObserverNorm4 g p u T = |T Fin.elim0| := by
  change Real.sqrt (T Fin.elim0 * T Fin.elim0) = _
  rw [← sq,Real.sqrt_sq_eq_abs]

theorem Data.entry_le (h : Data g E R Λ) (hp : p ∈ cone R) (μ ν a b : Idx) :
    |field (gauge g E) p (d μ) (d ν) (e b) a| ≤ (scale Λ)^4 * size g E p := by
  rw [h.entry_id hp,abs_mul,abs_sign,one_mul,← norm_scalar g p (E p 0),entry,size_eq]
  have he := (scale_pos h.positive).le
  refine (h.take_bound hp (h.length_coord hp ν) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.take_bound hp (h.length_coord hp μ) _) he).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.take_bound hp (h.leg_le hp b) _) he) he).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.take_bound hp (h.leg_le hp a) _) he) he) he).trans_eq ?_
  rw [iteratedCovRiemannGen4]
  ring

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
