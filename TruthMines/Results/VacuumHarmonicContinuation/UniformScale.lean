module

public import TruthMines.Results.VacuumHarmonicContinuation.Saturation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformity from a square root gain in the fifth-jet energy -/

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

theorem cap_scalar {F K P Q : ℝ} (ha : 1 ≤ A) (hf : 0 ≤ F)
    (hm : A^4 ≤ P*A^2 + Q*Real.sqrt F) (hu : Real.sqrt A * F ≤ K*A^8) :
    A ≤ max (2*P) (((2*Q)^2*K)^2) := by
  have hp := zero_lt_one.trans_le ha
  rcases le_total (A^4) (2*P*A^2) with hh|hh
  · apply le_max_of_le_left
    refine (le_self_pow₀ ha (show (2:ℕ) ≠ 0 by decide)).trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < A^2 by positivity)
    exact (show A^2*A^2 = A^4 by ring).trans_le hh
  apply le_max_of_le_right
  have hh' : A^4 ≤ 2*Q*Real.sqrt F := by linarith only [hh,hm]
  have he := pow_le_pow_left₀ (show 0 ≤ A^4 by positivity) hh' 2
  rw [mul_pow,Real.sq_sqrt hf] at he
  have hd : Real.sqrt A ≤ (2*Q)^2*K := by
    apply le_of_mul_le_mul_right _ (show 0 < A^8 by positivity)
    linarith only [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg A),
      mul_le_mul_of_nonneg_left hu (sq_nonneg (2*Q))]
  exact (Real.sqrt_le_iff.mp hd).2

theorem Capacity.increase (ha : Capacity g R T' A) (hk : A ≤ k) :
    Capacity g R T' k :=
  ⟨ha.term,ha.large.trans hk,
    fun t ht => (ha.fourth t ht).trans (pow_le_pow_left₀ ha.pos.le hk 4),
    fun t ht => (ha.fifth t ht).trans (pow_le_pow_left₀ ha.pos.le hk 8)⟩

theorem Data.uniform_scale (b : Data g U R Λ f) (hc : Closes g R) :
    ∃ M, Uniform g R M := by
  obtain ⟨C,h⟩ := b.bounds
  obtain ⟨K,_,hK⟩ := hc
  let P := (2+R)^4 + Λ^6 * middleK Λ C * C
  let Q := 1 + Λ^6 * middleL Λ * C
  refine ⟨max 1 (max (2*P) (((2*Q)^2*K)^2)),le_max_left _ _,?_⟩
  intro T' he
  obtain ⟨A,ha,t,ht,heq⟩ := b.realize he
  apply ha.increase
  apply le_max_of_le_right
  refine cap_scalar ha.unit (spent_nn g (in_times he ht) 5 6)
    ?_ (hK ha t ht)
  have hm := h.middle_energy b.toPatch ha ht
  have hn := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) ha.unit)
    (show 0 ≤ (2+R)^4 by positivity)
  unfold scaleCost at heq
  unfold P Q
  linarith only [hm,hn,heq]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
