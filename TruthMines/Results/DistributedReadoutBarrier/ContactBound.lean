module
public import TruthMines.Results.DistributedReadoutBarrier.WordMass
public import TruthMines.Results.DistributedReadoutBarrier.Completeness
public import TruthMines.Results.DistributedReadoutBarrier.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the pass probability bound on the kernel to a sharp lower
bound for the sum of a physical propagation term and an output term. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G : Op α} {s k m : ℕ} {ε : ℝ}
  {D : Contact α}


private theorem pointwise (he : 0 < ε) (v u : ℂ) (p : Prop) [Decidable p] :
    ε^2 * ‖u‖^2 - (if p then ‖u‖^2 else 0) ≤
    ε*(1+ε)*(‖v-u‖^2 + (if p then 0 else ‖v‖^2) - (1-ε)*‖v‖^2) := by
  have h : (‖v‖ - ‖u‖)^2 ≤ ‖v-u‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le v u) _
  apply le_trans (b := ε*(1+ε)*((‖v‖-‖u‖)^2 + (if p then 0 else ‖v‖^2) - (1-ε)*‖v‖^2)) _
    (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add_left h _) le_rfl) (by positivity))
  split
  · nlinarith only [mul_nonneg (show (0:ℝ) ≤ 1+ε by positivity) (sq_nonneg (ε*‖v‖ - ‖u‖))]
  · nlinarith only [mul_nonneg he.le (sq_nonneg ((1+ε)*‖v‖ - ‖u‖))]

public theorem output_energy (D : Contact α) (v : α → ℂ) :
    energy D.output v = ∑ x, if D.word x ∈ D.pass then 0 else ‖v x‖^2 := by
  classical
  unfold energy overlap dotProduct Contact.output
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [Matrix.mulVec_diagonal, Pi.star_apply]
  split
  · simp
  · rw [one_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

public theorem contact_from_kernel (he : 0 < ε) (hD : D.prop.IsHermitian)
    (hp : D.prop * D.prop = D.prop)
    (cover : ∀ u, D.prop *ᵥ u = 0 → goodMass D u ≤ ε^2 * vectorNormSq u) (v : α → ℂ) :
    (1-ε) * vectorNormSq v ≤ energy D.prop v + energy D.output v := by
  let u := v - D.prop *ᵥ v
  have hz : D.prop *ᵥ u = 0 := by
    unfold u
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hp, sub_self]
  have hn := sub_nonneg.mpr (cover u hz)
  have hl : 0 ≤ ε*(1+ε)*(vectorNormSq (v-u) + energy D.output v -
      (1-ε)*vectorNormSq v) := by
    apply hn.trans
    rw [output_energy]
    unfold goodMass vectorNormSq
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    rw [Pi.sub_apply]
    exact pointwise he (v i) (u i) (D.word i ∈ D.pass)
  have eq : v - u = D.prop *ᵥ v := sub_sub_cancel _ _
  rw [eq, ← (energy_proj hD hp v).1] at hl
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hl (by positivity))

public theorem contact_bound (he : 0 < ε) (hD : D.valid) (hs : D.small ε) (v : α → ℂ) :
    (1-ε) * vectorNormSq v ≤ energy D.prop v + energy D.output v :=
  contact_from_kernel he hD.1 hD.2.1 (fun _ hv => kernel_pass hD hs hv) v

public theorem output_pair_energy (D : Contact α) (v : α → ℂ) :
    energy (D.prop + D.output) v = energy D.prop v + energy D.output v := by
  unfold energy overlap
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

end
end TruthMines.Results.DistributedReadoutBarrier
