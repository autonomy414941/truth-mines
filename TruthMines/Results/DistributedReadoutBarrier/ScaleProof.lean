module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.ScaleWitness
public import TruthMines.Results.DistributedReadoutBarrier.Completeness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-scale tradeoff

For bounded (alphabet size) × (occupied fraction) × (open-chart ratio)
no common injection schedule can give vanishing completeness energy and
constant spectral soundness on these two families.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}


private theorem eliminate_scale {e ρ μ a y : ℝ} (he : 0 ≤ e) (hu : e ≤ 1)
    (hr : 0 < ρ) (hm : 0 ≤ μ)
    (hN : e ≤ a * ρ^2) (hY : (ρ^2 / (ρ^2 + μ))^2 ≤ 36 * y) :
    e^2 ≤ 36 * (1+a*μ)^2 * y := by
  have h : e ≤ (1+a*μ) * (ρ^2 / (ρ^2 + μ)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg ρ), mul_le_mul_of_nonneg_right hN hm]
  apply le_trans (pow_le_pow_left₀ he h 2)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hY (sq_nonneg _)).trans_eq (by ring)

public theorem scales_verified : Claim.all_scales_barrier := by
  intro n hn
  obtain ⟨A,hsp,hr,hs,h⟩ := verified n hn
  refine ⟨A,hsp,hr,hs,?_⟩
  intro b d c q W hW hz
  have hunit := (h b d c q W hW).1
  refine ⟨hunit,?_⟩
  intro m H w ρ τ hp ht hw hsum hH
  let e := energy (∑ i, (w i : ℂ) • H i) W.candidate
  have hconv (k : ℝ) (h : ∀ i, energy (H i) W.candidate ≤ k) : e ≤ k := by
    unfold e
    rw [energy_weighted]
    calc
      _ ≤ ∑ i, w i * k := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
      _ = _ := by rw [← sum_mul, hsum, one_mul]
  have hn' : 0 ≤ e := by
    unfold e
    rw [energy_weighted]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (((hH i).1.2 _).1)
  have he : e ≤ 1 := hconv 1 (fun i => ((hH i).1.2 _).2.trans_eq hunit)
  have hN : e ≤ 3 * (d+1 : ℝ) * τ * ρ^2 :=
    hconv _ (fun i => scale_witness hW hz hs ht (hH i))
  refine ⟨hN,?_⟩
  intro μ hm hu l t Y p hy hys hY v hv
  exact eliminate_scale hn' he hp hm hN
    (weighted_cost_bound Y p hy hys hY hp hm hu v hv)

end
end TruthMines.Results.DistributedReadoutBarrier
