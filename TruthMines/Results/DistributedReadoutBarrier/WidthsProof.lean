module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.LargeWeights
public import TruthMines.Results.DistributedReadoutBarrier.Assembly
public import TruthMines.Results.DistributedReadoutBarrier.ScaleWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure of separation at two arbitrary fixed thresholds

An exceptional width may contribute the full unit cost. All other
components either admit the same zero-record witness or have the same
raw program up to unitary equivalence and small distortion.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

variable {r m : ℕ} {τ μ : Fin r → ℝ} {ε ρ : ℝ}

private def costAt (d : ℕ) (t u ε ρ : ℝ) : ℝ :=
  24*ε + if ε < (d+1 : ℝ) * t * ρ^2 ∧ ε^2 * ρ^2 < u then 1 else 0

private theorem total_cost (hr : 0 < r) (hp : 0 < ρ) (hs : separated d τ μ ε) :
    (r : ℝ)⁻¹ * (∑ i, costAt d (τ i) (μ i) ε ρ) ≤ 24*ε + (r : ℝ)⁻¹ := by
  let bad (i : Fin r) := ε < (d+1 : ℝ) * τ i * ρ^2 ∧ ε^2 * ρ^2 < μ i
  have he := hs.1
  have hno (i j : Fin r) (hij : i < j) (hi : bad i) (hj : bad j) : False := by
    have h1 := mul_lt_mul_of_pos_left hi.2 he
    have h2 := mul_lt_mul_of_pos_right hj.1
      (show 0 < μ i from lt_trans (by positivity) hi.2)
    have h3 := mul_le_mul_of_nonneg_right (hs.2.2.2 i j hij) (sq_nonneg ρ)
    linarith
  have hcard : (univ.filter bad).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with hl | hh | hl
    · exact (hno i j hl h1 h2).elim
    · exact hh
    · exact (hno j i hl h2 h1).elim
  have hcost : (∑ i, if bad i then (1:ℝ) else 0) ≤ 1 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hn : 0 < (r : ℝ) := by exact_mod_cast hr
  show (r : ℝ)⁻¹ * (∑ i, (24*ε + if bad i then (1:ℝ) else 0)) ≤ _
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
    inv_mul_cancel_left₀ hn.ne']
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) hcost) _

private theorem width_choice {A : Instance n}
    {W : Network n b d c q} {N Y : Fin m → Dressed (Space b d c q)}
    (hW : W.realizes A) (hz : W.noise = 0)
    (hs : ∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ u ∈ s, A.bit x u = 0)
    {a x : ℝ} (hp : 0 < ρ) (he : 0 < ε) (he' : 6*ε ≤ 1)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ ε^2)
    (hm : rawMatch N Y) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hk : ∀ i, (N i).valid ρ x ∧ (Y i).valid ρ x ∧ W.scaleTest (N i).phys ρ a)
    (v : Vec b d c q) (hv : vectorNormSq v = 1) :
    ∃ u : Vec b d c q, vectorNormSq u = 1 ∧ energy (physical N w) u ≤
      energy (physical Y w) v + costAt d a x ε ρ := by
  by_cases high : x ≤ ε^2 * ρ^2
  · obtain ⟨u,hu,h⟩ := matched_component hm (fun i => (hk i).1) (fun i => (hk i).2.1)
      hp hx hx' high he he' w hw ht v hv
    exact ⟨u,hu,h.trans (by simp [costAt, not_lt.mpr high])⟩
  have hy : 0 ≤ energy (physical Y w) v := by
    rw [physical, energy_weighted]
    apply sum_nonneg
    intro i _
    have h := (hk i).2.1
    exact mul_nonneg (hw i) ((projection_effect h.2.2.1 h.2.2.2.1).2 v).1
  have hbound (l : ℝ) (h : ∀ i, energy (N i).phys W.candidate ≤ l) :
      energy (physical N w) W.candidate ≤ l := by
    rw [physical, energy_weighted]
    apply le_trans (b := ∑ i, w i * l)
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    · rw [← sum_mul, ht, one_mul]
  refine ⟨W.candidate,unit_candidate hW,?_⟩
  unfold costAt
  split
  · apply le_trans (hbound 1 fun i => (((hk i).2.2.1.2 _).2.trans_eq (unit_candidate hW)))
    linarith
  · next h =>
    have hsmall : (d+1 : ℝ) * a * ρ^2 ≤ ε :=
      le_of_not_gt (fun hl => h ⟨hl,lt_of_not_ge high⟩)
    apply le_trans (hbound _ fun i => scale_witness hW hz hs ha (hk i).2.2)
    linarith

public theorem widths_verified : Claim.width_barrier := by
  intro n hn
  obtain ⟨A,hsp,hA,hs,_⟩ := verified n hn
  refine ⟨A,hsp,hA,hs,?_⟩
  intro b d c q r m hr W N Y w τ μ ε ρ hsep hp hall ψ hψ
  have localStep (i : Fin r) (v : Vec b d c q) (hv : vectorNormSq v = 1) :=
    width_choice (hall i).1 (hall i).2.1 hs hp hsep.1 hsep.2.1
      (hsep.2.2.1 i).1 (hsep.2.2.1 i).2.1 (hsep.2.2.1 i).2.2
      (hall i).2.2.1 (w i) (hall i).2.2.2.1 (hall i).2.2.2.2.1 (hall i).2.2.2.2.2 v hv
  obtain ⟨φ,hφ,h⟩ := assemble_comparison hr (fun i => physical (N i) (w i))
    (fun i => physical (Y i) (w i)) (fun i => costAt d (τ i) (μ i) ε ρ) localStep ψ hψ
  refine ⟨φ,hφ,h.trans ?_⟩
  rw [add_assoc]
  exact add_le_add_right (total_cost hr hp hsep) _

end
end TruthMines.Results.DistributedReadoutBarrier
