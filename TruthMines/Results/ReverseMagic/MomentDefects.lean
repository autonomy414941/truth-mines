module

public import TruthMines.Results.ReverseMagic.MomentFlow
public import TruthMines.Results.ReverseMagic.MomentIncidence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Defects of a tilted input vector

Apply the local flow equations to the normalized exponential of the
Hamiltonian on the initial vector. At the final time each conjugated
input defect annihilates the tilted vector. This permits a bound in
terms of the initial values of the probes.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Moment

open NormedSpace Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ι J : Type} [Fintype ι] [Fintype J]

theorem flow_max (H B : EndR E) (u : E) (t : ℝ) (ht : 0 ≤ t) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ s ∈ Icc 0 t, ‖flow H B s u‖ ≤ M) ∧
      ∃ z ∈ Icc 0 t, M = ‖flow H B z u‖ := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    ((flow_continuous H B).clm_apply continuous_const).norm.continuousOn
      (f := fun z => ‖flow H B z u‖)
  exact ⟨_, norm_nonneg _, fun _ h => hm h, z, hz, rfl⟩

omit [CompleteSpace E] in
theorem motion_bound (A : ι → EndR E) (B : EndR E) (S : Finset ι) (u : E)
    (M : ι → ℝ) (b z : ℝ)
    (hA : ∀ i, ‖flow (∑ j, A j) (A i) z‖ ≤ 2)
    (hB : ‖flow (∑ j, A j) B z‖ ≤ 2)
    (hm : ∀ i, ‖flow (∑ j, A j) (A i) z u‖ ≤ M i)
    (hb : ‖flow (∑ j, A j) B z u‖ ≤ b) :
    ‖bracketSum A B S z u‖ ≤ 2 * ∑ i ∈ S, (b + M i) := by
  let H := ∑ j, A j
  unfold bracketSum
  rw [sum_apply, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_add]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact ((flow H (A i) z).le_opNorm _).trans
      (mul_le_mul (hA i) hb (norm_nonneg _) (by norm_num))
  · exact ((flow H B z).le_opNorm _).trans
      (mul_le_mul hB (hm i) (norm_nonneg _) (by norm_num))

theorem motion (A : ι → EndR E) (B : EndR E) (S : Finset ι) (u : E)
    (hc : ∀ i ∉ S, Commute (A i) B)
    (M : ι → ℝ) (b t : ℝ)
    (hA : ∀ z ∈ Icc 0 t, ∀ i, ‖flow (∑ j, A j) (A i) z‖ ≤ 2)
    (hB : ∀ z ∈ Icc 0 t, ‖flow (∑ j, A j) B z‖ ≤ 2)
    (hm : ∀ i, ∀ z ∈ Icc 0 t, ‖flow (∑ j, A j) (A i) z u‖ ≤ M i)
    (hb : ∀ z ∈ Icc 0 t, ‖flow (∑ j, A j) B z u‖ ≤ b)
    (x y : ℝ) (hx : x ∈ Icc 0 t) (hy : y ∈ Icc 0 t) :
    ‖flow (∑ j, A j) B y u‖ ≤ ‖flow (∑ j, A j) B x u‖ +
      2 * t * ∑ i ∈ S, (b + M i) := by
  let H := ∑ j, A j
  have hderiv (z : ℝ) : HasDerivAt (fun w => flow H B w u) (bracketSum A B S z u) z := by
    simpa only [map_zero, add_zero] using
      (local_deriv A B S hc z).clm_apply (hasDerivAt_const z u)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hderiv z).hasDerivWithinAt)
    (fun z hz => motion_bound A B S u M b z (hA z hz) (hB z hz)
      (fun i => hm i z hz) (hb z hz)) (convex_Icc 0 t) hx hy
  have ht : ‖y - x‖ ≤ t := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hnon : 0 ≤ 2 * ∑ i ∈ S, (b + M i) := le_trans (norm_nonneg _)
    (motion_bound A B S u M b x (hA x hx) (hB x hx) (fun i => hm i x hx) (hb x hx))
  linarith only [h, mul_le_mul_of_nonneg_left ht hnon,
    norm_le_norm_sub_add (flow H B y u) (flow H B x u)]

theorem defect_bound [DecidableEq ι] (A : ι → EndR E) (Q : J → EndR E)
    (N : ι → Finset ι) (S : J → Finset ι) (u : E) (d r k t : ℝ)
    (ha : ∀ i, ‖A i‖ ≤ 1) (hq : ∀ j, ‖Q j‖ ≤ 1)
    (hc : ∀ i, ∀ j ∉ N i, Commute (A j) (A i))
    (hsymm : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (hs : ∀ j, ∀ i ∉ S j, Commute (A i) (Q j))
    (hd : ∀ i, ((N i).card : ℝ) ≤ d)
    (hi : ∀ j, ((S j).card : ℝ) ≤ r)
    (hk : ∀ i, ((Finset.univ.filter fun j => i ∈ S j).card : ℝ) ≤ k)
    (hr : 0 ≤ r) (hkp : 0 ≤ k)
    (ht : 0 ≤ t) (hdt : d*t ≤ 1/100) (hrt : r*t ≤ 1/100)
    (hu : ∀ j, flow (∑ i, A i) (Q j) t u = 0) :
    (∑ j, ‖Q j u‖^2) ≤ 64 * t^2 * r * k * ∑ i, ‖A i u‖^2 := by
  let H := ∑ i, A i
  have h0 : (0:ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht
  have ht' : t ∈ Icc 0 t := right_mem_Icc.mpr ht
  have hA := bound_family A N hc ha t fun i =>
    (mul_le_mul_of_nonneg_right (hd i) ht).trans hdt
  have hQ (j : J) := bound_test A (Q j) (S j) (hs j) (hq j) t
    ((mul_le_mul_of_nonneg_right (hi j) ht).trans hrt) hA
  choose M hmp hM hMe using fun i => flow_max H (A i) u t ht
  choose R hrp hR hRe using fun j => flow_max H (Q j) u t ht
  have hm : (∑ i, M i ^ 2) ≤ 4 * ∑ i, ‖A i u‖ ^ 2 := by
    apply probe_envelope N M (fun i => ‖A i u‖) d t ht hdt hd hsymm hmp
    intro i
    obtain ⟨z,hz,he⟩ := hMe i
    have hm := motion A (A i) (N i) u (hc i) M (M i) t hA
      (fun x hx => hA x hx i) hM (hM i) 0 z h0 hz
    rw [flow_zero] at hm
    exact (le_of_eq he).trans hm
  have hq' : (∑ j, R j ^ 2) ≤ 16 * t^2 * r * k * ∑ i, M i ^ 2 := by
    apply input_envelope S M R r k t ht hr hrt hi hk hrp
    intro j
    obtain ⟨z,hz,he⟩ := hRe j
    have hq' := motion A (Q j) (S j) u (hs j) M (R j) t hA
      (hQ j) hM (hR j) t z ht' hz
    rw [hu j, norm_zero, zero_add] at hq'
    exact (le_of_eq he).trans hq'
  have hinit : (∑ j, ‖Q j u‖ ^ 2) ≤ ∑ j, R j ^ 2 := by
    refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa only [flow_zero] using hR j 0 h0
  linarith only [hinit, hq', mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 16 * t^2 * r * k by positivity)]

end TruthMines.Results.ReverseMagic.Moment
