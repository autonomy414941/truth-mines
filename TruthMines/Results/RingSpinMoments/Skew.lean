module

public import TruthMines.Results.RingSpinMoments.RotationForm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Skew part of the spin rotation form and contraction with a null vector. -/
@[expose] public noncomputable section
open Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {E : Type*} [AddCommGroup E] [Module ℂ E]

lemma skew_sum (u z : Vec) (F : Axis → Axis → E) :
    ∑ j, ∑ k, alternating u z j k • F k j =
      -(∑ j, ∑ k, alternating u z j k • F j k) := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_smul, show alternating u z j k = -alternating u z k j from by
    unfold alternating; ring]

lemma symmetric_sum (u z : Vec) (F : Axis → Axis → E) (h : ∀ j k, F j k = F k j) :
    ∑ j, ∑ k, alternating u z j k • F j k = 0 := by
  have e := skew_sum u z F
  have he : ∑ j, ∑ k, alternating u z j k • F k j =
      ∑ j, ∑ k, alternating u z j k • F j k := by
    iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
    rw [h]
  rw [he] at e
  have he := congrArg (fun v : E => (1/2 : ℂ) • v) (eq_neg_iff_add_eq_zero.mp e)
  simpa only [smul_add,← add_smul,show (1/2 : ℂ)+1/2 = 1 by norm_num,one_smul,
    smul_zero] using he

lemma skew_half (u z : Vec) (F X Y : Axis → Axis → E)
    (hx : ∀ j k, X j k = X k j) (hy : ∀ j k, Y j k = Y k j) :
    ∑ j, ∑ k, alternating u z j k •
      ((1/2 : ℂ) • (X j k + F j k - F k j) + Y j k) =
      ∑ j, ∑ k, alternating u z j k • F j k := by
  simp_rw [smul_add,smul_sub,smul_comm (alternating _ _ _ _) (1/2 : ℂ)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.smul_sum,
    symmetric_sum u z X hx,symmetric_sum u z Y hy,skew_sum u z F,
    smul_add,smul_zero,zero_add,add_zero,smul_neg,sub_neg_eq_add]
  rw [← add_smul, show (1/2 : ℂ)+1/2 = 1 by norm_num,one_smul]

lemma null_contract {u z n : Vec} (hu : u ⬝ᵥ n = 1) (hz : n ⬝ᵥ z = 0) (j : Axis) :
    ∑ k, alternating u z j k * n k = - z j := by
  rw [dotProduct_comm] at hz
  simp only [alternating,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [show ∑ k, z k*n k = 0 from hz,show ∑ k, u k*n k = 1 from hu]
  ring

lemma projected_form {u z n m : Vec} (hf : NullFrame u z n m)
    (H L : SymmetricField) (i : Axis) :
    ∑ j, ∑ k, alternating u z j k • jet n (form H L i j k) =
      -(∑ j, z j • step (jet n (H.coeffs i j))) := by
  have hn : Null n := by simpa only [Null,dotProduct,pow_two] using hf.first.yy
  let F := fun j k => jet n (act k (H.coeffs i j))
  let X := fun j k => jet n (act i (H.coeffs k j))
  let Y := fun j k => jet n (act i (L.coeffs j k))
  have hx : ∀ j k, X j k = X k j := by intro j k; unfold X; rw [H.symm k j]
  have hy : ∀ j k, Y j k = Y k j := by intro j k; unfold Y; rw [L.symm j k]
  simp only [jet_form hn,lowerPart,Matrix.of_apply,map_smul,map_add,map_sub]
  change ∑ j, ∑ k, alternating u z j k •
    ((1/2 : ℂ) • (X j k + F j k - F k j) + Y j k) = _
  rw [skew_half u z F X Y hx hy,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [F,hn.jet_act,← mul_smul,← Finset.sum_smul,
    null_contract hf.first.xy hf.nz,neg_smul]

end Kelvin

end TruthMines.Results.RingSpinMoments
