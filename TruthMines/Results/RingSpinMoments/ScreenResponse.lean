module

public import TruthMines.Results.RingSpinMoments.Selection
public import TruthMines.Results.RingSpinMoments.ResponseJet
import Mathlib.Tactic.Ring

/-! The two-tensor column is the entire freedom left in the projected connection. -/
@[expose] public noncomputable section
open Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def pair (T : MatFn) (u v : Vec) : FieldFn :=
  ∑ i, ∑ j, (u i * v j) • T i j

def extendedPair (T : Tensor) (z : Vec) : FieldFn :=
  ∑ p, ∑ q, (embed z p * embed z q) • T p q

variable {d : ℕ} {τ : Bool} {a b : ℂ} {n z u m : Vec} {B : MatFn}

lemma first_projection (op : Correction B) (hd : op.order = 1)
    (hz : z ⬝ᵥ z = 0) : ∃ c : ℂ, extendedPair op.input z = c • pair B z z := by
  obtain ⟨c,f,hf⟩ := op.first hd
  refine ⟨c,?_⟩
  have he : extendedPair op.input z = c • pair B z z + (z ⬝ᵥ z) • f := by
    simp only [extendedPair,Fintype.sum_option,embed,zero_mul,mul_zero,zero_smul,
      Finset.sum_const_zero,zero_add,hf,smul_add,Finset.sum_add_distrib]
    simp only [pair,Finset.smul_sum,dotProduct,Finset.sum_smul]
    congr 1
    · iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
      exact smul_comm _ _ _
    · simp [smul_ite]
  rw [he,hz,zero_smul,add_zero]

lemma response_selected {L : Operator d} (hL : Isotropic L) (hf : NullFrame u z n m)
    (halt : alternating (planeOne τ a b) (planeTwo τ a b) = alternating u z)
    (T : Tensor) :
    ∃ k : ℂ, (d ≠ 1 → k = 0) ∧
      jet n (focus τ a b (along (response L T) z)) =
        k • iterStep d (jet n (extendedPair T z)) := by
  obtain ⟨k,hk,hproj⟩ := hL.selection hf
  have hn : Null n := by simpa only [Null,dotProduct,pow_two] using hf.first.yy
  refine ⟨k,hk,?_⟩
  rw [response_jet hn halt]
  simp only [hproj,extendedPair,map_sum,map_smul,Finset.smul_sum,← mul_smul]
  iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_comm _ k]

lemma correction_selected (hf : NullFrame u z n m)
    (halt : alternating (planeOne τ a b) (planeTwo τ a b) = alternating u z)
    (op : Correction B) :
    ∃ k : ℂ, jet n (focus τ a b (along op.apply z)) =
      k • step (jet n (pair B z z)) := by
  obtain ⟨k,hk,hproj⟩ := response_selected op.invariant hf halt op.input
  unfold Correction.apply
  rw [hproj]
  by_cases hd : op.order = 1
  · obtain ⟨c,hc⟩ := first_projection op hd hf.second.xx
    refine ⟨k*c,?_⟩
    rw [hd,hc,map_smul,map_smul,mul_smul]
    simp [iterStep]
  · exact ⟨0, by simp [hk hd]⟩

lemma corrections_selected (hf : NullFrame u z n m)
    (halt : alternating (planeOne τ a b) (planeTwo τ a b) = alternating u z)
    (ops : List (Correction B)) :
    ∃ k : ℂ, jet n (focus τ a b (along (corrections ops) z)) =
      k • step (jet n (pair B z z)) := by
  induction ops with
  | nil => exact ⟨0, by simp [corrections,along]⟩
  | cons op ops ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := correction_selected hf halt op
    have e : along (corrections (op :: ops)) z =
        along op.apply z + along (corrections ops) z := by
      simp [corrections,along,smul_add,Finset.sum_add_distrib]
    exact ⟨d+c,by rw [e,map_add,map_add,hc,hd,add_smul]⟩

end Kelvin

end TruthMines.Results.RingSpinMoments
