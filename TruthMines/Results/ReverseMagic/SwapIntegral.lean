module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Truncating a path in a filtered algebra of operators

One Picard step increases the allowed support index by one and integrates
the previous differential defect. The same operator approximant works for
every input vector. Time runs forward here, starting at the dummy endpoint
of the exchange in SwapPath.md.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Exchange

open Set MeasureTheory

abbrev EndR (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def term (m : ℕ) (g t : ℝ) := (g * t) ^ m / (m.factorial : ℝ)

theorem term_nonneg (m : ℕ) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    0 ≤ term m g t := by
  unfold term
  positivity

@[simp] theorem term_zero (m : ℕ) (g : ℝ) : term (m + 1) g 0 = 0 := by
  simp [term]

theorem term_deriv (m : ℕ) (g t : ℝ) :
    HasDerivAt (term (m+1) g) (g * term m g t) t := by
  have hd := ((((hasDerivAt_id' t).const_mul g).pow (m+1)).div_const
    ((m+1).factorial : ℝ))
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  unfold term
  convert hd using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_in_space (S : Submodule ℝ E) (hs : IsClosed (S : Set E))
    (f : ℝ → E) (hc : Continuous f) (hm : ∀ x, f x ∈ S) (t : ℝ) :
    (∫ x in (0:ℝ)..t, f x) ∈ S := by
  let : CompleteSpace S := hs.isComplete.completeSpace_coe
  let fS : ℝ → S := fun x => ⟨f x,hm x⟩
  have hcS : Continuous fS := hc.subtype_mk hm
  change (∫ x in (0:ℝ)..t, S.subtypeL (fS x)) ∈ S
  rw [S.subtypeL.intervalIntegral_comp_comm (hcS.intervalIntegrable _ _)]
  exact Subtype.property _

theorem picard (A : ℝ → EndR E) (hA : Continuous A) (g T : ℝ) (hg : 0 ≤ g)
    (hb : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ g)
    (S : ℕ → Submodule ℝ (EndR E)) (hc : ∀ i, IsClosed (S i : Set (EndR E)))
    (hm : Monotone S) (hs : ∀ i t B, B ∈ S i → A t * B ∈ S (i+1))
    (v : EndR E) (hv : v ∈ S 0) (m : ℕ) :
    ∃ z z' : ℝ → EndR E, z 0 = v ∧ (∀ t, z t ∈ S m) ∧
      (∀ t, HasDerivAt z (z' t) t) ∧
      ∀ t ∈ Icc 0 T, ‖z' t - A t * z t‖ ≤ g * term m g t * ‖v‖ := by
  induction m with
  | zero =>
    refine ⟨fun _ => v, fun _ => 0, rfl, fun _ => hv, fun t => hasDerivAt_const t v, ?_⟩
    intro t ht
    simp only [zero_sub, norm_neg, term, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _))
  | succ m ih =>
    obtain ⟨z,z',hz0,hzm,hzd,hze⟩ := ih
    let f := fun t => A t * z t
    let w := fun t => v + ∫ x in (0:ℝ)..t, f x
    have hcz : Continuous z := continuous_iff_continuousAt.mpr fun t =>
      (hzd t).continuousAt
    have hcf : Continuous f := hA.mul hcz
    have hwd (t : ℝ) : HasDerivAt w (f t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hcf.intervalIntegrable 0 t)
        hcf.aestronglyMeasurable.stronglyMeasurableAtFilter hcf.continuousAt).const_add v
    have hw0 : w 0 = v := by simp [w]
    refine ⟨w,f,hw0,?_,hwd,?_⟩
    · intro t
      exact (S (m+1)).add_mem (hm (Nat.zero_le (m+1)) hv)
        (integral_in_space _ (hc _) f hcf (fun x => hs m x _ (hzm x)) t)
    · intro t ht
      let b := fun x => term (m+1) g x * ‖v‖
      have db (x : ℝ) : HasDerivAt b (g * term m g x * ‖v‖) x :=
        (term_deriv m g x).mul_const ‖v‖
      have dd (x : ℝ) : HasDerivAt (fun x => z x - w x) (z' x - f x) x :=
        (hzd x).sub (hwd x)
      have hwz : ‖z t - w t‖ ≤ b t := by
        refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
          (f := fun x => z x - w x) (f' := fun x => z' x - f x)
          (fun x _ => (dd x).continuousAt.continuousWithinAt)
          (fun x _ => (dd x).hasDerivWithinAt) ?_ db ?_ ht
        · simp [hz0,hw0,b]
        · exact fun x hx => hze x (Ico_subset_Icc_self hx)
      change ‖A t * z t - A t * w t‖ ≤ _
      rw [← mul_sub]
      apply (norm_mul_le _ _).trans
      rw [mul_assoc g]
      exact mul_le_mul (hb t ht) hwz (norm_nonneg _) hg

end TruthMines.Results.ReverseMagic.Exchange
