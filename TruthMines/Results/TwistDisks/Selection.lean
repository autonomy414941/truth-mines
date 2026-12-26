module

public import TruthMines.Results.TwistDisks.InverseSize
public import TruthMines.Results.TwistDisks.Disk

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Passing from the product to the ordinary function -/

open TwistClusters HybridDensity.LogFree

variable {F : Family 3} {P : Cutoff} {S : Finset Twist} {Q t η c : ℝ}

def threshold (η : ℝ) := 4 * Real.exp 1 / Real.sqrt (η/2)

theorem threshold_pos (hη : 0 < η) : 0 < threshold η := by unfold threshold; positivity

private theorem small (hQ : 1 < Q) (hp : P.b ≤ 1) (hb : Budget F S Q)
    (hη : 0 < η) (hc : c ≤ 1/2)
    (h : ∀ x ∈ S, ∃ z : ℂ, ‖z-center t‖ ≤ c/Real.log Q ∧
      threshold η * Real.sqrt (inverseEnergy F Q) < ‖M F P Q 0 x z‖) :
    (S.card:ℝ) ≤ η/2 * Q^2 := by
  choose! w hw hv using h
  have hL := Real.log_pos hQ
  have hh := simultaneous (t := t) hQ hp hb (w := w) (fun i hi =>
    (hw i hi).trans (by rw [mul_one_div];exact div_le_div_of_nonneg_right hc hL.le))
  let K := threshold η * Real.sqrt (inverseEnergy F Q)
  have hk : 0 < K := mul_pos (threshold_pos hη) (Real.sqrt_pos.mpr (energy_pos F Q))
  have hi : (S.card:ℝ) * K^2 ≤ (4*Real.exp 1*Q*Real.sqrt (inverseEnergy F Q))^2 := by
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [vec_sq] at h₂
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := S) fun i hi => pow_le_pow_left₀ hk.le (hv i hi).le 2).trans h₂
  apply le_of_mul_le_mul_right _ (pow_pos hk 2)
  refine hi.trans (le_of_eq ?_)
  unfold K threshold
  rw [mul_pow (4*Real.exp 1 / _),div_pow,Real.sq_sqrt (by positivity : 0 ≤ η/2)]
  field_simp

theorem selection (hQ : 1 < Q) (hp : P.b ≤ 1) (hb : Budget F S Q)
    (hη : 0 < η) (hc : c ≤ 1/2) (hS : η * Q^2 ≤ (S.card:ℝ)) {a : ℝ} (ha : 0 < a)
    (hg : ∀ x ∈ S, ∀ z : ℂ, ‖z-center t‖ ≤ c/Real.log Q → a ≤ ‖G F P Q 0 x z‖) :
    ∃ V : Finset Twist, η/2 * Q^2 ≤ (V.card:ℝ) ∧
      ∀ x ∈ V, x ∈ F.twists ∧ (x.q:ℝ) ≤ Q ∧
        ∀ z : ℂ, ‖z-center t‖ ≤ c/Real.log Q →
          F.Λ x z ≠ 0 ∧ a/threshold η ≤ ‖F.L x z‖ * Real.sqrt (inverseEnergy F Q) := by
  let p (x : Twist) := ∀ z : ℂ, ‖z-center t‖ ≤ c/Real.log Q →
    ‖M F P Q 0 x z‖ ≤ threshold η * Real.sqrt (inverseEnergy F Q)
  have hv : Budget F (S.filter (fun x => ¬p x)) Q := fun i hi => hb i (mem_filter.mp hi).1
  have hl := small (t := t) hQ hp hv hη hc (by
    intro i hi
    have h := (mem_filter.mp hi).2
    unfold p at h
    push Not at h
    exact h)
  refine ⟨S.filter p,?_,fun x hx => ?_⟩
  · have he : ((S.filter p).card:ℝ) + ((S.filter (fun x => ¬p x)).card:ℝ) = S.card :=
      by exact_mod_cast card_filter_add_card_filter_not (s := S) p
    linarith
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  refine ⟨(hb _ hx).1,(hb _ hx).2,fun z hz => ?_⟩
  have h₁ := hg x hx z hz
  rw [G,Pi.mul_apply,norm_mul] at h₁
  refine ⟨?_,(div_le_iff₀ (threshold_pos hη)).mpr ?_⟩
  · intro he
    rw [Family.L,he] at h₁
    simp at h₁
    linarith
  refine (h₁.trans (mul_le_mul_of_nonneg_left (hx' z hz) (norm_nonneg _))).trans (le_of_eq ?_)
  ring

end TruthMines.Results.TwistDisks
