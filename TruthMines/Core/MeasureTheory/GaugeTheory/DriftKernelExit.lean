module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftTiltCertificate
import Mathlib.Tactic

/-!
# Directed conditional perturbations and both relative gates

Combine a base pair comparison, the drift loss, and the remaining
matching allowance. The exterior law can be different on the two tori.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel

open _root_.MeasureTheory WilsonSlabExit WilsonBallBridge.Geometry BalancedSeam

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {z : ℝ} {t : ℕ} {P Q : Pair}

theorem fromExterior [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hz : 0 ≤ z) (hu : z < 1)
    (A : Ω → ℝ) (B : Ξ → ℝ) (ha : Integrable A μ) (hb : Integrable B ν)
    (hs : ∀ x, Priced z (8*t^3) (A x)) (hl : ∀ y, Priced z (16*t^3) (B y))
    (ha' : P.small / Q.small = ∫ x, A x ∂μ)
    (hb' : P.big / Q.big = ∫ y, B y ∂ν) : Shift P Q t z := by
  constructor
  · rw [ha']
    simpa using (integrated hz hu ha hs).2
  · rw [hb']
    simpa using (integrated hz hu hb hl).2

structure Enough (P : Pair) (f : ℝ) : Prop where
  price : |P.excess| + f ≤ 0.00990

variable {f w : ℝ}

theorem Shift.enough (h : Shift P Q 1 z)
    (hQ : |Q.excess| ≤ 2*w + 0.0000024)
    (hp : 2*w + 0.0000024 + 32*loss z + f ≤ 0.00990) : Enough P f := by
  have hc := h.log
  norm_num at hc
  exact ⟨by linarith only [hQ,hc,hp]⟩

theorem tube110 (h : Shift P Q 1 (0.45^12))
    (hQ : |Q.excess| ≤ 2*0.003586 + 0.0000024) : Enough P 0.00050 := by
  apply h.enough hQ
  norm_num [loss]

theorem tube111 (h : Shift P Q 1 (0.36^12))
    (hQ : |Q.excess| ≤ 2*0.004838 + 0.0000024) : Enough P 0.00006 := by
  apply h.enough hQ
  norm_num [loss]

theorem Enough.gates {L R L' R' : Ω → ℝ} {a b : ℝ}
    (h : Enough P f) (hs : Four μ L R L' R' (P.small^2) P.big)
    (ha : 0 < a) (hb : 0 < b) :
    |relative μ L R (gate L L' a) (gate R R' b)| + f/2 ≤ 0.00495 ∧
    |relative μ L R' (gate L L' a) (gate R' R b)| + f/2 ≤ 0.00495 := by
  rw [hs.opposite ha hb, abs_neg, hs.identity ha hb]
  have h₁ := TwoCut.mass (pow_pos P.s 2) P.b
  have h₂ := h.price
  unfold Pair.excess at h₂
  constructor <;> linarith only [h₁,h₂]

theorem Enough.test {N s : ℕ} [NeZero s] {β : ℝ}
    (h : Enough P f) (hm : Match (triple.pair N β s) P f) : MatchedAspect.Test N β s := by
  refine .of_match hm le_rfl ?_
  have ht : P.excess + f ≤ Real.log (1.004975^2) :=
    ((add_le_add_left (le_abs_self _) _).trans h.price).trans TwoCut.threshold
  have he := Real.exp_le_exp.mpr ht
  rw [Pair.excess, Real.exp_add, Real.exp_log (div_pos (pow_pos P.s 2) P.b),
    Real.exp_log (by norm_num : 0 < (1.004975:ℝ)^2)] at he
  exact he

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel
