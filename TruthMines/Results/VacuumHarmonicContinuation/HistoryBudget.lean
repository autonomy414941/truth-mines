module

public import TruthMines.Results.VacuumHarmonicContinuation.TopEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform logarithmic cost of the history weight up to any terminal time -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s T' A C σ : ℝ}
  {x : Vec3} {f j : ℝ → ℝ} {v : Direction}

theorem history_nn (h : Past.Rate (-R) f) (ht : t ∈ times R) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ history R (Past.clip f m) t :=
  (le_min (h.nn _ ht) hm).trans (Past.peak_self
    ((Past.clip_cont h.cont m).mono (Past.start_sub ht)) (right_mem_Icc.mpr ht.1))

theorem history_bounded (h : Past.Rate (-R) f) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, ∀ t ∈ times R, ∀ m : ℝ, 0 ≤ m →
      (∫ s in (-R)..t, history R (Past.clip f m) s) ≤ B + δ*Real.log (1+m) := by
  obtain ⟨u,hu,C,hC⟩ := h.log_bound hd
  refine ⟨C,fun t ht m hm => ?_⟩
  rcases le_total u t with hh|hh
  · exact hC t ht hh m hm
  have he := history_cont (Past.clip_cont h.cont m)
  have h₁ := he.mono (Past.start_sub ht)
  have h₂ := he.mono (show Icc t u ⊆ times R from
    (Icc_subset_Icc_left ht.1).trans (Past.start_sub hu))
  have hn : 0 ≤ ∫ s in t..u, history R (Past.clip f m) s :=
    intervalIntegral.integral_nonneg hh (fun _ hs => history_nn h
      ⟨ht.1.trans hs.1,hs.2.trans_lt hu.2⟩ hm)
  refine le_trans ?_ (hC u hu le_rfl m hm)
  exact (le_add_of_nonneg_right hn).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals
      (h₁.intervalIntegrable_of_Icc ht.1) (h₂.intervalIntegrable_of_Icc hh))

theorem cap_log (ha : 1 ≤ A) (hc : 0 ≤ C) :
    Real.log (1+C*A^4) ≤ Real.log (1+C) + 4*Real.log A := by
  have hh := zero_lt_one.trans_le ha
  have he : 1+C*A^4 ≤ (1+C)*A^4 := by linarith only [one_le_pow₀ (n := 4) ha]
  refine (Real.log_le_log (by positivity) he).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num

theorem payment_budget (h : Past.Rate (-R) f) (hc : 0 ≤ C) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ t ∈ times R,
      a*Past.primitive (-R) (payment R (Past.clip f (C*A^4))) t ≤ B + Real.log A/2 := by
  let δ := 1/(16*a)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB⟩ := history_bounded h hd
  refine ⟨2*a*(B+δ*Real.log (1+C)),fun A hA t ht => ?_⟩
  have hm : 0 ≤ C*A^4 := by positivity
  have he := hB t ht (C*A^4) hm
  have hh := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap_log hA hc) hd.le))
  have hx := mul_le_mul_of_nonneg_left hh ha.le
  unfold payment
  rw [Past.primitive_eq ht.1,intervalIntegral.integral_const_mul]
  have hf : a*δ = 1/16 := by unfold δ; field_simp
  linarith only [hx,congrArg (fun z : ℝ => z * Real.log A) hf]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
