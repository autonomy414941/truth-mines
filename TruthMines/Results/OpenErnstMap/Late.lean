module

public import TruthMines.Results.OpenErnstMap.Pole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # The case where the first nonzero term is entirely transverse -/

open Frozen

structure Late (g : Sym2Field4) (U : Set Vec4) (ψ : Scalar) (p : Vec4) (Z : Height) (k : ℕ)
    : Prop extends Pole g U ψ p Z where
  positive : 0 < k
  low : Order k (frozenData g p Z)
  high : ¬ Order (k+1) (frozenData g p Z)
  delayed : Order (k+2) (restriction g ψ p Z)

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height} {k : ℕ}

namespace Late

variable (h : Late g U ψ p Z k)
include h

lemma gap : Order (k+1) (error g p Z) := h.equations.defect_order h.low

lemma norm_high : Order (k+1) (X g ∘ diskMap Z p) :=
  order_weaken (mapped h.delayed Complex.reCLM) (Nat.le_succ _)

lemma horiz_high :
    Order (k+1) (horizontalEntry g 0 ∘ diskMap Z p) ∧
    Order (k+1) (horizontalEntry g 1 ∘ diskMap Z p) := by
  have hh (L : ℂ →L[ℝ] ℝ) := order_mul (mapped (mapped h.gap L) Complex.ofRealCLM)
    (order_zero h.normal_smooth.self_of_nhds.continuousAt)
  have he (v : Plane) := complex_diff h.slice_smoothness h.delayed v
  constructor
  · refine ((he ex).sub (hh Complex.reCLM)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [h.graph_derivatives] with w hw
    rw [hw.1]
    change _ + _ * _ - Complex.ofReal (along ex (heightAt Z p) w -
      A g 1 (diskMap Z p w)) * entry g 2 (diskMap Z p w) =
      entry g 0 (diskMap Z p w) + (A g 1 (diskMap Z p w) : ℂ) * _
    rw [Complex.ofReal_sub]
    ring
  · refine ((he ey).sub (hh Complex.imCLM)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [h.graph_derivatives] with w hw
    rw [hw.2]
    change _ + _ * _ - Complex.ofReal (along ey (heightAt Z p) w -
      A g 2 (diskMap Z p w)) * entry g 2 (diskMap Z p w) =
      entry g 1 (diskMap Z p w) + (A g 2 (diskMap Z p w) : ℂ) * _
    rw [Complex.ofReal_sub]
    ring

lemma first_two : Order (k+1) (u g 1 ∘ diskMap Z p) ∧ Order (k+1) (u g 2 ∘ diskMap Z p) := by
  have he (i : Jx) (hi : Order (k+1) (horizontalEntry g i ∘ diskMap Z p)) :
      Order (k+1) (u g i.succ ∘ diskMap Z p) := by
    refine (mapped hi Complex.reCLM).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with w
    simp [horizontalEntry,entry,complexify,u,horiz,part,Xd]
  exact ⟨he 0 h.horiz_high.1,he 1 h.horiz_high.2⟩

lemma frozen_high (i : Jx) (hi : Order (k+1) (horizontalEntry g i ∘ diskMap Z p))
    (hv : Order (k+1) (frozenComponent g p Z 2)) :
    Order (k+1) (frozenComponent g p Z i) := by
  have hc : ContinuousAt (Complex.ofRealCLM ∘ A g i.succ ∘ diskMap Z p) 0 := by
    apply Complex.ofRealCLM.continuous.continuousAt.comp
    rw [ContinuousAt,Function.comp_apply,disk_zero h.lift]
    exact (h.smoothA h.base i.succ).continuousAt.tendsto.comp (disk_limit h.lift)
  refine (hi.sub (order_mul_continuous_left hc hv)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [h.near_reg] with w hw
  let q := diskMap Z p w
  change horizontalEntry g i q - (A g i.succ q : ℂ) *
    complexify (P g (gravity g p) 2 q) (W g 2 q) =
      complexify (P g (gravity g p) i q) (W g i q)
  apply Complex.ext
  · have he := Stationary.horizontal_P hw (gravity g p) i
    simp [horizontalEntry,entry,complexify,part,P,Xd]
    simp [P,u,horiz,Xd] at he
    unfold q
    linarith only [he]
  · simp [horizontalEntry,entry,complexify]

lemma normal_first : ¬ Order (k+1) (frozenComponent g p Z 2) := by
  intro hv
  have hf : ∀ i, Order (k+1) (frozenComponent g p Z i) := by
    intro i
    fin_cases i
    · exact h.frozen_high 0 h.horiz_high.1 hv
    · exact h.frozen_high 1 h.horiz_high.2 hv
    · exact hv
  apply h.high
  apply vec_bound
  · intro i
    cases i using Fin.cases with
    | zero => exact h.norm_high
    | succ j => exact mapped (hf j) Complex.reCLM
  · intro i
    cases i using Fin.cases with
    | zero => exact Asymptotics.isBigO_zero _ _
    | succ j => exact mapped (hf j) Complex.imCLM

lemma vertical_term : Term (symb g p) (frozenComponent g p Z 2) k := by
  have hs : DiscSmooth (frozenComponent g p Z 2) := h.equations.comp_smooth _
  apply leading_nonzero hs (mapped h.low (proj 3)) _ h.normal_first
  rw [← h.symbol_zero]
  exact h.equations.component_cr h.positive h.low _

end Late

end TruthMines.Results.OpenErnstMap
end
