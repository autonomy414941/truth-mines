module
public import TruthMines.Results.MyersPerryRigidity.AffineEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Composition of the affine evolution and its infinitesimal equation. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Discount

variable {U : Set Vec5} {X : VecField5} {Φ : ℝ → VecField5} {a b f : Scalar} {x : Vec5}

private theorem agree {g h g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hh : ∀ t, HasDerivAt h (g' t) t) (he : g 0 = h 0) (s) : g s = h s := by
  have hd (t) : HasDerivAt (g-h) 0 t := by simpa using (hg t).sub (hh t)
  have h₀ := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simpa [he,sub_eq_zero] using h₀

theorem exponent_add (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U) (hx : x ∈ U)
    (s t : ℝ) :
    exponent Φ a (t+s) x = exponent Φ a s x + exponent Φ a t (Φ s x) := by
  refine agree (g := fun u => exponent Φ a (u+s) x)
    (h := fun u => exponent Φ a s x + exponent Φ a u (Φ s x))
    (g' := fun u => a (Φ u (Φ s x))) ?_
    (fun u => (exponent_rate d ha (d.maps s hx) u).const_add _) ?_ t
  · intro u
    have hd := (exponent_rate d ha hx (u+s)).scomp u ((hasDerivAt_id' u).add_const s)
    rw [one_smul,d.add u s hx] at hd
    exact hd
  · simp [exponent,primitive]

theorem offset_add (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hx : x ∈ U) (s t : ℝ) :
    offset Φ a b (t+s) x =
      offset Φ a b s x + Real.exp (exponent Φ a s x) * offset Φ a b t (Φ s x) := by
  refine agree (g := fun u => offset Φ a b (u+s) x)
    (h := fun u => offset Φ a b s x + Real.exp (exponent Φ a s x) * offset Φ a b u (Φ s x))
    (g' := fun u => Real.exp (exponent Φ a s x) *
      (Real.exp (exponent Φ a u (Φ s x)) * b (Φ u (Φ s x)))) ?_
    (fun u => ((offset_rate d ha hb (d.maps s hx) u).const_mul _).const_add _) ?_ t
  · intro u
    have hd := (offset_rate d ha hb hx (u+s)).scomp u ((hasDerivAt_id' u).add_const s)
    rw [one_smul,d.add u s hx,exponent_add d ha hx s u,Real.exp_add,mul_assoc] at hd
    exact hd
  · simp [offset,primitive]

theorem step_add (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hx : x ∈ U) (s t : ℝ) (f : Scalar) :
    step Φ a b (t+s) f x = step Φ a b s (step Φ a b t f) x := by
  unfold step
  rw [offset_add d ha hb hx s t,exponent_add d ha hx s t,d.add t s hx,Real.exp_add]
  ring

theorem step_smooth (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hf : ContDiffOn ℝ ∞ f U) (s : ℝ) :
    ContDiffOn ℝ ∞ (step Φ a b s f) U :=
  ((offset_smooth d ha hb).add ((exponent_smooth d ha).exp.mul
    (hf.comp d.joint (fun _ hz => d.maps _ hz.2)))).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨mem_univ s,hx⟩)

theorem step_equation (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U)
    (he : ∀ s, step Φ a b s f x = f x) :
    b x + a x * f x + fderiv ℝ f x (X x) = 0 := by
  have hh := (hf.contDiffAt (d.openSet.mem_nhds (d.maps 0 hx))).differentiableAt (by simp)
  have hd := hh.hasFDerivAt.comp_hasDerivAt 0 (d.ode x hx 0)
  have h := (offset_rate d ha hb hx 0).add ((exponent_rate d ha hx 0).exp.mul hd)
  have hz := h.unique ((hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => he s))
  simpa [Function.comp_apply,d.initial _ hx,exponent,primitive,add_assoc] using hz

theorem exp_neg (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hn : ∀ x ∈ U, a x < 0) (hx : x ∈ U) : exponent Φ a 1 x < 0 := by
  have hp := intervalIntegral.integral_pos (f := fun t => -a (Φ t x))
    zero_lt_one (path_cont d ha hx).neg.continuousOn
    (fun t _ => (neg_pos.mpr (hn _ (d.maps _ hx))).le)
    ⟨0,left_mem_Icc.mpr zero_le_one,neg_pos.mpr (hn _ (d.maps _ hx))⟩
  rw [intervalIntegral.integral_neg,neg_pos] at hp
  exact hp

theorem offset_pos (d : Flow.Solves X U Φ) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hp : ∀ x ∈ U, 0 < b x) (hx : x ∈ U) :
    0 < offset Φ a b 1 x := by
  have hpos t := mul_pos (Real.exp_pos (exponent Φ a t x)) (hp _ (d.maps t hx))
  exact intervalIntegral.integral_pos zero_lt_one (within_cont d ha hb hx).continuousOn
    (fun t _ => (hpos t).le) ⟨0,left_mem_Icc.mpr zero_le_one,hpos 0⟩

end Discount

end TruthMines.Results.MyersPerryRigidity
