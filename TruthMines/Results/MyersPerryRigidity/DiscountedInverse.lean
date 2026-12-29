module
public import TruthMines.Results.MyersPerryRigidity.EvolutionLaw
public import TruthMines.Results.MyersPerryRigidity.IsometryJets
public import TruthMines.Results.MyersPerryRigidity.SmoothSummation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Smooth inverse for a strictly damped transport equation over a Riemannian isometry flow. -/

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

open Rigid

structure Data (U : Set Vec5) (m : Sym2Field5) (X : VecField5) (Φ : ℝ → VecField5)
    (a b : Scalar) : Prop where
  flow : Flow.Solves X U Φ
  metric : Patch m U
  positive : ∀ z ∈ U, ∀ v : Vec5, v ≠ 0 → 0 < bilinForm5 (m z) v v
  isometry : ∀ t, Preserves m U (Φ t)
  compact : ∀ x ∈ U, ∃ K, IsCompact K ∧ x ∈ interior K ∧ K ⊆ U ∧ ∀ t, MapsTo (Φ t) K K
  smooth_a : ContDiffOn ℝ ∞ a U
  smooth_b : ContDiffOn ℝ ∞ b U
  neg : ∀ x ∈ U, a x < 0
  pos : ∀ x ∈ U, 0 < b x

def term (Φ : ℝ → VecField5) (a b : Scalar) (n : ℕ) (x : Vec5) :=
  Real.exp (exponent Φ a n x) * offset Φ a b 1 (Φ n x)

def inverse (Φ : ℝ → VecField5) (a b : Scalar) (x : Vec5) :=
  ∑' n, term Φ a b n x

variable {U K : Set Vec5} {m : Sym2Field5} {X : VecField5} {Φ : ℝ → VecField5}
  {a b : Scalar} {x : Vec5}

namespace Data
variable (d : Data U m X Φ a b)
include d

theorem first_smooth :
    ContDiffOn ℝ ∞ (exponent Φ a 1) U ∧ ContDiffOn ℝ ∞ (offset Φ a b 1) U :=
  ⟨(exponent_smooth d.flow d.smooth_a).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨mem_univ 1,hx⟩),
    (offset_smooth d.flow d.smooth_a d.smooth_b).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨mem_univ 1,hx⟩)⟩

theorem exp_sum (hx : x ∈ U) (n : ℕ) :
    exponent Φ a n x =
      partialSum (fun k : ℕ => exponent Φ a 1 ∘ Φ k) n x := by
  induction n with
  | zero => simp [partialSum,exponent,primitive]
  | succ n ih =>
    rw [Nat.cast_succ,add_comm,exponent_add d.flow d.smooth_a hx n 1,ih]
    exact (Finset.sum_range_succ _ _).symm

theorem normal (hk : IsCompact K) (hn : K.Nonempty) (hi : K ⊆ U)
    (hm : ∀ t, MapsTo (Φ t) K K) : NormalSum (interior K) (term Φ a b) := by
  let A := fun k : ℕ => exponent Φ a 1 ∘ Φ k
  let B := fun k : ℕ => offset Φ a b 1 ∘ Φ k
  have hu (f : Scalar) (hf : ContDiffOn ℝ ∞ f U) :
      UniformJets (interior K) (fun k : ℕ => f ∘ Φ k) :=
    pullback_bounds d.metric d.positive hk hi (fun k => d.isometry k) (fun k => hm k) hf
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hn (d.first_smooth.1.continuousOn.mono hi)
  have hc : 0 < -exponent Φ a 1 y := neg_pos.mpr (exp_neg d.flow d.smooth_a d.neg (hi hy))
  have hle (n) (z) (hz : z ∈ interior K) : partialSum A n z ≤ - -exponent Φ a 1 y * n := by
    rw [neg_neg,partialSum]
    refine (Finset.sum_le_sum (s := Finset.range n) (f := fun k => A k z)
      (g := fun _ => exponent Φ a 1 y)
      (fun k _ => hmax (show Φ k z ∈ K from hm k (interior_subset hz)))).trans ?_
    simp [mul_comm]
  have hsum := discount_normal isOpen_interior (hu _ d.first_smooth.2).moderate
    ((hu _ d.first_smooth.1).sum isOpen_interior) hc hle
  have he (n : ℕ) : EqOn (term Φ a b n)
      (fun z => Real.exp (partialSum A n z) * B n z) (interior K) := by
    intro z hz
    rw [term,d.exp_sum (hi (interior_subset hz))]
    rfl
  exact ⟨fun n => (hsum.smooth n).congr (he n),fun l =>
    (hsum.bounded l).congr fun n => jets_congr isOpen_interior (he n) l⟩

theorem summable (hx : x ∈ U) : Summable fun n => term Φ a b n x := by
  obtain ⟨K,hk,hx',hi,hm⟩ := d.compact _ hx
  exact (d.normal hk ⟨_,interior_subset hx'⟩ hi hm).summable hx'

theorem smooth : ContDiffOn ℝ ∞ (inverse Φ a b) U := by
  intro z hz
  obtain ⟨K,hk,hz',hi,hm⟩ := d.compact _ hz
  have hs := (d.normal hk ⟨_,interior_subset hz'⟩ hi hm).smooth_tsum isOpen_interior
  exact (hs.contDiffAt (isOpen_interior.mem_nhds hz')).contDiffWithinAt

theorem positive_inverse (hx : x ∈ U) : 0 < inverse Φ a b x := by
  have hp (n : ℕ) : 0 < term Φ a b n x := mul_pos (Real.exp_pos _)
    (offset_pos d.flow d.smooth_a d.smooth_b d.pos (d.flow.maps _ hx))
  exact (d.summable hx).tsum_pos (fun i => (hp i).le) 0 (hp 0)

theorem fixed (hx : x ∈ U) : step Φ a b 1 (inverse Φ a b) x = inverse Φ a b x := by
  have h₀ : term Φ a b 0 x = offset Φ a b 1 x := by
    simp [term,exponent,primitive,d.flow.initial _ hx]
  have hs (n : ℕ) : term Φ a b (n+1) x =
      Real.exp (exponent Φ a 1 x) * term Φ a b n (Φ 1 x) := by
    simp only [term,Nat.cast_succ,exponent_add d.flow d.smooth_a hx 1 n,
      d.flow.add _ _ hx,Real.exp_add,mul_assoc]
  conv_rhs => rw [inverse,(d.summable hx).tsum_eq_zero_add,h₀]
  unfold step inverse
  rw [← tsum_mul_left]
  exact congrArg (_ + ·) (tsum_congr fun n => (hs n).symm)

end Data

end Discount

end TruthMines.Results.MyersPerryRigidity
