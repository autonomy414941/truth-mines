module
public import TruthMines.Results.MyersPerryRigidity.PowerGain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Zero initial data for the auxiliary two-form suffice. The signed
affine tube and the deformation jets force all auxiliary jets. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
open Multiplier

variable {V H : Set Vec5} {s : Scalar} {L Z : VecField5} {m A : Sym2Field5}

private theorem transport_order (h : Patch m V) (d : Gauge m V Z L A) {n : ℕ}
    (hπ : ∀ i j, HasPower V V s n (fun x => lieDerivMetric5 Z m x i j))
    (ha : ∀ i j, HasPower V V s n (fun x => A x i j)) (i j : I) :
    HasPower V V s n (along L (fun x => A x i j)) := by
  have hΓ := contDiffOn_christoffel5 h.ho h.hg h.hd
  have hd := smoothComponent5 d.geodesics
  have hc (a b : I) : ContDiffOn ℝ ∞ (fun x => covDerivVec10_5 m L x a b) V :=
    (cd_deriv h (hd b) a).add (ContDiffOn.sum fun k _ => (hΓ b a k).mul (hd k))
  let F := fun i j x => ∑ k, covDerivVec10_5 m L x i k * lieDerivMetric5 Z m x j k
  have hf (i j : I) : HasPower V V s n (F i j) :=
    HasPower.sum (F := fun k x => covDerivVec10_5 m L x i k * lieDerivMetric5 Z m x j k)
      fun k => (hπ j k).scale (hc i k)
  let B := fun x => ∑ k, L x k * (∑ a, christoffel5 m x a k i * A x a j)
  let C := fun x => ∑ k, L x k * (∑ a, christoffel5 m x a k j * A x i a)
  have hb : HasPower V V s n B := HasPower.sum
    (F := fun k x => L x k * (∑ a, christoffel5 m x a k i * A x a j))
    fun k => (HasPower.sum (F := fun a x => christoffel5 m x a k i * A x a j)
      fun a => (ha a j).scale (hΓ a k i)).scale (hd k)
  have hc' : HasPower V V s n C := HasPower.sum
    (F := fun k x => L x k * (∑ a, christoffel5 m x a k j * A x i a))
    fun k => (HasPower.sum (F := fun a x => christoffel5 m x a k j * A x i a)
      fun a => (ha i a).scale (hΓ a k j)).scale (hd k)
  obtain ⟨q,hq,he⟩ := (hb.add hc').add ((hf j i).sub (hf i j))
  refine ⟨q,hq,fun x hx => ?_⟩
  have hh := d.ode x hx i j
  simp only [covDerivSym2_5,mul_sub,Finset.sum_sub_distrib] at hh
  rw [← he hx]
  dsimp only [along,F,B,C]
  linarith only [hh]

theorem Gauge.auxiliary_flat (d : Gauge m V Z L A) (h : Patch m V)
    (P : NormalRays V H s L) (hi : H ⊆ V) (hs : ContDiffOn ℝ ∞ s V)
    (hz : ∀ x ∈ H, s x = 0) (hd : ∀ x ∈ V, along L s x = 1)
    (hπ : ∀ i j, AmbientFlat5 V H (fun x => lieDerivMetric5 Z m x i j))
    (ha : ∀ x ∈ H, A x = 0) (i j : I) :
    AmbientFlat5 V H (fun x => A x i j) := by
  have hh (n : ℕ) (a b : I) : HasPower V V s n (fun x => A x a b) := by
    induction n generalizing a b with
    | zero => exact HasPower.smooth (d.auxiliary a b)
    | succ n ih =>
      cases n with
      | zero =>
        have hc := P.smooth_moment 0 (Transport.cd_along h d.geodesics (d.auxiliary a b))
        refine ⟨_,hc,fun x hx => ?_⟩
        simpa only [Nat.zero_add,Nat.cast_one,zpow_one] using
          P.initial_moment h d.geodesics (d.auxiliary a b) (fun y hy => by simp [ha y hy]) hx
      | succ n =>
        apply gain_power h hs d.geodesics hd (ih a b)
        exact transport_order h d (fun i j => P.powers h hi d.geodesics (hπ i j) _) ih a b
  exact powers_to_flat h hi hs hz (d.auxiliary i j) (fun n => hh n i j)

end TruthMines.Results.MyersPerryRigidity
