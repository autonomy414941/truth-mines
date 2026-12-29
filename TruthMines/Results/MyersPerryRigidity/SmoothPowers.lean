module
public import TruthMines.Results.MyersPerryRigidity.PairedEstimates
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Ring

/-! Signed smooth quotients, restricted to the positive side. A power here
is an exact factorization, so derivatives can be taken in any direction. -/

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
namespace Multiplier

variable {m : Sym2Field5} {V U : Set Vec5} {s u v : Scalar} {a b : ℤ}

/-- V is the signed neighborhood. Only the test region U is required
to be on the positive side. -/
structure Side (m : Sym2Field5) (V U : Set Vec5) (s : Scalar) : Prop where
  metric : Patch m V
  smooth : ContDiffOn ℝ ∞ s V
  openSet : IsOpen U
  inside : U ⊆ V
  pos : ∀ x ∈ U, 0 < s x

def HasPower (V U : Set Vec5) (s : Scalar) (a : ℤ) (u : Scalar) : Prop :=
  ∃ q : Scalar, ContDiffOn ℝ ∞ q V ∧ EqOn u (fun x => s x ^ a * q x) U

namespace HasPower

theorem smooth (hu : ContDiffOn ℝ ∞ u V) : HasPower V U s 0 u :=
  ⟨u,hu,fun _ _ => by simp⟩

theorem single (V U : Set Vec5) (s : Scalar) : HasPower V U s 1 s :=
  ⟨fun _ => 1,contDiffOn_const,fun _ _ => by simp⟩

theorem add (hu : HasPower V U s a u) (hv : HasPower V U s a v) :
    HasPower V U s a (fun x => u x + v x) := by
  obtain ⟨p,hp,he⟩ := hu
  obtain ⟨q,hq,hf⟩ := hv
  exact ⟨_,hp.add hq,fun _ hx => by simp only [he hx,hf hx,mul_add]⟩

theorem sub (hu : HasPower V U s a u) (hv : HasPower V U s a v) :
    HasPower V U s a (fun x => u x - v x) := by
  obtain ⟨p,hp,he⟩ := hu
  obtain ⟨q,hq,hf⟩ := hv
  exact ⟨_,hp.sub hq,fun _ hx => by simp only [he hx,hf hx,mul_sub]⟩

theorem sum {F : I → Scalar} (hf : ∀ i, HasPower V U s a (F i)) :
    HasPower V U s a (fun x => ∑ i, F i x) := by
  choose p hp he using hf
  refine ⟨fun x => ∑ i, p i x,ContDiffOn.sum fun i _ => hp i,?_⟩
  intro x hx
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => he i hx

theorem scale (hu : HasPower V U s a u) (hv : ContDiffOn ℝ ∞ v V) :
    HasPower V U s a (fun x => v x * u x) := by
  obtain ⟨p,hp,he⟩ := hu
  exact ⟨_,hv.mul hp,fun _ hx => by simp only [he hx]; ring⟩

theorem mul (hu : HasPower V U s a u) (hv : HasPower V U s b v) (h : Side m V U s) :
    HasPower V U s (a+b) (fun x => u x * v x) := by
  obtain ⟨p,hp,he⟩ := hu
  obtain ⟨q,hq,hf⟩ := hv
  refine ⟨_,hp.mul hq,fun x hx => ?_⟩
  simp only [he hx,hf hx,zpow_add₀ (h.pos x hx).ne']
  ring

theorem lower (hu : HasPower V U s a u) (h : Side m V U s) (hab : b ≤ a) :
    HasPower V U s b u := by
  obtain ⟨p,hp,he⟩ := hu
  refine ⟨_,(h.smooth.pow (a-b).toNat).mul hp,fun x hx => ?_⟩
  simp only [he hx,← mul_assoc,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hab),
    ← zpow_add₀ (h.pos x hx).ne',add_sub_cancel]

theorem pd (hu : HasPower V U s a u) (h : Side m V U s) (i : I) :
    HasPower V U s (a-1) (pderiv5 i u) := by
  obtain ⟨p,hp,he⟩ := hu
  have hc : ContDiffOn ℝ ∞ (fun x => (a:ℝ) * pderiv5 i s x * p x +
      s x * pderiv5 i p x) V :=
    ((contDiffOn_const.mul (cd_deriv h.metric h.smooth i)).mul hp).add
      (h.smooth.mul (cd_deriv h.metric hp i))
  refine ⟨_,hc,fun x hx => ?_⟩
  have hs := diff h.metric (h.inside hx) h.smooth
  have hz := (hasDerivAt_zpow a (s x) (Or.inl (h.pos x hx).ne')).comp_hasFDerivAt
    x hs.hasFDerivAt
  have hd : pderiv5 i (fun y => s y ^ a) x =
      (a:ℝ) * s x ^ (a-1) * pderiv5 i s x := by
    exact DFunLike.congr_fun hz.fderiv _
  have hpow : s x ^ a = s x ^ (a-1) * s x := by
    simpa using zpow_add₀ (h.pos x hx).ne' (a-1) 1
  rw [pd_congr h.openSet hx he,
    pd_prod (u := fun y => s y ^ a) hz.differentiableAt (diff h.metric (h.inside hx) hp) i,hd]
  dsimp only
  rw [hpow]
  ring

theorem grad_slot (hu : HasPower V U s a u) (h : Side m V U s) (i : I) :
    HasPower V U s (a-1) (fun x => grad m u x i) := by
  unfold grad
  exact sum (F := fun j x => (m x)⁻¹ i j * pderiv5 j u x)
    fun j => (hu.pd h j).scale (Coordinate.smooth_inv h.metric.hg h.metric.hd i j)

theorem paired (hu : HasPower V U s a u) (hv : HasPower V U s b v)
    (h : Side m V U s) : HasPower V U s (a-1+(b-1)) (pair m u v) := by
  unfold pair
  exact sum (F := fun i x => grad m u x i * pderiv5 i v x)
    fun i => (hu.grad_slot h i).mul (hv.pd h i) h

theorem with_drift (hu : HasPower V U s a u) (h : Side m V U s)
    {L : VecField5} (hl : ContDiffOn ℝ ∞ L V) : HasPower V U s (a-1) (along L u) :=
  sum (F := fun i x => L x i * pderiv5 i u x) fun i =>
    (hu.pd h i).scale (smoothComponent5 hl i)

theorem box (hu : HasPower V U s a u) (h : Side m V U s) :
    HasPower V U s (a-1-1) (scalarBox m u) := by
  have hc (i j k : I) : ContDiffOn ℝ ∞ (fun x => christoffel5 m x k i j) V :=
    Coordinate.smooth_christoffel basisVec5 h.metric.ho h.metric.hg h.metric.hd k i j
  have hh (i j : I) : HasPower V U s (a-1-1) (fun x => Hess m u x i j) :=
    ((hu.pd h j).pd h i).sub (sum
      (F := fun k x => christoffel5 m x k i j * pderiv5 k u x)
      fun k => ((hu.pd h k).scale (hc i j k)).lower h (by omega))
  exact sum (F := fun i x => ∑ j, (m x)⁻¹ j i * Hess m u x j i) fun i =>
    sum (F := fun j x => (m x)⁻¹ j i * Hess m u x j i)
      fun j => (hh j i).scale (Coordinate.smooth_inv h.metric.hg h.metric.hd j i)

theorem flux (hu : HasPower V U s a u) (h : Side m V U s) (i : I) :
    HasPower V U s (a-1) (fun x => nativeScalarFlux5 m u x i) :=
  (hu.grad_slot h i).scale (nativeMetricDensity_smooth5 h.metric.hg h.metric.hd)

theorem current_slot (hu : HasPower V U s a u) (hv : HasPower V U s b v)
    (h : Side m V U s) (i : I) :
    HasPower V U s (a+(b-1)) (fun x => weighted m u v x i) :=
  hu.mul (hv.flux h i) h

theorem quotient (hu : ContDiffOn ℝ ∞ u V) :
    HasPower V U s (-1) (fun x => u x / s x) :=
  ⟨_,hu,fun _ _ => by simp [div_eq_mul_inv,mul_comm]⟩

theorem log_power (V U : Set Vec5) (s : Scalar) (n : ℕ) :
    HasPower V U s (-(n:ℤ)) (logPower s n) :=
  ⟨fun _ => 1,contDiffOn_const,fun _ _ => by simp [logPower]⟩

end HasPower

end Multiplier

end TruthMines.Results.MyersPerryRigidity
