module
public import TruthMines.Results.MyersPerryRigidity.JetPatches
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiate the isometry equation along normalized returns, including their frame maps. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {e : Scale} {f g : ℕ → ℝ} {a b v w : ℝ}

theorem Rise.mul (h : Rise e f a v) (hg : Rise e g b w) :
    Rise e (fun n => f n * g n) (a*b) (v*b + a*w) := by
  have h₁ := h.prod hg
  have h₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (a,b))
  have h₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (a,b))
  simpa [mul_comm,add_comm] using h₁.comp (h₂.mul h₃)

theorem Rise.sum {ι : Type} [Fintype ι] {u : ι → ℕ → ℝ} {x y : ι → ℝ}
    (h : ∀ i, Rise e (u i) (x i) (y i)) :
    Rise e (fun n => ∑ i, u i n) (∑ i, x i) (∑ i, y i) := by
  simp only [Rise,← Finset.sum_sub_distrib,Finset.smul_sum]
  exact tendsto_finsetSum _ fun i _ => h i

variable {F : ℕ → VecField5} {X : VecField5} {x : Vec5}

theorem Rise.column (h : Rise e (fun n => jet (F n) x) (base x) (jet X x))
    (u : Vec5) (i : I) :
    Rise e (fun n => (fderiv ℝ (F n) x u) i) (u i) (fderiv ℝ X x u i) := by
  have hv := h.snd.comp (ContinuousLinearMap.apply ℝ Vec5 u).hasFDerivAt
  exact hv.comp (proj5CLM i).hasFDerivAt

theorem Rise.killing {m : Sym2Field5} {U : Set Vec5} (h : Patch m U) (hx : x ∈ U)
    (hX : DifferentiableAt ℝ X x) (hj : Rise e (fun n => jet (F n) x) (base x) (jet X x))
    (hi : ∀ n, ∀ u v, bilinForm5 (m (F n x)) (fderiv ℝ (F n) x u) (fderiv ℝ (F n) x v) =
      bilinForm5 (m x) u v) (i j : I) : lieDerivMetric5 X m x i j = 0 := by
  have hr (u v : Vec5) :
      Rise e (fun n => bilinForm5 (m (F n x)) (fderiv ℝ (F n) x u) (fderiv ℝ (F n) x v))
        (bilinForm5 (m x) u v) (∑ a, ∑ b, u a * v b * lieDerivMetric5 X m x a b) := by
    rw [Flow.contract _ hX]
    unfold bilinForm5
    refine Rise.sum fun a => Rise.sum fun b => ?_
    have hg := hj.fst.comp (Multiplier.diff h hx (h.hg a b)).hasFDerivAt
    exact (hg.mul (hj.column u a)).mul (hj.column v b)
  have hz (u v : Vec5) := (hr u v).unique ((Rise.constant e (bilinForm5 (m x) u v)).congr
    (Eventually.of_forall (fun n => (hi n u v).symm)))
  simpa [basisVec5,Pi.single_apply] using hz (basisVec5 i) (basisVec5 j)

structure Infinitesimal (D : Tube) (X : VecField5) : Prop where
  smooth : ContDiffOn ℝ ∞ X D.region
  tangent : ∀ x ∈ D.region, fderiv ℝ D.param x (X x) = 0
  natural : ∀ G, Motion D G → ∀ x ∈ D.region, fderiv ℝ G x (X x) = X (G x)
  killing : ∀ x ∈ D.region, ∀ i j, lieDerivMetric5 X D.auxiliary x i j = 0
  exterior : ∀ x ∈ D.region, 0 < D.param x → ∀ i j, lieDerivMetric5 X D.physical x i j = 0

variable {D : Tube}

theorem infinitesimal (hF : ∀ n, Central D (F n)) (hX : ContDiffOn ℝ ∞ X D.region)
    (hj : ∀ x ∈ D.region, Rise e (fun n => jet (F n) x) (base x) (jet X x)) :
    Infinitesimal D X := by
  have hd (y) (hy : y ∈ D.region) :=
    (hX.contDiffAt (D.open_region.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨hX,?_,?_,?_,?_⟩
  · intro y hy
    apply ((hj y hy).fst.comp (D.diff_param hy).hasFDerivAt).unique
    exact (Rise.constant e (D.param y)).congr (Eventually.of_forall fun n =>
      ((hF n).param _ hy).symm)
  · intro G hg y hy
    apply ((hj y hy).fst.comp (hg.diff hy).hasFDerivAt).unique
    exact (hj _ (hg.maps hy)).fst.congr (Eventually.of_forall fun n =>
      (hF n).all G hg y hy)
  · intro y hy
    exact Rise.killing D.regular hy (hd y hy) (hj y hy) (fun n => (hF n).metric y hy)
  · intro y hy hp
    exact Rise.killing D.regular_phys hy (hd y hy) (hj y hy) (fun n => (hF n).isometry y hy hp)

end Returns

end TruthMines.Results.MyersPerryRigidity
