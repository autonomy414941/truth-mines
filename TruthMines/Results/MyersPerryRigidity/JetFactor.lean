module
public import TruthMines.Results.MyersPerryRigidity.JetCoordinate
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostFlatQuotients5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth ambient coefficients of the deformation in signed powers. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open LC Surface
namespace Tube.Affine
variable {m H : Sym2Field5} {G : Set E} {N Z : VecField5} {x : Vec5} {T : Affine m G N}

structure Factor (T : Affine m G N) (Z : VecField5) (k : ℕ) (H : Sym2Field5) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) T.region
  repr : ∀ x ∈ T.region, ∀ i j, lieDerivMetric5 Z m x i j = T.param x ^ k * H x i j

theorem Adapted.order_zero (d : T.Adapted Z) : T.Factor Z 0 (lie m Z) := by
  refine ⟨fun i j => ?_,fun x _ i j => by rw [pow_zero,one_mul]; rfl⟩
  have M := d.seed.patch
  have h := smoothComponent5 d.carried.smooth
  exact ((ContDiffOn.sum (s := Finset.univ)
    fun a _ => (h a).mul (cd_deriv M (M.hg i j) a)).add
    (ContDiffOn.sum fun a _ => (M.hg a j).mul (cd_deriv M (h a) i))).add
    (ContDiffOn.sum fun a _ => (M.hg i a).mul (cd_deriv M (h a) j))

namespace Factor
variable {k : ℕ} (a : T.Factor Z k H)
include a

theorem on_pair (hx : x ∈ T.region) (u v : Vec5) :
    bilinForm5 (lie m Z x) u v = T.param x ^ k * bilinForm5 (H x) u v := by
  simp only [lie,bilinForm5,of_apply,a.repr x hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem increase (M : Patch m T.region) (h : ∀ p ∈ horizon, ∀ u v, bilinForm5 (H p) u v = 0) :
    ∃ B, T.Factor Z (k+1) B := by
  have he (i j : I) (p : Vec5) (hp : p ∈ horizon) : H p i j = 0 := by
    simpa [bilinForm5,basisVec5] using h p hp (basisVec5 i) (basisVec5 j)
  choose b hb hd using fun i j => T.divide_on_rays M (a.smooth i j) (he i j)
  refine ⟨fun y => of (fun i j => b i j y),⟨hb,fun y hy i j => ?_⟩⟩
  rw [a.repr y hy,hd i j y hy,pow_succ,mul_assoc,of_apply]

theorem symmetric (M : Patch m T.region) (hx : x ∈ T.region) : (H x).IsSymm := by
  ext i j
  change H x j i = H x i j
  apply T.by_density hx (regular T.open_region hx (a.smooth j i)).continuousAt
    (regular T.open_region hx (a.smooth i j)).continuousAt
  intro y hy hne
  exact mul_left_cancel₀ (pow_ne_zero k hne) <| (a.repr y hy j i).symm.trans
    ((lieDerivMetric5_symm (Z := Z) M.ho M.hs hy j i).trans (a.repr y hy i j))

theorem cross (d : T.Adapted Z) (hx : x ∈ T.region) (v : Vec5) :
    bilinForm5 (H x) (T.L x) v = 0 := by
  have hc := smooth_inner a.smooth T.smooth (contDiffOn_const (c := v))
  apply T.by_density (f := LC.inner H T.L (fun _ => v)) (g := fun _ => 0)
    hx (regular T.open_region hx hc).continuousAt continuousAt_const
  intro y hy hne
  apply mul_left_cancel₀ (pow_ne_zero k hne)
  change T.param y ^ k * bilinForm5 (H y) (T.L y) v = T.param y ^ k * 0
  rw [← a.on_pair hy,d.all_cross hy,mul_zero]

theorem vanish (hx : x ∈ horizon) (i j : I) (l : List I) (hl : l.length < k) :
    iterPderiv5 l (fun p => lieDerivMetric5 Z m p i j) x = 0 := by
  have he : (fun p => lieDerivMetric5 Z m p i j) =ᶠ[𝓝 x] fun p => T.param p^k * H p i j := by
    filter_upwards [T.open_region.mem_nhds (T.contains hx)] with p hp
    exact a.repr _ hp i j
  rw [iterPderiv5_congr_nhds l he]
  exact iterPderiv5_radial_pow_zero T.open_region T.param_smooth (a.smooth i j) (T.contains hx)
    (T.param_zero hx) l hl

end Factor

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
