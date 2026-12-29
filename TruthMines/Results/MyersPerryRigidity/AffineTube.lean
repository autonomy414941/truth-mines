module
public import TruthMines.Results.MyersPerryRigidity.GeodesicCoordinates
public import TruthMines.Results.MyersPerryRigidity.NullProduct
public import TruthMines.Results.MyersPerryRigidity.AffineVelocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Push geodesic velocities to the signed tube and verify the geodesic equation. -/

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
namespace Tube
/-- A normal tube before forming the product action. -/
structure Affine (m : Sym2Field5) (G : Set E) (N : VecField5) extends SignedTube where
  L : VecField5
  full : ContDiffOn ℝ ∞ chart (Ioo (-width) width ×ˢ Ref.domain)
  inside : region ⊆ Optics.region G
  smooth : ContDiffOn ℝ ∞ L region
  stationary : stationaryOn L region
  initial : EqOn L N horizon
  travels : toSignedTube.travels L
  geodesic : ∀ x ∈ region, covDerivVec5 m L L x = 0

variable {m : Sym2Field5} {G : Set E} {N : VecField5}

theorem Spray.affine (P : Spray m G N) (hn : ∀ p ∈ horizon, 0 < fderiv ℝ radius p (N p)) :
    Nonempty (Affine m G N) := by
  obtain ⟨T,hT,hw⟩ := P.coordinates hn
  let L := P.velocity ∘ T.inverse
  have hi : Ioo (-T.width) T.width ⊆ Ioo (-P.width) P.width :=
    Ioo_subset_Ioo (neg_le_neg hw) hw
  have hs : ContDiffOn ℝ ∞ L T.region := P.smooth.snd.comp T.smooth_inverse
    (fun _ hy => ⟨hi (T.valid hy),Cylinder.sphere_mem (T.base hy)⟩)
  have he {s : ℝ} {p : Vec5} (ht : s ∈ Ioo (-T.width) T.width) (hp : p ∈ horizon) :
      L (T.chart (s,p)) = P.velocity (s,p) := congrArg P.velocity (T.left ⟨ht,hp⟩)
  have hL : T.travels L := by
    intro y hy s ht
    rw [he ht hy,hT]
    exact P.travel (hi ht) (Cylinder.sphere_mem hy)
  have h₀ : (0:ℝ) ∈ Ioo (-T.width) T.width := ⟨neg_lt_zero.mpr T.pos,T.pos⟩
  refine ⟨⟨T,L,?_,?_,hs,?_,?_,hL,?_⟩⟩
  · rw [hT]
    exact P.smooth.fst.mono (prod_mono hi (Subset.rfl))
  · intro y hy
    have h := (P.ode _ (Cylinder.sphere_mem (T.base hy)) _ (hi (T.valid hy))).2
    change P.chart (T.param y,T.foot y) ∈ region G at h
    rwa [← hT,T.recover_point hy] at h
  · intro y hy t
    have hh := he (T.valid hy) (T.base hy)
    rw [T.recover_point hy] at hh
    rw [T.time hy,he (T.valid hy) (translate_horizon _ (T.base hy)),hh,Spray.velocity,
      P.time _ (Cylinder.sphere_mem (T.base hy))]
    rfl
  · intro y hy
    have hh := he h₀ hy
    rw [T.zero _ hy,P.start_velocity hy] at hh
    exact hh
  · intro y hy
    have hd := (hs.contDiffAt (T.open_region.mem_nhds hy)).differentiableAt (by simp)
    apply Launch.zero_acceleration hd
    have hh := hL _ (T.base hy) _ (T.valid hy)
    have hf : DifferentiableAt ℝ L (T.chart (T.param y,T.foot y)) := by rwa [T.recover_point hy]
    have hc := hf.hasFDerivAt.comp_hasDerivAt (T.param y) hh
    have ha := P.acceleration (hi (T.valid hy)) (Cylinder.sphere_mem (T.base hy))
    have he' : L ∘ (fun s => T.chart (s,T.foot y)) =ᶠ[𝓝 (T.param y)]
        fun s => P.velocity (s,T.foot y) := by
      filter_upwards [isOpen_Ioo.mem_nhds (T.valid hy)] with s ht
      exact he ht (T.base hy)
    have hg := hc.unique (ha.congr_of_eventuallyEq he')
    rw [← hT,← he (T.valid hy) (T.base hy),T.recover_point hy] at hg
    exact hg

end Tube

end TruthMines.Results.MyersPerryRigidity
