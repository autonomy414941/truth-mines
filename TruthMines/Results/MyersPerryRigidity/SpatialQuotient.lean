module
public import TruthMines.Results.MyersPerryRigidity.JetCorner
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform comparison on the spatial complement of the null direction. -/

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
open Palatini

private def spatialSphere : Set Vec5 := Metric.sphere 0 1 ∩ {u | u 0 = 0}

private theorem compact_spatial : IsCompact spatialSphere :=
  (isCompact_sphere _ _).inter_right (isClosed_eq (proj5CLM 0).continuous continuous_const)

private def evalQ (H : Sym2Field5) (p : Vec5 × Vec5) := bilinForm5 (H p.1) p.2 p.2

private theorem continuous_eval {A : Sym2Field5} {U : Set Vec5} (h : Smooth2 U A)
    (hi : horizon ⊆ U) : ContinuousOn (evalQ A) (Section.level 1 ×ˢ spatialSphere) := by
  have he (i : I) : Continuous (fun p : Vec5 × Vec5 => p.2 i) :=
    (proj5CLM i).continuous.comp continuous_snd
  have hg (i j : I) : ContinuousOn (fun p : Vec5 × Vec5 => A p.1 i j)
      (Section.level 1 ×ˢ spatialSphere) :=
    (h i j).continuousOn.comp continuous_fst.continuousOn (fun _ hp => hi hp.1.2)
  unfold evalQ bilinForm5
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hg i j).mul (he i).continuousOn).mul (he j).continuousOn

variable {g : MetricField} {H : Sym2Field5} {G : Set E} {U : Set Vec5}

theorem spatial_bound (h : StationaryVacuum g G) (hi : horizon ⊆ U)
    (hs : Smooth2 U H) (ht : TimeInvariant U H) :
    ∃ C : ℝ, ∀ x ∈ horizon, ∀ u : Vec5, u 0 = 0 →
      |bilinForm5 (H x) u u| ≤ C * bilinForm5 ((g ∘ coords) x) u u := by
  let m := g ∘ coords
  have hp (p : Vec5 × Vec5) (hx : p ∈ Section.level 1 ×ˢ spatialSphere) : 0 < evalQ m p := by
    have ha : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere] using hx.2.1
    have hb : p.2 ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
    exact h.spatial _ (covers h hx.1.2).1 (coords p.2) hx.2.2
      (fun he => hb (coords.injective (he.trans (map_zero _).symm)))
  have hc := (continuous_eval hs hi).div
    (continuous_eval (region_patch h).hg (covers h)) (fun p hx => (hp p hx).ne')
  obtain ⟨C,hC⟩ := ((Section.compact_level 1).prod compact_spatial).exists_bound_of_continuousOn hc
  have hu {x : Vec5} (hx : x ∈ horizon) {v : Vec5} (hv : v ∈ spatialSphere) :
      |bilinForm5 (H x) v v| ≤ C * bilinForm5 (m x) v v := by
    have hy : (zeroTime x,v) ∈ Section.level 1 ×ˢ spatialSphere :=
      ⟨⟨time_zero x,(zero_radius _).trans hx⟩,hv⟩
    have hz := hC _ hy
    rw [Real.norm_eq_abs,Pi.div_apply,abs_div,abs_of_pos (hp _ hy),div_le_iff₀ (hp _ hy)] at hz
    simpa only [evalQ,m,zeroTime,ht x (hi hx),invariant_metric h (covers h hx)] using hz
  refine ⟨C,fun x hx u h₀ => ?_⟩
  by_cases hz : u = 0
  · simp [hz,bilinForm5]
  let v := ‖u‖⁻¹ • u
  have hv : v ∈ spatialSphere := by
    refine ⟨?_,?_⟩
    · simp [v,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    · simp [v,h₀]
  have he : u = ‖u‖ • v := by
    rw [show v = ‖u‖⁻¹ • u from rfl,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
  have ha := mul_le_mul_of_nonneg_left (hu hx hv) (mul_self_nonneg ‖u‖)
  have eq (A : Matrix I I ℝ) : bilinForm5 A u u = ‖u‖ * (‖u‖ * bilinForm5 A v v) := by
    rw [← bilinForm5_smul_right,← bilinForm5_smul_left,← he]
  rw [eq (H x),eq ((g ∘ coords) x),abs_mul,abs_mul,abs_of_nonneg (norm_nonneg u)]
  change _ ≤ C * (‖u‖ * (‖u‖ * bilinForm5 (m x) v v))
  linarith only [ha]

namespace Factor
variable {N Z : VecField5} {T : Affine (g ∘ coords) G N} {k : ℕ}

theorem bound (a : T.Factor Z (k+1) H) (d : T.Adapted Z) (h : StationaryVacuum g G) :
    ∃ C : ℝ, ∀ x ∈ horizon, ∀ u, fderiv ℝ radius x u = 0 →
      |bilinForm5 (H x) u u| ≤ C * bilinForm5 ((g ∘ coords) x) u u := by
  have ht : TimeInvariant T.region (g ∘ coords) :=
    TimeInvariant.metric h (T.inside.trans inter_subset_left)
  obtain ⟨C,hC⟩ := spatial_bound h T.contains a.smooth (a.stationary d ht)
  refine ⟨C,fun x hx u hu => ?_⟩
  let c := u 0 / Z x 0
  have hs : (u - c • Z x) 0 = 0 := by
    rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (d.seed.pos _ hx).ne',sub_self]
  have hv : ∀ y ∈ T.region, ∀ i j, ricci5 (g ∘ coords) y i j = 0 :=
    fun _ hy => h.toIK.ricci_zero _ (T.inside hy).1
  have cancel (A : Matrix I I ℝ) (ha : A.IsSymm) (hb : bilinForm5 A (Z x) u = 0)
      (hc : bilinForm5 A (Z x) (Z x) = 0) :
      bilinForm5 A (u - c • Z x) (u - c • Z x) = bilinForm5 A u u := by
    rw [LC.sub_left,LC.sub_right,LC.sub_right,bilinForm5_smul_left,bilinForm5_smul_left,
      bilinForm5_smul_right,bilinForm5_smul_right,bilinForm5_symm ha u (Z x),hb,hc]
    ring
  have hi := hC _ hx _ hs
  rw [cancel _ (a.symmetric d.seed.patch (T.contains hx)) (a.kernel d hv hx u) (a.kernel d hv hx _),
    cancel _ (d.seed.patch.hs _ (T.contains hx)) ((d.seed.tangent_iff hx _).mp hu)
      ((d.seed.tangent_iff hx _).mp (d.seed.tangent _ hx))] at hi
  exact hi

end Factor

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
