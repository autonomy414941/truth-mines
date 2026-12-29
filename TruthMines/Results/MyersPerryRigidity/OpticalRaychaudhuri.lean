module
public import TruthMines.Results.MyersPerryRigidity.OpticalTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Raychaudhuri on the null cylinder, for the unscaled gradient of the radius. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Multiplier
namespace Optics

variable {g : MetricField} {U : Set E} {x : Vec5}

def region (U : Set E) := coords ⁻¹' U ∩ Ref.domain

def normSq (m : Sym2Field5) := pair m radius radius
def speed (m : Sym2Field5) := radial (normSq m)
def expansion (m : Sym2Field5) (x : Vec5) := scalarBox m radius x - speed m x

theorem region_patch (h : StationaryVacuum g U) : Patch (g ∘ coords) (region U) :=
  patch h (h.toIK.isOpen_domain.inter Ref.open_ref) inter_subset_left

theorem region_radius (U : Set E) : ContDiffOn ℝ ∞ radius (region U) :=
  smooth_radius.mono inter_subset_right

theorem covers (h : StationaryVacuum g U) : horizon ⊆ region U :=
  fun x hx => ⟨h.covers _ (show radius x = 1 from hx).ge,
    zero_lt_one.trans_le (show radius x = 1 from hx).ge⟩

theorem cd_norm (h : StationaryVacuum g U) : ContDiffOn ℝ ∞ (normSq (g ∘ coords)) (region U) :=
  cd_pair (region_patch h) (region_radius _) (region_radius _)

theorem cd_speed (h : StationaryVacuum g U) : ContDiffOn ℝ ∞ (speed (g ∘ coords)) (region U) :=
  cd_radial (region_patch h) (region_radius _) (cd_norm h)

theorem cd_expansion (h : StationaryVacuum g U) :
    ContDiffOn ℝ ∞ (expansion (g ∘ coords)) (region U) :=
  (cd_box (region_patch h) (region_radius _)).sub (cd_speed h)

theorem null (h : StationaryVacuum g U) (hx : radius x = 1) :
    normSq (g ∘ coords) x = 0 := by
  rw [normSq,← normal_square (region_patch h) (covers h hx)]
  have hr := zero_lt_one.trans_le hx.ge
  have he := Comparison.norm_coord h (h.covers _ hx.ge) hr
  refine he.trans ?_
  change form (g (coords x))⁻¹ (Ref.n (coords x)) (Ref.n (coords x)) = 0
  have hz := h.null _ (show r (coords x) = 1 from hx)
  simp only [Ref.D_r (show 0 < r (coords x) from hr)] at hz
  exact hz

theorem speed_pos (h : StationaryVacuum g U) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : radius x = 1) : 0 < speed (g ∘ coords) x := by
  have he : EqOn (normSq (g ∘ coords)) (Comparison.radialNorm (g ∘ coords)) (region U) :=
    fun _ hy => (normal_square (region_patch h) hy).symm
  have hr : r (coords x) = 1 := hx
  unfold speed radial
  rw [cov_radius (zero_lt_one.trans_le hx.ge), dotProduct,Fin.sum_univ_succ (n := 4)]
  simp only [Ref.n_time,zero_mul,zero_add,cov,pd_congr (region_patch h).ho (covers h hx) he]
  refine lt_of_lt_of_eq (hi _ hx).2 (Finset.sum_congr rfl fun i _ => ?_)
  rw [Ref.n,ite_eq_right (Fin.succ_ne_zero i),hr,div_one]
  rfl

theorem gradient_slot (h : StationaryVacuum g U) (hx : radius x = 1) :
    of (Hess (g ∘ coords) radius x) *ᵥ grad (g ∘ coords) radius x =
      (speed (g ∘ coords) x/2) • cov radius x := by
  have hp := region_patch h
  have hu := covers h hx
  ext i
  have he := proportional hx (diff hp hu (cd_norm h)) (fun _ hy => null h hy) i
  unfold normSq at he
  rw [pd_pair hp hu (region_radius U) (region_radius U)] at he
  rw [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (by norm_num)]
  simp only [of_apply]
  simp only [mul_comm (grad _ _ _ _)] at he
  unfold speed normSq
  linarith only [he]

/-- The full transverse square, including the expansion contribution. -/
def screenSquare (m : Sym2Field5) (x : Vec5) :=
  (shape m radius x * shape m radius x).trace - 2*(speed m x/2)^2

theorem raychaudhuri (h : StationaryVacuum g U) (hx : radius x = 1) :
    let m := g ∘ coords
    pair m radius (expansion m) x = speed m x/2 * expansion m x - screenSquare m x := by
  have hp := region_patch h
  have hu := covers h hx
  have hr := region_radius U
  have he := bochner hp hu hr (h.toIK.ricci_zero _ hu.1)
  have hb := box_restriction hp hu hx hr (cd_norm h) (covers h) (fun _ hy => null h hy) (null h hx)
  dsimp only
  unfold expansion
  rw [pair_sub hp hu (cd_box hp hr) (cd_speed h)]
  unfold screenSquare speed normSq
  unfold normSq at hb
  linear_combination -he + hb/2

theorem optical_bound (h : StationaryVacuum g U) (hx : radius x = 1) :
    let m := g ∘ coords
    0 ≤ screenSquare m x ∧
      (screenSquare m x = 0 → ∀ X : E, cov radius x ⬝ᵥ X = 0 →
        form (of (Hess m radius x)) X X = 0) := by
  have hp := region_patch h
  have hu := covers h hx
  have he := screen_bound (hp.hs x hu) (hp.hd x hu) (h.spatial _ hu.1)
    (show ((g ∘ coords) x)⁻¹ *ᵥ cov radius x = grad (g ∘ coords) radius x from rfl)
    (null_cov _ _ (null h hx)) (unit_cov (zero_lt_one.trans_le hx.ge))
    (symm_Hess hp hu (region_radius _)) (gradient_slot h hx)
  exact ⟨sub_nonneg.mpr he.1,fun hz => he.2 (sub_eq_zero.mp hz)⟩

end Optics

end TruthMines.Results.MyersPerryRigidity
