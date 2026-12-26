module

public import TruthMines.Results.WeakNullPatchEnergy.Control
public import TruthMines.Results.WeakNullPatchEnergy.Cuts
public import TruthMines.Results.WeakNullPatchEnergy.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Localizing before averaging in the longitudinal direction -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Chart Optical

variable {g : Optical} {Y : Chart} {z : ℝ × Plane} {r : ℝ}

/-- Choose the longitudinal interval before any lower bound for the
time advance on that interval is invoked. -/
structure Window {g : Optical} {Y : Chart} (d : Data g Y) where
  r : ℝ
  hr : r ∈ Ioc (0 : ℝ) 1
  hi : IntegrableOn (fun p => d.restCost p ^ 2) (box r)
  hx : ∀ p ∈ box r, ∀ i ∈ ({ex, ey} : Set Plane), ∀ j ∈ ({ex, ey} : Set Plane),
    |g.Q p i j - g.Q (p.1,p.2.1,0) i j| ≤ (1 + g.size (p.1,p.2.1,0)) / 100

lemma window_exists (d : Data g Y) : Nonempty (Window d) := by
  obtain ⟨s, hs, hs'⟩ := d.rest_integrable
  obtain ⟨t, ht, ht'⟩ := d.cross (1/100) (by norm_num)
  refine ⟨⟨min s t, ⟨lt_min hs.1 ht.1, (min_le_left _ _).trans hs.2⟩,
    hs'.mono_set (box_mono (min_le_left _ _)), ?_⟩⟩
  intro p hp i hi j hj
  have hb := box_mono (min_le_right s t) hp
  exact (ht' p (box_slab ht.2 hb) hb.2.2 i hi j hj).trans_eq (by ring)

namespace Window

variable {d : Data g Y} (W : Window d)

lemma pos : 0 < W.r := W.hr.1
lemma le_one : W.r ≤ 1 := W.hr.2
lemma half_pos : 0 < W.r / 2 := by linarith [W.pos]
lemma half_lt : W.r/2 < W.r := by linarith [W.pos]

def η : ContDiffBump (0 : Plane) := ⟨W.r/2, W.r, W.half_pos, W.half_lt⟩
def ζ : ContDiffBump (0 : ℝ) := ⟨W.r/2, W.r, W.half_pos, W.half_lt⟩

lemma η_support : tsupport (W.η : Plane → ℝ) = disc W.r := W.η.tsupport_eq
lemma η_full {x : Plane} (hx : x ∈ disc (W.r/2)) : W.η x = 1 :=
  W.η.one_of_mem_closedBall hx
lemma ζ_full {u : ℝ} (hu : u ∈ seg (W.r/2)) : W.ζ u = 1 :=
  W.ζ.one_of_mem_closedBall (by simpa [ζ] using seg_iff.mp hu)
lemma ζ_neg : W.ζ (-W.r) = 0 :=
  W.ζ.zero_of_le_dist (by simp [abs_of_pos W.pos, ζ])
lemma ζ_pos : W.ζ W.r = 0 :=
  W.ζ.zero_of_le_dist (by simp [abs_of_pos W.pos, ζ])

lemma derivative_bounds : ∃ B : ℝ, 0 ≤ B ∧ (∀ u, |deriv W.ζ u| ≤ B) ∧
    (∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B) := by
  have hs : ContDiff ℝ ∞ (W.ζ : ℝ → ℝ) := W.ζ.contDiff
  have ht : ContDiff ℝ ∞ (W.η : Plane → ℝ) := W.η.contDiff
  obtain ⟨a, ha⟩ := W.ζ.hasCompactSupport.deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  obtain ⟨b, hb⟩ := (W.η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (ht.fderiv_right (m := ∞) (by simp)).continuous
  refine ⟨|a| + |b|, by positivity, fun u => (ha u).trans ?_, ?_⟩
  · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  intro x i hi
  change ‖fderiv ℝ (W.η : Plane → ℝ) x i‖ ≤ _
  apply (ContinuousLinearMap.le_opNorm _ i).trans
  rw [hi, mul_one]
  exact (hb x).trans ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg _)))

lemma slab_of (hz : z ∈ cut W.r) {u : ℝ} (hu : u ∈ seg W.r) :
    (z.1,z.2,u) ∈ slab := cut_slab W.le_one hz hu

lemma k_cont (hz : z ∈ cut W.r) :
    ContinuousOn (fun u => k Y (z.1,z.2,u)) (seg W.r) := by
  intro u hu
  exact ((smooth_k d.attach (W.slab_of hz hu)).continuousAt.comp (f := fun s => (z.1,z.2,s))
    (along_u z.1 z.2 u).continuousAt).continuousWithinAt

def mass (v : ℝ) (x : Plane) :=
  ∫ u in seg W.r, W.ζ u * k Y (v,x,u)

lemma mass_nonneg (hz : z ∈ cut W.r) : 0 ≤ W.mass z.1 z.2 :=
  setIntegral_nonneg (seg_compact _).measurableSet fun _ hu =>
    mul_nonneg W.ζ.nonneg (k_pos (d.unif _ (W.slab_of hz hu))).le

end Window
end TruthMines.Results.WeakNullPatchEnergy

