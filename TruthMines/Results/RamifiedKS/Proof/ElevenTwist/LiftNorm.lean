module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.PointExpansion
public import Mathlib.Tactic.GCongr

/-!
# Pointwise lifting does not shrink the radius of convergence
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

variable {K : Type} [TopologicalSpace K] [CompactSpace K] {W : Subalgebra ℂ C(K,ℂ)}
  {n : ℕ} (F : PolyMap n)

def poly_lift (x : Fin n → W × W) : W :=
  (polynomial_lift_aux F Finset.univ x (by simp)).choose

theorem poly_lift_ev (x : Fin n → W × W) (k : K) :
    ev W k (poly_lift F x) = F (fun i => point k (x i)) :=
  (polynomial_lift_aux F Finset.univ x (by simp)).choose_spec k

theorem ev_ext {u v : W} (h : ∀ k, ev W k u = ev W k v) : u = v :=
  Subtype.ext (ContinuousMap.ext h)

def MForm (W : Subalgebra ℂ C(K,ℂ)) :
    MultilinearMap ℂ (fun _ : Fin n => W × W) W where
  toFun := poly_lift F
  map_update_add' x i v w := by
    apply ev_ext
    intro k
    rw [map_add,poly_lift_ev,poly_lift_ev,poly_lift_ev,point_update,point_update,point_update]
    have ha : point k (v+w) = point k v + point k w := by simp [point]
    rw [ha,F.map_update_add]
  map_update_smul' x i c v := by
    apply ev_ext
    intro k
    rw [map_smul,poly_lift_ev,poly_lift_ev,point_update,point_update]
    have hs : point k (c • v) = c • point k v := by simp [point]
    rw [hs,F.map_update_smul]

theorem mform_bound (x : Fin n → W × W) :
    ‖MForm F W x‖ ≤ ‖F‖ * ∏ i, ‖x i‖ := by
  apply ((MForm F W x).val.norm_le (by positivity)).mpr
  intro k
  change ‖ev W k (poly_lift F x)‖ ≤ _
  rw [poly_lift_ev]
  apply (F.le_opNorm _).trans
  gcongr with i
  exact point_bound k (x i)

def cform (W : Subalgebra ℂ C(K,ℂ)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => W × W) W :=
  (MForm F W).mkContinuous ‖F‖ (mform_bound F)

theorem cform_norm (W : Subalgebra ℂ C(K,ℂ)) : ‖cform F W‖ ≤ ‖F‖ :=
  (MForm F W).mkContinuous_norm_le (norm_nonneg F) (mform_bound F)

def liftSeries (W : Subalgebra ℂ C(K,ℂ)) (S : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) :
    FormalMultilinearSeries ℂ (W × W) W := fun n => cform (S n) W

theorem radius (W : Subalgebra ℂ C(K,ℂ)) (S : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) :
    S.radius ≤ (liftSeries W S).radius :=
  FormalMultilinearSeries.radius_le_of_le fun n => cform_norm (S n) W

theorem apply_lift (W : Subalgebra ℂ C(K,ℂ)) [CompleteSpace W] {f : ℂ × ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    ∃ G : W × W → W, AnalyticAt ℂ G 0 ∧
      ∀ᶠ x : W × W in 𝓝 0, ∀ k, ev W k (G x) = f (point k x) := by
  obtain ⟨S,r,hS⟩ := hf
  have hrad := hS.r_le.trans (radius W S)
  refine ⟨(liftSeries W S).sum,
    ((liftSeries W S).hasFPowerSeriesOnBall (hS.r_pos.trans_le hrad)).analyticAt,?_⟩
  filter_upwards [Metric.eball_mem_nhds (0:W × W) hS.r_pos] with x hx k
  have h₁ : x ∈ Metric.eball 0 (liftSeries W S).radius :=
    (Metric.mem_eball.mp hx).trans_le hrad
  have h₂ : point k x ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right] at hx ⊢
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (point_bound _ _)) hx
  have h₃ := (ev W k).hasSum ((liftSeries W S).hasSum h₁)
  have h₄ := hS.hasSum h₂
  rw [zero_add] at h₄
  apply h₃.unique
  convert h₄ using 1
  funext j
  exact poly_lift_ev (S j) (fun _ => x) k

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
