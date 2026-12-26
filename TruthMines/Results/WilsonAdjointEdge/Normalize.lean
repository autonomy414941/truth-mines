module
public import TruthMines.Results.WilsonAdjointEdge.Rare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Normalized spin directions on occupied vertices force simultaneous cap tests. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Gibbs

variable {L : ℕ+} {v : Wave L}

def unitPart (x : Spin) := ‖x‖⁻¹ • x

theorem unitPart_norm {x : Spin} (hx : 0 < ‖x‖) : ‖unitPart x‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hx)

theorem unitPart_smul (x : Spin) : ‖x‖ • unitPart x = x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x

theorem unitPart_dist {u w : Spin} (hu : 0 < ‖u‖) (hw : 0 < ‖w‖) (A : SUN 2) :
    ‖u‖ * dist (unitPart u) (rot A (unitPart w)) ≤ 2 * dist u (rot A w) := by
  have h : dist (‖w‖ • rot A (unitPart w)) (‖u‖ • rot A (unitPart w)) =
      |‖w‖ - ‖u‖| := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, rot_norm, unitPart_norm hw, mul_one,
      Real.norm_eq_abs]
  have he : dist (rot A w) (‖u‖ • rot A (unitPart w)) ≤ dist u (rot A w) := by
    rw [← rot_smul, unitPart_smul] at h
    have ht := abs_norm_sub_norm_le (rot A w) u
    rw [rot_norm, ← dist_eq_norm, dist_comm] at ht
    exact h.trans_le ht
  rw [← Real.norm_of_nonneg hu.le, ← dist_smul₀, unitPart_smul]
  linarith [dist_triangle u (rot A w) (‖u‖ • rot A (unitPart w))]

theorem forces {s A Y : Finset (Vertex L)} {t r x y : ℝ} {a : Finset Spin}
    {U : Config L} (hA : A ⊆ Y) (hY : Y ⊆ s) (ht : 0 < t) (hr : 0 < r)
    (hn : ∀ w : Spin, ‖w‖ = 1 → ∃ u ∈ a, dist w u < r)
    (hv : ∀ z ∈ Y, t < ‖v z‖)
    (he : ∀ e ∈ stars A, tip e ∈ Y ∧ dist (v e.1) (rot (U e) (v (tip e))) ≤ t*r)
    (hx : x ≤ A.card) (hy : (Y.card : ℝ) ≤ A.card + y) :
    U ∈ rare s a r x y := by
  classical
  have hprev (z : ↥Y) : ∃ u : ↥a, dist (unitPart (v z)) u.val < r := by
    obtain ⟨u,hu,he'⟩ := hn _ (unitPart_norm (ht.trans (hv _ z.property)))
    exact ⟨⟨u,hu⟩,he'⟩
  choose c hc using hprev
  have hdist (z : Vertex L) (hz : z ∈ Y) : dist (unitPart (v z)) (assign c z) < r := by
    rw [assign_in c z hz]
    exact hc ⟨z,hz⟩
  refine mem_iUnion₂.mpr ⟨A,Finset.mem_powerset.mpr (hA.trans hY),
    mem_iUnion₂.mpr ⟨Y,Finset.mem_powerset.mpr hY,?_⟩⟩
  rw [candidate, ite_eq_left (And.intro hx hy)]
  refine mem_iUnion.mpr ⟨c,hits_mem.mpr ?_⟩
  intro e he'
  have hz := hA (stars_mem.mp he')
  obtain ⟨hw,hb⟩ := he e he'
  let p := unitPart (v e.1)
  let q := rot (U e) (unitPart (v (tip e)))
  have hnorm : dist p q ≤ 2*r := by
    have hu := unitPart_dist (ht.trans (hv _ hz)) (ht.trans (hv _ hw)) (U e)
    apply (mul_le_mul_iff_right₀ (ht.trans (hv _ hz))).mp
    unfold p q
    nlinarith [mul_le_mul_of_nonneg_right (hv _ hz).le hr.le]
  have h1 : dist (assign c e.1) p < r := by rw [dist_comm]; exact hdist _ hz
  have h2 : dist q (rot (U e) (assign c (tip e))) < r := by
    rw [show q = _ from rfl, rot_dist]; exact hdist _ hw
  linarith [dist_triangle (assign c e.1) p q,
    dist_triangle (assign c e.1) q (rot (U e) (assign c (tip e)))]

end Gibbs

end
end
end TruthMines.Results.WilsonAdjointEdge
