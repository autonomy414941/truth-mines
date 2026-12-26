module
public import TruthMines.Results.WilsonAdjointEdge.Labelling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Disjoint near-parallel events with one free direction per internal vertical link. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Gibbs


variable {L : ℕ+} {s : Finset (Vertex L)} {a : Finset Spin}

theorem same_labelling (ho : Ordered s) {r : ℝ} (ha : Spread (2*r) a)
    {c d : Code (tips s) a} {U : Config L}
    (hc : U ∈ hits (inside s) c r) (hd : U ∈ hits (inside s) d r) : c = d := by
  classical
  obtain ⟨h,hh⟩ := ho
  let diff := (tips s).filter fun x => assign c x ≠ assign d x
  have hem : diff = ∅ := by
    by_contra hne
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image diff h (Finset.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
    have hp : assign c e.1 = assign d e.1 := by
      by_cases h1 : e.1 ∈ tips s
      · by_contra h'
        exact (hh e he).not_ge (hmin _ (Finset.mem_filter.mpr ⟨h1,h'⟩))
      · simp [assign,h1]
    have low : 2*r ≤ dist (assign c (tip e)) (assign d (tip e)) := by
      apply ha.2 _ _ _ _ hn
      · rw [assign_in c _ hm]
        exact (c _).property
      · rw [assign_in d _ hm]
        exact (d _).property
    have hi := (Finset.mem_filter.mp he).1
    have h1 := (hits_mem.mp hc) e hi
    have h2 := (hits_mem.mp hd) e hi
    rw [← hp] at h2
    rw [← rot_dist (U e)] at low
    linarith [dist_triangle_left (rot (U e) (assign c (tip e)))
      (rot (U e) (assign d (tip e))) (assign c e.1)]
  funext x
  apply Subtype.ext
  have he : assign c x.val = assign d x.val := by
    by_contra h
    have ht : x.val ∈ diff := Finset.mem_filter.mpr ⟨x.property,h⟩
    simp [hem] at ht
  simpa [assign, x.property] using he

def aligned (s : Finset (Vertex L)) (a : Finset Spin) (r : ℝ) : Set (Config L) :=
  ⋃ c : Code (tips s) a, hits (inside s) c r

theorem aligned_meas (s : Finset (Vertex L)) (a : Finset Spin) (r : ℝ) :
    MeasurableSet (aligned s a r) :=
  MeasurableSet.iUnion fun c => hits_meas _ c _

theorem aligned_witness {U : Config L} {r : ℝ} (ha : Spread (2*r) a)
    (h : U ∈ aligned s a r) :
    ∃ v : Wave L, (∀ x, ‖v x‖ = 1) ∧ ∀ e ∈ inside s, dist (v e.1) (rot (U e) (v (tip e))) < r := by
  obtain ⟨c,hc⟩ := mem_iUnion.mp h
  exact ⟨assign c, assign_unit ha c, hits_mem.mp hc⟩

theorem aligned_mass (ho : Ordered s) {r : ℝ} (ha : Spread (2*r) a)
    (hr : 0 < r) (hr' : r ≤ 1) {β B : ℝ} (hb : β ∈ Icc 0 B) :
    (a.card : ℝ) ^ (tips s).card * (Real.exp (-(12*B)) * (r^2/32))^(inside s).card ≤
      (wilsonMeasure 2 (Period L) β).real (aligned s a r) := by
  let F := fun c : Code (tips s) a => hits (inside s) c r
  have hd : ∀ c d, c ≠ d → Disjoint (F c) (F d) := by
    intro c d h
    exact Set.disjoint_left.mpr fun _ hc he => h (same_labelling ho ha hc he)
  change _ ≤ (wilsonMeasure 2 (Period L) β).real (⋃ c, F c)
  rw [measureReal_iUnion_fintype (fun _ _ => hd _ _) (fun c => hits_meas _ c _)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun c _ =>
    (hits_prob ha (inside s) (c : Code (tips s) a) hr hr' hb).1
  simpa [code_card,F] using h

def seed (B : ℝ) := Real.exp (-(12*B)) / 32
def lowerRate (B r : ℝ) := seed B / 12 * (seed B * r^2)^3

theorem lowerRate_pos (B : ℝ) {r : ℝ} (hr : 0 < r) : 0 < lowerRate B r := by
  unfold lowerRate seed
  positivity

theorem aligned_lower (ho : Ordered s) {r : ℝ} (hr : 0 < r) (hr' : 2*r ≤ 1)
    (ha : Spread (2*r) a) (hc : ∀ v : Spin, ‖v‖ = 1 → ∃ u ∈ a, dist v u < 2*r)
    {β B : ℝ} (hb : β ∈ Icc 0 B) :
    (lowerRate B r)^s.card ≤ (wilsonMeasure 2 (Period L) β).real (aligned s a r) := by
  have h := net_card_lower (by positivity : 0 < 2*r) hr' ha hc
  apply le_trans _ (aligned_mass ho ha hr (by linarith) hb)
  have h0 : 0 ≤ B := hb.1.trans hb.2
  have hs : 0 < seed B := by unfold seed; positivity
  have hs' : seed B ≤ 1 := by
    have hh := Real.exp_le_one_iff.mpr (show -(12*B) ≤ 0 by linarith)
    unfold seed
    linarith
  have ht : seed B * r^2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ 1 by nlinarith) hs.le]
  have he : Real.exp (-(12*B)) * (r^2/32) = seed B * r^2 := by unfold seed; ring
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by positivity) ht (inside_card s)) (by positivity))
  rw [pow_add, ← mul_assoc, ← mul_pow, pow_mul, lowerRate, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ha' : seed B / 12 ≤ (a.card : ℝ) * (seed B * r^2) := by
    nlinarith [mul_le_mul_of_nonneg_left h hs.le]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) ha' (tips s).card)
  exact pow_le_pow_of_le_one (by positivity) (by linarith) (Finset.card_le_card (tips_sub s))

end Gibbs

end
end
end TruthMines.Results.WilsonAdjointEdge
