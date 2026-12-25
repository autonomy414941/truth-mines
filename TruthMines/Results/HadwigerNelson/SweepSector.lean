module

public import TruthMines.Results.HadwigerNelson.RampFit
public import TruthMines.Results.HadwigerNelson.WaveMesh

/-!
# Passing from the layers to the angular cost of a star

Integrate the minorants on both sides of the cut and subtract them
from the piecewise affine bound on the ordinary single-choice cost.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.Results.HadwigerNelson.Grid.Mesh

def discounts (S : Finset ℝ) (z : Mesh) (t u : ℝ) : ℝ :=
  sideSaving S false (val z.w) z.interpolant t u +
    sideSaving S true (val z.w) z.interpolant t u

variable {z : Mesh} {S : Finset ℝ} {M : ℝ} {f : ℝ → ℝ → ℝ}

theorem minorant_le (hz : z.Valid) {i : ℕ} (hi : i < z.n)
    (hm : Measurable fun x : ℝ × ℝ => f x.1 x.2) (hb : ∀ t u, |f t u| ≤ M)
    (hf : ∀ t ∈ Icc (1/4:ℝ) (3/8), ∀ u ∈ Icc (0:ℝ) sweepDepth, f t u ≤ discounts S z t u)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..sweepDepth, f ((z.part i).t v) u) ≤ (z.part i).slack z.w hz.wave S v := by
  have hp := slab hz.blocks hi
  have ht := hp.t_range hv
  have hc := hp.cut hv
  let t := (z.part i).t v
  let w := val z.w
  let r := (z.part i).r v
  have hl := saved_slice S ht.1 (by linarith [ht.2]) hc.right depth_pos.le
    (by unfold sweepDepth; linarith [hc.width, hc.left])
  have hr := saved_slice S (by linarith [ht.2] : 1/4 ≤ 3/4-t) (by linarith [ht.1])
    (by linarith [hc.left] : 867/1000 ≤ w-(w-r)) depth_pos.le
    (by unfold sweepDepth; linarith [hc.width, hc.right])
  refine le_trans ?_ ((add_le_add hl hr).trans (Profile.slack_ge hz.wave S hp hv rfl (hz.radius hi hv)))
  rw [← intervalIntegral.integral_add (ii_slice ..) (ii_slice ..)]
  apply intervalIntegral.integral_mono_on depth_pos.le (ii_section hm hb _)
    ((ii_slice ..).add (ii_slice ..))
  intro u hu
  have he := hf _ ht _ hu
  rw [discounts, sideSaving, sideSaving, interpolant_eq hz.positive i hv] at he
  exact he

theorem cost_part (hz : z.Valid) {i : ℕ} (hi : i < z.n)
    (hm : Measurable fun x : ℝ × ℝ => f x.1 x.2) (hb : ∀ t u, |f t u| ≤ M)
    (hf : ∀ t ∈ Icc (1/4:ℝ) (3/8), ∀ u ∈ Icc (0:ℝ) sweepDepth, f t u ≤ discounts S z t u) :
    (∫ t in val (z.node i)..val (z.node (i+1)), hz.wave.row S t) +
    (∫ t in val (z.node i)..val (z.node (i+1)), ∫ u in (0:ℝ)..sweepDepth, f t u) ≤
      S.card * (val z.step * (val ((z.part i).total z.w) / 2)) := by
  let p := z.part i
  have he : val p.b - val p.a = val z.step := by
    change val (z.node (i+1)) - val (z.node i) = _
    rw [val_next, add_sub_cancel_left]
  have hs : (∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..sweepDepth, f (p.t v) u) ≤ p.reserve z.w hz.wave S := by
    apply intervalIntegral.integral_mono_on (zero_le_one' ℝ)
      (ii_rectangle hm hb (g := p.t) (by unfold Profile.t; fun_prop) _ _)
      (Profile.ii_slack ..)
    exact fun v hv => minorant_le hz hi hm hb hf hv
  change (∫ t in val p.a..val p.b, hz.wave.row S t) +
    (∫ t in val p.a..val p.b, ∫ u in (0:ℝ)..sweepDepth, f t u) ≤ _
  rw [Profile.area_eq hz.wave S p z.w, integral_mix_mul, he]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hs (val_nonneg _)) _).trans_eq (by ring)

theorem cost_sum (hz : z.Valid)
    (hm : Measurable fun x : ℝ × ℝ => f x.1 x.2) (hb : ∀ t u, |f t u| ≤ M)
    (hf : ∀ t ∈ Icc (1/4:ℝ) (3/8), ∀ u ∈ Icc (0:ℝ) sweepDepth, f t u ≤ discounts S z t u)
    {n : ℕ} (hn : n ≤ z.n) :
    (∫ t in (1/4:ℝ)..val (z.node n), hz.wave.row S t) +
    (∫ t in (1/4:ℝ)..val (z.node n), ∫ u in (0:ℝ)..sweepDepth, f t u) ≤
      S.card * (val z.step * (val (z.total n) / 2)) := by
  induction n with
  | zero => simp [total, val_node]
  | succ n ih =>
    have hi := ii_rectangle hm hb (g := fun t => t) measurable_id
    rw [← intervalIntegral.integral_add_adjacent_intervals (hz.wave.ii_row S (f := fun t => t) measurable_id _ (val (z.node n)))
      (hz.wave.ii_row S (f := fun t => t) measurable_id _ _), ← intervalIntegral.integral_add_adjacent_intervals
        (hi _ (val (z.node n))) (hi _ _), total, val_add, add_div, mul_add, mul_add,
        add_add_add_comm]
    exact add_le_add (ih (by omega)) (cost_part hz hn hm hb hf)

theorem sector_with (hz : z.Valid) {A B : ℝ}
    (ha : Earns (sideSaving S false (val z.w) z.interpolant) A)
    (hc : Earns (sideSaving S true (val z.w) z.interpolant) B) :
    hz.wave.sector S + (A+B) ≤ S.card * z.estimate := by
  obtain ⟨f, M, hm, hb, hf, he⟩ := ha.add (γ := discounts S z) hc (fun _ _ _ _ => le_rfl) le_rfl
  have hh := cost_sum hz hm hb hf le_rfl
  rw [hz.stop, val_threeEighths] at hh
  exact (add_le_add_right he _).trans hh

end TruthMines.Results.HadwigerNelson.Grid.Mesh
