module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Geometry
public import TruthMines.YangMills4DPlaquetteCorrelationLength.PeriodicInfiniteVolumeLimit

/-!
# The six plaquettes incident to a spatial link at time one

Five weights involve only times one and two. The sixth is exactly the
Wilson kinetic coupling to the transported time-zero link. All orientations
are those of the original positive plaquette sum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
open MeasureTheory Filter
open scoped Matrix Topology

variable {N : ℕ}

namespace Incident

variable (e : Edge)

/-- Transverse direction together with the choice of a plaquette on either side. -/
abbrev Face := {j : Fin 4 // j ≠ e.val.2} × Bool

def crossing : Face e := (⟨0, Ne.symm e.property.2⟩, true)

def anchor (a : Face e) : SiteZ4 :=
  if a.2 then Function.update e.upper.1 a.1.val (e.upper.1 a.1.val - 1) else e.upper.1

def lo (a : Face e) : Fin 4 := min e.val.2 a.1.val
def hi (a : Face e) : Fin 4 := max e.val.2 a.1.val

theorem ordered (a : Face e) : lo e a < hi e a := by
  rcases lt_or_gt_of_ne a.1.property with h | h
  · simpa [lo, hi, min_eq_right h.le, max_eq_left h.le] using h
  · simpa [lo, hi, min_eq_left h.le, max_eq_right h.le] using h

theorem anchor_back (j : {k : Fin 4 // k ≠ e.val.2}) :
    shiftSiteZ4 (anchor e (j, true)) j.val = e.upper.1 := by
  funext i
  by_cases h : i = j.val
  · subst i
    simp [shiftSiteZ4, anchor]
  · simp [shiftSiteZ4, anchor, Function.update_of_ne h]

theorem anchor_crossing : anchor e (crossing e) = e.val.1 := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [anchor, crossing, Edge.upper, shiftSiteZ4]
  · simp [anchor, crossing, Edge.upper, shiftSiteZ4, Function.update_of_ne h]

private theorem anchor_later {a : Face e} (ha : a ≠ crossing e) :
    anchor e a 0 = 1 := by
  rcases a with ⟨j, b⟩
  cases b
  · exact e.upper_time
  · have hj : (0 : Fin 4) ≠ j.val := by
      intro h
      apply ha
      exact Prod.ext (Subtype.ext h.symm) rfl
    simp [anchor, Function.update_of_ne hj]

/-- Cost of an incident face before multiplication by the coupling. -/
def cost (a : Face e) (ω : InfiniteGaugeConfig N) : ℝ :=
  1 - (infinitePlaquetteHolonomy ω (anchor e a) (lo e a) (hi e a)).1.trace.re / N

theorem continuous_cost (a : Face e) : Continuous (cost (N := N) e a) := by
  have ht : Continuous fun ω : InfiniteGaugeConfig N =>
      (infinitePlaquetteHolonomy ω (anchor e a) (lo e a) (hi e a)).1.trace := by
    unfold Matrix.trace
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp
      ((continuous_apply i).comp (continuous_infinitePlaquetteHolonomy _ _ _).subtype_val)
  exact continuous_const.sub ((Complex.continuous_re.comp ht).div_const _)

private theorem shift_comm (x : SiteZ4) (i j : Fin 4) :
    shiftSiteZ4 (shiftSiteZ4 x i) j = shiftSiteZ4 (shiftSiteZ4 x j) i := by
  by_cases h : i = j
  · subst i
    rfl
  unfold shiftSiteZ4
  rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
  exact Function.update_comm h _ _ _

private theorem cyclic (x y : SUN N) :
    (x * y).1.trace.re = (y * x).1.trace.re := by
  change (x.1 * y.1).trace.re = (y.1 * x.1).trace.re
  rw [Matrix.trace_mul_comm]

private theorem holonomy_gauge (g : SiteZ4 → SUN N) (ω : InfiniteGaugeConfig N)
    (x : SiteZ4) (i j : Fin 4) :
    infinitePlaquetteHolonomy (gaugeTransformZ4 g ω) x i j =
      g x * infinitePlaquetteHolonomy ω x i j * (g x)⁻¹ := by
  unfold infinitePlaquetteHolonomy gaugeTransformZ4
  rw [shift_comm x i j]
  group

theorem gauge_cost (a : Face e) (g : SiteZ4 → SUN N) (ω : InfiniteGaugeConfig N) :
    cost e a (gaugeTransformZ4 g ω) = cost e a ω := by
  unfold cost
  rw [holonomy_gauge, cyclic, inv_mul_cancel_left]

theorem cost_crossing (u : InfiniteGaugeConfig N) :
    cost e (crossing e) u = 1 - (e.carried u * (u e.upper)⁻¹).1.trace.re / N := by
  have h0 : (0 : Fin 4) ≤ e.val.2 := Fin.zero_le _
  have hlo : lo e (crossing e) = 0 := min_eq_right h0
  have hhi : hi e (crossing e) = e.val.2 := max_eq_left h0
  unfold cost
  rw [anchor_crossing, hlo, hhi, ← re_trace_sun_inv]
  change 1 - ((u (e.val.1, 0) * u e.upper * (u (e.tip, 0))⁻¹ * (u e.val)⁻¹)⁻¹).1.trace.re / N =
    1 - (e.carried u * (u e.upper)⁻¹).1.trace.re / N
  rw [show (u (e.val.1, 0) * u e.upper * (u (e.tip, 0))⁻¹ * (u e.val)⁻¹)⁻¹ =
       (u e.val * u (e.tip, 0) * (u e.upper)⁻¹) * (u (e.val.1, 0))⁻¹ by group, cyclic]
  simp only [Edge.carried, mul_assoc]

private theorem later_cost {a : Face e} (ha : a ≠ crossing e)
    (u v : InfiniteGaugeConfig N) (h : ∀ p : LinkZ4, 1 ≤ p.1 0 → p.1 0 ≤ 2 → u p = v p) :
    cost e a u = cost e a v := by
  have ht := anchor_later e ha
  have h' (j : Fin 4) : 1 ≤ shiftSiteZ4 (anchor e a) j 0 ∧
      shiftSiteZ4 (anchor e a) j 0 ≤ 2 := by
    by_cases hj : j = 0
    · simp [shiftSiteZ4, hj, ht]
    · simp [shiftSiteZ4, Function.update_of_ne (Ne.symm hj), ht]
  unfold cost infinitePlaquetteHolonomy
  rw [h (anchor e a, lo e a) (by simp [ht]) (by simp [ht]),
    h (anchor e a, hi e a) (by simp [ht]) (by simp [ht]),
    h (shiftSiteZ4 (anchor e a) (lo e a), hi e a) (h' _).1 (h' _).2,
    h (shiftSiteZ4 (anchor e a) (hi e a), lo e a) (h' _).1 (h' _).2]

variable (β : ℝ)

def weight : C(InfiniteGaugeConfig N, ℂ) :=
  ⟨fun ω => Real.exp (-β * ∑ a : Face e, cost e a ω),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_cost e a)))⟩

def rest : C(InfiniteGaugeConfig N, ℂ) :=
  ⟨fun ω => Real.exp (-β * ∑ a ∈ Finset.univ.erase (crossing e), cost e a ω),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_cost e a)))⟩

theorem rest_ne (ω : InfiniteGaugeConfig N) : rest e β ω ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem weight_split (ω : InfiniteGaugeConfig N) :
    weight e β ω = kinetic β (e.carried ω) (ω e.upper) * rest e β ω := by
  simp only [weight, rest, ContinuousMap.coe_mk]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (crossing e)), mul_add,
    Real.exp_add, Complex.ofReal_mul, cost_crossing]
  rfl

theorem weight_ne (ω : InfiniteGaugeConfig N) : weight e β ω ≠ 0 := by
  rw [weight_split]
  exact mul_ne_zero (kinetic_ne_zero _ _ _) (rest_ne e β ω)

theorem gauge_weight : GaugeInvariant (weight (N := N) e β) := by
  intro g ω
  simp only [weight, ContinuousMap.coe_mk, gauge_cost]

theorem rest_window : DependsOnWindow 1 2 (rest (N := N) e β) := by
  intro u v h
  have he : (∑ a ∈ Finset.univ.erase (crossing e), cost e a u) =
      ∑ a ∈ Finset.univ.erase (crossing e), cost e a v :=
    Finset.sum_congr rfl fun _ ha => later_cost e (Finset.mem_erase.mp ha).1 u v h
  simp only [rest, ContinuousMap.coe_mk, he]

end Incident

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
