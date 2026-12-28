module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Mirror
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.IncidentWeight

/-!
# Positive plaquettes under diagonal reflection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology

variable {N : ℕ}

/-- Plaquette cost, with either ordering of the two positive directions. -/
def cost (x : SiteZ4) (j k : Fin 4) (u : InfiniteGaugeConfig N) : ℝ :=
  1 - (infinitePlaquetteHolonomy u x j k).1.trace.re / N

theorem cost_swap (x : SiteZ4) (j k : Fin 4) (u : InfiniteGaugeConfig N) :
    cost x j k u = cost x k j u := by
  have he : infinitePlaquetteHolonomy u x j k = (infinitePlaquetteHolonomy u x k j)⁻¹ := by
    simp [infinitePlaquetteHolonomy, mul_assoc]
  rw [cost, cost, he, re_trace_sun_inv]

theorem trace_cycle (a b : SUN N) : (a*b).1.trace.re = (b*a).1.trace.re := by
  change (a.1 * b.1).trace.re = (b.1 * a.1).trace.re
  rw [Matrix.trace_mul_comm]

private theorem trace_both (a b c d : SUN N) :
    (c⁻¹ * d⁻¹ * a * b).1.trace.re = (a * b * c⁻¹ * d⁻¹).1.trace.re := by
  rw [mul_assoc (c⁻¹*d⁻¹) a b, trace_cycle, mul_assoc (a*b)]

private theorem trace_first (a b c d : SUN N) :
    (a⁻¹ * d * c * b⁻¹).1.trace.re = (a * b * c⁻¹ * d⁻¹).1.trace.re := by
  rw [mul_assoc (a⁻¹*d), mul_assoc a⁻¹, trace_cycle a⁻¹,
    ← re_trace_sun_inv (a * b * c⁻¹ * d⁻¹)]
  simp [mul_assoc]

private theorem trace_second (a b c d : SUN N) :
    (c * b⁻¹ * a⁻¹ * d).1.trace.re = (a * b * c⁻¹ * d⁻¹).1.trace.re := by
  rw [trace_cycle _ d, ← re_trace_sun_inv (a * b * c⁻¹ * d⁻¹)]
  simp [mul_assoc]

def base (i : Fin 3) (x : SiteZ4) (j k : Fin 4) : SiteZ4 :=
  site i x - back i j - back i k

theorem cost_mirror (i : Fin 3) (x : SiteZ4) (j k : Fin 4) (u : InfiniteGaugeConfig N) :
    cost x j k (mirror i u) = cost (base i x j k) (perm i j) (perm i k) u := by
  unfold cost infinitePlaquetteHolonomy
  let y := base i x j k
  have h1 : site i x - back i j = y + back i k := by simp [y, base]
  have h2 : site i x - back i k = y + back i j := by unfold y base; abel
  have h3 : site i (shiftSiteZ4 x j) - back i k =
      y + (if reversed i j then 0 else unitStep (perm i j)) := by
    rw [shift_eq, site_add, site_unit, add_sub_right_comm, h2]
    by_cases h : reversed i j <;> simp [back, h]
  have h4 : site i (shiftSiteZ4 x k) - back i j =
      y + (if reversed i k then 0 else unitStep (perm i k)) := by
    rw [shift_eq, site_add, site_unit, add_sub_right_comm, h1]
    by_cases h : reversed i k <;> simp [back, h]
  simp only [mirror, edge, h1, h2, h3, h4]
  rw [shift_eq, shift_eq]
  rw [show base i x j k = y from rfl]
  by_cases hj : reversed i j <;> by_cases hk : reversed i k <;>
    simp only [hj, hk, ite_true, ite_false, back, add_zero, inv_inv]
  · rw [trace_both]
  · rw [trace_first]
  · rw [trace_second]

theorem height_base (i : Fin 3) (x : SiteZ4) (j k : Fin 4) :
    height i (base i x j k) = -height i x - rise i j - rise i k := by
  have sub (u v : SiteZ4) : height i (u-v) = height i u - height i v := by
    rw [eq_sub_iff_add_eq, ← height_add, sub_add_cancel]
  have hb (l : Fin 4) : height i (back i l) = rise i l := by
    have h0 : height i 0 = 0 := by simp [height]
    by_cases h : reversed i l <;> simp [back, height_unit, rise, h, h0]
  rw [base, sub, sub, height_site, hb, hb]

end TruthMines.LatticeSpectralCondition.Wilson
