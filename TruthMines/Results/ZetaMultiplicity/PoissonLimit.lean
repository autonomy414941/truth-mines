module

public import TruthMines.Results.ZetaMultiplicity.PoissonComparison
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith

/-!
# Normalization of the local counting kernel

Comparisons at a fixed but arbitrarily large horizontal displacement,
transported back to distance two, identify the main term. All estimates
hold on sufficiently large product disks for each test height. This
avoids any interchange of an infinite zero sum and a growing Taylor sum.
-/

@[expose] public noncomputable section

open Filter Real
open scoped Topology

namespace TruthMines.ZetaMultiplicity

/-- First choose a sufficiently large height, then a sufficiently large
product radius depending on that height. -/
def highDisks : Filter (ℝ × ℝ) := atTop.curry atTop

theorem height_top : Tendsto Prod.fst highDisks (atTop : Filter ℝ) :=
  tendsto_fst.mono_left curry_le_prod

theorem disks_iff {p : ℝ × ℝ → Prop} :
    (∀ᶠ x in highDisks, p x) ↔ ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℝ in atTop, p (t, R) := Iff.rfl

private theorem error_top :
    Tendsto (fun n : ℕ => 8 / (2 + 2 * (n : ℝ))) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  simpa only [add_comm, Function.comp_def] using
    (affine_top (by norm_num : (0:ℝ) < 2) 2).comp (tendsto_natCast_atTop_atTop (R := ℝ))

variable (K : Type) [Field K] [NumberField K]

/-- At horizontal distance two, the Poisson sum has main term
`[K:ℚ] log t / 2` at every sufficiently large height. -/
theorem poisson_limit (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) :
    Tendsto (fun x : ℝ × ℝ =>
      tested (multiplicity K) x.2 (poissonTest 2 x.1) / log x.1) highDisks
        (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  let d : ℝ := Module.finrank ℚ K
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hh := (error_top.const_add 2).mul_const b
    obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (show (2 + (0:ℝ))*b < d by
      unfold d; linarith))).exists
    let a : ℝ := 2+2*n
    let r := 2 + 8/a
    have hr : 0 < r := by unfold r a; positivity
    have he : 0 < d - r*b := sub_pos.mpr hn
    obtain ⟨C,h⟩ := poisson_comparison K line (a := a) (by unfold a; linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))])
    obtain ⟨D,g⟩ := poisson_transport K line n
    rw [disks_iff]
    filter_upwards [eventually_ge_atTop (2:ℝ),
      (tendsto_log_atTop.const_mul_atTop he).eventually (eventually_gt_atTop (C+r*D))] with t ht hu
    filter_upwards [h t ht, g t ht] with R hc hg
    change b < tested (multiplicity K) R (poissonTest 2 t) / log t
    rw [lt_div_iff₀ (log_pos (by linarith))]
    apply lt_of_mul_lt_mul_left _ hr.le
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hr.le
    unfold r a d at *
    linarith [hc.2]
  · intro b hb
    have hh := error_top.const_sub 2
    obtain ⟨n,hn,hp⟩ := (((hh.mul_const b).eventually (lt_mem_nhds (show d < (2 - (0:ℝ))*b by
      unfold d; linarith))).and (hh.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2-0)))).exists
    let a : ℝ := 2+2*n
    let r := 2 - 8/a
    have hr : 0 < r := hp
    have he : 0 < r*b - d := sub_pos.mpr hn
    obtain ⟨C,h⟩ := poisson_comparison K line (a := a) (by unfold a; linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))])
    obtain ⟨D,g⟩ := poisson_transport K line n
    rw [disks_iff]
    filter_upwards [eventually_ge_atTop (2:ℝ),
      (tendsto_log_atTop.const_mul_atTop he).eventually (eventually_gt_atTop (C+r*D))] with t ht hu
    filter_upwards [h t ht, g t ht] with R hc hg
    change tested (multiplicity K) R (poissonTest 2 t) / log t < b
    rw [div_lt_iff₀ (log_pos (by linarith))]
    apply lt_of_mul_lt_mul_left _ hr.le
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp hg).2 hr.le
    unfold r a d at *
    linarith [hc.1]

end TruthMines.ZetaMultiplicity
