module

public import TruthMines.Results.VacuumCurvatureContinuation.Temporal
public import TruthMines.Results.VacuumCurvatureContinuation.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform correction for a temporal gauge with finite curvature cost -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Average

variable {A B : Gauge} {F : V → ℝ} {R r t b : ℝ}

def expense (A : Gauge) (F : V → ℝ) (t : ℝ) :=
  2 * (4 * lineCost * moment (magnitude A) t + 128 * lineCost * cost F t) + 1

theorem Temporal.expense_bound (h : Temporal A F R) : Time.Budget R (expense A F) := by
  have hp := cost_positive
  exact (((h.bound.mul (by positivity : 0 ≤ 4*lineCost)).add
    (h.finite.mul (by positivity : 0 ≤ 128*lineCost))).mul (by norm_num : (0:ℝ) ≤ 2)).add
      (Time.constant h.finite.positive zero_le_one)

theorem Temporal.small (h : Temporal A F R) {D : ℝ} (hd : 0 < D) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ t ∈ Time.span r, D * (-t) * moment (magnitude A) t ≤ 1 := by
  obtain ⟨r,hr,hr',he⟩ := h.finite.tail (initialSize A R) (one_div_pos.mpr hd)
  refine ⟨r,hr,hr',fun t ht => ?_⟩
  rw [mul_assoc,mul_comm D,← le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left (h.column (Time.restrict hr' ht))
    (neg_pos.mpr ht.2).le).trans (he t ht)

theorem Temporal.control (h : Temporal A F R) (ht : t ∈ Time.span R)
    (hs : 512 * lineCost * (-t) * moment (magnitude A) t ≤ 1)
    (hr : ContDiff ℝ 1 B)
    (hb : ∀ x ∈ ball, B =ᶠ[𝓝 (location t x)] A) :
    Control B t (profile (magnitude A) t) (profile F t) := by
  refine ⟨ht.2,hr,profile_cont h.mag ht,profile_cont h.cont ht,
    fun x hx => le_of_eq (congrArg norm (hb x hx).eq_of_nhds),
    fun _ hx => h.sign _ (scaled_mem ht hx),?_,hs⟩
  intro x hx v u
  rw [field,curl,(hb x hx).fderiv_eq,(hb x hx).eq_of_nhds]
  exact h.field_le _ (scaled_mem ht hx) v u

def corrected (A : Gauge) (w : V → Col) (X : ℝ → ℝ) (p : V) : Prop :=
  ‖w p - pole‖ ≤ 1/16 ∧ ‖rate A w p‖ ≤ X (p 0)

theorem Temporal.on_strip (h : Temporal A F R) (hr : r ≤ R)
    (hs : ∀ t ∈ Time.span r, 512 * lineCost * (-t) * moment (magnitude A) t ≤ 1)
    (hb : b ∈ Time.span r) :
    ∃ w : V → Col, ContDiff ℝ 1 w ∧ ∀ p ∈ strip r b, corrected A w (expense A F) p := by
  have hc := strip_compact r hb.2
  obtain ⟨B,hB,he⟩ := extend hc (A := A) (fun _ hp => h.reg _ (cone_subset hr hp.1))
  obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuousOn (E := V →L[ℝ] End) (f := B) hB.continuous.continuousOn
  obtain ⟨n,hn⟩ := good_step c
  refine ⟨iter B n,iter_reg hB n,?_⟩
  intro p hp
  have ht : p 0 ∈ Time.span r := ⟨hp.1.1,hp.1.2.1⟩
  have hm (x : Space) (hx : x ∈ ball) : location (p 0) x ∈ strip r b :=
    ⟨scaled_mem ht hx,hp.2⟩
  have hu := h.control (Time.restrict hr ht) (hs _ ht) hB (fun _ hx => he _ (hm _ hx))
  obtain ⟨x,hx,hxp⟩ := represent hp.1
  have hq := hu.near n hx
  have hw := hu.rate_le (fun y hy => hc' _ (hm y hy)) n hx
  rw [hxp] at hq hw
  refine ⟨hq,?_⟩
  rw [rate,action,(he p hp).eq_of_nhds] at hw
  refine hw.trans ((add_le_add le_rfl hn).trans_eq ?_)
  unfold work expense cost moment
  ring

theorem Temporal.correction (h : Temporal A F R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ X : ℝ → ℝ, Time.Budget r X ∧
      ∀ b ∈ Time.span r, ∃ w : V → Col, ContDiff ℝ 1 w ∧ ∀ p ∈ strip r b, corrected A w X p := by
  obtain ⟨r,hr,hr',hs⟩ := h.small (mul_pos (by norm_num : (0:ℝ) < 512) cost_positive)
  exact ⟨r,hr,hr',_,h.expense_bound.cut hr hr',fun _ hb => h.on_strip hr' hs hb⟩

end Average

end TruthMines.Results.VacuumCurvatureContinuation
