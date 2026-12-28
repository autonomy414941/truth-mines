module

public import TruthMines.Results.WeylBlackLens.BoundaryFlow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A vanishing derivative gives sublinear growth and negligible bounded shifts
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f d : ℝ → E}

theorem small_of_small_rate (hd : ∀ᶠ x in atTop, HasDerivAt f (d x) x)
    (ht : Tendsto d atTop (𝓝 0)) : Tendsto (fun x => x⁻¹ • f x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := half_pos hε
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and (hd.and
    ((Metric.tendsto_nhds.mp ht) _ hp)))
  have h₀ := (ha a le_rfl).1
  have he := (tendsto_const_nhds (x := ‖f a‖)).div_atTop (tendsto_id (x := atTop))
  filter_upwards [eventually_ge_atTop a,he.eventually_lt_const hp] with x hx hg
  have hr := h₀.trans_le hx
  have hl := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := d) (fun t ht => (ha t ht).2.1.hasDerivWithinAt)
    (fun t ht => (show ‖d t‖ < ε/2 by simpa using (ha t ht).2.2).le)
    (show a ∈ Ici a from le_rfl) (show x ∈ Ici a from hx)
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_lt_iff₀ hr]
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hx)] at hl
  change ‖f a‖/x < ε/2 at hg
  rw [div_lt_iff₀ hr] at hg
  nlinarith [norm_sub_norm_le (f x) (f a)]

theorem shift_nonneg (hd : ∀ᶠ x in atTop, HasDerivAt f (d x) x)
    (ht : Tendsto d atTop (𝓝 0)) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun x => f (x+a) - f x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < a+1 := by linarith
  have he := div_pos hε hp
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hd.and (Metric.tendsto_nhds.mp ht _ he))
  filter_upwards [eventually_ge_atTop u] with x hx
  have hl := (convex_Ici u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := d) (fun t ht => (hu t ht).1.hasDerivWithinAt)
    (fun t ht => (show ‖d t‖ < ε/(a+1) by simpa using (hu t ht).2).le)
    (show x ∈ Ici u from hx) (show x+a ∈ Ici u by exact hx.trans (le_add_of_nonneg_right ha))
  rw [add_sub_cancel_left,Real.norm_of_nonneg ha] at hl
  rw [dist_zero_right]
  apply hl.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  linarith

theorem slow_shift (hd : ∀ᶠ x in atTop, HasDerivAt f (d x) x)
    (ht : Tendsto d atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun x => f (x+a) - f x) atTop (𝓝 0) := by
  rcases le_total 0 a with h|h
  · exact shift_nonneg hd ht h
  have hs : Tendsto (fun x => x+a) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  simpa [Function.comp_def] using! ((shift_nonneg hd ht (neg_nonneg.mpr h)).comp hs).neg

end

/-! ## Sublinear growth of the outer primitives -/

namespace Line

variable {c : Line} {w : Weyl} {S : Finset ℝ} {k : ℝ}

theorem scaled_axis {i : Fin 3} (d : End) (hi : i ≠ d.index) (r : ℝ) (M : Mat) :
    scaled d.axis r M i d.index = r * M i d.index := by
  simp [scaled,dilate,End.axis,End.unit,Matrix.add_mul,Matrix.mul_add,
    vecMulVec_mul,mul_vecMulVec,vecMulVec_apply,
    hi]
  ring

theorem Raw.slow_rate (h : c.Raw w S) (k : ℝ) (d : End) {i : Fin 3}
    (hi : i ≠ d.index) :
    Tendsto (fun r => (c.outer d).db (k+d.sign*r) i) atTop (𝓝 0) := by
  have hs : Tendsto (fun r : ℝ => (r,(1:ℝ))) atTop (atTop ×ˢ 𝓝[Icc 0 1] 1) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin (right_mem_Icc.mpr zero_le_one))
  have hu := ((h.flat.currents k d 1 (right_mem_Icc.mpr zero_le_one)).1).comp hs
  have hl := elem_limit hu i d.index
  simp only [Function.comp_def,axisPoint,halfTan,sub_self,
    zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_smul,zero_add,add_zero] at hl
  have ha : d.axis i d.index = 0 := by
    simp [End.axis,End.unit,vecMulVec_apply,hi]
  simp only [Matrix.smul_apply,smul_eq_mul,ha,mul_zero] at hl
  have he := (hl.div_atTop (tendsto_id (α := ℝ) (x := atTop))).div_const (-2)
  rw [zero_div] at he
  apply he.congr'
  filter_upwards [(d.to_far k).eventually (h.outer_regular d),eventually_gt_atTop 0] with r hr ht
  obtain ⟨hn,hc⟩ := h.endFrame d
  rw [scaled_axis d hi,hr.twist,hn,hc]
  simp [End.unit,vecMulVec_apply,hi]
  field_simp

theorem Raw.slow (h : c.Raw w S) (k : ℝ) (d : End) {i : Fin 3}
    (hi : i ≠ d.index) :
    ∃ g, (∀ᶠ r in atTop, HasDerivAt (fun x => c.atEnd k d x i) (g r) r) ∧
      Tendsto g atTop (𝓝 0) := by
  refine ⟨fun r => d.sign * (c.outer d).db (k+d.sign*r) i,?_,
    by simpa using! (h.slow_rate k d hi).const_mul d.sign⟩
  filter_upwards [(d.to_far k).eventually (h.outer_regular d)] with r hr
  have hh : HasDerivAt (fun t => k+d.sign*t) d.sign r := by
    simpa using! ((hasDerivAt_id' r).const_mul d.sign).const_add k
  have he := (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r
    (hr.potential.scomp r hh)
  simpa [Function.comp_def,atEnd] using! he

theorem Raw.sublinear (h : c.Raw w S) (k : ℝ) (d : End) {i : Fin 3}
    (hi : i ≠ d.index) :
    Tendsto (fun r => c.atEnd k d r i / r) atTop (𝓝 0) := by
  obtain ⟨g,hd,ht⟩ := h.slow k d hi
  simpa only [smul_eq_mul,div_eq_inv_mul] using! small_of_small_rate hd ht

theorem Raw.translation (h : c.Raw w S) (k k' : ℝ) (d : End) {i : Fin 3}
    (hi : i ≠ d.index) :
    Tendsto (fun r => c.atEnd k' d r i - c.atEnd k d r i) atTop (𝓝 0) := by
  obtain ⟨g,hd,ht⟩ := h.slow k d hi
  apply (slow_shift hd ht (d.sign*(k'-k))).congr
  intro r
  rw [atEnd,show k+d.sign*(r+d.sign*(k'-k)) = k'+d.sign*r by
    cases d <;> simp [End.sign] <;> ring]
  rfl

end Line

/-! ## The three offsets are the same at every center of transport -/

namespace Line

variable {c : Line} {w : Weyl} {S : Finset ℝ} {k : ℝ}

theorem Raw.translate (h : c.Raw w S) {p q f : ℝ} (hc : c.Drift k p q f) (a : ℝ) :
    c.Drift a p q f where
  left := by
    have he := (h.translation k a .left (i := 0) (by norm_num [End.index])).add hc.left
    simpa using! he
  right := by
    have he := (h.translation k a .right (i := 0) (by norm_num [End.index])).add hc.right
    simpa using! he
  angle := by
    have hl := h.translation k a .left (i := 1) (by norm_num [End.index])
    have hr := h.translation k a .right (i := 2) (by norm_num [End.index])
    have he := (hl.sub hr).add hc.angle
    rw [sub_zero,zero_add] at he
    apply he.congr
    intro r
    ring

theorem Raw.offsets (h : c.Raw w S) : ∃ p q f, ∀ k, c.Drift k p q f := by
  let : End.right.far.NeBot := by unfold End.far; infer_instance
  obtain ⟨k,hk,_⟩ := (End.right.beyond S).exists
  obtain ⟨p,q,f,hc⟩ := h.drift_exists hk
  exact ⟨p,q,f,h.translate hc⟩

end Line

end

end TruthMines.Results.WeylBlackLens
