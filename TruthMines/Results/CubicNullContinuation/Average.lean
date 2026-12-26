/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.CubicNullContinuation

/-! Calculus on the two compactified coordinates, with no boundary terms. -/

theorem reduce_periods (u : Profile) (r x y : ℝ) :
    u.val (r, Int.fract x, Int.fract y) = u.val (r,x,y) := by
  have hx : Function.Periodic (fun s => u.val (r,s,Int.fract y)) 1 := by
    intro s
    simpa [ex] using u.property.2 ex (.inl rfl) (r,s,Int.fract y)
  have hy : Function.Periodic (fun t => u.val (r,x,t)) 1 := by
    intro t
    simpa [ey] using u.property.2 ey (.inr rfl) (r,x,t)
  have ax := hx.sub_int_mul_eq (x := x) ⌊x⌋
  have ay := hy.sub_int_mul_eq (x := y) ⌊y⌋
  simp only [Int.fract, mul_one] at ax ay ⊢
  exact ax.trans ay

theorem profile_bound (u : Profile) :
    ∃ C : ℝ, ∀ p : Point, p.1 ∈ Icc (0:ℝ) 1 → |ev p u| ≤ C := by
  let I := Icc (0:ℝ) 1
  have h : IsCompact (I ×ˢ I ×ˢ I) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn (reg u).continuous.continuousOn
  refine ⟨C, ?_⟩
  rintro ⟨r,x,y⟩ hr
  have hI (t : ℝ) : Int.fract t ∈ I := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  change |u.val (r,x,y)| ≤ C
  simpa only [Real.norm_eq_abs, reduce_periods] using
    hC (r,Int.fract x,Int.fract y) ⟨hr,hI x,hI y⟩

theorem along_r (u : Profile) (r x y : ℝ) :
    HasDerivAt (fun t => u.val (t,x,y)) ((dr u).val (r,x,y)) r := by
  have h : HasDerivAt (fun t => (t,x,y)) er r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const r (x,y))
  exact (reg' u _).hasFDerivAt.comp_hasDerivAt r h

theorem along_x (u : Profile) (r x y : ℝ) :
    HasDerivAt (fun t => u.val (r,t,y)) ((dx u).val (r,x,y)) x := by
  have h : HasDerivAt (fun t => (r,t,y)) ex x :=
    (hasDerivAt_const x r).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  exact (reg' u _).hasFDerivAt.comp_hasDerivAt x h

theorem along_y (u : Profile) (r x y : ℝ) :
    HasDerivAt (fun t => u.val (r,x,t)) ((dy u).val (r,x,y)) y := by
  have h : HasDerivAt (fun t => (r,x,t)) ey y :=
    (hasDerivAt_const y r).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  exact (reg' u _).hasFDerivAt.comp_hasDerivAt y h

private theorem under_integral {F G : ℝ → ℝ → ℝ}
    (hf : Continuous F.uncurry) (hg : Continuous G.uncurry)
    (hd : ∀ x y, HasDerivAt (fun t => F t y) (G x y) x) (x : ℝ) :
    HasDerivAt (fun t => ∫ y in (0:ℝ)..1, F t y) (∫ y in (0:ℝ)..1, G x y) x := by
  let S := Metric.closedBall x 1
  have hs : S ∈ 𝓝 x := Metric.closedBall_mem_nhds x zero_lt_one
  have hc : IsCompact (S ×ˢ Icc (0:ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have cf (a : ℝ) : Continuous (F a) := hf.comp (continuous_const.prodMk continuous_id)
  have cg (a : ℝ) : Continuous (G a) := hg.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) (μ := volume) hs
    (Eventually.of_forall fun a => (cf a).aestronglyMeasurable)
    ((cf x).intervalIntegrable _ _) (cg x).aestronglyMeasurable
    (Eventually.of_forall fun y hy a ha =>
      hC (a,y) ⟨ha, by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const (Eventually.of_forall fun y _ a _ => hd a y)).2

def row (u : Profile) (r x : ℝ) := ∫ y in (0:ℝ)..1, u.val (r,x,y)

theorem cont_y (u : Profile) (r x : ℝ) : Continuous (fun y => u.val (r,x,y)) :=
  (reg u).continuous.comp (by fun_prop : Continuous (fun y : ℝ => (r,x,y)))

theorem cont_row (u : Profile) : Continuous (row u).uncurry := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) y => u.val (p.1,p.2,y)) (μ := volume) ?_ 0 1
  exact (reg u).continuous.comp (by fun_prop :
    Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)))

theorem cont_x (u : Profile) (r : ℝ) : Continuous (row u r) :=
  (cont_row u).comp (continuous_const.prodMk continuous_id)

theorem row_dr (u : Profile) (r x : ℝ) :
    HasDerivAt (fun t => row u t x) (row (dr u) r x) r := by
  apply under_integral (F := fun a y => u.val (a,x,y))
    (G := fun a y => (dr u).val (a,x,y)) _ _ (fun a y => along_r u a x y)
  · exact (reg u).continuous.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1,x,p.2)))
  · exact (reg (dr u)).continuous.comp
      (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1,x,p.2)))

theorem row_dx (u : Profile) (r x : ℝ) :
    HasDerivAt (row u r) (row (dx u) r x) x := by
  apply under_integral (F := fun a y => u.val (r,a,y))
    (G := fun a y => (dx u).val (r,a,y)) _ _ (fun a y => along_x u r a y)
  · exact (reg u).continuous.comp (continuous_const.prodMk continuous_id)
  · exact (reg (dx u)).continuous.comp (continuous_const.prodMk continuous_id)


/-- The slice average viewed as an additive map for commuting finite sums. -/
def avg (r : ℝ) : Profile →+ ℝ where
  toFun f := ∫ x in (0:ℝ)..1, row f r x
  map_zero' := by
    change (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (0:ℝ)) = 0
    simp
  map_add' f g := by
    have h (x : ℝ) : row (f+g) r x = row f r x + row g r x :=
      intervalIntegral.integral_add ((cont_y f r x).intervalIntegrable _ _)
        ((cont_y g r x).intervalIntegrable _ _)
    simp only [h]
    exact intervalIntegral.integral_add ((cont_x f r).intervalIntegrable _ _)
      ((cont_x g r).intervalIntegrable _ _)

theorem avg_dr (u : Profile) (r : ℝ) :
    HasDerivAt (fun s => avg s u) (avg r (dr u)) r :=
  under_integral (cont_row u) (cont_row (dr u)) (row_dr u) r

theorem avg_dx (u : Profile) (r : ℝ) : avg r (dx u) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun x _ => row_dx u r x) ((cont_x (dx u) r).intervalIntegrable _ _)
  have he (y : ℝ) : u.val (r,1,y) = u.val (r,0,y) := by
    simpa [ex] using u.property.2 ex (.inl rfl) (r,0,y)
  change (∫ x in (0:ℝ)..1, row (dx u) r x) = 0
  rw [h]
  simp only [row, he, sub_self]

theorem avg_dy (u : Profile) (r : ℝ) : avg r (dy u) = 0 := by
  have h (x : ℝ) : row (dy u) r x = 0 := by
    have he : u.val (r,x,1) = u.val (r,x,0) := by
      simpa [ey] using u.property.2 ey (.inr rfl) (r,x,0)
    unfold row
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => along_y u r x y)
        ((cont_y (dy u) r x).intervalIntegrable _ _), he, sub_self]
  change (∫ x in (0:ℝ)..1, row (dy u) r x) = 0
  simp [h]

theorem avg_mul {u b : Profile} {r k : ℝ} (h : ∀ x y : ℝ, b.val (r,x,y) = k) :
    avg r (b*u) = k * avg r u := by
  have he (x : ℝ) : row (b*u) r x = k * row u r x := by
    change (∫ y in (0:ℝ)..1, b.val (r,x,y) * u.val (r,x,y)) = _
    simp only [h, intervalIntegral.integral_const_mul, row]
  change (∫ x in (0:ℝ)..1, row (b*u) r x) = _
  simp only [he, intervalIntegral.integral_const_mul]
  rfl

@[simp] theorem avg_cst (r k : ℝ) (u : Profile) :
    avg r (cst k * u) = k * avg r u := avg_mul fun _ _ => rfl

@[simp] theorem avg_radial (r : ℝ) (u : Profile) :
    avg r (radial * u) = r * avg r u := avg_mul fun _ _ => rfl

theorem avg_mono {r : ℝ} {u v : Profile} (h : ∀ x y : ℝ, ev (r,x,y) u ≤ ev (r,x,y) v) :
    avg r u ≤ avg r v := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((cont_x u r).intervalIntegrable _ _) ((cont_x v r).intervalIntegrable _ _)
  intro x _
  exact intervalIntegral.integral_mono_on zero_le_one
    ((cont_y u r x).intervalIntegrable _ _) ((cont_y v r x).intervalIntegrable _ _)
    (fun y _ => h x y)

theorem avg_nonpos {r : ℝ} {u : Profile} (h : ∀ x y : ℝ, ev (r,x,y) u ≤ 0) :
    avg r u ≤ 0 := (avg_mono (v := 0) h).trans_eq (map_zero _)

theorem avg_nonneg {r : ℝ} {u : Profile} (h : ∀ x y : ℝ, 0 ≤ ev (r,x,y) u) :
    0 ≤ avg r u := (map_zero (avg r)).symm.trans_le (avg_mono (u := 0) h)

theorem avg_sq_pos {r x y : ℝ} {u : Profile} (h : ev (r,x,y) u ≠ 0) :
    0 < avg r (u*u) := by
  have hI (t : ℝ) : Int.fract t ∈ Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hp : 0 < row (u*u) r (Int.fract x) := by
    have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (continuousOn_const (c := (0:ℝ)))
      (cont_y (u*u) r (Int.fract x)).continuousOn
      (fun t _ => mul_self_nonneg (u.val (r,Int.fract x,t)))
      ⟨Int.fract y, hI _, by
        change 0 < u.val (r,Int.fract x,Int.fract y) * u.val (r,Int.fract x,Int.fract y)
        rw [reduce_periods]
        exact mul_self_pos.mpr h⟩
    simpa only [intervalIntegral.integral_zero] using! hh
  have hn (s : ℝ) : 0 ≤ row (u*u) r s :=
    intervalIntegral.integral_nonneg zero_le_one
      (fun t _ => mul_self_nonneg (u.val (r,s,t)))
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuousOn_const (c := (0:ℝ))) (cont_x (u*u) r).continuousOn
    (fun t _ => hn t) ⟨Int.fract x, hI _, hp⟩
  simpa only [intervalIntegral.integral_zero] using! hh

end TruthMines.Results.CubicNullContinuation
