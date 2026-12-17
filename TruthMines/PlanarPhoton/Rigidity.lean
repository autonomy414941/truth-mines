import TruthMines.PlanarPhoton.Photon

/-!
# Rigidity at the minimum

Equality implies constancy of almost every column of the angular kernel.
One nonzero constant column determines a circle containing the curve.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

open Complex

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)
include h

private theorem columns (he : photonNumber z = 2 * π^2) :
    ∀ᵐ y ∂unit, ∀ᵐ x ∂unit, angle z x y = h.KT oneVec y := by
  rw [photon_iterated h] at he
  obtain ⟨ι, b, hb⟩ := (h.trace_bound h.negative).2 (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
  let := basis_countable b
  let k := fun y x => angle z x y
  have hk : Sq k := Sq.transpose (k := angle z) h.angle_mem
  have ha (i : ι) : ∀ᵐ y ∂unit, Sq.action k (center (b i)) y = 0 := by
    have hu : ⇑(Sq.op hk (center (b i))) =ᵐ[unit] fun _ => 0 := by
      change ⇑(h.KT (center (b i))) =ᵐ[unit] _
      rw [hb]
      exact Lp.coeFn_zero _ _ _
    exact (Sq.op_apply hk _).symm.trans hu
  filter_upwards [Sq.row_mem hk, ae_all_iff.mpr ha, Sq.op_apply hk oneVec] with y hy hy' eq
  let r := hy.toLp _
  have eq' : h.KT oneVec y = ⟪r,oneVec⟫_ℝ := eq.trans (inner_toLp hy _).symm
  have hr : center r = 0 := by
    apply b.repr.injective
    ext i
    rw [map_zero, b.repr_apply_apply, ← center_symm, real_inner_comm]
    exact (inner_toLp hy _).trans (hy' i)
  have hc : r = h.KT oneVec y • oneVec := by
    rw [eq']
    exact sub_eq_zero.mp ((center_apply r).symm.trans hr)
  have val : ⇑r =ᵐ[unit] fun _ => h.KT oneVec y := by
    rw [hc]
    filter_upwards [Lp.coeFn_smul (h.KT oneVec y) oneVec, one_val] with x a u
    rw [a, Pi.smul_apply, u, smul_eq_mul, mul_one]
  exact hy.coeFn_toLp.symm.trans val

private theorem nonzero_column (he : photonNumber z = 2 * π^2) :
    ∃ (y a : ℝ), y ∈ Ioc (0:ℝ) 1 ∧ a ≠ 0 ∧ ∀ᵐ x ∂unit, angle z x y = a := by
  obtain ⟨c,hc,rows⟩ := h.rows
  by_contra fail
  have e : h.KT oneVec = 0 := by
    apply Lp.ext
    filter_upwards [h.columns he, in_unit, Lp.coeFn_zero ℝ 2 unit] with y hy iy hz
    rw [hz, Pi.zero_apply]
    exact by_contra fun ne => fail ⟨y, _, iy, ne, hy⟩
  have a := h.adj oneVec oneVec
  rw [e, inner_zero_right, h.K_one rows, real_inner_smul_left, one_one, mul_one] at a
  nlinarith [Real.pi_pos]

omit h in
private theorem ratio_im (v d : ℂ) : (v/d).im = ⟪d,-I*v⟫_ℝ / ‖d‖^2 := by
  rw [Complex.inner, div_im, Complex.sq_norm, mul_re, conj_re, conj_im, neg_mul, neg_re,
    neg_im, I_mul_re, I_mul_im]
  ring

omit h in
private theorem column_circle (d v : ℂ) {a : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (e : (v/d).im = a) :
    ‖d - (2*a)⁻¹ • (-I*v)‖ = ‖(2*a)⁻¹ • (-I*v)‖ := by
  rw [ratio_im, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))] at e
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, e]
  field_simp
  ring

theorem on_circle (he : photonNumber z = 2 * π^2) :
    ∃ (o : ℂ) (r : ℝ), 0 < r ∧ ∀ t ∈ Ioc (0:ℝ) 1, ‖z t-o‖ = r := by
  obtain ⟨y,a,hy,ha,eq⟩ := h.nonzero_column he
  let v := (2*a)⁻¹ • (-I * deriv z y)
  have nz : v ≠ 0 := smul_ne_zero (inv_ne_zero (mul_ne_zero (by norm_num) ha))
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (h.regular _))
  refine ⟨z y-v, ‖v‖, norm_pos_iff.mpr nz, ?_⟩
  apply Measure.eqOn_Ioc_of_ae_eq volume _
    (h.cont.sub continuous_const).norm.continuousOn continuousOn_const
  filter_upwards [eq, in_unit, unit.ae_ne y] with x hx ix hn
  have hd : z y-z x ≠ 0 := sub_ne_zero.mpr (fun e => hn (h.inj ix hy e.symm))
  rw [Pi.sub_apply, show z x - (z y-v) = -((z y-z x)-v) by abel, norm_neg]
  exact column_circle _ _ ha hd hx

end Curve

end TruthMines.PlanarPhoton
