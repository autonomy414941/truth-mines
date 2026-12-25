module

public import TruthMines.Results.DiffusionSingularity.Statement
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Filter Set Topology Real

variable {f g : ℝ → ℝ} {a b d x m : ℝ}

lemma at_left (ha : a < b) (hd : HasDerivWithinAt f d (Icc a b) a)
    (hm : ∀ y ∈ Icc a b, f y ≤ f a) : d ≤ 0 := by
  have he := hasDerivWithinAt_iff_tendsto_slope.mp
    (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ha))
  rw [show Ioi a \ {a} = Ioi a from
    Set.sdiff_singleton_eq_self (by simp)] at he
  apply le_of_tendsto he
  filter_upwards [Icc_mem_nhdsGT ha] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm y hy)) (sub_nonneg.mpr hy.1)

lemma at_right (ha : a < b) (hd : HasDerivWithinAt f d (Icc a b) b)
    (hm : ∀ y ∈ Icc a b, f y ≤ f b) : 0 ≤ d := by
  have he := hasDerivWithinAt_iff_tendsto_slope.mp
    (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT ha))
  rw [show Iio b \ {b} = Iio b from
    Set.sdiff_singleton_eq_self (by simp)] at he
  apply ge_of_tendsto he
  filter_upwards [Icc_mem_nhdsLT ha] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm y hy)) (sub_nonpos.mpr hy.2)

lemma max_curvature (hm : IsLocalMax f x) (hc : ContinuousAt f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra! h
  have hl := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hl,hm] with y hy hy'
    exact le_antisymm hy' hy
  have hh := he.deriv.deriv_eq
  rw [deriv_const',deriv_const] at hh
  exact h.ne' hh

lemma parabola (m x : ℝ) :
    HasDerivAt (fun y : ℝ => m*(1+y^2)) (2*m*x) x := by
  simp_rw [sq]
  apply ((((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).const_add 1).const_mul m).congr_deriv
  ring

/-- A positive spatial barrier rules out boundary contact even for
derivatives taken only from inside the spatial interval. -/
theorem contact_interior (hx : x ∈ Icc (-π) π) (hp : 0 < m)
    (hf : ∀ y, y = -π ∨ y = π → HasDerivWithinAt f 0 (Icc (-π) π) y)
    (hg : ∀ y, y = -π ∨ y = π → HasDerivWithinAt g 0 (Icc (-π) π) y)
    (hm : ∀ y ∈ Icc (-π) π, f y - g y - m*(1+y^2) ≤ f x - g x - m*(1+x^2)) :
    x ∈ Ioo (-π) π := by
  have hπ : -π < π := by linarith [pi_pos]
  constructor
  · rcases hx.1.eq_or_lt with he|he
    · subst x
      have hh := at_left hπ (((hf _ (.inl rfl)).sub (hg _ (.inl rfl))).sub
        (parabola m (-π)).hasDerivWithinAt) hm
      linarith [mul_pos hp pi_pos]
    · exact he
  · rcases hx.2.eq_or_lt with he|he
    · subst x
      have hh := at_right hπ (((hf _ (.inr rfl)).sub (hg _ (.inr rfl))).sub
        (parabola m π).hasDerivWithinAt) hm
      linarith [mul_pos hp pi_pos]
    · exact he

theorem contact_curvature (hx : x ∈ Ioo (-π) π)
    (hf : ∀ y ∈ Ioo (-π) π, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y)
    (hg : ∀ y ∈ Ioo (-π) π, DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ (deriv g) y)
    (hm : ∀ y ∈ Icc (-π) π, f y - g y - m*(1+y^2) ≤ f x - g x - m*(1+x^2)) :
    deriv (deriv f) x - deriv (deriv g) x ≤ 2*m := by
  let k := fun y => f y - g y - m*(1+y^2)
  have he (y) (hy : y ∈ Ioo (-π) π) :
      HasDerivAt k (deriv f y - deriv g y - 2*m*y) y :=
    (((hf y hy).1.hasDerivAt).fun_sub ((hg y hy).1.hasDerivAt)).fun_sub (parabola m y)
  have hk : IsLocalMax k x := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hm y (Ioo_subset_Icc_self hy)
  have hd : deriv k =ᶠ[𝓝 x] fun y => deriv f y - deriv g y - 2*m*y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (he y hy).deriv
  have hh := max_curvature hk (he x hx).continuousAt
  have hh' := (((hf x hx).2.hasDerivAt.fun_sub (hg x hx).2.hasDerivAt).fun_sub
    ((hasDerivAt_id' x).const_mul (2*m))).deriv
  rw [hd.deriv_eq, hh'] at hh
  linarith

end TruthMines.Results.DiffusionSingularity
