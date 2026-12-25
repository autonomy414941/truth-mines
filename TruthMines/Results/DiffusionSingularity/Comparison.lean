module

public import TruthMines.Results.DiffusionSingularity.Uniform
public import TruthMines.Results.DiffusionSingularity.Contact

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Set Real

variable {J : Type} [DecidableEq J] [Fintype J]
  {d : J → ℝ} {L : List (Exchange J)} {T s t x K M rate : ℝ} {u v : Evolution J}

def barrier (rate t x : ℝ) := exp (rate*t) * (1+x^2)

lemma barrier_pos (rate t x : ℝ) : 0 < barrier rate t x :=
  mul_pos (exp_pos _) (by positivity)

lemma barrier_deriv (M rate t x : ℝ) :
    HasDerivAt (fun r => M * barrier rate r x) (rate * (M * barrier rate t x)) t := by
  apply ((((hasDerivAt_id' t).const_mul rate).exp.mul_const (1+x^2)).const_mul M).congr_deriv
  unfold barrier
  ring

private lemma strict_estimate {r a b d : ℝ} (hd : 0 < d)
    (hr : K + 2*d < rate) (hm : 0 < M) (hra : r ≤ K * (M*barrier rate t x))
    (hxx : a - b ≤ 2*(M*exp (rate*t))) :
    d*a - d*b + r < rate * (M*barrier rate t x) := by
  have hh : M*exp (rate*t) ≤ M*barrier rate t x := by
    unfold barrier
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (mul_pos hm (exp_pos _)).le (by nlinarith [sq_nonneg x])
  have he := mul_lt_mul_of_pos_right hr (mul_pos hm (barrier_pos rate t x))
  have hs := mul_le_mul_of_nonneg_left (hxx.trans (mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ 2 by norm_num))) hd.le
  linarith

/-- At a positive maximum in a signed component, the time derivative is
too large for the PDE. The time may be the right end of the slab. -/
theorem exclude_contact (hu : ClassicalSolution d L T u) (hv : ClassicalSolution d L T v)
    (hd : ∀ i, 0 < d i) (h0 : ∀ i x, x ∈ Icc (-π) π → u i 0 x = v i 0 x)
    (hs : s < T) (hk : 0 ≤ K) (hL : FieldBound L u v s K)
    (hr : ∀ i, K + 2*d i < rate) (hm : 0 < M)
    (hb : ∀ p ∈ slab s, ‖snapshot u p - snapshot v p‖ ≤ M*barrier rate p.1 p.2)
    (ht : t ∈ Icc 0 s) (hx : x ∈ Icc (-π) π) (i : J)
    (he : u i t x - v i t x = M * barrier rate t x) : False := by
  have ht' : t ∈ Ioo 0 T := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2.trans_lt hs⟩
    rintro rfl
    rw [h0 i x hx,sub_self] at he
    exact (mul_pos hm (barrier_pos _ _ _)).ne he
  have hcomp (r y) (hr : r ∈ Icc 0 s) (hy : y ∈ Icc (-π) π) :
      u i r y - v i r y ≤ M * barrier rate r y :=
    (component_le _ i).trans (hb (r,y) ⟨hr,hy⟩)
  have hc : ∀ y ∈ Icc (-π) π, u i t y - v i t y - M*exp (rate*t)*(1+y^2) ≤
      u i t x - v i t x - M*exp (rate*t)*(1+x^2) := by
    intro y hy
    rw [he,barrier,mul_assoc M,mul_assoc M,sub_self]
    exact sub_nonpos.mpr (hcomp t y ht hy)
  have hx' := contact_interior hx (mul_pos hm (exp_pos _))
    (hu.neumann i t ht') (hv.neumann i t ht') hc
  have hxx := contact_curvature hx' (hu.space i t ht') (hv.space i t ht') hc
  have hdt := at_right ht'.1 (((hu.pde i t ht' x hx').fun_sub
      (hv.pde i t ht' x hx')).fun_sub (barrier_deriv M rate t x)).hasDerivWithinAt
    (fun y hy => by
      rw [he,sub_self]
      exact sub_nonpos.mpr (hcomp y x ⟨hy.1,hy.2.trans ht.2⟩ hx))
  have hre : field L (state u t x) i - field L (state v t x) i ≤ K*(M*barrier rate t x) :=
    (component_le _ i).trans ((hL (t,x) ⟨ht,hx⟩).trans
      (mul_le_mul_of_nonneg_left (hb (t,x) ⟨ht,hx⟩) hk))
  have hh := strict_estimate (hd i) (hr i) hm hre hxx
  linarith

end TruthMines.Results.DiffusionSingularity
