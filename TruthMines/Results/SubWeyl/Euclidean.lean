module

public import TruthMines.Results.SubWeyl.Radical

/-!
# Principal ideals and their norms

Round each coefficient of the quotient to the nearest integer. In the
remainder, the two squared errors enter with opposite signs. This gives
a strictly smaller norm and hence a generator by minimality.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.DiscEight

open Filter Topology Real Set

open QuadraticAlgebra

attribute [local instance] domain

private theorem rounding (x y : ℤ) (hy : y ≠ 0) :
    ∃ q : ℤ, |(x:ℝ)-q*(y:ℝ)| ≤ |(y:ℝ)|/2 := by
  have h : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  let q := round ((x:ℝ)/y)
  refine ⟨q,?_⟩
  rw [show (x:ℝ)-q*(y:ℝ) = ((x:ℝ)/y-q)*y by rw [sub_mul,div_mul_cancel₀ _ h],
    abs_mul,show |(y:ℝ)|/2 = (1/2)*|(y:ℝ)| by ring]
  exact mul_le_mul_of_nonneg_right (abs_sub_round _) (abs_nonneg _)

private theorem small_norm (z : R) {r : ℝ} (hr : 0 < r)
    (hr₁ : |(z.re:ℝ)| ≤ r/2) (hr₂ : |(z.im:ℝ)| ≤ r/2) :
    |(z.norm:ℝ)| < r^2 := by
  have hs := sq_le_sq' (abs_le.mp hr₁).1 (abs_le.mp hr₁).2
  have ht := sq_le_sq' (abs_le.mp hr₂).1 (abs_le.mp hr₂).2
  rw [norm_def]
  push_cast
  apply abs_lt.mpr
  constructor <;> nlinarith [sq_nonneg (z.im:ℝ),sq_nonneg (z.re:ℝ)]

theorem division (x y : R) (hy : y ≠ 0) :
    ∃ q : R, |(x-q*y).norm| < |y.norm| := by
  obtain ⟨m,hm⟩ := rounding (x*star y).re y.norm (norm_ne hy)
  obtain ⟨n,hn⟩ := rounding (x*star y).im y.norm (norm_ne hy)
  let q : R := ⟨m,n⟩
  have hp : 0 < |(y.norm:ℝ)| := abs_pos.mpr (by exact_mod_cast norm_ne hy)
  have hr : (x-q*y)*star y = x*star y - q*algebraMap ℤ R y.norm := by
    rw [sub_mul,mul_assoc,algebraMap_norm_eq_mul_star]
  have h := small_norm ((x-q*y)*star y) hp (by
    rw [hr]
    simpa only [re_sub,re_mul,algebraMap_re,algebraMap_im,mul_zero,add_zero,
      Int.cast_sub,Int.cast_mul,q] using hm) (by
    rw [hr]
    simpa only [im_sub,im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_add,add_zero,
      Int.cast_sub,Int.cast_mul,q] using hn)
  rw [map_mul,QuadraticAlgebra.norm_star,Int.cast_mul,abs_mul,pow_two] at h
  exact ⟨q,by exact_mod_cast (lt_of_mul_lt_mul_right h hp.le)⟩

theorem principal (I : Ideal R) : ∃ z : R, I = Ideal.span {z} := by
  classical
  by_cases h : I = ⊥
  · exact ⟨0,h.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm⟩
  let P := fun n : ℕ => ∃ z ∈ I, z ≠ 0 ∧ z.norm.natAbs = n
  have hP : ∃ n, P n := by
    obtain ⟨z,hz,hz'⟩ := (Submodule.ne_bot_iff I).mp h
    exact ⟨_,z,hz,hz',rfl⟩
  obtain ⟨z,hz,hz',he⟩ := Nat.find_spec hP
  refine ⟨z,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hz)⟩
  intro w hw
  obtain ⟨q,hq⟩ := division w z hz'
  have hr : w-q*z = 0 := by
    by_contra hn
    have hm := Nat.find_min' hP (m := (w-q*z).norm.natAbs)
      ⟨_,I.sub_mem hw (I.mul_mem_left q hz),hn,rfl⟩
    rw [← he] at hm
    have hi := Int.ofNat_le.mpr hm
    simp only [Int.natCast_natAbs] at hi
    exact hq.not_ge hi
  exact Ideal.mem_span_singleton.mpr ⟨q,(sub_eq_zero.mp hr).trans (mul_comm _ _)⟩

theorem pid : IsPrincipalIdealRing R := ⟨fun I => ⟨principal I⟩⟩

attribute [local instance] pid

theorem index_span (z : R) : index (Ideal.span {z}) = z.norm.natAbs := by
  let : Infinite R := Module.Free.infinite ℤ R
  rw [index,← Ideal.absNorm_apply,Ideal.absNorm_span_singleton,Algebra.norm_apply]
  exact congrArg Int.natAbs (det_toLinearMap_eq_norm z)

theorem index_real (z : R) :
    (index (Ideal.span {z}) : ℝ) = |x₁ z| * |x₂ z| := by
  rw [index_span,← abs_mul,← prod_norm,← Int.cast_abs]
  rw [← Int.natCast_natAbs,Int.cast_natCast]

end TruthMines.Results.SubWeyl.DiscEight
