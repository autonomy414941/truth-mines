module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumnGram

/-!
# Necessary conditions on a small excitation mass

At a proposed lower bound x on the adjacent correlation c, a column
Gram estimate L B may deteriorate by the factor (c/x)^2. Since t ≥ 2,
the limited information on c already suffices. In applications h is
the number of disjoint symmetry images of one electric sector.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn

open scoped InnerProductSpace

variable {t : ℕ} {L A B a g x c h s : ℝ}

/-- The spectral contribution of the columns is A. Their summed lower
bound can include an additive remainder g per column and a multiplicative
factor a on the forward contribution. -/
theorem necessary (ht : 2 ≤ t) (hL : 0 < L) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hx : g < x) (hc : x ≤ c) (hh : 0 < h)
    (hA : L * (c-g) ≤ a*A)
    (hG : A^t ≤ L^(t-2) * (L*B*(c/x)^2) * (s/h)) :
    h * L * (x-g)^t ≤ s * B * a^t := by
  have hx₀ := hg.trans_lt hx
  have hy : 1 ≤ c/x := (one_le_div hx₀).mpr hc
  have hy₀ : 0 < c/x := zero_lt_one.trans_le hy
  have he : (x-g)*(c/x) ≤ c-g := by
    rw [sub_mul, mul_div_cancel₀ _ hx₀.ne']
    linarith only [le_mul_of_one_le_right hg hy]
  have h₀ : 0 ≤ x-g := (sub_pos.mpr hx).le
  have he' := (mul_le_mul_of_nonneg_left he hL.le).trans hA
  have h₁ := pow_le_pow_left₀ (by positivity) he' t
  rw [mul_pow a] at h₁
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left hG (pow_nonneg ha _))
  have h₂ : L^t * (x-g)^t * (c/x)^t * h ≤
      a^t * (L^(t-2) * (L*B*(c/x)^2)) * s := by
    rw [mul_pow L, mul_pow, ← mul_assoc, ← mul_assoc (a^t), ← mul_div_assoc] at h₃
    exact (le_div_iff₀ hh).mp h₃
  apply le_of_mul_le_mul_right _ (show 0 < L^(t-2)*L*(c/x)^2 by positivity)
  calc
    h * L * (x-g)^t * (L^(t-2)*L*(c/x)^2) = L^t * (x-g)^t * (c/x)^2 * h := by
      rw [show L^t = L^(t-2)*L^2 by rw [← pow_add,Nat.sub_add_cancel ht]]
      ring
    _ ≤ L^t * (x-g)^t * (c/x)^t * h := by
      gcongr
    _ ≤ _ := h₂.trans (le_of_eq (by ring))

variable {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype J]

theorem exclusion (b : HilbertBasis ι ℂ E) (v : J → E) {r : ι → ℝ}
    (ht : 2 ≤ t) (hL : 0 < L) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hx : g < x) (hc : x ≤ c) (hh : 0 < h) (hs : 0 ≤ s)
    (hA : L * (c-g) ≤ a*A)
    (hW : (∑ j, ‖v j‖^2) ≤ L)
    (hF : (∑ j, ∑ k, ‖⟪v j,v k⟫_ℂ‖^2) ≤ L*B*(c/x)^2)
    (hr : ∀ i, 0 ≤ r i)
    (hZ : HasSum (fun i => weight b v i * r i) A)
    (hex : s * B * a^t < h * L * (x-g)^t) :
    ∃ F : Finset ι, s/h < ∑ i ∈ F, r i^t := by
  by_contra! hfin
  refine hex.not_ge (necessary ht hL ha hg hx hc hh hA ?_)
  refine (gram_power b v ht hr hfin hZ).trans ?_
  gcongr
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  · exact Finset.sum_nonneg fun j _ => sq_nonneg _

/-- Passing from a lower bound on excitation mass to a lower bound on
the ratio. The two inequalities on D are the two-power estimates from
a nonnegative spectrum with largest eigenvalue one. -/
theorem ratio_lower {D S : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (hS : s < S)
    (hd : 0 < D) (hD : D ≤ 1+S^2) (hD' : D ≤ 1+S) :
    1 + 2*s/(1+s^2) < (1+S)^2 / D := by
  have hpos := hs.trans_lt hS
  have hd' : 0 < 1+s^2 := by positivity
  by_cases h : 1 ≤ S
  · have h₁ : 2*s/(1+s^2) < 1 := by
      rw [div_lt_one hd']
      nlinarith only [sq_pos_of_pos (sub_pos.mpr hs')]
    rw [lt_div_iff₀ hd]
    have h₂ := mul_lt_mul_of_pos_right (add_lt_add_right h₁ 1) hd
    nlinarith only [h₂,hD',h,mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 1+S)]
  · have h₀ : 0 < 1 - S*s := by nlinarith only [hs,hs',h,hpos]
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_left (sq_nonneg _) hd hD)
    rw [add_comm,← lt_sub_iff_add_lt,div_sub_one (by positivity : 1+S^2 ≠ 0)]
    rw [div_lt_div_iff₀ hd' (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr hS) h₀]

end TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn
