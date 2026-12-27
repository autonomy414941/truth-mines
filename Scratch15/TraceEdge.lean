module

public import Scratch15.FiniteProbe
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

public section

/-!
Scalar part of the one-sided limit for a convolution at finite target
width. Source width tends to infinity. The left endpoint of the energy
is always its right limit at zero. None of these estimates requires
continuity of the kernel degree at critical width.
-/

noncomputable section
set_option autoImplicit false

namespace Projection.Edge
open Filter Set Topology

/-- Subtract the sharpened vertical potential. The loss times f/Y
is retained. This is important when both large widths diverge. -/
theorem vertical {K Y p f e T v a w h J U S z loss : ℝ}
    (hY : 0 < Y) (hp : 0 ≤ p) (hf : 0 ≤ f) (he : 0 < e)
    (hT : 0 ≤ T) (hk : 0 ≤ K) (hl : 0 ≤ loss)
    (hv : v = K*Y-loss) (hw : w = Y+p+e*f) (ha : a ≤ v+K*(e*f))
    (hj : J = a/w) (hs : S = T/e*v-U) (hz : z = J*(T/e*(Y+p)-h)-U) :
    z + J*h - T*f*(loss + K*p)/Y ≤ S := by
  have hd := FiniteProbe.restore (K := K) (g := 0) (l := loss)
    (A := a/w) (f := e*f) hY hp (mul_nonneg he.le hf) hl hk (by
      simp only [sub_zero, ← hw, div_mul_cancel₀ _ (show w ≠ 0 by rw [hw]; positivity)]
      rwa [← hv])
  rw [sub_zero, ← hv, ← hj] at hd
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ T/e by positivity)
  have id : T/e * (e*f * (loss + K*p)/Y) = T*f*(loss+K*p)/Y := by
    field_simp
  rw [id] at hmul
  rw [hs,hz]
  linarith only [hmul]

/-- A fixed offset k₀/α² balances the central loss from the other
edge. Its interaction with the growing source is independent of α. -/
theorem balance {a y κ b z drop t e p Y B : ℝ} (ha : 0 < a)
    (hy : y = a^2*Y) (hc : κ = p/a^2) (hb : b = B/a^2)
    (h : drop ≤ 2*z*Real.sqrt (κ*y*e)) (ht : 0 ≤ t) :
    B*Y-2*z*t*Real.sqrt (p*Y*e) ≤ b*y-t*drop := by
  have he : κ*y = p*Y := by rw [hy,hc]; field_simp
  rw [he] at h
  have hi : b*y = B*Y := by rw [hb,hy]; field_simp
  rw [hi]
  linarith only [mul_le_mul_of_nonneg_left h ht]

/-- A finite-step version of the Gronwall argument in the varying
source width. The exponential has no contribution from the ratio
of the successive widths. -/
theorem divide {r r' y y' b c N : ℝ}
    (hy : 0 < y) (hm : y ≤ y') (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hn : 0 < N) (hr : 0 ≤ r)
    (ht : r' ≤ (y'/y+c/N)*r + b*y/N) :
    r'/y' ≤ (1+c/N)*(r/y) + b/N := by
  apply (div_le_iff₀ (hy.trans_le hm)).mpr
  refine ht.trans ?_
  have hr₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ c/N * (r/y) by positivity)
  have hr₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ b/N by positivity)
  have h₁ : c/N*(r/y)*y = c/N*r := by field_simp
  have h₂ : y'/y*r = r/y*y' := by ring
  rw [h₁] at hr₁
  rw [add_mul (y'/y),h₂]
  rw [add_mul _ (b/N), add_mul (1:ℝ), one_mul, add_mul, show b*y/N = b/N*y by ring]
  exact add_le_add (add_le_add le_rfl hr₁) hr₂

theorem iterate {N : ℕ} {r y : ℕ → ℝ} {b c : ℝ}
    (hn : 0 < (N:ℝ)) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hy : ∀ i, 0 < y i) (hm : ∀ i < N, y i ≤ y (i+1))
    (hr : ∀ i, 0 ≤ r i) (h₀ : r 0 = 0)
    (ht : ∀ i < N, r (i+1) ≤
      (y (i+1)/y i+c/N)*r i + b*y i/N) :
    r N ≤ (y N)*Real.exp c*b := by
  have aux (i : ℕ) (hi : i ≤ N) :
      r i / y i ≤ Real.exp ((i:ℝ)*(c/N)) * (i*(b/N)) := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      have hz := Nat.lt_of_succ_le hi
      have h₁ := divide (hy i) (hm i hz) hc hb hn (hr i) (ht i hz)
      have h₂ : 1+c/N ≤ Real.exp (c/N) := by
        rw [add_comm]; exact Real.add_one_le_exp _
      refine h₁.trans ?_
      have hh := mul_le_mul h₂ (ih hz.le) (div_nonneg (hr i) (hy i).le) (Real.exp_pos _).le
      have hh' := mul_le_mul_of_nonneg_right
        (Real.one_le_exp (x := ((i:ℝ)+1)*(c/N)) (by positivity))
        (show 0 ≤ b/N by positivity)
      push_cast
      rw [add_mul ((i:ℝ)) 1 (c/N),one_mul (c/N),Real.exp_add] at hh' ⊢
      linarith only [hh,hh']
  have h := aux N le_rfl
  rw [mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne'] at h
  exact ((div_le_iff₀ (hy _)).mp h).trans_eq (by ring)

/-- k is the target width and t/k = z. d is the right-hand limit of
F. A charge d*ρ and a multiple of √(d/Y) allow a residual central
term. All parameters are fixed before taking the limit in k. -/
def charge (A d k z Y f g q β ρ m : ℝ) : ℝ :=
  (Y+A) * Real.exp (z*k*f/Y+z*g) *
  (β + k*f*q*(A+z*k*f)/Y^2 + m*Real.sqrt (d/Y) +
    (ρ*d+q/z*(A-d))/Y)

theorem limit_charge {F H : ℝ → ℝ} {D d Y f g q β ρ m : ℝ}
    (_hY : 0 < Y)
    (hf : Tendsto F (𝓝[>] 0) (𝓝 d)) (hh : Tendsto H (𝓝[>] 0) (𝓝 D))
    (h : ∀ z k : ℝ, 0 < z → 0 < k →
      H k ≤ charge (F (z*k)) d k z Y f g q β ρ m) :
    D ≤ (Y+d)*(β + m*Real.sqrt (d/Y) + ρ*d/Y) := by
  have key (z : ℝ) (hz : 0 < z) :
      D ≤ (Y+d)*Real.exp (z*g)*(β + m*Real.sqrt (d/Y) + ρ*d/Y) := by
    have hz' : Tendsto (fun t : ℝ => z*t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (show Tendsto (fun t : ℝ => z*t) (𝓝[>] 0) (𝓝 (z*0)) from
          tendsto_const_nhds.mul nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hz ht
    have ht : Tendsto (fun t : ℝ => (F (z*t),t)) (𝓝[>] 0) (𝓝 (d,0)) :=
      (hf.comp hz').prodMk_nhds nhdsWithin_le_nhds
    have cont : Continuous (fun p : ℝ × ℝ => charge p.1 d p.2 z Y f g q β ρ m) := by
      unfold charge
      fun_prop (disch := positivity)
    have hlim := (cont.tendsto _).comp ht
    have aux := le_of_tendsto_of_tendsto hh hlim
      (show ∀ᶠ k in 𝓝[>] (0:ℝ), H k ≤ charge (F (z*k)) d k z Y f g q β ρ m from
        by filter_upwards [self_mem_nhdsWithin] with k hk using h z k hz hk)
    simpa [charge] using aux
  have cont : Continuous (fun z : ℝ =>
      (Y+d)*Real.exp (z*g)*(β + m*Real.sqrt (d/Y) + ρ*d/Y)) := by fun_prop
  have aux := ge_of_tendsto (cont.continuousWithinAt (x := 0) (s := Ioi 0))
    (show ∀ᶠ z in 𝓝[>] (0:ℝ), D ≤ (Y+d)*Real.exp (z*g)*(β + m*Real.sqrt (d/Y) +
      ρ*d/Y) from by filter_upwards [self_mem_nhdsWithin] with z hz using key z hz)
  simpa using aux

/-- One fixed pulse contracts the right limit for the zero-moment
coefficients once its three residual parameters are small. -/
theorem contract {D d β ρ m : ℝ} (hd : 0 ≤ d)
    (h : ∀ Y : ℝ, 0 < Y → D ≤ (Y+d)*(β+m*Real.sqrt (d/Y)+ρ*d/Y)) :
    D ≤ (2*(β+m+ρ))*d := by
  rcases hd.eq_or_lt with h₀|h₀
  · subst d
    have aux : ∀ᶠ y in 𝓝[>] (0:ℝ), D ≤ y*β := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simpa using h y hy
    have hy : Tendsto (fun y : ℝ => y*β) (𝓝[>] 0) (𝓝 (0*β)) :=
      Tendsto.mul_const _ nhdsWithin_le_nhds
    simpa using ge_of_tendsto hy aux
  · have hh := h d h₀
    rw [div_self h₀.ne',Real.sqrt_one,mul_one,mul_div_cancel_right₀ _ h₀.ne'] at hh
    exact hh.trans_eq (by ring)

theorem geometric {D : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, D (i+1) ≤ c * D i) (n : ℕ) :
    D n ≤ c^n * D 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hc)

end Projection.Edge
