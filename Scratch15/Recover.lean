module

public import Scratch15.Stair
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

public section

/-! Accounting for a central term through a deleted vertex.
The source of the inequality in 'growth' is a secant bound with a
fixed-width replacement vertex, followed by a derivative limit. -/

noncomputable section
set_option autoImplicit false

namespace Projection.Stair
open Set Filter Topology

theorem growth {V V' T t D U y s b a e : ℝ}
    (hu : U ≤ (T-t)*V + s*(t*y-b*a))
    (hd : T*V-U ≤ D+e)
    (hvd : V' = s*b*a - D) :
    V' ≤ t*(s*y-V) + e := by
  linarith only [hu,hd,hvd]

theorem center_charge {T c κ v w U S y L b e : ℝ}
    (hy : 0 ≤ y) (hupper : U ≤ y*w)
    (hcenter : b-e ≤ T*κ-w)
    (hmono : T*v-U ≤ S) (hl : L = κ*y-v) (hc : c = b-e) :
    c*y-T*L ≤ S := by
  linarith only [hupper,hmono,mul_le_mul_of_nonneg_left hcenter hy,
    congrArg (fun x : ℝ => x*y) hc, congrArg (fun x : ℝ => T*x) hl]

/-- Keep the unsimplified ratio. When Y grows by c/N the exact
center contribution is b Y/Y', never b times the abscissa k. -/
theorem ratio {M M' Y Y' b n error : ℝ}
    (hn : 0 < n) (hy : 0 < Y) (hy' : 0 < Y')
    (hs : M' ≥ (1+(Y'-Y)/Y)*M + (b*Y-error)/n) :
    M'/Y' ≥ M/Y + (b*(Y/Y')-error/Y')/n := by
  apply le_trans _ (div_le_div_of_nonneg_right hs hy'.le)
  apply le_of_eq
  field_simp
  ring

/-- Explicit finite-N version of the terminal estimate for a tube.
We make no uniformity assumption on the law as the support changes. -/
theorem terminal {N : ℕ} {M Y : ℕ → ℝ} {b k η ε a m drop : ℝ}
    (hn : 0 < (N:ℝ)) (hm : 0 < m) (hb : 0 ≤ b)
    (hη : 0 ≤ η)
    (hy : ∀ i, m ≤ Y i)
    (ht : ∀ i < N, 1-ε ≤ Y i / Y (i+1))
    (hs : ∀ i < N, M (i+1) ≥ (1+(Y (i+1)-Y i)/Y i)*M i + (b*Y i-η*m)/N)
    (h0 : M 0 = k * Y 0) (hdrop : drop = (k+a)*Y N-M N) :
    drop ≤ (a-b+b*ε+η)*Y N := by
  have aux (i : ℕ) (h : i ≤ N) :
      k + i*((b*(1-ε)-η)/N) ≤ M i / Y i := by
    induction i with
    | zero => simp [h0, (hm.trans_le (hy 0)).ne']
    | succ i ih =>
      have hi := Nat.lt_of_succ_le h
      have hh := hm.trans_le (hy (i+1))
      have h1 := ratio hn (hm.trans_le (hy i)) hh (hs i hi)
      have h2 : η*m / Y (i+1) ≤ η := (div_le_iff₀ hh).mpr
        (mul_le_mul_of_nonneg_left (hy _) hη)
      have h3 := div_le_div_of_nonneg_right
        (sub_le_sub (mul_le_mul_of_nonneg_left (ht i hi) hb) h2) hn.le
      push_cast
      linarith only [h1,h3,ih (Nat.le_of_succ_le h)]
  have h1 := aux N le_rfl
  rw [mul_div_cancel₀ _ hn.ne'] at h1
  have h2 := (le_div_iff₀ (hm.trans_le (hy N))).mp h1
  linarith only [h2,hdrop]

/-- Forward differences along the rank-one segment use the derivative
from the left. Reverse time to use the one-sided comparison theorem. -/
theorem transport {g dg : ℝ → ℝ} {b : ℝ}
    (hc : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Ioc (0:ℝ) 1, HasDerivWithinAt g (dg x) (Iic x) x)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, dg x ≤ b*g x) :
    g 1 ≤ Real.exp b*g 0 := by
  let h (x : ℝ) := -g (-x)*Real.exp (b*x)
  let dh (x : ℝ) := (dg (-x) - b*g (-x))*Real.exp (b*x)
  have rev (x : ℝ) (hx : x ∈ Ico (-1:ℝ) 0) : -x ∈ Ioc (0:ℝ) 1 :=
    ⟨neg_pos.mpr hx.2, neg_le.mp hx.1⟩
  have ch : ContinuousOn h (Icc (-1:ℝ) 0) := by
    have hh : ContinuousOn (fun x : ℝ => g (-x)) (Icc (-1:ℝ) 0) :=
      hc.comp continuous_neg.continuousOn (by
        intro x hx
        exact ⟨neg_nonneg.mpr hx.2, neg_le.mp hx.1⟩)
    exact hh.neg.mul (by fun_prop)
  have hh (x : ℝ) (hx : x ∈ Ico (-1:ℝ) 0) :
      HasDerivWithinAt h (dh x) (Ici x) x := by
    have h1 : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Ici x) x :=
      (hasDerivAt_id' x).neg.hasDerivWithinAt
    have h2 := ((hd (-x) (rev x hx)).comp x h1
      (fun _ hu => neg_le_neg (show x ≤ _ from hu))).neg
    have h3 := ((hasDerivAt_id' x).const_mul b).exp.hasDerivWithinAt (s:=Ici x)
    unfold dh
    convert h2.mul h3 using 1
    · rfl
    · simp only [Pi.neg_apply, Function.comp_apply]
      ring
  have hle (x : ℝ) (hx : x ∈ Ico (-1:ℝ) 0) : dh x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb _ (rev _ hx))) (Real.exp_pos _).le
  have hn := image_le_of_deriv_right_le_deriv_boundary (B:=fun _ => h (-1))
    (B':=fun _ => 0) ch hh le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) hle
    (show (0:ℝ) ∈ Icc (-1:ℝ) 0 from ⟨by norm_num, le_rfl⟩)
  simp only [h, mul_zero, Real.exp_zero, neg_zero, mul_one, neg_neg, mul_neg,
    Real.exp_neg, neg_mul, neg_le_neg_iff] at hn
  rw [mul_comm]
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by simpa [div_eq_mul_inv] using hn)

end Projection.Stair
