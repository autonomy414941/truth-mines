module

public import Scratch15.Stair
public import Mathlib.Tactic.Positivity

public section

/-!
A finite step starting with the long arm already present. All rank and
capacity comparisons are explicit assumptions. The last term in the
clipping bound is the full negative tail, including rare large overshoots.
-/

noncomputable section
set_option autoImplicit false
namespace Projection.FiniteProbe

/-- Take A to be the base volume at y+f throughout. Unlike an estimate
against V at y, the vertical comparison now has zero remainder. -/
theorem horizontal {B w A U E D h dh a : ℝ}
    (hw : 0 < w) (hdh : 0 ≤ dh) (ha : A ≤ a*w)
    (hu : U ≤ B/w * (A-E))
    (hz : D = (B-dh)/w*A - U) (hh : h = B/w) :
    -a*dh+h*E ≤ D := by
  rw [hz, hh, sub_div]
  have hei : dh/w*A ≤ a*dh := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hw]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left ha hdh
  linarith only [hu, hei]

theorem vertical {A B w U D : ℝ}
    (hu : U ≤ A/w * B) (hz : D = A/w*B - U) : 0 ≤ D := by
  exact hz.symm ▸ sub_nonneg.mpr hu

/-- Z_i = (A/w)*(T_i*Y-h(T_i+q)) - U_i. -/
theorem sweep {n : ℕ} {Z w d h l : ℕ → ℝ}
    {a q g I : ℝ}
    (h0 : Z 0 = 0) (hi : w 0*d 0 ≤ I) (hf : 0 ≤ w n*d n)
    (hd : ∀ i, 0 ≤ d (i+1))
    (hw : ∀ i, w i ≤ w (i+1)) (hq : ∀ i, w (i+1)-w i ≤ q)
    (hsec : ∀ i, q*d (i+1) ≤ g*(l (i+1)-l i))
    (hstep : ∀ i < n, Z (i+1)-Z i ≥ -a*(h (i+1)-h i) +
      w i*(d (i+1)-d i)) :
    Z n ≥ -I - a*(h n-h 0) - g*(l n-l 0) := by
  have b := Projection.Stair.staircase (r := fun _ => 0) (F := 0) (J := 0)
    (Z := Z) (a := a) (h := h) (by simpa using hi) (by simpa using hf)
    hd (fun _ => le_rfl) hw hq hsec (by simpa using hstep)
  simpa [h0] using b

/-- Projection identity at finite widths. T is the final effective
probe width. KL is the integral of raw output widths, without clipping,
and D the integral of the corresponding output volumes. -/
theorem raw {K T q g y l l₀ A Y h e U₀ U₁ D KL Err : ℝ}
    (hU₀ : (T+q)*(K*y-l)-K*h ≤ U₀)
    (hU₁ : U₁ ≤ A*(T*Y-h)+Err)
    (hpr : U₀ ≤ U₁+D)
    (hw : KL = q*K + T*g + e) :
    y*KL-D ≤ q*l + T*(l-l₀) + y*e + (K-A)*h +
      T*(A*Y-((K-g)*y-l₀)) + Err := by
  rw [hw]
  linarith only [hU₀,hU₁,hpr]

/-- A is the volume at K-g and y+f divided by y+p+f.
The error uses only the old loss and the incident comass p. -/
theorem restore {K g y p f A l : ℝ}
    (hy : 0 < y) (hp : 0 ≤ p) (hf : 0 ≤ f)
    (hl : 0 ≤ l) (hK : g ≤ K)
    (hs : A*(y+p+f) ≤ (K-g)*y-l+(K-g)*f) :
    A*(y+p)-((K-g)*y-l) ≤ f*(l+(K-g)*p)/y := by
  have hpos := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hy hp) hf
  have hm := mul_le_mul_of_nonneg_right hs (hy.le.trans (le_add_of_nonneg_right hp))
  have hn : 0 ≤ f*(l+(K-g)*p) := by
    have := sub_nonneg.mpr hK
    positivity
  apply le_trans _ (div_le_div_of_nonneg_left hn hy
    (le_trans (le_add_of_nonneg_right hp) (le_add_of_nonneg_right hf)))
  rw [le_div_iff₀ hpos]
  linarith only [hm]

/-- Unnormalized finite measure. No estimate for the last sum follows
from the first moment alone. -/
theorem clipped {ι : Type*} (s : Finset ι) (p x v : ι → ℝ) (y : ℝ) :
    ∑ i ∈ s, p i * (y*max (x i) 0-v i) =
      y * (∑ i ∈ s, p i*x i) - (∑ i ∈ s, p i*v i) +
      y * (∑ i ∈ s, p i*max (-x i) 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (x i) 0 with hp|hp
  · rw [max_eq_right hp, max_eq_left (neg_nonneg.mpr hp)]
    ring
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    ring

end Projection.FiniteProbe
