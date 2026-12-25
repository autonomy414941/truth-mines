/-
Adapted from Green24/SharpKernel.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.Defs

/-!
# Supporting the symmetric area by pair products

A nonnegative quadratic form with unit diagonal yields a majorant for `phi`.
For three lengths forming a strict triangle, a sum of two squares gives such
a form vanishing at those lengths. Outside the triangle region a single pair
product is already exact.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples

noncomputable section
namespace PhiKernel

private lemma swap12 (a b c : ℝ) : phi a b c = phi b a c := by
  unfold phi
  rw [show c-b-a = c-a-b by ring]
  ring

private lemma swap23 (a b c : ℝ) : phi a b c = phi a c b := by
  unfold phi
  rw [show a-c-b = a-b-c by ring]
  ring

/-- Combine the two opposite excesses into a single absolute value. -/
lemma phi_abs (a c : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    phi a b c = a*c - ((max (a+c-b) 0)^2 - (max (|a-c|-b) 0)^2)/4 := by
  have h₁ : (max (a-b-c) 0)^2 + (max (c-a-b) 0)^2 = (max (|a-c|-b) 0)^2 := by
    rcases le_total 0 (a-c) with h | h
    · rw [abs_of_nonneg h, max_eq_right (show c-a-b ≤ 0 by linarith),
        show a-c-b = a-b-c by ring]
      ring
    · rw [abs_of_nonpos h, max_eq_right (show a-b-c ≤ 0 by linarith),
        show -(a-c)-b = c-a-b by ring]
      ring
  have h₂ : (max (a+c-b) 0)^2 + (max (b-a-c) 0)^2 = (a+c-b)^2 := by
    rcases le_total 0 (a+c-b) with h | h
    · rw [max_eq_left h, max_eq_right (show b-a-c ≤ 0 by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (show 0 ≤ b-a-c by linarith)]
      ring
  unfold phi
  linarith only [h₁, h₂]

/-- At most one excess is positive, so the same `q` can pay for each. -/
private lemma hinge_bound {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (h₁ : 0 ≤ a-b-c → (a-b-c)^2 ≤ q) (h₂ : 0 ≤ b-a-c → (b-a-c)^2 ≤ q)
    (h₃ : 0 ≤ c-a-b → (c-a-b)^2 ≤ q) :
    4 * phi a b c ≤ 2 * (a*b + a*c + b*c) - a^2 - b^2 - c^2 + q := by
  unfold phi
  rcases le_total 0 (a-b-c) with h | h
  · rw [max_eq_left h, max_eq_right (show b-a-c ≤ 0 by linarith),
      max_eq_right (show c-a-b ≤ 0 by linarith)]
    linarith only [h₁ h]
  rw [max_eq_right h]
  rcases le_total 0 (b-a-c) with k | k
  · rw [max_eq_left k, max_eq_right (show c-a-b ≤ 0 by linarith)]
    linarith only [h₂ k]
  rw [max_eq_right k]
  rcases le_total 0 (c-a-b) with m | m
  · rw [max_eq_left m]
    linarith only [h₃ m]
  · rw [max_eq_right m]
    linarith only [hq]

private lemma price_small {a b c l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hla : l ≤ a) (hlc : l ≤ c) :
    phi a b c ≤ l*b + (a-l)*(c-l) := by
  have h := hinge_bound ha hb hc (sq_nonneg (a+c-b-2*l))
    (fun h => pow_le_pow_left₀ h (by linarith only [hlc]) 2)
    (fun h => by
      rw [← neg_sq (a+c-b-2*l)]
      exact pow_le_pow_left₀ h (by linarith only [hl]) 2)
    (fun h => pow_le_pow_left₀ h (by linarith only [hla]) 2)
  linarith only [h]

private lemma cap13 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    phi a b c ≤ a*c := by
  simpa using price_small ha hb hc le_rfl ha hc

private lemma cap12 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    phi a b c ≤ a*b := by
  rw [swap23]
  exact cap13 ha hc hb

private lemma cap23 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    phi a b c ≤ b*c := by
  rw [swap12]
  exact cap13 hb ha hc

private lemma price {a b c l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hl : 0 ≤ l) :
    phi a b c ≤ l*b + max (a-l) 0 * max (c-l) 0 := by
  rcases le_total a l with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, add_zero]
    exact (cap12 ha hb hc).trans (mul_le_mul_of_nonneg_right h hb)
  rcases le_total c l with k | k
  · rw [max_eq_right (sub_nonpos.mpr k), mul_zero, add_zero, mul_comm l b]
    exact (cap23 ha hb hc).trans (mul_le_mul_of_nonneg_left k hb)
  rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr k)]
  exact price_small ha hb hc hl h k

private def gram (u v w x y z : ℝ) : ℝ :=
  x^2 + y^2 + z^2 + 2*u*x*y + 2*v*x*z + 2*w*y*z

/-- Minimize the form in each coordinate to bound the corresponding excess. -/
private lemma gram_fits {u v w : ℝ} (h : ∀ x y z : ℝ, 0 ≤ gram u v w x y z) :
    Fits ((1+u)/2) ((1+v)/2) ((1+w)/2) := by
  unfold gram at h
  have hu : 0 ≤ 1+u := by linarith only [h 1 1 0]
  have hv : 0 ≤ 1+v := by linarith only [h 1 0 1]
  have hw : 0 ≤ 1+w := by linarith only [h 0 1 1]
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  intro a b c ha hb hc
  have hbound := hinge_bound ha hb hc (h a b c)
    (fun e => by
      calc
        (a-b-c)^2 ≤ (a+u*b+v*c)^2 := pow_le_pow_left₀ e
          (by linarith only [mul_nonneg hu hb, mul_nonneg hv hc]) 2
        _ ≤ _ := by linarith only [h (-(u*b+v*c)) b c])
    (fun e => by
      calc
        (b-a-c)^2 ≤ (b+u*a+w*c)^2 := pow_le_pow_left₀ e
          (by linarith only [mul_nonneg hu ha, mul_nonneg hw hc]) 2
        _ ≤ _ := by linarith only [h a (-(u*a+w*c)) c])
    (fun e => by
      calc
        (c-a-b)^2 ≤ (c+v*a+w*b)^2 := pow_le_pow_left₀ e
          (by linarith only [mul_nonneg hv ha, mul_nonneg hw hb]) 2
        _ ≤ _ := by linarith only [h a b (-(v*a+w*b))])
  linarith only [hbound]

/-- A form with a prescribed triangle in its null space. The single free
cosine `u` lies between -1 and 1 by the triangle inequalities. -/
private lemma triangle_gram {a b c : ℝ} (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) :
    ∃ u v w : ℝ, (∀ x y z : ℝ, 0 ≤ gram u v w x y z) ∧ gram u v w a b c = 0 := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hc₀ : 0 < c := by linarith
  have hd : 0 < 2*a*b := by positivity
  let u := (c^2-a^2-b^2)/(2*a*b)
  let v := -(a+u*b)/c
  let w := -(b+u*a)/c
  have hu : -1 ≤ u := by
    apply (le_div_iff₀ hd).mpr
    have h : (a-b)^2 ≤ c^2 := sq_le_sq' (by linarith) (by linarith)
    linarith only [h]
  have hu' : u ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [pow_le_pow_left₀ hc₀.le hc.le 2]
  have hs : 0 ≤ 1-u^2 := by linarith only [sq_le_sq' hu hu']
  have eu : c^2 = a^2+b^2+2*u*a*b := by
    have h : u*(2*a*b) = c^2-a^2-b^2 := div_mul_cancel₀ _ hd.ne'
    linarith only [h]
  have ev : v*c = -(a+u*b) := div_mul_cancel₀ _ hc₀.ne'
  have ew : w*c = -(b+u*a) := div_mul_cancel₀ _ hc₀.ne'
  have decomp (x y z : ℝ) : c^2 * gram u v w x y z =
      (c*x-a*z+u*(c*y-b*z))^2 + (1-u^2)*(c*y-b*z)^2 := by
    unfold gram
    linear_combination z^2 * eu + 2*c*x*z * ev + 2*c*y*z * ew
  refine ⟨u, v, w, ?_, ?_⟩
  · intro x y z
    refine nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos hc₀)
    rw [decomp]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hs (sq_nonneg _))
  · have h : c^2 * gram u v w a b c = 0 := by rw [decomp]; ring
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hc₀.ne')

private lemma flat {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a+c ≤ b) :
    phi a b c = a*c := by
  unfold phi
  rw [max_eq_right (show a-b-c ≤ 0 by linarith),
    max_eq_left (show 0 ≤ b-a-c by linarith), max_eq_right (show c-a-b ≤ 0 by linarith)]
  ring

private lemma support {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ P Q R : ℝ, Fits P Q R ∧ phi a b c = P*(a*b) + Q*(a*c) + R*(b*c) := by
  rcases le_or_gt (b+c) a with h | h₁
  · refine ⟨0, 0, 1, ⟨le_rfl, le_rfl, zero_le_one, ?_⟩, ?_⟩
    · intro x y z hx hy hz
      simpa using cap23 hx hy hz
    · rw [swap12, flat hb hc h]
      ring
  rcases le_or_gt (a+c) b with h | h₂
  · refine ⟨0, 1, 0, ⟨le_rfl, zero_le_one, le_rfl, ?_⟩, ?_⟩
    · intro x y z hx hy hz
      simpa using cap13 hx hy hz
    · rw [flat ha hc h]
      ring
  rcases le_or_gt (a+b) c with h | h₃
  · refine ⟨1, 0, 0, ⟨zero_le_one, le_rfl, le_rfl, ?_⟩, ?_⟩
    · intro x y z hx hy hz
      simpa using cap12 hx hy hz
    · rw [swap23, flat ha hb h]
      ring
  obtain ⟨u, v, w, hpos, heq⟩ := triangle_gram h₁ h₂ h₃
  refine ⟨(1+u)/2, (1+v)/2, (1+w)/2, gram_fits hpos, ?_⟩
  unfold phi
  rw [max_eq_right (show a-b-c ≤ 0 by linarith), max_eq_right (show b-a-c ≤ 0 by linarith),
    max_eq_right (show c-a-b ≤ 0 by linarith)]
  unfold gram at heq
  linarith only [heq]

end PhiKernel

/-- The geometric, price and supporting-product properties of the area kernel. -/
theorem phiFacts : PhiFacts where
  swap12 := PhiKernel.swap12
  swap23 := PhiKernel.swap23
  nonneg := by
    intro a b c ha hb hc
    obtain ⟨P, Q, R, ⟨hp, hq, hr, _⟩, he⟩ := PhiKernel.support ha hb hc
    rw [he]
    positivity
  cap12 := PhiKernel.cap12
  cap13 := PhiKernel.cap13
  cap23 := PhiKernel.cap23
  mono3 := by
    intro a b c d ha hb hc hd
    obtain ⟨P, Q, R, ⟨_, hq, hr, hfit⟩, he⟩ := PhiKernel.support ha hb (hc.trans hd)
    rw [he]
    refine (hfit ha hb hc).trans ?_
    gcongr
  price := PhiKernel.price
  support := PhiKernel.support

end

end TruthMines.Results.AffineTriples
