module

public import TruthMines.Results.Fourfold.Pairs

/-! # Two nonnegative combinations with a strict surplus of the target -/

noncomputable section

namespace TruthMines.Results.Fourfold

namespace Trace

/-- Contributions of one index and two indices in the separate case. -/
@[expose] public def line (a b : ℝ) :=
  3000195*a + 301*b + 6*(a*b) + b*b

@[expose] public def edge (a b c d : ℝ) :=
  1000297*(a*c) + 189*(a*d) + 189*(c*b) + 243*(b*d)

private def A (x : ℝ) := x-1
private def B (x : ℝ) := x^2-3*x+1
private def L (x : ℝ) := line (A x) (B x)
private def E (x y : ℝ) := edge (A x) (B x) (A y) (B y)

private lemma absorb {j v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) (h : j^2 ≤ 48*v*r) :
    270*j ≤ v+1000000*r := by
  have hsq : (270*j)^2 ≤ (v+1000000*r)^2 := by
    nlinarith only [h,sq_nonneg (v-1000000*r),mul_nonneg hv hr]
  by_contra! hneg
  nlinarith only [hsq,hneg,show 0 ≤ v+1000000*r by positivity]

private lemma certificate (a b c d z : ℝ) :
    5999874 + L a + L b + L c + L d + E a b + E a c + E a d + E b c + E b d + E c d +
        6000000*z =
    1250*(1-3/5*(a+b+c+d)+9/50*edges a b c d)^2 +
    81/2*(6*edges (a^2) (b^2) (c^2) (d^2) - edges a b c d ^ 2) -
    270*(cubic a b c d + cubic a c b d + cubic a d b c) +
    energy a b c d + 1000000*deficit a b c d z := by
  unfold L E line edge A B energy cubic deficit edges
  ring

/-- The coefficient 5999874 is the coefficient of the constant after
collecting all terms in (8). Four diagonal squares cost one pole each. -/
public lemma separate_nonneg {a b c d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : z^2 ≤ a*b*c*d) :
    0 ≤ 5999874 + line (a-1) (a^2-3*a+1) + line (b-1) (b^2-3*b+1) +
      line (c-1) (c^2-3*c+1) + line (d-1) (d^2-3*d+1) +
      edge (a-1) (a^2-3*a+1) (b-1) (b^2-3*b+1) +
      edge (a-1) (a^2-3*a+1) (c-1) (c^2-3*c+1) +
      edge (a-1) (a^2-3*a+1) (d-1) (d^2-3*d+1) +
      edge (b-1) (b^2-3*b+1) (c-1) (c^2-3*c+1) +
      edge (b-1) (b^2-3*b+1) (d-1) (d^2-3*d+1) +
      edge (c-1) (c^2-3*c+1) (d-1) (d^2-3*d+1) + 6000000*z := by
  change 0 ≤ 5999874 + L a + L b + L c + L d + E a b + E a c + E a d + E b c +
    E b d + E c d + 6000000*z
  rw [certificate]
  obtain ⟨hr,hj⟩ := joint ha hb hc hd hz
  have he : 0 ≤ energy a b c d := by unfold energy; positivity
  linarith only [sq_nonneg (1-3/5*(a+b+c+d)+9/50*edges a b c d),
    six_sq a b c d, absorb he hr hj]

/-- The trace in the exceptional coincidence case comes from the
holomorphic quotient in equation (11) and the diagonal fourth power. -/
@[expose] public def correction (a b : ℝ) := b*b + 4*((a-1)*b)

private lemma coincident_bound {a b c d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : z^2 ≤ a*b*c*d)
    (h₁ : B a = B b) (h₂ : B ((a-2)^2) = B ((b-2)^2)) :
    (a-b)^2 ≤ 5*deficit a b c d z := by
  by_cases he : a=b
  · rw [he,sub_self,zero_pow (by decide)]
    subst b
    exact mul_nonneg (by norm_num) (joint ha hb hc hd hz).1
  have alt (x y : ℝ) (h : B x = B y) (hne : x ≠ y) : x+y=3 := by
    unfold B at h
    have eq : (x-y)*(x+y-3) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne))
  have hab := alt a b h₁ he
  have hn : (a-2)^2 ≠ (b-2)^2 := by
    intro e
    have h : (a-b)*(a+b-4) = 0 := by linarith
    exact he (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith)))
  have hsum := alt _ _ h₂ hn
  have hp : a*b = 1 := by nlinarith only [hsum,hab,congrArg (fun t : ℝ => t^2) hab]
  have hs : (a-b)^2 = 5 := by nlinarith only [hp,congrArg (fun t : ℝ => t^2) hab]
  rw [hp,one_mul] at hz
  have hcd : 0 ≤ c+d+2*z := by
    by_contra! h
    have hn' := mul_neg_of_neg_of_pos h (show 0 < c+d-2*z by linarith)
    nlinarith only [hn',hz,sq_nonneg (c-d)]
  rw [hs]
  unfold deficit edges
  linarith only [hp,congrArg (fun t : ℝ => t*(c+d)) hab,mul_nonneg hc hd,hcd]

/-- Equation (10), multiplied by twelve and expanded in companion traces. -/
public lemma coincident_nonneg {a b c d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : z^2 ≤ a*b*c*d)
    (h₁ : a^2-3*a+1 = b^2-3*b+1)
    (h₂ : ((a-2)^2)^2-3*(a-2)^2+1 = ((b-2)^2)^2-3*(b-2)^2+1) :
    0 ≤ 352 + 180*((a-1)+(b-1)+(c-1)+(d-1)) +
      60*edges (a-1) (b-1) (c-1) (d-1) + 360*z + 24*((a-1)*(b-1)) +
      correction (a-1) (a^2-3*a+1) + correction (b-1) (b^2-3*b+1) := by
  have hp := coincident_bound ha hb hc hd hz h₁ h₂
  unfold deficit edges at hp
  unfold correction edges
  linarith only [hp, sq_nonneg (2+2*(a-1)+(a^2-3*a+1)),
    sq_nonneg (2+2*(b-1)+(b^2-3*b+1))]

end Trace

end TruthMines.Results.Fourfold
