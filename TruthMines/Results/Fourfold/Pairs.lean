module

public import TruthMines.Results.Fourfold.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! # The joint constraint from three complementary pairings -/

noncomputable section

namespace TruthMines.Results.Fourfold

namespace Trace

/-- Sum over the six edges. -/
@[expose] public def edges (a b c d : ℝ) :=
  a*b + a*c + a*d + b*c + b*d + c*d

/-- The error in the three arithmetic-geometric mean inequalities. -/
@[expose] public def deficit (a b c d z : ℝ) :=
  edges a b c d + 6*z

@[expose] public def cubic (a b c d : ℝ) :=
  (a+b-c-d)*(a*b-c*d)

@[expose] public def energy (a b c d : ℝ) :=
  a^4+b^4+c^4+d^4

private lemma pairing (p q z : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : z^2 ≤ p*q) :
    0 ≤ p+q+2*z ∧ (p-q)^2 ≤ 2*(p+q)*(p+q+2*z) := by
  constructor
  · by_contra! h
    have hn := mul_neg_of_neg_of_pos h (show 0 < p+q-2*z by linarith)
    nlinarith only [hn,hz,sq_nonneg (p-q)]
  · nlinarith only [hz,sq_nonneg (p+q+2*z)]

private lemma four_sq (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith only [sq_nonneg (a+b-(c+d)),sq_nonneg (a-b),sq_nonneg (c-d)]

private lemma one_pair {a b c d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : z^2 ≤ a*b*c*d) :
    0 ≤ a*b+c*d+2*z ∧
    cubic a b c d ^ 2 ≤ 16 * energy a b c d * (a*b+c*d+2*z) := by
  obtain ⟨hr,hD⟩ := pairing (a*b) (c*d) z (by positivity) (by positivity) (by
    rw [← mul_assoc]; exact hz)
  let P := a^2+b^2+c^2+d^2
  have hs : (a+b-c-d)^2 ≤ 4*P := by
    dsimp [P]
    nlinarith only [four_sq a b (-c) (-d)]
  have hP : 0 ≤ P := by unfold P; positivity
  have hk : 2*(a*b+c*d) ≤ P := by
    dsimp [P]
    nlinarith only [sq_nonneg (a-b),sq_nonneg (c-d)]
  have hV : P^2 ≤ 4*energy a b c d := by
    dsimp [P,energy]
    nlinarith only [four_sq (a^2) (b^2) (c^2) (d^2)]
  refine ⟨hr,?_⟩
  rw [cubic, mul_pow]
  calc
    _ ≤ (4*P)*(P*(a*b+c*d+2*z)) :=
      mul_le_mul hs (hD.trans (mul_le_mul_of_nonneg_right hk hr))
        (sq_nonneg _) (by positivity)
    _ = 4*P^2*(a*b+c*d+2*z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hV]) hr

/-- The sum of the three cubic differences has a square controlled
by the fourth powers and the unweighted total deficit. -/
public lemma joint {a b c d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : z^2 ≤ a*b*c*d) :
    0 ≤ deficit a b c d z ∧
    (cubic a b c d + cubic a c b d + cubic a d b c)^2 ≤
      48 * energy a b c d * deficit a b c d z := by
  obtain ⟨hr₁,he₁⟩ := one_pair ha hb hc hd hz
  obtain ⟨hr₂,he₂⟩ := one_pair ha hc hb hd (z := z) (by convert hz using 1; ring)
  obtain ⟨hr₃,he₃⟩ := one_pair ha hd hb hc (z := z) (by convert hz using 1; ring)
  have h : deficit a b c d z = (a*b+c*d+2*z)+(a*c+b*d+2*z)+(a*d+b*c+2*z) := by
    unfold deficit edges
    ring
  rw [show energy a c b d = energy a b c d by unfold energy; ring] at he₂
  rw [show energy a d b c = energy a b c d by unfold energy; ring] at he₃
  rw [h]
  refine ⟨by positivity,?_⟩
  have tri (x y t : ℝ) : (x+y+t)^2 ≤ 3*(x^2+y^2+t^2) := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (x-t),sq_nonneg (y-t)]
  apply (tri _ _ _).trans
  linarith only [he₁,he₂,he₃]

public lemma six_sq (a b c d : ℝ) :
    edges a b c d ^ 2 ≤ 6 * edges (a^2) (b^2) (c^2) (d^2) := by
  have aux (a b c d e f : ℝ) : (a+b+c+d+e+f)^2 ≤ 6*(a^2+b^2+c^2+d^2+e^2+f^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (e-f),
      sq_nonneg (a+b-(c+d)),sq_nonneg (c+d-(e+f)),sq_nonneg (a+b-(e+f))]
  simpa only [edges, mul_pow] using aux (a*b) (a*c) (a*d) (b*c) (b*d) (c*d)

end Trace

end TruthMines.Results.Fourfold
