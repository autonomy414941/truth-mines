module

public import TruthMines.PolynomialPegs.Chart
public import TruthMines.PolynomialPegs.Balance

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Real (pi)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Angles in radians. -/
def rot (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

theorem rot_add (x y : ℝ) : rot (x+y) = rot x * rot y := by
  simp [rot,add_mul,Complex.exp_add]

theorem rot_norm (x : ℝ) : ‖rot x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rot_abs (z : ℂ) : (‖z‖ : ℂ) * rot z.arg = z := Complex.norm_mul_exp_arg_mul_I z

theorem rot_arg {z : ℂ} (hz : ‖z‖ = 1) : rot z.arg = z := by
  simpa [hz] using rot_abs z

def trace (r θ : ℝ → ℝ) (t : ℝ) := (r t : ℂ) * rot (θ t)

/-- A reference envelope for the squared radius. Both the actual radius and
the argument may reverse on arbitrarily many subintervals. -/
structure Winding (r θ f : ℝ → ℝ) (M μ : ℝ) : Prop where
  slow : Slow f
  width : 0 ≤ M
  gain : 0 < μ
  loss : μ < 1
  rad : Continuous r
  ang : Continuous θ
  positive : ∀ t ≥ 0, 0 < r t
  radius : ∀ t ≥ 0, μ*f (t+M) ≤ r t ^ 2 ∧ r t ^ 2 ≤ f (t-M)
  turn : ∀ s ≥ 0, ∀ t ≥ 0, r t ≤ 2*r s → r s ≤ 2*r t →
    |(θ t-t) - (θ s-s)| ≤ M

def phaseRadius (M : ℝ) := M + pi + 1
def separation (M : ℝ) := 2 * phaseRadius M + 2*pi + 1

def margin (ι : Type) [Fintype ι] (M : ℝ) :=
  Fintype.card ι * separation M + 2*pi + phaseRadius M + M + 1

variable {M : ℝ}
theorem phaseRadius_pos (hm : 0 ≤ M) : 0 < phaseRadius M := by
  unfold phaseRadius
  linarith [Real.pi_pos]

theorem sep_pos (hm : 0 ≤ M) : 0 < separation M := by
  unfold separation
  linarith [phaseRadius_pos hm,Real.pi_pos]

theorem margin_pos (ι : Type) [Fintype ι] (hm : 0 ≤ M) : 0 < margin ι M := by
  unfold margin
  have := phaseRadius_pos hm
  have := sep_pos hm
  positivity

theorem phase_choice (o v : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c : ℝ, v ≤ c ∧ c < v + 2*pi ∧ rot (o+c) = z := by
  let n : ℤ := ⌈(o+v-z.arg)/(2*pi)⌉
  have hp : 0 < 2*pi := by positivity
  have h1 := (div_le_iff₀ hp).mp (show (o+v-z.arg)/(2*pi) ≤ n from Int.le_ceil _)
  have h2 := mul_lt_mul_of_pos_right (show (n : ℝ) < (o+v-z.arg)/(2*pi) + 1 from
    Int.ceil_lt_add_one _) hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h2
  refine ⟨z.arg + n * (2*pi) - o, by linarith, by linarith, ?_⟩
  rw [show o+(z.arg + n*(2*pi) - o) = z.arg + n*(2*pi) by ring,rot_add,rot_arg hz]
  suffices rot ((n:ℝ)*(2*pi)) = 1 by rw [this,mul_one]
  unfold rot
  push_cast
  rw [mul_assoc,Complex.exp_int_mul_two_pi_mul_I]

omit [DecidableEq ι] in
theorem slots (hm : 0 ≤ M) (o : ι → ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ c : ι → ℝ, (∀ i, rot (o i + c i) = z i) ∧
      (∀ i, |c i| + phaseRadius M + M ≤ margin ι M) ∧
      ∀ i j, i ≠ j → 2 * phaseRadius M < |c i - c j| := by
  let e := Fintype.equivFin ι
  choose c h1 h2 h3 using fun i => phase_choice (o i) ((e i).val * separation M) (hz i)
  have hs := sep_pos hm
  refine ⟨c, h3, ?_, ?_⟩
  · intro i
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (e i).val) hs.le
    rw [abs_of_nonneg (h0.trans (h1 i))]
    unfold margin
    have h : ((e i).val : ℝ) ≤ Fintype.card ι := by exact_mod_cast (e i).isLt.le
    linarith [mul_le_mul_of_nonneg_right h hs.le,h2 i]
  · have key (i j : ι) (h : e i < e j) : 2*phaseRadius M < c j - c i := by
      have hh : ((e i).val : ℝ) + 1 ≤ (e j).val := by exact_mod_cast Nat.succ_le_of_lt h
      have hx := mul_le_mul_of_nonneg_right hh hs.le
      linarith [h1 j, h2 i,show separation M = 2*phaseRadius M + 2*pi + 1 from rfl]
    intro i j hij
    rcases (e.injective.ne hij).lt_or_gt with h|h
    · exact lt_of_lt_of_le (key i j h) (by rw [abs_sub_comm]; exact le_abs_self _)
    · exact lt_of_lt_of_le (key j i h) (le_abs_self _)

end TruthMines.PolynomialPegs
