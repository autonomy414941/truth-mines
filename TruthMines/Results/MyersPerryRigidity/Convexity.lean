module
public import TruthMines.Results.MyersPerryRigidity.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace TruthMines.Results.MyersPerryRigidity

/-- At fixed angular data the stationary radial numerator is quadratic. -/
def radial (a b P Q K u : ℝ) : ℝ :=
  (u - 1) * (u - a^2*b^2) * K +
    (b^2-a^2) * ((u+b^2)*P^2 - (u+a^2)*Q^2) -
    (1+a^2)*(1+b^2)*(b*P+a*Q)^2

theorem radial_margin (a b P Q K u : ℝ) :
    (u-1) * ((2*u-1-a^2*b^2)*K + (b^2-a^2)*(P^2-Q^2)) - radial a b P Q K u =
      (a*(1+b^2)*P + b*(1+a^2)*Q)^2 + (u-1)^2*K := by
  unfold radial
  ring

theorem strict_turn {a b P Q K u : ℝ} (hu : 1 < u) (hK : 0 < K)
    (hw : radial a b P Q K u = 0) :
    0 < (2*u-1-a^2*b^2)*K + (b^2-a^2)*(P^2-Q^2) := by
  have h := radial_margin a b P Q K u
  rw [hw, sub_zero] at h
  have hpos := mul_pos (pow_pos (sub_pos.mpr hu) 2) hK
  exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_nonneg_of_pos
    (sq_nonneg (a*(1+b^2)*P + b*(1+a^2)*Q)) hpos) (sub_nonneg.mpr hu.le)

/-- The shell is selected independently of the exterior germ. -/
theorem uniform_shell {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ ρ H : ℝ, 0 < ρ → ρ ≤ δ →
      H ≤ -c*ρ + C*ρ*Real.sqrt ρ → H ≤ -(c/2)*ρ ∧ H < 0 := by
  refine ⟨min (1/2) ((c/(2*C))^2), by positivity, min_le_left _ _, ?_⟩
  intro ρ H hρ hδ h
  have hs := (Real.sqrt_le_iff.mpr ⟨by positivity, hδ.trans (min_le_right _ _)⟩)
  have hb := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hs
  have he : H ≤ -(c/2)*ρ := by nlinarith [mul_le_mul_of_nonneg_right hb hρ.le]
  exact ⟨he, he.trans_lt (mul_neg_of_neg_of_pos (by linarith) hρ)⟩

/-- Here nx and ny are the Euclidean norms of X = grad ρ − F ∂ρ and
of the screen part. No unit normalization of X is available. -/
theorem mixed_error {ρ nx ny M C₁ C₂ hxy hyy : ℝ}
    (hr : 0 < ρ) (hr₁ : ρ ≤ 1)
    (h₁ : 0 ≤ C₁)
    (hx : nx ≤ M) (hy : ny ≤ C₂*Real.sqrt ρ) (hxn : 0 ≤ nx) (hyn : 0 ≤ ny)
    (hmix : |hxy| ≤ C₁*ρ*nx*ny) (hdiag : |hyy| ≤ C₁*ρ*ny^2) :
    2*hxy + hyy ≤ C₁*(2*M*C₂+C₂^2)*ρ*Real.sqrt ρ := by
  have hxs := hxn.trans hx
  have hsr : Real.sqrt ρ ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hr₁⟩
  have hsq : ny^2 ≤ C₂^2*Real.sqrt ρ := by
    calc
      ny^2 ≤ (C₂*Real.sqrt ρ)^2 := pow_le_pow_left₀ hyn hy 2
      _ ≤ C₂^2*Real.sqrt ρ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg ρ] : Real.sqrt ρ ^ 2 ≤ Real.sqrt ρ) (sq_nonneg _)
  have hmix' := ((le_abs_self _).trans hmix).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C₁*ρ)) hy hyn (by positivity))
  have hdiag' := ((le_abs_self _).trans hdiag).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C₁*ρ))
  linarith

/-- Scaled radial block of the singular commutator before perturbation.
Here x = f √s A, y = B / √s and z² is the weighted screen norm. -/
theorem singular_block (x y z : ℝ) :
    (x^2+y^2+z^2)/2 ≤ x^2 - 2*x*y + 4*y^2 + z^2 := by
  nlinarith [sq_nonneg (x-2*y), sq_nonneg y, sq_nonneg z]

theorem singular_block_error {x y z s C err : ℝ} (hs : C*Real.sqrt s ≤ 1/4)
    (he : |err| ≤ C*Real.sqrt s*(x^2+y^2+z^2)) :
    (x^2+y^2+z^2)/4 ≤ x^2 - 2*x*y + 4*y^2 + z^2 + err := by
  have h := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ x^2+y^2+z^2)
  linarith [neg_le_abs err, singular_block x y z]

/-- The exact log-weight potential multiplied by s². The middle term
on the left is −2s²Y(M). The smooth remainder R is s²□(p/s). -/
theorem scaled_potential (lam f Lf R : ℝ) :
    -lam*R - 2*lam^2*(lam+1/2)*(Lf-f^2) - lam^2*(lam+1/2)*f^2 =
      lam^2*(lam+1/2)*(f^2-2*Lf) - lam*R := by ring

theorem singular_potential {lam f Lf R : ℝ} (hl : 0 ≤ lam) (hf : 1 ≤ f)
    (hd : 4*Lf ≤ f^2) (hr : 4*|R| ≤ lam^2) :
    lam^3/4 ≤ lam^2*(lam+1/2)*(f^2-2*Lf) - lam*R := by
  have h : 1/2 ≤ f^2-2*Lf := by nlinarith
  have hb := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ lam^2*(lam+1/2))
  have he : 4*R ≤ lam^2 := by linarith [le_abs_self R]
  nlinarith [mul_le_mul_of_nonneg_left he hl, sq_nonneg lam]
/-- After summing the scalar wave and transport inequalities, absorb the
bounded first-order coupling uniformly in the Carleman parameter. -/
theorem absorb {W B lam C err : ℝ} (hw : 0 ≤ W) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hl : 2*C + 1 ≤ lam) (h : lam*W + lam^2*B ≤ C*(W+B) + err) :
    lam*(W+B) ≤ 2*err := by
  have hs : lam ≤ lam^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hs hb,
    mul_le_mul_of_nonneg_right hl (add_nonneg hw hb)]

/-- Divide the integrated estimate by the maximum squared weight on the
cutoff support. Any unweighted energy on an inner band then vanishes.
This only uses monotonicity of the weight and arbitrarily large parameters. -/
theorem inner_energy_zero {E C err : ℝ} (he : 0 ≤ E) (hc : 0 ≤ C)
    (estimate : ∀ threshold : ℝ, ∃ lam : ℝ, threshold ≤ lam ∧
      ∃ W B : ℝ, 0 ≤ W ∧ 0 ≤ B ∧ E ≤ W + B ∧
        lam*W + lam^2*B ≤ C*(W+B) + err) : E = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne he (Ne.symm h)
  obtain ⟨lam,hth,W,B,hw,hb,hi,hs⟩ := estimate (max (2*C+1) (2*err/E+1))
  have hl : 2*C+1 ≤ lam := le_trans (le_max_left _ _) hth
  have ha := absorb hw hb hc hl hs
  have ht : 2*err/E < lam := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hth)
  exact (not_le.mpr ((div_lt_iff₀ hp).mp ht))
    ((mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ lam)).trans ha)

/-- Integer powers suffice. This permits smooth division of flat fields
by s^n followed by extension by zero at the horizon. -/
theorem inner_energy_zero_nat {E C err : ℝ} {n₀ : ℕ} (he : 0 ≤ E) (hc : 0 ≤ C)
    (estimate : ∀ n : ℕ, n₀ ≤ n → ∃ W B : ℝ, 0 ≤ W ∧ 0 ≤ B ∧ E ≤ W + B ∧
        (n : ℝ)*W + (n : ℝ)^2*B ≤ C*(W+B) + err) : E = 0 := by
  refine inner_energy_zero (err := err) he hc fun t => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (max t (n₀ : ℝ))
  have hl : (n₀ : ℝ) ≤ n := le_trans (le_max_right _ _) hn.le
  exact ⟨n, (le_max_left _ _).trans hn.le, estimate n (by exact_mod_cast hl)⟩

end TruthMines.Results.MyersPerryRigidity
