module

public import TruthMines.Results.SixthAndFifthTensor.Statement
public import TruthMines.Results.MixedTensor.WitnessQuadrature
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Finite analytic non-vacuity witnesses across all `SixthAndFifthTensor` systems and branches

Reusing `TruthMines.Results.MixedTensor.WitnessQuadrature` directly via the
polynomial identity `eighthQuot x = fourth x ^ 2 - (adj x - 1) * fourth x`
(which yields `E (eighthQuot (row i)) = 1 - 0 = 1` from `mean_square` and
`mean_quot` with no new quadrature), this module constructs explicit `L = 12000`
analytic witnesses inhabiting:

1. `SixthSystem` on **all three** twist branches:
   - Branch 1 (`realizedSixthBranch1`, untwisted `∀ j, lam j = 1`),
   - Branch 2 (`realizedSixthBranch2`, pole-free Takeda twist), and
   - Branch 3 (`realizedSixthBranch3`, non-quadratic twist with `2 lam² - 1 ≡ 0`
     via `lam = ± 1 / √2`);
2. `StandardFifthSystem` (`realizedStandard`) on both fourth-power-separate
   (`coinc = false`) and genuinely distinct fourth-power-coincident
   (`coinc = true`, `coincidentRows_distinct`) pairs; and
3. `AdjointFifthSystem` (`realizedAdjoint`) on both fourth-power-separate
   (`coinc = false`) and genuinely distinct fourth-power-coincident
   (`coinc = true`, `coincidentRows_distinct`) pairs.

In every case the represented target vanishes at `w = -7 ∈ closedBall 1 12`
(outside `[-1 / (10^14 * L), 0]`) and is nonzero at `w = 0`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SixthAndFifthTensor.Witness

open Fourfold MixedTensor Finset Metric

lemma eighthQuot_decomp {ι : Type} (u : ι → ℝ) :
    eighthQuot u = fun j => fourth u j * fourth u j - ((adj u j - 1) * fourth u j) := by
  funext j; unfold eighthQuot eighth fourth adj; ring

lemma mean_eighthQuot (i : Fin 4) :
    WitnessQuadrature.E (eighthQuot (WitnessQuadrature.row i)) = 1 := by
  rw [eighthQuot_decomp]
  have h1 : (∑ p, WitnessQuadrature.mass p *
      (fourth (WitnessQuadrature.row i) p * fourth (WitnessQuadrature.row i) p)) = 1 := by
    simpa [WitnessQuadrature.E, Pi.mul_apply] using WitnessQuadrature.mean_square i
  have h2 : (∑ p, WitnessQuadrature.mass p *
      ((adj (WitnessQuadrature.row i) p - 1) * fourth (WitnessQuadrature.row i) p)) = 0 := by
    simpa [WitnessQuadrature.E, Pi.mul_apply, Pi.sub_apply, Pi.one_apply] using
      WitnessQuadrature.mean_quot i
  unfold WitnessQuadrature.E
  have hsub : (∑ p, WitnessQuadrature.mass p *
      (fourth (WitnessQuadrature.row i) p * fourth (WitnessQuadrature.row i) p -
        (adj (WitnessQuadrature.row i) p - 1) * fourth (WitnessQuadrature.row i) p)) =
      (∑ p, WitnessQuadrature.mass p *
        (fourth (WitnessQuadrature.row i) p * fourth (WitnessQuadrature.row i) p)) -
      (∑ p, WitnessQuadrature.mass p *
        ((adj (WitnessQuadrature.row i) p - 1) * fourth (WitnessQuadrature.row i) p)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsub, h1, h2]; norm_num

private lemma log_regular (C : ℝ) (hC : |C| ≤ 1000) :
    Regular 12000 (fun w : ℂ => Complex.exp (-(C : ℂ) * w)) := by
  refine ⟨by fun_prop, fun _ _ _ => Complex.exp_ne_zero _, ?_⟩
  intro w hw
  have h₁ : |w.re - 1| ≤ 12 := by
    calc |w.re - 1| = |(w - 1).re| := by simp
      _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 12 := by simpa [dist_eq_norm] using hw
  have hh := mul_le_mul hC h₁ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1000)
  simp only [Complex.norm_exp, mul_one, ← Real.exp_add, Real.exp_le_exp,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero]
  have h := neg_abs_le (C * (w.re - 1))
  rw [abs_mul] at h
  linarith

/-- Nonconstant analytic target `w + 7` with a zero at `w = -7 ∈ closedBall 1 12`. -/
def target : ℂ → ℂ := fun w => w + 7

private lemma target_regular : Regular 12000 target := by
  have der (w : ℂ) : HasDerivAt target 1 w := (hasDerivAt_id' w).add_const 7
  refine ⟨fun w _ => (der w).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro w _ hw e; have := congrArg Complex.re e; norm_num [target] at this; linarith
  · intro w hw
    have h : ‖w - 1‖ ≤ 12 := by simpa [dist_eq_norm] using hw
    have eq : target w = (w - 1) + 8 := by unfold target; ring
    rw [eq]
    have hle : ‖(w - 1) + 8‖ ≤ ‖w - 1‖ + ‖(8 : ℂ)‖ := norm_add_le _ _
    have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
    have h1 : ‖target 1‖ = 8 := by norm_num [target]
    rw [h1]; linarith [Real.add_one_le_exp 12000]

/-- Exponentially tilted target `(w + 7) exp(-C w)` for the untwisted `SixthSystem` branch. -/
def targetExp (C : ℝ) : ℂ → ℂ :=
  fun w => (w + 7) * Complex.exp (-(C : ℂ) * w)

private lemma targetExp_regular (C : ℝ) (hC : |C| ≤ 500) :
    Regular 12000 (targetExp C) := by
  have h1 : DifferentiableOn ℂ (targetExp C) (closedBall 1 12) := by
    unfold targetExp; fun_prop
  refine ⟨h1, ?_, ?_⟩
  · intro w _ hw e
    rcases mul_eq_zero.mp e with hlin | hexp
    · have := congrArg Complex.re hlin; norm_num at this; linarith
    · exact Complex.exp_ne_zero _ hexp
  · intro w hw
    have hnorm : ‖w - 1‖ ≤ 12 := by simpa [dist_eq_norm] using hw
    have hre : |w.re - 1| ≤ 12 := by
      calc |w.re - 1| = |(w - 1).re| := by simp
        _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 12 := hnorm
    have hh := mul_le_mul hC hre (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 500)
    have hlin : ‖w + 7‖ ≤ 20 := by
      have eq : w + 7 = (w - 1) + 8 := by ring
      rw [eq]; refine (norm_add_le _ _).trans ?_; norm_num; linarith
    have hlin1 : ‖(1 : ℂ) + 7‖ = 8 := by norm_num
    unfold targetExp
    rw [norm_mul, norm_mul, hlin1, Complex.norm_exp, Complex.norm_exp]
    have hexp_le : Real.exp ((-(C : ℂ) * w).re) ≤ Real.exp (6000 + (-C)) := by
      rw [Real.exp_le_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
      have habs := neg_abs_le (C * (w.re - 1))
      rw [abs_mul] at habs
      linarith
    have h20 : (20 : ℝ) ≤ 8 * Real.exp 6000 := by
      linarith [Real.add_one_le_exp 6000]
    calc ‖w + 7‖ * Real.exp ((-(C : ℂ) * w).re)
        ≤ 20 * Real.exp (6000 + (-C)) :=
          mul_le_mul hlin hexp_le (Real.exp_nonneg _) (by norm_num)
      _ ≤ (8 * Real.exp 6000) * Real.exp (6000 + (-C)) :=
          mul_le_mul_of_nonneg_right h20 (Real.exp_nonneg _)
      _ = Real.exp 12000 * (8 * Real.exp ((-(C : ℂ) * 1).re)) := by
          simp only [mul_one, Complex.neg_re, Complex.ofReal_re]
          rw [show (12000 : ℝ) = 6000 + 6000 by norm_num, Real.exp_add, Real.exp_add]
          ring

def sg (z : Bool) : ℝ := if z then 1 else -1

/-! ## 1. Branch 1 (untwisted `lam ≡ 1`) of `SixthSystem` -/

abbrev Label6U := WitnessQuadrature.Node ⊕ Fin 5
def level5 : Fin 5 → ℝ := ![1, 2, 3, 4, 5]
def bump5U : Fin 5 → ℝ := ![7 / 24, -1, 5 / 4, -2 / 3, 1 / 8]

def mu6U (u : ℝ) : Label6U → ℝ
  | .inl p => WitnessQuadrature.mass p / u
  | .inr a => 1 + bump5U a / (u + 7)

def X6U : Fin 1 → Label6U → ℝ := fun _ j =>
  match j with
  | .inl p => WitnessQuadrature.row 2 p
  | .inr a => level5 a

def sixthUntwistedConst : ℝ := ∑ a : Fin 5, adj level5 a * fourth level5 a

/-- Branch 1 (untwisted `lam ≡ 1`) non-vacuity for `SixthSystem`. -/
theorem realizedSixthBranch1 :
    SixthSystem 12000 mu6U X6U (fun _ => 1) (targetExp sixthUntwistedConst) ∧
      targetExp sixthUntwistedConst (-7) = 0 ∧
      targetExp sixthUntwistedConst 0 ≠ 0 := by
  have hpos : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ mu6U u j := by
    intro u hu _ j; rcases j with p | a
    · exact div_nonneg (WitnessQuadrature.mass_nonneg _) hu.le
    · fin_cases a <;> dsimp [mu6U, bump5U] <;>
        field_simp [show (0 : ℝ) < u + 7 by linarith] <;> linarith
  have hx : ∀ i j, 0 ≤ X6U i j := by
    intro _ j; rcases j with p | a
    · exact WitnessQuadrature.row_nonneg 2 p
    · fin_cases a <;> norm_num [X6U, level5]
  have comp0 (Y : Label6U → ℝ) (F : WitnessQuadrature.Node → ℝ) (G : Fin 5 → ℝ) (r : ℝ)
      (hF : ∀ p, Y (.inl p) = F p) (hG : ∀ a, Y (.inr a) = G a)
      (hE : WitnessQuadrature.E F = r) (hb : ∑ a, bump5U a * G a = 0)
      (hC : |∑ a, G a| ≤ 1000) : Companion 12000 mu6U Y r := by
    let C : ℝ := ∑ a, G a
    let f : ℂ → ℂ := fun w => Complex.exp (-(C : ℂ) * w)
    refine ⟨f, log_regular C hC, fun u _ _ => ?_⟩
    have der : HasDerivAt f (-(C : ℂ) * f u) (u : ℂ) := by
      simpa [f, mul_comm] using (((hasDerivAt_id (u : ℂ)).const_mul (-(C : ℂ))).cexp)
    have ld : (deriv f (u : ℂ) / f u).re = -C := by
      rw [der.deriv, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]; simp
    have hf : (∑ p, (WitnessQuadrature.mass p / u) * Y (.inl p)) = r / u := by
      rw [← hE, WitnessQuadrature.E, Finset.sum_div]
      exact Finset.sum_congr rfl (fun p _ => by rw [hF]; ring)
    have hg : (∑ a : Fin 5, mu6U u (.inr a) * Y (.inr a)) = C := by
      have hsplit : (∑ a : Fin 5, mu6U u (.inr a) * Y (.inr a)) =
          (∑ a : Fin 5, G a) + (∑ a : Fin 5, bump5U a * G a) / (u + 7) := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun a _ => by dsimp [mu6U]; rw [hG a]; ring)
      rw [hsplit, hb, zero_div, add_zero]
    have hsum : (∑ j : Label6U, mu6U u j * Y j) = r / u - (deriv f (u : ℂ) / f u).re := by
      rw [Fintype.sum_sum_type, ld]
      change (∑ p, (WitnessQuadrature.mass p / u) * Y (.inl p)) +
        (∑ a, mu6U u (.inr a) * Y (.inr a)) = _
      rw [hf, hg]; ring
    rw [← hsum]; exact hasSum_fintype _
  have rep_k (Y : Label6U → ℝ) (F : WitnessQuadrature.Node → ℝ) (G : Fin 5 → ℝ) (r : ℝ)
      (hF : ∀ p, Y (.inl p) = F p) (hG : ∀ a, Y (.inr a) = G a)
      (hE : WitnessQuadrature.E F = r) (hb : ∑ a, bump5U a * G a = -1)
      (hC : |∑ a, G a| ≤ 500) : Represents 12000 mu6U Y r (targetExp (∑ a, G a)) := by
    let C : ℝ := ∑ a, G a
    refine ⟨targetExp_regular C hC, fun u hu _ => ?_⟩
    have hlin_ne : ((u : ℂ) + 7) ≠ 0 := by
      intro e; have := congrArg Complex.re e; norm_num at this; linarith
    have der : HasDerivAt (targetExp C)
        (1 * Complex.exp (-(C : ℂ) * u) + ((u : ℂ) + 7) * (-(C : ℂ) * Complex.exp (-(C : ℂ) * u))) (u : ℂ) := by
      unfold targetExp
      exact ((hasDerivAt_id (u : ℂ)).add_const 7).mul
        (by simpa [mul_comm] using (((hasDerivAt_id (u : ℂ)).const_mul (-(C : ℂ))).cexp))
    have ld : (deriv (targetExp C) (u : ℂ) / targetExp C u).re = 1 / (u + 7) - C := by
      rw [der.deriv]; unfold targetExp
      have hdiv : (1 * Complex.exp (-(C : ℂ) * u) +
          ((u : ℂ) + 7) * (-(C : ℂ) * Complex.exp (-(C : ℂ) * u))) /
          (((u : ℂ) + 7) * Complex.exp (-(C : ℂ) * u)) = 1 / ((u : ℂ) + 7) - (C : ℂ) := by
        field_simp [hlin_ne, Complex.exp_ne_zero (-(C : ℂ) * u)]; ring
      rw [hdiv]
      have hcast : ((1 / (u + 7) - C : ℝ) : ℂ) = 1 / ((u : ℂ) + 7) - (C : ℂ) := by
        push_cast; rfl
      rw [← hcast, Complex.ofReal_re]
    have hf : (∑ p, (WitnessQuadrature.mass p / u) * Y (.inl p)) = r / u := by
      rw [← hE, WitnessQuadrature.E, Finset.sum_div]
      exact Finset.sum_congr rfl (fun p _ => by rw [hF]; ring)
    have hg : (∑ a : Fin 5, mu6U u (.inr a) * Y (.inr a)) = C - 1 / (u + 7) := by
      have hsplit : (∑ a : Fin 5, mu6U u (.inr a) * Y (.inr a)) =
          C + (∑ a : Fin 5, bump5U a * G a) / (u + 7) := by
        dsimp [C]; rw [Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun a _ => by dsimp [mu6U]; rw [hG a]; ring)
      rw [hsplit, hb]; ring
    have hsum : (∑ j : Label6U, mu6U u j * Y j) =
        r / u - (deriv (targetExp C) (u : ℂ) / targetExp C u).re := by
      rw [Fintype.sum_sum_type, ld]
      change (∑ p, (WitnessQuadrature.mass p / u) * Y (.inl p)) +
        (∑ a, mu6U u (.inr a) * Y (.inr a)) = _
      rw [hf, hg]; ring
    rw [← hsum]; exact hasSum_fintype _
  have h1 : Companion 12000 mu6U 1 1 :=
    comp0 1 1 (fun _ => 1) 1 (fun _ => rfl) (fun _ => rfl) WitnessQuadrature.total
      (by norm_num [Fin.sum_univ_five, bump5U]) (by norm_num [Fin.sum_univ_five])
  have hadj : ∀ i : Fin 1, Companion 12000 mu6U (adj (X6U i)) 0 := fun _ =>
    comp0 _ _ (adj level5) 0 (fun _ => rfl) (fun _ => rfl) (WitnessQuadrature.mean_adj 2)
      (by norm_num [Fin.sum_univ_five, bump5U, level5, adj])
      (by norm_num [Fin.sum_univ_five, level5, adj])
  have hfourth : ∀ i : Fin 1, Companion 12000 mu6U (fourth (X6U i)) 0 := fun _ =>
    comp0 _ _ (fourth level5) 0 (fun _ => rfl) (fun _ => rfl) (WitnessQuadrature.mean_fourth 2)
      (by norm_num [Fin.sum_univ_five, bump5U, level5, fourth])
      (by norm_num [Fin.sum_univ_five, level5, fourth])
  have hBsq : ∀ i : Fin 1, Companion 12000 mu6U (fourth (X6U i) * fourth (X6U i)) 1 := fun _ =>
    ⟨_, rep_k _ _ (fun a => fourth level5 a * fourth level5 a) 1
      (fun _ => rfl) (fun _ => rfl) (WitnessQuadrature.mean_square 2)
      (by norm_num [Fin.sum_univ_five, bump5U, level5, fourth])
      (by norm_num [Fin.sum_univ_five, level5, fourth])⟩
  have hquot : ∀ i : Fin 1, Companion 12000 mu6U ((adj (X6U i) - 1) * fourth (X6U i)) 0 := fun _ =>
    ⟨_, rep_k _ _ (fun a => (adj level5 a - 1) * fourth level5 a) 0
      (fun _ => rfl) (fun _ => rfl) (WitnessQuadrature.mean_quot 2)
      (by norm_num [Fin.sum_univ_five, bump5U, level5, adj, fourth])
      (by norm_num [Fin.sum_univ_five, level5, adj, fourth])⟩
  have htarg0 : Represents 12000 mu6U (adj (X6U 0) * fourth (X6U 0)) 0
      (targetExp sixthUntwistedConst) := by
    change Represents 12000 mu6U (adj (X6U 0) * fourth (X6U 0)) 0
      (targetExp (∑ a : Fin 5, adj level5 a * fourth level5 a))
    exact rep_k (adj (X6U 0) * fourth (X6U 0))
      (fun p => adj (WitnessQuadrature.row 2) p * fourth (WitnessQuadrature.row 2) p)
      (fun a => adj level5 a * fourth level5 a) 0
      (fun _ => rfl) (fun _ => rfl)
      (WitnessQuadrature.mean_adj_fourth 2 2)
      (by norm_num [Fin.sum_univ_five, bump5U, level5, adj, fourth])
      (by norm_num [Fin.sum_univ_five, level5, adj, fourth])
  have htarg : Represents 12000 mu6U ((fun _ : Label6U => (1 : ℝ)) * (adj (X6U 0) * fourth (X6U 0))) 0
      (targetExp sixthUntwistedConst) := by
    have hone : (fun _ : Label6U => (1 : ℝ)) * (adj (X6U 0) * fourth (X6U 0)) =
        adj (X6U 0) * fourth (X6U 0) := by
      funext j; simp
    rw [hone]; exact htarg0
  have hadjFourth : ∀ i p : Fin 1, Companion 12000 mu6U (adj (X6U i) * fourth (X6U p)) 0 := by
    intro i p; fin_cases i; fin_cases p
    exact ⟨targetExp sixthUntwistedConst, htarg0⟩
  have heighth : ∀ i : Fin 1, Companion 12000 mu6U (eighthQuot (X6U i)) 1 := fun _ =>
    comp0 _ _ (eighthQuot level5) 1 (fun _ => rfl) (fun _ => rfl) (mean_eighthQuot 2)
      (by norm_num [Fin.sum_univ_five, bump5U, level5, eighthQuot, eighth, fourth])
      (by norm_num [Fin.sum_univ_five, level5, eighthQuot, eighth, fourth])
  refine ⟨⟨⟨⟨hpos, hx, h1, hadj, hfourth, hBsq, hquot, hadjFourth,
    fun i p h => by fin_cases i; fin_cases p; exact (lt_irrefl _ h).elim,
    fun i p h => by fin_cases i; fin_cases p; exact (lt_irrefl _ h).elim⟩, heighth⟩,
    fun _ => by norm_num, Or.inl (fun _ => rfl), htarg⟩, ?_, ?_⟩
  · simp [targetExp]
  · intro e
    rcases mul_eq_zero.mp e with h7 | hexp
    · norm_num at h7
    · exact Complex.exp_ne_zero _ hexp

/-! ## 2. Unified diagonal signed perturbation for `SixthSystem` Branch 2, `StandardFifthSystem`, and `AdjointFifthSystem` -/

abbrev Label5 := WitnessQuadrature.Node ⊕ (Fin 5 × Bool)

def bump5 : Fin 5 → ℝ := ![7 / 48, -1 / 2, 5 / 8, -1 / 3, 1 / 16]
def bumpStd5 : Fin 5 → ℝ := ![-1 / 4, 1 / 2, -1 / 4, 0, 0]

def mu5 (b : Fin 5 → ℝ) (u : ℝ) : Label5 → ℝ
  | .inl p => WitnessQuadrature.mass p / u
  | .inr (a, z) => 1 + sg z * b a / (u + 7)

def X5 (coinc : Bool) (i : Fin 2) : Label5 → ℝ
  | .inl p =>
      if i = 0 then WitnessQuadrature.row 0 p
      else if coinc then WitnessQuadrature.row 1 p else WitnessQuadrature.row 2 p
  | .inr (a, _) => level5 a

def X5_one : Fin 1 → Label5 → ℝ := fun _ => X5 false 0

def T5 : Label5 → ℝ
  | .inl _ => 0
  | .inr (_, z) => sg z

/-- On the coincident witness (`coinc = true`), the two trace rows are genuinely distinct. -/
theorem coincidentRows_distinct : X5 true 0 ≠ X5 true 1 := by
  intro h
  have hh := congrFun h (.inl (3, 0, 0))
  change WitnessQuadrature.plus = WitnessQuadrature.minus at hh
  unfold WitnessQuadrature.plus WitnessQuadrature.minus at hh
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

private lemma signed_sum5 (b : Fin 5 → ℝ) {u : ℝ} (Y : Label5 → ℝ) (G : Fin 5 → ℝ)
    (hF : ∀ p, Y (.inl p) = 0) (hG : ∀ a z, Y (.inr (a, z)) = sg z * G a) :
    ∑ j, mu5 b u j * Y j = (2 * ∑ a, b a * G a) / (u + 7) := by
  rw [Fintype.sum_sum_type]
  simp only [hF, mul_zero, sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type, mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_bool, hG a true, hG a false]
  dsimp [mu5, sg]; ring

private lemma comp_signed0 (b : Fin 5 → ℝ) (Y : Label5 → ℝ) (G : Fin 5 → ℝ)
    (hF : ∀ p, Y (.inl p) = 0) (hG : ∀ a z, Y (.inr (a, z)) = sg z * G a)
    (h0 : ∑ a, b a * G a = 0) : Companion 12000 (mu5 b) Y 0 := by
  refine ⟨fun _ => 1, ⟨differentiableOn_const _, fun _ _ _ => one_ne_zero,
    fun _ _ => by simp⟩, fun u _ _ => ?_⟩
  have h := signed_sum5 (u := u) b Y G hF hG
  rw [h0, mul_zero, zero_div] at h
  have H := hasSum_fintype (fun j => mu5 b u j * Y j)
  rw [h] at H; simpa using H

private lemma rep_signed_target (b : Fin 5 → ℝ) (Y : Label5 → ℝ) (G : Fin 5 → ℝ)
    (hF : ∀ p, Y (.inl p) = 0) (hG : ∀ a z, Y (.inr (a, z)) = sg z * G a)
    (h1 : 2 * ∑ a, b a * G a = -1) : Represents 12000 (mu5 b) Y 0 target := by
  have der (w : ℂ) : HasDerivAt target 1 w := (hasDerivAt_id' w).add_const 7
  refine ⟨target_regular, fun u _ _ => ?_⟩
  have h := signed_sum5 (u := u) b Y G hF hG
  rw [h1] at h
  have ld : (deriv target (u : ℂ) / target u).re = 1 / (u + 7) := by
    rw [(der _).deriv]; unfold target; norm_cast
  have H := hasSum_fintype (fun j => mu5 b u j * Y j)
  rw [h] at H
  simpa only [zero_div, ld, zero_sub, neg_div] using H

private lemma takedaBase5 (coinc : Bool) (b : Fin 5 → ℝ) (hb : ∀ a, |b a| ≤ 1) :
    TakedaBase 12000 (mu5 b) (X5 coinc) := by
  have hpos : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ mu5 b u j := by
    intro u hu _ j; rcases j with p | ⟨a, z⟩
    · exact div_nonneg (WitnessQuadrature.mass_nonneg _) hu.le
    · have hba := abs_le.mp (hb a)
      cases z <;> dsimp [mu5, sg] <;>
        field_simp [show (0 : ℝ) < u + 7 by linarith] <;> linarith
  have hx : ∀ i j, 0 ≤ X5 coinc i j := by
    intro i j; rcases j with p | ⟨a, _⟩
    · fin_cases i <;> cases coinc <;> simp [X5, WitnessQuadrature.row_nonneg]
    · fin_cases a <;> norm_num [X5, level5]
  have comp_even (Y : Label5 → ℝ) (F : WitnessQuadrature.Node → ℝ)
      (G : Fin 5 → ℝ) (r : ℝ)
      (hF : ∀ p, Y (.inl p) = F p) (hG : ∀ a z, Y (.inr (a, z)) = G a)
      (hE : WitnessQuadrature.E F = r) (hC : |2 * ∑ a, G a| ≤ 1000) :
      Companion 12000 (mu5 b) Y r := by
    let C : ℝ := 2 * ∑ a, G a
    let f : ℂ → ℂ := fun w => Complex.exp (-(C : ℂ) * w)
    refine ⟨f, log_regular C hC, fun u _ _ => ?_⟩
    have der : HasDerivAt f (-(C : ℂ) * f u) (u : ℂ) := by
      simpa [f, mul_comm] using (((hasDerivAt_id (u : ℂ)).const_mul (-(C : ℂ))).cexp)
    have ld : (deriv f (u : ℂ) / f u).re = -C := by
      rw [der.deriv, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]; simp
    have hf : (∑ p, (WitnessQuadrature.mass p / u) * Y (.inl p)) = r / u := by
      rw [← hE, WitnessQuadrature.E, Finset.sum_div]
      exact Finset.sum_congr rfl (fun p _ => by rw [hF]; ring)
    have hg : (∑ p : Fin 5 × Bool, mu5 b u (.inr p) * Y (.inr p)) = C := by
      rw [Fintype.sum_prod_type]; change _ = 2 * ∑ a, G a
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Fintype.sum_bool, hG a true, hG a false]
      dsimp [mu5, sg]; ring
    have hsum : (∑ j : Label5, mu5 b u j * Y j) = r / u - (deriv f (u : ℂ) / f u).re := by
      rw [Fintype.sum_sum_type, ld]
      change (∑ p, (WitnessQuadrature.mass p / u) * Y (.inl p)) +
        (∑ p, mu5 b u (.inr p) * Y (.inr p)) = _
      rw [hf, hg]; ring
    rw [← hsum]; exact hasSum_fintype _
  let rIdx : Fin 2 → Fin 4 := fun i => if i = 0 then 0 else if coinc then 1 else 2
  have hX_inl : ∀ (i : Fin 2) p, X5 coinc i (.inl p) = WitnessQuadrature.row (rIdx i) p := by
    intro i p; fin_cases i <;> cases coinc <;> rfl
  refine ⟨⟨hpos, hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact comp_even 1 1 (fun _ => 1) 1 (fun _ => rfl) (fun _ _ => rfl) WitnessQuadrature.total
      (by norm_num [Fin.sum_univ_five])
  · intro i
    exact comp_even _ (adj (WitnessQuadrature.row (rIdx i))) (adj level5) 0
      (fun p => by simp [adj, hX_inl]) (fun _ _ => rfl)
      (WitnessQuadrature.mean_adj _) (by norm_num [Fin.sum_univ_five, level5, adj])
  · intro i
    exact comp_even _ (fourth (WitnessQuadrature.row (rIdx i))) (fourth level5) 0
      (fun p => by simp [fourth, hX_inl]) (fun _ _ => rfl)
      (WitnessQuadrature.mean_fourth _) (by norm_num [Fin.sum_univ_five, level5, fourth])
  · intro i
    exact comp_even _ (fun p => fourth (WitnessQuadrature.row (rIdx i)) p *
        fourth (WitnessQuadrature.row (rIdx i)) p)
      (fun a => fourth level5 a * fourth level5 a) 1
      (fun p => by simp [fourth, hX_inl]) (fun _ _ => rfl)
      (WitnessQuadrature.mean_square _) (by norm_num [Fin.sum_univ_five, level5, fourth])
  · intro i
    exact comp_even _ (fun p => (adj (WitnessQuadrature.row (rIdx i)) p - 1) *
        fourth (WitnessQuadrature.row (rIdx i)) p)
      (fun a => (adj level5 a - 1) * fourth level5 a) 0
      (fun p => by simp [adj, fourth, hX_inl]) (fun _ _ => rfl)
      (WitnessQuadrature.mean_quot _) (by norm_num [Fin.sum_univ_five, level5, adj, fourth])
  · intro i q
    exact comp_even _ (fun p => adj (WitnessQuadrature.row (rIdx i)) p *
        fourth (WitnessQuadrature.row (rIdx q)) p)
      (fun a => adj level5 a * fourth level5 a) 0
      (fun p => by simp [adj, fourth, hX_inl]) (fun _ _ => rfl)
      (WitnessQuadrature.mean_adj_fourth _ _) (by norm_num [Fin.sum_univ_five, level5, adj, fourth])
  · intro i q hiq
    have hlt : rIdx i < rIdx q := by
      fin_cases i <;> fin_cases q <;> cases coinc <;> simp [rIdx] at hiq ⊢
    exact comp_even _ (fun p => adj (WitnessQuadrature.row (rIdx i)) p *
        adj (WitnessQuadrature.row (rIdx q)) p)
      (fun a => adj level5 a * adj level5 a) 0
      (fun p => by simp [adj, hX_inl]) (fun _ _ => rfl)
      (WitnessQuadrature.mean_adj_adj _ _ hlt) (by norm_num [Fin.sum_univ_five, level5, adj])
  · intro i q hiq
    have hij : i = 0 ∧ q = 1 := by fin_cases i <;> fin_cases q <;> simp at hiq ⊢
    rcases hij with ⟨rfl, rfl⟩
    cases coinc with
    | false =>
      left
      exact comp_even _ (fun p => fourth (WitnessQuadrature.row 0) p *
          fourth (WitnessQuadrature.row 2) p)
        (fun a => fourth level5 a * fourth level5 a) 0
        (fun p => by simp [fourth, hX_inl, rIdx]) (fun _ _ => rfl)
        (WitnessQuadrature.mean_fourth_fourth 0 2 (by decide) (by decide))
        (by norm_num [Fin.sum_univ_five, level5, fourth])
    | true =>
      right
      have hc := WitnessQuadrature.pair_coincident
      constructor <;> funext j <;> cases j with
      | inl p => first | exact congrFun hc.1 p | exact congrFun hc.2 p
      | inr p => rfl
  · intro i
    exact comp_even _ (eighthQuot (WitnessQuadrature.row (rIdx i))) (eighthQuot level5) 1
      (fun p => by simp [eighthQuot, eighth, fourth, hX_inl])
      (fun _ _ => rfl)
      (mean_eighthQuot _) (by norm_num [Fin.sum_univ_five, level5, eighthQuot, eighth, fourth])

private lemma takedaBase1 (b : Fin 5 → ℝ) (hb : ∀ a, |b a| ≤ 1) :
    TakedaBase 12000 (mu5 b) X5_one := by
  obtain ⟨⟨hpos, hx, h1, hadj, hfourth, hBsq, hquot, hadjFourth, _, _⟩, heighth⟩ :=
    takedaBase5 false b hb
  exact ⟨⟨hpos, fun _ => hx 0, h1, fun _ => hadj 0, fun _ => hfourth 0,
    fun _ => hBsq 0, fun _ => hquot 0, fun _ _ => hadjFourth 0 0,
    fun i p h => by fin_cases i; fin_cases p; exact (lt_irrefl _ h).elim,
    fun i p h => by fin_cases i; fin_cases p; exact (lt_irrefl _ h).elim⟩,
    fun _ => heighth 0⟩

/-- Branch 2 (pole-free Takeda twist) non-vacuity for `SixthSystem`. -/
theorem realizedSixthBranch2 :
    SixthSystem 12000 (mu5 bump5) X5_one T5 target ∧
      target (-7) = 0 ∧ target 0 ≠ 0 := by
  have hbase := takedaBase1 bump5 (fun a => by fin_cases a <;> norm_num [bump5])
  have hlam : ∀ j, |T5 j| ≤ 1 := by
    intro j; rcases j with p | ⟨_, z⟩
    · norm_num [T5]
    · cases z <;> norm_num [T5, sg]
  have hlam0 : Companion 12000 (mu5 bump5) T5 0 :=
    comp_signed0 bump5 T5 (fun _ => 1) (fun _ => rfl) (fun _ _ => by simp [T5])
      (by norm_num [Fin.sum_univ_five, bump5])
  have hlamAdj : Companion 12000 (mu5 bump5) (T5 * adj (X5_one 0)) 0 :=
    comp_signed0 bump5 _ (adj level5) (fun _ => by simp [T5])
      (fun _ _ => rfl) (by norm_num [Fin.sum_univ_five, bump5, level5, adj])
  have hlamEighth : Companion 12000 (mu5 bump5) (T5 * eighthQuot (X5_one 0)) 0 :=
    comp_signed0 bump5 _ (eighthQuot level5) (fun _ => by simp [T5])
      (fun _ _ => rfl)
      (by norm_num [Fin.sum_univ_five, bump5, level5, eighthQuot, eighth, fourth])
  have htarg : Represents 12000 (mu5 bump5) (T5 * (adj (X5_one 0) * fourth (X5_one 0))) 0 target :=
    rep_signed_target bump5 _ (fun a => adj level5 a * fourth level5 a)
      (fun _ => by simp [T5]) (fun _ _ => rfl)
      (by norm_num [Fin.sum_univ_five, bump5, level5, adj, fourth])
  exact ⟨⟨hbase, hlam, Or.inr (Or.inl ⟨hlam0, hlamAdj, hlamEighth⟩), htarg⟩,
    by norm_num [target], by norm_num [target]⟩

/-! ## 3. Branch 3 (non-quadratic twist `2 lam² - 1 ≡ 0`) of `SixthSystem` -/

abbrev Label6Q := (WitnessQuadrature.Node × Bool) ⊕ (Fin 3 × Bool)
def level3Q : Fin 3 → ℝ := ![1, 2, 3]
def bump3Q : Fin 3 → ℝ := fun a =>
  Real.sqrt 2 * (![-1 / 8, 1 / 4, -1 / 8] : Fin 3 → ℝ) a

def mu6Q (u : ℝ) : Label6Q → ℝ
  | .inl (p, _) => (WitnessQuadrature.mass p / 2) / u
  | .inr (a, z) => 1 + sg z * bump3Q a / (u + 7)

def X6Q : Fin 1 → Label6Q → ℝ := fun _ j =>
  match j with
  | .inl (p, _) => WitnessQuadrature.row 2 p
  | .inr (a, _) => level3Q a

def lam6Q : Label6Q → ℝ
  | .inl (_, z) => sg z / Real.sqrt 2
  | .inr (_, z) => sg z / Real.sqrt 2

/-- Branch 3 (non-quadratic twist `Re(χ²) = 2 lam² - 1`) non-vacuity for `SixthSystem`. -/
theorem realizedSixthBranch3 :
    SixthSystem 12000 mu6Q X6Q lam6Q target ∧
      target (-7) = 0 ∧ target 0 ≠ 0 := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by nlinarith [hsqrt2_sq, hsqrt2_pos]
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [hsqrt2_sq, hsqrt2_pos]
  have hpos : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ mu6Q u j := by
    intro u hu _ j; rcases j with ⟨p, _⟩ | ⟨a, z⟩
    · exact div_nonneg (div_nonneg (WitnessQuadrature.mass_nonneg p) (by norm_num)) hu.le
    · fin_cases a <;> cases z <;> dsimp [mu6Q, sg, bump3Q] <;>
        field_simp [show (0 : ℝ) < u + 7 by linarith] <;> linarith
  have hx : ∀ i j, 0 ≤ X6Q i j := by
    intro _ j; rcases j with ⟨p, _⟩ | ⟨a, _⟩
    · exact WitnessQuadrature.row_nonneg 2 p
    · fin_cases a <;> norm_num [X6Q, level3Q]
  have comp_evenQ (Y : Label6Q → ℝ) (F : WitnessQuadrature.Node → ℝ)
      (G : Fin 3 → ℝ) (r : ℝ)
      (hF : ∀ p z, Y (.inl (p, z)) = F p) (hG : ∀ a z, Y (.inr (a, z)) = G a)
      (hE : WitnessQuadrature.E F = r) (hC : |2 * ∑ a, G a| ≤ 1000) :
      Companion 12000 mu6Q Y r := by
    let C : ℝ := 2 * ∑ a, G a
    let f : ℂ → ℂ := fun w => Complex.exp (-(C : ℂ) * w)
    refine ⟨f, log_regular C hC, fun u _ _ => ?_⟩
    have der : HasDerivAt f (-(C : ℂ) * f u) (u : ℂ) := by
      simpa [f, mul_comm] using (((hasDerivAt_id (u : ℂ)).const_mul (-(C : ℂ))).cexp)
    have ld : (deriv f (u : ℂ) / f u).re = -C := by
      rw [der.deriv, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]; simp
    have hf : (∑ pz : WitnessQuadrature.Node × Bool, mu6Q u (.inl pz) * Y (.inl pz)) = r / u := by
      rw [Fintype.sum_prod_type, ← hE, WitnessQuadrature.E, Finset.sum_div]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Fintype.sum_bool, hF p true, hF p false]
      dsimp [mu6Q]; ring
    have hg : (∑ az : Fin 3 × Bool, mu6Q u (.inr az) * Y (.inr az)) = C := by
      rw [Fintype.sum_prod_type]; change _ = 2 * ∑ a, G a
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Fintype.sum_bool, hG a true, hG a false]
      dsimp [mu6Q, sg]; ring
    have hsum : (∑ j : Label6Q, mu6Q u j * Y j) = r / u - (deriv f (u : ℂ) / f u).re := by
      rw [Fintype.sum_sum_type, ld, hf, hg]; ring
    rw [← hsum]; exact hasSum_fintype _
  have hbaseQ : TakedaBase 12000 mu6Q X6Q := by
    refine ⟨⟨hpos, hx, ?_, ?_, ?_, ?_, ?_, ?_,
      fun i p h => by fin_cases i; fin_cases p; exact (lt_irrefl _ h).elim,
      fun i p h => by fin_cases i; fin_cases p; exact (lt_irrefl _ h).elim⟩, ?_⟩
    · exact comp_evenQ 1 1 (fun _ => 1) 1 (fun _ _ => rfl) (fun _ _ => rfl)
        WitnessQuadrature.total (by norm_num [Fin.sum_univ_three])
    · intro _
      exact comp_evenQ _ (adj (WitnessQuadrature.row 2)) (adj level3Q) 0
        (fun _ _ => rfl) (fun _ _ => rfl) (WitnessQuadrature.mean_adj 2)
        (by norm_num [Fin.sum_univ_three, level3Q, adj])
    · intro _
      exact comp_evenQ _ (fourth (WitnessQuadrature.row 2)) (fourth level3Q) 0
        (fun _ _ => rfl) (fun _ _ => rfl) (WitnessQuadrature.mean_fourth 2)
        (by norm_num [Fin.sum_univ_three, level3Q, fourth])
    · intro _
      exact comp_evenQ _ (fun p => fourth (WitnessQuadrature.row 2) p *
          fourth (WitnessQuadrature.row 2) p)
        (fun a => fourth level3Q a * fourth level3Q a) 1
        (fun _ _ => rfl) (fun _ _ => rfl) (WitnessQuadrature.mean_square 2)
        (by norm_num [Fin.sum_univ_three, level3Q, fourth])
    · intro _
      exact comp_evenQ _ (fun p => (adj (WitnessQuadrature.row 2) p - 1) *
          fourth (WitnessQuadrature.row 2) p)
        (fun a => (adj level3Q a - 1) * fourth level3Q a) 0
        (fun _ _ => rfl) (fun _ _ => rfl) (WitnessQuadrature.mean_quot 2)
        (by norm_num [Fin.sum_univ_three, level3Q, adj, fourth])
    · intro _ _
      exact comp_evenQ _ (fun p => adj (WitnessQuadrature.row 2) p *
          fourth (WitnessQuadrature.row 2) p)
        (fun a => adj level3Q a * fourth level3Q a) 0
        (fun _ _ => rfl) (fun _ _ => rfl) (WitnessQuadrature.mean_adj_fourth 2 2)
        (by norm_num [Fin.sum_univ_three, level3Q, adj, fourth])
    · intro _
      exact comp_evenQ _ (eighthQuot (WitnessQuadrature.row 2)) (eighthQuot level3Q) 1
        (fun _ _ => rfl) (fun _ _ => rfl) (mean_eighthQuot 2)
        (by norm_num [Fin.sum_univ_three, level3Q, eighthQuot, eighth, fourth])
  have hsg_sq : ∀ z : Bool, sg z ^ 2 = 1 := by intro z; cases z <;> norm_num [sg]
  have hlam2_zero : ∀ j : Label6Q, 2 * lam6Q j ^ 2 - 1 = 0 := by
    intro j; rcases j with ⟨_, z⟩ | ⟨_, z⟩ <;>
      dsimp [lam6Q] <;> rw [div_pow, hsg_sq z, hsqrt2_sq] <;> norm_num
  have hzero_comp (Y : Label6Q → ℝ) (hY : ∀ j, Y j = 0) : Companion 12000 mu6Q Y 0 := by
    refine ⟨fun _ => 1, ⟨differentiableOn_const _, fun _ _ _ => one_ne_zero,
      fun _ _ => by simp⟩, fun u _ _ => ?_⟩
    have h0 : (fun j => mu6Q u j * Y j) = fun _ => 0 := by
      funext j; rw [hY j, mul_zero]
    rw [h0]; simp
  have hlam_abs : ∀ j, |lam6Q j| ≤ 1 := by
    intro j; rcases j with ⟨_, z⟩ | ⟨_, z⟩ <;> cases z <;>
      dsimp [lam6Q, sg] <;> rw [abs_div, abs_of_pos hsqrt2_pos] <;>
      norm_num <;> rw [← one_div] <;> exact div_le_one_of_le₀ hsqrt2_ge hsqrt2_pos.le
  have htarg : Represents 12000 mu6Q (lam6Q * (adj (X6Q 0) * fourth (X6Q 0))) 0 target := by
    have der (w : ℂ) : HasDerivAt target 1 w := (hasDerivAt_id' w).add_const 7
    refine ⟨target_regular, fun u _ _ => ?_⟩
    have hinl : (∑ pz : WitnessQuadrature.Node × Bool,
        mu6Q u (.inl pz) * (lam6Q * (adj (X6Q 0) * fourth (X6Q 0))) (.inl pz)) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      rw [Fintype.sum_bool]
      dsimp [mu6Q, lam6Q, sg, X6Q, adj, fourth]; ring
    have hinr : (∑ az : Fin 3 × Bool,
        mu6Q u (.inr az) * (lam6Q * (adj (X6Q 0) * fourth (X6Q 0))) (.inr az)) = -1 / (u + 7) := by
      rw [Fintype.sum_prod_type]
      have hsum3 : (∑ a : Fin 3, ∑ z : Bool, mu6Q u (.inr (a, z)) *
          (lam6Q * (adj (X6Q 0) * fourth (X6Q 0))) (.inr (a, z))) =
          (2 * ∑ a : Fin 3, (![-1 / 8, 1 / 4, -1 / 8] : Fin 3 → ℝ) a *
            (adj level3Q a * fourth level3Q a)) / (u + 7) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        fin_cases a <;>
        · rw [Fintype.sum_bool]
          dsimp [mu6Q, lam6Q, bump3Q, sg, X6Q, adj, fourth]
          field_simp [hsqrt2_pos.ne', show (u + 7) ≠ 0 by linarith]; ring
      rw [hsum3]
      have hval : 2 * ∑ a : Fin 3, (![-1 / 8, 1 / 4, -1 / 8] : Fin 3 → ℝ) a *
          (adj level3Q a * fourth level3Q a) = -1 := by
        norm_num [Fin.sum_univ_three, level3Q, adj, fourth]
      rw [hval]
    have ld : (deriv target (u : ℂ) / target u).re = 1 / (u + 7) := by
      rw [(der _).deriv]; unfold target; norm_cast
    have htot : (∑ j : Label6Q, mu6Q u j *
        (lam6Q * (adj (X6Q 0) * fourth (X6Q 0))) j) =
        0 / u - (deriv target (u : ℂ) / target u).re := by
      rw [Fintype.sum_sum_type, hinl, hinr, ld]; ring
    rw [← htot]; exact hasSum_fintype _
  exact ⟨⟨hbaseQ, hlam_abs, Or.inr (Or.inr
    ⟨hzero_comp _ hlam2_zero,
     hzero_comp _ (fun j => by rw [hlam2_zero j, zero_mul]),
     hzero_comp _ (fun j => by rw [hlam2_zero j, zero_mul])⟩), htarg⟩,
    by norm_num [target], by norm_num [target]⟩

/-! ## 4. Two-form witnesses for `StandardFifthSystem` and `AdjointFifthSystem` -/

/-- Non-vacuity for `StandardFifthSystem` on both fourth-power-separate and coincident pairs. -/
theorem realizedStandard (coinc : Bool) :
    StandardFifthSystem 12000 (mu5 bumpStd5) (X5 coinc) T5 target ∧
      target (-7) = 0 ∧ target 0 ≠ 0 := by
  have hbase := (takedaBase5 coinc bumpStd5 (fun a => by fin_cases a <;> norm_num [bumpStd5])).1
  have hg_le : ∀ j, T5 j ^ 2 ≤ X5 coinc 0 j * X5 coinc 1 j := by
    intro j; rcases j with p | ⟨a, z⟩
    · simp [T5]; exact mul_nonneg (hbase.2.1 0 (.inl p)) (hbase.2.1 1 (.inl p))
    · fin_cases a <;> cases z <;> norm_num [T5, sg, X5, level5]
  have hg0 : Companion 12000 (mu5 bumpStd5) T5 0 :=
    comp_signed0 bumpStd5 T5 (fun _ => 1) (fun _ => rfl) (fun _ _ => by simp [T5])
      (by norm_num [Fin.sum_univ_five, bumpStd5])
  have hcub0 : Companion 12000 (mu5 bumpStd5) (cubicFactor (X5 coinc 0) * T5) 0 :=
    comp_signed0 bumpStd5 _ (cubicFactor level5) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, cubicFactor]; ring)
      (by norm_num [Fin.sum_univ_five, bumpStd5, level5, cubicFactor])
  have hcub1 : Companion 12000 (mu5 bumpStd5) (cubicFactor (X5 coinc 1) * T5) 0 :=
    comp_signed0 bumpStd5 _ (cubicFactor level5) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, cubicFactor]; ring)
      (by norm_num [Fin.sum_univ_five, bumpStd5, level5, cubicFactor])
  have hB0g_rep : Represents 12000 (mu5 bumpStd5) (fourth (X5 coinc 0) * T5) 0 target :=
    rep_signed_target bumpStd5 _ (fourth level5) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, fourth]; ring)
      (by norm_num [Fin.sum_univ_five, bumpStd5, level5, fourth])
  have htarg : Represents 12000 (mu5 bumpStd5) (fourth (X5 coinc 1) * T5) 0 target :=
    rep_signed_target bumpStd5 _ (fourth level5) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, fourth]; ring)
      (by norm_num [Fin.sum_univ_five, bumpStd5, level5, fourth])
  exact ⟨⟨hbase, hg_le, hg0, hcub0, hcub1, ⟨target, hB0g_rep⟩, htarg⟩,
    by norm_num [target], by norm_num [target]⟩

/-- Non-vacuity for `AdjointFifthSystem` on both fourth-power-separate and coincident pairs. -/
theorem realizedAdjoint (coinc : Bool) :
    AdjointFifthSystem 12000 (mu5 bump5) (X5 coinc) T5 target ∧
      target (-7) = 0 ∧ target 0 ≠ 0 := by
  have hbase := takedaBase5 coinc bump5 (fun a => by fin_cases a <;> norm_num [bump5])
  have hb_le : ∀ j, T5 j ^ 2 ≤ X5 coinc 1 j := by
    intro j; rcases j with p | ⟨a, z⟩
    · simp [T5]; exact hbase.1.2.1 1 (.inl p)
    · fin_cases a <;> cases z <;> norm_num [T5, sg, X5, level5]
  have hb0 : Companion 12000 (mu5 bump5) T5 0 :=
    comp_signed0 bump5 T5 (fun _ => 1) (fun _ => rfl) (fun _ _ => by simp [T5])
      (by norm_num [Fin.sum_univ_five, bump5])
  have hadjb : Companion 12000 (mu5 bump5) (adj (X5 coinc 0) * T5) 0 :=
    comp_signed0 bump5 _ (adj level5) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, adj]; ring)
      (by norm_num [Fin.sum_univ_five, bump5, level5, adj])
  have hB0b : Companion 12000 (mu5 bump5) (fourth (X5 coinc 0) * T5) 0 :=
    comp_signed0 bump5 _ (fourth level5) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, fourth]; ring)
      (by norm_num [Fin.sum_univ_five, bump5, level5, fourth])
  have hcub1b : Companion 12000 (mu5 bump5) (cubicFactor (X5 coinc 1) * T5) 0 :=
    comp_signed0 bump5 _ (cubicFactor level5) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, cubicFactor]; ring)
      (by norm_num [Fin.sum_univ_five, bump5, level5, cubicFactor])
  have hadjcub1b : Companion 12000 (mu5 bump5) (adj (X5 coinc 0) * cubicFactor (X5 coinc 1) * T5) 0 :=
    comp_signed0 bump5 _ (fun a => adj level5 a * cubicFactor level5 a) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, adj, cubicFactor]; ring)
      (by norm_num [Fin.sum_univ_five, bump5, level5, adj, cubicFactor])
  have hB0cub1b : Companion 12000 (mu5 bump5) (fourth (X5 coinc 0) * cubicFactor (X5 coinc 1) * T5) 0 :=
    ⟨target, rep_signed_target bump5 _ (fun a => fourth level5 a * cubicFactor level5 a)
      (fun _ => by simp [T5]) (fun _ _ => by dsimp [T5, X5, fourth, cubicFactor]; ring)
      (by norm_num [Fin.sum_univ_five, bump5, level5, fourth, cubicFactor])⟩
  have hB1b : Companion 12000 (mu5 bump5) (fourth (X5 coinc 1) * T5) 0 :=
    comp_signed0 bump5 _ (fourth level5) (fun _ => by simp [T5])
      (fun _ _ => by dsimp [T5, X5, fourth]; ring)
      (by norm_num [Fin.sum_univ_five, bump5, level5, fourth])
  have hB1cub1b : Companion 12000 (mu5 bump5) (fourth (X5 coinc 1) * cubicFactor (X5 coinc 1) * T5) 0 :=
    ⟨target, rep_signed_target bump5 _ (fun a => fourth level5 a * cubicFactor level5 a)
      (fun _ => by simp [T5]) (fun _ _ => by dsimp [T5, X5, fourth, cubicFactor]; ring)
      (by norm_num [Fin.sum_univ_five, bump5, level5, fourth, cubicFactor])⟩
  have htarg : Represents 12000 (mu5 bump5) (adj (X5 coinc 0) * fourth (X5 coinc 1) * T5) 0 target :=
    rep_signed_target bump5 _ (fun a => adj level5 a * fourth level5 a)
      (fun _ => by simp [T5]) (fun _ _ => by dsimp [T5, X5, adj, fourth]; ring)
      (by norm_num [Fin.sum_univ_five, bump5, level5, adj, fourth])
  exact ⟨⟨hbase, hb_le, hb0, hadjb, hB0b, hcub1b, hadjcub1b, hB0cub1b, hB1b, hB1cub1b, htarg⟩,
    by norm_num [target], by norm_num [target]⟩

end TruthMines.Results.SixthAndFifthTensor.Witness
