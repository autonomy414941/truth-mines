module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeSymbol

/-!
# Division of normal jets

Only the constant term has to be nonzero. Solve for the last term of
Leibniz's identity instead of differentiating quotients repeatedly.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

variable {κ α : ℝ} {f g : Field} {a : Profile} {x : Vec4}

def reciprocal (a : Profile) (n : ℕ) (z : ℝ) : ℂ :=
  match n with
  | 0 => (a 0 z)⁻¹
  | k+1 => -(∑ i : Fin (k+1), ((k+1).choose i.val : ℂ) *
      reciprocal a i.val z * a (k+1-i.val) z) / a 0 z
termination_by n
decreasing_by exact i.isLt

lemma Smooth.product_at (hf : Smooth f x) (hg : Smooth g x) (n : ℕ) :
    normal n (f * g) x =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) * normal i f x * normal (n-i) g x := by
  have hfg : Smooth (f * g) x := (hf.and hg).mono fun _ hv => hv.1.mul hv.2
  rw [← hfg.on_line]
  simp only [Pi.mul_apply, iteratedDeriv_fun_mul (hf.line_cd n) (hg.line_cd n),
    hf.on_line, hg.on_line]

lemma Smooth.inv (h : Smooth f x) (hne : f x ≠ 0) : Smooth f⁻¹ x := by
  filter_upwards [h, h.diff.continuousAt.eventually_ne hne] with y hy hn
  exact hy.inv hn

lemma phase_ne (α : ℝ) (m : ℤ) (x : Vec4) : phase α m x ≠ 0 :=
  Complex.exp_ne_zero _

lemma Represents.inv (hf : Represents κ α 0 f a) (hne : ∀ x, band x → f x ≠ 0) :
    Represents κ (-α) 0 f⁻¹ (reciprocal a) where
  smooth y hy := (hf.smooth y hy).inv (hne y hy)
  coeff n y hy := by
    have h := hf.smooth y hy
    have hn := hne y hy
    have h0 : f y = phase α 0 y * a 0 (y 2) := by simpa using hf.coeff 0 y hy
    have ha : a 0 (y 2) ≠ 0 := right_ne_zero_of_mul (h0 ▸ hn)
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        rw [normal_zero, Pi.inv_apply, h0, reciprocal]
        simp [phase, Complex.exp_neg, mul_comm]
      | succ k =>
        have hprod := (h.inv hn).product_at h (k+1)
        have hz : normal (k+1) (f⁻¹ * f) y = 0 := by
          have he : (fun t => (f⁻¹ * f) (line y 0 t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
            have hc : Tendsto (line y 0) (𝓝 0) (𝓝 y) := by
              unfold line; simpa using (hasDerivAt_shift_basisVec4 y 0 0).continuousAt.tendsto
            filter_upwards [hc.eventually (h.diff.continuousAt.eventually_ne hn)] with t ht
            exact inv_mul_cancel₀ ht
          have hp : Smooth (f⁻¹ * f) y := ((h.inv hn).and h).mono fun _ hv => hv.1.mul hv.2
          rw [← hp.on_line, he.iteratedDeriv_eq, iteratedDeriv_succ']
          simp
        rw [hz, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
          Nat.sub_self, normal_zero, h0, ← Fin.sum_univ_eq_sum_range] at hprod
        have he : ∀ i : Fin (k+1),
            ((k+1).choose i.val : ℂ) * normal i.val f⁻¹ y * normal (k+1-i.val) f y =
            (phase (-α + ↑(k+1) * κ) 0 y * phase α 0 y) *
              (((k+1).choose i.val : ℂ) * reciprocal a i.val (y 2) * a (k+1-i.val) (y 2)) := by
          intro i
          rw [ih _ i.isLt, hf.coeff _ _ hy, ← phase_add,
            show -α + ↑(k+1) * κ + α = (-α + i.val * κ) + (α + (↑(k+1-i.val) : ℝ) * κ) by
              rw [Nat.cast_sub i.isLt.le]; ring, phase_add]
          ring
        simp_rw [he] at hprod
        rw [← Finset.mul_sum] at hprod
        apply mul_right_cancel₀ (mul_ne_zero (phase_ne α 0 y) ha)
        rw [reciprocal]
        field_simp
        linear_combination -hprod

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
