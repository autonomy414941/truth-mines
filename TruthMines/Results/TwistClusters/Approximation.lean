module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Kernel
public import TruthMines.Results.TwistClusters.Mean
public import TruthMines.Results.TwistClusters.Mollifier

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff cutoff_nonneg cutoff_le_one)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # From polynomials to a reflected error -/

open HybridDensity.LogFree

variable {d m r k : ℕ} {F : Family d} {S : Finset Twist} {P : Cutoff}
  {s : ℂ} {B C ρ α Q : ℝ}

private theorem strip_G (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q) (u : ℝ)
    {x : Twist} (hx : x ∈ F.twists) : stripPolynomial (G F P Q u x) (2*d) := by
  obtain ⟨H,hH,hg,_⟩ := hf.strip_bound
  have hp : 0 < H := by linarith
  have hq : 0 < Q := by linarith
  have hw := weightTwo_nonneg F.b
  refine ⟨H * (x.q:ℝ)^(2*d) * (weightTwo F.b * (Q ^ P.b)^2),by positivity,?_⟩
  intro z hz hz'
  rw [G,Pi.mul_apply,norm_mul]
  refine (mul_le_mul (hg x hx z hz (by linarith))
    (M_bound hf P hQ u x (s := z) (by linarith)) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem approximate (hf : F.Admissible) (hm : ShortMean F P C m)
    (hQ : 2 ≤ Q) (hb : Budget F S Q) (u : ℝ)
    (hk : 2*d+2 ≤ k) (hk' : r ≤ k) (hρ : 0 ≤ ρ) (hα : 0 < α)
    (hN : Real.exp (ρ+1/α) ≤ Q^2)
    (hs : 1/2 < s.re) (hs' : s.re ≤ 1) (hu : 1/8 ≤ s.re-α) (hu' : s.re-α < 1/2)
    (hB : 0 ≤ B)
    (h : ∀ y : ℝ, ‖vec S (fun i => G F P Q u i (s+line (-α) y))‖ ≤ B * (1+|y|)^r) :
    ‖vec S (fun i => G F P Q u i s)‖ ≤
      C * Q * (1+|u|)^m + Smooth.constant k * Real.exp (-ρ*α) * B := by
  let a (x : Twist) := twist x (combined F P (Real.log Q) u)
  let p (w : ℝ) (x : Twist) := Smooth.piece (a x) ⌈Q^2⌉₊ k s ρ α w
  have hi : Integrable (fun w => vec S (p w)) Smooth.unit :=
    integrable_piLp_iff.mpr fun i => Smooth.int_piece _ _ _ _ _ _
  have hmain : ‖vec S (fun i => ∫ w, p w i ∂Smooth.unit)‖ ≤ C * Q * (1+|u|)^m := by
    rw [vec_integral hi]
    refine (norm_integral_le_of_norm_le
      (integrable_const (μ := Smooth.unit) (C * Q * (1+|u|)^m)) ?_).trans (by simp [Smooth.unit])
    filter_upwards with w
    apply hm Q hQ S hb s hs.le (cutoff k (Smooth.len ρ α w)) _ u
    intro n
    rw [abs_of_nonneg (cutoff_nonneg _ _ _)]
    exact cutoff_le_one _ (Smooth.len_pos _ _ _).le _
  have hq : 1 < Q := by linarith
  have he (x : Twist) (hx : x ∈ S) := Smooth.inversion
    (G_diff hf (hb x hx).1 P Q u) (strip_G hf P hq u (hb x hx).1)
    (show a x 0 = 0 by simp [a,twist]) (G_series hf (hb x hx).1 P hq u)
    hk hρ hα (hN.trans (Nat.le_ceil _)) hs hs' hu hu'
  have herror := Smooth.mean_error hα (by linarith) hk' hB (fun x hx => (he x hx).1) h
  have heq : vec S (fun i => ∫ w, p w i ∂Smooth.unit) - vec S (fun i => G F P Q u i s) =
      vec S (fun i => (2 * (Real.pi:ℂ))⁻¹ * ∫ y, Smooth.error (G F P Q u i) k s ρ α y) := by
    ext i : 1
    exact (he i i.property).2
  rw [← heq,norm_sub_rev] at herror
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm];exact add_le_add hmain herror)

end TruthMines.Results.TwistClusters
