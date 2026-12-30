module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Absorb
public import TruthMines.Results.TwistClusters.Envelope
public import TruthMines.Results.TwistClusters.Gap

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line_parts)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Mean estimates for the deviation from one on three vertical lines -/

open HybridDensity.LogFree Filter

variable {d r : ℕ} {F : Family d} {S : Finset Twist} {P : Cutoff}
  {Q τ κ t H C : ℝ}

def Middle (F : Family d) (P : Cutoff) (τ H C : ℝ) (r : ℕ) :=
  ∀ᶠ Q : ℝ in atTop, ∀ t : ℝ, |t| ≤ Q^τ → ∀ S : Finset Twist, Budget F S Q →
    ∀ z : ℂ, z.re = abscissa H Q → size S (G F P Q 0) z ≤ C * Q * (1+|z.im-t|)^r

private theorem deviation {B : ℝ} {g : Twist → ℂ → ℂ} {z : ℂ}
    (hQ : 0 ≤ Q) (hb : Budget F S Q)
    (h : ‖vec S (fun i => g i z)‖ ≤ B) : size S g z ≤ B + Q := by
  rw [size,vec_sub]
  refine (norm_sub_le _ _).trans (add_le_add h ?_)
  simpa using vec_const_le (f := fun _ : Twist => (1:ℂ)) zero_le_one hQ (hb.card hQ)
    (fun _ _ => by simp)

theorem middle (hf : F.Admissible) {A : ℝ} (ha : 1 ≤ A) (hA : PrimeBound F A)
    (p : Lengths d τ κ) (hτ : 0 ≤ τ) :
    ∃ (H C : ℝ) (r : ℕ), 0 < H ∧ 1 ≤ C ∧ 2*d ≤ r ∧ Middle F p.P τ H C r := by
  obtain ⟨B,m,hB,hm⟩ := short_mean hf hA ha p.P
  obtain ⟨E,hE,hg⟩ := crude hf p.P hτ
  obtain ⟨R,hR,hr⟩ := hf.uniform_reflection
  have hp := hτ.trans_lt p.reach
  obtain ⟨r,hrr⟩ := exists_nat_gt (expense d p.P τ / p.ν)
  have hex : expense d p.P τ ≤ p.ν * r := by rw [mul_comm];exact ((div_lt_iff₀ hp).mp hrr).le
  let k := 3*d+r+2
  obtain ⟨H,hH,hD,hd⟩ := choose_width p k m R
  refine ⟨H,3*(B+E)+1,2*d+r,hH,by linarith,by omega,?_⟩
  filter_upwards [Scale.eventually hH] with Q hQ
  intro t ht S hb z hz
  have hq : 0 ≤ Q := by linarith [hQ.large]
  have h := absorb hf p hτ hr hR hm hg hE hB (k := k) (by unfold k;omega)
    (by unfold k;omega) hex hD hd hQ ht hb (z.im-t) 0
  rw [add_sub_cancel,← hz,line_parts,abs_zero,add_zero,one_pow,mul_one] at h
  refine (deviation (g := G F p.P Q 0) hq hb h).trans ?_
  linarith [le_mul_of_one_le_right hq (one_le_pow₀
    (le_add_of_nonneg_right (abs_nonneg (z.im-t))) (n := 2*d+r))]

theorem deviation_growth (hg : Crude F P τ C) (hc : 1 ≤ C) (hτ : 0 ≤ τ)
    (hQ : 2 ≤ Q) (ht : |t| ≤ Q^τ) (hb : Budget F S Q) (hr : 2*d ≤ r)
    (z : ℂ) (hz : 1/8 ≤ z.re) :
    size S (G F P Q 0) z ≤ (C+1) * Q * Q ^ expense d P τ * (1+|z.im-t|)^r := by
  have hq : 0 ≤ Q := by linarith
  have hc' : 0 ≤ C := by linarith
  have hp := Real.one_le_rpow (by linarith : 1 ≤ Q) (expense_nonneg d P hτ)
  refine (deviation (g := G F P Q 0) hq hb (hg Q hQ t ht S hb z hz 0)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (le_add_of_nonneg_right (abs_nonneg (z.im-t))) hr)
    (show 0 ≤ C * Q * Q ^ expense d P τ by positivity)
  have h2 := le_mul_of_one_le_right (mul_nonneg hq (by linarith : 0 ≤ Q ^ expense d P τ))
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg (z.im-t))) (n := r))
  linarith [le_mul_of_one_le_right hq hp]

theorem deviation_gap (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q) (hb : Budget F S Q)
    (z : ℂ) (hz : 2 ≤ z.re) :
    size S (G F P Q 0) z ≤ (weightTwo F.a * (weightTwo F.b * 2)) * Q *
      Real.exp (-P.a * (z.re-2) * Real.log Q) := by
  have hq : 0 ≤ Q := by linarith
  have ha := weightTwo_nonneg F.a
  have hb' := weightTwo_nonneg F.b
  rw [mul_comm _ Q,mul_assoc]
  exact vec_const_le (by positivity) hq (hb.card hq) fun i hi =>
    G_gap hf (hb i hi).1 P hQ hz

end TruthMines.Results.TwistClusters
