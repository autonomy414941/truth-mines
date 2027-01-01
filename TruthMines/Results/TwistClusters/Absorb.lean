module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Approximation
public import TruthMines.Results.TwistClusters.Reflected

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Absorbing the reflected contribution in the same mean -/

open HybridDensity.LogFree

variable {d m r k : ℕ} {F : Family d} {P : Cutoff} {S : Finset Twist}
  {H Q τ κ ν t v R B C : ℝ}

theorem Axis.mono (h : Axis F P S Q t H m r B) (hQ : 0 ≤ Q) (h' : B ≤ C) :
    Axis F P S Q t H m r C := by
  intro v u
  exact (h v u).trans (by gcongr)

private theorem contract {p : ℝ → Prop} (hC : 0 < C) (h : ∃ B, p B)
    (grow : ∀ {B B'}, p B → B ≤ B' → p B')
    (step : ∀ B, 0 ≤ B → p B → p (C + B/2)) : p (3*C) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (B/C)
  have reduce (j : ℕ) : p ((j+3)*C) → p (3*C) := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      apply ih
      refine grow (step _ (by positivity) hj) ?_
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hC.le]
  exact reduce n (grow hB (by linarith [(div_lt_iff₀ hC).mp hn]))

private theorem point (hf : F.Admissible) (p : Lengths d τ κ) (hτ : 0 ≤ τ)
    (hr : reflects F R (1/2)) (hR : 1 ≤ R) (hm : ShortMean F p.P C m)
    (hc : 0 ≤ C) (hk : 2*d+2 ≤ k) (hk' : d+r ≤ k) (hD : 1/H ≤ 2-p.D)
    (hdisc : smoothingFactor k p.D H * (reflectionCost d p.ν R H * translationCost p.P m H) ≤ 1/2)
    (h : Scale H Q) (ht : |t| ≤ Q^τ) (hb : Budget F S Q) (hv : |v| ≤ Q^p.ν)
    (hB : 0 ≤ B) (hbound : Axis F p.P S Q t H m r B) (u : ℝ) :
    ‖vec S (fun i => G F p.P Q u i (line (abscissa H Q) (t+v)))‖ ≤
      (C+B/2) * Q * (1+|v|)^r * (1+|u|)^m := by
  have h0 : 0 < Q := by linarith [h.large]
  have h₁ := h.step
  have h₂ := h.small
  have h₃ := h.pos
  have h₄ : 0 < R := by linarith
  have hd := p.positive hτ
  let U := reflectionCost d p.ν R H * translationCost p.P m H
  have hp : 0 ≤ U := by unfold U reflectionCost translationCost; positivity
  have hg := approximate hf hm h.large hb u hk hk' (mul_pos hd h.log).le h₁
    (h.room hD) (s := line (abscissa H Q) (t+v))
    (by simp [abscissa];linarith) (by simp [abscissa];linarith)
    (by simp [abscissa];linarith) (by simp [abscissa];linarith)
    (by positivity : 0 ≤ U * (B * Q * (1+|v|)^r * (1+|u|)^m))
    (reflected hf hr hR h hτ p.reach ht hv hb hB hbound u)
  have he : -(p.D * Real.log Q) * alpha H Q = -p.D * H := by
    linear_combination -p.D * h.cancel
  rw [he] at hg
  have hw : 0 ≤ B * Q * (1+|v|)^r * (1+|u|)^m := by positivity
  have hs := mul_le_mul_of_nonneg_right hdisc hw
  have hs' : C * Q * (1+|u|)^m ≤ C * Q * (1+|v|)^r * (1+|u|)^m :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by simp))) (by positivity)
  refine hg.trans ?_
  unfold U
  unfold smoothingFactor at hs
  linarith

private theorem rough (hg : Crude F P τ C) (h : Scale H Q) (ht : |t| ≤ Q^τ)
    (hb : Budget F S Q) (v u : ℝ) :
    ‖vec S (fun i => G F P Q u i (line (abscissa H Q) (t+v)))‖ ≤
      C * Q * Q ^ expense d P τ * (1+|v|)^(2*d) := by
  have ha := h.step
  simpa using hg Q h.large t ht S hb (line (abscissa H Q) (t+v))
    (by simp [abscissa];linarith) u

theorem absorb (hf : F.Admissible) (p : Lengths d τ κ) (hτ : 0 ≤ τ)
    (hr : reflects F R (1/2)) (hR : 1 ≤ R) (hm : ShortMean F p.P C m)
    {E : ℝ} (hg : Crude F p.P τ E) (he : 1 ≤ E) (hc : 1 ≤ C)
    (hk : 2*d+2 ≤ k) (hk' : d+(2*d+r) ≤ k)
    (hex : expense d p.P τ ≤ p.ν * r) (hD : 1/H ≤ 2-p.D)
    (hdisc : smoothingFactor k p.D H * (reflectionCost d p.ν R H * translationCost p.P m H) ≤ 1/2)
    (h : Scale H Q) (ht : |t| ≤ Q^τ) (hb : Budget F S Q) :
    Axis F p.P S Q t H m (2*d+r) (3*(C+E)) := by
  have h0 : 0 < Q := by linarith [h.large]
  have h1 : 1 ≤ Q := by linarith [h.large]
  have h2 : 0 < E := by linarith
  have h3 : 0 < C := by linarith
  refine contract (p := Axis F p.P S Q t H m (2*d+r)) (by positivity) ?_
    (fun hB hB' => hB.mono h0.le hB') ?_
  · refine ⟨E * Q ^ expense d p.P τ,fun v u => (rough hg h ht hb v u).trans ?_⟩
    rw [mul_right_comm E Q]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by omega)) (by positivity)
  intro B hB hbound v u
  rcases le_total |v| (Q^p.ν) with hv|hv
  · refine (point hf p hτ hr hR hm h3.le hk hk' hD hdisc h ht hb hv hB hbound u).trans ?_
    gcongr; linarith
  have hv' : Q ^ expense d p.P τ ≤ (1+|v|)^r := by
    refine (Real.rpow_le_rpow_of_exponent_le h1 hex).trans ?_
    rw [Real.rpow_mul_natCast h0.le]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (rough hg h ht hb v u).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  rw [pow_add,mul_right_comm (E*Q),← mul_assoc]
  gcongr
  linarith

end TruthMines.Results.TwistClusters
