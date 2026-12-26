module

public import TruthMines.Results.TwistPatterns.Polar.Move

/-! # Reflection and zero multiplicities for the combined blocks -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Polar

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch

variable {c B : ℝ} {A : Step c}

lemma Step.dual_eq (D : Step c) (i : Twist) : D.a (dual i) = D.a i := by
  by_cases hi : dual i = i
  · rw [hi]
  · have h : dual (dual i) ≠ dual i := by
      rw [show dual (dual i) = i from charsP.bar_bar i]
      exact Ne.symm hi
    rw [D.realOnly _ h, D.realOnly _ hi]

lemma extend (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ s : ℂ, s ≠ 1 / 2 → f s = g s) (s : ℂ) : f s = g s :=
  (dense_compl_singleton (1 / 2 : ℂ)).induction (P := fun z => f z = g z)
    (fun z hz => he z hz) (isClosed_eq hf hg) s

lemma Realized.conjugate {n L : ℕ} {hn : 8 ≤ n} {hL : Large L} {S : Local (parameters B)}
    (R : Realized hn hL A S) (he : Even n) (i : Twist) (s : ℂ) :
    R.moved (dual i) (conj s) = conj (R.moved i s) := by
  refine extend (fun z => R.moved (dual i) (conj z)) (fun z => conj (R.moved i z))
    ((R.entire _).continuous.comp continuous_conj)
    (continuous_conj.comp (R.entire _).continuous) ?_ s
  intro z hz
  have hz' : conj z ≠ 1 / 2 := by
    intro h
    apply hz
    simpa [map_ofNat] using congrArg (starRingEnd ℂ) h
  have h : R.F.Lam (dual i) (conj z) = conj (R.F.Lam i z) := by
    simpa only [conj_conj, charsP] using R.F.Lam_conj i (conj z)
  rw [R.away he _ hz', R.away he _ hz, h, A.dual_eq]
  simp [ratio, map_ofNat]

variable {L : ℕ} {hL : Large L} {hL' : Large (L + 8)}
variable {S T : Local (parameters B)}
variable (R : Realized (n := 8) (le_refl 8) hL A S)
variable (R' : Realized (n := 12) (Nat.le_add_right 8 4) hL' A.neg T)

def pair (i : Twist) := R.moved i * R'.moved i

lemma pair_entire (i : Twist) : Differentiable ℂ (pair R R' i) :=
  (R.entire _).mul (R'.entire _)

lemma pair_conjugate (i : Twist) (s : ℂ) :
    pair R R' (dual i) (conj s) = conj (pair R R' i s) := by
  rw [pair, pair, Pi.mul_apply, Pi.mul_apply, R.conjugate (by decide),
    R'.conjugate (by decide), map_mul]

lemma pair_equation (i : Twist) (s : ℂ) :
    pair R R' i s = gauss i ^ 40 * pair R R' (dual i) (1 - s) := by
  have hcont := (pair_entire R R' (dual i)).continuous
  refine extend _ (fun z => gauss i ^ 40 * pair R R' (dual i) (1 - z))
    (pair_entire R R' i).continuous (by fun_prop) ?_ s
  intro z hz
  have hz' : 1 - z ≠ 1 / 2 := by intro h; apply hz; linear_combination -h
  have e : R.F.Lam i z = sign 8 i * R.F.Lam (dual i) (1 - z) := R.F.Lam_fe i z
  have e' : R'.F.Lam i z = sign 12 i * R'.F.Lam (dual i) (1 - z) := R'.F.Lam_fe i z
  rw [pair, pair, Pi.mul_apply, Pi.mul_apply, R.away (by decide) _ hz,
    R'.away (by decide) _ hz, R.away (by decide) _ hz', R'.away (by decide) _ hz',
    e, e', ← sign_product, A.dual_eq, A.neg.dual_eq]
  have hr (b : ℝ) : ratio b (1 - z) = ratio (-b) z := by
    rw [ratio, ratio, ofReal_neg, show 1 - z - 1 / 2 = -(z - 1 / 2) by ring,
      show -(z - 1 / 2) - b = -(z - 1 / 2 - -b) by ring, neg_div_neg_eq]
  rw [hr, hr]
  simp only [Step.neg, neg_neg]
  ring

lemma pair_zeros (i : Twist) (s : ℂ) (hs : s.re ≠ 1 / 2) :
    pair R R' i s = 0 ↔ s = 1 / 2 + (A.a i : ℂ) ∨ s = 1 / 2 - (A.a i : ℂ) := by
  rw [pair, Pi.mul_apply, mul_eq_zero, R.zeros (by decide) i hs, R'.zeros (by decide) i hs]
  simp only [Step.neg, ofReal_neg, sub_eq_add_neg]

lemma pair_simple (i : Twist) (s : ℂ) (hs : s.re ≠ 1 / 2) (hz : pair R R' i s = 0) :
    deriv (pair R R' i) s ≠ 0 := by
  have hboth (h₁ : R.moved i s = 0) (h₂ : R'.moved i s = 0) : False := by
    apply Realized.off_center hs
    have hx := (R.zeros (by decide) i hs).mp h₁
    have hy := (R'.zeros (by decide) i hs).mp h₂
    simp only [Step.neg, ofReal_neg] at hy
    linear_combination hx / 2 + hy / 2
  rw [pair, Pi.mul_apply, mul_eq_zero] at hz
  rw [pair, deriv_mul (R.entire i s) (R'.entire i s)]
  rcases hz with h | h
  · rw [h, zero_mul, add_zero]
    exact mul_ne_zero (R.simple (by decide) i hs h) (hboth h)
  · rw [h, mul_zero, zero_add]
    exact mul_ne_zero (fun h₀ => hboth h₀ h) (R'.simple (by decide) i hs h)

lemma pair_order {i : Twist} (hi : dual i = i) :
    analyticOrderAt (pair R R' i) (1 / 2) = if A.a i = 0 then 2 else 0 := by
  rw [pair, analyticOrderAt_mul ((R.entire i).analyticAt _) ((R'.entire i).analyticAt _),
    R.order_center (by decide) hi, R'.order_center (by decide) hi]
  simp only [Step.neg, neg_eq_zero]
  split <;> norm_num

end TruthMines.Results.TwistPatterns.Polar
