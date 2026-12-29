import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-!
# Relative gauge changes and two elliptic systems

The two norm estimates are formulated in real normed algebras so that they
can be used directly with unit quaternions. The last identities allow
rectangular gradients, different weights at every site, and a common
regularizer. Analytic bounds on the unobserved Wilson links are separate.
-/

set_option autoImplicit false
noncomputable section
namespace Midpoint

section Norm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private lemma doubleNorm (a : A) : ‖a+a‖ = 2 * ‖a‖ := by
  rw [← two_smul ℝ a, norm_smul]
  norm_num

/-- For two half rotations close to the identity, a bound on the
intertwining error of their squares controls the half rotations. -/
theorem half_intertwining {p q x : A} {δ ρ : ℝ}
    (hp : ‖p - 1‖ ≤ δ) (hq : ‖q - 1‖ ≤ δ) (hd : δ ≤ 1/2)
    (hs : ‖p*p*x - x*(q*q)‖ ≤ 2*ρ) :
    ‖p*x-x*q‖ ≤ 2*ρ := by
  let a := p*x-x*q
  have h : a+a = p*p*x - x*(q*q) - (p-1)*a - a*(q-1) := by
    unfold a
    noncomm_ring
  have h₁ : ‖(p-1)*a‖ ≤ 1/2 * ‖a‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hp.trans hd) (norm_nonneg _))
  have h₂ : ‖a*(q-1)‖ ≤ ‖a‖ * (1/2) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hq.trans hd) (norm_nonneg _))
  have hx : 2 * ‖a‖ ≤ 2*ρ + 1/2 * ‖a‖ + ‖a‖ * (1/2) := by
    rw [← doubleNorm a, h]
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hs h₁)) h₂)
  change ‖a‖ ≤ 2*ρ
  linarith

/-- Opposite half rotations cancel the first variation in the sum.
In the difference they give twice the intertwining error. -/
theorem opposite_halves {p q r s x y : A} {δ ρ : ℝ}
    (hrp : r*p = 1) (hqs : q*s = 1) (hs : ‖s‖ ≤ 1)
    (hp : ‖p - 1‖ ≤ δ) (hq : ‖q - 1‖ ≤ δ)
    (hr : ‖1 - r‖ ≤ δ) (hs' : ‖s - 1‖ ≤ δ)
    (hd : δ ≤ 1/2) (hxy : ‖x-y‖ ≤ ρ)
    (hsq : ‖p*p*x - x*(q*q)‖ ≤ 2*ρ) :
    ‖(r*x*q + p*y*s) - (x+y)‖ ≤ 6*δ*ρ ∧
    ‖(r*x*q - p*y*s) - (x-y) + ((p*x-x*q) + (p*x-x*q))‖ ≤ 6*δ*ρ := by
  let a := p*x-x*q
  let b := (p-1)*(x-y)-(x-y)*(q-1)
  have ha : ‖a‖ ≤ 2*ρ := half_intertwining hp hq hd hsq
  have hd₀ : 0 ≤ δ := (norm_nonneg _).trans hp
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hxy
  have hb : ‖b‖ ≤ δ*ρ + ρ*δ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · exact (norm_mul_le _ _).trans (mul_le_mul hp hxy (norm_nonneg _) hd₀)
    · exact (norm_mul_le _ _).trans (mul_le_mul hxy hq (norm_nonneg _) hρ)
  have h₁ : ‖(1-r)*a‖ ≤ δ*(2*ρ) :=
    (norm_mul_le _ _).trans (mul_le_mul hr ha (norm_nonneg _) hd₀)
  have h₂ : ‖a*(s-1)-b*s‖ ≤ (2*ρ)*δ + (δ*ρ+ρ*δ)*1 := by
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · exact (norm_mul_le _ _).trans (mul_le_mul ha hs' (norm_nonneg _) (by positivity))
    · exact (norm_mul_le _ _).trans (mul_le_mul hb hs (norm_nonneg _) (by positivity))
  have hx : r*x*q - x + a = (1-r)*a := by
    have he : r*(p*x) = x := by rw [← mul_assoc, hrp, one_mul]
    unfold a
    rw [sub_mul, one_mul, mul_sub r, he]
    noncomm_ring
  have hy : p*y*s - y - a = a*(s-1)-b*s := by
    have he : y*(q*s) = y := by rw [hqs, mul_one]
    unfold a b
    calc
      _ = p*y*s - y*(q*s) - (p*x-x*q) := by rw [he]
      _ = _ := by noncomm_ring
  have ht : δ*(2*ρ) + ((2*ρ)*δ + (δ*ρ+ρ*δ)*1) = 6*δ*ρ := by ring
  constructor
  · rw [show r*x*q + p*y*s - (x+y) = (1-r)*a + (a*(s-1)-b*s) by rw [← hx, ← hy]; abel]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ht)
  · change ‖r*x*q - p*y*s - (x-y) + (a+a)‖ ≤ _
    rw [show r*x*q - p*y*s - (x-y) + (a+a) = (1-r)*a - (a*(s-1)-b*s) by
      rw [← hx, ← hy]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ht)

end Norm

section Resolvent

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {D D' : Matrix κ ι ℝ} {R G G' : Matrix ι ι ℝ}

omit [DecidableEq κ] in
/-- Resolvent change with the two gradient factors kept separate. -/
theorem resolvent_change
    (h : (Dᵀ * D + R)*G = 1) (h' : G'*(D'ᵀ * D' + R) = 1) :
    G' - G = - (G' * D'ᵀ) * (D'-D) * G - G' * (D'-D)ᵀ * (D*G) := by
  calc
    _ = G'*((Dᵀ*D+R)*G) - (G'*(D'ᵀ*D'+R))*G := by rw [h, h', Matrix.mul_one, Matrix.one_mul]
    _ = _ := by
      simp only [Matrix.transpose_sub, Matrix.mul_assoc, Matrix.neg_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel

/-- Finite variation of the operator taking edge currents to potentials. -/
theorem current_change
    (h : (Dᵀ * D + R)*G = 1) (h' : G'*(D'ᵀ * D' + R) = 1) :
    G'*D'ᵀ - G*Dᵀ =
      G' * (D'-D)ᵀ * (1 - D*(G*Dᵀ)) - (G'*D'ᵀ)*(D'-D)*(G*Dᵀ) := by
  calc
    _ = (G'-G)*Dᵀ + G'*(D'-D)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    _ = _ := by
      rw [resolvent_change h h']
      simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one]
      abel

/-- Exact comparison of the two elliptic readings, for any number of columns. -/
theorem completion_change {ν : Type*}
    (h : (Dᵀ * D + R)*G = 1) (h' : G'*(D'ᵀ * D' + R) = 1)
    (z : Matrix ι ν ℝ) (q q' r : Matrix κ ν ℝ)
    (hq : q'-q = -(D'*z)+r) :
    (G'*D'ᵀ)*q' - (G*Dᵀ)*q =
      -((1-G'*R)*z) + (G'*D'ᵀ)*r
      + G'*(D'-D)ᵀ*(q-D*((G*Dᵀ)*q))
      - (G'*D'ᵀ)*(D'-D)*((G*Dᵀ)*q) := by
  have ht : (G'*D'ᵀ)*D' = 1-G'*R := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc] at h'
    exact eq_sub_of_add_eq h'
  calc
    _ = (G'*D'ᵀ)*(q'-q) + (G'*D'ᵀ - G*Dᵀ)*q := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    _ = _ := by
      rw [hq, current_change h h', Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, ht]
      simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]
      abel

end Resolvent

open scoped InnerProductSpace

/-- The Hilbert space step of the information inequality. In the application
X is the sum of the three score-weighted tangents and I is the sum of the
second moments of the scores. The last input is integration by parts. -/
theorem information_price {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e R X : H} {I : ℝ} (hr : ‖R‖^2 = 3) (hx : ‖X‖^2 = 8*I)
    (ht : ⟪X, R⟫_ℝ = 0) (hi : ⟪e, X - (8:ℝ) • R⟫_ℝ = 24) :
    576 / (8*I+192) ≤ ‖e‖^2 := by
  have hv : ‖X - (8:ℝ) • R‖^2 = 8*I+192 := by
    have ht' : ⟪R, X⟫_ℝ = 0 := (real_inner_comm X R).trans ht
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        ht, ht']
    simp only [real_inner_self_eq_norm_sq, hr, hx]
    ring
  have hpos : 0 < 8*I+192 := by linarith [sq_nonneg ‖X‖]
  rw [div_le_iff₀ hpos, ← hv, ← mul_pow]
  have hp := real_inner_le_norm e (X - (8:ℝ) • R)
  rw [hi] at hp
  exact le_trans (by norm_num : (576:ℝ) ≤ 24^2) (pow_le_pow_left₀ (by norm_num) hp 2)

end Midpoint
