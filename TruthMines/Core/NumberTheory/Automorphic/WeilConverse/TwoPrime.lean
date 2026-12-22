module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.SignedRelations

/-! # Weil's nebentypus law for all matrices with suitable prime diagonal entries -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

/-- Inversion interchanges the diagonal entries and reverses the two signs. -/
theorem pair_inverse {p q u c : ℝ} (h : p*q-u*c=1) :
    (pairMatrix p q u c h)⁻¹ = oppositePair q p u c (by linarith) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  change !![q,-(-u);-(-c),p] = !![q,u;c,p]; simp

theorem opposite_inverse {p q u c : ℝ} (h : p*q-u*c=1) :
    (oppositePair p q u c h)⁻¹ = pairMatrix q p u c (by linarith) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

/-- Reversing the prime and inverse relations multiplies both discrepancies
by the same character value. The product of the two values is exactly one. -/
private theorem inverse_defect (k : ℤ) (f : ℍ → ℂ) (A T : SL(2,ℝ)) {P Q : ℂ} (h : P*Q=1) :
    (f - P • (f ∣[k] A.toGL)) ∣[k] ((A⁻¹ * T).toGL) =
      (-P) • ((f - Q • (f ∣[k] (A⁻¹).toGL)) ∣[k] T.toGL) := by
  rw [map_mul, SlashAction.slash_mul, slash_sub_smul_sl, ← SlashAction.slash_mul, ← map_mul,
    mul_inv_cancel, map_one, SlashAction.slash_one]
  have e : f ∣[k] (A⁻¹).toGL - P • f = (-P) • (f - Q • (f ∣[k] (A⁻¹).toGL)) := by
    funext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -((f ∣[k] (A⁻¹).toGL) z) * h
  rw [e, ModularForm.smul_slash]; simp [UpperHalfPlane.σ]

/-- The original analytic assumptions imply the actual matrix law at any pair
of admissible prime diagonal entries. Nothing about signed defects is assumed. -/
theorem two_prime_law {M N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) (H : PairedTwists M N k χ a b) (hk : 0 < k)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p.Coprime (M*N)) (hq : q.Coprime (M*N))
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (u v : ℤ) (hd : (p : ℤ)*q - u*((N : ℤ)*v) = 1) :
    fourier a ∣[(k : ℤ)] (pairMatrix p q u ((N : ℝ)*v) (by exact_mod_cast hd)).toGL =
      χ (q : ZMod N) • fourier a := by
  let f := fourier a
  let P := χ (p : ZMod N)
  let Q := χ (q : ZMod N)
  have hR : (p : ℝ)*q - (u : ℝ)*((N : ℝ)*v) = 1 := by exact_mod_cast hd
  let A := pairMatrix p q u ((N : ℝ)*v) hR
  let B := oppositePair p q u ((N : ℝ)*v) hR
  let E := f - P • (f ∣[(k : ℤ)] A.toGL)
  let E' := f - P • (f ∣[(k : ℤ)] B.toGL)
  have hPQ : P * Q = 1 := by
    have e := congrArg (Int.castRingHom (ZMod N)) hd
    have e' : (p : ZMod N) * (q : ZMod N) = 1 := by simpa using e
    simpa [P,Q] using congrArg χ e'
  have h₁ := signed_prime_relation ha0 hb0 ha hb H hp u v hd
  have hd' : (q : ℤ)*p - (-u)*((N : ℤ)*(-v)) = 1 := by linear_combination hd
  have h₂ := signed_prime_relation ha0 hb0 ha hb H hq (-u) (-v) hd'
  have eA : pairMatrix q p ((-u : ℤ) : ℝ) ((N : ℝ)*((-v : ℤ) : ℝ)) (by exact_mod_cast hd') = A⁻¹ := by
    rw [show A⁻¹ = _ from pair_inverse hR]
    apply Subtype.ext; change !![(q : ℝ),-((-u : ℤ) : ℝ);-((N : ℝ)*((-v : ℤ) : ℝ)),p]=!![_,_;_,_]
    push_cast; simp
  have eB : oppositePair q p ((-u : ℤ) : ℝ) ((N : ℝ)*((-v : ℤ) : ℝ)) (by exact_mod_cast hd') = B⁻¹ := by
    rw [show B⁻¹ = _ from opposite_inverse hR]
    apply Subtype.ext; change !![(q : ℝ),((-u : ℤ) : ℝ);((N : ℝ)*((-v : ℤ) : ℝ)),p]=!![_,_;_,_]
    push_cast; simp
  rw [eA, eB] at h₂
  simp only [Int.cast_neg, neg_div, neg_neg] at h₂
  have hh₂ : E ∣[(k : ℤ)] ((A⁻¹ * translation (-((u : ℝ)/q))).toGL) =
      E' ∣[(k : ℤ)] ((B⁻¹ * translation ((u : ℝ)/q)).toGL) := by
    change (f-P•_) ∣[_] _ = (f-P•_) ∣[_] _
    rw [inverse_defect _ f A _ hPQ, inverse_defect _ f B _ hPQ, h₂]
  have he : MDiff E := (mdiff_fourier ha).sub
    (mdifferentiable_const.mul ((mdiff_fourier ha).slash _ _))
  have ez : E = 0 := zero_of_two_signed_relations hp3 hq3 hR hk he h₁ hh₂
  have ef : f = P • (f ∣[(k : ℤ)] A.toGL) := sub_eq_zero.mp ez
  change f ∣[(k : ℤ)] A.toGL = Q • f
  nth_rw 2 [ef]
  rw [smul_smul, mul_comm Q P, hPQ, one_smul]

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
