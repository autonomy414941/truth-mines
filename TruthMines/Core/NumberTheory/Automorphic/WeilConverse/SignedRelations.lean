module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.IntegralLifts

/-! # Derivation of the two signed prime relations from the primitive twists -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

theorem slash_sub_smul_sl (k : ℤ) (c : ℂ) (A : SL(2, ℝ)) (f g : ℍ → ℂ) :
    (f - c • g) ∣[k] A.toGL = f ∣[k] A.toGL - c • g ∣[k] A.toGL := by
  simp [sub_eq_add_neg, ModularForm.smul_slash, UpperHalfPlane.σ]

private theorem cancel_slash {F G : ℍ → ℂ} (k : ℤ) (W : GL (Fin 2) ℝ)
    (H : F ∣[k] W = G ∣[k] W) : F = G := by
  have e := congrArg (fun Z : ℍ → ℂ => Z ∣[k] W⁻¹) H
  simpa [← SlashAction.slash_mul] using e

private theorem factor_slash {M N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) (H : PairedTwists M N k χ a b)
    {p : ℕ} [NeZero p] (u v d : ℝ) (h : (p : ℝ) * d - u * ((N : ℝ)*v) = 1) :
    (((fourier a ∣[(k : ℤ)] (pairMatrix p d u ((N : ℝ)*v) h).toGL) ∣[(k : ℤ)]
      (translation (u/p)).toGL) ∣[(k : ℤ)] (fricke (N*p^2)).toGL) =
      fourier b ∣[(k : ℤ)] (translation (v/p)).toGL := by
  have e := congrArg (fun A : SL(2, ℝ) => fourier a ∣[(k : ℤ)] A.toGL)
    (pair_fricke_relation u v d h)
  simpa only [map_mul, SlashAction.slash_mul, untwisted_fricke ha0 hb0 ha hb H] using e

private theorem reverse_of_determinant {N p q : ℕ} [Fact p.Prime] {u v : ℤ}
    (h : (p : ℤ) * q - u * ((N : ℤ)*v) = 1) :
    (u : ZMod p) ≠ 0 ∧ reverseResidue N (u : ZMod p) = (v : ZMod p) := by
  have e := congrArg (Int.castRingHom (ZMod p)) h
  have hneg : (u : ZMod p) * ((N : ZMod p) * (v : ZMod p)) = -1 := by
    simpa [eq_neg_iff_add_eq_zero] using congrArg Neg.neg e
  have hu : (u : ZMod p) ≠ 0 := by intro h; simp [h] at hneg
  have hn : (N : ZMod p) ≠ 0 := by intro h; simp [h] at hneg
  refine ⟨hu, ?_⟩
  unfold reverseResidue
  field_simp [hu, hn]
  linear_combination -hneg

/-- For any determinant-one integral matrix with prime top-left entry, the
translated defects agree after reversing both off-diagonal signs. This is a
consequence of the original analytic twist hypotheses. -/
theorem signed_prime_relation {M N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) (H : PairedTwists M N k χ a b)
    {p q : ℕ} [Fact p.Prime] (hp : p.Coprime (M*N)) (u v : ℤ)
    (hd : (p : ℤ)*q - u*((N : ℤ)*v) = 1) :
    (fourier a - χ (p : ZMod N) • (fourier a ∣[(k : ℤ)]
      (pairMatrix p q u ((N : ℝ)*v) (by exact_mod_cast hd)).toGL)) ∣[(k : ℤ)]
      (translation ((u : ℝ)/p)).toGL =
    (fourier a - χ (p : ZMod N) • (fourier a ∣[(k : ℤ)]
      (oppositePair p q u ((N : ℝ)*v) (by exact_mod_cast hd)).toGL)) ∣[(k : ℤ)]
      (translation (-((u : ℝ)/p))).toGL := by
  let W := (fricke (N*p^2)).toGL
  let C := χ (p : ZMod N)
  have hR : (p : ℝ)*q - (u : ℝ)*((N : ℝ)*v) = 1 := by exact_mod_cast hd
  have hm : (p : ℝ)*q - (-(u : ℝ))*((N : ℝ)*(-(v : ℝ))) = 1 := by simpa using hR
  have hpF := factor_slash ha0 hb0 ha hb H (u : ℝ) (v : ℝ) (q : ℝ) hR
  have hmF := factor_slash ha0 hb0 ha hb H (-(u : ℝ)) (-(v : ℝ)) (q : ℝ) hm
  have em : pairMatrix p q (-(u : ℝ)) ((N : ℝ)*(-(v : ℝ))) hm =
      oppositePair p q u ((N : ℝ)*v) hR := by
    apply Subtype.ext
    change !![(p : ℝ),-(-(u : ℝ));-((N : ℝ)*(-(v : ℝ))),q] = !![(p : ℝ),(u : ℝ);(N : ℝ)*v,q]
    simp
  rw [em] at hmF
  obtain ⟨hu,hr⟩ := reverse_of_determinant hd
  have hr' : reverseResidue N (-(u : ZMod p)) = -(v : ZMod p) := by
    simpa [reverseResidue] using congrArg Neg.neg hr
  have hraw : ((fourier a ∣[(k : ℤ)] (translation ((u : ℝ)/p)).toGL) ∣[(k : ℤ)] W) -
      C • (fourier b ∣[(k : ℤ)] (translation ((v : ℝ)/p)).toGL) =
      ((fourier a ∣[(k : ℤ)] (translation (-(u : ℝ)/p)).toGL) ∣[(k : ℤ)] W) -
      C • (fourier b ∣[(k : ℤ)] (translation (-(v : ℝ)/p)).toGL) := by
    funext z
    have Z := prime_discrepancies ha0 hb0 ha hb H hp z (isUnit_iff_ne_zero.mpr hu)
      (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hu))
    rw [hr, hr', translated_lift a k _ u rfl, translated_lift a k _ (-u) (by push_cast; rfl),
      translated_lift b k _ v rfl, translated_lift b k _ (-v) (by push_cast; rfl)] at Z
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg, W, C] using Z
  apply cancel_slash (k : ℤ) (fricke (N*p^2)).toGL
  rw [← neg_div]
  simp only [slash_sub_smul_sl, hpF, hmF]
  exact hraw

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
