module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.PrimeTwists

/-! # Integral lifts and the two factorizations of a signed prime matrix -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Finset
open scoped MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

/-- The untwisted conductor-one character gives the Fricke pair at level N;
there is no separate assumption about their transformation. -/
theorem untwisted_fricke {M N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) (h : PairedTwists M N k χ a b) :
    fourier a ∣[(k : ℤ)] (fricke N).toGL = fourier b := by
  let ψ : DirichletCharacter ℂ 1 := 1
  have hψ (x : ZMod 1) : ψ x = 1 := by rw [Subsingleton.elim x (1 : ZMod 1), map_one]
  have hg : gaussSum ψ ZMod.stdAddChar = 1 := by
    have hA (x : ZMod 1) : ZMod.stdAddChar x = 1 := by
      rw [Subsingleton.elim x (0 : ZMod 1), AddChar.map_zero_eq_one]
    simp [gaussSum, hψ, hA]
  have ht (v : ℕ → ℂ) : twist ψ v = v := by ext n; simp [twist, hψ]
  have H := primitive_fricke ha0 hb0 ha hb h ψ (by simp) DirichletCharacter.isPrimitive_one_level_one
  have hi : ψ⁻¹ = ψ := by dsimp [ψ]; simp
  simpa [hi, ht, hψ, hg] using H

/-- The actual Fourier function is invariant under every integer translation. -/
theorem fourier_int_period (a : ℕ → ℂ) (k : ℤ) (n : ℤ) :
    fourier a ∣[k] (translation n).toGL = fourier a := by
  funext z
  rw [slash_translation_apply]
  let F (x : ℝ) := fourier a (x +ᵥ z)
  have hp : Function.Periodic F 1 := by
    intro t
    have e := congrFun (fourier_T a 0) (t +ᵥ z)
    rw [ModularForm.SL_slash_apply, modular_T_smul] at e
    simpa [F, add_comm t 1, add_vadd] using e
  have h := hp.int_mul n 0
  simpa [F] using h

/-- Changing the residue representative changes the translate by an integral
period; no sign convention for the preferred representatives is needed. -/
theorem translated_lift {q : ℕ} [NeZero q] (a : ℕ → ℂ) (k : ℤ) (u : ZMod q) (m : ℤ)
    (hm : (m : ZMod q) = u) :
    fourier a ∣[k] (translation ((u.val : ℝ) / q)).toGL =
      fourier a ∣[k] (translation ((m : ℝ) / q)).toGL := by
  have e : ((u.val : ℤ) : ZMod q) = (m : ZMod q) := by simp [hm]
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  have hl' : (m : ℝ) - (u.val : ℝ) = (q : ℝ) * (l : ℝ) := by exact_mod_cast hl
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have he : (m : ℝ) / q = (l : ℝ) + (u.val : ℝ) / q := by field_simp; linarith
  rw [he, ← translation_mul, map_mul, SlashAction.slash_mul, fourier_int_period]

/-- Determinant-one square-root normalization gives the exact matrix
factorization; the lower-left entry is a multiple of the original level. -/
theorem pair_fricke_relation {N p : ℕ} [NeZero N] [NeZero p] (u v d : ℝ)
    (h : (p : ℝ) * d - u * ((N : ℝ)*v) = 1) :
    pairMatrix p d u ((N : ℝ)*v) h * translation (u / p) * fricke (N*p^2) =
      fricke N * translation (v / p) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN
  have hsp : Real.sqrt (N*p^2 : ℕ) = Real.sqrt N * p := by
    push_cast; rw [Real.sqrt_mul hN.le, Real.sqrt_sq hp.le]
  have h2 := Real.sq_sqrt hN.le
  apply Subtype.ext
  change (!![(p : ℝ), -u; -((N : ℝ)*v), d] : Matrix (Fin 2) (Fin 2) ℝ) * !![1,u/p;0,1] *
    !![0,-(Real.sqrt (N*p^2 : ℕ))⁻¹;Real.sqrt (N*p^2 : ℕ),0] =
    !![0,-(Real.sqrt N)⁻¹;Real.sqrt N,0] * !![1,v/p;0,1]
  rw [hsp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hp.ne',hs.ne']
  · exact Or.inl (by ring)
  · linear_combination h
  · rw [h2]; ring

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
