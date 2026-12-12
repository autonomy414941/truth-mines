import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import TruthMines.FanSubfieldObstruction.NrcRationalLines

/-!
# Galois quadratic minimal polynomials of `GF(81) \ GF(9)` elements

Every element `t ∈ GF(81)` outside an embedded copy `φ(GF(9))` satisfies a
monic irreducible quadratic `t^2 + φ(a) t + φ(b) = 0` with `a, b ∈ GF(9)`,
namely `(T - t)(T - t^9) = T^2 - (t + t^9) T + t^10`. Testing a degree-`≤ 4`
polynomial `g ∈ GF(9)[T]` for roots in `GF(81) \ φ(GF(9))` therefore reduces
to checking finite remainders modulo the `36` monic irreducible quadratics
over `GF(9)`.
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Polynomial

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private abbrev GF81 := GaloisField 3 4

private theorem f9_pow_nine : ∀ s : F9, s ^ 9 = s := by decide +kernel

private theorem gf81_pow_81 (z : GF81) : z ^ 81 = z := by
  classical
  let _ := Fintype.ofFinite GF81
  have hcard : Fintype.card GF81 = 81 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 4 (by decide)]
    decide
  simpa only [hcard] using FiniteField.pow_card z

private theorem gf81_add_pow_nine (φ : F9 →+* GF81) (x y : GF81) :
    (x + y) ^ 9 = x ^ 9 + y ^ 9 := by
  have h3 : (3 : GF81) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg φ (show (3 : F9) = 0 by decide)
  have cube (u v : GF81) : (u + v) ^ 3 = u ^ 3 + v ^ 3 := by
    linear_combination (u ^ 2 * v + u * v ^ 2) * h3
  calc
    (x + y) ^ 9 = ((x + y) ^ 3) ^ 3 := by ring
    _ = (x ^ 3 + y ^ 3) ^ 3 := by rw [cube]
    _ = (x ^ 3) ^ 3 + (y ^ 3) ^ 3 := by rw [cube]
    _ = x ^ 9 + y ^ 9 := by ring

private theorem gf81_mem_f9_of_pow_nine (φ : F9 →+* GF81) {z : GF81}
    (hz : z ^ 9 = z) : ∃ s : F9, z = φ s := by
  classical
  let P : Polynomial GF81 := X ^ 9 - X
  have hP0 : P ≠ 0 := by
    intro h0
    have hc : P.coeff 9 = 0 := by rw [h0, coeff_zero]
    simp [P, coeff_X_pow, coeff_X] at hc
  have hdeg : P.natDegree ≤ 9 := by
    dsimp [P]
    exact (natDegree_sub_le _ _).trans (by simp)
  let S : Finset GF81 := univ.image φ
  have hScard : S.card = 9 := by
    rw [card_image_of_injective univ φ.injective, card_univ, F9.card_F9]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro w hw
    obtain ⟨s, _, rfl⟩ := mem_image.mp hw
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp only [IsRoot.def, P, eval_sub, eval_pow, eval_X]
    rw [← map_pow, f9_pow_nine, sub_self]
  have hRle : P.roots.toFinset.card ≤ 9 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hdeg)
  have hSeq : S = P.roots.toFinset :=
    eq_of_subset_of_card_le hSsub (by omega)
  have hzR : z ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp [IsRoot.def, P, hz]
  rw [← hSeq] at hzR
  obtain ⟨s, _, hs⟩ := mem_image.mp hzR
  exact ⟨s, hs.symm⟩

/-- Monic quadratic `T^2 + a T + b` with no roots in `GF(9)`. -/
def IrredQuad (a b : F9) : Prop :=
  ∀ x : F9, x ^ 2 + a * x + b ≠ 0

instance (a b : F9) : Decidable (IrredQuad a b) := by
  unfold IrredQuad; infer_instance

/-- Every `t ∈ GF(81) \ φ(GF(9))` satisfies an `F9`-irreducible monic quadratic. -/
theorem gf81_minimal_quadratic (φ : F9 →+* GF81) (t : GF81)
    (ht : ∀ s : F9, t ≠ φ s) :
    ∃ a b : F9, IrredQuad a b ∧ t ^ 2 + φ a * t + φ b = 0 := by
  have htr : (-(t + t ^ 9)) ^ 9 = -(t + t ^ 9) := by
    have hneg : (-(t + t ^ 9)) ^ 9 = -((t + t ^ 9) ^ 9) := by ring
    rw [hneg, gf81_add_pow_nine φ, show (t ^ 9) ^ 9 = t ^ 81 by ring, gf81_pow_81, add_comm]
  have hnm : (t ^ 10) ^ 9 = t ^ 10 := by
    calc
      (t ^ 10) ^ 9 = t ^ 81 * t ^ 9 := by ring
      _ = t * t ^ 9 := by rw [gf81_pow_81]
      _ = t ^ 10 := by ring
  obtain ⟨a, ha⟩ := gf81_mem_f9_of_pow_nine φ htr
  obtain ⟨b, hb⟩ := gf81_mem_f9_of_pow_nine φ hnm
  have hroot : t ^ 2 + φ a * t + φ b = 0 := by
    rw [← ha, ← hb]
    ring
  refine ⟨a, b, ?_, hroot⟩
  intro x hx
  have hmap : φ x ^ 2 + φ a * φ x + φ b = 0 := by
    simpa only [map_add, map_mul, map_pow, map_zero] using congrArg φ hx
  have hfac : (t - φ x) * (t + φ x + φ a) = 0 := by
    linear_combination hroot - hmap
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact ht x (sub_eq_zero.mp h1)
  · apply ht (-x - a)
    simp only [map_sub, map_neg]
    linear_combination h2

/-- Evaluate a degree-`≤ 4` polynomial over `F9` in an extension field. -/
def evalPoly5 {K : Type*} [Field K] (φ : F9 →+* K) (g : Fin 5 → F9) (t : K) : K :=
  φ (g 0) + t * φ (g 1) + t ^ 2 * φ (g 2) + t ^ 3 * φ (g 3) + t ^ 4 * φ (g 4)

/-- Remainder `(r₀, r₁)` of `g₀ + g₁ T + g₂ T² + g₃ T³ + g₄ T⁴` modulo `T² + a T + b`. -/
def remModQuad (g : Fin 5 → F9) (a b : F9) : F9 × F9 :=
  let c2 := g 2 - b * g 4
  let c3 := g 3 - a * g 4
  let c1 := g 1 - b * c3
  let c2' := c2 - a * c3
  (g 0 - b * c2', c1 - a * c2')

/-- At any root of `t^2 + φ a * t + φ b = 0`, `evalPoly5 φ g t` reduces to `remModQuad`. -/
theorem evalPoly5_eq_remModQuad {K : Type*} [Field K] (φ : F9 →+* K)
    (g : Fin 5 → F9) (a b : F9) {t : K} (hq : t ^ 2 + φ a * t + φ b = 0) :
    evalPoly5 φ g t = φ (remModQuad g a b).1 + t * φ (remModQuad g a b).2 := by
  simp only [evalPoly5, remModQuad, map_sub, map_mul]
  let c3 : K := φ (g 3) - φ a * φ (g 4)
  let c2' : K := (φ (g 2) - φ b * φ (g 4)) - φ a * c3
  linear_combination (t ^ 2 * φ (g 4) + t * c3 + c2') * hq

private theorem rem_nonzero {K : Type*} [Field K] (φ : F9 →+* K) {t : K}
    (ht : ∀ s : F9, t ≠ φ s) {r : F9 × F9} (hr : r ≠ (0, 0)) :
    φ r.1 + t * φ r.2 ≠ 0 := by
  by_cases h2 : r.2 = 0
  · have h1 : r.1 ≠ 0 := fun h1 => hr (Prod.ext h1 h2)
    simpa [h2] using (map_ne_zero φ).mpr h1
  · intro he
    apply ht (-r.1 / r.2)
    rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr h2)]
    linear_combination he

/-- If `remModQuad g a b ≠ (0, 0)` on all irreducible quadratics, `g` has no
roots in `GF(81) \ φ(GF(9))`. -/
theorem evalPoly5_ne_zero_gf81 (g : Fin 5 → F9)
    (hno : ∀ a b : F9, IrredQuad a b → remModQuad g a b ≠ (0, 0))
    (φ : F9 →+* GF81) (t : GF81) (ht : ∀ s : F9, t ≠ φ s) :
    evalPoly5 φ g t ≠ 0 := by
  obtain ⟨a, b, hirr, hq⟩ := gf81_minimal_quadratic φ t ht
  rw [evalPoly5_eq_remModQuad φ g a b hq]
  exact rem_nonzero φ ht (hno a b hirr)

/-- If `remModQuad g a b ≠ (0, 0)` on all irreducible quadratics except `(β₁, β₀)`,
then any root of `g` in `GF(81) \ φ(GF(9))` satisfies `t^2 + φ β₁ * t + φ β₀ = 0`. -/
theorem evalPoly5_ne_or_quad_gf81 (g : Fin 5 → F9) (β₁ β₀ : F9)
    (honly : ∀ a b : F9, IrredQuad a b → (a ≠ β₁ ∨ b ≠ β₀) → remModQuad g a b ≠ (0, 0))
    (φ : F9 →+* GF81) (t : GF81) (ht : ∀ s : F9, t ≠ φ s) :
    evalPoly5 φ g t ≠ 0 ∨ t ^ 2 + φ β₁ * t + φ β₀ = 0 := by
  obtain ⟨a, b, hirr, hq⟩ := gf81_minimal_quadratic φ t ht
  by_cases hab : a = β₁ ∧ b = β₀
  · exact Or.inr (hab.1 ▸ hab.2 ▸ hq)
  · refine Or.inl ?_
    rw [evalPoly5_eq_remModQuad φ g a b hq]
    have hne : a ≠ β₁ ∨ b ≠ β₀ := by
      by_cases h1 : a = β₁
      · exact Or.inr fun h2 => hab ⟨h1, h2⟩
      · exact Or.inl h1
    exact rem_nonzero φ ht (honly a b hirr hne)

end TruthMines.FanSubfieldObstruction.NrcSecant
