import TruthMines.SquarefreeBoxes.Distribution
import TruthMines.PolynomialPowerFree.ChineseRemainder

/-! # Multiplicativity of the local root frequencies -/

open Finset MvPolynomial
open PolynomialPowerFree (modulus modulus_insert modulus_pos modulus_coprime)
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α]

theorem rho_mul (F : MvPolynomial α ℤ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) : rho F (u*v) = rho F u * rho F v := by
  unfold rho raw
  rw [← Nat.cast_mul, ← card_product]
  apply congrArg Nat.cast
  apply card_bij (fun x _ => ((fun i => x i % u), (fun i => x i % v)))
  · intro x hx
    have hh := (mem_filter.mp hx).2
    rw [Int.natCast_dvd] at hh
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_cube.mpr (fun _ => Nat.mod_lt _ hu),
      (same_residue F (fun i => Nat.mod_modEq (x i) u)).mpr
        (Int.natCast_dvd.mpr ((dvd_mul_right ..).trans hh))⟩,
      mem_filter.mpr ⟨mem_cube.mpr (fun _ => Nat.mod_lt _ hv),
        (same_residue F (fun i => Nat.mod_modEq (x i) v)).mpr
          (Int.natCast_dvd.mpr ((dvd_mul_left ..).trans hh))⟩⟩
  · intro x hx y hy he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    funext i
    have h : x i ≡ y i [MOD u*v] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrFun h₁ i,congrFun h₂ i⟩
    exact h.eq_of_lt_of_lt (mem_cube.mp (mem_filter.mp hx).1 i)
      (mem_cube.mp (mem_filter.mp hy).1 i)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    let z i := (Nat.chineseRemainder hc (x i) (y i)).val
    have h₁ (i) : z i ≡ x i [MOD u] := (Nat.chineseRemainder hc (x i) (y i)).property.1
    have h₂ (i) : z i ≡ y i [MOD v] := (Nat.chineseRemainder hc (x i) (y i)).property.2
    refine ⟨z,mem_filter.mpr ⟨mem_cube.mpr
      (fun i => Nat.chineseRemainder_lt_mul hc _ _ hu.ne' hv.ne'),?_⟩,?_⟩
    · exact Int.natCast_dvd.mpr (hc.mul_dvd_of_dvd_of_dvd
        (Int.natCast_dvd.mp ((same_residue F h₁).mpr hx'))
        (Int.natCast_dvd.mp ((same_residue F h₂).mpr hy')))
    · exact Prod.ext (funext fun i => Eq.trans (h₁ i) (Nat.mod_eq_of_lt (mem_cube.mp hx i)))
        (funext fun i => Eq.trans (h₂ i) (Nat.mod_eq_of_lt (mem_cube.mp hy i)))

lemma frequency_mul (F : MvPolynomial α ℤ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) : frequency F (u*v) = frequency F u * frequency F v := by
  rw [frequency, mul_pow, rho_mul F (pow_pos hu _) (pow_pos hv _) (hc.pow 2 2), Nat.cast_mul,
    mul_pow, mul_pow, frequency, frequency, div_mul_div_comm]

lemma frequency_one (F : MvPolynomial α ℤ) : frequency F 1 = 1 := by
  simp [frequency,rho,raw,residues]

lemma frequency_prod (F : MvPolynomial α ℤ) (s : Finset Nat.Primes) :
    frequency F (modulus s) = ∏ p ∈ s, frequency F p.val := by
  induction s using Finset.induction_on with
  | empty => simp [modulus, frequency_one]
  | @insert p s hp ih =>
    rw [modulus_insert hp, frequency_mul _ p.property.pos (modulus_pos _) (modulus_coprime hp),
      ih, prod_insert hp]

lemma modulus_squarefree (s : Finset Nat.Primes) : Squarefree (modulus s) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    rw [modulus_insert hp, Nat.squarefree_mul (modulus_coprime hp)]
    exact ⟨p.property.squarefree,ih⟩

end SquarefreeBoxes
