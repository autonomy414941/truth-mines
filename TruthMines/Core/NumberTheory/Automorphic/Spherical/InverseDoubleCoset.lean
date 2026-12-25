/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.Satake
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.PermutedDiagonal

/-! Inverse minuscule double cosets and the normalized Satake transform. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear TruthMines.Core.NumberTheory.Arith
open scoped BigOperators

variable {G : Type*} [Group G]

/-- Translation of a genuine double coset by a central element. -/
theorem mem_doubleCosetSupport_central_mul (H : Subgroup G) (z g : G)
    (hz : z ∈ Submonoid.center G) (d : G ⧸ H) :
    z⁻¹ • d ∈ doubleCosetSupport H g ↔ d ∈ doubleCosetSupport H (z*g) := by
  let comm := Submonoid.mem_center_iff.mp hz
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    refine ⟨z*(u*g*v),DoubleCoset.mem_doubleCoset.mpr ⟨u,hu,v,hv,?_⟩,?_⟩
    · simp only [← mul_assoc, comm u]
    · change z • (QuotientGroup.mk (u*g*v) : G ⧸ H) = d
      rw [he, smul_inv_smul]
  · rintro ⟨x,hx,he⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    refine ⟨u*g*v,DoubleCoset.mem_doubleCoset.mpr ⟨u,hu,v,hv,rfl⟩,?_⟩
    rw [← he, eq_inv_smul_iff]
    change QuotientGroup.mk (s := H) (z*(u*g*v)) = QuotientGroup.mk (u*(z*g)*v)
    simp only [← mul_assoc, comm u]

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- A scalar Cartan operator shifts a true double coset without extra cosets
or any normalizing volume factor. -/
theorem trueDoubleCoset_mul_constantCartan (v : FinPlace K) (m : ℤ)
    (g : FinitePlaceGL n v) :
    let z := uniformizerDiagonal v (constantCartanWeight n m).val
    trueDoubleCoset ℂ (Hyperspecial n v) g (sphericalCosetSupport_finite v g) *
      cartanOperator v (constantCartanWeight n m) = trueDoubleCoset ℂ (Hyperspecial n v) (z*g)
        (sphericalCosetSupport_finite v (z*g)) := by
  intro z
  classical
  let H := Hyperspecial n v
  let t := trueDoubleCoset ℂ H g (sphericalCosetSupport_finite v g)
  let c := cartanOperator v (constantCartanWeight n m)
  have hz : z ∈ Submonoid.center (FinitePlaceGL n v) := constantDiagonal_mem_center v m
  apply symbol_injective H
  apply Subtype.ext
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro d
  change (symbol H (t*c)).val.coeff d = _
  have shift : (symbol H (t*c)).val = cosetRepresentation ℂ H z (symbol H t).val := by
    dsimp only [c]
    rw [cartanOperator_constant_eq]
    rfl
  rw [shift, regular_coeff]
  calc
    _ = (if z⁻¹ • d ∈ doubleCosetSupport H g then (1:ℂ) else 0) :=
      symbol_doubleCoset_coeff H g (sphericalCosetSupport_finite v g) _
    _ = (if d ∈ doubleCosetSupport H (z*g) then (1:ℂ) else 0) := by
      rw [mem_doubleCosetSupport_central_mul H z g hz d]
    _ = _ := (symbol_doubleCoset_coeff H (z*g) (sphericalCosetSupport_finite v _) d).symm

/-- Equal actual double cosets define equal native Hecke algebra elements. -/
theorem trueDoubleCoset_eq_of_sets (v : FinPlace K) (g h : FinitePlaceGL n v)
    (he : DoubleCoset.doubleCoset g (Hyperspecial n v) (Hyperspecial n v) =
      DoubleCoset.doubleCoset h (Hyperspecial n v) (Hyperspecial n v)) :
    trueDoubleCoset ℂ (Hyperspecial n v) g (sphericalCosetSupport_finite v g) =
      trueDoubleCoset ℂ (Hyperspecial n v) h (sphericalCosetSupport_finite v h) := by
  apply symbol_injective
  apply Subtype.ext
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro d
  classical
  let H := Hyperspecial n v
  calc
    _ = (if d ∈ doubleCosetSupport H g then (1:ℂ) else 0) :=
      symbol_doubleCoset_coeff H g (sphericalCosetSupport_finite v g) d
    _ = (if d ∈ doubleCosetSupport H h then (1:ℂ) else 0) := by
      simp only [doubleCosetSupport, H, he]
    _ = _ := (symbol_doubleCoset_coeff H h (sphericalCosetSupport_finite v h) d).symm

/-- Inverting a minuscule diagonal amounts to taking the complementary
coordinates and multiplying by the inverse of the central uniformizer. -/
theorem minusculeDiagonal_inverse_eq (v : FinPlace K) (I : Finset (Fin n)) :
    (minusculeDiagonal v I)⁻¹ =
      uniformizerDiagonal v (constantCartanWeight n (-1)).val *
      minusculeDiagonal v Iᶜ := by
  classical
  simp only [minusculeDiagonal, diagonalInBorel_val]
  change (Gn.diag (fun i => if i ∈ I then v.uniformizer else 1))⁻¹ =
    Gn.diag (fun _ : Fin n => v.uniformizer^(-1:ℤ)) *
      Gn.diag (fun i => if i ∈ Iᶜ then v.uniformizer else 1)
  rw [← map_inv, ← map_mul]
  congr 1
  funext i
  by_cases h : i ∈ I <;> simp [h, Pi.mul_apply]

/-- The inverse of a fundamental minuscule class is its complementary
minuscule class times the inverse central class, as an equality in the
genuine right-coset convolution algebra. -/
theorem inverse_jump_trueDoubleCoset (v : FinPlace K) (i : Fin n) :
    trueDoubleCoset ℂ (Hyperspecial (n+1) v) (uniformizerDiagonal v (jumpCartanWeight i).val)⁻¹
        (sphericalCosetSupport_finite v _) =
      cartanOperator v (jumpCartanWeight i.rev) * cartanOperator v (constantCartanWeight (n+1) (-1)) := by
  classical
  let I := Finset.univ.filter (fun j : Fin (n+1) => n+1-(n-i.val) ≤ j.val)
  let J := Finset.univ.filter (fun j : Fin (n+1) => n+1-(n-i.rev.val) ≤ j.val)
  have hI : I.card = n-i.val := minusculeTail_card (by omega)
  have hJ : J.card = n-i.rev.val := minusculeTail_card (by omega)
  have hIJ : Iᶜ.card = J.card := by
    rw [Finset.card_compl, Fintype.card_fin, hI, hJ, Fin.val_rev]
    have := i.isLt
    omega
  let D := fun T : Finset (Fin (n+1)) => trueDoubleCoset ℂ (Hyperspecial (n+1) v)
    (minusculeDiagonal v T) (sphericalCosetSupport_finite v _)
  have hd : D Iᶜ = D J := trueDoubleCoset_eq_of_sets v _ _ (Minuscule.minusculeDoubleCoset_eq_of_card_eq v _ _ hIJ)
  have ht (k : Fin n) : uniformizerDiagonal v (jumpCartanWeight k).val =
      minusculeDiagonal v (Finset.univ.filter (fun j : Fin (n+1) => n+1-(n-k.val) ≤ j.val)) := by
    rw [jumpCartanWeight_eq_tail, minusculeTail_diagonal]
  have d₁ : cartanOperator v (jumpCartanWeight i.rev) = D J := by
    unfold cartanOperator D
    simp only [ht, J]
  let z := uniformizerDiagonal v (constantCartanWeight (n+1) (-1)).val
  have hinv : (uniformizerDiagonal v (jumpCartanWeight i).val)⁻¹ =
      z * minusculeDiagonal v Iᶜ := by
    rw [ht]; exact minusculeDiagonal_inverse_eq v I
  have hL : trueDoubleCoset ℂ (Hyperspecial (n+1) v) (uniformizerDiagonal v (jumpCartanWeight i).val)⁻¹
      (sphericalCosetSupport_finite v _) =
      D Iᶜ * cartanOperator v (constantCartanWeight (n+1) (-1)) := by
    simpa only [hinv] using (trueDoubleCoset_mul_constantCartan v (-1) (minusculeDiagonal v Iᶜ)).symm
  rw [hL, hd, d₁]

end TruthMines.Core.NumberTheory.Automorphic.Spherical
