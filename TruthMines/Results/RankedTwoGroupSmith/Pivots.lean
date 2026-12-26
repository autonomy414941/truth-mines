module

public import TruthMines.Results.RankedTwoGroupSmith.Ranks
import Mathlib.Tactic.Ring

/-! Weighted presentations under a quotient pivot, at unchanged finite precision. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators Matrix
open Matrix AddMonoidAlgebra

variable {G W : Type*} [AddCommGroup G] [Module F₂ G]
  [AddCommGroup W] [Module F₂ W]

def weighted (n : ℕ) {m : ℕ} {ι κ : Type*}
    (v : Fin m → G) (a : Fin m → ℕ)
    (C : Fin m → Matrix ι κ (RingAt n G)) : Matrix ι κ (RingAt n G) :=
  ∑ j, ((2 : RingAt n G)^a j * difference n (v j)) • C j

theorem weighted_residual_zero (n : ℕ) {m : ℕ} {ι κ : Type*}
    (v : Fin m → G) (a : Fin m → ℕ)
    (C : Fin m → Matrix ι κ (RingAt n G)) :
    (weighted n v a C).map (residualAugmentation n G) = 0 := by
  ext i j : 1
  simp [weighted, Matrix.sum_apply, smul_eq_mul]

theorem weighted_shift (n : ℕ) {m : ℕ} {ι κ : Type*}
    (v : Fin m → G) (a : Fin m → ℕ)
    (C : Fin m → Matrix ι κ (RingAt n G)) (b : ℕ) :
    weighted n v (fun j => b + a j) C = (2 : RingAt n G)^b • weighted n v a C := by
  ext i j : 1
  simp only [weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pow_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weighted_map_projected (n : ℕ) {m : ℕ} {ι κ : Type*}
    (e : G ≃ₗ[F₂] F₂ × W)
    (v : Fin m → G) (a : Fin m → ℕ) (C : Fin m → Matrix ι κ (RingAt n G)) :
    (weighted n v a C).map (projectedRing e) =
      weighted n (fun j => (e (v j)).2) a (fun j => (C j).map (projectedRing e)) := by
  ext i j : 1
  simp [weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_ofNat]

theorem weighted_head_zero (n : ℕ) {m : ℕ} {ι κ : Type*}
    (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ)
    (C : Fin (m+1) → Matrix ι κ (RingAt n G)) (hv : v 0 = 0) :
    weighted n v a C = weighted n (tailList v) (fun j => a j.succ) (fun j => C j.succ) := by
  simp [weighted, Fin.sum_univ_succ, hv, tailList]

theorem kernelCard_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : R ≃+* S)
    (A : Matrix ι ι R) : kernelCard (A.map e) = kernelCard A := by
  unfold kernelCard
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e.toEquiv)
  intro x
  change A *ᵥ x = 0 ↔ A.map e *ᵥ (e ∘ x) = 0
  have hm : A.map e *ᵥ (e ∘ x) = e ∘ (A *ᵥ x) := by
    funext i
    exact (RingHom.map_mulVec e.toRingHom A x i).symm
  rw [hm]
  constructor
  · intro h
    funext i
    simp [h, Function.comp_def]
  · intro h
    funext i
    apply e.injective
    simpa [Function.comp_def] using congrFun h i

private def secondAdd (n : ℕ) (e : G ≃ₗ[F₂] F₂ × W) :
    RingAt n G →+ RingAt n W where
  toFun x := (outerCoordinates (groupRingSplit e x)).2
  map_zero' := by simp
  map_add' x y := by simp

private theorem pivot_second_residual (n : ℕ) [Fintype G] {ι : Type*} {m : ℕ}
    (e : G ≃ₗ[F₂] F₂ × W)
    (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ)
    (C : Fin (m+1) → Matrix ι ι (RingAt n G))
    (he : e (v 0) = (1,0)) (ha : StrictMono a) :
    (outerSecond ((weighted n v (fun j => a j - a 0) C).map (groupRingSplit e))).map
        (residualAugmentation n W) =
      (C 0).map (residualAugmentation n G) := by
  ext i j : 1
  change residualAugmentation n W (secondAdd n e
    ((weighted n v (fun j => a j - a 0) C) i j)) = _
  simp only [weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
  rw [Fin.sum_univ_succ, Nat.sub_self, pow_zero, one_mul]
  have hhead :
      residualAugmentation n W (secondAdd n e (difference n (v 0) * C 0 i j)) =
        residualAugmentation n G (C 0 i j) := by
    change residualAugmentation n W
      (outerCoordinates (groupRingSplit e (difference n (v 0) * C 0 i j))).2 = _
    rw [first_pivot_outerCoordinates e (v 0) he, map_sub, map_mul, map_ofNat,
      residualAug_projectedRing e]
    simp [show (2 : F₂) = 0 by decide]
  rw [hhead]
  suffices hzero : ∑ k : Fin m, residualAugmentation n W
      (secondAdd n e (((2 : RingAt n G)^(a k.succ - a 0) *
        difference n (v k.succ)) * C k.succ i j)) = 0 by
    rw [hzero, add_zero]
    rfl
  apply Finset.sum_eq_zero
  intro k _
  have hpos : 0 < a k.succ - a 0 := Nat.sub_pos_of_lt (ha (Fin.succ_pos k))
  change residualAugmentation n W
    (outerCoordinates (groupRingSplit e (((2 : RingAt n G)^(a k.succ-a 0) *
      difference n (v k.succ)) * C k.succ i j))).2 = 0
  rw [mul_assoc, map_mul, map_pow, map_ofNat, outerCoordinates_powTwo_smul,
    map_mul, map_pow, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_pow (Nat.ne_of_gt hpos),
    zero_mul]

private theorem pivot_first (n : ℕ) {ι : Type*} {m : ℕ}
    (e : G ≃ₗ[F₂] F₂ × W)
    (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ)
    (C : Fin (m+1) → Matrix ι ι (RingAt n G)) (he : e (v 0) = (1,0)) :
    outerFirst ((weighted n v (fun j => a j - a 0) C).map (groupRingSplit e)) =
      weighted n (projectedTail e v) (fun j => a j.succ - a 0)
        (fun j => (C j.succ).map (projectedRing e)) := by
  change (weighted n v (fun j => a j - a 0) C).map (projectedRing e) = _
  rw [weighted_map_projected, weighted_head_zero]
  · rfl
  · simp [he]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One exact pivot on the finite group-ring presentation. The common
weight is retained as an external scalar, so no cancellation is made
in a residue ring. -/
theorem pivot_kernelCard (n k : ℕ) [Fintype G] [Fintype W] {m : ℕ}
    (e : G ≃ₗ[F₂] F₂ × W)
    (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ)
    (C : Fin (m+1) → Matrix ι ι (RingAt n G))
    (he : e (v 0) = (1,0)) (ha : StrictMono a)
    (hC : ((C 0).map (residualAugmentation n G)).det ≠ 0) :
    kernelCard ((2 : RingAt n G)^k • weighted n v a C) =
      2 ^ (Fintype.card W * Fintype.card ι * min (n+1) (k+a 0)) *
        kernelCard ((2 : RingAt n W)^(k+1) •
          weighted n (projectedTail e v) (fun j => a j.succ)
            (fun j => (C j.succ).map (projectedRing e))) := by
  let B := (weighted n v (fun j => a j-a 0) C).map (groupRingSplit e)
  let U := outerFirst B
  let V := outerSecond B
  let C' := fun j : Fin m => (C j.succ).map (projectedRing e)
  let v' := projectedTail e v
  let U₁ := weighted n v' (fun j => a j.succ-a 0-1) C'
  have hV : IsUnit V := by
    apply unit_matrix_of_residual_det
    rw [pivot_second_residual n e v a C he ha]
    exact hC
  have hUeq : U = weighted n v' (fun j => a j.succ-a 0) C' :=
    pivot_first n e v a C he
  have hU : U = (2 : RingAt n W) • U₁ := by
    rw [hUeq]
    have hab : (fun j : Fin m => a j.succ-a 0) =
        (fun j => 1+(a j.succ-a 0-1)) := by
      funext j
      have h := ha (Fin.succ_pos j)
      omega
    rw [hab, weighted_shift, pow_one]
  have hU₁ : U₁.map (residualAugmentation n W) = 0 := weighted_residual_zero _ _ _ _
  have hq : IsUnit (1 - V⁻¹ * U₁) := by
    apply unit_matrix_of_residual_det
    have hm : (1 - V⁻¹ * U₁).map (residualAugmentation n W) = 1 := by
      simp [Matrix.map_sub, Matrix.map_mul, hU₁]
    simp [hm]
  have ha0 : ∀ j, a 0 ≤ a j := fun j => ha.monotone (Fin.zero_le j)
  have hscale : weighted n v a C =
      (2 : RingAt n G)^a 0 • weighted n v (fun j => a j-a 0) C := by
    rw [← weighted_shift]
    congr 2
    funext j
    have := ha0 j
    omega
  have hmap :
      ((2 : RingAt n G)^k • weighted n v a C).map (groupRingSplit e) =
        (2 : Outer (RingAt n W))^(k+a 0) • B := by
    rw [hscale, smul_smul, ← pow_add]
    ext i j : 1
    simp [B, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
  rw [← kernelCard_ringEquiv (groupRingSplit e), hmap,
    outerBlock_kernelCard, outerBlock_scaled]
  change kernelCard ((2 : RingAt n W)^(k+a 0) •
    fromBlocks U 0 V (U-(2 : RingAt n W) • V)) = _
  rw [kernelCard_binary_pivot _ _ _ _ hU hV hq, kernelCard_scalar_identity]
  congr 1
  have hscale' : weighted n v' (fun j => a j.succ) C' =
      (2 : RingAt n W)^a 0 • U := by
    rw [hUeq, ← weighted_shift]
    congr 2
    funext j
    have := ha0 j.succ
    omega
  rw [← pow_succ', hscale', smul_smul, ← pow_add]
  have hh : k+a 0+1 = k+1+a 0 := by omega
  rw [hh]

end TruthMines.Results.RankedTwoGroupSmith
