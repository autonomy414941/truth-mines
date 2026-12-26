module

public import TruthMines.Results.RankedTwoGroupSmith.Top
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Ring

/-! Exact specialized profiles at all binary characters. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators
open Matrix Submodule AddMonoidAlgebra

variable {G W : Type*} [AddCommGroup G] [Module F₂ G]
  [AddCommGroup W] [Module F₂ W]

def residue (n : ℕ) : Coeff n →+* F₂ :=
  ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero n)) F₂

@[simp] theorem characterEval_single (n : ℕ) (χ : G →ₗ[F₂] F₂) (v : G) (b : Coeff n) :
    characterEval n χ (single v b) = b * if χ v = 0 then 1 else -1 := by
  simp [characterEval, binarySign, Algebra.smul_def]

@[simp] theorem characterEval_difference (n : ℕ) (χ : G →ₗ[F₂] F₂) (v : G) :
    characterEval n χ (difference n v) = if χ v = 0 then 0 else -2 := by
  by_cases h : χ v = 0 <;> simp [difference,h] <;> ring

theorem residue_characterEval (n : ℕ) [Fintype G] (χ : G →ₗ[F₂] F₂) (a : RingAt n G) :
    residue n (characterEval n χ a) = residualAugmentation n G a := by
  rw [ring_sum_coeff_single n a]
  simp only [map_sum, characterEval_single, map_mul, residualAug_single]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : χ v = 0
  · simp [h, residue]
  · simp [h, residue, show (-1 : F₂) = 1 by decide]

private theorem unit_coeff_of_residue (n : ℕ) (a : Coeff n) (ha : residue n a ≠ 0) :
    IsUnit a := by
  have hval : ¬2 ∣ a.val := by
    intro h
    apply ha
    unfold residue
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact h
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_pow_right_iff (Nat.succ_pos n) a.val 2).2
    ((Nat.prime_two.coprime_iff_not_dvd).2 hval).symm

private theorem unit_coeff_matrix_of_residue (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Coeff n)) (h : (A.map (residue n)).det ≠ 0) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).mpr
  apply unit_coeff_of_residue
  simpa [RingHom.map_det] using h

theorem coeff_diagonal_kernelCard (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℕ) :
    kernelCard (Matrix.diagonal fun i => (2 : Coeff n)^e i) =
      2 ^ ∑ i, min (n+1) (e i) := by
  unfold kernelCard
  let K (i : ι) := {x : Coeff n // (2 : Coeff n)^e i * x = 0}
  have equiv :
      {x : ι → Coeff n // (Matrix.diagonal fun i => (2 : Coeff n)^e i) *ᵥ x = 0} ≃
        (∀ i : ι, K i) := by
    refine
      { toFun := fun x i => ⟨x.val i, ?_⟩
        invFun := fun x => ⟨fun i => (x i).val, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · simpa [Matrix.mulVec_diagonal] using congrFun x.property i
    · funext i
      simpa [Matrix.mulVec_diagonal] using (x i).property
  rw [Nat.card_congr equiv, Nat.card_pi]
  simp only [K, scalar_kernel_card, ← Finset.prod_pow_eq_pow_sum]

theorem coeff_scaled_unit_kernelCard (n d : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Coeff n)) (hA : IsUnit A) :
    kernelCard ((2 : Coeff n)^d • A) =
      2 ^ (Fintype.card ι * min (n+1) d) := by
  have h := kernelCard_mul_unit_right ((2 : Coeff n)^d • (1 : Matrix ι ι (Coeff n))) A hA
  rw [Matrix.smul_mul, one_mul] at h
  rw [h]
  have he : (2 : Coeff n)^d • (1 : Matrix ι ι (Coeff n)) =
      Matrix.diagonal (fun _ : ι => (2 : Coeff n)^d) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [he, coeff_diagonal_kernelCard]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem coeff_zero_kernelCard (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    kernelCard (0 : Matrix ι ι (Coeff n)) = 2 ^ (Fintype.card ι * (n+1)) := by
  have he : (2 : Coeff n)^(n+1) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self (2^(n+1)))
  have h := coeff_scaled_unit_kernelCard n (n+1) (1 : Matrix ι ι (Coeff n)) isUnit_one
  simpa [he] using h

/-- The space of all characters splits into the first character value and
an arbitrary character of the complement. -/
def dualSplit (e : G ≃ₗ[F₂] F₂ × W) :
    (G →ₗ[F₂] F₂) ≃ F₂ × (W →ₗ[F₂] F₂) where
  toFun χ := (χ (e.symm (1,0)), (χ.comp e.symm.toLinearMap).comp (LinearMap.inr F₂ F₂ W))
  invFun p := (p.1 • LinearMap.fst F₂ F₂ W + p.2.comp (LinearMap.snd F₂ F₂ W)).comp e.toLinearMap
  left_inv χ := by
    ext x
    have hx : e.symm ((e x).1,0) + e.symm (0,(e x).2) = x := by
      rw [← map_add, Prod.mk_add_mk]; simp
    have he : e.symm ((e x).1,0) = (e x).1 • e.symm (1,0) := by
      rw [← map_smul]; simp
    change χ (e.symm (1,0)) * (e x).1 + χ (e.symm (0,(e x).2)) = χ x
    calc
      _ = χ ((e x).1 • e.symm (1,0)) + χ (e.symm (0,(e x).2)) := by
        simp [smul_eq_mul, mul_comm]
      _ = χ x := by rw [← he, ← map_add, hx]
  right_inv p := by
    rcases p with ⟨a,ψ⟩
    apply Prod.ext
    · simp
    · ext x
      simp

theorem dualSplit_eval_head (e : G ≃ₗ[F₂] F₂ × W) (v : G) (he : e v = (1,0))
    (a : F₂) (ψ : W →ₗ[F₂] F₂) :
    (dualSplit e).symm (a,ψ) v = a := by simp [dualSplit, he]

theorem characterEval_zero_split (n : ℕ) [Fintype G] (e : G ≃ₗ[F₂] F₂ × W)
    (ψ : W →ₗ[F₂] F₂) (a : RingAt n G) :
    characterEval n ((dualSplit e).symm (0,ψ)) a =
      characterEval n ψ (projectedRing e a) := by
  rw [ring_sum_coeff_single n a]
  simp [map_sum, dualSplit]

/-- When the distinguished character value is nonzero, strict weight
separation leaves a power of two times an invertible coefficient
matrix. -/
theorem weighted_character_first_nonzero (n : ℕ) [Fintype G] {m : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Fin (m+1) → G) (a : Fin (m+1) → ℕ)
    (C : Fin (m+1) → Matrix ι ι (RingAt n G)) (ha : StrictMono a)
    (hC : ((C 0).map (residualAugmentation n G)).det ≠ 0)
    (χ : G →ₗ[F₂] F₂) (hχ : χ (v 0) ≠ 0) :
    kernelCard ((weighted n v a C).map (characterEval n χ)) =
      2 ^ (Fintype.card ι * min (n+1) (a 0+1)) := by
  let b (j : Fin (m+1)) : Coeff n := if χ (v j)=0 then 0 else -1
  let E : Matrix ι ι (Coeff n) :=
    ∑ j, ((2 : Coeff n)^(a j-a 0) * b j) • (C j).map (characterEval n χ)
  have heq : (weighted n v a C).map (characterEval n χ) =
      (2 : Coeff n)^(a 0+1) • E := by
    ext i j
    simp only [weighted, E, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, map_pow, map_ofNat, characterEval_difference, Matrix.map_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have he : a 0 ≤ a l := ha.monotone (Fin.zero_le l)
    have hp : (2 : Coeff n)^(a 0+1)*(2 : Coeff n)^(a l-a 0) =
        (2 : Coeff n)^(a l+1) := by rw [← pow_add]; congr 1; omega
    by_cases hh : χ (v l)=0
    · simp [b,hh]
    · have hpow : (2 : Coeff n)^a 0*(2 : Coeff n)^(a l-a 0) =
          (2 : Coeff n)^a l := by rw [← pow_add, Nat.add_sub_of_le he]
      simp only [b, hh, if_false]
      rw [← hpow, pow_succ]
      ring
  have hre : E.map (residue n) = (C 0).map (residualAugmentation n G) := by
    ext i j
    simp only [E, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_pow, map_ofNat, Matrix.map_apply, residue_characterEval]
    rw [Fin.sum_univ_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    have hh : residue n (b 0) = 1 := by
      simp [b,hχ, show (-1 : F₂) = 1 by decide]
    rw [hh, one_mul]
    suffices hz : ∑ l : Fin m,
        ((2 : F₂)^(a l.succ-a 0) * residue n (b l.succ)) *
          residualAugmentation n G (C l.succ i j) = 0 by
      rw [hz, add_zero]
    apply Finset.sum_eq_zero
    intro l _
    have hz : a l.succ-a 0 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (ha (Fin.succ_pos l)))
    simp [show (2 : F₂)=0 by decide, zero_pow hz]
  rw [heq, coeff_scaled_unit_kernelCard _ _ _ (unit_coeff_matrix_of_residue n E (by rw [hre]; exact hC))]

end TruthMines.Results.RankedTwoGroupSmith
