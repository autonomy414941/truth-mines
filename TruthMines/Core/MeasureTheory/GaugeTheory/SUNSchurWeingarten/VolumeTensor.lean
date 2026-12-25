/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TensorPower
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Fundamental determinant tensors in the actual tensor basis

The Levi-Civita tensor is identified with the actual determinant of its
coordinate matrix, transforms by the genuine determinant character, and
has squared norm N!. Products of q such tensors satisfy the exact
determinant character and norm identities, with no stable-range assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open BigOperators Matrix Finset Classical MeasureTheory
open scoped Matrix InnerProductSpace
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open CompactGraph
open TruthMines.Core.NumberTheory.Transcendence.TPower
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox
variable {N : ℕ}

/-- The genuine oriented volume tensor in the fundamental multi-index basis. -/
def volumeCoeff (i : MultiIndex N N) : ℂ := by
  classical
  exact ∑ σ : Equiv.Perm (Fin N),
    if i=(fun t => σ t) then ((σ.sign:ℤ):ℂ) else 0

private def picker (i : MultiIndex N N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a t => if a=i t then 1 else 0

private theorem volumeCoeff_det (i : MultiIndex N N) : volumeCoeff i=(picker i).det := by
  rw [volumeCoeff,Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : i=(fun t => σ t)
  · simp [h,picker]
  · rw [ite_eq_right h]
    have hne : ∃ t, σ t≠i t := by
      by_contra h'
      push Not at h'
      exact h (funext fun t => (h' t).symm)
    obtain ⟨t,ht⟩ := hne
    have hz : ∏ t' : Fin N, picker i (σ t') t' = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by simp [picker,ht])
    rw [hz,mul_zero]

theorem volumeCoeff_perm (σ : Equiv.Perm (Fin N)) :
    volumeCoeff (fun t => σ t)=((σ.sign:ℤ):ℂ) := by
  rw [volumeCoeff]
  have h (τ : Equiv.Perm (Fin N)) : ((fun t => σ t)=(fun t => τ t)) ↔ τ=σ := by
    constructor
    · intro he
      exact Equiv.ext fun t => (congrFun he t).symm
    · rintro rfl; rfl
  simp_rw [h]
  simp

theorem volumeCoeff_star (i : MultiIndex N N) : star (volumeCoeff i)=volumeCoeff i := by
  rw [volumeCoeff]
  change (starRingEnd ℂ) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp

theorem volumeCoeff_norm_square :
    ∑ i : MultiIndex N N, star (volumeCoeff i)*volumeCoeff i = (N.factorial:ℂ) := by
  simp_rw [volumeCoeff_star]
  conv_lhs => enter [2,i,1]; rw [volumeCoeff]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (σ : Equiv.Perm (Fin N)) :
      (∑ i : MultiIndex N N, (if i=(fun t => σ t) then ((σ.sign:ℤ):ℂ) else 0)*volumeCoeff i) = 1 := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,volumeCoeff_perm]
    rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
  simp_rw [h]
  simp [Fintype.card_perm]

/-- The determinant is the exact character of the volume tensor under arbitrary matrix powers. -/
theorem volumeCoeff_transform (A : Matrix (Fin N) (Fin N) ℂ) (i : MultiIndex N N) :
    (∑ j : MultiIndex N N, (∏ t, A (i t) (j t))*volumeCoeff j) = A.det*volumeCoeff i := by
  conv_lhs => enter [2,j,2]; rw [volumeCoeff]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (σ : Equiv.Perm (Fin N)) :
      (∑ j : MultiIndex N N, (∏ t, A (i t) (j t)) *
        (if j=(fun t => σ t) then ((σ.sign:ℤ):ℂ) else 0)) =
      ((σ.sign:ℤ):ℂ)*∏ t,A (i t) (σ t) := by
    simp [mul_ite,mul_comm]
  simp_rw [h]
  let P := picker i
  have hP : (P.transpose*A).transpose = Matrix.of fun a t => A (i t) a := by
    ext a t
    simp [P,picker,Matrix.mul_apply,Matrix.transpose_apply]
  have hD := Matrix.det_apply' (P.transpose*A).transpose
  rw [hP] at hD
  trans (P.transpose*A).transpose.det
  · rw [hP]
    exact hD.symm
  · rw [Matrix.det_transpose,Matrix.det_mul,Matrix.det_transpose,volumeCoeff_det,mul_comm]


/-- The native product-index equivalence for q blocks of N tensor slots. -/
def blockIndex (N q : ℕ) : MultiIndex N (q*N) ≃ (Fin q → MultiIndex N N) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin N))).trans
    (Equiv.curry (Fin q) (Fin N) (Fin N))

theorem blockIndex_apply {q : ℕ} (i : MultiIndex N (q*N)) (b : Fin q) (t : Fin N) :
    blockIndex N q i b t = i (finProdFinEquiv (b,t)) := rfl

/-- The actual q-fold tensor power of the determinant volume tensor. -/
def blockVolume {q : ℕ} (i : MultiIndex N (q*N)) : ℂ :=
  ∏ b : Fin q,volumeCoeff (blockIndex N q i b)

theorem blockVolume_star {q : ℕ} (i : MultiIndex N (q*N)) : star (blockVolume i)=blockVolume i := by
  unfold blockVolume
  change (starRingEnd ℂ) _ = _
  rw [map_prod]
  simp_rw [show ∀ j : MultiIndex N N, (starRingEnd ℂ) (volumeCoeff j)=volumeCoeff j from volumeCoeff_star]

theorem blockProduct {q : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (i j : MultiIndex N (q*N)) :
    (∏ t, A (i t) (j t)) =
      ∏ b : Fin q, ∏ t : Fin N, A (blockIndex N q i b t) (blockIndex N q j b t) := by
  calc
    _ = ∏ p : Fin q × Fin N,A (i (finProdFinEquiv p)) (j (finProdFinEquiv p)) :=
      Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun t => by rw [Equiv.apply_symm_apply])
    _ = _ := Fintype.prod_prod_type (fun p : Fin q × Fin N =>
      A (i (finProdFinEquiv p)) (j (finProdFinEquiv p)))

/-- Tensoring all q volume blocks raises the exact determinant character to q. -/
theorem blockVolume_transform {q : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (i : MultiIndex N (q*N)) :
    (∑ j : MultiIndex N (q*N), (∏ t,A (i t) (j t))*blockVolume j) =
      A.det^q*blockVolume i := by
  calc
    _ = ∑ j : Fin q → MultiIndex N N, ∏ b : Fin q,
        ((∏ t : Fin N, A (blockIndex N q i b t) (j b t))*volumeCoeff (j b)) := by
      apply Fintype.sum_equiv (blockIndex N q)
      intro j
      rw [blockProduct (q:=q) A i j,blockVolume,← Finset.prod_mul_distrib]
    _ = ∏ b : Fin q, ∑ j : MultiIndex N N,
        (∏ t : Fin N, A (blockIndex N q i b t) (j t))*volumeCoeff j :=
      (Fintype.prod_sum (fun (b : Fin q) (j : MultiIndex N N) =>
        (∏ t : Fin N, A (blockIndex N q i b t) (j t))*volumeCoeff j)).symm
    _ = _ := by
      simp_rw [volumeCoeff_transform,Finset.prod_mul_distrib]
      simp [blockVolume]

theorem blockVolume_normSquare {q : ℕ} :
    ∑ i : MultiIndex N (q*N),star (blockVolume i)*blockVolume i = (N.factorial:ℂ)^q := by
  calc
    _ = ∑ i : Fin q → MultiIndex N N,∏ b : Fin q, star (volumeCoeff (i b))*volumeCoeff (i b) := by
      apply Fintype.sum_equiv (blockIndex N q)
      intro i
      rw [blockVolume]
      change (starRingEnd ℂ) _ * _ = _
      rw [map_prod,← Finset.prod_mul_distrib]
      rfl
    _ = ∏ b : Fin q, ∑ i : MultiIndex N N,star (volumeCoeff i)*volumeCoeff i :=
      (Fintype.prod_sum (fun (_ : Fin q) (i : MultiIndex N N) =>
        star (volumeCoeff i)*volumeCoeff i)).symm
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,volumeCoeff_norm_square]



end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
