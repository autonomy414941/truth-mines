module

public import TruthMines.Results.BicyclicDominance.Universal
public import TruthMines.Results.BicyclicDominance.Radon
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Testing equality throughout the tower at the first square modulo p²
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

open Matrix Polynomial

private theorem simple (A H : Mat p s) (hd : defect A H ≤ 1) (l : Dir p) :
    IsUnit (pencil A H l) := by
  let K := fun i ↦ { v : Fiber p s // pencil A H i *ᵥ v = 0 }
  have h (i : Dir p) : 1 ≤ Nat.card (K i) := by
    have : Nonempty (K i) := ⟨0, mulVec_zero _⟩
    exact Nat.card_pos
  have hu : Nat.card (K l) = 1 :=
    le_antisymm ((single_le_prod (fun i _ ↦ h i) (mem_univ l)).trans hd) (h l)
  have : Subsingleton (K l) := (Nat.card_eq_one_iff_unique.mp hu).1
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  have hz : pencil A H l *ᵥ (x-y) = 0 := by rw [mulVec_sub, he, sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val
    (Subsingleton.elim (⟨x-y,hz⟩ : K l) ⟨0,mulVec_zero _⟩))

private theorem factor_field (p : ℕ) [Fact p.Prime] :
    (X^p-X : (ZMod p)[X]) = ∏ t : ZMod p, (X-C t) := by
  have hs : (X^p-X : (ZMod p)[X]).Splits := by
    simpa [ZMod.card] using FiniteField.splits_X_pow_card_sub_X p (K := ZMod p)
  have hm : (X^p-X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hr
  rw [hs.eq_prod_roots_of_monic hm, hr]
  rfl

private theorem all_slopes (M : Matrix (Fin s) (Fin s) (ZMod p))
    (h : ∀ t : ZMod p, IsUnit (M - t • (1 : Matrix (Fin s) (Fin s) (ZMod p)))) :
    IsUnit (M^p-M) := by
  have he (S : Finset (ZMod p)) : IsUnit (aeval M (∏ t ∈ S, (X - C t))) := by
    induction S using Finset.induction_on with
    | empty => rw [prod_empty, map_one]; exact isUnit_one
    | @insert i S hi ih =>
      rw [prod_insert hi, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      exact (h i).mul ih
  have hh := he univ
  rwa [← factor_field, map_sub, map_pow, aeval_X] at hh

private theorem multiplier (V A H : Matrix (Fin s) (Fin s) (ZMod p))
    (hv : IsUnit V) (hva : V*A=1) (t : ZMod p) (h : IsUnit (t • A - H)) :
    IsUnit (V*H - t • (1 : Matrix (Fin s) (Fin s) (ZMod p))) := by
  have he := hv.mul h.neg
  rwa [neg_sub, mul_sub, Matrix.mul_smul, hva] at he

private theorem pencil_some (A H : Mat p s) (t : ZMod p) :
    pencil A H (some t) = t • residue A - residue H := rfl

private theorem normalized_slope (u : (Mat p s)ˣ) (H : Mat p s)
    (hd : defect u H ≤ 1) :
    IsUnit (((↑u⁻¹ : Mat p s) * H)^p - (↑u⁻¹ : Mat p s)*H) := by
  apply unit_lift
  rw [map_sub, map_pow]
  apply all_slopes
  intro t
  rw [map_mul]
  apply multiplier _ (residue (u : Mat p s)) _ (u⁻¹.isUnit.map residue)
  · rw [← map_mul, u.inv_mul, map_one]
  · rw [← pencil_some]
    exact simple (u : Mat p s) H hd (some t)

private theorem complete {d : ℕ} (hp : 3 ≤ p) (A H C : Mat p s) (E : Fin d → Mat p s)
    (hd : defect A H ≤ 1) (a b n : ℕ) (hba : b ≤ a) : size A H C E a b n = bound C a b n := by
  obtain ⟨u,rfl⟩ := unit_lift (show IsUnit (residue A) from simple A H hd none)
  let V := (↑u⁻¹ : Mat p s)
  have hv : IsUnit V := u⁻¹.isUnit
  have he := normalized_order hp (V*H) (V*C) (fun i ↦ V*E i) (normalized_slope u H hd) hba n
  rw [bound_as (V*(u : Mat p s)) (V*H) (V*C) (fun i ↦ V*E i), left_size V _ _ _ _ hv,
    ← bound_as (↑u) H C E] at he
  rw [← left_size V (↑u) H C E hv, show V*(u : Mat p s)=1 from u.inv_mul]
  exact he

theorem first_bound (C : Mat p s) : bound C 1 1 2 = p^(s*(p+1)) := by
  have hs : Subsingleton (Short p s 0 0) := by
    have h := killed_p (p := p) (s := s) (b := 0) (n := 0)
    rw [pow_zero, map_one] at h
    refine ⟨fun x y ↦ ?_⟩
    have hz (z : Short p s 0 0) : z = 0 := by rw [← end_one z, h]; rfl
    rw [hz x, hz y]
  have hz : size 0 0 C (0 : Fin 0 → Mat p s) 0 0 0 = 1 := by
    rw [size_ker, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  have hp := (Fact.out : p.Prime).pos
  simp only [bound, sum_range_one, zero_add, pow_one, pow_zero, mul_zero, Nat.reduceAdd,
    Nat.reduceSub, Nat.min_self, show min 2 1 = 1 by decide, mul_one, hz]
  congr 2
  omega

theorem criterion {d : ℕ} (hp : 3 ≤ p) (A H C : Mat p s) (E : Fin d → Mat p s) :
    size A H C E 1 1 2 = p^(s*(p+1)) ↔
      ∀ a b n : ℕ, b ≤ a → size A H C E a b n = bound C a b n := by
  constructor
  · intro he
    have h := gap hp A H C E
    rw [he] at h
    exact complete hp A H C E (Nat.le_of_mul_le_mul_left
      (h.trans (Nat.le_of_eq (mul_one _).symm)) (pow_pos (Fact.out : p.Prime).pos _))
  · intro h
    rw [h 1 1 2 le_rfl, first_bound]

end TruthMines.Results.BicyclicDominance
