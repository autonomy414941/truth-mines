/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingTensorWave5

@[expose] public noncomputable section

open Finset Function Matrix
open scoped BigOperators
namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

/-- Reindexing the lower slots commutes with the genuine moving frame. -/
theorem frameTensor_reindex5 {κ η : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (B : Matrix (Fin 5) (Fin 5) ℝ) (e : κ ≃ η)
    (T : Fin 5 → (κ → Fin 5) → ℝ) (k : Fin 5) (i : η → Fin 5) :
    frameTensor B (fun r j => T r (j ∘ e)) k i =
      frameTensor B T k (i ∘ e) := by
  unfold frameTensor mixedPull vectorPush lowerPull
  refine Finset.sum_congr rfl fun r _ => congrArg (fun z => B⁻¹ k r * z) ?_
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl (Fin 5))) _ _ fun j => ?_
  have hweight : lowerWeight (fun a b => B a b) i j =
      lowerWeight (fun a b => B a b) (i ∘ e) (j ∘ e) := by
    unfold lowerWeight
    exact Fintype.prod_equiv e.symm _ _ (fun z => by simp)
  rw [hweight]
  rfl

/-- A frame transform preserves finite linear combinations pointwise. -/
theorem frameTensor_sum5 {κ J : Type*} [Fintype κ] [DecidableEq κ] [Fintype J]
    (B : Matrix (Fin 5) (Fin 5) ℝ)
    (T : J → Fin 5 → (κ → Fin 5) → ℝ) (k : Fin 5) (i : κ → Fin 5) :
    frameTensor B (fun r j => ∑ s, T s r j) k i =
      ∑ s, frameTensor B (T s) k i := by
  unfold frameTensor mixedPull vectorPush lowerPull
  simp only [Finset.mul_sum]
  calc
    _ = ∑ r : Fin 5, ∑ s : J, ∑ j : κ → Fin 5,
        B⁻¹ k r * (lowerWeight (fun a b => B a b) i j * T s r j) := by
      exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ s : J, ∑ r : Fin 5, ∑ j : κ → Fin 5,
        B⁻¹ k r * (lowerWeight (fun a b => B a b) i j * T s r j) := Finset.sum_comm
    _ = _ := rfl

theorem frameTensor_add5 {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin 5) (Fin 5) ℝ)
    (T U : Fin 5 → (κ → Fin 5) → ℝ) (k : Fin 5) (i : κ → Fin 5) :
    frameTensor B (fun r j => T r j + U r j) k i =
      frameTensor B T k i + frameTensor B U k i := by
  unfold frameTensor mixedPull vectorPush lowerPull
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]

theorem frameTensor_sub5 {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin 5) (Fin 5) ℝ)
    (T U : Fin 5 → (κ → Fin 5) → ℝ) (k : Fin 5) (i : κ → Fin 5) :
    frameTensor B (fun r j => T r j - U r j) k i =
      frameTensor B T k i - frameTensor B U k i := by
  unfold frameTensor mixedPull vectorPush lowerPull
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]

theorem frameTensor_const_mul5 {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ)
    (T : Fin 5 → (κ → Fin 5) → ℝ) (k : Fin 5) (i : κ → Fin 5) :
    frameTensor B (fun r j => c * T r j) k i = c * frameTensor B T k i := by
  unfold frameTensor mixedPull vectorPush lowerPull
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring

/-- The frame transform of a tensor product factors when the other
factor has only covariant slots. -/
private lemma frameTensor_product5 {κ η : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (B : Matrix (Fin 5) (Fin 5) ℝ)
    (T : Fin 5 → (κ → Fin 5) → ℝ) (u : (η → Fin 5) → ℝ)
    (k : Fin 5) (i : κ → Fin 5) (j : η → Fin 5) :
    frameTensor B (fun r (p : κ ⊕ η → Fin 5) => T r (p ∘ Sum.inl) * u (p ∘ Sum.inr))
      k (Sum.elim i j) =
      frameTensor B T k i *
      (∑ q : η → Fin 5, lowerWeight (fun a b => B a b) j q * u q) := by
  classical
  have hsplit (r : Fin 5) :
      lowerPull (fun a b => B a b)
        (fun s (p : κ ⊕ η → Fin 5) => T s (p ∘ Sum.inl) * u (p ∘ Sum.inr))
        r (Sum.elim i j) =
      (lowerPull (fun a b => B a b) T r i) *
        (∑ q : η → Fin 5, lowerWeight (fun a b => B a b) j q * u q) := by
    unfold lowerPull
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [←Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow κ η (Fin 5)) _ _ fun p => ?_
    change lowerWeight (fun a b => B a b) (Sum.elim i j) p *
        (T r (p ∘ Sum.inl) * u (p ∘ Sum.inr)) =
      (lowerWeight (fun a b => B a b) i (p ∘ Sum.inl) * T r (p ∘ Sum.inl)) *
      (lowerWeight (fun a b => B a b) j (p ∘ Sum.inr) * u (p ∘ Sum.inr))
    have hw : lowerWeight (fun a b => B a b) (Sum.elim i j) p =
        lowerWeight (fun a b => B a b) i (p ∘ Sum.inl) *
        lowerWeight (fun a b => B a b) j (p ∘ Sum.inr) := by
      unfold lowerWeight
      rw [Fintype.prod_sum_type]
      rfl
    rw [hw]
    ring
  unfold frameTensor mixedPull vectorPush
  simp_rw [hsplit]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Contracting the upper slot of U with the first lower slot of T.
All remaining free slots retain their full tensorial transformation. -/
def frameContractFirst5 {m n : ℕ}
    (T : Fin 5 → (Fin (m+1) → Fin 5) → ℝ)
    (U : Fin 5 → (Fin n → Fin 5) → ℝ) :
    Fin 5 → (Fin m ⊕ Fin n → Fin 5) → ℝ :=
  fun k i => ∑ l : Fin 5, T k (Fin.cons l (i ∘ Sum.inl)) * U l (i ∘ Sum.inr)

/-- A genuine upper/lower contraction cancels the inverse frame matrix
against the covariant frame matrix, without an orthogonality assumption. -/
theorem frameTensor_contractFirst5 {m n : ℕ}
    (B : Matrix (Fin 5) (Fin 5) ℝ) (hB : B.det ≠ 0)
    (T : Fin 5 → (Fin (m+1) → Fin 5) → ℝ)
    (U : Fin 5 → (Fin n → Fin 5) → ℝ)
    (k : Fin 5) (i : Fin m → Fin 5) (j : Fin n → Fin 5) :
    frameTensor B (frameContractFirst5 T U) k (Sum.elim i j) =
      frameContractFirst5 (frameTensor B T) (frameTensor B U) k (Sum.elim i j) := by
  let A (s : Fin 5) := frameTensor B (fun r l => T r (Fin.cons s l)) k i
  let D (s : Fin 5) := lowerPull (fun a b => B a b) U s j
  have hleft : frameTensor B (frameContractFirst5 T U) k (Sum.elim i j) =
      ∑ s : Fin 5, A s * D s := by
    unfold frameContractFirst5
    rw [frameTensor_sum5]
    exact Finset.sum_congr rfl fun s _ => frameTensor_product5 B
      (fun r l => T r (Fin.cons s l)) (U s) k i j
  have hU (l : Fin 5) : frameTensor B U l j = ∑ r : Fin 5, B⁻¹ l r * D r := rfl
  have hT (l : Fin 5) : frameTensor B T k (Fin.cons l i) =
      ∑ s : Fin 5, B s l * A s := frameTensor_cons5 B T k l i
  rw [hleft]
  change (∑ s : Fin 5, A s * D s) =
    ∑ l : Fin 5, frameTensor B T k (Fin.cons l i) * frameTensor B U l j
  symm
  simp_rw [hT, hU, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ l : Fin 5, ∑ s : Fin 5, ∑ r : Fin 5,
        (B s l * B⁻¹ l r) * (A s * D r) := by
      exact Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ s : Fin 5, ∑ r : Fin 5, ∑ l : Fin 5,
        (B s l * B⁻¹ l r) * (A s * D r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s : Fin 5, ∑ r : Fin 5, (B*B⁻¹) s r * (A s*D r) := by
      simp_rw [Matrix.mul_apply,Finset.sum_mul]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]
      simp [Matrix.one_apply]

/-- A layout names the free slots and the contracted lower slot without
changing any actual tensor component. The two arguments are finite
permutations of the indicated slot sets. -/
def frameContractLayout5 {m n : ℕ}
    (p : Fin (m+1) → Fin (m+1)) (e : Fin m ⊕ Fin n → Fin (m+n))
    (T : Fin 5 → (Fin (m+1) → Fin 5) → ℝ)
    (U : Fin 5 → (Fin n → Fin 5) → ℝ)
    (k : Fin 5) (i : Fin (m+n) → Fin 5) : ℝ :=
  ∑ l : Fin 5, T k (Fin.cons l (i ∘ e ∘ Sum.inl) ∘ p) * U l (i ∘ e ∘ Sum.inr)

/-- Natural transformation of a contraction in any specified free-slot
layout, so every contraction in the physical wave RHS has the same proof. -/
theorem frameTensor_contractLayout5 {m n : ℕ}
    (B : Matrix (Fin 5) (Fin 5) ℝ) (hB : B.det ≠ 0)
    (p : Fin (m+1) → Fin (m+1)) (hp : Function.Bijective p)
    (e : Fin m ⊕ Fin n → Fin (m+n)) (he : Function.Bijective e)
    (T : Fin 5 → (Fin (m+1) → Fin 5) → ℝ) (U : Fin 5 → (Fin n → Fin 5) → ℝ)
    (k : Fin 5) (i : Fin (m+n) → Fin 5) :
    frameTensor B (frameContractLayout5 p e T U) k i =
      frameContractLayout5 p e (frameTensor B T) (frameTensor B U) k i := by
  let pE := Equiv.ofBijective p hp
  let eE := Equiv.ofBijective e he
  let T' := fun r l => T r (l ∘ p)
  have h₁ : frameContractLayout5 p e T U =
      fun r j => frameContractFirst5 T' U r (j ∘ eE) := rfl
  rw [h₁, frameTensor_reindex5 B eE]
  have hs : i ∘ eE = Sum.elim (i ∘ e ∘ Sum.inl) (i ∘ e ∘ Sum.inr) := by
    funext z
    cases z <;> rfl
  rw [hs, frameTensor_contractFirst5 B hB]
  unfold frameContractFirst5 frameContractLayout5
  change (∑ l : Fin 5, frameTensor B T' k (Fin.cons l (i ∘ e ∘ Sum.inl)) *
      frameTensor B U l (i ∘ e ∘ Sum.inr)) = _
  exact Finset.sum_congr rfl fun l _ => congrArg
    (fun v => v * frameTensor B U l (i ∘ e ∘ Sum.inr))
    (frameTensor_reindex5 B pE T k (Fin.cons l (i ∘ e ∘ Sum.inl)))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
