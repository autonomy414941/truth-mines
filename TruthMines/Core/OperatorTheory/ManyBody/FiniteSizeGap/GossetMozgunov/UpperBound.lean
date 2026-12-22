module

public import TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov.CycleCounts

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

variable {m d : ℕ} [NeZero m]

private abbrev Triple (m : ℕ) := ZMod m × ZMod m × ZMod m

/-- Change from (window start, first offset, second offset) to
(first site, site difference, first offset). -/
private def windowReindex (m : ℕ) : Triple m ≃ Triple m where
  toFun w := (w.1 + w.2.1, w.2.2 - w.2.1, w.2.1)
  invFun w := (w.1 - w.2.2, w.2.2, w.2.2 + w.2.1)
  left_inv := by
    rintro ⟨x, j, k⟩
    apply Prod.ext
    · change x + j - j = x
      abel
    · apply Prod.ext
      · rfl
      · change j + (k - j) = k
        abel
  right_inv := by
    rintro ⟨i, k, j⟩
    apply Prod.ext
    · change i - j + j = i
      abel
    · apply Prod.ext
      · change j + k - j = k
        abel
      · rfl

/-- Each ordered pair of edges in the sum of squares has its actual cyclic
autocorrelation as coefficient. -/
theorem weightedSquares_expansion (P : PeriodicProjectorChain m d) {ℓ : ℕ} (hm : 2 * ℓ < m) :
    (∑ k, P.weightedWindow k ℓ * P.weightedWindow k ℓ) =
      ∑ i, ∑ δ, cycleOverlap ℓ δ • (P.edge i * P.edge (i + δ)) := by
  let f : ZMod m → ℝ := cycleProfile ℓ
  let L : Triple m → SpinOp (fun _ : ZMod m => d) := fun w =>
    (f w.2.1 * f w.2.2) • (P.edge (w.1 + w.2.1) * P.edge (w.1 + w.2.2))
  let R : Triple m → SpinOp (fun _ : ZMod m => d) := fun w =>
    (f w.2.2 * f (w.2.2 + w.2.1)) • (P.edge w.1 * P.edge (w.1 + w.2.1))
  let e := windowReindex m
  have he (k j p : ZMod m) : L (k, j, p) = R (e (k, j, p)) := by
    have h₁ : j + (p - j) = p := by abel
    have h₂ : (k + j) + (p - j) = k + p := by abel
    simp only [L, R, e, windowReindex, Equiv.coe_fn_mk, h₁, h₂]
  calc
    _ = ∑ k, ∑ j, ∑ p, L (k, j, p) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [weightedWindow_as_cycle_sum P k (by omega : ℓ ≤ m)]
      rw [Finset.sum_mul]
      simp only [f, L, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p _
      rw [mul_comm (cycleProfile ℓ p) (cycleProfile ℓ j)]
    _ = ∑ w : Triple m, L w := by simp only [Fintype.sum_prod_type]
    _ = ∑ w : Triple m, R (e w) := Finset.sum_congr rfl fun ⟨k, j, p⟩ _ => he k j p
    _ = ∑ w : Triple m, R w := Equiv.sum_comp e R
    _ = _ := by simp only [R, f, Fintype.sum_prod_type, cycleOverlap, Finset.sum_smul]

theorem hamiltonianSquare_by_difference (P : PeriodicProjectorChain m d) :
    P.hamiltonian * P.hamiltonian = ∑ i, ∑ δ, P.edge i * P.edge (i + δ) := by
  unfold PeriodicProjectorChain.hamiltonian
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (Equiv.sum_comp (Equiv.addLeft i) (fun j => P.edge i * P.edge j)).symm

private theorem sum_split_zero {M : Type*} [AddCommMonoid M] (f : ZMod m → M) :
    (∑ δ, f δ) = f 0 + ∑ δ ∈ Finset.univ.erase 0, f δ := by
  classical
  simpa only [add_comm] using (Finset.sum_erase_add _ f (Finset.mem_univ (0 : ZMod m))).symm

/-- The exact upper operator comparison behind the Gosset–Mozgunov
criterion, including the cyclic count and positivity of distant products. -/
theorem weightedSquares_upper (P : PeriodicProjectorChain m d) {ℓ : ℕ}
    (hm : 2 * ℓ < m) (hℓ : 1 < ℓ) :
    let α := overlap ℓ 0
    let β := overlap ℓ 1
    (β • (P.hamiltonian * P.hamiltonian) + (α - β) • P.hamiltonian -
      ∑ k, P.weightedWindow k ℓ * P.weightedWindow k ℓ).PosSemidef := by
  let α := overlap ℓ 0
  let β := overlap ℓ 1
  let I : Finset (ZMod m) := Finset.univ.erase 0
  have hw : (∑ k, P.weightedWindow k ℓ * P.weightedWindow k ℓ) =
      α • P.hamiltonian + ∑ i, ∑ δ ∈ I, cycleOverlap ℓ δ • (P.edge i * P.edge (i + δ)) := by
    rw [weightedSquares_expansion P hm]
    calc
      _ = ∑ i, (α • P.edge i + ∑ δ ∈ I, cycleOverlap ℓ δ •
          (P.edge i * P.edge (i + δ))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sum_split_zero]
        simp only [I, α, cycleOverlap_zero hm (by omega), add_zero, P.idempotent]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.smul_sum, PeriodicProjectorChain.hamiltonian]
  have hH : P.hamiltonian * P.hamiltonian =
      P.hamiltonian + ∑ i, ∑ δ ∈ I, P.edge i * P.edge (i + δ) := by
    rw [hamiltonianSquare_by_difference]
    calc
      _ = ∑ i, (P.edge i + ∑ δ ∈ I, P.edge i * P.edge (i + δ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sum_split_zero]
        simp only [I, add_zero, P.idempotent]
      _ = _ := by simp only [Finset.sum_add_distrib, PeriodicProjectorChain.hamiltonian]
  have he : β • (P.hamiltonian * P.hamiltonian) + (α - β) • P.hamiltonian -
      ∑ k, P.weightedWindow k ℓ * P.weightedWindow k ℓ =
        ∑ i, ∑ δ ∈ I, (β - cycleOverlap ℓ δ) • (P.edge i * P.edge (i + δ)) := by
    rw [hH, hw]
    calc
      _ = β • (∑ i, ∑ δ ∈ I, P.edge i * P.edge (i + δ)) -
          ∑ i, ∑ δ ∈ I, cycleOverlap ℓ δ • (P.edge i * P.edge (i + δ)) := by
        simp only [smul_add, sub_smul]
        module
      _ = _ := by simp only [Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
  change (β • (P.hamiltonian * P.hamiltonian) + (α - β) • P.hamiltonian -
      ∑ k, P.weightedWindow k ℓ * P.weightedWindow k ℓ).PosSemidef
  rw [he]
  apply Matrix.posSemidef_sum
  intro i _
  apply Matrix.posSemidef_sum
  intro δ hδ
  have hδ₀ : δ ≠ 0 := Finset.ne_of_mem_erase hδ
  by_cases hδ₁ : δ = 1
  · rw [hδ₁, cycleOverlap_one hm hℓ]
    simp only [β, sub_self, zero_smul]
    exact Matrix.PosSemidef.zero
  · by_cases hδn : δ = -1
    · rw [hδn, cycleOverlap_neg, cycleOverlap_one hm hℓ]
      simp only [β, sub_self, zero_smul]
      exact Matrix.PosSemidef.zero
    · exact (nonadjacent_product_psd P i δ hδ₀ hδ₁ hδn).smul
        (sub_nonneg.mpr (cycleOverlap_le_one hm hδ₀))

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov
