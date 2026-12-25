/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TruthMines.Core.Analysis.FiniteProductSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring

/-! # Absolutely convergent infinite Cauchy–Binet

The standard Cauchy–Binet formula for an infinite countable column
index, with absolute convergence sufficient for all determinant
expansions and regroupings. Each increasing set of distinct
exponents is represented once by its decreasing enumeration.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.LinearAlgebra

open BigOperators Finset

private def strictAntiPermEquiv (n : ℕ) :
    ({μ : Fin n → ℕ // StrictAnti μ} × Equiv.Perm (Fin n)) ≃
      {k : Fin n → ℕ // Function.Injective k} where
  toFun p := ⟨p.1.val ∘ p.2, p.1.property.injective.comp p.2.injective⟩
  invFun k :=
    let e := Tuple.sort (fun i => OrderDual.toDual (k.val i))
    have hanti : Antitone (k.val ∘ e) := fun a b hab =>
      Tuple.monotone_sort (fun i => OrderDual.toDual (k.val i)) hab
    have hinj_e : Function.Injective (k.val ∘ e) := k.property.comp e.injective
    have hsanti : StrictAnti (k.val ∘ e) := fun a b hab =>
      lt_of_le_of_ne (hanti hab.le) (fun heq => hab.ne (hinj_e heq.symm))
    (⟨k.val ∘ e, hsanti⟩, e.symm)
  left_inv p := by
    rcases p with ⟨⟨μ, hμ⟩, τ⟩
    have hanti_sort : Antitone (μ ∘ τ ∘ Tuple.sort (fun i => OrderDual.toDual ((μ ∘ τ) i))) :=
      fun _ _ hab => Tuple.monotone_sort (fun i => OrderDual.toDual ((μ ∘ τ) i)) hab
    have hinj_sort : Function.Injective (μ ∘ τ ∘ Tuple.sort (fun i => OrderDual.toDual ((μ ∘ τ) i))) :=
      hμ.injective.comp (τ.injective.comp (Tuple.sort _).injective)
    have hsort : StrictAnti (μ ∘ τ ∘ Tuple.sort (fun i => OrderDual.toDual ((μ ∘ τ) i))) :=
      fun a b hab => lt_of_le_of_ne (hanti_sort hab.le) (fun heq => hab.ne (hinj_sort heq.symm))
    have heq_perm : τ * Tuple.sort (fun i => OrderDual.toDual ((μ ∘ τ) i)) = 1 := by
      let σ := τ * Tuple.sort (fun i => OrderDual.toDual ((μ ∘ τ) i))
      have hσ_mono : StrictMono σ := by
        intro a b hab
        have hlt : μ (σ b) < μ (σ a) := hsort hab
        by_contra h
        push Not at h
        exact not_lt_of_ge (hμ.antitone h) hlt
      have hmono_id : ∀ (f : Fin n → Fin n), StrictMono f → ∀ i : Fin n, i.val ≤ (f i).val := by
        intro f hf ⟨k, hk⟩
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have h1 := ih (Nat.lt_of_succ_lt hk)
          have h2 : (f ⟨k, Nat.lt_of_succ_lt hk⟩).val < (f ⟨k + 1, hk⟩).val :=
            hf (show (⟨k, _⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
          dsimp only at h1 h2 ⊢; omega
      have hσ_inv_mono : StrictMono (σ.symm : Fin n → Fin n) := by
        intro a b hab
        by_contra h
        push Not at h
        have := hσ_mono.monotone h
        simp only [Equiv.apply_symm_apply] at this
        exact not_lt_of_ge this hab
      ext i
      have h1 := hmono_id σ hσ_mono i
      have h2 := hmono_id σ.symm hσ_inv_mono (σ i)
      simp only [Equiv.symm_apply_apply] at h2
      exact Nat.le_antisymm h2 h1
    have hτ : Tuple.sort (fun i => OrderDual.toDual ((μ ∘ τ) i)) = τ⁻¹ :=
      eq_inv_of_mul_eq_one_right heq_perm
    apply Prod.ext
    · apply Subtype.ext; funext i
      change μ (τ (Tuple.sort (fun j => OrderDual.toDual ((μ ∘ τ) j)) i)) = μ i
      rw [hτ]; simp
    · change (Tuple.sort (fun j => OrderDual.toDual ((μ ∘ τ) j))).symm = τ
      rw [hτ]; rfl
  right_inv k := by
    apply Subtype.ext; funext i; simp

private theorem norm_perm_sign {K : Type*} [NormedField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Infinite Cauchy–Binet, including absolute convergence of the
minor-product series. There is no finite-rank truncation hypothesis
on the two countable families. -/
theorem infinite_cauchy_binet {K : Type*} [NormedField K] [CompleteSpace K] {n : ℕ}
    (u v : Fin n → ℕ → K)
    (huv : ∀ i j, Summable (fun r => ‖u i r * v j r‖)) :
    HasSum (fun k : {k : Fin n → ℕ // StrictAnti k} =>
      (Matrix.of fun i j : Fin n => u i (k.val j)).det *
        (Matrix.of fun i j : Fin n => v i (k.val j)).det)
      (Matrix.of fun i j : Fin n => ∑' r, u i r * v j r).det ∧
    Summable (fun k : {k : Fin n → ℕ // StrictAnti k} =>
      ‖(Matrix.of fun i j : Fin n => u i (k.val j)).det *
        (Matrix.of fun i j : Fin n => v i (k.val j)).det‖) := by
  classical
  let g (p : (Fin n → ℕ) × Equiv.Perm (Fin n)) : K :=
    ((Equiv.Perm.sign p.2 : ℤ) : K) * ∏ i : Fin n, (u i (p.1 i) * v (p.2 i) (p.1 i))
  have hprod (σ : Equiv.Perm (Fin n)) :=
    TruthMines.Core.Analysis.summable_norm_prod_and_tsum
      (fun i r => u i r * v (σ i) r) (fun i => huv i (σ i))
  have hg_sum_σ (σ : Equiv.Perm (Fin n)) :
      Summable (fun k : Fin n → ℕ => ‖g (k, σ)‖) := by
    simpa only [g, norm_mul, norm_perm_sign, one_mul] using (hprod σ).1
  have hg_hasSum_σ (σ : Equiv.Perm (Fin n)) :
      HasSum (fun k : Fin n → ℕ => g (k, σ))
        (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n, ∑' r, u i r * v (σ i) r) := by
    have h : HasSum (fun k : Fin n → ℕ => ∏ i : Fin n, u i (k i) * v (σ i) (k i))
        (∏ i : Fin n, ∑' r, u i r * v (σ i) r) :=
      (hprod σ).2 ▸ (hprod σ).1.of_norm.hasSum
    exact h.mul_left _
  let h (k : Fin n → ℕ) : K :=
    (∏ i : Fin n, u i (k i)) * (Matrix.of fun i j : Fin n => v j (k i)).det
  have hh_eq (k : Fin n → ℕ) : h k = ∑ σ : Equiv.Perm (Fin n), g (k, σ) := by
    dsimp only [h]
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
    simp_rw [g, Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  have hdet_tsum :
      (Matrix.of fun i j : Fin n => ∑' r, u i r * v j r).det = ∑' k : Fin n → ℕ, h k := by
    have h1 : (Matrix.of fun i j : Fin n => ∑' r, u i r * v j r).det =
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n, ∑' r, u i r * v (σ i) r := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [h1]
    have h2 : (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n, ∑' r, u i r * v (σ i) r) =
      ∑ σ : Equiv.Perm (Fin n), ∑' k : Fin n → ℕ, g (k, σ) :=
      Finset.sum_congr rfl fun σ _ => (hg_hasSum_σ σ).tsum_eq.symm
    rw [h2, ← Summable.tsum_finsetSum (s := Finset.univ) (f := fun σ k => g (k, σ))
      (fun σ _ => (hg_sum_σ σ).of_norm)]
    exact tsum_congr fun k => (hh_eq k).symm
  have hh_sum_norm : Summable (fun k : Fin n → ℕ => ‖h k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [hh_eq]; exact norm_sum_le _ _)
      (summable_sum fun σ _ => hg_sum_σ σ)
  let S := {k : Fin n → ℕ // Function.Injective k}
  have hh_noninj (k : Fin n → ℕ) (hk : ¬ Function.Injective k) : h k = 0 := by
    simp only [Function.Injective, not_forall] at hk
    obtain ⟨i, j, hij, hne⟩ := hk
    dsimp only [h]
    rw [Matrix.det_zero_of_row_eq hne (funext fun b => by simp [hij]), mul_zero]
  have htsum_S : ∑' k : Fin n → ℕ, h k = ∑' k : S, h k.val := by
    symm
    refine tsum_subtype_eq_of_support_subset ?_
    intro k hk; by_contra hnot; exact hk (hh_noninj k hnot)
  let T := {k : Fin n → ℕ // StrictAnti k}
  let e : (T × Equiv.Perm (Fin n)) ≃ S := strictAntiPermEquiv n
  have he_sum_norm : Summable (fun p : T × Equiv.Perm (Fin n) => ‖h (e p).val‖) :=
    (hh_sum_norm.comp_injective Subtype.val_injective).comp_injective e.injective
  let term (k : T) := (Matrix.of fun i j : Fin n => u i (k.val j)).det *
      (Matrix.of fun i j : Fin n => v i (k.val j)).det
  have hterm (k : T) :
      (∑' τ : Equiv.Perm (Fin n), h (e (k, τ)).val) = term k := by
    rw [tsum_fintype]
    have hh (τ : Equiv.Perm (Fin n)) :
        h (e (k, τ)).val =
          (((Equiv.Perm.sign τ : ℤ) : K) * ∏ i : Fin n, u i (k.val (τ i))) *
            (Matrix.of fun i j : Fin n => v i (k.val j)).det := by
      change (∏ i : Fin n, u i (k.val (τ i))) *
          (Matrix.of fun i j : Fin n => v j (k.val (τ i))).det = _
      have hM : (Matrix.of fun i j : Fin n => v j (k.val (τ i))) =
          ((Matrix.of fun i j : Fin n => v i (k.val j)).transpose).submatrix τ id := by
        ext i j; simp
      rw [hM, Matrix.det_permute, Matrix.det_transpose]
      ring
    simp_rw [hh, ← Finset.sum_mul]
    unfold term
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_congr rfl; intro τ _
    rw [Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hnn : Summable (fun k : T => ∑' τ : Equiv.Perm (Fin n), ‖h (e (k, τ)).val‖) :=
    ((summable_prod_of_nonneg fun _ => norm_nonneg _).mp he_sum_norm).2
  have hs : Summable (fun k : T => ‖term k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hnn
    intro k
    rw [← hterm]
    exact norm_tsum_le_tsum_norm (hasSum_fintype _).summable
  have htsum_eq : ∑' k : T, term k =
      (Matrix.of fun i j : Fin n => ∑' r, u i r * v j r).det := by
    calc ∑' k : T, term k =
        ∑' k : T, ∑' τ : Equiv.Perm (Fin n), h (e (k, τ)).val :=
          tsum_congr fun k => (hterm k).symm
      _ = ∑' p : T × Equiv.Perm (Fin n), h (e p).val :=
          (he_sum_norm.of_norm.tsum_prod).symm
      _ = ∑' k : S, h k.val := e.tsum_eq (fun k : S => h k.val)
      _ = ∑' k : Fin n → ℕ, h k := htsum_S.symm
      _ = _ := hdet_tsum.symm
  exact ⟨htsum_eq ▸ hs.of_norm.hasSum, hs⟩

end TruthMines.Core.LinearAlgebra
