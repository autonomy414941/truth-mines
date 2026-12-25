/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurShape
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy identity for Schur polynomials

We prove the algebraic Cauchy determinant identity over any field, a uniform
polydisk bound on the Schur polynomials `Whittaker.Spherical.schurPolynomial`
via coordinate-wise maximum modulus, and the analytic Cauchy identity on the
sharp open polydisk `∀ i j, ‖x i * y j * t‖ < 1`, including repeated and zero
entries. This supplies the combinatorial summation step for the unramified
equal-rank Rankin–Selberg integral (Jacquet–Shalika 1981, Prop. 2.3;
Bump, *Automorphic Forms and Representations*, Theorem 4.6.7).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Whittaker.Spherical BigOperators Filter Topology
open Intertwining.Smooth (descentExponents)

section CauchyDeterminant

private theorem det_vandermonde_snoc {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin (n + 1) → R) :
    (Matrix.vandermonde x).det =
      (∏ i : Fin n, (x (Fin.last n) - x i.castSucc)) *
        (Matrix.vandermonde (fun i : Fin n => x i.castSucc)).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by
    ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
    exact not_lt_of_ge (Fin.le_last j)
  rw [hlast, Finset.prod_empty, mul_one]
  have hterm (i : Fin n) :
      ∏ j ∈ Finset.Ioi i.castSucc, (x j - x i.castSucc) =
        (x (Fin.last n) - x i.castSucc) *
          ∏ j ∈ Finset.Ioi i, (x j.castSucc - x i.castSucc) := by
    have hset : Finset.Ioi i.castSucc =
        insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · intro hj
        exact Fin.lastCases (fun _ => Or.inl rfl)
          (fun k hk => Or.inr ⟨k, Fin.castSucc_lt_castSucc_iff.mp hk, rfl⟩) j hj
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact Fin.castSucc_lt_last i
        · exact Fin.castSucc_lt_castSucc_iff.mpr hk
    have hnotmem : Fin.last n ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Finset.mem_Ioi, Fin.castSuccEmb_apply, not_exists, not_and]
      intro k _ h
      exact (Fin.castSucc_lt_last k).ne h
    rw [hset, Finset.prod_insert hnotmem, Finset.prod_map]
    rfl
  simp_rw [hterm, Finset.prod_mul_distrib]

/-- The Cauchy determinant identity over any field. -/
theorem cauchy_det_formula {R : Type*} [Field R] :
    ∀ {n : ℕ} (x y : Fin n → R),
      (∀ i j, 1 - x i * y j ≠ 0) →
      (Matrix.of fun i j => (1 - x i * y j)⁻¹).det *
        ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j) =
      (Matrix.vandermonde x).det * (Matrix.vandermonde y).det
  | 0, _, _, _ => by simp
  | n + 1, x, y, hne => by
    let k : Fin (n + 1) := Fin.last n
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => (1 - x i * y j)⁻¹
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.of fun i j => if i = k then M k j else M i j - M k j
    have hdet₁ : M₁.det = M.det := by
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
        Matrix.of fun i j => if i = j then 1 else if j = k then -1 else 0
      have hLM : L * M = M₁ := by
        ext i j
        simp only [Matrix.mul_apply, L, M₁, Matrix.of_apply]
        by_cases hi : i = k
        · subst hi
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [hb, Ne.symm hb]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        · rw [ite_eq_right hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ k⟩)]
          have hsum0 : ∑ b ∈ (Finset.univ.erase i).erase k,
              (if i = b then (1 : R) else if b = k then -1 else 0) * M b j = 0 := by
            apply Finset.sum_eq_zero
            intro b hb
            simp only [Finset.mem_erase] at hb
            simp [Ne.symm hb.2.1, hb.1]
          rw [hsum0, add_zero]
          simp [hi]
          ring
      have hLdet : L.det = 1 := by
        let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R := L.submatrix Fin.revPerm Fin.revPerm
        have hlow : P.IsLowerTriangular := by
          intro i j hij
          have hlt : i < j := hij
          have hne' : i.rev ≠ j.rev := fun h => hlt.ne (Fin.rev_injective h)
          have hjk : j.rev ≠ k := by
            intro h
            have hj0 : j = 0 := by
              have := congrArg Fin.rev h
              simpa [k] using this
            subst hj0
            exact Nat.not_lt_zero _ hlt
          change (if i.rev = j.rev then (1 : R) else if j.rev = k then -1 else 0) = 0
          rw [ite_eq_right hne', ite_eq_right hjk]
        have hPdet : P.det = L.det := Matrix.det_reindex_self Fin.revPerm L
        rw [← hPdet, Matrix.det_of_isLowerTriangular P hlow]
        have hprod : ∏ i : Fin (n + 1), P i i = ∏ i : Fin (n + 1), L i i :=
          Finset.prod_equiv Fin.revPerm (fun _ => by simp) (fun _ _ => rfl)
        rw [hprod]
        simp [L]
      rw [← hLM, Matrix.det_mul, hLdet, one_mul]
    let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.of fun i j => M₁ i j * (1 - x k * y j)
    have hdet₂ : M₂.det = M.det * ∏ j : Fin (n + 1), (1 - x k * y j) := by
      have hD : M₂ = M₁ * Matrix.diagonal (fun j => 1 - x k * y j) := by
        ext i j; simp [M₂, Matrix.mul_diagonal]
      rw [hD, Matrix.det_mul, Matrix.det_diagonal, hdet₁]
    have hM₂_entry (i j : Fin (n + 1)) :
        M₂ i j = if i = k then 1 else (x i - x k) * y j * (1 - x i * y j)⁻¹ := by
      simp only [M₂, M₁, M, Matrix.of_apply]
      have hkj : 1 - x k * y j ≠ 0 := hne k j
      by_cases hi : i = k
      · simp [hi, inv_mul_cancel₀ hkj]
      · rw [ite_eq_right hi, ite_eq_right hi]
        have hij : 1 - x i * y j ≠ 0 := hne i j
        rw [sub_mul, inv_mul_cancel₀ hkj]
        apply mul_right_cancel₀ hij
        rw [sub_mul, mul_right_comm, inv_mul_cancel₀ hij, one_mul, mul_assoc,
          mul_assoc, inv_mul_cancel₀ hij, mul_one]
        ring
    let M₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.of fun i j => if j = k then M₂ i k else M₂ i j - M₂ i k
    have hdet₃ : M₃.det = M₂.det := by
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
        Matrix.of fun i j => if i = j then 1 else if i = k then -1 else 0
      have hMU : M₂ * U = M₃ := by
        ext i j
        simp only [Matrix.mul_apply, U, M₃, Matrix.of_apply]
        by_cases hj : j = k
        · subst hj
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [hb]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        · rw [ite_eq_right hj, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ k⟩)]
          have hsum0 : ∑ b ∈ (Finset.univ.erase j).erase k,
              M₂ i b * (if b = j then (1 : R) else if b = k then -1 else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro b hb
            simp only [Finset.mem_erase] at hb
            simp [hb.2.1, hb.1]
          rw [hsum0, add_zero]
          simp [Ne.symm hj]
          ring
      have hUdet : U.det = 1 := by
        let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R := U.submatrix Fin.revPerm Fin.revPerm
        have hup : P.IsUpperTriangular := by
          intro i j hij
          have hlt : j < i := hij
          have hne' : i.rev ≠ j.rev := fun h => hlt.ne (Fin.rev_injective h).symm
          have hik : i.rev ≠ k := by
            intro h
            have hi0 : i = 0 := by
              have := congrArg Fin.rev h
              simpa [k] using this
            subst hi0
            exact Nat.not_lt_zero _ hlt
          change (if i.rev = j.rev then (1 : R) else if i.rev = k then -1 else 0) = 0
          rw [ite_eq_right hne', ite_eq_right hik]
        have hPdet : P.det = U.det := Matrix.det_reindex_self Fin.revPerm U
        rw [← hPdet, Matrix.det_of_isUpperTriangular hup]
        have hprod : ∏ i : Fin (n + 1), P i i = ∏ i : Fin (n + 1), U i i :=
          Finset.prod_equiv Fin.revPerm (fun _ => by simp) (fun _ _ => rfl)
        rw [hprod]
        simp [U]
      rw [← hMU, Matrix.det_mul, hUdet, mul_one]
    let N : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun i j => (1 - x i.castSucc * y j.castSucc)⁻¹
    let a : Fin n → R := fun i => (x i.castSucc - x k) * (1 - x i.castSucc * y k)⁻¹
    let b : Fin n → R := fun j => y j.castSucc - y k
    have hsub : M₃.submatrix k.succAbove k.succAbove =
        Matrix.diagonal a * N * Matrix.diagonal b := by
      ext i j
      simp only [Matrix.submatrix_apply, k, Fin.succAbove_last, M₃, Matrix.of_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, N, a, b]
      have hik : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
      have hjk : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      rw [ite_eq_right hjk, hM₂_entry, hM₂_entry, ite_eq_right hik, ite_eq_right hik]
      have h1 : 1 - x i.castSucc * y j.castSucc ≠ 0 := hne i.castSucc j.castSucc
      have h2 : 1 - x i.castSucc * y (Fin.last n) ≠ 0 := hne i.castSucc (Fin.last n)
      field_simp [h1, h2]
      ring
    have hexpand : M₃.det = (M₃.submatrix k.succAbove k.succAbove).det := by
      rw [Matrix.det_succ_row M₃ k, Finset.sum_eq_single k]
      · simp [M₃, hM₂_entry, k]
      · intro j _ hj
        simp [M₃, hM₂_entry, hj]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hred : M.det * ∏ j : Fin (n + 1), (1 - x k * y j) =
        (∏ i : Fin n, a i) * N.det * (∏ j : Fin n, b j) := by
      rw [← hdet₂, ← hdet₃, hexpand, hsub, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod_split :
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (1 - x i * y j)) =
          (∏ j : Fin (n + 1), (1 - x k * y j)) *
            (∏ i : Fin n, (1 - x i.castSucc * y k)) *
            (∏ i : Fin n, ∏ j : Fin n, (1 - x i.castSucc * y j.castSucc)) := by
      rw [Fin.prod_univ_castSucc]
      simp_rw [Fin.prod_univ_castSucc]
      rw [Finset.prod_mul_distrib]
      ring
    have hpa : (∏ i : Fin n, a i) * (∏ i : Fin n, (1 - x i.castSucc * y k)) =
        ∏ i : Fin n, (x i.castSucc - x k) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [a]
      rw [mul_assoc, inv_mul_cancel₀ (hne i.castSucc k), mul_one]
    have hsign_cancel :
        (∏ i : Fin n, (x i.castSucc - x k)) * (∏ j : Fin n, (y j.castSucc - y k)) =
          (∏ i : Fin n, (x k - x i.castSucc)) * (∏ j : Fin n, (y k - y j.castSucc)) := by
      have hx : ∏ i : Fin n, (x i.castSucc - x k) =
          (-1 : R) ^ n * ∏ i : Fin n, (x k - x i.castSucc) := by
        calc ∏ i : Fin n, (x i.castSucc - x k)
            = ∏ i : Fin n, ((-1 : R) * (x k - x i.castSucc)) := by
              apply Finset.prod_congr rfl; intro i _; ring
          _ = (-1 : R) ^ n * ∏ i : Fin n, (x k - x i.castSucc) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hy : ∏ j : Fin n, (y j.castSucc - y k) =
          (-1 : R) ^ n * ∏ j : Fin n, (y k - y j.castSucc) := by
        calc ∏ j : Fin n, (y j.castSucc - y k)
            = ∏ j : Fin n, ((-1 : R) * (y k - y j.castSucc)) := by
              apply Finset.prod_congr rfl; intro j _; ring
          _ = (-1 : R) ^ n * ∏ j : Fin n, (y k - y j.castSucc) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [hx, hy]
      have h1 : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : R) ^ n * (∏ i : Fin n, (x k - x i.castSucc)) *
            ((-1 : R) ^ n * ∏ j : Fin n, (y k - y j.castSucc))
          = ((-1 : R) ^ n * (-1 : R) ^ n) *
              ((∏ i : Fin n, (x k - x i.castSucc)) * (∏ j : Fin n, (y k - y j.castSucc))) := by ring
        _ = _ := by rw [h1, one_mul]
    have hIH := cauchy_det_formula (fun i : Fin n => x i.castSucc) (fun j : Fin n => y j.castSucc)
      (fun i j => hne i.castSucc j.castSucc)
    calc M.det * ∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (1 - x i * y j)
        = (M.det * ∏ j : Fin (n + 1), (1 - x k * y j)) *
            (∏ i : Fin n, (1 - x i.castSucc * y k)) *
            (∏ i : Fin n, ∏ j : Fin n, (1 - x i.castSucc * y j.castSucc)) := by
          rw [hprod_split]; ring
      _ = ((∏ i : Fin n, a i) * (∏ i : Fin n, (1 - x i.castSucc * y k))) *
            (∏ j : Fin n, b j) *
            (N.det * ∏ i : Fin n, ∏ j : Fin n, (1 - x i.castSucc * y j.castSucc)) := by
          rw [hred]; ring
      _ = ((∏ i : Fin n, (x i.castSucc - x k)) * (∏ j : Fin n, (y j.castSucc - y k))) *
            ((Matrix.vandermonde (fun i : Fin n => x i.castSucc)).det *
              (Matrix.vandermonde (fun j : Fin n => y j.castSucc)).det) := by
          rw [hpa, hIH]
      _ = (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
          rw [hsign_cancel, det_vandermonde_snoc x, det_vandermonde_snoc y]; ring

end CauchyDeterminant

section SchurAnalytic

private theorem continuous_mvEval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : Fin n → ℂ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : Fin n → ℂ => a)
  | add p q hp hq =>
    have heq : (fun x : Fin n → ℂ => MvPolynomial.eval x (p + q)) =
        (fun x => MvPolynomial.eval x p) + (fun x => MvPolynomial.eval x q) :=
      funext fun x => map_add (MvPolynomial.eval x) p q
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : (fun x : Fin n → ℂ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        (fun x => MvPolynomial.eval x p) * (fun x => x i) :=
      funext fun x => by rw [map_mul, MvPolynomial.eval_X]; rfl
    rw [heq]; exact hp.mul (continuous_apply i)

private theorem sign_revPerm_mul_self (n : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) *
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]

private theorem norm_perm_sign (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem summable_pi_fin_prod :
    ∀ {n : ℕ} {f : Fin n → ℕ → ℝ},
      (∀ i m, 0 ≤ f i m) →
      (∀ i, Summable (f i)) →
      Summable (fun k : Fin n → ℕ => ∏ i : Fin n, f i (k i))
  | 0, _, _, _ => by
    have : Unique (Fin 0 → ℕ) := inferInstance
    exact (hasSum_fintype _).summable
  | n + 1, f, hnn, hsum => by
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun i => k i.succ)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun k => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hIH := summable_pi_fin_prod (f := fun i : Fin n => f i.succ)
      (fun i m => hnn i.succ m) (fun i => hsum i.succ)
    rw [← e.summable_iff]
    have hprod_fn : (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), f i (e p i)) =
        fun p => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      funext ⟨a, b⟩
      rw [Fin.prod_univ_succ]
      simp [e]
    change Summable (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), f i (e p i))
    rw [hprod_fn]
    refine (summable_prod_of_nonneg (f := fun p : ℕ × (Fin n → ℕ) =>
      f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) fun p => mul_nonneg (hnn 0 p.1)
      (Finset.prod_nonneg fun i _ => hnn i.succ (p.2 i))).mpr ⟨?_, ?_⟩
    · intro a
      exact hIH.mul_left (f 0 a)
    · have hts (a : ℕ) : (∑' b : Fin n → ℕ, f 0 a * ∏ i : Fin n, f i.succ (b i)) =
          f 0 a * ∑' b : Fin n → ℕ, ∏ i : Fin n, f i.succ (b i) := tsum_mul_left
      simp_rw [hts]
      exact (hsum 0).mul_right _

private theorem hasSum_pi_fin_prod :
    ∀ {n : ℕ} {f : Fin n → ℕ → ℂ} {L : Fin n → ℂ},
      (∀ i, HasSum (f i) (L i)) →
      (∀ i, Summable (fun m => ‖f i m‖)) →
      HasSum (fun k : Fin n → ℕ => ∏ i : Fin n, f i (k i)) (∏ i : Fin n, L i)
  | 0, _, _, _, _ => by
    have h := hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℂ))
    simp
  | n + 1, f, L, hhas, hnorm => by
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun i => k i.succ)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun k => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hIH := hasSum_pi_fin_prod (f := fun i : Fin n => f i.succ)
      (L := fun i : Fin n => L i.succ) (fun i => hhas i.succ) (fun i => hnorm i.succ)
    have hsn : Summable (fun k : Fin (n + 1) → ℕ => ‖∏ i : Fin (n + 1), f i (k i)‖) := by
      have heq : (fun k : Fin (n + 1) → ℕ => ‖∏ i : Fin (n + 1), f i (k i)‖) =
          fun k => ∏ i : Fin (n + 1), ‖f i (k i)‖ := by
        funext k; rw [norm_prod]
      rw [heq]
      exact summable_pi_fin_prod (f := fun i m => ‖f i m‖) (fun _ _ => norm_nonneg _) hnorm
    suffices hts : (∑' k : Fin (n + 1) → ℕ, ∏ i : Fin (n + 1), f i (k i)) = ∏ i : Fin (n + 1), L i by
      exact hts ▸ hsn.of_norm.hasSum
    have hcomp : Summable (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), f i (e p i)) :=
      hsn.of_norm.comp_injective e.injective
    rw [← e.tsum_eq, hcomp.tsum_prod]
    have hinner (a : ℕ) :
        (∑' b : Fin n → ℕ, ∏ i : Fin (n + 1), f i (e (a, b) i)) =
          f 0 a * ∏ i : Fin n, L i.succ := by
      have hfn : (fun b : Fin n → ℕ => ∏ i : Fin (n + 1), f i (e (a, b) i)) =
          fun b => f 0 a * ∏ i : Fin n, f i.succ (b i) := by
        funext b; rw [Fin.prod_univ_succ]; simp [e]
      rw [hfn, tsum_mul_left, hIH.tsum_eq]
    simp_rw [hinner]
    rw [tsum_mul_right, (hhas 0).tsum_eq, Fin.prod_univ_succ]

private theorem eval_polynomialAlternant_eq_det {n : ℕ} (x : Fin n → ℂ) (m : Fin n → ℕ) :
    MvPolynomial.eval x (polynomialAlternant m) =
      (Matrix.of fun i j : Fin n => x i ^ (m j + descentExponents j)).det := by
  unfold polynomialAlternant
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [map_pow, MvPolynomial.eval_X]

private theorem eval_polynomialAlternant_zero_eq_sign_vandermonde {n : ℕ} (x : Fin n → ℂ) :
    MvPolynomial.eval x (polynomialAlternant (0 : Fin n → ℕ)) =
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) * (Matrix.vandermonde x).det := by
  rw [eval_polynomialAlternant_eq_det]
  have hM : (Matrix.of fun i j : Fin n => x i ^ ((0 : Fin n → ℕ) j + descentExponents j)) =
      (Matrix.vandermonde x).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply, id_eq,
      Pi.zero_apply, zero_add, descentExponents]
    change x i ^ (n - 1 - j.val) = x i ^ (Fin.rev j).val
    rw [Fin.val_rev]; congr 1; omega
  rw [hM, Matrix.det_permute']

private theorem eval_polynomialAlternant_zero_mul_self {n : ℕ} (x y : Fin n → ℂ) :
    MvPolynomial.eval x (polynomialAlternant (0 : Fin n → ℕ)) *
      MvPolynomial.eval y (polynomialAlternant (0 : Fin n → ℕ)) =
    (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
  rw [eval_polynomialAlternant_zero_eq_sign_vandermonde,
    eval_polynomialAlternant_zero_eq_sign_vandermonde]
  calc (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) * (Matrix.vandermonde x).det) *
        (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) * (Matrix.vandermonde y).det)
      = (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) *
          ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ)) *
          ((Matrix.vandermonde x).det * (Matrix.vandermonde y).det) := by ring
    _ = _ := by rw [sign_revPerm_mul_self, one_mul]

private theorem exists_injective_approx {n : ℕ} (x : Fin n → ℂ) {r R : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ r) (hr : r < R) :
    ∃ xm : ℕ → Fin n → ℂ,
      (∀ m, Function.Injective (xm m)) ∧
      (∀ m i, ‖xm m i‖ ≤ R) ∧
      Tendsto xm atTop (𝓝 x) := by
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => x p.1 ≠ x p.2)
  have hgap : ∃ δ₁ > 0, ∀ p ∈ pairs, δ₁ * (n + 1 : ℝ) < ‖x p.1 - x p.2‖ := by
    by_cases hp : pairs.Nonempty
    · let d := pairs.inf' hp (fun p => ‖x p.1 - x p.2‖)
      have hd : 0 < d := (Finset.lt_inf'_iff hp).mpr fun p hp' =>
        norm_sub_pos_iff.mpr (Finset.mem_filter.mp hp').2
      refine ⟨d / (2 * (n + 1 : ℝ)), by positivity, fun p hp' => ?_⟩
      have hdp : d ≤ ‖x p.1 - x p.2‖ := Finset.inf'_le _ hp'
      have hn : (0 : ℝ) < n + 1 := by positivity
      have : d / (2 * (n + 1 : ℝ)) * (n + 1 : ℝ) = d / 2 := by field_simp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hp
      exact ⟨1, zero_lt_one, fun p hp' => by simp [hp] at hp'⟩
  obtain ⟨δ₁, hδ₁, hbd⟩ := hgap
  let δ₀ : ℝ := min δ₁ ((R - r) / (n + 1 : ℝ))
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (div_pos (sub_pos.mpr hr) (by positivity))
  let xm (m : ℕ) (i : Fin n) : ℂ := x i + (i.val : ℂ) * ((δ₀ / (m + 1 : ℝ) : ℝ) : ℂ)
  refine ⟨xm, ?_, ?_, ?_⟩
  · intro m i j heq
    by_contra hij
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    have hδ_pos : 0 < δ₀ / (m + 1 : ℝ) := div_pos hδ₀ hm_pos
    have hδ_le : δ₀ / (m + 1 : ℝ) ≤ δ₁ :=
      (div_le_self hδ₀.le (by linarith)).trans (min_le_left _ _)
    by_cases hxeq : x i = x j
    · dsimp only [xm] at heq
      rw [hxeq] at heq
      have h1 : ((i.val : ℂ) - (j.val : ℂ)) * ((δ₀ / (m + 1 : ℝ) : ℝ) : ℂ) = 0 := by
        linear_combination heq
      have h2 : ((δ₀ / (m + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ_pos.ne'
      have h3 : (i.val : ℂ) = (j.val : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h2)
      exact hij (Fin.ext (by exact_mod_cast h3))
    · have hlt := hbd (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxeq⟩)
      dsimp only [xm] at heq
      have hdiff : x i - x j = ((j.val : ℂ) - (i.val : ℂ)) * ((δ₀ / (m + 1 : ℝ) : ℝ) : ℂ) := by
        linear_combination heq
      have hji : |(j.val : ℝ) - (i.val : ℝ)| ≤ n + 1 := by
        rw [abs_le]
        have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
        have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
        constructor <;> linarith
      have hnorm : ‖x i - x j‖ ≤ (n + 1 : ℝ) * δ₁ := by
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        have hsub : ‖(j.val : ℂ) - (i.val : ℂ)‖ = |(j.val : ℝ) - (i.val : ℝ)| := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
        rw [hsub]
        exact mul_le_mul hji hδ_le hδ_pos.le (by positivity)
      linarith
  · intro m i
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    have hδ_pos : 0 < δ₀ / (m + 1 : ℝ) := div_pos hδ₀ hm_pos
    have hδ_le : δ₀ / (m + 1 : ℝ) ≤ (R - r) / (n + 1 : ℝ) :=
      (div_le_self hδ₀.le (by linarith)).trans (min_le_right _ _)
    calc ‖xm m i‖
        ≤ ‖x i‖ + ‖(i.val : ℂ) * ((δ₀ / (m + 1 : ℝ) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖x i‖ + (i.val : ℝ) * (δ₀ / (m + 1 : ℝ)) := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      _ ≤ r + (n + 1 : ℝ) * ((R - r) / (n + 1 : ℝ)) := by
          refine add_le_add (hx i) ?_
          have hi : (i.val : ℝ) ≤ n + 1 := by
            have : (i.val : ℝ) < n := by exact_mod_cast i.isLt
            linarith
          exact mul_le_mul hi hδ_le hδ_pos.le (by positivity)
      _ = R := by
          have hn : (0 : ℝ) < n + 1 := by positivity
          field_simp; ring
  · rw [tendsto_pi_nhds]
    intro i
    have h0 : Tendsto (fun m : ℕ => ((δ₀ / (m + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hr0 : Tendsto (fun m : ℕ => δ₀ / (m + 1 : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := δ₀)).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact Complex.continuous_ofReal.tendsto 0 |>.comp hr0
    simpa [xm] using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)

private theorem eval_schurPolynomial_scale {n : ℕ} (s : SchurPartition n)
    (t : ℂ) (x : Fin n → ℂ) :
    MvPolynomial.eval (fun i => t * x i) (schurPolynomial s) =
      t ^ (∑ i : Fin n, s.val i) * MvPolynomial.eval x (schurPolynomial s) := by
  have hhom : ∀ {x : Fin n → ℂ}, Function.Injective x → t ≠ 0 →
      MvPolynomial.eval (fun i => t * x i) (schurPolynomial s) =
        t ^ (∑ i : Fin n, s.val i) * MvPolynomial.eval x (schurPolynomial s) := by
    intro x hxin ht
    have hΔ : MvPolynomial.eval x (polynomialAlternant (0 : Fin n → ℕ)) ≠ 0 := by
      rw [eval_polynomialAlternant_zero_eq_sign_vandermonde]
      have hsn : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]
      exact mul_ne_zero hsn (Matrix.det_vandermonde_ne_zero_iff.mpr hxin)
    have hscale_alt (m : Fin n → ℕ) :
        MvPolynomial.eval (fun i => t * x i) (polynomialAlternant m) =
          t ^ (∑ j : Fin n, (m j + descentExponents j)) *
            MvPolynomial.eval x (polynomialAlternant m) := by
      rw [eval_polynomialAlternant_eq_det, eval_polynomialAlternant_eq_det]
      have hM : (Matrix.of fun i j : Fin n => (t * x i) ^ (m j + descentExponents j)) =
          (Matrix.of fun i j : Fin n => x i ^ (m j + descentExponents j)) *
            Matrix.diagonal (fun j => t ^ (m j + descentExponents j)) := by
        ext i j; simp [Matrix.mul_diagonal, mul_pow, mul_comm]
      rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]
    have hbi1 := congrArg (MvPolynomial.eval (fun i => t * x i)) (schurPolynomial_bialternant s)
    have hbi0 := congrArg (MvPolynomial.eval x) (schurPolynomial_bialternant s)
    rw [map_mul, hscale_alt s.val, hscale_alt 0] at hbi1
    rw [map_mul] at hbi0
    simp only [Pi.zero_apply, zero_add] at hbi1
    rw [Finset.sum_add_distrib, pow_add] at hbi1
    have htd : t ^ (∑ j : Fin n, descentExponents j) ≠ 0 := pow_ne_zero _ ht
    apply mul_left_cancel₀ (mul_ne_zero htd hΔ)
    calc (t ^ (∑ j : Fin n, descentExponents j) * MvPolynomial.eval x (polynomialAlternant 0)) *
          MvPolynomial.eval (fun i => t * x i) (schurPolynomial s)
        = t ^ (∑ j : Fin n, s.val j) *
            (t ^ (∑ j : Fin n, descentExponents j) *
              MvPolynomial.eval x (polynomialAlternant s.val)) := by rw [← hbi1]; ring
      _ = (t ^ (∑ j : Fin n, descentExponents j) * MvPolynomial.eval x (polynomialAlternant 0)) *
            (t ^ (∑ j : Fin n, s.val j) * MvPolynomial.eval x (schurPolynomial s)) := by
          rw [hbi0]; ring
  have hpoly : ∀ (x : Fin n → ℂ), Function.Injective x →
      MvPolynomial.eval (fun i => t * x i) (schurPolynomial s) =
        t ^ (∑ i : Fin n, s.val i) * MvPolynomial.eval x (schurPolynomial s) := by
    intro x hx
    by_cases ht : t = 0
    · subst ht
      have hcontL : Continuous (fun w : ℂ =>
          MvPolynomial.eval (fun i => w * x i) (schurPolynomial s)) :=
        (continuous_mvEval (schurPolynomial s)).comp
          (continuous_pi fun i => continuous_id.mul continuous_const)
      have hcontR : Continuous (fun w : ℂ =>
          w ^ (∑ i : Fin n, s.val i) * MvPolynomial.eval x (schurPolynomial s)) :=
        (continuous_pow _).mul continuous_const
      have hfreq : Tendsto (fun m : ℕ => ((1 / (m + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) :=
        Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hne_m (m : ℕ) : ((1 / (m + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (one_div_ne_zero (by positivity : (m + 1 : ℝ) ≠ 0))
      have hhom_w (w : ℂ) (hw : w ≠ 0) :
          MvPolynomial.eval (fun i => w * x i) (schurPolynomial s) =
            w ^ (∑ i : Fin n, s.val i) * MvPolynomial.eval x (schurPolynomial s) := by
        have hΔ : MvPolynomial.eval x (polynomialAlternant (0 : Fin n → ℕ)) ≠ 0 := by
          rw [eval_polynomialAlternant_zero_eq_sign_vandermonde]
          have hsn : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) ≠ 0 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]
          exact mul_ne_zero hsn (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
        have hscale_alt (m : Fin n → ℕ) :
            MvPolynomial.eval (fun i => w * x i) (polynomialAlternant m) =
              w ^ (∑ j : Fin n, (m j + descentExponents j)) *
                MvPolynomial.eval x (polynomialAlternant m) := by
          rw [eval_polynomialAlternant_eq_det, eval_polynomialAlternant_eq_det]
          have hM : (Matrix.of fun i j : Fin n => (w * x i) ^ (m j + descentExponents j)) =
              (Matrix.of fun i j : Fin n => x i ^ (m j + descentExponents j)) *
                Matrix.diagonal (fun j => w ^ (m j + descentExponents j)) := by
            ext i j; simp [Matrix.mul_diagonal, mul_pow, mul_comm]
          rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]
        have hbi1 := congrArg (MvPolynomial.eval (fun i => w * x i)) (schurPolynomial_bialternant s)
        have hbi0 := congrArg (MvPolynomial.eval x) (schurPolynomial_bialternant s)
        rw [map_mul, hscale_alt s.val, hscale_alt 0] at hbi1
        rw [map_mul] at hbi0
        simp only [Pi.zero_apply, zero_add] at hbi1
        rw [Finset.sum_add_distrib, pow_add] at hbi1
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hw) hΔ)
        calc (w ^ (∑ j : Fin n, descentExponents j) * MvPolynomial.eval x (polynomialAlternant 0)) *
              MvPolynomial.eval (fun i => w * x i) (schurPolynomial s)
            = w ^ (∑ j : Fin n, s.val j) *
                (w ^ (∑ j : Fin n, descentExponents j) *
                  MvPolynomial.eval x (polynomialAlternant s.val)) := by rw [← hbi1]; ring
          _ = (w ^ (∑ j : Fin n, descentExponents j) * MvPolynomial.eval x (polynomialAlternant 0)) *
                (w ^ (∑ j : Fin n, s.val j) * MvPolynomial.eval x (schurPolynomial s)) := by
              rw [hbi0]; ring
      exact tendsto_nhds_unique (hcontL.tendsto 0 |>.comp hfreq)
        ((hcontR.tendsto 0 |>.comp hfreq).congr fun m => (hhom_w _ (hne_m m)).symm)
    · exact hhom hx ht
  let r : ℝ := ∑ i : Fin n, ‖x i‖
  obtain ⟨xm, hxm_inj, -, hxm_tend⟩ := exists_injective_approx x
    (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i))
    (lt_add_one r)
  have hL : Tendsto (fun m => MvPolynomial.eval (fun i => t * xm m i) (schurPolynomial s))
      atTop (𝓝 (MvPolynomial.eval (fun i => t * x i) (schurPolynomial s))) :=
    ((continuous_mvEval (schurPolynomial s)).comp
      (continuous_pi fun i => continuous_const.mul (continuous_apply i))).tendsto x |>.comp hxm_tend
  have hR : Tendsto (fun m => t ^ (∑ i : Fin n, s.val i) *
      MvPolynomial.eval (xm m) (schurPolynomial s))
      atTop (𝓝 (t ^ (∑ i : Fin n, s.val i) * MvPolynomial.eval x (schurPolynomial s))) :=
    tendsto_const_nhds.mul ((continuous_mvEval (schurPolynomial s)).tendsto x |>.comp hxm_tend)
  exact tendsto_nhds_unique hL (hR.congr fun m => (hpoly (xm m) (hxm_inj m)).symm)

private theorem norm_le_of_torus_bound {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) (M : ℝ)
    (hbd : ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = ρ i) → ‖MvPolynomial.eval z p‖ ≤ M) :
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ ρ i) → ‖MvPolynomial.eval z p‖ ≤ M := by
  have step : ∀ k : ℕ, k ≤ n →
      ∀ z : Fin n → ℂ,
        (∀ i : Fin n, if i.val < k then ‖z i‖ ≤ ρ i else ‖z i‖ = ρ i) →
        ‖MvPolynomial.eval z p‖ ≤ M := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      exact hbd z (fun i => by simpa using hz i)
    | succ k ih =>
      intro hk z hz
      let idx : Fin n := ⟨k, hk⟩
      let f : ℂ → ℂ := fun w => MvPolynomial.eval (Function.update z idx w) p
      have hf_diff : Differentiable ℂ f := by
        have hp_eq : ∃ q : Polynomial ℂ, ∀ w : ℂ, f w = q.eval w := by
          refine ⟨MvPolynomial.eval₂ Polynomial.C
            (fun i => if i = idx then Polynomial.X else Polynomial.C (z i)) p, fun w => ?_⟩
          have hev : (Polynomial.evalRingHom w).comp
              (MvPolynomial.eval₂Hom Polynomial.C
                (fun i => if i = idx then Polynomial.X else Polynomial.C (z i))) =
              MvPolynomial.eval (Function.update z idx w) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro i
              simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
              by_cases hi : i = idx
              · subst hi; simp
              · simp [hi]
          exact (RingHom.congr_fun hev p).symm
        obtain ⟨q, hq⟩ := hp_eq
        have : f = fun w => q.eval w := funext hq
        rw [this]
        exact q.differentiable
      have hf_dc : DiffContOnCl ℂ f (Metric.ball 0 (ρ idx)) := hf_diff.diffContOnCl
      have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) (ρ idx)), ‖f w‖ ≤ M := by
        intro w hw
        rw [frontier_ball (0 : ℂ) (hρ idx).ne', Metric.mem_sphere, dist_zero_right] at hw
        apply ih (Nat.le_of_succ_le hk) (Function.update z idx w)
        intro i
        by_cases hi : i.val < k
        · have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl k hi
          rw [ite_eq_left hi, Function.update_of_ne hne]
          have hzi := hz i
          rw [ite_eq_left (Nat.lt_succ_of_lt hi)] at hzi
          exact hzi
        · rw [ite_eq_right hi]
          by_cases heq : i = idx
          · subst heq; simp [hw]
          · rw [Function.update_of_ne heq]
            have hlt : ¬ i.val < k + 1 := by
              intro h; exact heq (Fin.ext (show i.val = k by omega))
            have hzi := hz i
            rw [ite_eq_right hlt] at hzi
            exact hzi
      have hzidx : z idx ∈ closure (Metric.ball (0 : ℂ) (ρ idx)) := by
        rw [closure_ball (0 : ℂ) (hρ idx).ne', Metric.mem_closedBall, dist_zero_right]
        have := hz idx
        rw [ite_eq_left (Nat.lt_succ_self k)] at this
        exact this
      have hres := Complex.norm_le_of_forall_mem_frontier_norm_le
        Metric.isBounded_ball hf_dc hfront hzidx
      simpa [f] using hres
  intro z hz
  exact step n le_rfl z (fun i => by rw [ite_eq_left i.isLt]; exact hz i)

/-- Uniform exponential bound on all Schur polynomials on a closed polydisk strictly
inside radius `R`, valid without any distinctness assumption on the coordinates. -/
theorem schur_uniform_bound {n : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    ∃ C ≥ 0, ∀ (s : SchurPartition n) (z : Fin n → ℂ),
      (∀ i, ‖z i‖ ≤ r) →
      ‖MvPolynomial.eval z (schurPolynomial s)‖ ≤ C * R ^ (∑ i : Fin n, s.val i) := by
  have hR_pos : 0 < R := lt_of_le_of_lt hr hR
  let ρ : Fin n → ℝ := fun i => r + (R - r) * (i.val + 1 : ℝ) / (n + 1 : ℝ)
  have hρ_gt (i : Fin n) : r < ρ i := by
    dsimp only [ρ]
    have : 0 < (R - r) * (i.val + 1 : ℝ) / (n + 1 : ℝ) := by positivity
    linarith
  have hρ_lt (i : Fin n) : ρ i < R := by
    dsimp only [ρ]
    have hfrac : (i.val + 1 : ℝ) / (n + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < n + 1)]
      have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
      linarith
    have : (R - r) * ((i.val + 1 : ℝ) / (n + 1 : ℝ)) < R - r := by nlinarith
    rw [mul_div_assoc]
    linarith
  have hρ_pos (i : Fin n) : 0 < ρ i := lt_of_le_of_lt hr (hρ_gt i)
  have hρ_inj : Function.Injective ρ := by
    intro i j hij
    dsimp only [ρ] at hij
    have h1 : (R - r) * (i.val + 1 : ℝ) / (n + 1 : ℝ) =
        (R - r) * (j.val + 1 : ℝ) / (n + 1 : ℝ) := by linarith
    have h2 : (R - r) * (i.val + 1 : ℝ) = (R - r) * (j.val + 1 : ℝ) :=
      div_left_inj' (by positivity : (n + 1 : ℝ) ≠ 0) |>.mp h1
    have h3 : (i.val + 1 : ℝ) = (j.val + 1 : ℝ) :=
      mul_left_cancel₀ (sub_pos.mpr hR).ne' h2
    exact Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = (j.val : ℝ)))
  let δ₀ : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |ρ j - ρ i|
  have hδ₀_pos : 0 < δ₀ := by
    apply Finset.prod_pos; intro i _
    apply Finset.prod_pos; intro j hj
    exact abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_Ioi.mp hj).ne' (hρ_inj h))
  let C : ℝ := ((Nat.factorial n : ℝ) * R ^ (∑ j : Fin n, descentExponents j)) / δ₀
  refine ⟨C, by positivity, fun s z hz => ?_⟩
  apply norm_le_of_torus_bound (schurPolynomial s) ρ hρ_pos (C * R ^ (∑ i, s.val i)) _ z
    (fun i => (hz i).trans (hρ_gt i).le)
  intro w hw
  have hΔ_lb : δ₀ ≤ ‖MvPolynomial.eval w (polynomialAlternant (0 : Fin n → ℕ))‖ := by
    rw [eval_polynomialAlternant_zero_eq_sign_vandermonde, norm_mul, norm_perm_sign, one_mul,
      Matrix.det_vandermonde, norm_prod]
    simp_rw [norm_prod]
    dsimp only [δ₀]
    have hstep (i j : Fin n) : |ρ j - ρ i| ≤ ‖w j - w i‖ := by
      rw [← hw j, ← hw i]; exact abs_norm_sub_norm_le (w j) (w i)
    have hpl (S : Finset (Fin n)) (f g : Fin n → ℝ)
        (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
        ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
              (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
          ((hf a (Finset.mem_insert_self a S)).trans (hfg a (Finset.mem_insert_self a S)))
    exact hpl Finset.univ
      (fun i => ∏ j ∈ Finset.Ioi i, |ρ j - ρ i|)
      (fun i => ∏ j ∈ Finset.Ioi i, ‖w j - w i‖)
      (fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg (ρ j - ρ i))
      (fun i _ => hpl (Finset.Ioi i)
        (fun j => |ρ j - ρ i|) (fun j => ‖w j - w i‖)
        (fun j _ => abs_nonneg (ρ j - ρ i))
        (fun j _ => hstep i j))
  have hnum_ub : ‖MvPolynomial.eval w (polynomialAlternant s.val)‖ ≤
      (Nat.factorial n : ℝ) * R ^ (∑ j : Fin n, descentExponents j) *
        R ^ (∑ j : Fin n, s.val j) := by
    rw [eval_polynomialAlternant_eq_det, Matrix.det_apply]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    calc ‖∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, w (σ i) ^ (s.val i + descentExponents i)‖
        ≤ ∑ σ : Equiv.Perm (Fin n),
            ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, w (σ i) ^ (s.val i + descentExponents i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), R ^ (∑ i : Fin n, (s.val i + descentExponents i)) := by
          apply Finset.sum_le_sum
          intro σ _
          rw [norm_mul, norm_perm_sign, one_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum]
          gcongr with i _
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hw (σ i)).le.trans (hρ_lt (σ i)).le) _
      _ = (Nat.factorial n : ℝ) * R ^ (∑ j : Fin n, descentExponents j) *
            R ^ (∑ j : Fin n, s.val j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_add_distrib, pow_add]
          ring
  have hbi := congrArg (fun p => ‖MvPolynomial.eval w p‖) (schurPolynomial_bialternant s)
  rw [map_mul, norm_mul] at hbi
  have hmul : δ₀ * ‖MvPolynomial.eval w (schurPolynomial s)‖ ≤
      (Nat.factorial n : ℝ) * R ^ (∑ j : Fin n, descentExponents j) *
        R ^ (∑ j : Fin n, s.val j) := by
    calc δ₀ * ‖MvPolynomial.eval w (schurPolynomial s)‖
        ≤ ‖MvPolynomial.eval w (polynomialAlternant 0)‖ *
            ‖MvPolynomial.eval w (schurPolynomial s)‖ :=
          mul_le_mul_of_nonneg_right hΔ_lb (norm_nonneg _)
      _ = ‖MvPolynomial.eval w (polynomialAlternant s.val)‖ := hbi.symm
      _ ≤ _ := hnum_ub
  dsimp only [C]
  rw [div_mul_eq_mul_div, le_div_iff₀' hδ₀_pos]
  exact hmul

private theorem summable_schurPartition_pow {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun s : SchurPartition n => q ^ (∑ i : Fin n, s.val i)) := by
  have hfull : Summable (fun k : Fin n → ℕ => q ^ (∑ i : Fin n, k i)) := by
    have hpow : (fun k : Fin n → ℕ => q ^ (∑ i : Fin n, k i)) =
        fun k : Fin n → ℕ => ∏ i : Fin n, q ^ k i := by
      funext k; rw [Finset.prod_pow_eq_pow_sum]
    rw [hpow]
    exact summable_pi_fin_prod (fun _ _ => by positivity)
      (fun _ => summable_geometric_of_lt_one hq0 hq1)
  exact hfull.comp_injective Subtype.val_injective

private def schurToStrictAntiEquiv (n : ℕ) :
    SchurPartition n ≃ {μ : Fin n → ℕ // StrictAnti μ} where
  toFun s := ⟨fun j => s.val j + descentExponents j, fun i j hij => by
    have h1 : s.val j ≤ s.val i := s.property hij.le
    have h2 : descentExponents j < descentExponents i := by
      unfold descentExponents
      have := j.isLt
      exact Nat.sub_lt_sub_left (by omega) hij
    dsimp only; omega⟩
  invFun μ := ⟨fun j => μ.val j - descentExponents j, fun i j hij => by
    have hstep : ∀ a b : Fin n, a ≤ b → μ.val b + (b.val - a.val) ≤ μ.val a := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from hab)
      induction d generalizing b with
      | zero =>
        have : b = a := Fin.ext (by omega)
        subst this; simp
      | succ d ih =>
        let c : Fin n := ⟨a.val + d, by omega⟩
        have hc : a ≤ c := by change a.val ≤ a.val + d; omega
        have hcb : c < b := by change a.val + d < b.val; omega
        have h1 := ih c hc rfl
        have h2 : μ.val b < μ.val c := μ.property hcb
        dsimp only [c] at h1 h2 ⊢; omega
    have h := hstep i j hij
    unfold descentExponents
    have := j.isLt
    have := i.isLt
    have : i.val ≤ j.val := hij
    dsimp only; omega⟩
  left_inv s := by
    apply Subtype.ext; funext j; simp
  right_inv μ := by
    apply Subtype.ext; funext j
    have hge : descentExponents j ≤ μ.val j := by
      suffices ∀ (k : ℕ) (a : Fin n), descentExponents a = k → k ≤ μ.val a from
        this (descentExponents j) j rfl
      intro k
      induction k with
      | zero => intro a _; exact Nat.zero_le _
      | succ k ihk =>
        intro a ha
        let a' : Fin n := ⟨a.val + 1, by unfold descentExponents at ha; omega⟩
        have hlt : μ.val a' < μ.val a := μ.property (show a < a' from Nat.lt_succ_self _)
        have ha' : descentExponents a' = k := by
          unfold descentExponents at ha ⊢; dsimp [a']; omega
        have hle := ihk a' ha'
        omega
    exact Nat.sub_add_cancel hge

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

private theorem cauchy_schur_hasSum_one_of_injective {n : ℕ}
    (x y : Fin n → ℂ) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, ‖x i * y j‖ < 1) :
    HasSum (fun s : SchurPartition n =>
      MvPolynomial.eval x (schurPolynomial s) * MvPolynomial.eval y (schurPolynomial s))
      (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)⁻¹) := by
  have hne (i j : Fin n) : 1 - x i * y j ≠ 0 := by
    intro h0
    have := hxy i j
    rw [(sub_eq_zero.mp h0).symm, norm_one] at this
    exact lt_irrefl 1 this
  have hsn : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]
  have hΔx : MvPolynomial.eval x (polynomialAlternant (0 : Fin n → ℕ)) ≠ 0 := by
    rw [eval_polynomialAlternant_zero_eq_sign_vandermonde]
    exact mul_ne_zero hsn (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  have hΔy : MvPolynomial.eval y (polynomialAlternant (0 : Fin n → ℕ)) ≠ 0 := by
    rw [eval_polynomialAlternant_zero_eq_sign_vandermonde]
    exact mul_ne_zero hsn (Matrix.det_vandermonde_ne_zero_iff.mpr hy)
  have hdet_eq :
      (Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹).det =
        MvPolynomial.eval x (polynomialAlternant (0 : Fin n → ℕ)) *
          MvPolynomial.eval y (polynomialAlternant (0 : Fin n → ℕ)) *
          ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)⁻¹ := by
    have hprod_ne : (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => hne i j
    have hcauchy := cauchy_det_formula x y hne
    rw [eval_polynomialAlternant_zero_mul_self]
    have hinv : (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j))⁻¹ =
        ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)⁻¹ := by
      simp_rw [Finset.prod_inv_distrib]
    rw [← hinv]
    calc (Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹).det
        = (Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹).det *
            ((∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) *
              (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j))⁻¹) := by
          rw [mul_inv_cancel₀ hprod_ne, mul_one]
      _ = ((Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹).det *
            ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) *
            (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j))⁻¹ := by ring
      _ = _ := by rw [hcauchy]
  let g (p : (Fin n → ℕ) × Equiv.Perm (Fin n)) : ℂ :=
    ((Equiv.Perm.sign p.2 : ℤ) : ℂ) * ∏ i : Fin n, (x i * y (p.2 i)) ^ p.1 i
  have hg_sum_σ (σ : Equiv.Perm (Fin n)) :
      Summable (fun k : Fin n → ℕ => ‖g (k, σ)‖) := by
    have heq : (fun k : Fin n → ℕ => ‖g (k, σ)‖) =
        fun k : Fin n → ℕ => ∏ i : Fin n, ‖x i * y (σ i)‖ ^ k i := by
      funext k
      dsimp only [g]
      rw [norm_mul, norm_perm_sign, one_mul, norm_prod]
      apply Finset.prod_congr rfl; intro i _; rw [norm_pow]
    rw [heq]
    exact summable_pi_fin_prod (fun _ _ => by positivity)
      (fun i => summable_geometric_of_lt_one (norm_nonneg _) (hxy i (σ i)))
  have hg_hasSum_σ (σ : Equiv.Perm (Fin n)) :
      HasSum (fun k : Fin n → ℕ => g (k, σ))
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, (1 - x i * y (σ i))⁻¹) :=
    (hasSum_pi_fin_prod
      (fun i => hasSum_geometric_of_norm_lt_one (hxy i (σ i)))
      (fun i => by
        simpa only [norm_pow] using
          summable_geometric_of_lt_one (norm_nonneg (x i * y (σ i))) (hxy i (σ i)))).mul_left _
  have hg_sum_norm : Summable (fun p : (Fin n → ℕ) × Equiv.Perm (Fin n) => ‖g p‖) := by
    have hswap : Summable (fun p : Equiv.Perm (Fin n) × (Fin n → ℕ) => ‖g (p.2, p.1)‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨hg_sum_σ, (hasSum_fintype _).summable⟩
    exact (Equiv.prodComm (Fin n → ℕ) (Equiv.Perm (Fin n))).summable_iff.mpr hswap
  let h (k : Fin n → ℕ) : ℂ :=
    (∏ i : Fin n, x i ^ k i) * (Matrix.of fun i j : Fin n => y j ^ k i).det
  have hh_eq (k : Fin n → ℕ) : h k = ∑ σ : Equiv.Perm (Fin n), g (k, σ) := by
    dsimp only [h]
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
    dsimp only [g]
    simp_rw [Matrix.transpose_apply, Matrix.of_apply, mul_pow, Finset.prod_mul_distrib]
    ring
  have hdet_tsum :
      (Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹).det = ∑' k : Fin n → ℕ, h k := by
    have h1 : (Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹).det =
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, (1 - x i * y (σ i))⁻¹ := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [h1]
    have h2 : ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, (1 - x i * y (σ i))⁻¹ =
      ∑ σ : Equiv.Perm (Fin n), ∑' k : Fin n → ℕ, g (k, σ) :=
      Finset.sum_congr rfl fun σ _ => (hg_hasSum_σ σ).tsum_eq.symm
    rw [h2]
    have hswap : (∑ σ : Equiv.Perm (Fin n), ∑' k : Fin n → ℕ, g (k, σ)) =
        ∑' k : Fin n → ℕ, ∑ σ : Equiv.Perm (Fin n), g (k, σ) := by
      have hsum_σ (σ : Equiv.Perm (Fin n)) : Summable (fun k : Fin n → ℕ => g (k, σ)) :=
        (hg_sum_σ σ).of_norm
      rw [← Summable.tsum_finsetSum (s := Finset.univ) (f := fun σ k => g (k, σ)) (fun σ _ => hsum_σ σ)]
    rw [hswap]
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
  let e : (SchurPartition n × Equiv.Perm (Fin n)) ≃ S :=
    (Equiv.prodCongr (schurToStrictAntiEquiv n) (Equiv.refl _)).trans (strictAntiPermEquiv n)
  have he_sum_norm : Summable (fun p : SchurPartition n × Equiv.Perm (Fin n) => ‖h (e p).val‖) :=
    (hh_sum_norm.comp_injective Subtype.val_injective).comp_injective e.injective
  have hschur_term (s : SchurPartition n) :
      (∑' τ : Equiv.Perm (Fin n), h (e (s, τ)).val) =
        MvPolynomial.eval x (polynomialAlternant s.val) *
          MvPolynomial.eval y (polynomialAlternant s.val) := by
    rw [tsum_fintype]
    let μ (j : Fin n) : ℕ := s.val j + descentExponents j
    have hterm (τ : Equiv.Perm (Fin n)) :
        h (e (s, τ)).val =
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin n, x i ^ μ (τ i)) *
            MvPolynomial.eval y (polynomialAlternant s.val) := by
      change (∏ i : Fin n, x i ^ μ (τ i)) *
          (Matrix.of fun i j : Fin n => y j ^ μ (τ i)).det = _
      have hM : (Matrix.of fun i j : Fin n => y j ^ μ (τ i)) =
          ((Matrix.of fun i j : Fin n => y i ^ μ j).transpose).submatrix τ id := by
        ext i j; simp
      rw [hM, Matrix.det_permute, Matrix.det_transpose, ← eval_polynomialAlternant_eq_det]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    rw [eval_polynomialAlternant_eq_det, ← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_congr rfl; intro τ _
    rw [Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.transpose_apply, Matrix.of_apply, μ]
  have hs_summable : Summable (fun s : SchurPartition n =>
      MvPolynomial.eval x (polynomialAlternant s.val) *
        MvPolynomial.eval y (polynomialAlternant s.val)) := by
    have hfn : (fun s : SchurPartition n =>
        MvPolynomial.eval x (polynomialAlternant s.val) *
          MvPolynomial.eval y (polynomialAlternant s.val)) =
        fun s => ∑' τ : Equiv.Perm (Fin n), h (e (s, τ)).val :=
      funext fun s => (hschur_term s).symm
    rw [hfn]
    have hnn : Summable (fun s : SchurPartition n =>
        ∑' τ : Equiv.Perm (Fin n), ‖h (e (s, τ)).val‖) :=
      ((summable_prod_of_nonneg fun _ => norm_nonneg _).mp he_sum_norm).2
    refine Summable.of_norm_bounded hnn fun s => ?_
    exact norm_tsum_le_tsum_norm (hasSum_fintype _).summable
  have htsum_eq :
      ∑' s : SchurPartition n,
        MvPolynomial.eval x (polynomialAlternant s.val) *
          MvPolynomial.eval y (polynomialAlternant s.val) =
      (MvPolynomial.eval x (polynomialAlternant 0) *
        MvPolynomial.eval y (polynomialAlternant 0)) *
        ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)⁻¹ := by
    calc ∑' s : SchurPartition n,
          MvPolynomial.eval x (polynomialAlternant s.val) *
            MvPolynomial.eval y (polynomialAlternant s.val)
        = ∑' s : SchurPartition n, ∑' τ : Equiv.Perm (Fin n), h (e (s, τ)).val :=
          tsum_congr fun s => (hschur_term s).symm
      _ = ∑' p : SchurPartition n × Equiv.Perm (Fin n), h (e p).val :=
          (he_sum_norm.of_norm.tsum_prod).symm
      _ = ∑' k : S, h k.val := e.tsum_eq (fun k : S => h k.val)
      _ = ∑' k : Fin n → ℕ, h k := htsum_S.symm
      _ = (Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹).det := hdet_tsum.symm
      _ = _ := hdet_eq
  have hscaled :
      HasSum (fun s : SchurPartition n =>
        (MvPolynomial.eval x (polynomialAlternant 0) *
          MvPolynomial.eval y (polynomialAlternant 0)) *
        (MvPolynomial.eval x (schurPolynomial s) *
          MvPolynomial.eval y (schurPolynomial s)))
        ((MvPolynomial.eval x (polynomialAlternant 0) *
          MvPolynomial.eval y (polynomialAlternant 0)) *
          ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)⁻¹) := by
    have hs_eq (s : SchurPartition n) :
        (MvPolynomial.eval x (polynomialAlternant 0) *
          MvPolynomial.eval y (polynomialAlternant 0)) *
        (MvPolynomial.eval x (schurPolynomial s) *
          MvPolynomial.eval y (schurPolynomial s)) =
        MvPolynomial.eval x (polynomialAlternant s.val) *
          MvPolynomial.eval y (polynomialAlternant s.val) := by
      have hx_bi := congrArg (MvPolynomial.eval x) (schurPolynomial_bialternant s)
      have hy_bi := congrArg (MvPolynomial.eval y) (schurPolynomial_bialternant s)
      rw [map_mul] at hx_bi hy_bi
      rw [hx_bi, hy_bi]; ring
    simpa only [hs_eq] using htsum_eq ▸ hs_summable.hasSum
  simpa only [inv_mul_cancel_left₀ (mul_ne_zero hΔx hΔy)] using
    hscaled.mul_left
      (MvPolynomial.eval x (polynomialAlternant 0) *
        MvPolynomial.eval y (polynomialAlternant 0))⁻¹

private theorem exists_bounding_radii {n : ℕ} (x y : Fin n → ℂ)
    (hxy : ∀ i j, ‖x i * y j‖ < 1) :
    ∃ r₁ r₂ R₁ R₂ : ℝ, 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁ < R₁ ∧ r₂ < R₂ ∧ R₁ * R₂ < 1 ∧
      (∀ i, ‖x i‖ ≤ r₁) ∧ (∀ j, ‖y j‖ ≤ r₂) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, 0, 1 / 2, 1 / 2, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num,
      fun i => i.elim0, fun j => j.elim0⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let a := Finset.univ.sup' hne (fun i => ‖x i‖)
    let b := Finset.univ.sup' hne (fun j => ‖y j‖)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖x i‖)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j => ‖y j‖)
    have ha0 : 0 ≤ a := (norm_nonneg (x i₀)).trans_eq hi₀.symm
    have hb0 : 0 ≤ b := (norm_nonneg (y j₀)).trans_eq hj₀.symm
    have hab : a * b < 1 := by
      have := hxy i₀ j₀
      rw [norm_mul, ← hi₀, ← hj₀] at this
      exact this
    have hcont : Continuous (fun ε : ℝ => (a + ε) * (b + ε)) :=
      (continuous_const.add continuous_id).mul (continuous_const.add continuous_id)
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (a + ε) * (b + ε) < 1 :=
      (hcont.tendsto 0).eventually (gt_mem_nhds (by simpa using hab))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_lt⟩ := hev
    let ε := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hprod : (a + ε) * (b + ε) < 1 := hδ_lt (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]; dsimp [ε]; linarith)
    exact ⟨a + ε / 2, b + ε / 2, a + ε, b + ε, by linarith, by linarith,
      by linarith, by linarith, hprod,
      fun i => (Finset.le_sup' (fun i => ‖x i‖) (Finset.mem_univ i)).trans (by linarith),
      fun j => (Finset.le_sup' (fun j => ‖y j‖) (Finset.mem_univ j)).trans (by linarith)⟩

/-- Absolute summability of the Cauchy Schur series on the sharp open polydisk
`∀ i j, ‖x i * y j * t‖ < 1`, allowing arbitrary repeated or zero entries. -/
theorem cauchy_schur_summable_norm {n : ℕ} (x y : Fin n → ℂ) (t : ℂ)
    (hxy : ∀ i j, ‖x i * y j * t‖ < 1) :
    Summable (fun s : SchurPartition n =>
      ‖MvPolynomial.eval x (schurPolynomial s) *
        MvPolynomial.eval y (schurPolynomial s) * t ^ (∑ i : Fin n, s.val i)‖) := by
  have hxy' (i j : Fin n) : ‖(t * x i) * y j‖ < 1 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hxy i j
  obtain ⟨r₁, r₂, R₁, R₂, hr₁, hr₂, hR₁, hR₂, hprod, hx, hy⟩ :=
    exists_bounding_radii (fun i => t * x i) y hxy'
  obtain ⟨C₁, hC₁, hbd₁⟩ := schur_uniform_bound (n := n) hr₁ hR₁
  obtain ⟨C₂, hC₂, hbd₂⟩ := schur_uniform_bound (n := n) hr₂ hR₂
  have hR₁_pos : 0 < R₁ := lt_of_le_of_lt hr₁ hR₁
  have hR₂_pos : 0 < R₂ := lt_of_le_of_lt hr₂ hR₂
  have hq0 : 0 ≤ R₁ * R₂ := mul_nonneg hR₁_pos.le hR₂_pos.le
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_)
    ((summable_schurPartition_pow (n := n) hq0 hprod).mul_left (C₁ * C₂))
  have hscale : MvPolynomial.eval x (schurPolynomial s) *
      MvPolynomial.eval y (schurPolynomial s) * t ^ (∑ i : Fin n, s.val i) =
    MvPolynomial.eval (fun i => t * x i) (schurPolynomial s) *
      MvPolynomial.eval y (schurPolynomial s) := by
    rw [eval_schurPolynomial_scale]; ring
  rw [hscale, norm_mul]
  calc ‖MvPolynomial.eval (fun i => t * x i) (schurPolynomial s)‖ *
        ‖MvPolynomial.eval y (schurPolynomial s)‖
      ≤ (C₁ * R₁ ^ (∑ i : Fin n, s.val i)) * (C₂ * R₂ ^ (∑ i : Fin n, s.val i)) :=
        mul_le_mul (hbd₁ s _ hx) (hbd₂ s _ hy) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * (R₁ * R₂) ^ (∑ i : Fin n, s.val i) := by rw [mul_pow]; ring

/-- The analytic Cauchy identity for Schur polynomials on the sharp open polydisk
`∀ i j, ‖x i * y j * t‖ < 1`, valid for all tuples including repeated and zero entries. -/
theorem cauchy_schur_hasSum {n : ℕ} (x y : Fin n → ℂ) (t : ℂ)
    (hxy : ∀ i j, ‖x i * y j * t‖ < 1) :
    HasSum (fun s : SchurPartition n =>
      MvPolynomial.eval x (schurPolynomial s) *
        MvPolynomial.eval y (schurPolynomial s) * t ^ (∑ i : Fin n, s.val i))
      (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j * t)⁻¹) := by
  have hsum : Summable (fun s : SchurPartition n =>
      MvPolynomial.eval x (schurPolynomial s) *
        MvPolynomial.eval y (schurPolynomial s) * t ^ (∑ i : Fin n, s.val i)) :=
    (cauchy_schur_summable_norm x y t hxy).of_norm
  suffices htsum : ∑' s : SchurPartition n,
      MvPolynomial.eval x (schurPolynomial s) *
        MvPolynomial.eval y (schurPolynomial s) * t ^ (∑ i : Fin n, s.val i) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j * t)⁻¹ by
    exact htsum ▸ hsum.hasSum
  let x' (i : Fin n) : ℂ := t * x i
  have hxy' (i j : Fin n) : ‖x' i * y j‖ < 1 := by
    simpa [x', mul_assoc, mul_left_comm, mul_comm] using hxy i j
  have hrew : (fun s : SchurPartition n =>
      MvPolynomial.eval x (schurPolynomial s) *
        MvPolynomial.eval y (schurPolynomial s) * t ^ (∑ i : Fin n, s.val i)) =
      fun s => MvPolynomial.eval x' (schurPolynomial s) *
        MvPolynomial.eval y (schurPolynomial s) := by
    funext s; rw [eval_schurPolynomial_scale]; ring
  have hprod_rew : (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j * t)⁻¹) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - x' i * y j)⁻¹ := by
    apply Finset.prod_congr rfl; intro i _
    apply Finset.prod_congr rfl; intro j _
    congr 1; dsimp [x']; ring
  rw [hrew, hprod_rew]
  obtain ⟨r₁, r₂, R₁, R₂, hr₁, hr₂, hR₁, hR₂, hprod, hx, hy⟩ :=
    exists_bounding_radii x' y hxy'
  let r₁' := (r₁ + R₁) / 2
  let r₂' := (r₂ + R₂) / 2
  have hR₁_pos : 0 < R₁ := lt_of_le_of_lt hr₁ hR₁
  have hR₂_pos : 0 < R₂ := lt_of_le_of_lt hr₂ hR₂
  obtain ⟨xm, hxm_inj, hxm_bd, hxm_tend⟩ :=
    exists_injective_approx x' hx (show r₁ < r₁' by dsimp [r₁']; linarith)
  obtain ⟨ym, hym_inj, hym_bd, hym_tend⟩ :=
    exists_injective_approx y hy (show r₂ < r₂' by dsimp [r₂']; linarith)
  obtain ⟨C₁, hC₁, hbd₁⟩ := schur_uniform_bound (n := n) (show 0 ≤ r₁' by dsimp [r₁']; linarith)
    (show r₁' < R₁ by dsimp [r₁']; linarith)
  obtain ⟨C₂, hC₂, hbd₂⟩ := schur_uniform_bound (n := n) (show 0 ≤ r₂' by dsimp [r₂']; linarith)
    (show r₂' < R₂ by dsimp [r₂']; linarith)
  have hLHS : Tendsto (fun m => ∑' s : SchurPartition n,
        MvPolynomial.eval (xm m) (schurPolynomial s) *
          MvPolynomial.eval (ym m) (schurPolynomial s))
      atTop (𝓝 (∑' s : SchurPartition n,
        MvPolynomial.eval x' (schurPolynomial s) *
          MvPolynomial.eval y (schurPolynomial s))) := by
    apply tendsto_tsum_of_dominated_convergence
      ((summable_schurPartition_pow (n := n) (mul_nonneg hR₁_pos.le hR₂_pos.le) hprod).mul_left
        (C₁ * C₂))
    · intro s
      exact (((continuous_mvEval (schurPolynomial s)).tendsto x').comp hxm_tend).mul
        (((continuous_mvEval (schurPolynomial s)).tendsto y).comp hym_tend)
    · refine Filter.Eventually.of_forall fun m s => ?_
      rw [norm_mul]
      calc ‖MvPolynomial.eval (xm m) (schurPolynomial s)‖ *
            ‖MvPolynomial.eval (ym m) (schurPolynomial s)‖
          ≤ (C₁ * R₁ ^ (∑ i : Fin n, s.val i)) * (C₂ * R₂ ^ (∑ i : Fin n, s.val i)) :=
            mul_le_mul (hbd₁ s _ (hxm_bd m)) (hbd₂ s _ (hym_bd m)) (norm_nonneg _) (by positivity)
        _ = C₁ * C₂ * (R₁ * R₂) ^ (∑ i : Fin n, s.val i) := by rw [mul_pow]; ring
  have hRHS : Tendsto (fun m => ∏ i : Fin n, ∏ j : Fin n, (1 - xm m i * ym m j)⁻¹)
      atTop (𝓝 (∏ i : Fin n, ∏ j : Fin n, (1 - x' i * y j)⁻¹)) := by
    apply tendsto_finsetProd; intro i _
    apply tendsto_finsetProd; intro j _
    apply Tendsto.inv₀
    · exact tendsto_const_nhds.sub (((tendsto_pi_nhds.mp hxm_tend) i).mul
        ((tendsto_pi_nhds.mp hym_tend) j))
    · intro h0
      have := hxy' i j
      rw [(sub_eq_zero.mp h0).symm, norm_one] at this
      exact lt_irrefl 1 this
  have hseq (m : ℕ) :
      ∑' s : SchurPartition n,
        MvPolynomial.eval (xm m) (schurPolynomial s) *
          MvPolynomial.eval (ym m) (schurPolynomial s) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - xm m i * ym m j)⁻¹ := by
    apply (cauchy_schur_hasSum_one_of_injective (xm m) (ym m) (hxm_inj m) (hym_inj m) _).tsum_eq
    intro i j
    have hr₁'_nn : 0 ≤ r₁' := by dsimp [r₁']; linarith
    have hr₂'_pos : 0 < r₂' := by dsimp [r₂']; linarith
    calc ‖xm m i * ym m j‖
        = ‖xm m i‖ * ‖ym m j‖ := norm_mul _ _
      _ ≤ r₁' * r₂' := mul_le_mul (hxm_bd m i) (hym_bd m j) (norm_nonneg _) hr₁'_nn
      _ < R₁ * R₂ := mul_lt_mul (show r₁' < R₁ by dsimp [r₁']; linarith)
            (show r₂' ≤ R₂ by dsimp [r₂']; linarith) hr₂'_pos hR₁_pos.le
      _ < 1 := hprod
  exact tendsto_nhds_unique hLHS (hRHS.congr fun m => (hseq m).symm)

end SchurAnalytic

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
