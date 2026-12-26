module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Defs

/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TruthMines.Results.MooreGraphDegree57.GeodeticSubgraphs

/-!
# Prime-Order Modular Trace–Rank Theorem, Involution Exclusion, and Prime Brauer Laws

This module proves the **General Prime-Order Modular Trace–Rank Theorem**
(`int_quasiIdempotent_prime_trace_eq_zmod_rank`) for integer quasi-idempotent matrices
(`N * N = c • N` with `(c : ZMod p) ≠ 0`) without discrete valuation rings or projective lifting,
via an elementary integer rank sandwich, orbit compression, and characteristic-`p` nilpotent
telescoping (cf. Ishida 2026, <https://arxiv.org/abs/2606.29183>, and the prior pure-`ℤ` modular
trace–rank and automorphism formalization by Hughes 2026,
<https://mathdiscoveries.org/results/moore-graph-57>).

Applying this engine to the integer spectral quasi-idempotents of a hypothetical degree-`57`
Moore graph (`IsMooreGraph G 57`) yields:

1. **Involution Exclusion & Odd Group Order** (`IsMooreGraph.no_involution`,
   `IsMooreGraph.odd_card_aut`): no automorphism has order `2`, hence `|Aut(G)|` is odd
   (Higman; Aschbacher 1971, <https://doi.org/10.1016/0021-8693(71)90087-1>).
2. **Prime-Order Brauer Displacement Laws** (`arXiv:2606.29183`):
   - `p = 7` (`IsMooreGraph.order7_brauer_displacement`): `a1 G g = 7 * a0 g + 35` for every
     order-`7` automorphism.
   - `p = 11` (`IsMooreGraph.order11_brauer_displacement`): `a0 g = 5 ∧ a1 G g = 55` for every
     order-`11` automorphism.
   - `p = 13` (`IsMooreGraph.order13_brauer_displacement`): `a0 g = 0 ∧ a1 G g = 65` for every
     order-`13` automorphism.
   - `p = 19` (`IsMooreGraph.order19_brauer_displacement`): `a0 g = 1 ∧ a1 G g = 57` for every
     order-`19` automorphism.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MooreGraphDegree57

open scoped BigOperators Matrix

section ModularRankSandwich

/-- Clearing rational denominators from a nontrivial `ℚ`-linear combination yields a nontrivial
`ℤ`-linear combination. -/
private lemma exists_int_combo_of_not_linearIndependent_rat {ι I : Type*} [Fintype ι]
    (v : ι → I → ℤ)
    (hdep : ¬ LinearIndependent ℚ (fun j : ι => (fun i : I => (v j i : ℚ)))) :
    ∃ z : ι → ℤ, (∃ j : ι, z j ≠ 0) ∧ ∀ i : I, ∑ j : ι, z j * v j i = 0 := by
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨q, hq_sum, j₀, hqj₀⟩ := hdep
  let D : ℕ := ∏ j : ι, (q j).den
  have hD_pos : 0 < D := Finset.prod_pos (fun j _ => (q j).pos)
  have hD_ne_Q : ((D : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have h_is_int : ∀ j : ι, ∃ z : ℤ, (q j) * (D : ℚ) = (z : ℚ) := by
    intro j
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : ι => (q j).den) (Finset.mem_univ j)
    refine ⟨(q j).num * (k : ℤ), ?_⟩
    dsimp only [D]
    rw [hk, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast; ring
  choose z hz using h_is_int
  refine ⟨z, ⟨j₀, ?_⟩, ?_⟩
  · intro hzj₀
    have hmul : q j₀ * (D : ℚ) = 0 := by rw [hz j₀, hzj₀, Int.cast_zero]
    exact (mul_ne_zero hqj₀ hD_ne_Q) hmul
  · intro i
    have h_at_i : (∑ j : ι, q j * (v j i : ℚ)) * (D : ℚ) = 0 := by
      have hi := congr_fun hq_sum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [hi, zero_mul]
    rw [Finset.sum_mul] at h_at_i
    have h_eq : ∑ j : ι, ((z j * v j i : ℤ) : ℚ) = 0 := by
      rw [← h_at_i]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      push_cast; rw [← hz j]; ring
    exact_mod_cast h_eq

/-- Dividing out common prime factors from a nontrivial integer linear relation yields a
coprime-to-`p` relation. -/
private lemma exists_not_dvd_int_combo {ι I : Type*} [Fintype ι] {p : ℕ} (hp : 2 ≤ p)
    (v : ι → I → ℤ) (z₀ : ι → ℤ) (hnz₀ : ∃ j : ι, z₀ j ≠ 0)
    (hsum₀ : ∀ i : I, ∑ j : ι, z₀ j * v j i = 0) :
    ∃ z : ι → ℤ, (∃ j : ι, ¬ ((p : ℤ) ∣ z j)) ∧ ∀ i : I, ∑ j : ι, z j * v j i = 0 := by
  classical
  let norm (z : ι → ℤ) : ℕ := ∑ j : ι, (z j).natAbs
  suffices ∀ n : ℕ, ∀ z : ι → ℤ, norm z = n → (∃ j : ι, z j ≠ 0) →
      (∀ i : I, ∑ j : ι, z j * v j i = 0) →
      ∃ z' : ι → ℤ, (∃ j : ι, ¬ ((p : ℤ) ∣ z' j)) ∧ ∀ i : I, ∑ j : ι, z' j * v j i = 0 by
    exact this (norm z₀) z₀ rfl hnz₀ hsum₀
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hn hnz hsum
    by_cases hall : ∀ j : ι, (p : ℤ) ∣ z j
    · choose w hw using hall
      obtain ⟨j₀, hzj₀⟩ := hnz
      have hwj₀ : w j₀ ≠ 0 := by
        intro h0; apply hzj₀; rw [hw j₀, h0, mul_zero]
      have hnorm_lt : norm w < n := by
        rw [← hn]; dsimp only [norm]
        have hle : ∀ j : ι, (w j).natAbs ≤ (z j).natAbs := by
          intro j; rw [hw j, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.le_mul_of_pos_left _ (by omega)
        have hlt_j₀ : (w j₀).natAbs < (z j₀).natAbs := by
          rw [hw j₀, Int.natAbs_mul, Int.natAbs_natCast]
          have hpos : 0 < (w j₀).natAbs := Int.natAbs_pos.mpr hwj₀
          nlinarith
        exact Finset.sum_lt_sum (fun j _ => hle j) ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩
      have hw_sum : ∀ i : I, ∑ j : ι, w j * v j i = 0 := by
        intro i
        have hmul : (p : ℤ) * (∑ j : ι, w j * v j i) = 0 := by
          rw [Finset.mul_sum, ← hsum i]
          refine Finset.sum_congr rfl (fun j _ => by rw [hw j]; ring)
        exact (mul_eq_zero.mp hmul).resolve_left (by omega)
      exact ih (norm w) hnorm_lt w rfl ⟨j₀, hwj₀⟩ hw_sum
    · push Not at hall; exact ⟨z, hall, hsum⟩

/-- Reduction modulo a prime `p` never increases the `mulVecLin` rank of an integer matrix. -/
theorem finrank_range_zmod_le_rat {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (M : Matrix I I ℤ) :
    Module.finrank (ZMod p) (LinearMap.range (M.map (Int.cast : ℤ → ZMod p)).mulVecLin) ≤
      Module.finrank ℚ (LinearMap.range (M.map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  classical
  set Mp : Matrix I I (ZMod p) := M.map (Int.cast : ℤ → ZMod p)
  set MQ : Matrix I I ℚ := M.map (Int.cast : ℤ → ℚ)
  set Wp := LinearMap.range Mp.mulVecLin
  set WQ := LinearMap.range MQ.mulVecLin
  let b := Module.finBasis (ZMod p) Wp
  set r := Module.finrank (ZMod p) Wp
  choose u_bar hu_bar using fun j : Fin r => LinearMap.mem_range.mp (b j).2
  let u_int : Fin r → I → ℤ := fun j i => ((u_bar j i).val : ℤ)
  let v_int : Fin r → I → ℤ := fun j => M.mulVec (u_int j)
  have hv_mod : ∀ (j : Fin r) (i : I), ((v_int j i : ℤ) : ZMod p) = (b j : I → ZMod p) i := by
    intro j i
    have h1 : ((v_int j i : ℤ) : ZMod p) = (Mp.mulVec (u_bar j)) i := by
      dsimp only [v_int, Matrix.mulVec, dotProduct, Mp, u_int]
      push_cast; refine Finset.sum_congr rfl (fun k _ => by simp)
    rw [h1]; exact congr_fun (hu_bar j) i
  have hv_mem : ∀ j : Fin r, (fun i : I => (v_int j i : ℚ)) ∈ WQ := by
    intro j
    refine LinearMap.mem_range.mpr ⟨fun i => (u_int j i : ℚ), ?_⟩
    ext i; dsimp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, MQ, v_int]
    push_cast; rfl
  let wQ : Fin r → WQ := fun j => ⟨fun i => (v_int j i : ℚ), hv_mem j⟩
  have hw_indep : LinearIndependent ℚ wQ := by
    have hval_indep : LinearIndependent ℚ (fun j : Fin r => (wQ j : I → ℚ)) := by
      by_contra hdep
      obtain ⟨z₀, hnz₀, hsum₀⟩ := exists_int_combo_of_not_linearIndependent_rat v_int hdep
      obtain ⟨z, ⟨j₀, hnot_dvd⟩, hsum⟩ :=
        exists_not_dvd_int_combo (Fact.out : p.Prime).two_le v_int z₀ hnz₀ hsum₀
      have hmod_sum : ∑ j : Fin r, (z j : ZMod p) • b j = 0 := by
        apply Subtype.ext; ext i
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
        rw [← Finset.sum_congr rfl (fun j _ => by rw [← hv_mod j i])]
        have hi : ((∑ j : Fin r, z j * v_int j i : ℤ) : ZMod p) = 0 := by
          rw [hsum i, Int.cast_zero]
        push_cast at hi; exact hi
      have hzj₀_zero : (z j₀ : ZMod p) = 0 :=
        Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => (z j : ZMod p)) hmod_sum j₀
      exact hnot_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (z j₀) p).mp hzj₀_zero)
    exact LinearIndependent.of_comp WQ.subtype hval_indep
  simpa [Fintype.card_fin] using hw_indep.fintype_card_le_finrank

private lemma scale_range_mulVecLin {K I : Type*} [Field K] [Fintype I]
    (a : K) (ha : a ≠ 0) (A : Matrix I I K) :
    LinearMap.range (a • A).mulVecLin = LinearMap.range A.mulVecLin := by
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
  exact ⟨fun ⟨u, h⟩ => ⟨a • u, by rw [Matrix.mulVec_smul, h]⟩,
    fun ⟨u, h⟩ => ⟨a⁻¹ • u, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, h]⟩⟩

lemma finrank_range_add_finrank_range_one_sub {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (E : Matrix I I K) (hE : E * E = E) :
    Module.finrank K (LinearMap.range E.mulVecLin) +
      Module.finrank K (LinearMap.range (1 - E).mulVecLin) = Fintype.card I := by
  have hker : LinearMap.ker E.mulVecLin = LinearMap.range (1 - E).mulVecLin := by
    ext v; simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨fun hv => ⟨v, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]⟩,
      fun ⟨u, hu⟩ => by
        rw [← hu, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          hE, sub_self]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker E.mulVecLin
  rwa [hker, Module.finrank_pi] at hrn

lemma idempotent_trace_eq_finrank_range {K I : Type*} [Field K]
    [Fintype I] [DecidableEq I] (E : Matrix I I K) (hE : E * E = E) :
    E.trace = (Module.finrank K (LinearMap.range E.mulVecLin) : K) := by
  have he : IsIdempotentElem (Matrix.toLin' E) := by
    change (Matrix.toLin' E).comp (Matrix.toLin' E) = Matrix.toLin' E
    rw [← Matrix.toLin'_mul, hE]
  have hproj : LinearMap.IsProj (LinearMap.range (Matrix.toLin' E)) (Matrix.toLin' E) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun he x⟩
  rw [← Matrix.trace_toLin'_eq E, LinearMap.IsProj.trace hproj]; rfl

/-- **Rank Sandwich for Integer Quasi-Idempotents (`M^2 = c M`, `p ∤ c`)**:
the `ZMod p`-rank of `M mod p` equals the `ℚ`-rank of `M` over `ℚ`. -/
theorem finrank_range_zmod_eq_rat_of_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (M : Matrix I I ℤ) (c : ℤ)
    (hM : M * M = c • M) (hc : (c : ZMod p) ≠ 0) :
    Module.finrank (ZMod p) (LinearMap.range (M.map (Int.cast : ℤ → ZMod p)).mulVecLin) =
      Module.finrank ℚ (LinearMap.range (M.map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  have hc_ne_zero : c ≠ 0 := by intro h0; subst h0; simp at hc
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne_zero
  let M' : Matrix I I ℤ := c • (1 : Matrix I I ℤ) - M
  have hle1 := finrank_range_zmod_le_rat (p := p) M
  have hle2 := finrank_range_zmod_le_rat (p := p) M'
  set Mp : Matrix I I (ZMod p) := M.map (Int.cast : ℤ → ZMod p)
  set MQ : Matrix I I ℚ := M.map (Int.cast : ℤ → ℚ)
  let Ep : Matrix I I (ZMod p) := (c : ZMod p)⁻¹ • Mp
  let EQ : Matrix I I ℚ := (c : ℚ)⁻¹ • MQ
  have hMp_sq : Mp * Mp = (c : ZMod p) • Mp := by
    ext i j; have hij := congr_fun (congr_fun hM i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Mp, Matrix.map_apply] at hij ⊢
    have hcast := congr_arg (Int.cast : ℤ → ZMod p) hij
    push_cast at hcast; exact hcast
  have hMQ_sq : MQ * MQ = (c : ℚ) • MQ := by
    ext i j; have hij := congr_fun (congr_fun hM i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, MQ, Matrix.map_apply] at hij ⊢
    have hcast := congr_arg (Int.cast : ℤ → ℚ) hij
    push_cast at hcast; exact hcast
  have hEp_idem : Ep * Ep = Ep := by
    dsimp only [Ep]; rw [Matrix.smul_mul, Matrix.mul_smul, hMp_sq, smul_smul, smul_smul]
    rw [show (c : ZMod p)⁻¹ * (c : ZMod p)⁻¹ * (c : ZMod p) = (c : ZMod p)⁻¹ by
      rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]]
  have hEQ_idem : EQ * EQ = EQ := by
    dsimp only [EQ]; rw [Matrix.smul_mul, Matrix.mul_smul, hMQ_sq, smul_smul, smul_smul]
    rw [show (c : ℚ)⁻¹ * (c : ℚ)⁻¹ * (c : ℚ) = (c : ℚ)⁻¹ by
      rw [mul_assoc, inv_mul_cancel₀ hcQ, mul_one]]
  have hM'p_eq : M'.map (Int.cast : ℤ → ZMod p) = (c : ZMod p) • (1 - Ep) := by
    ext i j; dsimp only [M', Ep, Mp]
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one, Int.cast_sub, mul_sub]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · simp only [hij, ↓reduceIte, mul_zero, zero_sub, Int.cast_neg, mul_neg]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hM'Q_eq : M'.map (Int.cast : ℤ → ℚ) = (c : ℚ) • (1 - EQ) := by
    ext i j; dsimp only [M', EQ, MQ]
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one, Int.cast_sub, mul_sub]
      rw [← mul_assoc, mul_inv_cancel₀ hcQ, one_mul]
    · simp only [hij, ↓reduceIte, mul_zero, zero_sub, Int.cast_neg, mul_neg]
      rw [← mul_assoc, mul_inv_cancel₀ hcQ, one_mul]
  have hrp1 := scale_range_mulVecLin (c : ZMod p)⁻¹ (inv_ne_zero hc) Mp
  have hrQ1 := scale_range_mulVecLin (c : ℚ)⁻¹ (inv_ne_zero hcQ) MQ
  have hrp2 : LinearMap.range (M'.map (Int.cast : ℤ → ZMod p)).mulVecLin =
      LinearMap.range (1 - Ep).mulVecLin := by
    rw [hM'p_eq]; exact scale_range_mulVecLin (c : ZMod p) hc (1 - Ep)
  have hrQ2 : LinearMap.range (M'.map (Int.cast : ℤ → ℚ)).mulVecLin =
      LinearMap.range (1 - EQ).mulVecLin := by
    rw [hM'Q_eq]; exact scale_range_mulVecLin (c : ℚ) hcQ (1 - EQ)
  have hsump := finrank_range_add_finrank_range_one_sub Ep hEp_idem
  have hsumQ := finrank_range_add_finrank_range_one_sub EQ hEQ_idem
  rw [hrp1, ← hrp2] at hsump; rw [hrQ1, ← hrQ2] at hsumQ; omega

end ModularRankSandwich

section OrbitCompressionAndBrauerEngine

def permMat (I R : Type*) [DecidableEq I] [Zero R] [One R] (σ : Equiv.Perm I) : Matrix I I R :=
  Matrix.of fun i j => if σ j = i then 1 else 0

@[simp]
lemma permMat_apply {I R : Type*} [DecidableEq I] [Zero R] [One R]
    (σ : Equiv.Perm I) (i j : I) :
    permMat I R σ i j = if σ j = i then 1 else 0 := rfl

lemma permMat_one {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R] :
    permMat I R (1 : Equiv.Perm I) = (1 : Matrix I I R) := by
  ext i j; simp [permMat, Matrix.one_apply, eq_comm]

lemma permMat_mul {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (σ τ : Equiv.Perm I) :
    permMat I R (σ * τ) = permMat I R σ * permMat I R τ := by
  ext i k; simp only [permMat_apply, Matrix.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (τ k)]
  · simp only [↓reduceIte, mul_one]; rfl
  · intro j _ hne; simp [show ¬ (τ k = j) from fun h => hne h.symm]
  · intro habs; exact False.elim (habs (Finset.mem_univ _))

lemma permMat_pow {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (σ : Equiv.Perm I) : ∀ k : ℕ, permMat I R (σ ^ k) = (permMat I R σ) ^ k
  | 0 => by simp [permMat_one]
  | k + 1 => by rw [pow_succ, pow_succ, permMat_mul, permMat_pow σ k]

lemma permMat_mulVec {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (σ : Equiv.Perm I) (v : I → R) (i : I) :
    (permMat I R σ).mulVec v i = v (σ.symm i) := by
  simp only [Matrix.mulVec, dotProduct, permMat_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [Equiv.apply_symm_apply]
  · intro j _ hne; simp [show ¬ (σ j = i) from fun h => hne (by rw [← h, Equiv.symm_apply_apply])]
  · intro habs; exact False.elim (habs (Finset.mem_univ _))

lemma permMat_comm_of_inv {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (σ : Equiv.Perm I) (A : Matrix I I R) (hA : ∀ i j : I, A (σ i) (σ j) = A i j) :
    permMat I R σ * A = A * permMat I R σ := by
  ext i k; simp only [Matrix.mul_apply, permMat_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · have hi : σ (σ.symm i) = i := Equiv.apply_symm_apply σ i
    simp only [hi, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (σ k)]
    · simp only [↓reduceIte, mul_one]
      have h1 := hA (σ.symm i) k; rw [hi] at h1; exact h1.symm
    · intro j _ hne; simp [show ¬ (σ k = j) from fun h => hne h.symm]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  · intro j _ hne; simp [show ¬ (σ j = i) from fun h => hne (by rw [← h, Equiv.symm_apply_apply])]
  · intro habs; exact False.elim (habs (Finset.mem_univ _))

def primeOrbitSetoid {I : Type*} (p : ℕ) (hp : 0 < p) (σ : Equiv.Perm I) (hσp : σ ^ p = 1) :
    Setoid I where
  r x y := ∃ k : ℕ, k < p ∧ (σ ^ k) x = y
  iseqv := by
    refine ⟨fun x => ⟨0, hp, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨k, hk, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨0, hp, rfl⟩
      · refine ⟨p - k, by omega, ?_⟩
        change ((σ ^ (p - k)) * (σ ^ k)) x = x
        rw [← pow_add, Nat.sub_add_cancel (by omega), hσp, Equiv.Perm.coe_one, id_eq]
    · rintro x y z ⟨k₁, _, rfl⟩ ⟨k₂, _, rfl⟩
      refine ⟨(k₂ + k₁) % p, Nat.mod_lt _ hp, ?_⟩
      have hdiv := Nat.div_add_mod (k₂ + k₁) p
      have hpow : σ ^ (k₂ + k₁) = σ ^ ((k₂ + k₁) % p) := by
        conv_lhs => rw [← hdiv]
        rw [pow_add, pow_mul, hσp, one_pow, one_mul]
      change ((σ ^ ((k₂ + k₁) % p)) x) = ((σ ^ k₂) * (σ ^ k₁)) x
      rw [← pow_add, hpow]

instance primeOrbitSetoid_decidable {I : Type*} [DecidableEq I]
    (p : ℕ) (hp : 0 < p) (σ : Equiv.Perm I) (hσp : σ ^ p = 1) :
    DecidableRel (primeOrbitSetoid p hp σ hσp).r := by
  intro x y
  change Decidable (∃ k : ℕ, k < p ∧ (σ ^ k) x = y)
  exact decidable_of_iff' (∃ k ∈ Finset.range p, (σ ^ k) x = y) (by simp)

lemma matrix_inv_pow {I R : Type*} (σ : Equiv.Perm I) (M : Matrix I I R)
    (hM : ∀ i j : I, M (σ i) (σ j) = M i j) :
    ∀ (k : ℕ) (i j : I), M ((σ ^ k) i) ((σ ^ k) j) = M i j
  | 0, _, _ => rfl
  | k + 1, i, j => by
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply, hM]
    exact matrix_inv_pow σ M hM k i j

def sigmaInvSubmodule (K I : Type*) [Semiring K] (σ : Equiv.Perm I) : Submodule K (I → K) where
  carrier := {v | ∀ x : I, v (σ x) = v x}
  add_mem' ha hb x := by simp [ha x, hb x]
  zero_mem' _ := rfl
  smul_mem' c _ hv x := by simp [hv x]

lemma inv_pow_apply {I K : Type*} (σ : Equiv.Perm I) {v : I → K}
    (hv : ∀ x : I, v (σ x) = v x) :
    ∀ (k : ℕ) (x : I), v ((σ ^ k) x) = v x
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, hv]
    exact inv_pow_apply σ hv k x

noncomputable def orbitCompressedMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) (hp : 0 < p) (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    (N : Matrix I I ℤ) :
    Matrix (Quotient (primeOrbitSetoid p hp σ hσp)) (Quotient (primeOrbitSetoid p hp σ hσp)) ℤ :=
  Matrix.of fun Ω₁ Ω₂ =>
    ∑ y ∈ Finset.univ.filter (fun y : I =>
      @Quotient.mk _ (primeOrbitSetoid p hp σ hσp) y = Ω₂), N (Quotient.out Ω₁) y

lemma orbitCompressedMatrix_mk {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) (hp : 0 < p) (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    (N : Matrix I I ℤ) (hN : ∀ i j : I, N (σ i) (σ j) = N i j)
    (x : I) (Ω₂ : Quotient (primeOrbitSetoid p hp σ hσp)) :
    orbitCompressedMatrix p hp σ hσp N (@Quotient.mk _ (primeOrbitSetoid p hp σ hσp) x) Ω₂ =
      ∑ y ∈ Finset.univ.filter (fun y : I =>
        @Quotient.mk _ (primeOrbitSetoid p hp σ hσp) y = Ω₂), N x y := by
  dsimp only [orbitCompressedMatrix, Matrix.of_apply]
  set s := primeOrbitSetoid p hp σ hσp
  set x₀ : I := Quotient.out (@Quotient.mk _ s x)
  obtain ⟨k, hk, hxk⟩ := @Quotient.exact _ s _ _ (Quotient.out_eq (@Quotient.mk _ s x))
  refine Finset.sum_bij (fun y _ => (σ ^ k) y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← hy]; apply @Quotient.sound _ s
    exact ⟨(p - k) % p, Nat.mod_lt _ hp, by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [Nat.mod_eq_of_lt (by omega)]
        change ((σ ^ (p - k)) * (σ ^ k)) y = y
        rw [← pow_add, Nat.sub_add_cancel hk.le, hσp]; rfl⟩
  · intro y₁ _ y₂ _ heq; exact (σ ^ k).injective heq
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨(σ ^ k).symm z, ?_, Equiv.apply_symm_apply _ z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hz]; apply @Quotient.sound _ s
    exact ⟨k, hk, Equiv.apply_symm_apply (σ ^ k) z⟩
  · intro y _; rw [← hxk]; exact (matrix_inv_pow σ N hN k x₀ y).symm

lemma orbitCompressedMatrix_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) (hp : 0 < p) (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    (N : Matrix I I ℤ) (c : ℤ) (hN_sq : N * N = c • N)
    (hN : ∀ i j : I, N (σ i) (σ j) = N i j) :
    orbitCompressedMatrix p hp σ hσp N * orbitCompressedMatrix p hp σ hσp N =
      c • orbitCompressedMatrix p hp σ hσp N := by
  set s := primeOrbitSetoid p hp σ hσp
  set NO := orbitCompressedMatrix p hp σ hσp N
  ext Ω₁ Ω₃; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  set x := Quotient.out Ω₁
  have h1 : (∑ Ω₂ : Quotient s, NO Ω₁ Ω₂ * NO Ω₂ Ω₃) =
      ∑ Ω₂ : Quotient s,
        ∑ z ∈ Finset.univ.filter (fun z : I => @Quotient.mk _ s z = Ω₂),
          N x z * (∑ y ∈ Finset.univ.filter (fun y : I => @Quotient.mk _ s y = Ω₃), N z y) := by
    refine Finset.sum_congr rfl (fun Ω₂ _ => ?_)
    have hNO1 : NO Ω₁ Ω₂ =
        ∑ z ∈ Finset.univ.filter (fun z : I => @Quotient.mk _ s z = Ω₂), N x z := rfl
    rw [hNO1, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hNOz : NO (@Quotient.mk _ s z) Ω₃ =
        ∑ y ∈ Finset.univ.filter (fun y : I => @Quotient.mk _ s y = Ω₃), N z y :=
      orbitCompressedMatrix_mk p hp σ hσp N hN z Ω₃
    rw [← hz, hNOz]
  rw [h1]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := fun z : I => @Quotient.mk _ s z)
    (f := fun z : I =>
      N x z * (∑ y ∈ Finset.univ.filter (fun y : I => @Quotient.mk _ s y = Ω₃), N z y))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [hfib]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  change (∑ y ∈ Finset.univ.filter (fun y : I => @Quotient.mk _ s y = Ω₃),
      ∑ z : I, N x z * N z y) =
    c * ∑ y ∈ Finset.univ.filter (fun y : I => @Quotient.mk _ s y = Ω₃), N x y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hxy := congr_fun (congr_fun hN_sq x) y
  simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hxy

lemma finrank_range_orbitCompressed_eq_inv {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (p : ℕ) (hp2 : 2 ≤ p) (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    (N : Matrix I I ℤ) (c : ℤ) (hN_sq : N * N = c • N)
    (hN : ∀ i j : I, N (σ i) (σ j) = N i j) (hcK : (c : K) ≠ 0) :
    Module.finrank K
      (LinearMap.range ((orbitCompressedMatrix p (by omega) σ hσp N).map (Int.cast : ℤ → K)).mulVecLin) =
    Module.finrank K
      ↥(LinearMap.range (N.map (Int.cast : ℤ → K)).mulVecLin ⊓ sigmaInvSubmodule K I σ) := by
  have hp : 0 < p := by omega
  set s := primeOrbitSetoid p hp σ hσp
  set NO := orbitCompressedMatrix p hp σ hσp N
  set NK : Matrix I I K := N.map (Int.cast : ℤ → K)
  set NOK : Matrix (Quotient s) (Quotient s) K := NO.map (Int.cast : ℤ → K)
  let liftVec : (Quotient s → K) →ₗ[K] (I → K) :=
    { toFun := fun f x => f (@Quotient.mk _ s x), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have hlift_inj : Function.Injective liftVec := fun f₁ f₂ heq => by
    ext Ω; exact Quotient.inductionOn Ω (fun x => congr_fun heq x)
  have hlift_mulVec : ∀ f : Quotient s → K,
      liftVec (NOK.mulVec f) = NK.mulVec (liftVec f) := by
    intro f; ext x
    change (NOK.mulVec f) (@Quotient.mk _ s x) = (NK.mulVec (liftVec f)) x
    simp only [Matrix.mulVec, dotProduct, NOK, NK, Matrix.map_apply]
    have hsum1 : (∑ Ω₂ : Quotient s, (NO (@Quotient.mk _ s x) Ω₂ : K) * f Ω₂) =
        ∑ Ω₂ : Quotient s,
          ∑ y ∈ Finset.univ.filter (fun y : I => @Quotient.mk _ s y = Ω₂),
            (N x y : K) * f (@Quotient.mk _ s y) := by
      refine Finset.sum_congr rfl (fun Ω₂ _ => ?_)
      have hNOx : NO (@Quotient.mk _ s x) Ω₂ =
          ∑ y ∈ Finset.univ.filter (fun y : I => @Quotient.mk _ s y = Ω₂), N x y :=
        orbitCompressedMatrix_mk p hp σ hσp N hN x Ω₂
      rw [hNOx, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; rw [hy]
    rw [hsum1]
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun y : I => @Quotient.mk _ s y)
      (f := fun y : I => (N x y : K) * f (@Quotient.mk _ s y))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hmk_sigma : ∀ x : I, @Quotient.mk _ s (σ x) = @Quotient.mk _ s x := fun x => by
    symm; apply @Quotient.sound _ s; exact ⟨1, hp2, by simp⟩
  let phi : LinearMap.range NOK.mulVecLin →ₗ[K]
      ↥(LinearMap.range NK.mulVecLin ⊓ sigmaInvSubmodule K I σ) :=
    { toFun := fun w => ⟨liftVec w.1, ⟨by
          obtain ⟨f, hf⟩ := LinearMap.mem_range.mp w.2
          refine LinearMap.mem_range.mpr ⟨liftVec f, ?_⟩
          change NK.mulVec (liftVec f) = liftVec w.1; rw [← hlift_mulVec f, ← hf]; rfl,
        fun x => by change w.1 (@Quotient.mk _ s (σ x)) = w.1 (@Quotient.mk _ s x); rw [hmk_sigma x]⟩⟩
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  have hphi_bij : Function.Bijective phi := by
    refine ⟨fun w₁ w₂ heq => Subtype.ext (hlift_inj (congr_arg Subtype.val heq)), ?_⟩
    rintro ⟨v, hv_range, hv_inv⟩
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv_range
    have hNK_sq : NK * NK = (c : K) • NK := by
      ext i j; have hij := congr_fun (congr_fun hN_sq i) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, NK, Matrix.map_apply] at hij ⊢
      have hcast := congr_arg (Int.cast : ℤ → K) hij; push_cast at hcast; exact hcast
    have hNK_fix : NK.mulVec (NK.mulVecLin u) = (c : K) • (NK.mulVecLin u) := by
      change NK.mulVec (NK.mulVec u) = (c : K) • (NK.mulVec u)
      rw [Matrix.mulVec_mulVec, hNK_sq, Matrix.smul_mulVec]
    let f₀ : Quotient s → K := fun Ω => (NK.mulVecLin u) (Quotient.out Ω)
    have hlift_f₀ : liftVec f₀ = NK.mulVecLin u := by
      ext x; change (NK.mulVecLin u) (Quotient.out (@Quotient.mk _ s x)) = (NK.mulVecLin u) x
      obtain ⟨k, _, hxk⟩ := @Quotient.exact _ s _ _ (Quotient.out_eq (@Quotient.mk _ s x))
      have hpow := inv_pow_apply σ hv_inv k (Quotient.out (@Quotient.mk _ s x))
      rw [hxk] at hpow; exact hpow.symm
    let g₀ : Quotient s → K := (c : K)⁻¹ • f₀
    refine ⟨⟨NOK.mulVecLin g₀, LinearMap.mem_range_self _ g₀⟩, ?_⟩
    apply Subtype.ext; change liftVec (NOK.mulVec g₀) = NK.mulVecLin u
    rw [hlift_mulVec g₀, show liftVec g₀ = (c : K)⁻¹ • (NK.mulVecLin u) by
      dsimp only [g₀]; rw [map_smul, hlift_f₀]]
    rw [Matrix.mulVec_smul, hNK_fix, smul_smul, inv_mul_cancel₀ hcK, one_smul]
  exact (LinearEquiv.ofBijective phi hphi_bij).finrank_eq

lemma rat_prime_inv_finrank_formula {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    (N : Matrix I I ℤ) (c : ℤ) (hN_sq : N * N = c • N)
    (hN : ∀ i j : I, N (σ i) (σ j) = N i j) (hc0 : c ≠ 0) :
    (p : ℚ) * (c : ℚ) *
        (Module.finrank ℚ ↥(LinearMap.range (N.map (Int.cast : ℤ → ℚ)).mulVecLin ⊓
          sigmaInvSubmodule ℚ I σ) : ℚ) =
      (c : ℚ) * (Module.finrank ℚ (LinearMap.range (N.map (Int.cast : ℤ → ℚ)).mulVecLin) : ℚ) +
        ((p - 1 : ℕ) : ℚ) * (permMat I ℚ σ * N.map (Int.cast : ℤ → ℚ)).trace := by
  set NQ : Matrix I I ℚ := N.map (Int.cast : ℤ → ℚ)
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  set PQ : Matrix I I ℚ := permMat I ℚ σ
  have hPQ_p : PQ ^ p = 1 := by rw [← permMat_pow, hσp, permMat_one]
  have hNQ_inv : ∀ i j : I, NQ (σ i) (σ j) = NQ i j := fun i j => by simp [NQ, hN i j]
  have hPQ_comm_NQ : PQ * NQ = NQ * PQ := permMat_comm_of_inv σ NQ hNQ_inv
  have hNQ_sq : NQ * NQ = (c : ℚ) • NQ := by
    ext i j; have hij := congr_fun (congr_fun hN_sq i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, NQ, Matrix.map_apply] at hij ⊢
    have hcast := congr_arg (Int.cast : ℤ → ℚ) hij; push_cast at hcast; exact hcast
  set EQ : Matrix I I ℚ := (c : ℚ)⁻¹ • NQ with hEQ_def
  have hEQ_idem : EQ * EQ = EQ := by
    rw [hEQ_def, Matrix.smul_mul, Matrix.mul_smul, hNQ_sq, smul_smul, smul_smul]
    rw [show (c : ℚ)⁻¹ * (c : ℚ)⁻¹ * (c : ℚ) = (c : ℚ)⁻¹ by
      rw [mul_assoc, inv_mul_cancel₀ hcQ, mul_one]]
  have hPQ_comm_EQ : PQ * EQ = EQ * PQ := by
    rw [hEQ_def, Matrix.mul_smul, Matrix.smul_mul, hPQ_comm_NQ]
  have hPQpow_comm_EQ : ∀ k : ℕ, PQ ^ k * EQ = EQ * PQ ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, hPQ_comm_EQ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  let S_mat : Matrix I I ℚ := ∑ k ∈ Finset.range p, PQ ^ k
  have hPQ_mul_S : PQ * S_mat = S_mat := by
    dsimp only [S_mat]; rw [Matrix.mul_sum]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
    have h1 : (∑ k ∈ Finset.range (m + 1), PQ * PQ ^ k) =
        (∑ k ∈ Finset.range m, PQ ^ (k + 1)) + PQ ^ (m + 1) := by
      rw [Finset.sum_range_succ]; congr 1
      · exact Finset.sum_congr rfl (fun _ _ => (pow_succ' PQ _).symm)
      · rw [← pow_succ']
    rw [h1, hPQ_p, Finset.sum_range_succ']; simp [add_comm]
  have hPQpow_mul_S : ∀ r : ℕ, PQ ^ r * S_mat = S_mat := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Matrix.mul_assoc, ih, hPQ_mul_S]
  let PiQ : Matrix I I ℚ := (p : ℚ)⁻¹ • S_mat
  have hPiQ_idem : PiQ * PiQ = PiQ := by
    dsimp only [PiQ]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hSS : S_mat * S_mat = (p : ℚ) • S_mat := by
      calc S_mat * S_mat = ∑ r ∈ Finset.range p, PQ ^ r * S_mat := by
            dsimp only [S_mat]; rw [Matrix.sum_mul]
        _ = ∑ _r ∈ Finset.range p, S_mat := Finset.sum_congr rfl (fun r _ => hPQpow_mul_S r)
        _ = (p : ℚ) • S_mat := by
            rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [hSS, smul_smul, show (p : ℚ)⁻¹ * (p : ℚ)⁻¹ * (p : ℚ) = (p : ℚ)⁻¹ by
      rw [mul_assoc, inv_mul_cancel₀ hpQ, mul_one]]
  have hS_comm_EQ : S_mat * EQ = EQ * S_mat := by
    dsimp only [S_mat]; rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => hPQpow_comm_EQ k)
  have hPiQ_comm_EQ : PiQ * EQ = EQ * PiQ :=
    calc PiQ * EQ = ((p : ℚ)⁻¹ • S_mat) * EQ := rfl
      _ = (p : ℚ)⁻¹ • (S_mat * EQ) := Matrix.smul_mul _ _ _
      _ = (p : ℚ)⁻¹ • (EQ * S_mat) := by rw [hS_comm_EQ]
      _ = EQ * ((p : ℚ)⁻¹ • S_mat) := (Matrix.mul_smul _ _ _).symm
  have hPiE_idem : (PiQ * EQ) * (PiQ * EQ) = PiQ * EQ := by
    calc (PiQ * EQ) * (PiQ * EQ) = PiQ * (EQ * PiQ) * EQ := by simp only [Matrix.mul_assoc]
      _ = PiQ * (PiQ * EQ) * EQ := by rw [← hPiQ_comm_EQ]
      _ = (PiQ * PiQ) * (EQ * EQ) := by simp only [Matrix.mul_assoc]
      _ = PiQ * EQ := by rw [hPiQ_idem, hEQ_idem]
  have hrange_PiE : LinearMap.range (PiQ * EQ).mulVecLin =
      LinearMap.range NQ.mulVecLin ⊓ sigmaInvSubmodule ℚ I σ := by
    have hrEQ : LinearMap.range EQ.mulVecLin = LinearMap.range NQ.mulVecLin :=
      hEQ_def ▸ scale_range_mulVecLin (c : ℚ)⁻¹ (inv_ne_zero hcQ) NQ
    rw [← hrEQ]; ext v
    simp only [Submodule.mem_inf, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨⟨PiQ.mulVec u, by rw [Matrix.mulVec_mulVec, ← hPiQ_comm_EQ, ← Matrix.mulVec_mulVec]⟩, ?_⟩
      intro x
      have hfix : PQ.mulVec ((PiQ * EQ).mulVec u) = (PiQ * EQ).mulVec u := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          show PQ * PiQ = PiQ by dsimp only [PiQ]; rw [Matrix.mul_smul, hPQ_mul_S]]
      have hx := congr_fun hfix (σ x)
      rw [permMat_mulVec, Equiv.symm_apply_apply] at hx; exact hx.symm
    · rintro ⟨⟨u, rfl⟩, hv_inv⟩
      refine ⟨EQ.mulVec u, ?_⟩
      have hEQ_fix : EQ.mulVec (EQ.mulVec u) = EQ.mulVec u := by rw [Matrix.mulVec_mulVec, hEQ_idem]
      have hPQ_fix_v : ∀ k : ℕ, (PQ ^ k).mulVec (EQ.mulVec u) = EQ.mulVec u := fun k => by
        rw [← permMat_pow]; ext x; rw [permMat_mulVec]
        have h1 := inv_pow_apply σ hv_inv k ((σ ^ k).symm x)
        rw [Equiv.apply_symm_apply] at h1; exact h1.symm
      rw [← Matrix.mulVec_mulVec, hEQ_fix]; dsimp only [PiQ, S_mat]; rw [Matrix.smul_mulVec]
      have hsum_v : (∑ k ∈ Finset.range p, PQ ^ k).mulVec (EQ.mulVec u) =
          (p : ℚ) • (EQ.mulVec u) := by
        ext x
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have h2 : (∑ k ∈ Finset.range p, ((PQ ^ k).mulVec (EQ.mulVec u)) x) =
            (p : ℚ) * (EQ.mulVec u) x := by
          simp_rw [hPQ_fix_v]; simp
        exact h2
      rw [hsum_v, smul_smul, inv_mul_cancel₀ hpQ, one_smul]
  have htr_PiE := idempotent_trace_eq_finrank_range (PiQ * EQ) hPiE_idem
  rw [hrange_PiE] at htr_PiE
  have htr_EQ := idempotent_trace_eq_finrank_range EQ hEQ_idem
  rw [show LinearMap.range EQ.mulVecLin = LinearMap.range NQ.mulVecLin from
    hEQ_def ▸ scale_range_mulVecLin (c : ℚ)⁻¹ (inv_ne_zero hcQ) NQ] at htr_EQ
  have htr_pow : ∀ k : ℕ, 1 ≤ k → k < p → (PQ ^ k * EQ).trace = (PQ * EQ).trace := by
    intro k hk1 hkp
    have hcop : Nat.Coprime k p :=
      (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm
    let U : Matrix I I ℚ := PQ * EQ + (1 - EQ)
    have hE1 : EQ * (1 - EQ) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hEQ_idem, sub_self]
    have h1E : (1 - EQ) * EQ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hEQ_idem, sub_self]
    have h1E_idem : (1 - EQ) * (1 - EQ) = 1 - EQ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEQ_idem]; abel
    have hU_pow : ∀ r : ℕ, 0 < r → U ^ r = PQ ^ r * EQ + (1 - EQ) := by
      intro r hr; obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      induction r' with
      | zero => simp [U]
      | succ r' ih =>
        rw [pow_succ, ih (Nat.succ_pos r')]; dsimp only [U]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        have ht1 : (PQ ^ (r' + 1) * EQ) * (PQ * EQ) = PQ ^ (r' + 1 + 1) * EQ := by
          calc (PQ ^ (r' + 1) * EQ) * (PQ * EQ)
              = PQ ^ (r' + 1) * (EQ * PQ) * EQ := by simp only [Matrix.mul_assoc]
            _ = PQ ^ (r' + 1) * (PQ * EQ) * EQ := by rw [← hPQ_comm_EQ]
            _ = (PQ ^ (r' + 1) * PQ) * (EQ * EQ) := by simp only [Matrix.mul_assoc]
            _ = PQ ^ (r' + 1 + 1) * EQ := by rw [← pow_succ, hEQ_idem]
        rw [ht1, show (PQ ^ (r' + 1) * EQ) * (1 - EQ) = 0 by
          rw [Matrix.mul_assoc, hE1, Matrix.mul_zero],
          show (1 - EQ) * (PQ * EQ) = 0 by rw [hPQ_comm_EQ, ← Matrix.mul_assoc, h1E, Matrix.zero_mul],
          h1E_idem, add_zero, zero_add]
    have hUp : U ^ p = 1 := by rw [hU_pow p hp_pos, hPQ_p, Matrix.one_mul, add_sub_cancel]
    have htrU := trace_pow_coprime_of_pow_eq_one U hp_pos hUp hcop
    rw [hU_pow k hk1] at htrU; dsimp only [U] at htrU
    rw [Matrix.trace_add, Matrix.trace_add] at htrU; linarith
  have htr_expand :
      (p : ℚ) * (PiQ * EQ).trace = EQ.trace + ((p - 1 : ℕ) : ℚ) * (PQ * EQ).trace := by
    dsimp only [PiQ, S_mat]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpQ,
      one_mul, Matrix.sum_mul, Matrix.trace_sum]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
    rw [Finset.sum_range_succ']; simp only [pow_zero, Matrix.one_mul]; rw [add_comm]; congr 1
    calc (∑ k ∈ Finset.range m, (PQ ^ (k + 1) * EQ).trace)
        = ∑ _k ∈ Finset.range m, (PQ * EQ).trace :=
          Finset.sum_congr rfl (fun k hk =>
            htr_pow (k + 1) (by omega) (by rw [Finset.mem_range] at hk; omega))
      _ = (m : ℚ) * (PQ * EQ).trace := by simp
  have hPQ_EQ_tr : (c : ℚ) * (PQ * EQ).trace = (PQ * NQ).trace := by
    rw [hEQ_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcQ, one_mul]
  rw [htr_PiE, htr_EQ] at htr_expand
  calc (p : ℚ) * (c : ℚ) *
        (Module.finrank ℚ ↥(LinearMap.range NQ.mulVecLin ⊓ sigmaInvSubmodule ℚ I σ) : ℚ)
      = (c : ℚ) * ((p : ℚ) *
          (Module.finrank ℚ ↥(LinearMap.range NQ.mulVecLin ⊓ sigmaInvSubmodule ℚ I σ) : ℚ)) := by ring
    _ = (c : ℚ) * ((Module.finrank ℚ (LinearMap.range NQ.mulVecLin) : ℚ) +
          ((p - 1 : ℕ) : ℚ) * (PQ * EQ).trace) := by rw [htr_expand]
    _ = (c : ℚ) * (Module.finrank ℚ (LinearMap.range NQ.mulVecLin) : ℚ) +
          ((p - 1 : ℕ) : ℚ) * ((c : ℚ) * (PQ * EQ).trace) := by ring
    _ = (c : ℚ) * (Module.finrank ℚ (LinearMap.range NQ.mulVecLin) : ℚ) +
          ((p - 1 : ℕ) : ℚ) * (PQ * NQ).trace := by rw [hPQ_EQ_tr]

private lemma nilpotent_finrank_eq_sum_range_inf_ker {K U : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    (f : U →ₗ[K] U) (p : ℕ) (hfp : f ^ p = 0) :
    Module.finrank K U =
      ∑ m ∈ Finset.range p, Module.finrank K ↥(LinearMap.range (f ^ m) ⊓ LinearMap.ker f) := by
  have hstep : ∀ m : ℕ,
      Module.finrank K ↥(LinearMap.range (f ^ m)) =
        Module.finrank K ↥(LinearMap.range (f ^ (m + 1))) +
          Module.finrank K ↥(LinearMap.range (f ^ m) ⊓ LinearMap.ker f) := by
    intro m
    let g : ↥(LinearMap.range (f ^ m)) →ₗ[K] ↥(LinearMap.range (f ^ (m + 1))) :=
      { toFun := fun y => ⟨f y.1, by
          obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
          exact LinearMap.mem_range.mpr ⟨x, by rw [pow_succ', Module.End.mul_apply, hx]⟩⟩
        map_add' := fun _ _ => by ext; exact map_add f _ _
        map_smul' := fun _ _ => by ext; exact map_smul f _ _ }
    have hg_surj : Function.Surjective g := by
      rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hz
      refine ⟨⟨(f ^ m) x, LinearMap.mem_range_self _ x⟩, ?_⟩
      ext; change f ((f ^ m) x) = (f ^ (m + 1)) x; rw [pow_succ', Module.End.mul_apply]
    have hrange_g : Module.finrank K (LinearMap.range g) =
        Module.finrank K ↥(LinearMap.range (f ^ (m + 1))) := by
      rw [LinearMap.range_eq_top.mpr hg_surj]; exact finrank_top K _
    let e_ker_map : LinearMap.ker g →ₗ[K] ↥(LinearMap.range (f ^ m) ⊓ LinearMap.ker f) :=
      { toFun := fun w => ⟨w.1.1, ⟨w.1.2, LinearMap.mem_ker.mpr
          (Subtype.ext_iff.mp (LinearMap.mem_ker.mp w.2))⟩⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let e_ker := LinearEquiv.ofBijective e_ker_map
      ⟨fun w₁ w₂ heq => by
          apply Subtype.ext; apply Subtype.ext; exact congr_arg (fun z => z.1) heq,
       fun ⟨v, hv_r, hv_k⟩ => ⟨⟨⟨v, hv_r⟩, LinearMap.mem_ker.mpr
          (Subtype.ext (LinearMap.mem_ker.mp hv_k))⟩, rfl⟩⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange_g, e_ker.finrank_eq] at hrn; exact hrn.symm
  have htel : ∀ n : ℕ, Module.finrank K ↥(LinearMap.range (f ^ 0)) =
      Module.finrank K ↥(LinearMap.range (f ^ n)) +
        ∑ m ∈ Finset.range n, Module.finrank K ↥(LinearMap.range (f ^ m) ⊓ LinearMap.ker f) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, hstep n]; omega
  have hp_eq := htel p
  rw [show LinearMap.range (f ^ 0) = ⊤ by rw [pow_zero]; exact LinearMap.range_id, finrank_top,
    show LinearMap.range (f ^ p) = ⊥ by rw [hfp]; exact LinearMap.range_zero, finrank_bot,
    zero_add] at hp_eq
  exact hp_eq

private lemma idempotent_preserve_finrank_split {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (e : V →ₗ[K] V) (he : e * e = e) (S : Submodule K V) (hS : ∀ s ∈ S, e s ∈ S) :
    Module.finrank K S =
      Module.finrank K ↥(LinearMap.range e ⊓ S) +
        Module.finrank K ↥(LinearMap.range (1 - e) ⊓ S) := by
  let eS : S →ₗ[K] S :=
    { toFun := fun s => ⟨e s.1, hS s.1 s.2⟩
      map_add' := fun _ _ => by ext; exact map_add e _ _
      map_smul' := fun _ _ => by ext; exact map_smul e _ _ }
  have hrn := LinearMap.finrank_range_add_finrank_ker eS
  let iso_range_map : LinearMap.range eS →ₗ[K] ↥(LinearMap.range e ⊓ S) :=
    { toFun := fun w => ⟨w.1.1, ⟨by
        obtain ⟨s, hs⟩ := LinearMap.mem_range.mp w.2
        exact LinearMap.mem_range.mpr ⟨s.1, congr_arg Subtype.val hs⟩, w.1.2⟩⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let iso_range := LinearEquiv.ofBijective iso_range_map
    ⟨fun w₁ w₂ heq => by apply Subtype.ext; apply Subtype.ext; exact congr_arg (fun z => z.1) heq,
     fun ⟨v, hv_r, hv_s⟩ => by
        obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv_r
        refine ⟨⟨⟨e u, hv_s⟩, LinearMap.mem_range.mpr ⟨⟨e u, hv_s⟩, ?_⟩⟩, rfl⟩
        apply Subtype.ext; exact LinearMap.congr_fun he u⟩
  let iso_ker_map : LinearMap.ker eS →ₗ[K] ↥(LinearMap.range (1 - e) ⊓ S) :=
    { toFun := fun w => ⟨w.1.1, ⟨by
        have he0 : e w.1.1 = 0 := congr_arg Subtype.val (LinearMap.mem_ker.mp w.2)
        exact LinearMap.mem_range.mpr ⟨w.1.1, by simp [LinearMap.sub_apply, he0]⟩, w.1.2⟩⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let iso_ker := LinearEquiv.ofBijective iso_ker_map
    ⟨fun w₁ w₂ heq => by apply Subtype.ext; apply Subtype.ext; exact congr_arg (fun z => z.1) heq,
     fun ⟨v, hv_r, hv_s⟩ => by
        obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv_r
        have he0 : e ((1 - e) u) = 0 := by
          simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
          rw [← Module.End.mul_apply, he, sub_self]
        exact ⟨⟨⟨(1 - e) u, hv_s⟩, LinearMap.mem_ker.mpr (Subtype.ext he0)⟩, rfl⟩⟩
  rw [iso_range.finrank_eq, iso_ker.finrank_eq] at hrn; exact hrn.symm

private lemma zmod_sub_one_pow_pred_eq_sum {U : Type*} [AddCommGroup U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U]
    (T : U →ₗ[ZMod p] U) (hTp : T ^ p = 1) :
    (T - 1) ^ p = 0 ∧ (T - 1) ^ (p - 1) = ∑ r ∈ Finset.range p, T ^ r := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hpoly_p : ((Polynomial.X - 1 : Polynomial (ZMod p)) ^ p) = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  have hgeom := geom_sum_mul (Polynomial.X : Polynomial (ZMod p)) p
  have hsplit : ((Polynomial.X - 1 : Polynomial (ZMod p)) ^ p) =
      (Polynomial.X - 1) ^ (p - 1) * (Polynomial.X - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hp1]
  have hne : (Polynomial.X - 1 : Polynomial (ZMod p)) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p)
  have hpoly_pred : (Polynomial.X - 1 : Polynomial (ZMod p)) ^ (p - 1) =
      ∑ r ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ r :=
    mul_right_cancel₀ hne (by rw [← hsplit, hpoly_p, hgeom])
  have haeval_p := congr_arg (Polynomial.aeval T) hpoly_p
  simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, hTp, sub_self] at haeval_p
  have haeval_pred := congr_arg (Polynomial.aeval T) hpoly_pred
  simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, map_sum] at haeval_pred
  exact ⟨haeval_p, haeval_pred⟩

lemma prime_nonfixed_orbit_bij {I : Type*} [DecidableEq I]
    {p : ℕ} (hp_prime : p.Prime) (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    {x : I} (hx : σ x ≠ x) :
    Function.Injective (fun r : Fin p => (σ ^ (r : ℕ)) x) := by
  intro r₁ r₂ heq; by_contra hne
  wlog hlt : (r₁ : ℕ) < (r₂ : ℕ) generalizing r₁ r₂
  · exact this heq.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm)))
  set d : ℕ := (r₂ : ℕ) - (r₁ : ℕ)
  have hd_pos : 0 < d := by omega
  have hd_lt : d < p := by have := r₂.2; omega
  have hd_fix : (σ ^ d) x = x := by
    apply (σ ^ (r₁ : ℕ)).injective
    change ((σ ^ (r₁ : ℕ)) * (σ ^ d)) x = (σ ^ (r₁ : ℕ)) x
    rw [← pow_add, show (r₁ : ℕ) + d = (r₂ : ℕ) by omega]; exact heq.symm
  have : Fact p.Prime := ⟨hp_prime⟩
  have hd_zmod : ((d : ZMod p)) ≠ 0 := fun h0 =>
    Nat.not_dvd_of_pos_of_lt hd_pos hd_lt ((ZMod.natCast_eq_zero_iff d p).mp h0)
  let a : ℕ := ((d : ZMod p)⁻¹).val
  have hda_mod : (d * a) % p = 1 := by
    have h1 : (((d * a : ℕ) : ZMod p)) = 1 := by
      push_cast; dsimp only [a]; rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hd_zmod]
    have hval := congr_arg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one p] at hval
  have hpow_da : (σ ^ (d * a)) x = x := by
    rw [pow_mul]; clear * - hd_fix
    induction a with
    | zero => rfl
    | succ a ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hd_fix]
  have hdiv := Nat.div_add_mod (d * a) p
  have hpow_eq : σ ^ (d * a) = σ := by
    conv_lhs => rw [← hdiv]
    rw [pow_add, pow_mul, hσp, one_pow, one_mul, hda_mod, pow_one]
  rw [hpow_eq] at hpow_da; exact hx hpow_da

def fixedSubmatrix {I R : Type*} (σ : Equiv.Perm I) (M : Matrix I I R) :
    Matrix {x : I // σ x = x} {x : I // σ x = x} R :=
  M.submatrix Subtype.val Subtype.val

theorem zmod_prime_inv_finrank_formula {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    (N : Matrix I I ℤ) (c : ℤ) (hN_sq : N * N = c • N)
    (hN : ∀ i j : I, N (σ i) (σ j) = N i j) (hc : (c : ZMod p) ≠ 0) :
    p * Module.finrank (ZMod p)
        ↥(LinearMap.range (N.map (Int.cast : ℤ → ZMod p)).mulVecLin ⊓
          sigmaInvSubmodule (ZMod p) I σ) =
      Module.finrank (ZMod p) (LinearMap.range (N.map (Int.cast : ℤ → ZMod p)).mulVecLin) +
        (p - 1) * Module.finrank (ZMod p)
          (LinearMap.range (fixedSubmatrix σ (N.map (Int.cast : ℤ → ZMod p))).mulVecLin) := by
  set Np : Matrix I I (ZMod p) := N.map (Int.cast : ℤ → ZMod p)
  let F := {x : I // σ x = x}
  set Np_F : Matrix F F (ZMod p) := fixedSubmatrix σ Np
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : 0 < p := hp_prime.pos
  let k := ZMod p
  have hNp_sq : Np * Np = (c : k) • Np := by
    ext i j; have hij := congr_fun (congr_fun hN_sq i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Np, Matrix.map_apply] at hij ⊢
    have hcast := congr_arg (Int.cast : ℤ → ZMod p) hij; push_cast at hcast; exact hcast
  let Ep : Matrix I I k := (c : k)⁻¹ • Np
  have hEp_idem : Ep * Ep = Ep := by
    dsimp only [Ep]; rw [Matrix.smul_mul, Matrix.mul_smul, hNp_sq, smul_smul, smul_smul]
    rw [show (c : k)⁻¹ * (c : k)⁻¹ * (c : k) = (c : k)⁻¹ by
      rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]]
  have hEp_inv : ∀ i j : I, Ep (σ i) (σ j) = Ep i j := fun i j => by dsimp only [Ep, Np]; simp [hN i j]
  let Pp : Matrix I I k := permMat I k σ
  have hPp_comm_Ep : Pp * Ep = Ep * Pp := permMat_comm_of_inv σ Ep hEp_inv
  let Tp : (I → k) →ₗ[k] (I → k) := Pp.mulVecLin
  let eLin : (I → k) →ₗ[k] (I → k) := Ep.mulVecLin
  have heLin_idem : eLin * eLin = eLin := by
    refine LinearMap.ext (fun v => funext fun i => ?_)
    change (Ep.mulVec (Ep.mulVec v)) i = (Ep.mulVec v) i; rw [Matrix.mulVec_mulVec, hEp_idem]
  have hTp_comm_eLin : Tp * eLin = eLin * Tp := by
    refine LinearMap.ext (fun v => funext fun i => ?_)
    change (Pp.mulVec (Ep.mulVec v)) i = (Ep.mulVec (Pp.mulVec v)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPp_comm_Ep]
  have hTp_pow : ∀ r : ℕ, Tp ^ r = (permMat I k (σ ^ r)).mulVecLin := fun r => by
    induction r with
    | zero => refine LinearMap.ext (fun v => funext fun i => ?_); simp [permMat_one]
    | succ r ih =>
      rw [pow_succ', ih]; refine LinearMap.ext (fun v => funext fun i => ?_)
      change (Pp.mulVec ((permMat I k (σ ^ r)).mulVec v)) i =
        ((permMat I k (σ ^ (r + 1))).mulVec v) i
      rw [Matrix.mulVec_mulVec, pow_succ', permMat_mul]
  have hTp_p : Tp ^ p = 1 := by
    rw [hTp_pow p, hσp, permMat_one]; refine LinearMap.ext (fun v => funext fun i => by simp)
  let Dp : (I → k) →ₗ[k] (I → k) := Tp - 1
  obtain ⟨hDp_p, hDp_pred⟩ := zmod_sub_one_pow_pred_eq_sum Tp hTp_p
  have hDp_comm_eLin : Dp * eLin = eLin * Dp := by
    dsimp only [Dp]; rw [sub_mul, mul_sub, one_mul, mul_one, hTp_comm_eLin]
  have hDppow_comm_eLin : ∀ m : ℕ, Dp ^ m * eLin = eLin * Dp ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hDp_comm_eLin, ← mul_assoc, ih, mul_assoc]
  have hker_Dp : LinearMap.ker Dp = sigmaInvSubmodule k I σ := by
    ext v; simp only [LinearMap.mem_ker, Dp, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    change Pp.mulVec v = v ↔ ∀ x : I, v (σ x) = v x
    constructor
    · intro hv x; have hx := congr_fun hv (σ x)
      rw [permMat_mulVec, Equiv.symm_apply_apply] at hx; exact hx.symm
    · intro hv; ext x; rw [permMat_mulVec]
      have hx := hv (σ.symm x); rw [Equiv.apply_symm_apply] at hx; exact hx.symm
  let zeroOnFix : Submodule k (I → k) :=
    { carrier := {v | (∀ x : I, v (σ x) = v x) ∧ (∀ x : I, σ x = x → v x = 0)}
      add_mem' := fun ha hb => ⟨fun x => by simp [ha.1 x, hb.1 x],
        fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
      zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
      smul_mem' := fun c _ hv => ⟨fun x => by simp [hv.1 x], fun x hx => by simp [hv.2 x hx]⟩ }
  have hS1_le : LinearMap.range Dp ⊓ LinearMap.ker Dp ≤ zeroOnFix := by
    rintro v ⟨hv_r, hv_k⟩
    have hk : v ∈ sigmaInvSubmodule k I σ := hker_Dp ▸ hv_k
    refine ⟨hk, fun x hx => ?_⟩
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv_r
    change (Pp.mulVec u) x - u x = 0; rw [permMat_mulVec]
    rw [show σ.symm x = x from σ.injective (by rw [Equiv.apply_symm_apply, hx]), sub_self]
  have hzero_le_pred : zeroOnFix ≤ LinearMap.range (Dp ^ (p - 1)) := by
    rintro v ⟨hv_inv, hv_fix⟩; rw [hDp_pred]
    set s := primeOrbitSetoid p hp_pos σ hσp
    let u : I → k := fun y => if y = Quotient.out (@Quotient.mk _ s y) then v y else 0
    refine LinearMap.mem_range.mpr ⟨u, ?_⟩; ext x
    rw [show ((∑ r ∈ Finset.range p, Tp ^ r) u) x = ∑ r ∈ Finset.range p, u ((σ ^ r).symm x) by
      rw [LinearMap.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl (fun r _ => by rw [hTp_pow r]; exact permMat_mulVec (σ ^ r) u x)]
    by_cases hx : σ x = x
    · have hvx : v x = 0 := hv_fix x hx; rw [hvx]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      have hfix_r : (σ ^ r) x = x := by
        clear * - hx; induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hx]
      have hsymm_r : (σ ^ r).symm x = x :=
        (σ ^ r).injective (by rw [Equiv.apply_symm_apply, hfix_r])
      dsimp only [u]; rw [hsymm_r]; split_ifs <;> [exact hvx; rfl]
    · set x₀ := Quotient.out (@Quotient.mk _ s x)
      have hrel : s.r x x₀ :=
        @Quotient.exact _ s _ _ (Quotient.out_eq (@Quotient.mk _ s x)).symm
      obtain ⟨r₀, hr₀, hxr₀⟩ := hrel
      let r₁ : ℕ := (p - r₀) % p
      have hr₁_lt : r₁ < p := Nat.mod_lt _ hp_pos
      have hr₁_hit : (σ ^ r₁).symm x = x₀ := by
        apply (σ ^ r₁).injective; rw [Equiv.apply_symm_apply, ← hxr₀]; symm
        change ((σ ^ r₁) * (σ ^ r₀)) x = (σ ^ 0) x; rw [← pow_add]
        by_cases hr₀0 : r₀ = 0
        · subst hr₀0; simp [r₁]
        · rw [show r₁ = p - r₀ from Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hr₀.le, hσp]; rfl
      rw [Finset.sum_eq_single r₁]
      · dsimp only [u]; rw [hr₁_hit]
        have hout : Quotient.out (@Quotient.mk _ s x₀) = x₀ := by
          dsimp only [x₀]; rw [Quotient.out_eq]
        split_ifs with h_if
        · rw [← hxr₀, inv_pow_apply σ hv_inv r₀ x]
        · exact False.elim (h_if hout.symm)
      · intro r hr hne; rw [Finset.mem_range] at hr; dsimp only [u]
        have hmk_eq : @Quotient.mk _ s ((σ ^ r).symm x) = @Quotient.mk _ s x := by
          apply @Quotient.sound _ s
          exact ⟨r, hr, Equiv.apply_symm_apply (σ ^ r) x⟩
        rw [hmk_eq]
        have hnot_eq : (σ ^ r).symm x ≠ x₀ := by
          intro heq
          have hpow_eq : (σ ^ r₁) x₀ = (σ ^ r) x₀ := by
            have h1 : (σ ^ r₁) x₀ = x := by rw [← hr₁_hit, Equiv.apply_symm_apply]
            have h2 : (σ ^ r) x₀ = x := by rw [← heq, Equiv.apply_symm_apply]
            rw [h1, h2]
          have hx₀_nfix : σ x₀ ≠ x₀ := by
            intro hfix0; apply hx
            have hx_eq : x = x₀ := by
              have h1 : (σ ^ r₁) x₀ = x := by rw [← hr₁_hit, Equiv.apply_symm_apply]
              rw [← h1]; clear * - hfix0
              induction r₁ with
              | zero => rfl
              | succ m ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hfix0]
            rw [hx_eq]; exact hfix0
          have hfin : (⟨r₁, hr₁_lt⟩ : Fin p) = ⟨r, hr⟩ :=
            prime_nonfixed_orbit_bij hp_prime σ hσp hx₀_nfix hpow_eq
          exact hne (congr_arg Fin.val hfin).symm
        split_ifs with h_if
        · exact False.elim (hnot_eq h_if)
        · rfl
      · intro habs; exact False.elim (habs (Finset.mem_range.mpr hr₁_lt))
  have hpred_le_ker : LinearMap.range (Dp ^ (p - 1)) ≤ LinearMap.ker Dp := by
    rintro v ⟨u, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega),
      hDp_p, LinearMap.zero_apply]
  have hpred_le_S1 : LinearMap.range (Dp ^ (p - 1)) ≤ LinearMap.range Dp ⊓ LinearMap.ker Dp := by
    refine le_inf ?_ hpred_le_ker; rintro v ⟨u, rfl⟩
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p - 1 by omega)
    rw [hq, pow_add, pow_one, Module.End.mul_apply]; exact LinearMap.mem_range_self Dp _
  have hS_eq : LinearMap.range (Dp ^ (p - 1)) = LinearMap.range Dp ⊓ LinearMap.ker Dp :=
    le_antisymm hpred_le_S1 (le_trans hS1_le hzero_le_pred)
  have hzero_eq : zeroOnFix = LinearMap.range (Dp ^ (p - 1)) :=
    le_antisymm hzero_le_pred (hS_eq ▸ hS1_le)
  set W := LinearMap.range eLin
  set W' := LinearMap.range (1 - eLin)
  have hW_Dp : ∀ w ∈ W, Dp w ∈ W := by
    rintro _ ⟨u, rfl⟩; refine LinearMap.mem_range.mpr ⟨Dp u, ?_⟩
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, hDp_comm_eLin]
  let DW : W →ₗ[k] W :=
    { toFun := fun w => ⟨Dp w.1, hW_Dp w.1 w.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add Dp _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul Dp _ _) }
  have hDW_pow_val : ∀ (m : ℕ) (w : W), ((DW ^ m) w).1 = (Dp ^ m) w.1 := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact congr_arg Dp (ih w)
  have hDW_p : DW ^ p = 0 := by
    refine LinearMap.ext (fun w => Subtype.ext ?_)
    change ((DW ^ p) w).1 = 0; rw [hDW_pow_val p w, hDp_p, LinearMap.zero_apply]
  have htel_W := nilpotent_finrank_eq_sum_range_inf_ker DW p hDW_p
  have hiso_Wm : ∀ m : ℕ,
      Module.finrank k ↥(LinearMap.range (DW ^ m) ⊓ LinearMap.ker DW) =
        Module.finrank k ↥(W ⊓ (LinearMap.range (Dp ^ m) ⊓ LinearMap.ker Dp)) := by
    intro m
    let wm_map : ↥(LinearMap.range (DW ^ m) ⊓ LinearMap.ker DW) →ₗ[k]
        ↥(W ⊓ (LinearMap.range (Dp ^ m) ⊓ LinearMap.ker Dp)) :=
      { toFun := fun w => ⟨w.1.1, ⟨w.1.2, ⟨by
          obtain ⟨u, hu⟩ := LinearMap.mem_range.mp w.2.1
          exact LinearMap.mem_range.mpr ⟨u.1, by rw [← hDW_pow_val m u, hu]⟩,
          LinearMap.mem_ker.mpr (congr_arg Subtype.val (LinearMap.mem_ker.mp w.2.2))⟩⟩⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine (LinearEquiv.ofBijective wm_map
      ⟨fun w₁ w₂ heq => by apply Subtype.ext; apply Subtype.ext; exact congr_arg (fun z => z.1) heq,
       fun ⟨v, hv_W, hv_r, hv_k⟩ => by
          obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv_r
          have he_fix : eLin ((Dp ^ m) u) = (Dp ^ m) u := by
            obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hv_W
            rw [← hz]; exact LinearMap.congr_fun heLin_idem z
          let uW : W := ⟨eLin u, LinearMap.mem_range_self eLin u⟩
          refine ⟨⟨⟨(Dp ^ m) u, hv_W⟩, ⟨LinearMap.mem_range.mpr ⟨uW, ?_⟩, ?_⟩⟩, rfl⟩
          · apply Subtype.ext; rw [hDW_pow_val m uW]
            change (Dp ^ m) (eLin u) = (Dp ^ m) u
            rw [← Module.End.mul_apply, hDppow_comm_eLin m, Module.End.mul_apply, he_fix]
          · show DW ⟨(Dp ^ m) u, hv_W⟩ = 0; exact Subtype.ext hv_k⟩).finrank_eq
  let S_sub (m : ℕ) : Submodule k (I → k) := LinearMap.range (Dp ^ m) ⊓ LinearMap.ker Dp
  have hS_eLin : ∀ (m : ℕ) (v : I → k), v ∈ S_sub m → eLin v ∈ S_sub m := by
    rintro m v ⟨⟨u, rfl⟩, hv_k⟩
    refine ⟨⟨eLin u, ?_⟩, ?_⟩
    · rw [← Module.End.mul_apply, ← Module.End.mul_apply, hDppow_comm_eLin m]
    · show Dp (eLin ((Dp ^ m) u)) = 0
      have hk0 : Dp ((Dp ^ m) u) = 0 := hv_k
      rw [← Module.End.mul_apply, hDp_comm_eLin, Module.End.mul_apply, hk0, map_zero]
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S_sub b ≤ S_sub a := by
    rintro a b hab v ⟨⟨u, rfl⟩, hv_k⟩
    refine ⟨?_, hv_k⟩
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, Module.End.mul_apply]
    exact LinearMap.mem_range_self (Dp ^ a) _
  have hW_Sm_eq : ∀ m : ℕ, 1 ≤ m → m < p →
      Module.finrank k ↥(W ⊓ S_sub m) = Module.finrank k ↥(W ⊓ S_sub (p - 1)) := by
    intro m hm1 hmp
    have hle1 : S_sub (p - 1) ≤ S_sub m := hS_mono (by omega)
    have hle2 : S_sub m ≤ S_sub 1 := hS_mono hm1
    have hW1 := Submodule.finrank_mono (inf_le_inf_left W hle1)
    have hW2 := Submodule.finrank_mono (inf_le_inf_left W hle2)
    have hW'1 := Submodule.finrank_mono (inf_le_inf_left W' (le_trans hle1 hle2))
    have hsp_pred : Module.finrank k (S_sub (p - 1)) =
        Module.finrank k ↥(W ⊓ S_sub (p - 1)) + Module.finrank k ↥(W' ⊓ S_sub (p - 1)) :=
      idempotent_preserve_finrank_split eLin heLin_idem (S_sub (p - 1)) (hS_eLin (p - 1))
    have hsp_1 : Module.finrank k (S_sub 1) =
        Module.finrank k ↥(W ⊓ S_sub 1) + Module.finrank k ↥(W' ⊓ S_sub 1) :=
      idempotent_preserve_finrank_split eLin heLin_idem (S_sub 1) (hS_eLin 1)
    have hSp_eq_S1 : S_sub (p - 1) = S_sub 1 := by
      dsimp only [S_sub]; rw [pow_one, inf_eq_left.mpr hpred_le_ker, hS_eq]
    have hlhs_eq : Module.finrank k (S_sub (p - 1)) = Module.finrank k (S_sub 1) := by
      rw [hSp_eq_S1]
    omega
  have hS0 : W ⊓ S_sub 0 = W ⊓ sigmaInvSubmodule k I σ := by
    dsimp only [S_sub]
    have hDp0 : Dp ^ 0 = LinearMap.id := rfl
    rw [hDp0, LinearMap.range_id, top_inf_eq, hker_Dp]
  have htel_eval : Module.finrank k W =
      Module.finrank k ↥(W ⊓ sigmaInvSubmodule k I σ) +
        (p - 1) * Module.finrank k ↥(W ⊓ S_sub (p - 1)) := by
    rw [htel_W, Finset.sum_congr rfl (fun m _ => hiso_Wm m)]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
    rw [Finset.sum_range_succ', hS0, add_comm]; congr 1
    show (∑ m ∈ Finset.range q, Module.finrank k ↥(W ⊓ S_sub (m + 1))) =
      q * Module.finrank k ↥(W ⊓ S_sub q)
    calc (∑ m ∈ Finset.range q, Module.finrank k ↥(W ⊓ S_sub (m + 1)))
        = ∑ _m ∈ Finset.range q, Module.finrank k ↥(W ⊓ S_sub q) :=
          Finset.sum_congr rfl (fun m hm =>
            hW_Sm_eq (m + 1) (by omega) (by rw [Finset.mem_range] at hm; omega))
      _ = q * Module.finrank k ↥(W ⊓ S_sub q) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  let Ep_F : Matrix F F k := Ep.submatrix Subtype.val Subtype.val
  let resF : ↥(W ⊓ sigmaInvSubmodule k I σ) →ₗ[k] (F → k) :=
    { toFun := fun v x => v.1 x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker_resF : Module.finrank k (LinearMap.ker resF) =
      Module.finrank k ↥(W ⊓ S_sub (p - 1)) := by
    have hSpred_eq : S_sub (p - 1) = zeroOnFix := by
      dsimp only [S_sub]; rw [inf_eq_left.mpr hpred_le_ker, ← hzero_eq]
    rw [hSpred_eq]
    let kres_map : LinearMap.ker resF →ₗ[k] ↥(W ⊓ zeroOnFix) :=
      { toFun := fun w => ⟨w.1.1, ⟨w.1.2.1, ⟨w.1.2.2, fun x hx =>
          congr_fun (LinearMap.mem_ker.mp w.2) ⟨x, hx⟩⟩⟩⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (LinearEquiv.ofBijective kres_map
      ⟨fun w₁ w₂ heq => by apply Subtype.ext; apply Subtype.ext; exact congr_arg (fun z => z.1) heq,
       fun ⟨v, hv_W, hv_inv, hv_fix⟩ =>
          ⟨⟨⟨v, ⟨hv_W, hv_inv⟩⟩, LinearMap.mem_ker.mpr (by ext ⟨x, hx⟩; exact hv_fix x hx)⟩,
            rfl⟩⟩).finrank_eq
  have hrange_resF : LinearMap.range resF = LinearMap.range Ep_F.mulVecLin := by
    ext f; simp only [LinearMap.mem_range]; constructor
    · rintro ⟨⟨v, hv_W, hv_inv⟩, rfl⟩
      refine ⟨fun x : F => v x.1, ?_⟩
      have hv_fix : Ep.mulVec v = v := by
        obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv_W
        exact LinearMap.congr_fun heLin_idem u
      ext ⟨x, hx⟩; change (Ep_F.mulVec (fun y : F => v y.1)) ⟨x, hx⟩ = v x
      rw [← congr_fun hv_fix x]
      simp only [Matrix.mulVec, dotProduct, Ep_F, Matrix.submatrix_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : I => σ y = y)]
      have hfixed_part : (∑ y : F, Ep x y.1 * v y.1) =
          ∑ y ∈ Finset.univ.filter (fun y : I => σ y = y), Ep x y * v y := by
        refine Finset.sum_bij (fun (y : F) _ => y.1) (fun y _ => by simp [y.2])
          (fun y₁ _ y₂ _ heq => Subtype.ext heq) ?_ (fun _ _ => rfl)
        intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
      rw [hfixed_part]
      suffices hnonfix :
          (∑ y ∈ Finset.univ.filter (fun y : I => ¬ (σ y = y)), Ep x y * v y) = 0 by
        rw [hnonfix, add_zero]
      set s := primeOrbitSetoid p hp_pos σ hσp
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : I => @Quotient.mk _ s y)
        (f := fun y : I => Ep x y * v y)
        (s := Finset.univ.filter (fun y : I => ¬ (σ y = y)))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_eq_zero (fun Ω _ => ?_)
      by_cases hemp : ((Finset.univ.filter (fun y : I => ¬ (σ y = y))).filter
          (fun y : I => @Quotient.mk _ s y = Ω)) = ∅
      · rw [hemp, Finset.sum_empty]
      · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₀
        rcases hy₀ with ⟨hy₀_nfix, rfl⟩
        have hconst : ∀ y ∈ (Finset.univ.filter (fun y : I => ¬ (σ y = y))).filter
            (fun y : I => @Quotient.mk _ s y = @Quotient.mk _ s y₀),
            Ep x y * v y = Ep x y₀ * v y₀ := by
          intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨r, _, hyr⟩ := @Quotient.exact _ s _ _ hy.2.symm
          rw [← hyr, inv_pow_apply σ hv_inv r y₀]
          have hxr : (σ ^ r) x = x := by
            clear * - hx; induction r with
            | zero => rfl
            | succ r ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hx]
          have hEp_r := matrix_inv_pow σ Ep hEp_inv r x y₀; rw [hxr] at hEp_r; rw [hEp_r]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const]
        have himg : ((Finset.univ.filter (fun y : I => ¬ (σ y = y))).filter
            (fun y : I => @Quotient.mk _ s y = @Quotient.mk _ s y₀)) =
            Finset.univ.image (fun r : Fin p => (σ ^ (r : ℕ)) y₀) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨_, hy_orb⟩
            obtain ⟨r, hr, hyr⟩ := @Quotient.exact _ s _ _ hy_orb.symm
            exact ⟨⟨r, hr⟩, hyr⟩
          · rintro ⟨r, rfl⟩
            refine ⟨fun hfix_ry => hy₀_nfix ((σ ^ (r : ℕ)).injective ?_), ?_⟩
            · have hcomm : (σ ^ (r : ℕ)) (σ y₀) = σ ((σ ^ (r : ℕ)) y₀) := by
                change (σ ^ (r : ℕ) * σ) y₀ = (σ * σ ^ (r : ℕ)) y₀
                rw [← pow_succ, ← pow_succ']
              rw [hcomm, hfix_ry]
            · symm; apply @Quotient.sound _ s; exact ⟨(r : ℕ), r.2, rfl⟩
        rw [himg, Finset.card_image_of_injective _
          (prime_nonfixed_orbit_bij hp_prime σ hσp hy₀_nfix), Finset.card_fin,
          nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]
    · rintro ⟨f₀, rfl⟩
      let f_ext : I → k := fun y => if hy : σ y = y then f₀ ⟨y, hy⟩ else 0
      have hf_ext_inv : ∀ y : I, f_ext (σ y) = f_ext y := fun y => by
        dsimp only [f_ext]
        by_cases hy : σ y = y
        · simp only [hy, ↓reduceDIte]
        · have hsy : ¬ (σ (σ y) = σ y) := fun h => hy (σ.injective h)
          simp only [hsy, hy, ↓reduceDIte]
      let w : I → k := Ep.mulVec f_ext
      have hw_W : w ∈ W := LinearMap.mem_range_self eLin f_ext
      have hw_inv : w ∈ sigmaInvSubmodule k I σ := by
        rw [← hker_Dp, LinearMap.mem_ker]
        have hf_ker : Dp f_ext = 0 := by rw [← LinearMap.mem_ker, hker_Dp]; exact hf_ext_inv
        change Dp (eLin f_ext) = 0
        rw [← Module.End.mul_apply, hDp_comm_eLin, Module.End.mul_apply, hf_ker, map_zero]
      refine ⟨⟨w, ⟨hw_W, hw_inv⟩⟩, ?_⟩
      ext ⟨x, hx⟩; change (Ep.mulVec f_ext) x = (Ep_F.mulVec f₀) ⟨x, hx⟩
      simp only [Matrix.mulVec, dotProduct, Ep_F, Matrix.submatrix_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : I => σ y = y)]
      have hzero_nonfix :
          (∑ y ∈ Finset.univ.filter (fun y : I => ¬ (σ y = y)), Ep x y * f_ext y) = 0 := by
        refine Finset.sum_eq_zero (fun y hy => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        dsimp only [f_ext]; simp only [hy, ↓reduceDIte, mul_zero]
      rw [hzero_nonfix, add_zero]
      refine Finset.sum_bij (fun y (hy : y ∈ Finset.univ.filter (fun y : I => σ y = y)) =>
        (⟨y, (Finset.mem_filter.mp hy).2⟩ : F)) (fun _ _ => Finset.mem_univ _)
        (fun y₁ _ y₂ _ heq => congr_arg Subtype.val heq)
        (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, Subtype.ext rfl⟩) ?_
      intro y hy; have hy_fix : σ y = y := (Finset.mem_filter.mp hy).2
      dsimp only [f_ext]; simp only [hy_fix, ↓reduceDIte]
  have hrn_resF := LinearMap.finrank_range_add_finrank_ker resF
  have hEpF_scale : Ep_F = (c : k)⁻¹ • Np_F := by ext i j; simp [Ep_F, Ep, Np_F, fixedSubmatrix]
  have hr_EpF : LinearMap.range Ep_F.mulVecLin = LinearMap.range Np_F.mulVecLin := by
    rw [hEpF_scale]; exact scale_range_mulVecLin (c : k)⁻¹ (inv_ne_zero hc) Np_F
  have hr_Ep : W = LinearMap.range Np.mulVecLin :=
    scale_range_mulVecLin (c : k)⁻¹ (inv_ne_zero hc) Np
  rw [hrange_resF, hr_EpF, hker_resF] at hrn_resF
  have hdom_eq : Module.finrank k ↥(W ⊓ sigmaInvSubmodule k I σ) =
      Module.finrank k ↥(LinearMap.range Np.mulVecLin ⊓ sigmaInvSubmodule k I σ) := by rw [hr_Ep]
  have hW_eq : Module.finrank k W = Module.finrank k (LinearMap.range Np.mulVecLin) := by rw [hr_Ep]
  have hp_split : p = 1 + (p - 1) := by omega
  calc p * Module.finrank (ZMod p) ↥(LinearMap.range Np.mulVecLin ⊓ sigmaInvSubmodule (ZMod p) I σ)
      = p * Module.finrank k ↥(W ⊓ sigmaInvSubmodule k I σ) := by rw [← hdom_eq]
    _ = (1 + (p - 1)) * Module.finrank k ↥(W ⊓ sigmaInvSubmodule k I σ) :=
          congr_arg (fun n => n * Module.finrank k ↥(W ⊓ sigmaInvSubmodule k I σ)) hp_split
    _ = Module.finrank k ↥(W ⊓ sigmaInvSubmodule k I σ) +
          (p - 1) * (Module.finrank k (LinearMap.range Np_F.mulVecLin) +
            Module.finrank k ↥(W ⊓ S_sub (p - 1))) := by
          rw [add_mul, one_mul, ← hrn_resF]
    _ = (Module.finrank k ↥(W ⊓ sigmaInvSubmodule k I σ) +
          (p - 1) * Module.finrank k ↥(W ⊓ S_sub (p - 1))) +
          (p - 1) * Module.finrank k (LinearMap.range Np_F.mulVecLin) := by ring
    _ = Module.finrank (ZMod p) (LinearMap.range Np.mulVecLin) +
          (p - 1) * Module.finrank (ZMod p) (LinearMap.range Np_F.mulVecLin) := by
          rw [← htel_eval, hW_eq]

/-- **General Prime-Order Modular Trace–Rank Theorem** (`arXiv:2606.29183`, proved via integer
quasi-idempotent rank sandwich and nilpotent telescoping). -/
theorem int_quasiIdempotent_prime_trace_eq_zmod_rank {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [Fact p.Prime] (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    (N : Matrix I I ℤ) (c : ℤ) (hN_sq : N * N = c • N)
    (hN : ∀ i j : I, N (σ i) (σ j) = N i j) (hc : (c : ZMod p) ≠ 0) :
    (permMat I ℚ σ * N.map (Int.cast : ℤ → ℚ)).trace =
      (c : ℚ) * (Module.finrank (ZMod p)
        (LinearMap.range (fixedSubmatrix σ (N.map (Int.cast : ℤ → ZMod p))).mulVecLin) : ℚ) := by
  set NQ : Matrix I I ℚ := N.map (Int.cast : ℤ → ℚ)
  set Np : Matrix I I (ZMod p) := N.map (Int.cast : ℤ → ZMod p)
  set Np_F := fixedSubmatrix σ Np
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : 0 < p := hp_prime.pos
  have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hdim_N := finrank_range_zmod_eq_rat_of_mul_self N c hN_sq hc
  let NO := orbitCompressedMatrix p hp_pos σ hσp N
  have hNO_sq := orbitCompressedMatrix_mul_self p hp_pos σ hσp N c hN_sq hN
  have hdim_NO := finrank_range_zmod_eq_rat_of_mul_self NO c hNO_sq hc
  have hinv_p := finrank_range_orbitCompressed_eq_inv (K := ZMod p) p hp2 σ hσp N c hN_sq hN hc
  have hinv_Q := finrank_range_orbitCompressed_eq_inv (K := ℚ) p hp2 σ hσp N c hN_sq hN hcQ
  have hdim_inv :
      Module.finrank (ZMod p) ↥(LinearMap.range Np.mulVecLin ⊓ sigmaInvSubmodule (ZMod p) I σ) =
        Module.finrank ℚ ↥(LinearMap.range NQ.mulVecLin ⊓ sigmaInvSubmodule ℚ I σ) := by
    rw [← hinv_p, ← hinv_Q]; exact hdim_NO
  have hrat := rat_prime_inv_finrank_formula σ hσp N c hN_sq hN hc0
  have hzmod := zmod_prime_inv_finrank_formula σ hσp N c hN_sq hN hc
  have hzmod_Q :
      (p : ℚ) * (Module.finrank ℚ ↥(LinearMap.range NQ.mulVecLin ⊓ sigmaInvSubmodule ℚ I σ) : ℚ) =
        (Module.finrank ℚ (LinearMap.range NQ.mulVecLin) : ℚ) +
          ((p - 1 : ℕ) : ℚ) * (Module.finrank (ZMod p) (LinearMap.range Np_F.mulVecLin) : ℚ) := by
    rw [← hdim_inv, ← hdim_N]; exact_mod_cast hzmod
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : ((p - 1 : ℕ) : ℚ) ≠ 0)
  linear_combination (c : ℚ) * hzmod_Q - hrat

end OrbitCompressionAndBrauerEngine

section Moore57BrauerAndInvolutions

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Integer `-8`-eigenspace quasi-idempotent `N_{-8} = 455 I - 65 A + J` (`N_{-8}^2 = 975 N_{-8}`). -/
def neg8IntProjector (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  (455 : ℤ) • (1 : Matrix V V ℤ) - (65 : ℤ) • G.adjMatrix ℤ + onesMatrix V ℤ

/-- Integer `(E_{-8} ⊕ E_{57})` quasi-idempotent `M_{750} = 350 I - 50 A + J`
(`M_{750}^2 = 750 M_{750}`). -/
def comp7IntProjector (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  (350 : ℤ) • (1 : Matrix V V ℤ) - (50 : ℤ) • G.adjMatrix ℤ + onesMatrix V ℤ

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma autToEquiv_pow (g : G ≃g G) : ∀ k : ℕ, (g ^ k).toEquiv = g.toEquiv ^ k
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', pow_succ']
    ext x
    change g ((g ^ k) x) = g ((g.toEquiv ^ k) x)
    rw [← autToEquiv_pow g k]
    rfl

omit [Fintype V] [DecidableRel G.Adj] in
lemma permMat_aut_eq_autMatrix (g : G ≃g G) : permMat V ℚ g.toEquiv = autMatrix g := by
  ext u v; rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

omit [DecidableRel G.Adj] in
private lemma card_fixedSubtype_eq_a0 (g : G ≃g G) :
    Fintype.card {x : V // g.toEquiv x = x} = a0 g := by
  dsimp only [a0]
  rw [← Fintype.card_coe (fixSet g)]
  refine Fintype.card_congr
    ({ toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
       invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : {x : V // g.toEquiv x = x} ≃ {x : V // x ∈ fixSet g})

omit [Fintype V] in
lemma neg8IntProjector_map_rat :
    (neg8IntProjector G).map (Int.cast : ℤ → ℚ) = (975 : ℚ) • neg8Projector G := by
  ext u v
  simp only [neg8IntProjector, neg8Projector, Matrix.map_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
    onesMatrix_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem IsMooreGraph.neg8IntProjector_sq (hG : IsMooreGraph G 57) :
    neg8IntProjector G * neg8IntProjector G = (975 : ℤ) • neg8IntProjector G := by
  have hQ : ((neg8IntProjector G * neg8IntProjector G).map (Int.cast : ℤ → ℚ)) =
      (((975 : ℤ) • neg8IntProjector G).map (Int.cast : ℤ → ℚ)) := by
    have hmul : ((neg8IntProjector G * neg8IntProjector G).map (Int.cast : ℤ → ℚ)) =
        (neg8IntProjector G).map (Int.cast : ℤ → ℚ) *
          (neg8IntProjector G).map (Int.cast : ℤ → ℚ) := by
      ext u v; simp [Matrix.mul_apply]
    have hsmul : (((975 : ℤ) • neg8IntProjector G).map (Int.cast : ℤ → ℚ)) =
        (975 : ℚ) • (neg8IntProjector G).map (Int.cast : ℤ → ℚ) := by
      ext u v; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    rw [hmul, hsmul, neg8IntProjector_map_rat, Matrix.smul_mul, Matrix.mul_smul,
      hG.neg8Projector_idem]
  ext u v; have huv := congr_fun (congr_fun hQ u) v
  simp only [Matrix.map_apply] at huv; exact_mod_cast huv

omit [Fintype V] in
lemma neg8IntProjector_aut_inv (g : G ≃g G) (u v : V) :
    neg8IntProjector G (g u) (g v) = neg8IntProjector G u v := by
  simp only [neg8IntProjector, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, onesMatrix_apply, smul_eq_mul,
    g.injective.eq_iff, g.map_rel_iff]

/-- **Prime-Order `-8`-Projector Brauer Rank Identity**. -/
theorem IsMooreGraph.neg8_prime_brauer_rank (hG : IsMooreGraph G 57)
    {p : ℕ} [Fact p.Prime] (hc : ((975 : ℤ) : ZMod p) ≠ 0) (g : G ≃g G) (hgp : g ^ p = 1) :
    7 * (a0 g : ℤ) - (a1 G g : ℤ) + 50 =
      15 * (Module.finrank (ZMod p)
        (LinearMap.range (fixedSubmatrix g.toEquiv
          ((neg8IntProjector G).map (Int.cast : ℤ → ZMod p))).mulVecLin) : ℤ) := by
  have hσp : g.toEquiv ^ p = 1 := by rw [← autToEquiv_pow, hgp]; rfl
  have htr := int_quasiIdempotent_prime_trace_eq_zmod_rank (p := p) g.toEquiv hσp
    (neg8IntProjector G) 975 hG.neg8IntProjector_sq (neg8IntProjector_aut_inv g) hc
  rw [permMat_aut_eq_autMatrix, neg8IntProjector_map_rat, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, hG.trace_autMatrix_mul_neg8Projector] at htr
  set rk : ℕ := Module.finrank (ZMod p)
    (LinearMap.range (fixedSubmatrix g.toEquiv
      ((neg8IntProjector G).map (Int.cast : ℤ → ZMod p))).mulVecLin)
  norm_num at htr
  have hQ : (7 * (a0 g : ℤ) - (a1 G g : ℤ) + 50 : ℚ) = (15 * (rk : ℤ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast hQ

omit [Fintype V] in
lemma comp7IntProjector_map_rat :
    (comp7IntProjector G).map (Int.cast : ℤ → ℚ) =
      (750 : ℚ) • (1 : Matrix V V ℚ) - pos7ScaledProjector G := by
  ext u v
  simp only [comp7IntProjector, pos7ScaledProjector, Matrix.map_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
    onesMatrix_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem IsMooreGraph.comp7IntProjector_sq (hG : IsMooreGraph G 57) :
    comp7IntProjector G * comp7IntProjector G = (750 : ℤ) • comp7IntProjector G := by
  have hQ : ((comp7IntProjector G * comp7IntProjector G).map (Int.cast : ℤ → ℚ)) =
      (((750 : ℤ) • comp7IntProjector G).map (Int.cast : ℤ → ℚ)) := by
    have hmul : ((comp7IntProjector G * comp7IntProjector G).map (Int.cast : ℤ → ℚ)) =
        (comp7IntProjector G).map (Int.cast : ℤ → ℚ) *
          (comp7IntProjector G).map (Int.cast : ℤ → ℚ) := by
      ext u v; simp [Matrix.mul_apply]
    have hsmul : (((750 : ℤ) • comp7IntProjector G).map (Int.cast : ℤ → ℚ)) =
        (750 : ℚ) • (comp7IntProjector G).map (Int.cast : ℤ → ℚ) := by
      ext u v; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    rw [hmul, hsmul, comp7IntProjector_map_rat]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hG.pos7ScaledProjector_sq, smul_smul, smul_sub]
    ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  ext u v; have huv := congr_fun (congr_fun hQ u) v
  simp only [Matrix.map_apply] at huv; exact_mod_cast huv

omit [Fintype V] in
lemma comp7IntProjector_aut_inv (g : G ≃g G) (u v : V) :
    comp7IntProjector G (g u) (g v) = comp7IntProjector G u v := by
  simp only [comp7IntProjector, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, onesMatrix_apply, smul_eq_mul,
    g.injective.eq_iff, g.map_rel_iff]

/-- **Prime-Order `(E_{-8} ⊕ E_{57})`-Projector Brauer Rank Identity**. -/
theorem IsMooreGraph.comp7_prime_brauer_rank (hG : IsMooreGraph G 57)
    {p : ℕ} [Fact p.Prime] (hc : ((750 : ℤ) : ZMod p) ≠ 0) (g : G ≃g G) (hgp : g ^ p = 1) :
    7 * (a0 g : ℤ) - (a1 G g : ℤ) + 65 =
      15 * (Module.finrank (ZMod p)
        (LinearMap.range (fixedSubmatrix g.toEquiv
          ((comp7IntProjector G).map (Int.cast : ℤ → ZMod p))).mulVecLin) : ℤ) := by
  have hσp : g.toEquiv ^ p = 1 := by rw [← autToEquiv_pow, hgp]; rfl
  have htr := int_quasiIdempotent_prime_trace_eq_zmod_rank (p := p) g.toEquiv hσp
    (comp7IntProjector G) 750 hG.comp7IntProjector_sq (comp7IntProjector_aut_inv g) hc
  have htr_lhs : (permMat V ℚ g.toEquiv * (comp7IntProjector G).map (Int.cast : ℤ → ℚ)).trace =
      (350 : ℚ) * (a0 g : ℚ) - (50 : ℚ) * (a1 G g : ℚ) + 3250 := by
    rw [permMat_aut_eq_autMatrix]
    have hexp : (comp7IntProjector G).map (Int.cast : ℤ → ℚ) =
        (350 : ℚ) • (1 : Matrix V V ℚ) - (50 : ℚ) • G.adjMatrix ℚ + onesMatrix V ℚ := by
      ext u v
      simp only [comp7IntProjector, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, onesMatrix_apply,
        smul_eq_mul]
      split_ifs <;> norm_num
    rw [hexp, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      autMatrix_mul_onesMatrix, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, trace_autMatrix, trace_autMatrix_mul_adjMatrix, trace_onesMatrix,
      hG.card_vertices_57]
    simp only [smul_eq_mul, Nat.cast_ofNat]
  rw [htr_lhs] at htr
  set rk : ℕ := Module.finrank (ZMod p)
    (LinearMap.range (fixedSubmatrix g.toEquiv
      ((comp7IntProjector G).map (Int.cast : ℤ → ZMod p))).mulVecLin)
  norm_num at htr
  have hQ : (7 * (a0 g : ℤ) - (a1 G g : ℤ) + 65 : ℚ) = (15 * (rk : ℤ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast hQ

lemma prime_perm_nonfixed_card_dvd {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp_prime : p.Prime) (σ : Equiv.Perm I) (hσp : σ ^ p = 1)
    (S : Finset I) (hS_inv : ∀ x ∈ S, σ x ∈ S) (hS_nfix : ∀ x ∈ S, σ x ≠ x) :
    p ∣ S.card := by
  have hp_pos : 0 < p := hp_prime.pos
  set s := primeOrbitSetoid p hp_pos σ hσp
  have hS_pow : ∀ (k : ℕ) {x : I}, x ∈ S → (σ ^ k) x ∈ S := fun k => by
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx; rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]; exact hS_inv _ (ih hx)
  rw [show S.card = ∑ _x ∈ S, (1 : ℕ) by simp,
    ← Finset.sum_fiberwise_of_maps_to (g := fun x : I => @Quotient.mk _ s x)
      (f := fun _ : I => (1 : ℕ)) (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.dvd_sum (fun Ω _ => ?_)
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  by_cases hemp : (S.filter (fun x : I => @Quotient.mk _ s x = Ω)) = ∅
  · rw [hemp, Finset.card_empty]; exact dvd_zero p
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    rw [Finset.mem_filter] at hx₀; rcases hx₀ with ⟨hx₀S, rfl⟩
    have himg : S.filter (fun x : I => @Quotient.mk _ s x = @Quotient.mk _ s x₀) =
        Finset.univ.image (fun r : Fin p => (σ ^ (r : ℕ)) x₀) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hy_orb⟩
        obtain ⟨r, hr, hyr⟩ := @Quotient.exact _ s _ _ hy_orb.symm; exact ⟨⟨r, hr⟩, hyr⟩
      · rintro ⟨r, rfl⟩
        refine ⟨hS_pow (r : ℕ) hx₀S, ?_⟩
        symm
        apply @Quotient.sound _ s
        exact ⟨(r : ℕ), r.2, rfl⟩
    rw [himg, Finset.card_image_of_injective _
      (prime_nonfixed_orbit_bij hp_prime σ hσp (hS_nfix x₀ hx₀S)), Finset.card_fin]

theorem IsMooreGraph.prime_order_a0_dvd_sub (hG : IsMooreGraph G 57)
    {p : ℕ} (hp : p.Prime) (g : G ≃g G) (hgp : g ^ p = 1) :
    p ∣ (3250 - a0 g) := by
  have hσp : g.toEquiv ^ p = 1 := by rw [← autToEquiv_pow, hgp]; rfl
  let S : Finset V := Finset.univ.filter (fun v : V => ¬ (g v = v))
  have hdvd : p ∣ S.card := prime_perm_nonfixed_card_dvd hp g.toEquiv hσp S
    (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, fun h => hx.2 (g.injective h)⟩)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  have hsum : (fixSet g).card + S.card = Fintype.card V := by
    dsimp only [fixSet, S]; rw [card_filter_add_card_filter_not, Finset.card_univ]
  rw [hG.card_vertices_57] at hsum
  have hScard : S.card = 3250 - a0 g := by dsimp only [a0]; omega
  rwa [← hScard]

theorem IsMooreGraph.prime_order_internalDeg_dvd_sub (hG : IsMooreGraph G 57)
    {p : ℕ} (hp : p.Prime) (g : G ≃g G) (hgp : g ^ p = 1)
    {u : V} (hu : u ∈ fixSet g) :
    p ∣ (57 - internalDeg G (fixSet g) u) := by
  have hgu : g u = u := (Finset.mem_filter.mp hu).2
  have hσp : g.toEquiv ^ p = 1 := by rw [← autToEquiv_pow, hgp]; rfl
  let S : Finset V := (G.neighborFinset u).filter (fun v : V => ¬ (g v = v))
  have hdvd : p ∣ S.card := prime_perm_nonfixed_card_dvd hp g.toEquiv hσp S
    (fun x hx => by
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx ⊢
      exact ⟨by have h := g.map_rel_iff.mpr hx.1; rwa [hgu] at h,
        fun h => hx.2 (g.injective h)⟩)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  have hfix_eq : (G.neighborFinset u).filter (fun v : V => g v = v) =
      (fixSet g).filter (fun v : V => G.Adj u v) := by
    ext v; simp [fixSet, SimpleGraph.mem_neighborFinset, and_comm]
  have hsum : ((G.neighborFinset u).filter (fun v : V => g v = v)).card + S.card =
      (G.neighborFinset u).card :=
    card_filter_add_card_filter_not (G.neighborFinset u) (fun v : V => g v = v)
  rw [hfix_eq, G.card_neighborFinset_eq_degree, hG.regular u] at hsum
  change internalDeg G (fixSet g) u + S.card = 57 at hsum
  have hScard : S.card = 57 - internalDeg G (fixSet g) u := by omega
  rwa [← hScard]

/-- **Involution Vertex Partition (`IsMooreGraph G 57`)**. -/
theorem IsMooreGraph.involution_vertex_partition (hG : IsMooreGraph G 57)
    {g : G ≃g G} (hg2 : g ^ 2 = 1) :
    3250 + ∑ u ∈ fixSet g, internalDeg G (fixSet g) u = a1 G g + 58 * a0 g := by
  have hgg : ∀ v : V, g (g v) = v := fun v => by
    change (g * g) v = (1 : G ≃g G) v; rw [← sq, hg2]
  set F : Finset V := fixSet g
  set D : Finset V := dispSet G g 1
  let B : V → Finset V := fun u => (G.neighborFinset u).filter (fun v => v ∉ F)
  have hFD_disj : Disjoint F D := by
    rw [Finset.disjoint_left]; intro v hvF hvD
    have hgv : g v = v := (Finset.mem_filter.mp hvF).2
    have hadj : G.Adj v (g v) := by simpa [D, dispSet] using (Finset.mem_filter.mp hvD).2
    rw [hgv] at hadj; exact G.ne_of_adj hadj rfl
  have hB_disj : (F : Set V).PairwiseDisjoint B := by
    intro u₁ hu₁ u₂ hu₂ hu₁₂; change Disjoint (B u₁) (B u₂); rw [Finset.disjoint_left]
    intro v hv₁ hv₂; rw [Finset.mem_coe] at hu₁ hu₂
    have hgu₁ : g u₁ = u₁ := (Finset.mem_filter.mp hu₁).2
    have hgu₂ : g u₂ = u₂ := (Finset.mem_filter.mp hu₂).2
    rcases Finset.mem_filter.mp hv₁ with ⟨hu₁v, hv_notF⟩
    rcases Finset.mem_filter.mp hv₂ with ⟨hu₂v, _⟩
    rw [SimpleGraph.mem_neighborFinset] at hu₁v hu₂v
    have hv_ne : v ≠ g v := fun heq =>
      hv_notF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
    exact hG.no_four_cycle hu₁₂ hv_ne hu₁v hu₂v
      (by have h := g.map_rel_iff.mpr hu₁v; rwa [hgu₁] at h)
      (by have h := g.map_rel_iff.mpr hu₂v; rwa [hgu₂] at h)
  have htop_disj : Disjoint (F ∪ D) (F.biUnion B) := by
    rw [Finset.disjoint_left]; intro v hvFD hvB
    rcases Finset.mem_biUnion.mp hvB with ⟨u, huF, hvu⟩
    rcases Finset.mem_filter.mp hvu with ⟨huv, hv_notF⟩
    rw [SimpleGraph.mem_neighborFinset] at huv
    rcases Finset.mem_union.mp hvFD with hvF | hvD
    · exact hv_notF hvF
    · have hgu : g u = u := (Finset.mem_filter.mp huF).2
      have hvgv : G.Adj v (g v) := by simpa [D, dispSet] using (Finset.mem_filter.mp hvD).2
      exact hG.triangle_free huv hvgv (by have h := g.map_rel_iff.mpr huv; rwa [hgu] at h)
  have hunion : (F ∪ D) ∪ F.biUnion B = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hvF : v ∈ F
    · exact Or.inl (Or.inl hvF)
    by_cases hvD : v ∈ D
    · exact Or.inl (Or.inr hvD)
    right
    have hv_ne : v ≠ g v := fun heq =>
      hvF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
    have hnot_adj : ¬ G.Adj v (g v) := fun hadj => hvD (by simp [D, dispSet, hadj])
    rcases hG.unique_common hv_ne hnot_adj with ⟨u, ⟨hvu, hgvu⟩, hu_uniq⟩
    have hgu_eq : g u = u := hu_uniq (g u)
      ⟨by have h := g.map_rel_iff.mpr hgvu; rwa [hgg v] at h, g.map_rel_iff.mpr hvu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu_eq⟩,
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr (G.adj_symm hvu), hvF⟩⟩
  have hcard_all : Fintype.card V = F.card + D.card + ∑ u ∈ F, (B u).card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint htop_disj,
      Finset.card_union_of_disjoint hFD_disj, Finset.card_biUnion hB_disj]
  have hB_add : ∀ u ∈ F, (B u).card + internalDeg G F u = 57 := by
    intro u _
    have hfix_eq : (G.neighborFinset u).filter (fun v : V => v ∈ F) =
        F.filter (fun v : V => G.Adj u v) := by
      ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hsum := card_filter_add_card_filter_not (G.neighborFinset u) (fun v : V => v ∈ F)
    rw [hfix_eq, G.card_neighborFinset_eq_degree, hG.regular u] at hsum
    change internalDeg G F u + (B u).card = 57 at hsum
    omega
  have hsum_add : (∑ u ∈ F, (B u).card) + (∑ u ∈ F, internalDeg G F u) = 57 * F.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hB_add, Finset.sum_const, smul_eq_mul]; ring
  rw [hG.card_vertices_57] at hcard_all
  have ha0 : F.card = a0 g := rfl
  have ha1 : D.card = a1 G g := rfl
  rw [ha0, ha1] at hcard_all
  rw [ha0] at hsum_add
  omega

private lemma finrank_range_submatrix_le {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α K) (incl : β → α) (hinj : Function.Injective incl) :
    Module.finrank K (LinearMap.range (A.submatrix incl incl).mulVecLin) ≤
      Module.finrank K (LinearMap.range A.mulVecLin) := by
  classical
  let extZero : (β → K) →ₗ[K] (α → K) :=
    { toFun := fun w i => if h : ∃ b : β, incl b = i then w h.choose else 0
      map_add' := fun w₁ w₂ => by ext i; by_cases h : ∃ b : β, incl b = i <;> simp [h]
      map_smul' := fun c w => by ext i; by_cases h : ∃ b : β, incl b = i <;> simp [h] }
  let resSub : (α → K) →ₗ[K] (β → K) :=
    { toFun := fun z b => z (incl b), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hcomp : (A.submatrix incl incl).mulVecLin =
      resSub.comp (A.mulVecLin.comp extZero) := by
    refine LinearMap.ext (fun w => funext fun b₁ => ?_)
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, resSub, extZero, LinearMap.coe_mk, AddHom.coe_mk]
    have hsplit : (∑ j : α, A (incl b₁) j *
          (if h : ∃ b : β, incl b = j then w h.choose else 0)) =
        ∑ j ∈ Finset.univ.image incl, A (incl b₁) j *
          (if h : ∃ b : β, incl b = j then w h.choose else 0) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj_not => ?_)
      have hnot : ¬ (∃ b : β, incl b = j) := by
        rintro ⟨b, rfl⟩; exact hj_not (Finset.mem_image_of_mem incl (Finset.mem_univ b))
      simp [hnot]
    rw [hsplit, Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
    refine Finset.sum_congr rfl (fun b₂ _ => ?_)
    have hex : ∃ b : β, incl b = incl b₂ := ⟨b₂, rfl⟩
    simp only [hex, ↓reduceDIte]; rw [hinj hex.choose_spec]
  rw [hcomp]
  set U := LinearMap.range (A.mulVecLin.comp extZero)
  let resU : U →ₗ[K] (β → K) := resSub.domRestrict U
  have hrange_resU : LinearMap.range (resSub.comp (A.mulVecLin.comp extZero)) =
      LinearMap.range resU := by
    ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, resU, LinearMap.domRestrict_apply]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨⟨(A.mulVecLin.comp extZero) w, LinearMap.mem_range_self _ w⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩; obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz; exact ⟨w, rfl⟩
  rw [hrange_resU]
  have hrn := LinearMap.finrank_range_add_finrank_ker resU
  have hle_U : Module.finrank K (LinearMap.range resU) ≤ Module.finrank K U := by omega
  have hU_sub : U ≤ LinearMap.range A.mulVecLin := by
    intro z hz; obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
    exact LinearMap.mem_range_self A.mulVecLin (extZero w)
  exact le_trans hle_U (Submodule.finrank_mono hU_sub)

private lemma offDiagOnes_finrank_ge {K β : Type*} [Field K] [Fintype β] [DecidableEq β]
    (M : Matrix β β K) (hdiag : ∀ i : β, M i i = 0) (hoff : ∀ i j : β, i ≠ j → M i j = 1) :
    Fintype.card β ≤ Module.finrank K (LinearMap.range M.mulVecLin) + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hrn
  let smulOnes : K →ₗ[K] (β → K) :=
    { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => by ext; simp }
  have hker_le : LinearMap.ker M.mulVecLin ≤ LinearMap.range smulOnes := by
    intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    let s : K := ∑ j : β, x j
    have hxi : ∀ i : β, x i = s := by
      intro i
      have hi : (M.mulVec x) i = 0 := congr_fun hx i
      simp only [Matrix.mulVec, dotProduct] at hi
      rw [(Finset.add_sum_erase Finset.univ (fun j => M i j * x j) (Finset.mem_univ i)).symm,
        hdiag i, zero_mul, zero_add,
        Finset.sum_congr rfl (fun j hj => by
          rw [hoff i j (Finset.ne_of_mem_erase hj).symm, one_mul])] at hi
      have hs_split : s = x i + ∑ j ∈ Finset.univ.erase i, x j :=
        (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)).symm
      rw [hi, add_zero] at hs_split; exact hs_split.symm
    exact LinearMap.mem_range.mpr ⟨s, funext fun i => (hxi i).symm⟩
  have h1 := Submodule.finrank_mono hker_le
  have hrn_ones := LinearMap.finrank_range_add_finrank_ker smulOnes
  rw [Module.finrank_self K] at hrn_ones; omega

omit [Fintype V] in
private lemma neg8IntProjector_diag (u : V) : neg8IntProjector G u u = 456 := by
  have hloop : ¬ G.Adj u u := fun h => G.ne_of_adj h rfl
  simp only [neg8IntProjector, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, onesMatrix_apply, smul_eq_mul,
    hloop, ↓reduceIte]
  norm_num

omit [Fintype V] in
private lemma neg8IntProjector_adj {u v : V} (h : G.Adj u v) :
    neg8IntProjector G u v = -64 := by
  have hne : u ≠ v := G.ne_of_adj h
  simp only [neg8IntProjector, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, onesMatrix_apply, smul_eq_mul,
    hne, h, ↓reduceIte]
  norm_num

omit [Fintype V] in
private lemma neg8IntProjector_nonadj {u v : V} (hne : u ≠ v) (h : ¬ G.Adj u v) :
    neg8IntProjector G u v = 1 := by
  simp only [neg8IntProjector, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, onesMatrix_apply, smul_eq_mul,
    hne, h, ↓reduceIte]
  norm_num

/-- **Involution Exclusion (`IsMooreGraph G 57`, Higman / Aschbacher 1971)**. -/
theorem IsMooreGraph.no_involution (hG : IsMooreGraph G 57) (g : G ≃g G) :
    orderOf g ≠ 2 := by
  intro hg
  have hg2 : g ^ 2 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg_ne : g ≠ 1 := by intro h1; rw [h1, orderOf_one] at hg; norm_num at hg
  have hpart := hG.involution_vertex_partition hg2
  have ha1_le := hG.a1_le_500 g
  have hc2 : ((975 : ℤ) : ZMod 2) ≠ 0 := fun h => nomatch h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbrauer := hG.neg8_prime_brauer_rank (p := 2) hc2 g hg2
  set F : Finset V := fixSet g
  have ha0_def : a0 g = F.card := rfl
  have hclosed : IsGeodeticallyClosed G F := hG.fixSet_geodeticallyClosed g
  have hlt : F.card < 3250 := fixSet_card_lt_of_ne_one hG hg_ne
  rw [ha0_def] at hpart hbrauer
  rcases hG.geodetic_closed_classification hclosed hlt with
    hle2 | ⟨c, hcF, hF_card, hleaves⟩ | ⟨r, hr_cases, hF_card, hreg⟩
  · have hsum_le : ∑ u ∈ F, internalDeg G F u ≤ ∑ _u ∈ F, F.card :=
      Finset.sum_le_sum (fun u _ => Finset.card_filter_le _ _)
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    have hmul_le : F.card * F.card ≤ 4 := by nlinarith
    omega
  · set k : ℕ := internalDeg G F c
    have hk_le : k ≤ 57 := by
      have hle := Finset.card_le_card (show F.filter (fun v => G.Adj c v) ⊆ G.neighborFinset c from
        fun v hv => (SimpleGraph.mem_neighborFinset G c v).mpr (Finset.mem_filter.mp hv).2)
      rw [G.card_neighborFinset_eq_degree, hG.regular c] at hle
      exact hle
    let L : Finset V := F.erase c
    have hL_card : L.card = k := by
      have her := Finset.card_erase_of_mem hcF
      change L.card = F.card - 1 at her
      omega
    have hsum_deg : ∑ u ∈ F, internalDeg G F u = 2 * k := by
      rw [← Finset.add_sum_erase F (fun u => internalDeg G F u) hcF]
      have hleaf_ones : ∑ u ∈ L, internalDeg G F u = ∑ _u ∈ L, 1 :=
        Finset.sum_congr rfl (fun u hu =>
          (hleaves u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).2)
      change k + ∑ u ∈ L, internalDeg G F u = 2 * k
      rw [hleaf_ones, Finset.sum_const, smul_eq_mul, mul_one, hL_card]; ring
    have hk_ge : 49 ≤ k := by omega
    set Np : Matrix V V (ZMod 2) := (neg8IntProjector G).map (Int.cast : ℤ → ZMod 2)
    set Np_F := fixedSubmatrix g.toEquiv Np
    let incl : {x : V // x ∈ L} → {x : V // g.toEquiv x = x} :=
      fun x => ⟨x.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase x.2)).2⟩
    have hrk_sub := finrank_range_submatrix_le Np_F incl
      (fun x₁ x₂ h => Subtype.ext (congr_arg (fun z => z.1) h))
    let M_L := Np_F.submatrix incl incl
    have hML_diag : ∀ i : {x : V // x ∈ L}, M_L i i = 0 := fun i => by
      change Np i.1 i.1 = 0
      dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_diag]; rfl
    have hML_off : ∀ i j : {x : V // x ∈ L}, i ≠ j → M_L i j = 1 := fun i j hij => by
      change Np i.1 j.1 = 1
      have hval_ne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have hic := (hleaves i.1 (Finset.mem_of_mem_erase i.2) (Finset.ne_of_mem_erase i.2)).1
      have hjc := (hleaves j.1 (Finset.mem_of_mem_erase j.2) (Finset.ne_of_mem_erase j.2)).1
      have hnot_adj : ¬ G.Adj i.1 j.1 := hG.triangle_free (G.adj_symm hic) hjc
      dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_nonadj hval_ne hnot_adj]; rfl
    have hrk_ML := offDiagOnes_finrank_ge M_L hML_diag hML_off
    rw [Fintype.card_coe, hL_card] at hrk_ML
    set rk : ℕ := Module.finrank (ZMod 2) (LinearMap.range Np_F.mulVecLin)
    have hrk_ge : k ≤ rk + 1 := le_trans hrk_ML (Nat.add_le_add_right hrk_sub 1)
    omega
  · have hsum_deg : ∑ u ∈ F, internalDeg G F u = F.card * r := by
      rw [Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul]
    rcases hr_cases with rfl | rfl | rfl <;> omega

/-- **Odd Group Order Theorem (`IsMooreGraph G 57`, Higman / Aschbacher 1971)**:
any finite group injecting into `G ≃g G` (and in particular `G ≃g G` itself) has odd cardinality. -/
theorem IsMooreGraph.odd_card_aut (hG : IsMooreGraph G 57) [Fintype (G ≃g G)] :
    Odd (Fintype.card (G ≃g G)) := by
  rw [Nat.odd_iff]; by_contra hnot
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 (by omega : 2 ∣ Fintype.card (G ≃g G))
  exact hG.no_involution g hg

theorem IsMooreGraph.odd_natCard_aut (hG : IsMooreGraph G 57) :
    Odd (Nat.card (G ≃g G)) := by
  classical
  have : Fintype (G ≃g G) :=
    Fintype.ofInjective (fun g : G ≃g G => g.toEquiv)
      (fun g₁ g₂ h => by ext x; exact Equiv.congr_fun h x)
  rw [Nat.card_eq_fintype_card]
  exact hG.odd_card_aut

/-- **Order-`7` Brauer Displacement Law (`arXiv:2606.29183`)**:
every order-`7` automorphism `g` of a degree-`57` Moore graph fixes an induced star
(`a0 g % 7 = 2`, `2 ≤ a0 g`) and satisfies `a1 G g = 7 * a0 g + 35`. -/
theorem IsMooreGraph.order7_brauer_displacement (hG : IsMooreGraph G 57) {g : G ≃g G}
    (hg : orderOf g = 7) :
    a1 G g = 7 * a0 g + 35 := by
  have hp7 : Nat.Prime 7 := by decide
  have hg7 : g ^ 7 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg_ne : g ≠ 1 := by intro h; rw [h, orderOf_one] at hg; norm_num at hg
  have hdvd_a0 := hG.prime_order_a0_dvd_sub hp7 g hg7
  set F : Finset V := fixSet g
  have ha0_def : a0 g = F.card := rfl
  have hlt : F.card < 3250 := fixSet_card_lt_of_ne_one hG hg_ne
  rw [ha0_def] at hdvd_a0 ⊢
  have hclosed : IsGeodeticallyClosed G F := hG.fixSet_geodeticallyClosed g
  have hstar : ∃ c ∈ F, ∀ u ∈ F, ∀ v ∈ F,
      G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (u ≠ c ∧ v = c) := by
    rcases hG.geodetic_closed_classification hclosed hlt with
      hle2 | ⟨c, hcF, _, hleaves⟩ | ⟨r, hr_cases, hF_card, _⟩
    · have hcard2 : F.card = 2 := by omega
      obtain ⟨c, ℓ, hcℓ, hF_pair⟩ := Finset.card_eq_two.mp hcard2
      have hcF : c ∈ F := by rw [hF_pair]; simp
      have hℓF : ℓ ∈ F := by rw [hF_pair]; simp
      have hadj_cℓ : G.Adj c ℓ := by
        by_contra hnot
        rcases hG.unique_common hcℓ hnot with ⟨w, ⟨hcw, hℓw⟩, _⟩
        have hwF : w ∈ F := hclosed hcF hℓF hcℓ hcw hℓw
        rw [hF_pair, Finset.mem_insert, Finset.mem_singleton] at hwF
        rcases hwF with rfl | rfl <;> [exact G.ne_of_adj hcw rfl; exact G.ne_of_adj hℓw rfl]
      refine ⟨c, hcF, fun u hu v hv => ?_⟩
      rw [hF_pair, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · simp
      · simp [hadj_cℓ, hcℓ.symm]
      · simp [G.adj_symm hadj_cℓ, hcℓ.symm]
      · simp [hcℓ.symm]
    · refine ⟨c, hcF, fun u hu v hv => ?_⟩
      by_cases huc : u = c
      · subst huc
        by_cases hvc : v = u
        · subst hvc; simp
        · simp [(hleaves v hv hvc).1, hvc]
      · by_cases hvc : v = c
        · subst hvc; simp [G.adj_symm (hleaves u hu huc).1, huc]
        · simp [hG.triangle_free (G.adj_symm (hleaves u hu huc).1) (hleaves v hv hvc).1,
            huc, hvc]
    · exfalso; rcases hr_cases with rfl | rfl | rfl <;> omega
  obtain ⟨c, hcF, hstar_adj⟩ := hstar
  have hc7 : ((975 : ℤ) : ZMod 7) ≠ 0 := fun h => nomatch h
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  have hbrauer := hG.neg8_prime_brauer_rank (p := 7) hc7 g hg7
  rw [ha0_def] at hbrauer
  set Np : Matrix V V (ZMod 7) := (neg8IntProjector G).map (Int.cast : ℤ → ZMod 7)
  set Np_F := fixedSubmatrix g.toEquiv Np
  let F_sub := {x : V // g.toEquiv x = x}
  let c_sub : F_sub := ⟨c, (Finset.mem_filter.mp hcF).2⟩
  let w : F_sub → ZMod 7 := fun x => if x.1 = c then 1 else -1
  have hNpF_entry : ∀ x y : F_sub, Np_F x y = w x * w y := by
    intro x y
    have hadj_iff := hstar_adj x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      y.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
    change Np x.1 y.1 = w x * w y
    by_cases hxc : x.1 = c <;> by_cases hyc : y.1 = c
    · have hxy : x.1 = y.1 := hxc.trans hyc.symm
      dsimp only [Np]; rw [Matrix.map_apply, hxy, neg8IntProjector_diag]
      simp only [w, hxc, hyc, ↓reduceIte]; rfl
    · have hadj : G.Adj x.1 y.1 := hadj_iff.mpr (Or.inl ⟨hxc, hyc⟩)
      dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_adj hadj]
      simp only [w, hxc, hyc, ↓reduceIte]; rfl
    · have hadj : G.Adj x.1 y.1 := hadj_iff.mpr (Or.inr ⟨hxc, hyc⟩)
      dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_adj hadj]
      simp only [w, hxc, hyc, ↓reduceIte]; rfl
    · have hnot : ¬ G.Adj x.1 y.1 := by rw [hadj_iff]; simp [hxc, hyc]
      by_cases hxy : x.1 = y.1
      · dsimp only [Np]; rw [Matrix.map_apply, hxy, neg8IntProjector_diag]
        simp only [w, hxc, hyc, ↓reduceIte, neg_mul_neg, mul_one]; rfl
      · dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_nonadj hxy hnot]
        simp only [w, hxc, hyc, ↓reduceIte, neg_mul_neg, mul_one]; rfl
  let smulW : ZMod 7 →ₗ[ZMod 7] (F_sub → ZMod 7) :=
    { toFun := fun a => a • w, map_add' := fun a b => add_smul a b w,
      map_smul' := fun a b => by simp [mul_smul] }
  have hrange_w : LinearMap.range Np_F.mulVecLin = LinearMap.range smulW := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      refine LinearMap.mem_range.mpr ⟨∑ y : F_sub, w y * u y, ?_⟩; ext x
      simp only [smulW, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, hNpF_entry, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    · rintro _ ⟨a, rfl⟩
      refine LinearMap.mem_range.mpr ⟨fun y => if y = c_sub then a else 0, ?_⟩; ext x
      simp only [smulW, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, hNpF_entry, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single c_sub]
      · simp [show w c_sub = 1 by simp [w, c_sub], mul_comm]
      · intro y _ hy; simp [hy]
      · intro habs; exact False.elim (habs (Finset.mem_univ c_sub))
  have hker_w : LinearMap.ker smulW = ⊥ := by
    ext a; simp only [LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨fun ha => by
      have hc1 := congr_fun ha c_sub
      simpa [smulW, w, c_sub] using hc1, fun h => by subst h; exact map_zero smulW⟩
  have hrk1 : Module.finrank (ZMod 7) (LinearMap.range Np_F.mulVecLin) = 1 := by
    rw [hrange_w]
    have hrn := LinearMap.finrank_range_add_finrank_ker smulW
    rwa [hker_w, finrank_bot, add_zero, Module.finrank_self (ZMod 7)] at hrn
  rw [hrk1] at hbrauer; omega

/-- **Unconditional Order-`7` Six-Case Theorem (`IsMooreGraph G 57`)**:
discharging the Brauer hypothesis `a1 = 7 * a0 + 35` in `IsMooreGraph.order7_a0_six_cases`
proves unconditionally that every order-`7` automorphism has `a0 g ∈ {2, 9, 16, 23, 30, 37}`. -/
theorem IsMooreGraph.order7_a0_unconditional (hG : IsMooreGraph G 57) {g : G ≃g G}
    (hg : orderOf g = 7) :
    a0 g ∈ ({2, 9, 16, 23, 30, 37} : Finset ℕ) := by
  have hp7 : Nat.Prime 7 := by decide
  have hg7 : g ^ 7 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg_ne : g ≠ 1 := by intro h; rw [h, orderOf_one] at hg; norm_num at hg
  have hdvd_a0 := hG.prime_order_a0_dvd_sub hp7 g hg7
  set F : Finset V := fixSet g
  have ha0_def : a0 g = F.card := rfl
  have hlt : F.card < 3250 := fixSet_card_lt_of_ne_one hG hg_ne
  have hclosed : IsGeodeticallyClosed G F := hG.fixSet_geodeticallyClosed g
  have hex_star : ∃ c ∈ F, F.erase c ⊆ G.neighborFinset c := by
    rw [ha0_def] at hdvd_a0
    rcases hG.geodetic_closed_classification hclosed hlt with
      hle2 | ⟨c, hcF, _, hleaves⟩ | ⟨r, hr_cases, hF_card, _⟩
    · have hcard2 : F.card = 2 := by omega
      obtain ⟨c, ℓ, hcℓ, hF_pair⟩ := Finset.card_eq_two.mp hcard2
      have hcF : c ∈ F := by rw [hF_pair]; simp
      have hℓF : ℓ ∈ F := by rw [hF_pair]; simp
      have hadj_cℓ : G.Adj c ℓ := by
        by_contra hnot
        rcases hG.unique_common hcℓ hnot with ⟨w, ⟨hcw, hℓw⟩, _⟩
        have hwF : w ∈ F := hclosed hcF hℓF hcℓ hcw hℓw
        rw [hF_pair, Finset.mem_insert, Finset.mem_singleton] at hwF
        rcases hwF with rfl | rfl <;> [exact G.ne_of_adj hcw rfl; exact G.ne_of_adj hℓw rfl]
      refine ⟨c, hcF, fun u hu => ?_⟩
      rcases Finset.mem_erase.mp hu with ⟨huc, huF⟩
      rw [hF_pair, Finset.mem_insert, Finset.mem_singleton] at huF
      rcases huF with rfl | rfl
      · exact False.elim (huc rfl)
      · exact (SimpleGraph.mem_neighborFinset G c u).mpr hadj_cℓ
    · refine ⟨c, hcF, fun u hu => ?_⟩
      exact (SimpleGraph.mem_neighborFinset G c u).mpr
        (hleaves u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).1
    · exfalso; rcases hr_cases with rfl | rfl | rfl <;> omega
  obtain ⟨c, hcF, hstar_c⟩ := hex_star
  have hcard2 : (dispSet G g 2).card = a1 G g := by
    have hc := (hG.a0_a1_pow_coprime g (m := 7) (t := 2) (by norm_num) hg7 (by decide)).2
    simpa only [a1, dispSet, pow_one] using hc
  have hcard3 : (dispSet G g 3).card = a1 G g := by
    have hc := (hG.a0_a1_pow_coprime g (m := 7) (t := 3) (by norm_num) hg7 (by decide)).2
    simpa only [a1, dispSet, pow_one] using hc
  have hmod : a0 g % 7 = 2 := by rw [ha0_def] at hdvd_a0 ⊢; omega
  exact hG.order7_a0_six_cases g hg7 hcF hstar_c hcard2 hcard3 hmod
    (hG.order7_brauer_displacement hg)

/-- **Order-`19` Brauer Displacement Law (`arXiv:2606.29183`)**. -/
theorem IsMooreGraph.order19_brauer_displacement (hG : IsMooreGraph G 57) {g : G ≃g G}
    (hg : orderOf g = 19) :
    a0 g = 1 ∧ a1 G g = 57 := by
  have hp19 : Nat.Prime 19 := by decide
  have hg19 : g ^ 19 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg_ne : g ≠ 1 := by intro h; rw [h, orderOf_one] at hg; norm_num at hg
  have hdvd_a0 := hG.prime_order_a0_dvd_sub hp19 g hg19
  have hdvd_deg := fun {u : V} (hu : u ∈ fixSet g) =>
    hG.prime_order_internalDeg_dvd_sub hp19 g hg19 hu
  set F : Finset V := fixSet g
  have ha0_def : a0 g = F.card := rfl
  have hlt : F.card < 3250 := fixSet_card_lt_of_ne_one hG hg_ne
  rw [ha0_def] at hdvd_a0
  have hclosed : IsGeodeticallyClosed G F := hG.fixSet_geodeticallyClosed g
  have ha0_eq1 : a0 g = 1 := by
    rw [ha0_def]
    rcases hG.geodetic_closed_classification hclosed hlt with
      hle2 | ⟨c, hcF, _, hleaves⟩ | ⟨r, hr_cases, hF_card, hreg⟩
    · omega
    · by_cases hcard_le2 : F.card ≤ 2
      · omega
      · obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (show 0 < (F.erase c).card by
          have her := Finset.card_erase_of_mem hcF; omega)
        have hℓ1 := (hleaves ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ)).2
        have hdvd1 := hdvd_deg (Finset.mem_of_mem_erase hℓ); omega
    · rcases hr_cases with rfl | rfl | rfl
      · obtain ⟨u, huF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
        have hur := hreg u huF; have hdvdr := hdvd_deg huF; omega
      · obtain ⟨u, huF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
        have hur := hreg u huF; have hdvdr := hdvd_deg huF; omega
      · obtain ⟨u, huF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
        have hur := hreg u huF; have hdvdr := hdvd_deg huF; omega
  have hc19 : ((975 : ℤ) : ZMod 19) ≠ 0 := fun h => nomatch h
  have : Fact (Nat.Prime 19) := ⟨hp19⟩
  have hbrauer := hG.neg8_prime_brauer_rank (p := 19) hc19 g hg19
  set Np : Matrix V V (ZMod 19) := (neg8IntProjector G).map (Int.cast : ℤ → ZMod 19)
  set Np_F := fixedSubmatrix g.toEquiv Np
  have hcardF : Fintype.card {x : V // g.toEquiv x = x} = 1 := by
    rw [card_fixedSubtype_eq_a0, ha0_eq1]
  have hNpF_zero : Np_F = 0 := by
    ext x y; have hxy : x = y := Fintype.card_le_one_iff.mp hcardF.le x y; subst hxy
    change Np x.1 x.1 = 0
    dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_diag]; rfl
  have hrk0 : Module.finrank (ZMod 19) (LinearMap.range Np_F.mulVecLin) = 0 := by
    rw [hNpF_zero, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]
  rw [ha0_eq1, hrk0] at hbrauer; exact ⟨ha0_eq1, by omega⟩

/-- **Order-`13` Brauer Displacement Law (`arXiv:2606.29183`)**. -/
theorem IsMooreGraph.order13_brauer_displacement (hG : IsMooreGraph G 57) {g : G ≃g G}
    (hg : orderOf g = 13) :
    a0 g = 0 ∧ a1 G g = 65 := by
  have hp13 : Nat.Prime 13 := by decide
  have hg13 : g ^ 13 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg_ne : g ≠ 1 := by intro h; rw [h, orderOf_one] at hg; norm_num at hg
  have hdvd_a0 := hG.prime_order_a0_dvd_sub hp13 g hg13
  have hdvd_deg := fun {u : V} (hu : u ∈ fixSet g) =>
    hG.prime_order_internalDeg_dvd_sub hp13 g hg13 hu
  set F : Finset V := fixSet g
  have ha0_def : a0 g = F.card := rfl
  have hlt : F.card < 3250 := fixSet_card_lt_of_ne_one hG hg_ne
  rw [ha0_def] at hdvd_a0
  have hclosed : IsGeodeticallyClosed G F := hG.fixSet_geodeticallyClosed g
  have ha0_eq0 : a0 g = 0 := by
    rw [ha0_def]
    rcases hG.geodetic_closed_classification hclosed hlt with
      hle2 | ⟨c, hcF, _, hleaves⟩ | ⟨r, hr_cases, hF_card, hreg⟩
    · omega
    · by_cases hcard_le2 : F.card ≤ 2
      · omega
      · obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (show 0 < (F.erase c).card by
          have her := Finset.card_erase_of_mem hcF; omega)
        have hℓ1 := (hleaves ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ)).2
        have hdvd1 := hdvd_deg (Finset.mem_of_mem_erase hℓ); omega
    · rcases hr_cases with rfl | rfl | rfl
      · obtain ⟨u, huF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
        have hur := hreg u huF; have hdvdr := hdvd_deg huF; omega
      · obtain ⟨u, huF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
        have hur := hreg u huF; have hdvdr := hdvd_deg huF; omega
      · obtain ⟨u, huF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
        have hur := hreg u huF; have hdvdr := hdvd_deg huF; omega
  have hc13 : ((750 : ℤ) : ZMod 13) ≠ 0 := fun h => nomatch h
  have : Fact (Nat.Prime 13) := ⟨hp13⟩
  have hbrauer := hG.comp7_prime_brauer_rank (p := 13) hc13 g hg13
  set Mp : Matrix V V (ZMod 13) := (comp7IntProjector G).map (Int.cast : ℤ → ZMod 13)
  set Mp_F := fixedSubmatrix g.toEquiv Mp
  have hcardF : Fintype.card {x : V // g.toEquiv x = x} = 0 := by
    rw [card_fixedSubtype_eq_a0, ha0_eq0]
  have hrk0 : Module.finrank (ZMod 13) (LinearMap.range Mp_F.mulVecLin) = 0 := by
    have hle := Submodule.finrank_le (LinearMap.range Mp_F.mulVecLin)
    rw [Module.finrank_pi, hcardF] at hle; omega
  rw [ha0_eq0, hrk0] at hbrauer; exact ⟨ha0_eq0, by omega⟩

/-- **Order-`11` Brauer Displacement Law (`arXiv:2606.29183`)**. -/
theorem IsMooreGraph.order11_brauer_displacement (hG : IsMooreGraph G 57) {g : G ≃g G}
    (hg : orderOf g = 11) :
    a0 g = 5 ∧ a1 G g = 55 := by
  have hp11 : Nat.Prime 11 := by decide
  have hg11 : g ^ 11 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg_ne : g ≠ 1 := by intro h; rw [h, orderOf_one] at hg; norm_num at hg
  have hdvd_a0 := hG.prime_order_a0_dvd_sub hp11 g hg11
  have hdvd_deg := fun {u : V} (hu : u ∈ fixSet g) =>
    hG.prime_order_internalDeg_dvd_sub hp11 g hg11 hu
  set F : Finset V := fixSet g
  have ha0_def : a0 g = F.card := rfl
  have hlt : F.card < 3250 := fixSet_card_lt_of_ne_one hG hg_ne
  rw [ha0_def] at hdvd_a0
  have hclosed : IsGeodeticallyClosed G F := hG.fixSet_geodeticallyClosed g
  have ha0_reg : a0 g = 5 ∧ ∀ u ∈ F, internalDeg G F u = 2 := by
    rw [ha0_def]
    rcases hG.geodetic_closed_classification hclosed hlt with
      hle2 | ⟨c, hcF, _, hleaves⟩ | ⟨r, hr_cases, hF_card, hreg⟩
    · exfalso; omega
    · exfalso
      by_cases hcard_le2 : F.card ≤ 2
      · omega
      · obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (show 0 < (F.erase c).card by
          have her := Finset.card_erase_of_mem hcF; omega)
        have hℓ1 := (hleaves ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ)).2
        have hdvd1 := hdvd_deg (Finset.mem_of_mem_erase hℓ); omega
    · rcases hr_cases with rfl | rfl | rfl
      · exact ⟨by omega, hreg⟩
      · exfalso
        obtain ⟨u, huF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
        have hur := hreg u huF; have hdvdr := hdvd_deg huF; omega
      · exfalso
        obtain ⟨u, huF⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
        have hur := hreg u huF; have hdvdr := hdvd_deg huF; omega
  rcases ha0_reg with ⟨ha0_eq5, hreg2⟩
  have hc11 : ((975 : ℤ) : ZMod 11) ≠ 0 := fun h => nomatch h
  have : Fact (Nat.Prime 11) := ⟨hp11⟩
  have hbrauer := hG.neg8_prime_brauer_rank (p := 11) hc11 g hg11
  set Np : Matrix V V (ZMod 11) := (neg8IntProjector G).map (Int.cast : ℤ → ZMod 11)
  set Np_F := fixedSubmatrix g.toEquiv Np
  let F_sub := {x : V // g.toEquiv x = x}
  have hcardF : Fintype.card F_sub = 5 := by
    dsimp only [F_sub]; rw [card_fixedSubtype_eq_a0, ha0_eq5]
  let AF : Matrix F_sub F_sub (ZMod 11) :=
    Matrix.of fun x y => if G.Adj x.1 y.1 then 1 else 0
  let JF : Matrix F_sub F_sub (ZMod 11) := onesMatrix F_sub (ZMod 11)
  have hdeg_Fsub : ∀ x : F_sub,
      (Finset.univ.filter (fun z : F_sub => G.Adj x.1 z.1)).card = 2 := by
    intro x
    have hbij : (Finset.univ.filter (fun z : F_sub => G.Adj x.1 z.1)).card =
        (F.filter (fun v : V => G.Adj x.1 v)).card := by
      refine Finset.card_bij (fun z _ => z.1)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩,
          (Finset.mem_filter.mp hz).2⟩)
        (fun z₁ _ z₂ _ h => Subtype.ext h) (fun v hv => ?_)
      rw [Finset.mem_filter] at hv
      exact ⟨⟨v, (Finset.mem_filter.mp hv.1).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩
    rw [hbij]; exact hreg2 x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
  have hAF_sq : AF * AF = (1 : Matrix F_sub F_sub (ZMod 11)) + JF - AF := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      AF, JF, Matrix.of_apply, onesMatrix_apply]
    have hcnt : (∑ z : F_sub, (if G.Adj x.1 z.1 then (1 : ZMod 11) else 0) *
        (if G.Adj z.1 y.1 then 1 else 0)) =
        ((Finset.univ.filter (fun z : F_sub => G.Adj x.1 z.1 ∧ G.Adj z.1 y.1)).card : ZMod 11) := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h1 : G.Adj x.1 z.1 <;> by_cases h2 : G.Adj z.1 y.1 <;> simp [h1, h2]
    rw [hcnt]
    by_cases hxy : x = y
    · subst hxy
      have heq_f : (Finset.univ.filter (fun z : F_sub => G.Adj x.1 z.1 ∧ G.Adj z.1 x.1)) =
          Finset.univ.filter (fun z : F_sub => G.Adj x.1 z.1) := by ext z; simp [G.adj_comm]
      have hloop : ¬ G.Adj x.1 x.1 := fun h => G.ne_of_adj h rfl
      rw [heq_f, hdeg_Fsub x]
      simp only [hloop, ↓reduceIte]; rfl
    · have hval_ne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      by_cases hadj : G.Adj x.1 y.1
      · have hemp : (Finset.univ.filter (fun z : F_sub => G.Adj x.1 z.1 ∧ G.Adj z.1 y.1)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro z hz; rw [Finset.mem_filter] at hz
          exact hG.triangle_free hz.2.1 hz.2.2 hadj
        rw [hemp]; simp [hxy, hadj]
      · rcases hG.unique_common hval_ne hadj with ⟨w, ⟨hxw, hyw⟩, hw_uniq⟩
        have hwF := hclosed (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩) hval_ne hxw hyw
        let w_sub : F_sub := ⟨w, (Finset.mem_filter.mp hwF).2⟩
        have hsing : (Finset.univ.filter (fun z : F_sub => G.Adj x.1 z.1 ∧ G.Adj z.1 y.1)) =
            {w_sub} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hxz, hzy⟩ => Subtype.ext (hw_uniq z.1 ⟨hxz, G.adj_symm hzy⟩),
            by rintro rfl; exact ⟨hxw, G.adj_symm hyw⟩⟩
        rw [hsing]; simp [hxy, hadj]
  have hAF_JF : AF * JF = (2 : ZMod 11) • JF := by
    ext x y; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, AF, JF, Matrix.of_apply,
      onesMatrix_apply, mul_one]
    rw [show (∑ z : F_sub, if G.Adj x.1 z.1 then (1 : ZMod 11) else 0) =
      ((Finset.univ.filter (fun z : F_sub => G.Adj x.1 z.1)).card : ZMod 11) by
        rw [Finset.card_filter]; push_cast; rfl, hdeg_Fsub x]; rfl
  have hJF_AF : JF * AF = (2 : ZMod 11) • JF := by
    ext x y; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, AF, JF, Matrix.of_apply,
      onesMatrix_apply, one_mul]
    rw [show (∑ z : F_sub, if G.Adj z.1 y.1 then (1 : ZMod 11) else 0) =
      ((Finset.univ.filter (fun z : F_sub => G.Adj y.1 z.1)).card : ZMod 11) by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl (fun z _ => by simp [G.adj_comm]), hdeg_Fsub y]; rfl
  have hJF_sq : JF * JF = (5 : ZMod 11) • JF := by
    ext x y; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, JF, onesMatrix_apply,
      mul_one, Finset.sum_const, Finset.card_univ, hcardF]; rfl
  have hNpF_eq : Np_F = (4 : ZMod 11) • (1 : Matrix F_sub F_sub (ZMod 11)) + AF + JF := by
    ext x y
    change Np x.1 y.1 =
      (4 : ZMod 11) * (if x = y then 1 else 0) + (if G.Adj x.1 y.1 then 1 else 0) + 1
    by_cases hxy : x = y
    · subst hxy
      have hloop : ¬ G.Adj x.1 x.1 := fun h => G.ne_of_adj h rfl
      dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_diag]
      simp only [hloop, ↓reduceIte]; rfl
    · have hval_ne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      by_cases hadj : G.Adj x.1 y.1
      · dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_adj hadj]
        simp only [hxy, hadj, ↓reduceIte]; rfl
      · dsimp only [Np]; rw [Matrix.map_apply, neg8IntProjector_nonadj hval_ne hadj]
        simp only [hxy, hadj, ↓reduceIte]; rfl
  have hNpF_sq : Np_F * Np_F = (7 : ZMod 11) • Np_F := by
    rw [hNpF_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hAF_sq, hAF_JF, hJF_AF, hJF_sq, smul_smul, smul_add]
    ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hc17 : (17 : ZMod 11) = 7 * 4 := rfl
    have hc18 : (18 : ZMod 11) = 7 * 1 := rfl
    linear_combination (1 : Matrix F_sub F_sub (ZMod 11)) x y * hc17 + JF x y * hc18
  let EF : Matrix F_sub F_sub (ZMod 11) := (8 : ZMod 11) • Np_F
  have h8_ne : (8 : ZMod 11) ≠ 0 := fun h => nomatch h
  have hEF_idem : EF * EF = EF := by
    dsimp only [EF]; rw [Matrix.smul_mul, Matrix.mul_smul, hNpF_sq, smul_smul, smul_smul]
    rw [show (8 : ZMod 11) * (8 : ZMod 11) * (7 : ZMod 11) = (8 : ZMod 11) from rfl]
  have hEF_tr := idempotent_trace_eq_finrank_range EF hEF_idem
  rw [scale_range_mulVecLin (8 : ZMod 11) h8_ne Np_F] at hEF_tr
  have hNpF_tr : Np_F.trace = (3 : ZMod 11) := by
    rw [hNpF_eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, AF, JF, Matrix.of_apply, onesMatrix_apply, smul_eq_mul, ↓reduceIte]
    have hdiag_const : ∀ x : F_sub,
        (4 : ZMod 11) * 1 + (if G.Adj x.1 x.1 then 1 else 0) + 1 = (5 : ZMod 11) := fun x => by
      have hloop : ¬ G.Adj x.1 x.1 := fun h => G.ne_of_adj h rfl
      simp only [hloop, ↓reduceIte]; rfl
    rw [Finset.sum_congr rfl (fun x _ => hdiag_const x), Finset.sum_const, Finset.card_univ,
      hcardF]; rfl
  set rk : ℕ := Module.finrank (ZMod 11) (LinearMap.range Np_F.mulVecLin)
  have hrk_cast : (rk : ZMod 11) = (2 : ZMod 11) := by
    rw [← hEF_tr]; dsimp only [EF]; rw [Matrix.trace_smul, smul_eq_mul, hNpF_tr]; rfl
  have hrk_le : rk ≤ 5 := by
    have hle := Submodule.finrank_le (LinearMap.range Np_F.mulVecLin)
    rwa [Module.finrank_pi, hcardF] at hle
  have hrk_eq2 : rk = 2 := by
    have hcases_rk : rk = 0 ∨ rk = 1 ∨ rk = 2 ∨ rk = 3 ∨ rk = 4 ∨ rk = 5 := by omega
    rcases hcases_rk with h | h | h | h | h | h
    · exfalso; rw [h] at hrk_cast; exact nomatch hrk_cast
    · exfalso; rw [h] at hrk_cast; exact nomatch hrk_cast
    · exact h
    · exfalso; rw [h] at hrk_cast; exact nomatch hrk_cast
    · exfalso; rw [h] at hrk_cast; exact nomatch hrk_cast
    · exfalso; rw [h] at hrk_cast; exact nomatch hrk_cast
  rw [ha0_eq5, hrk_eq2] at hbrauer; exact ⟨ha0_eq5, by omega⟩

end Moore57BrauerAndInvolutions

end TruthMines.Results.MooreGraphDegree57
