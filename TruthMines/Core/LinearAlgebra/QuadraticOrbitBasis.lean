/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Finite orbit bases for quadratic endomorphisms

Consolidates the existing orbit-basis argument for complex multiplication.
For an additive endomorphism satisfying a quadratic relation of negative
discriminant, finite families admit exact integral orbit expansions after
multiplication by positive integers. The independent doubled family is
`Sum.elim B (φ ∘ B)`; the denominator is the norm in Mathlib's quadratic algebra.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.LinearAlgebra

/-- The norm of nonzero integer coordinates is positive when the quadratic discriminant is negative. -/
theorem quadraticNorm_pos {t : ℤ} {q : ℕ} (hΔ : t ^ 2 - 4 * (q : ℤ) < 0)
    {u v : ℤ} (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < (⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm := by
  have hD_pos : 0 < 4 * (q : ℤ) - t ^ 2 := by omega
  have h4 : 4 * (⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm =
      (2 * u + t * v) ^ 2 + (4 * (q : ℤ) - t ^ 2) * v ^ 2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  by_contra! hle
  have hsq1 : 0 ≤ (2 * u + t * v) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ v ^ 2 := sq_nonneg _
  have hv2_0 : v ^ 2 = 0 := by nlinarith
  have hv0 : v = 0 := eq_zero_of_pow_eq_zero hv2_0
  have hu2_0 : (2 * u + t * v) ^ 2 = 0 := by
    rw [hv0] at h4 hle hsq1 ⊢
    linarith
  have h2u : 2 * u + t * v = 0 := eq_zero_of_pow_eq_zero hu2_0
  have hu0 : u = 0 := by rw [hv0] at h2u; omega
  rcases huv with hu | hv
  · exact hu hu0
  · exact hv hv0

private lemma quadratic_conjugate_kill {G : Type*} [AddCommGroup G] (φ : G →+ G)
    (t : ℤ) (q : ℕ) (hquad : ∀ x : G, φ (φ x) - t • φ x + (q : ℤ) • x = 0)
    (u v : ℤ) (X : G) :
    (u + t * v) • (u • X + v • φ X) - v • φ (u • X + v • φ X) =
      (⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm • X := by
  have hφ2 : φ (φ X) = t • φ X - (q : ℤ) • X := by
    have h := hquad X
    apply eq_sub_of_add_eq
    have h' : (φ (φ X) + (q : ℤ) • X) - t • φ X = φ (φ X) - t • φ X + (q : ℤ) • X := by abel
    exact sub_eq_zero.mp (h'.trans h)
  rw [map_add, map_zsmul, map_zsmul, hφ2, smul_add, smul_add, smul_sub, smul_sub]
  calc (u + t * v) • (u • X) + (u + t * v) • (v • φ X) -
        (v • (u • φ X) + (v • (v • (t • φ X)) - v • (v • ((q : ℤ) • X))))
      = ((u + t * v) * u) • X + ((u + t * v) * v) • φ X -
          ((v * u) • φ X + ((v * (v * t)) • φ X - (v * (v * (q : ℤ))) • X)) := by
          simp only [smul_smul]
    _ = (((u + t * v) * u + v * (v * (q : ℤ))) • X) +
          (((u + t * v) * v - v * u - v * (v * t)) • φ X) := by
          rw [add_zsmul, sub_zsmul, sub_zsmul]
          abel
    _ = (⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm • X := by
          have hc1 : (u + t * v) * u + v * (v * (q : ℤ)) =
              (⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm := by
            rw [QuadraticAlgebra.norm_def]; ring
          have hc2 : (u + t * v) * v - v * u - v * (v * t) = 0 := by ring
          rw [hc1, hc2, zero_zsmul, add_zero]

private lemma quadraticOrbit_singleton_indep {G : Type*} [AddCommGroup G] (φ : G →+ G)
    {t : ℤ} {q : ℕ} (hΔ : t ^ 2 - 4 * (q : ℤ) < 0)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + (q : ℤ) • x = 0)
    {P : G} (hP : ¬ IsOfFinAddOrder P) :
    LinearIndependent ℤ (Sum.elim (![P] : Fin 1 → G) (φ ∘ (![P] : Fin 1 → G))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  have hsum : g (.inl 0) • P + g (.inr 0) • φ P = 0 := by
    simpa [Function.comp_apply, Fintype.sum_sum_type] using hg
  set u := g (.inl 0)
  set v := g (.inr 0)
  have hkill := quadratic_conjugate_kill φ t q hquad u v P
  rw [hsum, smul_zero, map_zero, smul_zero, sub_zero] at hkill
  have hnorm0 : (⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm = 0 :=
    (injective_zsmul_iff_not_isOfFinAddOrder.mpr hP) (by simpa only [zero_zsmul] using hkill.symm)
  have huv0 : u = 0 ∧ v = 0 := by
    by_contra hnot
    have hor : u ≠ 0 ∨ v ≠ 0 := by
      by_cases hu : u = 0
      · exact Or.inr fun hv ↦ hnot ⟨hu, hv⟩
      · exact Or.inl hu
    exact (quadraticNorm_pos hΔ hor).ne' hnorm0
  rcases s with i | i <;> fin_cases i
  · exact huv0.1
  · exact huv0.2

private lemma quadraticOrbit_basis_step {G : Type*} [AddCommGroup G] (φ : G →+ G)
    {t : ℤ} {q : ℕ} (hΔ : t ^ 2 - 4 * (q : ℤ) < 0)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + (q : ℤ) • x = 0)
    {R : ℕ} (hR : 0 < R) (B : Fin R → G)
    (hB_indep : LinearIndependent ℤ (Sum.elim B (φ ∘ B)))
    (X : G) :
    ∃ (R' : ℕ) (hR' : 0 < R') (B' : Fin R' → G),
      LinearIndependent ℤ (Sum.elim B' (φ ∘ B')) ∧
      B' ⟨0, hR'⟩ = B ⟨0, hR⟩ ∧
      (∀ a : Fin R, ∃ (c d : Fin R' → ℤ),
        B a = ∑ b : Fin R', (c b • B' b + d b • φ (B' b))) ∧
      (∃ (k : ℕ), 1 ≤ k ∧ ∃ (c d : Fin R' → ℤ),
        (k : ℤ) • X = ∑ b : Fin R', (c b • B' b + d b • φ (B' b))) := by
  classical
  by_cases h_ext : LinearIndependent ℤ (Sum.elim (Fin.snoc B X) (φ ∘ Fin.snoc B X))
  · refine ⟨R + 1, Nat.succ_pos R, Fin.snoc B X, h_ext, ?_, ?_, ?_⟩
    · simp [Fin.snoc, hR]; rfl
    · intro a
      refine ⟨Pi.single a.castSucc 1, 0, ?_⟩
      rw [Finset.sum_eq_single a.castSucc]
      · simp [Fin.snoc_castSucc]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · refine ⟨1, le_rfl, Pi.single (Fin.last R) 1, 0, ?_⟩
      rw [Nat.cast_one, one_zsmul, Finset.sum_eq_single (Fin.last R)]
      · simp [Fin.snoc_last]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · refine ⟨R, hR, B, hB_indep, rfl, ?_, ?_⟩
    · intro a
      refine ⟨Pi.single a 1, 0, ?_⟩
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Fintype.not_linearIndependent_iff] at h_ext
      obtain ⟨g, hg_sum, s₀, hs₀_ne⟩ := h_ext
      let u : ℤ := g (.inl (Fin.last R))
      let v : ℤ := g (.inr (Fin.last R))
      let c : Fin R → ℤ := fun a ↦ g (.inl a.castSucc)
      let d : Fin R → ℤ := fun a ↦ g (.inr a.castSucc)
      have hrel : (∑ a : Fin R, (c a • B a + d a • φ (B a))) + (u • X + v • φ X) = 0 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hg_sum
        simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at hg_sum
        rw [Finset.sum_add_distrib]
        simpa [u, v, c, d, add_assoc, add_left_comm, add_comm] using hg_sum
      have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
        by_contra hnot
        rw [not_or, Classical.not_not, Classical.not_not] at hnot
        obtain ⟨hu0, hv0⟩ := hnot
        have hB_rel : ∑ s : Fin R ⊕ Fin R,
            (Sum.elim c d s) • (Sum.elim B (φ ∘ B)) s = 0 := by
          rw [Fintype.sum_sum_type]
          have h0 : u • X + v • φ X = 0 := by rw [hu0, hv0, zero_zsmul, zero_zsmul, add_zero]
          rw [h0, add_zero, Finset.sum_add_distrib] at hrel
          simpa [Function.comp_apply] using hrel
        have hall0 := Fintype.linearIndependent_iff.mp hB_indep (Sum.elim c d) hB_rel
        apply hs₀_ne
        rcases s₀ with i | i
        · refine Fin.lastCases hu0 (fun a ↦ ?_) i
          exact hall0 (.inl a)
        · refine Fin.lastCases hv0 (fun a ↦ ?_) i
          exact hall0 (.inr a)
      have hk_pos : 0 < (⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm := quadraticNorm_pos hΔ huv_ne
      let k_nat : ℕ := ((⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm).toNat
      have hk_ge1 : 1 ≤ k_nat := by dsimp [k_nat]; omega
      have hk_cast : (k_nat : ℤ) = (⟨u, v⟩ : QuadraticAlgebra ℤ (-(q : ℤ)) t).norm :=
        Int.toNat_of_nonneg hk_pos.le
      have hX_eq : u • X + v • φ X = -(∑ a : Fin R, (c a • B a + d a • φ (B a))) :=
        eq_neg_of_add_eq_zero_right hrel
      have hkill := quadratic_conjugate_kill φ t q hquad u v X
      rw [hX_eq] at hkill
      let c' : Fin R → ℤ := fun a ↦ -((u + t * v) * c a + (q : ℤ) * v * d a)
      let d' : Fin R → ℤ := fun a ↦ -(u * d a - v * c a)
      refine ⟨k_nat, hk_ge1, c', d', ?_⟩
      rw [hk_cast, ← hkill]
      have hφ2_B : ∀ a : Fin R, φ (φ (B a)) = t • φ (B a) - (q : ℤ) • B a := by
        intro a
        have h := hquad (B a)
        apply eq_sub_of_add_eq
        have h' : (φ (φ (B a)) + (q : ℤ) • B a) - t • φ (B a) =
            φ (φ (B a)) - t • φ (B a) + (q : ℤ) • B a := by abel
        exact sub_eq_zero.mp (h'.trans h)
      rw [map_neg, smul_neg, smul_neg, sub_neg_eq_add, Finset.smul_sum, map_sum, Finset.smul_sum]
      calc -∑ x : Fin R, (u + t * v) • (c x • B x + d x • φ (B x)) +
            ∑ x : Fin R, v • φ (c x • B x + d x • φ (B x))
          = ∑ a : Fin R, (-((u + t * v) • (c a • B a + d a • φ (B a))) +
              v • φ (c a • B a + d a • φ (B a))) := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ a : Fin R, (c' a • B a + d' a • φ (B a)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [map_add, map_zsmul, map_zsmul, hφ2_B a, smul_add, smul_add, smul_sub, smul_sub]
              dsimp only [c', d']
              simp only [smul_smul]
              have hc_eq : (-((u + t * v) * c a + (q : ℤ) * v * d a)) • B a =
                  -(((u + t * v) * c a) • B a) - (v * (d a * (q : ℤ))) • B a := by
                have hr : -((u + t * v) * c a + (q : ℤ) * v * d a) =
                    -((u + t * v) * c a) - v * (d a * (q : ℤ)) := by ring
                rw [hr, sub_zsmul, neg_smul]; abel
              have hd_eq : (-(u * d a - v * c a)) • φ (B a) =
                  -(((u + t * v) * d a) • φ (B a)) + (v * c a) • φ (B a) +
                    (v * (d a * t)) • φ (B a) := by
                have hr : -(u * d a - v * c a) =
                    -((u + t * v) * d a) + v * c a + v * (d a * t) := by ring
                rw [hr, add_zsmul, add_zsmul, neg_smul]
              rw [hc_eq, hd_eq]
              abel

private lemma quadraticOrbit_comb_trans {G : Type*} [AddCommGroup G] (φ : G →+ G) (t : ℤ) (q : ℕ)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + (q : ℤ) • x = 0)
    {R R' : ℕ} (B : Fin R → G) (B' : Fin R' → G)
    (hB : ∀ a : Fin R, ∃ (u v : Fin R' → ℤ),
      B a = ∑ b : Fin R', (u b • B' b + v b • φ (B' b)))
    (c d : Fin R → ℤ) :
    ∃ (c' d' : Fin R' → ℤ),
      (∑ a : Fin R, (c a • B a + d a • φ (B a))) =
        ∑ b : Fin R', (c' b • B' b + d' b • φ (B' b)) := by
  choose u v huv using hB
  have hφ2 : ∀ b : Fin R', φ (φ (B' b)) = t • φ (B' b) - (q : ℤ) • B' b := by
    intro b
    have h := hquad (B' b)
    apply eq_sub_of_add_eq
    have h' : (φ (φ (B' b)) + (q : ℤ) • B' b) - t • φ (B' b) =
        φ (φ (B' b)) - t • φ (B' b) + (q : ℤ) • B' b := by abel
    exact sub_eq_zero.mp (h'.trans h)
  refine ⟨fun b ↦ ∑ a : Fin R, (c a * u a b - (q : ℤ) * d a * v a b),
    fun b ↦ ∑ a : Fin R, (c a * v a b + d a * (u a b + t * v a b)), ?_⟩
  have hterm : ∀ a : Fin R,
      c a • B a + d a • φ (B a) =
        ∑ b : Fin R',
          ((c a * u a b - (q : ℤ) * d a * v a b) • B' b +
            (c a * v a b + d a * (u a b + t * v a b)) • φ (B' b)) := by
    intro a
    rw [huv a, Finset.smul_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_add, map_zsmul, map_zsmul, hφ2 b, smul_add, smul_add, smul_sub, smul_sub]
    simp only [smul_smul]
    have hq_mul : (q : ℤ) * d a * v a b = d a * (v a b * (q : ℤ)) := by ring
    have ht_mul : d a * (t * v a b) = d a * (v a b * t) := by ring
    rw [hq_mul, sub_zsmul, add_zsmul, mul_add, add_zsmul, ht_mul]
    abel
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]

/-- A nontorsion point extends to a finite independent quadratic orbit basis capturing
positive multiples of a prescribed finite family. -/
theorem exists_quadraticOrbitBasis {G : Type*} [AddCommGroup G] (φ : G →+ G)
    {t : ℤ} {q : ℕ} (hΔ : t ^ 2 - 4 * (q : ℤ) < 0)
    (hquad : ∀ x : G, φ (φ x) - t • φ x + (q : ℤ) • x = 0)
    {P_base : G} (hP_base : ¬ IsOfFinAddOrder P_base)
    {m : ℕ} (S : Fin m → G) :
    ∃ (R : ℕ) (hR : 0 < R) (B : Fin R → G),
      LinearIndependent ℤ (Sum.elim B (φ ∘ B)) ∧
      B ⟨0, hR⟩ = P_base ∧
      ∀ j : Fin m, ∃ (k : ℕ), 1 ≤ k ∧ ∃ (c d : Fin R → ℤ),
        (k : ℤ) • S j = ∑ a : Fin R, (c a • B a + d a • φ (B a)) := by
  induction m with
  | zero =>
    exact ⟨1, Nat.one_pos, ![P_base], quadraticOrbit_singleton_indep φ hΔ hquad hP_base, rfl,
      fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨R, hR, B, hB_indep, hB0, hex_prev⟩ := ih (S ∘ Fin.castSucc)
    obtain ⟨R', hR', B', hB'_indep, hB'0, hB_to_B', hk_last, hkl_ge1, cl, dl, hlast_eq⟩ :=
      quadraticOrbit_basis_step φ hΔ hquad hR B hB_indep (S (Fin.last m))
    refine ⟨R', hR', B', hB'_indep, hB'0.trans hB0, fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · exact ⟨hk_last, hkl_ge1, cl, dl, hlast_eq⟩
    · obtain ⟨k₀, hk₀_ge1, c₀, d₀, hj₀_eq⟩ := hex_prev j₀
      obtain ⟨c', d', htr⟩ := quadraticOrbit_comb_trans φ t q hquad B B' hB_to_B' c₀ d₀
      exact ⟨k₀, hk₀_ge1, c', d', hj₀_eq.trans htr⟩

end TruthMines.Core.LinearAlgebra
