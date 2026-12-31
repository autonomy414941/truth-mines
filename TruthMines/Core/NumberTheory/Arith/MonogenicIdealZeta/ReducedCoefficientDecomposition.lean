-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalDecomposition

/-! The finite-place Möbius product and reduced global count decomposition. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open NumberField Polynomial IsDedekindDomain UniqueFactorizationMonoid Function
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K]

theorem globalIdealCount_eq_prod_of_subset (n : ℕ) (a : Fin (n - 1) → 𝓞 K)
    (c : 𝓞 K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (s : Finset (FinPlace K))
    (hs : (idealExponents m).support ⊆ s) :
    globalIdealCount K n a c m =
      ∏ v ∈ s, localIdealCount (PrimeDVR v) n
        (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
        (algebraMap (𝓞 K) (PrimeDVR v) c) (idealExponents m v) := by
  rw [globalIdealCount_eq_prod n a c hm]
  refine Finset.prod_subset hs fun v _ hv => ?_
  rw [Finsupp.notMem_support_iff.mp hv, localIdealCount_zero]

/-! ## Möbius deconvolution in prime-exponent coordinates -/

theorem prime_pow_dvd_iff_exponent (v : FinPlace K) (k : ℕ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    v.asIdeal ^ k ∣ m ↔ k ≤ idealExponents m v := by
  rw [idealExponents_apply hm]
  exact (FiniteMultiplicity.of_prime_left v.prime hm).pow_dvd_iff_le_multiplicity

/-- The single prime-power Möbius function. -/
def primeMoebius (k : ℕ) : ℤ := if k ≤ 1 then (-1) ^ k else 0

@[simp] theorem primeMoebius_zero : primeMoebius 0 = 1 := by decide
@[simp] theorem primeMoebius_one : primeMoebius 1 = -1 := by decide

theorem idealMoebius_eq_prod {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    UniqueFactorizationMonoid.moebius m = ∏ v ∈ (idealExponents m).support, primeMoebius (idealExponents m v) := by
  rw [idealMoebius_eq_finplace]
  simp only [hm, ↓reduceIte]
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    have he := (prime_pow_dvd_iff_exponent v 2 hm).mp hv
    have hs : v ∈ (idealExponents m).support := Finsupp.mem_support_iff.mpr (by omega)
    symm
    exact Finset.prod_eq_zero hs (by simp [primeMoebius, show ¬ idealExponents m v ≤ 1 by omega])
  · let e := idealExponents m
    have hc : Nat.card {v : FinPlace K // v.asIdeal ∣ m} = e.support.card := by
      let H : {v : FinPlace K // v.asIdeal ∣ m} ≃ e.support :=
        Equiv.subtypeEquivRight fun v => by
          change v.asIdeal ∣ m ↔ v ∈ (idealExponents m).support
          rw [← pow_one v.asIdeal, prime_pow_dvd_iff_exponent v 1 hm, Finsupp.mem_support_iff]
          omega
      rw [Nat.card_congr H, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hc]
    have h1 (v : FinPlace K) (hv : v ∈ e.support) : e v = 1 := by
      have hb : ¬ 2 ≤ e v := fun hh => h ⟨v, (prime_pow_dvd_iff_exponent v 2 hm).mpr hh⟩
      have hn := Finsupp.mem_support_iff.mp hv
      omega
    change (-1 : ℤ) ^ e.support.card = ∏ v ∈ e.support, primeMoebius (e v)
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun v hv => by rw [h1 v hv, primeMoebius_one])

theorem idealMoebius_eq_prod_of_subset {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (s : Finset (FinPlace K)) (hs : (idealExponents m).support ⊆ s) :
    UniqueFactorizationMonoid.moebius m = ∏ v ∈ s, primeMoebius (idealExponents m v) := by
  rw [idealMoebius_eq_prod hm]
  exact Finset.prod_subset hs fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, primeMoebius_zero]

/-- A box of subexponents supported on the prescribed ideal's prime factors. -/
def exponentBox (e : FinPlace K →₀ ℕ)
    (b : ∀ v : e.support, Fin (e v + 1)) : FinPlace K →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm (fun v : e.support => (b v : ℕ))).embDomain
    (Function.Embedding.subtype (fun v => v ∈ e.support))

omit [NumberField K] in
@[simp] theorem exponentBox_apply (e : FinPlace K →₀ ℕ)
    (b : ∀ v : e.support, Fin (e v + 1)) (v : e.support) :
    exponentBox e b v = (b v : ℕ) := by
  exact Finsupp.embDomain_apply_self _ _ v

omit [NumberField K] in
theorem exponentBox_eq_zero (e : FinPlace K →₀ ℕ)
    (b : ∀ v : e.support, Fin (e v + 1)) (v : FinPlace K) (hv : v ∉ e.support) :
    exponentBox e b v = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ v (by
    rintro ⟨w, rfl⟩
    exact hv w.2)

omit [NumberField K] in
theorem exponentBox_le (e : FinPlace K →₀ ℕ)
    (b : ∀ v : e.support, Fin (e v + 1)) : exponentBox e b ≤ e := by
  intro v
  by_cases hv : v ∈ e.support
  · exact (exponentBox_apply e b ⟨v,hv⟩).symm ▸ Nat.le_of_lt_succ (b ⟨v,hv⟩).isLt
  · rw [exponentBox_eq_zero e b v hv]
    exact Nat.zero_le _

/-- Ordered factor pairs of an ideal are precisely choices of the first
factor's exponent at each prime of its support. -/
def factorPairEquiv {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = m}
      ≃ (∀ v : (idealExponents m).support, Fin (idealExponents m v + 1)) := by
  let e := idealExponents m
  have hs (p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) //
        p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = m}) :
        idealExponents p.1.1 + idealExponents p.1.2 = e := by
    rw [← idealExponents_mul p.2.1 p.2.2.1, p.2.2.2]
  let f (p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) //
        p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = m})
      (v : e.support) : Fin (e v + 1) :=
    ⟨idealExponents p.1.1 v, by
      have h := DFunLike.congr_fun (hs p) (v : FinPlace K)
      simp only [Finsupp.add_apply] at h
      omega⟩
  let g (b : ∀ v : e.support, Fin (e v + 1)) :
      {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = m} :=
    ⟨(idealFromExponents (exponentBox e b), idealFromExponents (e - exponentBox e b)),
      idealFromExponents_ne_bot _, idealFromExponents_ne_bot _, by
        rw [← idealFromExponents_add, add_comm, tsub_add_cancel_of_le (exponentBox_le e b),
          idealFromExponents_exponents hm]⟩
  have hf (p) : exponentBox e (f p) = idealExponents p.1.1 := by
    ext v
    by_cases hv : v ∈ e.support
    · exact exponentBox_apply e (f p) ⟨v,hv⟩
    · have he := Finsupp.notMem_support_iff.mp hv
      have h := DFunLike.congr_fun (hs p) v
      simp only [Finsupp.add_apply, he] at h
      have hz : idealExponents p.1.1 v = 0 := by omega
      rw [exponentBox_eq_zero e (f p) v hv, hz]
  refine ⟨f, g, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · change idealFromExponents (exponentBox e (f p)) = p.1.1
      rw [hf, idealFromExponents_exponents p.2.1]
    · change idealFromExponents (e - exponentBox e (f p)) = p.1.2
      rw [hf, ← hs p, add_comm, add_tsub_cancel_right, idealFromExponents_exponents p.2.2.1]
  · intro b
    funext v
    apply Fin.ext
    change idealExponents (idealFromExponents (exponentBox e b)) v = _
    rw [idealExponents_from, exponentBox_apply]

theorem factorPair_first_exponent {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (b : ∀ v : (idealExponents m).support, Fin (idealExponents m v + 1))
    (v : (idealExponents m).support) :
    idealExponents ((factorPairEquiv hm).symm b).1.1 v = (b v : ℕ) := by
  change idealExponents (idealFromExponents (exponentBox (idealExponents m) b)) v = _
  rw [idealExponents_from, exponentBox_apply]

theorem factorPair_second_exponent {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (b : ∀ v : (idealExponents m).support, Fin (idealExponents m v + 1))
    (v : (idealExponents m).support) :
    idealExponents ((factorPairEquiv hm).symm b).1.2 v = idealExponents m v - (b v : ℕ) := by
  change idealExponents (idealFromExponents (idealExponents m - exponentBox (idealExponents m) b)) v = _
  rw [idealExponents_from, Finsupp.tsub_apply, exponentBox_apply]

theorem localMoebius_sum (N : ℕ → ℕ) (k : ℕ) :
    (∑ j : Fin (k + 1), primeMoebius j * (N (k - j) : ℤ)) =
      match k with
      | 0 => N 0
      | k + 1 => (N (k + 1) : ℤ) - N k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : (∑ i : Fin k, primeMoebius (i.succ.succ : ℕ) *
        (N (k + 1 - (i.succ.succ : ℕ)) : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [primeMoebius]
    rw [hrest]
    simp [sub_eq_add_neg]

theorem globalReducedIdealCoeff_eq_prod (n : ℕ) (a : Fin (n - 1) → 𝓞 K)
    (c : 𝓞 K) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    globalReducedIdealCoeff K n a c m =
      ∏ v ∈ (idealExponents m).support,
        localReducedIdealCoeff (PrimeDVR v) n
          (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
          (algebraMap (𝓞 K) (PrimeDVR v) c) (idealExponents m v) := by
  let e := idealExponents m
  let E := factorPairEquiv hm
  let N (v : e.support) (k : ℕ) :=
    localIdealCount (PrimeDVR v.1) n (fun i => algebraMap (𝓞 K) (PrimeDVR v.1) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v.1) c) k
  unfold globalReducedIdealCoeff
  rw [← E.symm.tsum_eq, tsum_fintype, ← Finset.prod_coe_sort _ (fun v : FinPlace K =>
    localReducedIdealCoeff (PrimeDVR v) n (fun i => algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) (e v))]
  calc
    _ = ∑ b : ∀ v : e.support, Fin (e v + 1),
        ∏ v : e.support, primeMoebius (b v) * (N v (e v - b v) : ℤ) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      let p := E.symm b
      have hp : idealExponents p.1.1 + idealExponents p.1.2 = e := by
        rw [← idealExponents_mul p.2.1 p.2.2.1, p.2.2.2]
      have h₁ : (idealExponents p.1.1).support ⊆ e.support :=
        Finsupp.support_mono (hp ▸ le_self_add)
      have h₂ : (idealExponents p.1.2).support ⊆ e.support :=
        Finsupp.support_mono (hp ▸ le_add_self)
      change UniqueFactorizationMonoid.moebius p.1.1 * (globalIdealCount K n a c p.1.2 : ℤ) = _
      rw [idealMoebius_eq_prod_of_subset p.2.1 _ h₁,
        globalIdealCount_eq_prod_of_subset n a c p.2.2.1 _ h₂,
        Nat.cast_prod, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [factorPair_first_exponent hm b v, factorPair_second_exponent hm b v]
    _ = ∏ v : e.support, ∑ j : Fin (e v + 1), primeMoebius j * (N v (e v - j) : ℤ) :=
      (Fintype.prod_sum fun (v : e.support) (j : Fin (e v + 1)) => primeMoebius j * (N v (e v - j) : ℤ)).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [localMoebius_sum]
      cases h : e v <;> rfl

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
