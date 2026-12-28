module

public import TruthMines.Results.InverseGaloisOverQ.ModPIrreducibility

/-!
# Inductive Uniformizer-`p` Valuation Subrings and Modular Irreducibility in Field Towers

This module develops an elementary, maximal-order-free localization package
`UniformizerValuation K p` on a characteristic-zero field `K` at a prime `p`:

* `A : Subring K` and `φ : A →+* ZMod p` satisfying:
  1. `ker_eq_mul_p`: `∀ a : A, φ a = 0 → ∃ b : A, (a : K) = (p : K) * (b : K)`,
  2. `exists_pow_p_mul`: `∀ x : K, ∃ (m : ℕ) (a : A), (p : K) ^ m * x = (a : K)`.
* **`monic_factors_in_subring`**: Gauss's lemma for monic polynomials `G₀ : A[X]` factored in
  `K[X]`, proved purely by `Nat.find` on `p`-power denominators and domain integrity of
  `(ZMod p)[X]`.
* **`irreducible_of_map`** & **`irreducible_deg18_of_two_primes`**: Single-prime and two-prime
  (`(1, 17)` + `(9, 9)`) irreducibility criteria over `K`.
* **`rat`** & **`adjoinRoot`**: Base valuation on `ℚ` and inductive lift to `AdjoinRoot F` at any
  simple root `r₀ : ZMod p` of `F₀ mod p`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Polynomial

/-! ## Section 1: Fraction Localization of a Subring Outside `ker ψ` -/

section LocalizeSubring

variable {K : Type*} [Field K] {p : ℕ} [Fact (Nat.Prime p)]

lemma subring_val_ne_zero_of_map_ne_zero {B : Subring K} (ψ : B →+* ZMod p) {s : B}
    (hs : ψ s ≠ 0) : (s : K) ≠ 0 := by
  intro h0
  apply hs
  have hs0 : s = 0 := Subtype.ext h0
  rw [hs0, map_zero]

/-- Localization of `B : Subring K` inside the field `K` at `{ s : B | ψ s ≠ 0 }`. -/
def locSubring (B : Subring K) (ψ : B →+* ZMod p) : Subring K where
  carrier := { x : K | ∃ z s : B, ψ s ≠ 0 ∧ x = (z : K) / (s : K) }
  mul_mem' := by
    rintro _ _ ⟨z₁, s₁, hs₁, rfl⟩ ⟨z₂, s₂, hs₂, rfl⟩
    refine ⟨z₁ * z₂, s₁ * s₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hs₁ hs₂
    · simp [div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨z₁, s₁, hs₁, rfl⟩ ⟨z₂, s₂, hs₂, rfl⟩
    have h1 : (s₁ : K) ≠ 0 := subring_val_ne_zero_of_map_ne_zero ψ hs₁
    have h2 : (s₂ : K) ≠ 0 := subring_val_ne_zero_of_map_ne_zero ψ hs₂
    refine ⟨z₁ * s₂ + z₂ * s₁, s₁ * s₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hs₁ hs₂
    · rw [div_add_div _ _ h1 h2]
      push_cast
      ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨z, s, hs, rfl⟩
    exact ⟨-z, s, hs, by simp [neg_div]⟩

/-- Raw function underlying the residue homomorphism `locSubring B ψ →+* ZMod p`. -/
noncomputable def locFun (B : Subring K) (ψ : B →+* ZMod p) (x : locSubring B ψ) : ZMod p :=
  let z := Classical.choose x.2
  let s := Classical.choose (Classical.choose_spec x.2)
  ψ z / ψ s

lemma locFun_eq (B : Subring K) (ψ : B →+* ZMod p)
    (x : locSubring B ψ) {z s : B} (hs : ψ s ≠ 0) (hx : (x : K) = (z : K) / (s : K)) :
    locFun B ψ x = ψ z / ψ s := by
  unfold locFun
  set z₀ := Classical.choose x.2
  set s₀ := Classical.choose (Classical.choose_spec x.2)
  obtain ⟨hs₀, hx₀⟩ := Classical.choose_spec (Classical.choose_spec x.2)
  have h1 : (s₀ : K) ≠ 0 := subring_val_ne_zero_of_map_ne_zero ψ hs₀
  have h2 : (s : K) ≠ 0 := subring_val_ne_zero_of_map_ne_zero ψ hs
  have heqK : (z₀ : K) / (s₀ : K) = (z : K) / (s : K) := hx₀.symm.trans hx
  have hmulK : (z₀ : K) * (s : K) = (z : K) * (s₀ : K) := (div_eq_div_iff h1 h2).mp heqK
  have hmulB : z₀ * s = z * s₀ := Subtype.ext hmulK
  have hmulF : ψ z₀ * ψ s = ψ z * ψ s₀ := by
    simpa only [map_mul] using congrArg ψ hmulB
  exact (div_eq_div_iff hs₀ hs).mpr hmulF

/-- Residue ring homomorphism `locSubring B ψ →+* ZMod p`. -/
noncomputable def locHom (B : Subring K) (ψ : B →+* ZMod p) : locSubring B ψ →+* ZMod p where
  toFun := locFun B ψ
  map_one' := by
    rw [locFun_eq B ψ 1 (z := 1) (s := 1) (by simp) (by simp)]
    simp
  map_mul' x y := by
    rcases x.2 with ⟨z₁, s₁, hs₁, hx⟩
    rcases y.2 with ⟨z₂, s₂, hs₂, hy⟩
    have hs12 : ψ (s₁ * s₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs₁ hs₂
    have hxy : ((x * y : locSubring B ψ) : K) = ((z₁ * z₂ : B) : K) / ((s₁ * s₂ : B) : K) := by
      change (x : K) * (y : K) = _
      rw [hx, hy]
      simp [div_mul_div_comm]
    rw [locFun_eq B ψ (x * y) hs12 hxy, locFun_eq B ψ x hs₁ hx, locFun_eq B ψ y hs₂ hy]
    simp [div_mul_div_comm]
  map_zero' := by
    rw [locFun_eq B ψ 0 (z := 0) (s := 1) (by simp) (by simp)]
    simp
  map_add' x y := by
    rcases x.2 with ⟨z₁, s₁, hs₁, hx⟩
    rcases y.2 with ⟨z₂, s₂, hs₂, hy⟩
    have h1 : (s₁ : K) ≠ 0 := subring_val_ne_zero_of_map_ne_zero ψ hs₁
    have h2 : (s₂ : K) ≠ 0 := subring_val_ne_zero_of_map_ne_zero ψ hs₂
    have hs12 : ψ (s₁ * s₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs₁ hs₂
    have hxy : ((x + y : locSubring B ψ) : K) =
        ((z₁ * s₂ + z₂ * s₁ : B) : K) / ((s₁ * s₂ : B) : K) := by
      change (x : K) + (y : K) = _
      rw [hx, hy, div_add_div _ _ h1 h2]
      push_cast
      ring
    rw [locFun_eq B ψ (x + y) hs12 hxy, locFun_eq B ψ x hs₁ hx, locFun_eq B ψ y hs₂ hy,
      div_add_div _ _ hs₁ hs₂]
    simp only [map_add, map_mul]
    ring

end LocalizeSubring

/-! ## Section 2: `UniformizerValuation` and Gauss Monic Reduction -/

/-- An elementary valuation-subring package on `K` with uniformizer `(p : K)` and residue field
`ZMod p`. -/
structure UniformizerValuation (K : Type*) [Field K] (p : ℕ) where
  A : Subring K
  φ : A →+* ZMod p
  ker_eq_mul_p : ∀ a : A, φ a = 0 → ∃ b : A, (a : K) = (p : K) * (b : K)
  exists_pow_p_mul : ∀ x : K, ∃ (m : ℕ) (a : A), (p : K) ^ m * x = (a : K)

namespace UniformizerValuation

section Gauss

variable {K : Type*} [Field K] [CharZero K] {p : ℕ} [hp : Fact (Nat.Prime p)]
variable (V : UniformizerValuation K p)

omit [CharZero K] hp in
lemma exists_pow_p_mul_poly (P : K[X]) :
    ∃ (m : ℕ) (P₀ : V.A[X]), C ((p : K) ^ m) * P = P₀.map V.A.subtype := by
  induction P using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rcases ihf with ⟨m₁, f₀, hf₀⟩
    rcases ihg with ⟨m₂, g₀, hg₀⟩
    refine ⟨m₁ + m₂, C ((p : V.A) ^ m₂) * f₀ + C ((p : V.A) ^ m₁) * g₀, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Subring.coe_subtype]
    have h1 : C ((p : K) ^ (m₁ + m₂)) * f = C ((p : K) ^ m₂) * (C ((p : K) ^ m₁) * f) := by
      rw [pow_add, C_mul]; ring
    have h2 : C ((p : K) ^ (m₁ + m₂)) * g = C ((p : K) ^ m₁) * (C ((p : K) ^ m₂) * g) := by
      rw [pow_add, C_mul]; ring
    rw [mul_add, h1, h2, hf₀, hg₀]
    simp
  | monomial k x =>
    rcases V.exists_pow_p_mul x with ⟨m, a, ha⟩
    refine ⟨m, monomial k a, ?_⟩
    rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← C_mul, ha]
    rfl

omit [CharZero K] in
lemma pull_out_p_of_map_eq_zero {P₀ : V.A[X]} (h0 : P₀.map V.φ = 0) :
    ∃ P₁ : V.A[X], P₀ = C (p : V.A) * P₁ := by
  have hex : ∀ k : ℕ, ∃ b : V.A, P₀.coeff k = (p : V.A) * b := by
    intro k
    have hk0 : V.φ (P₀.coeff k) = 0 := by
      have hc := congrArg (fun f : (ZMod p)[X] => f.coeff k) h0
      simpa using hc
    rcases V.ker_eq_mul_p (P₀.coeff k) hk0 with ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩
  choose b hb using hex
  refine ⟨P₀.support.sum (fun k => monomial k (b k)), ?_⟩
  ext k
  rw [coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hmem : k ∈ P₀.support
  · rw [Finset.sum_eq_single k]
    · simp [hb k]
    · intro j _ hjk
      exact ite_eq_right_iff.mpr (fun h => absurd h hjk)
    · intro hk
      exact absurd hmem hk
  · rw [Finset.sum_eq_zero]
    · rw [mul_zero, Polynomial.notMem_support_iff.mp hmem]
    · intro j hj
      exact ite_eq_right_iff.mpr (fun h => absurd (h ▸ hj) hmem)

/-- **Uniformizer Gauss Lemma**:
Any factorization `G₀.map V.A.subtype = P * Q` in `K[X]` of a polynomial `G₀ : V.A[X]` into monic
factors `P, Q : K[X]` lifts uniquely to monic `P₀, Q₀ : V.A[X]` with `G₀ = P₀ * Q₀`. -/
theorem monic_factors_in_subring {G₀ : V.A[X]} {P Q : K[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hfac : G₀.map V.A.subtype = P * Q) :
    ∃ P₀ Q₀ : V.A[X], P₀.Monic ∧ Q₀.Monic ∧
      P = P₀.map V.A.subtype ∧ Q = Q₀.map V.A.subtype ∧ G₀ = P₀ * Q₀ := by
  classical
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hexP := V.exists_pow_p_mul_poly P
  have hexQ := V.exists_pow_p_mul_poly Q
  set m₁ := Nat.find hexP
  set P₁ := Classical.choose (Nat.find_spec hexP)
  have hP₁ : C ((p : K) ^ m₁) * P = P₁.map V.A.subtype :=
    Classical.choose_spec (Nat.find_spec hexP)
  set m₂ := Nat.find hexQ
  set Q₁ := Classical.choose (Nat.find_spec hexQ)
  have hQ₁ : C ((p : K) ^ m₂) * Q = Q₁.map V.A.subtype :=
    Classical.choose_spec (Nat.find_spec hexQ)
  have hP₁_nz : P₁.map V.φ ≠ 0 := by
    by_cases hm₁ : m₁ = 0
    · intro h0
      have hP_eq : P = P₁.map V.A.subtype := by simpa [hm₁] using hP₁
      have hlc : (P₁.coeff P.natDegree : K) = 1 := by
        have hc := congrArg (fun f : K[X] => f.coeff P.natDegree) hP_eq
        simpa [hP.coeff_natDegree] using hc.symm
      have hlcA : P₁.coeff P.natDegree = 1 := Subtype.ext hlc
      have hφc := congrArg (fun f : (ZMod p)[X] => f.coeff P.natDegree) h0
      simp [hlcA] at hφc
    · intro h0
      rcases V.pull_out_p_of_map_eq_zero h0 with ⟨P₁', hP₁'⟩
      have hsmaller : ∃ P₀ : V.A[X], C ((p : K) ^ (m₁ - 1)) * P = P₀.map V.A.subtype := by
        refine ⟨P₁', ?_⟩
        apply mul_left_cancel₀ (C_ne_zero.mpr hpK)
        have hpow : C (p : K) * (C ((p : K) ^ (m₁ - 1)) * P) = C ((p : K) ^ m₁) * P := by
          rw [← mul_assoc, ← C_mul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm₁)]
        rw [hpow, hP₁, hP₁', Polynomial.map_mul, Polynomial.map_C]
        rfl
      exact Nat.find_min hexP (Nat.sub_lt (Nat.pos_of_ne_zero hm₁) Nat.zero_lt_one) hsmaller
  have hQ₁_nz : Q₁.map V.φ ≠ 0 := by
    by_cases hm₂ : m₂ = 0
    · intro h0
      have hQ_eq : Q = Q₁.map V.A.subtype := by simpa [hm₂] using hQ₁
      have hlc : (Q₁.coeff Q.natDegree : K) = 1 := by
        have hc := congrArg (fun f : K[X] => f.coeff Q.natDegree) hQ_eq
        simpa [hQ.coeff_natDegree] using hc.symm
      have hlcA : Q₁.coeff Q.natDegree = 1 := Subtype.ext hlc
      have hφc := congrArg (fun f : (ZMod p)[X] => f.coeff Q.natDegree) h0
      simp [hlcA] at hφc
    · intro h0
      rcases V.pull_out_p_of_map_eq_zero h0 with ⟨Q₁', hQ₁'⟩
      have hsmaller : ∃ Q₀ : V.A[X], C ((p : K) ^ (m₂ - 1)) * Q = Q₀.map V.A.subtype := by
        refine ⟨Q₁', ?_⟩
        apply mul_left_cancel₀ (C_ne_zero.mpr hpK)
        have hpow : C (p : K) * (C ((p : K) ^ (m₂ - 1)) * Q) = C ((p : K) ^ m₂) * Q := by
          rw [← mul_assoc, ← C_mul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm₂)]
        rw [hpow, hQ₁, hQ₁', Polynomial.map_mul, Polynomial.map_C]
        rfl
      exact Nat.find_min hexQ (Nat.sub_lt (Nat.pos_of_ne_zero hm₂) Nat.zero_lt_one) hsmaller
  have hmulA : P₁ * Q₁ = C ((p : V.A) ^ (m₁ + m₂)) * G₀ := by
    apply Polynomial.map_injective V.A.subtype Subtype.val_injective
    rw [Polynomial.map_mul, ← hP₁, ← hQ₁, Polynomial.map_mul, Polynomial.map_C, hfac]
    have hc : ((p : V.A) ^ (m₁ + m₂) : K) = (p : K) ^ m₁ * (p : K) ^ m₂ := by
      simp [pow_add]
    change C ((p : K) ^ m₁) * P * (C ((p : K) ^ m₂) * Q) =
      C (((p : V.A) ^ (m₁ + m₂) : K)) * (P * Q)
    rw [hc, C_mul]
    ring
  have hm_zero : m₁ + m₂ = 0 := by
    by_contra hne
    have hmapφ := congrArg (Polynomial.map V.φ) hmulA
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, map_natCast,
      ZMod.natCast_self, zero_pow hne, C_0, zero_mul] at hmapφ
    exact mul_ne_zero hP₁_nz hQ₁_nz hmapφ
  have hm₁0 : m₁ = 0 := by omega
  have hm₂0 : m₂ = 0 := by omega
  have hP_eq : P = P₁.map V.A.subtype := by simpa [hm₁0] using hP₁
  have hQ_eq : Q = Q₁.map V.A.subtype := by simpa [hm₂0] using hQ₁
  have hG_eq : G₀ = P₁ * Q₁ := by
    have h := hmulA.symm
    simpa [hm_zero] using h
  have hP₁_monic : P₁.Monic := by
    have hdeg : P₁.natDegree = P.natDegree := by
      rw [hP_eq]
      exact (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective P₁).symm
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    have hc := congrArg (fun f : K[X] => f.coeff P.natDegree) hP_eq
    simpa [hP.coeff_natDegree] using hc.symm
  have hQ₁_monic : Q₁.Monic := by
    have hdeg : Q₁.natDegree = Q.natDegree := by
      rw [hQ_eq]
      exact (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective Q₁).symm
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    have hc := congrArg (fun f : K[X] => f.coeff Q.natDegree) hQ_eq
    simpa [hQ.coeff_natDegree] using hc.symm
  exact ⟨P₁, Q₁, hP₁_monic, hQ₁_monic, hP_eq, hQ_eq, hG_eq⟩

/-- normalize any factorization `G = a * b` of a monic polynomial `G : K[X]` over a field `K` to
monic factors `P = C a.leadingCoeff⁻¹ * a` and `Q = C a.leadingCoeff * b`. -/
lemma exists_monic_factors_of_mul_eq {F : Type*} [Field F] {G a b : F[X]}
    (hG : G.Monic) (hab : G = a * b) :
    ∃ P Q : F[X], P.Monic ∧ Q.Monic ∧ P.natDegree = a.natDegree ∧
      Q.natDegree = b.natDegree ∧ G = P * Q := by
  have hG_ne : G ≠ 0 := hG.ne_zero
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hG_ne)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hG_ne)
  have hla : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
  have hprod_lc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hG.leadingCoeff]
  set c := a.leadingCoeff
  refine ⟨C c⁻¹ * a, C c * b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hla]
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hprod_lc]
  · rw [Polynomial.natDegree_C_mul (inv_ne_zero hla)]
  · rw [Polynomial.natDegree_C_mul hla]
  · calc G = a * b := hab
      _ = C (c⁻¹ * c) * (a * b) := by rw [inv_mul_cancel₀ hla, C_1, one_mul]
      _ = (C c⁻¹ * a) * (C c * b) := by rw [C_mul]; ring

/-- **Single-Prime Irreducibility over `K`**:
If `G₀ : V.A[X]` is monic and `G₀.map V.φ` is irreducible in `(ZMod p)[X]`, then
`G₀.map V.A.subtype` is irreducible in `K[X]`. -/
theorem irreducible_of_map {G₀ : V.A[X]} (hG₀ : G₀.Monic)
    (hirr : Irreducible (G₀.map V.φ)) :
    Irreducible (G₀.map V.A.subtype) := by
  set G := G₀.map V.A.subtype
  have hG : G.Monic := hG₀.map V.A.subtype
  have hdeg_pos : 0 < (G₀.map V.φ).natDegree := Irreducible.natDegree_pos hirr
  have hG_deg : G.natDegree = (G₀.map V.φ).natDegree := by
    rw [hG₀.natDegree_map, hG₀.natDegree_map]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : G.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    obtain ⟨P, Q, hP, hQ, hda, hdb, hPQ⟩ := exists_monic_factors_of_mul_eq hG hab
    obtain ⟨P₀, Q₀, hP₀, hQ₀, hP_eq, hQ_eq, hG₀_eq⟩ := V.monic_factors_in_subring hP hQ hPQ
    have hmap : G₀.map V.φ = (P₀.map V.φ) * (Q₀.map V.φ) := by
      rw [hG₀_eq, Polynomial.map_mul]
    rcases hirr.isUnit_or_isUnit hmap with huP | huQ
    · left
      have hd0 : (P₀.map V.φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huP
      have ha0 : a.natDegree = 0 := by
        rw [← hda, hP_eq, hP₀.natDegree_map, ← hP₀.natDegree_map V.φ, hd0]
      have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hG.ne_zero)
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at ha_ne ⊢
      exact IsUnit.map C (Ne.isUnit (fun h => ha_ne (by simp [h])))
    · right
      have hd0 : (Q₀.map V.φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
      have hb0 : b.natDegree = 0 := by
        rw [← hdb, hQ_eq, hQ₀.natDegree_map, ← hQ₀.natDegree_map V.φ, hd0]
      have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hG.ne_zero)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hb_ne ⊢
      exact IsUnit.map C (Ne.isUnit (fun h => hb_ne (by simp [h])))

/-- **Quadratic Non-Residue Irreducibility over `K`**:
If `γ₀ : V.A` maps to `g : ZMod p` with `g ≠ 0` and `g ^ ((p - 1) / 2) ≠ 1` (`p > 2`), then
`X ^ 2 - C (γ₀ : K)` is irreducible in `K[X]`. -/
theorem irreducible_X_sq_sub_C_of_euler {γ₀ : V.A} (hp2 : 2 < p)
    (hg_ne : V.φ γ₀ ≠ 0) (heuler : (V.φ γ₀) ^ ((p - 1) / 2) ≠ 1) :
    Irreducible ((X : K[X]) ^ 2 - C (γ₀ : K)) := by
  set G₀ : V.A[X] := X ^ 2 - C γ₀
  have hG₀_monic : G₀.Monic := Polynomial.monic_X_pow_sub_C γ₀ (by decide)
  have hmapK : G₀.map V.A.subtype = (X : K[X]) ^ 2 - C (γ₀ : K) := by
    simp [G₀]
  rw [← hmapK]
  apply V.irreducible_of_map hG₀_monic
  set Gp : (ZMod p)[X] := G₀.map V.φ
  have hGp_eq : Gp = X ^ 2 - C (V.φ γ₀) := by simp [Gp, G₀]
  have hGp_monic : Gp.Monic := hG₀_monic.map V.φ
  have hGp_deg : Gp.natDegree = 2 := by
    rw [hGp_eq]
    exact Polynomial.natDegree_X_pow_sub_C
  have hno_root : ∀ r : ZMod p, r ^ 2 ≠ V.φ γ₀ := by
    intro r hr
    have hr_ne : r ≠ 0 := by
      intro h0; apply hg_ne; rw [← hr, h0]; norm_num
    have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
    have h2 : 2 * ((p - 1) / 2) = p - 1 := by omega
    apply heuler
    rw [← hr, ← pow_mul, h2]
    exact ZMod.pow_card_sub_one_eq_one hr_ne
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    obtain ⟨P, Q, hP, hQ, hda, hdb, hPQ⟩ := exists_monic_factors_of_mul_eq hGp_monic hab
    have hsum : P.natDegree + Q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hP.ne_zero hQ.ne_zero, ← hPQ, hGp_deg]
    by_cases hdP : P.natDegree = 0
    · left
      have ha0 : a.natDegree = 0 := hda ▸ hdP
      have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hGp_monic.ne_zero)
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at ha_ne ⊢
      exact IsUnit.map C (Ne.isUnit (fun h => ha_ne (by simp [h])))
    · by_cases hdQ : Q.natDegree = 0
      · right
        have hb0 : b.natDegree = 0 := hdb ▸ hdQ
        have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hGp_monic.ne_zero)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hb_ne ⊢
        exact IsUnit.map C (Ne.isUnit (fun h => hb_ne (by simp [h])))
      · exfalso
        have hdP1 : P.natDegree = 1 := by omega
        have hP_lin : P = X + C (P.coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp [hdP1 ▸ hP.coeff_natDegree]
          · rw [P.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp [coeff_X]
        have hev0 : Gp.eval (-P.coeff 0) = 0 := by
          rw [hPQ, Polynomial.eval_mul, hP_lin]
          simp
        rw [hGp_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hev0
        exact hno_root (-P.coeff 0) hev0

end Gauss

/-! ## Section 3: Two-Prime `(1, 17)` + `(9, 9)` Irreducibility over `K` -/

/-- If a monic degree-18 polynomial `F : K[X]` admits valuation models at `p₁` (factoring into
degree `1` times irreducible degree `17`) and at `p₂` (factoring into two irreducible degree-`9`
factors), then `F` is irreducible over `K`. -/
theorem irreducible_deg18_of_two_primes
    {K : Type*} [Field K] [CharZero K]
    {p₁ p₂ : ℕ} [Fact (Nat.Prime p₁)] [Fact (Nat.Prime p₂)]
    (V₁ : UniformizerValuation K p₁) (V₂ : UniformizerValuation K p₂)
    {F : K[X]} (hF_monic : F.Monic) (hF_deg : F.natDegree = 18)
    {F₁ : V₁.A[X]} (hF₁ : F₁.map V₁.A.subtype = F)
    {r₁ : ZMod p₁} {Q₁₇ : (ZMod p₁)[X]}
    (hQ₁₇_irr : Irreducible Q₁₇) (hQ₁₇_deg : Q₁₇.natDegree = 17)
    (hfac₁ : F₁.map V₁.φ = (X - C r₁) * Q₁₇)
    {F₂ : V₂.A[X]} (hF₂ : F₂.map V₂.A.subtype = F)
    {R₁ R₂ : (ZMod p₂)[X]}
    (hR₁_irr : Irreducible R₁) (hR₁_deg : R₁.natDegree = 9)
    (hR₂_irr : Irreducible R₂) (hR₂_deg : R₂.natDegree = 9)
    (hfac₂ : F₂.map V₂.φ = R₁ * R₂) :
    Irreducible F := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    obtain ⟨P, Q, hP, hQ, hda, hdb, hPQ⟩ := exists_monic_factors_of_mul_eq hF_monic hab
    have hsum : P.natDegree + Q.natDegree = 18 := by
      rw [← Polynomial.natDegree_mul hP.ne_zero hQ.ne_zero, ← hPQ, hF_deg]
    by_cases hdP : P.natDegree = 0
    · left
      have ha0 : a.natDegree = 0 := hda ▸ hdP
      have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hF_monic.ne_zero)
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at ha_ne ⊢
      exact IsUnit.map C (Ne.isUnit (fun h => ha_ne (by simp [h])))
    · by_cases hdQ : Q.natDegree = 0
      · right
        have hb0 : b.natDegree = 0 := hdb ▸ hdQ
        have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hF_monic.ne_zero)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hb_ne ⊢
        exact IsUnit.map C (Ne.isUnit (fun h => hb_ne (by simp [h])))
      · exfalso
        -- Step 1: Mod p₂ forces `P.natDegree = 9`!
        obtain ⟨P₂, Q₂, hP₂, hQ₂, hP₂_eq, hQ₂_eq, hF₂_eq⟩ :=
          V₂.monic_factors_in_subring hP hQ (hF₂.trans hPQ)
        set Pp₂ := P₂.map V₂.φ
        set Qp₂ := Q₂.map V₂.φ
        have hPp₂_monic : Pp₂.Monic := hP₂.map V₂.φ
        have hQp₂_monic : Qp₂.Monic := hQ₂.map V₂.φ
        have hPp₂_deg : Pp₂.natDegree = P.natDegree := by
          rw [hP₂.natDegree_map, hP₂_eq, hP₂.natDegree_map]
        have hQp₂_deg : Qp₂.natDegree = Q.natDegree := by
          rw [hQ₂.natDegree_map, hQ₂_eq, hQ₂.natDegree_map]
        have hmul₂ : Pp₂ * Qp₂ = R₁ * R₂ := by
          rw [← Polynomial.map_mul, ← hF₂_eq, hfac₂]
        have hPp₂_nu : ¬IsUnit Pp₂ := fun hu =>
          hdP (hPp₂_deg ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
        have hQp₂_nu : ¬IsUnit Qp₂ := fun hu =>
          hdQ (hQp₂_deg ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
        obtain ⟨Iₚ, hIₚ_irr, hIₚ_dvd⟩ :=
          WfDvdMonoid.exists_irreducible_factor hPp₂_nu hPp₂_monic.ne_zero
        have hIₚ_prime : Prime Iₚ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIₚ_irr
        have hIₚ_R : Iₚ ∣ R₁ ∨ Iₚ ∣ R₂ :=
          hIₚ_prime.dvd_or_dvd (hmul₂ ▸ dvd_mul_of_dvd_left hIₚ_dvd Qp₂)
        have hge9_P : 9 ≤ P.natDegree := by
          rw [← hPp₂_deg]
          have hle : Iₚ.natDegree ≤ Pp₂.natDegree :=
            Polynomial.natDegree_le_of_dvd hIₚ_dvd hPp₂_monic.ne_zero
          rcases hIₚ_R with h1 | h2
          · rcases hR₁_irr.dvd_iff.mp h1 with hu | hassoc
            · exact absurd hu hIₚ_irr.not_isUnit
            · have heq_deg := Polynomial.natDegree_eq_of_degree_eq
                (Polynomial.degree_eq_degree_of_associated hassoc)
              omega
          · rcases hR₂_irr.dvd_iff.mp h2 with hu | hassoc
            · exact absurd hu hIₚ_irr.not_isUnit
            · have heq_deg := Polynomial.natDegree_eq_of_degree_eq
                (Polynomial.degree_eq_degree_of_associated hassoc)
              omega
        obtain ⟨Iq, hIq_irr, hIq_dvd⟩ :=
          WfDvdMonoid.exists_irreducible_factor hQp₂_nu hQp₂_monic.ne_zero
        have hIq_prime : Prime Iq := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIq_irr
        have hIq_R : Iq ∣ R₁ ∨ Iq ∣ R₂ :=
          hIq_prime.dvd_or_dvd (hmul₂ ▸ dvd_mul_of_dvd_right hIq_dvd Pp₂)
        have hge9_Q : 9 ≤ Q.natDegree := by
          rw [← hQp₂_deg]
          have hle : Iq.natDegree ≤ Qp₂.natDegree :=
            Polynomial.natDegree_le_of_dvd hIq_dvd hQp₂_monic.ne_zero
          rcases hIq_R with h1 | h2
          · rcases hR₁_irr.dvd_iff.mp h1 with hu | hassoc
            · exact absurd hu hIq_irr.not_isUnit
            · have heq_deg := Polynomial.natDegree_eq_of_degree_eq
                (Polynomial.degree_eq_degree_of_associated hassoc)
              omega
          · rcases hR₂_irr.dvd_iff.mp h2 with hu | hassoc
            · exact absurd hu hIq_irr.not_isUnit
            · have heq_deg := Polynomial.natDegree_eq_of_degree_eq
                (Polynomial.degree_eq_degree_of_associated hassoc)
              omega
        have hdP9 : P.natDegree = 9 := by omega
        -- Step 2: Mod p₁ forces `17 ≤ P.natDegree` or `17 ≤ Q.natDegree`, contradiction!
        obtain ⟨P₁, Q₁, hP₁, hQ₁, hP₁_eq, hQ₁_eq, hF₁_eq⟩ :=
          V₁.monic_factors_in_subring hP hQ (hF₁.trans hPQ)
        set Pp₁ := P₁.map V₁.φ
        set Qp₁ := Q₁.map V₁.φ
        have hPp₁_deg : Pp₁.natDegree = P.natDegree := by
          rw [hP₁.natDegree_map, hP₁_eq, hP₁.natDegree_map]
        have hQp₁_deg : Qp₁.natDegree = Q.natDegree := by
          rw [hQ₁.natDegree_map, hQ₁_eq, hQ₁.natDegree_map]
        have hmul₁ : Pp₁ * Qp₁ = (X - C r₁) * Q₁₇ := by
          rw [← Polynomial.map_mul, ← hF₁_eq, hfac₁]
        have hQ₁₇_prime : Prime Q₁₇ :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ₁₇_irr
        have hQ₁₇_dvd : Q₁₇ ∣ Pp₁ * Qp₁ := by
          rw [hmul₁]
          exact dvd_mul_left Q₁₇ (X - C r₁)
        rcases hQ₁₇_prime.dvd_or_dvd hQ₁₇_dvd with h1 | h2
        · have hle := Polynomial.natDegree_le_of_dvd h1 (hP₁.map V₁.φ).ne_zero
          omega
        · have hle := Polynomial.natDegree_le_of_dvd h2 (hQ₁.map V₁.φ).ne_zero
          omega

/-! ## Section 4: Base Valuation on `ℚ` and Inductive Lift Across `AdjoinRoot` -/

lemma nat_extract_pow_prime {p : ℕ} (hp : Nat.Prime p) :
    ∀ d : ℕ, 0 < d → ∃ (m q : ℕ), ¬(p ∣ q) ∧ d = p ^ m * q := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      have hd'_pos : 0 < d' := Nat.pos_of_mul_pos_left hd
      have hd'_lt : d' < p * d' := lt_mul_of_one_lt_left hd'_pos hp.one_lt
      obtain ⟨m, q, hq, heq⟩ := ih d' hd'_lt hd'_pos
      refine ⟨m + 1, q, hq, ?_⟩
      rw [heq, pow_succ', mul_assoc]
    · exact ⟨0, d, hpd, by simp⟩

/-- The image of `ℤ` as a subring of `ℚ`. -/
def intSubringRat : Subring ℚ := (Int.castRingHom ℚ).range

lemma intSubringRat_exists (x : intSubringRat) : ∃ n : ℤ, (n : ℚ) = (x : ℚ) := x.2

/-- Reduction mod `p` on `intSubringRat ⊂ ℚ`. -/
noncomputable def intHomZMod (p : ℕ) : intSubringRat →+* ZMod p where
  toFun x := ((Classical.choose (intSubringRat_exists x) : ℤ) : ZMod p)
  map_one' := by
    have h : Classical.choose (intSubringRat_exists 1) = 1 :=
      Int.cast_injective (α := ℚ) (Classical.choose_spec (intSubringRat_exists 1))
    rw [h, Int.cast_one]
  map_mul' x y := by
    have hx := Classical.choose_spec (intSubringRat_exists x)
    have hy := Classical.choose_spec (intSubringRat_exists y)
    have hxy := Classical.choose_spec (intSubringRat_exists (x * y))
    have heq : Classical.choose (intSubringRat_exists (x * y)) =
        Classical.choose (intSubringRat_exists x) * Classical.choose (intSubringRat_exists y) := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, hxy, Subring.coe_mul, hx, hy]
    simp [heq]
  map_zero' := by
    have h : Classical.choose (intSubringRat_exists 0) = 0 :=
      Int.cast_injective (α := ℚ) (Classical.choose_spec (intSubringRat_exists 0))
    rw [h, Int.cast_zero]
  map_add' x y := by
    have hx := Classical.choose_spec (intSubringRat_exists x)
    have hy := Classical.choose_spec (intSubringRat_exists y)
    have hxy := Classical.choose_spec (intSubringRat_exists (x + y))
    have heq : Classical.choose (intSubringRat_exists (x + y)) =
        Classical.choose (intSubringRat_exists x) + Classical.choose (intSubringRat_exists y) := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, hxy, Subring.coe_add, hx, hy]
    simp [heq]

@[simp] lemma intHomZMod_mk (p : ℕ) (n : ℤ) (hn : (n : ℚ) ∈ intSubringRat) :
    intHomZMod p ⟨(n : ℚ), hn⟩ = (n : ZMod p) := by
  change ((Classical.choose (intSubringRat_exists ⟨(n : ℚ), hn⟩) : ℤ) : ZMod p) = (n : ZMod p)
  have h : Classical.choose (intSubringRat_exists ⟨(n : ℚ), hn⟩) = n :=
    Int.cast_injective (α := ℚ) (Classical.choose_spec (intSubringRat_exists ⟨(n : ℚ), hn⟩))
  rw [h]

/-- Canonical `p`-adic valuation subring `ℤ_{(p)} ⊂ ℚ` with residue field `ZMod p`. -/
noncomputable def rat (p : ℕ) [hp : Fact (Nat.Prime p)] : UniformizerValuation ℚ p where
  A := locSubring intSubringRat (intHomZMod p)
  φ := locHom intSubringRat (intHomZMod p)
  ker_eq_mul_p a ha := by
    rcases a.2 with ⟨z, s, hs, hval⟩
    have hφ := locFun_eq intSubringRat (intHomZMod p) a hs hval
    change locFun intSubringRat (intHomZMod p) a = 0 at ha
    rw [hφ, div_eq_zero_iff] at ha
    have hz0 : intHomZMod p z = 0 := ha.resolve_right hs
    rcases intSubringRat_exists z with ⟨n, hn⟩
    have hmem_n : (n : ℚ) ∈ intSubringRat := (Int.castRingHom ℚ).mem_range_self n
    have hzeq : z = ⟨(n : ℚ), hmem_n⟩ := Subtype.ext hn.symm
    rw [hzeq, intHomZMod_mk] at hz0
    have hdvd : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hz0
    rcases hdvd with ⟨k, rfl⟩
    let kB : intSubringRat := ⟨(k : ℚ), (Int.castRingHom ℚ).mem_range_self k⟩
    refine ⟨⟨(kB : ℚ) / (s : ℚ), ⟨kB, s, hs, rfl⟩⟩, ?_⟩
    have hzk : (z : ℚ) = (p : ℚ) * (k : ℚ) := by
      rw [← hn]
      push_cast
      ring
    change (a : ℚ) = (p : ℚ) * ((k : ℚ) / (s : ℚ))
    rw [hval, hzk]
    ring
  exists_pow_p_mul x := by
    obtain ⟨m, q, hq, hden⟩ := nat_extract_pow_prime hp.out x.den x.den_pos
    have hqZ : ((q : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast]
      intro h0
      exact hq ((ZMod.natCast_eq_zero_iff q p).mp h0)
    let zB : intSubringRat := ⟨(x.num : ℚ), (Int.castRingHom ℚ).mem_range_self x.num⟩
    have hmem_q : ((q : ℤ) : ℚ) ∈ intSubringRat := (Int.castRingHom ℚ).mem_range_self (q : ℤ)
    let sB : intSubringRat := ⟨((q : ℤ) : ℚ), hmem_q⟩
    have hs : intHomZMod p sB ≠ 0 := by
      rw [show sB = ⟨((q : ℤ) : ℚ), hmem_q⟩ from rfl, intHomZMod_mk]
      exact hqZ
    refine ⟨m, ⟨(zB : ℚ) / (sB : ℚ), ⟨zB, sB, hs, rfl⟩⟩, ?_⟩
    have hq_ne : (q : ℚ) ≠ 0 := by
      intro h0
      have hq0 : q = 0 := Nat.cast_eq_zero.mp h0
      have hd0 : x.den = 0 := by rw [hden, hq0, mul_zero]
      exact Nat.ne_of_gt x.den_pos hd0
    have hp_ne : ((p : ℚ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    conv_lhs => rw [← Rat.num_div_den x, hden]
    push_cast [zB, sB]
    field_simp [hq_ne, hp_ne]

lemma eval_map_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : R[X]) (a : R) :
    (P.map f).eval (f a) = f (P.eval a) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.map_add, ihp, ihq]
  | monomial n c => simp [Polynomial.map_monomial, map_mul, map_pow]

/-- An integer `n : ℤ` viewed inside `(UniformizerValuation.rat p).A`. -/
noncomputable def ratInt (p : ℕ) [Fact (Nat.Prime p)] (n : ℤ) : (rat p).A :=
  ⟨(n : ℚ), ⟨⟨(n : ℚ), (Int.castRingHom ℚ).mem_range_self n⟩, 1, by simp, by simp⟩⟩

@[simp] lemma coe_ratInt (p : ℕ) [Fact (Nat.Prime p)] (n : ℤ) :
    ((ratInt p n : (rat p).A) : ℚ) = (n : ℚ) := rfl

@[simp] lemma φ_ratInt (p : ℕ) [Fact (Nat.Prime p)] (n : ℤ) :
    (rat p).φ (ratInt p n) = (n : ZMod p) := by
  have hmem : (n : ℚ) ∈ intSubringRat := (Int.castRingHom ℚ).mem_range_self n
  let z : intSubringRat := ⟨(n : ℚ), hmem⟩
  let x : locSubring intSubringRat (intHomZMod p) := ratInt p n
  have hloc : locFun intSubringRat (intHomZMod p) x = intHomZMod p z / intHomZMod p 1 :=
    locFun_eq intSubringRat (intHomZMod p) x (z := z) (s := 1) (by simp) (by simp [x, z, ratInt])
  change locFun intSubringRat (intHomZMod p) x = (n : ZMod p)
  rw [hloc]
  simp [z]

/-- Canonical evaluation homomorphism `V.A[X] →+* AdjoinRoot (F₀.map V.A.subtype)`. -/
noncomputable def adjoinRootEvL {K : Type*} [Field K] {p : ℕ}
    (V : UniformizerValuation K p) (F₀ : V.A[X]) :
    V.A[X] →+* AdjoinRoot (F₀.map V.A.subtype) :=
  Polynomial.eval₂RingHom
    ((AdjoinRoot.of (F₀.map V.A.subtype)).comp V.A.subtype)
    (AdjoinRoot.root (F₀.map V.A.subtype))

/-- Subring `V.A[θ] ⊂ AdjoinRoot F` generated by `V.A` and `θ = AdjoinRoot.root F`. -/
noncomputable def adjoinRootB₀ {K : Type*} [Field K] {p : ℕ}
    (V : UniformizerValuation K p) (F₀ : V.A[X]) :
    Subring (AdjoinRoot (F₀.map V.A.subtype)) :=
  (V.adjoinRootEvL F₀).range

lemma adjoinRootB₀_exists {K : Type*} [Field K] {p : ℕ}
    (V : UniformizerValuation K p) (F₀ : V.A[X]) (b : V.adjoinRootB₀ F₀) :
    ∃ P : V.A[X], V.adjoinRootEvL F₀ P = (b : AdjoinRoot (F₀.map V.A.subtype)) :=
  b.2

lemma adjoinRoot_evF_zero_of_evL_zero {K : Type*} [Field K] {p : ℕ}
    (V : UniformizerValuation K p) {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0) (P : V.A[X])
    (hP0 : V.adjoinRootEvL F₀ P = 0) :
    Polynomial.eval₂ V.φ (V.φ α₀) P = 0 := by
  set F : K[X] := F₀.map V.A.subtype
  have hmk0 : AdjoinRoot.mk F (P.map V.A.subtype) = 0 := by
    have h : V.adjoinRootEvL F₀ P = AdjoinRoot.mk F (P.map V.A.subtype) := by
      change Polynomial.eval₂ ((AdjoinRoot.of F).comp V.A.subtype) (AdjoinRoot.root F) P = _
      rw [← Polynomial.eval₂_map]
      change Polynomial.eval₂ (algebraMap K (AdjoinRoot F)) (AdjoinRoot.root F)
        (P.map V.A.subtype) = _
      rw [← aeval_def, AdjoinRoot.aeval_eq]
    rwa [← h]
  have hdvdK : F ∣ P.map V.A.subtype := (AdjoinRoot.mk_eq_zero).mp hmk0
  rcases hdvdK with ⟨K_div, hK_div⟩
  have hF_monic : F.Monic := hF₀_monic.map V.A.subtype
  have hmodK : (P.map V.A.subtype) %ₘ F = 0 := by
    rw [hK_div, mul_comm, Polynomial.mul_modByMonic, Polynomial.modByMonic_self hF_monic,
      mul_zero, Polynomial.zero_modByMonic]
  have hmodA : P %ₘ F₀ = 0 :=
    Polynomial.map_injective V.A.subtype Subtype.val_injective
      (by rw [Polynomial.map_modByMonic V.A.subtype hF₀_monic, hmodK, Polynomial.map_zero])
  have hdivA : P = F₀ * (P /ₘ F₀) := by
    have h := (Polynomial.modByMonic_add_div P F₀).symm
    rwa [hmodA, zero_add] at h
  have hevF_F₀ : Polynomial.eval₂ V.φ (V.φ α₀) F₀ = 0 := by
    rw [Polynomial.eval₂_eq_eval_map, eval_map_apply, hroot]
  change (Polynomial.eval₂RingHom V.φ (V.φ α₀)) P = 0
  rw [hdivA, map_mul]
  change Polynomial.eval₂ V.φ (V.φ α₀) F₀ * _ = 0
  rw [hevF_F₀, zero_mul]

/-- Residue evaluation homomorphism `V.A[θ] →+* ZMod p` sending `θ ↦ V.φ α₀`. -/
noncomputable def adjoinRootΨ₀ {K : Type*} [Field K] {p : ℕ}
    (V : UniformizerValuation K p) {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0) :
    V.adjoinRootB₀ F₀ →+* ZMod p where
  toFun b := Polynomial.eval₂ V.φ (V.φ α₀) (Classical.choose (V.adjoinRootB₀_exists F₀ b))
  map_one' := by
    have h : V.adjoinRootEvL F₀ (Classical.choose (V.adjoinRootB₀_exists F₀ 1) - 1) = 0 := by
      rw [map_sub, map_one, Classical.choose_spec (V.adjoinRootB₀_exists F₀ 1)]
      exact sub_self 1
    have hf := V.adjoinRoot_evF_zero_of_evL_zero hF₀_monic α₀ hroot _ h
    change (Polynomial.eval₂RingHom V.φ (V.φ α₀)) _ = 0 at hf
    rw [map_sub, map_one] at hf
    exact sub_eq_zero.mp hf
  map_mul' x y := by
    have h : V.adjoinRootEvL F₀ (Classical.choose (V.adjoinRootB₀_exists F₀ (x * y)) -
        Classical.choose (V.adjoinRootB₀_exists F₀ x) *
          Classical.choose (V.adjoinRootB₀_exists F₀ y)) = 0 := by
      rw [map_sub, map_mul, Classical.choose_spec (V.adjoinRootB₀_exists F₀ (x * y)),
        Classical.choose_spec (V.adjoinRootB₀_exists F₀ x),
        Classical.choose_spec (V.adjoinRootB₀_exists F₀ y)]
      exact sub_self _
    have hf := V.adjoinRoot_evF_zero_of_evL_zero hF₀_monic α₀ hroot _ h
    change (Polynomial.eval₂RingHom V.φ (V.φ α₀)) _ = 0 at hf
    rw [map_sub, map_mul] at hf
    exact sub_eq_zero.mp hf
  map_zero' := by
    have h := Classical.choose_spec (V.adjoinRootB₀_exists F₀ 0)
    exact V.adjoinRoot_evF_zero_of_evL_zero hF₀_monic α₀ hroot _ h
  map_add' x y := by
    have h : V.adjoinRootEvL F₀ (Classical.choose (V.adjoinRootB₀_exists F₀ (x + y)) -
        (Classical.choose (V.adjoinRootB₀_exists F₀ x) +
          Classical.choose (V.adjoinRootB₀_exists F₀ y))) = 0 := by
      rw [map_sub, map_add, Classical.choose_spec (V.adjoinRootB₀_exists F₀ (x + y)),
        Classical.choose_spec (V.adjoinRootB₀_exists F₀ x),
        Classical.choose_spec (V.adjoinRootB₀_exists F₀ y)]
      exact sub_self _
    have hf := V.adjoinRoot_evF_zero_of_evL_zero hF₀_monic α₀ hroot _ h
    change (Polynomial.eval₂RingHom V.φ (V.φ α₀)) _ = 0 at hf
    rw [map_sub, map_add] at hf
    exact sub_eq_zero.mp hf

lemma adjoinRootΨ₀_apply {K : Type*} [Field K] {p : ℕ}
    (V : UniformizerValuation K p) {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    (α₀ : V.A) (hroot : V.φ (F₀.eval α₀) = 0) (P : V.A[X])
    (hmem : V.adjoinRootEvL F₀ P ∈ V.adjoinRootB₀ F₀) :
    V.adjoinRootΨ₀ hF₀_monic α₀ hroot ⟨_, hmem⟩ = Polynomial.eval₂ V.φ (V.φ α₀) P := by
  set b : V.adjoinRootB₀ F₀ := ⟨_, hmem⟩
  have h : V.adjoinRootEvL F₀ (Classical.choose (V.adjoinRootB₀_exists F₀ b) - P) = 0 := by
    rw [map_sub, Classical.choose_spec (V.adjoinRootB₀_exists F₀ b)]
    exact sub_self _
  have hf := V.adjoinRoot_evF_zero_of_evL_zero hF₀_monic α₀ hroot _ h
  change (Polynomial.eval₂RingHom V.φ (V.φ α₀)) _ = 0 at hf
  rw [map_sub] at hf
  exact sub_eq_zero.mp hf

/-- **Inductive Lift Across `AdjoinRoot`**:
Given `V : UniformizerValuation K p`, a monic polynomial `F₀ : V.A[X]` whose image
`F := F₀.map V.A.subtype : K[X]` is irreducible, and an element `α₀ : V.A` such that `r₀ := V.φ α₀`
is a simple root of `F₀.map V.φ` (witnessed by `V.φ (F₀.eval α₀) = 0` and
`((F₀ /ₘ (X - C α₀)).map V.φ).eval r₀ ≠ 0`), `V` lifts to `UniformizerValuation (AdjoinRoot F) p`
sending `AdjoinRoot.root F` to `r₀` and extending `V.φ` on `V.A`. -/
noncomputable def adjoinRoot {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact (Nat.Prime p)] (V : UniformizerValuation K p)
    {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    [Fact (Irreducible (F₀.map V.A.subtype))]
    (α₀ : V.A)
    (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : (((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀)) ≠ 0) :
    UniformizerValuation (AdjoinRoot (F₀.map V.A.subtype)) p := by
  let evL := V.adjoinRootEvL F₀
  have hevL_mk : ∀ Q : V.A[X],
      evL Q = AdjoinRoot.mk (F₀.map V.A.subtype) (Q.map V.A.subtype) := by
    intro Q
    change Polynomial.eval₂
      ((AdjoinRoot.of (F₀.map V.A.subtype)).comp V.A.subtype)
      (AdjoinRoot.root (F₀.map V.A.subtype)) Q = _
    rw [← Polynomial.eval₂_map]
    change Polynomial.eval₂ (algebraMap K (AdjoinRoot (F₀.map V.A.subtype)))
      (AdjoinRoot.root (F₀.map V.A.subtype)) (Q.map V.A.subtype) = _
    rw [← aeval_def, AdjoinRoot.aeval_eq]
  let B₀ := V.adjoinRootB₀ F₀
  let ψ₀ := V.adjoinRootΨ₀ hF₀_monic α₀ hroot
  refine
    { A := locSubring B₀ ψ₀
      φ := locHom B₀ ψ₀
      ker_eq_mul_p := fun a ha => ?_
      exists_pow_p_mul := fun x => ?_ }
  · set H₀ : V.A[X] := F₀ /ₘ (X - C α₀)
    let θ := AdjoinRoot.root (F₀.map V.A.subtype)
    let ιA : V.A →+* AdjoinRoot (F₀.map V.A.subtype) :=
      (AdjoinRoot.of (F₀.map V.A.subtype)).comp V.A.subtype
    have hF₀_div : F₀ = (X - C α₀) * H₀ + C (F₀.eval α₀) := by
      have h := (Polynomial.modByMonic_add_div F₀ (X - C α₀)).symm
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
      simpa [H₀, add_comm] using h
    obtain ⟨u₀, hu₀⟩ := V.ker_eq_mul_p (F₀.eval α₀) hroot
    have hu₀_A : F₀.eval α₀ = (p : V.A) * u₀ := Subtype.ext hu₀
    have hevL_F₀ : evL F₀ = 0 := by
      rw [hevL_mk, AdjoinRoot.mk_self]
    have hmemH : V.adjoinRootEvL F₀ H₀ ∈ V.adjoinRootB₀ F₀ := ⟨H₀, rfl⟩
    let hB : B₀ := ⟨evL H₀, hmemH⟩
    have hψ_hB : ψ₀ hB ≠ 0 := by
      change V.adjoinRootΨ₀ hF₀_monic α₀ hroot ⟨_, hmemH⟩ ≠ 0
      rw [V.adjoinRootΨ₀_apply hF₀_monic α₀ hroot H₀ hmemH, Polynomial.eval₂_eq_eval_map]
      exact hsimple
    have hhB_ne : (hB : AdjoinRoot (F₀.map V.A.subtype)) ≠ 0 :=
      subring_val_ne_zero_of_map_ne_zero ψ₀ hψ_hB
    have hevL_lin : evL (X - C α₀) = θ - ιA α₀ := by simp [evL, adjoinRootEvL, θ, ιA]
    have hevL_C : ∀ c : V.A, evL (C c) = ιA c := fun c => by simp [evL, adjoinRootEvL, ιA]
    have hθ_sub : θ - ιA α₀ =
        (p : AdjoinRoot (F₀.map V.A.subtype)) *
          ((-ιA u₀) / (hB : AdjoinRoot (F₀.map V.A.subtype))) := by
      have h0 : evL ((X - C α₀) * H₀ + C (F₀.eval α₀)) = 0 :=
        (congrArg (⇑evL) hF₀_div.symm).trans hevL_F₀
      rw [hu₀_A, map_add, map_mul, hevL_lin, hevL_C, map_mul, map_natCast] at h0
      have hmul : (θ - ιA α₀) * (hB : AdjoinRoot (F₀.map V.A.subtype)) =
          (p : AdjoinRoot (F₀.map V.A.subtype)) * (-ιA u₀) := by
        change (θ - ιA α₀) * evL H₀ = _
        linear_combination h0
      rw [mul_div_assoc', ← hmul, mul_div_cancel_right₀ _ hhB_ne]
    rcases a.2 with ⟨z, s, hs, hval⟩
    have hs_ne : (s : AdjoinRoot (F₀.map V.A.subtype)) ≠ 0 :=
      subring_val_ne_zero_of_map_ne_zero ψ₀ hs
    have hφ := locFun_eq B₀ ψ₀ a hs hval
    change locFun B₀ ψ₀ a = 0 at ha
    rw [hφ, div_eq_zero_iff] at ha
    have hz0 : ψ₀ z = 0 := ha.resolve_right hs
    rcases V.adjoinRootB₀_exists F₀ z with ⟨P, hP⟩
    have hmemP : V.adjoinRootEvL F₀ P ∈ V.adjoinRootB₀ F₀ := ⟨P, rfl⟩
    have hzeq : z = ⟨V.adjoinRootEvL F₀ P, hmemP⟩ := Subtype.ext hP.symm
    rw [hzeq] at hz0
    change V.adjoinRootΨ₀ hF₀_monic α₀ hroot ⟨_, hmemP⟩ = 0 at hz0
    rw [V.adjoinRootΨ₀_apply hF₀_monic α₀ hroot P hmemP, Polynomial.eval₂_eq_eval_map] at hz0
    have hPeval : V.φ (P.eval α₀) = 0 := by rwa [eval_map_apply] at hz0
    obtain ⟨b₀, hb₀⟩ := V.ker_eq_mul_p (P.eval α₀) hPeval
    have hb₀_A : P.eval α₀ = (p : V.A) * b₀ := Subtype.ext hb₀
    set Q₀ : V.A[X] := P /ₘ (X - C α₀)
    have hP_div : P = (X - C α₀) * Q₀ + C (P.eval α₀) := by
      have h := (Polynomial.modByMonic_add_div P (X - C α₀)).symm
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
      simpa [Q₀, add_comm] using h
    have hz_val : (z : AdjoinRoot (F₀.map V.A.subtype)) =
        (θ - ιA α₀) * evL Q₀ + (p : AdjoinRoot (F₀.map V.A.subtype)) * ιA b₀ := by
      rw [← hP]
      change evL P = _
      rw [hP_div, hb₀_A, map_add, map_mul, hevL_lin, hevL_C, map_mul, map_natCast]
    let qB : B₀ := ⟨evL Q₀, ⟨Q₀, rfl⟩⟩
    let uB : B₀ := ⟨-ιA u₀, ⟨-C u₀, by change evL (-C u₀) = _; rw [map_neg, hevL_C]⟩⟩
    let bB : B₀ := ⟨ιA b₀, ⟨C b₀, hevL_C b₀⟩⟩
    let y₁ : locSubring B₀ ψ₀ := ⟨((uB * qB : B₀) : _ ) / (hB : _), ⟨uB * qB, hB, hψ_hB, rfl⟩⟩
    let y₂ : locSubring B₀ ψ₀ := ⟨(bB : _) / 1, ⟨bB, 1, by simp, rfl⟩⟩
    let sInv : locSubring B₀ ψ₀ := ⟨(1 : _) / (s : _), ⟨1, s, hs, rfl⟩⟩
    refine ⟨(y₁ + y₂) * sInv, ?_⟩
    change (a : AdjoinRoot (F₀.map V.A.subtype)) =
      (p : _) * (((y₁ : _) + (y₂ : _)) * (sInv : _))
    rw [hval, hz_val, hθ_sub]
    dsimp only [y₁, y₂, sInv, qB, uB, bB]
    push_cast
    field_simp [hhB_ne, hs_ne]
  · refine AdjoinRoot.induction_on (F₀.map V.A.subtype) x (fun P => ?_)
    obtain ⟨m, P₀, hP₀⟩ := V.exists_pow_p_mul_poly P
    let zB : B₀ := ⟨evL P₀, ⟨P₀, rfl⟩⟩
    refine ⟨m, ⟨(zB : _) / 1, ⟨zB, 1, by simp, rfl⟩⟩, ?_⟩
    have hmk := congrArg (AdjoinRoot.mk (F₀.map V.A.subtype)) hP₀
    rw [map_mul, AdjoinRoot.mk_C, map_pow, map_natCast, ← hevL_mk] at hmk
    simpa using hmk

/-- The adjoined root `AdjoinRoot.root F` viewed inside `(V.adjoinRoot …).A`. -/
noncomputable def adjoinRootElem {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact (Nat.Prime p)] (V : UniformizerValuation K p)
    {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    [Fact (Irreducible (F₀.map V.A.subtype))]
    (α₀ : V.A)
    (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : (((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀)) ≠ 0) :
    (V.adjoinRoot hF₀_monic α₀ hroot hsimple).A :=
  ⟨AdjoinRoot.root (F₀.map V.A.subtype),
    ⟨⟨AdjoinRoot.root (F₀.map V.A.subtype), ⟨X, by simp [adjoinRootEvL]⟩⟩, 1, by simp, by simp⟩⟩

@[simp] lemma coe_adjoinRootElem {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact (Nat.Prime p)] (V : UniformizerValuation K p)
    {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    [Fact (Irreducible (F₀.map V.A.subtype))]
    (α₀ : V.A)
    (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : (((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀)) ≠ 0) :
    ((V.adjoinRootElem hF₀_monic α₀ hroot hsimple :
      (V.adjoinRoot hF₀_monic α₀ hroot hsimple).A) : AdjoinRoot (F₀.map V.A.subtype)) =
      AdjoinRoot.root (F₀.map V.A.subtype) := rfl

@[simp] lemma φ_adjoinRootElem {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact (Nat.Prime p)] (V : UniformizerValuation K p)
    {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    [Fact (Irreducible (F₀.map V.A.subtype))]
    (α₀ : V.A)
    (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : (((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀)) ≠ 0) :
    (V.adjoinRoot hF₀_monic α₀ hroot hsimple).φ
      (V.adjoinRootElem hF₀_monic α₀ hroot hsimple) = V.φ α₀ := by
  have hmem' : V.adjoinRootEvL F₀ X ∈ V.adjoinRootB₀ F₀ := ⟨X, rfl⟩
  let z : V.adjoinRootB₀ F₀ := ⟨_, hmem'⟩
  let x : locSubring (V.adjoinRootB₀ F₀) (V.adjoinRootΨ₀ hF₀_monic α₀ hroot) :=
    V.adjoinRootElem hF₀_monic α₀ hroot hsimple
  have hloc : locFun (V.adjoinRootB₀ F₀) (V.adjoinRootΨ₀ hF₀_monic α₀ hroot) x =
      V.adjoinRootΨ₀ hF₀_monic α₀ hroot z / V.adjoinRootΨ₀ hF₀_monic α₀ hroot 1 :=
    locFun_eq (V.adjoinRootB₀ F₀) (V.adjoinRootΨ₀ hF₀_monic α₀ hroot) x
      (z := z) (s := 1) (by simp) (by simp [x, z, adjoinRootElem, adjoinRootEvL])
  change locFun (V.adjoinRootB₀ F₀) (V.adjoinRootΨ₀ hF₀_monic α₀ hroot) x = V.φ α₀
  rw [hloc, map_one, div_one, V.adjoinRootΨ₀_apply hF₀_monic α₀ hroot X hmem']
  simp

/-- Base-field RingHom `V.A →+* (V.adjoinRoot …).A` lifting `AdjoinRoot.of F`. -/
noncomputable def adjoinRootBaseHom {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact (Nat.Prime p)] (V : UniformizerValuation K p)
    {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    [Fact (Irreducible (F₀.map V.A.subtype))]
    (α₀ : V.A)
    (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : (((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀)) ≠ 0) :
    V.A →+* (V.adjoinRoot hF₀_monic α₀ hroot hsimple).A where
  toFun c := ⟨AdjoinRoot.of (F₀.map V.A.subtype) (c : K),
    ⟨⟨AdjoinRoot.of (F₀.map V.A.subtype) (c : K), ⟨C c, by simp [adjoinRootEvL]⟩⟩,
      1, by simp, by simp⟩⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma coe_adjoinRootBaseHom {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact (Nat.Prime p)] (V : UniformizerValuation K p)
    {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    [Fact (Irreducible (F₀.map V.A.subtype))]
    (α₀ : V.A)
    (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : (((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀)) ≠ 0)
    (c : V.A) :
    ((V.adjoinRootBaseHom hF₀_monic α₀ hroot hsimple c :
      (V.adjoinRoot hF₀_monic α₀ hroot hsimple).A) : AdjoinRoot (F₀.map V.A.subtype)) =
      AdjoinRoot.of (F₀.map V.A.subtype) (c : K) := rfl

@[simp] lemma φ_adjoinRootBaseHom {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact (Nat.Prime p)] (V : UniformizerValuation K p)
    {F₀ : V.A[X]} (hF₀_monic : F₀.Monic)
    [Fact (Irreducible (F₀.map V.A.subtype))]
    (α₀ : V.A)
    (hroot : V.φ (F₀.eval α₀) = 0)
    (hsimple : (((F₀ /ₘ (X - C α₀)).map V.φ).eval (V.φ α₀)) ≠ 0)
    (c : V.A) :
    (V.adjoinRoot hF₀_monic α₀ hroot hsimple).φ
      (V.adjoinRootBaseHom hF₀_monic α₀ hroot hsimple c) = V.φ c := by
  have hmem' : V.adjoinRootEvL F₀ (C c) ∈ V.adjoinRootB₀ F₀ := ⟨C c, rfl⟩
  let z : V.adjoinRootB₀ F₀ := ⟨_, hmem'⟩
  let x : locSubring (V.adjoinRootB₀ F₀) (V.adjoinRootΨ₀ hF₀_monic α₀ hroot) :=
    V.adjoinRootBaseHom hF₀_monic α₀ hroot hsimple c
  have hloc : locFun (V.adjoinRootB₀ F₀) (V.adjoinRootΨ₀ hF₀_monic α₀ hroot) x =
      V.adjoinRootΨ₀ hF₀_monic α₀ hroot z / V.adjoinRootΨ₀ hF₀_monic α₀ hroot 1 :=
    locFun_eq (V.adjoinRootB₀ F₀) (V.adjoinRootΨ₀ hF₀_monic α₀ hroot) x
      (z := z) (s := 1) (by simp) (by simp [x, z, adjoinRootBaseHom, adjoinRootEvL])
  change locFun (V.adjoinRootB₀ F₀) (V.adjoinRootΨ₀ hF₀_monic α₀ hroot) x = V.φ c
  rw [hloc, map_one, div_one, V.adjoinRootΨ₀_apply hF₀_monic α₀ hroot (C c) hmem']
  simp

end UniformizerValuation

end TruthMines.Results.InverseGaloisOverQ
