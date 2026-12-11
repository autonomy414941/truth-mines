import TruthMines.SchinzelHypothesisH.Equivalences

/-!
# Classical Number-Theoretic Consequences of Schinzel's Hypothesis H

Schinzel and Sierpiński (*Acta Arithmetica* **4** (1958), 185–208) showed that Hypothesis H (and in
several cases already its linear specialization `DicksonConjecture` or single-polynomial
specialization `BunyakovskyConjecture`) unifies a wide spectrum of classical problems on prime
patterns. This module proves unconditionally that the underlying polynomial tuples are valid
`ℤ`-irreducible Schinzel tuples and deduces the corresponding conditional consequences:

1. **Shifted-Prime Quotient Representations of Every Positive Rational (`dickson_implies_prime_sub_one_ratios`,
   `dickson_implies_prime_add_one_ratios`)**:
   Under `DicksonConjecture` (hence under `HypothesisH`), every positive rational number `q ∈ ℚ`
   (`0 < q`) admits infinitely many representations `q = (p₁ - 1) / (p₂ - 1)` with primes `p₁, p₂`
   and infinitely many representations `q = (p₁ + 1) / (p₂ + 1)` with primes `p₁, p₂`.
2. **Arbitrary-Length Cunningham Chains of Both Kinds (`dickson_implies_cunningham_chains_first_kind`,
   `dickson_implies_cunningham_chains_second_kind`)**:
   For every length `m ≥ 1`, both `{2^j X + (2^j - 1) : 0 ≤ j < m}` and
   `{2^j X - (2^j - 1) : 0 ≤ j < m}` are `m`-element Schinzel tuples (certified via unit product
   evaluations at `n₀ = -1` and `n₀ = 1` respectively), so `DicksonConjecture` implies infinitely
   many length-`m` Cunningham chains `p_{j+1} = 2 p_j + 1` and `p_{j+1} = 2 p_j - 1`.
3. **Twin Primes and Landau's `n² + 1` Problem (`dickson_implies_twin_primes`,
   `bunyakovsky_implies_landau_n_sq_add_one`)**.
-/

set_option autoImplicit false

namespace TruthMines.SchinzelHypothesisH

open Polynomial

noncomputable section

/-- Helper criterion: any finite family `F ⊆ ℤ[X]` of positive-slope linear polynomials admitting at
least one integer `n₀` where `∏ f ∈ F, f.eval n₀` is a unit (`±1`) is automatically a
`ℤ`-irreducible Schinzel tuple with all degrees equal to `1`. -/
theorem isSchinzelTupleZ_of_linear_unit_eval {F : Finset ℤ[X]}
    (hlin : ∀ f ∈ F, ∃ (a : ℤ) (b : ℤ), 0 < a ∧ f = C a * X + C b)
    (hunit : ∃ n₀ : ℤ, IsUnit (∏ f ∈ F, f.eval n₀)) :
    IsSchinzelTupleZ F ∧ ∀ f ∈ F, f.natDegree = 1 := by
  have hdeg_all : ∀ f ∈ F, f.natDegree = 1 := by
    intro f hf
    rcases hlin f hf with ⟨a, b, ha, rfl⟩
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ ha.ne']
  refine ⟨?_, hdeg_all⟩
  rw [isSchinzelTupleZ_iff_isSchinzelTupleQ]
  refine ⟨fun f hf => ?_, ?_⟩
  · rcases hlin f hf with ⟨a, b, ha, rfl⟩
    have hdeg1 : (C a * X + C b : ℤ[X]).natDegree = 1 := by
      rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ ha.ne']
    have hlc : (C a * X + C b : ℤ[X]).leadingCoeff = a := by
      rw [Polynomial.leadingCoeff, hdeg1]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero]
    have hmap_deg : ((C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ)).degree = 1 := by
      have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
      have hmap_eq : ((C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ)) =
          C (a : ℚ) * X + C (b : ℚ) := by simp
      have hmap_ndeg : ((C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ)).natDegree = 1 := by
        rw [hmap_eq, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ haQ]
      rw [Polynomial.degree_eq_natDegree
        (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hmap_ndeg; exact Nat.zero_ne_one hmap_ndeg),
        hmap_ndeg]
      rfl
    exact ⟨by omega, by linarith, Polynomial.irreducible_of_degree_eq_one hmap_deg⟩
  · rcases hunit with ⟨n₀, hu⟩
    intro p hp
    refine ⟨n₀, fun hdvd => ?_⟩
    have h1 : (∏ f ∈ F, f.eval n₀).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
    have hnat_dvd : p ∣ (∏ f ∈ F, f.eval n₀).natAbs := Int.ofNat_dvd_left.mp hdvd
    rw [h1] at hnat_dvd
    exact hp.not_dvd_one hnat_dvd

/-! ## Schinzel–Sierpiński Shifted-Prime Ratio Representations of `ℚ_{> 0}` -/

/-- **Schinzel–Sierpiński Shifted-Prime Quotient Theorem (`(p₁ - 1) / (p₂ - 1) = q`)**:
Under `DicksonConjecture` (and hence under `HypothesisH`), for every positive rational `q ∈ ℚ`
(`0 < q`), there exist infinitely many natural numbers `n` producing primes `p₁, p₂` with
`2 ≤ p₁`, `2 ≤ p₂` (in fact `3 ≤ p₁, p₂` for `n ≥ 1`) and `((p₁ : ℚ) - 1) / ((p₂ : ℚ) - 1) = q`. -/
theorem dickson_implies_prime_sub_one_ratios (hD : DicksonConjecture)
    {q : ℚ} (hq : 0 < q) :
    Set.Infinite {n : ℕ | 0 < n ∧
      ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
        p₁ = 2 * q.num.toNat * n + 1 ∧
        p₂ = 2 * q.den * n + 1 ∧
        ((p₁ : ℚ) - 1) / ((p₂ : ℚ) - 1) = q} := by
  classical
  have hnum_pos_Z : 0 < q.num := Rat.num_pos.mpr hq
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have ha_eq : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos_Z.le
  have ha_pos : 0 < a := by
    have : (0 : ℤ) < (a : ℤ) := by rwa [ha_eq]
    exact_mod_cast this
  have hb_pos : 0 < b := q.den_pos
  let f₁ : ℤ[X] := C (2 * (a : ℤ)) * X + C 1
  let f₂ : ℤ[X] := C (2 * (b : ℤ)) * X + C 1
  let F : Finset ℤ[X] := {f₁, f₂}
  have hF : IsSchinzelTupleZ F ∧ ∀ f ∈ F, f.natDegree = 1 := by
    refine isSchinzelTupleZ_of_linear_unit_eval (fun f hf => ?_) ⟨0, ?_⟩
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact ⟨2 * (a : ℤ), 1, by positivity, rfl⟩
      · exact ⟨2 * (b : ℤ), 1, by positivity, rfl⟩
    · have h1 : ∀ f ∈ F, f.eval 0 = 1 := by
        intro f hf
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl <;> simp [f₁, f₂]
      rw [Finset.prod_eq_one h1]
      exact isUnit_one
  have hinf := (hD F hF.1 hF.2).sdiff (Set.finite_singleton 0)
  refine hinf.mono ?_
  rintro n ⟨hsim, hn0⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hp1_int := hsim f₁ (by simp [F])
  have hp2_int := hsim f₂ (by simp [F])
  rcases isPositivePrimeInt_iff_exists_natPrime.mp hp1_int with ⟨p₁, hp₁, heq₁⟩
  rcases isPositivePrimeInt_iff_exists_natPrime.mp hp2_int with ⟨p₂, hp₂, heq₂⟩
  have hp₁_val : p₁ = 2 * a * n + 1 := by
    have hev : f₁.eval (n : ℤ) = ((2 * a * n + 1 : ℕ) : ℤ) := by
      simp [f₁]
    rw [hev] at heq₁
    exact_mod_cast heq₁.symm
  have hp₂_val : p₂ = 2 * b * n + 1 := by
    have hev : f₂.eval (n : ℤ) = ((2 * b * n + 1 : ℕ) : ℤ) := by
      simp [f₂]
    rw [hev] at heq₂
    exact_mod_cast heq₂.symm
  refine ⟨hn_pos, p₁, p₂, hp₁, hp₂, hp₁_val, hp₂_val, ?_⟩
  rw [hp₁_val, hp₂_val]
  push_cast
  rw [add_sub_cancel_right, add_sub_cancel_right]
  have h2n_ne : (2 : ℚ) * (n : ℚ) ≠ 0 := by positivity
  have hbQ_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  have haQ : (a : ℚ) = (q.num : ℚ) := by exact_mod_cast ha_eq
  calc (2 : ℚ) * (a : ℚ) * (n : ℚ) / (2 * (b : ℚ) * (n : ℚ))
    _ = ((a : ℚ) * (2 * (n : ℚ))) / ((b : ℚ) * (2 * (n : ℚ))) := by ring
    _ = (a : ℚ) / (b : ℚ) := mul_div_mul_right (a : ℚ) (b : ℚ) h2n_ne
    _ = (q.num : ℚ) / (q.den : ℚ) := by rw [haQ]
    _ = q := Rat.num_div_den q

/-- **Schinzel–Sierpiński Shifted-Prime Quotient Theorem (`(p₁ + 1) / (p₂ + 1) = q`)**:
Under `DicksonConjecture` (and hence under `HypothesisH`), every positive rational `q ∈ ℚ`
(`0 < q`) admits infinitely many representations `q = ((p₁ : ℚ) + 1) / ((p₂ : ℚ) + 1)` with primes
`p₁, p₂`. -/
theorem dickson_implies_prime_add_one_ratios (hD : DicksonConjecture)
    {q : ℚ} (hq : 0 < q) :
    Set.Infinite {n : ℕ | 0 < n ∧
      ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
        p₁ + 1 = 2 * q.num.toNat * n ∧
        p₂ + 1 = 2 * q.den * n ∧
        ((p₁ : ℚ) + 1) / ((p₂ : ℚ) + 1) = q} := by
  classical
  have hnum_pos_Z : 0 < q.num := Rat.num_pos.mpr hq
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have ha_eq : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos_Z.le
  have ha_pos : 0 < a := by
    have : (0 : ℤ) < (a : ℤ) := by rwa [ha_eq]
    exact_mod_cast this
  have hb_pos : 0 < b := q.den_pos
  let f₁ : ℤ[X] := C (2 * (a : ℤ)) * X + C (-1)
  let f₂ : ℤ[X] := C (2 * (b : ℤ)) * X + C (-1)
  let F : Finset ℤ[X] := {f₁, f₂}
  have hF : IsSchinzelTupleZ F ∧ ∀ f ∈ F, f.natDegree = 1 := by
    refine isSchinzelTupleZ_of_linear_unit_eval (fun f hf => ?_) ⟨0, ?_⟩
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact ⟨2 * (a : ℤ), -1, by positivity, rfl⟩
      · exact ⟨2 * (b : ℤ), -1, by positivity, rfl⟩
    · refine Finset.prod_induction _ IsUnit (fun _ _ hx hy => hx.mul hy) isUnit_one (fun f hf => ?_)
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> simp [f₁, f₂]
  have hinf := (hD F hF.1 hF.2).sdiff (Set.finite_singleton 0)
  refine hinf.mono ?_
  rintro n ⟨hsim, hn0⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  rcases isPositivePrimeInt_iff_exists_natPrime.mp (hsim f₁ (by simp [F])) with ⟨p₁, hp₁, heq₁⟩
  rcases isPositivePrimeInt_iff_exists_natPrime.mp (hsim f₂ (by simp [F])) with ⟨p₂, hp₂, heq₂⟩
  have hp₁_val : p₁ + 1 = 2 * a * n := by
    have hev : f₁.eval (n : ℤ) = 2 * (a : ℤ) * (n : ℤ) - 1 := by simp [f₁]; ring
    rw [hev] at heq₁
    have : ((p₁ + 1 : ℕ) : ℤ) = ((2 * a * n : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hp₂_val : p₂ + 1 = 2 * b * n := by
    have hev : f₂.eval (n : ℤ) = 2 * (b : ℤ) * (n : ℤ) - 1 := by simp [f₂]; ring
    rw [hev] at heq₂
    have : ((p₂ + 1 : ℕ) : ℤ) = ((2 * b * n : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨hn_pos, p₁, p₂, hp₁, hp₂, hp₁_val, hp₂_val, ?_⟩
  have hp₁Q : (p₁ : ℚ) + 1 = 2 * (a : ℚ) * (n : ℚ) := by exact_mod_cast hp₁_val
  have hp₂Q : (p₂ : ℚ) + 1 = 2 * (b : ℚ) * (n : ℚ) := by exact_mod_cast hp₂_val
  rw [hp₁Q, hp₂Q]
  have h2n_ne : (2 : ℚ) * (n : ℚ) ≠ 0 := by positivity
  have haQ : (a : ℚ) = (q.num : ℚ) := by exact_mod_cast ha_eq
  calc (2 : ℚ) * (a : ℚ) * (n : ℚ) / (2 * (b : ℚ) * (n : ℚ))
    _ = ((a : ℚ) * (2 * (n : ℚ))) / ((b : ℚ) * (2 * (n : ℚ))) := by ring
    _ = (a : ℚ) / (b : ℚ) := mul_div_mul_right (a : ℚ) (b : ℚ) h2n_ne
    _ = (q.num : ℚ) / (q.den : ℚ) := by rw [haQ]
    _ = q := Rat.num_div_den q

/-! ## Arbitrary-Length Cunningham Chains of Both Kinds -/

/-- `j`-th polynomial `2^j X + (2^j - 1)` of a Cunningham chain of the first kind. -/
def cunninghamFirstPoly (j : ℕ) : ℤ[X] :=
  C ((2 : ℤ) ^ j) * X + C ((2 : ℤ) ^ j - 1)

/-- `j`-th polynomial `2^j X - (2^j - 1)` of a Cunningham chain of the second kind. -/
def cunninghamSecondPoly (j : ℕ) : ℤ[X] :=
  C ((2 : ℤ) ^ j) * X + C (1 - (2 : ℤ) ^ j)

/-- Unconditional validity of the length-`m` Cunningham chain tuple of the first kind. -/
theorem isSchinzelTupleZ_cunninghamFirst (m : ℕ) :
    IsSchinzelTupleZ ((Finset.range m).image cunninghamFirstPoly) ∧
      ∀ f ∈ (Finset.range m).image cunninghamFirstPoly, f.natDegree = 1 := by
  refine isSchinzelTupleZ_of_linear_unit_eval (fun f hf => ?_) ⟨-1, ?_⟩
  · rw [Finset.mem_image] at hf
    rcases hf with ⟨j, _, rfl⟩
    exact ⟨(2 : ℤ) ^ j, (2 : ℤ) ^ j - 1, by positivity, rfl⟩
  · refine Finset.prod_induction _ IsUnit (fun _ _ hx hy => hx.mul hy) isUnit_one (fun f hf => ?_)
    rw [Finset.mem_image] at hf
    rcases hf with ⟨j, _, rfl⟩
    have hev : (cunninghamFirstPoly j).eval (-1) = -1 := by
      simp [cunninghamFirstPoly]
      ring
    rw [hev]
    simp

/-- Unconditional validity of the length-`m` Cunningham chain tuple of the second kind. -/
theorem isSchinzelTupleZ_cunninghamSecond (m : ℕ) :
    IsSchinzelTupleZ ((Finset.range m).image cunninghamSecondPoly) ∧
      ∀ f ∈ (Finset.range m).image cunninghamSecondPoly, f.natDegree = 1 := by
  refine isSchinzelTupleZ_of_linear_unit_eval (fun f hf => ?_) ⟨1, ?_⟩
  · rw [Finset.mem_image] at hf
    rcases hf with ⟨j, _, rfl⟩
    exact ⟨(2 : ℤ) ^ j, 1 - (2 : ℤ) ^ j, by positivity, rfl⟩
  · refine Finset.prod_induction _ IsUnit (fun _ _ hx hy => hx.mul hy) isUnit_one (fun f hf => ?_)
    rw [Finset.mem_image] at hf
    rcases hf with ⟨j, _, rfl⟩
    have hev : (cunninghamSecondPoly j).eval 1 = 1 := by
      simp [cunninghamSecondPoly]
    rw [hev]
    exact isUnit_one

/-- **Arbitrary-Length Cunningham Chains of the First Kind under `DicksonConjecture`**:
For every `m ≥ 1`, `DicksonConjecture` implies infinitely many `n : ℕ` such that the `m` integers
`p_j = 2^j n + (2^j - 1)` (`0 ≤ j < m`, satisfying `p_{j+1} = 2 p_j + 1`) are all prime. -/
theorem dickson_implies_cunningham_chains_first_kind (hD : DicksonConjecture) (m : ℕ) :
    Set.Infinite {n : ℕ | ∀ j < m, Nat.Prime (2 ^ j * n + (2 ^ j - 1))} := by
  have hF := isSchinzelTupleZ_cunninghamFirst m
  refine (hD _ hF.1 hF.2).mono ?_
  intro n hsim j hj
  have hmem : cunninghamFirstPoly j ∈ (Finset.range m).image cunninghamFirstPoly :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  have hp := hsim _ hmem
  have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  let p_nat : ℕ := 2 ^ j * n + (2 ^ j - 1)
  have hev : (cunninghamFirstPoly j).eval (n : ℤ) = (p_nat : ℤ) := by
    simp [cunninghamFirstPoly, p_nat, h2j]
  rw [hev] at hp
  have hprime := hp.2
  rwa [Int.natAbs_natCast] at hprime

/-- **Arbitrary-Length Cunningham Chains of the Second Kind under `DicksonConjecture`**:
For every `m ≥ 1`, `DicksonConjecture` implies infinitely many `n : ℕ` (`n ≥ 2`) such that the `m`
integers `p_j = 2^j n - (2^j - 1)` (`0 ≤ j < m`, satisfying `p_{j+1} = 2 p_j - 1`) are all prime. -/
theorem dickson_implies_cunningham_chains_second_kind (hD : DicksonConjecture) (m : ℕ) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧ ∀ j < m, Nat.Prime (2 ^ j * n - (2 ^ j - 1))} := by
  have hF := isSchinzelTupleZ_cunninghamSecond m
  have hinf := (hD _ hF.1 hF.2).sdiff ({0, 1} : Set ℕ).toFinite
  refine hinf.mono ?_
  rintro n ⟨hsim, hn01⟩
  have hn2 : 2 ≤ n := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn01
    omega
  refine ⟨hn2, fun j hj => ?_⟩
  have hmem : cunninghamSecondPoly j ∈ (Finset.range m).image cunninghamSecondPoly :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  have hp := hsim _ hmem
  have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hle : 2 ^ j - 1 ≤ 2 ^ j * n :=
    (Nat.sub_le _ _).trans (by simpa using Nat.mul_le_mul_left (2 ^ j) (by omega : 1 ≤ n))
  let p_nat : ℕ := 2 ^ j * n - (2 ^ j - 1)
  have hev : (cunninghamSecondPoly j).eval (n : ℤ) = (p_nat : ℤ) := by
    simp [cunninghamSecondPoly, p_nat, hle, h2j]
    ring
  rw [hev] at hp
  have hprime := hp.2
  rwa [Int.natAbs_natCast] at hprime

/-! ## Twin Primes and Landau's Fourth Problem (`n² + 1`) -/

/-- **Twin Prime Conjecture from `DicksonConjecture` (and `HypothesisH`)**:
Using `F = {2 X + 1, 2 X + 3}` (unit product `-1` at `n₀ = -1`), `DicksonConjecture` implies
infinitely many `n : ℕ` such that both `2 n + 1` and `2 n + 3` are prime. -/
theorem dickson_implies_twin_primes (hD : DicksonConjecture) :
    Set.Infinite {n : ℕ | Nat.Prime (2 * n + 1) ∧ Nat.Prime (2 * n + 3)} := by
  let f₁ : ℤ[X] := C 2 * X + C 1
  let f₂ : ℤ[X] := C 2 * X + C 3
  let F : Finset ℤ[X] := {f₁, f₂}
  have hne : f₁ ≠ f₂ := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    norm_num [f₁, f₂] at this
  have hF : IsSchinzelTupleZ F ∧ ∀ f ∈ F, f.natDegree = 1 := by
    refine isSchinzelTupleZ_of_linear_unit_eval (fun f hf => ?_) ⟨-1, ?_⟩
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact ⟨2, 1, by decide, rfl⟩
      · exact ⟨2, 3, by decide, rfl⟩
    · rw [Finset.prod_pair hne]
      have : f₁.eval (-1) * f₂.eval (-1) = -1 := by simp [f₁, f₂]
      rw [this]
      simp
  refine (hD F hF.1 hF.2).mono ?_
  intro n hsim
  have h1 := hsim f₁ (by simp [F])
  have h2 := hsim f₂ (by simp [F])
  let p₁ : ℕ := 2 * n + 1
  let p₂ : ℕ := 2 * n + 3
  have hev1 : f₁.eval (n : ℤ) = (p₁ : ℤ) := by simp [f₁, p₁]
  have hev2 : f₂.eval (n : ℤ) = (p₂ : ℤ) := by simp [f₂, p₂]
  rw [hev1] at h1
  rw [hev2] at h2
  have hp1 := h1.2; rw [Int.natAbs_natCast] at hp1
  have hp2 := h2.2; rw [Int.natAbs_natCast] at hp2
  exact ⟨hp1, hp2⟩

/-- **Landau's Fourth Problem (`n² + 1` Primes) from `BunyakovskyConjecture` (and `HypothesisH`)**:
`X² + 1 ∈ ℤ[X]` is a valid singleton Schinzel tuple, so `BunyakovskyConjecture` implies infinitely
many `n : ℕ` such that `n² + 1` is prime. -/
theorem bunyakovsky_implies_landau_n_sq_add_one (hB : BunyakovskyConjecture) :
    Set.Infinite {n : ℕ | Nat.Prime (n ^ 2 + 1)} := by
  let f : ℤ[X] := X ^ 2 + C 1
  have hmon : f.Monic := by
    dsimp [f]
    exact Polynomial.monic_X_pow_add_C (1 : ℤ) (by decide : 2 ≠ 0)
  have hdeg : f.natDegree = 2 := by
    dsimp [f]
    exact Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ℤ))
  have hirr : Irreducible f :=
    monic_quadratic_irreducible_of_no_int_root hmon hdeg fun x => by
      have : 0 < f.eval x := by
        simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        nlinarith [sq_nonneg x]
      exact this.ne'
  have hF : IsSchinzelTupleZ {f} := by
    refine ⟨fun g hg => ?_, fun p hp => ⟨0, ?_⟩⟩
    · rw [Finset.mem_singleton] at hg
      subst hg
      rw [hdeg, hmon.leadingCoeff]
      exact ⟨by decide, by decide, hirr⟩
    · have hev0 : (∏ g ∈ ({f} : Finset ℤ[X]), g.eval 0) = 1 := by simp [f]
      rw [hev0]
      intro hdvd
      exact hp.not_dvd_one (Int.ofNat_dvd_left.mp hdvd)
  refine (hB f hF).mono ?_
  intro n hp
  have hpf : IsPositivePrimeInt (f.eval (n : ℤ)) := hp
  let p_nat : ℕ := n ^ 2 + 1
  have hev : f.eval (n : ℤ) = (p_nat : ℤ) := by simp [f, p_nat]
  rw [hev] at hpf
  have hprime := hpf.2
  rwa [Int.natAbs_natCast] at hprime

end

end TruthMines.SchinzelHypothesisH
