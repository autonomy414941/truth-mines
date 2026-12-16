import TruthMines.UnconditionalPrimeGaps.TwoArrayPrimeSieve
import TruthMines.UnconditionalPrimeGaps.ProbedEulerBromwich

/-!
# Arithmetic Progression Duality and `χ`-Basis Diagonalization for the Probed Sieve

First half of the arithmetic progression bridge for the three-array probed sieve
(continued in `ProbedOrdinarySieveCoupled`). Diagonalizes `sieveFactor` into the
multiplicative `chiSqFree` basis over `coupledSmoothSet` and compares the discrete
arithmetic progression sum over `(X, 2X] ∩ {m ≡ v₀ (mod W₀)}` against the finite-universe
average modulo `universeModulus W' N = ∏_{p ∈ primeUniverse W' N} p`.

## Main Results
- `sieveFactor_eq_sum_coupledSimplex_chi` & `sieveFactor_atom_eq_sum_coupledSmoothSet`:
  exact diagonalization of `sieveFactor` into the multiplicative `chiSqFree` basis and
  zero-error support extension for smooth exponential atoms onto `coupledSmoothSet`.
- `abs_probedSieveBilinear_sub_universeAvg_le`: elementary CRT progression-count comparison
  between `(X, 2X] ∩ {m ≡ v₀ (mod W₀)}` and the finite-universe average modulo
  `universeModulus W' N` under `γ₁ + γ₂ + ∑ cutoff ≤ 15 / 4`.
-/

open scoped BigOperators
open Complex MeasureTheory

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Multiplicative `χ`-Basis Diagonalization of `sieveFactor` -/

/-- Prime-level Selberg diagonalization factor: `-1` if `p ∣ M`, and `1 / (p - 1)` otherwise. -/
noncomputable def chiPrime (p M : ℕ) : ℝ :=
  if p ∣ M then -1 else 1 / (((p - 1 : ℕ) : ℝ))

lemma chiPrime_mod (p M : ℕ) : chiPrime p M = chiPrime p (M % p) := by
  unfold chiPrime
  have hdvd : p ∣ M ↔ p ∣ M % p := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  by_cases h : p ∣ M
  · have hm : p ∣ M % p := hdvd.mp h
    simp [h, hm]
  · have hm : ¬ (p ∣ M % p) := fun hc => h (hdvd.mpr hc)
    simp [h, hm]

/-- Squarefree Selberg diagonalization factor `(1 / φ(r)) * ∑_{d ∣ gcd(r, M)} μ(d) d`. -/
noncomputable def chiSqFree (r M : ℕ) : ℝ :=
  (1 / (r.totient : ℝ)) *
    ∑ d ∈ (Nat.gcd r M).divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (d : ℝ)

@[simp] lemma chiSqFree_one (M : ℕ) : chiSqFree 1 M = 1 := by
  simp [chiSqFree]

lemma chiSqFree_prime {p : ℕ} (hp : Nat.Prime p) (M : ℕ) :
    chiSqFree p M = chiPrime p M := by
  unfold chiSqFree chiPrime
  rw [Nat.totient_prime hp]
  have hpm1_pos : (0 : ℝ) < (((p - 1 : ℕ) : ℝ)) := by
    have : 1 ≤ p - 1 := by have := hp.two_le; omega
    exact_mod_cast this
  by_cases hd : p ∣ M
  · rw [ite_eq_left hd, Nat.gcd_eq_left hd, hp.divisors,
      Finset.sum_pair hp.ne_one.symm]
    simp only [ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp, Int.cast_one, Int.cast_neg,
      Nat.cast_one, mul_one, neg_one_mul]
    have hsub : (1 : ℝ) + -(p : ℝ) = -(((p - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]; ring
    rw [hsub]
    field_simp [hpm1_pos.ne']
  · rw [ite_eq_right hd, (hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one]
    simp

private lemma gcd_mul_left_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (M : ℕ) :
    Nat.gcd (a * b) M = Nat.gcd a M * Nat.gcd b M := by
  refine Nat.dvd_antisymm ?_ ?_
  · set g := Nat.gcd (a * b) M
    have hg_ab : g ∣ a * b := Nat.gcd_dvd_left (a * b) M
    have hg_M : g ∣ M := Nat.gcd_dvd_right (a * b) M
    have h1 : g ∣ Nat.gcd g a * b := by
      rw [← Nat.gcd_mul_right g b a]
      exact Nat.dvd_gcd (dvd_mul_right g b) hg_ab
    have h2 : g ∣ Nat.gcd g a * Nat.gcd g b := by
      rw [← Nat.gcd_mul_left (Nat.gcd g a) g b]
      exact Nat.dvd_gcd (by rw [mul_comm]; exact dvd_mul_right g (Nat.gcd g a)) h1
    have hd1 : Nat.gcd g a ∣ Nat.gcd a M :=
      Nat.dvd_gcd (Nat.gcd_dvd_right g a) (dvd_trans (Nat.gcd_dvd_left g a) hg_M)
    have hd2 : Nat.gcd g b ∣ Nat.gcd b M :=
      Nat.dvd_gcd (Nat.gcd_dvd_right g b) (dvd_trans (Nat.gcd_dvd_left g b) hg_M)
    exact dvd_trans h2 (Nat.mul_dvd_mul hd1 hd2)
  · have hcop_g : Nat.Coprime (Nat.gcd a M) (Nat.gcd b M) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_left a M)).coprime_dvd_right
        (Nat.gcd_dvd_left b M)
    exact Nat.dvd_gcd
      (Nat.mul_dvd_mul (Nat.gcd_dvd_left a M) (Nat.gcd_dvd_left b M))
      (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a M) (Nat.gcd_dvd_right b M))

private lemma divisors_mul_eq_image_of_coprime {g₁ g₂ : ℕ} (hcop : Nat.Coprime g₁ g₂) :
    (g₁ * g₂).divisors =
      (g₁.divisors ×ˢ g₂.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
  classical
  ext d
  simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors]
  constructor
  · rintro ⟨hd_dvd, hmul_ne⟩
    have hg1_ne : g₁ ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hg2_ne : g₂ ≠ 0 := right_ne_zero_of_mul hmul_ne
    refine ⟨(Nat.gcd d g₁, Nat.gcd d g₂),
      ⟨⟨Nat.gcd_dvd_right d g₁, hg1_ne⟩, ⟨Nat.gcd_dvd_right d g₂, hg2_ne⟩⟩, ?_⟩
    refine Nat.dvd_antisymm ?_ ?_
    · have hcop_d : Nat.Coprime (Nat.gcd d g₁) (Nat.gcd d g₂) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d g₁)).coprime_dvd_right
          (Nat.gcd_dvd_right d g₂)
      exact hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d g₁) (Nat.gcd_dvd_left d g₂)
    · have h1 : d ∣ Nat.gcd d g₁ * g₂ := by
        rw [← Nat.gcd_mul_right d g₂ g₁]
        exact Nat.dvd_gcd (dvd_mul_right d g₂) hd_dvd
      rw [← Nat.gcd_mul_left (Nat.gcd d g₁) d g₂]
      exact Nat.dvd_gcd (by rw [mul_comm]; exact dvd_mul_right d (Nat.gcd d g₁)) h1
  · rintro ⟨⟨d₁, d₂⟩, ⟨⟨hd₁, hg₁⟩, ⟨hd₂, hg₂⟩⟩, rfl⟩
    exact ⟨Nat.mul_dvd_mul hd₁ hd₂, mul_ne_zero hg₁ hg₂⟩

private lemma mul_injOn_divisors_of_coprime {g₁ g₂ : ℕ} (hcop : Nat.Coprime g₁ g₂) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      ((g₁.divisors ×ˢ g₂.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨hd₁1, hd₁2⟩
  rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨hd₂1, hd₂2⟩
  have h11 := (Nat.mem_divisors.mp hd₁1).1
  have h12 := (Nat.mem_divisors.mp hd₁2).1
  have h21 := (Nat.mem_divisors.mp hd₂1).1
  have h22 := (Nat.mem_divisors.mp hd₂2).1
  have hg1_ne := (Nat.mem_divisors.mp hd₁1).2
  have hp1_pos : 0 < p₁.1 :=
    Nat.pos_of_ne_zero (fun h0 => hg1_ne (by rw [h0] at h11; exact zero_dvd_iff.mp h11))
  have heq_mul : p₁.1 * p₁.2 = p₂.1 * p₂.2 := heq
  have hp1_eq : p₁.1 = p₂.1 := by
    refine Nat.dvd_antisymm ?_ ?_
    · have hc : Nat.Coprime p₁.1 p₂.2 :=
        (hcop.coprime_dvd_left h11).coprime_dvd_right h22
      exact hc.dvd_of_dvd_mul_right ⟨p₁.2, heq_mul.symm⟩
    · have hc : Nat.Coprime p₂.1 p₁.2 :=
        (hcop.coprime_dvd_left h21).coprime_dvd_right h12
      exact hc.dvd_of_dvd_mul_right ⟨p₂.2, heq_mul⟩
  have hp2_eq : p₁.2 = p₂.2 := by
    rw [hp1_eq] at heq_mul
    exact Nat.eq_of_mul_eq_mul_left (hp1_eq ▸ hp1_pos) heq_mul
  exact Prod.ext hp1_eq hp2_eq

lemma chiSqFree_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (M : ℕ) :
    chiSqFree (a * b) M = chiSqFree a M * chiSqFree b M := by
  classical
  unfold chiSqFree
  rw [Nat.totient_mul hcop, Nat.cast_mul, gcd_mul_left_of_coprime hcop M]
  set g₁ := Nat.gcd a M
  set g₂ := Nat.gcd b M
  have hcop_g : Nat.Coprime g₁ g₂ :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left a M)).coprime_dvd_right (Nat.gcd_dvd_left b M)
  rw [divisors_mul_eq_image_of_coprime hcop_g,
    Finset.sum_image (mul_injOn_divisors_of_coprime hcop_g), Finset.sum_product]
  have hterm : ∀ d₁ ∈ g₁.divisors, ∀ d₂ ∈ g₂.divisors,
      ((ArithmeticFunction.moebius (d₁ * d₂) : ℤ) : ℝ) * (((d₁ * d₂ : ℕ) : ℝ)) =
        (((ArithmeticFunction.moebius d₁ : ℤ) : ℝ) * (d₁ : ℝ)) *
          (((ArithmeticFunction.moebius d₂ : ℤ) : ℝ) * (d₂ : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂
    have hc : Nat.Coprime d₁ d₂ :=
      (hcop_g.coprime_dvd_left (Nat.dvd_of_mem_divisors hd₁)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hd₂)
    have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
    change (ArithmeticFunction.moebius (d₁ * d₂) : ℤ) =
      (ArithmeticFunction.moebius d₁ : ℤ) * (ArithmeticFunction.moebius d₂ : ℤ) at hm
    rw [hm, Int.cast_mul, Nat.cast_mul]
    ring
  have hsum_eq :
      (∑ d₁ ∈ g₁.divisors, ∑ d₂ ∈ g₂.divisors,
        ((ArithmeticFunction.moebius (d₁ * d₂) : ℤ) : ℝ) * (((d₁ * d₂ : ℕ) : ℝ))) =
      (∑ d₁ ∈ g₁.divisors, ((ArithmeticFunction.moebius d₁ : ℤ) : ℝ) * (d₁ : ℝ)) *
        (∑ d₂ ∈ g₂.divisors, ((ArithmeticFunction.moebius d₂ : ℤ) : ℝ) * (d₂ : ℝ)) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun d₁ hd₁ =>
      Finset.sum_congr rfl (fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂))
  rw [hsum_eq, ← one_div_mul_one_div]
  ring

lemma chiSqFree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (M : ℕ) :
    chiSqFree (∏ p ∈ S, p) M = ∏ p ∈ S, chiPrime p M := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p₀ s hp₀ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hp₀_pr : Nat.Prime p₀ := hS p₀ (Finset.mem_cons_self p₀ s)
    have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_cons_of_mem hp)
    have hcop : Nat.Coprime p₀ (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right (fun p hp =>
        (hp₀_pr.coprime_iff_not_dvd.mpr fun hdvd =>
          hp₀ (((Nat.dvd_prime (hs_pr p hp)).mp hdvd).resolve_left hp₀_pr.ne_one ▸ hp)))
    rw [chiSqFree_mul_of_coprime hcop M, chiSqFree_prime hp₀_pr M, ih hs_pr]

/-- **Exact Multiplicative `χ`-Basis Diagonalization of `sieveFactor`**:
Swapping the Selberg divisor sum and tuple weight sum expresses `sieveFactor` identically in the
factorized `chiSqFree` basis on `coupledSimplex`. -/
theorem sieveFactor_eq_sum_coupledSimplex_chi {k W' : ℕ} {Z : ℝ} (hZ0 : 0 ≤ Z)
    (y : (Fin (k + 1) → ℕ) → ℝ) (h_vec : Fin (k + 1) → ℕ) (m : ℕ) :
    sieveFactor W' Z y h_vec m =
      ∑ u ∈ coupledSimplex (k + 1) W' Z,
        y u * ∏ i : Fin (k + 1), chiSqFree (u i) (m + h_vec i) := by
  classical
  unfold sieveFactor
  have hrewrite :
      ∀ d ∈ (coupledSimplex (k + 1) W' Z).filter (fun d => ∀ i : Fin (k + 1), d i ∣ m + h_vec i),
        selbergWeight W' Z y d =
          ∑ u ∈ coupledSimplex (k + 1) W' Z,
            if ∀ i : Fin (k + 1), d i ∣ u i then
              (∏ i : Fin (k + 1), ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)) *
                (y u / ∏ i : Fin (k + 1), ((u i).totient : ℝ))
            else 0 := by
    intro d hd
    have hd_mem : d ∈ coupledSimplex (k + 1) W' Z := (Finset.mem_filter.mp hd).1
    unfold selbergWeight
    rw [ite_eq_left hd_mem, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hu_coord := ((mem_coupledSimplex hZ0).mp hu).1
  let D_u : Finset (Fin (k + 1) → ℕ) :=
    Fintype.piFinset (fun i : Fin (k + 1) => (Nat.gcd (u i) (m + h_vec i)).divisors)
  have hfilter_eq :
      ((coupledSimplex (k + 1) W' Z).filter
        (fun d => ∀ i : Fin (k + 1), d i ∣ m + h_vec i)).filter
          (fun d => ∀ i : Fin (k + 1), d i ∣ u i) = D_u := by
    ext d
    simp only [D_u, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hd_m⟩, hd_u⟩
      intro i
      have hu_ne : u i ≠ 0 := by have := (hu_coord i).1; omega
      exact ⟨Nat.dvd_gcd (hd_u i) (hd_m i),
        fun hg0 => hu_ne (Nat.eq_zero_of_gcd_eq_zero_left hg0)⟩
    · intro hpi
      have hd_u : ∀ i : Fin (k + 1), d i ∣ u i :=
        fun i => dvd_trans (hpi i).1 (Nat.gcd_dvd_left (u i) (m + h_vec i))
      have hd_m : ∀ i : Fin (k + 1), d i ∣ m + h_vec i :=
        fun i => dvd_trans (hpi i).1 (Nat.gcd_dvd_right (u i) (m + h_vec i))
      exact ⟨⟨mem_coupledSimplex_of_dvd hZ0 hu hd_u, hd_m⟩, hd_u⟩
  rw [← Finset.sum_filter, hfilter_eq]
  have hpull :
      (∑ x ∈ D_u,
        (∏ i : Fin (k + 1), ((ArithmeticFunction.moebius (x i) : ℤ) : ℝ) * (x i : ℝ)) *
          (y u / ∏ i : Fin (k + 1), ((u i).totient : ℝ))) =
      (y u / ∏ i : Fin (k + 1), ((u i).totient : ℝ)) *
        (∑ x ∈ D_u,
          ∏ i : Fin (k + 1), ((ArithmeticFunction.moebius (x i) : ℤ) : ℝ) * (x i : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  rw [hpull]
  have hpi_sum :
      (∑ x ∈ D_u,
        ∏ i : Fin (k + 1), ((ArithmeticFunction.moebius (x i) : ℤ) : ℝ) * (x i : ℝ)) =
      ∏ i : Fin (k + 1),
        ∑ d_i ∈ (Nat.gcd (u i) (m + h_vec i)).divisors,
          ((ArithmeticFunction.moebius d_i : ℤ) : ℝ) * (d_i : ℝ) := by
    dsimp [D_u]
    exact (Finset.prod_univ_sum (t := fun i : Fin (k + 1) => (Nat.gcd (u i) (m + h_vec i)).divisors)
      (f := fun (_ : Fin (k + 1)) (d_i : ℕ) =>
        ((ArithmeticFunction.moebius d_i : ℤ) : ℝ) * (d_i : ℝ))).symm
  rw [hpi_sum, div_eq_mul_one_div, mul_assoc]
  congr 1
  have hinv_prod :
      (1 : ℝ) / (∏ i : Fin (k + 1), ((u i).totient : ℝ)) =
        ∏ i : Fin (k + 1), ((1 : ℝ) / ((u i).totient : ℝ)) := by
    simp [one_div, Finset.prod_inv_distrib]
  rw [hinv_prod, ← Finset.prod_mul_distrib]
  rfl

/-- Pairwise-coprime `n`-tuples whose prime factors belong to a finite prime set `S`. -/
def coupledPrimeSet (n : ℕ) (S : Finset ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => S.powerset.image (fun T => ∏ p ∈ T, p))).filter
    (fun u => ∀ i j : Fin n, i ≠ j → Nat.Coprime (u i) (u j))

/-- Pairwise-coprime `n`-tuples drawn from `smoothSqFreeSet W N`. -/
def coupledSmoothSet (n W N : ℕ) : Finset (Fin n → ℕ) :=
  coupledPrimeSet n (primeUniverse W N)

lemma mem_coupledSmoothSet {n W N : ℕ} {u : Fin n → ℕ} :
    u ∈ coupledSmoothSet n W N ↔
      (∀ i : Fin n, u i ∈ smoothSqFreeSet W N) ∧
        (∀ i j : Fin n, i ≠ j → Nat.Coprime (u i) (u j)) := by
  simp [coupledSmoothSet, coupledPrimeSet, smoothSqFreeSet, Fintype.mem_piFinset]

lemma coupledSimplex_subset_coupledSmoothSet {n W N : ℕ} {Z : ℝ}
    (hZ0 : 0 ≤ Z) (hZN : Z ≤ (N : ℝ)) :
    coupledSimplex n W Z ⊆ coupledSmoothSet n W N := by
  intro u hu
  rcases (mem_coupledSimplex hZ0).mp hu with ⟨hu_coord, hu_prod, hu_pw⟩
  refine mem_coupledSmoothSet.mpr ⟨fun i => ?_, hu_pw⟩
  have h1 : u i ≤ ∏ j : Fin n, u j :=
    Nat.le_of_dvd (Finset.prod_pos (fun j _ => (hu_coord j).1))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hleN : u i ≤ N := by
    have hr : (u i : ℝ) ≤ (N : ℝ) :=
      le_trans (by exact_mod_cast h1) (le_trans hu_prod hZN)
    exact_mod_cast hr
  have hmem_sq : u i ∈ sqFreeCoprimeIcc W N :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hu_coord i).1, hleN⟩,
      (hu_coord i).2.1, (hu_coord i).2.2⟩
  exact sqFreeCoprimeIcc_subset_smoothSqFreeSet le_rfl hmem_sq

/-- Zero-error support extension of `sieveFactor` for a smooth simplex atom `A` with
`A.cutoff ≤ γ` and `Z = exp (γ * logR) ≤ N`: tuples outside `coupledSimplex` have
`∏ u_i > R^γ ≥ R^{A.cutoff}`, where `A.eval` vanishes identically. -/
theorem sieveFactor_atom_eq_sum_coupledSmoothSet {k W' N : ℕ}
    {γ logR : ℝ} (hlogR : 0 < logR)
    (A : SmoothExpSimplexAtom (k + 1)) (hcut : A.cutoff ≤ γ)
    (hZN : Real.exp (γ * logR) ≤ (N : ℝ))
    (h_vec : Fin (k + 1) → ℕ) (m : ℕ) :
    let Z : ℝ := Real.exp (γ * logR)
    let y_A : (Fin (k + 1) → ℕ) → ℝ :=
      fun u => A.eval (fun i => Real.log (u i : ℝ) / logR)
    sieveFactor W' Z y_A h_vec m =
      ∑ u ∈ coupledSmoothSet (k + 1) W' N,
        A.eval (fun i => Real.log (u i : ℝ) / logR) *
          ∏ i : Fin (k + 1), chiSqFree (u i) (m + h_vec i) := by
  intro Z y_A
  have hZ0 : 0 ≤ Z := (Real.exp_pos _).le
  rw [sieveFactor_eq_sum_coupledSimplex_chi hZ0 y_A h_vec m]
  refine Finset.sum_subset (coupledSimplex_subset_coupledSmoothSet hZ0 hZN) ?_
  intro u hu_sm hu_not
  rcases mem_coupledSmoothSet.mp hu_sm with ⟨hu_each, hu_pw⟩
  have hu_props : ∀ i : Fin (k + 1), 1 ≤ u i ∧ Squarefree (u i) ∧ Nat.Coprime (u i) W' :=
    fun i => mem_smoothSqFreeSet_props (hu_each i)
  have hgt_Z : Z < ((∏ i : Fin (k + 1), u i : ℕ) : ℝ) := by
    by_contra hle
    push Not at hle
    exact hu_not ((mem_coupledSimplex hZ0).mpr ⟨hu_props, hle, hu_pw⟩)
  have hsum_log :
      γ < ∑ i : Fin (k + 1), Real.log (u i : ℝ) / logR := by
    rw [← Finset.sum_div]
    have hlog_prod :
        Real.log (((∏ i : Fin (k + 1), u i : ℕ) : ℝ)) =
          ∑ i : Fin (k + 1), Real.log (u i : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun i _ => by
        have : (0 : ℝ) < (u i : ℝ) := by exact_mod_cast (hu_props i).1
        exact this.ne')]
    have hlt_log : γ * logR < Real.log (((∏ i : Fin (k + 1), u i : ℕ) : ℝ)) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hgt_Z
      rwa [Real.log_exp] at h1
    rw [hlog_prod] at hlt_log
    exact (lt_div_iff₀ hlogR).mpr hlt_log
  have heval0 : A.eval (fun i => Real.log (u i : ℝ) / logR) = 0 := by
    unfold SmoothExpSimplexAtom.eval
    have hmax0 : max (0 : ℝ) (A.cutoff - ∑ i : Fin (k + 1), Real.log (u i : ℝ) / logR) = 0 :=
      max_eq_left (by linarith)
    rw [hmax0, zero_pow (by have := A.order_pos; omega), zero_div, mul_zero]
  simp [y_A, heval0]


/-! ## Section 2: Finite-Universe CRT Progression Duality (`N_set` vs. Mod `universeModulus`) -/

/-- Product of all active primes in `primeUniverse W N`. -/
def universeModulus (W N : ℕ) : ℕ :=
  ∏ p ∈ primeUniverse W N, p

lemma one_le_universeModulus (W N : ℕ) : 1 ≤ universeModulus W N :=
  Finset.prod_pos (fun _ hp => (mem_primeUniverse.mp hp).2.1.pos)

private lemma dvd_prod_of_prime_subset {U : Finset ℕ} {m : ℕ}
    (hU : ∀ p ∈ U, Nat.Prime p ∧ p ∣ m) :
    (∏ p ∈ U, p) ∣ m := by
  classical
  induction U using Finset.cons_induction with
  | empty => simp
  | cons p₀ s hp₀ ih =>
    rw [Finset.prod_cons]
    have hp₀_pr : Nat.Prime p₀ := (hU p₀ (Finset.mem_cons_self p₀ s)).1
    have hp₀_dvd : p₀ ∣ m := (hU p₀ (Finset.mem_cons_self p₀ s)).2
    have hs : ∀ p ∈ s, Nat.Prime p ∧ p ∣ m :=
      fun p hp => hU p (Finset.mem_cons_of_mem hp)
    have hcop : Nat.Coprime p₀ (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right (fun p hp =>
        hp₀_pr.coprime_iff_not_dvd.mpr fun hdvd =>
          hp₀ (((Nat.dvd_prime (hs p hp).1).mp hdvd).resolve_left hp₀_pr.ne_one ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd hp₀_dvd (ih hs)

/-- `smoothSqFreeSet W N` is closed under `Nat.lcm`. -/
lemma lcm_mem_smoothSqFreeSet {W N a b : ℕ}
    (ha : a ∈ smoothSqFreeSet W N) (hb : b ∈ smoothSqFreeSet W N) :
    Nat.lcm a b ∈ smoothSqFreeSet W N := by
  classical
  rcases Finset.mem_image.mp ha with ⟨T₁, hT₁, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨T₂, hT₂, rfl⟩
  have hsub₁ := Finset.mem_powerset.mp hT₁
  have hsub₂ := Finset.mem_powerset.mp hT₂
  refine Finset.mem_image.mpr ⟨T₁ ∪ T₂,
    Finset.mem_powerset.mpr (Finset.union_subset hsub₁ hsub₂), ?_⟩
  refine Nat.dvd_antisymm ?_ ?_
  · refine dvd_prod_of_prime_subset (fun p hp => ?_)
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact ⟨(mem_primeUniverse.mp (hsub₁ hp1)).2.1,
        dvd_trans (Finset.dvd_prod_of_mem _ hp1) (Nat.dvd_lcm_left _ _)⟩
    · exact ⟨(mem_primeUniverse.mp (hsub₂ hp2)).2.1,
        dvd_trans (Finset.dvd_prod_of_mem _ hp2) (Nat.dvd_lcm_right _ _)⟩
  · exact Nat.lcm_dvd
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)

lemma one_mem_smoothSqFreeSet (W N : ℕ) : 1 ∈ smoothSqFreeSet W N :=
  Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), rfl⟩

lemma dvd_universeModulus_of_mem_smoothSqFreeSet {W N a : ℕ}
    (ha : a ∈ smoothSqFreeSet W N) : a ∣ universeModulus W N := by
  rcases Finset.mem_image.mp ha with ⟨T, hT, rfl⟩
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hT)

private lemma prod_dvd_of_pairwise_coprime_fin {n : ℕ} {f : Fin n → ℕ} {M : ℕ}
    (hpw : Pairwise (fun i j : Fin n => Nat.Coprime (f i) (f j)))
    (hdvd : ∀ i : Fin n, f i ∣ M) :
    (∏ i : Fin n, f i) ∣ M := by
  have h_finset : ∀ s : Finset (Fin n),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) →
      (∀ i ∈ s, f i ∣ M) → (∏ i ∈ s, f i) ∣ M := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _; simp
    | cons a t hat ih =>
      intro hpw_s hdvd_s
      rw [Finset.prod_cons]
      have hcop : Nat.Coprime (f a) (∏ j ∈ t, f j) :=
        Nat.Coprime.prod_right (fun j hj =>
          hpw_s a (Finset.mem_cons_self a t) j (Finset.mem_cons_of_mem hj)
            (fun h => hat (h ▸ hj)))
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_s a (Finset.mem_cons_self a t))
        (ih (fun i hi j hj hij =>
            hpw_s i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij)
          (fun i hi => hdvd_s i (Finset.mem_cons_of_mem hi)))
  exact h_finset Finset.univ (fun i _ j _ hij => hpw hij) (fun i _ => hdvd i)

private lemma card_range_mul_filter_modEq {Q : ℕ} (hQ : 1 ≤ Q) (k a : ℕ) :
    ((Finset.range (k * Q)).filter (fun r => r ≡ a [MOD Q])).card = k := by
  have hQ_pos : 0 < Q := hQ
  refine (Finset.card_bij (fun (t : ℕ) (_ : t ∈ Finset.range k) => t * Q + a % Q)
    ?_ ?_ ?_).symm.trans (Finset.card_range k)
  · intro t ht
    have ht_lt : t < k := Finset.mem_range.mp ht
    have hrem_lt : a % Q < Q := Nat.mod_lt a hQ_pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have h1 : (t + 1) * Q ≤ k * Q := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt ht_lt)
      linarith
    · change (t * Q + a % Q) % Q = a % Q
      rw [Nat.mul_add_mod_of_lt hrem_lt]
  · intro t₁ _ t₂ _ heq
    have h1 : t₁ * Q = t₂ * Q := by omega
    exact Nat.eq_of_mul_eq_mul_right hQ_pos h1
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_lt, hrmod⟩
    have hr_lt' : r < k * Q := Finset.mem_range.mp hr_lt
    refine ⟨r / Q, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)), ?_⟩
    have hmod_eq : r % Q = a % Q := hrmod
    calc (r / Q) * Q + a % Q = Q * (r / Q) + r % Q := by rw [mul_comm, hmod_eq]
      _ = r := Nat.div_add_mod r Q

/-- **Exact Tuple Indicator Duality Between `N_set` and `Finset.range (universeModulus W' N)`**:
For ANY tuple `L : Fin n → ℕ` in `smoothSqFreeSet W' N` (pairwise coprime or not!), the normalized
progression count in `(X, 2X] ∩ {m ≡ v₀ (mod W₀)}` agrees with the uniform residue average modulo
`universeModulus W' N` up to `2 * W₀ / X`. -/
lemma abs_progression_sub_universe_avg_le {n W₀ v₀ W' w₀ N X : ℕ}
    (hX : 1 ≤ X) (hW₀ : 1 ≤ W₀) (hW_dvd : W₀ ∣ W')
    (hW₀_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W₀)
    {h_vec : Fin n → ℕ} (hinj : Function.Injective h_vec)
    (hh_le : ∀ i : Fin n, h_vec i ≤ w₀)
    (L : Fin n → ℕ) (hL : ∀ i : Fin n, L i ∈ smoothSqFreeSet W' N) :
    let C_prog : ℝ :=
      (((Finset.Ioc X (2 * X)).filter
        (fun m => m ≡ v₀ [MOD W₀] ∧ ∀ i : Fin n, L i ∣ m + h_vec i)).card : ℝ)
    let C_univ : ℝ :=
      (((Finset.range (universeModulus W' N)).filter
        (fun r => ∀ i : Fin n, L i ∣ r + h_vec i)).card : ℝ)
    |((W₀ : ℝ) / (X : ℝ)) * C_prog - C_univ / (universeModulus W' N : ℝ)| ≤
      (2 * (W₀ : ℝ)) / (X : ℝ) := by
  classical
  intro C_prog C_univ
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀
  by_cases hpw : Pairwise (fun i j : Fin n => Nat.Coprime (L i) (L j))
  · have hL_props : ∀ i : Fin n, 1 ≤ L i ∧ Nat.Coprime (L i) W₀ := by
      intro i
      rcases mem_smoothSqFreeSet_props (hL i) with ⟨h1, _, hcopW'⟩
      exact ⟨h1, hcopW'.coprime_dvd_right hW_dvd⟩
    rcases crt_wheel_and_tuple v₀ L h_vec (fun i => (hL_props i).1)
      (fun i => (hL_props i).2) hpw with ⟨a_CRT, ha_CRT⟩
    let Q : ℕ := ∏ i : Fin n, L i
    have hQ1 : 1 ≤ Q := Nat.succ_le_of_lt (Finset.prod_pos (fun i _ => (hL_props i).1))
    have hWQ1 : 1 ≤ W₀ * Q := Nat.mul_pos hW₀ hQ1
    have hfilter_prog :
        (Finset.Ioc X (2 * X)).filter
          (fun m => m ≡ v₀ [MOD W₀] ∧ ∀ i : Fin n, L i ∣ m + h_vec i) =
        (Finset.Ioc X (2 * X)).filter (fun m => m ≡ a_CRT [MOD W₀ * Q]) := by
      ext m
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      exact ha_CRT m
    have hprog_bd : |C_prog - (X : ℝ) / ((W₀ * Q : ℕ) : ℝ)| ≤ 2 := by
      dsimp [C_prog]
      rw [hfilter_prog]
      exact abs_card_Ioc_modEq_sub_div_le X hWQ1 a_CRT
    rcases crt_wheel_and_tuple (W₀ := 1) 0 L h_vec (fun i => (hL_props i).1)
      (fun _ => Nat.coprime_one_right _) hpw with ⟨a_U, ha_U⟩
    have hQ_dvd_P : Q ∣ universeModulus W' N :=
      prod_dvd_of_pairwise_coprime_fin hpw
        (fun i => dvd_universeModulus_of_mem_smoothSqFreeSet (hL i))
    rcases hQ_dvd_P with ⟨k_U, hk_U⟩
    have hP_eq : universeModulus W' N = k_U * Q := by rw [hk_U, mul_comm]
    have hfilter_univ :
        (Finset.range (universeModulus W' N)).filter
          (fun r => ∀ i : Fin n, L i ∣ r + h_vec i) =
        (Finset.range (k_U * Q)).filter (fun r => r ≡ a_U [MOD Q]) := by
      rw [hP_eq]
      ext r
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      have hiff := ha_U r
      rw [one_mul] at hiff
      exact ⟨fun hd => hiff.mp ⟨Nat.modEq_one, hd⟩, fun hm => (hiff.mpr hm).2⟩
    have huniv_eq : C_univ / (universeModulus W' N : ℝ) = 1 / (Q : ℝ) := by
      dsimp [C_univ]
      rw [hfilter_univ, card_range_mul_filter_modEq hQ1 k_U a_U, hP_eq, Nat.cast_mul]
      have hP_pos : (0 : ℝ) < (universeModulus W' N : ℝ) := by
        exact_mod_cast (one_le_universeModulus W' N)
      rw [hP_eq, Nat.cast_mul] at hP_pos
      have hk_ne : (k_U : ℝ) ≠ 0 := left_ne_zero_of_mul hP_pos.ne'
      have hQ_ne : (Q : ℝ) ≠ 0 := right_ne_zero_of_mul hP_pos.ne'
      field_simp [hk_ne, hQ_ne]
    rw [huniv_eq]
    have hmain_eq : ((W₀ : ℝ) / (X : ℝ)) * ((X : ℝ) / ((W₀ * Q : ℕ) : ℝ)) = 1 / (Q : ℝ) := by
      rw [Nat.cast_mul]
      have hQ_ne : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      field_simp [hX_pos.ne', hW₀_pos.ne', hQ_ne]
    rw [← hmain_eq, ← mul_sub, abs_mul, abs_of_pos (div_pos hW₀_pos hX_pos)]
    calc ((W₀ : ℝ) / (X : ℝ)) * |C_prog - (X : ℝ) / ((W₀ * Q : ℕ) : ℝ)|
        ≤ ((W₀ : ℝ) / (X : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hprog_bd (div_nonneg hW₀_pos.le hX_pos.le)
      _ = (2 * (W₀ : ℝ)) / (X : ℝ) := by ring
  · have hno_sol : ∀ m : ℕ, ¬ (∀ i : Fin n, L i ∣ m + h_vec i) := by
      intro m hall
      apply hpw
      intro i j hij
      by_contra hnot_cop
      have hgcd_ne1 : Nat.gcd (L i) (L j) ≠ 1 := hnot_cop
      let p : ℕ := (Nat.gcd (L i) (L j)).minFac
      have hp_pr : Nat.Prime p := Nat.minFac_prime hgcd_ne1
      have hp_gcd : p ∣ Nat.gcd (L i) (L j) := Nat.minFac_dvd _
      have hp_Li : p ∣ L i := dvd_trans hp_gcd (Nat.gcd_dvd_left _ _)
      have hp_Lj : p ∣ L j := dvd_trans hp_gcd (Nat.gcd_dvd_right _ _)
      have hcopW₀ : Nat.Coprime (L i) W₀ :=
        (mem_smoothSqFreeSet_props (hL i)).2.2.coprime_dvd_right hW_dvd
      have hnot_dvd_W₀ : ¬ (p ∣ W₀) := fun hpW₀ =>
        hp_pr.not_dvd_one (hcopW₀.gcd_eq_one ▸ Nat.dvd_gcd hp_Li hpW₀)
      have hw₀_lt_p : w₀ < p := by
        by_contra hle
        push Not at hle
        exact hnot_dvd_W₀ (hW₀_wheel p hp_pr hle)
      have hpm_i : p ∣ m + h_vec i := dvd_trans hp_Li (hall i)
      have hpm_j : p ∣ m + h_vec j := dvd_trans hp_Lj (hall j)
      have h_eq : h_vec i = h_vec j := by
        rcases le_total (h_vec i) (h_vec j) with hij_le | hji_le
        · have hsub_eq : (m + h_vec j) - (m + h_vec i) = h_vec j - h_vec i := by omega
          have hdvd_diff : p ∣ h_vec j - h_vec i :=
            hsub_eq ▸ Nat.dvd_sub hpm_j hpm_i
          have hlt_p : h_vec j - h_vec i < p :=
            lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (hh_le j) hw₀_lt_p)
          have h0 : h_vec j - h_vec i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_p
          omega
        · have hsub_eq : (m + h_vec i) - (m + h_vec j) = h_vec i - h_vec j := by omega
          have hdvd_diff : p ∣ h_vec i - h_vec j :=
            hsub_eq ▸ Nat.dvd_sub hpm_i hpm_j
          have hlt_p : h_vec i - h_vec j < p :=
            lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (hh_le i) hw₀_lt_p)
          have h0 : h_vec i - h_vec j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_p
          omega
      exact hij (hinj h_eq)
    have hC_prog0 : C_prog = 0 := by
      dsimp [C_prog]
      have hemp : (Finset.Ioc X (2 * X)).filter
          (fun m => m ≡ v₀ [MOD W₀] ∧ ∀ i : Fin n, L i ∣ m + h_vec i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        exact hno_sol m (Finset.mem_filter.mp hm).2.2
      simp [hemp]
    have hC_univ0 : C_univ = 0 := by
      dsimp [C_univ]
      have hemp : (Finset.range (universeModulus W' N)).filter
          (fun r => ∀ i : Fin n, L i ∣ r + h_vec i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        exact hno_sol r (Finset.mem_filter.mp hr).2
      simp [hemp]
    rw [hC_prog0, hC_univ0, mul_zero, zero_div, sub_zero, abs_zero]
    positivity

/-- Uniform sup-norm bound on `P.eval z` for `z ≥ 0`. -/
noncomputable def probeEvalBound (P : SmoothTruncProbe) : ℝ :=
  ∑ j ∈ P.exponents, |P.coeff j| * (P.cutoff ^ j / (j.factorial : ℝ))

lemma probeEvalBound_nonneg (P : SmoothTruncProbe) : 0 ≤ probeEvalBound P :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _)
    (div_nonneg (pow_nonneg P.cutoff_pos.le _) (Nat.cast_nonneg _)))

lemma abs_probe_eval_le (P : SmoothTruncProbe) {z : ℝ} (hz : 0 ≤ z) :
    |P.eval z| ≤ probeEvalBound P := by
  unfold SmoothTruncProbe.eval probeEvalBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_div]
  have ha1 : |(max (0 : ℝ) (P.cutoff - z)) ^ j| = (max (0 : ℝ) (P.cutoff - z)) ^ j :=
    abs_of_nonneg (pow_nonneg (le_max_left _ _) j)
  have ha2 : |(j.factorial : ℝ)| = (j.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [ha1, ha2]
  have hmax : max (0 : ℝ) (P.cutoff - z) ≤ P.cutoff :=
    max_le P.cutoff_pos.le (by linarith)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) hmax j) (Nat.cast_nonneg _))
    (abs_nonneg _)

/-- Exact floor-cutoff truncation of `probeDivisorSum` to `sqFreeCoprimeIcc W ⌊exp (P.cutoff * logR)⌋₊`. -/
lemma probeDivisorSum_eq_floor_cutoff (W N : ℕ) {logR : ℝ} (hlogR : 0 < logR)
    (P : SmoothTruncProbe) (hN : ⌊Real.exp (P.cutoff * logR)⌋₊ ≤ N) (M : ℕ) :
    probeDivisorSum W N logR P M =
      ∑ a ∈ (sqFreeCoprimeIcc W ⌊Real.exp (P.cutoff * logR)⌋₊).filter (fun a => a ∣ M),
        ((ArithmeticFunction.moebius a : ℤ) : ℝ) * P.eval (Real.log (a : ℝ) / logR) := by
  unfold probeDivisorSum
  symm
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_sq, ha_dvd⟩
    exact Finset.mem_filter.mpr ⟨sqFreeCoprimeIcc_subset_smoothSqFreeSet hN ha_sq, ha_dvd⟩
  · intro a ha_big ha_not
    rcases Finset.mem_filter.mp ha_big with ⟨ha_sm, ha_dvd⟩
    rcases mem_smoothSqFreeSet_props ha_sm with ⟨ha1, ha_sf, ha_cop⟩
    have ha_gt : ⌊Real.exp (P.cutoff * logR)⌋₊ < a := by
      by_contra hle
      push Not at hle
      exact ha_not (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, hle⟩, ha_sf, ha_cop⟩, ha_dvd⟩)
    have hexp_lt : Real.exp (P.cutoff * logR) < (a : ℝ) := by
      by_contra hle
      push Not at hle
      exact (not_le.mpr ha_gt) (Nat.le_floor hle)
    have hcut_le : P.cutoff ≤ Real.log (a : ℝ) / logR := by
      rw [le_div_iff₀ hlogR]
      have h1 := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rw [Real.log_exp] at h1
      exact h1.le
    rw [P.eval_eq_zero_of_ge hcut_le, mul_zero]

/-- Finite divisor-pair index set expanding `siteProbeVal W' N logR M ins`. -/
noncomputable def siteProbeIndexSet (W' : ℕ) (logR : ℝ) : SiteInsertion → Finset (ℕ × ℕ)
  | .none => {(1, 1)}
  | .one P => (sqFreeCoprimeIcc W' ⌊Real.exp (P.cutoff * logR)⌋₊) ×ˢ {(1 : ℕ)}
  | .two P1 P2 =>
      (sqFreeCoprimeIcc W' ⌊Real.exp (P1.cutoff * logR)⌋₊) ×ˢ
        (sqFreeCoprimeIcc W' ⌊Real.exp (P2.cutoff * logR)⌋₊)

noncomputable def siteProbePairWeight (logR : ℝ) : SiteInsertion → ℕ × ℕ → ℝ
  | .none, _ => 1
  | .one P, q =>
      ((ArithmeticFunction.moebius q.1 : ℤ) : ℝ) * P.eval (Real.log (q.1 : ℝ) / logR)
  | .two P1 P2, q =>
      (((ArithmeticFunction.moebius q.1 : ℤ) : ℝ) * P1.eval (Real.log (q.1 : ℝ) / logR)) *
        (((ArithmeticFunction.moebius q.2 : ℤ) : ℝ) * P2.eval (Real.log (q.2 : ℝ) / logR))

noncomputable def siteProbeMaxWeight : SiteInsertion → ℝ
  | .none => 1
  | .one P => 1 + probeEvalBound P
  | .two P1 P2 => (1 + probeEvalBound P1) * (1 + probeEvalBound P2)

lemma one_le_siteProbeMaxWeight (ins : SiteInsertion) : 1 ≤ siteProbeMaxWeight ins := by
  cases ins with
  | none => exact le_rfl
  | one P => dsimp [siteProbeMaxWeight]; linarith [probeEvalBound_nonneg P]
  | two P1 P2 =>
    dsimp [siteProbeMaxWeight]
    have h1 : 1 ≤ 1 + probeEvalBound P1 := by linarith [probeEvalBound_nonneg P1]
    have h2 : 1 ≤ 1 + probeEvalBound P2 := by linarith [probeEvalBound_nonneg P2]
    nlinarith

private lemma abs_moebius_le_one (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  have h : (ArithmeticFunction.moebius n) ^ 2 = if Squarefree n then 1 else 0 :=
    ArithmeticFunction.moebius_sq
  by_cases hsq : Squarefree n
  · rw [ite_eq_left hsq] at h
    have hcast : (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 = 1 := by exact_mod_cast h
    have habs_sq : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ^ 2 = 1 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg ((ArithmeticFunction.moebius n : ℤ) : ℝ)]
  · rw [ite_eq_right hsq] at h
    have h0 : (ArithmeticFunction.moebius n : ℤ) = 0 := sq_eq_zero_iff.mp h
    simp [h0]

lemma siteProbeIndexSet_props (W' N : ℕ) {logR : ℝ} (hlogR : 0 < logR)
    (ins : SiteInsertion) (hcutN : Real.exp (ins.cutoff * logR) ≤ (N : ℝ)) :
    (((siteProbeIndexSet W' logR ins).card : ℝ) ≤ Real.exp (ins.cutoff * logR)) ∧
    (∀ q ∈ siteProbeIndexSet W' logR ins,
      Nat.lcm q.1 q.2 ∈ smoothSqFreeSet W' N ∧
      |siteProbePairWeight logR ins q| ≤ siteProbeMaxWeight ins) := by
  classical
  cases ins with
  | none =>
    simp [siteProbeIndexSet, SiteInsertion.cutoff, siteProbePairWeight, siteProbeMaxWeight,
      one_mem_smoothSqFreeSet]
  | one P =>
    dsimp [siteProbeIndexSet, SiteInsertion.cutoff, siteProbePairWeight, siteProbeMaxWeight] at hcutN ⊢
    let K : ℕ := ⌊Real.exp (P.cutoff * logR)⌋₊
    have hKN : K ≤ N := Nat.floor_le_of_le hcutN
    refine ⟨?_, fun q hq => ?_⟩
    · rw [Finset.card_product, Finset.card_singleton, mul_one]
      have hsub : sqFreeCoprimeIcc W' K ⊆ Finset.Icc 1 K := Finset.filter_subset _ _
      have hcard_le : (sqFreeCoprimeIcc W' K).card ≤ K := by
        have := Finset.card_le_card hsub
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact (Nat.cast_le.mpr hcard_le).trans (Nat.floor_le (Real.exp_nonneg _))
    · rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rw [Finset.mem_singleton.mp hq2, Nat.lcm_one_right]
      have hq1_sm : q.1 ∈ smoothSqFreeSet W' N :=
        sqFreeCoprimeIcc_subset_smoothSqFreeSet hKN hq1
      have hq1_ge1 : 1 ≤ q.1 := (mem_smoothSqFreeSet_props hq1_sm).1
      have hz_nn : 0 ≤ Real.log (q.1 : ℝ) / logR :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hq1_ge1)) hlogR.le
      refine ⟨hq1_sm, ?_⟩
      rw [abs_mul]
      calc |((ArithmeticFunction.moebius q.1 : ℤ) : ℝ)| * |P.eval (Real.log (q.1 : ℝ) / logR)|
          ≤ 1 * probeEvalBound P :=
            mul_le_mul (abs_moebius_le_one q.1) (abs_probe_eval_le P hz_nn)
              (abs_nonneg _) zero_le_one
        _ ≤ 1 + probeEvalBound P := by linarith
  | two P1 P2 =>
    dsimp [siteProbeIndexSet, SiteInsertion.cutoff, siteProbePairWeight, siteProbeMaxWeight] at hcutN ⊢
    let K₁ : ℕ := ⌊Real.exp (P1.cutoff * logR)⌋₊
    let K₂ : ℕ := ⌊Real.exp (P2.cutoff * logR)⌋₊
    have h1_le : Real.exp (P1.cutoff * logR) ≤ Real.exp ((P1.cutoff + P2.cutoff) * logR) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [P2.cutoff_pos]) hlogR.le)
    have h2_le : Real.exp (P2.cutoff * logR) ≤ Real.exp ((P1.cutoff + P2.cutoff) * logR) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [P1.cutoff_pos]) hlogR.le)
    have hK₁N : K₁ ≤ N := Nat.floor_le_of_le (h1_le.trans hcutN)
    have hK₂N : K₂ ≤ N := Nat.floor_le_of_le (h2_le.trans hcutN)
    refine ⟨?_, fun q hq => ?_⟩
    · rw [Finset.card_product, Nat.cast_mul]
      have hcard1 : (sqFreeCoprimeIcc W' K₁).card ≤ K₁ := by
        have hsub1 : sqFreeCoprimeIcc W' K₁ ⊆ Finset.Icc 1 K₁ := Finset.filter_subset _ _
        have := Finset.card_le_card hsub1
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      have hcard2 : (sqFreeCoprimeIcc W' K₂).card ≤ K₂ := by
        have hsub2 : sqFreeCoprimeIcc W' K₂ ⊆ Finset.Icc 1 K₂ := Finset.filter_subset _ _
        have := Finset.card_le_card hsub2
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      calc ((sqFreeCoprimeIcc W' K₁).card : ℝ) * ((sqFreeCoprimeIcc W' K₂).card : ℝ)
          ≤ Real.exp (P1.cutoff * logR) * Real.exp (P2.cutoff * logR) :=
            mul_le_mul
              ((Nat.cast_le.mpr hcard1).trans (Nat.floor_le (Real.exp_nonneg _)))
              ((Nat.cast_le.mpr hcard2).trans (Nat.floor_le (Real.exp_nonneg _)))
              (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp ((P1.cutoff + P2.cutoff) * logR) := by
            rw [← Real.exp_add, add_mul]
    · rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      have hq1_sm : q.1 ∈ smoothSqFreeSet W' N :=
        sqFreeCoprimeIcc_subset_smoothSqFreeSet hK₁N hq1
      have hq2_sm : q.2 ∈ smoothSqFreeSet W' N :=
        sqFreeCoprimeIcc_subset_smoothSqFreeSet hK₂N hq2
      have hz1 : 0 ≤ Real.log (q.1 : ℝ) / logR :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_smoothSqFreeSet_props hq1_sm).1)) hlogR.le
      have hz2 : 0 ≤ Real.log (q.2 : ℝ) / logR :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_smoothSqFreeSet_props hq2_sm).1)) hlogR.le
      refine ⟨lcm_mem_smoothSqFreeSet hq1_sm hq2_sm, ?_⟩
      rw [abs_mul, abs_mul, abs_mul]
      have hb1 : |((ArithmeticFunction.moebius q.1 : ℤ) : ℝ)| * |P1.eval (Real.log (q.1 : ℝ) / logR)| ≤
          1 + probeEvalBound P1 := by
        have := mul_le_mul (abs_moebius_le_one q.1) (abs_probe_eval_le P1 hz1)
          (abs_nonneg _) zero_le_one
        linarith
      have hb2 : |((ArithmeticFunction.moebius q.2 : ℤ) : ℝ)| * |P2.eval (Real.log (q.2 : ℝ) / logR)| ≤
          1 + probeEvalBound P2 := by
        have := mul_le_mul (abs_moebius_le_one q.2) (abs_probe_eval_le P2 hz2)
          (abs_nonneg _) zero_le_one
        linarith
      exact mul_le_mul hb1 hb2 (by positivity) (by linarith [probeEvalBound_nonneg P1])

lemma siteProbeVal_eq_sum_indexSet (W' N : ℕ) {logR : ℝ} (hlogR : 0 < logR)
    (ins : SiteInsertion) (hcutN : Real.exp (ins.cutoff * logR) ≤ (N : ℝ)) (M : ℕ) :
    siteProbeVal W' N logR M ins =
      ∑ q ∈ siteProbeIndexSet W' logR ins,
        if Nat.lcm q.1 q.2 ∣ M then siteProbePairWeight logR ins q else 0 := by
  classical
  cases ins with
  | none =>
    dsimp [siteProbeVal, siteProbeIndexSet, siteProbePairWeight]
    rw [Finset.sum_singleton]
    have h1 : Nat.lcm 1 1 ∣ M := by simp
    rw [ite_eq_left h1]
  | one P =>
    dsimp [siteProbeVal, siteProbeIndexSet, siteProbePairWeight, SiteInsertion.cutoff] at hcutN ⊢
    have hKN : ⌊Real.exp (P.cutoff * logR)⌋₊ ≤ N := Nat.floor_le_of_le hcutN
    rw [probeDivisorSum_eq_floor_cutoff W' N hlogR P hKN M, Finset.sum_product,
      Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp
  | two P1 P2 =>
    dsimp [siteProbeVal, siteProbeIndexSet, siteProbePairWeight, SiteInsertion.cutoff] at hcutN ⊢
    have h1_le : Real.exp (P1.cutoff * logR) ≤ Real.exp ((P1.cutoff + P2.cutoff) * logR) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [P2.cutoff_pos]) hlogR.le)
    have h2_le : Real.exp (P2.cutoff * logR) ≤ Real.exp ((P1.cutoff + P2.cutoff) * logR) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [P1.cutoff_pos]) hlogR.le)
    have hK₁N : ⌊Real.exp (P1.cutoff * logR)⌋₊ ≤ N := Nat.floor_le_of_le (h1_le.trans hcutN)
    have hK₂N : ⌊Real.exp (P2.cutoff * logR)⌋₊ ≤ N := Nat.floor_le_of_le (h2_le.trans hcutN)
    rw [probeDivisorSum_eq_floor_cutoff W' N hlogR P1 hK₁N M,
      probeDivisorSum_eq_floor_cutoff W' N hlogR P2 hK₂N M,
      Finset.sum_product, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a₁ _ => Finset.sum_congr rfl (fun a₂ _ => ?_))
    by_cases h1 : a₁ ∣ M <;> by_cases h2 : a₂ ∣ M
    · have hl : Nat.lcm a₁ a₂ ∣ M := Nat.lcm_dvd h1 h2
      simp [h1, h2, hl]
    · have hl : ¬ (Nat.lcm a₁ a₂ ∣ M) := fun hc => h2 (dvd_trans (Nat.dvd_lcm_right a₁ a₂) hc)
      simp [h1, h2, hl]
    · have hl : ¬ (Nat.lcm a₁ a₂ ∣ M) := fun hc => h1 (dvd_trans (Nat.dvd_lcm_left a₁ a₂) hc)
      simp [h1, h2, hl]
    · have hl : ¬ (Nat.lcm a₁ a₂ ∣ M) := fun hc => h1 (dvd_trans (Nat.dvd_lcm_left a₁ a₂) hc)
      simp [h1, h2, hl]

private lemma card_coupledSimplex_le {n W : ℕ} {Z : ℝ} (hZ : 1 ≤ Z) :
    ((coupledSimplex n W Z).card : ℝ) ≤ Z * (5 * (1 + Real.log Z)) ^ n := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  have hZ_pos : 0 < Z := by linarith
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ
  let B : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 ⌊Z⌋₊)
  have hsub : coupledSimplex n W Z ⊆ B := by
    intro d hd
    rcases (mem_coupledSimplex hZ0).mp hd with ⟨hd_coord, hd_prod, _⟩
    refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ⟨(hd_coord i).1, ?_⟩)
    have h1 : d i ≤ ∏ j : Fin n, d j :=
      Nat.le_of_dvd (Finset.prod_pos (fun j _ => (hd_coord j).1))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact Nat.le_floor (le_trans (by exact_mod_cast h1) hd_prod)
  have hpt : ∀ d ∈ coupledSimplex n W Z, (1 : ℝ) ≤ Z * ∏ i : Fin n, ((1 : ℝ) / (d i : ℝ)) := by
    intro d hd
    rcases (mem_coupledSimplex hZ0).mp hd with ⟨hd_coord, hd_prod, _⟩
    have hprod_pos : (0 : ℝ) < ((∏ i : Fin n, d i : ℕ) : ℝ) := by
      exact_mod_cast (Finset.prod_pos (fun i _ => (hd_coord i).1))
    have hinv : (∏ i : Fin n, ((1 : ℝ) / (d i : ℝ))) = 1 / (((∏ i : Fin n, d i : ℕ) : ℝ)) := by
      rw [Nat.cast_prod]
      simp [one_div, Finset.prod_inv_distrib]
    rw [hinv, mul_one_div, one_le_div hprod_pos]
    exact hd_prod
  have hharm : (∑ b ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / (b : ℝ)) ≤ 5 * (1 + Real.log Z) := by
    have h0 := sum_inv_mul_log_pow_approx 0 hZ
    simp only [pow_zero, one_div, Nat.cast_zero, zero_add, div_one, mul_zero] at h0
    have h1 := (abs_le.mp h0).2
    have hrew : (∑ b ∈ Finset.Icc 1 ⌊Z⌋₊, (b : ℝ)⁻¹) =
        ∑ b ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / (b : ℝ) := by
      simp [one_div]
    rw [hrew] at h1
    linarith
  calc ((coupledSimplex n W Z).card : ℝ)
      = ∑ _d ∈ coupledSimplex n W Z, (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ coupledSimplex n W Z, Z * (∏ i : Fin n, ((1 : ℝ) / (d i : ℝ))) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ d ∈ B, Z * (∏ i : Fin n, ((1 : ℝ) / (d i : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => mul_nonneg hZ0 (Finset.prod_nonneg (fun _ _ => by positivity)))
    _ = Z * ∑ d ∈ B, ∏ i : Fin n, ((1 : ℝ) / (d i : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ = Z * (∑ b ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / (b : ℝ)) ^ n := by
        congr 1
        dsimp [B]
        rw [← Finset.prod_univ_sum (t := fun _ : Fin n => Finset.Icc 1 ⌊Z⌋₊)
          (f := fun (_ : Fin n) (b : ℕ) => (1 : ℝ) / (b : ℝ))]
        simp
    _ ≤ Z * (5 * (1 + Real.log Z)) ^ n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hharm n) hZ0

private lemma sum_sqFreeCoprimeIcc_inv_totient_le {W ω_max : ℕ}
    (hW : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) {Z : ℝ} (hZ : 1 ≤ Z) :
    (∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) ≤
      (1 + totientLogErrConst ω_max 0) * (1 + Real.log Z) := by
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hC_pos : 0 < totientLogErrConst ω_max 0 := totientLogErrConst_pos ω_max 0
  have h0 := (abs_le.mp (sum_totient_inv_log_pow_approx hW hω 0 hZ)).2
  simp only [pow_zero, Nat.cast_zero, zero_add, pow_one, div_one, mul_one] at h0
  have hratio_le1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hW)]
    exact_mod_cast Nat.totient_le W
  have hmain_le : ((W.totient : ℝ) / (W : ℝ)) * Real.log Z ≤ Real.log Z := by
    nlinarith
  have hset_eq : (Finset.Icc 1 ⌊Z⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W) =
      sqFreeCoprimeIcc W ⌊Z⌋₊ := rfl
  rw [hset_eq] at h0
  nlinarith

/-- **Sublinear `O(W₀ / X^{1/32})` Progression Duality for Bilinear Probed Sieve Sums**:
Under the total exponent budget `γ₁ + γ₂ + ∑_i (cfg i).cutoff ≤ 15 / 4` and `R ≤ X^{1/4}`,
the normalized progression sum over `(X, 2X] ∩ {m ≡ v₀ (mod W₀)}` agrees with the uniform
residue average over `Finset.range (universeModulus W' N)` up to `C_err * W₀ / X^{1/32}`. -/
theorem abs_probedSieveBilinear_sub_universeAvg_le
    (k ω_max : ℕ) (cfg : Fin (k + 1) → SiteInsertion)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hbudget : γ₁ + γ₂ + (∑ i : Fin (k + 1), (cfg i).cutoff) ≤ 15 / 4)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C_err : ℝ, 0 < C_err ∧
      ∀ {W₀ v₀ W' w₀ N X : ℕ} {R : ℝ}
        {y₁ y₂ : (Fin (k + 1) → ℕ) → ℝ} {h_vec : Fin (k + 1) → ℕ},
        1 ≤ X → 1 ≤ W₀ → W₀ ∣ W' → 1 ≤ W' → W'.primeFactors.card ≤ ω_max →
        (∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W₀) →
        Function.Injective h_vec → (∀ i : Fin (k + 1), h_vec i ≤ w₀) →
        1 ≤ R → 1 ≤ Real.log R → R ≤ fourthRoot (X : ℝ) →
        Real.exp (γ₁ * Real.log R) ≤ (N : ℝ) →
        Real.exp (γ₂ * Real.log R) ≤ (N : ℝ) →
        (∀ i : Fin (k + 1), Real.exp ((cfg i).cutoff * Real.log R) ≤ (N : ℝ)) →
        (∀ u ∈ coupledSimplex (k + 1) W' (Real.exp (γ₁ * Real.log R)), |y₁ u| ≤ M₁) →
        (∀ u ∈ coupledSimplex (k + 1) W' (Real.exp (γ₂ * Real.log R)), |y₂ u| ≤ M₂) →
        let logR : ℝ := Real.log R
        let Z₁ : ℝ := Real.exp (γ₁ * logR)
        let Z₂ : ℝ := Real.exp (γ₂ * logR)
        |((W₀ : ℝ) / (X : ℝ)) *
            (∑ m ∈ (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀]),
              sieveFactor W' Z₁ y₁ h_vec m *
                sieveFactor W' Z₂ y₂ h_vec m *
                (∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg i))) -
          (1 / (universeModulus W' N : ℝ)) *
            (∑ r ∈ Finset.range (universeModulus W' N),
              sieveFactor W' Z₁ y₁ h_vec r *
                sieveFactor W' Z₂ y₂ h_vec r *
                (∏ i : Fin (k + 1), siteProbeVal W' N logR (r + h_vec i) (cfg i)))| ≤
          (C_err * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) := by
  classical
  let E_log : ℕ := 4 * k + 6
  let C_tot : ℝ := 1 + totientLogErrConst ω_max 0
  let C_probe : ℝ := ∏ i : Fin (k + 1), siteProbeMaxWeight (cfg i)
  let C_base : ℝ :=
    2 * (M₁ + 1) * (M₂ + 1) * C_probe *
      (5 ^ (2 * k + 2) * C_tot ^ (2 * k + 4)) * (2 ^ E_log) *
      (((32 ^ E_log * E_log.factorial : ℕ) : ℝ))
  refine ⟨C_base + 1, by
    have : 0 ≤ C_base := by
      dsimp [C_base, C_tot, C_probe]
      have h1 : 0 ≤ totientLogErrConst ω_max 0 := (totientLogErrConst_pos ω_max 0).le
      have h2 : 0 ≤ ∏ i : Fin (k + 1), siteProbeMaxWeight (cfg i) :=
        Finset.prod_nonneg (fun i _ => le_trans zero_le_one (one_le_siteProbeMaxWeight (cfg i)))
      positivity
    linarith, ?_⟩
  intro W₀ v₀ W' w₀ N X R y₁ y₂ h_vec hX hW₀ hW_dvd hW' hω' hW₀_wheel hinj hh_le
    hR1 hlogR1 hR_le hN₁ hN₂ hN_cfg hy₁ hy₂ logR Z₁ Z₂
  have hlogR_pos : 0 < logR := lt_of_lt_of_le zero_lt_one hlogR1
  have hZ₁_ge1 : 1 ≤ Z₁ := Real.one_le_exp (mul_nonneg hγ₁ hlogR_pos.le)
  have hZ₂_ge1 : 1 ≤ Z₂ := Real.one_le_exp (mul_nonneg hγ₂ hlogR_pos.le)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX_ge1
  have h4logR_le_logX : 4 * logR ≤ Real.log (X : ℝ) := by
    have hpow4 : R ^ 4 ≤ (X : ℝ) :=
      (pow_le_pow_left₀ hR_pos.le hR_le 4).trans_eq (fourthRoot_pow_four hX_pos.le)
    have h1 := Real.log_le_log (pow_pos hR_pos 4) hpow4
    rw [Real.log_pow] at h1
    norm_num at h1
    exact h1
  have hlogX_ge4 : 4 ≤ Real.log (X : ℝ) := by linarith
  have hcut_nn : 0 ≤ ∑ i : Fin (k + 1), (cfg i).cutoff :=
    Finset.sum_nonneg (fun i _ => SiteInsertion.cutoff_nonneg (cfg i))
  have hγ₁_le4 : γ₁ ≤ 4 := by linarith
  have hγ₂_le4 : γ₂ ≤ 4 := by linarith
  have h1logZ₁ : 1 + Real.log Z₁ ≤ 2 * Real.log (X : ℝ) := by
    dsimp [Z₁]
    rw [Real.log_exp]
    have : γ₁ * logR ≤ 4 * logR := mul_le_mul_of_nonneg_right hγ₁_le4 hlogR_pos.le
    linarith
  have h1logZ₂ : 1 + Real.log Z₂ ≤ 2 * Real.log (X : ℝ) := by
    dsimp [Z₂]
    rw [Real.log_exp]
    have : γ₂ * logR ≤ 4 * logR := mul_le_mul_of_nonneg_right hγ₂_le4 hlogR_pos.le
    linarith
  -- Index tuple space `Idx := D₁ ×ˢ (D₂ ×ˢ Q_cfg)`
  let D₁ := coupledSimplex (k + 1) W' Z₁
  let D₂ := coupledSimplex (k + 1) W' Z₂
  let Q_cfg : Finset (Fin (k + 1) → ℕ × ℕ) :=
    Fintype.piFinset (fun i : Fin (k + 1) => siteProbeIndexSet W' logR (cfg i))
  let Idx := D₁ ×ˢ (D₂ ×ˢ Q_cfg)
  let tupleL : ((Fin (k + 1) → ℕ) × ((Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ × ℕ))) →
      Fin (k + 1) → ℕ :=
    fun t i => Nat.lcm (t.1 i) (Nat.lcm (t.2.1 i) (Nat.lcm (t.2.2 i).1 (t.2.2 i).2))
  let tupleW : ((Fin (k + 1) → ℕ) × ((Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ × ℕ))) → ℝ :=
    fun t => selbergWeight W' Z₁ y₁ t.1 * selbergWeight W' Z₂ y₂ t.2.1 *
      (∏ i : Fin (k + 1), siteProbePairWeight logR (cfg i) (t.2.2 i))
  have hexpand : ∀ m : ℕ,
      sieveFactor W' Z₁ y₁ h_vec m *
        sieveFactor W' Z₂ y₂ h_vec m *
        (∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg i)) =
      ∑ t ∈ Idx, if ∀ i : Fin (k + 1), tupleL t i ∣ m + h_vec i then tupleW t else 0 := by
    intro m
    have hs1 : sieveFactor W' Z₁ y₁ h_vec m =
        ∑ d₁ ∈ D₁, if ∀ i : Fin (k + 1), d₁ i ∣ m + h_vec i then
          selbergWeight W' Z₁ y₁ d₁ else 0 := by
      unfold sieveFactor; rw [Finset.sum_filter]
    have hs2 : sieveFactor W' Z₂ y₂ h_vec m =
        ∑ d₂ ∈ D₂, if ∀ i : Fin (k + 1), d₂ i ∣ m + h_vec i then
          selbergWeight W' Z₂ y₂ d₂ else 0 := by
      unfold sieveFactor; rw [Finset.sum_filter]
    have hsp : (∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg i)) =
        ∑ q ∈ Q_cfg, if ∀ i : Fin (k + 1), Nat.lcm (q i).1 (q i).2 ∣ m + h_vec i then
          (∏ i : Fin (k + 1), siteProbePairWeight logR (cfg i) (q i)) else 0 := by
      have hper : ∀ i : Fin (k + 1),
          siteProbeVal W' N logR (m + h_vec i) (cfg i) =
            ∑ q_i ∈ siteProbeIndexSet W' logR (cfg i),
              if Nat.lcm q_i.1 q_i.2 ∣ m + h_vec i then
                siteProbePairWeight logR (cfg i) q_i else 0 :=
        fun i => siteProbeVal_eq_sum_indexSet W' N hlogR_pos (cfg i) (hN_cfg i) (m + h_vec i)
      simp_rw [hper]
      rw [Finset.prod_univ_sum (t := fun i : Fin (k + 1) => siteProbeIndexSet W' logR (cfg i))
        (f := fun (x : Fin (k + 1)) (q_i : ℕ × ℕ) =>
          if Nat.lcm q_i.1 q_i.2 ∣ m + h_vec x then siteProbePairWeight logR (cfg x) q_i else 0)]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      by_cases hall : ∀ i : Fin (k + 1), Nat.lcm (q i).1 (q i).2 ∣ m + h_vec i
      · rw [ite_eq_left hall]
        exact Finset.prod_congr rfl (fun i _ => ite_eq_left (hall i))
      · rw [ite_eq_right hall]
        push Not at hall
        rcases hall with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
    rw [hs1, hs2, hsp, mul_assoc, Finset.sum_mul]
    dsimp [Idx]
    rw [Finset.sum_product (s := D₁) (t := D₂ ×ˢ Q_cfg)]
    refine Finset.sum_congr rfl (fun d₁ _ => ?_)
    rw [Finset.sum_product (s := D₂) (t := Q_cfg)]
    have hprod2 :
        (∑ j ∈ (D₂ : Finset (Fin (k + 1) → ℕ)),
          ((if ∀ i : Fin (k + 1), d₁ i ∣ m + h_vec i then selbergWeight W' Z₁ y₁ d₁ else 0) *
            ((if ∀ i : Fin (k + 1), j i ∣ m + h_vec i then selbergWeight W' Z₂ y₂ j else 0) *
              ∑ q ∈ Q_cfg,
                if ∀ i : Fin (k + 1), Nat.lcm (q i).1 (q i).2 ∣ m + h_vec i then
                  ∏ i : Fin (k + 1), siteProbePairWeight logR (cfg i) (q i) else 0))) =
        (if ∀ i : Fin (k + 1), d₁ i ∣ m + h_vec i then selbergWeight W' Z₁ y₁ d₁ else 0) *
          ((∑ d₂ ∈ D₂, if ∀ i : Fin (k + 1), d₂ i ∣ m + h_vec i then
              selbergWeight W' Z₂ y₂ d₂ else 0) *
            (∑ q ∈ Q_cfg, if ∀ i : Fin (k + 1), Nat.lcm (q i).1 (q i).2 ∣ m + h_vec i then
              ∏ i : Fin (k + 1), siteProbePairWeight logR (cfg i) (q i) else 0)) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← hprod2]
    refine Finset.sum_congr rfl (fun d₂ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hdvd_iff :
        (∀ i : Fin (k + 1), tupleL (d₁, (d₂, q)) i ∣ m + h_vec i) ↔
          (∀ i : Fin (k + 1), d₁ i ∣ m + h_vec i) ∧
            (∀ i : Fin (k + 1), d₂ i ∣ m + h_vec i) ∧
            (∀ i : Fin (k + 1), Nat.lcm (q i).1 (q i).2 ∣ m + h_vec i) := by
      constructor
      · intro h
        refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
        · exact dvd_trans (Nat.dvd_lcm_left _ _) (h i)
        · exact dvd_trans (Nat.dvd_lcm_left _ _) (dvd_trans (Nat.dvd_lcm_right _ _) (h i))
        · exact dvd_trans (Nat.dvd_lcm_right _ _) (dvd_trans (Nat.dvd_lcm_right _ _) (h i))
      · rintro ⟨h1, h2, h3⟩ i
        exact Nat.lcm_dvd (h1 i) (Nat.lcm_dvd (h2 i) (h3 i))
    by_cases h1 : ∀ i, d₁ i ∣ m + h_vec i <;>
      by_cases h2 : ∀ i, d₂ i ∣ m + h_vec i <;>
      by_cases h3 : ∀ i, Nat.lcm (q i).1 (q i).2 ∣ m + h_vec i
    · have hall : ∀ i, tupleL (d₁, (d₂, q)) i ∣ m + h_vec i := hdvd_iff.mpr ⟨h1, h2, h3⟩
      simp [h1, h2, h3, hall, tupleW, mul_assoc]
    · have hnot : ¬ (∀ i, tupleL (d₁, (d₂, q)) i ∣ m + h_vec i) :=
        fun hc => h3 (hdvd_iff.mp hc).2.2
      simp [h1, h2, h3, hnot]
    · have hnot : ¬ (∀ i, tupleL (d₁, (d₂, q)) i ∣ m + h_vec i) :=
        fun hc => h2 (hdvd_iff.mp hc).2.1
      simp [h1, h2, h3, hnot]
    · have hnot : ¬ (∀ i, tupleL (d₁, (d₂, q)) i ∣ m + h_vec i) :=
        fun hc => h2 (hdvd_iff.mp hc).2.1
      simp [h1, h2, h3, hnot]
    · have hnot : ¬ (∀ i, tupleL (d₁, (d₂, q)) i ∣ m + h_vec i) :=
        fun hc => h1 (hdvd_iff.mp hc).1
      simp [h1, h2, h3, hnot]
    · have hnot : ¬ (∀ i, tupleL (d₁, (d₂, q)) i ∣ m + h_vec i) :=
        fun hc => h1 (hdvd_iff.mp hc).1
      simp [h1, h2, h3, hnot]
    · have hnot : ¬ (∀ i, tupleL (d₁, (d₂, q)) i ∣ m + h_vec i) :=
        fun hc => h1 (hdvd_iff.mp hc).1
      simp [h1, h2, h3, hnot]
    · have hnot : ¬ (∀ i, tupleL (d₁, (d₂, q)) i ∣ m + h_vec i) :=
        fun hc => h1 (hdvd_iff.mp hc).1
      simp [h1, h2, h3, hnot]
  simp_rw [hexpand]
  let N_set := (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀])
  let U_set := Finset.range (universeModulus W' N)
  have hprog_swap :
      (∑ m ∈ N_set, ∑ t ∈ Idx,
        if ∀ i : Fin (k + 1), tupleL t i ∣ m + h_vec i then tupleW t else 0) =
      ∑ t ∈ Idx, tupleW t *
        (((Finset.Ioc X (2 * X)).filter
          (fun m => m ≡ v₀ [MOD W₀] ∧ ∀ i : Fin (k + 1), tupleL t i ∣ m + h_vec i)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have huniv_swap :
      (∑ r ∈ U_set, ∑ t ∈ Idx,
        if ∀ i : Fin (k + 1), tupleL t i ∣ r + h_vec i then tupleW t else 0) =
      ∑ t ∈ Idx, tupleW t *
        (((Finset.range (universeModulus W' N)).filter
          (fun r => ∀ i : Fin (k + 1), tupleL t i ∣ r + h_vec i)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hprog_swap, huniv_swap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have htuple_smooth : ∀ t ∈ Idx, ∀ i : Fin (k + 1), tupleL t i ∈ smoothSqFreeSet W' N := by
    intro t ht i
    rcases Finset.mem_product.mp ht with ⟨hd₁, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨hd₂, hq⟩
    have h1_sm : t.1 i ∈ smoothSqFreeSet W' N :=
      (mem_coupledSmoothSet.mp
        (coupledSimplex_subset_coupledSmoothSet (le_trans zero_le_one hZ₁_ge1) hN₁ hd₁)).1 i
    have h2_sm : t.2.1 i ∈ smoothSqFreeSet W' N :=
      (mem_coupledSmoothSet.mp
        (coupledSimplex_subset_coupledSmoothSet (le_trans zero_le_one hZ₂_ge1) hN₂ hd₂)).1 i
    have hq_mem : t.2.2 i ∈ siteProbeIndexSet W' logR (cfg i) :=
      Fintype.mem_piFinset.mp hq i
    have h3_sm : Nat.lcm (t.2.2 i).1 (t.2.2 i).2 ∈ smoothSqFreeSet W' N :=
      ((siteProbeIndexSet_props W' N hlogR_pos (cfg i) (hN_cfg i)).2 (t.2.2 i) hq_mem).1
    exact lcm_mem_smoothSqFreeSet h1_sm (lcm_mem_smoothSqFreeSet h2_sm h3_sm)
  have hper_t : ∀ t ∈ Idx,
      |((W₀ : ℝ) / (X : ℝ)) *
          (tupleW t * (((Finset.Ioc X (2 * X)).filter
            (fun m => m ≡ v₀ [MOD W₀] ∧ ∀ i : Fin (k + 1), tupleL t i ∣ m + h_vec i)).card : ℝ)) -
        (1 / (universeModulus W' N : ℝ)) *
          (tupleW t * (((Finset.range (universeModulus W' N)).filter
            (fun r => ∀ i : Fin (k + 1), tupleL t i ∣ r + h_vec i)).card : ℝ))| ≤
      |tupleW t| * ((2 * (W₀ : ℝ)) / (X : ℝ)) := by
    intro t ht
    have halg :
        ((W₀ : ℝ) / (X : ℝ)) *
          (tupleW t * (((Finset.Ioc X (2 * X)).filter
            (fun m => m ≡ v₀ [MOD W₀] ∧ ∀ i : Fin (k + 1), tupleL t i ∣ m + h_vec i)).card : ℝ)) -
        (1 / (universeModulus W' N : ℝ)) *
          (tupleW t * (((Finset.range (universeModulus W' N)).filter
            (fun r => ∀ i : Fin (k + 1), tupleL t i ∣ r + h_vec i)).card : ℝ)) =
        tupleW t *
          (((W₀ : ℝ) / (X : ℝ)) * (((Finset.Ioc X (2 * X)).filter
              (fun m => m ≡ v₀ [MOD W₀] ∧ ∀ i : Fin (k + 1), tupleL t i ∣ m + h_vec i)).card : ℝ) -
            (((Finset.range (universeModulus W' N)).filter
              (fun r => ∀ i : Fin (k + 1), tupleL t i ∣ r + h_vec i)).card : ℝ) /
              (universeModulus W' N : ℝ)) := by ring
    rw [halg, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_progression_sub_universe_avg_le hX hW₀ hW_dvd hW₀_wheel hinj hh_le
        (tupleL t) (htuple_smooth t ht))
      (abs_nonneg _)
  -- Sup-norm and cardinality bound on `∑ t ∈ Idx, |tupleW t|`
  let S₁_tot := ∑ b ∈ sqFreeCoprimeIcc W' ⌊Z₁⌋₊, (1 : ℝ) / (b.totient : ℝ)
  let S₂_tot := ∑ b ∈ sqFreeCoprimeIcc W' ⌊Z₂⌋₊, (1 : ℝ) / (b.totient : ℝ)
  have hS₁_le : S₁_tot ≤ C_tot * (2 * Real.log (X : ℝ)) := by
    have h1 := sum_sqFreeCoprimeIcc_inv_totient_le hW' hω' hZ₁_ge1
    have hC_nn : 0 ≤ C_tot := by
      dsimp [C_tot]; linarith [totientLogErrConst_pos ω_max 0]
    exact h1.trans (mul_le_mul_of_nonneg_left h1logZ₁ hC_nn)
  have hS₂_le : S₂_tot ≤ C_tot * (2 * Real.log (X : ℝ)) := by
    have h1 := sum_sqFreeCoprimeIcc_inv_totient_le hW' hω' hZ₂_ge1
    have hC_nn : 0 ≤ C_tot := by
      dsimp [C_tot]; linarith [totientLogErrConst_pos ω_max 0]
    exact h1.trans (mul_le_mul_of_nonneg_left h1logZ₂ hC_nn)
  have hW_sup : ∀ t ∈ Idx,
      |tupleW t| ≤
        (M₁ + 1) * (M₂ + 1) * C_probe *
          (C_tot * (2 * Real.log (X : ℝ))) ^ (2 * k + 4) := by
    intro t ht
    rcases Finset.mem_product.mp ht with ⟨_, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨_, hq⟩
    dsimp [tupleW]
    rw [abs_mul, abs_mul]
    have hw1 : |selbergWeight W' Z₁ y₁ t.1| ≤ (M₁ + 1) * S₁_tot ^ (k + 2) := by
      have h1 := abs_selbergWeight_le hZ₁_ge1 hM₁ hy₁ t.1
      have hS_nn : 0 ≤ S₁_tot ^ (k + 2) :=
        pow_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) _
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hS_nn)
    have hw2 : |selbergWeight W' Z₂ y₂ t.2.1| ≤ (M₂ + 1) * S₂_tot ^ (k + 2) := by
      have h1 := abs_selbergWeight_le hZ₂_ge1 hM₂ hy₂ t.2.1
      have hS_nn : 0 ≤ S₂_tot ^ (k + 2) :=
        pow_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) _
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hS_nn)
    have hwp : |∏ i : Fin (k + 1), siteProbePairWeight logR (cfg i) (t.2.2 i)| ≤ C_probe := by
      rw [Finset.abs_prod]
      exact prod_le_prod_finset Finset.univ (fun _ _ => abs_nonneg _) (fun i _ =>
        ((siteProbeIndexSet_props W' N hlogR_pos (cfg i) (hN_cfg i)).2
          (t.2.2 i) (Fintype.mem_piFinset.mp hq i)).2)
    have hS1_pow : S₁_tot ^ (k + 2) ≤ (C_tot * (2 * Real.log (X : ℝ))) ^ (k + 2) :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hS₁_le _
    have hS2_pow : S₂_tot ^ (k + 2) ≤ (C_tot * (2 * Real.log (X : ℝ))) ^ (k + 2) :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hS₂_le _
    have h12 : |selbergWeight W' Z₁ y₁ t.1| * |selbergWeight W' Z₂ y₂ t.2.1| ≤
        ((M₁ + 1) * (C_tot * (2 * Real.log (X : ℝ))) ^ (k + 2)) *
          ((M₂ + 1) * (C_tot * (2 * Real.log (X : ℝ))) ^ (k + 2)) :=
      mul_le_mul
        (hw1.trans (mul_le_mul_of_nonneg_left hS1_pow (by linarith)))
        (hw2.trans (mul_le_mul_of_nonneg_left hS2_pow (by linarith)))
        (abs_nonneg _) (by
          have : 0 ≤ C_tot := by dsimp [C_tot]; linarith [totientLogErrConst_pos ω_max 0]
          positivity)
    calc |selbergWeight W' Z₁ y₁ t.1| * |selbergWeight W' Z₂ y₂ t.2.1| *
            |∏ i : Fin (k + 1), siteProbePairWeight logR (cfg i) (t.2.2 i)|
        ≤ (((M₁ + 1) * (C_tot * (2 * Real.log (X : ℝ))) ^ (k + 2)) *
            ((M₂ + 1) * (C_tot * (2 * Real.log (X : ℝ))) ^ (k + 2))) * C_probe :=
          mul_le_mul h12 hwp (abs_nonneg _) (by
            have : 0 ≤ C_tot := by dsimp [C_tot]; linarith [totientLogErrConst_pos ω_max 0]
            positivity)
      _ = (M₁ + 1) * (M₂ + 1) * C_probe *
            (C_tot * (2 * Real.log (X : ℝ))) ^ (2 * k + 4) := by
          have hk_add : (k + 2) + (k + 2) = 2 * k + 4 := by omega
          rw [← hk_add, pow_add]
          ring
  have hcard_Idx :
      (Idx.card : ℝ) ≤
        Real.exp ((γ₁ + γ₂ + ∑ i : Fin (k + 1), (cfg i).cutoff) * logR) *
          (5 * (2 * Real.log (X : ℝ))) ^ (2 * k + 2) := by
    dsimp [Idx]
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    have hc1 : (D₁.card : ℝ) ≤ Z₁ * (5 * (2 * Real.log (X : ℝ))) ^ (k + 1) :=
      (card_coupledSimplex_le hZ₁_ge1).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [Real.log_nonneg hZ₁_ge1])
            (by linarith) (k + 1)) (by linarith))
    have hc2 : (D₂.card : ℝ) ≤ Z₂ * (5 * (2 * Real.log (X : ℝ))) ^ (k + 1) :=
      (card_coupledSimplex_le hZ₂_ge1).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [Real.log_nonneg hZ₂_ge1])
            (by linarith) (k + 1)) (by linarith))
    have hc3 : (Q_cfg.card : ℝ) ≤ Real.exp ((∑ i : Fin (k + 1), (cfg i).cutoff) * logR) := by
      dsimp [Q_cfg]
      rw [Fintype.card_piFinset, Nat.cast_prod]
      calc (∏ i : Fin (k + 1), ((siteProbeIndexSet W' logR (cfg i)).card : ℝ))
          ≤ ∏ i : Fin (k + 1), Real.exp ((cfg i).cutoff * logR) :=
            prod_le_prod_finset Finset.univ (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => (siteProbeIndexSet_props W' N hlogR_pos (cfg i) (hN_cfg i)).1)
        _ = Real.exp ((∑ i : Fin (k + 1), (cfg i).cutoff) * logR) := by
            rw [← Real.exp_sum, Finset.sum_mul]
    calc (D₁.card : ℝ) * ((D₂.card : ℝ) * (Q_cfg.card : ℝ))
        ≤ (Z₁ * (5 * (2 * Real.log (X : ℝ))) ^ (k + 1)) *
            ((Z₂ * (5 * (2 * Real.log (X : ℝ))) ^ (k + 1)) *
              Real.exp ((∑ i : Fin (k + 1), (cfg i).cutoff) * logR)) :=
          mul_le_mul hc1
            (mul_le_mul hc2 hc3 (Nat.cast_nonneg _) (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
      _ = Real.exp ((γ₁ + γ₂ + ∑ i : Fin (k + 1), (cfg i).cutoff) * logR) *
            (5 * (2 * Real.log (X : ℝ))) ^ (2 * k + 2) := by
          dsimp [Z₁, Z₂]
          have hexp_eq :
              Real.exp (γ₁ * logR) * Real.exp (γ₂ * logR) *
                Real.exp ((∑ i : Fin (k + 1), (cfg i).cutoff) * logR) =
              Real.exp ((γ₁ + γ₂ + ∑ i : Fin (k + 1), (cfg i).cutoff) * logR) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          have hk_eq : (k + 1) + (k + 1) = 2 * k + 2 := by omega
          rw [← hk_eq, pow_add, ← hexp_eq]
          ring
  have hsublin := exp_mul_log_pow_le_thirtySecondRoot_pow E_log hX_ge1 hR1 hR_le hbudget
  have ht_pos : 0 < thirtySecondRoot (X : ℝ) := thirtySecondRoot_pos hX_pos
  have ht32 : (thirtySecondRoot (X : ℝ)) ^ 32 = (X : ℝ) :=
    thirtySecondRoot_pow_thirty_two hX_pos.le
  calc |∑ t ∈ Idx,
          (((W₀ : ℝ) / (X : ℝ)) *
              (tupleW t * (((Finset.Ioc X (2 * X)).filter
                (fun m => m ≡ v₀ [MOD W₀] ∧ ∀ i : Fin (k + 1), tupleL t i ∣ m + h_vec i)).card : ℝ)) -
            (1 / (universeModulus W' N : ℝ)) *
              (tupleW t * (((Finset.range (universeModulus W' N)).filter
                (fun r => ∀ i : Fin (k + 1), tupleL t i ∣ r + h_vec i)).card : ℝ)))|
      ≤ ∑ t ∈ Idx, |tupleW t| * ((2 * (W₀ : ℝ)) / (X : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper_t)
    _ ≤ ∑ _t ∈ Idx,
          ((M₁ + 1) * (M₂ + 1) * C_probe *
            (C_tot * (2 * Real.log (X : ℝ))) ^ (2 * k + 4)) *
            ((2 * (W₀ : ℝ)) / (X : ℝ)) :=
        Finset.sum_le_sum (fun t ht =>
          mul_le_mul_of_nonneg_right (hW_sup t ht) (by positivity))
    _ = (Idx.card : ℝ) *
          (((M₁ + 1) * (M₂ + 1) * C_probe *
            (C_tot * (2 * Real.log (X : ℝ))) ^ (2 * k + 4)) *
            ((2 * (W₀ : ℝ)) / (X : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp ((γ₁ + γ₂ + ∑ i : Fin (k + 1), (cfg i).cutoff) * logR) *
          (5 * (2 * Real.log (X : ℝ))) ^ (2 * k + 2)) *
          (((M₁ + 1) * (M₂ + 1) * C_probe *
            (C_tot * (2 * Real.log (X : ℝ))) ^ (2 * k + 4)) *
            ((2 * (W₀ : ℝ)) / (X : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_Idx (by
          have : 0 ≤ C_tot := by dsimp [C_tot]; linarith [totientLogErrConst_pos ω_max 0]
          have : 0 ≤ C_probe :=
            Finset.prod_nonneg (fun i _ => le_trans zero_le_one (one_le_siteProbeMaxWeight (cfg i)))
          positivity)
    _ = (2 * (M₁ + 1) * (M₂ + 1) * C_probe *
          (5 ^ (2 * k + 2) * C_tot ^ (2 * k + 4)) * (2 ^ E_log)) *
          (Real.exp ((γ₁ + γ₂ + ∑ i : Fin (k + 1), (cfg i).cutoff) * logR) *
            (Real.log (X : ℝ)) ^ E_log) *
          ((W₀ : ℝ) / (X : ℝ)) := by
        have hE : (2 * k + 2) + (2 * k + 4) = E_log := by dsimp [E_log]; omega
        rw [mul_pow 5 (2 * Real.log (X : ℝ)) (2 * k + 2),
          mul_pow C_tot (2 * Real.log (X : ℝ)) (2 * k + 4),
          mul_pow 2 (Real.log (X : ℝ)) (2 * k + 2),
          mul_pow 2 (Real.log (X : ℝ)) (2 * k + 4)]
        have h2p : (2 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (2 * k + 4) = (2 : ℝ) ^ E_log := by
          rw [← pow_add, hE]
        have hlp : (Real.log (X : ℝ)) ^ (2 * k + 2) * (Real.log (X : ℝ)) ^ (2 * k + 4) =
            (Real.log (X : ℝ)) ^ E_log := by
          rw [← pow_add, hE]
        dsimp [logR]
        calc (Real.exp ((γ₁ + γ₂ + ∑ i : Fin (k + 1), (cfg i).cutoff) * Real.log R) *
              (5 ^ (2 * k + 2) * (2 ^ (2 * k + 2) * Real.log (X : ℝ) ^ (2 * k + 2)))) *
              ((M₁ + 1) * (M₂ + 1) * C_probe *
                (C_tot ^ (2 * k + 4) * (2 ^ (2 * k + 4) * Real.log (X : ℝ) ^ (2 * k + 4))) *
                (2 * (W₀ : ℝ) / (X : ℝ)))
            = (2 * (M₁ + 1) * (M₂ + 1) * C_probe *
                (5 ^ (2 * k + 2) * C_tot ^ (2 * k + 4)) *
                ((2 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (2 * k + 4))) *
              (Real.exp ((γ₁ + γ₂ + ∑ i : Fin (k + 1), (cfg i).cutoff) * Real.log R) *
                (Real.log (X : ℝ) ^ (2 * k + 2) * Real.log (X : ℝ) ^ (2 * k + 4))) *
              ((W₀ : ℝ) / (X : ℝ)) := by ring
          _ = _ := by rw [h2p, hlp]
    _ ≤ (2 * (M₁ + 1) * (M₂ + 1) * C_probe *
          (5 ^ (2 * k + 2) * C_tot ^ (2 * k + 4)) * (2 ^ E_log)) *
          (((32 ^ E_log * E_log.factorial : ℕ) : ℝ) * (thirtySecondRoot (X : ℝ)) ^ 31) *
          ((W₀ : ℝ) / (X : ℝ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsublin ?_) (div_nonneg (Nat.cast_nonneg _) hX_pos.le)
        have : 0 ≤ C_tot := by dsimp [C_tot]; linarith [totientLogErrConst_pos ω_max 0]
        have : 0 ≤ C_probe :=
          Finset.prod_nonneg (fun i _ => le_trans zero_le_one (one_le_siteProbeMaxWeight (cfg i)))
        positivity
    _ = (C_base * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) := by
        dsimp [C_base]
        set tX : ℝ := thirtySecondRoot (X : ℝ)
        have ht_ne : tX ≠ 0 := ht_pos.ne'
        have hx_eq : (X : ℝ) = tX ^ 31 * tX := by
          calc (X : ℝ) = tX ^ 32 := ht32.symm
            _ = tX ^ 31 * tX := by ring
        rw [hx_eq]
        field_simp [ht_ne]
    _ ≤ ((C_base + 1) * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) ht_pos.le

end TruthMines.UnconditionalPrimeGaps
