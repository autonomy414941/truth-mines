import Mathlib.Data.Fintype.Pi
import TruthMines.UnconditionalPrimeGaps.PureLeanMaynardConstant105
import TruthMines.UnconditionalPrimeGaps.TotientKappaAsymptotics

/-!
# Multidimensional Simplex Lattice Asymptotics and Pairwise-Coprimality Decoupling

Unconditional multidimensional reciprocal-totient lattice asymptotics on dilated simplices and
explicit `O(1 / w₀)` pairwise-coprimality decoupling bounds for the Maynard–Tao–Polymath
multidimensional Selberg sieve.

## Main Results

1. **`betaBinomSum_eq_factorial_div`**:
   Exact 1D Beta-integral binomial identity
   `∑_{j=0}^M (-1)^j C(M, j) / (e + j + 1) = (e! * M!) / (e + M + 1)!`.
2. **`simplex_lattice_monomial_collar_approx`**:
   Uniform `n`-dimensional reciprocal-totient log-monomial collar asymptotic on
   `decoupledSimplex n W Z` matching `setIntegral_dilatedSimplex_monomial_mul_collar`, with
   error constants depending only on `(ω_max, n, e, β)` (uniform across arbitrarily large
   exceptional primes `p_bad` dividing `W`).
3. **`simplex_lattice_coordPoly_approx` & `simplex_lattice_marginalFiber_sq_approx`**:
   Coordinate-polynomial simplex and marginal-fiber energy asymptotics on `dilatedSimplex` for
   arbitrary `IsCoordPolynomial` test functions.
4. **`sum_tuple_inv_totient_sq_ne_one_le`, `decoupled_minus_coupled_le`, and
   `decoupled_minus_coupled_marginalFiber_sq_le`**:
   Explicit `O(1 / w₀)` tail bounds decoupling cross-coordinate gcd constraints whenever every
   prime `p ≤ w₀` divides `W`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

private lemma finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    exact mul_le_mul hag
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans ha0 hag)

private lemma finset_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 :=
  (finset_prod_le_prod hf h1).trans_eq Finset.prod_const_one

/-! ## Section 1: Decoupled and Coupled Lattice Simplices -/

/-- Positive integers `1 ≤ r ≤ N` that are squarefree and coprime to `W`. -/
def sqFreeCoprimeIcc (W N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun r => Squarefree r ∧ Nat.Coprime r W)

lemma mem_sqFreeCoprimeIcc {W N r : ℕ} :
    r ∈ sqFreeCoprimeIcc W N ↔ 1 ≤ r ∧ r ≤ N ∧ Squarefree r ∧ Nat.Coprime r W := by
  simp only [sqFreeCoprimeIcc, Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma one_mem_sqFreeCoprimeIcc {W N : ℕ} (hN : 1 ≤ N) :
    1 ∈ sqFreeCoprimeIcc W N := by
  rw [mem_sqFreeCoprimeIcc]
  exact ⟨le_rfl, hN, squarefree_one, Nat.coprime_one_left W⟩

lemma sqFreeCoprimeIcc_mono {W N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    sqFreeCoprimeIcc W N₁ ⊆ sqFreeCoprimeIcc W N₂ := by
  intro r hr
  rw [mem_sqFreeCoprimeIcc] at hr ⊢
  exact ⟨hr.1, le_trans hr.2.1 h, hr.2.2.1, hr.2.2.2⟩

/-- The decoupled `n`-dimensional lattice simplex: tuples `r : Fin n → ℕ` of squarefree
`W`-coprime integers satisfying `(∏_j r_j : ℝ) ≤ Z`. -/
noncomputable def decoupledSimplex (n W : ℕ) (Z : ℝ) : Finset (Fin n → ℕ) :=
  open Classical in
  (Fintype.piFinset (fun _ : Fin n => sqFreeCoprimeIcc W ⌊Z⌋₊)).filter
    (fun r => ((∏ j : Fin n, r j : ℕ) : ℝ) ≤ Z)

/-- The coupled `n`-dimensional Maynard–Tao lattice simplex: tuples in `decoupledSimplex n W Z`
whose coordinates are pairwise coprime. -/
noncomputable def coupledSimplex (n W : ℕ) (Z : ℝ) : Finset (Fin n → ℕ) :=
  open Classical in
  (decoupledSimplex n W Z).filter (fun r => Pairwise (fun i j => Nat.Coprime (r i) (r j)))

lemma prod_ge_coord_of_pos {n : ℕ} {r : Fin n → ℕ} (hpos : ∀ i : Fin n, 1 ≤ r i) (j : Fin n) :
    r j ≤ ∏ i : Fin n, r i := by
  have h1 : (∏ i ∈ Finset.univ.erase j, 1) ≤ ∏ i ∈ Finset.univ.erase j, r i :=
    Finset.prod_le_prod (fun i _ => hpos i)
  simp only [Finset.prod_const_one] at h1
  calc r j = r j * 1 := (mul_one _).symm
    _ ≤ r j * ∏ i ∈ Finset.univ.erase j, r i := Nat.mul_le_mul_left (r j) h1
    _ = ∏ i : Fin n, r i := Finset.mul_prod_erase Finset.univ r (Finset.mem_univ j)

lemma mem_decoupledSimplex {n W : ℕ} {Z : ℝ} (hZ0 : 0 ≤ Z) {r : Fin n → ℕ} :
    r ∈ decoupledSimplex n W Z ↔
      (∀ j : Fin n, 1 ≤ r j ∧ Squarefree (r j) ∧ Nat.Coprime (r j) W) ∧
        ((∏ j : Fin n, r j : ℕ) : ℝ) ≤ Z := by
  classical
  simp only [decoupledSimplex, Finset.mem_filter, Fintype.mem_piFinset, mem_sqFreeCoprimeIcc]
  constructor
  · rintro ⟨h1, hprod⟩
    refine ⟨fun j => ⟨(h1 j).1, (h1 j).2.2.1, (h1 j).2.2.2⟩, hprod⟩
  · rintro ⟨h1, hprod⟩
    refine ⟨fun j => ⟨(h1 j).1, ?_, (h1 j).2.1, (h1 j).2.2⟩, hprod⟩
    exact (Nat.le_floor_iff hZ0).mpr (le_trans (by
      exact_mod_cast prod_ge_coord_of_pos (fun i => (h1 i).1) j) hprod)

lemma mem_coupledSimplex {n W : ℕ} {Z : ℝ} (hZ0 : 0 ≤ Z) {r : Fin n → ℕ} :
    r ∈ coupledSimplex n W Z ↔
      (∀ j : Fin n, 1 ≤ r j ∧ Squarefree (r j) ∧ Nat.Coprime (r j) W) ∧
        ((∏ j : Fin n, r j : ℕ) : ℝ) ≤ Z ∧
        Pairwise (fun i j => Nat.Coprime (r i) (r j)) := by
  classical
  unfold coupledSimplex
  rw [Finset.mem_filter, mem_decoupledSimplex hZ0, and_assoc]

lemma sum_decoupledSimplex_zero (W : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) (Φ : (Fin 0 → ℕ) → ℝ) :
    (∑ r ∈ decoupledSimplex 0 W Z, Φ r) = Φ Fin.elim0 := by
  have hZ0 : 0 ≤ Z := by linarith
  have heq : decoupledSimplex 0 W Z = {Fin.elim0} := by
    ext r
    rw [mem_decoupledSimplex hZ0, Finset.mem_singleton]
    simp only [IsEmpty.forall_iff, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, hZ,
      and_self, true_iff]
    ext j
    exact Fin.elim0 j
  rw [heq, Finset.sum_singleton]

lemma sum_decoupledSimplex_succ (n W : ℕ) {Z : ℝ} (hZ : 1 ≤ Z)
    (Φ : (Fin (n + 1) → ℕ) → ℝ) :
    (∑ r ∈ decoupledSimplex (n + 1) W Z, Φ r) =
      ∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
        ∑ r' ∈ decoupledSimplex n W (Z / (r₀ : ℝ)), Φ (Fin.cons r₀ r') := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  symm
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij
    (fun (r : Fin (n + 1) → ℕ) _ => (⟨r 0, Fin.tail r⟩ : Sigma (fun _ : ℕ => Fin n → ℕ)))
    ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_decoupledSimplex hZ0] at hr
    simp only [Finset.mem_sigma, mem_sqFreeCoprimeIcc]
    have hr₀1 : 1 ≤ r 0 := (hr.1 0).1
    have hr₀_pos : (0 : ℝ) < (r 0 : ℝ) := by exact_mod_cast hr₀1
    have hprod_ge : r 0 ≤ ∏ j : Fin (n + 1), r j :=
      prod_ge_coord_of_pos (fun j => (hr.1 j).1) 0
    have hr₀_le : r 0 ≤ ⌊Z⌋₊ :=
      (Nat.le_floor_iff hZ0).mpr (le_trans (by exact_mod_cast hprod_ge) hr.2)
    refine ⟨⟨hr₀1, hr₀_le, (hr.1 0).2.1, (hr.1 0).2.2⟩, ?_⟩
    rw [mem_decoupledSimplex (div_nonneg hZ0 hr₀_pos.le)]
    refine ⟨fun i => hr.1 i.succ, (le_div_iff₀' hr₀_pos).mpr ?_⟩
    have hmul : (r 0 : ℝ) * ((∏ i : Fin n, Fin.tail r i : ℕ) : ℝ) =
        ((∏ j : Fin (n + 1), r j : ℕ) : ℝ) := by
      rw [Fin.prod_univ_succ, Nat.cast_mul]; rfl
    linarith [hr.2]
  · intro r₁ _ r₂ _ h
    have h0 : r₁ 0 = r₂ 0 := (Sigma.mk.inj_iff.mp h).1
    have ht : Fin.tail r₁ = Fin.tail r₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have h1 : (Fin.cons (r₁ 0) (Fin.tail r₁) : Fin (n + 1) → ℕ) = r₁ := Fin.cons_self_tail r₁
    have h2 : (Fin.cons (r₂ 0) (Fin.tail r₂) : Fin (n + 1) → ℕ) = r₂ := Fin.cons_self_tail r₂
    rw [← h1, ← h2, h0, ht]
  · rintro ⟨r₀, r'⟩ hmem
    simp only [Finset.mem_sigma] at hmem
    rcases hmem with ⟨hr₀, hr'⟩
    rw [mem_sqFreeCoprimeIcc] at hr₀
    have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀.1
    have hZr₀_nn : 0 ≤ Z / (r₀ : ℝ) := div_nonneg hZ0 hr₀_pos.le
    rw [mem_decoupledSimplex hZr₀_nn] at hr'
    refine ⟨(Fin.cons r₀ r' : Fin (n + 1) → ℕ), ?_, ?_⟩
    · rw [mem_decoupledSimplex hZ0]
      refine ⟨?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · simpa using ⟨hr₀.1, hr₀.2.2.1, hr₀.2.2.2⟩
        · intro i; simpa using hr'.1 i
      · rw [Fin.prod_univ_succ, Nat.cast_mul]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (le_div_iff₀' hr₀_pos).mp hr'.2
    · simp [Fin.tail_cons]
  · intro r _
    dsimp
    have h1 : (Fin.cons (r 0) (Fin.tail r) : Fin (n + 1) → ℕ) = r := Fin.cons_self_tail r
    rw [h1]

lemma sum_decoupledSimplex_insertNth (k W : ℕ) (m : Fin (k + 1)) {Z_base Z_top : ℝ}
    (hZb : 1 ≤ Z_base) (hZt : Z_base ≤ Z_top)
    (Φ : (Fin (k + 1) → ℕ) → ℝ) :
    (∑ r ∈ (decoupledSimplex (k + 1) W Z_top).filter
        (fun r => ((∏ j : Fin k, m.removeNth r j : ℕ) : ℝ) ≤ Z_base), Φ r) =
      ∑ r' ∈ decoupledSimplex k W Z_base,
        ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
          Φ (m.insertNth rₘ r') := by
  classical
  have hZb0 : 0 ≤ Z_base := by linarith
  have hZt0 : 0 ≤ Z_top := by linarith
  symm
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij
    (fun (r : Fin (k + 1) → ℕ) _ => (⟨m.removeNth r, r m⟩ : Sigma (fun _ : Fin k → ℕ => ℕ)))
    ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, mem_decoupledSimplex hZt0] at hr
    rcases hr with ⟨⟨h1, hprod_top⟩, hprod_base⟩
    simp only [Finset.mem_sigma, mem_decoupledSimplex hZb0, mem_sqFreeCoprimeIcc]
    have hrm_ok : ∀ j : Fin k, 1 ≤ m.removeNth r j ∧
        Squarefree (m.removeNth r j) ∧ Nat.Coprime (m.removeNth r j) W :=
      fun j => h1 (m.succAbove j)
    have hP_pos : (0 : ℝ) < ((∏ j : Fin k, m.removeNth r j : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun j _ => (hrm_ok j).1)
    have hsplit : (r m : ℝ) * ((∏ j : Fin k, m.removeNth r j : ℕ) : ℝ) =
        ((∏ l : Fin (k + 1), r l : ℕ) : ℝ) := by
      exact_mod_cast (Fin.prod_univ_succAbove r m).symm
    refine ⟨⟨hrm_ok, hprod_base⟩, (h1 m).1, ?_, (h1 m).2.1, (h1 m).2.2⟩
    rw [Nat.le_floor_iff (div_nonneg hZt0 hP_pos.le), le_div_iff₀ hP_pos]
    linarith
  · intro r₁ _ r₂ _ h
    have hrem : m.removeNth r₁ = m.removeNth r₂ := (Sigma.mk.inj_iff.mp h).1
    have hm_eq : r₁ m = r₂ m := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have h1 : (m.insertNth (r₁ m) (m.removeNth r₁) : Fin (k + 1) → ℕ) = r₁ :=
      m.insertNth_self_removeNth r₁
    have h2 : (m.insertNth (r₂ m) (m.removeNth r₂) : Fin (k + 1) → ℕ) = r₂ :=
      m.insertNth_self_removeNth r₂
    rw [← h1, ← h2, hm_eq, hrem]
  · rintro ⟨r', rₘ⟩ hmem
    simp only [Finset.mem_sigma, mem_decoupledSimplex hZb0, mem_sqFreeCoprimeIcc] at hmem
    rcases hmem with ⟨⟨hr'1, hr'_prod⟩, hrₘ1, hrₘ_le, hrₘ_sq, hrₘ_cop⟩
    have hP_pos : (0 : ℝ) < ((∏ j : Fin k, r' j : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun j _ => (hr'1 j).1)
    refine ⟨(m.insertNth rₘ r' : Fin (k + 1) → ℕ), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_decoupledSimplex hZt0]
      have hrem_ins : m.removeNth (m.insertNth rₘ r' : Fin (k + 1) → ℕ) = r' := by
        ext j; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
      refine ⟨⟨?_, ?_⟩, by rwa [hrem_ins]⟩
      · intro l
        refine m.succAboveCases ?_ ?_ l
        · simpa using ⟨hrₘ1, hrₘ_sq, hrₘ_cop⟩
        · intro j; simpa using hr'1 j
      · have hsplit : ((∏ l : Fin (k + 1), (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℕ) : ℝ) =
            (rₘ : ℝ) * ((∏ j : Fin k, r' j : ℕ) : ℝ) := by
          rw [Fin.prod_univ_succAbove _ m, Nat.cast_mul]
          simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [hsplit]
        have hrₘ_real : (rₘ : ℝ) ≤ Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ) :=
          (Nat.le_floor_iff (div_nonneg hZt0 hP_pos.le)).mp hrₘ_le
        exact (le_div_iff₀ hP_pos).mp hrₘ_real
    · refine Sigma.ext ?_ (heq_of_eq ?_)
      · ext j; simp [Fin.removeNth, Fin.insertNth_apply_succAbove]
      · simp [Fin.insertNth_apply_same]
  · intro r _
    dsimp
    have h1 : (m.insertNth (r m) (m.removeNth r) : Fin (k + 1) → ℕ) = r :=
      m.insertNth_self_removeNth r
    rw [h1]

/-- Elementary Rankin bound `#(decoupledSimplex n W Z) ≤ Z * (5 * (1 + log Z))^n` for `Z ≥ 1`. -/
lemma card_decoupledSimplex_le (n W : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    ((decoupledSimplex n W Z).card : ℝ) ≤ Z * (5 * (1 + Real.log Z)) ^ n := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  have hlog_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hharm : (∑ b ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / (b : ℝ)) ≤ 5 * (1 + Real.log Z) := by
    have h0 := sum_inv_mul_log_pow_approx 0 hZ
    simp only [pow_zero, zero_add, pow_one, Nat.cast_zero, div_one, mul_zero, mul_one] at h0
    linarith [(abs_le.mp h0).2, hlog_nn]
  calc ((decoupledSimplex n W Z).card : ℝ)
      = ∑ _r ∈ decoupledSimplex n W Z, (1 : ℝ) := by simp
    _ ≤ ∑ r ∈ decoupledSimplex n W Z, Z * ∏ j : Fin n, ((1 : ℝ) / (r j : ℝ)) := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        rw [mem_decoupledSimplex hZ0] at hr
        have hP_pos : (0 : ℝ) < ((∏ j : Fin n, r j : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos (fun j _ => (hr.1 j).1)
        have h1 : (1 : ℝ) ≤ Z / ((∏ j : Fin n, r j : ℕ) : ℝ) := (one_le_div hP_pos).mpr hr.2
        have hprod_inv : (∏ j : Fin n, (1 : ℝ) / (r j : ℝ)) =
            1 / ((∏ j : Fin n, r j : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
        rw [hprod_inv, mul_one_div]
        exact h1
    _ = Z * ∑ r ∈ decoupledSimplex n W Z, ∏ j : Fin n, ((1 : ℝ) / (r j : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ Z * ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 ⌊Z⌋₊),
          ∏ j : Fin n, ((1 : ℝ) / (r j : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hZ0
        · intro r hr
          simp only [decoupledSimplex, Finset.mem_filter, Fintype.mem_piFinset,
            mem_sqFreeCoprimeIcc, Finset.mem_Icc] at hr ⊢
          exact fun j => ⟨(hr.1 j).1, (hr.1 j).2.1⟩
        · intro r _ _; exact Finset.prod_nonneg (fun j _ => by positivity)
    _ = Z * (∑ b ∈ Finset.Icc 1 ⌊Z⌋₊, (1 : ℝ) / (b : ℝ)) ^ n := by
        rw [← Finset.prod_univ_sum (fun _ : Fin n => Finset.Icc 1 ⌊Z⌋₊)
          (fun _ b => (1 : ℝ) / (b : ℝ))]
        simp [Finset.prod_const, Finset.card_univ]
    _ ≤ Z * (5 * (1 + Real.log Z)) ^ n := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hharm n) hZ0
        exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- For every squarefree `m ≥ 1`, `m / φ(m) = ∑_{a ∣ m} 1 / φ(a)` via `Nat.sum_totient`. -/
lemma sum_divisors_totient_inv_eq_div_totient {m : ℕ} (hm : 1 ≤ m) (hsq : Squarefree m) :
    (∑ a ∈ m.divisors, (1 : ℝ) / (a.totient : ℝ)) = (m : ℝ) / (m.totient : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hterm : ∀ a ∈ m.divisors,
      (1 : ℝ) / (a.totient : ℝ) = ((m / a).totient : ℝ) / (m.totient : ℝ) := by
    intro a ha
    have had : a ∣ m := Nat.dvd_of_mem_divisors ha
    have hmul : a * (m / a) = m := Nat.mul_div_cancel' had
    have hcop : Nat.Coprime a (m / a) := by
      have hsq' : Squarefree (a * (m / a)) := hmul.symm ▸ hsq
      exact (Nat.squarefree_mul_iff.mp hsq').1
    have htot : m.totient = a.totient * (m / a).totient := by
      conv_lhs => rw [← hmul]
      exact Nat.totient_mul hcop
    have ha_pos : (0 : ℝ) < (a.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos had hm)
    have hqa_pos : (0 : ℝ) < ((m / a).totient : ℝ) := by
      have hqa_dvd : (m / a) ∣ m := ⟨a, by rw [mul_comm, hmul]⟩
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hqa_dvd hm)
    rw [htot, Nat.cast_mul]
    field_simp [ha_pos.ne', hqa_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hbij : (∑ a ∈ m.divisors, ((m / a).totient : ℝ)) =
      ∑ b ∈ m.divisors, (b.totient : ℝ) := by
    refine Finset.sum_bij (fun a _ => m / a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), hm0⟩
    · intro a₁ ha₁ a₂ ha₂ h
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₁) hm0
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₂) hm0
      rw [← h1, ← h2, h]
    · intro b hb
      refine ⟨m / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hm0⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hm0
  rw [hbij]
  have hsum : (∑ y ∈ m.divisors, (y.totient : ℝ)) = (m : ℝ) := by
    exact_mod_cast Nat.sum_totient m
  rw [hsum]

/-! ## Section 2: 1D Beta-Integral Binomial Sum and `n`-Dimensional Monomial-Collar Asymptotic -/

private lemma intervalIntegral_pow_eq (k : ℕ) (a b : ℝ) :
    (∫ x in a..b, x ^ k) = (b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1) := by
  let F : ℝ → ℝ := fun x => x ^ (k + 1) / ((k : ℝ) + 1)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (x ^ k) x := by
    intro x _
    convert (hasDerivAt_pow (k + 1) x).div_const ((k : ℝ) + 1) using 1
    push_cast
    field_simp [hk1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow k).intervalIntegrable a b)]
  dsimp [F]
  ring

/-- Exact 1D Beta-integral binomial sum
`∑_{j=0}^M (-1)^j C(M, j) / (e + j + 1) = (e! * M!) / (e + M + 1)!`. -/
theorem betaBinomSum_eq_factorial_div (e M : ℕ) :
    (∑ j ∈ Finset.range (M + 1),
      ((-1 : ℝ) ^ j * (M.choose j : ℝ)) / ((e + j + 1 : ℕ) : ℝ)) =
      (((e.factorial * M.factorial : ℕ) : ℝ) / (((e + M + 1).factorial : ℕ) : ℝ)) := by
  let betaInt : ℕ → ℕ → ℝ := fun a b => ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b
  have hbinom : betaInt e M =
      ∑ j ∈ Finset.range (M + 1),
        ((-1 : ℝ) ^ j * (M.choose j : ℝ)) / ((e + j + 1 : ℕ) : ℝ) := by
    dsimp [betaInt]
    have hexp : ∀ u : ℝ, u ^ e * (1 - u) ^ M =
        ∑ j ∈ Finset.range (M + 1), ((-1 : ℝ) ^ j * (M.choose j : ℝ)) * u ^ (e + j) := by
      intro u
      rw [show (1 - u : ℝ) = (-u) + 1 by ring, add_pow (-u) 1 M, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [one_pow, mul_one, neg_eq_neg_one_mul u, mul_pow, pow_add]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => ((continuous_pow (e + j)).const_mul _).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_eq]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero (e + j)), sub_zero]
    push_cast
    ring
  have hrec : ∀ (b a : ℕ), betaInt a b =
      (((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ)) := by
    intro b
    induction b with
    | zero =>
      intro a
      dsimp [betaInt]
      simp only [pow_zero, mul_one, intervalIntegral_pow_eq, one_pow,
        zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
      have haf : ((a.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [haf, ha1]
    | succ m ih =>
      intro a
      let H : ℝ → ℝ := fun u => u ^ (a + 1) * (1 - u) ^ (m + 1) / ((a : ℝ) + 1)
      let g : ℝ → ℝ := fun u =>
        u ^ a * (1 - u) ^ (m + 1) -
          (((m : ℝ) + 1) / ((a : ℝ) + 1)) * (u ^ (a + 1) * (1 - u) ^ m)
      have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (g u) u := by
        intro u _
        have hd1 : HasDerivAt (fun x : ℝ => x ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * u ^ a) u := by
          simpa using hasDerivAt_pow (a + 1) u
        have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1))
            (-(((m + 1 : ℕ) : ℝ) * (1 - u) ^ m)) u := by
          have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
            convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1
            ring
          convert hsub.pow (m + 1) using 1
          push_cast; ring
        convert (hd1.mul hd2).div_const ((a : ℝ) + 1) using 1
        dsimp [g]
        push_cast
        field_simp [ha1]
        ring
      have hcont1 : Continuous (fun u : ℝ => u ^ a * (1 - u) ^ (m + 1)) :=
        (continuous_pow a).mul ((continuous_const.sub continuous_id').pow (m + 1))
      have hcont2 : Continuous (fun u : ℝ =>
          (((m : ℝ) + 1) / ((a : ℝ) + 1)) * (u ^ (a + 1) * (1 - u) ^ m)) :=
        continuous_const.mul ((continuous_pow (a + 1)).mul ((continuous_const.sub continuous_id').pow m))
      have hint_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hcont1.sub hcont2).intervalIntegrable _ _)
      have hH1 : H 1 = 0 := by
        dsimp [H]; simp [zero_pow (Nat.succ_ne_zero m)]
      have hH0 : H 0 = 0 := by
        dsimp [H]; simp [zero_pow (Nat.succ_ne_zero a)]
      rw [hH1, hH0, sub_zero] at hint_g
      dsimp [g] at hint_g
      rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
        (hcont2.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hint_g
      have hstep : betaInt a (m + 1) =
          (((m : ℝ) + 1) / ((a : ℝ) + 1)) * betaInt (a + 1) m := by
        dsimp [betaInt]; linarith
      rw [hstep, ih (a + 1)]
      have hsub_eq : a + 1 + m + 1 = a + (m + 1) + 1 := by omega
      rw [hsub_eq, Nat.factorial_succ a, Nat.factorial_succ m]
      have hden : (((a + (m + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [ha1, hden]
  rw [← hbinom, hrec M e]

/-- Recursive error constant for the `n`-dimensional monomial-collar lattice asymptotic.
Equals `0` when `n = 0`. -/
noncomputable def latticeMonomialErrConst (ω_max : ℕ) :
    (n : ℕ) → (Fin n → ℕ) → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, e, β =>
    let e₀ := e 0
    let e' := Fin.tail e
    let M' := n + β + ∑ j : Fin n, e' j
    latticeMonomialErrConst ω_max n e' β * (1 + totientLogErrConst ω_max e₀) +
      (((∏ j : Fin n, (e' j).factorial) * β.factorial : ℕ) : ℝ) / ((M'.factorial : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (M' + 1),
          (M'.choose j : ℝ) * totientLogErrConst ω_max (e₀ + j)

lemma latticeMonomialErrConst_nonneg (ω_max : ℕ) :
    ∀ (n : ℕ) (e : Fin n → ℕ) (β : ℕ), 0 ≤ latticeMonomialErrConst ω_max n e β
  | 0, _, _ => le_rfl
  | n + 1, e, β => by
    unfold latticeMonomialErrConst
    have ih := latticeMonomialErrConst_nonneg ω_max n (Fin.tail e) β
    have h1 : 0 ≤ 1 + totientLogErrConst ω_max (e 0) :=
      by linarith [totientLogErrConst_pos ω_max (e 0)]
    have h2 : 0 ≤ ∑ j ∈ Finset.range (n + β + (∑ j : Fin n, Fin.tail e j) + 1),
        ((n + β + ∑ j : Fin n, Fin.tail e j).choose j : ℝ) *
          totientLogErrConst ω_max (e 0 + j) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _)
        (totientLogErrConst_pos ω_max (e 0 + j)).le)
    exact add_nonneg (mul_nonneg ih h1) (mul_nonneg (by positivity) h2)

/-- **Uniform `n`-Dimensional Monomial-Collar Lattice Asymptotic**:
For every `n : ℕ`, `e : Fin n → ℕ`, `β : ℕ`, `W ≥ 1` with `W.primeFactors.card ≤ ω_max`,
and `Z ≥ 1`,
$$\left|\sum_{r \in \mathrm{decoupledSimplex}\, n\, W\, Z}
    \left(\prod_{j} \frac{(\log r_j)^{e_j}}{\varphi(r_j)}\right)
    \left(\log Z - \sum_j \log r_j\right)^\beta
  - \left(\frac{\varphi(W)}{W}\right)^n
    \frac{(\prod_j e_j!) \beta!}{(n + \beta + \sum_j e_j)!}
    (\log Z)^{n + \beta + \sum_j e_j}\right|
  \le C(\omega_{\max}, n, e, \beta) (1 + \log Z)^{(n + \beta + \sum_j e_j) - 1}.$$ -/
theorem simplex_lattice_monomial_collar_approx {W ω_max : ℕ}
    (hW : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) :
    ∀ (n : ℕ) (e : Fin n → ℕ) (β : ℕ) {Z : ℝ}, 1 ≤ Z →
      |(∑ r ∈ decoupledSimplex n W Z,
          (∏ j : Fin n, (Real.log (r j : ℝ)) ^ (e j) / ((r j).totient : ℝ)) *
            (Real.log Z - ∑ j : Fin n, Real.log (r j : ℝ)) ^ β) -
        ((W.totient : ℝ) / (W : ℝ)) ^ n *
          ((((∏ j : Fin n, (e j).factorial) * β.factorial : ℕ) : ℝ) /
            (((n + β + ∑ j : Fin n, e j).factorial : ℕ) : ℝ)) *
          (Real.log Z) ^ (n + β + ∑ j : Fin n, e j)| ≤
        latticeMonomialErrConst ω_max n e β *
          (1 + Real.log Z) ^ ((n + β + ∑ j : Fin n, e j) - 1) := by
  intro n
  induction n with
  | zero =>
    intro e β Z hZ
    rw [sum_decoupledSimplex_zero W hZ]
    have hbf : ((β.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero β)
    simp [latticeMonomialErrConst, div_self hbf]
  | succ n ih =>
    intro e β Z hZ
    let e₀ : ℕ := e 0
    let e' : Fin n → ℕ := Fin.tail e
    let M' : ℕ := n + β + ∑ j : Fin n, e' j
    let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
    let L : ℝ := 1 + Real.log Z
    have hZ0 : 0 ≤ Z := by linarith
    have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ
    have hL1 : 1 ≤ L := by dsimp [L]; linarith
    have hL_nn : 0 ≤ L := by linarith
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρ_le1 : ρ ≤ 1 := by
      dsimp [ρ]
      rw [div_le_one (by exact_mod_cast hW)]
      exact_mod_cast Nat.totient_le W
    have hD_eq : (n + 1) + β + ∑ j : Fin (n + 1), e j = e₀ + M' + 1 := by
      have htail_sum : (∑ j : Fin n, e' j) = ∑ i : Fin n, e i.succ := rfl
      rw [Fin.sum_univ_succ]
      dsimp [e₀, M']
      rw [htail_sum]
      omega
    have hD_sub1 : ((n + 1) + β + ∑ j : Fin (n + 1), e j) - 1 = e₀ + M' := by
      rw [hD_eq]; omega
    rw [sum_decoupledSimplex_succ n W hZ]
    have hterm_rewrite : ∀ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
        (∑ r' ∈ decoupledSimplex n W (Z / (r₀ : ℝ)),
          (∏ j : Fin (n + 1),
              (Real.log (((Fin.cons r₀ r' : Fin (n + 1) → ℕ) j : ℕ) : ℝ)) ^ (e j) /
                (Nat.totient ((Fin.cons r₀ r' : Fin (n + 1) → ℕ) j) : ℝ)) *
            (Real.log Z - ∑ j : Fin (n + 1),
              Real.log (((Fin.cons r₀ r' : Fin (n + 1) → ℕ) j : ℕ) : ℝ)) ^ β) =
        ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
          ∑ r' ∈ decoupledSimplex n W (Z / (r₀ : ℝ)),
            (∏ j : Fin n, (Real.log (r' j : ℝ)) ^ (e' j) / ((r' j).totient : ℝ)) *
              (Real.log (Z / (r₀ : ℝ)) - ∑ j : Fin n, Real.log (r' j : ℝ)) ^ β := by
      intro r₀ hr₀
      have hr₀1 : 1 ≤ r₀ := (mem_sqFreeCoprimeIcc.mp hr₀).1
      have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r' _ => ?_)
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Real.log_div (by linarith) hr₀_pos.ne']
      simp only [Fin.cons_zero, Fin.cons_succ]
      dsimp [e₀, e', Fin.tail]
      ring
    rw [Finset.sum_congr rfl hterm_rewrite]
    let c_n : ℝ := (((∏ j : Fin n, (e' j).factorial) * β.factorial : ℕ) : ℝ) /
      ((M'.factorial : ℕ) : ℝ)
    have hc_n_nn : 0 ≤ c_n := by dsimp [c_n]; positivity
    have hstep1 :
        |(∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
              ∑ r' ∈ decoupledSimplex n W (Z / (r₀ : ℝ)),
                (∏ j : Fin n, (Real.log (r' j : ℝ)) ^ (e' j) / ((r' j).totient : ℝ)) *
                  (Real.log (Z / (r₀ : ℝ)) - ∑ j : Fin n, Real.log (r' j : ℝ)) ^ β) -
          (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
              (ρ ^ n * c_n * (Real.log (Z / (r₀ : ℝ))) ^ M'))| ≤
        (latticeMonomialErrConst ω_max n e' β * (1 + totientLogErrConst ω_max e₀)) *
          L ^ (e₀ + M') := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hzero : ∀ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            (∑ r' ∈ decoupledSimplex 0 W (Z / (r₀ : ℝ)),
              (∏ j : Fin 0, (Real.log (r' j : ℝ)) ^ (e' j) / ((r' j).totient : ℝ)) *
                (Real.log (Z / (r₀ : ℝ)) - ∑ j : Fin 0, Real.log (r' j : ℝ)) ^ β) =
            ρ ^ 0 * c_n * (Real.log (Z / (r₀ : ℝ))) ^ M' := by
          intro r₀ hr₀
          rcases mem_sqFreeCoprimeIcc.mp hr₀ with ⟨hr₀1, hr₀_le, _, _⟩
          have hr₀_Z : (r₀ : ℝ) ≤ Z :=
            le_trans (by exact_mod_cast hr₀_le) (Nat.floor_le hZ0)
          have hZr₀ : 1 ≤ Z / (r₀ : ℝ) := (one_le_div (by positivity)).mpr hr₀_Z
          have hih0 := ih e' β hZr₀
          simp only [latticeMonomialErrConst, zero_mul, abs_nonpos_iff, sub_eq_zero] at hih0
          exact hih0
        rw [Finset.sum_congr rfl (fun r₀ hr₀ => by rw [hzero r₀ hr₀])]
        simp [latticeMonomialErrConst]
      · have hM'_pos : 1 ≤ M' := by dsimp [M']; omega
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_r₀ : ∀ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            |((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
                (∑ r' ∈ decoupledSimplex n W (Z / (r₀ : ℝ)),
                  (∏ j : Fin n, (Real.log (r' j : ℝ)) ^ (e' j) / ((r' j).totient : ℝ)) *
                    (Real.log (Z / (r₀ : ℝ)) - ∑ j : Fin n, Real.log (r' j : ℝ)) ^ β) -
              ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
                (ρ ^ n * c_n * (Real.log (Z / (r₀ : ℝ))) ^ M')| ≤
            ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
              (latticeMonomialErrConst ω_max n e' β * L ^ (M' - 1)) := by
          intro r₀ hr₀
          rcases mem_sqFreeCoprimeIcc.mp hr₀ with ⟨hr₀1, hr₀_le, _, _⟩
          have hr₀R1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀1
          have hr₀_Z : (r₀ : ℝ) ≤ Z :=
            le_trans (by exact_mod_cast hr₀_le) (Nat.floor_le hZ0)
          have hZr₀ : 1 ≤ Z / (r₀ : ℝ) := (one_le_div (by positivity)).mpr hr₀_Z
          have hZr₀_le : Z / (r₀ : ℝ) ≤ Z := div_le_self hZ0 hr₀R1
          have hweight_nn : 0 ≤ (Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ) :=
            div_nonneg (pow_nonneg (Real.log_nonneg hr₀R1) e₀) (Nat.cast_nonneg _)
          rw [← mul_sub, abs_mul, abs_of_nonneg hweight_nn]
          have hih := ih e' β hZr₀
          have hL_sub : 1 + Real.log (Z / (r₀ : ℝ)) ≤ L := by
            have := Real.log_le_log (by linarith) hZr₀_le
            dsimp [L]; linarith
          have hpow_sub : (1 + Real.log (Z / (r₀ : ℝ))) ^ (M' - 1) ≤ L ^ (M' - 1) :=
            pow_le_pow_left₀ (by have := Real.log_nonneg hZr₀; linarith) hL_sub _
          refine mul_le_mul_of_nonneg_left (hih.trans ?_) hweight_nn
          exact mul_le_mul_of_nonneg_left hpow_sub (latticeMonomialErrConst_nonneg ω_max n e' β)
        have h1d_bound : (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            (Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) ≤
            (1 + totientLogErrConst ω_max e₀) * L ^ (e₀ + 1) := by
          have happ := sum_totient_inv_log_pow_approx hW hω e₀ hZ
          have hupper : (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
              (Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) ≤
              ρ * ((Real.log Z) ^ (e₀ + 1) / ((e₀ : ℝ) + 1)) +
                totientLogErrConst ω_max e₀ * L ^ e₀ := by
            dsimp [sqFreeCoprimeIcc, ρ, L]
            linarith [(abs_le.mp happ).2]
          have hmain_le : ρ * ((Real.log Z) ^ (e₀ + 1) / ((e₀ : ℝ) + 1)) ≤ L ^ (e₀ + 1) := by
            calc ρ * ((Real.log Z) ^ (e₀ + 1) / ((e₀ : ℝ) + 1))
                ≤ 1 * (Real.log Z) ^ (e₀ + 1) := by
                  refine mul_le_mul hρ_le1
                    (div_le_self (pow_nonneg hlogZ_nn _)
                      (by linarith [Nat.cast_nonneg (α := ℝ) e₀]))
                    (div_nonneg (pow_nonneg hlogZ_nn _) (by positivity)) zero_le_one
              _ = (Real.log Z) ^ (e₀ + 1) := one_mul _
              _ ≤ L ^ (e₀ + 1) := pow_le_pow_left₀ hlogZ_nn (by dsimp [L]; linarith) _
          have herr_le : totientLogErrConst ω_max e₀ * L ^ e₀ ≤
              totientLogErrConst ω_max e₀ * L ^ (e₀ + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (Nat.le_succ e₀))
              (totientLogErrConst_pos ω_max e₀).le
          calc (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ))
              ≤ L ^ (e₀ + 1) + totientLogErrConst ω_max e₀ * L ^ (e₀ + 1) :=
                hupper.trans (add_le_add hmain_le herr_le)
            _ = (1 + totientLogErrConst ω_max e₀) * L ^ (e₀ + 1) := by ring
        calc (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
                |((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
                    (∑ r' ∈ decoupledSimplex n W (Z / (r₀ : ℝ)),
                      (∏ j : Fin n, (Real.log (r' j : ℝ)) ^ (e' j) / ((r' j).totient : ℝ)) *
                        (Real.log (Z / (r₀ : ℝ)) - ∑ j : Fin n, Real.log (r' j : ℝ)) ^ β) -
                  ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
                    (ρ ^ n * c_n * (Real.log (Z / (r₀ : ℝ))) ^ M')|)
            ≤ ∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
                ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
                  (latticeMonomialErrConst ω_max n e' β * L ^ (M' - 1)) :=
              Finset.sum_le_sum hper_r₀
          _ = (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
                (latticeMonomialErrConst ω_max n e' β * L ^ (M' - 1)) := by
              rw [← Finset.sum_mul]
          _ ≤ ((1 + totientLogErrConst ω_max e₀) * L ^ (e₀ + 1)) *
                (latticeMonomialErrConst ω_max n e' β * L ^ (M' - 1)) :=
              mul_le_mul_of_nonneg_right h1d_bound
                (mul_nonneg (latticeMonomialErrConst_nonneg ω_max n e' β) (pow_nonneg hL_nn _))
          _ = (latticeMonomialErrConst ω_max n e' β * (1 + totientLogErrConst ω_max e₀)) *
                L ^ ((e₀ + 1) + (M' - 1)) := by
              rw [pow_add]; ring
          _ = (latticeMonomialErrConst ω_max n e' β * (1 + totientLogErrConst ω_max e₀)) *
                L ^ (e₀ + M') := by
              have hexp_eq : (e₀ + 1) + (M' - 1) = e₀ + M' := by omega
              rw [hexp_eq]
    have hstep2 :
        |(∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
              (ρ ^ n * c_n * (Real.log (Z / (r₀ : ℝ))) ^ M')) -
          ρ ^ (n + 1) *
            ((((∏ j : Fin (n + 1), (e j).factorial) * β.factorial : ℕ) : ℝ) /
              ((((n + 1) + β + ∑ j : Fin (n + 1), e j).factorial : ℕ) : ℝ)) *
            (Real.log Z) ^ ((n + 1) + β + ∑ j : Fin (n + 1), e j)| ≤
        (c_n * ∑ j ∈ Finset.range (M' + 1),
          (M'.choose j : ℝ) * totientLogErrConst ω_max (e₀ + j)) * L ^ (e₀ + M') := by
      have hbinom_outer :
          (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
              (ρ ^ n * c_n * (Real.log (Z / (r₀ : ℝ))) ^ M')) =
          (ρ ^ n * c_n) * ∑ j ∈ Finset.range (M' + 1),
            ((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
              ∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
                (Real.log (r₀ : ℝ)) ^ (e₀ + j) / (r₀.totient : ℝ) := by
        have hper : ∀ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
            ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
              (ρ ^ n * c_n * (Real.log (Z / (r₀ : ℝ))) ^ M') =
            (ρ ^ n * c_n) * ∑ j ∈ Finset.range (M' + 1),
              ((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
                ((Real.log (r₀ : ℝ)) ^ (e₀ + j) / (r₀.totient : ℝ)) := by
          intro r₀ hr₀
          have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by
            exact_mod_cast (mem_sqFreeCoprimeIcc.mp hr₀).1
          rw [Real.log_div (by linarith) hr₀_pos.ne',
            show Real.log Z - Real.log (r₀ : ℝ) = (-Real.log (r₀ : ℝ)) + Real.log Z by ring,
            add_pow (-Real.log (r₀ : ℝ)) (Real.log Z) M']
          have hmul1 :
              ((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
                (ρ ^ n * c_n * ∑ j ∈ Finset.range (M' + 1),
                  (-Real.log (r₀ : ℝ)) ^ j * (Real.log Z) ^ (M' - j) * (M'.choose j : ℝ)) =
              (ρ ^ n * c_n) * (((Real.log (r₀ : ℝ)) ^ e₀ / (r₀.totient : ℝ)) *
                ∑ j ∈ Finset.range (M' + 1),
                  (-Real.log (r₀ : ℝ)) ^ j * (Real.log Z) ^ (M' - j) * (M'.choose j : ℝ)) :=
            by ring
          rw [hmul1, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [neg_eq_neg_one_mul (Real.log (r₀ : ℝ)), mul_pow, pow_add]
          ring
        rw [Finset.sum_congr rfl hper, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
      have hmain_id :
          ρ ^ (n + 1) *
            ((((∏ j : Fin (n + 1), (e j).factorial) * β.factorial : ℕ) : ℝ) /
              ((((n + 1) + β + ∑ j : Fin (n + 1), e j).factorial : ℕ) : ℝ)) *
            (Real.log Z) ^ ((n + 1) + β + ∑ j : Fin (n + 1), e j) =
          (ρ ^ n * c_n) * ∑ j ∈ Finset.range (M' + 1),
            ((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
              (ρ * ((Real.log Z) ^ (e₀ + j + 1) / ((e₀ + j + 1 : ℕ) : ℝ))) := by
        have hsum_j :
            (∑ j ∈ Finset.range (M' + 1),
              ((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
                (ρ * ((Real.log Z) ^ (e₀ + j + 1) / ((e₀ + j + 1 : ℕ) : ℝ)))) =
            (ρ * (Real.log Z) ^ (e₀ + M' + 1)) *
              ∑ j ∈ Finset.range (M' + 1),
                ((-1 : ℝ) ^ j * (M'.choose j : ℝ)) / ((e₀ + j + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj_le : j ≤ M' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hexp_combine : (Real.log Z) ^ (M' - j) * (Real.log Z) ^ (e₀ + j + 1) =
              (Real.log Z) ^ (e₀ + M' + 1) := by
            rw [← pow_add]
            congr 1; omega
          calc ((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
                  (ρ * ((Real.log Z) ^ (e₀ + j + 1) / ((e₀ + j + 1 : ℕ) : ℝ)))
              = ρ * ((Real.log Z) ^ (M' - j) * (Real.log Z) ^ (e₀ + j + 1)) *
                  (((-1 : ℝ) ^ j * (M'.choose j : ℝ)) / ((e₀ + j + 1 : ℕ) : ℝ)) := by ring
            _ = (ρ * (Real.log Z) ^ (e₀ + M' + 1)) *
                  (((-1 : ℝ) ^ j * (M'.choose j : ℝ)) / ((e₀ + j + 1 : ℕ) : ℝ)) := by
                rw [hexp_combine]
        rw [hsum_j, betaBinomSum_eq_factorial_div e₀ M', hD_eq]
        dsimp [c_n]
        have hprod_fact : ((∏ j : Fin (n + 1), (e j).factorial : ℕ) : ℝ) =
            (e₀.factorial : ℝ) * ((∏ j : Fin n, (e' j).factorial : ℕ) : ℝ) := by
          rw [Fin.prod_univ_succ, Nat.cast_mul]; rfl
        rw [Nat.cast_mul (∏ j : Fin (n + 1), (e j).factorial), hprod_fact]
        have hMf : ((M'.factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M')
        have hDf : (((e₀ + M' + 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [pow_succ ρ n]
        push_cast
        field_simp [hMf, hDf]
      rw [hbinom_outer, hmain_id, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hρ_nn n) hc_n_nn)]
      have hρn_le1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ_nn hρ_le1
      have hsum_j_bound :
          |∑ j ∈ Finset.range (M' + 1),
            (((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
                (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
                  (Real.log (r₀ : ℝ)) ^ (e₀ + j) / (r₀.totient : ℝ)) -
              ((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
                (ρ * ((Real.log Z) ^ (e₀ + j + 1) / ((e₀ + j + 1 : ℕ) : ℝ))))| ≤
          (∑ j ∈ Finset.range (M' + 1),
            (M'.choose j : ℝ) * totientLogErrConst ω_max (e₀ + j)) * L ^ (e₀ + M') := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj_le : j ≤ M' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hlogZ_nn _)]
        have happ := sum_totient_inv_log_pow_approx hW hω (e₀ + j) hZ
        have hcast : ((e₀ + j + 1 : ℕ) : ℝ) = ((e₀ + j : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hlZ_le_L : (Real.log Z) ^ (M' - j) ≤ L ^ (M' - j) :=
          pow_le_pow_left₀ hlogZ_nn (by dsimp [L]; linarith) _
        calc ((M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
              |(∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
                  (Real.log (r₀ : ℝ)) ^ (e₀ + j) / (r₀.totient : ℝ)) -
                ρ * ((Real.log Z) ^ (e₀ + j + 1) / (((e₀ + j : ℕ) : ℝ) + 1))|
            ≤ ((M'.choose j : ℝ) * L ^ (M' - j)) *
                (totientLogErrConst ω_max (e₀ + j) * L ^ (e₀ + j)) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hlZ_le_L (Nat.cast_nonneg _))
                happ (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hL_nn _))
          _ = ((M'.choose j : ℝ) * totientLogErrConst ω_max (e₀ + j)) *
                (L ^ (M' - j) * L ^ (e₀ + j)) := by ring
          _ = ((M'.choose j : ℝ) * totientLogErrConst ω_max (e₀ + j)) * L ^ (e₀ + M') := by
              rw [← pow_add]
              congr 2; omega
      calc (ρ ^ n * c_n) *
            |∑ j ∈ Finset.range (M' + 1),
              (((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
                  (∑ r₀ ∈ sqFreeCoprimeIcc W ⌊Z⌋₊,
                    (Real.log (r₀ : ℝ)) ^ (e₀ + j) / (r₀.totient : ℝ)) -
                ((-1 : ℝ) ^ j * (M'.choose j : ℝ) * (Real.log Z) ^ (M' - j)) *
                  (ρ * ((Real.log Z) ^ (e₀ + j + 1) / ((e₀ + j + 1 : ℕ) : ℝ))))|
          ≤ (1 * c_n) *
              ((∑ j ∈ Finset.range (M' + 1),
                (M'.choose j : ℝ) * totientLogErrConst ω_max (e₀ + j)) * L ^ (e₀ + M')) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hρn_le1 hc_n_nn) hsum_j_bound
              (abs_nonneg _) (by linarith)
        _ = (c_n * ∑ j ∈ Finset.range (M' + 1),
              (M'.choose j : ℝ) * totientLogErrConst ω_max (e₀ + j)) * L ^ (e₀ + M') := by ring
    have htri : ∀ (x y z : ℝ), |x - z| ≤ |x - y| + |y - z| := fun x y z => by
      have : x - z = (x - y) + (y - z) := by ring
      rw [this]; exact abs_add_le _ _
    rw [hD_sub1]
    refine (htri _ _ _).trans ((add_le_add hstep1 hstep2).trans_eq ?_)
    conv_rhs => rw [latticeMonomialErrConst]
    dsimp [e₀, e', M', c_n, L]
    ring

/-! ## Section 3: Coordinate-Polynomial Simplex and Marginal-Fiber Lattice Asymptotics -/

lemma IsCoordPolynomial.pow {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) (m : ℕ) :
    IsCoordPolynomial n (fun t => (G t) ^ m) := by
  rcases hG with ⟨p, hp⟩
  exact ⟨p ^ m, fun t => by simp [hp t]⟩

lemma IsCoordPolynomial.add {n : ℕ} {G₁ G₂ : (Fin n → ℝ) → ℝ}
    (h₁ : IsCoordPolynomial n G₁) (h₂ : IsCoordPolynomial n G₂) :
    IsCoordPolynomial n (fun t => G₁ t + G₂ t) := by
  rcases h₁ with ⟨p₁, hp₁⟩; rcases h₂ with ⟨p₂, hp₂⟩
  exact ⟨p₁ + p₂, fun t => by simp [hp₁ t, hp₂ t]⟩

lemma IsCoordPolynomial.sub {n : ℕ} {G₁ G₂ : (Fin n → ℝ) → ℝ}
    (h₁ : IsCoordPolynomial n G₁) (h₂ : IsCoordPolynomial n G₂) :
    IsCoordPolynomial n (fun t => G₁ t - G₂ t) := by
  rcases h₁ with ⟨p₁, hp₁⟩; rcases h₂ with ⟨p₂, hp₂⟩
  exact ⟨p₁ - p₂, fun t => by simp [hp₁ t, hp₂ t]⟩

lemma IsCoordPolynomial.mul {n : ℕ} {G₁ G₂ : (Fin n → ℝ) → ℝ}
    (h₁ : IsCoordPolynomial n G₁) (h₂ : IsCoordPolynomial n G₂) :
    IsCoordPolynomial n (fun t => G₁ t * G₂ t) := by
  rcases h₁ with ⟨p₁, hp₁⟩; rcases h₂ with ⟨p₂, hp₂⟩
  exact ⟨p₁ * p₂, fun t => by simp [hp₁ t, hp₂ t]⟩

lemma IsCoordPolynomial.const_mul {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (c : ℝ) (hG : IsCoordPolynomial n G) :
    IsCoordPolynomial n (fun t => c * G t) := by
  rcases hG with ⟨p, hp⟩
  exact ⟨MvPolynomial.C c * p, fun t => by simp [hp t]⟩

lemma marginalFiberIntegral_monomial {k : ℕ} (scale : ℝ) (m : Fin (k + 1))
    (e : Fin (k + 1) → ℕ) (s : Fin k → ℝ) :
    marginalFiberIntegral scale m (fun t => ∏ l : Fin (k + 1), (t l) ^ (e l)) s =
      (∏ j : Fin k, (s j) ^ (e (m.succAbove j))) *
        ((scale - ∑ j : Fin k, s j) ^ (e m + 1) / ((e m : ℝ) + 1)) := by
  unfold marginalFiberIntegral
  have hprod : ∀ u : ℝ,
      (∏ l : Fin (k + 1), (m.insertNth u s l) ^ (e l)) =
        (∏ j : Fin k, (s j) ^ (e (m.succAbove j))) * u ^ (e m) := by
    intro u
    rw [Fin.prod_univ_succAbove _ m]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_comm]
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_eq,
    zero_pow (Nat.succ_ne_zero (e m)), sub_zero]

lemma IsCoordPolynomial.marginalFiberIntegral {k : ℕ} (scale : ℝ) (m : Fin (k + 1))
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : IsCoordPolynomial (k + 1) F) :
    IsCoordPolynomial k (marginalFiberIntegral scale m F) := by
  rcases hF.exists_monomial_sum with ⟨S, coeff, hF_eq⟩
  let q : MvPolynomial (Fin k) ℝ :=
    ∑ e ∈ S, MvPolynomial.C (coeff e / ((e m : ℝ) + 1)) *
      (∏ j : Fin k, (MvPolynomial.X j) ^ (e (m.succAbove j))) *
      (MvPolynomial.C scale - ∑ j : Fin k, MvPolynomial.X j) ^ (e m + 1)
  refine ⟨q, fun s => ?_⟩
  unfold TruthMines.TwinPrimeActiveTubeBounds.marginalFiberIntegral
  simp_rw [hF_eq]
  have hint : ∀ e ∈ S, IntervalIntegrable
      (fun u : ℝ => coeff e * ∏ l : Fin (k + 1), (m.insertNth u s l) ^ (e l))
      volume 0 (scale - ∑ j : Fin k, s j) := by
    intro e _
    have hcont : Continuous (fun u : ℝ =>
        coeff e * ∏ l : Fin (k + 1), (m.insertNth u s l) ^ (e l)) := by
      refine continuous_const.mul (continuous_finsetProd _ (fun l _ => ?_))
      refine (m.succAboveCases ?_ ?_ l)
      · simpa using continuous_pow (e m)
      · intro j; simpa using continuous_const
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  dsimp [q]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [intervalIntegral.integral_const_mul]
  change coeff e *
      TruthMines.TwinPrimeActiveTubeBounds.marginalFiberIntegral scale m
        (fun t => ∏ l : Fin (k + 1), (t l) ^ (e l)) s = _
  rw [marginalFiberIntegral_monomial]
  simp only [map_mul, map_pow, map_sub, map_prod, map_sum, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  ring

lemma IsCoordPolynomial.continuous {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) : Continuous G := by
  rcases hG.exists_monomial_sum with ⟨S, coeff, hG_eq⟩
  have heq : G = fun t => ∑ e ∈ S, coeff e * ∏ j : Fin n, (t j) ^ (e j) := funext hG_eq
  rw [heq]
  exact continuous_finsetSum S (fun e _ =>
    continuous_const.mul (continuous_finsetProd _ (fun j _ => (continuous_apply j).pow (e j))))

/-- Uniform sup-norm bound for an `IsCoordPolynomial` on the box `[0, B]^n` (`B ≥ 1`). -/
lemma IsCoordPolynomial.exists_sup_bound_on_box {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) {B : ℝ} (hB : 1 ≤ B) :
    ∃ M_G : ℝ, 0 < M_G ∧ ∀ t : Fin n → ℝ, (∀ j : Fin n, 0 ≤ t j ∧ t j ≤ B) → |G t| ≤ M_G := by
  rcases hG.exists_monomial_sum with ⟨S, coeff, hG_eq⟩
  refine ⟨1 + ∑ e ∈ S, |coeff e| * B ^ (∑ j : Fin n, e j), ?_, fun t ht => ?_⟩
  · have hnn : 0 ≤ ∑ e ∈ S, |coeff e| * B ^ (∑ j : Fin n, e j) :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _))
    linarith
  · rw [hG_eq t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le :
        (∑ e ∈ S, |coeff e * ∏ j : Fin n, (t j) ^ (e j)|) ≤
          ∑ e ∈ S, |coeff e| * B ^ (∑ j : Fin n, e j) := by
      refine Finset.sum_le_sum (fun e _ => ?_)
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun j _ => pow_nonneg (ht j).1 _))]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc (∏ j : Fin n, (t j) ^ (e j))
          ≤ ∏ j : Fin n, B ^ (e j) :=
            finset_prod_le_prod (fun j _ => pow_nonneg (ht j).1 _)
              (fun j _ => pow_le_pow_left₀ (ht j).1 (ht j).2 _)
        _ = B ^ (∑ j : Fin n, e j) := Finset.prod_pow_eq_pow_sum Finset.univ e B
    linarith

/-- **`n`-Dimensional Coordinate-Polynomial Lattice Asymptotic on `dilatedSimplex n scale`**:
For every `n ≥ 1`, `scale > 0`, `ω_max : ℕ`, and `G : (Fin n → ℝ) → ℝ` with
`IsCoordPolynomial n G`, there exists `C_G > 0` (independent of `W`, `R`, `Z`) such that for all
`W ≥ 1` with `W.primeFactors.card ≤ ω_max`, all `R : ℝ` with `1 ≤ log R`, and all `Z ≥ 1` with
`log Z = scale * log R`,
$$\left|\sum_{r \in \mathrm{decoupledSimplex}\, n\, W\, Z}
    \frac{G(\log r / \log R)}{\prod_j \varphi(r_j)}
  - \left(\frac{\varphi(W)}{W} \log R\right)^n
    \int_{\mathrm{dilatedSimplex}\, n\, \mathrm{scale}} G(t)\, dt\right|
  \le C_G \cdot (1 + \log Z)^{n - 1}.$$ -/
theorem simplex_lattice_coordPoly_approx {n : ℕ} (hn : 1 ≤ n) (ω_max : ℕ)
    {scale : ℝ} (hscale : 0 < scale) {G : (Fin n → ℝ) → ℝ} (hG : IsCoordPolynomial n G) :
    ∃ C_G : ℝ, 0 < C_G ∧
      ∀ {W : ℕ} {R Z : ℝ}, 1 ≤ W → W.primeFactors.card ≤ ω_max →
        1 ≤ Real.log R → 1 ≤ Z → Real.log Z = scale * Real.log R →
        |(∑ r ∈ decoupledSimplex n W Z,
            G (fun j => Real.log (r j : ℝ) / Real.log R) /
              ∏ j : Fin n, ((r j).totient : ℝ)) -
          (((W.totient : ℝ) / (W : ℝ)) * Real.log R) ^ n *
            (∫ t in dilatedSimplex n scale, G t)| ≤
          C_G * (1 + Real.log Z) ^ (n - 1) := by
  rcases hG.exists_monomial_sum with ⟨S, coeff, hG_eq⟩
  let A_scale : ℝ := 1 + scale
  have hA_pos : 0 < A_scale := by dsimp [A_scale]; linarith
  refine ⟨1 + ∑ e ∈ S, |coeff e| *
      (latticeMonomialErrConst ω_max n e 0 * A_scale ^ (∑ j : Fin n, e j)), ?_, ?_⟩
  · have hnn : 0 ≤ ∑ e ∈ S, |coeff e| *
        (latticeMonomialErrConst ω_max n e 0 * A_scale ^ (∑ j : Fin n, e j)) :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (abs_nonneg _)
        (mul_nonneg (latticeMonomialErrConst_nonneg ω_max n e 0) (pow_nonneg hA_pos.le _)))
    linarith
  · intro W R Z hW hω hlogR1 hZ hlogZ
    have hlogR_pos : 0 < Real.log R := by linarith
    have hL_pos : 0 < 1 + Real.log Z := by have := Real.log_nonneg hZ; linarith
    have hdisc_eq :
        (∑ r ∈ decoupledSimplex n W Z,
          G (fun j => Real.log (r j : ℝ) / Real.log R) /
            ∏ j : Fin n, ((r j).totient : ℝ)) =
        ∑ e ∈ S, (coeff e / (Real.log R) ^ (∑ j : Fin n, e j)) *
          ∑ r ∈ decoupledSimplex n W Z,
            ∏ j : Fin n, (Real.log (r j : ℝ)) ^ (e j) / ((r j).totient : ℝ) := by
      have hper : ∀ r ∈ decoupledSimplex n W Z,
          G (fun j => Real.log (r j : ℝ) / Real.log R) /
            (∏ j : Fin n, ((r j).totient : ℝ)) =
          ∑ e ∈ S, (coeff e / (Real.log R) ^ (∑ j : Fin n, e j)) *
            ∏ j : Fin n, (Real.log (r j : ℝ)) ^ (e j) / ((r j).totient : ℝ) := by
        intro r _
        rw [hG_eq, Finset.sum_div]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hprod_div :
            (∏ j : Fin n, (Real.log (r j : ℝ) / Real.log R) ^ (e j)) /
              (∏ j : Fin n, ((r j).totient : ℝ)) =
            (1 / (Real.log R) ^ (∑ j : Fin n, e j)) *
              ∏ j : Fin n, (Real.log (r j : ℝ)) ^ (e j) / ((r j).totient : ℝ) := by
          simp_rw [div_pow]
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib]
          ring
        calc (coeff e * ∏ j : Fin n, (Real.log (r j : ℝ) / Real.log R) ^ (e j)) /
                (∏ j : Fin n, ((r j).totient : ℝ))
            = coeff e * ((∏ j : Fin n, (Real.log (r j : ℝ) / Real.log R) ^ (e j)) /
                (∏ j : Fin n, ((r j).totient : ℝ))) := mul_div_assoc _ _ _
          _ = (coeff e / (Real.log R) ^ (∑ j : Fin n, e j)) *
                ∏ j : Fin n, (Real.log (r j : ℝ)) ^ (e j) / ((r j).totient : ℝ) := by
              rw [hprod_div]; ring
      rw [Finset.sum_congr rfl hper, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => (Finset.mul_sum _ _ _).symm)
    have hint_eq :
        (((W.totient : ℝ) / (W : ℝ)) * Real.log R) ^ n *
          (∫ t in dilatedSimplex n scale, G t) =
        ∑ e ∈ S, (coeff e / (Real.log R) ^ (∑ j : Fin n, e j)) *
          (((W.totient : ℝ) / (W : ℝ)) ^ n *
            (((∏ j : Fin n, (e j).factorial : ℕ) : ℝ) /
              (((n + ∑ j : Fin n, e j).factorial : ℕ) : ℝ)) *
            (Real.log Z) ^ (n + ∑ j : Fin n, e j)) := by
      have hheq : (fun t : Fin n → ℝ => G t) =
          fun t => ∑ e ∈ S, coeff e * ∏ j : Fin n, (t j) ^ (e j) := funext hG_eq
      have hint_each : ∀ e ∈ S,
          IntegrableOn (fun t : Fin n → ℝ => coeff e * ∏ j : Fin n, (t j) ^ (e j))
            (dilatedSimplex n scale) volume := by
        intro e _
        have hcont : Continuous (fun t : Fin n → ℝ => coeff e * ∏ j : Fin n, (t j) ^ (e j)) :=
          continuous_const.mul (continuous_finsetProd _ (fun j _ => (continuous_apply j).pow (e j)))
        exact hcont.continuousOn.integrableOn_compact
          (TruthMines.TwinPrimeActiveTubeBounds.isCompact_dilatedSimplex n hscale.le)
      rw [hheq, integral_finsetSum S hint_each, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [MeasureTheory.integral_const_mul, setIntegral_dilatedSimplex_monomial n e hscale.le,
        hlogZ, mul_pow, mul_pow, pow_add (Real.log R)]
      have hpow_ne : (Real.log R) ^ (∑ j : Fin n, e j) ≠ 0 :=
        pow_ne_zero _ hlogR_pos.ne'
      field_simp [hpow_ne]
    rw [hdisc_eq, hint_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_e : ∀ e ∈ S,
        |(coeff e / (Real.log R) ^ (∑ j : Fin n, e j)) *
            (∑ r ∈ decoupledSimplex n W Z,
              ∏ j : Fin n, (Real.log (r j : ℝ)) ^ (e j) / ((r j).totient : ℝ)) -
          (coeff e / (Real.log R) ^ (∑ j : Fin n, e j)) *
            (((W.totient : ℝ) / (W : ℝ)) ^ n *
              (((∏ j : Fin n, (e j).factorial : ℕ) : ℝ) /
                (((n + ∑ j : Fin n, e j).factorial : ℕ) : ℝ)) *
              (Real.log Z) ^ (n + ∑ j : Fin n, e j))| ≤
        (|coeff e| * (latticeMonomialErrConst ω_max n e 0 * A_scale ^ (∑ j : Fin n, e j))) *
          (1 + Real.log Z) ^ (n - 1) := by
      intro e _
      let E : ℕ := ∑ j : Fin n, e j
      rw [← mul_sub, abs_mul, abs_div,
        abs_of_nonneg (pow_nonneg hlogR_pos.le E)]
      have hm := simplex_lattice_monomial_collar_approx hW hω n e 0 hZ
      simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero] at hm
      have hratio_le : (1 + Real.log Z) / Real.log R ≤ A_scale := by
        dsimp [A_scale]
        rw [hlogZ, add_div]
        have h1 : 1 / Real.log R ≤ 1 := div_le_one_of_le₀ hlogR1 hlogR_pos.le
        have h2 : scale * Real.log R / Real.log R = scale :=
          mul_div_cancel_right₀ scale hlogR_pos.ne'
        linarith
      have hexp_split : (n + E) - 1 = (n - 1) + E := by omega
      have hpow_div : (1 + Real.log Z) ^ ((n + E) - 1) / (Real.log R) ^ E ≤
          A_scale ^ E * (1 + Real.log Z) ^ (n - 1) := by
        have hrew : (1 + Real.log Z) ^ ((n + E) - 1) / (Real.log R) ^ E =
            ((1 + Real.log Z) ^ E / (Real.log R) ^ E) * (1 + Real.log Z) ^ (n - 1) := by
          rw [hexp_split, pow_add]; ring
        rw [hrew, ← div_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg hL_pos.le hlogR_pos.le) hratio_le E)
          (pow_nonneg hL_pos.le _)
      calc (|coeff e| / (Real.log R) ^ E) *
            |(∑ r ∈ decoupledSimplex n W Z,
                ∏ j : Fin n, (Real.log (r j : ℝ)) ^ (e j) / ((r j).totient : ℝ)) -
              ((W.totient : ℝ) / (W : ℝ)) ^ n *
                (((∏ j : Fin n, (e j).factorial : ℕ) : ℝ) / (((n + E).factorial : ℕ) : ℝ)) *
                (Real.log Z) ^ (n + E)|
          ≤ (|coeff e| / (Real.log R) ^ E) *
              (latticeMonomialErrConst ω_max n e 0 * (1 + Real.log Z) ^ ((n + E) - 1)) :=
            mul_le_mul_of_nonneg_left hm (div_nonneg (abs_nonneg _) (pow_nonneg hlogR_pos.le E))
        _ = |coeff e| * latticeMonomialErrConst ω_max n e 0 *
              ((1 + Real.log Z) ^ ((n + E) - 1) / (Real.log R) ^ E) := by ring
        _ ≤ |coeff e| * latticeMonomialErrConst ω_max n e 0 *
              (A_scale ^ E * (1 + Real.log Z) ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left hpow_div
              (mul_nonneg (abs_nonneg _) (latticeMonomialErrConst_nonneg ω_max n e 0))
        _ = (|coeff e| * (latticeMonomialErrConst ω_max n e 0 * A_scale ^ E)) *
              (1 + Real.log Z) ^ (n - 1) := by ring
    calc (∑ e ∈ S,
            |(coeff e / (Real.log R) ^ (∑ j : Fin n, e j)) *
                (∑ r ∈ decoupledSimplex n W Z,
                  ∏ j : Fin n, (Real.log (r j : ℝ)) ^ (e j) / ((r j).totient : ℝ)) -
              (coeff e / (Real.log R) ^ (∑ j : Fin n, e j)) *
                (((W.totient : ℝ) / (W : ℝ)) ^ n *
                  (((∏ j : Fin n, (e j).factorial : ℕ) : ℝ) /
                    (((n + ∑ j : Fin n, e j).factorial : ℕ) : ℝ)) *
                  (Real.log Z) ^ (n + ∑ j : Fin n, e j))|)
        ≤ ∑ e ∈ S,
            (|coeff e| * (latticeMonomialErrConst ω_max n e 0 * A_scale ^ (∑ j : Fin n, e j))) *
              (1 + Real.log Z) ^ (n - 1) := Finset.sum_le_sum hper_e
      _ = (∑ e ∈ S, |coeff e| *
            (latticeMonomialErrConst ω_max n e 0 * A_scale ^ (∑ j : Fin n, e j))) *
            (1 + Real.log Z) ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + ∑ e ∈ S, |coeff e| *
            (latticeMonomialErrConst ω_max n e 0 * A_scale ^ (∑ j : Fin n, e j))) *
            (1 + Real.log Z) ^ (n - 1) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL_pos.le _)

/-- **Squared Marginal-Fiber Lattice Asymptotic on `dilatedSimplex k (1 - eps)`**:
For `k ≥ 1`, `m : Fin (k + 1)`, `0 ≤ eps < 1`, `ω_max : ℕ`, and `F : (Fin (k + 1) → ℝ) → ℝ`
with `IsCoordPolynomial (k + 1) F`, there exists `C_J > 0` (independent of `W`, `R`, `Z_base`,
`Z_top`) such that for all `W ≥ 1` with `W.primeFactors.card ≤ ω_max`, `1 ≤ log R`,
`1 ≤ Z_base ≤ Z_top` with `log Z_base = (1 - eps) * log R` and `log Z_top = (1 + eps) * log R`,
$$\left|\sum_{r' \in \mathrm{decoupledSimplex}\, k\, W\, Z_{\mathrm{base}}}
    \left(\prod_{j : \mathrm{Fin}\,k} \frac{1}{\varphi(r'_j)}\right)
    \left(\sum_{r_m \in \mathrm{sqFreeCoprimeIcc}\, W\, \lfloor Z_{\mathrm{top}} / \prod r'_j \rfloor_+}
      \frac{F(\log(m.\mathrm{insertNth}\, r_m\, r') / \log R)}{\varphi(r_m)}\right)^2\right.$$
$$\left. - \left(\frac{\varphi(W)}{W} \log R\right)^{k + 2}
    \mathrm{truncatedMarginalEnergy}\, \varepsilon\, m\, F\right|
  \le C_J \cdot (1 + \log R)^{k + 1}.$$ -/
theorem simplex_lattice_marginalFiber_sq_approx {k : ℕ} (hk : 1 ≤ k) (ω_max : ℕ)
    (m : Fin (k + 1)) {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : IsCoordPolynomial (k + 1) F) :
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {W : ℕ} {R Z_base Z_top : ℝ}, 1 ≤ W → W.primeFactors.card ≤ ω_max →
        1 ≤ Real.log R → 1 ≤ Z_base → Z_base ≤ Z_top →
        Real.log Z_base = (1 - eps) * Real.log R →
        Real.log Z_top = (1 + eps) * Real.log R →
        |(∑ r' ∈ decoupledSimplex k W Z_base,
            (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
                  (rₘ.totient : ℝ)) ^ 2) -
          (((W.totient : ℝ) / (W : ℝ)) * Real.log R) ^ (k + 2) *
            truncatedMarginalEnergy eps m F| ≤
          C_J * (1 + Real.log R) ^ (k + 1) := by
  rcases hF.exists_monomial_sum with ⟨S, coeff, hF_eq⟩
  let G : (Fin k → ℝ) → ℝ := marginalFiberIntegral (1 + eps) m F
  have hG_poly : IsCoordPolynomial k G := hF.marginalFiberIntegral (1 + eps) m
  have hG2_poly : IsCoordPolynomial k (fun s => (G s) ^ 2) := hG_poly.pow 2
  have h1_sub_eps : 0 < 1 - eps := by linarith
  rcases simplex_lattice_coordPoly_approx hk ω_max h1_sub_eps hG2_poly with ⟨C_G2, hCG2_pos, hG2_app⟩
  rcases hG_poly.exists_sup_bound_on_box (B := 1) le_rfl with ⟨M_G, hMG_pos, hMG_bound⟩
  let C_fib : ℝ := 1 + ∑ e ∈ S, |coeff e| *
    (totientLogErrConst ω_max (e m) * (2 + eps) ^ (e m))
  have hCfib_pos : 0 < C_fib := by
    dsimp [C_fib]
    have hnn : 0 ≤ ∑ e ∈ S, |coeff e| *
        (totientLogErrConst ω_max (e m) * (2 + eps) ^ (e m)) :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (abs_nonneg _)
        (mul_nonneg (totientLogErrConst_pos ω_max (e m)).le (pow_nonneg (by linarith) _)))
    linarith
  let K₀ : ℝ := 1 + totientLogErrConst ω_max 0
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; linarith [totientLogErrConst_pos ω_max 0]
  let C_sq : ℝ := C_fib * (2 * M_G + C_fib) * K₀ ^ k
  have hCsq_pos : 0 < C_sq := by dsimp [C_sq]; positivity
  refine ⟨C_sq + C_G2 * 2 ^ (k + 1), by positivity, ?_⟩
  intro W R Z_base Z_top hW hω hlogR1 hZb1 hZb_le_Zt hlogZb hlogZt
  have hlogR_pos : 0 < Real.log R := by linarith
  have hZb0 : 0 ≤ Z_base := by linarith
  have hZt0 : 0 ≤ Z_top := by linarith
  let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
  let L : ℝ := 1 + Real.log R
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]
    rw [div_le_one (by exact_mod_cast hW)]
    exact_mod_cast Nat.totient_le W
  have hfib_pt : ∀ r' ∈ decoupledSimplex k W Z_base,
      |(∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
          F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
            (rₘ.totient : ℝ)) -
        (ρ * Real.log R) * G (fun j => Real.log (r' j : ℝ) / Real.log R)| ≤ C_fib := by
    intro r' hr'
    rw [mem_decoupledSimplex hZb0] at hr'
    let P_r' : ℝ := ((∏ j : Fin k, r' j : ℕ) : ℝ)
    have hP_ge1 : 1 ≤ P_r' := by
      dsimp [P_r']
      exact_mod_cast Finset.one_le_prod (fun j _ => (hr'.1 j).1)
    have hP_pos : 0 < P_r' := by linarith
    have hP_le_Zt : P_r' ≤ Z_top := le_trans hr'.2 hZb_le_Zt
    let Z_r : ℝ := Z_top / P_r'
    have hZr1 : 1 ≤ Z_r := (one_le_div hP_pos).mpr hP_le_Zt
    have hZr_le_Zt : Z_r ≤ Z_top := div_le_self hZt0 hP_ge1
    let s : Fin k → ℝ := fun j => Real.log (r' j : ℝ) / Real.log R
    have hs_box : ∀ j : Fin k, 0 ≤ s j ∧ s j ≤ 1 := by
      intro j
      have hrj1 : (1 : ℝ) ≤ (r' j : ℝ) := by exact_mod_cast (hr'.1 j).1
      have hrj_le : (r' j : ℝ) ≤ P_r' := by
        dsimp [P_r']
        exact_mod_cast prod_ge_coord_of_pos (fun i => (hr'.1 i).1) j
      have hlog_nn : 0 ≤ Real.log (r' j : ℝ) := Real.log_nonneg hrj1
      have hlog_le : Real.log (r' j : ℝ) ≤ Real.log R := by
        calc Real.log (r' j : ℝ)
            ≤ Real.log Z_base := Real.log_le_log (by linarith) (le_trans hrj_le hr'.2)
          _ = (1 - eps) * Real.log R := hlogZb
          _ ≤ 1 * Real.log R := mul_le_mul_of_nonneg_right (by linarith) hlogR_pos.le
          _ = Real.log R := one_mul _
      exact ⟨div_nonneg hlog_nn hlogR_pos.le, div_le_one_of_le₀ hlog_le hlogR_pos.le⟩
    have hlogZr : Real.log Z_r = Real.log R * ((1 + eps) - ∑ j : Fin k, s j) := by
      have hlogP : Real.log P_r' = ∑ j : Fin k, Real.log (r' j : ℝ) := by
        dsimp [P_r']
        rw [Nat.cast_prod]
        exact Real.log_prod (fun j _ => by
          exact_mod_cast (Nat.pos_of_ne_zero (by have := (hr'.1 j).1; omega)).ne')
      dsimp [Z_r, s]
      rw [Real.log_div (by linarith) hP_pos.ne', hlogZt, hlogP, ← Finset.sum_div]
      field_simp [hlogR_pos.ne']
    have hdisc_fib :
        (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_r⌋₊,
          F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
            (rₘ.totient : ℝ)) =
        ∑ e ∈ S,
          (coeff e * (∏ j : Fin k, (s j) ^ (e (m.succAbove j))) / (Real.log R) ^ (e m)) *
            ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_r⌋₊,
              (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ) := by
      have hper : ∀ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_r⌋₊,
          F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
            (rₘ.totient : ℝ) =
          ∑ e ∈ S,
            (coeff e * (∏ j : Fin k, (s j) ^ (e (m.succAbove j))) / (Real.log R) ^ (e m)) *
              ((Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ)) := by
        intro rₘ _
        rw [hF_eq, Finset.sum_div]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Fin.prod_univ_succAbove _ m]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        change (coeff e * ((Real.log (rₘ : ℝ) / Real.log R) ^ (e m) *
            ∏ j : Fin k, (s j) ^ (e (m.succAbove j)))) / (rₘ.totient : ℝ) = _
        rw [div_pow]
        ring
      rw [Finset.sum_congr rfl hper, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => (Finset.mul_sum _ _ _).symm)
    have hint_fib :
        (ρ * Real.log R) * G s =
        ∑ e ∈ S,
          (coeff e * (∏ j : Fin k, (s j) ^ (e (m.succAbove j))) / (Real.log R) ^ (e m)) *
            (ρ * ((Real.log Z_r) ^ (e m + 1) / ((e m : ℝ) + 1))) := by
      dsimp [G]
      unfold TruthMines.TwinPrimeActiveTubeBounds.marginalFiberIntegral
      simp_rw [hF_eq]
      have hint_e : ∀ e ∈ S, IntervalIntegrable
          (fun u : ℝ => coeff e * ∏ l : Fin (k + 1), (m.insertNth u s l) ^ (e l))
          volume 0 ((1 + eps) - ∑ j : Fin k, s j) := by
        intro e _
        have hcont : Continuous (fun u : ℝ =>
            coeff e * ∏ l : Fin (k + 1), (m.insertNth u s l) ^ (e l)) := by
          refine continuous_const.mul (continuous_finsetProd _ (fun l _ => ?_))
          refine m.succAboveCases ?_ ?_ l
          · simpa using continuous_pow (e m)
          · intro j; simpa using continuous_const
        exact hcont.intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_e, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [intervalIntegral.integral_const_mul]
      change (ρ * Real.log R) * (coeff e *
          TruthMines.TwinPrimeActiveTubeBounds.marginalFiberIntegral (1 + eps) m
            (fun t => ∏ l : Fin (k + 1), (t l) ^ (e l)) s) = _
      rw [marginalFiberIntegral_monomial, hlogZr, mul_pow, pow_succ (Real.log R)]
      have hpow_ne : (Real.log R) ^ (e m) ≠ 0 := pow_ne_zero _ hlogR_pos.ne'
      field_simp [hpow_ne]
    change |(∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_r⌋₊, _) - (ρ * Real.log R) * G s| ≤ C_fib
    rw [hdisc_fib, hint_fib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le :
        (∑ e ∈ S,
          |(coeff e * (∏ j : Fin k, (s j) ^ (e (m.succAbove j))) / (Real.log R) ^ (e m)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_r⌋₊, (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ)) -
            (coeff e * (∏ j : Fin k, (s j) ^ (e (m.succAbove j))) / (Real.log R) ^ (e m)) *
              (ρ * ((Real.log Z_r) ^ (e m + 1) / ((e m : ℝ) + 1)))|) ≤
        ∑ e ∈ S, |coeff e| * (totientLogErrConst ω_max (e m) * (2 + eps) ^ (e m)) := by
      refine Finset.sum_le_sum (fun e _ => ?_)
      rw [← mul_sub, abs_mul, abs_div, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg (fun j _ => pow_nonneg (hs_box j).1 _)),
        abs_of_nonneg (pow_nonneg hlogR_pos.le _)]
      have hprod_le1 : (∏ j : Fin k, (s j) ^ (e (m.succAbove j))) ≤ 1 :=
        finset_prod_le_one (fun j _ => pow_nonneg (hs_box j).1 _)
          (fun j _ => pow_le_one₀ (hs_box j).1 (hs_box j).2)
      have happ := sum_totient_inv_log_pow_approx hW hω (e m) hZr1
      have hLZr_div : (1 + Real.log Z_r) / Real.log R ≤ 2 + eps := by
        have hlZr_le : Real.log Z_r ≤ (1 + eps) * Real.log R := by
          rw [← hlogZt]; exact Real.log_le_log (by linarith) hZr_le_Zt
        rw [add_div]
        have h1 : 1 / Real.log R ≤ 1 := div_le_one_of_le₀ hlogR1 hlogR_pos.le
        have h2 : Real.log Z_r / Real.log R ≤ 1 + eps :=
          (div_le_iff₀ hlogR_pos).mpr hlZr_le
        linarith
      have hpow_div : (1 + Real.log Z_r) ^ (e m) / (Real.log R) ^ (e m) ≤ (2 + eps) ^ (e m) := by
        rw [← div_pow]
        exact pow_le_pow_left₀
          (div_nonneg (by have := Real.log_nonneg hZr1; linarith) hlogR_pos.le)
          hLZr_div (e m)
      calc ((|coeff e| * ∏ j : Fin k, (s j) ^ (e (m.succAbove j))) / (Real.log R) ^ (e m)) *
            |(∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_r⌋₊, (Real.log (rₘ : ℝ)) ^ (e m) / (rₘ.totient : ℝ)) -
              ρ * ((Real.log Z_r) ^ (e m + 1) / ((e m : ℝ) + 1))|
          ≤ ((|coeff e| * 1) / (Real.log R) ^ (e m)) *
              (totientLogErrConst ω_max (e m) * (1 + Real.log Z_r) ^ (e m)) := by
            refine mul_le_mul
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hprod_le1 (abs_nonneg _))
                (pow_nonneg hlogR_pos.le _))
              happ (abs_nonneg _)
              (div_nonneg (mul_nonneg (abs_nonneg _) zero_le_one) (pow_nonneg hlogR_pos.le _))
        _ = |coeff e| * totientLogErrConst ω_max (e m) *
              ((1 + Real.log Z_r) ^ (e m) / (Real.log R) ^ (e m)) := by ring
        _ ≤ |coeff e| * totientLogErrConst ω_max (e m) * (2 + eps) ^ (e m) :=
            mul_le_mul_of_nonneg_left hpow_div
              (mul_nonneg (abs_nonneg _) (totientLogErrConst_pos ω_max (e m)).le)
        _ = |coeff e| * (totientLogErrConst ω_max (e m) * (2 + eps) ^ (e m)) := by ring
    dsimp [C_fib]
    linarith
  have hstep1 :
      |(∑ r' ∈ decoupledSimplex k W Z_base,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
                (rₘ.totient : ℝ)) ^ 2) -
        (∑ r' ∈ decoupledSimplex k W Z_base,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            ((ρ * Real.log R) * G (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2)| ≤
      C_sq * L ^ (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_r' : ∀ r' ∈ decoupledSimplex k W Z_base,
        |(∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
              F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
                (rₘ.totient : ℝ)) ^ 2 -
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            ((ρ * Real.log R) * G (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2| ≤
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (C_fib * (2 * M_G + C_fib) * L) := by
      intro r' hr'
      have hw_nn : 0 ≤ ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ) :=
        Finset.prod_nonneg (fun _ _ => by positivity)
      rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      let A_val := ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
        F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
          (rₘ.totient : ℝ)
      let B_val := (ρ * Real.log R) * G (fun j => Real.log (r' j : ℝ) / Real.log R)
      have hdiff : |A_val - B_val| ≤ C_fib := hfib_pt r' hr'
      have hs_box : ∀ j : Fin k,
          0 ≤ Real.log (r' j : ℝ) / Real.log R ∧ Real.log (r' j : ℝ) / Real.log R ≤ 1 := by
        rw [mem_decoupledSimplex hZb0] at hr'
        intro j
        have hrj1 : (1 : ℝ) ≤ (r' j : ℝ) := by exact_mod_cast (hr'.1 j).1
        have hrj_le : (r' j : ℝ) ≤ Z_base :=
          le_trans (by exact_mod_cast prod_ge_coord_of_pos (fun i => (hr'.1 i).1) j) hr'.2
        have hlog_le : Real.log (r' j : ℝ) ≤ Real.log R := by
          calc Real.log (r' j : ℝ)
              ≤ Real.log Z_base := Real.log_le_log (by linarith) hrj_le
            _ = (1 - eps) * Real.log R := hlogZb
            _ ≤ 1 * Real.log R := mul_le_mul_of_nonneg_right (by linarith) hlogR_pos.le
            _ = Real.log R := one_mul _
        exact ⟨div_nonneg (Real.log_nonneg hrj1) hlogR_pos.le,
          div_le_one_of_le₀ hlog_le hlogR_pos.le⟩
      have hB_le : |B_val| ≤ M_G * L := by
        dsimp [B_val]
        rw [abs_mul, abs_of_nonneg (mul_nonneg hρ_nn hlogR_pos.le)]
        have h1 : ρ * Real.log R ≤ L := by
          calc ρ * Real.log R ≤ 1 * Real.log R := mul_le_mul_of_nonneg_right hρ_le1 hlogR_pos.le
            _ ≤ L := by dsimp [L]; linarith
        calc (ρ * Real.log R) * |G (fun j => Real.log (r' j : ℝ) / Real.log R)|
            ≤ L * M_G := mul_le_mul h1 (hMG_bound _ hs_box) (abs_nonneg _) hL_pos.le
          _ = M_G * L := mul_comm _ _
      have hsq_id : A_val ^ 2 - B_val ^ 2 = (A_val - B_val) * ((A_val - B_val) + 2 * B_val) := by
        ring
      change |A_val ^ 2 - B_val ^ 2| ≤ C_fib * (2 * M_G + C_fib) * L
      rw [hsq_id, abs_mul]
      have hsum2 : |(A_val - B_val) + 2 * B_val| ≤ (2 * M_G + C_fib) * L := by
        calc |(A_val - B_val) + 2 * B_val|
            ≤ |A_val - B_val| + |2 * B_val| := abs_add_le _ _
          _ = |A_val - B_val| + 2 * |B_val| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ C_fib * 1 + 2 * (M_G * L) := by linarith
          _ ≤ C_fib * L + 2 * (M_G * L) :=
              add_le_add (mul_le_mul_of_nonneg_left hL1 hCfib_pos.le) (le_refl _)
          _ = (2 * M_G + C_fib) * L := by ring
      calc |A_val - B_val| * |(A_val - B_val) + 2 * B_val|
          ≤ C_fib * ((2 * M_G + C_fib) * L) :=
            mul_le_mul hdiff hsum2 (abs_nonneg _) hCfib_pos.le
        _ = C_fib * (2 * M_G + C_fib) * L := by ring
    have hsum_weights :
        (∑ r' ∈ decoupledSimplex k W Z_base,
          ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) ≤ (K₀ * L) ^ k := by
      have h1d : (∑ b ∈ sqFreeCoprimeIcc W ⌊Z_base⌋₊, (1 : ℝ) / (b.totient : ℝ)) ≤ K₀ * L := by
        have happ := sum_totient_inv_log_pow_approx hW hω 0 hZb1
        simp only [pow_zero, zero_add, pow_one, Nat.cast_zero, div_one, mul_one] at happ
        have hlogZb_le : Real.log Z_base ≤ Real.log R := by
          rw [hlogZb]
          calc (1 - eps) * Real.log R ≤ 1 * Real.log R :=
                mul_le_mul_of_nonneg_right (by linarith) hlogR_pos.le
            _ = Real.log R := one_mul _
        have hup : (∑ b ∈ sqFreeCoprimeIcc W ⌊Z_base⌋₊, (1 : ℝ) / (b.totient : ℝ)) ≤
            ρ * Real.log Z_base + totientLogErrConst ω_max 0 := by
          dsimp [sqFreeCoprimeIcc, ρ]
          linarith [(abs_le.mp happ).2]
        have h1 : ρ * Real.log Z_base ≤ Real.log R := by
          calc ρ * Real.log Z_base
              ≤ 1 * Real.log Z_base :=
                mul_le_mul_of_nonneg_right hρ_le1 (Real.log_nonneg hZb1)
            _ = Real.log Z_base := one_mul _
            _ ≤ Real.log R := hlogZb_le
        have h2 : Real.log R + totientLogErrConst ω_max 0 ≤ K₀ * L := by
          dsimp [K₀, L]
          have hc_nn : 0 ≤ totientLogErrConst ω_max 0 := (totientLogErrConst_pos ω_max 0).le
          nlinarith
        linarith
      calc (∑ r' ∈ decoupledSimplex k W Z_base,
              ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
          ≤ ∑ r' ∈ Fintype.piFinset (fun _ : Fin k => sqFreeCoprimeIcc W ⌊Z_base⌋₊),
              ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
              Finset.prod_nonneg (fun _ _ => by positivity))
            intro r' hr'
            exact (Finset.mem_filter.mp hr').1
        _ = (∑ b ∈ sqFreeCoprimeIcc W ⌊Z_base⌋₊, (1 : ℝ) / (b.totient : ℝ)) ^ k := by
            rw [← Finset.prod_univ_sum (fun _ : Fin k => sqFreeCoprimeIcc W ⌊Z_base⌋₊)
              (fun _ b => (1 : ℝ) / (b.totient : ℝ))]
            simp [Finset.prod_const, Finset.card_univ]
        _ ≤ (K₀ * L) ^ k :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) h1d k
    calc (∑ r' ∈ decoupledSimplex k W Z_base,
            |(∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  F (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R) /
                    (rₘ.totient : ℝ)) ^ 2 -
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                ((ρ * Real.log R) * G (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2|)
        ≤ (∑ r' ∈ decoupledSimplex k W Z_base,
            ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (C_fib * (2 * M_G + C_fib) * L) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum hper_r'
      _ ≤ (K₀ * L) ^ k * (C_fib * (2 * M_G + C_fib) * L) :=
          mul_le_mul_of_nonneg_right hsum_weights
            (mul_nonneg (mul_nonneg hCfib_pos.le (by positivity)) hL_pos.le)
      _ = C_sq * L ^ (k + 1) := by
          dsimp [C_sq]
          rw [mul_pow, pow_succ]
          ring
  have hstep2 :
      |(∑ r' ∈ decoupledSimplex k W Z_base,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            ((ρ * Real.log R) * G (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2) -
        (ρ * Real.log R) ^ (k + 2) * truncatedMarginalEnergy eps m F| ≤
      (C_G2 * 2 ^ (k + 1)) * L ^ (k + 1) := by
    have hfactor :
        (∑ r' ∈ decoupledSimplex k W Z_base,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            ((ρ * Real.log R) * G (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2) =
        (ρ * Real.log R) ^ 2 *
          ∑ r' ∈ decoupledSimplex k W Z_base,
            (G (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2 /
              ∏ j : Fin k, ((r' j).totient : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r' _ => ?_)
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      ring
    have hpow_k2 : (ρ * Real.log R) ^ (k + 2) * truncatedMarginalEnergy eps m F =
        (ρ * Real.log R) ^ 2 *
          ((ρ * Real.log R) ^ k * ∫ s in dilatedSimplex k (1 - eps), (G s) ^ 2) := by
      unfold truncatedMarginalEnergy
      dsimp [G]
      rw [pow_add, mul_comm ((ρ * Real.log R) ^ k), mul_assoc]
    rw [hfactor, hpow_k2, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have houter := hG2_app hW hω hlogR1 hZb1 hlogZb
    have hρlog_le : (ρ * Real.log R) ^ 2 ≤ L ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg hρ_nn hlogR_pos.le) ?_ 2
      calc ρ * Real.log R ≤ 1 * Real.log R := mul_le_mul_of_nonneg_right hρ_le1 hlogR_pos.le
        _ ≤ L := by dsimp [L]; linarith
    have hLZb_le : (1 + Real.log Z_base) ^ (k - 1) ≤ L ^ (k - 1) := by
      refine pow_le_pow_left₀ (by have := Real.log_nonneg hZb1; linarith) ?_ _
      rw [hlogZb]
      dsimp [L]
      have : (1 - eps) * Real.log R ≤ 1 * Real.log R :=
        mul_le_mul_of_nonneg_right (by linarith) hlogR_pos.le
      linarith
    have h2_ge1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    calc (ρ * Real.log R) ^ 2 *
          |(∑ r' ∈ decoupledSimplex k W Z_base,
              (G (fun j => Real.log (r' j : ℝ) / Real.log R)) ^ 2 /
                ∏ j : Fin k, ((r' j).totient : ℝ)) -
            (ρ * Real.log R) ^ k * ∫ s in dilatedSimplex k (1 - eps), (G s) ^ 2|
        ≤ L ^ 2 * (C_G2 * (1 + Real.log Z_base) ^ (k - 1)) :=
          mul_le_mul hρlog_le houter (abs_nonneg _) (pow_nonneg hL_pos.le 2)
      _ ≤ L ^ 2 * (C_G2 * L ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLZb_le hCG2_pos.le) (pow_nonneg hL_pos.le 2)
      _ = C_G2 * L ^ ((k - 1) + 2) := by rw [pow_add]; ring
      _ = C_G2 * L ^ (k + 1) := by
          have hk_eq : (k - 1) + 2 = k + 1 := by omega
          rw [hk_eq]
      _ ≤ (C_G2 * 2 ^ (k + 1)) * L ^ (k + 1) := by
          have : C_G2 * 1 ≤ C_G2 * 2 ^ (k + 1) :=
            mul_le_mul_of_nonneg_left h2_ge1 hCG2_pos.le
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL_pos.le _)
  have htri : ∀ (x y z : ℝ), |x - z| ≤ |x - y| + |y - z| := fun x y z => by
    have : x - z = (x - y) + (y - z) := by ring
    rw [this]; exact abs_add_le _ _
  refine (htri _ _ _).trans ((add_le_add hstep1 hstep2).trans_eq ?_)
  dsimp [L]
  ring

/-! ## Section 4: `O(1 / w₀)` Prime-Tail and Pairwise-Coprimality Decoupling Bounds -/

/-- Elementary inequality `exp x - 1 ≤ 2 * x` for `0 ≤ x ≤ 1 / 2`. -/
lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x
        ≤ (Real.exp x)⁻¹ * Real.exp x := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
  nlinarith

/-- Telescoping prime-tail bound `∑_{w₀ < p ≤ N, p prime} 1 / φ(p)^2 ≤ 2 / w₀` for `w₀ ≥ 2`. -/
lemma sum_primes_gt_inv_totient_sq_le {w₀ : ℕ} (hw₀ : 2 ≤ w₀) (N : ℕ) :
    (∑ p ∈ (Finset.Icc (w₀ + 1) N).filter Nat.Prime,
      (1 : ℝ) / ((p.totient : ℝ) ^ 2)) ≤ 2 / (w₀ : ℝ) := by
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := by positivity
  have hw₀1_pos : (0 : ℝ) < ((w₀ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ w₀ - 1 := by omega
    exact_mod_cast this
  have hinj_shift : (∑ p ∈ (Finset.Icc (w₀ + 1) N).filter Nat.Prime,
      (1 : ℝ) / ((p.totient : ℝ) ^ 2)) ≤
      ∑ j ∈ Finset.range N,
        (1 : ℝ) / (((j + w₀ : ℕ) : ℝ) ^ 2) := by
    have hterm_eq : ∀ p ∈ (Finset.Icc (w₀ + 1) N).filter Nat.Prime,
        (1 : ℝ) / ((p.totient : ℝ) ^ 2) =
          (1 : ℝ) / ((((p - (w₀ + 1)) + w₀ : ℕ) : ℝ) ^ 2) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_pr⟩
      have hp_ge : w₀ + 1 ≤ p := (Finset.mem_Icc.mp hp_icc).1
      rw [Nat.totient_prime hp_pr]
      have hsub : p - 1 = (p - (w₀ + 1)) + w₀ := by omega
      rw [hsub]
    rw [Finset.sum_congr rfl hterm_eq]
    have hinj : Set.InjOn (fun p : ℕ => p - (w₀ + 1))
        ↑((Finset.Icc (w₀ + 1) N).filter Nat.Prime) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha1 : w₀ + 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
      have hb1 : w₀ + 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
      omega
    rw [← Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (((j + w₀ : ℕ) : ℝ) ^ 2)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    have hp_icc := (Finset.mem_filter.mp hp).1
    rcases Finset.mem_Icc.mp hp_icc with ⟨hp1, hp2⟩
    exact Finset.mem_range.mpr (by omega)
  have htele : (∑ j ∈ Finset.range N, (1 : ℝ) / (((j + w₀ : ℕ) : ℝ) ^ 2)) ≤
      (1 : ℝ) / (((w₀ - 1 : ℕ) : ℝ)) := by
    have hstep_sum :
        (∑ j ∈ Finset.range N, (1 : ℝ) / (((j + w₀ : ℕ) : ℝ) ^ 2)) ≤
          (1 : ℝ) / (((0 + (w₀ - 1) : ℕ) : ℝ)) -
            (1 : ℝ) / (((N + (w₀ - 1) : ℕ) : ℝ)) := by
      rw [← Finset.sum_range_sub'
        (fun j : ℕ => (1 : ℝ) / (((j + (w₀ - 1) : ℕ) : ℝ))) N]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have ha : (0 : ℝ) < (((j + (w₀ - 1) : ℕ) : ℝ)) := by
        have : 1 ≤ j + (w₀ - 1) := by omega
        exact_mod_cast this
      have hb : (0 : ℝ) < (((j + w₀ : ℕ) : ℝ)) := by
        have : 1 ≤ j + w₀ := by omega
        exact_mod_cast this
      have hsucc_eq : j + 1 + (w₀ - 1) = j + w₀ := by omega
      rw [hsucc_eq]
      have hdiff : (1 : ℝ) / (((j + (w₀ - 1) : ℕ) : ℝ)) - (1 : ℝ) / (((j + w₀ : ℕ) : ℝ)) =
          (1 : ℝ) / ((((j + (w₀ - 1) : ℕ) : ℝ)) * (((j + w₀ : ℕ) : ℝ))) := by
        have h1 : (((j + w₀ : ℕ) : ℝ)) - (((j + (w₀ - 1) : ℕ) : ℝ)) = 1 := by
          have : j + w₀ = (j + (w₀ - 1)) + 1 := by omega
          rw [this]; push_cast; ring
        field_simp [ha.ne', hb.ne']
        linarith
      rw [hdiff]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos ha hb) ?_
      have hle : (((j + (w₀ - 1) : ℕ) : ℝ)) ≤ (((j + w₀ : ℕ) : ℝ)) := by
        exact_mod_cast (by omega : j + (w₀ - 1) ≤ j + w₀)
      nlinarith
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / (((N + (w₀ - 1) : ℕ) : ℝ)) := by positivity
    simp only [zero_add] at hstep_sum
    linarith
  have htwo : (1 : ℝ) / (((w₀ - 1 : ℕ) : ℝ)) ≤ 2 / (w₀ : ℝ) := by
    rw [div_le_div_iff₀ hw₀1_pos hw₀_pos, Nat.cast_sub (by omega : 1 ≤ w₀), Nat.cast_one]
    have : (2 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀
    linarith
  exact hinj_shift.trans (htele.trans htwo)

/-- Finite squarefree Euler-product bound: if every prime `p ≤ w₀` divides `W` (`w₀ ≥ 2`), then
`∑_{a ∈ sqFreeCoprimeIcc W N} 1 / φ(a)^2 ≤ exp (2 / w₀)`. -/
lemma sum_sqFreeCoprimeIcc_inv_totient_sq_le_exp {W w₀ : ℕ} (hw₀ : 2 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ a ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / ((a.totient : ℝ) ^ 2)) ≤
      Real.exp (2 / (w₀ : ℝ)) := by
  classical
  let P : Finset ℕ := (Finset.Icc (w₀ + 1) N).filter Nat.Prime
  have hsub_powerset :
      (∑ a ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / ((a.totient : ℝ) ^ 2)) ≤
        ∑ T ∈ P.powerset, ∏ p ∈ T, ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) := by
    have hterm : ∀ a ∈ sqFreeCoprimeIcc W N,
        (1 : ℝ) / ((a.totient : ℝ) ^ 2) =
          ∏ p ∈ a.primeFactors, ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) := by
      intro a ha
      rcases mem_sqFreeCoprimeIcc.mp ha with ⟨_, _, hsq, _⟩
      have ha_eq : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
      have htot_prod : (a.totient : ℝ) = ∏ p ∈ a.primeFactors, (p.totient : ℝ) := by
        conv_lhs => rw [← ha_eq]
        suffices ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
            ((∏ p ∈ T, p).totient : ℝ) = ∏ p ∈ T, (p.totient : ℝ) from
          this a.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
        intro T hT
        induction T using Finset.cons_induction with
        | empty => simp
        | cons p S hpS ih =>
          have hp : Nat.Prime p := hT p (Finset.mem_cons_self p S)
          have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hT q (Finset.mem_cons_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
            Nat.Coprime.prod_right (fun q hq =>
              (hp.coprime_iff_not_dvd.mpr (fun hd =>
                hpS (((hS q hq).dvd_iff_eq hp.ne_one).mp hd ▸ hq))))
          rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul hcop, Nat.cast_mul, ih hS]
      rw [htot_prod, ← Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn (fun a : ℕ => a.primeFactors) ↑(sqFreeCoprimeIcc W N) := by
      intro a₁ ha₁ a₂ ha₂ hpf
      dsimp only at hpf
      have hsq1 := (mem_sqFreeCoprimeIcc.mp (Finset.mem_coe.mp ha₁)).2.2.1
      have hsq2 := (mem_sqFreeCoprimeIcc.mp (Finset.mem_coe.mp ha₂)).2.2.1
      rw [← Nat.prod_primeFactors_of_squarefree hsq1,
        ← Nat.prod_primeFactors_of_squarefree hsq2, hpf]
    rw [← Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, ((1 : ℝ) / ((p.totient : ℝ) ^ 2))) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨a, ha, rfl⟩
    rcases mem_sqFreeCoprimeIcc.mp ha with ⟨ha1, haN, _, hcopW⟩
    rw [Finset.mem_powerset]
    intro p hp
    have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_a : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp_le_N : p ≤ N := le_trans (Nat.le_of_dvd ha1 hp_dvd_a) haN
    have hp_gt : w₀ < p := by
      by_contra hle
      push Not at hle
      have hp_dvd_W : p ∣ W := hW_wheel p hp_pr hle
      exact hp_pr.not_dvd_one (hcopW.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_a hp_dvd_W)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_N⟩, hp_pr⟩
  calc (∑ a ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / ((a.totient : ℝ) ^ 2))
      ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) := hsub_powerset
    _ = ∏ p ∈ P, (1 + (1 : ℝ) / ((p.totient : ℝ) ^ 2)) :=
        (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) := by
        refine finset_prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
        linarith [Real.add_one_le_exp ((1 : ℝ) / ((p.totient : ℝ) ^ 2))]
    _ = Real.exp (∑ p ∈ P, (1 : ℝ) / ((p.totient : ℝ) ^ 2)) := (Real.exp_sum P _).symm
    _ ≤ Real.exp (2 / (w₀ : ℝ)) :=
        Real.exp_le_exp.mpr (sum_primes_gt_inv_totient_sq_le hw₀ N)

/-- **Tuple Off-Diagonal Reciprocal-Totient Square Tail Bound**:
For any finite index type `ι` (`4 * card ι ≤ w₀` and `2 ≤ w₀`) and any `W` divisible by all
primes `p ≤ w₀`, the sum of `∏_i (1 / φ(s_i)^2)` over all non-identity tuples
`s : ι → sqFreeCoprimeIcc W N` (`∃ i, s i ≠ 1`) is at most `4 * card ι / w₀`. -/
theorem sum_tuple_inv_totient_sq_ne_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W w₀ : ℕ} (hw₀2 : 2 ≤ w₀) (hw₀_card : 4 * Fintype.card ι ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (N : ℕ) :
    (∑ s ∈ (Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N)).filter
        (fun s => ∃ i : ι, s i ≠ 1),
      ∏ i : ι, ((1 : ℝ) / (((s i).totient : ℝ) ^ 2))) ≤
      (4 * (Fintype.card ι : ℝ)) / (w₀ : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have hemp : sqFreeCoprimeIcc W 0 = ∅ := by
      ext r; simp only [mem_sqFreeCoprimeIcc, Finset.notMem_empty, iff_false]; omega
    rcases isEmpty_or_nonempty ι with h_emp | h_nonemp
    · have hf : ((Fintype.piFinset (fun _ : ι => (∅ : Finset ℕ))).filter
          (fun s : ι → ℕ => ∃ i : ι, s i ≠ 1)) = ∅ := by
        ext s; simp [IsEmpty.exists_iff]
      rw [hemp, hf, Finset.sum_empty]
      positivity
    · have hpi_emp : Fintype.piFinset (fun _ : ι => (∅ : Finset ℕ)) = ∅ := by
        ext s; simp
      rw [hemp, hpi_emp, Finset.filter_empty, Finset.sum_empty]
      positivity
  · let s₁ : ι → ℕ := fun _ => 1
    have hs₁_mem : s₁ ∈ Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N) :=
      Fintype.mem_piFinset.mpr (fun _ => one_mem_sqFreeCoprimeIcc hN1)
    have hfilter_eq :
        (Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N)).filter
          (fun s => ∃ i : ι, s i ≠ 1) =
        (Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N)).erase s₁ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hmem, i, hne⟩
        exact ⟨fun heq => hne (congrFun heq i), hmem⟩
      · rintro ⟨hne, hmem⟩
        refine ⟨hmem, ?_⟩
        by_contra hall
        push Not at hall
        exact hne (funext hall)
    rw [hfilter_eq]
    have hadd := Finset.add_sum_erase
      (Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N))
      (fun s : ι → ℕ => ∏ i : ι, ((1 : ℝ) / (((s i).totient : ℝ) ^ 2))) hs₁_mem
    have hs₁_val : (∏ i : ι, ((1 : ℝ) / (((s₁ i).totient : ℝ) ^ 2))) = 1 := by
      simp [s₁]
    rw [hs₁_val] at hadd
    have htotal :
        (∑ s ∈ Fintype.piFinset (fun _ : ι => sqFreeCoprimeIcc W N),
          ∏ i : ι, ((1 : ℝ) / (((s i).totient : ℝ) ^ 2))) ≤
        Real.exp ((2 * (Fintype.card ι : ℝ)) / (w₀ : ℝ)) := by
      rw [← Finset.prod_univ_sum (fun _ : ι => sqFreeCoprimeIcc W N)
        (fun _ a => (1 : ℝ) / ((a.totient : ℝ) ^ 2))]
      simp only [Finset.prod_const, Finset.card_univ]
      calc (∑ a ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / ((a.totient : ℝ) ^ 2)) ^ Fintype.card ι
          ≤ (Real.exp (2 / (w₀ : ℝ))) ^ Fintype.card ι :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
              (sum_sqFreeCoprimeIcc_inv_totient_sq_le_exp hw₀2 hW_wheel N) _
        _ = Real.exp ((Fintype.card ι : ℝ) * (2 / (w₀ : ℝ))) :=
            (Real.exp_nat_mul (2 / (w₀ : ℝ)) (Fintype.card ι)).symm
        _ = Real.exp ((2 * (Fintype.card ι : ℝ)) / (w₀ : ℝ)) := by ring_nf
    have hx0 : 0 ≤ (2 * (Fintype.card ι : ℝ)) / (w₀ : ℝ) := by positivity
    have hx_half : (2 * (Fintype.card ι : ℝ)) / (w₀ : ℝ) ≤ 1 / 2 := by
      have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := by positivity
      rw [div_le_iff₀ hw₀_pos]
      have hcard_le : (4 : ℝ) * (Fintype.card ι : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀_card
      linarith
    have hexp_bound := exp_sub_one_le_two_mul hx0 hx_half
    have h4 : 2 * ((2 * (Fintype.card ι : ℝ)) / (w₀ : ℝ)) =
        (4 * (Fintype.card ι : ℝ)) / (w₀ : ℝ) := by ring
    linarith

/-- Prime-divisibility sub-sum bound on `sqFreeCoprimeIcc W N`:
`∑_{r ∈ sqFreeCoprimeIcc W N, p ∣ r} 1 / φ(r) ≤ (1 / φ(p)) * ∑_{q ∈ sqFreeCoprimeIcc W N} 1 / φ(q)`. -/
lemma sum_sqFreeCoprimeIcc_dvd_prime_le {W N p : ℕ} (_hp : Nat.Prime p) :
    (∑ r ∈ (sqFreeCoprimeIcc W N).filter (p ∣ ·), (1 : ℝ) / (r.totient : ℝ)) ≤
      ((1 : ℝ) / (p.totient : ℝ)) * ∑ q ∈ sqFreeCoprimeIcc W N, (1 : ℝ) / (q.totient : ℝ) := by
  have hmap_term : ∀ r ∈ (sqFreeCoprimeIcc W N).filter (p ∣ ·),
      (1 : ℝ) / (r.totient : ℝ) =
        ((1 : ℝ) / (p.totient : ℝ)) * ((1 : ℝ) / ((r / p).totient : ℝ)) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_mem, hdvd⟩
    rcases mem_sqFreeCoprimeIcc.mp hr_mem with ⟨_, _, hsq, _⟩
    have hmul : p * (r / p) = r := Nat.mul_div_cancel' hdvd
    have hcop : Nat.Coprime p (r / p) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
    have htot : r.totient = p.totient * (r / p).totient := by
      conv_lhs => rw [← hmul]
      exact Nat.totient_mul hcop
    rw [htot, Nat.cast_mul, one_div_mul_one_div]
  rw [Finset.sum_congr rfl hmap_term, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun r : ℕ => r / p) ↑((sqFreeCoprimeIcc W N).filter (p ∣ ·)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    have hd1 : p ∣ r₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
    have hd2 : p ∣ r₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
  rw [← Finset.sum_image (f := fun q : ℕ => (1 : ℝ) / (q.totient : ℝ)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
  rcases Finset.mem_filter.mp hr with ⟨hr_mem, hdvd⟩
  rcases mem_sqFreeCoprimeIcc.mp hr_mem with ⟨hr1, hrN, hsq, hcopW⟩
  have hmul : p * (r / p) = r := Nat.mul_div_cancel' hdvd
  rw [mem_sqFreeCoprimeIcc]
  have hqp1 : 1 ≤ r / p := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
  exact ⟨hqp1, le_trans (Nat.div_le_self r p) hrN,
    (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).2.2,
    (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hcopW)).2⟩

/-- **`O(1 / w₀)` Decoupled-vs-Coupled Simplex Sum Bound**:
Whenever `w₀ ≥ 2`, every prime `p ≤ w₀` divides `W`, `Z ≥ 1`, and `|g r| ≤ B` on
`decoupledSimplex n W Z`,
$$\left|\sum_{r \in \mathrm{decoupledSimplex}\, n\, W\, Z} \frac{g(r)}{\prod_j \varphi(r_j)}
  - \sum_{r \in \mathrm{coupledSimplex}\, n\, W\, Z} \frac{g(r)}{\prod_j \varphi(r_j)}\right|
  \le \frac{2 n^2}{w_0} \cdot B \cdot
    \left(\sum_{t \in \mathrm{sqFreeCoprimeIcc}\, W\, \lfloor Z \rfloor_+} \frac{1}{\varphi(t)}\right)^n.$$ -/
theorem decoupled_minus_coupled_le {n W w₀ : ℕ} (hw₀ : 2 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) {Z : ℝ} (hZ : 1 ≤ Z)
    {g : (Fin n → ℕ) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ r ∈ decoupledSimplex n W Z, |g r| ≤ B) :
    |(∑ r ∈ decoupledSimplex n W Z, g r / ∏ j : Fin n, ((r j).totient : ℝ)) -
      (∑ r ∈ coupledSimplex n W Z, g r / ∏ j : Fin n, ((r j).totient : ℝ))| ≤
      ((2 * (n : ℝ) ^ 2) / (w₀ : ℝ)) * B *
        (∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ n := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  let S_1d : ℝ := ∑ t ∈ sqFreeCoprimeIcc W ⌊Z⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hS_nn : 0 ≤ S_1d := Finset.sum_nonneg (fun _ _ => by positivity)
  have hsub_compl :
      (∑ r ∈ decoupledSimplex n W Z, g r / ∏ j : Fin n, ((r j).totient : ℝ)) -
        (∑ r ∈ coupledSimplex n W Z, g r / ∏ j : Fin n, ((r j).totient : ℝ)) =
      ∑ r ∈ (decoupledSimplex n W Z).filter
          (fun r => ¬ Pairwise (fun i j => Nat.Coprime (r i) (r j))),
        (g r / ∏ j : Fin n, ((r j).totient : ℝ)) := by
    unfold coupledSimplex
    have hsplit := Finset.sum_filter_add_sum_filter_not (decoupledSimplex n W Z)
      (fun r => Pairwise (fun i j => Nat.Coprime (r i) (r j)))
      (fun r => g r / ∏ j : Fin n, ((r j).totient : ℝ))
    linarith
  rw [hsub_compl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let P : Finset ℕ := (Finset.Icc (w₀ + 1) ⌊Z⌋₊).filter Nat.Prime
  let O_n : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
  have hcover : ∀ r ∈ (decoupledSimplex n W Z).filter
      (fun r => ¬ Pairwise (fun i j => Nat.Coprime (r i) (r j))),
      |g r / ∏ j : Fin n, ((r j).totient : ℝ)| ≤
        B * ∑ ij ∈ O_n, ∑ p ∈ P,
          if p ∣ r ij.1 ∧ p ∣ r ij.2 then
            ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))
          else 0 := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_dec, hnot_pw⟩
    have hden_pos : (0 : ℝ) < ∏ j : Fin n, ((r j).totient : ℝ) := by
      rw [mem_decoupledSimplex hZ0] at hr_dec
      exact Finset.prod_pos (fun j _ => by
        exact_mod_cast Nat.totient_pos.mpr (hr_dec.1 j).1)
    rw [abs_div, abs_of_pos hden_pos]
    have hprod_inv : (∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))) =
        1 / ∏ j : Fin n, ((r j).totient : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    have hexists : ∃ ij ∈ O_n, ∃ p ∈ P, p ∣ r ij.1 ∧ p ∣ r ij.2 := by
      unfold Pairwise at hnot_pw
      push Not at hnot_pw
      rcases hnot_pw with ⟨i, j, hij, hnot_cop⟩
      have hg_ne1 : Nat.gcd (r i) (r j) ≠ 1 := hnot_cop
      obtain ⟨p, hp_pr, hp_dvd_g⟩ := Nat.exists_prime_and_dvd hg_ne1
      have hpi : p ∣ r i := dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _)
      have hpj : p ∣ r j := dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _)
      have hr_pi := (Finset.mem_filter.mp hr_dec).1
      have hri_mem : r i ∈ sqFreeCoprimeIcc W ⌊Z⌋₊ := (Fintype.mem_piFinset.mp hr_pi) i
      rcases mem_sqFreeCoprimeIcc.mp hri_mem with ⟨hri1, hriZ, _, hcopW⟩
      have hp_le : p ≤ ⌊Z⌋₊ := le_trans (Nat.le_of_dvd hri1 hpi) hriZ
      have hp_gt : w₀ < p := by
        by_contra hle; push Not at hle
        exact hp_pr.not_dvd_one
          (hcopW.gcd_eq_one ▸ Nat.dvd_gcd hpi (hW_wheel p hp_pr hle))
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le⟩, hp_pr⟩, hpi, hpj⟩
    rcases hexists with ⟨ij₀, hij₀, p₀, hp₀, hd1, hd2⟩
    have hone_le_sum :
        (∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))) ≤
          ∑ ij ∈ O_n, ∑ p ∈ P,
            if p ∣ r ij.1 ∧ p ∣ r ij.2 then
              ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))
            else 0 := by
      have h1 : (∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))) ≤
          ∑ p ∈ P,
            if p ∣ r ij₀.1 ∧ p ∣ r ij₀.2 then
              ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))
            else 0 := by
        calc (∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ)))
            = (if p₀ ∣ r ij₀.1 ∧ p₀ ∣ r ij₀.2 then
                ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ)) else 0) := by
              simp [hd1, hd2]
          _ ≤ ∑ p ∈ P,
                if p ∣ r ij₀.1 ∧ p ∣ r ij₀.2 then
                  ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ)) else 0 :=
              Finset.single_le_sum
                (f := fun p => if p ∣ r ij₀.1 ∧ p ∣ r ij₀.2 then
                  ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ)) else 0)
                (fun _ _ => by split_ifs <;> positivity) hp₀
      exact h1.trans (Finset.single_le_sum
        (f := fun ij => ∑ p ∈ P, if p ∣ r ij.1 ∧ p ∣ r ij.2 then
          ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ)) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) hij₀)
    calc |g r| / (∏ j : Fin n, ((r j).totient : ℝ))
        ≤ B * (1 / ∏ j : Fin n, ((r j).totient : ℝ)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hg r hr_dec) hden_pos.le
      _ = B * ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ)) := by rw [hprod_inv]
      _ ≤ B * ∑ ij ∈ O_n, ∑ p ∈ P,
            if p ∣ r ij.1 ∧ p ∣ r ij.2 then
              ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))
            else 0 := mul_le_mul_of_nonneg_left hone_le_sum hB
  have hper_ij_p : ∀ ij ∈ O_n, ∀ p ∈ P,
      (∑ r ∈ (decoupledSimplex n W Z).filter
          (fun r => ¬ Pairwise (fun i j => Nat.Coprime (r i) (r j))),
        if p ∣ r ij.1 ∧ p ∣ r ij.2 then
          ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))
        else 0) ≤
      ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) * S_1d ^ n := by
    intro ij hij p hp
    have hij_ne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    let slice : Fin n → Finset ℕ := fun j =>
      if j = ij.1 ∨ j = ij.2 then (sqFreeCoprimeIcc W ⌊Z⌋₊).filter (p ∣ ·)
      else sqFreeCoprimeIcc W ⌊Z⌋₊
    calc (∑ r ∈ (decoupledSimplex n W Z).filter
            (fun r => ¬ Pairwise (fun i j => Nat.Coprime (r i) (r j))),
          if p ∣ r ij.1 ∧ p ∣ r ij.2 then
            ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))
          else 0)
        = ∑ r ∈ ((decoupledSimplex n W Z).filter
              (fun r => ¬ Pairwise (fun i j => Nat.Coprime (r i) (r j)))).filter
              (fun r => p ∣ r ij.1 ∧ p ∣ r ij.2),
            ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ)) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ r ∈ Fintype.piFinset slice,
            ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hr1, hd1, hd2⟩
          have hr_pi := (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).1
          rw [Fintype.mem_piFinset] at hr_pi ⊢
          intro j
          dsimp [slice]
          split_ifs with hj
          · rcases hj with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hr_pi ij.1, hd1⟩
            · exact Finset.mem_filter.mpr ⟨hr_pi ij.2, hd2⟩
          · exact hr_pi j
      _ = ∏ j : Fin n, ∑ t ∈ slice j, ((1 : ℝ) / (t.totient : ℝ)) :=
          (Finset.prod_univ_sum slice (fun _ t => (1 : ℝ) / (t.totient : ℝ))).symm
      _ ≤ ∏ j : Fin n,
            (if j = ij.1 ∨ j = ij.2 then ((1 : ℝ) / (p.totient : ℝ)) * S_1d else S_1d) := by
          refine finset_prod_le_prod (fun j _ => Finset.sum_nonneg (fun _ _ => by positivity))
            (fun j _ => ?_)
          dsimp [slice]
          split_ifs
          · exact sum_sqFreeCoprimeIcc_dvd_prime_le hp_pr
          · exact le_rfl
      _ = ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) * S_1d ^ n := by
          have hpair : ({ij.1, ij.2} : Finset (Fin n)).card = 2 :=
            Finset.card_pair hij_ne
          have hsplit_prod :
              (∏ j : Fin n,
                (if j = ij.1 ∨ j = ij.2 then ((1 : ℝ) / (p.totient : ℝ)) * S_1d else S_1d)) =
              (∏ j : Fin n, (if j ∈ ({ij.1, ij.2} : Finset (Fin n)) then
                (1 : ℝ) / (p.totient : ℝ) else 1)) * (∏ _j : Fin n, S_1d) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun j _ => ?_)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            split_ifs <;> ring
          rw [hsplit_prod, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hpair,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  calc (∑ r ∈ (decoupledSimplex n W Z).filter
          (fun r => ¬ Pairwise (fun i j => Nat.Coprime (r i) (r j))),
        |g r / ∏ j : Fin n, ((r j).totient : ℝ)|)
      ≤ ∑ r ∈ (decoupledSimplex n W Z).filter
          (fun r => ¬ Pairwise (fun i j => Nat.Coprime (r i) (r j))),
          (B * ∑ ij ∈ O_n, ∑ p ∈ P,
            if p ∣ r ij.1 ∧ p ∣ r ij.2 then
              ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))
            else 0) := Finset.sum_le_sum hcover
    _ = B * ∑ ij ∈ O_n, ∑ p ∈ P,
          ∑ r ∈ (decoupledSimplex n W Z).filter
              (fun r => ¬ Pairwise (fun i j => Nat.Coprime (r i) (r j))),
            (if p ∣ r ij.1 ∧ p ∣ r ij.2 then
              ∏ j : Fin n, ((1 : ℝ) / ((r j).totient : ℝ))
            else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun ij _ => Finset.sum_comm)
    _ ≤ B * ∑ ij ∈ O_n, ∑ p ∈ P, (((1 : ℝ) / ((p.totient : ℝ) ^ 2)) * S_1d ^ n) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun ij hij => Finset.sum_le_sum (fun p hp => hper_ij_p ij hij p hp))) hB
    _ = B * ((O_n.card : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p.totient : ℝ) ^ 2)) * S_1d ^ n) := by
        simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ B * (((n : ℝ) ^ 2) * (2 / (w₀ : ℝ)) * S_1d ^ n) := by
        have hcard_le : (O_n.card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : O_n.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
            Finset.card_filter_le _ _
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
          rw [sq]; exact_mod_cast this
        have hp_sum : (∑ p ∈ P, (1 : ℝ) / ((p.totient : ℝ) ^ 2)) ≤ 2 / (w₀ : ℝ) :=
          sum_primes_gt_inv_totient_sq_le hw₀ ⌊Z⌋₊
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hcard_le hp_sum
              (Finset.sum_nonneg (fun _ _ => by positivity)) (sq_nonneg _))
            (pow_nonneg hS_nn n)) hB
    _ = ((2 * (n : ℝ) ^ 2) / (w₀ : ℝ)) * B * S_1d ^ n := by ring

/-- **`O(1 / w₀)` Decoupled-vs-Coupled Squared Marginal-Fiber Sum Bound**:
Bounds the difference between the decoupled `(r', rₘ)` marginal-fiber square sum and the
pairwise-coprime `(r' ∈ coupledSimplex k W Z_base, ∀ j, Coprime rₘ (r' j))` sum by
`((2 k^2 + 4 k) / w₀) * M_F^2 * (∑_{t ∈ sqFreeCoprimeIcc W ⌊Z_top⌋₊} 1 / φ(t))^{k + 2}`. -/
theorem decoupled_minus_coupled_marginalFiber_sq_le {k W w₀ : ℕ} (hw₀ : 2 ≤ w₀)
    (hW_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W) (m : Fin (k + 1))
    {Z_base Z_top : ℝ} (hZb : 1 ≤ Z_base) (hZt : Z_base ≤ Z_top)
    {f : (Fin (k + 1) → ℕ) → ℝ} {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hf : ∀ t : Fin (k + 1) → ℕ, |f t| ≤ M_F) :
    |(∑ r' ∈ decoupledSimplex k W Z_base,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            f (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
      (∑ r' ∈ coupledSimplex k W Z_base,
        (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
          (∑ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊).filter
              (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (r' j)),
            f (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)| ≤
      (((2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2) *
        (∑ t ∈ sqFreeCoprimeIcc W ⌊Z_top⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ (k + 2) := by
  classical
  have hZb0 : 0 ≤ Z_base := by linarith
  have hZt0 : 0 ≤ Z_top := by linarith
  let S_top : ℝ := ∑ t ∈ sqFreeCoprimeIcc W ⌊Z_top⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hStop_nn : 0 ≤ S_top := Finset.sum_nonneg (fun _ _ => by positivity)
  have hSbase_le : (∑ t ∈ sqFreeCoprimeIcc W ⌊Z_base⌋₊, (1 : ℝ) / (t.totient : ℝ)) ≤ S_top :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (sqFreeCoprimeIcc_mono (Nat.floor_mono hZt)) (fun _ _ _ => by positivity)
  let B_fn : (Fin k → ℕ) → ℝ := fun r' =>
    ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
      f (m.insertNth rₘ r') / (rₘ.totient : ℝ)
  let A_fn : (Fin k → ℕ) → ℝ := fun r' =>
    ∑ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊).filter
        (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (r' j)),
      f (m.insertNth rₘ r') / (rₘ.totient : ℝ)
  have hsub_slice : ∀ r' ∈ decoupledSimplex k W Z_base,
      sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊ ⊆
        sqFreeCoprimeIcc W ⌊Z_top⌋₊ := by
    intro r' hr'
    rw [mem_decoupledSimplex hZb0] at hr'
    have hP_ge1 : (1 : ℝ) ≤ ((∏ j : Fin k, r' j : ℕ) : ℝ) := by
      exact_mod_cast Finset.one_le_prod (fun j _ => (hr'.1 j).1)
    exact sqFreeCoprimeIcc_mono (Nat.floor_mono (div_le_self hZt0 hP_ge1))
  have hB_bound : ∀ r' ∈ decoupledSimplex k W Z_base, |B_fn r'| ≤ M_F * S_top := by
    intro r' hr'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            |f (m.insertNth rₘ r') / (rₘ.totient : ℝ)|)
        ≤ ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            M_F * ((1 : ℝ) / (rₘ.totient : ℝ)) := by
          refine Finset.sum_le_sum (fun rₘ _ => ?_)
          rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) rₘ.totient), mul_one_div]
          exact div_le_div_of_nonneg_right (hf _) (Nat.cast_nonneg _)
      _ = M_F * ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            (1 : ℝ) / (rₘ.totient : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M_F * S_top := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (hsub_slice r' hr')
            (fun _ _ _ => by positivity)) hMF
  have hA_bound : ∀ r' ∈ decoupledSimplex k W Z_base, |A_fn r'| ≤ M_F * S_top := by
    intro r' hr'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊).filter
              (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (r' j)),
            |f (m.insertNth rₘ r') / (rₘ.totient : ℝ)|)
        ≤ ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            M_F * ((1 : ℝ) / (rₘ.totient : ℝ)) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => abs_nonneg _)).trans (Finset.sum_le_sum (fun rₘ _ => ?_))
          rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) rₘ.totient), mul_one_div]
          exact div_le_div_of_nonneg_right (hf _) (Nat.cast_nonneg _)
      _ = M_F * ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            (1 : ℝ) / (rₘ.totient : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M_F * S_top := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (hsub_slice r' hr')
            (fun _ _ _ => by positivity)) hMF
  have hdiff1 :
      |(∑ r' ∈ decoupledSimplex k W Z_base,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (B_fn r') ^ 2) -
        (∑ r' ∈ decoupledSimplex k W Z_base,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (A_fn r') ^ 2)| ≤
      (((4 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2) * S_top ^ (k + 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let P : Finset ℕ := (Finset.Icc (w₀ + 1) ⌊Z_top⌋₊).filter Nat.Prime
    have hpt : ∀ r' ∈ decoupledSimplex k W Z_base,
        |(∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (B_fn r') ^ 2 -
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (A_fn r') ^ 2| ≤
        (2 * M_F ^ 2 * S_top ^ 2) *
          ∑ j₀ : Fin k, ∑ p ∈ P,
            if p ∣ r' j₀ then
              ((1 : ℝ) / (p.totient : ℝ)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
            else 0 := by
      intro r' hr'
      have hw_nn : 0 ≤ ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ) :=
        Finset.prod_nonneg (fun _ _ => by positivity)
      rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
      have hsq_factor : |(B_fn r') ^ 2 - (A_fn r') ^ 2| ≤
          (2 * M_F * S_top) * |B_fn r' - A_fn r'| := by
        have : (B_fn r') ^ 2 - (A_fn r') ^ 2 = (B_fn r' + A_fn r') * (B_fn r' - A_fn r') :=
          by ring
        rw [this, abs_mul]
        have hsum_BA : |B_fn r' + A_fn r'| ≤ 2 * M_F * S_top := by
          have := (abs_add_le (B_fn r') (A_fn r')).trans
            (add_le_add (hB_bound r' hr') (hA_bound r' hr'))
          linarith
        exact mul_le_mul_of_nonneg_right hsum_BA (abs_nonneg _)
      have hBA_diff :
          |B_fn r' - A_fn r'| ≤
            M_F * ∑ j₀ : Fin k, ∑ p ∈ P,
              if p ∣ r' j₀ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else 0 := by
        have hsub_eq : B_fn r' - A_fn r' =
            ∑ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊).filter
                (fun rₘ => ¬ ∀ j : Fin k, Nat.Coprime rₘ (r' j)),
              f (m.insertNth rₘ r') / (rₘ.totient : ℝ) := by
          dsimp [B_fn, A_fn]
          have hsp := Finset.sum_filter_add_sum_filter_not
            (sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊)
            (fun rₘ => ∀ j : Fin k, Nat.Coprime rₘ (r' j))
            (fun rₘ => f (m.insertNth rₘ r') / (rₘ.totient : ℝ))
          linarith
        rw [hsub_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_rm :
            ∀ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊).filter
                (fun rₘ => ¬ ∀ j : Fin k, Nat.Coprime rₘ (r' j)),
              |f (m.insertNth rₘ r') / (rₘ.totient : ℝ)| ≤
              M_F * ∑ j₀ : Fin k, ∑ p ∈ P,
                if p ∣ r' j₀ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0 := by
          intro rₘ hrₘ
          rcases Finset.mem_filter.mp hrₘ with ⟨hrₘ_slice, hnot_all⟩
          have hrₘ_top : rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top⌋₊ := hsub_slice r' hr' hrₘ_slice
          push Not at hnot_all
          rcases hnot_all with ⟨j₀, hnot_cop⟩
          obtain ⟨p₀, hp₀_pr, hp₀_g⟩ := Nat.exists_prime_and_dvd hnot_cop
          have hp₀_rm : p₀ ∣ rₘ := dvd_trans hp₀_g (Nat.gcd_dvd_left _ _)
          have hp₀_rj : p₀ ∣ r' j₀ := dvd_trans hp₀_g (Nat.gcd_dvd_right _ _)
          rcases mem_sqFreeCoprimeIcc.mp hrₘ_top with ⟨hrm1, hrmZ, _, hcopW⟩
          have hp₀_le : p₀ ≤ ⌊Z_top⌋₊ := le_trans (Nat.le_of_dvd hrm1 hp₀_rm) hrmZ
          have hp₀_gt : w₀ < p₀ := by
            by_contra hle; push Not at hle
            exact hp₀_pr.not_dvd_one
              (hcopW.gcd_eq_one ▸ Nat.dvd_gcd hp₀_rm (hW_wheel p₀ hp₀_pr hle))
          have hp₀_mem : p₀ ∈ P :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp₀_le⟩, hp₀_pr⟩
          have h1 : (1 : ℝ) / (rₘ.totient : ℝ) ≤
              ∑ j₁ : Fin k, ∑ p ∈ P,
                if p ∣ r' j₁ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0 := by
            have ha : (1 : ℝ) / (rₘ.totient : ℝ) ≤
                ∑ p ∈ P, if p ∣ r' j₀ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0 := by
              calc (1 : ℝ) / (rₘ.totient : ℝ)
                  = (if p₀ ∣ r' j₀ ∧ p₀ ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0) := by
                    simp [hp₀_rj, hp₀_rm]
                _ ≤ ∑ p ∈ P, if p ∣ r' j₀ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0 :=
                    Finset.single_le_sum
                      (f := fun p => if p ∣ r' j₀ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> positivity) hp₀_mem
            exact ha.trans (Finset.single_le_sum
              (f := fun j₁ => ∑ p ∈ P, if p ∣ r' j₁ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0)
              (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
              (Finset.mem_univ j₀))
          rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) rₘ.totient)]
          calc |f (m.insertNth rₘ r')| / (rₘ.totient : ℝ)
              ≤ M_F * ((1 : ℝ) / (rₘ.totient : ℝ)) := by
                rw [mul_one_div]; exact div_le_div_of_nonneg_right (hf _) (Nat.cast_nonneg _)
            _ ≤ M_F * ∑ j₁ : Fin k, ∑ p ∈ P,
                  if p ∣ r' j₁ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0 :=
                mul_le_mul_of_nonneg_left h1 hMF
        calc (∑ rₘ ∈ (sqFreeCoprimeIcc W ⌊Z_top / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊).filter
                (fun rₘ => ¬ ∀ j : Fin k, Nat.Coprime rₘ (r' j)),
              |f (m.insertNth rₘ r') / (rₘ.totient : ℝ)|)
            ≤ ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top⌋₊,
                (M_F * ∑ j₁ : Fin k, ∑ p ∈ P,
                  if p ∣ r' j₁ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0) := by
              refine (Finset.sum_le_sum hper_rm).trans
                (Finset.sum_le_sum_of_subset_of_nonneg
                  ((Finset.filter_subset _ _).trans (hsub_slice r' hr'))
                  (fun _ _ _ => mul_nonneg hMF
                    (Finset.sum_nonneg (fun _ _ =>
                      Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))))
          _ = M_F * ∑ j₁ : Fin k, ∑ p ∈ P,
                ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_top⌋₊,
                  (if p ∣ r' j₁ ∧ p ∣ rₘ then (1 : ℝ) / (rₘ.totient : ℝ) else 0) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ ≤ M_F * ∑ j₁ : Fin k, ∑ p ∈ P,
                (if p ∣ r' j₁ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else 0) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j₁ _ =>
                Finset.sum_le_sum (fun p hp => ?_))) hMF
              have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
              by_cases hdiv : p ∣ r' j₁
              · simp only [hdiv, true_and, ↓reduceIte, ← Finset.sum_filter]
                exact sum_sqFreeCoprimeIcc_dvd_prime_le hp_pr
              · simp [hdiv]
      calc (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * |(B_fn r') ^ 2 - (A_fn r') ^ 2|
          ≤ (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              ((2 * M_F * S_top) *
                (M_F * ∑ j₀ : Fin k, ∑ p ∈ P,
                  if p ∣ r' j₀ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else 0)) :=
            mul_le_mul_of_nonneg_left
              (hsq_factor.trans (mul_le_mul_of_nonneg_left hBA_diff
                (mul_nonneg (mul_nonneg (by norm_num) hMF) hStop_nn))) hw_nn
        _ = (2 * M_F ^ 2 * S_top ^ 2) *
              ∑ j₀ : Fin k, ∑ p ∈ P,
                if p ∣ r' j₀ then
                  ((1 : ℝ) / (p.totient : ℝ)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
                else 0 := by
            have hpull : ∀ j₀ : Fin k, ∀ p ∈ P,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (if p ∣ r' j₀ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else 0) =
                S_top * (if p ∣ r' j₀ then
                  ((1 : ℝ) / (p.totient : ℝ)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
                  else 0) := by
              intro j₀ p _; split_ifs <;> ring
            have h1 :
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (∑ j₀ : Fin k, ∑ p ∈ P,
                    if p ∣ r' j₀ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else 0) =
                S_top * ∑ j₀ : Fin k, ∑ p ∈ P,
                  if p ∣ r' j₀ then
                    ((1 : ℝ) / (p.totient : ℝ)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
                  else 0 := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₀ _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl (hpull j₀)
            calc (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  ((2 * M_F * S_top) *
                    (M_F * ∑ j₀ : Fin k, ∑ p ∈ P,
                      if p ∣ r' j₀ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else 0))
                = (2 * M_F ^ 2 * S_top) *
                    ((∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                      ∑ j₀ : Fin k, ∑ p ∈ P,
                        if p ∣ r' j₀ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else 0) := by ring
              _ = (2 * M_F ^ 2 * S_top ^ 2) *
                    ∑ j₀ : Fin k, ∑ p ∈ P,
                      if p ∣ r' j₀ then
                        ((1 : ℝ) / (p.totient : ℝ)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
                      else 0 := by rw [h1]; ring
    have hper_j_p : ∀ (j₀ : Fin k), ∀ p ∈ P,
        (∑ r' ∈ decoupledSimplex k W Z_base,
          if p ∣ r' j₀ then
            ((1 : ℝ) / (p.totient : ℝ)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
          else 0) ≤
        ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) * S_top ^ k := by
      intro j₀ p hp
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      let slice1 : Fin k → Finset ℕ := fun j =>
        if j = j₀ then (sqFreeCoprimeIcc W ⌊Z_top⌋₊).filter (p ∣ ·)
        else sqFreeCoprimeIcc W ⌊Z_top⌋₊
      calc (∑ r' ∈ decoupledSimplex k W Z_base,
            if p ∣ r' j₀ then
              ((1 : ℝ) / (p.totient : ℝ)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
            else 0)
          = ((1 : ℝ) / (p.totient : ℝ)) *
              ∑ r' ∈ (decoupledSimplex k W Z_base).filter (fun r' => p ∣ r' j₀),
                ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ) := by
            rw [← Finset.sum_filter, Finset.mul_sum]
        _ ≤ ((1 : ℝ) / (p.totient : ℝ)) *
              ∑ r' ∈ Fintype.piFinset slice1,
                ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity)))
              (by positivity)
            intro r' hr'
            rcases Finset.mem_filter.mp hr' with ⟨hr'_dec, hdiv⟩
            have hr'_pi := (Finset.mem_filter.mp hr'_dec).1
            rw [Fintype.mem_piFinset] at hr'_pi ⊢
            intro j
            have hj_top : r' j ∈ sqFreeCoprimeIcc W ⌊Z_top⌋₊ :=
              sqFreeCoprimeIcc_mono (Nat.floor_mono hZt) (hr'_pi j)
            dsimp [slice1]
            split_ifs with hj_eq
            · subst hj_eq; exact Finset.mem_filter.mpr ⟨hj_top, hdiv⟩
            · exact hj_top
        _ = ((1 : ℝ) / (p.totient : ℝ)) *
              ∏ j : Fin k, ∑ t ∈ slice1 j, ((1 : ℝ) / (t.totient : ℝ)) := by
            rw [← Finset.prod_univ_sum slice1 (fun _ t => (1 : ℝ) / (t.totient : ℝ))]
        _ ≤ ((1 : ℝ) / (p.totient : ℝ)) *
              ∏ j : Fin k,
                (if j = j₀ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else S_top) := by
            refine mul_le_mul_of_nonneg_left
              (finset_prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
                (fun j _ => ?_))
              (by positivity)
            dsimp [slice1]
            split_ifs
            · exact sum_sqFreeCoprimeIcc_dvd_prime_le hp_pr
            · exact le_rfl
        _ = ((1 : ℝ) / ((p.totient : ℝ) ^ 2)) * S_top ^ k := by
            have hprod1 :
                (∏ j : Fin k,
                  (if j = j₀ then ((1 : ℝ) / (p.totient : ℝ)) * S_top else S_top)) =
                (∏ j : Fin k, (if j = j₀ then (1 : ℝ) / (p.totient : ℝ) else 1)) *
                  (∏ _j : Fin k, S_top) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl (fun j _ => ?_)
              split_ifs <;> ring
            rw [hprod1, Finset.prod_ite_eq', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            simp only [Finset.mem_univ, ↓reduceIte]
            ring
    calc (∑ r' ∈ decoupledSimplex k W Z_base,
            |(∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (B_fn r') ^ 2 -
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (A_fn r') ^ 2|)
        ≤ (2 * M_F ^ 2 * S_top ^ 2) *
            ∑ j₀ : Fin k, ∑ p ∈ P,
              ∑ r' ∈ decoupledSimplex k W Z_base,
                (if p ∣ r' j₀ then
                  ((1 : ℝ) / (p.totient : ℝ)) * (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ))
                else 0) := by
          refine (Finset.sum_le_sum hpt).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ (2 * M_F ^ 2 * S_top ^ 2) *
            ∑ _j₀ : Fin k, ∑ p ∈ P, (((1 : ℝ) / ((p.totient : ℝ) ^ 2)) * S_top ^ k) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun j₀ _ => Finset.sum_le_sum (hper_j_p j₀)))
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
      _ = (2 * M_F ^ 2 * S_top ^ 2) *
            ((k : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p.totient : ℝ) ^ 2)) * S_top ^ k) := by
          simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
      _ ≤ (2 * M_F ^ 2 * S_top ^ 2) * ((k : ℝ) * (2 / (w₀ : ℝ)) * S_top ^ k) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sum_primes_gt_inv_totient_sq_le hw₀ ⌊Z_top⌋₊)
                (Nat.cast_nonneg k))
              (pow_nonneg hStop_nn k))
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
      _ = (((4 * (k : ℝ)) / (w₀ : ℝ)) * M_F ^ 2) * S_top ^ (k + 2) := by
          rw [pow_add]
          ring
  have hdiff2 :
      |(∑ r' ∈ decoupledSimplex k W Z_base,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (A_fn r') ^ 2) -
        (∑ r' ∈ coupledSimplex k W Z_base,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (A_fn r') ^ 2)| ≤
      (((2 * (k : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2) * S_top ^ (k + 2) := by
    have hrw : ∀ (s : Finset (Fin k → ℕ)),
        (∑ r' ∈ s, (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * (A_fn r') ^ 2) =
          ∑ r' ∈ s, (A_fn r') ^ 2 / ∏ j : Fin k, ((r' j).totient : ℝ) := by
      intro s
      refine Finset.sum_congr rfl (fun r' _ => ?_)
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      ring
    rw [hrw, hrw]
    have hdec := decoupled_minus_coupled_le (n := k) hw₀ hW_wheel hZb
      (g := fun r' => (A_fn r') ^ 2) (B := M_F ^ 2 * S_top ^ 2)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun r' hr' => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA_bound r' hr') 2)
    refine hdec.trans ?_
    calc ((2 * (k : ℝ) ^ 2) / (w₀ : ℝ)) * (M_F ^ 2 * S_top ^ 2) *
            (∑ t ∈ sqFreeCoprimeIcc W ⌊Z_base⌋₊, (1 : ℝ) / (t.totient : ℝ)) ^ k
        ≤ ((2 * (k : ℝ) ^ 2) / (w₀ : ℝ)) * (M_F ^ 2 * S_top ^ 2) * S_top ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hSbase_le k)
            (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ = (((2 * (k : ℝ) ^ 2) / (w₀ : ℝ)) * M_F ^ 2) * S_top ^ (k + 2) := by
          rw [pow_add]; ring
  have htri : ∀ (x y z : ℝ), |x - z| ≤ |x - y| + |y - z| := fun x y z => by
    have : x - z = (x - y) + (y - z) := by ring
    rw [this]; exact abs_add_le _ _
  refine (htri _ _ _).trans ((add_le_add hdiff1 hdiff2).trans_eq ?_)
  ring

end TruthMines.UnconditionalPrimeGaps
