import TruthMines.AbcSingleCenterPadeBarrier.SimplicialAndTorusGeometry
import TruthMines.NumberFieldSubexponentialAbc.AdelicDeterminantBound

/-!
# Cone Inclusion on `gridV` and Saddle-Point Lower Bound for Pasten-Type Single-Center Taylor–Padé Families

This module connects the exact simplicial expansion theorem of `SimplicialAndTorusGeometry`
to Pasten's multivariable binomial interpolation matrix (`pastenRowA`, `pastenRowC` in
`TruthMines.NumberFieldSubexponentialAbc`) and proves an `Ω(W / log W)` lower bound for the family
of Pasten-type single-center (`z = 1`, `f_i = 1`) binomial row reductions satisfying full-`gridV`
Taylor-remainder cancellation and a fixed-`c₀ > 0` determinantal balance:

1. **Exact Closed-Form Simplex & Multiprojective Box Finite-Parameter Ratio Bound
   (`card_multiIndicesLe_eq_choose`, `card_CIndex_eq_choose`,
   `multiprojectiveBox_factorial_inflation`)**:
   Evaluates `#(multiIndicesLe m B) = C(B + m, m)` and `#(CIndex m q) = C((D - 1) / 2 + m, m)`
   (`D = paramD m q = (m + 1) * q`), and proves that any multiprojective box
   `[0, R₀) × [0, R₁)^m` containing `AIndex m q` (`1 ≤ m`, `1 ≤ q`) satisfies `m + 1 ≤ R₀`,
   `D ≤ R₁`, and the finite-parameter lower bound
   `m! * D ^ m * #(AIndex m q) ≤ #Box * (D + m - 1) ^ m`
   (i.e. `#Box / #(AIndex m q) ≥ m! * (D / (D + m - 1)) ^ m`, yielding `Ω(m!)` inflation in
   regimes such as `q ≥ m` where `(D / (D + m - 1)) ^ m ≥ e⁻¹`, while `(D / (D + m - 1)) ^ m`
   decays exponentially in `m` for fixed small `q` such as `q = 2`).

2. **Cone Inclusion from Full-`gridV` Row Cancellation
   (`minimalTaylorCone_subset_of_row_reduction`)**:
   Using `pastenRowC_eq_binomial_sum` and `weighted_binomial_eval_eq_zero`, proves over every
   characteristic-zero field `K` (`2 ≤ m`, `q` prime, `2 * |v i| ≤ m * q`, `v i ≡ i (mod m)`) that
   any subset `Aset ⊆ AIndex m q` of base binomial rows whose `K`-linear span cancels the
   `< paramD m q` Taylor truncation of `pastenRowC` across the full shift grid `gridV m q v`
   (at `(2, 2, 1, 1)`) for all `β ∈ Bset` satisfies
   `minimalTaylorCone m q Bset ⊆ Aset` (which equals `AIndex m q` whenever `0 ∈ Bset`).

3. **Markov–Simplicial Exponential Row-Ratio Bound (`minimalTaylorCone_card_ratio_ge`)
   and Conditional Saddle-Point `Ω(W / log W)` Bound (`single_center_saddle_point_barrier`)**:
   For every `m ≥ 1`, `q ≥ 2`, nonempty `Bset ⊆ {β | ∑ β_i < paramD m q}`, and `Aset` satisfying
   `minimalTaylorCone m q Bset ⊆ Aset`, proves
   `(avgValuationGain m q Bset / 4) * Real.exp (avgValuationGain m q Bset * (m : ℝ) / 3) ≤
     (Aset.card : ℝ) / (Bset.card : ℝ)`,
   and deduces that any configuration satisfying `W ≤ t + G_net` (`16 ≤ W`, `t ≥ 0`, `G_net > 0`)
   and the fixed-cost (`c₀ > 0`) determinantal balance
   `(t + G_net) / (m + 1) + c₀ * (#Aset / #Bset) ≤ avgValuationGain m q Bset * G_net`
   obeys `min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_net`.
-/

set_option autoImplicit false

namespace TruthMines.AbcSingleCenterPadeBarrier

open scoped Classical Finset BigOperators
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: Exact `multiIndicesLe` / `CIndex` Cardinalities & Multiprojective Box Inflation -/

/-- Identification of `NumberFieldSubexponentialAbc.multiIndicesLe` with `simplexLe`. -/
lemma multiIndicesLe_eq_simplexLe (m B : ℕ) :
    multiIndicesLe m B = simplexLe m B := by
  ext y
  rw [mem_multiIndicesLe, mem_simplexLe]

/-- Exact closed-form cardinality `#(multiIndicesLe m B) = C(B + m, m)`. -/
theorem card_multiIndicesLe_eq_choose (m B : ℕ) :
    (multiIndicesLe m B).card = Nat.choose (B + m) m := by
  rw [multiIndicesLe_eq_simplexLe, card_simplexLe_eq_choose]

/-- Identification of `CIndex m q` with `simplexLe m ((paramD m q - 1) / 2)` for `1 ≤ m`, `1 ≤ q`. -/
lemma CIndex_eq_simplexLe {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    CIndex m q = simplexLe m ((paramD m q - 1) / 2) := by
  have hD_pos : 1 ≤ paramD m q := by
    dsimp only [paramD]
    exact Nat.mul_pos (by omega) hq
  ext β
  rw [mem_CIndex_iff, mem_simplexLe]
  omega

/-- Exact closed-form cardinality of Pasten's auxiliary row set `CIndex m q`. -/
theorem card_CIndex_eq_choose {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (CIndex m q).card = Nat.choose ((paramD m q - 1) / 2 + m) m := by
  rw [CIndex_eq_simplexLe hm hq, card_simplexLe_eq_choose]

/-- Upper bound `#(AIndex m q) ≤ (m + 1) * C(paramD m q - 1 + m, m)` for `1 ≤ q`. -/
lemma card_AIndex_le_mul_choose {m q : ℕ} (hq : 1 ≤ q) :
    (AIndex m q).card ≤ (m + 1) * Nat.choose (paramD m q - 1 + m) m := by
  have hD_pos : 1 ≤ paramD m q := by
    dsimp only [paramD]
    exact Nat.mul_pos (Nat.succ_pos m) hq
  have hsub : AIndex m q ⊆ Finset.range (m + 1) ×ˢ simplexLe m (paramD m q - 1) := by
    intro p hp
    have hwt := (mem_AIndex_iff hq).mp hp
    rw [Finset.mem_product, Finset.mem_range, mem_simplexLe]
    refine ⟨?_, by omega⟩
    have h1 : q * p.1 < q * (m + 1) := by
      dsimp only [paramD] at hwt
      rw [mul_comm (m + 1) q] at hwt
      omega
    exact (Nat.mul_lt_mul_left hq).mp h1
  calc
    (AIndex m q).card
      ≤ (Finset.range (m + 1) ×ˢ simplexLe m (paramD m q - 1)).card :=
        Finset.card_le_card hsub
    _ = (m + 1) * Nat.choose (paramD m q - 1 + m) m := by
        rw [Finset.card_product, Finset.card_range, card_simplexLe_eq_choose]

/-- Axis-aligned multiprojective monomial box `[0, R₀) × [0, R₁)^m` corresponding to
`(ℙ¹) × (ℙ¹)^m` Padé schemes. -/
def multiprojectiveBox (m R₀ R₁ : ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  Finset.range R₀ ×ˢ Fintype.piFinset fun _ : Fin m => Finset.range R₁

lemma card_multiprojectiveBox (m R₀ R₁ : ℕ) :
    (multiprojectiveBox m R₀ R₁).card = R₀ * R₁ ^ m := by
  simp [multiprojectiveBox, Fintype.card_piFinset]

/-- **Multiprojective Box `(ℙ¹)^{m+1}` Finite-Parameter Row-Ratio Lower Bound**:
Any axis-aligned multiprojective box `[0, R₀) × [0, R₁)^m` containing Pasten's weighted
`L¹`-simplex `AIndex m q` (`1 ≤ m`, `1 ≤ q`, `D = paramD m q = (m + 1) * q`) satisfies
`R₀ ≥ m + 1`, `R₁ ≥ D`, and the finite-parameter bound
`m! * D ^ m * #(AIndex m q) ≤ #(multiprojectiveBox m R₀ R₁) * (D + m - 1) ^ m`
(i.e. `#Box / #(AIndex m q) ≥ m! * (D / (D + m - 1)) ^ m`; when `q ≥ m`,
`(D / (D + m - 1)) ^ m ≥ e⁻¹`, giving an `Ω(m!)` inflation ratio). -/
theorem multiprojectiveBox_factorial_inflation {m q R₀ R₁ : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hsub : AIndex m q ⊆ multiprojectiveBox m R₀ R₁) :
    m + 1 ≤ R₀ ∧
    paramD m q ≤ R₁ ∧
    Nat.factorial m * (paramD m q) ^ m * (AIndex m q).card ≤
      (multiprojectiveBox m R₀ R₁).card * (paramD m q + m - 1) ^ m := by
  set D := paramD m q
  have hD_pos : 1 ≤ D := by
    dsimp only [D, paramD]
    exact Nat.mul_pos (by omega) hq
  -- 1. Witness (m, 0) ∈ AIndex m q forces m + 1 ≤ R₀
  have hm0_mem : (m, (0 : Fin m → ℕ)) ∈ AIndex m q := by
    rw [mem_AIndex_iff hq]
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
    dsimp only [paramD]
    nlinarith
  have hm0_box := hsub hm0_mem
  rw [multiprojectiveBox, Finset.mem_product, Finset.mem_range] at hm0_box
  have hR₀ : m + 1 ≤ R₀ := hm0_box.1
  -- 2. Witness (0, Pi.single i₀ (D - 1)) ∈ AIndex m q forces D ≤ R₁
  let i₀ : Fin m := ⟨0, hm⟩
  let ν₀ : Fin m → ℕ := Pi.single i₀ (D - 1)
  have hν₀_mem : (0, ν₀) ∈ AIndex m q := by
    rw [mem_AIndex_iff hq]
    simp only [mul_zero, zero_add]
    have hsum : ∑ i : Fin m, ν₀ i = D - 1 := by
      dsimp only [ν₀]
      simp [Pi.single_apply]
    rw [hsum]
    omega
  have hν₀_box := hsub hν₀_mem
  rw [multiprojectiveBox, Finset.mem_product, Fintype.mem_piFinset] at hν₀_box
  have hi₀_lt : D - 1 < R₁ := by
    have h := Finset.mem_range.mp (hν₀_box.2 i₀)
    simpa [ν₀] using h
  have hR₁ : D ≤ R₁ := by omega
  refine ⟨hR₀, hR₁, ?_⟩
  -- 3. Compare m! * #(AIndex m q) against #Box
  have hbox_ge : (m + 1) * D ^ m ≤ (multiprojectiveBox m R₀ R₁).card := by
    rw [card_multiprojectiveBox]
    exact Nat.mul_le_mul hR₀ (Nat.pow_le_pow_left hR₁ m)
  have hA_fact :
      Nat.factorial m * (AIndex m q).card ≤ (m + 1) * (D + m - 1) ^ m := by
    calc
      Nat.factorial m * (AIndex m q).card
        ≤ Nat.factorial m * ((m + 1) * Nat.choose (D - 1 + m) m) :=
          Nat.mul_le_mul_left _ (card_AIndex_le_mul_choose hq)
      _ = (m + 1) * (Nat.factorial m * Nat.choose (D - 1 + m) m) := by ring
      _ ≤ (m + 1) * (D - 1 + m) ^ m :=
          Nat.mul_le_mul_left _ (factorial_mul_choose_le_pow m (D - 1))
      _ = (m + 1) * (D + m - 1) ^ m := by
          rw [show D - 1 + m = D + m - 1 by omega]
  calc
    Nat.factorial m * D ^ m * (AIndex m q).card
      = (Nat.factorial m * (AIndex m q).card) * D ^ m := by ring
    _ ≤ ((m + 1) * (D + m - 1) ^ m) * D ^ m := Nat.mul_le_mul_right _ hA_fact
    _ = ((m + 1) * D ^ m) * (D + m - 1) ^ m := by ring
    _ ≤ (multiprojectiveBox m R₀ R₁).card * (D + m - 1) ^ m :=
        Nat.mul_le_mul_right _ hbox_ge

/-! ## Section 2: Minimal Single-Center Taylor Cone and Algebraic Necessity -/

/-- Minimal single-center (`z = 1`, `f = 1`) Taylor-annihilating cone associated to an arbitrary
auxiliary multi-index family `Bset ⊆ ℕ^m` at weighted degree threshold `paramD m q`. -/
def minimalTaylorCone (m q : ℕ) (Bset : Finset (Fin m → ℕ)) :
    Finset (ℕ × (Fin m → ℕ)) :=
  Bset.biUnion fun β => (AIndex m q).filter fun p => ∀ i : Fin m, β i ≤ p.2 i

lemma mem_minimalTaylorCone_iff {m q : ℕ} {Bset : Finset (Fin m → ℕ)}
    {p : ℕ × (Fin m → ℕ)} :
    p ∈ minimalTaylorCone m q Bset ↔
      p ∈ AIndex m q ∧ ∃ β ∈ Bset, ∀ i : Fin m, β i ≤ p.2 i := by
  simp only [minimalTaylorCone, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨β, hβ, hpA, hle⟩
    exact ⟨hpA, β, hβ, hle⟩
  · rintro ⟨hpA, β, hβ, hle⟩
    exact ⟨β, hβ, hpA, hle⟩

/-- `minimalTaylorCone m q Bset` is always contained in Pasten's weighted `L¹`-simplex
`AIndex m q`, establishing level-set optimality of `AIndex m q`. -/
lemma minimalTaylorCone_subset_AIndex (m q : ℕ) (Bset : Finset (Fin m → ℕ)) :
    minimalTaylorCone m q Bset ⊆ AIndex m q := by
  intro p hp
  exact (mem_minimalTaylorCone_iff.mp hp).1

/-- Whenever `0 ∈ Bset`, `minimalTaylorCone m q Bset` coincides identically with Pasten's weighted
`L¹`-simplex `AIndex m q`. -/
theorem minimalTaylorCone_eq_AIndex_of_zero_mem {m q : ℕ} {Bset : Finset (Fin m → ℕ)}
    (h0 : (0 : Fin m → ℕ) ∈ Bset) :
    minimalTaylorCone m q Bset = AIndex m q := by
  apply Finset.Subset.antisymm (minimalTaylorCone_subset_AIndex m q Bset)
  intro p hp
  exact mem_minimalTaylorCone_iff.mpr ⟨hp, 0, h0, fun _ => Nat.zero_le _⟩

/-- **Algebraic Necessity of `minimalTaylorCone` over Characteristic-Zero Fields**:
Suppose `K` is a characteristic-zero field, `2 ≤ m`, `q` is prime, and `v : Fin m → ℤ` satisfies
`2 * |v i| ≤ m * q` and `v i ≡ i (mod m)`. Let `Bset : Finset (Fin m → ℕ)` and
`Aset ⊆ AIndex m q`.
If for every `β ∈ Bset`, `Aset` spans a row combination reducing `pastenRowC` on `gridV m q v`
to its high-weight (`≥ paramD m q`) Taylor remainder `tailBinomSet m q β` (even at the single
specialization `z_tilde = 2`, `ϖ_i = 2`, `ρ_star = 1`, `ρ_i = 1`), then
`minimalTaylorCone m q Bset ⊆ Aset`. -/
theorem minimalTaylorCone_subset_of_row_reduction {K : Type*} [Field K] [CharZero K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v i = (i.val : ℤ) + (m : ℤ) * n_i)
    {Bset : Finset (Fin m → ℕ)} {Aset : Finset (ℕ × (Fin m → ℕ))}
    (hA_sub : Aset ⊆ AIndex m q)
    (hcancel : ∀ β ∈ Bset, ∃ c : (ℕ × (Fin m → ℕ)) → K,
      ∀ s ∈ gridV m q v,
        pastenRowC m q (2 : K) (fun _ => (2 : K)) (1 : K) (fun _ => (1 : K)) β s -
          ((2 : K) ^ (∑ i : Fin m, β i)) * ∑ p ∈ Aset, c p * pastenRowA m q p s =
        ((2 : K) ^ (∑ i : Fin m, β i)) *
          ∑ p ∈ tailBinomSet m q β,
            pastenRowA m q p s * (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K))) :
    minimalTaylorCone m q Bset ⊆ Aset := by
  intro p₀ hp₀
  rcases mem_minimalTaylorCone_iff.mp hp₀ with ⟨hp₀_A, β, hβ, hβ_le⟩
  obtain ⟨c, hc⟩ := hcancel β hβ
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hq2 : 2 ≤ q := hq.two_le
  have h2pow_ne : ((2 : K) ^ (∑ i : Fin m, β i)) ≠ 0 :=
    pow_ne_zero _ two_ne_zero
  let Low : Finset (ℕ × (Fin m → ℕ)) :=
    (AIndex m q).filter fun p => ∀ i : Fin m, β i ≤ p.2 i
  have htail_sub : tailBinomSet m q β ⊆ fullBinomSet m q β :=
    Finset.filter_subset _ _
  have hsdiff_eq : fullBinomSet m q β \ tailBinomSet m q β = Low := by
    ext p
    dsimp only [Low]
    rw [Finset.mem_sdiff, Finset.mem_filter, ← mem_AIndex_and_le_iff_mem_full_not_tail hq1 β p]
  let coeff : (ℕ × (Fin m → ℕ)) → K := fun p =>
    (if ∀ i : Fin m, β i ≤ p.2 i then (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) else 0) -
      (if p ∈ Aset then c p else 0)
  have heval : ∀ s ∈ gridV m q v,
      ∑ p ∈ AIndex m q, coeff p * (intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : K) = 0 := by
    intro s hsV
    have hsS : s ∈ gridS m q v := Finset.mem_union_left _ hsV
    have hexp := pastenRowC_eq_binomial_sum hm hq2 hv (2 : K) (fun _ => (2 : K))
      (one_ne_zero (α := K)) (fun _ => (1 : K)) β hsS
    have hpref :
        (1 : K) ^ (paramK m q - ∑ i : Fin m, β i) * (∏ i : Fin m, (2 : K) ^ β i) =
          (2 : K) ^ (∑ i : Fin m, β i) := by
      rw [one_pow, one_mul, Finset.prod_pow_eq_pow_sum]
    have hsum_simp :
        (∑ p ∈ fullBinomSet m q β,
          pastenRowA m q p s * (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
            ((2 : K) - 1) ^ p.1 *
            (∏ i : Fin m, ((1 : K) * (2 : K) / (1 : K) - 1) ^ (p.2 i - β i))) =
        ∑ p ∈ fullBinomSet m q β,
          pastenRowA m q p s * (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have h21 : ((2 : K) - 1) = 1 := by norm_num
      have h121 : ((1 : K) * (2 : K) / (1 : K) - 1) = 1 := by norm_num
      rw [h21, h121, one_pow, mul_one]
      simp
    rw [hpref, hsum_simp] at hexp
    have hsplit :
        (∑ p ∈ fullBinomSet m q β,
          pastenRowA m q p s * (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K))) =
        (∑ p ∈ Low,
          pastenRowA m q p s * (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K))) +
        (∑ p ∈ tailBinomSet m q β,
          pastenRowA m q p s * (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K))) := by
      rw [← hsdiff_eq, Finset.sum_sdiff_eq_sub htail_sub]
      ring
    have hcs := hc s hsV
    rw [hexp, hsplit, mul_add] at hcs
    have hlow_eq_Aset :
        (∑ p ∈ Low,
          pastenRowA m q p s * (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K))) =
        ∑ p ∈ Aset, c p * pastenRowA m q p s := by
      apply mul_left_cancel₀ h2pow_ne
      linear_combination hcs
    have hLow_A :
        (∑ p ∈ Low,
          pastenRowA m q p s * (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K))) =
        ∑ p ∈ AIndex m q,
          (if ∀ i : Fin m, β i ≤ p.2 i then
            (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) else 0) *
            pastenRowA m q p s := by
      dsimp only [Low]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hle : ∀ i : Fin m, β i ≤ p.2 i
      · simp [hle, mul_comm]
      · simp [hle]
    have hAset_A :
        (∑ p ∈ Aset, c p * pastenRowA m q p s) =
          ∑ p ∈ AIndex m q, (if p ∈ Aset then c p else 0) * pastenRowA m q p s := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfilt : (AIndex m q).filter (fun p => p ∈ Aset) = Aset := by
        ext p
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hp => hA_sub hp
      rw [hfilt]
    rw [hLow_A, hAset_A] at hlow_eq_Aset
    have hdiff0 :
        ∑ p ∈ AIndex m q, coeff p * pastenRowA m q p s = 0 := by
      dsimp only [coeff]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, hlow_eq_Aset, sub_self]
    rw [← hdiff0]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pastenRowA_eq_intBinomBasis hm hq2 hv p hsS]
  have hzero_all := weighted_binomial_eval_eq_zero hm hq hv hv_mod heval
  have hp₀_zero := hzero_all p₀ hp₀_A
  dsimp only [coeff] at hp₀_zero
  by_contra hnot_mem
  simp only [hβ_le, implies_true, hnot_mem, ↓reduceIte, sub_zero] at hp₀_zero
  have hprod_pos : 0 < ∏ i : Fin m, Nat.choose (p₀.2 i) (β i) :=
    Finset.prod_pos fun i _ => Nat.choose_pos (hβ_le i)
  have hcast_eq :
      (∏ i : Fin m, (Nat.choose (p₀.2 i) (β i) : K)) =
        ((∏ i : Fin m, Nat.choose (p₀.2 i) (β i) : ℕ) : K) := by
    push_cast
    rfl
  rw [hcast_eq] at hp₀_zero
  exact Nat.cast_ne_zero.mpr hprod_pos.ne' hp₀_zero

/-! ## Section 3: Markov–Simplicial Exponential Row-Ratio Bound and Saddle-Point Barrier -/

/-- Normalized average `Q`-adic valuation gain
`α(Bset) = (∑_{β ∈ Bset} (D - ∑_i β_i)) / (D * #Bset) ∈ (0, 1]` per shifted row of `Bset`. -/
noncomputable def avgValuationGain (m q : ℕ) (Bset : Finset (Fin m → ℕ)) : ℝ :=
  (∑ β ∈ Bset, ((paramD m q : ℝ) - ∑ i : Fin m, (β i : ℝ))) /
    ((paramD m q : ℝ) * (Bset.card : ℝ))

lemma avgValuationGain_bounds {m q : ℕ} (hq : 1 ≤ q)
    {Bset : Finset (Fin m → ℕ)} (hB_ne : Bset.Nonempty)
    (hB_lt : ∀ β ∈ Bset, ∑ i : Fin m, β i < paramD m q) :
    0 < avgValuationGain m q Bset ∧ avgValuationGain m q Bset ≤ 1 := by
  set D := paramD m q
  have hD_pos : 0 < D := by
    dsimp only [D, paramD]
    exact Nat.mul_pos (Nat.succ_pos m) hq
  have hDr_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hcard_pos : (0 : ℝ) < (Bset.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB_ne
  unfold avgValuationGain
  constructor
  · refine div_pos ?_ (mul_pos hDr_pos hcard_pos)
    refine Finset.sum_pos (fun β hβ => ?_) hB_ne
    have hlt : (∑ i : Fin m, (β i : ℝ)) < (D : ℝ) := by
      have : ((∑ i : Fin m, β i : ℕ) : ℝ) < (D : ℝ) := by exact_mod_cast hB_lt β hβ
      simpa using this
    linarith
  · rw [div_le_one (mul_pos hDr_pos hcard_pos)]
    calc
      ∑ β ∈ Bset, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))
        ≤ ∑ _β ∈ Bset, (D : ℝ) := by
          refine Finset.sum_le_sum fun β _ => ?_
          have hnn : (0 : ℝ) ≤ ∑ i : Fin m, (β i : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
      _ = (D : ℝ) * (Bset.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Universal Markov–Simplicial Exponential Row-Ratio Bound**:
For **every** dimension `m ≥ 1`, prime scale `q ≥ 2`, arbitrary nonempty auxiliary multi-index
family `Bset ⊆ {β : Fin m → ℕ | ∑ β_i < paramD m q}`, and any base row set `Aset` containing
`minimalTaylorCone m q Bset`,
`(avgValuationGain m q Bset / 4) * Real.exp (avgValuationGain m q Bset * (m : ℝ) / 3) ≤
  (Aset.card : ℝ) / (Bset.card : ℝ)`. -/
theorem minimalTaylorCone_card_ratio_ge {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    {Bset : Finset (Fin m → ℕ)} (hB_ne : Bset.Nonempty)
    (hB_lt : ∀ β ∈ Bset, ∑ i : Fin m, β i < paramD m q)
    {Aset : Finset (ℕ × (Fin m → ℕ))} (hA_cone : minimalTaylorCone m q Bset ⊆ Aset) :
    let α := avgValuationGain m q Bset
    (α / 4) * Real.exp (α * (m : ℝ) / 3) ≤ (Aset.card : ℝ) / (Bset.card : ℝ) := by
  intro α
  have hq1 : 1 ≤ q := by omega
  obtain ⟨hα_pos, hα_le1⟩ := avgValuationGain_bounds hq1 hB_ne hB_lt
  set D := paramD m q
  have hD_ge4 : 4 ≤ D := by
    dsimp only [D, paramD]
    nlinarith
  have hDr_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hBcard_pos : (0 : ℝ) < (Bset.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB_ne
  let Bhigh : Finset (Fin m → ℕ) :=
    Bset.filter fun β => (α / 2) * (D : ℝ) ≤ (D : ℝ) - ∑ i : Fin m, (β i : ℝ)
  let Blow : Finset (Fin m → ℕ) :=
    Bset.filter fun β => ¬ ((α / 2) * (D : ℝ) ≤ (D : ℝ) - ∑ i : Fin m, (β i : ℝ))
  have hmarkov : (α / 2) * (Bset.card : ℝ) ≤ (Bhigh.card : ℝ) := by
    have hsum_eq :
        (∑ β ∈ Bset, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) =
          α * ((D : ℝ) * (Bset.card : ℝ)) := by
      dsimp only [α, avgValuationGain]
      exact (div_mul_cancel₀ _ (mul_pos hDr_pos hBcard_pos).ne').symm
    have hsplit :
        (∑ β ∈ Bset, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) =
          (∑ β ∈ Bhigh, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) +
            (∑ β ∈ Blow, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not Bset _ _).symm
    have hhigh_le :
        (∑ β ∈ Bhigh, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) ≤ (Bhigh.card : ℝ) * (D : ℝ) := by
      calc
        (∑ β ∈ Bhigh, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ)))
          ≤ ∑ _β ∈ Bhigh, (D : ℝ) := Finset.sum_le_sum fun β _ => by
              have : (0 : ℝ) ≤ ∑ i : Fin m, (β i : ℝ) :=
                Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              linarith
        _ = (Bhigh.card : ℝ) * (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlow_le :
        (∑ β ∈ Blow, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ))) ≤
          (Bset.card : ℝ) * ((α / 2) * (D : ℝ)) := by
      calc
        (∑ β ∈ Blow, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ)))
          ≤ ∑ _β ∈ Blow, ((α / 2) * (D : ℝ)) := Finset.sum_le_sum fun β hβ => by
              have hnot := (Finset.mem_filter.mp hβ).2
              linarith
        _ = (Blow.card : ℝ) * ((α / 2) * (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Bset.card : ℝ) * ((α / 2) * (D : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ Bset)
    have hcomb : (α / 2) * (Bset.card : ℝ) * (D : ℝ) ≤ (Bhigh.card : ℝ) * (D : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hcomb hDr_pos
  let C_ceil : ℕ := Nat.ceil ((α / 2) * (D : ℝ))
  have hC_pos : 1 ≤ C_ceil :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hC_le : C_ceil ≤ D - 1 := by
    have hhalf : (α / 2) * (D : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by
      have hD4_r : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge4
      have hsub_cast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub_cast]
      nlinarith
    exact Nat.ceil_le.mpr hhalf
  let L : ℕ := C_ceil - 1
  let B_cap : ℕ := D - 1 - L
  have hBL_eq : B_cap + L = D - 1 := by
    dsimp only [B_cap, L]
    omega
  have hBhigh_sub : Bhigh ⊆ simplexLe m B_cap := by
    intro β hβ
    have hfilt := (Finset.mem_filter.mp hβ).2
    have hβ_lt : ∑ i : Fin m, β i < D := hB_lt β (Finset.mem_filter.mp hβ).1
    have hdiff_cast :
        ((D - ∑ i : Fin m, β i : ℕ) : ℝ) = (D : ℝ) - ∑ i : Fin m, (β i : ℝ) := by
      rw [Nat.cast_sub hβ_lt.le, Nat.cast_sum]
    have hceil_le : C_ceil ≤ D - ∑ i : Fin m, β i :=
      Nat.ceil_le.mpr (hdiff_cast ▸ hfilt)
    rw [mem_simplexLe]
    dsimp only [B_cap, L]
    omega
  have hinj_cone :
      (multiIndexAdd Bhigh (simplexLe m L)).card ≤ (minimalTaylorCone m q Bset).card := by
    refine Finset.card_le_card_of_injOn (fun ν => ((0 : ℕ), ν))
      (fun ν hν => ?_)
      (fun _ _ _ _ heq => (Prod.mk.inj heq).2)
    rw [Finset.mem_coe] at hν ⊢
    rcases mem_multiIndexAdd.mp hν with ⟨β, hβ_high, η, hη, rfl⟩
    rw [mem_minimalTaylorCone_iff]
    refine ⟨?_, β, (Finset.mem_filter.mp hβ_high).1, fun i => Nat.le_add_right (β i) (η i)⟩
    rw [mem_AIndex_iff hq1]
    have hβ_le := mem_simplexLe.mp (hBhigh_sub hβ_high)
    have hη_le := mem_simplexLe.mp hη
    simp only [mul_zero, zero_add, Pi.add_apply, Finset.sum_add_distrib]
    omega
  have hA_ge_add : (multiIndexAdd Bhigh (simplexLe m L)).card ≤ Aset.card :=
    hinj_cone.trans (Finset.card_le_card hA_cone)
  have hexp_nat := card_add_simplex_mul_pow_ge (L := L) hBhigh_sub
  rw [hBL_eq] at hexp_nat
  have hexp_real :
      (Bhigh.card : ℝ) * ((D - 1 + m : ℕ) : ℝ) ^ m ≤
        (Aset.card : ℝ) * ((B_cap + m : ℕ) : ℝ) ^ m := by
    have h1 : (Bhigh.card : ℝ) * ((D - 1 + m : ℕ) : ℝ) ^ m ≤
        ((multiIndexAdd Bhigh (simplexLe m L)).card : ℝ) * ((B_cap + m : ℕ) : ℝ) ^ m := by
      exact_mod_cast hexp_nat
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA_ge_add) (by positivity))
  have hBm_pos : (0 : ℝ) < ((B_cap + m : ℕ) : ℝ) := by
    have : 0 < B_cap + m := by omega
    exact_mod_cast this
  have hDm_pos : (0 : ℝ) < ((D - 1 + m : ℕ) : ℝ) := by
    have : 0 < D - 1 + m := by omega
    exact_mod_cast this
  let u : ℝ := (L : ℝ) / ((D - 1 + m : ℕ) : ℝ)
  have h1_sub_u : 1 - u = ((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ) := by
    dsimp only [u]
    rw [sub_div' hDm_pos.ne', one_mul]
    congr 1
    have hnat : B_cap + m + L = D - 1 + m := by omega
    have hcast : ((B_cap + m : ℕ) : ℝ) + (L : ℝ) = ((D - 1 + m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hratio_le_exp :
      (((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) * u) := by
    have hle : ((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ) ≤ Real.exp (-u) := by
      rw [← h1_sub_u]
      have h := Real.add_one_le_exp (-u)
      linarith
    calc
      (((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ)) ^ m
        ≤ (Real.exp (-u)) ^ m := pow_le_pow_left₀ (by positivity) hle m
      _ = Real.exp (-(m : ℝ) * u) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hexp_mu_le :
      Real.exp ((m : ℝ) * u) * (Bhigh.card : ℝ) ≤ (Aset.card : ℝ) := by
    have hdiv :
        (Bhigh.card : ℝ) ≤
          (Aset.card : ℝ) * (((B_cap + m : ℕ) : ℝ) / ((D - 1 + m : ℕ) : ℝ)) ^ m := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hDm_pos m)]
      exact hexp_real
    have h1 := hdiv.trans (mul_le_mul_of_nonneg_left hratio_le_exp (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((m : ℝ) * u)).le
    have hexp1 : Real.exp ((m : ℝ) * u) * Real.exp (-(m : ℝ) * u) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hcancel :
        Real.exp ((m : ℝ) * u) * ((Aset.card : ℝ) * Real.exp (-(m : ℝ) * u)) =
          (Aset.card : ℝ) := by
      rw [show Real.exp ((m : ℝ) * u) * ((Aset.card : ℝ) * Real.exp (-(m : ℝ) * u)) =
        (Aset.card : ℝ) * (Real.exp ((m : ℝ) * u) * Real.exp (-(m : ℝ) * u)) by ring,
        hexp1, mul_one]
    rwa [hcancel] at hmul
  have hmu_ge : α * (m : ℝ) / 3 - 1 / 2 ≤ (m : ℝ) * u := by
    have hL_ge : (α / 2) * (D : ℝ) - 1 ≤ (L : ℝ) := by
      have hC_ge : (α / 2) * (D : ℝ) ≤ (C_ceil : ℝ) := Nat.le_ceil _
      have hL_cast : (L : ℝ) = (C_ceil : ℝ) - 1 := by
        dsimp only [L]
        rw [Nat.cast_sub hC_pos, Nat.cast_one]
      linarith
    have hD_ge_2m : 2 * (m + 1) ≤ D := by
      dsimp only [D, paramD]
      nlinarith
    have hDm_le : ((D - 1 + m : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (D : ℝ) := by
      have hnat : 2 * (D - 1 + m) ≤ 3 * D := by omega
      have hcast : (2 : ℝ) * ((D - 1 + m : ℕ) : ℝ) ≤ 3 * (D : ℝ) := by exact_mod_cast hnat
      linarith
    have hm_div_le : (m : ℝ) / ((D - 1 + m : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hDm_pos]
      have hnat : 2 * m ≤ D - 1 + m := by omega
      have hcast : (2 : ℝ) * (m : ℝ) ≤ ((D - 1 + m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hmain_div :
        α * (m : ℝ) / 3 ≤ (m : ℝ) * ((α / 2) * (D : ℝ)) / ((D - 1 + m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hDm_pos]
      have h1 := mul_le_mul_of_nonneg_left hDm_le (by positivity : 0 ≤ α * (m : ℝ) / 3)
      linarith
    dsimp only [u]
    have hrw :
        (m : ℝ) * (((α / 2) * (D : ℝ) - 1) / ((D - 1 + m : ℕ) : ℝ)) ≤
          (m : ℝ) * ((L : ℝ) / ((D - 1 + m : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_ge hDm_pos.le) (Nat.cast_nonneg m)
    have hsplit_rhs :
        (m : ℝ) * (((α / 2) * (D : ℝ) - 1) / ((D - 1 + m : ℕ) : ℝ)) =
          (m : ℝ) * ((α / 2) * (D : ℝ)) / ((D - 1 + m : ℕ) : ℝ) -
            (m : ℝ) / ((D - 1 + m : ℕ) : ℝ) := by
      ring
    linarith
  have hexp_half : (1 / 2 : ℝ) * Real.exp (α * (m : ℝ) / 3) ≤ Real.exp ((m : ℝ) * u) := by
    have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      linarith
    calc
      (1 / 2 : ℝ) * Real.exp (α * (m : ℝ) / 3)
        ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (α * (m : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hhalf_le (Real.exp_pos _).le
      _ = Real.exp (α * (m : ℝ) / 3 - 1 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp ((m : ℝ) * u) := Real.exp_le_exp.mpr hmu_ge
  rw [le_div_iff₀ hBcard_pos]
  calc
    (α / 4) * Real.exp (α * (m : ℝ) / 3) * (Bset.card : ℝ)
      = ((1 / 2 : ℝ) * Real.exp (α * (m : ℝ) / 3)) * ((α / 2) * (Bset.card : ℝ)) := by ring
    _ ≤ Real.exp ((m : ℝ) * u) * (Bhigh.card : ℝ) :=
        mul_le_mul hexp_half hmarkov (by positivity) (Real.exp_pos _).le
    _ ≤ (Aset.card : ℝ) := hexp_mu_le

/-- **Saddle-Point `Ω(W / log W)` Lower Bound Under Cone Inclusion and Fixed-Cost Determinant Balance**:
Let `c₀ > 0` and `W ≥ 16`. For any `m ≥ 1`, `q ≥ 2`, nonempty `Bset ⊆ {β : Fin m → ℕ | ∑ β_i < paramD m q}`,
row set `Aset` satisfying `minimalTaylorCone m q Bset ⊆ Aset`, `t ≥ 0`, and `G_net > 0` with
`W ≤ t + G_net`, if `(t + G_net) / (m + 1) + c₀ * (#Aset / #Bset) ≤ avgValuationGain m q Bset * G_net`,
then `min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_net`. -/
theorem single_center_saddle_point_barrier
    {c₀ W t G_net : ℝ} (hc₀ : 0 < c₀) (hW : 16 ≤ W) (ht : 0 ≤ t) (hG_pos : 0 < G_net)
    (hW_tot : W ≤ t + G_net)
    {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    {Bset : Finset (Fin m → ℕ)} (hB_ne : Bset.Nonempty)
    (hB_lt : ∀ β ∈ Bset, ∑ i : Fin m, β i < paramD m q)
    {Aset : Finset (ℕ × (Fin m → ℕ))} (hA_cone : minimalTaylorCone m q Bset ⊆ Aset)
    (hcontra :
      (t + G_net) / ((m : ℝ) + 1) + c₀ * ((Aset.card : ℝ) / (Bset.card : ℝ)) ≤
        avgValuationGain m q Bset * G_net) :
    min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤ G_net := by
  set α := avgValuationGain m q Bset
  obtain ⟨hα_pos, _⟩ := avgValuationGain_bounds (by omega : 1 ≤ q) hB_ne hB_lt
  have hratio := minimalTaylorCone_card_ratio_ge hm hq hB_ne hB_lt hA_cone
  dsimp only at hratio
  have hW_pos : 0 < W := by linarith
  have hexp_half_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      linarith
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc
        (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hlogW_ge2 : 2 ≤ Real.log W := by
    rw [Real.le_log_iff_exp_le hW_pos]
    have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half_le2 4).trans (by linarith)
  have hlogW_pos : 0 < Real.log W := by linarith
  have hWdiv_pos : 0 < W / Real.log W := div_pos hW_pos hlogW_pos
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set u : ℝ := α * (m : ℝ) / 3
  have hu_pos : 0 < u := by positivity
  have hbound1 : W / (6 * u) ≤ G_net := by
    have h1 : W / ((m : ℝ) + 1) ≤ α * G_net := by
      have hratio_nn : 0 ≤ c₀ * ((Aset.card : ℝ) / (Bset.card : ℝ)) := by positivity
      have hdiv_le : W / ((m : ℝ) + 1) ≤ (t + G_net) / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right hW_tot (by positivity)
      linarith
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have h2 : W / (2 * (m : ℝ)) ≤ W / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hW_pos.le (by positivity) hm1_le
    have h3 : W / (2 * (m : ℝ)) ≤ (3 * u / (m : ℝ)) * G_net := by
      have hα_eq : α = 3 * u / (m : ℝ) := by
        dsimp only [u]
        field_simp [hm_pos.ne']
      rw [← hα_eq]
      exact h2.trans h1
    rw [div_le_iff₀ (by positivity)]
    have hm3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (m : ℝ))
    have hlhs : 2 * (m : ℝ) * (W / (2 * (m : ℝ))) = W :=
      mul_div_cancel₀ W (by positivity)
    have hrhs : 2 * (m : ℝ) * ((3 * u / (m : ℝ)) * G_net) = G_net * (6 * u) := by
      field_simp [hm_pos.ne']
      ring
    rwa [hlhs, hrhs] at hm3
  have hbound2 : (c₀ / 4) * Real.exp u ≤ G_net := by
    have h1 : c₀ * ((α / 4) * Real.exp u) ≤ α * G_net := by
      have hsh_nn : 0 ≤ (t + G_net) / ((m : ℝ) + 1) := by positivity
      have hm_r := mul_le_mul_of_nonneg_left hratio hc₀.le
      linarith
    have hrw : c₀ * ((α / 4) * Real.exp u) = α * ((c₀ / 4) * Real.exp u) := by ring
    rw [hrw] at h1
    exact le_of_mul_le_mul_left h1 hα_pos
  rcases le_or_gt u (Real.log (W / Real.log W)) with hu_le | hu_gt
  · have hlog_le : Real.log (W / Real.log W) ≤ Real.log W := by
      refine Real.log_le_log hWdiv_pos ?_
      exact div_le_self hW_pos.le (by linarith)
    have hu_le_logW : u ≤ Real.log W := hu_le.trans hlog_le
    calc
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W)
        ≤ (1 / 6 : ℝ) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hWdiv_pos.le
      _ = W / (6 * Real.log W) := by ring
      _ ≤ W / (6 * u) :=
          div_le_div_of_nonneg_left hW_pos.le (by positivity) (by linarith)
      _ ≤ G_net := hbound1
  · have hexp_gt : W / Real.log W < Real.exp u := by
      rw [← Real.exp_log hWdiv_pos]
      exact Real.exp_lt_exp.mpr hu_gt
    calc
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W)
        ≤ (c₀ / 4) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hWdiv_pos.le
      _ ≤ (c₀ / 4) * Real.exp u :=
          mul_le_mul_of_nonneg_left hexp_gt.le (by positivity)
      _ ≤ G_net := hbound2

end TruthMines.AbcSingleCenterPadeBarrier
