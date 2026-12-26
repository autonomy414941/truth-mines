module

public import TruthMines.Results.TorusPolynomialBounds.PolynomialNullspace

/-!
# Symmetric Torus Polynomial Error-Degree Trade-Offs for `AND_n` via Monic Convolution

Establishes unconditional small-error degree lower bounds for symmetric torus polynomial
approximations of `AND_n` (`boolAnd n`) without relying on the false Conjecture 4 of Krishan and
Vishwanathan (`arXiv:2607.12346`, Section 5.1):

1. **Binomial-moment `{0, 1}`-pigeonhole** (`exists_monic_pm1_nullspace_poly`): applies the
   pigeonhole principle to `{0, 1}`-vectors to construct a nonzero difference polynomial
   `F₁ ∈ ℤ[X]` of degree `q ≤ m` divisible by `(1 - X)^(d₀ + 1)` with ternary coefficients
   `F₁.coeff k ∈ {-1, 0, 1}` for all `k` (so its nonzero leading coefficient is `±1`, and becomes
   `F₁.coeff q = 1` after sign normalization) and `‖F₁‖₁ ≤ m + 1` whenever
   `∏_{j=0}^{d₀} (C(m + 1, j + 1) + 1) < 2^(m + 1)` (in particular whenever
   `(m + 2)^((d₀ + 1)^2) < 2^(m + 1)`).
2. **Monic `R`-fold convolution amplification** (`exists_amplified_monic_nullspace`): for any `R`
   with `R * m ≤ n` and `d + 1 ≤ R * (d₀ + 1)`, the polynomial `Q(X) = F₁(X)^R * X^(n - R * q)` is
   divisible by `((1 - X)^(d₀ + 1))^R = (1 - X)^(R * (d₀ + 1))`, preserves exact endpoint
   `Q.coeff n = 1` (bypassing Conjecture 4), and satisfies `‖Q‖₁ ≤ (m + 1)^R`.
3. **Kernel-checked trade-offs and explicit uniform dyadic family**:
   - `not_isSymmetricTorusApprox_boolAnd_general` and `not_isSymmetricTorusApprox_boolAnd_tradeoff`
     rule out `IsSymmetricTorusApprox (boolAnd n) d ε` whenever the block parameters `(m, d₀, R)`
     satisfy `(m + 2)^((d₀ + 1)^2) < 2^(m + 1)`, `R * m ≤ n`, `d + 1 ≤ R * (d₀ + 1)`, and
     `2 * ε * (m + 1)^R < 1`.
   - `not_isSymmetricTorusApprox_boolAnd_dyadic_family` instantiates `(m, d₀) = (4 s 2^(2 s), 2^s - 1)`
     explicitly across all `s ≥ 4` and `R ≥ 1` (where `2^s > 3 * s + 2`, so every `(s, R)` instance
     exceeds the unrestricted degree threshold of Theorem 1.3), proving in Lean that for every
     `n ≥ 4 * R * s * 2^(2 * s)` and `0 ≤ ε` with `2 * ε * 2^((3 * s + 2) * R) < 1`, no symmetric
     torus polynomial of degree `≤ R * 2^s - 1` can `ε`-approximate `boolAnd n`.

**Context and matched-scale asymptotic interpretation (partial progress on Krishan–Vishwanathan §5.1):**
Bhrushundi, Hosseini, Lovett, and Rao (*ITCS 2019*, Corollary 23) proved
`deg^{sym}_{𝕋, Θ(1/N)}(MAJORITY_N) = Ω(√(N / log N))`, and Krishan and Vishwanathan
(`arXiv:2607.12346`, Theorems 1.2 and 1.4) proved `Ω(√(n / log n))` at `ε = 1 / (20 n)` for both
`MAJORITY_n` and `AND_n`, plus `deg^{sym}_{𝕋, ε}(MAJORITY_n) = Ω(√(n log^r n))` for
`ε ≤ 2^(-Ω(log^(r+1) n))` (Theorem 5.8, which equals `Ω(√(n log(1/ε) / log n))` at the threshold
scale `log(1/ε) = Θ(log^(r+1) n)`). In Section 5.1, Krishan and Vishwanathan noted that they could
not prove the odd-endpoint property (Conjecture 4) needed to obtain the analogous small-error
lower bound for `AND_n`.

Along matched parameter scales `n = Θ(R * s * 2^(2 * s))` and `log₂(1/ε) = Θ(R * s)` with `s ≥ 4`
and `1 ≤ R ≤ 2^(O(s))` (so `log₂ n = Θ(s)`), the ruled-out degree `R * 2^s - 1` in
`not_isSymmetricTorusApprox_boolAnd_dyadic_family` scales as `Θ(√(n log(1/ε)) / log n)`. More
generally, for any `(n, ε)` with `0 < ε` and `L := log₂(1 / (2 ε))` in the range
`(3 / 2) log₂ n + 2 < L ≤ (3 / 1024) n`, setting `s = ⌊(1 / 2) log₂((3 / 4) n / L)⌋ ≥ 4` and
`R = ⌈L / (3 * s + 2)⌉ - 1 ≥ 1` satisfies `(3 * s + 2) * R < L` (so `2 * ε * 2^((3 * s + 2) * R) < 1`)
and `4 * R * s * 2^(2 * s) < (4 * s / (3 * s + 2)) * L * ((3 / 4) n / L) ≤ n`, yielding the prose
consequence `deg^{sym}_{𝕋, ε}(AND_n) = Ω(√(n L) / log(n / L)) ≥ Ω(√(n log(1/ε)) / log n)` on that
range (whereas for `L > (3 / 1024) n`, Theorem 1.3 of `arXiv:2607.12346` already gives
`Ω(min(n, L)) = Ω(n)`). In particular, at `log(1/ε) = Θ(log^(r+1) n)` for any fixed `r ≥ 1`
(corresponding to `R = s^r`), this gives `Ω(√(n log^(r-1) n))` (already `Ω(√n)` at `r = 1`),
improving on Theorem 1.4's `Ω(√(n / log n))` bound whenever `ω(log n) ≤ log(1/ε) ≤ (3 / 1024) n`,
while leaving a `√(log n)` factor gap relative to Theorem 5.8's `MAJORITY_n` bound `Ω(√(n log^r n))`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TorusPolynomialBounds

open Polynomial

/-! ## Hockey-stick moment bound and mixed-radix pigeonhole encoding -/

lemma sum_range_choose_bottom (m j : ℕ) :
    (∑ i ∈ Finset.range (m + 1), Nat.choose i j) = Nat.choose (m + 1) (j + 1) := by
  induction m with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      simp [Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (by omega : 1 < j + 1 + 1)]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

lemma sum_subset_choose_le (m j : ℕ) (S : Finset (Fin (m + 1))) :
    (∑ i ∈ S, Nat.choose i.1 j) ≤ Nat.choose (m + 1) (j + 1) := by
  calc
    (∑ i ∈ S, Nat.choose i.1 j)
      ≤ ∑ i : Fin (m + 1), Nat.choose i.1 j :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ i ∈ Finset.range (m + 1), Nat.choose i j :=
        Fin.sum_univ_eq_sum_range (fun i => Nat.choose i j) (m + 1)
    _ = Nat.choose (m + 1) (j + 1) := sum_range_choose_bottom m j

/-- Product `∏_{j=0}^{k-1} (C(m + 1, j + 1) + 1)` bounding the number of distinct binomial-moment
tuples of degree `< k` achievable by `{0, 1}`-vectors of length `m + 1`. -/
def momentBound (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => momentBound m k * (Nat.choose (m + 1) (k + 1) + 1)

/-- Mixed-radix encoding of the first `k` binomial moments of `S ⊆ Fin (m + 1)`. -/
def encodeMoments (m : ℕ) (S : Finset (Fin (m + 1))) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      encodeMoments m S k * (Nat.choose (m + 1) (k + 1) + 1) + ∑ i ∈ S, Nat.choose i.1 k

lemma encodeMoments_lt (m : ℕ) (S : Finset (Fin (m + 1))) (k : ℕ) :
    encodeMoments m S k < momentBound m k := by
  induction k with
  | zero => simp [encodeMoments, momentBound]
  | succ k ih =>
    simp only [encodeMoments, momentBound]
    have hrem : (∑ i ∈ S, Nat.choose i.1 k) < Nat.choose (m + 1) (k + 1) + 1 :=
      Nat.lt_succ_of_le (sum_subset_choose_le m k S)
    have hle : encodeMoments m S k + 1 ≤ momentBound m k := ih
    have hmul :
        (encodeMoments m S k + 1) * (Nat.choose (m + 1) (k + 1) + 1) ≤
          momentBound m k * (Nat.choose (m + 1) (k + 1) + 1) :=
      Nat.mul_le_mul_right _ hle
    linarith

lemma mul_add_inj_of_lt {B a₁ a₂ r₁ r₂ : ℕ} (hr₁ : r₁ < B) (hr₂ : r₂ < B)
    (hEq : a₁ * B + r₁ = a₂ * B + r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  have h1 : ¬ (a₁ < a₂) := by
    intro hlt
    have hmul : (a₁ + 1) * B ≤ a₂ * B := Nat.mul_le_mul_right B hlt
    linarith
  have h2 : ¬ (a₂ < a₁) := by
    intro hlt
    have hmul : (a₂ + 1) * B ≤ a₁ * B := Nat.mul_le_mul_right B hlt
    linarith
  have ha : a₁ = a₂ := by omega
  subst ha
  exact ⟨rfl, by omega⟩

lemma encodeMoments_eq_imp (m : ℕ) (S T : Finset (Fin (m + 1))) (k : ℕ)
    (hEq : encodeMoments m S k = encodeMoments m T k) :
    ∀ j < k, (∑ i ∈ S, Nat.choose i.1 j) = (∑ i ∈ T, Nat.choose i.1 j) := by
  induction k with
  | zero =>
    intro j hj; omega
  | succ k ih =>
    simp only [encodeMoments] at hEq
    have hB₁ : (∑ i ∈ S, Nat.choose i.1 k) < Nat.choose (m + 1) (k + 1) + 1 :=
      Nat.lt_succ_of_le (sum_subset_choose_le m k S)
    have hB₂ : (∑ i ∈ T, Nat.choose i.1 k) < Nat.choose (m + 1) (k + 1) + 1 :=
      Nat.lt_succ_of_le (sum_subset_choose_le m k T)
    obtain ⟨hprev, hlast⟩ := mul_add_inj_of_lt hB₁ hB₂ hEq
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih hprev j hlt
    · exact hlast

/-! ## Elementary polynomial bound on `momentBound` -/

lemma choose_le_pow_self (N r : ℕ) : Nat.choose N r ≤ N ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul := Nat.choose_mul (n := N) (s := r) (Nat.le_succ r)
    have hsub : r.succ - r = 1 := by omega
    rw [Nat.choose_succ_self_right, hsub, Nat.choose_one_right] at hmul
    calc
      Nat.choose N (r + 1)
        ≤ Nat.choose N (r + 1) * (r + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
      _ = Nat.choose N r * (N - r) := hmul
      _ ≤ N ^ r * N := Nat.mul_le_mul ih (Nat.sub_le N r)
      _ = N ^ (r + 1) := by rw [pow_succ]

lemma pow_add_one_le_succ_pow {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    N ^ s + 1 ≤ (N + 1) ^ s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction t with
  | zero => simp
  | succ t ih =>
    have hpos : 1 ≤ N ^ (1 + t) := Nat.one_le_pow _ _ hN
    calc
      N ^ (1 + (t + 1)) + 1
        = N ^ (1 + t) * N + 1 := by rw [← add_assoc, pow_succ]
      _ ≤ (N ^ (1 + t) + 1) * (N + 1) := by nlinarith
      _ ≤ (N + 1) ^ (1 + t) * (N + 1) := Nat.mul_le_mul_right _ ih
      _ = (N + 1) ^ (1 + (t + 1)) := by rw [← add_assoc, pow_succ]

lemma momentBound_le_pow (m d₀ : ℕ) :
    momentBound m (d₀ + 1) ≤ (m + 2) ^ ((d₀ + 1) * (d₀ + 1)) := by
  suffices h : ∀ k ≤ d₀ + 1, momentBound m k ≤ (m + 2) ^ ((d₀ + 1) * k) from
    h (d₀ + 1) le_rfl
  intro k hk
  induction k with
  | zero => simp [momentBound]
  | succ k ih =>
    simp only [momentBound]
    have hprev : momentBound m k ≤ (m + 2) ^ ((d₀ + 1) * k) := ih (by omega)
    have hterm : Nat.choose (m + 1) (k + 1) + 1 ≤ (m + 2) ^ (d₀ + 1) := by
      calc
        Nat.choose (m + 1) (k + 1) + 1
          ≤ (m + 1) ^ (k + 1) + 1 := Nat.add_le_add_right (choose_le_pow_self (m + 1) (k + 1)) 1
        _ ≤ (m + 2) ^ (k + 1) := pow_add_one_le_succ_pow (by omega) (by omega)
        _ ≤ (m + 2) ^ (d₀ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      momentBound m k * (Nat.choose (m + 1) (k + 1) + 1)
        ≤ (m + 2) ^ ((d₀ + 1) * k) * (m + 2) ^ (d₀ + 1) := Nat.mul_le_mul hprev hterm
      _ = (m + 2) ^ ((d₀ + 1) * (k + 1)) := by rw [← pow_add, Nat.mul_succ]

/-! ## Existence of a monic `{-1, 0, 1}`-nullspace polynomial and `R`-fold amplification -/

/-- `{0, 1}`-subset pigeonhole on binomial moments: produces a nonzero difference polynomial
`F₁ ∈ ℤ[X]` of degree `q ≤ m` divisible by `(1 - X)^(d₀ + 1)` whose coefficients all lie in
`{-1, 0, 1}` (so its nonzero leading coefficient is `±1` and becomes `1` after sign flip), with
`‖F₁‖₁ ≤ m + 1`. -/
lemma exists_monic_pm1_nullspace_poly {m d₀ : ℕ}
    (hcard : momentBound m (d₀ + 1) < 2 ^ (m + 1)) :
    ∃ (F₁ : Polynomial ℤ) (q : ℕ),
      q ≤ m ∧
      (1 - X : Polynomial ℤ) ^ (d₀ + 1) ∣ F₁ ∧
      (∀ k : ℕ, F₁.coeff k = 0 ∨ F₁.coeff k = 1 ∨ F₁.coeff k = -1) ∧
      F₁.coeff q = 1 ∧
      (∀ k > q, F₁.coeff k = 0) ∧
      polyL1Norm F₁ ≤ (m + 1 : ℤ) := by
  let Pset : Finset (Finset (Fin (m + 1))) := (Finset.univ : Finset (Fin (m + 1))).powerset
  let Tset : Finset ℕ := Finset.range (momentBound m (d₀ + 1))
  have hPcard : Pset.card = 2 ^ (m + 1) := by
    simp [Pset]
  have hTcard : Tset.card = momentBound m (d₀ + 1) := by
    simp [Tset]
  have hnot_inj :
      ¬ Set.InjOn (fun S : Finset (Fin (m + 1)) => encodeMoments m S (d₀ + 1)) Pset := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn
      (s := Pset) (t := Tset)
      (f := fun S => encodeMoments m S (d₀ + 1))
      (fun S _ => Finset.mem_range.mpr (encodeMoments_lt m S (d₀ + 1)))
      hinj
    omega
  unfold Set.InjOn at hnot_inj
  push Not at hnot_inj
  obtain ⟨S, _, T, _, henc, hST⟩ := hnot_inj
  have hmom := encodeMoments_eq_imp m S T (d₀ + 1) henc
  let δ : Fin (m + 1) → ℤ :=
    fun i => (if i ∈ S then (1 : ℤ) else 0) - (if i ∈ T then (1 : ℤ) else 0)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hST
    ext i
    have hi := congrFun h0 i
    dsimp [δ] at hi
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all
  have hδ_pm1 : ∀ i : Fin (m + 1), δ i = 0 ∨ δ i = 1 ∨ δ i = -1 := by
    intro i; dsimp [δ]; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
  have hδ_l1 : l1Norm δ ≤ (m + 1 : ℤ) := by
    unfold l1Norm
    calc
      (∑ i : Fin (m + 1), |δ i|)
        ≤ ∑ _i : Fin (m + 1), (1 : ℤ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rcases hδ_pm1 i with h | h | h <;> simp [h]
      _ = (m + 1 : ℤ) := by simp
  have hδ_null : InSymNullspace m d₀ δ := by
    intro j
    have hj := hmom j.1 j.2
    have hsplit :
        (∑ i : Fin (m + 1), (Nat.choose i.1 j.1 : ℤ) * δ i) =
          (∑ i ∈ S, (Nat.choose i.1 j.1 : ℤ)) - (∑ i ∈ T, (Nat.choose i.1 j.1 : ℤ)) := by
      simp only [δ, mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      · simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_univ_mem]
      · simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_univ_mem]
    rw [hsplit]
    have hjZ : (∑ i ∈ S, (Nat.choose i.1 j.1 : ℤ)) = ∑ i ∈ T, (Nat.choose i.1 j.1 : ℤ) := by
      exact_mod_cast hj
    linarith
  let F₀ : Polynomial ℤ := polyOfVec δ
  have hF₀_ne : F₀ ≠ 0 := (polyOfVec_eq_zero_iff δ).not.mpr hδ_ne
  have hF₀_dvd : (1 - X : Polynomial ℤ) ^ (d₀ + 1) ∣ F₀ :=
    (inSymNullspace_iff_one_sub_X_pow_dvd δ).mp hδ_null
  let q : ℕ := F₀.natDegree
  have hq_le : q ≤ m := by
    by_contra hgt
    have h0 : F₀.coeff q = 0 := coeff_polyOfVec_gt δ (by omega)
    exact leadingCoeff_ne_zero.mpr hF₀_ne h0
  have hlc_ne : F₀.coeff q ≠ 0 := leadingCoeff_ne_zero.mpr hF₀_ne
  have hlc_pm1 : F₀.coeff q = 1 ∨ F₀.coeff q = -1 := by
    have hcq : F₀.coeff q = δ ⟨q, Nat.lt_succ_of_le hq_le⟩ := by
      simp [F₀, coeff_polyOfVec, Nat.lt_succ_of_le hq_le]
    rcases hδ_pm1 ⟨q, Nat.lt_succ_of_le hq_le⟩ with h | h | h
    · exfalso; exact hlc_ne (hcq.trans h)
    · exact Or.inl (hcq.trans h)
    · exact Or.inr (hcq.trans h)
  let F₁ : Polynomial ℤ := if F₀.coeff q = 1 then F₀ else -F₀
  have hF₀_pm1 : ∀ k : ℕ, F₀.coeff k = 0 ∨ F₀.coeff k = 1 ∨ F₀.coeff k = -1 := by
    intro k
    dsimp [F₀]
    rw [coeff_polyOfVec]
    split_ifs with hk
    · exact hδ_pm1 ⟨k, hk⟩
    · exact Or.inl rfl
  refine ⟨F₁, q, hq_le, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [F₁]
    split_ifs
    · exact hF₀_dvd
    · exact dvd_neg.mpr hF₀_dvd
  · intro k
    dsimp [F₁]
    split_ifs
    · exact hF₀_pm1 k
    · rw [coeff_neg]
      rcases hF₀_pm1 k with h0 | h1 | hm1
      · exact Or.inl (by simp [h0])
      · exact Or.inr (Or.inr (by simp [h1]))
      · exact Or.inr (Or.inl (by simp [hm1]))
  · dsimp [F₁]
    rcases hlc_pm1 with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · intro k hk
    dsimp [F₁]
    have h0 : F₀.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hk
    split_ifs <;> simp [h0]
  · dsimp [F₁]
    have hnorm₀ : polyL1Norm F₀ ≤ (m + 1 : ℤ) := by
      simpa [F₀, polyL1Norm_polyOfVec] using hδ_l1
    split_ifs
    · exact hnorm₀
    · rwa [polyL1Norm_neg]

lemma coeff_pow_top_and_gt {F : Polynomial ℤ} {q : ℕ}
    (htop : F.coeff q = 1) (hgt : ∀ k > q, F.coeff k = 0) (R : ℕ) :
    (F ^ R).coeff (R * q) = 1 ∧ ∀ k > R * q, (F ^ R).coeff k = 0 := by
  induction R with
  | zero =>
    simp only [pow_zero, zero_mul]
    refine ⟨by simp, fun k hk => ?_⟩
    have hne : k ≠ 0 := by omega
    simp [coeff_one, hne]
  | succ R ih =>
    rw [pow_succ, Nat.succ_mul]
    refine ⟨?_, fun k hk => ?_⟩
    · have hmem : (R * q, q) ∈ Finset.antidiagonal (R * q + q) :=
        Finset.mem_antidiagonal.mpr rfl
      rw [coeff_mul, Finset.sum_eq_single (R * q, q)]
      · rw [ih.1, htop, mul_one]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        by_cases h1 : R * q < p.1
        · rw [ih.2 p.1 h1, zero_mul]
        · have hne1 : p.1 ≠ R * q := fun h1eq => hne (Prod.ext h1eq (by omega))
          rw [hgt p.2 (by omega), mul_zero]
      · intro hnot
        exact absurd hmem hnot
    · rw [coeff_mul]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : R * q < p.1
      · rw [ih.2 p.1 h1, zero_mul]
      · rw [hgt p.2 (by omega), mul_zero]

/-- Monic `R`-fold convolution amplification: produces `ψ ∈ nullspace(M̂(n, d)) ∩ ℤ^{n+1}` with
exact endpoint `ψ_n = 1` and `‖ψ‖₁ ≤ (m + 1)^R` for any `d + 1 ≤ R * (d₀ + 1)` (`R * m ≤ n`). -/
theorem exists_amplified_monic_nullspace {n m d₀ d R : ℕ}
    (hcard : momentBound m (d₀ + 1) < 2 ^ (m + 1))
    (hRm : R * m ≤ n) (hd : d + 1 ≤ R * (d₀ + 1)) :
    ∃ ψ : Fin (n + 1) → ℤ,
      InSymNullspace n d ψ ∧
      ψ ⟨n, Nat.lt_succ_self n⟩ = 1 ∧
      l1Norm ψ ≤ (m + 1 : ℤ) ^ R := by
  obtain ⟨F₁, q, hqm, hdvd₁, _, htop₁, hgt₁, hnorm₁⟩ :=
    exists_monic_pm1_nullspace_poly hcard
  have hRq_le : R * q ≤ n := (Nat.mul_le_mul_left R hqm).trans hRm
  let Q : Polynomial ℤ := F₁ ^ R * X ^ (n - R * q)
  have hdvdQ : (1 - X : Polynomial ℤ) ^ (d + 1) ∣ Q := by
    have h1 : (1 - X : Polynomial ℤ) ^ (d + 1) ∣ (1 - X : Polynomial ℤ) ^ ((d₀ + 1) * R) :=
      pow_dvd_pow _ (by rw [mul_comm]; exact hd)
    have h2 : (1 - X : Polynomial ℤ) ^ ((d₀ + 1) * R) ∣ F₁ ^ R := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hdvd₁ R
    exact (h1.trans h2).trans (dvd_mul_right _ _)
  obtain ⟨hpow_top, hpow_gt⟩ := coeff_pow_top_and_gt htop₁ hgt₁ R
  have hQ_deg : ∀ k > n, Q.coeff k = 0 := by
    intro k hk
    dsimp [Q]
    rw [mul_comm, coeff_X_pow_mul']
    split_ifs with hle
    · exact hpow_gt (k - (n - R * q)) (by omega)
    · rfl
  have hQ_top : Q.coeff n = 1 := by
    dsimp [Q]
    rw [mul_comm, coeff_X_pow_mul']
    have hle : n - R * q ≤ n := Nat.sub_le n (R * q)
    have hsub : n - (n - R * q) = R * q := by omega
    simp [hle, hsub, hpow_top]
  refine ⟨vecOfPoly n Q, inSymNullspace_vecOfPoly_of_dvd hdvdQ hQ_deg, ?_, ?_⟩
  · simpa [vecOfPoly] using hQ_top
  · rw [l1Norm_vecOfPoly Q hQ_deg]
    dsimp [Q]
    rw [polyL1Norm_mul_X_pow]
    exact (polyL1Norm_pow_le F₁ R).trans (pow_le_pow_left₀ (polyL1Norm_nonneg F₁) hnorm₁ R)

/-! ## Unconditional Symmetric Torus Error-Degree Trade-Offs for `AND_n` -/

/-- General symmetric torus polynomial error-degree lower bound for `boolAnd n` parameterized by
exact `momentBound m (d₀ + 1)` and `R`-fold amplification. -/
theorem not_isSymmetricTorusApprox_boolAnd_general {n m d₀ d R : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hcard : momentBound m (d₀ + 1) < 2 ^ (m + 1))
    (hRm : R * m ≤ n) (hd : d + 1 ≤ R * (d₀ + 1))
    (herr : 2 * ε * ((m + 1 : ℝ) ^ R) < 1) :
    ¬ IsSymmetricTorusApprox (boolAnd n) d ε := by
  obtain ⟨ψ, hψ, hlast, hl1⟩ := exists_amplified_monic_nullspace hcard hRm hd
  refine not_isSymmetricTorusApprox_boolAnd_of_odd_last_proof hψ (by rw [hlast]; exact odd_one) ?_
  have hl1R : (l1Norm ψ : ℝ) ≤ ((m + 1 : ℝ) ^ R) := by
    exact_mod_cast hl1
  have hmul : 2 * ε * (l1Norm ψ : ℝ) ≤ 2 * ε * ((m + 1 : ℝ) ^ R) :=
    mul_le_mul_of_nonneg_left hl1R (by linarith)
  linarith

/-- Closed-form parameterized symmetric torus polynomial error-degree trade-off for `boolAnd n`:
whenever `(m + 2)^((d₀ + 1)^2) < 2^(m + 1)`, `R * m ≤ n`, `d + 1 ≤ R * (d₀ + 1)`, and
`2 * ε * (m + 1)^R < 1`, no symmetric torus polynomial of total degree `≤ d` can `ε`-approximate
`boolAnd n`. -/
theorem not_isSymmetricTorusApprox_boolAnd_tradeoff_proof {n m d₀ d R : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hexp : (m + 2) ^ ((d₀ + 1) * (d₀ + 1)) < 2 ^ (m + 1))
    (hRm : R * m ≤ n) (hd : d + 1 ≤ R * (d₀ + 1))
    (herr : 2 * ε * ((m + 1 : ℝ) ^ R) < 1) :
    ¬ IsSymmetricTorusApprox (boolAnd n) d ε :=
  not_isSymmetricTorusApprox_boolAnd_general hε
    (lt_of_le_of_lt (momentBound_le_pow m d₀) hexp) hRm hd herr

lemma four_mul_add_two_le_two_pow {s : ℕ} (hs : 2 ≤ s) :
    4 * s + 2 ≤ 2 ^ (s + 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction t with
  | zero => decide
  | succ t ih =>
    have hexp : 2 + (t + 1) + 2 = (2 + t + 2) + 1 := by omega
    rw [hexp, pow_succ]
    omega

/-- Explicit closed-form uniform infinite family for `boolAnd n`: for every dyadic block scale
`s ≥ 4` (where `2^s > 3 * s + 2`), every convolution multiplicity `R ≥ 1`, every input length
`n ≥ 4 * R * s * 2^(2 * s)`, and every error `0 ≤ ε` satisfying `2 * ε * 2^((3 * s + 2) * R) < 1`,
no symmetric torus polynomial of total degree `≤ R * 2^s - 1` can `ε`-approximate `boolAnd n`. -/
theorem not_isSymmetricTorusApprox_boolAnd_dyadic_family_proof {s R n : ℕ} {ε : ℝ}
    (hs : 4 ≤ s) (hR : 1 ≤ R)
    (hn : 4 * R * s * 2 ^ (2 * s) ≤ n)
    (hε_nonneg : 0 ≤ ε)
    (hε_lt : 2 * ε * (2 : ℝ) ^ ((3 * s + 2) * R) < 1) :
    ¬ IsSymmetricTorusApprox (boolAnd n) (R * 2 ^ s - 1) ε := by
  have hs2 : 2 ≤ s := le_trans (by decide : 2 ≤ 4) hs
  let m : ℕ := 4 * s * 2 ^ (2 * s)
  let d₀ : ℕ := 2 ^ s - 1
  have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have h22s_pos : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow (2 * s) 2 (by decide)
  have hd₀_succ : d₀ + 1 = 2 ^ s := Nat.sub_add_cancel h2s_pos
  have hm_add_two_le : m + 2 ≤ 2 ^ (3 * s + 2) := by
    calc
      m + 2 = 4 * s * 2 ^ (2 * s) + 2 := rfl
      _ ≤ 4 * s * 2 ^ (2 * s) + 2 * 2 ^ (2 * s) := by omega
      _ = (4 * s + 2) * 2 ^ (2 * s) := by ring
      _ ≤ 2 ^ (s + 2) * 2 ^ (2 * s) := Nat.mul_le_mul_right _ (four_mul_add_two_le_two_pow hs2)
      _ = 2 ^ ((s + 2) + 2 * s) := (pow_add 2 (s + 2) (2 * s)).symm
      _ = 2 ^ (3 * s + 2) := by congr 1; omega
  have hexp : (m + 2) ^ ((d₀ + 1) * (d₀ + 1)) < 2 ^ (m + 1) := by
    have hsq : (d₀ + 1) * (d₀ + 1) = 2 ^ (2 * s) := by
      rw [hd₀_succ, ← pow_add, ← two_mul]
    rw [hsq]
    calc
      (m + 2) ^ (2 ^ (2 * s))
        ≤ (2 ^ (3 * s + 2)) ^ (2 ^ (2 * s)) := Nat.pow_le_pow_left hm_add_two_le _
      _ = 2 ^ ((3 * s + 2) * 2 ^ (2 * s)) := (pow_mul 2 (3 * s + 2) (2 ^ (2 * s))).symm
      _ < 2 ^ (m + 1) := by
        refine Nat.pow_lt_pow_right (by decide) ?_
        have h34 : 3 * s + 2 ≤ 4 * s := by omega
        have hmul_le : (3 * s + 2) * 2 ^ (2 * s) ≤ 4 * s * 2 ^ (2 * s) :=
          Nat.mul_le_mul_right _ h34
        dsimp [m]
        omega
  have hRm : R * m ≤ n := by
    have heq : R * m = 4 * R * s * 2 ^ (2 * s) := by dsimp [m]; ring
    rw [heq]
    exact hn
  have hd_le : (R * 2 ^ s - 1) + 1 ≤ R * (d₀ + 1) := by
    rw [hd₀_succ, Nat.sub_add_cancel (Nat.mul_le_mul hR h2s_pos)]
  have herr : 2 * ε * ((m + 1 : ℝ) ^ R) < 1 := by
    have hm1_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ (3 * s + 2) := by
      have hnat : m + 1 ≤ 2 ^ (3 * s + 2) := by omega
      exact_mod_cast hnat
    have hpow_le : ((m + 1 : ℝ) ^ R) ≤ (2 : ℝ) ^ ((3 * s + 2) * R) := by
      calc
        ((m + 1 : ℝ) ^ R) ≤ ((2 : ℝ) ^ (3 * s + 2)) ^ R :=
          pow_le_pow_left₀ (by positivity) hm1_le R
        _ = (2 : ℝ) ^ ((3 * s + 2) * R) := (pow_mul (2 : ℝ) (3 * s + 2) R).symm
    have hmul_le :
        2 * ε * ((m + 1 : ℝ) ^ R) ≤ 2 * ε * (2 : ℝ) ^ ((3 * s + 2) * R) :=
      mul_le_mul_of_nonneg_left hpow_le (by linarith)
    exact lt_of_le_of_lt hmul_le hε_lt
  exact not_isSymmetricTorusApprox_boolAnd_tradeoff_proof hε_nonneg hexp hRm hd_le herr

end TruthMines.Results.TorusPolynomialBounds
