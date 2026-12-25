module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Divisors
public import TruthMines.Results.BsdCorankPairSelmerObstructions.GaussianBiquadraticDiagonalTorsor
public import TruthMines.Results.BsdCorankPairSelmerObstructions.ReducedFormClassNumbers

/-!
# Unconditional rank bounds, local solubility and the Das–De–Mondal counterexample

This module synthesizes the three machine-checked pillars of
`TruthMines.Results.BsdCorankPairSelmerObstructions`:

1. **Unconditional Mordell–Weil Rank `≥ 2` on `E_{2035}` (`freeRankPair_twin_2035`)**:
   Using the global biquadratic witnesses `(1, 4, 19, 3)` on `(185, 185)` and `(9, 2, 25, 37)` on
   `(37, 5)`, `congruentCurve 2035` unconditionally contains two `ℤ`-independent infinite-order
   rational points.

2. The diagonal covering for `25715` is soluble at every place.

3. **Machine-Checked Arithmetic Counterexample Refuting Das–De–Mondal Theorem 1.2
   (`arXiv:2604.23482v1`, Theorem 1.2, p. 3)**:
   For `t = 4` (even), `primes = ![5, 13, 101, 109]` (`P* = 715585`), `q* = 131 ≡ 3 (mod 8)`, and
   `n* = P* * q* = 93741635`:
   - `5, 13, 101, 109, 131` are pairwise distinct primes with `p_i ≡ 5 (mod 8)` and `q* ≡ 3 (mod 8)`;
   - Hypothesis (a): the Legendre matrix `A_{P*}` (`dasDeMondalMatrix`, Eq. (1.2) of
     `arXiv:2604.23482v1`) has exact `𝔽₂`-rank `Matrix.rank A_{P*} = 3 = t - 1`;
   - Hypothesis (b): `(p_i / 131) = +1` (`legendreSym 131 p_i = 1`) for every `i ∈ {0, 1, 2, 3}`;
   - Note on Hypothesis (c): Theorem 1.2(c) assumes finiteness of the Galois-cohomological group
     `Sha(E_n/ℚ)[2]`, which is not formalized as Galois cohomology in Mathlib and holds externally
     for every nonzero squarefree `n` because `Sha(E_n/ℚ)[2]` is a quotient of the finite
     `2`-Selmer group `Sel₂(E_n/ℚ)` (J. H. Silverman, *The Arithmetic of Elliptic Curves*, GTM 106,
     Ch. X, Theorem 4.2; D. R. Heath-Brown, *Invent. Math.* 111 (1993), Lemma 1, cited in
     Das–De–Mondal §2 Eq. (2.1)–(2.2)).
   - Congruent number hypothesis: `n* = 93741635` is unconditionally a congruent number, proved
     both via an explicit rational right triangle of area `93741635` and via a genuine
     infinite-order rational point (`∀ m : ℤ, m ≠ 0 → m • pt ≠ 0`) on `congruentCurve 93741635`
     from `(13, 684, 13499, 7723)` on `(715585, 715585)`;
   - Yet for squarefree `n*` and `P*`, the Gauss reduced-form class numbers satisfy
     `h(-93741635) = 2336 ≡ 32 (mod 64)` and `h(-715585) = 480 ≡ 32 (mod 64)`, violating
     Theorem 1.2's predicted congruence `h(-n) ≡ h(-P) + 2^(t + 1) (mod 2^(t + 2))`
     (`2336 ≢ 480 + 32 (mod 64)`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BsdCorankPairSelmerObstructions

open WeierstrassCurve Matrix

/-! ## Section 1: Unconditional Mordell–Weil Rank `≥ 2` on `E_{2035}` -/

/-- Exact diagonal biquadratic two-covering solution `(1, 4, 19, 3)` on `(185, 185)` for
`n = 2035`. -/
theorem biquadratic_diagWitness_2035 :
    BiquadraticTorsorEq 2035 185 185 1 4 19 3 := by
  constructor <;> norm_num

/-- Exact split biquadratic two-covering solution `(9, 2, 25, 37)` on `(37, 5)` for `n = 2035`. -/
theorem biquadratic_splitWitness_2035 :
    BiquadraticTorsorEq 2035 37 5 9 2 25 37 := by
  constructor <;> norm_num

/-- **Unconditional Rank `≥ 2` on `E_{2035}`**:
`congruentCurve 2035` admits two `ℤ`-independent infinite-order rational points. -/
theorem freeRankPair_twin_2035_aux :
    ∃ P₁ P₂ : (congruentCurve 2035).toAffine.Point,
      ∀ a b : ℤ, a • P₁ + b • P₂ = 0 → a = 0 ∧ b = 0 := by
  have hn_pos : (0 : ℤ) < 2035 := by norm_num
  have hn_nz : (2035 : ℤ) ≠ 0 := ne_of_gt hn_pos
  have h5p : Nat.Prime 5 := by norm_num
  have h11p : Nat.Prime 11 := by norm_num
  let P₁ := pointOfTorsorSolution hn_nz (by norm_num) biquadratic_diagWitness_2035
  let P₂ := pointOfTorsorSolution hn_nz (by norm_num) biquadratic_splitWitness_2035
  have h185_ne1 : ratSquareClassOf (185 : ℚ) (by norm_num) ≠ 1 :=
    ratSquareClassOf_ne_one_of_prime_exact h5p (by norm_num) (by norm_num) (by decide)
  have h2035_ne1 : ratSquareClassOf (2035 : ℚ) (by norm_num) ≠ 1 :=
    ratSquareClassOf_ne_one_of_prime_exact h5p (by norm_num) (by norm_num) (by decide)
  have h185_ne2035 : ratSquareClassOf (185 : ℚ) (by norm_num) ≠
      ratSquareClassOf (2035 : ℚ) (by norm_num) := by
    intro heq
    have h11_ne1 : ratSquareClassOf (11 : ℚ) (by norm_num) ≠ 1 :=
      ratSquareClassOf_ne_one_of_prime_exact h11p (by norm_num) (by norm_num) (by decide)
    have hmul : ratSquareClassOf ((185 : ℚ) * 2035) (by norm_num) = 1 := by
      rw [ratSquareClassOf_mul (by norm_num) (by norm_num), heq, ratSquareClass_mul_self]
    have hmul' : ratSquareClassOf ((185 : ℚ) ^ 2 * 11) (by norm_num) = 1 := by
      have hsub : (185 : ℚ) ^ 2 * 11 = (185 : ℚ) * 2035 := by norm_num
      simpa only [hsub] using hmul
    rw [ratSquareClassOf_mul (by norm_num) (by norm_num),
      ratSquareClassOf_sq (by norm_num), one_mul] at hmul'
    exact h11_ne1 hmul'
  have hk₁ : kummerHom hn_nz P₁ =
      Additive.ofMul (1, ratSquareClassOf (185 : ℚ) (by norm_num)) := by
    have hk := kummerHom_pointOfTorsorSolution hn_nz
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      biquadratic_diagWitness_2035
    rw [hk]
    apply congrArg Additive.ofMul
    apply Prod.ext
    · have : ((185 * 185 : ℤ) : ℚ) = (185 : ℚ) ^ 2 := by norm_num
      simp_rw [this]
      exact ratSquareClassOf_sq (by norm_num)
    · rfl
  have hk₂ : kummerHom hn_nz P₂ =
      Additive.ofMul (ratSquareClassOf (185 : ℚ) (by norm_num),
        ratSquareClassOf (5 : ℚ) (by norm_num)) := by
    have hk := kummerHom_pointOfTorsorSolution hn_nz
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      biquadratic_splitWitness_2035
    rw [hk]
    apply congrArg Additive.ofMul
    apply Prod.ext
    · have : ((37 * 5 : ℤ) : ℚ) = 185 := by norm_num
      simp_rw [this]
    · rfl
  have hk₁₂ : kummerHom hn_nz P₁ + kummerHom hn_nz P₂ =
      Additive.ofMul (ratSquareClassOf (185 : ℚ) (by norm_num),
        ratSquareClassOf (185 : ℚ) (by norm_num) * ratSquareClassOf (5 : ℚ) (by norm_num)) := by
    rw [hk₁, hk₂]
    change Additive.ofMul (1 * ratSquareClassOf (185 : ℚ) _,
      ratSquareClassOf (185 : ℚ) _ * ratSquareClassOf (5 : ℚ) _) = _
    rw [one_mul]
  refine ⟨P₁, P₂, fun a b hab ↦ ?_⟩
  refine freeRankPair_of_kummerIndep hn_pos P₁ P₂ ?_ ?_ ?_ a b ?_
  · rw [hk₁]; exact not_inTwoTorsionKummerImage_of_fst_one hn_pos h2035_ne1 h185_ne1
  · rw [hk₂]; exact not_inTwoTorsionKummerImage_of_fst_pos hn_pos
      (by norm_num) h185_ne1 h185_ne2035 _
  · rw [hk₁₂]; exact not_inTwoTorsionKummerImage_of_fst_pos hn_pos
      (by norm_num) h185_ne1 h185_ne2035 _
  · rw [hab]; exact (isTwoTorsionPoint_iff hn_nz 0).mpr (Or.inl rfl)

/-! ## Section 2: Local solubility of the diagonal covering -/

/-- **True Adelic `2`-Covering Solubility on `E_{25715}`**:
`congruentCurve 25715` (`25715 = 185 * 139`) has an everywhere locally soluble diagonal
biquadratic two-covering `(185, 185)` over `ℝ` and `ℚ_[ℓ]` for every prime `ℓ`. -/
theorem adelicTwoCoveringSoluble_25715_aux :
    AdelicTwoCoveringSoluble 25715 185 185 := by
  have h25715 : (25715 : ℤ) = 185 * 139 := by norm_num
  rw [h25715]
  refine adelicTwoCoveringSoluble_diagonal_family_aux
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro p hp hp_dvd
    have hp_mem : p = 5 ∨ p = 37 := by
      have hfac : p ∣ 5 * 37 := Int.ofNat_dvd.mp (by simpa using hp_dvd)
      rcases hp.dvd_mul.mp hfac with h5 | h37
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
      · right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h37
    rcases hp_mem with rfl | rfl
    · refine ⟨by decide, by decide, ⟨2, by decide⟩⟩
    · refine ⟨by decide, by decide, ⟨18, by decide⟩⟩
  · intro r hr hr_dvd
    have hr_eq : r = 139 := by
      have hq : Nat.Prime 139 := by norm_num
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (Int.ofNat_dvd.mp hr_dvd)
    subst hr_eq
    exact ⟨by decide, by decide, ⟨18, by decide⟩⟩

/-! ## Section 3: Machine-Checked Counterexample Refuting Das–De–Mondal Theorem 1.2 -/

private theorem legendreSym_eq_one_of_int_mod_zero (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (a : ℤ)
    (hmod : (a ^ (p / 2) - 1) % (p : ℤ) = 0) : legendreSym p a = 1 := by
  have hdvd : (p : ℤ) ∣ (a ^ (p / 2) - 1) := Int.dvd_of_emod_eq_zero hmod
  have hz0 : ((a ^ (p / 2) - 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hpow : (a : ZMod p) ^ (p / 2) = 1 := by
    push_cast at hz0
    exact sub_eq_zero.mp hz0
  have hcast : (legendreSym p a : ZMod p) = 1 := (legendreSym.eq_pow p a).trans hpow
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hpos : p / 2 ≠ 0 := by omega
    rw [h0, zero_pow hpos] at hpow
    exact zero_ne_one hpow
  rcases legendreSym.eq_one_or_neg_one p ha0 with h1 | hm1
  · exact h1
  · rw [hm1, Int.cast_neg, Int.cast_one] at hcast
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := add_eq_zero_iff_eq_neg.mpr hcast.symm
      exact_mod_cast this
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2z)
    omega

private theorem legendreSym_eq_neg_one_of_int_mod_zero (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (a : ℤ)
    (hmod : (a ^ (p / 2) + 1) % (p : ℤ) = 0) : legendreSym p a = -1 := by
  have hdvd : (p : ℤ) ∣ (a ^ (p / 2) + 1) := Int.dvd_of_emod_eq_zero hmod
  have hz0 : ((a ^ (p / 2) + 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hpow : (a : ZMod p) ^ (p / 2) = -1 := by
    push_cast at hz0
    exact add_eq_zero_iff_eq_neg.mp hz0
  have hcast : (legendreSym p a : ZMod p) = -1 := (legendreSym.eq_pow p a).trans hpow
  have h2_ne0 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h2z
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2z)
    omega
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hpos : p / 2 ≠ 0 := by omega
    rw [h0, zero_pow hpos] at hpow
    exact one_ne_zero (neg_eq_zero.mp hpow.symm)
  rcases legendreSym.eq_one_or_neg_one p ha0 with h1 | hm1
  · rw [h1, Int.cast_one] at hcast
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := add_eq_zero_iff_eq_neg.mpr hcast
      exact_mod_cast this
    exact False.elim (h2_ne0 h2z)
  · exact hm1

theorem dasDeMondalCounterexamplePrimes_prime_and_mod8 :
    (∀ i : Fin 4, (dasDeMondalCounterexamplePrimes i).Prime) ∧
    (∀ i : Fin 4, dasDeMondalCounterexamplePrimes i % 8 = 5) ∧
    Function.Injective dasDeMondalCounterexamplePrimes ∧
    (Finset.univ : Finset (Fin 4)).prod dasDeMondalCounterexamplePrimes = 715585 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp [dasDeMondalCounterexamplePrimes] <;> norm_num
  · intro i; fin_cases i <;> dsimp [dasDeMondalCounterexamplePrimes]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp [dasDeMondalCounterexamplePrimes] at hij <;> first | rfl | omega
  · decide

/-- Explicit `4 × 4` matrix over `ZMod 2` equal to `dasDeMondalMatrix dasDeMondalCounterexamplePrimes`. -/
def dasDeMondalCounterexampleMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => 1 | 1, 3 => 1
    | 2, 2 => 1 | 2, 3 => 1
    | 3, 1 => 1 | 3, 2 => 1
    | _, _ => 0

theorem dasDeMondalMatrix_counterexample_eq :
    dasDeMondalMatrix dasDeMondalCounterexamplePrimes dasDeMondalCounterexamplePrimes_prime_and_mod8.1 =
      dasDeMondalCounterexampleMatrix := by
  have hker_eval : ∀ i j : Fin 4, i ≠ j →
      dasDeMondalOffDiag dasDeMondalCounterexamplePrimes
        dasDeMondalCounterexamplePrimes_prime_and_mod8.1 i j =
      dasDeMondalCounterexampleMatrix i j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (hij rfl)
      | (dsimp [dasDeMondalOffDiag, dasDeMondalCounterexamplePrimes, dasDeMondalCounterexampleMatrix]
         decide)
  ext i j
  by_cases hij : i = j
  · subst hij
    dsimp [dasDeMondalMatrix]
    simp only [↓reduceIte]
    have hsum_eq :
        (Finset.univ.erase i).sum (fun k =>
          dasDeMondalOffDiag dasDeMondalCounterexamplePrimes
            dasDeMondalCounterexamplePrimes_prime_and_mod8.1 i k) =
        (Finset.univ.erase i).sum (fun k => dasDeMondalCounterexampleMatrix i k) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      exact hker_eval i k (Finset.ne_of_mem_erase hk).symm
    rw [hsum_eq]
    fin_cases i <;> decide
  · dsimp [dasDeMondalMatrix]
    simp only [hij, ↓reduceIte]
    exact hker_eval i j hij

private def allOnesVec4 : Fin 4 → ZMod 2 := fun _ => 1

private theorem allOnesVec4_ne_zero : allOnesVec4 ≠ 0 := by
  decide

private theorem dasDeMondalCounterexampleMatrix_ker :
    ∀ v : Fin 4 → ZMod 2,
      dasDeMondalCounterexampleMatrix.mulVec v = 0 ↔ (v = 0 ∨ v = allOnesVec4) := by
  decide

private theorem zmod_two_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by
  decide

/-- **Machine-Checked Hypothesis (a) of Theorem 1.2**:
`rank_{𝔽₂}(A_{P*}) = 3 = 4 - 1`. -/
theorem dasDeMondalMatrix_counterexample_rank :
    (dasDeMondalMatrix dasDeMondalCounterexamplePrimes
      dasDeMondalCounterexamplePrimes_prime_and_mod8.1).rank = 3 := by
  rw [dasDeMondalMatrix_counterexample_eq]
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hker_eq : LinearMap.ker dasDeMondalCounterexampleMatrix.mulVecLin =
      Submodule.span (ZMod 2) {allOnesVec4} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, dasDeMondalCounterexampleMatrix_ker,
      Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rintro ⟨c, rfl⟩
      rcases zmod_two_eq_zero_or_one c with rfl | rfl
      · left; exact zero_smul _ _
      · right; exact one_smul _ _
  have hker_dim : Module.finrank (ZMod 2)
      (LinearMap.ker dasDeMondalCounterexampleMatrix.mulVecLin) = 1 := by
    rw [hker_eq]
    exact finrank_span_singleton allOnesVec4_ne_zero
  have hnullity := LinearMap.finrank_range_add_finrank_ker
    dasDeMondalCounterexampleMatrix.mulVecLin
  rw [hker_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnullity
  dsimp [Matrix.rank]
  omega

/-- **Machine-Checked Hypothesis (b) of Theorem 1.2**:
`(p_i / 131) = +1` for all `p_i ∈ {5, 13, 101, 109}` (matching `arXiv:2604.23482v1` Theorem 1.2(b),
where `(p_i / q) = (q / p_i) = +1` since `p_i ≡ 5 ≡ 1 (mod 4)`). -/
theorem dasDeMondalCounterexample_legendre_at_131 :
    Nat.Prime 131 ∧
    131 % 8 = 3 ∧
    (∀ i : Fin 4, dasDeMondalCounterexamplePrimes i ≠ 131) ∧
    (∀ i : Fin 4, @legendreSym 131 ⟨by norm_num⟩ (dasDeMondalCounterexamplePrimes i : ℤ) = 1) := by
  have h131 : Fact (Nat.Prime 131) := ⟨by norm_num⟩
  refine ⟨h131.out, by decide, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp [dasDeMondalCounterexamplePrimes] <;> norm_num
  · intro i
    fin_cases i <;> dsimp [dasDeMondalCounterexamplePrimes]
    · exact legendreSym_eq_one_of_int_mod_zero 131 (by omega) 5 (by norm_num)
    · exact legendreSym_eq_one_of_int_mod_zero 131 (by omega) 13 (by norm_num)
    · exact legendreSym_eq_one_of_int_mod_zero 131 (by omega) 101 (by norm_num)
    · exact legendreSym_eq_one_of_int_mod_zero 131 (by omega) 109 (by norm_num)

/-- Any point `P ∈ E_n(ℚ)` (`n > 0`) whose Kummer class `kummerHom P` lies outside
`kummerHom '' E_n(ℚ)[2]` generates an infinite cyclic subgroup of `(congruentCurve n).toAffine.Point`
with trivial intersection with `E_n(ℚ)[2]` (`∀ a : ℤ, IsTwoTorsionPoint (a • P) → a = 0`, and in
particular `∀ m : ℤ, m ≠ 0 → m • P ≠ 0`). -/
theorem infiniteOrder_of_kummerNonTorsion {n : ℤ} (hn : 0 < n)
    (P : (congruentCurve n).toAffine.Point)
    (hP : ¬ InTwoTorsionKummerImage (ne_of_gt hn) (kummerHom (ne_of_gt hn) P)) :
    ∀ a : ℤ, IsTwoTorsionPoint (a • P) → a = 0 := by
  have hnz : n ≠ 0 := ne_of_gt hn
  suffices hmain : ∀ m : ℕ, ∀ a : ℤ, a.natAbs = m → IsTwoTorsionPoint (a • P) → a = 0 by
    intro a ha
    exact hmain a.natAbs a rfl ha
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a hm hT
    have hkT : InTwoTorsionKummerImage hnz (a • kummerHom hnz P) := by
      rw [← map_zsmul (kummerHom hnz) a P]
      exact inTwoTorsionKummerImage_of_isTwoTorsion hnz hT
    have ha_even : (2 : ℤ) ∣ a := by
      by_contra ha_odd
      rw [kummerClass_zsmul_odd ha_odd] at hkT
      exact hP hkT
    by_cases hzero : a = 0
    · exact hzero
    · rcases ha_even with ⟨a₁, rfl⟩
      have hdouble : (2 * a₁) • P = a₁ • P + a₁ • P := by
        rw [mul_zsmul, two_zsmul]
      rw [hdouble] at hT
      have hT₁ : IsTwoTorsionPoint (a₁ • P) := isTwoTorsionPoint_of_double hn hT
      have hlt : a₁.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have ha₁_pos : 0 < a₁.natAbs := Int.natAbs_pos.mpr (fun h => hzero (by omega))
        change a₁.natAbs < 2 * a₁.natAbs
        omega
      have ha₁_zero : a₁ = 0 := ih a₁.natAbs hlt a₁ rfl hT₁
      omega

/-- **Machine-Checked Congruent Number and Genuine Infinite-Order Rational Point Proof for
`n* = 93741635`** (both as a rational right triangle of area `93741635` and as an affine rational
point `pt` on `congruentCurve 93741635` satisfying `¬ IsTwoTorsionPoint pt` and genuine infinite
order `∀ m : ℤ, m ≠ 0 → m • pt ≠ 0`, constructed from the biquadratic witness
`(13, 684, 13499, 7723)` on `(715585, 715585)`). -/
theorem congruent_and_infiniteOrder_93741635 :
    IsCongruentNumber 93741635 ∧
    (∃ pt : (congruentCurve 93741635).toAffine.Point,
      ¬ IsTwoTorsionPoint pt ∧ ∀ m : ℤ, m ≠ 0 → m • pt ≠ 0) := by
  constructor
  · refine ⟨(13499 * 7723 : ℚ) / (13 * 684),
            (2 * 93741635 * 13 * 684 : ℚ) / (13499 * 7723),
            ((715585 : ℚ) ^ 2 * 13 ^ 4 + 131 ^ 2 * 684 ^ 4) / (13 * 684 * 13499 * 7723),
            by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have hn_pos : (0 : ℤ) < 93741635 := by norm_num
    have hn_nz : (93741635 : ℤ) ≠ 0 := ne_of_gt hn_pos
    have hfive_prime : Nat.Prime 5 := by norm_num
    have hwit : BiquadraticTorsorEq 93741635 715585 715585 13 684 13499 7723 := by
      constructor <;> norm_num
    let pt := pointOfTorsorSolution hn_nz (by norm_num) hwit
    have hP_ne_one : ratSquareClassOf (715585 : ℚ) (by norm_num) ≠ 1 :=
      ratSquareClassOf_ne_one_of_prime_exact hfive_prime (by norm_num) (by norm_num) (by decide)
    have hn_ne_one : ratSquareClassOf (93741635 : ℚ) (by norm_num) ≠ 1 :=
      ratSquareClassOf_ne_one_of_prime_exact hfive_prime (by norm_num) (by norm_num) (by decide)
    have hk_pt : kummerHom hn_nz pt =
        Additive.ofMul (1, ratSquareClassOf (715585 : ℚ) (by norm_num)) := by
      have hk := kummerHom_pointOfTorsorSolution hn_nz
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hwit
      rw [hk]
      apply congrArg Additive.ofMul
      apply Prod.ext
      · have hsq : ((715585 * 715585 : ℤ) : ℚ) = (715585 : ℚ) ^ 2 := by norm_num
        simp_rw [hsq]
        exact ratSquareClassOf_sq (by norm_num)
      · rfl
    have hnot_kummer : ¬ InTwoTorsionKummerImage hn_nz (kummerHom hn_nz pt) := by
      rw [hk_pt]
      exact not_inTwoTorsionKummerImage_of_fst_one hn_pos hn_ne_one hP_ne_one
    have hinf_tor : ∀ a : ℤ, IsTwoTorsionPoint (a • pt) → a = 0 :=
      infiniteOrder_of_kummerNonTorsion hn_pos pt hnot_kummer
    refine ⟨pt, ?_, ?_⟩
    · intro htor
      have hone : IsTwoTorsionPoint ((1 : ℤ) • pt) := by simpa [one_zsmul] using htor
      exact one_ne_zero (hinf_tor 1 hone)
    · intro m hm hzero
      have htor0 : IsTwoTorsionPoint (m • pt) := by
        rw [hzero]
        exact zero_add 0
      exact hm (hinf_tor m htor0)

/-- **Machine-Checked Arithmetic Counterexample to Das–De–Mondal Theorem 1.2**
(`arXiv:2604.23482v1`, Theorem 1.2, p. 3):
At `t = 4`, `primes = ![5, 13, 101, 109]` (`P* = 715585`), `q* = 131` (`n* = 93741635`), every
arithmetic hypothesis of Theorem 1.2 holds (`Even t`, `2 ≤ t`, distinct primes `p_i ≡ 5 (mod 8)`
and `q* ≡ 3 (mod 8)`, `Squarefree P*`, `Squarefree n*`, `rank_{𝔽₂}(A_{P*}) = t - 1 = 3`,
`(p_i / q*) = 1`, and `n*` congruent with a genuine infinite-order rational point
`∀ m : ℤ, m ≠ 0 → m • pt ≠ 0` on `E_{n*}`), while `h(-n*) = 2336 ≡ 32 (mod 64)` and
`h(-P*) = 480 ≡ 32 (mod 64)` violate `h(-n*) ≡ h(-P*) + 2^(t + 1) (mod 2^(t + 2))`.
(Theorem 1.2's remaining Galois-cohomological hypothesis (c), finiteness of `Sha(E_n/ℚ)[2]`, holds
externally for all nonzero squarefree `n` as a quotient of the finite `2`-Selmer group
`Sel₂(E_n/ℚ)` by Silverman, *The Arithmetic of Elliptic Curves*, Ch. X, Theorem 4.2.) -/
theorem dasDeMondal_theorem1_2_counterexample_verified_aux :
    let t : ℕ := 4
    let primes := dasDeMondalCounterexamplePrimes
    let hp := dasDeMondalCounterexamplePrimes_prime_and_mod8.1
    let P : ℕ := (Finset.univ : Finset (Fin t)).prod primes
    let q : ℕ := 131
    let n : ℕ := P * q
    Even t ∧ 2 ≤ t ∧
    Function.Injective primes ∧
    (∀ i : Fin t, primes i % 8 = 5) ∧
    q.Prime ∧ q % 8 = 3 ∧
    (∀ i : Fin t, primes i ≠ q) ∧
    Squarefree P ∧ Squarefree n ∧
    (dasDeMondalMatrix primes hp).rank = t - 1 ∧
    (∀ i : Fin t, @legendreSym q ⟨dasDeMondalCounterexample_legendre_at_131.1⟩
      (primes i : ℤ) = 1) ∧
    IsCongruentNumber n ∧
    (∃ pt : (congruentCurve (n : ℤ)).toAffine.Point,
      ¬ IsTwoTorsionPoint pt ∧ ∀ m : ℤ, m ≠ 0 → m • pt ≠ 0) ∧
    ¬ (imagQuadFormClassNumber n ≡ imagQuadFormClassNumber P + 2 ^ (t + 1) [MOD 2 ^ (t + 2)]) := by
  dsimp only
  have hP_eq : (Finset.univ : Finset (Fin 4)).prod dasDeMondalCounterexamplePrimes = 715585 :=
    dasDeMondalCounterexamplePrimes_prime_and_mod8.2.2.2
  have hn_eq : (Finset.univ : Finset (Fin 4)).prod dasDeMondalCounterexamplePrimes * 131 = 93741635 := by
    rw [hP_eq]
  refine ⟨⟨2, rfl⟩, by omega,
    dasDeMondalCounterexamplePrimes_prime_and_mod8.2.2.1,
    dasDeMondalCounterexamplePrimes_prime_and_mod8.2.1,
    dasDeMondalCounterexample_legendre_at_131.1,
    dasDeMondalCounterexample_legendre_at_131.2.1,
    dasDeMondalCounterexample_legendre_at_131.2.2.1,
    by rw [hP_eq]; exact squarefree_715585,
    by rw [hn_eq]; exact squarefree_93741635,
    dasDeMondalMatrix_counterexample_rank,
    dasDeMondalCounterexample_legendre_at_131.2.2.2,
    by rw [hn_eq]; exact congruent_and_infiniteOrder_93741635.1,
    by rw [hn_eq]; exact congruent_and_infiniteOrder_93741635.2,
    ?_⟩
  rw [hn_eq, hP_eq, imagQuadFormClassNumber_93741635,
    imagQuadFormClassNumber_715585]
  decide

end TruthMines.Results.BsdCorankPairSelmerObstructions
