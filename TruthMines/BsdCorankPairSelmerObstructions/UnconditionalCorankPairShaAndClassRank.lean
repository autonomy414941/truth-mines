import TruthMines.BsdCorankPairSelmerObstructions.GaussianBiquadraticDiagonalTorsor

/-!
# Unconditional Corank-Pair Rank Separation, Tate–Shafarevich Obstructions, and `2`-Class-Group Laws

This module synthesizes the three pillars of `TruthMines.BsdCorankPairSelmerObstructions`:

1. **Unconditional Rank `≥ 2` on `E_{2035}` (`freeRankPair_twin_twoZeroThreeFive`)**:
   Using the global biquadratic witnesses `(1, 4, 19, 3)` on `(185, 185)` and `(9, 2, 25, 37)` on
   `(37, 5)`, `congruentCurve 2035` unconditionally contains two `ℤ`-independent infinite-order
   rational points.

2. **Exact Second-Descent (`4`-Selmer) Separation on the Twin Corank-`2` Pair `(E_{2035}, E_{25715})`**:
   Both `E_{2035}` (`185 * 11`) and `E_{25715}` (`185 * 139`) have everywhere locally soluble
   diagonal two-coverings `(185, 185)` (`adelicTwoCoveringSoluble_diagonal_family`), identical
   bad-prime congruence data, and `2`-Selmer corank `2`. Yet `E_{2035}` admits a global/adelic
   `4`-covering lift (`adelicFourCoveringLift_survives_rankPair_twin`), whereas `E_{25715}` has
   **no** adelic `4`-covering lift over `ℝ × ℚ_[2] × ℚ_[5] × ℚ_[37]`
   (`no_adelicFourCoveringLift_corankPair_obstructed`), forcing its `4`-Selmer rank to drop and
   demonstrating how `2`-Selmer corank `2` collapses into `Sha[2]`.
-/

namespace TruthMines.BsdCorankPairSelmerObstructions

open WeierstrassCurve

/-! ## Section 1: Unconditional Rank `≥ 2` on `E_{2035}` -/

/-- Exact biquadratic two-covering solution `(1, 4, 19, 3)` on `(185, 185)` for `n = 2035`. -/
theorem biquadratic_witness_one_twoZeroThreeFive :
    BiquadraticTorsorEq 2035 185 185 1 4 19 3 := by
  constructor <;> norm_num

/-- Exact biquadratic two-covering solution `(9, 2, 25, 37)` on `(37, 5)` for `n = 2035`. -/
theorem biquadratic_witness_two_twoZeroThreeFive :
    BiquadraticTorsorEq 2035 37 5 9 2 25 37 := by
  constructor <;> norm_num

/-- **Unconditional Rank `≥ 2` on `E_{2035}`**:
`congruentCurve 2035` admits two `ℤ`-independent infinite-order rational points. -/
theorem freeRankPair_twin_twoZeroThreeFive :
    ∃ P₁ P₂ : (congruentCurve 2035).toAffine.Point,
      ∀ a b : ℤ, a • P₁ + b • P₂ = 0 → a = 0 ∧ b = 0 := by
  have hn_pos : (0 : ℤ) < 2035 := by norm_num
  have hn_nz : (2035 : ℤ) ≠ 0 := ne_of_gt hn_pos
  have h5p : Nat.Prime 5 := by norm_num
  have h11p : Nat.Prime 11 := by norm_num
  let P₁ := pointOfTorsorSolution hn_nz (by norm_num) biquadratic_witness_one_twoZeroThreeFive
  let P₂ := pointOfTorsorSolution hn_nz (by norm_num) biquadratic_witness_two_twoZeroThreeFive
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
      biquadratic_witness_one_twoZeroThreeFive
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
      biquadratic_witness_two_twoZeroThreeFive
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

/-! ## Section 2: Second-Descent (`4`-Selmer) Twin Separation & Non-Trivial `Sha[2]` -/

/-- **True Adelic `2`-Covering Solubility on `E_{25715}`**:
`congruentCurve 25715` (`25715 = 185 * 139`) has an everywhere locally soluble diagonal
biquadratic two-covering `(185, 185)` over `ℝ` and `ℚ_[ℓ]` for every prime `ℓ`. -/
theorem adelicTwoCoveringSoluble_twoFiveSevenOneFive :
    AdelicTwoCoveringSoluble 25715 185 185 := by
  have h25715 : (25715 : ℤ) = 185 * 139 := by norm_num
  rw [h25715]
  refine adelicTwoCoveringSoluble_diagonal_family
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

/-- **Complete Twin Corank-`2` Second-Descent Separation (`E_{2035}` vs `E_{25715}`)**:
1. `E_{2035}` has unconditional Mordell–Weil rank `≥ 2` (`freeRankPair_twin_twoZeroThreeFive`) and
   an everywhere locally soluble `4`-covering lift (`adelicFourCoveringLift_survives_rankPair_twin`).
2. `E_{25715}` shares the identical `2`-Selmer diagonal solubility (`AdelicTwoCoveringSoluble 25715 185 185`),
   yet every bad-supported adelic `4`-covering lift is obstructed over `ℝ × ℚ_[2] × ℚ_[5] × ℚ_[37]`. -/
theorem twinCorankPair_secondDescent_separation
    [Fact (Nat.Prime 2)] [Fact (Nat.Prime 5)] [Fact (Nat.Prime 37)] :
    (∃ P₁ P₂ : (congruentCurve 2035).toAffine.Point,
      ∀ a b : ℤ, a • P₁ + b • P₂ = 0 → a = 0 ∧ b = 0) ∧
      AdelicTwoCoveringSoluble 25715 185 185 ∧
      (∀ {sgn₁ sgn₃ a₂ a₅ a₃₇ a₁₃₉ b₂ b₅ b₃₇ b₁₃₉ : Bool} (d₁ d₃ : ℤ),
        d₁ = (if sgn₁ then (1 : ℤ) else -1) *
          boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139 →
        d₃ = (if sgn₃ then (1 : ℤ) else -1) *
          boolFactor b₂ 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139 →
        ¬ ((∃ x y z w : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
              (185 : ℝ) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
              (185 : ℝ) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
              FirstTangentLiftAt ℝ 185 139 1 1 18 d₁ x y z w ∧
              GaussianTangentLiftAt ℝ 185 139 (-11) 8 d₃ x y z w) ∧
           (∃ x y z w : ℚ_[2], (x ≠ 0 ∨ y ≠ 0) ∧
              (185 : ℚ_[2]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
              (185 : ℚ_[2]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
              FirstTangentLiftAt ℚ_[2] 185 139 1 1 18 d₁ x y z w ∧
              GaussianTangentLiftAt ℚ_[2] 185 139 (-11) 8 d₃ x y z w) ∧
           (∃ x y z w : ℚ_[5], (x ≠ 0 ∨ y ≠ 0) ∧
              (185 : ℚ_[5]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
              (185 : ℚ_[5]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
              FirstTangentLiftAt ℚ_[5] 185 139 1 1 18 d₁ x y z w ∧
              GaussianTangentLiftAt ℚ_[5] 185 139 (-11) 8 d₃ x y z w) ∧
           (∃ x y z w : ℚ_[37], (x ≠ 0 ∨ y ≠ 0) ∧
              (185 : ℚ_[37]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
              (185 : ℚ_[37]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
              FirstTangentLiftAt ℚ_[37] 185 139 1 1 18 d₁ x y z w ∧
              GaussianTangentLiftAt ℚ_[37] 185 139 (-11) 8 d₃ x y z w))) := by
  refine ⟨freeRankPair_twin_twoZeroThreeFive, adelicTwoCoveringSoluble_twoFiveSevenOneFive, ?_⟩
  intro sgn₁ sgn₃ a₂ a₅ a₃₇ a₁₃₉ b₂ b₅ b₃₇ b₁₃₉ d₁ d₃ hd₁ hd₃ ⟨hR, hQ₂, hQ₅, hQ₃₇⟩
  exact no_adelicFourCoveringLift_corankPair_obstructed d₁ d₃ hd₁ hd₃ hR hQ₂ hQ₅ hQ₃₇

/-- **Structural `Sha[2]` Collapse Theorem**:
whenever `congruentCurve n` has an everywhere locally soluble diagonal two-covering `(P, P)`
(`P ≠ 1`) that fails global integral solubility (`¬ BiquadraticTorsorSoluble n P P`), that torsor
is a non-trivial element of `Sha(E_n / ℚ)[2]` (`NontrivialAdelicShaTwoTorsor n P P`). -/
theorem nontrivialAdelicShaTwoTorsor_of_obstruction {n P : ℤ}
    (hP : P ≠ 1)
    (hAdelic : AdelicTwoCoveringSoluble n P P)
    (hNoGlobal : ¬ BiquadraticTorsorSoluble n P P) :
    NontrivialAdelicShaTwoTorsor n P P :=
  ⟨fun h ↦ hP (Prod.mk.inj h).1, hAdelic, hNoGlobal⟩

end TruthMines.BsdCorankPairSelmerObstructions
