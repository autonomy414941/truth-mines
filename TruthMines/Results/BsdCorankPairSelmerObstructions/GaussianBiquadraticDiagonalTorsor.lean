module

public import Mathlib.Tactic.NormNum.Prime
public import TruthMines.Results.BsdCorankPairSelmerObstructions.AdelicDiagonalSolubility

/-!
# Rank and local solubility for two curves with common factor 284345

For 3790603195 the diagonal and split witnesses yield independent rational points.
For 414859355 the diagonal two-covering is soluble at every place.

The arithmetic counterexample uses a different product, 715585, and appears in
`UnconditionalCorankPairShaAndClassRank.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BsdCorankPairSelmerObstructions

open WeierstrassCurve


theorem auxProduct284345_eq : auxProduct284345 = 5 * 29 * 37 * 53 := by
  norm_num [auxProduct284345]

theorem auxCongruent3790603195_eq : auxCongruent3790603195 = auxProduct284345 * auxPrime13331 := by
  norm_num [auxCongruent3790603195, auxProduct284345, auxPrime13331]

theorem auxCongruent414859355_eq : auxCongruent414859355 = auxProduct284345 * auxPrime1459 := by
  norm_num [auxCongruent414859355, auxProduct284345, auxPrime1459]


/-- Exact diagonal biquadratic two-covering solution `(25, 4, 13339, 13323)` on `(284345, 284345)`
for `n = 3790603195`. -/
theorem biquadratic_diagWitness_3790603195 :
    BiquadraticTorsorEq auxCongruent3790603195 auxProduct284345 auxProduct284345 25 4 13339 13323 := by
  constructor <;> norm_num [auxCongruent3790603195, auxProduct284345]

/-- Exact split biquadratic two-covering solution `(2667, 4, 185 * 199, 1537 * 67)` on `(1537, 185)`
for `n = 3790603195`. -/
theorem biquadratic_splitWitness_3790603195 :
    BiquadraticTorsorEq auxCongruent3790603195 1537 185 2667 4 (185 * 199) (1537 * 67) := by
  constructor <;> norm_num [auxCongruent3790603195]

/-- Helper: if a prime `p` divides `m : ℤ` exactly once (`p ∣ m` and `¬ p² ∣ m`), then
`ratSquareClassOf (m : ℚ) hm ≠ 1`. -/
theorem ratSquareClassOf_ne_one_of_prime_exact {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : (m : ℚ) ≠ 0) (hdvd : (p : ℤ) ∣ m) (hndvd2 : ¬ (p : ℤ) ^ 2 ∣ m) :
    ratSquareClassOf (m : ℚ) hm ≠ 1 := by
  intro h
  rw [ratSquareClassOf_eq_one_iff hm] at h
  rcases h with ⟨q, _, hq⟩
  have hq_sq : (q.num : ℤ) ^ 2 = m * (q.den : ℤ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have := congrArg (fun t : ℚ ↦ t * (q.den : ℚ) ^ 2) hq
    have hq' : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq'] at this
    have hq_rat : (m : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
      field_simp [hden] at this ⊢; linarith
    exact_mod_cast hq_rat.symm
  rcases hdvd with ⟨k, rfl⟩
  have hpk : ¬ (p : ℤ) ∣ k := fun hk ↦ hndvd2 (by
    rcases hk with ⟨t, rfl⟩; exact ⟨t, by ring⟩)
  have hpp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hp_num : (p : ℤ) ∣ q.num :=
    hpp.dvd_or_dvd (by rw [← sq]; exact ⟨k * (q.den : ℤ) ^ 2, by linarith⟩) |>.elim id id
  rcases hp_num with ⟨a, ha⟩
  rw [ha] at hq_sq
  have hp_ne : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hp.ne_zero
  have hcancel : (p : ℤ) * a ^ 2 = k * (q.den : ℤ) ^ 2 := by
    have : (p : ℤ) * ((p : ℤ) * a ^ 2) = (p : ℤ) * (k * (q.den : ℤ) ^ 2) := by linarith
    exact mul_left_cancel₀ hp_ne this
  have hq_den : (p : ℤ) ∣ (q.den : ℤ) := by
    have hpdvd : (p : ℤ) ∣ k * (q.den : ℤ) ^ 2 := ⟨a ^ 2, by linarith⟩
    rcases hpp.dvd_or_dvd hpdvd with hp1 | hp2
    · exact absurd hp1 hpk
    · exact hpp.dvd_or_dvd (by rw [← sq]; exact hp2) |>.elim id id
  have hgcd : p ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd (Int.natCast_dvd.mp ⟨a, ha⟩) (Int.ofNat_dvd.mp hq_den)
  rw [q.reduced] at hgcd
  exact hp.not_dvd_one hgcd

/-- Helper: if `x > 0` and `y > 0`, then `ratSquareClassOf (-x) ≠ ratSquareClassOf y`. -/
theorem ratSquareClassOf_neg_ne_pos {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    ratSquareClassOf (-x) (ne_of_lt (neg_lt_zero.mpr hx)) ≠
      ratSquareClassOf y (ne_of_gt hy) := by
  intro h
  have hneg : ratSquareClassOf (-x * y) (ne_of_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) hy)) = 1 := by
    rw [ratSquareClassOf_mul (ne_of_lt (neg_lt_zero.mpr hx)) (ne_of_gt hy), h, ratSquareClass_mul_self]
  exact ratSquareClassOf_neg_ne_one (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) hy) hneg

/-- **Not in `2`-Torsion Kummer Image (Unit First Component)**:
if `kummerHom P = (1, b)` with `b ≠ 1` and `n > 0` is non-square, then `kummerHom P ∉ kummerHom '' E[2]`. -/
theorem not_inTwoTorsionKummerImage_of_fst_one {n : ℤ} (hn : 0 < n)
    (hn_nsq : ratSquareClassOf (n : ℚ) (Int.cast_ne_zero.mpr (ne_of_gt hn)) ≠ 1)
    {b : RatSquareClass} (hb : b ≠ 1) :
    ¬ InTwoTorsionKummerImage (ne_of_gt hn) (Additive.ofMul (1, b)) := by
  have hnz : n ≠ 0 := ne_of_gt hn
  rintro ⟨T, hT, hTk⟩
  rw [mem_twoTorsionFinset_iff] at hT
  rcases (isTwoTorsionPoint_iff hnz T).mp hT with rfl | rfl | rfl | rfl
  · rw [map_zero] at hTk
    have : (1 : RatSquareClass) = b := congrArg Prod.snd (Additive.toMul.injective hTk)
    exact hb this.symm
  · have hfst : kummerFirst (originTorsionPoint hnz) = 1 :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hval : kummerFirst (originTorsionPoint hnz) = ratSquareClassOf (-1) (by norm_num) := by
      simp [originTorsionPoint, mkCongruentPoint, kummerFirst]
    rw [hval] at hfst
    exact ratSquareClassOf_neg_ne_one (by norm_num) hfst
  · have hfst : kummerFirst (posTorsionPoint hnz) = 1 :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hval : kummerFirst (posTorsionPoint hnz) =
        ratSquareClassOf (n : ℚ) (Int.cast_ne_zero.mpr hnz) := by
      unfold posTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (Int.cast_ne_zero.mpr hnz)
    rw [hval] at hfst
    exact hn_nsq hfst
  · have hfst : kummerFirst (negTorsionPoint hnz) = 1 :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hneg_lt : -(n : ℚ) < 0 := neg_lt_zero.mpr (Int.cast_pos.mpr hn)
    have hval : kummerFirst (negTorsionPoint hnz) =
        ratSquareClassOf (-(n : ℚ)) (ne_of_lt hneg_lt) := by
      unfold negTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (ne_of_lt hneg_lt)
    rw [hval] at hfst
    exact ratSquareClassOf_neg_ne_one hneg_lt hfst

/-- **Not in `2`-Torsion Kummer Image (Positive Distinct First Component)**:
if `kummerHom P = (ratSquareClassOf a, b)` with `a > 0`, `ratSquareClassOf a ≠ 1`, and
`ratSquareClassOf a ≠ ratSquareClassOf n`, then `kummerHom P ∉ kummerHom '' E[2]`. -/
theorem not_inTwoTorsionKummerImage_of_fst_pos {n : ℤ} (hn : 0 < n)
    {a : ℚ} (ha_pos : 0 < a) (ha_ne1 : ratSquareClassOf a (ne_of_gt ha_pos) ≠ 1)
    (ha_nen : ratSquareClassOf a (ne_of_gt ha_pos) ≠
      ratSquareClassOf (n : ℚ) (Int.cast_ne_zero.mpr (ne_of_gt hn)))
    (b : RatSquareClass) :
    ¬ InTwoTorsionKummerImage (ne_of_gt hn)
      (Additive.ofMul (ratSquareClassOf a (ne_of_gt ha_pos), b)) := by
  have hnz : n ≠ 0 := ne_of_gt hn
  rintro ⟨T, hT, hTk⟩
  rw [mem_twoTorsionFinset_iff] at hT
  rcases (isTwoTorsionPoint_iff hnz T).mp hT with rfl | rfl | rfl | rfl
  · rw [map_zero] at hTk
    have : (1 : RatSquareClass) = ratSquareClassOf a (ne_of_gt ha_pos) :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    exact ha_ne1 this.symm
  · have hfst : kummerFirst (originTorsionPoint hnz) = ratSquareClassOf a (ne_of_gt ha_pos) :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hval : kummerFirst (originTorsionPoint hnz) = ratSquareClassOf (-1) (by norm_num) := by
      simp [originTorsionPoint, mkCongruentPoint, kummerFirst]
    rw [hval] at hfst
    exact ratSquareClassOf_neg_ne_pos (by norm_num) ha_pos hfst
  · have hfst : kummerFirst (posTorsionPoint hnz) = ratSquareClassOf a (ne_of_gt ha_pos) :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hval : kummerFirst (posTorsionPoint hnz) =
        ratSquareClassOf (n : ℚ) (Int.cast_ne_zero.mpr hnz) := by
      unfold posTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (Int.cast_ne_zero.mpr hnz)
    rw [hval] at hfst
    exact ha_nen hfst.symm
  · have hfst : kummerFirst (negTorsionPoint hnz) = ratSquareClassOf a (ne_of_gt ha_pos) :=
      congrArg Prod.fst (Additive.toMul.injective hTk)
    have hneg_lt : -(n : ℚ) < 0 := neg_lt_zero.mpr (Int.cast_pos.mpr hn)
    have hval : kummerFirst (negTorsionPoint hnz) =
        ratSquareClassOf (-(n : ℚ)) (ne_of_lt hneg_lt) := by
      unfold negTorsionPoint mkCongruentPoint
      exact kummerFirst_some_of_ne _ (ne_of_lt hneg_lt)
    rw [hval] at hfst
    exact ratSquareClassOf_neg_ne_pos (Int.cast_pos.mpr hn) ha_pos hfst

/-- **Unconditional Rank `≥ 2` on `E_{3790603195}`**:
`congruentCurve 3790603195` unconditionally contains two `ℤ`-independent infinite-order rational
points. -/
theorem freeRankPair_3790603195_aux :
    ∃ P₁ P₂ : (congruentCurve auxCongruent3790603195).toAffine.Point,
      ∀ a b : ℤ, a • P₁ + b • P₂ = 0 → a = 0 ∧ b = 0 := by
  have hn_pos : 0 < auxCongruent3790603195 := by norm_num [auxCongruent3790603195]
  have hn_nz : auxCongruent3790603195 ≠ 0 := ne_of_gt hn_pos
  have h5p : Nat.Prime 5 := by norm_num
  have h13331p : Nat.Prime 13331 := by norm_num
  let P₁ := pointOfTorsorSolution hn_nz (by norm_num) biquadratic_diagWitness_3790603195
  let P₂ := pointOfTorsorSolution hn_nz (by norm_num) biquadratic_splitWitness_3790603195
  have hP_ne1 : ratSquareClassOf (auxProduct284345 : ℚ) (by norm_num [auxProduct284345]) ≠ 1 :=
    ratSquareClassOf_ne_one_of_prime_exact h5p (by norm_num [auxProduct284345])
      (by norm_num [auxProduct284345]) (by decide)
  have hn_ne1 : ratSquareClassOf (auxCongruent3790603195 : ℚ) (by norm_num [auxCongruent3790603195]) ≠ 1 :=
    ratSquareClassOf_ne_one_of_prime_exact h5p (by norm_num [auxCongruent3790603195])
      (by norm_num [auxCongruent3790603195]) (by decide)
  have hP_nen : ratSquareClassOf (auxProduct284345 : ℚ) (by norm_num [auxProduct284345]) ≠
      ratSquareClassOf (auxCongruent3790603195 : ℚ) (by norm_num [auxCongruent3790603195]) := by
    intro heq
    have hq_ne1 : ratSquareClassOf (auxPrime13331 : ℚ) (by norm_num [auxPrime13331]) ≠ 1 :=
      ratSquareClassOf_ne_one_of_prime_exact h13331p (by norm_num [auxPrime13331])
        (by norm_num [auxPrime13331]) (by decide)
    have hmul : ratSquareClassOf ((auxProduct284345 : ℚ) * auxCongruent3790603195)
        (by norm_num [auxProduct284345, auxCongruent3790603195]) = 1 := by
      rw [ratSquareClassOf_mul (by norm_num [auxProduct284345]) (by norm_num [auxCongruent3790603195]),
        heq, ratSquareClass_mul_self]
    have hmul' : ratSquareClassOf ((auxProduct284345 : ℚ) ^ 2 * auxPrime13331)
        (by norm_num [auxProduct284345, auxPrime13331]) = 1 := by
      have hsub : ((auxProduct284345 : ℚ) ^ 2 * auxPrime13331) =
          (auxProduct284345 : ℚ) * auxCongruent3790603195 := by
        norm_num [auxProduct284345, auxCongruent3790603195, auxPrime13331]
      simpa only [hsub] using hmul
    rw [ratSquareClassOf_mul (by norm_num [auxProduct284345]) (by norm_num [auxPrime13331]),
      ratSquareClassOf_sq (by norm_num [auxProduct284345]), one_mul] at hmul'
    exact hq_ne1 hmul'
  have hk₁ : kummerHom hn_nz P₁ =
      Additive.ofMul (1, ratSquareClassOf (auxProduct284345 : ℚ) (by norm_num [auxProduct284345])) := by
    have hk := kummerHom_pointOfTorsorSolution hn_nz
      (by norm_num [auxProduct284345]) (by norm_num [auxProduct284345])
      (by norm_num) (by norm_num) (by norm_num) biquadratic_diagWitness_3790603195
    rw [hk]
    congr 1; ext1
    · have : ((auxProduct284345 * auxProduct284345 : ℤ) : ℚ) = (auxProduct284345 : ℚ) ^ 2 := by
        push_cast; ring
      simp_rw [this]
      exact ratSquareClassOf_sq (by norm_num [auxProduct284345])
    · rfl
  have hk₂ : kummerHom hn_nz P₂ =
      Additive.ofMul (ratSquareClassOf (auxProduct284345 : ℚ) (by norm_num [auxProduct284345]),
        ratSquareClassOf (185 : ℚ) (by norm_num)) := by
    have hk := kummerHom_pointOfTorsorSolution hn_nz
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      biquadratic_splitWitness_3790603195
    rw [hk]
    apply congrArg Additive.ofMul
    apply Prod.ext
    · have : ((1537 * 185 : ℤ) : ℚ) = (auxProduct284345 : ℚ) := by norm_num [auxProduct284345]
      simp_rw [this]
    · rfl
  have hk₁₂ : kummerHom hn_nz P₁ + kummerHom hn_nz P₂ =
      Additive.ofMul (ratSquareClassOf (auxProduct284345 : ℚ) (by norm_num [auxProduct284345]),
        ratSquareClassOf (auxProduct284345 : ℚ) (by norm_num [auxProduct284345]) *
          ratSquareClassOf (185 : ℚ) (by norm_num)) := by
    rw [hk₁, hk₂]
    change Additive.ofMul (1 * ratSquareClassOf (auxProduct284345 : ℚ) _,
      ratSquareClassOf (auxProduct284345 : ℚ) _ * ratSquareClassOf (185 : ℚ) _) = _
    rw [one_mul]
  refine ⟨P₁, P₂, fun a b hab ↦ ?_⟩
  refine freeRankPair_of_kummerIndep hn_pos P₁ P₂ ?_ ?_ ?_ a b ?_
  · rw [hk₁]; exact not_inTwoTorsionKummerImage_of_fst_one hn_pos hn_ne1 hP_ne1
  · rw [hk₂]; exact not_inTwoTorsionKummerImage_of_fst_pos hn_pos
      (by norm_num [auxProduct284345]) hP_ne1 hP_nen _
  · rw [hk₁₂]; exact not_inTwoTorsionKummerImage_of_fst_pos hn_pos
      (by norm_num [auxProduct284345]) hP_ne1 hP_nen _
  · rw [hab]; exact (isTwoTorsionPoint_iff hn_nz 0).mpr (Or.inl rfl)

/-- **Adelic `2`-Covering Solubility on `E_{414859355}`**:
the diagonal two-covering `(284345, 284345)` is everywhere locally soluble over `ℝ` and `ℚ_[ℓ]` for
every prime `ℓ`. -/
theorem adelicTwoCoveringSoluble_414859355_aux :
    AdelicTwoCoveringSoluble auxCongruent414859355 auxProduct284345 auxProduct284345 := by
  rw [auxCongruent414859355_eq]
  refine adelicTwoCoveringSoluble_diagonal_family_aux
    (by norm_num [auxProduct284345]) (by norm_num [auxPrime1459])
    (by norm_num [auxProduct284345]) ?_ ?_
  · intro p hp hp_dvd
    have hp_mem : p = 5 ∨ p = 29 ∨ p = 37 ∨ p = 53 := by
      have hfac : p ∣ 5 * 29 * 37 * 53 := Int.ofNat_dvd.mp (by simpa [auxProduct284345] using hp_dvd)
      rcases hp.dvd_mul.mp hfac with h1 | h53
      · rcases hp.dvd_mul.mp h1 with h2 | h37
        · rcases hp.dvd_mul.mp h2 with h5 | h29
          · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h29
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h37
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h53
    rcases hp_mem with rfl | rfl | rfl | rfl
    · refine ⟨by decide, by decide, ⟨2, by decide⟩⟩
    · refine ⟨by decide, by decide, ⟨3, by decide⟩⟩
    · refine ⟨by decide, by decide, ⟨4, by decide⟩⟩
    · refine ⟨by decide, by decide, ⟨9, by decide⟩⟩
  · intro r hr hr_dvd
    have hr_eq : r = 1459 := by
      have hq : Nat.Prime 1459 := by norm_num
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (Int.ofNat_dvd.mp (by simpa [auxPrime1459] using hr_dvd))
    subst hr_eq
    exact ⟨by decide, by decide, ⟨437, by decide⟩⟩

end TruthMines.Results.BsdCorankPairSelmerObstructions
