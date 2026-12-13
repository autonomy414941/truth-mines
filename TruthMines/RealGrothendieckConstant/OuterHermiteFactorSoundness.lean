import TruthMines.RealGrothendieckConstant.OuterHermiteProfileBounds
import TruthMines.RealGrothendieckConstant.SwarButterflySoundness
import TruthMines.RealGrothendieckConstant.OuterHermiteColNormChecker

/-!
# Soundness of Outer Hermite SVD Factor `ℓ¹` Norms and Gershgorin Column-`ℓ²` Certificates

Establishes the real-valued canonical factor definitions (`outerUeCoeff`, `outerUoCoeff`,
`outerVeCoeff`, `outerVoCoeff`, `outerEvenMatrix`, `outerOddMatrix`, `outerApproxProfile`) and
proves from the pure-kernel certificates in `OuterHermiteEvenFactorChecker`,
`OuterHermiteOddFactorChecker`, and `OuterHermiteColNormChecker`:

1. `outerVeCoeff_zero` and `outerEvenMatrix_zero`: exact vanishing of the `n = 0` even right-factor
   column.
2. `sum_abs_outerVeCoeff_lt_two`, `sum_abs_outerVoCoeff_lt_two`, `sum_abs_outerUeCoeff_lt_two`,
   `sum_abs_outerUoCoeff_lt_two`: direct unpacked `Nat` slot-sum `ℓ¹` bounds `< 2` on all `104`
   right-factor rows and all `1,472` left-factor rows, completely independent of SWAR folding.
3. `sum_abs_outerMatrices_total_lt`: total absolute entry bound `< 720` across all `(a, n)`.
4. `outerMatrixColSq_le`: certified Gershgorin column-`ℓ²` bounds for all `0 ≤ n < 633`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000

open scoped BigOperators

namespace TruthMines.RealGrothendieckConstant

noncomputable section

/-! ## 1. Canonical Quantized Outer Factor and Fourier Profile Definitions -/

/-- Left even SVD factor `U_e[a, q] = packed36Coeff(uePackedRows36[a], q) / 2^32`. -/
def outerUeCoeff (a q : ℕ) : ℝ :=
  (packed36Coeff (uePackedRows36.getD a 0) q : ℝ) / (2 : ℝ) ^ 32

/-- Left odd SVD factor `U_o[a, q] = packed36Coeff(uoPackedRows36[a], q) / 2^32`. -/
def outerUoCoeff (a q : ℕ) : ℝ :=
  (packed36Coeff (uoPackedRows36.getD a 0) q : ℝ) / (2 : ℝ) ^ 32

/-- Right even SVD factor `V_e[q, n] = packed36Coeff(vePackedCols36[n], q) / 2^32`. -/
def outerVeCoeff (q n : ℕ) : ℝ :=
  (packed36Coeff (vePackedCols36.getD n 0) q : ℝ) / (2 : ℝ) ^ 32

/-- Right odd SVD factor `V_o[q, n] = packed36Coeff(voPackedCols36[n], q) / 2^32`. -/
def outerVoCoeff (q n : ℕ) : ℝ :=
  (packed36Coeff (voPackedCols36.getD n 0) q : ℝ) / (2 : ℝ) ^ 32

/-- Reconstructed outer even Fourier matrix `G_ev(a, n) = ∑_{q < 104} U_e(a, q) V_e(q, n)`. -/
def outerEvenMatrix (a n : ℕ) : ℝ :=
  ∑ q ∈ Finset.range 104, outerUeCoeff a q * outerVeCoeff q n

/-- Reconstructed outer odd Fourier matrix `G_od(a, n) = ∑_{q < 104} U_o(a, q) V_o(q, n)`. -/
def outerOddMatrix (a n : ℕ) : ℝ :=
  ∑ q ∈ Finset.range 104, outerUoCoeff a q * outerVoCoeff q n

/-- `8π`-periodic trigonometric Fourier approximation to `condHermiteProfile j (outerPeriodicShift s)`. -/
def outerApproxProfile (j : ℕ) (s : ℝ) : ℝ :=
  if j % 2 = 0 then evalSin8Pi (outerEvenMatrix (j / 2)) 632 s
  else evalCos8Pi (outerOddMatrix (j / 2)) 632 s

lemma measurable_outerApproxProfile (j : ℕ) : Measurable (outerApproxProfile j) := by
  unfold outerApproxProfile
  split_ifs
  · exact measurable_evalSin8Pi _ 632
  · exact measurable_evalCos8Pi _ 632

/-! ## 2. Bit-Range & Total Left-Factor `ℓ¹` Certificate Imported from `OuterHermiteColNormChecker` -/

/-! ## 3. Direct Unpacked `Nat` Slot-Sum Soundness (`< 2` `ℓ¹` Bounds & Zero Column) -/

lemma natAbs_sub_two_pow_35 (v : ℕ) :
    (((v : ℤ) - ((1 <<< 35 : ℕ) : ℤ)).natAbs) =
      if v < (1 <<< 35) then (1 <<< 35) - v else v - (1 <<< 35) := by
  split_ifs with hlt
  · omega
  · omega

lemma packed36Coeff_and_pow (u k q : ℕ) (hq : q < k) :
    packed36Coeff (u &&& ((1 <<< (k * 36)) - 1)) q = packed36Coeff u q :=
  packed36Coeff_and_mask u k q hq

lemma packed36Coeff_shiftRight_mul (u k q : ℕ) :
    packed36Coeff (u >>> (k * 36)) q = packed36Coeff u (k + q) := by
  unfold packed36Coeff
  rw [nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow,
      nat_shiftRight_eq_div_pow u (36 * (k + q)), Nat.div_div_eq_div_mul, ← pow_add]
  have : k * 36 + 36 * q = 36 * (k + q) := by ring
  rw [this]

lemma packed36Coeff_zero_natAbs (u : ℕ) :
    (packed36Coeff u 0).natAbs =
      if (u &&& 0xfffffffff) < 0x800000000 then 0x800000000 - (u &&& 0xfffffffff)
      else (u &&& 0xfffffffff) - 0x800000000 := by
  unfold packed36Coeff
  simp only [Nat.mul_zero, Nat.shiftRight_zero]
  have hm36 : (1 <<< 36) - 1 = 0xfffffffff := by decide
  have hb35 : (1 <<< 35 : ℕ) = 0x800000000 := by decide
  rw [hm36, ← hb35]
  exact natAbs_sub_two_pow_35 _

lemma sumAbs36Tree_eq :
    ∀ (d count u : ℕ), count ≤ 1 <<< d →
      sumAbs36Tree d count u =
        ∑ q ∈ Finset.range count, (packed36Coeff u q).natAbs
  | _, 0, _, _ => by simp [sumAbs36Tree]
  | 0, count + 1, u, hle => by
      have hc0 : count = 0 := by
        rw [Nat.shiftLeft_eq] at hle; omega
      subst hc0
      simp only [sumAbs36Tree, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      exact (packed36Coeff_zero_natAbs u).symm
  | d + 1, count + 1, u, hle => by
      simp only [sumAbs36Tree, withStrictNat_eq]
      set half := 1 <<< d
      by_cases hc : count + 1 ≤ half
      · simp only [hc, ↓reduceIte]
        exact sumAbs36Tree_eq d (count + 1) u hc
      · simp only [hc, ↓reduceIte]
        have hlt : half < count + 1 := by omega
        have hrem : count + 1 - half ≤ half := by
          have h2 : 1 <<< (d + 1) = 2 * half := by
            dsimp [half]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
          omega
        rw [sumAbs36Tree_eq d half _ (le_refl _), sumAbs36Tree_eq d (count + 1 - half) _ hrem]
        have hsplit : count + 1 = half + (count + 1 - half) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun q hq => ?_
          rw [packed36Coeff_and_pow u half q (Finset.mem_range.mp hq)]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [packed36Coeff_shiftRight_mul]

lemma allShrZero_iff (sh : ℕ) :
    ∀ (xs : List ℕ), allShrZero sh xs = true ↔ ∀ x ∈ xs, x < 2 ^ sh
  | [] => by simp [allShrZero]
  | x :: xs => by
      simp only [allShrZero, List.mem_cons]
      have hx_iff : ((x >>> sh) == 0) = true ↔ x < 2 ^ sh := by
        rw [beq_iff_eq, nat_shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity)]
      by_cases hx : x < 2 ^ sh
      · have hx' : ((x >>> sh) == 0) = true := hx_iff.mpr hx
        simp only [hx', ↓reduceIte, allShrZero_iff sh xs]
        exact ⟨fun h y hy => hy.elim (fun he => he ▸ hx) (h y), fun h y hy => h y (Or.inr hy)⟩
      · have hx' : ((x >>> sh) == 0) = false := Bool.eq_false_iff.mpr (mt hx_iff.mp hx)
        simp only [hx', Bool.false_eq_true, ↓reduceIte, false_iff]
        intro h; exact hx (h x (Or.inl rfl))

lemma checkAll1472RowsL1_imp {rows : List ℕ} (hok : checkAll1472RowsL1 rows = true) :
    rows.length = 1472 ∧
      ∀ a < 1472, (∑ q ∈ Finset.range 104, (packed36Coeff (rows.getD a 0) q).natAbs) < 2 ^ 33 := by
  unfold checkAll1472RowsL1 at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hlen, hgo⟩
  refine ⟨hlen, ?_⟩
  have haux : ∀ (xs : List ℕ),
      checkAll1472RowsL1.go xs = true →
      ∀ idx < xs.length, (∑ q ∈ Finset.range 104, (packed36Coeff (xs.getD idx 0) q).natAbs) < 2 ^ 33 := by
    intro xs
    induction xs with
    | nil => intro _ idx hidx; simp at hidx
    | cons r rs ih =>
        intro h idx hidx
        simp only [checkAll1472RowsL1.go] at h
        by_cases hlt : sumAbs36Tree 7 104 r < 0x200000000
        · simp only [hlt, ↓reduceIte] at h
          rcases idx with _ | idx
          · simp only [List.getD_cons_zero]
            rw [sumAbs36Tree_eq 7 104 r (by decide)] at hlt
            have hhex : (0x200000000 : ℕ) = 2 ^ 33 := by decide
            exact hhex ▸ hlt
          · simp only [List.getD_cons_succ]
            exact ih h idx (Nat.lt_of_succ_lt_succ hidx)
        · simp [hlt] at h
  intro a ha
  exact haux rows hgo a (hlen.symm ▸ ha)

lemma sumColSlot36_eq (q : ℕ) :
    ∀ (cols : List ℕ) (acc : ℕ),
      sumColSlot36 ((1 <<< 36) - 1) (1 <<< 35) (36 * q) cols acc =
        acc + ∑ n ∈ Finset.range cols.length, (packed36Coeff (cols.getD n 0) q).natAbs
  | [], acc => by simp [sumColSlot36]
  | c :: cs, acc => by
      simp only [sumColSlot36, withStrictNat_eq, List.length_cons]
      rw [sumColSlot36_eq q cs, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have h0 : (packed36Coeff c q).natAbs =
          if ((c >>> (36 * q)) &&& ((1 <<< 36) - 1)) < (1 <<< 35)
          then (1 <<< 35) - ((c >>> (36 * q)) &&& ((1 <<< 36) - 1))
          else ((c >>> (36 * q)) &&& ((1 <<< 36) - 1)) - (1 <<< 35) := by
        unfold packed36Coeff
        exact natAbs_sub_two_pow_35 _
      rw [h0]
      omega

lemma checkAll104SlotsL1_imp {cols : List ℕ} (hok : checkAll104SlotsL1 cols = true) :
    cols.length = 633 ∧
      ∀ q < 104, (∑ n ∈ Finset.range 633, (packed36Coeff (cols.getD n 0) q).natAbs) < 2 ^ 33 := by
  unfold checkAll104SlotsL1 at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hlen, hloop⟩
  refine ⟨hlen, ?_⟩
  have haux : ∀ r ≤ 104, checkAll104SlotsL1.loopQ cols ((1 <<< 36) - 1) (1 <<< 35) (1 <<< 33) r = true →
      ∀ q, 104 - r ≤ q → q < 104 →
        (∑ n ∈ Finset.range cols.length, (packed36Coeff (cols.getD n 0) q).natAbs) < 2 ^ 33 := by
    intro r
    induction r with
    | zero => intro _ _ q hge hlt; omega
    | succ r ih =>
        intro hrle h q hge hlt
        unfold checkAll104SlotsL1.loopQ at h
        by_cases hcond : sumColSlot36 ((1 <<< 36) - 1) (1 <<< 35) (36 * (104 - (r + 1))) cols 0 < 1 <<< 33
        · simp only [hcond, ↓reduceIte] at h
          by_cases hq_eq : q = 104 - (r + 1)
          · subst hq_eq
            rw [sumColSlot36_eq, zero_add] at hcond
            simpa [Nat.shiftLeft_eq] using hcond
          · exact ih (Nat.le_of_succ_le hrle) h q (by omega) hlt
        · simp only [hcond, ↓reduceIte] at h
          exact Bool.noConfusion h
  intro q hq
  rw [← hlen]
  exact haux 104 (le_refl _) hloop q (by omega) hq

lemma cast_abs_packed36_div_32 (u q : ℕ) :
    |(packed36Coeff u q : ℝ) / (2 : ℝ) ^ 32| =
      (((packed36Coeff u q).natAbs : ℕ) : ℝ) / (2 : ℝ) ^ 32 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem sum_abs_outerUeCoeff_lt_two {a : ℕ} (ha : a < 1472) :
    (∑ q ∈ Finset.range 104, |outerUeCoeff a q|) < 2 := by
  have h := (checkAll1472RowsL1_imp outerLeftFactorUeL1_ok).2 a ha
  unfold outerUeCoeff
  simp_rw [cast_abs_packed36_div_32, ← Finset.sum_div, ← Nat.cast_sum]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32)]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ 32 = ((2 ^ 33 : ℕ) : ℝ) := by norm_num
  rw [h2]
  exact_mod_cast h

theorem sum_abs_outerUoCoeff_lt_two {a : ℕ} (ha : a < 1472) :
    (∑ q ∈ Finset.range 104, |outerUoCoeff a q|) < 2 := by
  have h := (checkAll1472RowsL1_imp outerLeftFactorUoL1_ok).2 a ha
  unfold outerUoCoeff
  simp_rw [cast_abs_packed36_div_32, ← Finset.sum_div, ← Nat.cast_sum]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32)]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ 32 = ((2 ^ 33 : ℕ) : ℝ) := by norm_num
  rw [h2]
  exact_mod_cast h

theorem sum_abs_outerVeCoeff_lt_two {q : ℕ} (hq : q < 104) :
    (∑ n ∈ Finset.range 633, |outerVeCoeff q n|) < 2 := by
  have h := (checkAll104SlotsL1_imp outerRightFactorVeL1_ok).2 q hq
  unfold outerVeCoeff
  simp_rw [cast_abs_packed36_div_32, ← Finset.sum_div, ← Nat.cast_sum]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32)]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ 32 = ((2 ^ 33 : ℕ) : ℝ) := by norm_num
  rw [h2]
  exact_mod_cast h

theorem sum_abs_outerVoCoeff_lt_two {q : ℕ} (hq : q < 104) :
    (∑ n ∈ Finset.range 633, |outerVoCoeff q n|) < 2 := by
  have h := (checkAll104SlotsL1_imp outerRightFactorVoL1_ok).2 q hq
  unfold outerVoCoeff
  simp_rw [cast_abs_packed36_div_32, ← Finset.sum_div, ← Nat.cast_sum]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32)]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ 32 = ((2 ^ 33 : ℕ) : ℝ) := by norm_num
  rw [h2]
  exact_mod_cast h

theorem outerVeCoeff_zero {q : ℕ} (hq : q < 104) : outerVeCoeff q 0 = 0 := by
  have hlen := (checkAll104SlotsL1_imp outerRightFactorVeL1_ok).1
  have hz := outerVeZeroCol_ok
  simp only [beq_iff_eq, repLimbMaskStrict_eq] at hz
  have hget : vePackedCols36.getD 0 0 = vePackedCols36.headD 0 := by
    cases hve : vePackedCols36 with
    | nil => rw [hve] at hlen; simp at hlen
    | cons x xs => rfl
  unfold outerVeCoeff
  rw [hget, hz]
  have hrep := repLimbMask_eq_sum 104 36 (1 <<< 35) (by decide) (by decide)
  rw [hrep]
  have hlimb := natLimb_sum_pow_eq 36 104 (by decide) (fun _ => 1 <<< 35)
    (fun _ _ => by decide) q hq
  have hp : packed36Coeff (∑ i ∈ Finset.range 104, (1 <<< 35) * (2 ^ 36) ^ i) q = 0 := by
    unfold packed36Coeff
    have hm36 : (1 <<< 36) - 1 = 2 ^ 36 - 1 := by decide
    rw [hm36, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
    unfold natLimb at hlimb
    have hmul : q * 36 = 36 * q := by ring
    rw [hmul] at hlimb
    rw [hlimb]
    simp
  rw [hp]
  simp

theorem outerEvenMatrix_zero (a : ℕ) : outerEvenMatrix a 0 = 0 := by
  unfold outerEvenMatrix
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [outerVeCoeff_zero (Finset.mem_range.mp hq), mul_zero]

lemma sumAllRows104Acc_eq :
    ∀ (rs : List ℕ) (acc : ℕ),
      sumAllRows104Acc rs acc =
        acc + ∑ a ∈ Finset.range rs.length,
          ∑ q ∈ Finset.range 104, (packed36Coeff (rs.getD a 0) q).natAbs
  | [], acc => by simp [sumAllRows104Acc]
  | r :: rs, acc => by
      simp only [sumAllRows104Acc, withStrictNat_eq, List.length_cons]
      rw [sumAllRows104Acc_eq rs, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, sumAbs36Tree_eq 7 104 r (by decide)]
      omega

theorem sum_abs_outerMatrices_total_lt :
    (∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633,
      (|outerEvenMatrix a n| + |outerOddMatrix a n|)) < 720 := by
  have hbit := outerFactorBitRangesAndTotalL1_ok
  unfold checkOuterFactorBitRangesAndTotalL1 at hbit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
  rcases hbit with ⟨⟨_, hu_tot⟩, ho_tot⟩
  have h_of_len : ∀ {rs : List ℕ} {L : ℕ}, rs.length = L →
      sumAllRows104Acc rs 0 =
        ∑ a ∈ Finset.range L, ∑ q ∈ Finset.range 104, (packed36Coeff (rs.getD a 0) q).natAbs := by
    intro rs L hL
    rw [sumAllRows104Acc_eq rs 0, zero_add, hL]
  have hue_len := (checkAll1472RowsL1_imp outerLeftFactorUeL1_ok).1
  have huo_len := (checkAll1472RowsL1_imp outerLeftFactorUoL1_ok).1
  rw [h_of_len hue_len] at hu_tot
  rw [h_of_len huo_len] at ho_tot
  have hue_real : (∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104, |outerUeCoeff a q|) < 180 := by
    unfold outerUeCoeff
    simp_rw [cast_abs_packed36_div_32, ← Finset.sum_div, ← Nat.cast_sum]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32)]
    have h180 : (180 : ℝ) * (2 : ℝ) ^ 32 = ((0xb400000000 : ℕ) : ℝ) := by norm_num
    rw [h180]; exact_mod_cast hu_tot
  have huo_real : (∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104, |outerUoCoeff a q|) < 180 := by
    unfold outerUoCoeff
    simp_rw [cast_abs_packed36_div_32, ← Finset.sum_div, ← Nat.cast_sum]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 32)]
    have h180 : (180 : ℝ) * (2 : ℝ) ^ 32 = ((0xb400000000 : ℕ) : ℝ) := by norm_num
    rw [h180]; exact_mod_cast ho_tot
  have h_ev : (∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633, |outerEvenMatrix a n|) ≤
      2 * ∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104, |outerUeCoeff a q| := by
    calc (∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633, |outerEvenMatrix a n|)
        ≤ ∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633,
            ∑ q ∈ Finset.range 104, |outerUeCoeff a q| * |outerVeCoeff q n| := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun n _ => ?_
          unfold outerEvenMatrix
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
          exact abs_mul _ _
      _ = ∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104,
            |outerUeCoeff a q| * (∑ n ∈ Finset.range 633, |outerVeCoeff q n|) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104, |outerUeCoeff a q| * 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q hq => ?_
          exact mul_le_mul_of_nonneg_left
            (le_of_lt (sum_abs_outerVeCoeff_lt_two (Finset.mem_range.mp hq))) (abs_nonneg _)
      _ = 2 * ∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104, |outerUeCoeff a q| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  have h_od : (∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633, |outerOddMatrix a n|) ≤
      2 * ∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104, |outerUoCoeff a q| := by
    calc (∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633, |outerOddMatrix a n|)
        ≤ ∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633,
            ∑ q ∈ Finset.range 104, |outerUoCoeff a q| * |outerVoCoeff q n| := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun n _ => ?_
          unfold outerOddMatrix
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
          exact abs_mul _ _
      _ = ∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104,
            |outerUoCoeff a q| * (∑ n ∈ Finset.range 633, |outerVoCoeff q n|) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104, |outerUoCoeff a q| * 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q hq => ?_
          exact mul_le_mul_of_nonneg_left
            (le_of_lt (sum_abs_outerVoCoeff_lt_two (Finset.mem_range.mp hq))) (abs_nonneg _)
      _ = 2 * ∑ a ∈ Finset.range 1472, ∑ q ∈ Finset.range 104, |outerUoCoeff a q| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hsplit : (∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633,
      (|outerEvenMatrix a n| + |outerOddMatrix a n|)) =
      (∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633, |outerEvenMatrix a n|) +
        (∑ a ∈ Finset.range 1472, ∑ n ∈ Finset.range 633, |outerOddMatrix a n|) := by
    simp_rw [Finset.sum_add_distrib]
  linarith

/-! ## 4. Gershgorin Quadratic Form Inequality and Certified Column-`ℓ²` Bounds -/

/-- Pure algebraic Gershgorin quadratic upper bound over `ℤ`:
`∑_{a < A} (∑_{q < Q} U_{a,q} v_q)^2 ≤ ∑_{q < Q} ((U^T U)_{q,q} + ∑_{p ≠ q} |(U^T U)_{q,p}|) v_q^2`. -/
lemma gershgorin_int_quad_le (A Q : ℕ) (U : ℕ → ℕ → ℤ) (v : ℕ → ℤ) :
    (∑ a ∈ Finset.range A, (∑ q ∈ Finset.range Q, U a q * v q) ^ 2) ≤
      ∑ q ∈ Finset.range Q,
        ((∑ a ∈ Finset.range A, U a q * U a q) +
          ∑ p ∈ (Finset.range Q).filter (· ≠ q),
            |∑ a ∈ Finset.range A, U a q * U a p|) * (v q) ^ 2 := by
  let G : ℕ → ℕ → ℤ := fun q p => ∑ a ∈ Finset.range A, U a q * U a p
  have hsym : ∀ q p, G q p = G p q := fun q p =>
    Finset.sum_congr rfl fun a _ => by ring
  have hexp : (∑ a ∈ Finset.range A, (∑ q ∈ Finset.range Q, U a q * v q) ^ 2) =
      ∑ q ∈ Finset.range Q, ∑ p ∈ Finset.range Q, G q p * (v q * v p) := by
    calc (∑ a ∈ Finset.range A, (∑ q ∈ Finset.range Q, U a q * v q) ^ 2)
        = ∑ a ∈ Finset.range A,
            ∑ q ∈ Finset.range Q, ∑ p ∈ Finset.range Q, (U a q * U a p) * (v q * v p) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ q ∈ Finset.range Q, ∑ p ∈ Finset.range Q, G q p * (v q * v p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
  rw [hexp]
  -- Multiply by 2 (`2 * LHS ≤ 2 * RHS`) to avoid integer division by 2:
  suffices h2 : 2 * (∑ q ∈ Finset.range Q, ∑ p ∈ Finset.range Q, G q p * (v q * v p)) ≤
      2 * ∑ q ∈ Finset.range Q,
        (G q q + ∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p|) * (v q) ^ 2 by
    dsimp only [G] at h2 ⊢
    linarith
  have hpt : ∀ q ∈ Finset.range Q,
      2 * (∑ p ∈ Finset.range Q, G q p * (v q * v p)) ≤
        2 * G q q * (v q) ^ 2 +
          ∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p| * ((v q) ^ 2 + (v p) ^ 2) := by
    intro q hq
    rw [← Finset.add_sum_erase _ _ hq, mul_add]
    have herase : (Finset.range Q).erase q = (Finset.range Q).filter (· ≠ q) := by
      ext p; simp [Finset.mem_erase, and_comm]
    rw [herase, Finset.mul_sum]
    have hdiag : 2 * (G q q * (v q * v q)) = 2 * G q q * (v q) ^ 2 := by ring
    rw [hdiag]
    refine add_le_add (le_refl _) (Finset.sum_le_sum fun p _ => ?_)
    have habs : 2 * (G q p * (v q * v p)) ≤ 2 * (|G q p| * (|v q| * |v p|)) := by
      have h1 : G q p * (v q * v p) ≤ |G q p * (v q * v p)| := le_abs_self _
      rw [abs_mul, abs_mul] at h1
      linarith
    have ham : 2 * (|v q| * |v p|) ≤ (v q) ^ 2 + (v p) ^ 2 := by
      have hsq : 0 ≤ (|v q| - |v p|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (v q), sq_abs (v p)]
    calc 2 * (G q p * (v q * v p))
        ≤ |G q p| * (2 * (|v q| * |v p|)) := by linarith
      _ ≤ |G q p| * ((v q) ^ 2 + (v p) ^ 2) := mul_le_mul_of_nonneg_left ham (abs_nonneg _)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  have hswap :
      (∑ q ∈ Finset.range Q,
        ∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p| * ((v q) ^ 2 + (v p) ^ 2)) =
      2 * ∑ q ∈ Finset.range Q,
        (∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p|) * (v q) ^ 2 := by
    have hsplit_inner : ∀ q,
        (∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p| * ((v q) ^ 2 + (v p) ^ 2)) =
          (∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p| * (v q) ^ 2) +
            (∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p| * (v p) ^ 2) := by
      intro q; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    have hsecond :
        (∑ q ∈ Finset.range Q, ∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p| * (v p) ^ 2) =
        ∑ p ∈ Finset.range Q, ∑ q ∈ (Finset.range Q).filter (· ≠ p), |G p q| * (v p) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hne : p = q
      · subst hne; simp
      · have hne' : q ≠ p := Ne.symm hne
        simp [hne, hne', hsym q p]
    rw [hsecond]
    have hpull : ∀ x,
        (∑ p ∈ (Finset.range Q).filter (· ≠ x), |G x p| * (v x) ^ 2) =
          (∑ p ∈ (Finset.range Q).filter (· ≠ x), |G x p|) * (v x) ^ 2 :=
      fun x => (Finset.sum_mul _ _ _).symm
    simp_rw [hpull]
    ring
  rw [hswap]
  have hlhs_eq :
      (∑ x ∈ Finset.range Q, 2 * G x x * v x ^ 2) +
        2 * ∑ q ∈ Finset.range Q, (∑ p ∈ (Finset.range Q).filter (· ≠ q), |G q p|) * v q ^ 2 =
      2 * ∑ x ∈ Finset.range Q,
        (G x x + ∑ p ∈ (Finset.range Q).filter (· ≠ x), |G x p|) * v x ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  exact le_of_eq hlhs_eq

/-- Direct verification in `0.2s` that `outerGershEvenWeights104` and `outerGershOddWeights104`
bound the exact integer Gram row sums `G_{q,q} + ∑_{p ≠ q} |G_{q,p}|` via `computeGershgorinWeights104`,
Wait: `checkGershSlice26` is ALREADY proved in `outerGershEven{Principal,Secondary,MidRank,TailRank}_ok`
and `outerGershOdd{Principal,Secondary,MidRank,TailRank}_ok`! Let's prove `checkGershSlice26_imp`
directly from `applyStrideSteps_mkExpandStrideSteps_eq`! -/
lemma computeBiasedColSums104_getD (rows : List ℕ)
    (hlen : rows.length = 1472)
    (hcap : ∀ r ∈ rows, r < 2 ^ (104 * 36)) :
    (computeBiasedColSums104 rows).length = 104 ∧
      ∀ q < 104, (computeBiasedColSums104 rows).getD q 0 =
        ∑ a ∈ Finset.range 1472, natLimb 36 (rows.getD a 0) q := by
  unfold computeBiasedColSums104
  simp only [withStrictNat_eq, withStrictListNat_eq, id_eq]
  -- Each row `p` expands via `mkExpandStrideSteps 7 36 64`:
  have hexp_row : ∀ p : ℕ, p < 2 ^ (104 * 36) →
      applyStrideSteps (mkExpandStrideSteps 7 36 64) p =
        ∑ q ∈ Finset.range 128, natLimb 36 p q * (2 ^ 64) ^ q := by
    intro p hp
    have hp128 : p < 2 ^ (2 ^ 7 * 36) :=
      lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega))
    have hsum := nat_eq_sum_natLimb 36 (2 ^ 7) p hp128
    conv_lhs => rw [hsum]
    exact applyStrideSteps_mkExpandStrideSteps_eq 7 36 64 (by decide) (by decide) (by decide)
      (natLimb 36 p) (fun i _ => natLimb_lt 36 p i)
  have hsum_loop : ∀ (xs : List ℕ) (acc : ℕ),
      (∀ r ∈ xs, r < 2 ^ (104 * 36)) →
      computeBiasedColSums104.sumLoop (mkExpandStrideSteps 7 36 64) xs acc =
        acc + ∑ a ∈ Finset.range xs.length,
          ∑ q ∈ Finset.range 128, natLimb 36 (xs.getD a 0) q * (2 ^ 64) ^ q := by
    intro xs
    induction xs with
    | nil => intro acc _; simp [computeBiasedColSums104.sumLoop]
    | cons p ps ih =>
        intro acc hps
        simp only [computeBiasedColSums104.sumLoop, withStrictNat_eq, List.length_cons]
        rw [ih _ (fun r hr => hps r (List.mem_cons.mpr (Or.inr hr))),
            hexp_row p (hps p (List.mem_cons.mpr (Or.inl rfl))),
            Finset.sum_range_succ' (fun a => ∑ q ∈ Finset.range 128, natLimb 36 ((p :: ps).getD a 0) q * (2 ^ 64) ^ q)]
        dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        ring
  have htot : computeBiasedColSums104.sumLoop (mkExpandStrideSteps 7 36 64) rows 0 =
      ∑ q ∈ Finset.range 128,
        (∑ a ∈ Finset.range 1472, natLimb 36 (rows.getD a 0) q) * (2 ^ 64) ^ q := by
    rw [hsum_loop rows 0 hcap, zero_add, hlen, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
  have hcol_lt : ∀ q < 128, (∑ a ∈ Finset.range 1472, natLimb 36 (rows.getD a 0) q) < 2 ^ 64 := by
    intro q _
    calc (∑ a ∈ Finset.range 1472, natLimb 36 (rows.getD a 0) q)
        ≤ ∑ _a ∈ Finset.range 1472, (2 ^ 36 - 1) :=
          Finset.sum_le_sum fun a _ => Nat.le_sub_one_of_lt (natLimb_lt 36 _ q)
      _ = 1472 * (2 ^ 36 - 1) := by simp
      _ < 2 ^ 64 := by decide
  have hextract_len : ∀ (k u : ℕ), (computeBiasedColSums104.extract104 ((1 <<< 64) - 1) k u).length = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro u; simp only [computeBiasedColSums104.extract104, List.length_cons, ih]
  have hextract_get : ∀ (k u idx : ℕ), idx < k →
      (computeBiasedColSums104.extract104 ((1 <<< 64) - 1) k u).getD idx 0 = natLimb 64 u idx := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
        intro u idx hidx
        rcases idx with _ | idx
        · simp only [computeBiasedColSums104.extract104, List.getD_cons_zero, natLimb, Nat.zero_mul, Nat.shiftLeft_eq, one_mul]
          rw [nat_and_two_pow_sub_one, pow_zero, Nat.div_one]
        · simp only [computeBiasedColSums104.extract104, List.getD_cons_succ]
          rw [ih (u >>> 64) idx (Nat.lt_of_succ_lt_succ hidx)]
          unfold natLimb
          rw [nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
          have : 64 + idx * 64 = (idx + 1) * 64 := by ring
          rw [this]
  refine ⟨hextract_len 104 _, fun q hq => ?_⟩
  rw [hextract_get 104 _ q hq, htot,
      natLimb_sum_pow_eq 64 128 (by decide) _ hcol_lt q (by omega)]

lemma accumBiasedGramSlice26_limb (qLo : ℕ) (rows : List ℕ)
    (hlen : rows.length = 1472) (hcap : ∀ r ∈ rows, r < 2 ^ (104 * 36))
    (j p : ℕ) (hj : j < 26) (hp : p < 104) :
    natLimb 84 (((accumBiasedGramSlice26 qLo rows) >>> (8736 * j)) &&& ((1 <<< 8736) - 1)) p =
      ∑ a ∈ Finset.range 1472,
        natLimb 36 (rows.getD a 0) (qLo + j) * natLimb 36 (rows.getD a 0) p := by
  unfold accumBiasedGramSlice26
  have hexp_r : ∀ r : ℕ, r < 2 ^ (104 * 36) →
      applyStrideSteps (mkExpandStrideSteps 7 36 84) r =
        ∑ p' ∈ Finset.range 104, natLimb 36 r p' * (2 ^ 84) ^ p' := by
    intro r hr
    have hr128 : r < 2 ^ (2 ^ 7 * 36) :=
      lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
    conv_lhs => rw [nat_eq_sum_natLimb 36 (2 ^ 7) r hr128]
    rw [applyStrideSteps_mkExpandStrideSteps_eq 7 36 84 (by decide) (by decide) (by decide)
      (natLimb 36 r) (fun i _ => natLimb_lt 36 r i)]
    have hsplit : (2 ^ 7 : ℕ) = 104 + 24 := by decide
    rw [hsplit, Finset.sum_range_add]
    have hz : (∑ x ∈ Finset.range 24, natLimb 36 r (104 + x) * (2 ^ 84) ^ (104 + x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : natLimb 36 r (104 + x) = 0 := by
        unfold natLimb
        rw [Nat.div_eq_zero_iff_lt (by positivity) |>.mpr
          (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_mod]
      rw [h0, zero_mul]
    rw [hz, add_zero]
  have hexp_c : ∀ r : ℕ,
      applyStrideSteps (mkExpandStrideSteps 5 36 8736) ((r >>> (qLo * 36)) &&& ((1 <<< (26 * 36)) - 1)) =
        ∑ j' ∈ Finset.range 26, natLimb 36 r (qLo + j') * (2 ^ 8736) ^ j' := by
    intro r
    set sl := (r >>> (qLo * 36)) &&& ((1 <<< (26 * 36)) - 1) with hsl_def
    have hmask26 : (1 <<< (26 * 36)) - 1 = 2 ^ (26 * 36) - 1 := by
      rw [Nat.shiftLeft_eq, one_mul]
    have hsl_mod : sl = (r / 2 ^ (qLo * 36)) % 2 ^ (26 * 36) := by
      rw [hsl_def, hmask26, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
    have hsl_lt26 : sl < 2 ^ (26 * 36) := by
      rw [hsl_mod]
      exact Nat.mod_lt _ (by positivity)
    have hsl_lt32 : sl < 2 ^ (2 ^ 5 * 36) :=
      lt_of_lt_of_le hsl_lt26 (Nat.pow_le_pow_right (by decide) (by decide))
    conv_lhs => rw [nat_eq_sum_natLimb 36 (2 ^ 5) sl hsl_lt32]
    rw [applyStrideSteps_mkExpandStrideSteps_eq 5 36 8736 (by decide) (by decide) (by decide)
      (natLimb 36 sl) (fun i _ => natLimb_lt 36 sl i)]
    have hsplit : (2 ^ 5 : ℕ) = 26 + 6 := by decide
    rw [hsplit, Finset.sum_range_add]
    have hz : (∑ x ∈ Finset.range 6, natLimb 36 sl (26 + x) * (2 ^ 8736) ^ (26 + x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : natLimb 36 sl (26 + x) = 0 := by
        unfold natLimb
        rw [Nat.div_eq_zero_iff_lt (by positivity) |>.mpr
          (lt_of_lt_of_le hsl_lt26 (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_mod]
      rw [h0, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    have hj'_lt := Finset.mem_range.mp hj'
    congr 1
    -- `natLimb 36 sl j' = natLimb 36 r (qLo + j')`:
    unfold natLimb
    rw [hsl_mod]
    have hmod_div : ((r / 2 ^ (qLo * 36)) % 2 ^ (26 * 36)) / 2 ^ (j' * 36) % 2 ^ 36 =
        (r / 2 ^ (qLo * 36)) / 2 ^ (j' * 36) % 2 ^ 36 := by
      have hpow : 2 ^ (26 * 36) = 2 ^ (j' * 36) * (2 ^ 36 * 2 ^ ((25 - j') * 36)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]
      exact mod_mul_div_mod _ _ _ _ (by positivity)
    rw [hmod_div, Nat.div_div_eq_div_mul, ← pow_add]
    have : qLo * 36 + j' * 36 = (qLo + j') * 36 := by ring
    rw [this]
  -- Flatten `uCol8736 * uRow84` into `26 * 104` `84`-bit limbs:
  have hprod_row : ∀ r : ℕ, r < 2 ^ (104 * 36) →
      applyStrideSteps (mkExpandStrideSteps 5 36 8736) ((r >>> (qLo * 36)) &&& ((1 <<< (26 * 36)) - 1)) *
        applyStrideSteps (mkExpandStrideSteps 7 36 84) r =
      ∑ idx ∈ Finset.range (26 * 104),
        (natLimb 36 r (qLo + idx / 104) * natLimb 36 r (idx % 104)) * (2 ^ 84) ^ idx := by
    intro r hr
    rw [hexp_c r, hexp_r r hr, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hbij : ∀ j' < 26,
        (∑ p' ∈ Finset.range 104,
          (natLimb 36 r (qLo + j') * (2 ^ 8736) ^ j') * (natLimb 36 r p' * (2 ^ 84) ^ p')) =
        ∑ p' ∈ Finset.range 104,
          (natLimb 36 r (qLo + (j' * 104 + p') / 104) * natLimb 36 r ((j' * 104 + p') % 104)) *
            (2 ^ 84) ^ (j' * 104 + p') := by
      intro j' _
      refine Finset.sum_congr rfl fun p' hp' => ?_
      have hp'_lt := Finset.mem_range.mp hp'
      have hdiv : (j' * 104 + p') / 104 = j' := by
        rw [mul_comm j' 104, Nat.mul_add_div (by decide), Nat.div_eq_zero_iff_lt (by decide) |>.mpr hp'_lt, add_zero]
      have hmod : (j' * 104 + p') % 104 = p' := by
        rw [mul_comm j' 104, Nat.mul_add_mod, Nat.mod_eq_of_lt hp'_lt]
      have hpow8736 : (2 ^ 8736 : ℕ) ^ j' = (2 ^ 84) ^ (j' * 104) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [hdiv, hmod, pow_add, hpow8736]
      ring
    -- Use `Finset.sum_mul_eq_sum_sum` (`∑ idx < 26 * 104` = `∑ j' < 26, ∑ p' < 104`):
    have hflat : ∀ (m : ℕ) (f : ℕ → ℕ),
        (∑ idx ∈ Finset.range (m * 104), f idx) =
          ∑ j' ∈ Finset.range m, ∑ p' ∈ Finset.range 104, f (j' * 104 + p') := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
          have hm : (m + 1) * 104 = m * 104 + 104 := by ring
          rw [hm, Finset.sum_range_add, ihm,
              Finset.sum_range_succ (fun j' => ∑ p' ∈ Finset.range 104, f (j' * 104 + p')) m]
    rw [hflat 26]
    refine Finset.sum_congr rfl fun j' hj' => hbij j' (Finset.mem_range.mp hj')
  have hloop_eq : ∀ (xs : List ℕ) (acc : ℕ),
      (∀ r ∈ xs, r < 2 ^ (104 * 36)) →
      accumBiasedGramSlice26.loop (mkExpandStrideSteps 7 36 84)
        (mkExpandStrideSteps 5 36 8736) (qLo * 36) ((1 <<< (26 * 36)) - 1) xs acc =
      acc + ∑ a ∈ Finset.range xs.length,
        ∑ idx ∈ Finset.range (26 * 104),
          (natLimb 36 (xs.getD a 0) (qLo + idx / 104) * natLimb 36 (xs.getD a 0) (idx % 104)) *
            (2 ^ 84) ^ idx := by
    intro xs
    induction xs with
    | nil => intro acc _; simp [accumBiasedGramSlice26.loop]
    | cons r rs ih =>
        intro acc hrs
        simp only [accumBiasedGramSlice26.loop, withStrictNat_eq, List.length_cons]
        rw [ih _ (fun x hx => hrs x (List.mem_cons.mpr (Or.inr hx))),
            hprod_row r (hrs r (List.mem_cons.mpr (Or.inl rfl))),
            Finset.sum_range_succ' (fun a => ∑ idx ∈ Finset.range (26 * 104),
              (natLimb 36 ((r :: rs).getD a 0) (qLo + idx / 104) * natLimb 36 ((r :: rs).getD a 0) (idx % 104)) *
                (2 ^ 84) ^ idx)]
        dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        ring
  have hgram : accumBiasedGramSlice26.loop (mkExpandStrideSteps 7 36 84)
      (mkExpandStrideSteps 5 36 8736) (qLo * 36) ((1 <<< (26 * 36)) - 1) rows 0 =
      ∑ idx ∈ Finset.range (26 * 104),
        (∑ a ∈ Finset.range 1472,
          natLimb 36 (rows.getD a 0) (qLo + idx / 104) * natLimb 36 (rows.getD a 0) (idx % 104)) *
          (2 ^ 84) ^ idx := by
    rw [hloop_eq rows 0 hcap, zero_add, hlen, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => (Finset.sum_mul _ _ _).symm
  rw [hgram]
  have hslot_lt : ∀ idx < 26 * 104,
      (∑ a ∈ Finset.range 1472,
        natLimb 36 (rows.getD a 0) (qLo + idx / 104) * natLimb 36 (rows.getD a 0) (idx % 104)) <
      2 ^ 84 := by
    intro idx _
    calc (∑ a ∈ Finset.range 1472,
          natLimb 36 (rows.getD a 0) (qLo + idx / 104) * natLimb 36 (rows.getD a 0) (idx % 104))
        ≤ ∑ _a ∈ Finset.range 1472, (2 ^ 36 - 1) * (2 ^ 36 - 1) :=
          Finset.sum_le_sum fun a _ => Nat.mul_le_mul
            (Nat.le_sub_one_of_lt (natLimb_lt 36 _ _))
            (Nat.le_sub_one_of_lt (natLimb_lt 36 _ _))
      _ = 1472 * ((2 ^ 36 - 1) * (2 ^ 36 - 1)) := by simp
      _ < 2 ^ 84 := by decide
  set gramVal := ∑ idx ∈ Finset.range (26 * 104),
      (∑ a ∈ Finset.range 1472,
        natLimb 36 (rows.getD a 0) (qLo + idx / 104) * natLimb 36 (rows.getD a 0) (idx % 104)) *
        (2 ^ 84) ^ idx
  -- Extract `84`-bit limb `p` of `(gramVal >>> (8736 * j)) &&& (2^8736 - 1)` = `natLimb 84 gramVal (j * 104 + p)`:
  have hlimb_eq : natLimb 84 ((gramVal >>> (8736 * j)) &&& ((1 <<< 8736) - 1)) p =
      natLimb 84 gramVal (j * 104 + p) := by
    unfold natLimb
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
    have hpow : 2 ^ 8736 = 2 ^ (p * 84) * (2 ^ 84 * 2 ^ ((103 - p) * 84)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow, mod_mul_div_mod _ _ _ _ (by positivity), Nat.div_div_eq_div_mul, ← pow_add]
    have : 8736 * j + p * 84 = (j * 104 + p) * 84 := by ring
    rw [this]
  rw [hlimb_eq, natLimb_sum_pow_eq 84 (26 * 104) (by decide) _ hslot_lt (j * 104 + p) (by omega)]
  have hdiv : (j * 104 + p) / 104 = j := by
    rw [mul_comm j 104, Nat.mul_add_div (by decide), Nat.div_eq_zero_iff_lt (by decide) |>.mpr hp, add_zero]
  have hmod : (j * 104 + p) % 104 = p := by
    rw [mul_comm j 104, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  rw [hdiv, hmod]

lemma raw_gram_to_signed (rows : List ℕ) (q p : ℕ) :
    (∑ a ∈ Finset.range 1472, packed36Coeff (rows.getD a 0) q * packed36Coeff (rows.getD a 0) p) =
      (((∑ a ∈ Finset.range 1472,
          natLimb 36 (rows.getD a 0) q * natLimb 36 (rows.getD a 0) p) + (1472 <<< 70) : ℕ) : ℤ) -
      ((((∑ a ∈ Finset.range 1472, natLimb 36 (rows.getD a 0) q) +
         (∑ a ∈ Finset.range 1472, natLimb 36 (rows.getD a 0) p)) <<< 35 : ℕ) : ℤ) := by
  have hp_eq : ∀ u r, packed36Coeff u r = (natLimb 36 u r : ℤ) - ((2 ^ 35 : ℕ) : ℤ) := by
    intro u r
    unfold packed36Coeff natLimb
    have hmul : 36 * r = r * 36 := by ring
    have hm : (1 <<< 36) - 1 = 2 ^ 36 - 1 := by decide
    have hb : (1 <<< 35 : ℕ) = 2 ^ 35 := by decide
    rw [hmul, hm, hb, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
  simp_rw [hp_eq]
  have h70 : ((1472 <<< 70 : ℕ) : ℤ) = ∑ _a ∈ Finset.range 1472, ((2 ^ 35 : ℕ) : ℤ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    decide
  have h35 : ((((∑ a ∈ Finset.range 1472, natLimb 36 (rows.getD a 0) q) +
      (∑ a ∈ Finset.range 1472, natLimb 36 (rows.getD a 0) p)) <<< 35 : ℕ) : ℤ) =
      ((2 ^ 35 : ℕ) : ℤ) * (∑ a ∈ Finset.range 1472, (natLimb 36 (rows.getD a 0) q : ℤ)) +
      ((2 ^ 35 : ℕ) : ℤ) * (∑ a ∈ Finset.range 1472, (natLimb 36 (rows.getD a 0) p : ℤ)) := by
    rw [Nat.shiftLeft_eq]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum]
    ring
  rw [Nat.cast_add, h70, h35, Nat.cast_sum]
  simp_rw [Nat.cast_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hcomb : ∀ (f1 f2 f3 f4 : ℕ → ℤ),
      (∑ a ∈ Finset.range 1472, f1 a) + (∑ a ∈ Finset.range 1472, f2 a) -
        ((∑ a ∈ Finset.range 1472, f3 a) + (∑ a ∈ Finset.range 1472, f4 a)) =
      ∑ a ∈ Finset.range 1472, (f1 a + f2 a - f3 a - f4 a) := by
    intro f1 f2 f3 f4
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hcomb]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma gershRowFromBiased84_eq (rows : List ℕ)
    (hlen : rows.length = 1472) (hcap : ∀ r ∈ rows, r < 2 ^ (104 * 36))
    (qLo j : ℕ) (hj : j < 26) (hq_lt : qLo + j < 104) :
    let colSums := computeBiasedColSums104 rows
    let gram26 := accumBiasedGramSlice26 qLo rows
    let rowBits := (gram26 >>> (8736 * j)) &&& ((1 <<< 8736) - 1)
    ((gershRowFromBiased84 ((1 <<< 84) - 1) (1472 <<< 70) (qLo + j)
      (colSums.getD (qLo + j) 0) 0 colSums rowBits 0 : ℕ) : ℤ) =
    (∑ a ∈ Finset.range 1472,
        packed36Coeff (rows.getD a 0) (qLo + j) * packed36Coeff (rows.getD a 0) (qLo + j)) +
      ∑ p ∈ (Finset.range 104).filter (· ≠ (qLo + j)),
        |∑ a ∈ Finset.range 1472,
          packed36Coeff (rows.getD a 0) (qLo + j) * packed36Coeff (rows.getD a 0) p| := by
  intro colSums gram26 rowBits
  obtain ⟨hcs_len, hcs_get⟩ := computeBiasedColSums104_getD rows hlen hcap
  have hcs_len' : colSums.length = 104 := hcs_len
  set qIdx := qLo + j
  set sQ := colSums.getD qIdx 0
  have hstep : ∀ (k : ℕ), k ≤ 104 →
      ∀ (uCur acc : ℕ),
      (∀ t < k, natLimb 84 uCur t = natLimb 84 rowBits ((104 - k) + t)) →
      ((gershRowFromBiased84 ((1 <<< 84) - 1) (1472 <<< 70) qIdx sQ
          (104 - k) (colSums.drop (104 - k)) uCur acc : ℕ) : ℤ) =
        (acc : ℤ) +
          ∑ t ∈ Finset.range k,
            let p := (104 - k) + t
            if p = qIdx then
              ∑ a ∈ Finset.range 1472,
                packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) qIdx
            else
              |∑ a ∈ Finset.range 1472,
                packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) p| := by
    intro k
    induction k with
    | zero =>
        intro _ uCur acc _
        have hdrop : colSums.drop 104 = [] := List.drop_eq_nil_of_le (by omega)
        rw [Nat.sub_zero, hdrop]
        simp [gershRowFromBiased84]
    | succ k ih =>
        intro hkle uCur acc huCur
        have hlt104 : 104 - (k + 1) < colSums.length := by omega
        have hdrop_cons : colSums.drop (104 - (k + 1)) =
            colSums.getD (104 - (k + 1)) 0 :: colSums.drop (104 - k) := by
          have hsub : 104 - k = (104 - (k + 1)) + 1 := by omega
          rw [hsub, ← List.getElem_cons_drop hlt104]
          congr 1
          show colSums[104 - (k + 1)] = (colSums[104 - (k + 1)]?).getD 0
          rw [List.getElem?_eq_getElem hlt104]
          rfl
        rw [hdrop_cons]
        simp only [gershRowFromBiased84, withStrictNat_eq]
        have hnext_idx : (104 - (k + 1)) + 1 = 104 - k := by omega
        rw [hnext_idx]
        have hu_next : ∀ t < k, natLimb 84 (uCur >>> 84) t = natLimb 84 rowBits ((104 - k) + t) := by
          intro t ht
          have ht1 : natLimb 84 (uCur >>> 84) t = natLimb 84 uCur (t + 1) := by
            unfold natLimb
            rw [nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
            have : 84 + t * 84 = (t + 1) * 84 := by ring
            rw [this]
          rw [ht1, huCur (t + 1) (by omega)]
          congr 1; omega
        rw [ih (Nat.le_of_succ_le hkle) (uCur >>> 84) _ hu_next]
        set p0 := 104 - (k + 1)
        have hraw0 : (uCur &&& ((1 <<< 84) - 1)) =
            ∑ a ∈ Finset.range 1472,
              natLimb 36 (rows.getD a 0) qIdx * natLimb 36 (rows.getD a 0) p0 := by
          have h0 := huCur 0 (by omega)
          unfold natLimb at h0
          simp only [Nat.zero_mul, pow_zero, Nat.div_one, add_zero] at h0
          have hm : (1 <<< 84) - 1 = 2 ^ 84 - 1 := by decide
          rw [hm, nat_and_two_pow_sub_one, h0]
          exact accumBiasedGramSlice26_limb qLo rows hlen hcap j p0 hj (by omega)
        have hgram_z := raw_gram_to_signed rows qIdx p0
        rw [← hcs_get qIdx hq_lt, ← hcs_get p0 (by omega)] at hgram_z
        dsimp only at hgram_z ⊢
        rw [hraw0]
        set posSide := (∑ a ∈ Finset.range 1472,
            natLimb 36 (rows.getD a 0) qIdx * natLimb 36 (rows.getD a 0) p0) + (1472 <<< 70)
        set negSide := (sQ + colSums.getD p0 0) <<< 35
        have hterm_z :
            (((if p0 == qIdx then posSide - negSide
               else if posSide >= negSide then posSide - negSide else negSide - posSide : ℕ) : ℤ)) =
            if p0 = qIdx then
              ∑ a ∈ Finset.range 1472,
                packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) qIdx
            else
              |∑ a ∈ Finset.range 1472,
                packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) p0| := by
          by_cases hpq : p0 = qIdx
          · simp only [hpq, beq_self_eq_true, ↓reduceIte]
            have hnn : (0 : ℤ) ≤ ∑ a ∈ Finset.range 1472,
                packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) qIdx :=
              Finset.sum_nonneg fun a _ => mul_self_nonneg _
            rw [hpq] at hgram_z
            omega
          · have hbeq : (p0 == qIdx) = false := beq_false_of_ne hpq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hpq]
            rw [hgram_z]
            by_cases hge : posSide >= negSide
            · simp only [hge, ↓reduceIte]
              rw [abs_of_nonneg (by omega)]
              omega
            · simp only [hge, ↓reduceIte]
              rw [abs_of_nonpos (by omega), neg_sub]
              omega
        rw [Nat.cast_add, hterm_z]
        have hshift_sum :
            (∑ x ∈ Finset.range k,
              if 104 - k + x = qIdx then
                ∑ a ∈ Finset.range 1472,
                  packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) qIdx
              else
                |∑ a ∈ Finset.range 1472,
                  packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) (104 - k + x)|) =
            (∑ x ∈ Finset.range k,
              if p0 + (x + 1) = qIdx then
                ∑ a ∈ Finset.range 1472,
                  packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) qIdx
              else
                |∑ a ∈ Finset.range 1472,
                  packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) (p0 + (x + 1))|) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have : 104 - k + x = p0 + (x + 1) := by dsimp [p0]; omega
          rw [this]
        dsimp only at *
        rw [hshift_sum]
        conv_rhs =>
          rw [Finset.sum_range_succ' (fun x =>
            if p0 + x = qIdx then
              ∑ a ∈ Finset.range 1472,
                packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) qIdx
            else
              |∑ a ∈ Finset.range 1472,
                packed36Coeff (rows.getD a 0) qIdx * packed36Coeff (rows.getD a 0) (p0 + x)|)]
        simp only [add_zero]
        ring
  have h104 := hstep 104 (le_refl _) rowBits 0 (fun _ _ => by rw [Nat.sub_self, zero_add])
  simp only [Nat.sub_self, List.drop_zero, Nat.cast_zero, zero_add] at h104
  rw [h104]
  rw [← Finset.add_sum_erase (Finset.range 104) _ (Finset.mem_range.mpr hq_lt)]
  simp only [↓reduceIte]
  congr 1
  have herase : (Finset.range 104).erase qIdx = (Finset.range 104).filter (· ≠ qIdx) := by
    ext p; simp [Finset.mem_erase, and_comm]
  rw [herase]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : p ≠ qIdx := (Finset.mem_filter.mp hp).2
  simp [hne]

lemma checkGershSlice26_imp (qLo : ℕ) (rows expected : List ℕ)
    (hcap : ∀ r ∈ rows, r < 2 ^ (104 * 36))
    (hqLo : qLo + 26 ≤ 104)
    (hok : checkGershSlice26 qLo rows expected = true) :
    ∀ j < 26,
      ((expected.getD (qLo + j) 0 : ℕ) : ℤ) =
        (∑ a ∈ Finset.range 1472,
            packed36Coeff (rows.getD a 0) (qLo + j) * packed36Coeff (rows.getD a 0) (qLo + j)) +
          ∑ p ∈ (Finset.range 104).filter (· ≠ (qLo + j)),
            |∑ a ∈ Finset.range 1472,
              packed36Coeff (rows.getD a 0) (qLo + j) * packed36Coeff (rows.getD a 0) p| := by
  unfold checkGershSlice26 at hok
  simp only [withStrictNat_eq, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨hlen, hcs_len⟩, hs_len⟩, hd_len⟩, hchk⟩
  set colSums := computeBiasedColSums104 rows
  set gram26 := accumBiasedGramSlice26 qLo rows
  have hexp_ge : qLo + 26 ≤ expected.length := by
    rw [List.length_take, List.length_drop] at hd_len
    omega
  have haux : ∀ (k : ℕ), k ≤ 26 →
      ∀ (gCur : ℕ),
      (∀ t < k, ((gCur >>> (8736 * t)) &&& ((1 <<< 8736) - 1)) =
        ((gram26 >>> (8736 * ((26 - k) + t))) &&& ((1 <<< 8736) - 1))) →
      checkGershSlice26.check26 qLo colSums ((1 <<< 84) - 1) ((1 <<< 8736) - 1) (1472 <<< 70)
        (26 - k) ((colSums.drop (qLo + (26 - k))).take k)
        ((expected.drop (qLo + (26 - k))).take k) gCur = true →
      ∀ t < k,
        let j := (26 - k) + t
        expected.getD (qLo + j) 0 =
          gershRowFromBiased84 ((1 <<< 84) - 1) (1472 <<< 70) (qLo + j)
            (colSums.getD (qLo + j) 0) 0 colSums
            ((gram26 >>> (8736 * j)) &&& ((1 <<< 8736) - 1)) 0 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ t ht; omega
    | succ k ih =>
        intro hkle gCur hgCur hc t ht
        set j0 := 26 - (k + 1)
        have hcs_lt : qLo + j0 < colSums.length := by omega
        have hex_lt : qLo + j0 < expected.length := by omega
        have htake_cs : (colSums.drop (qLo + j0)).take (k + 1) =
            colSums.getD (qLo + j0) 0 :: (colSums.drop (qLo + (26 - k))).take k := by
          have h1 : qLo + (26 - k) = (qLo + j0) + 1 := by dsimp [j0]; omega
          rw [h1, ← List.getElem_cons_drop hcs_lt, List.take_succ_cons]
          congr 1
          show colSums[qLo + j0] = (colSums[qLo + j0]?).getD 0
          rw [List.getElem?_eq_getElem hcs_lt]
          rfl
        have htake_ex : (expected.drop (qLo + j0)).take (k + 1) =
            expected.getD (qLo + j0) 0 :: (expected.drop (qLo + (26 - k))).take k := by
          have h1 : qLo + (26 - k) = (qLo + j0) + 1 := by dsimp [j0]; omega
          rw [h1, ← List.getElem_cons_drop hex_lt, List.take_succ_cons]
          congr 1
          show expected[qLo + j0] = (expected[qLo + j0]?).getD 0
          rw [List.getElem?_eq_getElem hex_lt]
          rfl
        rw [htake_cs, htake_ex] at hc
        simp only [checkGershSlice26.check26, withStrictNat_eq] at hc
        set dGot := gershRowFromBiased84 ((1 <<< 84) - 1) (1472 <<< 70) (qLo + j0)
          (colSums.getD (qLo + j0) 0) 0 colSums (gCur &&& ((1 <<< 8736) - 1)) 0
        by_cases heq : (dGot == expected.getD (qLo + j0) 0) = true
        · simp only [heq, ↓reduceIte] at hc
          have hd_eq : dGot = expected.getD (qLo + j0) 0 := beq_iff_eq.mp heq
          rcases t with _ | t
          · dsimp only
            rw [add_zero, ← hd_eq]
            have hd_unfold : dGot = gershRowFromBiased84 ((1 <<< 84) - 1) (1472 <<< 70) (qLo + j0)
                (colSums.getD (qLo + j0) 0) 0 colSums (gCur &&& ((1 <<< 8736) - 1)) 0 := rfl
            have hg0 := hgCur 0 (by omega)
            simp only [Nat.mul_zero, Nat.shiftRight_zero, add_zero] at hg0
            rw [hd_unfold, hg0]
          · have hnext : j0 + 1 = 26 - k := by dsimp [j0]; omega
            rw [hnext] at hc
            have hgNext : ∀ t' < k,
                (((gCur >>> 8736) >>> (8736 * t')) &&& ((1 <<< 8736) - 1)) =
                ((gram26 >>> (8736 * ((26 - k) + t'))) &&& ((1 <<< 8736) - 1)) := by
              intro t' ht'
              have hsh : (gCur >>> 8736) >>> (8736 * t') = gCur >>> (8736 * (t' + 1)) := by
                rw [nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow,
                    nat_shiftRight_eq_div_pow gCur (8736 * (t' + 1)),
                    Nat.div_div_eq_div_mul, ← pow_add]
                have : 8736 + 8736 * t' = 8736 * (t' + 1) := by ring
                rw [this]
              rw [hsh, hgCur (t' + 1) (by omega)]
              have : j0 + (t' + 1) = (26 - k) + t' := by dsimp [j0]; omega
              rw [this]
            have hrec := ih (Nat.le_of_succ_le hkle) (gCur >>> 8736) hgNext hc t
              (Nat.lt_of_succ_lt_succ ht)
            have : j0 + (t + 1) = (26 - k) + t := by dsimp [j0]; omega
            simpa [this] using hrec
        · simp only [Bool.not_eq_true] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at hc
  intro j hj
  have h26 := haux 26 (le_refl _) gram26 (fun _ _ => by rw [Nat.sub_self, zero_add])
    (by simpa only [Nat.sub_self, add_zero] using hchk) j hj
  dsimp only at h26
  rw [Nat.sub_self, zero_add] at h26
  rw [h26]
  exact gershRowFromBiased84_eq rows hlen hcap qLo j hj (by omega)

lemma weightedSq36Tree_eq :
    ∀ (d : ℕ) (ws : List ℕ) (u : ℕ), ws.length ≤ 1 <<< d →
      weightedSq36Tree d ws u =
        ∑ q ∈ Finset.range ws.length,
          ws.getD q 0 * (packed36Coeff u q).natAbs ^ 2
  | _, [], _, _ => by simp [weightedSq36Tree]
  | 0, dq :: ws, u, hle => by
      have hws : ws = [] := by
        simp only [List.length_cons, Nat.shiftLeft_eq, pow_zero, one_mul] at hle
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hws
      simp only [weightedSq36Tree, List.length_singleton, Finset.range_one, Finset.sum_singleton,
        List.getD_cons_zero]
      rw [← packed36Coeff_zero_natAbs u]
      ring
  | d + 1, dq :: ws, u, hle => by
      simp only [weightedSq36Tree, withStrictNat_eq]
      set half := 1 <<< d
      by_cases hc : (dq :: ws).length ≤ half
      · simp only [hc, ↓reduceIte]
        exact weightedSq36Tree_eq d (dq :: ws) u hc
      · simp only [hc, ↓reduceIte]
        have hlt : half < (dq :: ws).length := by omega
        have htake_len : ((dq :: ws).take half).length = half := List.length_take_of_le hlt.le
        have hdrop_len : ((dq :: ws).drop half).length = (dq :: ws).length - half := List.length_drop
        have hrem : ((dq :: ws).drop half).length ≤ half := by
          have h2 : 1 <<< (d + 1) = 2 * half := by
            dsimp [half]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
          omega
        rw [weightedSq36Tree_eq d ((dq :: ws).take half) _ htake_len.le,
            weightedSq36Tree_eq d ((dq :: ws).drop half) _ hrem, htake_len, hdrop_len]
        have hsplit : (dq :: ws).length = half + ((dq :: ws).length - half) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hq_lt := Finset.mem_range.mp hq
          have hget : ((dq :: ws).take half).getD q 0 = (dq :: ws).getD q 0 := by
            simp [List.getD, List.getElem?_take_of_lt hq_lt]
          rw [hget, packed36Coeff_and_pow u half q hq_lt]
        · refine Finset.sum_congr rfl fun q _ => ?_
          have hget : ((dq :: ws).drop half).getD q 0 = (dq :: ws).getD (half + q) 0 := by
            simp [List.getD, List.getElem?_drop]
          rw [hget, packed36Coeff_shiftRight_mul]

/-- **Certified Gershgorin Column-`ℓ²` Bound (`0 ≤ n < 633`)**:
`∑_{a < 1472} (G_ev(a, n)² + G_od(a, n)²) ≤ (outerGershColNormHi32[n] / 2^32)²`. -/
theorem outerMatrixColSq_le {n : ℕ} (hn : n < 633) :
    (∑ a ∈ Finset.range 1472, ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2)) ≤
      ((outerGershColNormHi32.getD n 0 : ℝ) / (2 : ℝ) ^ 32) ^ 2 := by
  have hbit := outerFactorBitRangesAndTotalL1_ok
  unfold checkOuterFactorBitRangesAndTotalL1 at hbit
  simp only [Bool.and_eq_true, allShrZero_iff] at hbit
  rcases hbit with ⟨⟨⟨⟨⟨⟨⟨hue_cap0, huo_cap0⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hcap_eq : (2 ^ 3744 : ℕ) = 2 ^ (104 * 36) := by norm_num
  have hue_cap : ∀ r ∈ uePackedRows36, r < 2 ^ (104 * 36) := fun r hr => hcap_eq ▸ hue_cap0 r hr
  have huo_cap : ∀ r ∈ uoPackedRows36, r < 2 ^ (104 * 36) := fun r hr => hcap_eq ▸ huo_cap0 r hr
  -- Assemble all 104 Gershgorin weights for even and odd left factors:
  have hde_all : ∀ q < 104,
      ((outerGershEvenWeights104.getD q 0 : ℕ) : ℤ) =
        (∑ a ∈ Finset.range 1472,
            packed36Coeff (uePackedRows36.getD a 0) q * packed36Coeff (uePackedRows36.getD a 0) q) +
          ∑ p ∈ (Finset.range 104).filter (· ≠ q),
            |∑ a ∈ Finset.range 1472,
              packed36Coeff (uePackedRows36.getD a 0) q * packed36Coeff (uePackedRows36.getD a 0) p| := by
    intro q hq
    by_cases h26 : q < 26
    · simpa using checkGershSlice26_imp 0 uePackedRows36 outerGershEvenWeights104
        hue_cap (by decide) outerGershEvenPrincipal_ok q h26
    · by_cases h52 : q < 52
      · have := checkGershSlice26_imp 26 uePackedRows36 outerGershEvenWeights104
          hue_cap (by decide) outerGershEvenSecondary_ok (q - 26) (by omega)
        have hadd : 26 + (q - 26) = q := by omega
        simpa [hadd] using this
      · by_cases h78 : q < 78
        · have := checkGershSlice26_imp 52 uePackedRows36 outerGershEvenWeights104
            hue_cap (by decide) outerGershEvenMidRank_ok (q - 52) (by omega)
          have hadd : 52 + (q - 52) = q := by omega
          simpa [hadd] using this
        · have := checkGershSlice26_imp 78 uePackedRows36 outerGershEvenWeights104
            hue_cap (by decide) outerGershEvenTailRank_ok (q - 78) (by omega)
          have hadd : 78 + (q - 78) = q := by omega
          simpa [hadd] using this
  have hdo_all : ∀ q < 104,
      ((outerGershOddWeights104.getD q 0 : ℕ) : ℤ) =
        (∑ a ∈ Finset.range 1472,
            packed36Coeff (uoPackedRows36.getD a 0) q * packed36Coeff (uoPackedRows36.getD a 0) q) +
          ∑ p ∈ (Finset.range 104).filter (· ≠ q),
            |∑ a ∈ Finset.range 1472,
              packed36Coeff (uoPackedRows36.getD a 0) q * packed36Coeff (uoPackedRows36.getD a 0) p| := by
    intro q hq
    by_cases h26 : q < 26
    · simpa using checkGershSlice26_imp 0 uoPackedRows36 outerGershOddWeights104
        huo_cap (by decide) outerGershOddPrincipal_ok q h26
    · by_cases h52 : q < 52
      · have := checkGershSlice26_imp 26 uoPackedRows36 outerGershOddWeights104
          huo_cap (by decide) outerGershOddSecondary_ok (q - 26) (by omega)
        have hadd : 26 + (q - 26) = q := by omega
        simpa [hadd] using this
      · by_cases h78 : q < 78
        · have := checkGershSlice26_imp 52 uoPackedRows36 outerGershOddWeights104
            huo_cap (by decide) outerGershOddMidRank_ok (q - 52) (by omega)
          have hadd : 52 + (q - 52) = q := by omega
          simpa [hadd] using this
        · have := checkGershSlice26_imp 78 uoPackedRows36 outerGershOddWeights104
            huo_cap (by decide) outerGershOddTailRank_ok (q - 78) (by omega)
          have hadd : 78 + (q - 78) = q := by omega
          simpa [hadd] using this
  -- Extract column `n` inequality from `outerGershColNorms_ok`:
  have hcol := outerGershColNorms_ok
  unfold checkOuterGershColNormsStrict at hcol
  simp only [Bool.and_eq_true, beq_iff_eq] at hcol
  rcases hcol with ⟨⟨⟨⟨⟨hde_len, hdo_len⟩, hve_len⟩, hvo_len⟩, hhi_len⟩, hcols⟩
  have hwalk : ∀ (ves vos his : List ℕ),
      ves.length = vos.length → vos.length = his.length →
      checkOuterGershColNormsStrict.checkCols outerGershEvenWeights104 outerGershOddWeights104 ves vos his = true →
      ∀ idx < ves.length,
        weightedSq36Tree 7 outerGershEvenWeights104 (ves.getD idx 0) +
          weightedSq36Tree 7 outerGershOddWeights104 (vos.getD idx 0) ≤
        ((his.getD idx 0) * (his.getD idx 0)) <<< 64 := by
    intro ves
    induction ves with
    | nil => intro _ _ _ _ _ idx hidx; simp at hidx
    | cons veP ves ih =>
        intro vos his hl1 hl2 hc idx hidx
        cases vos with
        | nil => simp at hl1
        | cons voP vos =>
          cases his with
          | nil => simp at hl2
          | cons hi his =>
            simp only [checkOuterGershColNormsStrict.checkCols, withStrictNat_eq] at hc
            by_cases hcond :
                weightedSq36Tree 7 outerGershEvenWeights104 veP +
                  weightedSq36Tree 7 outerGershOddWeights104 voP ≤
                (hi * hi) <<< 64
            · simp only [hcond, ↓reduceIte] at hc
              rcases idx with _ | idx
              · simpa using hcond
              · exact ih vos his (by simp at hl1; exact hl1) (by simp at hl2; exact hl2)
                  hc idx (Nat.lt_of_succ_lt_succ hidx)
            · simp only [hcond, ↓reduceIte] at hc; exact Bool.noConfusion hc
  have hn_bd := hwalk vePackedCols36 voPackedCols36 outerGershColNormHi32
    (hve_len.trans hvo_len.symm) (hvo_len.trans hhi_len.symm) hcols n (hve_len.symm ▸ hn)
  rw [weightedSq36Tree_eq 7 _ _ (by rw [hde_len]; decide),
      weightedSq36Tree_eq 7 _ _ (by rw [hdo_len]; decide), hde_len, hdo_len,
      Nat.shiftLeft_eq] at hn_bd
  -- Apply `gershgorin_int_quad_le` in `ℤ` for even and odd matrices:
  have hquad_ev := gershgorin_int_quad_le 1472 104
    (fun a q => packed36Coeff (uePackedRows36.getD a 0) q)
    (fun q => packed36Coeff (vePackedCols36.getD n 0) q)
  have hquad_od := gershgorin_int_quad_le 1472 104
    (fun a q => packed36Coeff (uoPackedRows36.getD a 0) q)
    (fun q => packed36Coeff (voPackedCols36.getD n 0) q)
  have hrew_ev :
      (∑ q ∈ Finset.range 104,
        ((∑ a ∈ Finset.range 1472,
            packed36Coeff (uePackedRows36.getD a 0) q * packed36Coeff (uePackedRows36.getD a 0) q) +
          ∑ p ∈ (Finset.range 104).filter (· ≠ q),
            |∑ a ∈ Finset.range 1472,
              packed36Coeff (uePackedRows36.getD a 0) q * packed36Coeff (uePackedRows36.getD a 0) p|) *
          (packed36Coeff (vePackedCols36.getD n 0) q) ^ 2) =
      ((∑ q ∈ Finset.range 104,
          outerGershEvenWeights104.getD q 0 *
            (packed36Coeff (vePackedCols36.getD n 0) q).natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← hde_all q (Finset.mem_range.mp hq), sq_abs]
  have hrew_od :
      (∑ q ∈ Finset.range 104,
        ((∑ a ∈ Finset.range 1472,
            packed36Coeff (uoPackedRows36.getD a 0) q * packed36Coeff (uoPackedRows36.getD a 0) q) +
          ∑ p ∈ (Finset.range 104).filter (· ≠ q),
            |∑ a ∈ Finset.range 1472,
              packed36Coeff (uoPackedRows36.getD a 0) q * packed36Coeff (uoPackedRows36.getD a 0) p|) *
          (packed36Coeff (voPackedCols36.getD n 0) q) ^ 2) =
      ((∑ q ∈ Finset.range 104,
          outerGershOddWeights104.getD q 0 *
            (packed36Coeff (voPackedCols36.getD n 0) q).natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← hdo_all q (Finset.mem_range.mp hq), sq_abs]
  rw [hrew_ev] at hquad_ev
  rw [hrew_od] at hquad_od
  have hint_tot :
      (∑ a ∈ Finset.range 1472,
        ((∑ q ∈ Finset.range 104,
            packed36Coeff (uePackedRows36.getD a 0) q * packed36Coeff (vePackedCols36.getD n 0) q) ^ 2 +
         (∑ q ∈ Finset.range 104,
            packed36Coeff (uoPackedRows36.getD a 0) q * packed36Coeff (voPackedCols36.getD n 0) q) ^ 2)) ≤
      (((outerGershColNormHi32.getD n 0) * (outerGershColNormHi32.getD n 0) * (2 ^ 64) : ℕ) : ℤ) := by
    rw [Finset.sum_add_distrib]
    have hn_bd_z :
        ((∑ q ∈ Finset.range 104,
            outerGershEvenWeights104.getD q 0 *
              (packed36Coeff (vePackedCols36.getD n 0) q).natAbs ^ 2 : ℕ) : ℤ) +
        ((∑ q ∈ Finset.range 104,
            outerGershOddWeights104.getD q 0 *
              (packed36Coeff (voPackedCols36.getD n 0) q).natAbs ^ 2 : ℕ) : ℤ) ≤
        (((outerGershColNormHi32.getD n 0) * (outerGershColNormHi32.getD n 0) * (2 ^ 64) : ℕ) : ℤ) := by
      exact_mod_cast hn_bd
    exact (add_le_add hquad_ev hquad_od).trans hn_bd_z
  -- Divide by `2^128` in `ℝ`:
  have hreal_tot :
      ((∑ a ∈ Finset.range 1472,
        ((∑ q ∈ Finset.range 104,
            packed36Coeff (uePackedRows36.getD a 0) q * packed36Coeff (vePackedCols36.getD n 0) q) ^ 2 +
         (∑ q ∈ Finset.range 104,
            packed36Coeff (uoPackedRows36.getD a 0) q * packed36Coeff (voPackedCols36.getD n 0) q) ^ 2) : ℤ) : ℝ) ≤
      ((((outerGershColNormHi32.getD n 0) * (outerGershColNormHi32.getD n 0) * (2 ^ 64) : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hint_tot
  have hlhs_scale :
      (∑ a ∈ Finset.range 1472, ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2)) =
      ((∑ a ∈ Finset.range 1472,
        ((∑ q ∈ Finset.range 104,
            packed36Coeff (uePackedRows36.getD a 0) q * packed36Coeff (vePackedCols36.getD n 0) q) ^ 2 +
         (∑ q ∈ Finset.range 104,
            packed36Coeff (uoPackedRows36.getD a 0) q * packed36Coeff (voPackedCols36.getD n 0) q) ^ 2) : ℤ) : ℝ) /
        (2 : ℝ) ^ 128 := by
    unfold outerEvenMatrix outerOddMatrix outerUeCoeff outerVeCoeff outerUoCoeff outerVoCoeff
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hev_a :
        (∑ q ∈ Finset.range 104,
          ((packed36Coeff (uePackedRows36.getD a 0) q : ℝ) / (2 : ℝ) ^ 32) *
            ((packed36Coeff (vePackedCols36.getD n 0) q : ℝ) / (2 : ℝ) ^ 32)) =
        (∑ q ∈ Finset.range 104,
          (packed36Coeff (uePackedRows36.getD a 0) q : ℝ) *
            (packed36Coeff (vePackedCols36.getD n 0) q : ℝ)) / (2 : ℝ) ^ 64 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hod_a :
        (∑ q ∈ Finset.range 104,
          ((packed36Coeff (uoPackedRows36.getD a 0) q : ℝ) / (2 : ℝ) ^ 32) *
            ((packed36Coeff (voPackedCols36.getD n 0) q : ℝ) / (2 : ℝ) ^ 32)) =
        (∑ q ∈ Finset.range 104,
          (packed36Coeff (uoPackedRows36.getD a 0) q : ℝ) *
            (packed36Coeff (voPackedCols36.getD n 0) q : ℝ)) / (2 : ℝ) ^ 64 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hev_a, hod_a]
    ring
  have hrhs_scale :
      ((((outerGershColNormHi32.getD n 0) * (outerGershColNormHi32.getD n 0) * (2 ^ 64) : ℕ) : ℤ) : ℝ) /
        (2 : ℝ) ^ 128 =
      ((outerGershColNormHi32.getD n 0 : ℝ) / (2 : ℝ) ^ 32) ^ 2 := by
    push_cast
    ring
  rw [hlhs_scale, ← hrhs_scale]
  exact div_le_div_of_nonneg_right hreal_tot (by positivity)

end

end TruthMines.RealGrothendieckConstant
