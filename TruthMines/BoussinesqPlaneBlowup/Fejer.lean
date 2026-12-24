import TruthMines.BoussinesqPlaneBlowup.Profile

/-!
# The Fejér profile

For `m ≥ 2` the profile derivative `fejer₂ m` is `(∑_{j,k<m} cos (2π(j-k)z) - m) / (m² - m)`. It has the
value `1` at `z = 0`, it is at least `-1/(m-1)`, and it is the second derivative of the trigonometric
polynomial `fejer₀ m`.
-/

set_option autoImplicit false

open MeasureTheory Set Real
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

namespace TruthMines.BoussinesqPlaneBlowup

/-- The sum over pairs of different indices below `m`, normalized by the number of pairs. -/
noncomputable def pairMean {B : Type*} [AddCommGroup B] [Module ℝ B] (m : ℕ) (f : ℤ → B) : B :=
  ((m : ℝ) ^ 2 - m)⁻¹ • ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
    if j = k then 0 else f ((j : ℤ) - k)

/-- The number `2πk`. -/
noncomputable def freq (k : ℤ) : ℝ := 2 * π * k

/-- The derivative of the profile. -/
noncomputable def fejer₂ (m : ℕ) : BCLab := pairMean m cosF

/-- The profile. -/
noncomputable def fejer₁ (m : ℕ) : BCLab := pairMean m fun k => (freq k)⁻¹ • sinF k

/-- The antiderivative of the profile. -/
noncomputable def fejer₀ (m : ℕ) : BCLab := pairMean m fun k => -((freq k)⁻¹ ^ 2) • cosF k

theorem card_pos {m : ℕ} (hm : 2 ≤ m) : 0 < (m : ℝ) ^ 2 - m := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

theorem sum_pairs (m : ℕ) (a : ℝ) : ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
    (if j = k then 0 else a) = ((m : ℝ) ^ 2 - m) * a := by
  have h : ∀ j ∈ Finset.range m, ∑ k ∈ Finset.range m, (if j = k then 0 else a) = m * a - a := by
    intro j hj
    have h1 : ∀ k, (if j = k then (0 : ℝ) else a) = a - if j = k then a else 0 := fun k => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.sum_ite_eq, ite_eq_left hj, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem pairMean_mem {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] {m : ℕ}
    {f : ℤ → B} (h : ∀ k, IsSmooth (f k)) : IsSmooth (pairMean m f) :=
  (isSmooth_sum _ fun j _ => isSmooth_sum _ fun k _ => by
    split_ifs
    exacts [isSmooth_zero, h _]).smul _

theorem dir_sum {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] {ι : Type*}
    (s : Finset ι) {f : ι → B} (hf : ∀ k ∈ s, IsSmooth (f k)) (e : Shifts) :
    dir e (∑ k ∈ s, f k) = ∑ k ∈ s, dir e (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, dir_zero]
  | insert a s ha ih =>
    have h1 := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      dir_add (hf a (Finset.mem_insert_self a s)) (isSmooth_sum s h1), ih h1]

theorem dir_pairMean {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] {m : ℕ}
    {f : ℤ → B} (h : ∀ k, IsSmooth (f k)) (e : Shifts) :
    dir e (pairMean m f) = pairMean m fun k => dir e (f k) := by
  have h1 : ∀ j k : ℕ, IsSmooth (if j = k then 0 else f ((j : ℤ) - k)) := fun j k => by
    split_ifs
    exacts [isSmooth_zero, h _]
  rw [pairMean, dir_smul _ (isSmooth_sum _ fun j _ => isSmooth_sum _ fun k _ => h1 j k),
    dir_sum _ (fun j _ => isSmooth_sum _ fun k _ => h1 j k), pairMean]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dir_sum _ fun k _ => h1 j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  exacts [dir_zero e, rfl]

theorem isSmooth_fejer₂ (m : ℕ) : IsSmooth (fejer₂ m) := pairMean_mem isSmooth_cosF
theorem isSmooth_fejer₁ (m : ℕ) : IsSmooth (fejer₁ m) := pairMean_mem fun k => (isSmooth_sinF k).smul _
theorem isSmooth_fejer₀ (m : ℕ) : IsSmooth (fejer₀ m) := pairMean_mem fun k => (isSmooth_cosF k).smul _

theorem pairMean_congr {B : Type*} [AddCommGroup B] [Module ℝ B] {m : ℕ} {f g : ℤ → B}
    (h : ∀ k ≠ 0, f k = g k) : pairMean m f = pairMean m g := by
  unfold pairMean
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hjk
  · rfl
  · exact h _ (sub_ne_zero.2 (by exact_mod_cast hjk))

theorem freq_ne_zero {k : ℤ} (hk : k ≠ 0) : freq k ≠ 0 :=
  mul_ne_zero (by positivity) (by exact_mod_cast hk)

theorem ax_two : ax 2 = ((0, 0, 1) : Shifts) := rfl

theorem dir_fejer₀ (m : ℕ) : dir (ax 2) (fejer₀ m) = fejer₁ m := by
  rw [fejer₀, dir_pairMean (fun k => (isSmooth_cosF k).smul _)]
  refine pairMean_congr fun k hk => ?_
  rw [dir_smul _ (isSmooth_cosF k), dir_cosF, smul_smul]
  congr 1
  rw [ax_two, mul_one]
  change -(freq k)⁻¹ ^ 2 * -freq k = _
  field_simp [freq_ne_zero hk]

theorem dir_fejer₁ (m : ℕ) : dir (ax 2) (fejer₁ m) = fejer₂ m := by
  rw [fejer₁, dir_pairMean (fun k => (isSmooth_sinF k).smul _)]
  refine pairMean_congr fun k hk => ?_
  rw [dir_smul _ (isSmooth_sinF k), dir_sinF, smul_smul, ax_two, mul_one]
  change ((freq k)⁻¹ * freq k) • cosF k = _
  rw [inv_mul_cancel₀ (freq_ne_zero hk), one_smul]

theorem dir_trig_zero {e : Shifts} (he : e.2.2 = 0) (m : ℕ) :
    dir e (fejer₀ m) = 0 ∧ dir e (fejer₁ m) = 0 ∧ dir e (fejer₂ m) = 0 := by
  have h0 : ∀ {f : ℤ → BCLab}, (∀ k, f k = 0) → pairMean m f = 0 := fun h => by
    unfold pairMean
    rw [Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_, smul_zero]
    split_ifs
    exacts [rfl, h _]
  refine ⟨?_, ?_, ?_⟩
  · rw [fejer₀, dir_pairMean (fun k => (isSmooth_cosF k).smul _)]
    exact h0 fun k => by
      rw [dir_smul _ (isSmooth_cosF k), dir_cosF, he, mul_zero, neg_zero, zero_smul, smul_zero]
  · rw [fejer₁, dir_pairMean (fun k => (isSmooth_sinF k).smul _)]
    exact h0 fun k => by
      rw [dir_smul _ (isSmooth_sinF k), dir_sinF, he, mul_zero, zero_smul, smul_zero]
  · rw [fejer₂, dir_pairMean isSmooth_cosF]
    exact h0 fun k => by rw [dir_cosF, he, mul_zero, neg_zero, zero_smul]

section Values

theorem pairMean_apply (m : ℕ) (f : ℤ → BCLab) (x : Lab) :
    pairMean m f x = pairMean m fun k => f k x := by
  unfold pairMean
  rw [BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [BoundedContinuousFunction.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> rfl

theorem abs_pairMean_le {m : ℕ} (hm : 2 ≤ m) {f : ℤ → ℝ} (h : ∀ k ≠ 0, |f k| ≤ 1) :
    |pairMean m f| ≤ 1 := by
  have h0 := card_pos hm
  unfold pairMean
  rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos h0, inv_mul_le_iff₀ h0, mul_one]
  calc _ ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, (if j = k then 0 else (1 : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
        split_ifs with hjk
        · rw [abs_zero]
        · exact h _ (sub_ne_zero.2 (by exact_mod_cast hjk))
    _ = _ := by rw [sum_pairs, mul_one]

theorem fejer₂_zero {m : ℕ} (hm : 2 ≤ m) {x : Lab} (hx : x.2.2 = 0) : fejer₂ m x = 1 := by
  have h0 := card_pos hm
  have h1 : ∀ k, cosF k x = 1 := fun k => by
    rw [cosF_apply k (s := 0) (by rw [hx]; exact (AddCircle.coe_zero 1).symm), mul_zero, cos_zero]
  rw [fejer₂, pairMean_apply]
  unfold pairMean
  simp only [h1]
  rw [sum_pairs, mul_one, smul_eq_mul, inv_mul_cancel₀ h0.ne']

theorem fejer₁_zero (m : ℕ) {x : Lab} (hx : x.2.2 = 0) : fejer₁ m x = 0 := by
  have h1 : ∀ k, ((freq k)⁻¹ • sinF k) x = 0 := fun k => by
    rw [BoundedContinuousFunction.smul_apply,
      sinF_apply k (s := 0) (by rw [hx]; exact (AddCircle.coe_zero 1).symm), mul_zero, sin_zero, smul_zero]
  rw [fejer₁, pairMean_apply]
  unfold pairMean
  simp only [h1, ite_self, Finset.sum_const_zero, smul_zero]

theorem abs_fejer₂_le {m : ℕ} (hm : 2 ≤ m) (x : Lab) : |fejer₂ m x| ≤ 1 := by
  rw [fejer₂, pairMean_apply]
  exact abs_pairMean_le hm fun k _ => ((cosF k).norm_coe_le_norm x).trans (norm_cosF_le k)

theorem abs_freq_inv_le {k : ℤ} (hk : k ≠ 0) : |(freq k)⁻¹| ≤ 1 := by
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h2 : (1 : ℝ) ≤ |freq k| := by
    rw [freq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [Real.pi_gt_three]
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ h2

theorem abs_fejer₁_le {m : ℕ} (hm : 2 ≤ m) (x : Lab) : |fejer₁ m x| ≤ 1 := by
  rw [fejer₁, pairMean_apply]
  refine abs_pairMean_le hm fun k hk => ?_
  rw [BoundedContinuousFunction.smul_apply, smul_eq_mul, abs_mul]
  have h1 := ((sinF k).norm_coe_le_norm x).trans (norm_sinF_le k)
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (abs_freq_inv_le hk) h1 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem fejer₂_ge {m : ℕ} (hm : 2 ≤ m) (x : Lab) : -((m : ℝ) - 1)⁻¹ ≤ fejer₂ m x := by
  have h0 := card_pos hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨s, hs⟩ := exists_phase x
  rw [fejer₂, pairMean_apply]
  have h1 : pairMean m (fun k => cosF k x) =
      ((m : ℝ) ^ 2 - m)⁻¹ * ((∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        cos (2 * π * s * j - 2 * π * s * k)) - m) := by
    unfold pairMean
    rw [smul_eq_mul]
    congr 1
    have h2 : ∀ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        (if j = k then 0 else cosF ((j : ℤ) - k) x) =
          ∑ k ∈ Finset.range m, cos (2 * π * s * j - 2 * π * s * k) - 1 := by
      intro j hj
      have h3 : ∀ k : ℕ, (if j = k then (0 : ℝ) else cosF ((j : ℤ) - k) x) =
          cos (2 * π * s * j - 2 * π * s * k) - if j = k then 1 else 0 := fun k => by
        split_ifs with hjk
        · rw [hjk, sub_self, cos_zero, sub_self]
        · rw [cosF_apply _ hs, sub_zero]
          congr 1
          push_cast
          ring
      rw [Finset.sum_congr rfl fun k _ => h3 k, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        ite_eq_left hj]
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have h4 : ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, cos (2 * π * s * j - 2 * π * s * k) =
      (∑ j ∈ Finset.range m, cos (2 * π * s * j)) ^ 2 +
        (∑ j ∈ Finset.range m, sin (2 * π * s * j)) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => cos_sub _ _
  rw [h1, h4]
  have h5 : -((m : ℝ) - 1)⁻¹ = ((m : ℝ) ^ 2 - m)⁻¹ * (0 - m) := by
    have h6 : (m : ℝ) - 1 ≠ 0 := by linarith
    have h7 : (m : ℝ) ≠ 0 := by linarith
    rw [show (m : ℝ) ^ 2 - m = m * (m - 1) by ring]
    field_simp
    ring
  rw [h5]
  have h8 := inv_pos.2 h0
  gcongr
  positivity

end Values

section Bounds

variable {I : Type*} {P : Scale I}

theorem tame_pairMean {f : ℤ → BCLab} (hs : ∀ k, IsSmooth (f k))
    (hf : ∀ (ρ : ℝ≥0) (k : ℤ), k ≠ 0 → 7 * ρ * k.natAbs ≤ 1 → anorm ρ (f k) ≤ 6) {m : I → ℕ}
    {D : ℕ} (hm : ∀ i, 2 ≤ m i) (hD : ∀ i, (m i : ℝ≥0) ≤ P i ^ D) :
    Tame P fun i => pairMean (m i) f := by
  refine ⟨D + 3, fun i => ⟨pairMean_mem hs, ?_⟩⟩
  have h2 := P.two_le i
  have h7 : (7 : ℝ≥0) ≤ P i ^ 3 := by
    calc (7 : ℝ≥0) ≤ 2 ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  have hpos : 0 < P i ^ (D + 3) := pow_pos (P.pos i) _
  have h1 : ∀ j k : ℕ, j ∈ Finset.range (m i) → k ∈ Finset.range (m i) →
      anorm (P i ^ (D + 3))⁻¹ (if j = k then 0 else f ((j : ℤ) - k)) ≤ if j = k then 0 else 6 := by
    intro j k hj hk
    split_ifs with hjk
    · have h := anorm_smul_le (P i ^ (D + 3))⁻¹ (0 : ℝ) (isSmooth_zero (B := BCLab))
      rwa [zero_smul, enorm_zero, zero_mul] at h
    · refine hf _ _ (sub_ne_zero.2 (by exact_mod_cast hjk)) ?_
      have h3 : ((j : ℤ) - k).natAbs ≤ m i := by
        have := Finset.mem_range.1 hj
        have := Finset.mem_range.1 hk
        omega
      have h4 : (((j : ℤ) - k).natAbs : ℝ≥0) ≤ P i ^ D :=
        le_trans (by exact_mod_cast h3) (hD i)
      calc _ ≤ P i ^ 3 * (P i ^ (D + 3))⁻¹ * P i ^ D := by gcongr
        _ = 1 := by
          rw [pow_add]
          have := (pow_pos (P.pos i) D).ne'
          have := (pow_pos (P.pos i) 3).ne'
          field_simp
  have h3 : ∀ j k : ℕ, IsSmooth (if j = k then 0 else f ((j : ℤ) - k)) := fun j k => by
    split_ifs
    exacts [isSmooth_zero, hs _]
  have h0 := card_pos (hm i)
  have h5 : ∑ j ∈ Finset.range (m i), ∑ k ∈ Finset.range (m i), (if j = k then (0 : ℝ≥0∞) else 6) =
      ENNReal.ofReal (((m i : ℝ) ^ 2 - m i) * 6) := by
    rw [← sum_pairs, ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
      split_ifs <;> norm_num]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by split_ifs <;> norm_num]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  refine (anorm_smul_le _ _ (isSmooth_sum _ fun j _ => isSmooth_sum _ fun k _ => h3 j k)).trans ?_
  calc _ ≤ ENNReal.ofReal ((m i : ℝ) ^ 2 - m i)⁻¹ *
        ∑ j ∈ Finset.range (m i), ∑ k ∈ Finset.range (m i), (if j = k then (0 : ℝ≥0∞) else 6) := by
        gcongr
        · rw [← ofReal_norm, Real.norm_of_nonneg (inv_pos.2 h0).le]
        · refine (anorm_sum_le _ _ fun j _ => isSmooth_sum _ fun k _ => h3 j k).trans ?_
          refine Finset.sum_le_sum fun j hj => ?_
          refine (anorm_sum_le _ _ fun k _ => h3 j k).trans ?_
          exact Finset.sum_le_sum fun k hk => h1 j k hj hk
    _ = 6 := by
        rw [h5, ← ENNReal.ofReal_mul (inv_pos.2 h0).le, inv_mul_cancel_left₀ h0.ne']
        simp
    _ ≤ _ := by
        have h6 : (6 : ℝ≥0) ≤ P i ^ (D + 3) := by
          calc (6 : ℝ≥0) ≤ 7 := by norm_num
            _ ≤ P i ^ 3 := h7
            _ ≤ _ := P.pow_le (by omega) i
        exact_mod_cast h6

theorem anorm_smul_le_six {ρ : ℝ≥0} {c : ℝ} (hc : |c| ≤ 1) {x : BCLab} (hx : IsSmooth x)
    (h : anorm ρ x ≤ 6) : anorm ρ (c • x) ≤ 6 := by
  refine (anorm_smul_le ρ c hx).trans ?_
  calc _ ≤ 1 * (6 : ℝ≥0∞) := by
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hc
    _ = _ := one_mul _

variable {m : I → ℕ} {D : ℕ} (hm : ∀ i, 2 ≤ m i) (hD : ∀ i, (m i : ℝ≥0) ≤ P i ^ D)
include hm hD

theorem tame_fejer₂ : Tame P fun i => fejer₂ (m i) :=
  tame_pairMean isSmooth_cosF (fun _ _ _ h => anorm_cosF_le h) hm hD

theorem tame_fejer₁ : Tame P fun i => fejer₁ (m i) :=
  tame_pairMean (fun k => (isSmooth_sinF k).smul _) (fun _ k hk h =>
    anorm_smul_le_six (abs_freq_inv_le hk) (isSmooth_sinF k) (anorm_sinF_le h)) hm hD

theorem tame_fejer₀ : Tame P fun i => fejer₀ (m i) :=
  tame_pairMean (fun k => (isSmooth_cosF k).smul _) (fun _ k hk h =>
    anorm_smul_le_six (by
      rw [abs_neg, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_freq_inv_le hk)) (isSmooth_cosF k) (anorm_cosF_le h)) hm hD

end Bounds

end TruthMines.BoussinesqPlaneBlowup
