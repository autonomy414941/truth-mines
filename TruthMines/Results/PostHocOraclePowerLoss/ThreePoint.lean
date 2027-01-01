module

public import TruthMines.Results.PostHocOraclePowerLoss.Score
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Two levels force a loss on three observations -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

private noncomputable def atomicLaw (w : Fin 3 → ℝ) : Measure (Fin 3) :=
  Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac i

private theorem atomicLaw_integral {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) (f : Fin 3 → ℝ) :
    ∫ i, f i ∂atomicLaw w = w 0 * f 0 + w 1 * f 1 + w 2 * f 2 := by
  rw [atomicLaw, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp [Fin.sum_univ_succ, ENNReal.toReal_ofReal, hw, add_assoc]

private theorem atomicLaw_probability {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : w 0 + w 1 + w 2 = 1) : IsProbabilityMeasure (atomicLaw w) := by
  constructor
  simp only [atomicLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, tsum_fintype]
  rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (hw 0) (hw 1),
    ← ENNReal.ofReal_add (add_nonneg (hw 0) (hw 1)) (hw 2), hs, ENNReal.ofReal_one]

private theorem atomicLaw_ac {w v : Fin 3 → ℝ} (h : ∀ i, 0 < w i → 0 < v i) :
    atomicLaw w ≪ atomicLaw v := by
  apply Measure.absolutelyContinuous_sum_left
  intro i
  by_cases hi : 0 < w i
  · apply Measure.absolutelyContinuous_sum_right (i := i)
    exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (h i hi)).ne').smul_left _
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt hi)]

/-- The endpoint power inequality for the two nonzero atoms of the unmixed alternative. -/
theorem two_atom_power_sum {t u v z₁ z₂ : ℝ}
    (ht : 0 ≤ t) (hu : u = (1 + t) / 2) (hv : v = (1 - t) / 2) (ht' : t ≤ 1)
    (hz : t * z₁ + (1 - t) * z₂ ≤ 1) :
    u * min 1 (t * z₁) + v * min 1 (t * z₂) +
      (u * min 1 z₁ + v * min 1 z₂) ≤ 2 * u := by
  have hu' : 0 ≤ u := by linarith
  have hv' : 0 ≤ v := by linarith
  calc
    _ ≤ u * (t * z₁) + v * (t * z₂) + (u * 1 + v * z₂) := by
      gcongr
      · exact min_le_right _ _
      · exact min_le_right _ _
      · exact min_le_left _ _
      · exact min_le_right _ _
    _ = u * (1 + (t * z₁ + (1-t) * z₂)) := by rw [hu, hv]; ring
    _ ≤ u * (1 + 1) := by gcongr
    _ = 2 * u := by ring

/-- Three observations with equivalent laws force the endpoint loss, up to a positive
mixing parameter. At level one the third observation has zero mass under both laws. -/
theorem finite_lower {l h η : ℝ} (hl : 0 < l) (hlh : l < h) (hh : h ≤ 1)
    (hη : 0 < η) (hη' : η < 1) :
    ∃ P Q : Measure (Fin 3), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Q ∧ Q ≪ P ∧ ∀ E, IsScore P E →
        (1-η) * (1-l/h) / 4 ≤ max (oracle P Q l - power Q E l) (oracle P Q h - power Q E h) := by
  let t := l / h
  let u := (1 + t) / 2
  let v := (1 - t) / 2
  have hh₀ : 0 < h := hl.trans hlh
  have ht : 0 < t := div_pos hl hh₀
  have ht' : t < 1 := (div_lt_one hh₀).mpr hlh
  have hth : t * h = l := div_mul_cancel₀ _ hh₀.ne'
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have huv : u + v = 1 := by dsimp [u, v]; ring
  let p : Fin 3 → ℝ := ![l, h-l, 1-h]
  let q₀ : Fin 3 → ℝ := ![u, v, 0]
  let q : Fin 3 → ℝ := fun i => (1-η) * q₀ i + η * p i
  have hp : ∀ i, 0 ≤ p i := by intro i; fin_cases i <;> simp [p] <;> linarith
  have hq₀ : ∀ i, 0 ≤ q₀ i := by intro i; fin_cases i <;> simp [q₀] <;> linarith
  have hq : ∀ i, 0 ≤ q i := fun i => add_nonneg
    (mul_nonneg (by linarith) (hq₀ i)) (mul_nonneg hη.le (hp i))
  let P := atomicLaw p
  let Q := atomicLaw q
  have hP : IsProbabilityMeasure P := atomicLaw_probability hp (by simp [p])
  have hQ : IsProbabilityMeasure Q := atomicLaw_probability hq (by
    simp [q, p, q₀]; nlinarith [congrArg (fun x : ℝ => η * x) huv])
  refine ⟨P, Q, hP, hQ, atomicLaw_ac ?_, atomicLaw_ac ?_, ?_⟩
  · intro i hi
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hq₀ i)) (mul_pos hη hi)
  · intro i hi
    fin_cases i
    · exact hl
    · exact sub_pos.mpr hlh
    · change 0 < (1-η) * 0 + η * (1-h) at hi
      change 0 < 1-h
      exact (mul_pos_iff_of_pos_left hη).mp (by simpa using hi)
  · have pint (f : Fin 3 → ℝ) :
        ∫ i, f i ∂P = l * f 0 + (h-l) * f 1 + (1-h) * f 2 :=
      atomicLaw_integral hp f
    have qint (f : Fin 3 → ℝ) :
        ∫ i, f i ∂Q = (1-η) * (u * f 0 + v * f 1) + η * (∫ i, f i ∂P) := by
      rw [atomicLaw_integral hq f, pint]
      change ((1-η)*u+η*l)*f 0 + ((1-η)*v+η*(h-l))*f 1 + ((1-η)*0+η*(1-h))*f 2 = _
      ring
    let L : Fin 3 → ℝ := ![1, 0, 0]
    let H : Fin 3 → ℝ := ![1, 1, 0]
    have hLP : ∫ i, L i ∂P = l := by rw [pint]; simp [L]
    have hHP : ∫ i, H i ∂P = h := by rw [pint]; simp [H]
    have hL : IsTest P l L := ⟨Measurable.of_discrete, by
      intro i; fin_cases i <;> simp [L], hLP.le⟩
    have hH : IsTest P h H := ⟨Measurable.of_discrete, by
      intro i; fin_cases i <;> simp [H], hHP.le⟩
    have low_oracle := le_oracle (Q := Q) hL
    have high_oracle := le_oracle (Q := Q) hH
    rw [qint, hLP] at low_oracle
    rw [qint, hHP] at high_oracle
    simp [L] at low_oracle
    simp [H, huv] at high_oracle
    intro E hE
    have budget := hE.2.2.2
    rw [pint] at budget
    have hz : t * (h * E 0) + (1-t) * (h * E 1) ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (hE.2.1 2),
        congrArg (fun x : ℝ => x * E 0) hth, congrArg (fun x : ℝ => x * E 1) hth]
    have endpoint := two_atom_power_sum ht.le (u := u) (v := v) rfl rfl ht'.le hz
    rw [← mul_assoc, ← mul_assoc, hth] at endpoint
    have null_bound (j : ℝ) (hj : 0 ≤ j) : ∫ i, min 1 (j * E i) ∂P ≤ j :=
      (score_test hE hj).2.2
    have power_sum : power Q E l + power Q E h ≤
        (1-η) * (2*u) + η * (l+h) := by
      unfold power
      rw [qint, qint (fun i => min 1 (h * E i))]
      linarith [mul_le_mul_of_nonneg_left endpoint (sub_nonneg.mpr hη'.le),
        mul_le_mul_of_nonneg_left (null_bound l hl.le) hη.le,
        mul_le_mul_of_nonneg_left (null_bound h hh₀.le) hη.le]
    have h₁ := le_max_left (oracle P Q l - power Q E l) (oracle P Q h - power Q E h)
    have h₂ := le_max_right (oracle P Q l - power Q E l) (oracle P Q h - power Q E h)
    change (1-η) * (1-t) / 4 ≤ _
    dsimp [u] at low_oracle power_sum
    linarith

end TruthMines.Results.PostHocOraclePowerLoss
