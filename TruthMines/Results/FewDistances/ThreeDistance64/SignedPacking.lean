module

public import TruthMines.Results.FewDistances.ThreeDistance64.PackingCells
public import TruthMines.Results.FewDistances.ThreeDistance64.Hierarchy
public import Mathlib.Tactic.FieldSimp

/-! # Exact signed-cell packing via finite boxes -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {n : ℕ} {ι : Type*}
local notation "P" => (Fin (n + 1) → ℝ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem volume_union_signed_cells_le {e : P ≃L[ℝ] E}
    (I : Finset ι) (H : ι → Finset P) (a b : ι → ℝ) (τ : ι → P)
    {Q : Set P} {s T L : ℝ} (hs : 0 < s) (hT : 0 < T) (hL : 0 ≤ L)
    (hQBox : IsAxisBoxUnion Q) (hKQ : pulledBall e 1 ⊆ Q)
    (hQ : Q ⊆ pulledBall e T) (hQpos : 0 < volume Q)
    (hr : 2 * (s * T) < 1)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i)
    (hab : ∀ i ∈ I, a i + b i = 1)
    (hsep : ∀ i ∈ I, ∀ x ∈ H i, ∀ y ∈ H i, x ≠ y → 1 ≤ ‖e (x - y)‖)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ x ∈ signedCloud (τ i) (a i) (b i) (↑(H i) : Set P),
      ∀ y ∈ signedCloud (τ j) (a j) (b j) (↑(H j) : Set P), 1 ≤ ‖e (x - y)‖)
    (hdiam : ∀ i ∈ I, ∀ j ∈ I,
      ∀ x ∈ signedCloud (τ i) (a i) (b i) (↑(H i) : Set P),
      ∀ y ∈ signedCloud (τ j) (a j) (b j) (↑(H j) : Set P), ‖e (x - y)‖ ≤ L) :
    ((∑ i ∈ I, (H i).card : ℕ) : ℝ) ≤ ((L / 2 + s * T) / s) ^ (n + 1) := by
  classical
  let U (i : ι) := boxCopies (H i) s Q
  let V (i : ι) := signedCloud (τ i) (a i) (b i) (U i)
  let Z (i : ι) := signedCloud (τ i) (a i) (b i) (↑(H i) : Set P)
  let W := ⋃ i ∈ I, V i
  let R := L / 2 + s * T
  have hR : 0 < R := by dsimp [R]; positivity
  have hUBox (i : ι) : IsAxisBoxUnion (U i) := boxCopies_axisBoxUnion _ hs.le hQBox
  have hVBox (i : ι) (hi : i ∈ I) : IsAxisBoxUnion (V i) :=
    signedCloud_axisBoxUnion (ha i hi) (hb i hi) (hUBox i)
  have hWBox : IsAxisBoxUnion W := axisBoxUnion_biUnion _ _ hVBox
  have hnear (i : ι) (hi : i ∈ I) (z : P) (hz : z ∈ V i) :
      ∃ p ∈ Z i, ‖e (z - p)‖ ≤ s * T :=
    signedCloud_boxCopies_near hs.le hQ (ha i hi) (hb i hi) (hab i hi) hz
  have hDisj : (↑I : Set ι).PairwiseDisjoint V := by
    intro i hi j hj hij
    exact disjoint_of_near_separated hr (hnear i hi) (hnear j hj) (hcross i hi j hj hij)
  have hvolW : volume W = ∑ i ∈ I, volume (V i) :=
    measure_biUnion_finset hDisj (fun i hi => (hVBox i hi).isCompact.isClosed.measurableSet)
  have hLow :
      ((∑ i ∈ I, (H i).card : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (s ^ (n + 1)) * volume Q) ≤
        volume W := by
    rw [hvolW, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hu : volume (U i) =
        ((H i).card : ℝ≥0∞) * (ENNReal.ofReal (s ^ (n + 1)) * volume Q) :=
      volume_boxCopies_eq hs.le hQBox hQ hr (H i) (hsep i hi)
    rw [← hu]
    exact volume_signedCloud_ge (ha i hi) (hb i hi) (hab i hi) (hUBox i)
  have hWide (x : P) (hx : x ∈ W) (y : P) (hy : y ∈ W) :
      ‖e (x - y)‖ ≤ L + 2 * (s * T) := by
    simp only [W, mem_iUnion] at hx hy
    obtain ⟨i, hi, hxi⟩ := hx
    obtain ⟨j, hj, hyj⟩ := hy
    obtain ⟨p, hp, hxp⟩ := hnear i hi x hxi
    obtain ⟨q, hq, hyq⟩ := hnear j hj y hyj
    have h₁ := norm_triangle_on_points (e x) (e p) (e y)
    have h₂ := norm_triangle_on_points (e p) (e q) (e y)
    have hpq := hdiam i hi j hj p hp q hq
    rw [map_sub] at hxp hyq hpq ⊢
    rw [norm_sub_rev (e y) (e q)] at hyq
    linarith only [h₁, h₂, hxp, hyq, hpq]
  have hsub : coordWeightedSum (1/2) (1/2) W ((fun z => -z) '' W) ⊆ R • Q := by
    rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
    let z : P := (1/2 : ℝ) • x + (1/2 : ℝ) • (-y)
    change z ∈ R • Q
    have hz : ‖e z‖ ≤ R := by
      rw [show z = (1/2 : ℝ) • (x - y) by unfold z; module, map_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
      dsimp [R]
      linarith only [hWide x hx y hy]
    refine mem_smul_set.mpr ⟨(R⁻¹ : ℝ) • z, hKQ ?_, ?_⟩
    · rw [mem_pulledBall_iff, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hR.le)]
      simpa only [inv_mul_cancel₀ hR.ne'] using
        mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hR.le)
    · rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hUpper : volume W ≤ volume (R • Q) :=
    (volume_weighted_neg_ge (by norm_num) (by norm_num) (by norm_num) hWBox).trans
      (measure_mono hsub)
  have hRfin : volume (R • Q) ≠ ∞ := (hQBox.smul_closed hR.le).isCompact.measure_ne_top
  have hreal := ENNReal.toReal_mono hRfin (hLow.trans hUpper)
  rw [volume_coord_smul hR.le] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hs.le _), ENNReal.toReal_ofReal (pow_nonneg hR.le _)] at hreal
  have hq : 0 < (volume Q).toReal := ENNReal.toReal_pos hQpos.ne' hQBox.isCompact.measure_ne_top
  have hd : ((∑ i ∈ I, (H i).card : ℕ) : ℝ) * s ^ (n + 1) ≤ R ^ (n + 1) :=
    (mul_le_mul_iff_of_pos_right hq).mp (by simpa only [mul_assoc] using hreal)
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hs _)).2 hd

/-- The signed-cell bound, in linear coordinates of the ambient normed
space. The cells need only be separated internally at the fine scale;
the signed centres need only be separated across cells. -/
theorem signed_packing_card_le {e : P ≃L[ℝ] E} [FiniteDimensional ℝ E]
    (I : Finset ι) (H : ι → Finset P) (a b : ι → ℝ) (τ : ι → P) {L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i)
    (hab : ∀ i ∈ I, a i + b i = 1)
    (hsep : ∀ i ∈ I, ∀ x ∈ H i, ∀ y ∈ H i, x ≠ y → 1 ≤ ‖e (x - y)‖)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ x ∈ signedCloud (τ i) (a i) (b i) (↑(H i) : Set P),
      ∀ y ∈ signedCloud (τ j) (a j) (b j) (↑(H j) : Set P), 1 ≤ ‖e (x - y)‖)
    (hdiam : ∀ i ∈ I, ∀ j ∈ I,
      ∀ x ∈ signedCloud (τ i) (a i) (b i) (↑(H i) : Set P),
      ∀ y ∈ signedCloud (τ j) (a j) (b j) (↑(H j) : Set P), ‖e (x - y)‖ ≤ L) :
    ((∑ i ∈ I, (H i).card : ℕ) : ℝ) ≤ (L + 1) ^ (n + 1) := by
  classical
  by_contra! hbad
  let F (u : ℝ) := ((L + 1) * (1 + u) ^ 2) ^ (n + 1)
  have hF : Continuous F := by unfold F; fun_prop
  have hO : IsOpen {u : ℝ | F u < ((∑ i ∈ I, (H i).card : ℕ) : ℝ)} :=
    isOpen_lt hF continuous_const
  have h0 : (0 : ℝ) ∈ {u : ℝ | F u < ((∑ i ∈ I, (H i).card : ℕ) : ℝ)} := by
    simpa [F] using hbad
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO 0 h0
  let eta := r / 2
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hetaball : eta ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos heta]
    dsimp [eta]
    linarith
  have hsmall : F eta < ((∑ i ∈ I, (H i).card : ℕ) : ℝ) := hsub hetaball
  obtain ⟨Q,hQB,hKQ,hQ,hQpos,_⟩ := exists_axisBox_buffer e heta
  let k := 1 + eta
  let s := (2 * k ^ 2)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hrad : 2 * (s * k) < 1 := by
    have h : 2 * (s * k) = 1 / k := by
      dsimp [s]
      field_simp [hk.ne']
    rw [h, div_lt_iff₀ hk]
    dsimp [k]
    linarith
  have hratio : (L / 2 + s * k) / s = L * k ^ 2 + k := by
    dsimp [s]
    field_simp [hk.ne']
  have hratle : (L / 2 + s * k) / s ≤ (L + 1) * k ^ 2 := by
    rw [hratio]
    dsimp [k]
    nlinarith
  have hcount := volume_union_signed_cells_le (e := e) I H a b τ hs hk hL hQB hKQ hQ hQpos hrad
    ha hb hab hsep hcross hdiam
  have hnonneg : 0 ≤ (L / 2 + s * k) / s := by positivity
  exact (hcount.trans (pow_le_pow_left₀ hnonneg hratle _)).not_gt hsmall

end TruthMines.FewDistances.ThreeDistance64
