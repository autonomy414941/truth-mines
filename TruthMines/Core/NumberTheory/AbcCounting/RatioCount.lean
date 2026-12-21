module

public import TruthMines.Core.NumberTheory.AbcCounting.LinearFormsCluster
public import TruthMines.Core.NumberTheory.ABC.Main
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.RadicalProperties

/-!
# Global cluster-loss cancellation and uniform `abc` interval and radical-ratio counts

Combines placewise unimodular frame selection (`PlaceFrames`), affine-chart Nullstellensatz
sampling (`LinearFormsCluster`), the uniform linear forms bound (`uniformFormsBound`), and the
qualitative `abc` theorem (`ABC.abc`) to prove:

* **Global cluster loss and bounded reciprocal-defect occupancy**: `cluster_loss` and
  `boundedClusters_of_forms`.
* **Uniform short-interval and radical-ratio upper bounds**: `IntervalBound`, `DefectBound`,
  `FullBound`, `RatioBound`, `local_count`, and `ratio_count` (`#s ≤ C(ε) * X^ε * A` uniformly in
  `X ≥ 1` and `A > 0` for positive primitive triples with `c ≤ X` and `rad(a b c) ≤ A * c`).
-/

@[expose] public noncomputable section

open Filter Real Finset
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.Vojta.Unbounded
  TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
open TruthMines.Core.NumberTheory.Arith.Gauge hiding height

namespace TruthMines.Core.NumberTheory.AbcCounting

section GlobalLoss

variable {ι : Type}

lemma nonzero {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) :
    ∀ j, values (frac ∘ y) j ≠ 0 :=
  values_ne (fun i => (frac_pos (hy i)).ne') (fun i => (frac_lt (hy i)).ne) hd

variable [Fintype ι]

private lemma select_frame {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    (v : Place ℚ) :
    ∃ b, score (frac ∘ y) v (endpoints (frac ∘ y) v) + arch v (Fintype.card ι * L) +
      localRad (values (frac ∘ y)) v ≤
        score (frac ∘ y) v b + ∑ i, contribution (rad (y i)) v := by
  cases v with
  | inf w =>
    refine ⟨none, ?_⟩
    simp only [arch_eq (by simp [Place.IsInf] : IsArch (Place.inf w)), localRad_inf,
      contribution_inf, sum_const_zero, add_zero]
    exact score_inf w (fun i => frac_pos (hy i))
      (fun i => frac_le_complement (hy i) (ho i)) hd hL h
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf]), add_zero]
    exact score_fin hy hd w _ ((localRad_le _ w.place).trans_eq
      (Vojta.Geometry.ArithmeticJacobian.step_eq_log w))
        (fun hu => localRad_eq_zero fun j k => (hu j).trans (hu k).symm)

/-- Each satellite earns the logarithmic precision `L` of the cluster while the joint radical
cancels on both sides, leaving only the sum of individual logarithmic defects. -/
theorem cluster_loss {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    {A : ℝ}
    (hbound : ∀ sel : Place ℚ → Choice ι,
      mean (fun v => ∑ j : Axis ι, lam (values (frac ∘ y)) v (index (sel v) j)) ≤
      Fintype.card (Axis ι) * projectiveHeight (values (frac ∘ y)) +
        radical (values (frac ∘ y)) + A) :
    Fintype.card ι * L ≤ ∑ i, defect (y i) + Fintype.card (Option ι) * log 2 + A := by
  let x := frac ∘ y
  let a := values x
  choose sel hsel using select_frame hy ho hd hL h
  have hm : HasMean (localRad a) (radical a) :=
    ⟨localRad_fin (nonzero hy hd), (radical_eq_mean a).symm⟩
  have h₁ := (ABC.hasMean_projectiveHeight (Set.finite_range a)).const_mul
    (Fintype.card (Axis ι) : ℝ)
  have h₂ := ((score_mean x).add (hasMean_arch (Fintype.card ι * L))).add hm
  have h₃ := (light_sum_lam a (fun v => index (sel v))).hasMean
  have h₄ := hasMean_sum (s := univ) (fun i _ => contribution_mean (rad (y i)))
  have hs := (h₁.add h₂).le (h₃.add h₄) (by
    intro v
    dsimp only [a, x]
    rw [loss_eq]
    conv_rhs => rw [add_assoc]
    exact add_le_add le_rfl (hsel v))
  have hl := sum_le_sum (s := univ) (fun i _ => log_sum_le (hy i))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hl
  simp only [defect, sum_sub_distrib]
  dsimp only [a, x, Function.comp_apply] at hs
  have hu := hbound sel
  linarith only [hs, hu, hl]

end GlobalLoss

private lemma choose_precision (α γ : Type) [Fintype α] [Fintype γ] [Nonempty γ] :
    ∃ E : ℕ, 10 * Fintype.card α ≤ E ∧
      factor α γ E ≤ Fintype.card α + (Fintype.card γ : ℝ)⁻¹ := by
  simp only [factor, add_le_add_iff_left]
  exact ((eventually_ge_atTop _).and
    ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const
      (by have := Fintype.card_pos (α := γ); positivity))).exists

private lemma impossible {ε n H Z A k : ℝ}
    (hn : 1 ≤ n) (hε : 4 ≤ n * ε) (hH : 0 ≤ H) (hZ : Z ≤ 2 * H)
    (hk : k = (n + 2) * log 2 + |A| + 1) (hk' : 0 ≤ k)
    (h : n * (Z + ε * H + k) ≤ (n + 1) * Z + (n + 1) * log 2 +
      (log 2 + 2 * H + A)) : False := by
  have ht := mul_le_mul_of_nonneg_right hε hH
  have hu := mul_le_mul_of_nonneg_right hn hk'
  linarith only [h, ht, hu, hk, hZ, le_abs_self A]

/-- Passing from the uniform linear forms estimate to bounded cluster occupancy with no
exceptional equation and constants independent of both height and defect caps. -/
theorem boundedClusters_of_forms {deg} (forms : UniformFormsBound deg)
    {ε : ℝ} (he : 0 < ε) : BoundedClusters ε := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (4 / ε))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have hnε := (div_lt_iff₀ he).mp hn₂
  let ι := Fin n
  obtain ⟨E, hE, hfac⟩ := choose_precision (Axis ι) (Label ι)
  obtain ⟨_, hf⟩ := forms (Axis ι) (Choice ι)
  obtain ⟨P, hp, hd, bound⟩ := hf (Label ι) index identityFrame frames E hE
  obtain ⟨B, hB⟩ := sample hp hd
  obtain ⟨C, hC⟩ := bound 1 zero_lt_one
  let A := C * cost 1 ℚ
  let k := ((n : ℝ) + 2) * log 2 + |A| + 1
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨B, k, hk, ?_⟩
  intro H Z hH hZ hcap s hs hh
  by_contra! hsize
  have hi : Set.InjOn frac s := fun i h j h' => frac_inj (hs i h).1 (hs j h').1
  obtain ⟨y, hy, hneq, hp'⟩ := hB s frac hi hsize
  have hy₀ (i) := (hs (y i) (hy i)).1
  have hy₁ (i) := (hs (y i) (hy i)).2.1
  have hy₂ (i) := (hs (y i) (hy i)).2.2.1
  have hy₃ (i) := (hs (y i) (hy i)).2.2.2
  let L := Z + ε * H + k
  have hl : 0 ≤ L := by unfold L; positivity
  have hclose (i : ι) :
      |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2 := by
    have hu := hh _ (hy none) _ (hy (some i))
    rw [position, position, neg_sub_neg, abs_sub_comm] at hu
    exact hu
  have ht := tuple_bound hy₀ hH hy₂
  let a := values (frac ∘ y)
  have hc : 0 < (Fintype.card (Label ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm : factor (Axis ι) (Label ι) E * projectiveHeight a ≤
      Fintype.card (Axis ι) * projectiveHeight a + (log 2 + 2 * H) := by
    apply (mul_le_mul_of_nonneg_right hfac (projectiveHeight_nonneg _)).trans
    rw [add_mul]
    exact add_le_add le_rfl ((inv_mul_le_iff₀ hc).mpr ht)
  have hb := hC ℚ a hp' (nonzero hy₀ hneq) (frames_apply _)
  have hu := cluster_loss hy₀ hy₁ hneq hl hclose (A := log 2 + 2 * H + A) (by
    intro sel
    apply (hb sel).trans
    change _ ≤ Fintype.card (Axis ι) * projectiveHeight a + radical a + (log 2 + 2 * H + A)
    unfold A
    linarith only [hm])
  have hd' := sum_le_card_nsmul (univ : Finset (Option ι)) (fun i => defect (y i)) Z
    (fun i _ => hy₃ i)
  rw [card_univ, nsmul_eq_mul] at hd'
  have hu' := hu.trans (add_le_add (add_le_add hd' le_rfl) le_rfl)
  simp only [ι, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hu'
  exact impossible hn₁.le hnε.le hH hcap rfl hk hu'

/-- Expected count in a logarithmic position window `[a, a + w]`, with height loss `exp(ε H)`. -/
def IntervalBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H Z a w : ℝ, 0 ≤ H → 0 ≤ Z → 0 ≤ w →
    ∀ s : Finset RawTriple, (∀ t ∈ s, Admissible t ∧ t.1 ≤ t.2.1 ∧
      log t.2.2 ≤ H ∧ defect t ≤ Z ∧ position t ∈ Set.Icc a (a + w)) →
    (#s : ℝ) ≤ C * exp (ε * H) * (1 + w * exp Z)

/-- Upper bound for the full range of addend ratios at nonnegative defect cap `Z ≥ 0`. -/
def DefectBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H Z : ℝ, 0 ≤ H → 0 ≤ Z →
    ∀ s : Finset RawTriple, (∀ t ∈ s, Admissible t ∧ log t.2.2 ≤ H ∧ defect t ≤ Z) →
    (#s : ℝ) ≤ C * exp (Z + ε * H)

private lemma bin_cost {H Z Z' k ε w : ℝ} (hH : 0 ≤ H) (hZ : Z' ≤ Z)
    (he : 0 < ε) (hw : 0 ≤ w) (B : ℕ) :
    (w / (exp (-(Z' + ε * H + k)) / 2) + 1) * B ≤
      ((B : ℝ) + 1) * (1 + 2 * exp k) * exp (ε * H) * (1 + w * exp Z) := by
  rw [exp_neg, div_div_eq_mul_div, div_inv_eq_mul, exp_add, exp_add]
  have hm : exp Z' ≤ exp Z := exp_le_exp.mpr hZ
  calc
    _ ≤ (w * 2 * (exp Z * exp (ε * H) * exp k) + exp (ε * H)) * B := by
      gcongr
      exact one_le_exp_iff.mpr (mul_nonneg he.le hH)
    _ ≤ _ := by
      rw [show (w * 2 * (exp Z * exp (ε * H) * exp k) + exp (ε * H)) * B =
        (B : ℝ) * (1 + 2 * exp k * (w * exp Z)) * exp (ε * H) by ring]
      rw [mul_right_comm _ (exp (ε * H)) (1 + _), mul_assoc ((B : ℝ) + 1)]
      gcongr
      · exact le_add_of_nonneg_right zero_le_one
      · nlinarith only [show 0 ≤ w * exp Z by positivity, exp_pos k]

theorem BoundedClusters.intervals {ε : ℝ} (hu : BoundedClusters ε) (he : 0 < ε) :
    IntervalBound ε := by
  obtain ⟨B, k, _, hb⟩ := hu
  refine ⟨((B : ℝ) + 1) * (1 + 2 * exp k), by positivity, ?_⟩
  intro H Z a w hH hZ hw s hs
  let Z' := min Z (2 * H)
  let r := exp (-(Z' + ε * H + k)) / 2
  have hr : 0 < r := by unfold r; positivity
  apply le_trans _ (bin_cost hH (show Z' ≤ Z from min_le_left _ _) he hw B)
  refine bin_bound s (fun t => position t - a) hr hw (fun t ht => ?_) ?_
  · obtain ⟨hl, hu⟩ := (hs t ht).2.2.2.2
    exact ⟨sub_nonneg.mpr hl, by linarith⟩
  intro t ht hh
  refine hb H Z' hH (le_min hZ (by positivity)) (min_le_right _ _) t ?_ ?_
  · intro i hi
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hs i (ht hi)
    exact ⟨h₁, h₂, h₃, le_min h₄ ((defect_le h₁).trans (by gcongr))⟩
  · intro i hi j hj
    simpa only [sub_sub_sub_cancel_right] using hh i hi j hj

def swap (t : RawTriple) : RawTriple := (t.2.1, t.1, t.2.2)

lemma swap_admissible {t : RawTriple} (ht : Admissible t) : Admissible (swap t) :=
  ⟨ht.2.1, ht.1, (add_comm _ _).trans ht.2.2.1, ht.2.2.2.symm⟩

@[simp] lemma swap_swap (t : RawTriple) : swap (swap t) = t := rfl

@[simp] lemma swap_defect (t : RawTriple) : defect (swap t) = defect t := by
  simp only [defect, rad, swap, mul_comm t.2.1 t.1]

def orient (t : RawTriple) : RawTriple := if t.1 ≤ t.2.1 then t else swap t

lemma orient_spec {t : RawTriple} (ht : Admissible t) :
    Admissible (orient t) ∧ (orient t).1 ≤ (orient t).2.1 ∧ (orient t).2.2 = t.2.2 ∧
      defect (orient t) = defect t := by
  unfold orient
  split
  · exact ⟨ht, by assumption, rfl, rfl⟩
  · exact ⟨swap_admissible ht, le_of_not_ge (by assumption), rfl, swap_defect t⟩

lemma card_orient (s : Finset RawTriple) : #s ≤ 2 * #(s.image orient) := by
  let t := s.image orient
  have hs : s ⊆ t ∪ t.image swap := by
    intro i hi
    have h : orient i ∈ t := mem_image_of_mem orient hi
    by_cases h' : i.1 ≤ i.2.1
    · exact mem_union_left _ (by simpa [orient, h'] using h)
    · exact mem_union_right _ (mem_image.mpr ⟨_, h, by simp [orient, h']⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private lemma absorb_length {η H Z : ℝ} (hη : 0 < η) (hH : 0 ≤ H) (hZ : 0 ≤ Z) :
    1 + H * exp Z ≤ (1 + η⁻¹) * exp (η * H) * exp Z := by
  have he := one_le_exp_iff.mpr (mul_nonneg hη.le hH)
  have he' := one_le_exp_iff.mpr hZ
  have hx : H ≤ η⁻¹ * exp (η * H) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hη]
    linarith [add_one_le_exp (η * H)]
  rw [add_mul, one_mul, add_mul]
  exact add_le_add (one_le_mul_of_one_le_of_one_le he he')
    (mul_le_mul_of_nonneg_right hx (exp_pos _).le)

theorem IntervalBound.global {ε : ℝ} (hu : IntervalBound (ε / 2)) (he : 0 < ε) :
    DefectBound ε := by
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨2 * C * (1 + (ε / 2)⁻¹), by positivity, ?_⟩
  intro H Z hH hZ s hs
  have h₁ := h H Z 0 H hH hZ hH (s.image orient) (by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    obtain ⟨ha, hb, hc⟩ := hs i hi
    obtain ⟨ha', ho, hs', hd⟩ := orient_spec ha
    rw [hs', hd, zero_add]
    obtain ⟨hp, hq⟩ := log_bounds ha'
    rw [hs'] at hq
    exact ⟨ha', ho, hb, hc, hp, hq.trans hb⟩)
  have h₂ : (#s : ℝ) ≤ 2 * (#(s.image orient) : ℝ) := by exact_mod_cast card_orient s
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (absorb_length (show 0 < ε / 2 by positivity) hH hZ) (by positivity)) (by norm_num)).trans ?_
  rw [exp_add Z, show ε * H = ε / 2 * H + ε / 2 * H by ring, exp_add]
  exact le_of_eq (by ring)

def FullBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H Z : ℝ, 0 ≤ H →
    ∀ s : Finset RawTriple, (∀ t ∈ s, Admissible t ∧ log t.2.2 ≤ H ∧ defect t ≤ Z) →
    (#s : ℝ) ≤ C * exp (Z + ε * H)

lemma compensate {δ H Z K : ℝ} (ho : 0 < K) (hd : 0 < δ) (hH : 0 ≤ H)
    {t : RawTriple} (ht : Admissible t) (hc : log t.2.2 ≤ H) (hz : defect t ≤ Z)
    (he : (t.2.2 : ℝ) ≤ K * (rad t : ℝ) ^ (1 + δ)) :
    exp (max Z 0) ≤ (1 + K) * exp (Z + δ * H) := by
  rcases le_total 0 Z with hZ | hZ
  · rw [max_eq_left hZ, exp_add]
    conv_lhs => rw [← mul_one (exp Z), ← one_mul (exp Z * 1)]
    exact mul_le_mul (le_add_of_nonneg_right ho.le)
      (mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (mul_nonneg hd.le hH)) (exp_pos _).le)
      (by positivity) (by positivity)
  have hr : 0 < (rad t : ℝ) := Nat.cast_pos.mpr (rad_pos _)
  have hl := log_le_log (Nat.cast_pos.mpr (sum_pos ht)) he
  rw [log_mul ho.ne' (rpow_pos_of_pos hr _).ne', log_rpow hr] at hl
  unfold defect at hz
  have h₁ : log (rad t) ≤ H := by linarith
  have h₂ : 0 ≤ log K + (Z + δ * H) := by
    linarith only [hl, hz, mul_le_mul_of_nonneg_left h₁ hd.le]
  rw [max_eq_right hZ, exp_zero]
  have h₃ := one_le_exp_iff.mpr h₂
  rw [exp_add, exp_log ho] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)

theorem DefectBound.transfer {ε : ℝ} (hu : DefectBound (ε / 2)) {K : ℝ}
    (hp : 0 < K) (hm : ∀ t : RawTriple, Admissible t →
      (t.2.2 : ℝ) ≤ K * (rad t : ℝ) ^ (1 + ε / 2)) (he : 0 < ε) :
    FullBound ε := by
  obtain ⟨C, hC, h⟩ := hu
  have hδ : 0 < ε / 2 := by positivity
  refine ⟨C * (1 + K), by positivity, ?_⟩
  intro H Z hH s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · rw [card_empty, Nat.cast_zero]
    positivity
  obtain ⟨ha, hb, hc⟩ := hs t ht
  have hu' := compensate hp hδ hH ha hb hc (hm t ha)
  refine (h H (max Z 0) hH (le_max_right _ _) s (fun i hi =>
    ⟨(hs i hi).1, (hs i hi).2.1, (hs i hi).2.2.trans (le_max_left _ _)⟩)).trans ?_
  rw [exp_add (max _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' (exp_pos _).le) hC.le).trans ?_
  rw [show Z + ε * H = (Z + ε / 2 * H) + ε / 2 * H by ring, exp_add (Z + _)]
  exact le_of_eq (by ring)

lemma defect_iff {t : RawTriple} (ht : Admissible t) {A : ℝ} (hA : 0 < A) :
    defect t ≤ log A ↔ (rad t : ℝ) ≤ A * t.2.2 := by
  have hc : 0 < (t.2.2 : ℝ) := Nat.cast_pos.mpr (sum_pos ht)
  rw [defect, sub_le_iff_le_add, ← log_mul hA.ne' hc.ne',
    log_le_log_iff (Nat.cast_pos.mpr (rad_pos _)) (mul_pos hA hc)]

/-- Multiplicative radical-ratio count suitable for summing over divisors and strata. -/
def RatioBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X A : ℝ, 1 ≤ X → 0 < A →
    ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ (t.2.2 : ℝ) ≤ X ∧ (rad t : ℝ) ≤ A * t.2.2) →
    (#s : ℝ) ≤ C * X ^ ε * A

theorem FullBound.ratios {ε : ℝ} (hu : FullBound ε) : RatioBound ε := by
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨C, hC, ?_⟩
  intro X A hX hA s hs
  refine (h (log X) (log A) (log_nonneg hX) s (fun i hi => ?_)).trans ?_
  · obtain ⟨ha, hb, hc⟩ := hs i hi
    exact ⟨ha, log_le_log (Nat.cast_pos.mpr (sum_pos ha)) hb, (defect_iff ha hA).mpr hc⟩
  rw [exp_add, exp_log hA, Real.rpow_def_of_pos (zero_lt_one.trans_le hX), mul_comm ε]
  exact le_of_eq (by ring)

/-- Uniform upper bound in the log-height cap `H`, defect cap `Z`, and position window `[a, a + w]`. -/
theorem local_count {ε : ℝ} (he : 0 < ε) : IntervalBound ε :=
  (boundedClusters_of_forms uniformFormsBound he).intervals he

/-- For every positive ratio cap `A > 0` and every `X ≥ 1`, the number of ordered positive
primitive triples with `c ≤ X` and `rad(a b c) ≤ A * c` is at most `C(ε) * X ^ ε * A`. -/
theorem ratio_count {ε : ℝ} (he : 0 < ε) : RatioBound ε := by
  obtain ⟨K, hK⟩ := ABC.abc.variants.lt_constant_mul _ (half_pos he)
  have hk : 0 < 1 + |K| := by positivity
  apply FullBound.ratios
  refine ((local_count (half_pos (half_pos he))).global (half_pos he)).transfer hk ?_ he
  rintro ⟨a, b, c⟩ ht
  have h := hK a b c ht.1 ht.2.1 (sum_pos ht) (Admissible.pairwise ht) ht.2.2.1
  exact h.le.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self K).trans (le_add_of_nonneg_left zero_le_one)) (by positivity))

end TruthMines.Core.NumberTheory.AbcCounting
