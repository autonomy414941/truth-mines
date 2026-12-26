module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Comparing reciprocal laws without finite first moments

Let H be positive and let H times a real observable P have conditional
mean one given H. Localizing the supporting-line inequality gives a sharp
comparison of concave moments with 1/H, even when both first moments diverge.
-/

@[expose] public section

open MeasureTheory Set Real Filter

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {J : Set ℝ}

private lemma support {φ : ℝ → ℝ} (hJ : Ioi 0 ⊆ J) (hc : ConcaveOn ℝ J φ) :
    ∃ b : ℝ → ℝ, Measurable b ∧
      ∀ x y, 0 < x → y ∈ J → φ y - φ x ≤ b x * (y - x) := by
  let s (x : ℝ) := (fun z => (φ z - φ x) / (z - x)) '' Ioi x
  have hn (x : ℝ) : (s x).Nonempty := (nonempty_Ioi (a := x)).image _
  have hb (x y : ℝ) (hy : y ∈ J) (hyx : y < x) :
      0 < x → ∀ a ∈ s x, a ≤ (φ x - φ y) / (x - y) := by
    rintro hx a ⟨z, hz, rfl⟩
    exact hc.slope_anti_adjacent hy (hJ (hx.trans hz)) hyx hz
  have hr (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
      (φ y - φ x) / (y - x) ≤ sSup (s x) :=
    le_csSup ⟨_, hb x (x/2) (hJ (half_pos hx)) (by linarith) hx⟩ ⟨y, hxy, rfl⟩
  let d : Ioi (0 : ℝ) → ℝ := fun x => sSup (s x)
  have hd : Antitone d := by
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    · exact (csSup_le (hn y) (hb _ _ (hJ x.property) hxy y.property)).trans (hr _ _ x.property hxy)
  refine ⟨fun x => if h : x ∈ Ioi (0 : ℝ) then d ⟨x, h⟩ else 0,
    hd.measurable.dite (g := fun _ => 0) measurable_const measurableSet_Ioi, ?_⟩
  intro x y hx hy
  simp only [dite_eq_left (show x ∈ Ioi 0 from hx)]
  rcases lt_trichotomy x y with h | rfl | h
  · exact (div_le_iff₀ (sub_pos.mpr h)).mp (hr _ _ hx h)
  · simp
  · have H : d ⟨x, hx⟩ * (x - y) ≤ φ x - φ y :=
      (le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le (hn x) (hb _ _ hy h hx))
    linarith

/-- On intervals with a fixed positive left endpoint, a concave
function is bounded in absolute value by the absolute value at the
right endpoint plus a constant independent of that endpoint. -/
lemma concave_range {φ : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) φ)
    {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, ∀ x y, a ≤ x → x ≤ y → |φ x| ≤ K + |φ y| := by
  obtain ⟨b, -, hb⟩ := support (Subset.refl _) hc
  have lower (x y : ℝ) (hx : a ≤ x) (hy : x ≤ y) : -(|φ a| + |φ y|) ≤ φ x := by
    rcases le_total 0 (b x) with h | h
    · have he := (hb x a (ha.trans_le hx) ha).trans
        (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hx))
      linarith [neg_le_abs (φ a), abs_nonneg (φ y)]
    · have he := (hb x y (ha.trans_le hx) (ha.trans_le (hx.trans hy))).trans
        (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hy))
      linarith [neg_le_abs (φ y), abs_nonneg (φ a)]
  by_cases hn : ∀ t, a ≤ t → 0 ≤ b t
  · refine ⟨|φ a|, fun x y hx hy => abs_le.mpr ⟨lower x y hx hy, ?_⟩⟩
    have he := (hb y x (ha.trans_le (hx.trans hy)) (ha.trans_le hx)).trans
      (mul_nonpos_of_nonneg_of_nonpos (hn _ (hx.trans hy)) (sub_nonpos.mpr hy))
    linarith [le_abs_self (φ y), abs_nonneg (φ a)]
  push Not at hn
  obtain ⟨t, ht, hbt⟩ := hn
  let K := max |φ a| (max (φ t) (φ a + |b a| * (t - a)))
  have hb₁ : |φ a| ≤ K := le_max_left _ _
  refine ⟨K, fun x y hx hy => abs_le.mpr ⟨by linarith [lower x y hx hy], ?_⟩⟩
  apply le_add_of_le_of_nonneg _ (abs_nonneg _)
  rcases le_total t x with h | h
  · have he := (hb t x (ha.trans_le ht) (ha.trans_le hx)).trans
      (mul_nonpos_of_nonpos_of_nonneg hbt.le (sub_nonneg.mpr h))
    exact (sub_nonpos.mp he).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have he := (hb a x ha (ha.trans_le hx)).trans
      (mul_le_mul (le_abs_self (b a)) (sub_le_sub_right h a)
        (sub_nonneg.mpr hx) (abs_nonneg _))
    exact (sub_le_iff_le_add'.mp he).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma contact {φ b : ℝ → ℝ} (hJ : Ioi 0 ⊆ J) (hc : StrictConcaveOn ℝ J φ)
    (hb : ∀ x y, 0 < x → y ∈ J → φ y - φ x ≤ b x * (y - x))
    {x y : ℝ} (hx : 0 < x) (hy : y ∈ J) (h : φ y - φ x = b x * (y - x)) : x = y := by
  by_contra hne
  have hs := hc.2 (hJ hx) hy hne (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hs
  have hm := hc.1 (hJ hx) hy (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have H := hb x (1/2*x + 1/2*y) hx hm
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {H D R : X → ℝ} {g : ℝ → ℝ}

/-- The multiplier g can be unbounded. Only the integrable minorant R is
integrated globally. -/
private lemma localized (hH : Measurable H) (hg : Measurable g)
    (hD : ∀ f : ℝ → ℝ, Measurable f → Integrable (fun x => f (H x)) μ →
      Integrable (fun x => D x * f (H x)) μ ∧ (∫ x, D x * f (H x) ∂μ) = 0)
    (hi : Integrable R μ) (hr : ∀ᵐ x ∂μ, R x ≤ D x * g (H x)) :
    (∫ x, R x ∂μ) ≤ 0 := by
  let B (n : ℕ) := {t | |g t| ≤ (n : ℝ)}
  let S (n : ℕ) := H ⁻¹' B n
  have hB (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
  have hS (n : ℕ) : MeasurableSet (S n) := hH (hB n)
  have hm : Monotone S := by
    intro n m h x hx
    exact le_trans (show |g (H x)| ≤ ↑n from hx) (Nat.cast_le.mpr h)
  have hu : ⋃ n, S n = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr (exists_nat_ge |g (H x)|)
  have ht := tendsto_setIntegral_of_monotone hS hm hi.integrableOn
  rw [hu, setIntegral_univ] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  let f := (B n).indicator g
  have hf : Measurable f := hg.indicator (hB n)
  have hfi : Integrable (fun x => f (H x)) μ := by
    refine (integrable_const (μ := μ) (n : ℝ)).mono'
      (hf.comp hH).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases h : H x ∈ B n
    · rwa [Real.norm_eq_abs, show f (H x) = g (H x) from indicator_of_mem h _]
    · simp [f, h]
  obtain ⟨hid, hzero⟩ := hD f hf hfi
  rw [← hzero, ← integral_indicator (hS n)]
  refine integral_mono_ae (hi.indicator (hS n)) hid ?_
  filter_upwards [hr] with x hx
  by_cases h : x ∈ S n
  · rw [indicator_of_mem h, show f (H x) = g (H x) from indicator_of_mem (show H x ∈ B n from h) g]
    exact hx
  · rw [indicator_of_notMem h, show f (H x) = 0 from
      indicator_of_notMem (show H x ∉ B n from h) g, mul_zero]

private lemma localized_contact (hH : Measurable H) (hg : Measurable g)
    (hD : ∀ f : ℝ → ℝ, Measurable f → Integrable (fun x => f (H x)) μ →
      Integrable (fun x => D x * f (H x)) μ ∧ (∫ x, D x * f (H x) ∂μ) = 0)
    (hi : Integrable R μ) (hr : ∀ᵐ x ∂μ, R x ≤ D x * g (H x))
    (he : (∫ x, R x ∂μ) = 0) : ∀ᵐ x ∂μ, R x = D x * g (H x) := by
  let L := fun x => min (D x * g (H x) - R x) 1
  have hn : 0 ≤ᵐ[μ] L := by
    filter_upwards [hr] with x hx using le_min (sub_nonneg.mpr hx) zero_le_one
  have hd : Integrable D μ := by
    simpa using (hD (fun _ => 1) measurable_const (integrable_const _)).1
  have hl : Integrable L μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono'
      ((((hd.aemeasurable.mul (hg.comp hH).aemeasurable).sub
        hi.aemeasurable).min aemeasurable_const).aestronglyMeasurable) ?_
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    exact min_le_right _ _
  have hs : ∀ᵐ x ∂μ, R x + L x ≤ D x * g (H x) :=
    Eventually.of_forall fun x => by
      have : L x ≤ D x * g (H x) - R x := min_le_left _ _
      linarith
  have H' := localized hH hg hD (hi.add hl) hs
  rw [integral_add' hi hl, he, zero_add] at H'
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hl).mp
    (le_antisymm H' (integral_nonneg_of_ae hn))
  filter_upwards [hz] with x hx
  change min (D x * g (H x) - R x) 1 = 0 at hx
  rcases min_choice (D x * g (H x) - R x) 1 with h | h <;> linarith

/-- Concave order and rigidity for observables with a prescribed
conditional mean of their ratio. No first moment condition on P or 1/H. -/
theorem reciprocal_comparison {P : X → ℝ} {φ : ℝ → ℝ}
    (hH : Measurable H) (hh : ∀ᵐ x ∂μ, 0 < H x)
    (hJ : Ioi 0 ⊆ J) (hp : ∀ᵐ x ∂μ, P x ∈ J)
    (hD : ∀ f : ℝ → ℝ, Measurable f → Integrable (fun x => f (H x)) μ →
      Integrable (fun x => (P x * H x - 1) * f (H x)) μ ∧
        (∫ x, (P x * H x - 1) * f (H x) ∂μ) = 0)
    (hc : ConcaveOn ℝ J φ)
    (h₁ : Integrable (fun x => φ (P x)) μ) (h₂ : Integrable (fun x => φ (H x)⁻¹) μ) :
    (∫ x, φ (P x) ∂μ) ≤ ∫ x, φ (H x)⁻¹ ∂μ ∧
      (StrictConcaveOn ℝ J φ →
        ((∫ x, φ (P x) ∂μ) = ∫ x, φ (H x)⁻¹ ∂μ ↔ ∀ᵐ x ∂μ, P x = (H x)⁻¹)) := by
  obtain ⟨b, hb, hsup⟩ := support hJ hc
  let g := fun t : ℝ => b t⁻¹ / t
  let D := fun x => P x * H x - 1
  let R := fun x => φ (P x) - φ (H x)⁻¹
  have hi : Integrable R μ := h₁.sub h₂
  have hg : Measurable g := by unfold g; fun_prop
  have he (x : X) (hx : 0 < H x) :
      D x * g (H x) = b (H x)⁻¹ * (P x - (H x)⁻¹) := by
    unfold D g
    field_simp
  have hr : ∀ᵐ x ∂μ, R x ≤ D x * g (H x) := by
    filter_upwards [hh, hp] with x hx hy
    rw [he x hx]
    exact hsup _ _ (inv_pos.mpr hx) hy
  have heq : (∫ x, R x ∂μ) = (∫ x, φ (P x) ∂μ) - ∫ x, φ (H x)⁻¹ ∂μ :=
    integral_sub h₁ h₂
  refine ⟨sub_nonpos.mp (heq ▸ localized hH hg hD hi hr), fun hc' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have H' := localized_contact hH hg hD hi hr (by rw [heq, h, sub_self])
    filter_upwards [hh, hp, H'] with x hx hy ht
    exact (contact hJ hc' hsup (inv_pos.mpr hx) hy (ht.trans (he x hx))).symm
  · exact integral_congr_ae (h.mono fun _ hx => congrArg φ hx)

end TruthMines.ReciprocalIsotropy
