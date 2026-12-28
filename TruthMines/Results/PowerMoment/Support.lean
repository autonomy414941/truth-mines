module

public import TruthMines.Core.NumberTheory.AbcCounting.RatioCount
public import TruthMines.Core.NumberTheory.AdelicPlaceCharges
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-! # Counting fractions with a shared set of bad primes -/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory ABC.Effective Arith AbcCounting
  AdelicPlaceCharges Vojta.Unbounded Vojta.Unbounded.LinearForms
open Arith.Gauge hiding height
open scoped Classical
noncomputable section
namespace PowerMoment

section SharedRadicalClusters

variable {ι : Type} [Fintype ι]

private lemma select_frame {D : ℕ} (hD : 0 < D)
    {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hc : ∀ i, rad (y i) ∣ D)
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    (v : Place ℚ) :
    ∃ b, score (frac ∘ y) v (endpoints (frac ∘ y) v) + arch v (Fintype.card ι * L) +
      localRad (values (frac ∘ y)) v ≤
        score (frac ∘ y) v b + (arch v (log D) - log (v.abv (D : ℚ))) := by
  cases v with
  | inf w =>
    refine ⟨none, ?_⟩
    simp only [arch_eq (by simp [Place.IsInf] : IsArch (Place.inf w)), localRad_inf,
      at_infinity, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D), sub_self,
      add_zero]
    exact score_inf w (fun i => frac_pos (hy i))
      (fun i => frac_le_complement (hy i) (ho i)) hd hL h
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf]), arch_eq_zero (by simp [Place.IsInf]),
      add_zero, zero_sub]
    have hstep := (localRad_le (values (frac ∘ y)) w.place).trans_eq
      (Vojta.Geometry.ArithmeticJacobian.step_eq_log w)
    change ∃ b, _ + localRad _ w.place ≤ score _ w.place b + -log (w.abv (D : ℚ))
    rcases (nat_le w D).eq_or_lt with hu | hu
    · have hunit (i : Option ι) : w.abv (rad (y i) : ℚ) = 1 :=
        unit_of_dvd w (hc i) hu
      obtain ⟨b, hb⟩ := score_fin hy hd w _ hstep
        (fun h => localRad_eq_zero fun j k => (h j).trans (h k).symm)
      refine ⟨b, ?_⟩
      have hzero : ∀ i : Option ι, contribution (rad (y i)) w.place = 0 := fun i => by
        rw [contribution_fin, ord, show w.place.abv = w.abv from rfl, hunit i, log_one, neg_zero]
      simpa only [hzero, hu, log_one, neg_zero, sum_const_zero] using hb
    · exact ⟨endpoints _ _, add_le_add le_rfl
        (hstep.trans (log_step_le w (by exact_mod_cast hD.ne') hu))⟩

/-- A common multiple of the radicals is paid for just once, regardless
of how often a given prime occurs among the samples. -/
private theorem joint_loss {D : ℕ} (hD : 0 < D)
    {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hc : ∀ i, rad (y i) ∣ D)
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    {A : ℝ}
    (hbound : ∀ sel : Place ℚ → Choice ι,
      mean (fun v => ∑ j : Axis ι, lam (values (frac ∘ y)) v (index (sel v) j)) ≤
      Fintype.card (Axis ι) * projectiveHeight (values (frac ∘ y)) +
        radical (values (frac ∘ y)) + A) :
    Fintype.card ι * L ≤ log D - (∑ i, log (y i).2.2) + Fintype.card (Option ι) * log 2 + A := by
  let x := frac ∘ y
  let a := values x
  choose sel hsel using select_frame hD hy hc ho hd hL h
  have hm : HasMean (localRad a) (radical a) :=
    ⟨localRad_fin (nonzero hy hd), (radical_eq_mean a).symm⟩
  have h₁ := (ABC.hasMean_projectiveHeight (Set.finite_range a)).const_mul
    (Fintype.card (Axis ι) : ℝ)
  have h₂ := ((score_mean x).add (hasMean_arch (Fintype.card ι * L))).add hm
  have h₃ := (light_sum_lam a (fun v => index (sel v))).hasMean
  have h₄ := (hasMean_arch (P := Place ℚ) (log D)).sub (hasMean_log (D : ℚ))
  rw [sub_zero] at h₄
  have hs := (h₁.add h₂).le (h₃.add h₄) (by
    intro v
    dsimp only [a, x]
    rw [loss_eq]
    conv_rhs => rw [add_assoc]
    exact add_le_add le_rfl (hsel v))
  have hl := sum_le_sum (s := univ) (fun i _ => log_sum_le (hy i))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hl
  dsimp only [a, x, Function.comp_apply] at hs
  have hu := hbound sel
  linarith only [hs, hu, hl]

end SharedRadicalClusters

private lemma choose_precision (α γ : Type) [Fintype α] [Fintype γ] [Nonempty γ] :
    ∃ E : ℕ, 10 * Fintype.card α ≤ E ∧
      factor α γ E ≤ Fintype.card α + (Fintype.card γ : ℝ)⁻¹ := by
  simp only [factor, add_le_add_iff_left]
  exact ((eventually_ge_atTop _).and
    ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const
      (by have := Fintype.card_pos (α := γ); positivity))).exists

private lemma impossible {ε n H Z A k : ℝ}
    (hn : 1 ≤ n) (hε : 5 ≤ n * ε) (hH : 0 ≤ H) (hZ : Z ≤ 2 * H)
    (hk : k = (n + 2) * log 2 + |A| + 1) (hk' : 0 ≤ k)
    (h : n * (Z + ε * H + k) ≤ H + (n + 1) * Z + (n + 1) * log 2 +
      (log 2 + 2 * H + A)) : False := by
  have ht := mul_le_mul_of_nonneg_right hε hH
  have hu := mul_le_mul_of_nonneg_right hn hk'
  linarith only [h, ht, hu, hk, hZ, le_abs_self A]

/-- The factor `D`, shared by all members of the cluster, contributes
only once to the total logarithmic cost, even if it is large. -/
private theorem supported_clusters {deg} (forms : UniformFormsBound deg)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (B : ℕ) (k : ℝ), 0 ≤ k ∧ ∀ (H Z : ℝ), 0 ≤ H → 0 ≤ Z → Z ≤ 2 * H →
    ∀ D : ℕ, 0 < D → log D ≤ H → ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ t.1 ≤ t.2.1 ∧ log t.2.2 ≤ H ∧
        ∃ R : ℕ, 0 < R ∧ rad t ∣ D * R ∧ log R - log t.2.2 ≤ Z) →
      (∀ t ∈ s, ∀ u ∈ s, |position t - position u| ≤ exp (-(Z + ε * H + k)) / 2) →
      #s ≤ B := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (5 / ε))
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
  intro H Z hH hZ hcap D hD hD' s hs hh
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
  choose R hr hr' hlog using hy₃
  have htD : 0 < D * ∏ i, R i := Nat.mul_pos hD (prod_pos fun i _ => hr i)
  have htR (i) : rad (y i) ∣ D * ∏ j, R j :=
    (hr' i).trans (mul_dvd_mul_left _ (dvd_prod_of_mem _ (mem_univ i)))
  have hu := joint_loss htD hy₀ htR hy₁ hneq hl hclose (A := log 2 + 2 * H + A) (by
    intro sel
    apply (hb sel).trans
    change _ ≤ Fintype.card (Axis ι) * projectiveHeight a + radical a + (log 2 + 2 * H + A)
    unfold A
    linarith only [hm])
  rw [Nat.cast_mul, log_mul (by exact_mod_cast hD.ne')
    (by exact_mod_cast (prod_pos (s := univ) (f := R) (fun i _ => hr i)).ne'),
    Nat.cast_prod, log_prod (fun i _ => by exact_mod_cast (hr i).ne'), add_sub_assoc,
    ← sum_sub_distrib] at hu
  have hd' := sum_le_card_nsmul (univ : Finset (Option ι))
    (fun i => log (R i) - log (y i).2.2) Z (fun i _ => hlog i)
  rw [card_univ, nsmul_eq_mul] at hd'
  have hu' := hu.trans (add_le_add (add_le_add (add_le_add hD' hd') le_rfl) le_rfl)
  simp only [ι, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hu'
  exact impossible hn₁.le hnε.le hH hcap rfl hk hu'

private lemma bin_cost {η H : ℝ} (he : 0 < η) (hH : 0 ≤ H) (k : ℝ) :
    H / (exp (-(0 + η * H + k)) / 2) + 1 ≤
      (2 * η⁻¹ * exp k + 1) * exp ((η + η) * H) := by
  have hh : H ≤ η⁻¹ * exp (η * H) := by
    rw [← div_eq_inv_mul, le_div_iff₀ he]
    linarith [add_one_le_exp (η * H)]
  rw [zero_add, exp_neg, div_div_eq_mul_div, div_inv_eq_mul, exp_add,
    add_mul, one_mul]
  apply add_le_add _ (one_le_exp_iff.mpr (by positivity))
  rw [add_mul η η H, exp_add]
  calc
    _ ≤ η⁻¹ * exp (η * H) * 2 * (exp (η * H) * exp k) := by gcongr
    _ = _ := by ring

/-- If all radicals divide a common integer times a factor no larger
than the denominator, both the common factor and the denominators
may be as large as the height bound. -/
theorem support_count {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H D : ℕ, 0 < D → D ≤ H → ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ t.2.2 ≤ H ∧
        ∃ R : ℕ, 0 < R ∧ rad t ∣ D * R ∧ R ≤ t.2.2) →
      (#s : ℝ) ≤ C * (H : ℝ) ^ ε := by
  let η := ε / 2
  have hη : 0 < η := half_pos he
  obtain ⟨B, k, _, hb⟩ := supported_clusters uniformFormsBound hη
  refine ⟨2 * (2 * η⁻¹ * exp k + 1) * (B + 1 : ℝ), by positivity, ?_⟩
  intro H D hd hD s hs
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (hd.trans_le hD)
  have hl := log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hd.trans_le hD)
  have ht (t) (h : t ∈ s.image orient) :
      Admissible t ∧ t.1 ≤ t.2.1 ∧ log t.2.2 ≤ log H ∧
        ∃ R : ℕ, 0 < R ∧ rad t ∣ D * R ∧ log R - log t.2.2 ≤ 0 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hc, R, hr, hdvd, hR⟩ := hs i hi
    obtain ⟨ho, hu, ho', _⟩ := orient_spec ha
    have hr' : rad (orient i) = rad i := by
      unfold orient
      split <;> simp [swap, rad, mul_comm i.1 i.2.1]
    rw [ho', hr']
    exact ⟨ho, hu, log_le_log (Nat.cast_pos.mpr (AbcCounting.sum_pos ha))
      (by exact_mod_cast hc), R, hr, hdvd, sub_nonpos.mpr
        (log_le_log (Nat.cast_pos.mpr hr) (by exact_mod_cast hR))⟩
  have hbound := bin_bound (s.image orient) position
    (show 0 < exp (-(0 + η * log H + k)) / 2 by positivity) hl (fun t h => by
      obtain ⟨ha, _, hc, _⟩ := ht t h
      exact ⟨(log_bounds ha).1, (log_bounds ha).2.trans hc⟩)
    (fun u hu => hb _ 0 hl le_rfl (by positivity) D hd
      (log_le_log (Nat.cast_pos.mpr hd) (by exact_mod_cast hD)) u (fun i hi => ht i (hu hi)))
  have hc : (#s : ℝ) ≤ 2 * (#(s.image orient) : ℝ) := by exact_mod_cast card_orient s
  apply hc.trans
  rw [Real.rpow_def_of_pos hH, mul_comm (log _), ← show η + η = ε from add_halves ε]
  calc
    _ ≤ 2 * ((2 * η⁻¹ * exp k + 1) * exp ((η + η) * log H) * (B + 1 : ℝ)) := by
      gcongr
      exact hbound.trans (mul_le_mul (bin_cost hη hl k) (by linarith) (by positivity)
        (by positivity))
    _ = _ := by ring

end PowerMoment
