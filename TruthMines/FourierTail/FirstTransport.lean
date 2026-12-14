module

public import TruthMines.FourierTail.Prokhorov
public import TruthMines.CramerWold.Windows
public import TruthMines.FourierTail.Carriers

/-!
# Unconditional all-weights 1-Wasserstein modulus across all dimensions and low-regularity regimes

Determines the worst-case `1`-Wasserstein optimal transport distance
`sup_{μ, ν ∈ 𝒫(B₁)} inf_{γ ∈ Π(μ, ν)} ∫ dist x y dγ`
up to multiplicative constants depending only on `(d, b)` uniformly across **all** dimensions
`d ≥ 1` and **all** frequency-dependent radial Fourier discrepancy budgets `M : Budget a b` with
`0 ≤ a` and `a ≤ b` (requiring **neither** `0 < a` **nor** `1 < a + d / 2`).

In particular:
* `all_weights_first_transport_modulus` resolves the quantitative all-weights `1`-Wasserstein
  inverse-modulus problem on compact Euclidean balls for general nondecreasing upper-polynomial
  Fourier discrepancy profiles `M` (including `a = 0` logarithmic weights and the low-regularity
  regime `a + d / 2 ≤ 1`, where simultaneous tail-square couplings fail).
* `critical_boundary_one_first_transport` settles the critical boundary case `d = 1, h = 1 / 2`
  (`h + d / 2 = 1`), proving worst-case `1`-Wasserstein order `D √(log (1 / D))` on `[-1, 1]`.
* `saturated_envelope_first_transport` evaluates the modulus on the saturated `W₁`-ball Fourier
  envelope `M_δ(x) = min(2, δ x)` (`Budget 0 1`, `a = 0, b = 1`) in every dimension `d ≥ 1`,
  yielding sharp order `δ^(2 / (d + 2))` (recovering `δ^(2 / 3)` in `d = 1`, cf. Slipantschuk,
  Herwig, Junge, and Koltai, `arXiv:2612.02649`, Main Theorems 1 and 2(c)).
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace ContDiff
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset SlicingSharpness CriticalFourierDisk

variable {a b : ℝ} {d : ℕ}

/-! ### Nonnegative-exponent budgets, critical scale `criticalIndex₀`, and `firstModulus` -/

lemma Budget.mono₀ (M : Budget a b) (ha : 0 ≤ a) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    M.value x ≤ M.value y := by
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx a)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le h ha) (M.pos hx).le).trans
    (M.lower hx h)

/-- Coerce any `M : Budget a b` with `0 ≤ a` to `Budget 0 b` without changing `value`, `weight`,
`Pointwise`, or `Spherical`. -/
def Budget.toZero (M : Budget a b) (ha : 0 ≤ a) : Budget 0 b where
  value := M.value
  zero := M.zero
  pos := M.pos
  lower hx h := by simpa using M.mono₀ ha hx h
  upper := M.upper

@[simp] lemma Budget.toZero_value (M : Budget a b) (ha : 0 ≤ a) :
    (M.toZero ha).value = M.value := rfl

@[simp] lemma Budget.toZero_weight (M : Budget a b) (ha : 0 ≤ a) (d : ℕ) :
    (M.toZero ha).weight d = M.weight d := rfl

@[simp] lemma Budget.toZero_pointwise (M : Budget a b) (ha : 0 ≤ a)
    (μ ν : Measure (Space d)) :
    (M.toZero ha).Pointwise μ ν ↔ M.Pointwise μ ν := Iff.rfl

@[simp] lemma Budget.toZero_spherical (M : Budget a b) (ha : 0 ≤ a)
    (μ ν : Measure (Space d)) (D : ℝ) :
    (M.toZero ha).Spherical μ ν D ↔ M.Spherical μ ν D :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

lemma exists_weight_dyadic_le_one₀ (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 ≤ a) :
    ∃ i : ℕ, M.weight d (dyadic i) ≤ 1 := by
  have hloss : 0 < loss d := loss_pos d
  have hr_lt : ((2 : ℝ)⁻¹) ^ loss d < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) hloss
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (M.pos zero_lt_one) hr_lt
  refine ⟨i, ?_⟩
  have hinv_ge : (1 : ℝ) ≤ (dyadic i)⁻¹ :=
    (one_le_inv₀ (dyadic_pos i)).mpr (dyadic_le_one i)
  have hM_ge : M.value 1 ≤ M.value (dyadic i)⁻¹ :=
    M.mono₀ ha zero_lt_one hinv_ge
  have hpow : (dyadic i) ^ loss d = (((2 : ℝ)⁻¹) ^ loss d) ^ i := by
    unfold dyadic
    rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) i, ← Real.rpow_mul (by positivity),
      mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [Budget.weight, div_le_one (M.pos (inv_pos.mpr (dyadic_pos i))), hpow]
  exact hi.le.trans hM_ge

/-- First dyadic scale index `k` at which `M.weight d (2^(-k)) ≤ 1`, valid unconditionally for all
`0 ≤ a` and `d ≥ 1`. -/
def criticalIndex₀ (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 ≤ a) : ℕ :=
  Nat.find (exists_weight_dyadic_le_one₀ M d ha)

lemma weight_criticalIndex₀_le_one (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 ≤ a) :
    M.weight d (dyadic (criticalIndex₀ M d ha)) ≤ 1 :=
  Nat.find_spec (exists_weight_dyadic_le_one₀ M d ha)

lemma one_lt_weight_of_lt_criticalIndex₀ {M : Budget a b} {d : ℕ} [NeZero d] {ha : 0 ≤ a}
    {i : ℕ} (hi : i < criticalIndex₀ M d ha) :
    1 < M.weight d (dyadic i) :=
  not_le.mp (Nat.find_min (exists_weight_dyadic_le_one₀ M d ha) hi)

lemma criticalIndex₀_eq_criticalIndex (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 < a) :
    criticalIndex₀ M d ha.le = criticalIndex M d ha := by
  unfold criticalIndex₀ criticalIndex
  exact Nat.find_congr' (fun {_} => Iff.rfl)

lemma criticalIndex₀_toZero (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 ≤ a) :
    criticalIndex₀ (M.toZero ha) d le_rfl = criticalIndex₀ M d ha := by
  unfold criticalIndex₀
  exact Nat.find_congr' (fun {_} => Iff.rfl)

/-- Closed-form `1`-Wasserstein inverse modulus for an arbitrary nondecreasing upper-polynomial
Fourier budget `M : Budget a b` (`0 ≤ a`, `d ≥ 1`). -/
def firstModulus (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 ≤ a) : ℝ :=
  let k := criticalIndex₀ M d ha
  dyadic k + √(∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2)

lemma firstModulus_pos (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 ≤ a) :
    0 < firstModulus M d ha :=
  add_pos_of_pos_of_nonneg (dyadic_pos _) (Real.sqrt_nonneg _)

@[simp] lemma firstModulus_toZero (M : Budget a b) (d : ℕ) [NeZero d] (ha : 0 ≤ a) :
    firstModulus (M.toZero ha) d le_rfl = firstModulus M d ha := by
  simp [firstModulus, criticalIndex₀_toZero]

lemma sum_two_inv_pow_le (N : ℕ) : ∑ k ∈ range N, ((2 : ℝ)⁻¹) ^ k ≤ 2 := by
  have h_eq : ∀ m : ℕ, ∑ k ∈ range m, ((2 : ℝ)⁻¹) ^ k + 2 * ((2 : ℝ)⁻¹) ^ m = 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; linear_combination ih
  have hnn : 0 ≤ 2 * ((2 : ℝ)⁻¹) ^ N := by positivity
  linarith [h_eq N]

lemma sum_weight_dyadic_sq_le₀ (M : Budget 0 b) (d : ℕ) [NeZero d] (i N : ℕ) :
    ∑ j ∈ Finset.Icc i N, (M.weight d (dyadic j)) ^ 2 ≤ 2 * (M.weight d (dyadic i)) ^ 2 := by
  by_cases hiN : i ≤ N
  · have hterm : ∀ j ∈ Finset.Icc i N,
        (M.weight d (dyadic j)) ^ 2 ≤ ((2 : ℝ)⁻¹) ^ (j - i) * (M.weight d (dyadic i)) ^ 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hw := weight_dyadic_lower M d hj.1
      rw [zero_add] at hw
      have hsq := pow_le_pow_left₀ (M.weight_pos d (dyadic_pos j)).le hw 2
      rw [mul_pow] at hsq
      refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have h2exp : (1 : ℝ) ≤ 2 * loss d := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
        unfold FourierTransport.loss
        linarith
      have hdy_sq : ((dyadic (j - i)) ^ loss d) ^ 2 = (dyadic (j - i)) ^ (2 * loss d) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (dyadic_pos _).le]
        ring_nf
      rw [hdy_sq]
      exact Real.rpow_le_self_of_le_one (dyadic_pos _).le (dyadic_le_one _) h2exp
    refine (sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hbij : ∑ j ∈ Finset.Icc i N, ((2 : ℝ)⁻¹) ^ (j - i) =
        ∑ m ∈ range (N - i + 1), ((2 : ℝ)⁻¹) ^ m := by
      refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro m hm; rw [Finset.mem_range] at hm; refine ⟨i + m, ?_, by omega⟩
        rw [Finset.mem_Icc]; omega
      · intros; rfl
    rw [hbij]
    exact sum_two_inv_pow_le _
  · have hemp : Finset.Icc i N = ∅ := Finset.Icc_eq_empty hiN
    rw [hemp, Finset.sum_empty]
    positivity

lemma runningMax_admissible₀ (M : Budget 0 b) (d : ℕ) [NeZero d]
    {h : ℕ → ℝ} (h_nn : ∀ i, 0 ≤ h i) (h_unit : ∀ i, h i ≤ 1)
    (h_sq : ∀ N, ∑ i ∈ range (N + 1), (M.weight d (dyadic i) * h i) ^ 2 ≤ 1 / 2) :
    let g := fun j : ℕ => (range (j + 1)).sup' (range_succ_nonempty j) h
    Admissible M d dyadic g ∧ ∀ i, h i ≤ g i := by
  intro g
  have hg_ge : ∀ i, h i ≤ g i := fun i =>
    Finset.le_sup' h (Finset.mem_range.mpr (Nat.lt_succ_self i))
  refine ⟨⟨fun j => (h_nn j).trans (hg_ge j),
    fun i j hij => Finset.sup'_mono h (Finset.range_mono (Nat.add_le_add_right hij 1))
      (range_succ_nonempty i),
    fun j => Finset.sup'_le (range_succ_nonempty j) h (fun i _ => h_unit i), ?_⟩, hg_ge⟩
  intro N
  have hgj_sq : ∀ j, (g j) ^ 2 ≤ ∑ i ∈ range (j + 1), (h i) ^ 2 := by
    intro j
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' (range_succ_nonempty j) h
    change ((range (j + 1)).sup' (range_succ_nonempty j) h) ^ 2 ≤ _
    rw [heq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (h i)) hi₀
  calc
    ∑ j ∈ range (N + 1), (M.weight d (dyadic j) * g j) ^ 2
      = ∑ j ∈ range (N + 1), (M.weight d (dyadic j)) ^ 2 * (g j) ^ 2 :=
          sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j ∈ range (N + 1), (M.weight d (dyadic j)) ^ 2 * ∑ i ∈ range (j + 1), (h i) ^ 2 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgj_sq j) (sq_nonneg _)
    _ = ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1),
          (if i ≤ j then (M.weight d (dyadic j)) ^ 2 * (h i) ^ 2 else 0) := by
          refine sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hf : (range (N + 1)).filter (fun i => i ≤ j) = range (j + 1) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hf]
    _ = ∑ i ∈ range (N + 1), ∑ j ∈ Finset.Icc i N,
          (M.weight d (dyadic j)) ^ 2 * (h i) ^ 2 := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [← Finset.sum_filter]
          have hf : (range (N + 1)).filter (fun j => i ≤ j) = Finset.Icc i N := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          rw [hf]
    _ ≤ ∑ i ∈ range (N + 1), (2 * (M.weight d (dyadic i)) ^ 2) * (h i) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_weight_dyadic_sq_le₀ M d i N) (sq_nonneg _)
    _ = 2 * ∑ i ∈ range (N + 1), (M.weight d (dyadic i) * h i) ^ 2 := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left (h_sq N) (by positivity)
    _ = 1 := by norm_num

/-! ### Unconditional `1`-Wasserstein upper bound (`0 ≤ a ≤ b`, all `d ≥ 1`) -/

private def distDisk (d : ℕ) : C(Disk d × Disk d, ℝ) :=
  ⟨fun z => dist z.1 z.2, by fun_prop⟩

private def firstCone (d : ℕ) (K : ℝ) : MomentCone (Disk d) where
  admits F A := ∃ c : ℝ, 0 ≤ c ∧ F = c • distDisk d ∧ A = c * K
  zero := ⟨0, le_rfl, by simp, by simp⟩
  add := by
    rintro _ _ _ _ ⟨c₁, hc₁, rfl, rfl⟩ ⟨c₂, hc₂, rfl, rfl⟩
    exact ⟨c₁ + c₂, add_nonneg hc₁ hc₂, (add_smul c₁ c₂ _).symm, by ring⟩
  smul := by
    rintro _ _ c hc ⟨c₁, hc₁, rfl, rfl⟩
    exact ⟨c * c₁, mul_nonneg hc hc₁, smul_smul c c₁ _, by ring⟩

private lemma first_coupling_of_cut_bound {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Inside μ 1) (hν : Inside ν 1) {K : ℝ}
    (hcut : ∀ p : Probe d, (∫ x, cut p 1 x ∂μ) - (∫ x, cut p 1 x ∂ν) ≤ K) :
    ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
      γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2) γ ∧
      (∫ z, dist z.1 z.2 ∂γ) ≤ K := by
  obtain ⟨α, hα, rfl⟩ := restrict_disk hμ
  obtain ⟨β, hβ, rfl⟩ := restrict_disk hν
  have : IsProbabilityMeasure α := hα
  have : IsProbabilityMeasure β := hβ
  have hdual : (firstCone d K).Dual α β := by
    rintro F A ⟨c, hc, rfl, rfl⟩ u v huv
    rcases hc.eq_or_lt with rfl | hc_pos
    · rw [zero_mul]
      refine WeakSlicing.trivial_dual α β u v fun x y => ?_
      simpa using huv x y
    · let u' : C(Disk d, ℝ) := c⁻¹ • u
      let v' : C(Disk d, ℝ) := c⁻¹ • v
      let P : Potentials (Disk d) (power 1) :=
        ⟨u', v', fun x y => by
          change c⁻¹ * u x + c⁻¹ * v y ≤ dist x y ^ 1
          rw [pow_one, ← mul_add, inv_mul_le_iff₀ hc_pos]
          simpa [distDisk] using huv x y⟩
      obtain ⟨p, c₀, hp⟩ := MomentSlicing.extend (L := 1) zero_lt_one P
      have hcut_eq : ∀ z : Disk d, p.f z.val = cut p 1 z.val := by
        intro z
        have hz : ‖z.val‖ ≤ 2 * 1 := (mem_closedBall_zero_iff.mp z.property).trans (by norm_num)
        rw [cut, window_one zero_lt_one hz, one_mul]
      have hpc : Continuous (cut p 1) := (cut_patch p zero_lt_one).cont
      have hfu : ∀ z : Disk d, u' z ≤ cut p 1 z.val + c₀ := by
        intro z
        have h1 := (hp z).1
        simpa only [P, one_mul, one_smul, hcut_eq z] using h1
      have hfv : ∀ z : Disk d, v' z ≤ -(cut p 1 z.val + c₀) := by
        intro z
        have h2 := (hp z).2
        simpa only [P, one_mul, one_smul, hcut_eq z] using h2
      have hcd_int : Integrable (fun z : Disk d => cut p 1 z.val) α :=
        compact_int (f := fun z : Disk d => cut p 1 z.val) (hpc.comp continuous_subtype_val)
      have hcd_int_β : Integrable (fun z : Disk d => cut p 1 z.val) β :=
        compact_int (f := fun z : Disk d => cut p 1 z.val) (hpc.comp continuous_subtype_val)
      have hiu : (∫ z, u' z ∂α) ≤ (∫ z, cut p 1 z.val ∂α) + c₀ := by
        refine (integral_mono (compact_int u'.continuous)
          (hcd_int.add (integrable_const c₀)) hfu).trans_eq ?_
        change (∫ z, cut p 1 z.val + c₀ ∂α) = _
        rw [integral_add hcd_int (integrable_const c₀),
          integral_const, probReal_univ, one_smul]
      have hiv : (∫ z, v' z ∂β) ≤ -((∫ z, cut p 1 z.val ∂β) + c₀) := by
        refine (integral_mono (compact_int v'.continuous)
          ((hcd_int_β.add (integrable_const c₀)).neg) hfv).trans_eq ?_
        change (∫ z, -(cut p 1 z.val + c₀) ∂β) = _
        rw [integral_neg,
          integral_add hcd_int_β (integrable_const c₀),
          integral_const, probReal_univ, one_smul]
      have hmap_α : (∫ x, cut p 1 x ∂realize α) = ∫ z, cut p 1 z.val ∂α :=
        integral_map continuous_subtype_val.measurable.aemeasurable hpc.aestronglyMeasurable
      have hmap_β : (∫ x, cut p 1 x ∂realize β) = ∫ z, cut p 1 z.val ∂β :=
        integral_map continuous_subtype_val.measurable.aemeasurable hpc.aestronglyMeasurable
      have hsum' : (∫ z, u' z ∂α) + (∫ z, v' z ∂β) ≤ K := by
        linarith [hiu, hiv, hcut p, hmap_α, hmap_β]
      have hu_eq : (∫ z, u' z ∂α) = c⁻¹ * ∫ z, u z ∂α := integral_const_mul c⁻¹ u
      have hv_eq : (∫ z, v' z ∂β) = c⁻¹ * ∫ z, v z ∂β := integral_const_mul c⁻¹ v
      rw [hu_eq, hv_eq, ← mul_add, inv_mul_le_iff₀ hc_pos] at hsum'
      linarith
  obtain ⟨γ₀, hγ₀, hl₀, hr₀, hplan⟩ :=
    (firstCone d K).plan α β ⟨0, by simp⟩ hdual
  have : IsProbabilityMeasure γ₀ := hγ₀
  let emb : Disk d × Disk d → Space d × Space d := fun z => (z.1.val, z.2.val)
  have hemb : Continuous emb := by unfold emb; fun_prop
  let γ := γ₀.map emb
  have hγ : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hemb.measurable.aemeasurable).mpr inferInstance
  have hl : γ.fst = realize α := by
    rw [ ← hl₀, realize, Measure.fst, Measure.fst,
      Measure.map_map measurable_fst hemb.measurable,
      Measure.map_map continuous_subtype_val.measurable measurable_fst]
    rfl
  have hr : γ.snd = realize β := by
    rw [ ← hr₀, realize, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd hemb.measurable,
      Measure.map_map continuous_subtype_val.measurable measurable_snd]
    rfl
  have hint : Integrable (fun z : Space d × Space d => dist z.1 z.2) γ := by
    rw [integrable_map_measure continuous_dist.aestronglyMeasurable hemb.measurable.aemeasurable]
    exact compact_int (continuous_dist.comp hemb)
  have hint_eq : (∫ z, dist z.1 z.2 ∂γ) = ∫ z, (distDisk d) z ∂γ₀ := by
    rw [integral_map hemb.measurable.aemeasurable continuous_dist.aestronglyMeasurable]
    rfl
  have hbound : (∫ z, (distDisk d) z ∂γ₀) ≤ K :=
    hplan (distDisk d) K ⟨1, zero_le_one, (one_smul _ _).symm, (one_mul K).symm⟩
  exact ⟨γ, hγ, hl, hr, hint, hint_eq.trans_le hbound⟩

private lemma dyadic_shell_cover {s r : ℝ} (hs : 0 < s) :
    ∀ k : ℕ, s ≤ r → r < s * (2 : ℝ) ^ k →
      ∃ i < k, s * (2 : ℝ) ^ i ≤ r ∧ r < s * (2 : ℝ) ^ (i + 1)
  | 0, hsr, hrlt => by simp at hrlt; linarith
  | k + 1, hsr, hrlt => by
    rcases lt_or_ge r (s * (2 : ℝ) ^ k) with hlt | hge
    · obtain ⟨i, hik, h1, h2⟩ := dyadic_shell_cover hs k hsr hlt
      exact ⟨i, Nat.lt_succ_of_lt hik, h1, h2⟩
    · exact ⟨k, Nat.lt_succ_self k, hge, hrlt⟩

private lemma weight_inv_sq_eq (M : Budget a b) (d : ℕ) (i : ℕ) :
    ((2 : ℝ) ^ i) ^ d * M.value (dyadic i)⁻¹ ^ 2 = (1 / M.weight d (dyadic i)) ^ 2 := by
  have hd_eq : ((dyadic i) ^ loss d) ^ 2 = ((2 : ℝ)⁻¹ ^ i) ^ d := by
    unfold dyadic FourierTransport.loss
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    have hexp : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hcancel : ((2 : ℝ) ^ i) ^ d * ((2 : ℝ)⁻¹ ^ i) ^ d = 1 := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have hw_ne : M.weight d (dyadic i) ≠ 0 := (M.weight_pos d (dyadic_pos i)).ne'
  have hM_ne : M.value (dyadic i)⁻¹ ≠ 0 := (M.pos (inv_pos.mpr (dyadic_pos i))).ne'
  rw [Budget.weight, one_div_div, div_pow, hd_eq]
  apply eq_div_of_mul_eq
  · intro h0
    have : ((2 : ℝ)⁻¹ ^ i) ^ d > 0 := by positivity
    linarith
  calc
    ((2 : ℝ) ^ i) ^ d * M.value (dyadic i)⁻¹ ^ 2 * ((2 : ℝ)⁻¹ ^ i) ^ d
      = M.value (dyadic i)⁻¹ ^ 2 * (((2 : ℝ) ^ i) ^ d * ((2 : ℝ)⁻¹ ^ i) ^ d) := by ring
    _ = M.value (dyadic i)⁻¹ ^ 2 := by rw [hcancel, mul_one]

/-- Unconditional `1`-Wasserstein upper bound for all `M : Budget 0 b` (`0 ≤ b`, `d ≥ 1`). -/
theorem first_transport_upper_zero (d : ℕ) [NeZero d] {b : ℝ} (hb : 0 ≤ b) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (M : Budget 0 b)
      (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
      ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
        γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2) γ ∧
        (∫ z, dist z.1 z.2 ∂γ) ≤ C₁ * firstModulus M d le_rfl := by
  obtain ⟨B, hB, hK⟩ := decay_bound (𝓕 (kernel (bell d))) b
  have huv_pos : 0 < unitVolume (Space d) := unitVolume_pos (Space d)
  let C_U := (49 + 16 * (d : ℝ)) * (8 : ℝ) ^ d * unitVolume (Space d)
  let C_B := ((2 * π) ^ b) ^ 2 * unitVolume (Space d)
  let C_C := (2 : ℝ) ^ d * ((4 * π) ^ b) ^ 2 * unitVolume (Space d)
  let C_A := (1 / 4 : ℝ) * (2 : ℝ) ^ d * ((4 * π) ^ b) ^ 2 *
    ((2 : ℝ) ^ (b + loss d)) ^ 2 * (∫ η : Space d, decay 0 η)
  let C_spec := √(C_U * B * max C_A (C_B + C_C))
  let C₁ := max 2 (8 + C_spec)
  have h1_C₁ : 1 ≤ C₁ := by unfold C₁; norm_num
  refine ⟨C₁, h1_C₁, fun M μ ν _ _ hμ hν hS => ?_⟩
  let k := criticalIndex₀ M d le_rfl
  by_cases hk0 : k = 0
  · refine ⟨μ.prod ν, inferInstance, Measure.fst_prod, Measure.snd_prod,
      integrable_cost_of_inside hμ hν Measure.fst_prod Measure.snd_prod
        (fun _ _ h => h) rfl, ?_⟩
    have hle2 : (∫ z, dist z.1 z.2 ∂(μ.prod ν)) ≤ 2 := by
      refine (integral_mono_ae
        (integrable_cost_of_inside hμ hν Measure.fst_prod Measure.snd_prod (fun _ _ h => h) rfl)
        (integrable_const 2) (ae_dist_le_two hμ hν Measure.fst_prod Measure.snd_prod)).trans_eq ?_
      simp
    have hmod_ge1 : 1 ≤ firstModulus M d le_rfl := by
      unfold firstModulus
      change 1 ≤ dyadic k + √(∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2)
      rw [hk0, dyadic_zero]
      linarith [Real.sqrt_nonneg (∑ i ∈ range 0, (dyadic i / M.weight d (dyadic i)) ^ 2)]
    have h2_le_C₁ : (2 : ℝ) ≤ C₁ := le_max_left 2 _
    nlinarith
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    let S_sq := ∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2
    apply first_coupling_of_cut_bound hμ hν
    intro p
    let s := (1 / 2 : ℝ) * dyadic k
    have hs_pos : 0 < s := by unfold s; exact mul_pos (by norm_num) (dyadic_pos k)
    have hs_le_quarter : s ≤ 1 / 4 := by
      have hdk : dyadic k ≤ dyadic 1 := dyadic_anti hk_pos
      unfold s dyadic at hdk ⊢
      norm_num at hdk ⊢
      linarith
    have h1_le_sinv : 1 ≤ s⁻¹ := by
      rw [one_le_inv₀ hs_pos]
      linarith
    let g := cut p 1
    have hg_cont : Continuous g := (cut_patch p zero_lt_one).cont
    have hg_size : ∀ x, |g x| ≤ 3 := fun x => by simpa [g] using cut_size p zero_lt_one x
    have hg_lip : ∀ x y, |g x - g y| ≤ 4 * dist x y := cut_lip p zero_lt_one
    have hg_zero : ∀ x, 3 < ‖x‖ → g x = 0 := fun x hx =>
      cut_zero p zero_lt_one x (by linarith : 3 * 1 < ‖x‖)
    let G : Space d → ℝ := fun y => s⁻¹ * g (s • y)
    have hG_cont : Continuous G := by unfold G; fun_prop
    have hG_lip : ∀ y₁ y₂, |G y₁ - G y₂| ≤ 4 * dist y₁ y₂ := by
      intro y₁ y₂
      unfold G
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      refine (mul_le_mul_of_nonneg_left (hg_lip _ _) (inv_nonneg.mpr hs_pos.le)).trans_eq ?_
      rw [dist_smul₀, Real.norm_of_nonneg hs_pos.le]
      field_simp
    have hG_van : vanishes G (3 * s⁻¹) := by
      intro y hy
      unfold G
      have hsy : 3 < ‖s • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        have := mul_lt_mul_of_pos_left hy hs_pos
        rwa [mul_left_comm, mul_inv_cancel₀ hs_pos.ne', mul_one] at this
      rw [hg_zero _ hsy, mul_zero]
    have hG_size : ∀ y, |G y| ≤ 3 * s⁻¹ := by
      intro y
      unfold G
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_size _) (inv_nonneg.mpr hs_pos.le)
    let G₁ := smooth (bell d) G
    let G₂ := smooth (bell d) G₁
    have hbell_rOut : (bell d).rOut = 1 := rfl
    have hG₁_diff : ContDiff ℝ ∞ G₁ := smooth_diff (bell d) hG_cont
    have hG₁_lip : ∀ y₁ y₂, |G₁ y₁ - G₁ y₂| ≤ 4 * dist y₁ y₂ :=
      smooth_lip (bell d) hG_cont hG_lip
    have hG₁_close : ∀ y, |G₁ y - G y| ≤ 4 := fun y => by
      simpa [G₁, hbell_rOut] using smooth_close (bell d) hG_cont (by norm_num) hG_lip y
    have hG₂_close : ∀ y, |G₂ y - G₁ y| ≤ 4 := fun y => by
      simpa [G₂, hbell_rOut] using
        smooth_close (bell d) hG₁_diff.continuous (by norm_num) hG₁_lip y
    have hG₁_van : vanishes G₁ (4 * s⁻¹) := by
      intro y hy
      have hv := smooth_support (bell d) hG_van y
      rw [hbell_rOut] at hv
      exact hv (by linarith)
    have hG₁_supp : HasCompactSupport G₁ := supp hG₁_van
    have hG₁_size : ∀ y, |G₁ y| ≤ 7 * s⁻¹ := by
      intro y
      have h1 := hG₁_close y
      have h2 := hG_size y
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    -- Physical smoothing error `≤ 8 * dyadic k`
    let g₂ : Space d → ℝ := fun x => s * G₂ (s⁻¹ • x)
    have hG₂_cont : Continuous G₂ := (smooth_diff (bell d) hG₁_diff.continuous).continuous
    have hG₂_van : vanishes G₂ (5 * s⁻¹) := by
      intro y hy
      have hv := smooth_support (bell d) hG₁_van y
      rw [hbell_rOut] at hv
      exact hv (by linarith)
    have hg₂_int : ∀ ρ : Measure (Space d), [IsProbabilityMeasure ρ] → Integrable g₂ ρ := by
      intro ρ _
      have hc : Continuous g₂ := by unfold g₂; fun_prop
      have hv : vanishes g₂ 5 := by
        intro x hx
        unfold g₂
        have hx' : 5 * s⁻¹ < ‖s⁻¹ • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_comm s⁻¹]
          exact mul_lt_mul_of_pos_right hx (inv_pos.mpr hs_pos)
        rw [hG₂_van _ hx', mul_zero]
      exact hc.integrable_of_hasCompactSupport (supp hv)
    have hg_int : ∀ ρ : Measure (Space d), [IsProbabilityMeasure ρ] → Integrable g ρ :=
      fun ρ _ => (cut_patch p zero_lt_one).int ρ
    have hg₂_close : ∀ x, |g₂ x - g x| ≤ 4 * dyadic k := by
      intro x
      have hy1 := hG₁_close (s⁻¹ • x)
      have hy2 := hG₂_close (s⁻¹ • x)
      have htri : |G₂ (s⁻¹ • x) - G (s⁻¹ • x)| ≤ 8 := by
        rw [abs_le] at hy1 hy2 ⊢; constructor <;> linarith
      have heq : g₂ x - g x = s * (G₂ (s⁻¹ • x) - G (s⁻¹ • x)) := by
        unfold g₂ G
        rw [smul_inv_smul₀ hs_pos.ne', mul_sub, ← mul_assoc s s⁻¹,
          mul_inv_cancel₀ hs_pos.ne', one_mul]
      calc
        |g₂ x - g x| = s * |G₂ (s⁻¹ • x) - G (s⁻¹ • x)| := by
          rw [heq, abs_mul, abs_of_pos hs_pos]
        _ ≤ s * 8 := mul_le_mul_of_nonneg_left htri hs_pos.le
        _ = 4 * dyadic k := by unfold s; ring
    have happrox_μ : |(∫ x, g₂ x ∂μ) - (∫ x, g x ∂μ)| ≤ 4 * dyadic k := by
      rw [← integral_sub (hg₂_int μ) (hg_int μ)]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono ((hg₂_int μ).sub (hg_int μ)).abs
        (integrable_const (4 * dyadic k)) hg₂_close).trans_eq ?_
      simp
    have happrox_ν : |(∫ x, g₂ x ∂ν) - (∫ x, g x ∂ν)| ≤ 4 * dyadic k := by
      rw [← integral_sub (hg₂_int ν) (hg_int ν)]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono ((hg₂_int ν).sub (hg_int ν)).abs
        (integrable_const (4 * dyadic k)) hg₂_close).trans_eq ?_
      simp
    -- Spectral pairing for `G₂ = smooth (bell d) G₁` on `μ_s, ν_s`
    let μ_s := μ.map (s⁻¹ • ·)
    let ν_s := ν.map (s⁻¹ • ·)
    have : IsProbabilityMeasure μ_s :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have : IsProbabilityMeasure ν_s :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hmap_g₂ : ∀ ρ : Measure (Space d), [IsProbabilityMeasure ρ] →
        (∫ x, g₂ x ∂ρ) = s * ∫ y, G₂ y ∂(ρ.map (s⁻¹ • ·)) := by
      intro ρ _
      unfold g₂
      rw [integral_const_mul,
        integral_map (by fun_prop) hG₂_cont.aestronglyMeasurable]
    let F := CramerWold.pack hG₁_supp hG₁_diff
    let U : Space d → ℝ := fun η => √(s ^ 2 + freq η ^ 2) * ‖𝓕 F η‖
    let V : Space d → ℝ :=
      fun η => ‖𝓕 (kernel (bell d)) η‖ * FourierTransport.residual μ_s ν_s η / √(s ^ 2 + freq η ^ 2)
    have hU_nn : ∀ η, 0 ≤ U η := fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hV_nn : ∀ η, 0 ≤ V η := fun _ =>
      div_nonneg (mul_nonneg (norm_nonneg _) (by unfold FourierTransport.residual error; positivity))
        (Real.sqrt_nonneg _)
    have hU_sq_eq : ∀ η, U η ^ 2 = s ^ 2 * ‖𝓕 F η‖ ^ 2 + energy F η ^ 2 := by
      intro η
      unfold U energy
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hiU : Integrable (fun η => U η ^ 2) := by
      rw [show (fun η => U η ^ 2) = fun η => s ^ 2 * ‖𝓕 F η‖ ^ 2 + energy F η ^ 2
        from funext hU_sq_eq]
      exact ((square_int (𝓕 F)).const_mul (s ^ 2)).add (energy_int F)
    have hU_int_bound : (∫ η, U η ^ 2) ≤ C_U * (s⁻¹) ^ d := by
      have h1 : (∫ η, U η ^ 2) = s ^ 2 * (∫ y, ‖F y‖ ^ 2) + ∫ η, energy F η ^ 2 := by
        rw [show (fun η => U η ^ 2) = fun η => s ^ 2 * ‖𝓕 F η‖ ^ 2 + energy F η ^ 2
          from funext hU_sq_eq,
          integral_add ((square_int (𝓕 F)).const_mul (s ^ 2)) (energy_int F),
          integral_const_mul, SchwartzMap.integral_norm_sq_fourier]
      have hF_sq : (∫ y, ‖F y‖ ^ 2) ≤
          (7 * s⁻¹) ^ 2 * ((2 * (4 * s⁻¹)) ^ d * unitVolume (Space d)) := by
        refine compact_sq F (by positivity : 0 < 4 * s⁻¹) (fun y => ?_) (fun y hy => ?_)
        · simpa [F, Complex.norm_real, Real.norm_eq_abs] using hG₁_size y
        · simp [F, hG₁_van y hy]
      have hF_en : (∫ η, energy F η ^ 2) ≤
          (d : ℝ) * (4 ^ 2 * ((2 * (4 * s⁻¹)) ^ d * unitVolume (Space d))) := by
        refine energy_estimate F (by norm_num : (0 : ℝ) ≤ 4) (fun y₁ y₂ => ?_)
          (fun y hy => ?_) (by positivity : 0 < 4 * s⁻¹)
        · simpa [F, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hG₁_lip y₁ y₂
        · simp [F, hG₁_van y hy]
      rw [h1]
      refine (add_le_add (mul_le_mul_of_nonneg_left hF_sq (sq_nonneg s)) hF_en).trans_eq ?_
      unfold C_U
      have h8 : (2 * (4 * s⁻¹)) ^ d = (8 : ℝ) ^ d * (s⁻¹) ^ d := by
        rw [← mul_assoc, show (2 : ℝ) * 4 = 8 by norm_num, mul_pow]
      rw [h8]
      field_simp
      ring
    have hV_sq_le_decay : ∀ η, V η ^ 2 ≤
        B * ((decay b η / (s ^ 2 + freq η ^ 2)) * FourierTransport.residual μ_s ν_s η ^ 2) := by
      intro η
      have hden_pos : 0 < s ^ 2 + freq η ^ 2 := by positivity
      unfold V
      rw [div_pow, Real.sq_sqrt hden_pos.le, mul_pow]
      have hk_le := hK η
      calc
        ‖𝓕 (kernel (bell d)) η‖ ^ 2 * FourierTransport.residual μ_s ν_s η ^ 2 / (s ^ 2 + freq η ^ 2)
          ≤ (B * decay b η) * FourierTransport.residual μ_s ν_s η ^ 2 / (s ^ 2 + freq η ^ 2) := by
            gcongr
        _ = B * ((decay b η / (s ^ 2 + freq η ^ 2)) * FourierTransport.residual μ_s ν_s η ^ 2) := by ring
    have hden_cont : Continuous (fun η : Space d => s ^ 2 + freq η ^ 2) := by
      unfold freq; fun_prop
    have hrad_int : Integrable
        (fun η => (decay b η / (s ^ 2 + freq η ^ 2)) * FourierTransport.residual μ_s ν_s η ^ 2) := by
      have hmeas : AEStronglyMeasurable
          (fun η => (decay b η / (s ^ 2 + freq η ^ 2)) * FourierTransport.residual μ_s ν_s η ^ 2)
          volume :=
        (((decay_cont b).div hden_cont (fun _ => by positivity)).mul
          ((FourierTransport.residual_cont μ_s ν_s).pow 2)).aestronglyMeasurable
      refine ((decay_int hb).mul_const (4 / s ^ 2)).mono' hmeas (ae_of_all _ fun η => ?_)
      have hnn : 0 ≤ (decay b η / (s ^ 2 + freq η ^ 2)) * FourierTransport.residual μ_s ν_s η ^ 2 :=
        mul_nonneg (div_nonneg (decay_nn b η) (by positivity)) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hres_le : FourierTransport.residual μ_s ν_s η ^ 2 ≤ 4 := by
        have h2 : FourierTransport.residual μ_s ν_s η ≤ 2 := error_le ..
        have h0 : 0 ≤ FourierTransport.residual μ_s ν_s η := by
          unfold FourierTransport.residual error; positivity
        exact (pow_le_pow_left₀ h0 h2 2).trans_eq (by norm_num)
      have hden_ge : s ^ 2 ≤ s ^ 2 + freq η ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      calc
        (decay b η / (s ^ 2 + freq η ^ 2)) * FourierTransport.residual μ_s ν_s η ^ 2
          ≤ (decay b η / s ^ 2) * 4 :=
            mul_le_mul (div_le_div_of_nonneg_left (decay_nn b η) (sq_pos_of_pos hs_pos) hden_ge)
              hres_le (sq_nonneg _) (div_nonneg (decay_nn b η) (sq_nonneg s))
        _ = decay b η * (4 / s ^ 2) := by ring
    have hiV : Integrable (fun η => V η ^ 2) := by
      have hV_meas : AEStronglyMeasurable (fun η => V η ^ 2) volume :=
        ((((𝓕 (kernel (bell d))).continuous.norm.mul (FourierTransport.residual_cont μ_s ν_s)).div
          (continuous_sqrt.comp hden_cont)
          (fun _ => (Real.sqrt_pos.mpr (by positivity)).ne')).pow 2).aestronglyMeasurable
      exact (hrad_int.const_mul B).mono' hV_meas (ae_of_all _ fun η => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hV_sq_le_decay η)
    -- Spherical average + shell decomposition for `∫ V^2`
    let W_rad : Space d → ℝ :=
      fun η => (decay b η / (s ^ 2 + freq η ^ 2)) * M.value (2 * π * s⁻¹ * ‖η‖) ^ 2
    let maj : Space d → ℝ := fun η =>
      (ball (0 : Space d) s).indicator (fun _ => ((2 * π) ^ b * M.value 1 / s) ^ 2) η +
      (∑ i ∈ range k,
        (ball (0 : Space d) (s * (2 : ℝ) ^ (i + 1))).indicator
          (fun _ => ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2) η) +
      ((4 * π) ^ b * M.value (dyadic k)⁻¹) ^ 2 * decay 0 η
    have hmaj_int : Integrable maj := by
      refine (((integrableOn_const measure_ball_lt_top.ne).integrable_indicator
        measurableSet_ball).add ?_).add ((decay_int le_rfl).const_mul _)
      exact integrable_finsetSum _ fun i _ =>
        (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    have hW_le_maj : ∀ η : Space d, W_rad η ≤ maj η := by
      intro η
      have h1_nn : 0 ≤ (ball (0 : Space d) s).indicator
          (fun _ => ((2 * π) ^ b * M.value 1 / s) ^ 2) η :=
        indicator_nonneg (fun _ _ => sq_nonneg _) η
      have h2_nn : 0 ≤ ∑ i ∈ range k,
          (ball (0 : Space d) (s * (2 : ℝ) ^ (i + 1))).indicator
            (fun _ => ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2) η :=
        sum_nonneg fun i _ => indicator_nonneg (fun _ _ => sq_nonneg _) η
      have h3_nn : 0 ≤ ((4 * π) ^ b * M.value (dyadic k)⁻¹) ^ 2 * decay 0 η :=
        mul_nonneg (sq_nonneg _) (decay_nn 0 η)
      have hdec_le1 : decay b η ≤ 1 := by
        unfold decay
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (le_add_of_nonneg_right (norm_nonneg η)) (neg_nonpos.mpr (by positivity))
      rcases lt_or_ge ‖η‖ s with hlt_s | hge_s
      · -- Region B: `‖η‖ < s`
        have hmem : η ∈ ball (0 : Space d) s := by simpa using hlt_s
        have hM_le : M.value (2 * π * s⁻¹ * ‖η‖) ≤ (2 * π) ^ b * M.value 1 := by
          rcases (norm_nonneg η).eq_or_lt with h0 | hpos
          · rw [← h0, mul_zero, M.zero]
            exact mul_nonneg (by positivity) (M.pos zero_lt_one).le
          · have harg_le : 2 * π * s⁻¹ * ‖η‖ ≤ 1 * (2 * π) := by
              have h1 : s⁻¹ * ‖η‖ ≤ 1 := (inv_mul_le_one₀ hs_pos).mpr hlt_s.le
              calc
                2 * π * s⁻¹ * ‖η‖ = (2 * π) * (s⁻¹ * ‖η‖) := by ring
                _ ≤ (2 * π) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = 1 * (2 * π) := by ring
            refine ((M.mono₀ le_rfl (by positivity) harg_le).trans
              (M.grow zero_lt_one (by have := Real.two_le_pi; linarith only [this] : (1 : ℝ) ≤ 2 * π))).trans_eq ?_
            ring
        have hW_B : W_rad η ≤ ((2 * π) ^ b * M.value 1 / s) ^ 2 := by
          unfold W_rad
          have hden : s ^ 2 ≤ s ^ 2 + freq η ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
          have hfrac : decay b η / (s ^ 2 + freq η ^ 2) ≤ 1 / s ^ 2 :=
            (div_le_div_of_nonneg_left (decay_nn b η) (sq_pos_of_pos hs_pos) hden).trans
              (div_le_div_of_nonneg_right hdec_le1 (sq_nonneg s))
          have hM_nn : 0 ≤ M.value (2 * π * s⁻¹ * ‖η‖) := by
            rcases (norm_nonneg η).eq_or_lt with h0 | hpos
            · simp [← h0, M.zero]
            · exact (M.pos (by positivity)).le
          refine (mul_le_mul hfrac (pow_le_pow_left₀ hM_nn hM_le 2)
            (sq_nonneg _) (by positivity)).trans_eq ?_
          rw [div_pow]; ring
        unfold maj
        rw [indicator_of_mem hmem]
        linarith only [hW_B, h2_nn, h3_nn]
      · have hs_top : s * (2 : ℝ) ^ k = 1 / 2 := by
          unfold s dyadic
          rw [mul_assoc, ← mul_pow]; norm_num
        rcases lt_or_ge ‖η‖ (1 / 2) with hlt_half | hge_half
        · -- Region C: `s ≤ ‖η‖ < 1 / 2`, covered by some shell `i < k`
          rw [← hs_top] at hlt_half
          obtain ⟨i, hik, hi_low, hi_up⟩ := dyadic_shell_cover hs_pos k hge_s hlt_half
          have hmem_i : η ∈ ball (0 : Space d) (s * (2 : ℝ) ^ (i + 1)) := by simpa using hi_up
          have hη_pos : 0 < ‖η‖ := hs_pos.trans_le hge_s
          have hM_le : M.value (2 * π * s⁻¹ * ‖η‖) ≤ (4 * π) ^ b * M.value (dyadic i)⁻¹ := by
            have harg_le : 2 * π * s⁻¹ * ‖η‖ ≤ (dyadic i)⁻¹ * (4 * π) := by
              have h1 : s⁻¹ * ‖η‖ ≤ (2 : ℝ) ^ (i + 1) :=
                (inv_mul_le_iff₀ hs_pos).mpr hi_up.le
              have h2 : (2 : ℝ) ^ (i + 1) = (dyadic i)⁻¹ * 2 := by
                unfold dyadic; rw [inv_pow, inv_inv, pow_succ]
              calc
                2 * π * s⁻¹ * ‖η‖ = (2 * π) * (s⁻¹ * ‖η‖) := by ring
                _ ≤ (2 * π) * ((2 : ℝ) ^ (i + 1)) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = (dyadic i)⁻¹ * (4 * π) := by rw [h2]; ring
            refine ((M.mono₀ le_rfl (by positivity) harg_le).trans
              (M.grow (inv_pos.mpr (dyadic_pos i))
                (by have := Real.two_le_pi; linarith only [this] : (1 : ℝ) ≤ 4 * π))).trans_eq ?_
            ring
          have hden_ge : (s * (2 : ℝ) ^ i) ^ 2 ≤ s ^ 2 + freq η ^ 2 := by
            have hfreq_ge : s * (2 : ℝ) ^ i ≤ freq η := by
              unfold freq
              have h2pi : (1 : ℝ) ≤ 2 * π := by have := Real.two_le_pi; linarith only [this]
              calc
                s * (2 : ℝ) ^ i = 1 * (s * (2 : ℝ) ^ i) := (one_mul _).symm
                _ ≤ (2 * π) * ‖η‖ := mul_le_mul h2pi hi_low (by positivity) (by positivity)
                _ = 2 * π * ‖η‖ := by ring
            have hsq : (s * (2 : ℝ) ^ i) ^ 2 ≤ freq η ^ 2 :=
              pow_le_pow_left₀ (by positivity) hfreq_ge 2
            have hsnn := sq_nonneg s
            linarith only [hsq, hsnn]
          have hW_i : W_rad η ≤
              ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2 := by
            unfold W_rad
            have hfrac : decay b η / (s ^ 2 + freq η ^ 2) ≤ 1 / (s * (2 : ℝ) ^ i) ^ 2 :=
              (div_le_div_of_nonneg_left (decay_nn b η) (by positivity) hden_ge).trans
                (div_le_div_of_nonneg_right hdec_le1 (sq_nonneg _))
            refine (mul_le_mul hfrac
              (pow_le_pow_left₀ (M.pos (by positivity)).le hM_le 2)
              (sq_nonneg _) (by positivity)).trans_eq ?_
            rw [div_pow]; ring
          have hsingle : ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2 ≤
              ∑ j ∈ range k,
                (ball (0 : Space d) (s * (2 : ℝ) ^ (j + 1))).indicator
                  (fun _ => ((4 * π) ^ b * M.value (dyadic j)⁻¹ / (s * (2 : ℝ) ^ j)) ^ 2) η := by
            refine le_trans ?_ (Finset.single_le_sum
              (f := fun j => (ball (0 : Space d) (s * (2 : ℝ) ^ (j + 1))).indicator
                (fun _ => ((4 * π) ^ b * M.value (dyadic j)⁻¹ / (s * (2 : ℝ) ^ j)) ^ 2) η)
              (fun j _ => indicator_nonneg (fun _ _ => sq_nonneg _) η)
              (Finset.mem_range.mpr hik))
            rw [indicator_of_mem hmem_i]
          unfold maj
          linarith only [hW_i, hsingle, h1_nn, h3_nn]
        · -- Region A: `1 / 2 ≤ ‖η‖`
          have hη_pos : 0 < ‖η‖ := by linarith only [hge_half]
          have hden_ge1 : 1 ≤ s ^ 2 + freq η ^ 2 := by
            have hfreq_ge : 1 ≤ freq η := by
              unfold freq
              have h2pi : (2 : ℝ) ≤ π := Real.two_le_pi
              calc
                (1 : ℝ) ≤ 2 * 2 * (1 / 2) := by norm_num
                _ ≤ 2 * π * ‖η‖ := by gcongr
            have hfq2 : 1 ≤ freq η ^ 2 := by
              simpa using pow_le_pow_left₀ zero_le_one hfreq_ge 2
            have hsnn := sq_nonneg s
            linarith only [hfq2, hsnn]
          have hM_le : M.value (2 * π * s⁻¹ * ‖η‖) ≤
              M.value (dyadic k)⁻¹ * (2 : ℝ) ^ b * ((2 * π) ^ b * (1 + ‖η‖) ^ b) := by
            have hsinv : s⁻¹ = 2 * (dyadic k)⁻¹ := by
              unfold s; rw [mul_inv_rev, inv_div, div_one]; ring
            have harg_le : 2 * π * s⁻¹ * ‖η‖ ≤ (dyadic k)⁻¹ * (2 * (2 * π * (1 + ‖η‖))) := by
              rw [hsinv]
              have hle_inner : 4 * π * ‖η‖ ≤ 2 * (2 * π * (1 + ‖η‖)) := by
                have hpi := Real.pi_pos
                linarith only [hpi]
              calc
                2 * π * (2 * (dyadic k)⁻¹) * ‖η‖ = (dyadic k)⁻¹ * (4 * π * ‖η‖) := by ring
                _ ≤ (dyadic k)⁻¹ * (2 * (2 * π * (1 + ‖η‖))) :=
                    mul_le_mul_of_nonneg_left hle_inner (inv_nonneg.mpr (dyadic_pos k).le)
            have h1_le : (1 : ℝ) ≤ 2 * (2 * π * (1 + ‖η‖)) := by
              have h2pi : (2 : ℝ) ≤ π := Real.two_le_pi
              have hnn : (0 : ℝ) ≤ ‖η‖ := norm_nonneg η
              calc
                (1 : ℝ) ≤ 2 * (2 * 2 * (1 + 0)) := by norm_num
                _ ≤ 2 * (2 * π * (1 + ‖η‖)) := by gcongr
            refine ((M.mono₀ le_rfl (by positivity) harg_le).trans
              (M.grow (inv_pos.mpr (dyadic_pos k)) h1_le)).trans_eq ?_
            rw [Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
            ring
          have hW_A : W_rad η ≤ ((4 * π) ^ b * M.value (dyadic k)⁻¹) ^ 2 * decay 0 η := by
            unfold W_rad
            have hfrac : decay b η / (s ^ 2 + freq η ^ 2) ≤ decay b η :=
              div_le_self (decay_nn b η) hden_ge1
            have hsq := pow_le_pow_left₀ (M.pos (by positivity)).le hM_le 2
            calc
              (decay b η / (s ^ 2 + freq η ^ 2)) * M.value (2 * π * s⁻¹ * ‖η‖) ^ 2
                ≤ decay b η *
                    (M.value (dyadic k)⁻¹ * (2 : ℝ) ^ b * ((2 * π) ^ b * (1 + ‖η‖) ^ b)) ^ 2 :=
                  mul_le_mul hfrac hsq (sq_nonneg _) (decay_nn b η)
              _ = (M.value (dyadic k)⁻¹ * (2 : ℝ) ^ b) ^ 2 *
                    (decay b η * ((2 * π) ^ b * (1 + ‖η‖) ^ b) ^ 2) := by ring
              _ = (M.value (dyadic k)⁻¹ * (2 : ℝ) ^ b) ^ 2 * (((2 * π) ^ b) ^ 2 * decay 0 η) := by
                  rw [decay_exact b η]
              _ = ((4 * π) ^ b * M.value (dyadic k)⁻¹) ^ 2 * decay 0 η := by
                  have h4pi : (4 * π) ^ b = (2 : ℝ) ^ b * (2 * π) ^ b := by
                    rw [show (4 : ℝ) * π = 2 * (2 * π) by ring,
                      Real.mul_rpow (by norm_num) (by positivity)]
                  rw [h4pi]; ring
          unfold maj
          linarith only [hW_A, h1_nn, h2_nn]
    -- Bound `∫ V^2 ≤ B * ∫ maj` via spherical Fubini
    have hV_int_le : (∫ η, V η ^ 2) ≤ B * ∫ η, maj η := by
      refine (integral_mono hiV (hrad_int.const_mul B) hV_sq_le_decay).trans ?_
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hB.le
      let Φ : Orth d → Space d → ℝ :=
        fun rot η => (decay b η / (s ^ 2 + freq η ^ 2)) *
          FourierTransport.residual μ_s ν_s (turn rot η) ^ 2
      have hΦ_int : Integrable (Function.uncurry Φ) ((orthHaar d).prod volume) := by
        have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) ((orthHaar d).prod volume) :=
          ((((decay_cont b).comp continuous_snd).div (hden_cont.comp continuous_snd)
            (fun _ => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs_pos) (sq_nonneg _)).ne')).mul
            (((FourierTransport.residual_cont μ_s ν_s).comp
              (turn_cont continuous_fst continuous_snd)).pow 2)).aestronglyMeasurable
        refine (((decay_int hb).mul_const (4 / s ^ 2)).comp_snd (orthHaar d)).mono'
          hΦ_meas (ae_of_all _ fun z => ?_)
        have hnn : 0 ≤ Φ z.1 z.2 :=
          mul_nonneg (div_nonneg (decay_nn b z.2) (by positivity)) (sq_nonneg _)
        simp only [Function.uncurry, Real.norm_of_nonneg hnn, Φ]
        have hres_le : FourierTransport.residual μ_s ν_s (turn z.1 z.2) ^ 2 ≤ 4 := by
          have h2 : FourierTransport.residual μ_s ν_s (turn z.1 z.2) ≤ 2 := error_le ..
          have h0 : 0 ≤ FourierTransport.residual μ_s ν_s (turn z.1 z.2) := by
            unfold FourierTransport.residual error; positivity
          exact (pow_le_pow_left₀ h0 h2 2).trans_eq (by norm_num)
        have hden_ge : s ^ 2 ≤ s ^ 2 + freq z.2 ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        calc
          (decay b z.2 / (s ^ 2 + freq z.2 ^ 2)) *
              FourierTransport.residual μ_s ν_s (turn z.1 z.2) ^ 2
            ≤ (decay b z.2 / s ^ 2) * 4 :=
              mul_le_mul (div_le_div_of_nonneg_left (decay_nn b _) (sq_pos_of_pos hs_pos) hden_ge)
                hres_le (sq_nonneg _) (div_nonneg (decay_nn b _) (sq_nonneg s))
          _ = decay b z.2 * (4 / s ^ 2) := by ring
      have hrot_eq : ∀ rot : Orth d,
          (∫ η, Φ rot η) = ∫ η, (decay b η / (s ^ 2 + freq η ^ 2)) *
            FourierTransport.residual μ_s ν_s η ^ 2 := by
        intro rot
        rw [← (turn rot).measurePreserving.integral_comp
          (turn rot).toHomeomorph.measurableEmbedding
          (fun η => (decay b η / (s ^ 2 + freq η ^ 2)) *
            FourierTransport.residual μ_s ν_s η ^ 2)]
        simp only [Φ, decay, freq, LinearIsometryEquiv.norm_map]
      have hswap : (∫ η, (decay b η / (s ^ 2 + freq η ^ 2)) *
          FourierTransport.residual μ_s ν_s η ^ 2) =
          ∫ η, ∫ rot, Φ rot η ∂orthHaar d ∂volume := by
        calc
          _ = ∫ rot, ∫ η, Φ rot η ∂volume ∂orthHaar d := by simp_rw [hrot_eq]; simp
          _ = ∫ η, ∫ rot, Φ rot η ∂orthHaar d ∂volume := integral_integral_swap hΦ_int
      rw [hswap]
      refine integral_mono hΦ_int.integral_prod_right hmaj_int fun η => ?_
      refine le_trans ?_ (hW_le_maj η)
      dsimp only [Φ, W_rad]
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (decay_nn b η) (by positivity))
      have hsph := hS.bound ((2 * π * s⁻¹) • η)
      have hnorm_eq : ‖(2 * π * s⁻¹) • η‖ = 2 * π * s⁻¹ * ‖η‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hnorm_eq, one_mul] at hsph
      have hres_eq : ∀ rot : Orth d,
          FourierTransport.residual μ_s ν_s (turn rot η) =
            error μ ν (turn rot ((2 * π * s⁻¹) • η)) := by
        intro rot
        unfold FourierTransport.residual μ_s ν_s error
        rw [charFun_map_smul, charFun_map_smul, map_smul, smul_smul, mul_comm s⁻¹ (2 * π)]
      simp_rw [hres_eq]
      exact hsph
    -- Evaluate `(s⁻¹)^d * s^2 * ∫ maj` explicitly in terms of `(dyadic k)^2 + S_sq`
    have hmaj_scaled : (s⁻¹) ^ d * s ^ 2 * (∫ η, maj η) ≤
        max C_A (C_B + C_C) * ((dyadic k) ^ 2 + S_sq) := by
      have hint1 : Integrable ((ball (0 : Space d) s).indicator
          (fun _ => ((2 * π) ^ b * M.value 1 / s) ^ 2)) :=
        (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
      have hint2 : ∀ i ∈ range k, Integrable
          ((ball (0 : Space d) (s * (2 : ℝ) ^ (i + 1))).indicator
            (fun _ => ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2)) :=
        fun _ _ => (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
      have hint3 : Integrable (fun η : Space d =>
          ((4 * π) ^ b * M.value (dyadic k)⁻¹) ^ 2 * decay 0 η) :=
        (decay_int le_rfl).const_mul _
      have hint2_sum : Integrable (fun η : Space d =>
          ∑ i ∈ range k,
            (ball (0 : Space d) (s * (2 : ℝ) ^ (i + 1))).indicator
              (fun _ => ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2) η) :=
        integrable_finsetSum _ hint2
      have hint12 : Integrable (fun η : Space d =>
          (ball (0 : Space d) s).indicator (fun _ => ((2 * π) ^ b * M.value 1 / s) ^ 2) η +
          ∑ i ∈ range k,
            (ball (0 : Space d) (s * (2 : ℝ) ^ (i + 1))).indicator
              (fun _ => ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2) η) :=
        Integrable.add hint1 hint2_sum
      have hImaj : (∫ η, maj η) =
          ((2 * π) ^ b * M.value 1 / s) ^ 2 * (s ^ d * unitVolume (Space d)) +
          (∑ i ∈ range k,
            ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2 *
              ((s * (2 : ℝ) ^ (i + 1)) ^ d * unitVolume (Space d))) +
          ((4 * π) ^ b * M.value (dyadic k)⁻¹) ^ 2 * ∫ η : Space d, decay 0 η := by
        unfold maj
        rw [integral_add hint12 hint3,
          integral_add hint1 hint2_sum,
          integral_finsetSum _ hint2,
          integral_indicator_const _ measurableSet_ball, smul_eq_mul,
          ball_real _ _ hs_pos, finrank_euclideanSpace_fin, mul_comm (s ^ d * _),
          integral_const_mul]
        congr 2
        refine sum_congr rfl fun i _ => ?_
        rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul,
          ball_real _ _ (by positivity), finrank_euclideanSpace_fin, mul_comm]
      rw [hImaj, mul_add, mul_add]
      -- Term 1 (Region B)
      have hT1 : (s⁻¹) ^ d * s ^ 2 *
          (((2 * π) ^ b * M.value 1 / s) ^ 2 * (s ^ d * unitVolume (Space d))) ≤
          C_B * S_sq := by
        have hcancel_s : (s⁻¹) ^ d * s ^ 2 *
            (((2 * π) ^ b * M.value 1 / s) ^ 2 * (s ^ d * unitVolume (Space d))) =
            C_B * (dyadic 0 / M.weight d (dyadic 0)) ^ 2 := by
          have hs_ne : s ≠ 0 := hs_pos.ne'
          have hw0 := weight_inv_sq_eq M d 0
          simp only [pow_zero, one_pow, one_mul, dyadic_zero, inv_one] at hw0
          unfold C_B
          rw [div_pow]
          have : (s⁻¹) ^ d * s ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs_ne, one_pow]
          calc
            (s⁻¹) ^ d * s ^ 2 * (((2 * π) ^ b * M.value 1) ^ 2 / s ^ 2 *
              (s ^ d * unitVolume (Space d)))
              = ((2 * π) ^ b) ^ 2 * unitVolume (Space d) * M.value 1 ^ 2 *
                  ((s⁻¹) ^ d * s ^ d) * (s ^ 2 / s ^ 2) := by ring
            _ = ((2 * π) ^ b) ^ 2 * unitVolume (Space d) * (1 / M.weight d 1) ^ 2 := by
                rw [this, div_self (pow_ne_zero 2 hs_ne), hw0]; ring
        rw [hcancel_s]
        apply mul_le_mul_of_nonneg_left _ (by unfold C_B; positivity)
        exact Finset.single_le_sum (fun i _ => sq_nonneg (dyadic i / M.weight d (dyadic i)))
          (Finset.mem_range.mpr hk_pos)
      -- Term 2 (Region C)
      have hT2 : (s⁻¹) ^ d * s ^ 2 *
          (∑ i ∈ range k,
            ((4 * π) ^ b * M.value (dyadic i)⁻¹ / (s * (2 : ℝ) ^ i)) ^ 2 *
              ((s * (2 : ℝ) ^ (i + 1)) ^ d * unitVolume (Space d))) =
          C_C * S_sq := by
        rw [Finset.mul_sum]
        unfold S_sq
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have h2i_ne : (2 : ℝ) ^ i ≠ 0 := by positivity
        have hwi := weight_inv_sq_eq M d i
        have hsplit_d : (s * (2 : ℝ) ^ (i + 1)) ^ d = s ^ d * (2 : ℝ) ^ d * ((2 : ℝ) ^ i) ^ d := by
          rw [pow_succ, ← mul_assoc, mul_comm (s * (2 : ℝ) ^ i) 2, mul_assoc,
            mul_pow, mul_pow]
          ring
        have hs_d : (s⁻¹) ^ d * s ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs_ne, one_pow]
        have hdy_eq : dyadic i = ((2 : ℝ) ^ i)⁻¹ := by unfold dyadic; rw [inv_pow]
        unfold C_C
        rw [hsplit_d, div_pow, mul_pow s ((2 : ℝ) ^ i)]
        calc
          (s⁻¹) ^ d * s ^ 2 *
              (((4 * π) ^ b * M.value (dyadic i)⁻¹) ^ 2 / (s ^ 2 * ((2 : ℝ) ^ i) ^ 2) *
                (s ^ d * (2 : ℝ) ^ d * ((2 : ℝ) ^ i) ^ d * unitVolume (Space d)))
            = (2 : ℝ) ^ d * ((4 * π) ^ b) ^ 2 * unitVolume (Space d) *
                (((2 : ℝ) ^ i) ^ d * M.value (dyadic i)⁻¹ ^ 2) *
                (((2 : ℝ) ^ i)⁻¹) ^ 2 * ((s⁻¹) ^ d * s ^ d) * (s ^ 2 / s ^ 2) := by
              rw [inv_pow]; field_simp
          _ = (2 : ℝ) ^ d * ((4 * π) ^ b) ^ 2 * unitVolume (Space d) *
                (dyadic i / M.weight d (dyadic i)) ^ 2 := by
              rw [hwi, ← hdy_eq, hs_d, div_self (pow_ne_zero 2 hs_ne)]
              ring
      -- Term 3 (Region A)
      have hT3 : (s⁻¹) ^ d * s ^ 2 *
          (((4 * π) ^ b * M.value (dyadic k)⁻¹) ^ 2 * ∫ η : Space d, decay 0 η) ≤
          C_A * (dyadic k) ^ 2 := by
        have hsinv_d : (s⁻¹) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d := by
          unfold s dyadic
          rw [mul_inv_rev, inv_div, div_one, inv_pow, inv_inv, mul_comm ((2 : ℝ) ^ k) 2, mul_pow]
        have hs_sq : s ^ 2 = (1 / 4 : ℝ) * (dyadic k) ^ 2 := by unfold s; ring
        have hwk := weight_inv_sq_eq M d k
        have hwk_bound : (1 / M.weight d (dyadic k)) ^ 2 ≤ ((2 : ℝ) ^ (b + loss d)) ^ 2 := by
          have hk1_lt : k - 1 < k := Nat.sub_lt hk_pos Nat.zero_lt_one
          have hgt1 : 1 < M.weight d (dyadic (k - 1)) :=
            one_lt_weight_of_lt_criticalIndex₀ hk1_lt
          have hup := weight_dyadic_upper M d (Nat.sub_le k 1)
          have hsub : k - (k - 1) = 1 := by omega
          rw [hsub, pow_one] at hup
          have h1_le_prod : 1 ≤ (2 : ℝ) ^ (b + loss d) * M.weight d (dyadic k) :=
            hgt1.le.trans hup
          have hdiv : 1 / M.weight d (dyadic k) ≤ (2 : ℝ) ^ (b + loss d) := by
            rw [div_le_iff₀ (M.weight_pos d (dyadic_pos k))]
            exact h1_le_prod
          exact pow_le_pow_left₀ (one_div_nonneg.mpr (M.weight_pos d (dyadic_pos k)).le) hdiv 2
        rw [hsinv_d, hs_sq]
        calc
          (2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d * ((1 / 4 : ℝ) * (dyadic k) ^ 2) *
              (((4 * π) ^ b * M.value (dyadic k)⁻¹) ^ 2 * ∫ η : Space d, decay 0 η)
            = (1 / 4 : ℝ) * (2 : ℝ) ^ d * ((4 * π) ^ b) ^ 2 *
                (((2 : ℝ) ^ k) ^ d * M.value (dyadic k)⁻¹ ^ 2) *
                (∫ η : Space d, decay 0 η) * (dyadic k) ^ 2 := by ring
          _ = (1 / 4 : ℝ) * (2 : ℝ) ^ d * ((4 * π) ^ b) ^ 2 *
                (1 / M.weight d (dyadic k)) ^ 2 *
                (∫ η : Space d, decay 0 η) * (dyadic k) ^ 2 := by rw [hwk]
          _ ≤ C_A * (dyadic k) ^ 2 := by
              unfold C_A
              have hint_nn : 0 ≤ ∫ η : Space d, decay 0 η := integral_nonneg (decay_nn 0)
              gcongr
      have hCB_le : C_B + C_C ≤ max C_A (C_B + C_C) := le_max_right _ _
      have hCA_le : C_A ≤ max C_A (C_B + C_C) := le_max_left _ _
      have hS_nn : 0 ≤ S_sq := sum_nonneg fun i _ => sq_nonneg _
      have hdk_nn : 0 ≤ (dyadic k) ^ 2 := sq_nonneg _
      calc
        _ ≤ C_B * S_sq + C_C * S_sq + C_A * (dyadic k) ^ 2 :=
            add_le_add (add_le_add hT1 hT2.le) hT3
        _ = C_A * (dyadic k) ^ 2 + (C_B + C_C) * S_sq := by ring
        _ ≤ max C_A (C_B + C_C) * (dyadic k) ^ 2 + max C_A (C_B + C_C) * S_sq :=
            add_le_add (mul_le_mul_of_nonneg_right hCA_le hdk_nn)
              (mul_le_mul_of_nonneg_right hCB_le hS_nn)
        _ = max C_A (C_B + C_C) * ((dyadic k) ^ 2 + S_sq) := by ring
    -- Apply `product_bound` at `g = 1 : Orth d`
    have hG₂C_cont : Continuous (fun y => (G₂ y : ℂ)) := by fun_prop
    have hG₂C_int : Integrable (fun y => (G₂ y : ℂ)) :=
      hG₂C_cont.integrable_of_hasCompactSupport
        ((smooth_compact (bell d) hG₁_supp).comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    have hpb := product_bound (μ := μ_s) (ν := ν_s) (K := kernel (bell d)) (g := (1 : Orth d))
      F hG₂C_cont hG₂C_int (smooth_fourier (bell d) hG₁_supp hG₁_diff)
      hU_nn hV_nn hiU hiV (fun η => by
        have hturn : turn (1 : Orth d) η = η := by rw [turn, inv_one]; exact orthApply_one η
        have hden_ne : √(s ^ 2 + freq η ^ 2) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        rw [hturn]
        unfold U V phase FourierTransport.residual error
        field_simp)
    have hback1 : ∀ y : Space d, back (1 : Orth d) y = y := orthApply_one
    simp only [hback1, integral_complex_ofReal, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hpb
    have hspec_sq : (s * |(∫ y, G₂ y ∂μ_s) - (∫ y, G₂ y ∂ν_s)|) ^ 2 ≤
        (C_spec * firstModulus M d le_rfl) ^ 2 := by
      have h1 : (s * |(∫ y, G₂ y ∂μ_s) - (∫ y, G₂ y ∂ν_s)|) ^ 2 ≤
          s ^ 2 * ((C_U * (s⁻¹) ^ d) * (B * ∫ η, maj η)) := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left (hpb.trans ?_) (sq_nonneg s)
        exact mul_le_mul hU_int_bound hV_int_le
          (integral_nonneg fun _ => sq_nonneg _)
          (by unfold C_U; positivity)
      have h2 : s ^ 2 * ((C_U * (s⁻¹) ^ d) * (B * ∫ η, maj η)) =
          C_U * B * ((s⁻¹) ^ d * s ^ 2 * ∫ η, maj η) := by ring
      have h3 : (dyadic k) ^ 2 + S_sq ≤ (firstModulus M d le_rfl) ^ 2 := by
        unfold firstModulus
        change (dyadic k) ^ 2 + S_sq ≤ (dyadic k + √S_sq) ^ 2
        have hS_nn : 0 ≤ S_sq := sum_nonneg fun _ _ => sq_nonneg _
        rw [add_sq, Real.sq_sqrt hS_nn]
        have hcross : 0 ≤ 2 * dyadic k * √S_sq := by
          have := dyadic_pos k; positivity
        linarith only [hcross]
      have hCUB_nn : 0 ≤ C_U * B := by unfold C_U; positivity
      have hmax_nn : 0 ≤ max C_A (C_B + C_C) :=
        le_max_of_le_right (by unfold C_B C_C; positivity)
      calc
        (s * |(∫ y, G₂ y ∂μ_s) - (∫ y, G₂ y ∂ν_s)|) ^ 2
          ≤ C_U * B * ((s⁻¹) ^ d * s ^ 2 * ∫ η, maj η) := h1.trans_eq h2
        _ ≤ C_U * B * (max C_A (C_B + C_C) * ((dyadic k) ^ 2 + S_sq)) :=
            mul_le_mul_of_nonneg_left hmaj_scaled hCUB_nn
        _ ≤ C_U * B * (max C_A (C_B + C_C) * (firstModulus M d le_rfl) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hmax_nn) hCUB_nn
        _ = (C_spec * firstModulus M d le_rfl) ^ 2 := by
            unfold C_spec
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hCUB_nn hmax_nn)]
            ring
    have hspec_le : s * |(∫ y, G₂ y ∂μ_s) - (∫ y, G₂ y ∂ν_s)| ≤
        C_spec * firstModulus M d le_rfl :=
      le_of_sq_le_sq hspec_sq (mul_nonneg (Real.sqrt_nonneg _) (firstModulus_pos M d le_rfl).le)
    have hg₂_diff : (∫ x, g₂ x ∂μ) - (∫ x, g₂ x ∂ν) ≤ C_spec * firstModulus M d le_rfl := by
      rw [hmap_g₂ μ, hmap_g₂ ν, ← mul_sub]
      exact (le_abs_self _).trans (by rwa [abs_mul, abs_of_pos hs_pos])
    have hdk_le_mod : dyadic k ≤ firstModulus M d le_rfl :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have h8_le_C₁ : 8 + C_spec ≤ C₁ := le_max_right 2 _
    have h1 := (abs_le.mp happrox_μ).1
    have h2 := (abs_le.mp happrox_ν).2
    have hmod_nn := (firstModulus_pos M d le_rfl).le
    have h8mod : 8 * dyadic k + C_spec * firstModulus M d le_rfl ≤
        C₁ * firstModulus M d le_rfl := by
      calc
        8 * dyadic k + C_spec * firstModulus M d le_rfl
          ≤ (8 + C_spec) * firstModulus M d le_rfl := by linarith only [hdk_le_mod]
        _ ≤ C₁ * firstModulus M d le_rfl := mul_le_mul_of_nonneg_right h8_le_C₁ hmod_nn
    linarith only [h1, h2, hg₂_diff, h8mod]

/-! ### Smoothed cell mixtures and unconditional `1`-Wasserstein lower bound (`0 ≤ a ≤ b`) -/

private def noiseChar (d : ℕ) (η : Space d) : ℂ :=
  ∫ w : Disk d, Complex.exp (↑⟪w.val, η⟫ * Complex.I) ∂FourierTransport.noise d

private lemma noiseChar_eq_fourier (d : ℕ) (η : Space d) :
    noiseChar d η = 𝓕 (kernel (bell d)) (-(((2 * π)⁻¹ : ℝ) • η)) := by
  have hfc : 𝓕 (kernel (bell d)) (-(((2 * π)⁻¹ : ℝ) • η)) =
      ∫ x : Space d, ((bell d).normed volume x : ℂ) *
        Complex.exp (↑⟪x, η⟫ * Complex.I) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hinner : -2 * π * ⟪x, -(((2 * π)⁻¹ : ℝ) • η)⟫ = ⟪x, η⟫ := by
      rw [inner_neg_right, real_inner_smul_right]
      have hpi_ne : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hinner]
    simp only [kernel, pack_eq, smul_eq_mul, mul_comm]
  rw [hfc]
  unfold noiseChar
  have hexp : ∀ x : Space d, Complex.exp (↑⟪x, η⟫ * Complex.I) =
      (Real.cos ⟪x, η⟫ : ℂ) + (Real.sin ⟪x, η⟫ : ℂ) * Complex.I := by
    intro x
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp_rw [hexp]
  have hc_disk : Integrable (fun w : Disk d => (Real.cos ⟪w.val, η⟫ : ℂ))
      (FourierTransport.noise d) :=
    (show Continuous (fun w : Disk d => (Real.cos ⟪w.val, η⟫ : ℂ)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs_disk : Integrable (fun w : Disk d => (Real.sin ⟪w.val, η⟫ : ℂ) * Complex.I)
      (FourierTransport.noise d) :=
    (show Continuous (fun w : Disk d => (Real.sin ⟪w.val, η⟫ : ℂ) * Complex.I) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hc_disk hs_disk, integral_mul_const]
  have hcos_d : (∫ w : Disk d, (Real.cos ⟪w.val, η⟫ : ℂ) ∂FourierTransport.noise d) =
      ↑(∫ x : Space d, (bell d).normed volume x * Real.cos ⟪x, η⟫) := by
    rw [integral_complex_ofReal, FourierTransport.noise_integral (fun x => Real.cos ⟪x, η⟫)]
  have hsin_d : (∫ w : Disk d, (Real.sin ⟪w.val, η⟫ : ℂ) ∂FourierTransport.noise d) =
      ↑(∫ x : Space d, (bell d).normed volume x * Real.sin ⟪x, η⟫) := by
    rw [integral_complex_ofReal, FourierTransport.noise_integral (fun x => Real.sin ⟪x, η⟫)]
  rw [hcos_d, hsin_d]
  have hbell_c : Continuous (fun x : Space d => ((bell d).normed volume x : ℂ)) :=
    Complex.continuous_ofReal.comp (bell d).continuous_normed
  have hc_sp : Integrable
      (fun x : Space d => ((bell d).normed volume x : ℂ) * (Real.cos ⟪x, η⟫ : ℂ)) :=
    (hbell_c.mul (by fun_prop)).integrable_of_hasCompactSupport
      (((bell d).hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero |>.mul_right)
  have hs_sp : Integrable
      (fun x : Space d => ((bell d).normed volume x : ℂ) * ((Real.sin ⟪x, η⟫ : ℂ) * Complex.I)) :=
    (hbell_c.mul (by fun_prop)).integrable_of_hasCompactSupport
      (((bell d).hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero |>.mul_right)
  have hsplit_sp : ∀ x : Space d,
      ((bell d).normed volume x : ℂ) * ((Real.cos ⟪x, η⟫ : ℂ) + (Real.sin ⟪x, η⟫ : ℂ) * Complex.I) =
      ((bell d).normed volume x : ℂ) * (Real.cos ⟪x, η⟫ : ℂ) +
        ((bell d).normed volume x : ℂ) * ((Real.sin ⟪x, η⟫ : ℂ) * Complex.I) :=
    fun _ => mul_add _ _ _
  simp_rw [hsplit_sp]
  rw [integral_add hc_sp hs_sp]
  have hc_eq : (∫ x : Space d, ((bell d).normed volume x : ℂ) * (Real.cos ⟪x, η⟫ : ℂ)) =
      ↑(∫ x : Space d, (bell d).normed volume x * Real.cos ⟪x, η⟫) := by
    simp_rw [← Complex.ofReal_mul]
    exact integral_complex_ofReal
  have hs_eq : (∫ x : Space d, ((bell d).normed volume x : ℂ) * ((Real.sin ⟪x, η⟫ : ℂ) * Complex.I)) =
      ↑(∫ x : Space d, (bell d).normed volume x * Real.sin ⟪x, η⟫) * Complex.I := by
    simp_rw [← mul_assoc, ← Complex.ofReal_mul]
    rw [integral_mul_const, integral_complex_ofReal]
  rw [hc_eq, hs_eq]

private lemma noiseChar_norm_le (d : ℕ) [NeZero d] :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ η : Space d,
      ‖noiseChar d η‖ ≤ C_ψ / (1 + (2 * π)⁻¹ * ‖η‖) := by
  obtain ⟨B₀, hB₀, hK₀⟩ := decay_bound (𝓕 (kernel (bell d))) 0
  refine ⟨√B₀, Real.sqrt_pos.mpr hB₀, fun η => ?_⟩
  rw [noiseChar_eq_fourier]
  have hnorm_arg : ‖-(((2 * π)⁻¹ : ℝ) • η)‖ = (2 * π)⁻¹ * ‖η‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply le_of_sq_le_sq _ (div_nonneg (Real.sqrt_nonneg _) (by positivity))
  refine (hK₀ _).trans ?_
  unfold decay
  rw [hnorm_arg]
  have h1_le : (1 : ℝ) ≤ 1 + (2 * π)⁻¹ * ‖η‖ := le_add_of_nonneg_right (by positivity)
  have hexp_le : -(2 * (0 : ℝ) + ((d : ℝ) + 1)) ≤ -2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    linarith
  have hrpow : (1 + (2 * π)⁻¹ * ‖η‖) ^ (-(2 * (0 : ℝ) + ((d : ℝ) + 1))) ≤
      (1 + (2 * π)⁻¹ * ‖η‖) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1_le hexp_le
  refine (mul_le_mul_of_nonneg_left hrpow hB₀.le).trans_eq ?_
  have hpos : 0 < 1 + (2 * π)⁻¹ * ‖η‖ := by positivity
  rw [div_pow, Real.sq_sqrt hB₀.le,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    div_eq_mul_inv]

private def addNoise {d : ℕ} (δ : ℝ) (z : Space d × Disk d) : Space d :=
  z.1 + δ • z.2.val

private def noisy {d : ℕ} (ρ : Measure (Space d)) (δ : ℝ) : Measure (Space d) :=
  (ρ.prod (FourierTransport.noise d)).map (addNoise δ)

private instance noisy_prob {d : ℕ} (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] (δ : ℝ) :
    IsProbabilityMeasure (noisy ρ δ) :=
  (Measure.isProbabilityMeasure_map_iff (by unfold addNoise; fun_prop)).mpr inferInstance

private lemma noisy_char {d : ℕ} (ρ : Measure (Space d)) [IsProbabilityMeasure ρ]
    (δ : ℝ) (ξ : Space d) :
    charFun (noisy ρ δ) ξ = charFun ρ ξ * noiseChar d (δ • ξ) := by
  rw [charFun_apply, noisy,
    integral_map (by unfold addNoise; fun_prop) (by fun_prop)]
  have hsplit : ∀ z : Space d × Disk d,
      Complex.exp (↑⟪(addNoise δ z), ξ⟫ * Complex.I) =
      Complex.exp (↑⟪z.1, ξ⟫ * Complex.I) * Complex.exp (↑⟪z.2.val, δ • ξ⟫ * Complex.I) := by
    intro z
    unfold addNoise
    rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hsplit]
  exact integral_prod_mul (μ := ρ) (ν := FourierTransport.noise d)
    (fun x : Space d => Complex.exp (↑⟪x, ξ⟫ * Complex.I))
    (fun w : Disk d => Complex.exp (↑⟪w.val, δ • ξ⟫ * Complex.I))

private lemma noisy_error {d : ℕ} (ρ₁ ρ₂ : Measure (Space d))
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] (δ : ℝ) (ξ : Space d) :
    error (noisy ρ₁ δ) (noisy ρ₂ δ) ξ = error ρ₁ ρ₂ ξ * ‖noiseChar d (δ • ξ)‖ := by
  unfold error
  rw [noisy_char, noisy_char, ← sub_mul, norm_mul]

/-- Unconditional smoothed lower-bound realization for arbitrary `M : Budget 0 b` (`0 ≤ b`,
`d ≥ 1`), requiring neither `0 < a` nor `1 < a + d / 2`. -/
theorem lower₀ (d : ℕ) [NeZero d] {b : ℝ} (_hb : 0 ≤ b) :
    ∃ κ u₀ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ (M : Budget 0 b) (t g : ℕ → ℝ), Grid t → Admissible M d t g →
        ∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
          ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
            η.fst = μ → η.snd = ν → ∀ N : ℕ, κ * g N ≤ distTail η (u₀ * t N) := by
  obtain ⟨C_ψ, hC_ψ_pos, hC_ψ⟩ := noiseChar_norm_le d
  let n := ⌈b⌉₊
  let σ_n := Sharp.spacing d n
  have hσ_pos : 0 < σ_n := Sharp.spacing_pos d n
  have hσ_le1 : σ_n ≤ 1 := Sharp.spacing_le d n
  let v₀ := (1 / 64 : ℝ) * σ_n
  have hv₀_pos : 0 < v₀ := by unfold v₀; positivity
  let u₀ := (1 / 2 : ℝ) * v₀
  have hu₀_pos : 0 < u₀ := by unfold u₀; positivity
  have hu₀_le1 : u₀ ≤ 1 := by unfold u₀ v₀; linarith
  let α_n := (2 * π)⁻¹ * ((1 / 4 : ℝ) * σ_n)
  have hα_pos : 0 < α_n := by unfold α_n; positivity
  let C_cell := 4 * max C_ψ (C_ψ / α_n)
  have hC_cell_pos : 0 < C_cell := mul_pos (by norm_num) (lt_max_of_lt_left hC_ψ_pos)
  let R_tot := WeightedFourier.total ((2 : ℝ) ^ (1 : ℝ) - 1)
  have hR_tot_pos : 0 < R_tot := by
    unfold R_tot
    exact WeightedFourier.total_pos (by norm_num)
  let κ := min 1 (1 / (C_cell * R_tot))
  have hκ_pos : 0 < κ := lt_min zero_lt_one (by positivity)
  have hκ_le1 : κ ≤ 1 := min_le_left _ _
  refine ⟨κ, u₀, hκ_pos, hκ_le1, hu₀_pos, hu₀_le1, fun M t g T A => ?_⟩
  let g' : ℕ → ℝ := fun i => κ * g i
  have hA' : Admissible M d t g' := by
    refine ⟨fun i => mul_nonneg hκ_pos.le (A.nn i),
      fun i j hij => mul_le_mul_of_nonneg_left (A.mono hij) hκ_pos.le,
      fun i => (mul_le_of_le_one_left (A.nn i) hκ_le1).trans (A.unit i),
      fun N => ?_⟩
    have hterm : ∀ i ∈ range (N + 1),
        (M.weight d (t i) * g' i) ^ 2 ≤ (M.weight d (t i) * g i) ^ 2 := by
      intro i _
      unfold g'
      have h1 : M.weight d (t i) * (κ * g i) ≤ M.weight d (t i) * g i :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (A.nn i) hκ_le1)
          (M.weight_pos d (T.pos i)).le
      exact pow_le_pow_left₀ (mul_nonneg (M.weight_pos d (T.pos i)).le
        (mul_nonneg hκ_pos.le (A.nn i))) h1 2
    exact (sum_le_sum hterm).trans (A.square N)
  have hinc_g' : ∀ i, increment g' i = κ * increment g i := by
    intro i
    cases i with
    | zero => rfl
    | succ i => simp [increment, g']; ring
  obtain ⟨c, C⟩ := A.cells T (by norm_num : (0 : ℝ) < 1 / 64) le_rfl
  let L : ℕ → ℝ := fun i => (1 / 64 : ℝ) * side M d t g i
  have hL_pos : ∀ i, 0 < L i := C.pos
  have hL_le64 : ∀ i, L i ≤ 1 / 64 := fun i =>
    mul_le_of_le_one_right (by norm_num) (A.side_cap T i)
  let s : ℕ → ℝ := fun i => t i / side M d t g i
  have hs_pos : ∀ i, 0 < s i := fun i => div_pos (T.pos i) (side_pos M d g T i)
  have hs_le1 : ∀ i, s i ≤ 1 := fun i => (div_le_one (side_pos M d g T i)).mpr (le_max_left ..)
  have hsL : ∀ i, s i * L i = t i * (1 / 64) := fun i => by
    have := (side_pos M d g T i).ne'
    unfold s L
    field_simp
  choose V hf using fun i => exists_match d n (hs_pos i) (hs_le1 i)
  let δ : ℕ → ℝ := fun i => (1 / 4 : ℝ) * v₀ * t i
  have hδ_pos : ∀ i, 0 < δ i := fun i => mul_pos (by positivity) (T.pos i)
  have hv₀t_eq : ∀ i, L i * (σ_n * s i) = v₀ * t i := fun i => by
    have := hsL i
    unfold v₀
    calc
      L i * (σ_n * s i) = σ_n * (s i * L i) := by ring
      _ = σ_n * (t i * (1 / 64)) := by rw [this]
      _ = (1 / 64 : ℝ) * σ_n * t i := by ring
  have hδ_le_quarter_L : ∀ i, δ i ≤ (1 / 4 : ℝ) * L i := fun i => by
    have h1 : v₀ * t i ≤ L i := by
      rw [← hv₀t_eq i]
      exact mul_le_of_le_one_right (hL_pos i).le
        ((mul_le_of_le_one_left (hs_pos i).le hσ_le1).trans (hs_le1 i))
    unfold δ
    linarith
  let P : ℕ → Measure (Space d) :=
    fun i => noisy (CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.l) (δ i)
  let Q : ℕ → Measure (Space d) :=
    fun i => noisy (CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.r) (δ i)
  let μ := mix g' P
  let ν := mix g' Q
  have hμ_prob : IsProbabilityMeasure μ := hA'.mix_prob P
  have hν_prob : IsProbabilityMeasure ν := hA'.mix_prob Q
  have : IsProbabilityMeasure μ := hμ_prob
  have : IsProbabilityMeasure ν := hν_prob
  -- Inside closed unit ball
  have h_inside_noisy : ∀ (U_law : ℕ → Sharp.Law d),
      (∀ i, ∀ x ∈ (U_law i).region, ‖x‖ ≤ 1) →
      Inside (mix g' (fun i => noisy (CriticalFourierDisk.Examples.copy (c i) (L i) (U_law i)) (δ i))) 1 := by
    intro U_law hreg
    refine mix_ae _ (by simp) fun i => ?_
    unfold noisy
    apply (ae_map_iff (by unfold addNoise; fun_prop)
      (measurableSet_le (by fun_prop) measurable_const)).mpr
    have hae_copy : ∀ᵐ y ∂CriticalFourierDisk.Examples.copy (c i) (L i) (U_law i),
        dist y (c i) ≤ L i := by
      apply (CriticalFourierDisk.Examples.embedding (c i) (hL_pos i)).ae_map_iff.mpr
      filter_upwards [(U_law i).full] with x hx
      exact CriticalFourierDisk.Examples.place_dist (c i) (hL_pos i) (hreg i x hx)
    have hae_prod : ∀ᵐ z ∂(CriticalFourierDisk.Examples.copy (c i) (L i) (U_law i)).prod
        (FourierTransport.noise d), dist z.1 (c i) ≤ L i := by
      have hfst_eq : ((CriticalFourierDisk.Examples.copy (c i) (L i) (U_law i)).prod
          (FourierTransport.noise d)).map Prod.fst =
          CriticalFourierDisk.Examples.copy (c i) (L i) (U_law i) := Measure.fst_prod
      rw [← hfst_eq] at hae_copy
      exact ae_of_ae_map measurable_fst.aemeasurable hae_copy
    filter_upwards [hae_prod] with z hz
    unfold addNoise
    have hw : ‖z.2.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2.property
    have hdw : ‖δ i • z.2.val‖ ≤ δ i := by
      rw [norm_smul, Real.norm_of_nonneg (hδ_pos i).le]
      exact mul_le_of_le_one_right (hδ_pos i).le hw
    have htri1 : ‖z.1‖ ≤ dist z.1 (c i) + ‖c i‖ := by
      have := dist_triangle z.1 (c i) 0
      simpa [dist_zero_right] using this
    have htri2 : ‖z.1 + δ i • z.2.val‖ ≤ ‖z.1‖ + ‖δ i • z.2.val‖ := norm_add_le _ _
    linarith [C.inside i, hL_le64 i, hδ_le_quarter_L i]
  have hμ_in : Inside μ 1 := h_inside_noisy (fun i => (V i).U.l) (fun i => (V i).placed.left)
  have hν_in : Inside ν 1 := h_inside_noisy (fun i => (V i).U.r) (fun i => (V i).placed.right)
  -- Pointwise Fourier bound `M.Pointwise μ ν`
  have hpt : M.Pointwise μ ν := by
    intro ξ
    refine hA'.mix_error P Q ξ fun N => ?_
    by_cases hz : ξ = 0
    · simp [hz, error, charFun_zero, M.zero]
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hz
    have hcell_bound : ∀ i ∈ range (N + 1),
        increment g' i * error (P i) (Q i) ξ ≤
        κ * C_cell * M.value ‖ξ‖ *
          WeightedFourier.band 1 ((t i * ((1 / 64 : ℝ) * ‖ξ‖)) ^ (1 : ℝ)) := by
      intro i _
      rw [hinc_g', mul_assoc κ]
      change κ * (increment g i * error (P i) (Q i) ξ) ≤ _
      rw [show κ * C_cell * M.value ‖ξ‖ *
          WeightedFourier.band 1 ((t i * ((1 / 64 : ℝ) * ‖ξ‖)) ^ (1 : ℝ)) =
          κ * (C_cell * M.value ‖ξ‖ *
            WeightedFourier.band 1 ((t i * ((1 / 64 : ℝ) * ‖ξ‖)) ^ (1 : ℝ))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hκ_pos.le
      rw [noisy_error, ← mul_assoc]
      have hcomp := component (V i) (c i) ξ (A.positive i) (hL_pos i) (hsL i)
        (A.amplitude T i) (hf i) (hs_pos i)
      let u := t i * ((1 / 64 : ℝ) * ‖ξ‖)
      have hu_pos : 0 < u := mul_pos (T.pos i) (by positivity)
      have hcomp' : increment g i *
          error (CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.l)
            (CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.r) ξ ≤
          4 * (M.value (t i)⁻¹ * min 1 (u ^ (n + 1))) := by
        simpa only [u, mul_assoc (t i)] using hcomp
      have hnoise_le : ‖noiseChar d (δ i • ξ)‖ ≤ C_ψ / (1 + α_n * u) := by
        refine (hC_ψ (δ i • ξ)).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg (hδ_pos i).le]
        congr 2
        unfold α_n δ v₀ u
        ring
      have hprod_le : (increment g i *
          error (CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.l)
            (CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.r) ξ) *
          ‖noiseChar d (δ i • ξ)‖ ≤
          4 * (M.value (t i)⁻¹ * min 1 (u ^ (n + 1))) * (C_ψ / (1 + α_n * u)) :=
        mul_le_mul hcomp' hnoise_le (norm_nonneg _) (by
          have := (M.pos (inv_pos.mpr (T.pos i))).le
          positivity)
      refine hprod_le.trans ?_
      rw [Real.rpow_one]
      rcases le_total u 1 with hu1 | hu1
      · -- Low-frequency cell (`u ≤ 1`)
        have h1_le_uinv : 1 ≤ u⁻¹ := (one_le_inv₀ hu_pos).mpr hu1
        have ht_inv_eq : (t i)⁻¹ = ((1 / 64 : ℝ) * ‖ξ‖) * u⁻¹ := by
          unfold u
          have := (T.pos i).ne'
          field_simp
        have hM_grow : M.value (t i)⁻¹ ≤ M.value ‖ξ‖ * (u⁻¹) ^ b := by
          rw [ht_inv_eq]
          refine (M.grow (by positivity) h1_le_uinv).trans ?_
          exact mul_le_mul_of_nonneg_right
            (M.mono₀ le_rfl (by positivity) (by linarith : (1 / 64 : ℝ) * ‖ξ‖ ≤ ‖ξ‖))
            (by positivity)
        have hpow_u : min 1 (u ^ (n + 1)) ≤ u ^ b * u := by
          have hn_ge : b + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
            have hceil : b ≤ (n : ℝ) := Nat.le_ceil b
            push_cast; linarith
          calc
            min 1 (u ^ (n + 1)) ≤ u ^ (n + 1) := min_le_right _ _
            _ = u ^ (((n + 1 : ℕ) : ℝ)) := (Real.rpow_natCast u (n + 1)).symm
            _ ≤ u ^ (b + 1) := Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hn_ge
            _ = u ^ b * u := by rw [Real.rpow_add hu_pos, Real.rpow_one]
        have hcancel_ub : (u⁻¹) ^ b * (u ^ b * u) = u := by
          rw [← mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hu_pos.le) hu_pos.le,
            inv_mul_cancel₀ hu_pos.ne', Real.one_rpow, one_mul]
        have hband_low : WeightedFourier.band 1 u = u := by
          have := WeightedFourier.low (t := 1) hu_pos hu1
          linarith
        have hpsi_le : C_ψ / (1 + α_n * u) ≤ C_ψ :=
          div_le_self hC_ψ_pos.le (le_add_of_nonneg_right (by positivity))
        have hC_ge : 4 * C_ψ ≤ C_cell :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
        rw [hband_low]
        have hmid : M.value (t i)⁻¹ * min 1 (u ^ (n + 1)) ≤ M.value ‖ξ‖ * u := by
          calc
            M.value (t i)⁻¹ * min 1 (u ^ (n + 1))
              ≤ (M.value ‖ξ‖ * (u⁻¹) ^ b) * (u ^ b * u) :=
                mul_le_mul hM_grow hpow_u (by positivity) (by
                  have := (M.pos hξ_pos).le; positivity)
            _ = M.value ‖ξ‖ * ((u⁻¹) ^ b * (u ^ b * u)) := by ring
            _ = M.value ‖ξ‖ * u := by rw [hcancel_ub]
        calc
          4 * (M.value (t i)⁻¹ * min 1 (u ^ (n + 1))) * (C_ψ / (1 + α_n * u))
            ≤ 4 * (M.value ‖ξ‖ * u) * C_ψ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmid (by norm_num)) hpsi_le
                (by positivity) (by have := (M.pos hξ_pos).le; positivity)
          _ = (4 * C_ψ) * (M.value ‖ξ‖ * u) := by ring
          _ ≤ C_cell * (M.value ‖ξ‖ * u) :=
              mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (M.pos hξ_pos).le hu_pos.le)
          _ = C_cell * M.value ‖ξ‖ * u := by ring
      · -- High-frequency cell (`1 ≤ u`)
        have htinv_le : (t i)⁻¹ ≤ ‖ξ‖ := by
          have h1 : (t i)⁻¹ ≤ (1 / 64 : ℝ) * ‖ξ‖ := by
            rw [inv_le_iff_one_le_mul₀ (T.pos i)]
            unfold u at hu1
            linarith
          linarith
        have hM_mono : M.value (t i)⁻¹ ≤ M.value ‖ξ‖ :=
          M.mono₀ le_rfl (inv_pos.mpr (T.pos i)) htinv_le
        have hband_high : WeightedFourier.band 1 u = u⁻¹ := by
          have := WeightedFourier.high zero_lt_one hu1
          rwa [one_div] at this
        have hpsi_le : C_ψ / (1 + α_n * u) ≤ (C_ψ / α_n) * u⁻¹ := by
          have hden : α_n * u ≤ 1 + α_n * u := le_add_of_nonneg_left zero_le_one
          calc
            C_ψ / (1 + α_n * u) ≤ C_ψ / (α_n * u) :=
              div_le_div_of_nonneg_left hC_ψ_pos.le (by positivity) hden
            _ = (C_ψ / α_n) * u⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
        have hC_ge : 4 * (C_ψ / α_n) ≤ C_cell :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        rw [hband_high]
        have hmid : M.value (t i)⁻¹ * min 1 (u ^ (n + 1)) ≤ M.value ‖ξ‖ :=
          (mul_le_of_le_one_right (M.pos (inv_pos.mpr (T.pos i))).le (min_le_left _ _)).trans
            hM_mono
        calc
          4 * (M.value (t i)⁻¹ * min 1 (u ^ (n + 1))) * (C_ψ / (1 + α_n * u))
            ≤ 4 * M.value ‖ξ‖ * ((C_ψ / α_n) * u⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmid (by norm_num)) hpsi_le
                (by positivity) (by have := (M.pos hξ_pos).le; positivity)
          _ = (4 * (C_ψ / α_n)) * (M.value ‖ξ‖ * u⁻¹) := by ring
          _ ≤ C_cell * (M.value ‖ξ‖ * u⁻¹) :=
              mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (M.pos hξ_pos).le (by positivity))
          _ = C_cell * M.value ‖ξ‖ * u⁻¹ := by ring
    refine (sum_le_sum hcell_bound).trans ?_
    rw [← Finset.mul_sum]
    have hbc := band_charge T (show 0 < (1 / 64 : ℝ) * ‖ξ‖ by positivity) zero_lt_one N
    have hκ_prod : κ * C_cell * R_tot ≤ 1 := by
      have h1 : κ ≤ 1 / (C_cell * R_tot) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right h1 (mul_pos hC_cell_pos hR_tot_pos).le
      rwa [one_div_mul_cancel (mul_pos hC_cell_pos hR_tot_pos).ne', ← mul_assoc] at this
    calc
      κ * C_cell * M.value ‖ξ‖ *
          ∑ i ∈ range (N + 1), WeightedFourier.band 1 ((t i * ((1 / 64 : ℝ) * ‖ξ‖)) ^ (1 : ℝ))
        ≤ κ * C_cell * M.value ‖ξ‖ * R_tot :=
          mul_le_mul_of_nonneg_left hbc (mul_nonneg (mul_nonneg hκ_pos.le hC_cell_pos.le)
            (M.pos hξ_pos).le)
      _ = M.value ‖ξ‖ * (κ * C_cell * R_tot) := by ring
      _ ≤ M.value ‖ξ‖ := mul_le_of_le_one_right (M.pos hξ_pos).le hκ_prod
  -- Lower bound on `distTail η (u₀ * t N)` for every coupling `η` of `μ` and `ν`
  refine ⟨μ, ν, hμ_prob, hν_prob, hμ_in, hν_in, hpt, fun η hη hη_l hη_r N => ?_⟩
  have : IsProbabilityMeasure η := hη
  let target' : Set (Space d) :=
    {y' | y' = 0 ∨ ∃ j, ∃ u ∈ (V j).U.r.region, ∃ w : Disk d,
      y' = CriticalFourierDisk.Examples.place (c j) (L j) u + δ j • w.val}
  let F_N : Set (Space d) := {x' : Space d | ∀ y' ∈ target', u₀ * t N ≤ dist x' y'}
  have hFN_meas : MeasurableSet F_N := by
    unfold F_N
    simp_rw [Set.ofPred_forall]
    exact (isClosed_iInter fun y' => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)).measurableSet
  let Y_N : Set (Space d) := {y' : Space d | ∀ x' ∈ F_N, u₀ * t N ≤ dist x' y'}
  have hYN_meas : MeasurableSet Y_N := by
    unfold Y_N
    simp_rw [Set.ofPred_forall]
    exact (isClosed_iInter fun x' => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)).measurableSet
  have htarget_sub : target' ⊆ Y_N := fun y' hy' x' hx' => hx' y' hy'
  have hν_YN : ∀ᵐ y' ∂ν, y' ∈ Y_N := by
    refine mix_ae Q (htarget_sub (Or.inl rfl)) fun j => ?_
    unfold Q noisy
    apply (ae_map_iff (by unfold addNoise; fun_prop) hYN_meas).mpr
    have hae_r : ∀ᵐ y ∂CriticalFourierDisk.Examples.copy (c j) (L j) (V j).U.r,
        y ∈ (CriticalFourierDisk.Examples.place (c j) (L j)) '' (V j).U.r.region := by
      apply (CriticalFourierDisk.Examples.embedding (c j) (hL_pos j)).ae_map_iff.mpr
      filter_upwards [(V j).U.r.full] with u hu using ⟨u, hu, rfl⟩
    have hae_p : ∀ᵐ z ∂(CriticalFourierDisk.Examples.copy (c j) (L j) (V j).U.r).prod
        (FourierTransport.noise d),
        z.1 ∈ (CriticalFourierDisk.Examples.place (c j) (L j)) '' (V j).U.r.region := by
      have hfst_eq : ((CriticalFourierDisk.Examples.copy (c j) (L j) (V j).U.r).prod
          (FourierTransport.noise d)).map Prod.fst =
          CriticalFourierDisk.Examples.copy (c j) (L j) (V j).U.r := Measure.fst_prod
      rw [← hfst_eq] at hae_r
      exact ae_of_ae_map measurable_fst.aemeasurable hae_r
    filter_upwards [hae_p] with z ⟨u, hu, hzu⟩
    exact htarget_sub (Or.inr ⟨j, u, hu, z.2, by simp [addNoise, hzu.symm]⟩)
  -- Separation: for every `i ≤ N`, `P i`-a.e. point lies in `F_N`
  have hPi_FN : ∀ i ≤ N, P i F_N = 1 := by
    intro i hiN
    rw [← prob_compl_eq_zero_iff hFN_meas]
    apply ae_iff.mp
    unfold P noisy
    apply (ae_map_iff (by unfold addNoise; fun_prop) hFN_meas).mpr
    have hae_l : ∀ᵐ x₀ ∂CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.l,
        x₀ ∈ (CriticalFourierDisk.Examples.place (c i) (L i)) '' (V i).U.l.region := by
      apply (CriticalFourierDisk.Examples.embedding (c i) (hL_pos i)).ae_map_iff.mpr
      filter_upwards [(V i).U.l.full] with x hx using ⟨x, hx, rfl⟩
    have hae_p : ∀ᵐ z ∂(CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.l).prod
        (FourierTransport.noise d),
        z.1 ∈ (CriticalFourierDisk.Examples.place (c i) (L i)) '' (V i).U.l.region := by
      have hfst_eq : ((CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.l).prod
          (FourierTransport.noise d)).map Prod.fst =
          CriticalFourierDisk.Examples.copy (c i) (L i) (V i).U.l := Measure.fst_prod
      rw [← hfst_eq] at hae_l
      exact ae_of_ae_map measurable_fst.aemeasurable hae_l
    filter_upwards [hae_p] with z ⟨x, hx, hzx⟩ y' hy'
    have ht_ge : t N ≤ t i := T.decreasing.antitone hiN
    suffices hsep_i : u₀ * t i ≤ dist (addNoise (δ i) z) y' by
      exact (mul_le_mul_of_nonneg_left ht_ge hu₀_pos.le).trans hsep_i
    have hx_norm : ‖x‖ ≤ 1 := (V i).placed.left x hx
    have hw1 : ‖δ i • z.2.val‖ ≤ δ i := by
      rw [norm_smul, Real.norm_of_nonneg (hδ_pos i).le]
      exact mul_le_of_le_one_right (hδ_pos i).le (mem_closedBall_zero_iff.mp z.2.property)
    have hdx_x' : dist z.1 (addNoise (δ i) z) ≤ δ i := by
      unfold addNoise
      simpa [dist_eq_norm] using hw1
    have hvt_pos : 0 < v₀ * t i := mul_pos hv₀_pos (T.pos i)
    have hδ_eq : δ i = (1 / 4 : ℝ) * (v₀ * t i) := by unfold δ; ring
    have hu₀_eq : u₀ * t i = (1 / 2 : ℝ) * (v₀ * t i) := by unfold u₀; ring
    rcases hy' with rfl | ⟨j, u, hu, w₂, rfl⟩
    · have h0 := C.separated V i hx (Or.inl rfl)
      change L i * (σ_n * s i) ≤ dist (CriticalFourierDisk.Examples.place (c i) (L i) x) 0 at h0
      rw [hzx, hv₀t_eq i] at h0
      have htri := dist_triangle z.1 (addNoise (δ i) z) 0
      linarith only [h0, htri, hdx_x', hδ_eq, hu₀_eq, hvt_pos]
    · have hw2 : ‖δ j • w₂.val‖ ≤ δ j := by
        rw [norm_smul, Real.norm_of_nonneg (hδ_pos j).le]
        exact mul_le_of_le_one_right (hδ_pos j).le (mem_closedBall_zero_iff.mp w₂.property)
      let y₀ := CriticalFourierDisk.Examples.place (c j) (L j) u
      have hdy_y' : dist y₀ (y₀ + δ j • w₂.val) ≤ δ j := by
        simpa [dist_eq_norm] using hw2
      by_cases hij : i = j
      · subst hij
        have hsame := C.separated V i hx (Or.inr ⟨i, u, hu, rfl⟩)
        change L i * (σ_n * s i) ≤ dist (CriticalFourierDisk.Examples.place (c i) (L i) x) y₀ at hsame
        rw [hzx, hv₀t_eq i] at hsame
        change u₀ * t i ≤ dist (addNoise (δ i) z) (y₀ + δ i • w₂.val)
        have htri1 := dist_triangle z.1 (addNoise (δ i) z) y₀
        have htri2 := dist_triangle (addNoise (δ i) z) (y₀ + δ i • w₂.val) y₀
        rw [dist_comm y₀ _] at hdy_y'
        linarith only [hsame, htri1, htri2, hdx_x', hdy_y', hδ_eq, hu₀_eq, hvt_pos]
      · change u₀ * t i ≤ dist (addNoise (δ i) z) (y₀ + δ j • w₂.val)
        have hLj_pos : 0 < L j := hL_pos j
        have hap1 : 4 * L i ≤ dist (c i) (c j) := C.apart i j hij
        have hap2 : 4 * L j ≤ dist (c i) (c j) := by
          rw [dist_comm]; exact C.apart j i (Ne.symm hij)
        have hci_x0 : dist z.1 (c i) ≤ L i := by
          rw [← hzx]
          exact CriticalFourierDisk.Examples.place_dist (c i) (hL_pos i) hx_norm
        have hcj_y0 : dist y₀ (c j) ≤ L j :=
          CriticalFourierDisk.Examples.place_dist (c j) (hL_pos j) ((V j).placed.right u hu)
        have hci_x' : dist (c i) (addNoise (δ i) z) ≤ (5 / 4 : ℝ) * L i := by
          have htri := dist_triangle (c i) z.1 (addNoise (δ i) z)
          rw [dist_comm (c i) z.1] at htri
          linarith [hδ_le_quarter_L i]
        have hcj_y' : dist (y₀ + δ j • w₂.val) (c j) ≤ (5 / 4 : ℝ) * L j := by
          have htri := dist_triangle (y₀ + δ j • w₂.val) y₀ (c j)
          rw [dist_comm _ y₀] at htri
          linarith [hδ_le_quarter_L j]
        have htri_main : dist (c i) (c j) ≤
            dist (c i) (addNoise (δ i) z) +
              dist (addNoise (δ i) z) (y₀ + δ j • w₂.val) +
              dist (y₀ + δ j • w₂.val) (c j) := by
          have h1 := dist_triangle (c i) (addNoise (δ i) z) (c j)
          have h2 := dist_triangle (addNoise (δ i) z) (y₀ + δ j • w₂.val) (c j)
          linarith
        have hvL : v₀ * t i ≤ L i := by
          rw [← hv₀t_eq i]
          exact mul_le_of_le_one_right (hL_pos i).le
            ((mul_le_of_le_one_left (hs_pos i).le hσ_le1).trans (hs_le1 i))
        unfold u₀
        linarith
  -- Deduce `κ * g N ≤ μ.real F_N ≤ distTail η (u₀ * t N)`
  have hμ_ge : ENNReal.ofReal (κ * g N) ≤ μ F_N := by
    have hcum : ∑ i ∈ range (N + 1), increment g' i = κ * g N := by
      rw [cumulative g' N]
    rw [← hcum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hA'.positive i)]
    calc
      ∑ i ∈ range (N + 1), ENNReal.ofReal (increment g' i)
        = ∑ i ∈ range (N + 1), ENNReal.ofReal (increment g' i) * P i F_N := by
            refine sum_congr rfl fun i hi => ?_
            rw [hPi_FN i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_one]
      _ ≤ ∑' i, ENNReal.ofReal (increment g' i) * P i F_N :=
            ENNReal.sum_le_tsum (range (N + 1))
      _ = pieces g' P F_N := by
            simp [pieces, Measure.sum_apply _ hFN_meas]
      _ ≤ μ F_N := by
            unfold μ mix
            exact le_self_add
  have hη_ge : μ F_N ≤ η {z | u₀ * t N ≤ dist z.1 z.2} := by
    have hfst : η (Prod.fst ⁻¹' F_N) = μ F_N := by
      rw [← Measure.fst_apply hFN_meas, hη_l]
    rw [← hfst]
    rw [← hη_r] at hν_YN
    apply measure_mono_ae
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hν_YN] with z hz hzf
    exact hz z.1 hzf
  have hfin : η {z | u₀ * t N ≤ dist z.1 z.2} ≠ ⊤ := measure_ne_top η _
  have htoReal := ENNReal.toReal_mono hfin (hμ_ge.trans hη_ge)
  rwa [ENNReal.toReal_ofReal (mul_nonneg hκ_pos.le (A.nn N))] at htoReal


/-- Unconditional `1`-Wasserstein lower bound for all `M : Budget 0 b` (`0 ≤ b`, `d ≥ 1`). -/
theorem first_transport_lower_zero (d : ℕ) [NeZero d] {b : ℝ} (hb : 0 ≤ b) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ M : Budget 0 b,
      ∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
        ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
          η.fst = μ → η.snd = ν →
          Integrable (fun z => dist z.1 z.2) η ∧
          c₁ * firstModulus M d le_rfl ≤ ∫ z, dist z.1 z.2 ∂η := by
  obtain ⟨κ, u₀, hκ_pos, hκ_le1, hu₀_pos, hu₀_le1, hlow₀⟩ := lower₀ d hb
  let c₁ := (1 / 4 : ℝ) * κ * (u₀ / √2)
  have hc₁_pos : 0 < c₁ := by unfold c₁; positivity
  have hc₁_le1 : c₁ ≤ 1 := by
    have hsqrt2 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hu_div : u₀ / √2 ≤ 1 := (div_le_one (by positivity)).mpr (hu₀_le1.trans hsqrt2)
    have hprod : κ * (u₀ / √2) ≤ 1 := (mul_le_of_le_one_left (by positivity) hκ_le1).trans hu_div
    unfold c₁
    linarith
  refine ⟨c₁, hc₁_pos, hc₁_le1, fun M => ?_⟩
  let k := criticalIndex₀ M d le_rfl
  let S := √(∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  let Φ_lin : ℝ → ℝ := fun r => max 0 r
  have hΦ_mono : Monotone Φ_lin := fun _ _ h => max_le_max_left 0 h
  have hΦ_zero : Φ_lin 0 = 0 := by simp [Φ_lin]
  have hΦ_dist : ∀ z : Space d × Space d, Φ_lin (dist z.1 z.2) = dist z.1 z.2 :=
    fun _ => max_eq_right dist_nonneg
  by_cases hcase : S ≤ dyadic k
  · -- Threshold-dominated case: `firstModulus ≤ 2 * dyadic k`
    let g_thr : ℕ → ℝ := fun i => if k ≤ i then (1 / √2 : ℝ) else 0
    have hadm_thr : Admissible M d dyadic g_thr := by
      refine ⟨fun i => by unfold g_thr; split_ifs <;> positivity,
        fun i j hij => by
          unfold g_thr; split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso; exact h2 (h1.trans hij)
          · positivity
          · exact le_rfl,
        fun i => by
          unfold g_thr; split_ifs
          · have hsqrt2 : (1 : ℝ) ≤ √2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
            exact div_le_one_of_le₀ hsqrt2 (by positivity)
          · norm_num,
        fun N => ?_⟩
      by_cases hkN : k ≤ N
      · have hsplit : (range (N + 1)).filter (fun i => k ≤ i) = Finset.Icc k N := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        calc
          ∑ i ∈ range (N + 1), (M.weight d (dyadic i) * g_thr i) ^ 2
            = ∑ i ∈ range (N + 1),
                (if k ≤ i then (1 / 2 : ℝ) * (M.weight d (dyadic i)) ^ 2 else 0) := by
                refine sum_congr rfl fun i _ => ?_
                unfold g_thr
                split_ifs
                · rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
                · simp
          _ = (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc k N, (M.weight d (dyadic i)) ^ 2 := by
                rw [← Finset.sum_filter, hsplit, Finset.mul_sum]
          _ ≤ (1 / 2 : ℝ) * (2 * (M.weight d (dyadic k)) ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_weight_dyadic_sq_le₀ M d k N) (by norm_num)
          _ = (M.weight d (dyadic k)) ^ 2 := by ring
          _ ≤ 1 := by
                have hwk := weight_criticalIndex₀_le_one M d le_rfl
                have hpos := (M.weight_pos d (dyadic_pos k)).le
                nlinarith
      · have hzero : ∀ i ∈ range (N + 1), (M.weight d (dyadic i) * g_thr i) ^ 2 = 0 := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hnot : ¬ k ≤ i := by omega
          simp [g_thr, hnot]
        rw [Finset.sum_eq_zero hzero]
        norm_num
    obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, htails⟩ :=
      hlow₀ M dyadic g_thr grid_dyadic hadm_thr
    refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, fun η hη hl hr => ?_⟩
    have : IsProbabilityMeasure η := hη
    have hint := integrable_cost_of_inside hμ_in hν_in hl hr hΦ_mono hΦ_zero
    have hint' : Integrable (fun z => dist z.1 z.2) η := by simpa [hΦ_dist] using hint
    refine ⟨hint', ?_⟩
    have htail_k := htails η hη hl hr k
    have hgk : g_thr k = 1 / √2 := by simp [g_thr]
    rw [hgk] at htail_k
    have hmarkov : (u₀ * dyadic k) * distTail η (u₀ * dyadic k) ≤ ∫ z, dist z.1 z.2 ∂η := by
      rw [← integral_indicator_dist (u₀ * dyadic k) (u₀ * dyadic k)]
      refine integral_mono (integrable_indicator_dist _ _) hint' fun z => ?_
      by_cases hz : u₀ * dyadic k ≤ dist z.1 z.2
      · simp [hz]
      · simp [hz, dist_nonneg]
    have hmod_le : firstModulus M d le_rfl ≤ 2 * dyadic k := by
      unfold firstModulus; change dyadic k + S ≤ 2 * dyadic k; linarith
    calc
      c₁ * firstModulus M d le_rfl ≤ c₁ * (2 * dyadic k) :=
        mul_le_mul_of_nonneg_left hmod_le hc₁_pos.le
      _ = (1 / 2 : ℝ) * ((u₀ * dyadic k) * (κ * (1 / √2))) := by unfold c₁; ring
      _ ≤ (u₀ * dyadic k) * (κ * (1 / √2)) := by
        have : 0 ≤ (u₀ * dyadic k) * (κ * (1 / √2)) := by
          have := dyadic_pos k; positivity
        linarith
      _ ≤ (u₀ * dyadic k) * distTail η (u₀ * dyadic k) :=
        mul_le_mul_of_nonneg_left htail_k (mul_nonneg hu₀_pos.le (dyadic_pos k).le)
      _ ≤ ∫ z, dist z.1 z.2 ∂η := hmarkov
  · -- Sum-dominated case: `dyadic k < S` (`0 < S`, `firstModulus ≤ 2 * S`)
    push Not at hcase
    have hS_pos : 0 < S := (dyadic_pos k).trans hcase
    let h_seq : ℕ → ℝ := fun i =>
      if i < k then (1 / √2 : ℝ) * dyadic i / (S * (M.weight d (dyadic i)) ^ 2) else 0
    have hh_nn : ∀ i, 0 ≤ h_seq i := by
      intro i; unfold h_seq; split_ifs
      · have := dyadic_pos i; have := M.weight_pos d (dyadic_pos i); positivity
      · exact le_rfl
    have hh_unit : ∀ i, h_seq i ≤ 1 := by
      intro i; unfold h_seq; split_ifs with hik
      · have hterm_le : dyadic i / M.weight d (dyadic i) ≤ S := by
          have hsq : (dyadic i / M.weight d (dyadic i)) ^ 2 ≤ S ^ 2 := by
            unfold S
            rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
            exact Finset.single_le_sum
              (f := fun j => (dyadic j / M.weight d (dyadic j)) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hik)
          exact le_of_sq_le_sq hsq hS_pos.le
        have hwi_gt1 : 1 < M.weight d (dyadic i) := one_lt_weight_of_lt_criticalIndex₀ hik
        have hsqrt2 : (1 : ℝ) ≤ √2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have h1 : (1 / √2 : ℝ) * dyadic i / (S * (M.weight d (dyadic i)) ^ 2) =
            (1 / √2) * ((dyadic i / M.weight d (dyadic i)) / S) * (1 / M.weight d (dyadic i)) := by
          field_simp
        rw [h1]
        have hw_pos : 0 < M.weight d (dyadic i) := M.weight_pos d (dyadic_pos i)
        have hdy_pos : 0 < dyadic i := dyadic_pos i
        have hf1 : (1 / √2 : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt2 (by positivity)
        have hf2 : (dyadic i / M.weight d (dyadic i)) / S ≤ 1 :=
          (div_le_one hS_pos).mpr hterm_le
        have hf3 : 1 / M.weight d (dyadic i) ≤ 1 :=
          div_le_one_of_le₀ hwi_gt1.le hw_pos.le
        exact (mul_le_of_le_one_right (by positivity) hf3).trans
          ((mul_le_of_le_one_right (by positivity) hf2).trans hf1)
      · norm_num
    have hh_sq : ∀ N, ∑ i ∈ range (N + 1), (M.weight d (dyadic i) * h_seq i) ^ 2 ≤ 1 / 2 := by
      intro N
      have hterm : ∀ i ∈ range (N + 1),
          (M.weight d (dyadic i) * h_seq i) ^ 2 ≤
          if i < k then (1 / (2 * S ^ 2)) * (dyadic i / M.weight d (dyadic i)) ^ 2 else 0 := by
        intro i _
        unfold h_seq
        split_ifs
        · apply le_of_eq
          have hw_ne : M.weight d (dyadic i) ≠ 0 := (M.weight_pos d (dyadic_pos i)).ne'
          have hS_ne : S ≠ 0 := hS_pos.ne'
          have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp
          rw [hsq2]
          ring
        · simp
      refine (sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter]
      have hsub : (range (N + 1)).filter (fun i => i < k) ⊆ range k := by
        intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
      calc
        ∑ i ∈ (range (N + 1)).filter (fun i => i < k),
            (1 / (2 * S ^ 2)) * (dyadic i / M.weight d (dyadic i)) ^ 2
          ≤ ∑ i ∈ range k, (1 / (2 * S ^ 2)) * (dyadic i / M.weight d (dyadic i)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (1 / (2 * S ^ 2)) * S ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            unfold S
            exact (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
        _ = 1 / 2 := by
            have := hS_pos.ne'; field_simp
    obtain ⟨hadm_rm, hg_ge⟩ := runningMax_admissible₀ M d hh_nn hh_unit hh_sq
    let g_rm := fun j : ℕ => (range (j + 1)).sup' (range_succ_nonempty j) h_seq
    obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, htails⟩ :=
      hlow₀ M dyadic g_rm grid_dyadic hadm_rm
    refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, fun η hη hl hr => ?_⟩
    have : IsProbabilityMeasure η := hη
    have hint := integrable_cost_of_inside hμ_in hν_in hl hr hΦ_mono hΦ_zero
    have hint' : Integrable (fun z => dist z.1 z.2) η := by simpa [hΦ_dist] using hint
    refine ⟨hint', ?_⟩
    let s₀ := (1 / 2 : ℝ) * u₀
    have hs₀_nn : 0 ≤ s₀ := by unfold s₀; positivity
    have htele : ∑ i ∈ range k, (s₀ * dyadic i) * distTail η (u₀ * dyadic i) ≤
        ∫ z, dist z.1 z.2 ∂η := by
      have hpt_tele : ∀ z : Space d × Space d,
          ∑ i ∈ range k,
            ({w : Space d × Space d | 2 * s₀ * dyadic i ≤ dist w.1 w.2}.indicator
              (fun _ => Φ_lin (2 * s₀ * dyadic i) - Φ_lin (s₀ * dyadic i)) z) ≤
          dist z.1 z.2 := by
        intro z
        have h1 := monotone_telescope_lower hΦ_mono hΦ_zero hs₀_nn z k
        rw [hΦ_dist] at h1
        have hnn_k : 0 ≤ ({w : Space d × Space d | 2 * s₀ * dyadic k ≤ dist w.1 w.2}.indicator
            (fun _ => Φ_lin (2 * s₀ * dyadic k)) z) :=
          indicator_nonneg (fun _ _ => le_max_left 0 _) z
        linarith
      have hint_sum := integral_mono
        (integrable_finsetSum _ fun i _ => integrable_indicator_dist _ _) hint' hpt_tele
      rw [integral_finsetSum _ fun i _ => integrable_indicator_dist _ _] at hint_sum
      refine le_trans (le_of_eq ?_) hint_sum
      refine sum_congr rfl fun i _ => ?_
      rw [integral_indicator_dist]
      have h2s₀ : 2 * s₀ = u₀ := by unfold s₀; ring
      have hΦ1 : Φ_lin (2 * s₀ * dyadic i) = 2 * s₀ * dyadic i :=
        max_eq_right (by have := dyadic_pos i; positivity)
      have hΦ2 : Φ_lin (s₀ * dyadic i) = s₀ * dyadic i :=
        max_eq_right (by have := dyadic_pos i; positivity)
      rw [hΦ1, hΦ2, show 2 * s₀ * dyadic i - s₀ * dyadic i = s₀ * dyadic i by ring,
        show 2 * s₀ * dyadic i = u₀ * dyadic i by rw [h2s₀]]
    have hsum_ge : (1 / 2 : ℝ) * u₀ * κ * (1 / √2) * S ≤
        ∑ i ∈ range k, (s₀ * dyadic i) * distTail η (u₀ * dyadic i) := by
      have hterm : ∀ i ∈ range k,
          ((1 / 2 : ℝ) * u₀ * κ * (1 / √2) / S) * (dyadic i / M.weight d (dyadic i)) ^ 2 ≤
          (s₀ * dyadic i) * distTail η (u₀ * dyadic i) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have htail_i := (mul_le_mul_of_nonneg_left (hg_ge i) hκ_pos.le).trans (htails η hη hl hr i)
        have hmul := mul_le_mul_of_nonneg_left htail_i (mul_nonneg hs₀_nn (dyadic_pos i).le)
        refine le_trans (le_of_eq ?_) hmul
        unfold h_seq s₀
        simp only [hik, ↓reduceIte]
        have hw_ne : M.weight d (dyadic i) ≠ 0 := (M.weight_pos d (dyadic_pos i)).ne'
        have hS_ne : S ≠ 0 := hS_pos.ne'
        field_simp
      refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
      rw [← Finset.mul_sum]
      have hS_sq : ∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2 = S ^ 2 :=
        (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hS_sq]
      have hS_ne : S ≠ 0 := hS_pos.ne'
      field_simp
    have hmod_le : firstModulus M d le_rfl ≤ 2 * S := by
      unfold firstModulus; change dyadic k + S ≤ 2 * S; linarith
    calc
      c₁ * firstModulus M d le_rfl ≤ c₁ * (2 * S) :=
        mul_le_mul_of_nonneg_left hmod_le hc₁_pos.le
      _ = (1 / 2 : ℝ) * u₀ * κ * (1 / √2) * S := by unfold c₁; ring
      _ ≤ ∑ i ∈ range k, (s₀ * dyadic i) * distTail η (u₀ * dyadic i) := hsum_ge
      _ ≤ ∫ z, dist z.1 z.2 ∂η := htele

/-- **Unconditional All-Weights `1`-Wasserstein Inverse-Modulus Theorem (`0 ≤ a ≤ b`, all `d ≥ 1`)**:
For every dimension `d ≥ 1` and every upper exponent `b ≥ 0`, there exist constants
`0 < c₁ ≤ 1 ≤ C₁` depending **only on `(d, b)`** such that for **every** lower exponent `0 ≤ a ≤ b`
and **every** radial Fourier discrepancy budget `M : Budget a b`:
1. Every unit-ball pair `μ, ν` satisfying the angular RMS bound `M.Spherical μ ν 1` admits a
   coupling `γ ∈ Π(μ, ν)` with `∫ dist x y dγ ≤ C₁ * firstModulus M d ha`.
2. Conversely, there exist unit-ball probability measures `μ, ν` satisfying the pointwise bound
   `M.Pointwise μ ν` such that `c₁ * firstModulus M d ha ≤ ∫ dist x y dη` for every coupling
   `η ∈ Π(μ, ν)`. -/
theorem all_weights_first_transport_modulus (d : ℕ) [NeZero d] {b : ℝ} (hb : 0 ≤ b) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ C₁ ∧
      ∀ {a : ℝ} (ha : 0 ≤ a), a ≤ b → ∀ M : Budget a b,
        (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
          Inside μ 1 → Inside ν 1 → M.Spherical μ ν 1 →
          ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
            γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2) γ ∧
            (∫ z, dist z.1 z.2 ∂γ) ≤ C₁ * firstModulus M d ha) ∧
        (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          Inside μ 1 ∧ Inside ν 1 ∧ M.Pointwise μ ν ∧
          ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
            η.fst = μ → η.snd = ν →
            Integrable (fun z => dist z.1 z.2) η ∧
            c₁ * firstModulus M d ha ≤ ∫ z, dist z.1 z.2 ∂η) := by
  obtain ⟨C₁, h1_C₁, hup⟩ := first_transport_upper_zero d hb
  obtain ⟨c₁, hc₁_pos, hc₁_le1, hlow⟩ := first_transport_lower_zero d hb
  refine ⟨c₁, C₁, hc₁_pos, hc₁_le1, h1_C₁, fun {a} ha _ M => ?_⟩
  let M₀ : Budget 0 b := M.toZero ha
  have hmod_eq : firstModulus M₀ d le_rfl = firstModulus M d ha := firstModulus_toZero M d ha
  refine ⟨fun μ ν _ _ hμ hν hS => ?_, ?_⟩
  · have hS₀ : M₀.Spherical μ ν 1 := (M.toZero_spherical ha μ ν 1).mpr hS
    obtain ⟨γ, hγ, hl, hr, hint, hle⟩ := hup M₀ μ ν hμ hν hS₀
    rw [hmod_eq] at hle
    exact ⟨γ, hγ, hl, hr, hint, hle⟩
  · obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt₀, hge⟩ := hlow M₀
    rw [hmod_eq] at hge
    exact ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt₀, hge⟩

/-! ### Critical boundary `d = 1, h = 1 / 2` and saturated `W₁`-envelope `M_δ(x) = min(2, δ x)` -/

/-- **Critical `a + d / 2 = 1` Boundary `1`-Wasserstein Theorem (`d = 1, h = 1 / 2`)**:
On `[-1, 1]` (`d = 1`) under fractional Fourier discrepancy `h = 1 / 2` (`h + d / 2 = 1`), the
worst-case `1`-Wasserstein cost has order `D √(log (1 / D))` uniformly for `0 < D ≤ 1 / 2`. -/
theorem critical_boundary_one_first_transport :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ {D : ℝ}, 0 < D → D ≤ 1 / 2 →
      (∀ (μ ν : Measure (Space 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 → FourierTransport.Angular μ ν (1 / 2) D →
        ∃ γ : Measure (Space 1 × Space 1), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2) γ ∧
          (∫ z, dist z.1 z.2 ∂γ) ≤ C₁ * D * √(Real.log (1 / D))) ∧
      (∃ (μ ν : Measure (Space 1)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ FourierTransport.Uniform μ ν (1 / 2) D ∧
        ∀ η : Measure (Space 1 × Space 1), IsProbabilityMeasure η →
          η.fst = μ → η.snd = ν →
          c₁ * D * √(Real.log (1 / D)) ≤ ∫ z, dist z.1 z.2 ∂η) := by
  obtain ⟨c₀, C₀, hc₀_pos, hc₀_le1, h1_C₀, hall⟩ :=
    all_weights_first_transport_modulus 1 (b := 1 / 2) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c_star := c₀ / √(Real.log 2)
  let C_star := C₀ * (1 / √(Real.log 2) + √(2 / Real.log 2))
  have hc_star_pos : 0 < c_star := by unfold c_star; positivity
  have hc_le_C : c_star ≤ C_star := by
    have h1 : c₀ / √(Real.log 2) ≤ C₀ * (1 / √(Real.log 2)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (hc₀_le1.trans h1_C₀) (by positivity)
    have h2 : 0 ≤ C₀ * √(2 / Real.log 2) := by positivity
    unfold c_star C_star
    linarith
  refine ⟨c_star, C_star, hc_star_pos, hc_le_C, fun {D} hD hD_half => ?_⟩
  have hh_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hh_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  let M := Budget.scaledPower hh_pos hD
  have hpc1 : (1 / 2 : ℝ) + loss 1 = 1 := by unfold FourierTransport.loss; norm_num
  let k := criticalIndex M 1 hh_pos
  have hk_eq : criticalIndex₀ M 1 hh_nn = k := criticalIndex₀_eq_criticalIndex M 1 hh_pos
  obtain ⟨hdk_low, hdk_up⟩ :=
    dyadic_criticalIndex_scaledPower_bounds hh_pos hD (hD_half.trans (by norm_num)) 1
  rw [hpc1, div_self one_ne_zero, Real.rpow_one] at hdk_low hdk_up
  change (1 / 2 : ℝ) * D ≤ dyadic k at hdk_low
  change dyadic k ≤ D at hdk_up
  have hmod_formula : firstModulus M 1 hh_nn = dyadic k + D * √(k : ℝ) := by
    unfold firstModulus
    dsimp only
    rw [hk_eq]
    congr 1
    have hterm : ∀ i ∈ range k, (dyadic i / M.weight 1 (dyadic i)) ^ 2 = D ^ 2 := by
      intro i _
      rw [Budget.scaledPower_weight hh_pos hD 1 (dyadic_pos i), hpc1, Real.rpow_one]
      have hdy_ne : dyadic i ≠ 0 := (dyadic_pos i).ne'
      have hD_ne : D ≠ 0 := hD.ne'
      field_simp
    rw [sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm (k : ℝ) (D ^ 2), Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
  have h2_le_invD : 2 ≤ 1 / D := by
    rw [le_div_iff₀ hD]; linarith
  have hlog_ge_log2 : Real.log 2 ≤ Real.log (1 / D) :=
    Real.log_le_log (by norm_num) h2_le_invD
  -- Lower bound on `firstModulus`
  have h_k_low : Real.log (1 / D) / Real.log 2 ≤ (k : ℝ) := by
    have h2k_ge : 1 / D ≤ (2 : ℝ) ^ k := by
      have hinv : (dyadic k)⁻¹ = (2 : ℝ) ^ k := by unfold dyadic; rw [inv_pow, inv_inv]
      rw [← hinv, one_div]
      exact inv_anti₀ (dyadic_pos k) hdk_up
    have hlog_le := Real.log_le_log (by positivity) h2k_ge
    rw [Real.log_pow] at hlog_le
    rwa [div_le_iff₀ hlog2_pos]
  have hmod_low : (1 / √(Real.log 2)) * D * √(Real.log (1 / D)) ≤ firstModulus M 1 hh_nn := by
    rw [hmod_formula]
    have hsqrt_k : √(Real.log (1 / D)) / √(Real.log 2) ≤ √(k : ℝ) := by
      rw [← Real.sqrt_div (hlog2_pos.le.trans hlog_ge_log2)]
      exact Real.sqrt_le_sqrt h_k_low
    have hmul := mul_le_mul_of_nonneg_left hsqrt_k hD.le
    have hrew : (1 / √(Real.log 2)) * D * √(Real.log (1 / D)) =
        D * (√(Real.log (1 / D)) / √(Real.log 2)) := by ring
    linarith [dyadic_pos k]
  -- Upper bound on `firstModulus`
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, dyadic_zero] at hdk_up
    linarith
  have h_k_up : (k : ℝ) ≤ (2 / Real.log 2) * Real.log (1 / D) := by
    have h2km1_le : (2 : ℝ) ^ (k - 1) ≤ 1 / D := by
      have hstep : 2 * dyadic k = ((2 : ℝ) ^ (k - 1))⁻¹ := by
        have hk_succ : k = (k - 1) + 1 := by omega
        nth_rw 1 [hk_succ]
        rw [two_mul_dyadic_succ]
        unfold dyadic
        rw [inv_pow]
      have hD_le : D ≤ ((2 : ℝ) ^ (k - 1))⁻¹ := by linarith [hdk_low, hstep]
      have := inv_anti₀ hD hD_le
      simpa [one_div] using this
    have hlog_km1 := Real.log_le_log (by positivity) h2km1_le
    rw [Real.log_pow] at hlog_km1
    have hcast_km1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    rw [hcast_km1] at hlog_km1
    have hk_log : (k : ℝ) * Real.log 2 ≤ 2 * Real.log (1 / D) := by
      linarith [hlog_km1, hlog_ge_log2]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith
  have hmod_up : firstModulus M 1 hh_nn ≤
      (1 / √(Real.log 2) + √(2 / Real.log 2)) * D * √(Real.log (1 / D)) := by
    rw [hmod_formula]
    have h1_le_ratio : 1 ≤ √(Real.log (1 / D)) / √(Real.log 2) :=
      (one_le_div (Real.sqrt_pos.mpr hlog2_pos)).mpr (Real.sqrt_le_sqrt hlog_ge_log2)
    have hdk_bound : dyadic k ≤ (1 / √(Real.log 2)) * D * √(Real.log (1 / D)) := by
      calc
        dyadic k ≤ D * 1 := by linarith [hdk_up]
        _ ≤ D * (√(Real.log (1 / D)) / √(Real.log 2)) :=
            mul_le_mul_of_nonneg_left h1_le_ratio hD.le
        _ = (1 / √(Real.log 2)) * D * √(Real.log (1 / D)) := by ring
    have hsqrt_k_up : √(k : ℝ) ≤ √(2 / Real.log 2) * √(Real.log (1 / D)) := by
      refine (Real.sqrt_le_sqrt h_k_up).trans_eq ?_
      exact Real.sqrt_mul (by positivity) _
    have hsum_bound : D * √(k : ℝ) ≤ √(2 / Real.log 2) * D * √(Real.log (1 / D)) := by
      have := mul_le_mul_of_nonneg_left hsqrt_k_up hD.le
      linarith
    linarith
  obtain ⟨hup_M, hlow_M⟩ := hall hh_nn le_rfl M
  refine ⟨?_, ?_⟩
  · intro μ ν _ _ hμ hν hAng
    have hSph : M.Spherical μ ν 1 := ⟨zero_le_one, fun ξ => by
      simpa only [M, Budget.scaledPower, one_mul] using hAng.bound ξ⟩
    obtain ⟨γ, hγ, hl, hr, hint, hle⟩ := hup_M μ ν hμ hν hSph
    refine ⟨γ, hγ, hl, hr, hint, hle.trans ?_⟩
    have := mul_le_mul_of_nonneg_left hmod_up (zero_le_one.trans h1_C₀)
    unfold C_star
    linarith
  · obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, hge⟩ := hlow_M
    have hUnif : FourierTransport.Uniform μ ν (1 / 2) D :=
      ⟨hD.le, fun ξ => by simpa only [M, Budget.scaledPower] using hpt ξ⟩
    refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hUnif, fun η hη hl hr => ?_⟩
    obtain ⟨_, hη_ge⟩ := hge η hη hl hr
    have hmul := mul_le_mul_of_nonneg_left hmod_low hc₀_pos.le
    calc
      c_star * D * √(Real.log (1 / D))
        = c₀ * ((1 / √(Real.log 2)) * D * √(Real.log (1 / D))) := by unfold c_star; ring
      _ ≤ c₀ * firstModulus M 1 hh_nn := hmul
      _ ≤ ∫ z, dist z.1 z.2 ∂η := hη_ge

/-- Saturated `W₁`-ball Fourier discrepancy envelope `M_δ(x) = max(0, min(2, δ x))` (`Budget 0 1`),
which satisfies `M_δ(‖ξ‖) = min(2, δ ‖ξ‖)` for all `ξ : Space d`. Note `a = 0` is essential
because `M_δ(x) = 2` is constant for all `x ≥ 2 / δ`. -/
def Budget.saturated {δ : ℝ} (hδ : 0 < δ) : Budget 0 1 where
  value x := max 0 (min 2 (δ * x))
  zero := by simp
  pos hx := lt_max_of_lt_right (lt_min (by norm_num) (mul_pos hδ hx))
  lower _ hxy := by
    simp only [Real.rpow_zero, mul_one]
    exact max_le_max_left 0 (min_le_min_left 2 (mul_le_mul_of_nonneg_left hxy hδ.le))
  upper {x y} hx hxy := by
    have hy : 0 < y := hx.trans_le hxy
    simp only [Real.rpow_one]
    rw [max_eq_right (le_min (by norm_num) (mul_nonneg hδ.le hy.le)),
      max_eq_right (le_min (by norm_num) (mul_nonneg hδ.le hx.le)),
      min_mul_of_nonneg 2 (δ * x) hy.le]
    refine le_min ?_ ?_
    · exact (mul_le_mul_of_nonneg_right (min_le_left 2 _) hx.le).trans
        (mul_le_mul_of_nonneg_left hxy (by norm_num))
    · refine (mul_le_mul_of_nonneg_right (min_le_right 2 _) hx.le).trans_eq ?_
      ring

lemma Budget.saturated_value_of_nonneg {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) :
    (Budget.saturated hδ).value x = min 2 (δ * x) :=
  max_eq_right (le_min (by norm_num) (mul_nonneg hδ.le hx))

private lemma sum_pow_le_pow_of_two_le {R : ℝ} (hR : 2 ≤ R) (k : ℕ) :
    ∑ i ∈ range k, R ^ i ≤ R ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hRk : 0 ≤ R ^ k := pow_nonneg (by linarith) k
    nlinarith

/-- **All-Dimensional Saturated `W₁`-Envelope Theorem (`Θ(δ^(2 / (d + 2)))` for all `d ≥ 1`)**:
For every dimension `d ≥ 1`, under the saturated `W₁`-ball Fourier discrepancy envelope
`min(2, δ ‖ξ‖)` (`0 < δ ≤ 1`), the worst-case `1`-Wasserstein transport distance on the closed
Euclidean unit ball has sharp order `δ^(2 / (d + 2))` (generalizing the `d = 1` exponent `2 / 3`
of Slipantschuk, Herwig, Junge, and Koltai, `arXiv:2612.02649`, Main Theorem 2(c), to every
dimension `d ≥ 1`). -/
theorem saturated_envelope_first_transport (d : ℕ) [NeZero d] :
    ∃ c_sat C_sat : ℝ, 0 < c_sat ∧ c_sat ≤ C_sat ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Inside μ 1 → Inside ν 1 →
        (∀ ξ, (∫ g, error μ ν (turn g ξ) ^ 2 ∂orthHaar d) ≤ (min 2 (δ * ‖ξ‖)) ^ 2) →
        ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
          γ.fst = μ ∧ γ.snd = ν ∧ Integrable (fun z => dist z.1 z.2) γ ∧
          (∫ z, dist z.1 z.2 ∂γ) ≤ C_sat * δ ^ ((2 : ℝ) / ((d : ℝ) + 2))) ∧
      (∃ (μ ν : Measure (Space d)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧ (∀ ξ, error μ ν ξ ≤ min 2 (δ * ‖ξ‖)) ∧
        ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η →
          η.fst = μ → η.snd = ν →
          Integrable (fun z => dist z.1 z.2) η ∧
          c_sat * δ ^ ((2 : ℝ) / ((d : ℝ) + 2)) ≤ ∫ z, dist z.1 z.2 ∂η) := by
  obtain ⟨c₀, C₀, hc₀_pos, hc₀_le1, h1_C₀, hall⟩ :=
    all_weights_first_transport_modulus d (b := 1) zero_le_one
  let c_sat := (1 / 2 : ℝ) * c₀
  let C_sat := C₀ * (1 + (2 : ℝ) ^ loss d)
  have hc_sat_pos : 0 < c_sat := by unfold c_sat; positivity
  have hc_le_C : c_sat ≤ C_sat := by
    have h2l : (0 : ℝ) ≤ (2 : ℝ) ^ loss d := by positivity
    have h0 : c₀ ≤ C₀ := hc₀_le1.trans h1_C₀
    unfold c_sat C_sat
    nlinarith
  refine ⟨c_sat, C_sat, hc_sat_pos, hc_le_C, fun {δ} hδ hδ1 => ?_⟩
  let M := Budget.saturated hδ
  let q := 1 + loss d
  have hq_pos : 0 < q := add_pos zero_lt_one (loss_pos d)
  have hexp_eq : 1 / q = (2 : ℝ) / ((d : ℝ) + 2) := by
    unfold q FourierTransport.loss
    have hd2 : ((d : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  let k := criticalIndex₀ M d le_rfl
  -- Exact characterization of `M.weight d (dyadic i)`
  have hwk_iff : ∀ i : ℕ, M.weight d (dyadic i) ≤ 1 ↔ (dyadic i) ^ q ≤ δ := by
    intro i
    have hval := Budget.saturated_value_of_nonneg hδ (inv_nonneg.mpr (dyadic_pos i).le)
    rw [Budget.weight, div_le_one (M.pos (inv_pos.mpr (dyadic_pos i))), hval, le_min_iff]
    have hle2 : (dyadic i) ^ loss d ≤ 2 :=
      (Real.rpow_le_one (dyadic_pos i).le (dyadic_le_one i) (loss_pos d).le).trans (by norm_num)
    have hpow_q : (dyadic i) ^ q = dyadic i * (dyadic i) ^ loss d := by
      unfold q
      rw [Real.rpow_add (dyadic_pos i), Real.rpow_one]
    constructor
    · rintro ⟨_, h2⟩
      rw [hpow_q]
      have := mul_le_mul_of_nonneg_left h2 (dyadic_pos i).le
      rwa [← mul_assoc, mul_comm (dyadic i) δ, mul_assoc,
        mul_inv_cancel₀ (dyadic_pos i).ne', mul_one] at this
    · intro hq_le
      refine ⟨hle2, ?_⟩
      rw [hpow_q] at hq_le
      have := mul_le_mul_of_nonneg_right hq_le (inv_nonneg.mpr (dyadic_pos i).le)
      rwa [mul_right_comm, mul_inv_cancel₀ (dyadic_pos i).ne', one_mul] at this
  have hdk_up : dyadic k ≤ δ ^ (1 / q) := by
    have h1 := (hwk_iff k).mp (weight_criticalIndex₀_le_one M d le_rfl)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (dyadic_pos k).le q) h1 (one_div_nonneg.mpr hq_pos.le)
    rwa [← Real.rpow_mul (dyadic_pos k).le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h2
  have hdk_low : (1 / 2 : ℝ) * δ ^ (1 / q) ≤ dyadic k := by
    by_cases hk0 : k = 0
    · rw [hk0, dyadic_zero]
      have h1 : δ ^ (1 / q) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (one_div_nonneg.mpr hq_pos.le)
      linarith
    · have hk1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one
      have hgt : ¬ M.weight d (dyadic (k - 1)) ≤ 1 :=
        not_le.mpr (one_lt_weight_of_lt_criticalIndex₀ hk1)
      have hgt_q : δ < (dyadic (k - 1)) ^ q := lt_of_not_ge (mt (hwk_iff (k - 1)).mpr hgt)
      have hstep : dyadic (k - 1) = 2 * dyadic k := by
        have hk_succ : k = (k - 1) + 1 := by omega
        nth_rw 2 [hk_succ]
        rw [two_mul_dyadic_succ]
      rw [hstep] at hgt_q
      have h1 := Real.rpow_le_rpow hδ.le hgt_q.le (one_div_nonneg.mpr hq_pos.le)
      rw [← Real.rpow_mul (by have := dyadic_pos k; positivity),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1
      linarith
  have hmod_low : (1 / 2 : ℝ) * δ ^ ((2 : ℝ) / ((d : ℝ) + 2)) ≤ firstModulus M d le_rfl := by
    rw [← hexp_eq]
    exact hdk_low.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hmod_up : firstModulus M d le_rfl ≤
      (1 + (2 : ℝ) ^ loss d) * δ ^ ((2 : ℝ) / ((d : ℝ) + 2)) := by
    rw [← hexp_eq]
    unfold firstModulus
    change dyadic k + √(∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2) ≤ _
    have hsum_le : ∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2 ≤
        δ ^ 2 * ((2 : ℝ) ^ d) ^ k := by
      have hterm : ∀ i ∈ range k,
          (dyadic i / M.weight d (dyadic i)) ^ 2 ≤ δ ^ 2 * ((2 : ℝ) ^ d) ^ i := by
        intro i _
        have hval := Budget.saturated_value_of_nonneg hδ (inv_nonneg.mpr (dyadic_pos i).le)
        have hbase : dyadic i / M.weight d (dyadic i) ≤ δ / (dyadic i) ^ loss d := by
          rw [Budget.weight, div_div_eq_mul_div, hval]
          apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (dyadic_pos i).le _)
          calc
            dyadic i * min 2 (δ * (dyadic i)⁻¹) ≤ dyadic i * (δ * (dyadic i)⁻¹) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (dyadic_pos i).le
            _ = δ := by
              rw [mul_left_comm, mul_inv_cancel₀ (dyadic_pos i).ne', mul_one]
        have hnn : 0 ≤ dyadic i / M.weight d (dyadic i) :=
          div_nonneg (dyadic_pos i).le (M.weight_pos d (dyadic_pos i)).le
        refine (pow_le_pow_left₀ hnn hbase 2).trans_eq ?_
        have hd_pow : ((dyadic i) ^ loss d) ^ 2 = (((2 : ℝ) ^ d) ^ i)⁻¹ := by
          unfold dyadic FourierTransport.loss
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          have hexp : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast, pow_right_comm, inv_pow, inv_pow]
        rw [div_pow, hd_pow, div_inv_eq_mul]
      refine (sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_pow_le_pow_of_two_le ?_ k) (sq_nonneg δ)
      have hd1 : 1 ≤ d := NeZero.pos d
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
    have hsqrt_le : √(∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2) ≤
        (2 : ℝ) ^ loss d * δ ^ (1 / q) := by
      have h2dk_pow : ((2 : ℝ) ^ d) ^ k = ((1 / (dyadic k) ^ loss d)) ^ 2 := by
        unfold dyadic FourierTransport.loss
        rw [one_div, inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        have hexp : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast, pow_right_comm, inv_pow, inv_pow, inv_inv]
      rw [h2dk_pow] at hsum_le
      have h1 : √(∑ i ∈ range k, (dyadic i / M.weight d (dyadic i)) ^ 2) ≤
          δ / (dyadic k) ^ loss d := by
        refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
        have hinv_nn : 0 ≤ 1 / (dyadic k) ^ loss d :=
          one_div_nonneg.mpr (Real.rpow_nonneg (dyadic_pos k).le _)
        rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le,
          Real.sqrt_sq hinv_nn]
        ring
      refine h1.trans ?_
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (dyadic_pos k) _)]
      have h2dk : δ ^ (1 / q) ≤ 2 * dyadic k := by linarith [hdk_low]
      have hpow_le : (δ ^ (1 / q)) ^ loss d ≤ (2 * dyadic k) ^ loss d :=
        Real.rpow_le_rpow (by positivity) h2dk (loss_pos d).le
      rw [Real.mul_rpow (by norm_num) (dyadic_pos k).le, ← Real.rpow_mul hδ.le] at hpow_le
      have hexp_sum : 1 / q + (1 / q) * loss d = 1 := by
        have hq_ne : q ≠ 0 := hq_pos.ne'
        calc
          1 / q + (1 / q) * loss d = (1 + loss d) / q := by ring
          _ = q / q := rfl
          _ = 1 := div_self hq_ne
      calc
        δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
        _ = δ ^ (1 / q + (1 / q) * loss d) := by rw [hexp_sum]
        _ = δ ^ (1 / q) * δ ^ ((1 / q) * loss d) := Real.rpow_add hδ _ _
        _ ≤ δ ^ (1 / q) * ((2 : ℝ) ^ loss d * (dyadic k) ^ loss d) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 : ℝ) ^ loss d * δ ^ (1 / q) * (dyadic k) ^ loss d := by ring
    rw [add_mul, one_mul]
    exact add_le_add hdk_up hsqrt_le
  obtain ⟨hup_M, hlow_M⟩ := hall le_rfl zero_le_one M
  refine ⟨?_, ?_⟩
  · intro μ ν _ _ hμ hν hAng
    have hSph : M.Spherical μ ν 1 := ⟨zero_le_one, fun ξ => by
      simpa only [M, one_mul, Budget.saturated_value_of_nonneg hδ (norm_nonneg ξ)] using hAng ξ⟩
    obtain ⟨γ, hγ, hl, hr, hint, hle⟩ := hup_M μ ν hμ hν hSph
    refine ⟨γ, hγ, hl, hr, hint, hle.trans ?_⟩
    have := mul_le_mul_of_nonneg_left hmod_up (zero_le_one.trans h1_C₀)
    unfold C_sat
    linarith
  · obtain ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt, hge⟩ := hlow_M
    have hpt' : ∀ ξ, error μ ν ξ ≤ min 2 (δ * ‖ξ‖) := fun ξ => by
      simpa only [M, Budget.saturated_value_of_nonneg hδ (norm_nonneg ξ)] using hpt ξ
    refine ⟨μ, ν, hμ_p, hν_p, hμ_in, hν_in, hpt', fun η hη hl hr => ?_⟩
    obtain ⟨hint, hη_ge⟩ := hge η hη hl hr
    refine ⟨hint, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hmod_low hc₀_pos.le
    calc
      c_sat * δ ^ ((2 : ℝ) / ((d : ℝ) + 2))
        = c₀ * ((1 / 2 : ℝ) * δ ^ ((2 : ℝ) / ((d : ℝ) + 2))) := by unfold c_sat; ring
      _ ≤ c₀ * firstModulus M d le_rfl := hmul
      _ ≤ ∫ z, dist z.1 z.2 ∂η := hη_ge

end TruthMines.FourierTail
