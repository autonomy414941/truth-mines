module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.Unramified
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Basic
import all TruthMines.Core.NumberTheory.Arith.Thesis.TrivialFunctionalEquation

/-!
# Local spherical Größencharakter integrals

Local smoothness, the unramified Euler factors, standard Tate test functions and the local-to-global unfolding for the existing normalized spherical characters.
-/

open Finset Filter MeasureTheory Set NumberField
open scoped Classical Topology ComplexConjugate FourierTransform

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open TruthMines.Core.NumberTheory

/-- The unit circle `S¹ ⊂ ℂ` has no small subgroups: any element of norm `1` whose positive
powers all have real part `≥ 1/2` equals `1`. -/
private lemma no_small_subgroups_circle {z : ℂ} (hz : ‖z‖ = 1)
    (hre : ∀ n : ℕ, (1 / 2 : ℝ) ≤ (z ^ n).re) : z = 1 := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    simpa [Complex.normSq_apply, sq] using h1
  have him_not_pos : ∀ w : ℂ, ‖w‖ = 1 → (∀ n : ℕ, (1 / 2 : ℝ) ≤ (w ^ n).re) → ¬ 0 < w.im := by
    intro w hw hw_re hw_im
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
      simpa [Complex.normSq_apply, sq] using h1
    have hw_re1 : (1 / 2 : ℝ) ≤ w.re := by simpa using hw_re 1
    have hw_re_pos : 0 < w.re := by linarith
    have hw_re_lt : w.re < 1 := by
      nlinarith [sq_pos_of_pos hw_im]
    have him_pow_pos : ∀ n : ℕ, 1 ≤ n → 0 < (w ^ n).im := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simpa using hw_im
        · rw [pow_succ, Complex.mul_im]
          have h1 : 0 < (w ^ k).re := lt_of_lt_of_le (by norm_num) (hw_re k)
          have h2 : 0 < (w ^ k).im := ih hk_pos
          positivity
    have hre_pow_le : ∀ n : ℕ, 1 ≤ n → (w ^ n).re ≤ w.re ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simp
        · rw [pow_succ, pow_succ, Complex.mul_re]
          have him_k : 0 < (w ^ k).im := him_pow_pos k hk_pos
          have hsub : (w ^ k).re * w.re - (w ^ k).im * w.im ≤ (w ^ k).re * w.re := by
            nlinarith
          exact hsub.trans (mul_le_mul_of_nonneg_right (ih hk_pos) hw_re_pos.le)
    have htend : Tendsto (fun n : ℕ => w.re ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hw_re_pos.le hw_re_lt
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (eventually_ge_atTop 1) |>.exists
    linarith [hw_re N, hre_pow_le N hN.2, hN.1]
  have him0 : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · exfalso
      refine him_not_pos (conj z) (by rw [Complex.norm_conj, hz]) (fun n => ?_) (by simp [hneg])
      rw [← map_pow, Complex.conj_re]
      exact hre n
    · exact hzero
    · exact (him_not_pos z hz hre hpos).elim
  have hre1_ge : (1 / 2 : ℝ) ≤ z.re := by simpa using hre 1
  have hre1 : z.re = 1 := by nlinarith
  exact Complex.ext hre1 him0

namespace SphericalGrossenchar

variable {F : Type*} [Field F] [NumberField F]

@[ext]
lemma ext {ψ₁ ψ₂ : SphericalGrossenchar F} (h : ∀ t : Idele F, ψ₁ t = ψ₂ t) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h

@[simp] lemma apply_toHom (ψ : SphericalGrossenchar F) (t : Idele F) : ψ.toHom t = ψ t := rfl

lemma apply_single_inf' (ψ : SphericalGrossenchar F) (w : InfinitePlace F)
    (z : (Place.inf w).Completionˣ) :
    ψ (Idele.single (.inf w) z) =
      ((Place.inf w).moduleCharacter z : ℂ) ^ (Complex.I * (ψ.archFreq w : ℂ)) :=
  ψ.apply_single_inf w z

@[simp] lemma apply_diag (ψ : SphericalGrossenchar F) (x : Fˣ) : ψ (Idele.diag x) = 1 :=
  ψ.map_diag x

@[simp] lemma norm_apply (ψ : SphericalGrossenchar F) (t : Idele F) : ‖ψ t‖ = 1 :=
  ψ.norm_eq_one t

lemma ne_zero (ψ : SphericalGrossenchar F) (t : Idele F) : ψ t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [ψ.norm_apply]; exact one_ne_zero)

@[fun_prop]
lemma continuous (ψ : SphericalGrossenchar F) : Continuous ψ := ψ.continuous_toHom


instance : Inv (SphericalGrossenchar F) where
  inv ψ :=
    { toHom :=
        { toFun := fun t => (ψ t)⁻¹
          map_one' := by simp
          map_mul' := fun a b => by rw [map_mul, mul_inv] }
      continuous_toHom := ψ.continuous.inv₀ ψ.ne_zero
      norm_eq_one := fun t => by
        change ‖(ψ t)⁻¹‖ = 1
        rw [norm_inv, ψ.norm_apply, inv_one]
      map_diag := fun x => by
        change (ψ (Idele.diag x))⁻¹ = 1
        rw [ψ.apply_diag, inv_one]
      archFreq := -ψ.archFreq
      sum_deg_archFreq := by
        simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, ψ.sum_deg_archFreq, neg_zero]
      apply_single_inf := fun w z => by
        change (ψ (Idele.single (.inf w) z))⁻¹ = _
        rw [ψ.apply_single_inf', Pi.neg_apply, Complex.ofReal_neg, mul_neg, Complex.cpow_neg] }

@[simp] lemma one_apply (t : Idele F) : (1 : SphericalGrossenchar F) t = 1 := rfl
@[simp] lemma inv_apply (ψ : SphericalGrossenchar F) (t : Idele F) :
    (ψ⁻¹) t = (ψ t)⁻¹ := rfl
@[simp] lemma one_archFreq : (1 : SphericalGrossenchar F).archFreq = 0 := rfl
@[simp] lemma inv_archFreq (ψ : SphericalGrossenchar F) : (ψ⁻¹).archFreq = -ψ.archFreq := rfl

/-- Supremum norm `‖ψ_∞‖ = max_{w | ∞} |κ_w|` of the archimedean frequency vector. -/
def archNorm (ψ : SphericalGrossenchar F) : ℝ :=
  univ.sup' univ_nonempty (fun w : InfinitePlace F => |ψ.archFreq w|)

lemma abs_archFreq_le_archNorm (ψ : SphericalGrossenchar F) (w : InfinitePlace F) :
    |ψ.archFreq w| ≤ ψ.archNorm :=
  le_sup' (fun u : InfinitePlace F => |ψ.archFreq u|) (mem_univ w)

lemma archNorm_nonneg (ψ : SphericalGrossenchar F) : 0 ≤ ψ.archNorm := by
  let w₀ : InfinitePlace F := Classical.arbitrary _
  exact (abs_nonneg _).trans (ψ.abs_archFreq_le_archNorm w₀)

@[simp] lemma finComp_apply (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completionˣ) :
    ψ.finComp w x = ψ (Idele.single (.fin w) x) := rfl

@[simp] lemma norm_finComp (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completionˣ) :
    ‖ψ.finComp w x‖ = 1 :=
  ψ.norm_apply _

private def ultraPrincipalUnits (w : FinPlace F) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Subgroup (Place.fin w).Completionˣ where
  carrier := {x | ‖(x : (Place.fin w).Completion) - 1‖ ≤ r}
  one_mem' := by simp [hr0.le]
  mul_mem' {x y} hx hy := by
    have : IsUltrametricDist (Place.fin w).Completion :=
      (Place.fin w).isUltrametricDist (Place.not_isInf_fin w)
    have hnx : ‖(x : (Place.fin w).Completion)‖ ≤ 1 := by
      have h1 : (x : (Place.fin w).Completion) = ((x : _) - 1) + 1 := by ring
      rw [h1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.trans hr1.le) (by simp))
    have hmul : ((x * y : (Place.fin w).Completionˣ) : (Place.fin w).Completion) - 1 =
        (x : _) * ((y : _) - 1) + ((x : _) - 1) := by
      push_cast; ring
    change ‖((x * y : (Place.fin w).Completionˣ) : (Place.fin w).Completion) - 1‖ ≤ r
    rw [hmul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hnx).trans hy
  inv_mem' {x} hx := by
    have : IsUltrametricDist (Place.fin w).Completion :=
      (Place.fin w).isUltrametricDist (Place.not_isInf_fin w)
    have hnx : ‖(x : (Place.fin w).Completion)‖ = 1 := by
      have h1 : (x : (Place.fin w).Completion) = 1 + ((x : _) - 1) := by ring
      rw [h1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
      · simp [max_eq_left (hx.trans hr1.le)]
      · simp [(hx.trans_lt hr1).ne']
    have hinv : ((x⁻¹ : (Place.fin w).Completionˣ) : (Place.fin w).Completion) - 1 =
        -(x⁻¹ : _) * ((x : _) - 1) := by
      have hx0 : (x : (Place.fin w).Completion) ≠ 0 := x.ne_zero
      push_cast
      field_simp
      ring
    change ‖((x⁻¹ : (Place.fin w).Completionˣ) : (Place.fin w).Completion) - 1‖ ≤ r
    rw [hinv, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, hnx, inv_one, one_mul]
    exact hx

lemma isOpen_ker_finComp (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    IsOpen ((ψ.finComp w).ker : Set (Place.fin w).Completionˣ) := by
  have : IsUltrametricDist (Place.fin w).Completion :=
    (Place.fin w).isUltrametricDist (Place.not_isInf_fin w)
  have hcont : Continuous (ψ.finComp w) := ψ.continuous.comp (Idele.continuous_single (.fin w))
  have hopen_half : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnhds : (ψ.finComp w) ⁻¹' {z : ℂ | (1 / 2 : ℝ) < z.re} ∈
      𝓝 (1 : (Place.fin w).Completionˣ) :=
    (hopen_half.preimage hcont).mem_nhds (by norm_num)
  rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.nhds_eq_comap, mem_comap] at hnhds
  obtain ⟨V, hV, hVsub⟩ := hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let U := ultraPrincipalUnits w r hr0 hr1
  have hU_open : IsOpen (U : Set (Place.fin w).Completionˣ) := by
    have heq : (U : Set (Place.fin w).Completionˣ) =
        Units.val ⁻¹' Metric.closedBall (1 : (Place.fin w).Completion) r := by
      ext x; simp [U, ultraPrincipalUnits, Metric.mem_closedBall, dist_eq_norm]
    rw [heq]
    exact (IsUltrametricDist.isClopen_closedBall _ hr0.ne').isOpen.preimage Units.continuous_val
  refine Subgroup.isOpen_mono (H₁ := U) ?_ hU_open
  intro x hx
  change ψ.finComp w x = 1
  refine no_small_subgroups_circle (ψ.norm_finComp w x) fun n => ?_
  rw [← map_pow]
  have hxn : x ^ n ∈ U := U.pow_mem hx n
  have hdist : (x ^ n : (Place.fin w).Completionˣ).val ∈
      Metric.ball (1 : (Place.fin w).Completion) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hxn ((min_le_left _ _).trans_lt (half_lt_self hε))
  exact le_of_lt (hVsub (hball hdist))

lemma isLocallyConstant_finComp (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    IsLocallyConstant (ψ.finComp w) :=
  CFT.Char.locallyConstant_aux (ψ.finComp w) (ψ.isOpen_ker_finComp w)

@[simp] lemma unramified_one (w : FinPlace F) : (1 : SphericalGrossenchar F).Unramified w :=
  fun _ _ => rfl

@[simp] lemma unramified_inv (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    (ψ⁻¹).Unramified w ↔ ψ.Unramified w := by
  simp [Unramified]

lemma unramified_of_subgroup_le_ker {ψ : SphericalGrossenchar F} {w : FinPlace F}
    {H₀ : Subgroup (Idele F)} (hker : H₀ ≤ ψ.toHom.ker)
    (hw : (Place.fin w).subgroup ≤ H₀.comap (Idele.single (.fin w))) :
    ψ.Unramified w :=
  fun _ hx => hker (hw hx)

lemma eventually_unramified (ψ : SphericalGrossenchar F) :
    ∀ᶠ w : FinPlace F in cofinite, ψ.Unramified w := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hnhds : ψ ⁻¹' {z : ℂ | (1 / 2 : ℝ) < z.re} ∈ 𝓝 (1 : Idele F) :=
    (hopen.preimage ψ.continuous).mem_nhds (by norm_num)
  obtain ⟨U, hU1, hUcof, hUsub⟩ := Idele.exists_pi hnhds
  rw [Place.eventually_iff_fin] at hUcof
  filter_upwards [hUcof] with w hw x hx
  exact no_small_subgroups_circle (ψ.norm_finComp w x) fun n => by
    rw [← map_pow]
    have hmem_pi : Idele.single (.fin w) (x ^ n) ∈ Idele.pi U := by
      intro u
      rcases eq_or_ne u (.fin w) with rfl | hne
      · rw [Idele.single_same, hw]
        exact (Place.fin w).subgroup.pow_mem hx n
      · rw [Idele.single_ne hne]
        exact mem_of_mem_nhds (hU1 u)
    exact le_of_lt (hUsub hmem_pi)

/-- Arithmetic-Frobenius Euler coefficient at `w`. -/
def euler (ψ : SphericalGrossenchar F) (w : FinPlace F) : ℂ :=
  if ψ.Unramified w then ψ.finComp w w.uniformizer else 0

@[simp] lemma euler_one (w : FinPlace F) : (1 : SphericalGrossenchar F).euler w = 1 := by
  simp [euler]

lemma norm_euler_le (ψ : SphericalGrossenchar F) (w : FinPlace F) : ‖ψ.euler w‖ ≤ 1 := by
  unfold euler
  split_ifs
  · exact (ψ.norm_finComp w w.uniformizer).le
  · simp

/-- Inverse local Euler factor `1 - ψ(π_w) N(w)^{-u}`. -/
def eulerDen (ψ : SphericalGrossenchar F) (w : FinPlace F) (u : ℂ) : ℂ :=
  1 - ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u)

@[simp] lemma eulerDen_one (w : FinPlace F) (u : ℂ) :
    (1 : SphericalGrossenchar F).eulerDen w u = (1 : CFT.Hecke F).eulerDen w u := by
  simp [eulerDen, CFT.Hecke.eulerDen]

lemma analyticAt_eulerDen (ψ : SphericalGrossenchar F) (w : FinPlace F) (u : ℂ) :
    AnalyticAt ℂ (ψ.eulerDen w) u := by
  have h : (w.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop

lemma norm_euler_term_le (ψ : SphericalGrossenchar F) (w : FinPlace F) (u : ℂ) :
    ‖ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u)‖ ≤ (w.asIdeal.absNorm : ℝ) ^ (-u.re) := by
  have hq : 0 < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w))
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hq.le _) (ψ.norm_euler_le w)

lemma eulerDen_ne_zero (ψ : SphericalGrossenchar F) (w : FinPlace F) {u : ℂ} (hu : u.re ≠ 0) :
    ψ.eulerDen w u ≠ 0 := by
  have hq1 : 1 < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
  by_cases h : ψ.Unramified w
  · intro heq
    have hnorm : ‖ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u)‖ = 1 := by
      rw [← sub_eq_zero.mp heq, norm_one]
    have heul1 : ‖ψ.euler w‖ = 1 := by
      rw [euler, ite_eq_left h]
      exact ψ.norm_finComp w w.uniformizer
    rw [norm_mul, heul1, one_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq1), Complex.neg_re] at hnorm
    have h0 : -u.re = 0 :=
      (Real.strictMono_rpow_of_base_gt_one hq1).injective (hnorm.trans (Real.rpow_zero _).symm)
    exact hu (neg_eq_zero.mp h0)
  · simp [eulerDen, euler, h]

lemma euler_hasProd_exists (ψ : SphericalGrossenchar F) {u : ℂ} (hu : 1 < u.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fun w : FinPlace F => (ψ.eulerDen w u)⁻¹) l := by
  let f (w : FinPlace F) := -(ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u))
  have hf : Summable (fun w => ‖f w‖) :=
    (FinPlace.summable_absNorm F hu).of_nonneg_of_le (fun _ => norm_nonneg _) fun w => by
      rw [norm_neg]
      exact ψ.norm_euler_term_le w u
  have hm := multipliable_one_add_of_summable hf
  have hn := tprod_one_add_ne_zero_of_summable
    (fun w => ψ.eulerDen_ne_zero w (by linarith : u.re ≠ 0)) hf
  refine ⟨_, inv_ne_zero hn, ?_⟩
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn

/-! ### Standard spherical test tensor and Tate local/global integrals -/


lemma unitTestFin_val (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (x : (Place.fin w).Completionˣ) :
    ψ.unitTestFin w x = if ‖x.val‖ = 1 then (ψ.finComp w x)⁻¹ else 0 := by
  simp [unitTestFin]

lemma test_unitTestFin (ψ : SphericalGrossenchar F) (w : FinPlace F) :
    (Place.fin w).Test (ψ.unitTestFin w) := by
  have : IsUltrametricDist (Place.fin w).Completion :=
    (Place.fin w).isUltrametricDist (Place.not_isInf_fin w)
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin w).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (Thesis.continuousAt_unitOf hx0).eventually
          ((ψ.isLocallyConstant_finComp w).eventually_eq (Thesis.unitOf x))] with y hy hψ
      simp [unitTestFin, hx, show ‖y‖ = 1 by simpa using hy, hψ]
    · filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
        with y hy
      simp [unitTestFin, hx, hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (ite_eq_right (by simpa using hn))


lemma test_standard (ψ : SphericalGrossenchar F) : Thesis.Test ψ.standard where
  each v := by
    cases v with
    | inf w => exact (1 : CFT.Hecke F).test_standard.each (.inf w)
    | fin w =>
      dsimp only [standard]
      split_ifs
      · exact Place.test_basic w
      · exact ψ.test_unitTestFin w
  basic := Place.eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w hw => by
    dsimp only [standard]; rw [ite_eq_left hw])

/-- Exact Fourier self-duality of the standard spherical Gaussian at every infinite place
(both real and complex). -/
lemma hat_standard_inf (ψ : SphericalGrossenchar F) (w : InfinitePlace F) :
    (Thesis.hat ψ.standard) (.inf w) = ψ.standard (.inf w) :=
  Thesis.hat_standard_inf w


lemma zetaTwist_apply (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    ψ.zetaTwist u t = ψ t * (Idele.moduleCharacter t : ℂ) ^ u := rfl

@[simp] lemma zetaTwist_diag (ψ : SphericalGrossenchar F) (u : ℂ) (x : Fˣ) :
    ψ.zetaTwist u (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]

@[fun_prop]
lemma continuous_zetaTwist (ψ : SphericalGrossenchar F) (u : ℂ) :
    Continuous (ψ.zetaTwist u) :=
  ψ.continuous.mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t))

lemma norm_zetaTwist (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    ‖ψ.zetaTwist u t‖ = Idele.moduleCharacter t ^ u.re := by
  rw [zetaTwist_apply, norm_mul, ψ.norm_apply, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]

lemma zetaTwist_invert (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    (ψ⁻¹).zetaTwist (1 - u) t⁻¹ = (Idele.moduleCharacter t : ℂ)⁻¹ * ψ.zetaTwist u t := by
  have hmc : (Idele.moduleCharacter t : ℂ) ≠ 0 :=
    by exact_mod_cast (Idele.moduleCharacter_pos t).ne'
  rw [map_inv, zetaTwist_apply, zetaTwist_apply, inv_apply, mul_inv, inv_inv,
    Complex.cpow_sub _ _ hmc, Complex.cpow_one]
  field_simp

/-- Local twist at place `v`. -/
def localTwist (ψ : SphericalGrossenchar F) (v : Place F) (u : ℂ) : v.Completionˣ →* ℂ :=
  (ψ.zetaTwist u).comp (Idele.single v)

lemma localTwist_apply (ψ : SphericalGrossenchar F) (v : Place F) (u : ℂ)
    (x : v.Completionˣ) :
    ψ.localTwist v u x = ψ (Idele.single v x) * (v.moduleCharacter x : ℂ) ^ u := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]

lemma localTwist_inf_eq (ψ : SphericalGrossenchar F) (w : InfinitePlace F) (u : ℂ)
    (x : (Place.inf w).Completionˣ) :
    ψ.localTwist (.inf w) u x =
      (1 : CFT.Hecke F).localTwist (.inf w) (u + Complex.I * (ψ.archFreq w : ℂ)) x := by
  rw [localTwist_apply, ψ.apply_single_inf', CFT.Hecke.localTwist_apply,
    CFT.Hecke.component_one, CFT.Char.one_apply, IntermediateField.coe_one, one_mul,
    ← Complex.cpow_add _ _ (by exact_mod_cast ((Place.inf w).moduleCharacter_pos x).ne'),
    add_comm]

lemma norm_localTwist (ψ : SphericalGrossenchar F) (v : Place F) (u : ℂ)
    (x : v.Completionˣ) :
    ‖ψ.localTwist v u x‖ = v.moduleCharacter x ^ u.re := by
  rw [localTwist_apply, norm_mul, ψ.norm_apply, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]

lemma eventually_localTwist (ψ : SphericalGrossenchar F) :
    ∀ᶠ v : Place F in cofinite, ∀ x ∈ v.subgroup, ∀ u : ℂ, ψ.localTwist v u x = 1 :=
  Place.eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w hw x hx u => by
    rw [localTwist_apply, ← finComp_apply, hw x hx, one_mul,
      Place.moduleCharacter_def, (Place.mem_subgroup_fin w x).mp hx, one_pow,
      Complex.ofReal_one, Complex.one_cpow])

lemma finite_localTwist (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v u (t v)) :=
  show ∀ᶠ v in cofinite, ψ.localTwist v u (t v) = 1 by
    filter_upwards [ψ.eventually_localTwist, t.eventually_mem] with v hv hx
    exact hv _ hx _

lemma prod_localTwist (ψ : SphericalGrossenchar F) (u : ℂ) (t : Idele F) :
    ψ.zetaTwist u t = ∏ᶠ v, ψ.localTwist v u (t v) := by
  have h : HasProd (fun v => ψ.localTwist v u (t v)) (ψ.zetaTwist u t) :=
    (Idele.hasProd_single t).map (ψ.zetaTwist u) (ψ.continuous_zetaTwist u)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (ψ.finite_localTwist u t))

/-- Local zeta integral of `f` against `ψ.localTwist v u`. -/
def localZeta (ψ : SphericalGrossenchar F) (v : Place F) (f : v.Completion → ℂ) (u : ℂ) : ℂ :=
  ∫ x : v.Completionˣ, f x * ψ.localTwist v u x ∂v.dmul

lemma localZeta_integrable (ψ : SphericalGrossenchar F) {v : Place F}
    {f : v.Completion → ℂ} (hf : v.Test f) {u : ℂ} (hu : 0 < u.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v u x) v.dmul := by
  have hc := hf.continuous
  have hct : Continuous (ψ.localTwist v u) :=
    (ψ.continuous_zetaTwist u).comp (Idele.continuous_single v)
  exact (hf.integrable_mul_power hu).mono' (by fun_prop)
    (Eventually.of_forall fun x => by rw [norm_mul, ψ.norm_localTwist])


lemma localZeta_standard_inf (ψ : SphericalGrossenchar F) (w : InfinitePlace F)
    {u : ℂ} (hu : 0 < u.re) :
    ψ.localZeta (.inf w) (ψ.standard (.inf w)) u = ψ.gammaFactor w u := by
  have hre : 0 < (u + Complex.I * (ψ.archFreq w : ℂ)).re := by
    simpa [Complex.mul_re] using hu
  have heq : ψ.localZeta (.inf w) (ψ.standard (.inf w)) u =
      (1 : CFT.Hecke F).localZeta (.inf w) ((1 : CFT.Hecke F).standard (.inf w))
        (u + Complex.I * (ψ.archFreq w : ℂ)) := by
    unfold localZeta CFT.Hecke.localZeta
    dsimp only [standard]
    congr 1; funext x; rw [ψ.localTwist_inf_eq]
  rw [heq]
  exact (1 : CFT.Hecke F).localZeta_standard_inf w hre

lemma gammaFactor_ne_zero (ψ : SphericalGrossenchar F) (w : InfinitePlace F)
    {u : ℂ} (hu : 0 < u.re) :
    ψ.gammaFactor w u ≠ 0 := by
  have hre : 0 < (u + Complex.I * (ψ.archFreq w : ℂ)).re := by
    simpa [Complex.mul_re] using hu
  exact (1 : CFT.Hecke F).gammaFactor_ne w hre


lemma differentiable_invArch (ψ : SphericalGrossenchar F) :
    Differentiable ℂ ψ.invArch := by
  unfold invArch gammaFactor
  refine Differentiable.fun_finsetProd fun w _ => ?_
  exact ((1 : CFT.Hecke F).differentiable_gammaFactor_inv w).comp
    (differentiable_id.add_const _)

lemma analyticAt_invArch (ψ : SphericalGrossenchar F) (u : ℂ) :
    AnalyticAt ℂ ψ.invArch u :=
  ψ.differentiable_invArch.analyticAt u

lemma invArch_ne_zero (ψ : SphericalGrossenchar F) {u : ℂ} (hu : 0 < u.re) :
    ψ.invArch u ≠ 0 :=
  prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (ψ.gammaFactor_ne_zero w hu)

lemma localZeta_unitTestFin (ψ : SphericalGrossenchar F) (w : FinPlace F) (u : ℂ) :
    ψ.localZeta (.fin w) (ψ.unitTestFin w) u = 1 := by
  have e (x : (Place.fin w).Completionˣ) :
      ψ.unitTestFin w x * ψ.localTwist (.fin w) u x =
        ((Place.fin w).subgroup : Set _).indicator (fun _ => (1 : ℂ)) x := by
    rw [unitTestFin_val, localTwist_apply, ← finComp_apply, Place.moduleCharacter_def]
    have h0 : ψ.finComp w x ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [ψ.norm_finComp]; exact one_ne_zero)
    by_cases hx : ‖x.val‖ = 1
    · rw [ite_eq_left hx, indicator_of_mem ((Place.mem_subgroup_fin w x).mpr hx),
        hx, one_pow, Complex.ofReal_one, Complex.one_cpow, mul_one, inv_mul_cancel₀ h0]
    · rw [ite_eq_right hx, zero_mul,
        indicator_of_notMem (mt (Place.mem_subgroup_fin w x).mp hx)]
  simp_rw [localZeta, e]
  rw [integral_indicator (Place.fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, Place.dmul_units]
  simp

lemma localZeta_basic (ψ : SphericalGrossenchar F) (w : FinPlace F)
    (hw : ψ.Unramified w) {u : ℂ} (hu : 0 < u.re) :
    ψ.localZeta (.fin w) (Place.fin w).basic u = (ψ.eulerDen w u)⁻¹ := by
  have hv := Place.test_basic w
  have hdil : ψ.localZeta (.fin w)
      (fun x => (Place.fin w).basic ((w.uniformizer⁻¹).val * x)) u =
      ψ.localTwist (.fin w) u w.uniformizer * ψ.localZeta (.fin w) (Place.fin w).basic u := by
    unfold localZeta
    rw [← integral_mul_left_eq_self _ w.uniformizer, ← integral_const_mul]
    congr 1; funext x
    dsimp only
    rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ w.uniformizer.ne_zero,
      map_mul, mul_left_comm]
  have hunif : ψ.localTwist (.fin w) u w.uniformizer =
      ψ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-u) := by
    rw [localTwist_apply, ← finComp_apply, euler, ite_eq_left hw,
      Place.moduleCharacter_def, Place.deg_fin, w.norm_eq, w.ord_uniformizer,
      zpow_neg, zpow_one, inv_pow, w.step_pow_deg,
      Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
      Complex.arg_ofReal_of_nonneg (by positivity), ite_eq_right Real.pi_ne_zero.symm,
      Complex.ofReal_natCast, Complex.cpow_neg]
  have hsub : ψ.localZeta (.fin w)
      (fun x => (Place.fin w).basic x -
        (Place.fin w).basic ((w.uniformizer⁻¹).val * x)) u =
      ψ.localZeta (.fin w) (Place.fin w).basic u -
        ψ.localZeta (.fin w)
          (fun x => (Place.fin w).basic ((w.uniformizer⁻¹).val * x)) u := by
    simp only [localZeta, sub_mul]
    exact integral_sub (ψ.localZeta_integrable hv hu)
      (ψ.localZeta_integrable (hv.dilate w.uniformizer⁻¹) hu)
  have hdiff_unit : ψ.localZeta (.fin w)
      (fun x => (Place.fin w).basic x -
        (Place.fin w).basic ((w.uniformizer⁻¹).val * x)) u =
      ψ.localZeta (.fin w) (ψ.unitTestFin w) u := by
    unfold localZeta
    congr 1; funext x
    have e : ‖(w.uniformizer⁻¹).val * x.val‖ ≤ 1 ↔ ‖x.val‖ < 1 := by
      rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
        w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
        mul_lt_iff_lt_one_right w.step_pos]
    rw [unitTestFin_val]
    simp only [Place.basic, indicator, mem_ofPred, e]
    rcases lt_trichotomy ‖x.val‖ 1 with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h, hw x ((Place.mem_subgroup_fin w x).mpr h)]
    · simp [h.not_ge, h.not_gt, h.ne']
  rw [hdiff_unit, localZeta_unitTestFin, hdil, hunif] at hsub
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_sub, mul_one, mul_comm (ψ.localZeta (.fin w) (Place.fin w).basic u), ← hsub]

lemma localZeta_standard_fin (ψ : SphericalGrossenchar F) (w : FinPlace F)
    {u : ℂ} (hu : 0 < u.re) :
    ψ.localZeta (.fin w) (ψ.standard (.fin w)) u = (ψ.eulerDen w u)⁻¹ := by
  dsimp only [standard]
  split_ifs with hw
  · exact ψ.localZeta_basic w hw hu
  · simp [ψ.localZeta_unitTestFin, eulerDen, euler, hw]

lemma integral_norm_basic (ψ : SphericalGrossenchar F) (w : FinPlace F)
    {u : ℂ} (hu : 0 < u.re) :
    (∫ x : (Place.fin w).Completionˣ,
      ‖(Place.fin w).basic x * ψ.localTwist (.fin w) u x‖ ∂(Place.fin w).dmul) =
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-u.re))⁻¹ := by
  have heq : (fun x : (Place.fin w).Completionˣ =>
      ‖(Place.fin w).basic x * ψ.localTwist (.fin w) u x‖) =
      (fun x : (Place.fin w).Completionˣ =>
        ‖(Place.fin w).basic x * (1 : CFT.Hecke F).localTwist (.fin w) u x‖) := by
    funext x
    rw [norm_mul, norm_mul, ψ.norm_localTwist, CFT.Hecke.norm_localTwist]
  rw [heq]
  exact (1 : CFT.Hecke F).integral_norm_basic w hu

/-- Global unfolded zeta integral of any test tensor `f` on `1 < u.re`. -/
lemma unfolded_test (ψ : SphericalGrossenchar F) {f : Thesis.Tests F} (hf : Thesis.Test f)
    {u : ℂ} (hu : 1 < u.re) :
    Integrable (fun t => Thesis.thetaStar f t * ψ.zetaTwist u t) (Idele.classSlice F) ∧
    HasProd (fun v => ψ.localZeta v (f v) u)
      (∫ t, Thesis.thetaStar f t * ψ.zetaTwist u t ∂Idele.classSlice F) := by
  let g (v : Place F) (x : v.Completionˣ) := f v x * ψ.localTwist v u x
  have he : (fun t => Thesis.thetaStar f t * ψ.zetaTwist u t) =
      Idele.periodize (Thesis.tensorMul g) := by
    have eq (t) : Thesis.tensorMul g t =
        Thesis.tensor f (Idele.toAdele t) * ψ.zetaTwist u t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (Idele.toAdele t)) (ψ.finite_localTwist u t)
    funext t
    unfold Thesis.thetaStar Idele.periodize
    simp_rw [eq, map_mul (ψ.zetaTwist u), ψ.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place F in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu' x hx
    dsimp only [g]
    rw [hu' x hx u, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hu' := zero_lt_one.trans hu
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply Thesis.multipliable_of_bound _ hu
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hu']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hu')),
      sub_le_self _ (by positivity)⟩, le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (Idele.projective F).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hu') hc hm
  obtain ⟨hi', he', -⟩ := Idele.periodize_unfold (f := Thesis.tensorMul g) hi
  rw [he, he']
  exact ⟨hi', hp⟩

end SphericalGrossenchar

end TruthMines.Core.NumberTheory.Arith
