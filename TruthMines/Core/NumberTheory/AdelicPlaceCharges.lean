module

public import TruthMines.Core.NumberTheory.Arith.Gauge.NFLaws
public import TruthMines.Core.NumberTheory.Arith.Place.Value
public import TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Adelic place charges, unit-polydisc envelopes, and projective Nullstellensatz bounds

Shared arithmetic-geometry foundations over `Place ℚ` extracted from `AbcCounting`,
`SquarefreeBoxes`, `CubicSurfaces`, and `DelPezzoDegreeTwo`:

* **Adelic place valuations and mean-gauge integer charges**: discrete `FinPlace.step` lower
  bounds (`at_infinity`, `nat_le`, `int_le`, `log_int_le`, `unit_of_dvd`, `log_step_le`),
  negative-log local order `ord` (`ord_nat`, `ord_dvd`, `ord_square`, `step_le_ord`,
  `unit_coprime`), mean-gauge place decomposition `contribution` (`contribution_mean`,
  `contribution_fin`, `contribution_inf`, `contribution_nonneg`), and logarithmic pole
  cancellation (`mul_eq_one_of_le_one`, `penalty_add_log_denom_le`).
* **Short-interval cluster partition bound**: `bin_bound` converting uniform diameter-`r`
  cluster cardinality bounds into global interval counts.
* **Dimension-generic unit-polydisc envelopes and projective Nullstellensatz loss**:
  `UnitBox`, `abv_sum`, `local_poly`, `ideal_bound`, placewise unit-sphere normalization
  `normalize_unit_sphere`, and Hilbert-Nullstellensatz gradient lower bounds
  (`ProjectiveSmooth`, `ProjectiveLoss`, `ProjectiveSmooth.loss`, `ProjectiveSmooth.perm`,
  `ProjectiveSmooth.regular`) for `MvPolynomial σ ℤ` in arbitrary finite arity `σ`.
-/

@[expose] public noncomputable section

open Real Finset MvPolynomial NumberField
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical

namespace TruthMines.Core.NumberTheory.AdelicPlaceCharges

/-! ## Adelic place valuations, discrete steps, and mean-gauge contributions -/

lemma at_infinity (v : InfinitePlace ℚ) (x : ℚ) :
    (Place.inf v).abv x = |(x : ℝ)| := by
  change v x = _
  simp

lemma nat_le (v : FinPlace ℚ) (m : ℕ) : v.abv m ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (map_one _) v.isNonarchimedean

lemma int_le (v : FinPlace ℚ) (m : ℤ) : v.abv m ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (map_one _) (fun _ => by simp) v.isNonarchimedean

lemma unit_of_dvd {m n : ℕ} (v : FinPlace ℚ)
    (h : m ∣ n) (hu : v.abv n = 1) : v.abv m = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at hu
  exact le_antisymm (nat_le v m)
    (hu.symm.le.trans (mul_le_of_le_one_right (v.abv.nonneg _) (nat_le v k)))

/-- A nonunit rational number at a finite place costs at least one discrete value-group step. -/
lemma log_step_le (v : FinPlace ℚ) {x : ℚ} (hx : x ≠ 0) (h : v.abv x < 1) :
    log v.step ≤ -log (v.abv x) := by
  rw [← log_inv, ← map_inv₀]
  apply log_le_log v.step_pos
  exact le_of_not_gt fun h' => ((v.abv_lt_step_iff _).mp h').not_gt (by
    rw [map_inv₀]
    exact (one_lt_inv₀ (v.abv.pos hx)).mpr h)

lemma log_int_le {X K : ℕ} (v : Place ℚ) (z : ℤ)
    (hz : z ≠ 0) (h : z.natAbs ≤ X ^ K) : log (v.abv z) ≤ arch v (K * log X) := by
  cases v with
  | inf w =>
    rw [arch_eq (by simp [Place.IsInf]), at_infinity, Rat.cast_intCast,
      ← Int.cast_abs, ← Nat.cast_natAbs, ← Real.log_pow, ← Nat.cast_pow]
    exact log_le_log (by exact_mod_cast Int.natAbs_pos.mpr hz) (by exact_mod_cast h)
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf])]
    exact log_nonpos (w.abv.nonneg _) (int_le w _)

/-- Negative logarithm of the place absolute value on `ℚ`. -/
def ord (v : Place ℚ) (x : ℚ) : ℝ := -log (v.abv x)

lemma ord_nat (v : FinPlace ℚ) (m : ℕ) : 0 ≤ ord v.place m :=
  neg_nonneg.mpr (log_nonpos (v.abv.nonneg _) (nat_le v m))

lemma ord_dvd (v : FinPlace ℚ) {m n : ℤ} (hn : n ≠ 0) (hd : m ∣ n) :
    ord v.place m ≤ ord v.place n := by
  obtain ⟨k, rfl⟩ := hd
  refine neg_le_neg (log_le_log (v.abv.pos (Int.cast_ne_zero.mpr hn)) ?_)
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (int_le v k)

lemma ord_square (v : FinPlace ℚ) {g : ℕ} {n : ℤ} (hn : n ≠ 0) (hd : (g : ℤ) ^ 2 ∣ n) :
    2 * ord v.place g ≤ ord v.place n := by
  refine le_trans ?_ (ord_dvd v hn hd)
  simp [ord, map_pow, log_pow]

lemma step_le_ord (v : FinPlace ℚ) {g : ℕ} (hg : 0 < g) (hne : v.abv g ≠ 1) :
    step v.place ≤ ord v.place g := by
  rw [step_eq_log]
  exact log_step_le v (Nat.cast_ne_zero.mpr hg.ne') ((nat_le v g).lt_of_ne hne)

lemma unit_coprime (v : FinPlace ℚ) {g : ℕ} {z : ℤ} (hc : IsCoprime (g : ℤ) z)
    (hne : v.abv g ≠ 1) : v.abv z = 1 := by
  obtain ⟨a, b, h⟩ := hc
  by_contra hn
  have h' : (a : ℚ) * g + (b : ℚ) * z = 1 := by exact_mod_cast h
  have hle := v.isNonarchimedean ((a : ℚ) * g) ((b : ℚ) * z)
  rw [h', map_one, map_mul, map_mul] at hle
  apply hle.not_gt
  exact max_lt
    ((mul_le_of_le_one_left (v.abv.nonneg _) (int_le v a)).trans_lt
      ((nat_le v g).lt_of_ne hne))
    ((mul_le_of_le_one_left (v.abv.nonneg _) (int_le v b)).trans_lt
      ((int_le v z).lt_of_ne hn))

/-- Product-formula place gauge concentrating `log m` across finite places dividing `m`. -/
def contribution (m : ℕ) (v : Place ℚ) : ℝ := arch v (log m) + ord v m

lemma contribution_mean (m : ℕ) : HasMean (contribution m) (log m) := by
  unfold contribution ord
  simpa only [abv_place, neg_zero, add_zero, sub_eq_add_neg] using
    (hasMean_arch (P := Place ℚ) (log m)).sub (hasMean_log (m : ℚ))

lemma contribution_fin (v : FinPlace ℚ) (m : ℕ) :
    contribution m v.place = ord v.place m := by
  rw [contribution, arch_eq_zero (by simp [FinPlace.place, Place.IsInf]), zero_add]

lemma contribution_inf (v : InfinitePlace ℚ) (m : ℕ) :
    contribution m (.inf v) = 0 := by
  rw [contribution, arch_eq (by simp [Place.IsInf]), ord, at_infinity, Rat.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), add_neg_cancel]

lemma contribution_nonneg (v : FinPlace ℚ) (m : ℕ) : 0 ≤ contribution m v.place := by
  rw [contribution_fin]
  exact ord_nat v m

lemma mul_eq_one_of_le_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hxy : x * y = 1) :
    x = 1 ∧ y = 1 := by
  refine ⟨le_antisymm hx1 ?_, le_antisymm hy1 ?_⟩
  · by_contra h'
    have : x * y < 1 := (mul_le_of_le_one_right hx hy1).trans_lt (not_le.mp h')
    linarith
  · by_contra h'
    have : x * y < 1 := (mul_le_of_le_one_left hy hx1).trans_lt (not_le.mp h')
    linarith

/-- Cancels logarithmic chart penalties against a common denominator `denom ≠ 0` bounded by `M`
at infinity and by `1` at finite places where `|denom|_w = 1` implies all chart coordinates are
`w`-units. -/
lemma penalty_add_log_denom_le {ι : Type} (v : Place ℚ) (f : ι → ℚ)
    {denom : ℚ} (hd : denom ≠ 0) {L : ℝ}
    (hinf : ∀ w : InfinitePlace ℚ, v = .inf w → (Place.inf w).abv denom ≤ exp L)
    (hfin_le : ∀ w : FinPlace ℚ, v = .fin w → w.abv denom ≤ 1)
    (hfin_unit : ∀ w : FinPlace ℚ, v = .fin w → w.abv denom = 1 → ∀ j, w.abv (f j) = 1) :
    penalty v f + log (v.abv denom) ≤ arch v L := by
  cases v with
  | inf w =>
    have hpen0 : penalty (Place.inf w) f = 0 :=
      le_antisymm (penalty_le (Place.inf w) f) (penalty_nonneg (Place.inf w) f)
    rw [hpen0, zero_add, arch_eq (by simp [Place.IsInf])]
    exact (log_le_iff_le_exp ((Place.inf w).abv.pos hd)).mpr (hinf w rfl)
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf])]
    have hle := hfin_le w rfl
    by_cases hlt : w.abv denom < 1
    · have hpen : penalty w.place f ≤ -log (w.abv denom) := by
        refine (penalty_le w.place f).trans ?_
        rw [step_eq_log]
        exact log_step_le w hd hlt
      change penalty w.place f + log (w.abv denom) ≤ 0
      linarith
    · have heq : w.abv denom = 1 := le_antisymm hle (not_lt.mp hlt)
      have hu := hfin_unit w rfl heq
      change penalty w.place f + log (w.abv denom) ≤ 0
      have hu' : ∀ j, w.place.abv (f j) = 1 := fun j => hu j
      rw [penalty, ite_eq_left hu', heq, log_one, add_zero]

/-! ## Short-interval cluster partition bound -/

lemma bin_bound {α : Type*} (s : Finset α) (f : α → ℝ)
    {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (hf : ∀ i ∈ s, f i ∈ Set.Icc 0 w)
    {B : ℕ} (h : ∀ t ⊆ s, (∀ i ∈ t, ∀ j ∈ t, |f i - f j| ≤ r) → #t ≤ B) :
    (#s : ℝ) ≤ (w / r + 1) * B := by
  let k (i) := ⌊f i / r⌋₊
  let N := ⌊w / r⌋₊ + 1
  have hk : Set.MapsTo k s (range N) := fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hf i hi).2 hr.le)))
  have hb : #s ≤ N * B := by
    rw [card_eq_sum_card_fiberwise hk]
    apply (sum_le_sum (g := fun _ => B) ?_).trans
    · simp
    intro b _
    refine h _ (filter_subset _ _) ?_
    have hb' (i) (hi : i ∈ s.filter fun t => k t = b) :
        (b : ℝ) * r ≤ f i ∧ f i < (b + 1 : ℝ) * r := by
      obtain ⟨hi, hki⟩ := mem_filter.mp hi
      rw [← hki]
      exact ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (hf i hi).1 hr.le)),
        (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
    intro i hi j hj
    rw [abs_le]
    constructor <;> linarith only [(hb' i hi).1, (hb' i hi).2, (hb' j hj).1, (hb' j hj).2]
  refine (show (#s : ℝ) ≤ (N : ℝ) * B by exact_mod_cast hb).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold N
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (div_nonneg hw hr.le)) _

/-! ## Dimension-generic unit-polydisc envelopes and projective Nullstellensatz bounds -/

/-- The `v`-adic unit polydisc in `ℚ^σ`. -/
def UnitBox {σ : Type*} (v : Place ℚ) (u : σ → ℚ) : Prop :=
  ∀ j, v.abv (u j) ≤ 1

lemma abv_sum (v : Place ℚ) {x y : ℚ} {a : ℝ} (hx : v.abv x ≤ exp a)
    (hy : v.abv y ≤ exp a) : v.abv (x + y) ≤ exp (arch v (log 2) + a) := by
  cases v with
  | inf w =>
    rw [arch_eq (by simp [Place.IsInf]), exp_add, exp_log (by norm_num), two_mul]
    exact (AbsoluteValue.add_le _ _ _).trans (add_le_add hx hy)
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf]), zero_add]
    exact (FinPlace.isNonarchimedean w x y).trans (max_le hx hy)

lemma local_poly {σ : Type*} (P : MvPolynomial σ ℚ) :
    ∃ C : Place ℚ → ℝ, Light C ∧ ∀ (v : Place ℚ) (u : σ → ℚ), UnitBox v u →
      v.abv (eval u P) ≤ exp (C v) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_, light_log (P := Place ℚ) a, fun v _ _ => ?_⟩
    rw [eval_C, abv_place]
    exact le_exp_log _
  | add p q hp hq =>
    obtain ⟨A, hA, hp⟩ := hp
    obtain ⟨B, hB, hq⟩ := hq
    refine ⟨_, (light_arch (log 2)).add (hA.max hB), fun v u hu => ?_⟩
    rw [map_add]
    exact abv_sum v ((hp v u hu).trans (exp_le_exp.mpr (le_max_left _ _)))
      ((hq v u hu).trans (exp_le_exp.mpr (le_max_right _ _)))
  | mul_X p i hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A, hA, fun v u hu => ?_⟩
    rw [map_mul, eval_X, map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (hu i)).trans (hp v u hu)

lemma ideal_bound {σ ι : Type*} (g : ι → MvPolynomial σ ℚ) {P : MvPolynomial σ ℚ}
    (h : P ∈ Ideal.span (Set.range g)) :
    ∃ C : Place ℚ → ℝ, Light C ∧
      ∀ (v : Place ℚ) (u : σ → ℚ), UnitBox v u → ∀ A : ℝ,
      (∀ j, v.abv (eval u (g j)) ≤ exp A) → v.abv (eval u P) ≤ exp (C v + A) := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j, rfl⟩ := hp
    exact ⟨_, light_zero, fun _ _ _ _ hj => by simpa using hj j⟩
  | zero =>
    exact ⟨_, light_zero, fun _ _ _ _ _ => by simp [exp_nonneg]⟩
  | add p q _ _ hp hq =>
    obtain ⟨C, hC, hp⟩ := hp
    obtain ⟨D, hD, hq⟩ := hq
    refine ⟨_, (light_arch (log 2)).add (hC.max hD), fun v u hu A hj => ?_⟩
    rw [map_add, add_assoc]
    exact abv_sum v ((hp v u hu A hj).trans (exp_le_exp.mpr (add_le_add_left
      (le_max_left _ _) _))) ((hq v u hu A hj).trans (exp_le_exp.mpr
        (add_le_add_left (le_max_right _ _) _)))
  | smul p q _ hq =>
    obtain ⟨C, hC, hp⟩ := local_poly p
    obtain ⟨D, hD, hq⟩ := hq
    refine ⟨_, hC.add hD, fun v u hu A hj => ?_⟩
    rw [smul_eq_mul, map_mul, map_mul, add_assoc, exp_add]
    exact mul_le_mul (hp v u hu) (hq v u hu A hj) (v.abv.nonneg _) (exp_pos _).le

/-- Rescales a bounded integer tuple `x : σ → ℤ` with `x d ≠ 0` onto the `v`-adic unit sphere. -/
lemma normalize_unit_sphere {σ : Type*} [Fintype σ] {X K : ℕ} (v : Place ℚ)
    {x : σ → ℤ} (hb : ∀ j, (x j).natAbs ≤ X ^ K) {d : σ} (hd : x d ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ log (v.abv (x d)) - arch v (K * log X) ≤ log (v.abv t) ∧
      UnitBox v (fun j => t * ((x j : ℚ) / (x d : ℚ))) ∧
      ∃ r : σ, v.abv (t * ((x r : ℚ) / (x d : ℚ))) = 1 := by
  have hne : (univ : Finset σ).Nonempty := ⟨d, mem_univ d⟩
  obtain ⟨r, _, hr⟩ := exists_max_image univ (fun j => v.abv (x j)) hne
  have hd' : (x d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hr_pos : 0 < v.abv (x r) := (v.abv.pos hd').trans_le (hr d (mem_univ d))
  have hr0 : (x r : ℚ) ≠ 0 := fun hh => hr_pos.ne' (by rw [hh, map_zero])
  have he (j : σ) :
      ((x d : ℚ) / (x r : ℚ)) * ((x j : ℚ) / (x d : ℚ)) = (x j : ℚ) / (x r : ℚ) := by
    field_simp
  refine ⟨(x d : ℚ) / (x r : ℚ), div_ne_zero hd' hr0, ?_, ?_, r, ?_⟩
  · rw [map_div₀, log_div (v.abv.pos hd').ne' hr_pos.ne']
    exact sub_le_sub_left (log_int_le v _ (by exact_mod_cast hr0) (hb r)) _
  · intro j
    dsimp only
    rw [he, map_div₀]
    exact (div_le_one hr_pos).mpr (hr j (mem_univ j))
  · rw [he, div_self hr0, map_one]

/-- Evaluation of an integer multivariate polynomial at a vector over any commutative ring. -/
def polyValue {σ R : Type*} [CommRing R] (F : MvPolynomial σ ℤ) (u : σ → R) : R :=
  eval u (MvPolynomial.map (Int.castRingHom R) F)

lemma alg_eval {σ : Type*} (p : MvPolynomial σ ℤ) {L : Type*} [Field L] [CharZero L]
    (x : σ → L) :
    aeval x (MvPolynomial.map (Int.castRingHom ℚ) p) = polyValue p x := by
  unfold polyValue
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, eval_X, hp]

/-- Projective gradient nonvanishing over `ℚ̄`: the partial derivatives of `F` have no common
nonzero root. -/
def ProjectiveSmooth {σ : Type*} (F : MvPolynomial σ ℤ) : Prop :=
  ∀ x : σ → AlgebraicClosure ℚ, (∀ j, polyValue (pderiv j F) x = 0) → x = 0

/-- Uniform placewise Nullstellensatz lower bound for the partial derivatives of `F` on the
`v`-adic unit sphere. -/
structure ProjectiveLoss {σ : Type*} (F : MvPolynomial σ ℤ) where
  e : Place ℚ → ℝ
  light : Light e
  nonneg : ∀ v, 0 ≤ e v
  bound : ∀ (v : Place ℚ) (y : σ → ℚ), UnitBox v y → (∃ i, v.abv (y i) = 1) →
    ∃ j, exp (-e v) ≤ v.abv (polyValue (pderiv j F) y)

lemma ProjectiveSmooth.coordinate {σ : Type*} [Fintype σ] [DecidableEq σ] {F : MvPolynomial σ ℤ}
    (h : ProjectiveSmooth F) (r : σ) :
    ∃ k : ℕ, (X r : MvPolynomial σ ℚ) ^ k ∈
      Ideal.span (Set.range fun j => MvPolynomial.map (Int.castRingHom ℚ) (pderiv j F)) := by
  change X r ∈
    (Ideal.span (Set.range fun j => MvPolynomial.map (Int.castRingHom ℚ) (pderiv j F))).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), mem_vanishingIdeal_iff]
  intro x hx
  have he : x = 0 := by
    refine h x fun j => ?_
    rw [← alg_eval]
    exact mem_zeroLocus_iff.mp hx _ (Ideal.subset_span (Set.mem_range_self j))
  rw [aeval_X, he]
  rfl

theorem ProjectiveSmooth.loss {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F : MvPolynomial σ ℤ} (h : ProjectiveSmooth F) : Nonempty (ProjectiveLoss F) := by
  choose k hk using h.coordinate
  choose C hC hc using fun r => ideal_bound _ (hk r)
  let e (v : Place ℚ) := ∑ r, |C r v|
  have hl : Light e := light_sum (f := fun r v => |C r v|) (fun r _ => (hC r).abs)
  refine ⟨⟨e, hl, fun _ => sum_nonneg fun _ _ => abs_nonneg _, ?_⟩⟩
  rintro v u hu ⟨r, hr⟩
  have hne : (univ : Finset σ).Nonempty := ⟨r, mem_univ r⟩
  have he : C r v ≤ e v := (le_abs_self _).trans
    (single_le_sum (f := fun i => |C i v|) (fun _ _ => abs_nonneg _) (mem_univ r))
  obtain ⟨j, _, hj⟩ := exists_max_image univ
    (fun i => v.abv (polyValue (pderiv i F) u)) hne
  refine ⟨j, ?_⟩
  by_contra! hlt
  let a := (v.abv (polyValue (pderiv j F) u) + exp (-e v)) / 2
  have hp : 0 < a := by
    have := v.abv.nonneg (polyValue (pderiv j F) u)
    unfold a
    positivity
  have ha : a < exp (-e v) := by unfold a; linarith
  have hh := hc r v u hu (log a) (fun i => by
    rw [exp_log hp]
    exact (hj i (mem_univ _)).trans (by unfold a; linarith))
  rw [map_pow, eval_X, map_pow, hr, one_pow, one_le_exp_iff] at hh
  have : log a < -e v := (log_lt_iff_lt_exp hp).mpr ha
  linarith

lemma ProjectiveSmooth.perm {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ ℤ}
    (hs : ProjectiveSmooth F) (e : Equiv.Perm σ) :
    ProjectiveSmooth (rename e F) := by
  intro u hu
  have he : u ∘ e = 0 := by
    refine hs _ fun j => ?_
    have hh := hu (e j)
    rwa [pderiv_rename e.injective, polyValue, map_rename, eval_rename] at hh
  ext j
  simpa using congrFun he (e.symm j)

lemma ProjectiveSmooth.regular {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ ℤ}
    (hs : ProjectiveSmooth F) {x : σ → ℤ} (hx : x ≠ 0) :
    ∃ j : σ, eval x (pderiv j F) ≠ 0 := by
  by_contra! h
  let q := Int.castRingHom (AlgebraicClosure ℚ)
  apply hx
  have he : q ∘ x = 0 := by
    refine hs _ fun j => ?_
    rw [polyValue, ← map_eval]
    exact (congrArg q (h j)).trans (map_zero q)
  ext j
  exact Int.cast_injective (α := AlgebraicClosure ℚ) (by
    change q (x j) = q 0
    rw [map_zero]
    exact congrFun he j)

end TruthMines.Core.NumberTheory.AdelicPlaceCharges

end
