module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeShift
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.Holonomy
import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity
import TruthMines.Core.MeasureTheory.GaugeTheory.OSReflectionPositivity
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.LogMean.WilsonContour

/-!
# Reflection positivity of rectangular Wilson loops

For the periodic Wilson law on a four-dimensional torus, at every `0 ≤ β`, let `w a` be the
expectation of `Re tr U` for the rectangle with sides `a` and `b`. If the torus has even length in
the direction of the side `a`, and the rectangle is short compared with it, then

* `0 ≤ w a` (`wilsonExpectation_rectangle_nonneg`);
* `w (a + 1) ^ 2 ≤ w a * w (a + 2)` (`wilsonExpectation_rectangle_sq_le`).

So `-log w` is concave in a side as long as `w` is positive. Positivity is not claimed here, and it
fails at `β = 0`, where a plaquette has mean zero for `N ≥ 2`. The loop is cut by a reflection plane orthogonal to the side
`a`: a plane of sites if the two halves have total length `2 n`, a plane between sites if it is
`2 n + 1`. The two halves are open lines, and the loop is the sum over their matrix entries of a
product of an observable with its reflection.

A third statement concerns a single plaquette `p`: its mean is still nonnegative when its own
coupling is switched off (`wilsonExpectation_plaquette_mul_exp_nonneg`). This is the input for a
positive lower bound of the plaquette mean which does not depend on the volume.

Reference: E. Seiler, *Phys. Rev. D* 18 (1978) 482–483; C. Bachas, *Phys. Rev. D* 33 (1986)
2723–2725.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Matrix

variable {N : ℕ} {L : Fin 4 → ℕ}

/-! ## Reflected and translated lines -/

theorem straightHolonomy_timeShiftConfig (τ : ZMod (L 0)) (U : GaugeConfig N L)
    (μ : Fin 4) (n : ℕ) (x : Site4D L) :
    straightHolonomy (timeShiftConfig τ U) μ n x = straightHolonomy U μ n (timeShiftSite τ x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [straightHolonomy, straightHolonomy, ih, timeShiftConfig_apply,
      timeShiftSite_shiftSite]

private theorem straightHolonomy_translateConfig (d : Site4D L) (U : GaugeConfig N L)
    (μ : Fin 4) (n : ℕ) (x : Site4D L) :
    straightHolonomy (translateConfig d U) μ n x = straightHolonomy U μ n (x + d) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [straightHolonomy, straightHolonomy, ih, shiftSite_add]; rfl

theorem straightHolonomy_siteReflect_space (U : GaugeConfig N L) {ν : Fin 4} (hν : ν ≠ 0)
    (n : ℕ) (x : Site4D L) :
    straightHolonomy (siteReflectConfig U) ν n x = straightHolonomy U ν n (siteReflect x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [straightHolonomy, straightHolonomy, ih, siteReflect_shiftSite_spatial x hν]
    simp [siteReflectConfig, reflectPartnerLink, hν]

theorem straightHolonomy_siteReflect_time (U : GaugeConfig N L) (n : ℕ) (x : Site4D L) :
    straightHolonomy (siteReflectConfig U) 0 n x =
      (straightHolonomy U 0 n (siteReflect (shiftSiteN x 0 n)))⁻¹ := by
  induction n generalizing x with
  | zero => simp [straightHolonomy]
  | succ n ih =>
    have h : shiftSiteN (siteReflect (shiftSiteN (shiftSite x 0) 0 n)) 0 n =
        siteReflectShift x := by
      funext κ
      by_cases hκ : κ = 0
      · subst hκ
        simp [shiftSiteN_coord, siteReflect, siteReflectShift, shiftSite]
        ring
      · simp [shiftSiteN_coord, siteReflect, siteReflectShift, shiftSite, hκ]
    rw [straightHolonomy, ih, shiftSiteN_succ, straightHolonomy_add, h, _root_.mul_inv_rev]
    simp [straightHolonomy, siteReflectConfig, reflectPartnerLink]

/-! ## The two halves of a loop -/

/-- Up along time, across in direction `ν`, and down again. -/
private def halfLoop (U : GaugeConfig N L) (x : Site4D L) (ν : Fin 4) (b n : ℕ) : SUN N :=
  straightHolonomy U 0 n x * straightHolonomy U ν b (shiftSiteN x 0 n) *
    (straightHolonomy U 0 n (shiftSiteN x ν b))⁻¹

private theorem continuous_halfLoop (x : Site4D L) (ν : Fin 4) (b n : ℕ) :
    Continuous fun U : GaugeConfig N L => halfLoop U x ν b n :=
  ((continuous_straightHolonomy 0 n x).mul (continuous_straightHolonomy ν b _)).mul
    (continuous_straightHolonomy 0 n _).inv

private theorem halfLoop_siteReflect (U : GaugeConfig N L) {ν : Fin 4} (hν : ν ≠ 0) (b n : ℕ)
    (x : Site4D L) :
    halfLoop (siteReflectConfig U) x ν b n =
      (straightHolonomy U 0 n (siteReflect (shiftSiteN x 0 n)))⁻¹ *
        straightHolonomy U ν b (siteReflect (shiftSiteN x 0 n)) *
        straightHolonomy U 0 n (shiftSiteN (siteReflect (shiftSiteN x 0 n)) ν b) := by
  have h : siteReflect (shiftSiteN (shiftSiteN x ν b) 0 n) =
      shiftSiteN (siteReflect (shiftSiteN x 0 n)) ν b := by
    funext κ
    by_cases hκ : κ = 0
    · subst hκ; simp [shiftSiteN_coord, siteReflect, hν.symm]
    · simp [shiftSiteN_coord, siteReflect, hκ]
  rw [halfLoop, straightHolonomy_siteReflect_time, straightHolonomy_siteReflect_time,
    straightHolonomy_siteReflect_space U hν, inv_inv, h]

/-- Gluing the reflected lower half, `c` links across the reflection plane, and the upper half. -/
private theorem trace_halfLoop_mul_inv {U : GaugeConfig N L} {V : SUN N} {x y : Site4D L}
    {ν : Fin 4} {b m n c : ℕ} (hy : shiftSiteN y 0 (m + c) = x)
    (h₁ : straightHolonomy U 0 c (shiftSiteN y 0 m) = 1)
    (h₂ : straightHolonomy U 0 c (shiftSiteN (shiftSiteN y ν b) 0 m) = 1)
    (hV : V = (straightHolonomy U 0 m y)⁻¹ * straightHolonomy U ν b y *
      straightHolonomy U 0 m (shiftSiteN y ν b)) :
    (halfLoop U x ν b n * V⁻¹).1.trace =
      (rectangleHolonomy U y 0 ν (m + c + n) b).1.trace := by
  have hy' : shiftSiteN (shiftSiteN y ν b) 0 (m + c) = shiftSiteN x ν b := by
    rw [← hy, shiftSiteN_comm]
  have hrect : rectangleHolonomy U y 0 ν (m + c + n) b =
      straightHolonomy U 0 m y * (halfLoop U x ν b n * V⁻¹) * (straightHolonomy U 0 m y)⁻¹ := by
    rw [rectangleHolonomy, straightHolonomy_add U 0 (m + c) n y,
      straightHolonomy_add U 0 (m + c) n (shiftSiteN y ν b), hy, hy', straightHolonomy_add U 0 m c,
      straightHolonomy_add U 0 m c, h₁, h₂, shiftSiteN_add, hy, hV, halfLoop]
    group
  rw [hrect]
  change _ = ((straightHolonomy U 0 m y).1 * _ * ((straightHolonomy U 0 m y)⁻¹).1).trace
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  change _ = (((straightHolonomy U 0 m y)⁻¹ * straightHolonomy U 0 m y).1 * _).trace
  rw [inv_mul_cancel]
  simp

theorem trace_mul_inv_eq_sum (A B : SUN N) :
    (A * B⁻¹).1.trace = ∑ p : Fin N × Fin N, star (B.1 p.1 p.2) * A.1 p.1 p.2 := by
  change (A.1 * star B.1).trace = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The quadratic form of the matrix entries of `s A + B` against those of `s A' + B'`. -/
private theorem sum_star_mul_eq (s : ℝ) (A B A' B' : SUN N) :
    ∑ p : Fin N × Fin N, star ((s : ℂ) * A'.1 p.1 p.2 + B'.1 p.1 p.2) *
        ((s : ℂ) * A.1 p.1 p.2 + B.1 p.1 p.2) =
      (s : ℂ) ^ 2 * (A * A'⁻¹).1.trace + s * ((B * A'⁻¹).1.trace + (A * B'⁻¹).1.trace) +
        (B * B'⁻¹).1.trace := by
  simp only [trace_mul_inv_eq_sum, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-! ## Loop expectations -/

private theorem continuous_trace_rectangleHolonomy (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    Continuous fun U : GaugeConfig N L => (rectangleHolonomy U x μ ν a b).1.trace := by
  refine (continuous_subtype_val.comp (g := Subtype.val) (?_ : Continuous fun U =>
    rectangleHolonomy U x μ ν a b)).matrix_trace
  exact (((continuous_straightHolonomy μ a x).mul (continuous_straightHolonomy ν b _)).mul
    (continuous_straightHolonomy μ a _).inv).mul (continuous_straightHolonomy ν b x).inv

variable [∀ κ, NeZero (L κ)]

/-- The base point of a rectangle does not matter. -/
theorem wilsonExpectation_rectangle_base (β : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (x y : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    wilsonExpectation N L β (fun U => φ (rectangleHolonomy U x μ ν a b).1.trace.re) =
      wilsonExpectation N L β fun U => φ (rectangleHolonomy U y μ ν a b).1.trace.re := by
  have hshift (z : Site4D L) (κ : Fin 4) (n : ℕ) :
      shiftSiteN z κ n + (x - y) = shiftSiteN (z + (x - y)) κ n := by
    funext i
    by_cases hi : i = κ
    · subst hi; simp [shiftSiteN_coord]; ring
    · simp [shiftSiteN_coord, hi]
  rw [← wilsonExpectation_translateConfig β (x - y)
    (F := fun U => φ (rectangleHolonomy U y μ ν a b).1.trace.re)
    (hφ.comp (Complex.continuous_re.comp (continuous_trace_rectangleHolonomy y μ ν a b)))]
  simp only [rectangleHolonomy, straightHolonomy_translateConfig, hshift, add_sub_cancel]

private theorem re_wilsonExpectationC (β : ℝ) {F : GaugeConfig N L → ℂ} (hF : Continuous F) :
    (wilsonExpectationC N L β F).re = wilsonExpectation N L β fun U => (F U).re := by
  rw [← integral_wilsonMeasure_complex, ← integral_wilsonMeasure]
  exact (Complex.reCLM.integral_comp_comm
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F))).symm

/-- The four loops in the quadratic form of two half loops. -/
private def loopForm (y : ℕ → Site4D L) (ν : Fin 4) (b c i j : ℕ) (s : ℝ)
    (U : GaugeConfig N L) : ℂ :=
  (s : ℂ) ^ 2 * (rectangleHolonomy U (y i) 0 ν (i + c + i) b).1.trace +
    s * ((rectangleHolonomy U (y i) 0 ν (i + c + j) b).1.trace +
      (rectangleHolonomy U (y j) 0 ν (j + c + i) b).1.trace) +
    (rectangleHolonomy U (y j) 0 ν (j + c + j) b).1.trace

private theorem re_wilsonExpectationC_loopForm (β : ℝ) (x : Site4D L) (y : ℕ → Site4D L)
    (ν : Fin 4) (b c i j : ℕ) (s : ℝ) :
    (wilsonExpectationC N L β (loopForm y ν b c i j s)).re =
      s ^ 2 * wilsonExpectation N L β
          (fun U => (rectangleHolonomy U x 0 ν (i + c + i) b).1.trace.re) +
        2 * s * wilsonExpectation N L β
          (fun U => (rectangleHolonomy U x 0 ν (i + c + j) b).1.trace.re) +
        wilsonExpectation N L β
          fun U => (rectangleHolonomy U x 0 ν (j + c + j) b).1.trace.re := by
  have hT (z : Site4D L) (a : ℕ) := continuous_trace_rectangleHolonomy (N := N) z 0 ν a b
  have hre (z : Site4D L) (a : ℕ) := (re_wilsonExpectationC β (hT z a)).trans
    (wilsonExpectation_rectangle_base β (φ := fun t => t) continuous_id z x 0 ν a b)
  unfold loopForm
  rw [wilsonExpectationC_add β
      (f := fun U => (s : ℂ) ^ 2 * (rectangleHolonomy U (y i) 0 ν (i + c + i) b).1.trace +
        s * ((rectangleHolonomy U (y i) 0 ν (i + c + j) b).1.trace +
          (rectangleHolonomy U (y j) 0 ν (j + c + i) b).1.trace))
      ((continuous_const.mul (hT _ _)).add (continuous_const.mul ((hT _ _).add (hT _ _)))) (hT _ _),
    wilsonExpectationC_add β
      (f := fun U => (s : ℂ) ^ 2 * (rectangleHolonomy U (y i) 0 ν (i + c + i) b).1.trace)
      (g := fun U => s * ((rectangleHolonomy U (y i) 0 ν (i + c + j) b).1.trace +
        (rectangleHolonomy U (y j) 0 ν (j + c + i) b).1.trace))
      (continuous_const.mul (hT _ _)) (continuous_const.mul ((hT _ _).add (hT _ _))),
    wilsonExpectationC_const_mul, wilsonExpectationC_const_mul,
    wilsonExpectationC_add β (hT _ _) (hT _ _), ← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.re_ofReal_mul, hre]
  rw [show j + c + i = i + c + j by omega]
  ring

omit [∀ κ, NeZero (L κ)] in
private theorem halfLoop_congr {U V : GaugeConfig N L} {x : Site4D L} {ν : Fin 4} {b n : ℕ}
    (hν : ν ≠ 0)
    (ht : ∀ (z : Site4D L) (k : ℕ), k < n → z 0 = x 0 + k → U (z, 0) = V (z, 0))
    (hs : ∀ z : Site4D L, z 0 = x 0 + n → U (z, ν) = V (z, ν)) :
    halfLoop U x ν b n = halfLoop V x ν b n := by
  unfold halfLoop
  rw [straightHolonomy_congr_slots (U := U) (V := V) (x := x) fun k hk =>
      ht _ k hk (by simp [shiftSiteN_coord]),
    straightHolonomy_congr_slots (U := U) (V := V) (x := shiftSiteN x ν b) fun k hk =>
      ht _ k hk (by simp [shiftSiteN_coord, hν.symm]),
    straightHolonomy_congr_slots (U := U) (V := V) (x := shiftSiteN x 0 n) fun k _ =>
      hs _ (by simp [shiftSiteN_coord, hν.symm])]

/-- Reflection in a plane of sites. -/
private theorem site_quadratic {M : ℕ} (hM : L 0 = 2 * M) (β : ℝ) {ν : Fin 4} (hν : ν ≠ 0)
    (x : Site4D L) (b : ℕ) {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) (s : ℝ) :
    0 ≤ s ^ 2 * wilsonExpectation N L β
          (fun U => (rectangleHolonomy U x 0 ν (i + 0 + i) b).1.trace.re) +
        2 * s * wilsonExpectation N L β
          (fun U => (rectangleHolonomy U x 0 ν (i + 0 + j) b).1.trace.re) +
        wilsonExpectation N L β
          fun U => (rectangleHolonomy U x 0 ν (j + 0 + j) b).1.trace.re := by
  have hL : L 0 ≠ 0 := NeZero.ne _
  let y : ℕ → Site4D L := fun n => siteReflect (shiftSiteN 0 0 n)
  have hy (n : ℕ) : shiftSiteN (y n) 0 (n + 0) = 0 := by
    funext κ
    by_cases hκ : κ = 0
    · subst hκ; simp [y, shiftSiteN_coord, siteReflect]
    · simp [y, shiftSiteN_coord, siteReflect, hκ]
  let F : Fin N × Fin N → GaugeConfig N L → ℂ := fun p U =>
    (s : ℂ) * (halfLoop U 0 ν b i).1 p.1 p.2 + (halfLoop U 0 ν b j).1 p.1 p.2
  have hentry (n : ℕ) (p : Fin N × Fin N) :
      Continuous fun U : GaugeConfig N L => (halfLoop U 0 ν b n).1 p.1 p.2 :=
    (continuous_subtype_val.comp (continuous_halfLoop 0 ν b n)).matrix_elem p.1 p.2
  have hFc (p : Fin N × Fin N) : Continuous (F p) :=
    (continuous_const.mul (hentry i p)).add (hentry j p)
  have hsupp {n : ℕ} (hn : n ≤ M) (U V : GaugeConfig N L)
      (h : ∀ e : Link4D L, IsClosedPosHalfLink M e → U e = V e) :
      halfLoop U 0 ν b n = halfLoop V 0 ν b n := by
    refine halfLoop_congr hν (fun z k hk hz => h _ ?_) fun z hz => h _ ?_
    · rw [Pi.zero_apply, zero_add] at hz
      simp only [IsClosedPosHalfLink, ↓reduceIte, hz]
      rw [ZMod.val_cast_of_lt (by omega)]
      omega
    · rw [Pi.zero_apply, zero_add] at hz
      simp only [IsClosedPosHalfLink, hν, ↓reduceIte, hz]
      rw [ZMod.val_cast_of_lt (by omega)]
      omega
  have hsum (U : GaugeConfig N L) :
      ∑ p, star (F p (siteReflectConfig U)) * F p U = loopForm y ν b 0 i j s U := by
    have ht (m n : ℕ) := trace_halfLoop_mul_inv (U := U) (n := n) (hy m) rfl rfl
      (halfLoop_siteReflect U hν b m 0)
    rw [sum_star_mul_eq, ht, ht, ht, ht]
    rfl
  have h := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) =>
    (wilsonExpectationC_siteReflect_pos hM β (hFc p) fun U V hUV => by
      simp only [F, hsupp hi U V hUV, hsupp hj U V hUV]).2
  rw [← Complex.re_sum, ← wilsonExpectationC_finsetSum _ _
    (fun p U => star (F p (siteReflectConfig U)) * F p U) fun p _ =>
      (continuous_star.comp ((hFc p).comp continuous_siteReflectConfig)).mul (hFc p)] at h
  simp only [hsum] at h
  rwa [re_wilsonExpectationC_loopForm β x] at h

/-! Reflection in a plane between sites. The upper halves start at `linkUpper`, at time one. -/

omit [∀ κ, NeZero (L κ)] in
private theorem linkUpper_time : shiftSite (0 : Site4D L) 0 0 = 1 := by simp [shiftSite]

/-- The lower corner of a loop whose lower half has length `n`. -/
private def linkLower (n : ℕ) : Site4D L :=
  timeShiftSite 1 (siteReflect (shiftSiteN (shiftSite 0 0) 0 n))

omit [∀ κ, NeZero (L κ)] in
private theorem linkLower_time (n : ℕ) : shiftSiteN (linkLower n : Site4D L) 0 n 0 = 0 := by
  simp [linkLower, linkUpper_time, shiftSiteN_coord, siteReflect, timeShiftSite]

omit [∀ κ, NeZero (L κ)] in
private theorem linkLower_shift (n : ℕ) :
    shiftSiteN (linkLower n : Site4D L) 0 (n + 1) = shiftSite 0 0 := by
  funext κ
  by_cases hκ : κ = 0
  · subst hκ; simp [linkLower, shiftSite, shiftSiteN_coord, siteReflect, timeShiftSite]
  · simp [linkLower, shiftSite, shiftSiteN_coord, siteReflect, timeShiftSite, hκ]

omit [∀ κ, NeZero (L κ)] in
private theorem halfLoop_link_congr {M : ℕ} (hM : L 0 = 2 * M) {ν : Fin 4} (hν : ν ≠ 0) (b : ℕ)
    {n : ℕ} (hn : n < M) (U V : GaugeConfig N L)
    (h : ∀ e : Link4D L, IsLinkPosHalf M e → U e = V e) :
    halfLoop U (shiftSite 0 0) ν b n = halfLoop V (shiftSite 0 0) ν b n := by
  have hval {k : ℕ} (hk : k ≤ n) {z : Site4D L} (hz : z 0 = shiftSite (0 : Site4D L) 0 0 + k) :
      (z 0).val = 1 + k := by
    rw [hz, linkUpper_time, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_cast_of_lt (by omega)]
  refine halfLoop_congr hν (fun z k hk hz => h _ ?_) fun z hz => h _ ?_
  · simp only [IsLinkPosHalf, ↓reduceIte, hval hk.le hz]
    omega
  · simp only [IsLinkPosHalf, hν, ↓reduceIte, hval le_rfl hz]
    omega

omit [∀ κ, NeZero (L κ)] in
private theorem trace_halfLoop_linkReflect {M : ℕ} {ν : Fin 4} (hν : ν ≠ 0) (b m n : ℕ)
    {U : GaugeConfig N L} (hU : ∀ e : Link4D L, IsCrossingLink M e → U e = 1) :
    (halfLoop U (shiftSite 0 0) ν b n *
        (halfLoop (linkReflectConfig U) (shiftSite 0 0) ν b m)⁻¹).1.trace =
      (rectangleHolonomy U (linkLower m) 0 ν (m + 1 + n) b).1.trace := by
  have hone {z : Site4D L} (hz : z 0 = 0) : straightHolonomy U 0 1 z = 1 := by
    rw [straightHolonomy, straightHolonomy, mul_one]
    exact hU _ ⟨rfl, Or.inl (by simp [hz])⟩
  have h : timeShiftSite 1 (shiftSiteN (siteReflect (shiftSiteN (shiftSite 0 0) 0 m)) ν b) =
      shiftSiteN (linkLower m : Site4D L) ν b := by
    funext κ
    by_cases hκ : κ = 0
    · subst hκ; simp [linkLower, shiftSiteN_coord, timeShiftSite, hν.symm]
    · simp [linkLower, shiftSiteN_coord, timeShiftSite, hκ]
  refine trace_halfLoop_mul_inv (linkLower_shift m) (hone (linkLower_time m)) (hone ?_) ?_
  · rw [shiftSiteN_comm, shiftSiteN_coord, ite_eq_right hν.symm, linkLower_time]
  · rw [linkReflectConfig, halfLoop_siteReflect _ hν]
    simp only [straightHolonomy_timeShiftConfig, h]
    rfl

omit [∀ κ, NeZero (L κ)] in
private theorem trace_rectangleHolonomy_gaugeTransform (g : Site4D L → SUN N)
    (U : GaugeConfig N L) (z : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    (rectangleHolonomy (gaugeTransform g U) z μ ν a b).1.trace =
      (rectangleHolonomy U z μ ν a b).1.trace := by
  rw [LogMean.rectangleHolonomy_gaugeTransform]
  change ((g z).1 * _ * ((g z)⁻¹).1).trace = _
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  change (((g z)⁻¹ * g z).1 * _).trace = _
  rw [inv_mul_cancel]
  simp

private theorem link_quadratic {M : ℕ} (hM : L 0 = 2 * M) {β : ℝ} (hβ : 0 ≤ β) {ν : Fin 4}
    (hν : ν ≠ 0) (x : Site4D L) (b : ℕ) {i j : ℕ} (hM2 : 2 ≤ M) (hi : i < M) (hj : j < M)
    (s : ℝ) :
    0 ≤ s ^ 2 * wilsonExpectation N L β
          (fun U => (rectangleHolonomy U x 0 ν (i + 1 + i) b).1.trace.re) +
        2 * s * wilsonExpectation N L β
          (fun U => (rectangleHolonomy U x 0 ν (i + 1 + j) b).1.trace.re) +
        wilsonExpectation N L β
          fun U => (rectangleHolonomy U x 0 ν (j + 1 + j) b).1.trace.re := by
  let F : Fin N × Fin N → GaugeConfig N L → ℂ := fun p U =>
    (s : ℂ) * (halfLoop U (shiftSite 0 0) ν b i).1 p.1 p.2 +
      (halfLoop U (shiftSite 0 0) ν b j).1 p.1 p.2
  have hentry (n : ℕ) (p : Fin N × Fin N) :
      Continuous fun U : GaugeConfig N L => (halfLoop U (shiftSite 0 0) ν b n).1 p.1 p.2 :=
    (continuous_subtype_val.comp (continuous_halfLoop _ ν b n)).matrix_elem p.1 p.2
  have hT (z : Site4D L) (a : ℕ) := continuous_trace_rectangleHolonomy (N := N) z 0 ν a b
  have h := (wilsonExpectationC_linkReflect_sum_pos hM hM2 hβ (t := 0) (fun _ => zero_le_one)
    (F := F) (fun p => (continuous_const.mul (hentry i p)).add (hentry j p))
    (fun p U V hUV => by
      simp only [F, halfLoop_link_congr hM hν b hi U V hUV, halfLoop_link_congr hM hν b hj U V hUV])
    (G := loopForm linkLower ν b 1 i j s)
    (((continuous_const.mul (hT _ _)).add (continuous_const.mul ((hT _ _).add (hT _ _)))).add
      (hT _ _))
    (fun g U => by simp only [loopForm, trace_rectangleHolonomy_gaugeTransform]) fun U hU => by
      have ht (m n : ℕ) := trace_halfLoop_linkReflect hν b m n hU
      rw [sum_star_mul_eq, ht, ht, ht, ht]
      simp [loopForm]).2
  rwa [re_wilsonExpectationC_loopForm β x] at h

/-- Reflection in the plane through the middle of a plaquette, whose coupling is switched off. -/
private theorem plaquette_time {β : ℝ} (hβ : 0 ≤ β) (heven : Even (L 0)) (h4 : 4 ≤ L 0)
    {ν : Fin 4} (hν : ν ≠ 0) :
    0 ≤ wilsonExpectation N L β fun U =>
      (rectangleHolonomy U (linkLower 0) 0 ν 1 1).1.trace.re *
        Real.exp (-(β / N * (rectangleHolonomy U (linkLower 0) 0 ν 1 1).1.trace.re)) := by
  classical
  obtain ⟨M, hM⟩ := heven
  rw [← two_mul] at hM
  have hν0 : 0 < ν := Fin.pos_of_ne_zero hν
  let q : CrossingPlaqSub M L := ⟨⟨(linkLower 0, 0, ν), hν0⟩, rfl, Or.inl (by
    have h := linkLower_time (L := L) 0
    rw [shiftSiteN_coord, ite_eq_left rfl, Nat.cast_zero, add_zero] at h
    simp [h])⟩
  have hq (U : GaugeConfig N L) : (∑ p, (Pi.single q 1 : CrossingPlaqSub M L → ℝ) p *
      (plaquetteHolonomy U p.1).1.trace.re) =
        (rectangleHolonomy U (linkLower 0) 0 ν 1 1).1.trace.re := by
    rw [rectangleHolonomy_one_one U _ hν0]
    simp [Pi.single_apply, q]
  have hT := continuous_trace_rectangleHolonomy (N := N) (linkLower 0 : Site4D L) 0 ν 1 1
  have hG : Continuous fun U : GaugeConfig N L =>
      (Real.exp (-(β / N * (rectangleHolonomy U (linkLower 0) 0 ν 1 1).1.trace.re)) : ℂ) *
        (rectangleHolonomy U (linkLower 0) 0 ν 1 1).1.trace :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp hT)).neg)).mul hT
  have h := (wilsonExpectationC_linkReflect_sum_pos hM (by omega) hβ (t := Pi.single q 1)
    (fun p => by rw [Pi.single_apply]; split_ifs <;> norm_num)
    (F := fun (p : Fin N × Fin N) U => (halfLoop U (shiftSite 0 0) ν 1 0).1 p.1 p.2)
    (fun p => (continuous_subtype_val.comp (continuous_halfLoop _ ν 1 0)).matrix_elem p.1 p.2)
    (fun p U V hUV => by
      simp only [halfLoop_link_congr hM hν 1 (by omega : 0 < M) U V hUV]) hG
    (fun g U => by simp only [trace_rectangleHolonomy_gaugeTransform]) fun U hU => by
      rw [hq, ← trace_mul_inv_eq_sum, trace_halfLoop_linkReflect hν 1 0 0 hU]).2
  rw [re_wilsonExpectationC β hG] at h
  refine h.trans_eq (congrArg _ (funext fun U => ?_))
  rw [Complex.re_ofReal_mul, mul_comm]

private theorem sq_le_of_quadratic {A B C : ℝ} (h : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * B + C) :
    B ^ 2 ≤ A * C := by
  have := discrim_le_zero (a := A) (b := 2 * B) (c := C) fun s => by
    linarith [h s]
  rw [discrim] at this
  linarith

private theorem rectangle_time {β : ℝ} (hβ : 0 ≤ β) (heven : Even (L 0)) {ν : Fin 4}
    (hν : ν ≠ 0) (x : Site4D L) (b : ℕ) {a : ℕ} (ha : a + 3 ≤ L 0) :
    let w := fun a : ℕ => wilsonExpectation N L β fun U =>
      (rectangleHolonomy U x 0 ν a b).1.trace.re
    0 ≤ w a ∧ w (a + 1) ^ 2 ≤ w a * w (a + 2) := by
  intro w
  obtain ⟨M, hM⟩ := heven
  rw [← two_mul] at hM
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' a
  · have h₀ := site_quadratic (N := N) hM β hν x b (i := n) (j := n) (by omega) (by omega) 0
    have h := sq_le_of_quadratic
      (site_quadratic (N := N) hM β hν x b (i := n) (j := n + 1) (by omega) (by omega))
    rw [show n + 0 + n = 2 * n by omega] at h₀ h
    rw [show n + 0 + (n + 1) = 2 * n + 1 by omega,
      show n + 1 + 0 + (n + 1) = 2 * n + 2 by omega] at h
    exact ⟨by simpa using h₀, h⟩
  · have h₀ := link_quadratic (N := N) hM hβ hν x b (i := n) (j := n) (by omega) (by omega)
      (by omega) 0
    have h := sq_le_of_quadratic
      (link_quadratic (N := N) hM hβ hν x b (i := n) (j := n + 1) (by omega) (by omega) (by omega))
    rw [show n + 1 + n = 2 * n + 1 by omega] at h₀ h
    rw [show n + 1 + (n + 1) = 2 * n + 1 + 1 by omega,
      show n + 1 + 1 + (n + 1) = 2 * n + 1 + 2 by omega] at h
    exact ⟨by simpa using h₀, h⟩

/-! ## All coordinate planes -/

omit [∀ κ, NeZero (L κ)] in
theorem shiftSiteN_spacetimePerm (σ : Equiv.Perm (Fin 4)) (z : Site4D L) (κ : Fin 4) (n : ℕ) :
    spacetimePermSiteEquiv σ L (shiftSiteN z κ n) =
      shiftSiteN (spacetimePermSiteEquiv σ L z) (σ κ) n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [shiftSiteN_succ, ih, spacetimePermSiteEquiv_shiftSite, shiftSiteN_succ]

omit [∀ κ, NeZero (L κ)] in
theorem straightHolonomy_pullSpacetimePerm (σ : Equiv.Perm (Fin 4))
    (U : GaugeConfig N (spacetimePermDim σ L)) (κ : Fin 4) (n : ℕ) (z : Site4D L) :
    straightHolonomy (pullSpacetimePerm N σ L U) κ n z =
      straightHolonomy U (σ κ) n (spacetimePermSiteEquiv σ L z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [straightHolonomy, straightHolonomy, ih, pullSpacetimePerm_apply,
      spacetimePermSiteEquiv_shiftSite]

omit [∀ κ, NeZero (L κ)] in
theorem rectangleHolonomy_pullSpacetimePerm (σ : Equiv.Perm (Fin 4))
    (U : GaugeConfig N (spacetimePermDim σ L)) (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    rectangleHolonomy (pullSpacetimePerm N σ L U) x μ ν a b =
      rectangleHolonomy U (spacetimePermSiteEquiv σ L x) (σ μ) (σ ν) a b := by
  simp only [rectangleHolonomy, straightHolonomy_pullSpacetimePerm, shiftSiteN_spacetimePerm]

private theorem rectangle_all {β : ℝ} (hβ : 0 ≤ β) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (heven : Even (L μ)) (x : Site4D L) (b : ℕ) {a : ℕ} (ha : a + 3 ≤ L μ) :
    let w := fun a : ℕ => wilsonExpectation N L β fun U =>
      (rectangleHolonomy U x μ ν a b).1.trace.re
    0 ≤ w a ∧ w (a + 1) ^ 2 ≤ w a * w (a + 2) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap μ 0
  have hσ : spacetimePermDim σ L 0 = L μ := by simp [σ, spacetimePermDim]
  have h := rectangle_time (N := N) (L := spacetimePermDim σ L) hβ (by rwa [hσ]) (ν := σ ν)
    (fun h => hμν (σ.injective (by rw [h]; exact Equiv.swap_apply_left μ 0)))
    (spacetimePermSiteEquiv σ L x) b (a := a) (by rwa [hσ])
  have hw (a : ℕ) : wilsonExpectation N (spacetimePermDim σ L) β (fun U =>
      (rectangleHolonomy U (spacetimePermSiteEquiv σ L x) 0 (σ ν) a b).1.trace.re) =
      wilsonExpectation N L β fun U => (rectangleHolonomy U x μ ν a b).1.trace.re := by
    rw [← wilsonExpectation_pullSpacetimePerm N σ L β]
    simp only [rectangleHolonomy_pullSpacetimePerm, σ, Equiv.swap_apply_left]
  simpa only [hw] using h

/-- **Positivity of rectangular Wilson loops.** Let `0 ≤ β`. If the torus has even length in
direction `μ`, the expectation of `Re tr U` for an `a × b` rectangle in the plane `μ, ν` is
nonnegative whenever `a + 3 ≤ L μ`. The side `b` is arbitrary. -/
theorem wilsonExpectation_rectangle_nonneg {β : ℝ} (hβ : 0 ≤ β) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (heven : Even (L μ)) (x : Site4D L) (b : ℕ) {a : ℕ} (ha : a + 3 ≤ L μ) :
    0 ≤ wilsonExpectation N L β fun U => (rectangleHolonomy U x μ ν a b).1.trace.re :=
  (rectangle_all hβ hμν heven x b ha).1

/-- **Log-convexity of rectangular Wilson loops in a side.** Let `0 ≤ β`. If the torus has even
length in direction `μ` and `a + 3 ≤ L μ`, then `w (a + 1) ^ 2 ≤ w a * w (a + 2)` for the
expectation `w a` of `Re tr U` over an `a × b` rectangle in the plane `μ, ν`. -/
theorem wilsonExpectation_rectangle_sq_le {β : ℝ} (hβ : 0 ≤ β) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (heven : Even (L μ)) (x : Site4D L) (b : ℕ) {a : ℕ} (ha : a + 3 ≤ L μ) :
    (wilsonExpectation N L β fun U => (rectangleHolonomy U x μ ν (a + 1) b).1.trace.re) ^ 2 ≤
      (wilsonExpectation N L β fun U => (rectangleHolonomy U x μ ν a b).1.trace.re) *
        wilsonExpectation N L β fun U => (rectangleHolonomy U x μ ν (a + 2) b).1.trace.re :=
  (rectangle_all hβ hμν heven x b ha).2

/-- **A plaquette without its own coupling has nonnegative mean.** Let `0 ≤ β`, and let the torus
have even length `4 ≤ L μ`. The factor `exp (-β Re tr U_p / N)` removes the plaquette `p` from the
Wilson weight, up to a constant. The remaining law is still reflection positive. -/
theorem wilsonExpectation_plaquette_mul_exp_nonneg {β : ℝ} (hβ : 0 ≤ β) {μ ν : Fin 4}
    (hμν : μ ≠ ν) (heven : Even (L μ)) (h4 : 4 ≤ L μ) (x : Site4D L) :
    0 ≤ wilsonExpectation N L β fun U => (rectangleHolonomy U x μ ν 1 1).1.trace.re *
      Real.exp (-(β / N * (rectangleHolonomy U x μ ν 1 1).1.trace.re)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap μ 0
  have hσ : spacetimePermDim σ L 0 = L μ := by simp [σ, spacetimePermDim]
  have h := plaquette_time (N := N) (L := spacetimePermDim σ L) hβ (by rwa [hσ]) (by rwa [hσ])
    (ν := σ ν) fun h => hμν (σ.injective (by rw [h]; exact Equiv.swap_apply_left μ 0))
  have hφ : Continuous fun t : ℝ => t * Real.exp (-(β / N * t)) := by fun_prop
  rw [wilsonExpectation_rectangle_base β hφ _ (spacetimePermSiteEquiv σ L x) 0 (σ ν) 1 1] at h
  rw [← wilsonExpectation_pullSpacetimePerm N σ L β]
  simpa only [rectangleHolonomy_pullSpacetimePerm, σ, Equiv.swap_apply_left] using h

end TruthMines.Core.MeasureTheory.GaugeTheory
