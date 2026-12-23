module

public import TruthMines.BlackHoleUniqueness.DistortedExtremalKerrCollar
public import TruthMines.BlackHoleUniqueness.PolarCharts4

/-!
# Smooth Two-Chart `S²` Stereographic Polar Horizon Collar Extension

Constructs `distortedExtremalKerrPolarData4 a₀ N q : AxisymPolarData4` via double-pole smooth
Hadamard division (`hadamardQuotY2`) of `dekF03`, `dekF13`, `dekF33`, and the conical regularity
numerator `dekConeDelta`, proving (`exists_polarCollar_distortedExtremalKerr`) that for every
`a₀ > 0`, `N : ℕ`, and arbitrary multipole sequence `q : ℕ → ℝ` (including mixed even and odd
multipoles simultaneously), both the North (`isNorth = true`, covering `y = +1`) and South
(`isNorth = false`, covering `y = -1`) 4D stereographic polar metrics
`distortedExtremalKerrPolarMetric4 isNorth a₀ N q` are smooth `C^∞` 4D Lorentzian pure-vacuum
(`SatisfiesEinsteinVacuum4`) spacetimes across a uniform two-sided open collar
`{z ∈ ℝ⁴ | |z 1| < r_*}` around the degenerate (`κ = 0`) Killing horizon `{z 1 = 0}`, compatible
via `pullbackSym2_4 stereoTransition4` on `{X² + Y² ≠ 0}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Pole positivity of `dekBs`, Hadamard division of `dekF03, dekF13, dekF33`, and `dekConeDelta` -/

lemma dekEUs_pos (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    0 < dekEUs N q r y := by
  rw [dekEUs_eq_exp]; exact Real.exp_pos _

lemma dekBs_pole_pos {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    0 < dekBs a₀ N q r 1 ∧ 0 < dekBs a₀ N q r (-1) := by
  rw [dekBs_eq_distortedExtremalKerrB, dekBs_eq_distortedExtremalKerrB,
    distortedExtremalKerrB_eq_Bh, distortedExtremalKerrB_eq_Bh]
  have hCS1 : 1 * weylErnstC a₀ N q r 1 + weylErnstS a₀ N q r 1 =
      a₀ * Real.exp (2 * weylPotentialPhi N q r 1) := by
    unfold weylErnstC weylErnstS; ring
  have hCS2 : (-1 : ℝ) * weylErnstC a₀ N q r (-1) + weylErnstS a₀ N q r (-1) =
      -a₀ * Real.exp (-2 * weylPotentialPhi N q r (-1)) := by
    unfold weylErnstC weylErnstS; ring
  rw [hCS1, hCS2]
  have h1 : 0 < (a₀ * Real.exp (2 * weylPotentialPhi N q r 1)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero ha₀ (Real.exp_ne_zero _))
  have h2 : 0 < (-a₀ * Real.exp (-2 * weylPotentialPhi N q r (-1))) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha₀) (Real.exp_ne_zero _))
  exact ⟨by nlinarith [sq_nonneg (weylErnstX a₀ N q r 1 + a₀)],
         by nlinarith [sq_nonneg (weylErnstX a₀ N q r (-1) + a₀)]⟩

lemma dekDen_pole_ne_zero {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekDen a₀ N q r 1 ≠ 0 ∧ dekDen a₀ N q r (-1) ≠ 0 := by
  rcases dekBs_pole_pos ha₀ N q r with ⟨h1, h2⟩
  unfold dekDen
  exact ⟨ne_of_gt (mul_pos (dekEUs_pos N q r 1) h1),
         ne_of_gt (mul_pos (dekEUs_pos N q r (-1)) h2)⟩

lemma dekF03_pole_zero (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekF03 a₀ N q r 1 = 0 ∧ dekF03 a₀ N q r (-1) = 0 := by
  by_cases ha : a₀ = 0
  · subst ha; unfold dekF03 dekDDt dekCombCt dekDCt; constructor <;> ring
  · rcases dekDen_pole_ne_zero ha N q r with ⟨hd1, hd2⟩
    have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
    have h1 : dekF03 a₀ N q r 1 / dekDen a₀ N q r 1 = 0 := hp.1
    have h2 : dekF03 a₀ N q r (-1) / dekDen a₀ N q r (-1) = 0 := hp.2.2.2.1
    exact ⟨(div_eq_zero_iff.mp h1).resolve_right hd1,
           (div_eq_zero_iff.mp h2).resolve_right hd2⟩

lemma dekF13_pole_zero (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekF13 a₀ N q r 1 = 0 ∧ dekF13 a₀ N q r (-1) = 0 := by
  by_cases ha : a₀ = 0
  · subst ha; unfold dekF13 dekDDt dekCombCt dekDCt dekDA3; constructor <;> ring
  · rcases dekDen_pole_ne_zero ha N q r with ⟨hd1, hd2⟩
    have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
    have h1 : dekF13 a₀ N q r 1 / dekDen a₀ N q r 1 = 0 := hp.2.1
    have h2 : dekF13 a₀ N q r (-1) / dekDen a₀ N q r (-1) = 0 := hp.2.2.2.2.1
    exact ⟨(div_eq_zero_iff.mp h1).resolve_right hd1,
           (div_eq_zero_iff.mp h2).resolve_right hd2⟩

lemma dekF33_pole_zero (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekF33 a₀ N q r 1 = 0 ∧ dekF33 a₀ N q r (-1) = 0 := by
  by_cases ha : a₀ = 0
  · subst ha; unfold dekF33 dekDDt dekCombCt dekDCt dekDA3; constructor <;> ring
  · rcases dekDen_pole_ne_zero ha N q r with ⟨hd1, hd2⟩
    have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
    have h1 : dekF33 a₀ N q r 1 / dekDen a₀ N q r 1 = 0 := hp.2.2.1
    have h2 : dekF33 a₀ N q r (-1) / dekDen a₀ N q r (-1) = 0 := hp.2.2.2.2.2.1
    exact ⟨(div_eq_zero_iff.mp h1).resolve_right hd1,
           (div_eq_zero_iff.mp h2).resolve_right hd2⟩

lemma contDiff_dekF03_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekF03 a₀ N q)) :=
  contDiff_dekF03 a₀ N q

lemma contDiff_dekF13_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekF13 a₀ N q)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekF13 a₀ N q p.1 p.2)
  unfold dekF13
  have hddt := contDiff_dekDDt a₀ N q
  have heus := contDiff_dekEUs N q
  have hda3 := contDiff_dekDA3 a₀ N q
  have hup := contDiff_dekUp N q
  have hcct := contDiff_dekCombCt a₀ N q
  fun_prop

lemma contDiff_dekF33_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekF33 a₀ N q)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekF33 a₀ N q p.1 p.2)
  unfold dekF33
  have hddt := contDiff_dekDDt a₀ N q
  have heus := contDiff_dekEUs N q
  have hda3 := contDiff_dekDA3 a₀ N q
  have hup := contDiff_dekUp N q
  have hcct := contDiff_dekCombCt a₀ N q
  fun_prop

lemma hasDerivAt_dekF33_pole (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    HasDerivAt (dekF33 a₀ N q r) (-2 * (dekBs a₀ N q r 1) ^ 2) 1 ∧
    HasDerivAt (dekF33 a₀ N q r) (2 * (dekBs a₀ N q r (-1)) ^ 2) (-1) := by
  by_cases ha : a₀ = 0
  · subst ha
    have hBs : ∀ y, dekBs 0 N q r y = r ^ 2 := by
      intro y; unfold dekBs dekDB; ring
    have hF : dekF33 0 N q r = fun y : ℝ => -(y ^ 2 - 1) * r ^ 4 := by
      ext y; unfold dekF33 dekDDt dekCombCt dekDCt dekDA3; ring
    rw [hBs 1, hBs (-1), hF]
    constructor
    · exact ((((hasDerivAt_pow 2 (1 : ℝ)).sub_const (1 : ℝ)).neg).mul_const (r ^ 4)).congr_deriv
        (by ring)
    · exact ((((hasDerivAt_pow 2 (-1 : ℝ)).sub_const (1 : ℝ)).neg).mul_const (r ^ 4)).congr_deriv
        (by ring)
  · rcases hasDerivAt_dekNum33_pole a₀ N q r with ⟨hd1, hd2⟩
    rw [← dekBs_eq_distortedExtremalKerrB] at hd1 hd2
    rcases dekDen_pole_ne_zero ha N q r with ⟨hden1, hden2⟩
    have hden_cont : Continuous (fun y : ℝ => dekDen a₀ N q r y) :=
      ((contDiff_dekDen a₀ N q).comp (contDiff_const.prodMk contDiff_id)).continuous
    have heq_of_ne : ∀ y : ℝ, dekDen a₀ N q r y ≠ 0 →
        dekF33 a₀ N q r y = dekNum33 a₀ N q r y := by
      intro y hy_ne
      have hent := (distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 0 r y 0)).2.2.2.2.2.2.1
      simp only [mkVec4_one, mkVec4_two] at hent
      change dekF33 a₀ N q r y / dekDen a₀ N q r y =
        dekNum33 a₀ N q r y / (Real.exp (2 * weylPotentialU N q r y) *
          distortedExtremalKerrB a₀ N q r y) at hent
      rw [← dekEUs_eq_exp, ← dekBs_eq_distortedExtremalKerrB] at hent
      change dekF33 a₀ N q r y / dekDen a₀ N q r y = dekNum33 a₀ N q r y / dekDen a₀ N q r y at hent
      exact (div_left_inj' hy_ne).mp hent
    have hev1 : dekF33 a₀ N q r =ᶠ[𝓝 (1 : ℝ)] dekNum33 a₀ N q r := by
      filter_upwards [hden_cont.continuousAt.eventually_ne hden1] with y hy
      exact heq_of_ne y hy
    have hev2 : dekF33 a₀ N q r =ᶠ[𝓝 (-1 : ℝ)] dekNum33 a₀ N q r := by
      filter_upwards [hden_cont.continuousAt.eventually_ne hden2] with y hy
      exact heq_of_ne y hy
    exact ⟨hd1.congr_of_eventuallyEq hev1, hd2.congr_of_eventuallyEq hev2⟩

lemma hadamardQuotY2_dekF33_pole (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    hadamardQuotY2 (dekF33 a₀ N q) r 1 = (dekBs a₀ N q r 1) ^ 2 ∧
    hadamardQuotY2 (dekF33 a₀ N q) r (-1) = (dekBs a₀ N q r (-1)) ^ 2 := by
  have hpv := hadamardQuotY2_pole_values (contDiff_dekF33_2d a₀ N q)
    (fun s => (dekF33_pole_zero a₀ N q s).1)
    (fun s => (dekF33_pole_zero a₀ N q s).2) r
  rcases hasDerivAt_dekF33_pole a₀ N q r with ⟨hd1, hd2⟩
  rw [hd1.deriv, hd2.deriv] at hpv
  exact ⟨by linarith [hpv.1], by linarith [hpv.2]⟩

/-- Conical-regularity numerator `(dekBs)² * dekEVs - hadamardQuotY2 dekF33`, which is jointly `C^∞`
on `ℝ²` and vanishes identically at both poles `y = ±1` for all `(a₀, r) ∈ ℝ²`. -/
def dekConeDelta (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y - hadamardQuotY2 (dekF33 a₀ N q) r y

lemma contDiff_dekConeDelta_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekConeDelta a₀ N q)) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (dekBs a₀ N q p.1 p.2) ^ 2 * dekEVs N q p.1 p.2) :=
    ((contDiff_dekBs a₀ N q).pow 2).mul (contDiff_dekEVs N q)
  exact h1.sub (contDiff_hadamardQuotY2 (contDiff_dekF33_2d a₀ N q))

lemma dekConeDelta_pole_zero (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekConeDelta a₀ N q r 1 = 0 ∧ dekConeDelta a₀ N q r (-1) = 0 := by
  rcases hadamardQuotY2_dekF33_pole a₀ N q r with ⟨hq1, hq2⟩
  have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
  have hv1 : dekEVs N q r 1 = 1 := by rw [dekEVs_eq_exp, hp.2.2.2.2.2.2.2.2.1]; simp
  have hv2 : dekEVs N q r (-1) = 1 := by rw [dekEVs_eq_exp, hp.2.2.2.2.2.2.2.2.2]; simp
  unfold dekConeDelta
  rw [hq1, hq2, hv1, hv2]
  exact ⟨by ring, by ring⟩

/-- `AxisymPolarData4` record for `distortedExtremalKerrMetric4 a₀ N q`. -/
def distortedExtremalKerrPolarData4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) : AxisymPolarData4 where
  F00 := fun r y => dekF00 a₀ N q r y / dekDen a₀ N q r y
  F01 := fun r y => dekF01 a₀ N q r y / dekDen a₀ N q r y
  F11 := fun r y => dekF11 a₀ N q r y / dekDen a₀ N q r y
  F02 := fun _ _ => 0
  H03 := fun r y => hadamardQuotY2 (dekF03 a₀ N q) r y / dekDen a₀ N q r y
  H13 := fun r y => hadamardQuotY2 (dekF13 a₀ N q) r y / dekDen a₀ N q r y
  H22 := fun r y => ((dekBs a₀ N q r y) ^ 2 * dekEVs N q r y) / dekDen a₀ N q r y
  H23 := fun _ _ => 0
  H33 := fun r y => hadamardQuotY2 (dekF33 a₀ N q) r y / dekDen a₀ N q r y
  Qpos := fun r y => ((1 + y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y) / dekDen a₀ N q r y
  Qneg := fun r y => ((1 - y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y) / dekDen a₀ N q r y
  hQpos := by
    intro r y
    have hfac := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ N q)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).1)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).2) r y
    have hsub : (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y - hadamardQuotY2 (dekF33 a₀ N q) r y =
        (1 - y ^ 2) * hadamardQuotY2 (dekConeDelta a₀ N q) r y := hfac.symm
    simp only [div_eq_mul_inv]
    linear_combination (dekDen a₀ N q r y)⁻¹ * hsub
  hQneg := by
    intro r y
    have hfac := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ N q)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).1)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).2) r y
    have hsub : (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y - hadamardQuotY2 (dekF33 a₀ N q) r y =
        (1 - y ^ 2) * hadamardQuotY2 (dekConeDelta a₀ N q) r y := hfac.symm
    simp only [div_eq_mul_inv]
    linear_combination (dekDen a₀ N q r y)⁻¹ * hsub

/-- Smooth North (`isNorth = true`) and South (`isNorth = false`) 4D stereographic polar metrics
extending `distortedExtremalKerrMetric4 a₀ N q` across both poles `(X, Y) = (0, 0)` (`y = ±1`). -/
def distortedExtremalKerrPolarMetric4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    Sym2Field4 :=
  stereoSym2OfPolarData4 isNorth (distortedExtremalKerrPolarData4 a₀ N q)

lemma cylSym2_distortedExtremalKerrPolarData4_eq {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {x : Vec4}
    (hB : dekBs a₀ N q (x 1) (x 2) ≠ 0) :
    cylSym2OfPolarData4 (distortedExtremalKerrPolarData4 a₀ N q) x =
      distortedExtremalKerrMetric4 a₀ N q x := by
  have h03 := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekF03_2d a₀ N q)
    (fun s => (dekF03_pole_zero a₀ N q s).1)
    (fun s => (dekF03_pole_zero a₀ N q s).2) (x 1) (x 2)
  have h13 := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekF13_2d a₀ N q)
    (fun s => (dekF13_pole_zero a₀ N q s).1)
    (fun s => (dekF13_pole_zero a₀ N q s).2) (x 1) (x 2)
  have h33 := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekF33_2d a₀ N q)
    (fun s => (dekF33_pole_zero a₀ N q s).1)
    (fun s => (dekF33_pole_zero a₀ N q s).2) (x 1) (x 2)
  have h22 : (((dekBs a₀ N q (x 1) (x 2)) ^ 2 * dekEVs N q (x 1) (x 2)) /
        dekDen a₀ N q (x 1) (x 2)) / (1 - (x 2) ^ 2) =
      dekBs a₀ N q (x 1) (x 2) * dekEVs N q (x 1) (x 2) /
        (dekEUs N q (x 1) (x 2) * (1 - (x 2) ^ 2)) := by
    unfold dekDen
    rw [div_div]
    have hmul : (dekBs a₀ N q (x 1) (x 2)) ^ 2 * dekEVs N q (x 1) (x 2) /
        (dekEUs N q (x 1) (x 2) * dekBs a₀ N q (x 1) (x 2) * (1 - (x 2) ^ 2)) =
        (dekBs a₀ N q (x 1) (x 2) * (dekBs a₀ N q (x 1) (x 2) * dekEVs N q (x 1) (x 2))) /
          (dekBs a₀ N q (x 1) (x 2) * (dekEUs N q (x 1) (x 2) * (1 - (x 2) ^ 2))) := by
      congr 1 <;> ring
    rw [hmul, mul_div_mul_left _ _ hB]
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [cylSym2OfPolarData4, distortedExtremalKerrPolarData4, distortedExtremalKerrMetric4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero]
  · rw [← mul_div_assoc, h03]
  · rw [← mul_div_assoc, h13]
  · exact h22
  · rw [← mul_div_assoc, h03]
  · rw [← mul_div_assoc, h13]
  · rw [← mul_div_assoc, h33]

lemma dek_pole_vr_det (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) (isNorth : Bool) :
    (dekF01 a₀ N q r (poleSign isNorth)) ^ 2 -
      dekF00 a₀ N q r (poleSign isNorth) * dekF11 a₀ N q r (poleSign isNorth) =
    4 * a₀ ^ 4 * (dekDen a₀ N q r (poleSign isNorth)) ^ 2 := by
  by_cases ha : a₀ = 0
  · subst ha; unfold dekF01 dekF00; ring
  · by_cases hr : r = 0
    · subst hr
      unfold dekF01 dekF00 dekDen dekEUs dekBs
      cases isNorth <;> simp [poleSign] <;> ring
    · set y₀ := poleSign isNorth
      have hy0_sq : y₀ ^ 2 = 1 := poleSign_sq isNorth
      rcases dekDen_pole_ne_zero ha N q r with ⟨hd1, hd2⟩
      have hden_ne : dekDen a₀ N q r y₀ ≠ 0 := by
        dsimp [y₀, poleSign]; cases isNorth <;> simp [hd1, hd2]
      have hent := distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 0 r y₀ 0)
      simp only [mkVec4_one, mkVec4_two] at hent
      set EU2 := Real.exp (2 * weylPotentialU N q r y₀)
      set EV2 := Real.exp (2 * weylPotentialV N q r y₀)
      set Ah := weylErnstA a₀ N q r y₀
      set Bh := distortedExtremalKerrB a₀ N q r y₀
      set Ct := weylErnstCt a₀ N q r y₀
      set Dt := weylErnstDt a₀ N q r y₀
      have hden_eq : EU2 * Bh = dekDen a₀ N q r y₀ := by
        dsimp [EU2, Bh]; rw [← dekEUs_eq_exp, ← dekBs_eq_distortedExtremalKerrB]; rfl
      have h00 : dekF00 a₀ N q r y₀ = a₀ ^ 2 * r ^ 2 * Dt := by
        have h := hent.1
        change dekF00 a₀ N q r y₀ / dekDen a₀ N q r y₀ = a₀ ^ 2 * r ^ 2 * Dt / (EU2 * Bh) at h
        rw [hden_eq] at h; exact (div_left_inj' hden_ne).mp h
      have h01 : dekF01 a₀ N q r y₀ = a₀ * (2 * (2 * a₀ + r) * EU2 * Ct - a₀ * Dt) := by
        have h := hent.2.1
        change dekF01 a₀ N q r y₀ / dekDen a₀ N q r y₀ =
          a₀ * (2 * (2 * a₀ + r) * EU2 * Ct - a₀ * Dt) / (EU2 * Bh) at h
        rw [hden_eq] at h; exact (div_left_inj' hden_ne).mp h
      have h11 : r ^ 2 * dekF11 a₀ N q r y₀ =
          a₀ ^ 2 * Dt + Bh ^ 2 * EV2 - (2 * a₀ + r) ^ 2 * EU2 ^ 2 * Ah -
            4 * a₀ * (2 * a₀ + r) * EU2 * Ct := by
        have h := hent.2.2.2.2.2.2.2.2.2.1
        change r ^ 2 * (dekF11 a₀ N q r y₀ / dekDen a₀ N q r y₀) =
          (a₀ ^ 2 * Dt + Bh ^ 2 * EV2 - (2 * a₀ + r) ^ 2 * EU2 ^ 2 * Ah -
            4 * a₀ * (2 * a₀ + r) * EU2 * Ct) / (EU2 * Bh) at h
        rw [← mul_div_assoc, hden_eq] at h; exact (div_left_inj' hden_ne).mp h
      have hADt := weylErnst_A_Dt_eq a₀ N q r y₀
      change Ah * Dt = (1 - y₀ ^ 2) * Bh ^ 2 - 4 * Ct ^ 2 at hADt
      rw [hy0_sq, sub_self, zero_mul, zero_sub] at hADt
      have hEV_pole : EV2 = 1 := by
        have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
        dsimp [EV2, y₀, poleSign]
        cases isNorth <;> simp [hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2]
      have hDt_pole : Dt = -4 * a₀ ^ 2 * EU2 ^ 2 := by
        dsimp [Dt, EU2, y₀, poleSign]
        cases isNorth
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hPhiS : weylPotentialPhi N q r (-1) = -weylPotentialU N q r (-1) := by
            rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_neg_one, mul_neg,
              ← weylPotentialU_eq_r_sq_mul]
          unfold weylErnstDt
          rw [hPhiS]
          have hneg : -4 * -weylPotentialU N q r (-1) = 4 * weylPotentialU N q r (-1) := by ring
          have h4 : Real.exp (4 * weylPotentialU N q r (-1)) =
              (Real.exp (2 * weylPotentialU N q r (-1))) ^ 2 := by
            rw [sq, ← Real.exp_add]; ring_nf
          rw [hneg, h4]; ring
        · simp only [↓reduceIte]
          have hPhiN : weylPotentialPhi N q r 1 = weylPotentialU N q r 1 := by
            rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_one,
              ← weylPotentialU_eq_r_sq_mul]
          unfold weylErnstDt
          rw [hPhiN]
          have h4 : Real.exp (4 * weylPotentialU N q r 1) =
              (Real.exp (2 * weylPotentialU N q r 1)) ^ 2 := by
            rw [sq, ← Real.exp_add]; ring_nf
          rw [h4]; ring
      apply mul_left_cancel₀ (pow_ne_zero 2 hr)
      have hmul : r ^ 2 * ((dekF01 a₀ N q r y₀) ^ 2 -
            dekF00 a₀ N q r y₀ * dekF11 a₀ N q r y₀) =
          r ^ 2 * (dekF01 a₀ N q r y₀) ^ 2 -
            (a₀ ^ 2 * r ^ 2 * Dt) * (r ^ 2 * dekF11 a₀ N q r y₀) := by
        rw [h00]; ring
      rw [hmul, h01, h11, ← hden_eq, hEV_pole, hDt_pole]
      have hADt' : Ah * (-4 * a₀ ^ 2 * EU2 ^ 2) + 4 * Ct ^ 2 = 0 := by
        rw [← hDt_pole]; linarith
      linear_combination (r ^ 2 * a₀ ^ 2 * (2 * a₀ + r) ^ 2 * EU2 ^ 2) * hADt'

/-- Uniform collar `{r | |r| < r_*} × (-2, 2)` on which `dekBs a₀ N q r y > 0`. -/
lemma exists_polarRadius_dekBs_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    ∃ r_star : ℝ, 0 < r_star ∧
      ∀ r ∈ Ioo (-r_star) r_star, ∀ y ∈ Ioo (-2 : ℝ) 2, 0 < dekBs a₀ N q r y := by
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => |dekDB a₀ N q p.1 p.2|) K :=
    (continuous_abs.comp (contDiff_dekDB a₀ N q).continuous).continuousOn
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
  let M : ℝ := |dekDB a₀ N q p₀.1 p₀.2| + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg (dekDB a₀ N q p₀.1 p₀.2)]
  let r_star : ℝ := min (min 1 (a₀ / 2)) (a₀ ^ 2 / (8 * M))
  have hr_star_pos : 0 < r_star :=
    lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  refine ⟨r_star, hr_star_pos, ?_⟩
  intro r hr y hy
  have hr_abs : |r| < r_star := abs_lt.mpr hr
  have hr_min1 : |r| < min 1 (a₀ / 2) := lt_of_lt_of_le hr_abs (min_le_left _ _)
  have hr1 : |r| < 1 := lt_of_lt_of_le hr_min1 (min_le_left _ _)
  have hra : |r| < a₀ / 2 := lt_of_lt_of_le hr_min1 (min_le_right _ _)
  have hrM : |r| < a₀ ^ 2 / (8 * M) := lt_of_lt_of_le hr_abs (min_le_right _ _)
  have hmemK : (r, y) ∈ K :=
    ⟨⟨le_of_lt (abs_lt.mp hr1).1, le_of_lt (abs_lt.mp hr1).2⟩,
     ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
  have habs_le : |dekDB a₀ N q r y| ≤ M := by
    have hle := isMaxOn_iff.mp hp₀_max (r, y) hmemK
    dsimp [M] at hle ⊢; linarith
  have hdb_ge : -M ≤ dekDB a₀ N q r y := neg_le_of_abs_le habs_le
  have hr2_le : r ^ 2 ≤ |r| := by
    have h0 : 0 ≤ |r| := abs_nonneg r
    have hsq : r ^ 2 = |r| * |r| := by rw [← sq, sq_abs]
    nlinarith
  have hr2M : r ^ 2 * M < a₀ ^ 2 / 8 := by
    have h1 : r ^ 2 * M ≤ |r| * M := mul_le_mul_of_nonneg_right hr2_le (le_of_lt hM_pos)
    have h2 : |r| * M < (a₀ ^ 2 / (8 * M)) * M := mul_lt_mul_of_pos_right hrM hM_pos
    have h3 : (a₀ ^ 2 / (8 * M)) * M = a₀ ^ 2 / 8 := by field_simp [ne_of_gt hM_pos]
    linarith
  have ha_sq : a₀ ^ 2 / 4 < (a₀ + r) ^ 2 := by
    have hlow : -(a₀ / 2) < r := (abs_lt.mp hra).1
    nlinarith
  have hprod_ge : -(r ^ 2 * M) ≤ r ^ 2 * dekDB a₀ N q r y := by
    have h := mul_le_mul_of_nonneg_left hdb_ge (sq_nonneg r)
    linarith
  unfold dekBs
  nlinarith [sq_nonneg (a₀ * y)]

private lemma contDiffOn_div_dekDen {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {S : Set (ℝ × ℝ)}
    (N_fn : ℝ → ℝ → ℝ)
    (hN : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => N_fn p.1 p.2))
    (hden : ∀ p ∈ S, dekDen a₀ N q p.1 p.2 ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun r y => N_fn r y / dekDen a₀ N q r y) S :=
  hN.contDiffOn.div (contDiff_dekDen a₀ N q).contDiffOn hden

set_option maxHeartbeats 800000 in
/-- Two-chart `S²` stereographic polar extension of `distortedExtremalKerrMetric4 a₀ N q` across both poles `y = ±1`:
For every `a₀ > 0`, `N : ℕ`, and multipole sequence `q : ℕ → ℝ`, there exists `r_star > 0` such
that on the entire two-sided open 4D polar collar `Ω_pol = {z ∈ ℝ⁴ | |z 1| < r_star}` (`(X, Y) ∈ ℝ²`
unrestricted, covering `(X, Y) = (0, 0)` corresponding to `y = +1` for `isNorth = true` and
`y = -1` for `isNorth = false`):
1. Both `distortedExtremalKerrPolarMetric4 true a₀ N q` and
   `distortedExtremalKerrPolarMetric4 false a₀ N q` satisfy `SatisfiesEinsteinVacuum4` (`C^∞`,
   Lorentzian signature `(-, +, +, +)`, `Ric = 0` everywhere on `Ω_pol`, including at the poles).
2. Both admit `{z ∈ ℝ⁴ | z 1 = 0}` as a smooth embedded degenerate (`κ = 0`) Killing horizon
   (`IsDegenerateKillingHorizon4`) across the poles.
3. Away from the poles, both agree via `pullbackSym2_4` with `distortedExtremalKerrMetric4 a₀ N q`
   and glue smoothly to each other on `{X² + Y² ≠ 0}` via `pullbackSym2_4 stereoTransition4`. -/
theorem exists_polarCollar_distortedExtremalKerr {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    ∃ r_star : ℝ, 0 < r_star ∧
      (∀ isNorth : Bool,
        SatisfiesEinsteinVacuum4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
          {z : Vec4 | |z 1| < r_star} ∧
        IsDegenerateKillingHorizon4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
          horizonGeneratorVec4 {z : Vec4 | |z 1| < r_star} {z : Vec4 | z 1 = 0}) ∧
      (∀ isNorth : Bool, ∀ z : Vec4, |z 1| < r_star → z 2 ≠ 0 →
        pullbackSym2_4 (stereoToCylX4 isNorth) (distortedExtremalKerrMetric4 a₀ N q) z =
          distortedExtremalKerrPolarMetric4 isNorth a₀ N q z) ∧
      (∀ isNorth : Bool, ∀ z : Vec4, |z 1| < r_star → z 3 ≠ 0 →
        pullbackSym2_4 (stereoToCylY4 isNorth) (distortedExtremalKerrMetric4 a₀ N q) z =
          distortedExtremalKerrPolarMetric4 isNorth a₀ N q z) ∧
      (∀ z : Vec4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
        pullbackSym2_4 stereoTransition4 (distortedExtremalKerrPolarMetric4 false a₀ N q) z =
          distortedExtremalKerrPolarMetric4 true a₀ N q z) := by
  obtain ⟨r_star, hr_pos, hBs_pos⟩ := exists_polarRadius_dekBs_pos ha₀ N q
  let I : Set ℝ := Ioo (-r_star) r_star
  let S2 : Set (ℝ × ℝ) := I ×ˢ Ioo (-2 : ℝ) 2
  let D := distortedExtremalKerrPolarData4 a₀ N q
  have hI_eq : {z : Vec4 | |z 1| < r_star} = {z : Vec4 | z 1 ∈ I} := by
    ext z; simp [I, abs_lt]
  have hden_ne : ∀ p ∈ S2, dekDen a₀ N q p.1 p.2 ≠ 0 := fun p hp =>
    ne_of_gt (mul_pos (dekEUs_pos N q p.1 p.2) (hBs_pos p.1 hp.1 p.2 hp.2))
  have hvac_dek := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  let V_cyl : Set Vec4 := {x : Vec4 | x 1 ∈ I ∧ |x 2| < 1}
  have hV_open : IsOpen V_cyl :=
    (isOpen_Ioo.preimage (coordCLM4 1).continuous).inter
      (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)
  have hV_sub : V_cyl ⊆ distortedExtremalKerrDomain4 a₀ N q := by
    intro x ⟨hx1, hx2⟩
    have hy2 : x 2 ∈ Ioo (-2 : ℝ) 2 :=
      ⟨by linarith [(abs_lt.mp hx2).1], by linarith [(abs_lt.mp hx2).2]⟩
    refine ⟨hx2, ?_⟩
    rw [← dekBs_eq_distortedExtremalKerrB]
    exact hBs_pos (x 1) hx1 (x 2) hy2
  have hcyl_eq : ∀ x ∈ V_cyl, cylSym2OfPolarData4 D x = distortedExtremalKerrMetric4 a₀ N q x := by
    intro x ⟨hx1, hx2⟩
    have hy2 : x 2 ∈ Ioo (-2 : ℝ) 2 :=
      ⟨by linarith [(abs_lt.mp hx2).1], by linarith [(abs_lt.mp hx2).2]⟩
    exact cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt (hBs_pos (x 1) hx1 (x 2) hy2))
  have hvac_cyl : SatisfiesEinsteinVacuum4 (cylSym2OfPolarData4 D) V_cyl :=
    { isOpen_domain := hV_open
      smooth := fun μ ν =>
        ((hvac_dek.smooth μ ν).mono hV_sub).congr fun x hx =>
          congr_fun (congr_fun (hcyl_eq x hx) μ) ν
      lorentzian := fun x hx => by
        rw [hcyl_eq x hx]; exact hvac_dek.lorentzian x (hV_sub hx)
      ricci_zero := fun x hx μ ν => by
        rw [ricci4_congr_open hV_open hcyl_eq hx μ ν]
        exact hvac_dek.ricci_zero x (hV_sub hx) μ ν }
  have hF00_0 : ∀ y : ℝ, D.F00 0 y = 0 := by
    intro y; dsimp only [D, distortedExtremalKerrPolarData4]; unfold dekF00; ring
  have hdF00_0 : ∀ y : ℝ, deriv (fun r => D.F00 r y) 0 = 0 := by
    intro y
    let g : ℝ → ℝ := fun r =>
      (-a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) +
        a₀ ^ 2 * dekDDt a₀ N q r y * r ^ 2) / dekDen a₀ N q r y
    have hEq : (fun r => D.F00 r y) = fun r => r ^ 2 * g r := by
      ext r; dsimp only [D, distortedExtremalKerrPolarData4, g]; unfold dekF00; ring
    have hden0 : dekDen a₀ N q 0 y ≠ 0 := by
      have hden_eq : dekDen a₀ N q 0 y = a₀ ^ 2 * (y ^ 2 + 1) := by
        unfold dekDen dekEUs dekBs; ring
      rw [hden_eq]
      exact ne_of_gt (mul_pos (sq_pos_of_pos ha₀) (by linarith [sq_nonneg y]))
    have hg_diff : DifferentiableAt ℝ g 0 := by
      have hddt : DifferentiableAt ℝ (fun r : ℝ => dekDDt a₀ N q r y) 0 :=
        ((contDiff_dekDDt a₀ N q).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by decide) 0
      have hpoly : DifferentiableAt ℝ (fun r : ℝ =>
          -a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1))) 0 :=
        (((differentiableAt_id.const_mul (4 * a₀)).add (differentiableAt_id.pow 2)).mul_const
          (y ^ 2 - 1) |>.const_add (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3))).const_mul (-a₀ ^ 2)
      have hnum_d : DifferentiableAt ℝ (fun r : ℝ =>
          -a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) +
            a₀ ^ 2 * dekDDt a₀ N q r y * r ^ 2) 0 :=
        hpoly.add ((hddt.const_mul (a₀ ^ 2)).mul (differentiableAt_id.pow 2))
      have hden_d : DifferentiableAt ℝ (fun r : ℝ => dekDen a₀ N q r y) 0 :=
        ((contDiff_dekDen a₀ N q).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by decide) 0
      exact hnum_d.div hden_d hden0
    have hd_pow : HasDerivAt (fun r : ℝ => r ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hd : HasDerivAt (fun r => r ^ 2 * g r) 0 0 := by
      simpa using hd_pow.fun_mul hg_diff.hasDerivAt
    rw [hEq, hd.deriv]
  have hF01_ne : ∀ y : ℝ, D.F01 0 y ≠ 0 := by
    intro y
    dsimp only [D, distortedExtremalKerrPolarData4]
    have hnum : dekF01 a₀ N q 0 y = (a₀ ^ 2 * (y ^ 2 + 1)) ^ 2 := by unfold dekF01; ring
    have hden : dekDen a₀ N q 0 y = a₀ ^ 2 * (y ^ 2 + 1) := by unfold dekDen dekEUs dekBs; ring
    have hpos : 0 < a₀ ^ 2 * (y ^ 2 + 1) :=
      mul_pos (sq_pos_of_pos ha₀) (by linarith [sq_nonneg y])
    rw [hnum, hden]
    exact div_ne_zero (ne_of_gt (sq_pos_of_pos hpos)) (ne_of_gt hpos)
  have hH03_0 : ∀ y : ℝ, D.H03 0 y = 0 := by
    intro y
    dsimp only [D, distortedExtremalKerrPolarData4]
    have hf0 : dekF03 a₀ N q 0 = fun _ => (0 : ℝ) := by ext s; unfold dekF03; ring
    have hq0 : hadamardQuotY2 (dekF03 a₀ N q) 0 y = 0 := by
      unfold hadamardQuotY2 hadamardQuotY
      simp [hf0]
    rw [hq0, zero_div]
  have hqCone_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => hadamardQuotY2 (dekConeDelta a₀ N q) p.1 p.2) :=
    contDiff_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ N q)
  have hmain : ∀ isNorth : Bool,
      SatisfiesEinsteinVacuum4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
        {z : Vec4 | |z 1| < r_star} ∧
      IsDegenerateKillingHorizon4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
        horizonGeneratorVec4 {z : Vec4 | |z 1| < r_star} {z : Vec4 | z 1 = 0} := by
    intro isNorth
    rw [hI_eq]
    have hvac_pol : SatisfiesEinsteinVacuum4
        (distortedExtremalKerrPolarMetric4 isNorth a₀ N q) {z : Vec4 | z 1 ∈ I} := by
      refine satisfiesEinsteinVacuum4_stereoSym2OfPolarData4 isNorth D isOpen_Ioo
        (contDiffOn_div_dekDen (dekF00 a₀ N q) (contDiff_dekF00 a₀ N q) hden_ne)
        (contDiffOn_div_dekDen (dekF01 a₀ N q) (contDiff_dekF01 a₀ N q) hden_ne)
        (contDiffOn_div_dekDen (dekF11 a₀ N q) (contDiff_dekF11 a₀ N q) hden_ne)
        contDiffOn_const
        (contDiffOn_div_dekDen (hadamardQuotY2 (dekF03 a₀ N q))
          (contDiff_hadamardQuotY2 (contDiff_dekF03_2d a₀ N q)) hden_ne)
        (contDiffOn_div_dekDen (hadamardQuotY2 (dekF13 a₀ N q))
          (contDiff_hadamardQuotY2 (contDiff_dekF13_2d a₀ N q)) hden_ne)
        contDiffOn_const
        (contDiffOn_div_dekDen (hadamardQuotY2 (dekF33 a₀ N q))
          (contDiff_hadamardQuotY2 (contDiff_dekF33_2d a₀ N q)) hden_ne)
        (contDiffOn_div_dekDen (fun r y => (1 + y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y)
          ((contDiff_const.add contDiff_snd).mul hqCone_cd) hden_ne)
        (contDiffOn_div_dekDen (fun r y => (1 - y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y)
          ((contDiff_const.sub contDiff_snd).mul hqCone_cd) hden_ne)
        hvac_cyl ?_ ?_
      · intro r hr
        have hy0_mem : poleSign isNorth ∈ Ioo (-2 : ℝ) 2 := by
          cases isNorth <;> simp [poleSign] <;> norm_num
        have hden : dekDen a₀ N q r (poleSign isNorth) ≠ 0 := hden_ne (r, _) ⟨hr, hy0_mem⟩
        dsimp only [D, distortedExtremalKerrPolarData4]
        have hdet := dek_pole_vr_det a₀ N q r isNorth
        have hcalc : (dekF01 a₀ N q r (poleSign isNorth) / dekDen a₀ N q r (poleSign isNorth)) ^ 2 -
            (dekF00 a₀ N q r (poleSign isNorth) / dekDen a₀ N q r (poleSign isNorth)) *
              (dekF11 a₀ N q r (poleSign isNorth) / dekDen a₀ N q r (poleSign isNorth)) =
            ((dekF01 a₀ N q r (poleSign isNorth)) ^ 2 -
              dekF00 a₀ N q r (poleSign isNorth) * dekF11 a₀ N q r (poleSign isNorth)) /
              (dekDen a₀ N q r (poleSign isNorth)) ^ 2 := by
          field_simp [hden]
        rw [hcalc, hdet, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]
        exact mul_pos (by norm_num) (pow_pos ha₀ 4)
      · intro r hr
        have hy0_mem : poleSign isNorth ∈ Ioo (-2 : ℝ) 2 := by
          cases isNorth <;> simp [poleSign] <;> norm_num
        dsimp only [D, distortedExtremalKerrPolarData4]
        have hq33 : hadamardQuotY2 (dekF33 a₀ N q) r (poleSign isNorth) =
            (dekBs a₀ N q r (poleSign isNorth)) ^ 2 := by
          rcases hadamardQuotY2_dekF33_pole a₀ N q r with ⟨h1, h2⟩
          cases isNorth <;> simpa [poleSign]
        rw [hq33]
        have hB := hBs_pos r hr _ hy0_mem
        have hden_pos : 0 < dekDen a₀ N q r (poleSign isNorth) :=
          mul_pos (dekEUs_pos N q r _) hB
        exact div_pos (sq_pos_of_pos hB) hden_pos
    have hhor_pol := isDegenerateKillingHorizon4_stereoSym2OfPolarData4 isNorth D
      (by simp [I, hr_pos] : (0 : ℝ) ∈ I) hvac_pol hF00_0 hdF00_0 hF01_ne
      (fun _ => rfl) hH03_0
    exact ⟨hvac_pol, hhor_pol⟩
  refine ⟨r_star, hr_pos, hmain, ?_, ?_, ?_⟩
  · intro isNorth z hz1 hz2
    have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz2) (by linarith [sq_nonneg (z 3)]))
    have hmem : stereoToCylX4 isNorth z ∈ V_cyl :=
      ⟨abs_lt.mp hz1, abs_stereoY_lt_one_of_ne hXY isNorth⟩
    unfold distortedExtremalKerrPolarMetric4
    change _ = stereoSym2OfPolarData4 isNorth D z
    rw [← pullback_stereoToCylX4_eq isNorth D hz2]
    unfold pullbackSym2_4
    rw [hcyl_eq _ hmem]
  · intro isNorth z hz1 hz3
    have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz3) (by linarith [sq_nonneg (z 2)]))
    have hmem : stereoToCylY4 isNorth z ∈ V_cyl :=
      ⟨abs_lt.mp hz1, abs_stereoY_lt_one_of_ne hXY isNorth⟩
    unfold distortedExtremalKerrPolarMetric4
    change _ = stereoSym2OfPolarData4 isNorth D z
    rw [← pullback_stereoToCylY4_eq isNorth D hz3]
    unfold pullbackSym2_4
    rw [hcyl_eq _ hmem]
  · intro z hz
    exact pullback_stereoTransition4_eq D hz

end TruthMines.BlackHoleUniqueness
