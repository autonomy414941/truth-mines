module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.BlackHoleUniqueness.Calculus4

/-!
# Smooth 2D Hadamard Division and 4D Two-Chart Stereographic Polar Geometry on `ℝ × ℝ × S²`

Foundational smooth manifold chart machinery for extending axisymmetric 4D Lorentzian metrics
across both the North (`y = +1`) and South (`y = -1`) poles of
compact `S²` horizon cross-sections:

1. **Smooth 2D Hadamard division (`hadamardQuotY`, `hadamardQuotY2`)**: for any `f : ℝ → ℝ → ℝ`
   jointly `C^∞` on `ℝ²`, `f(r, y₀) = 0` yields `f(r, y) = (y - y₀) * hadamardQuotY f y₀ r y` with
   `hadamardQuotY f y₀` jointly `C^∞` on `ℝ²`, and simultaneous vanishing `f(r, ±1) = 0` yields
   `f(r, y) = (1 - y²) * hadamardQuotY2 f r y` with explicit pole values `∓(1/2) ∂_y f(r, ±1)`.
2. **4D North & South stereographic charts (`cylToStereo4`, `stereoToCylX4`, `stereoToCylY4`,
   `stereoTransition4`)**: exact smooth transition diffeomorphisms and division-free polar pullback
   (`AxisymPolarData4`, `stereoSym2OfPolarData4`) certifying `SatisfiesEinsteinVacuum4` and
   `IsDegenerateKillingHorizon4` across the poles `(X, Y) = (0, 0)`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Smooth 2D parametric unit-interval integration and Hadamard division -/

private lemma contDiff_unitIntegral2D_nat :
    ∀ (k : ℕ) {F : (ℝ × ℝ) → ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) →
      ContDiff ℝ (k : ℕ∞ω) (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F p t)
  | 0, F, hF => by
      rw [Nat.cast_zero, contDiff_zero]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF.continuous 0 1
  | k + 1, F, hF => by
      let F1 : (ℝ × ℝ) → ℝ → ℝ := fun p t => deriv (fun s => F (s, p.2) t) p.1
      let F2 : (ℝ × ℝ) → ℝ → ℝ := fun p t => deriv (fun s => F (p.1, s) t) p.2
      have hF1_eq : Function.uncurry F1 = fun q : (ℝ × ℝ) × ℝ =>
          fderiv ℝ (Function.uncurry F) q ((1, 0), 0) := by
        ext ⟨⟨r, y⟩, t⟩
        have hd : DifferentiableAt ℝ (Function.uncurry F) ((r, y), t) :=
          hF.contDiffAt.differentiableAt (by simp)
        have hline : HasDerivAt (fun s : ℝ => ((s, y), t)) ((1, 0), 0) r :=
          ((hasDerivAt_id r).prodMk (hasDerivAt_const r y)).prodMk (hasDerivAt_const r t)
        exact (hd.hasFDerivAt.comp_hasDerivAt r hline).deriv
      have hF2_eq : Function.uncurry F2 = fun q : (ℝ × ℝ) × ℝ =>
          fderiv ℝ (Function.uncurry F) q ((0, 1), 0) := by
        ext ⟨⟨r, y⟩, t⟩
        have hd : DifferentiableAt ℝ (Function.uncurry F) ((r, y), t) :=
          hF.contDiffAt.differentiableAt (by simp)
        have hline : HasDerivAt (fun s : ℝ => ((r, s), t)) ((0, 1), 0) y :=
          ((hasDerivAt_const y r).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y t)
        exact (hd.hasFDerivAt.comp_hasDerivAt y hline).deriv
      have hdf_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry F)) :=
        hF.fderiv_right (by simp)
      have hF1_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F1) := by
        rw [hF1_eq]; exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0), (0 : ℝ))).contDiff.comp hdf_cd
      have hF2_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F2) := by
        rw [hF2_eq]; exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1), (0 : ℝ))).contDiff.comp hdf_cd
      let F' : (ℝ × ℝ) → ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p t =>
        (F1 p t) • ContinuousLinearMap.fst ℝ ℝ ℝ + (F2 p t) • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hhas : ∀ p₀ : ℝ × ℝ, HasFDerivAt (fun p => ∫ t in (0 : ℝ)..1, F p t)
          ((∫ t in (0 : ℝ)..1, F1 p₀ t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (∫ t in (0 : ℝ)..1, F2 p₀ t) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
        intro p₀
        have hF'_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => F' q.1 q.2) :=
          (hF1_cd.continuous.smul continuous_const).add (hF2_cd.continuous.smul continuous_const)
        let Kset : Set ((ℝ × ℝ) × ℝ) := Metric.closedBall p₀ 1 ×ˢ uIcc (0 : ℝ) 1
        have hK_comp : IsCompact Kset := (isCompact_closedBall p₀ 1).prod isCompact_uIcc
        obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
        have hdom : HasFDerivAt (fun p => ∫ t in (0 : ℝ)..1, F p t)
            (∫ t in (0 : ℝ)..1, F' p₀ t) p₀ := by
          refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
            (s := Metric.closedBall p₀ 1) (bound := fun _ => C)
            (Metric.closedBall_mem_nhds p₀ zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
          · exact Eventually.of_forall fun p =>
              (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
          · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          · exact Filter.Eventually.of_forall fun t ht p hp =>
              hC (p, t) ⟨hp, uIoc_subset_uIcc ht⟩
          · refine Filter.Eventually.of_forall fun t _ p _ => ?_
            have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => F q t) p :=
              ((hF.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by simp))
            have hdf_eq : fderiv ℝ (fun q : ℝ × ℝ => F q t) p = F' p t := by
              refine ContinuousLinearMap.ext fun uv => ?_
              rcases uv with ⟨u, v⟩
              have hdecomp : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
                ext <;> simp
              conv_lhs => rw [hdecomp]
              rw [map_add, map_smul, map_smul]
              have h1 : fderiv ℝ (fun q : ℝ × ℝ => F q t) p (1, 0) = F1 p t := by
                have hl : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
                  (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
                exact (hd.hasFDerivAt.comp_hasDerivAt p.1 hl).deriv.symm
              have h2 : fderiv ℝ (fun q : ℝ × ℝ => F q t) p (0, 1) = F2 p t := by
                have hl : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
                  (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
                exact (hd.hasFDerivAt.comp_hasDerivAt p.2 hl).deriv.symm
              simp [F', h1, h2, mul_comm]
            rw [← hdf_eq]; exact hd.hasFDerivAt
        have hint_lin : (∫ t in (0 : ℝ)..1, F' p₀ t) =
            (∫ t in (0 : ℝ)..1, F1 p₀ t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (∫ t in (0 : ℝ)..1, F2 p₀ t) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          have hi1 : Continuous (fun t => (F1 p₀ t) • ContinuousLinearMap.fst ℝ ℝ ℝ) :=
            (hF1_cd.continuous.comp (continuous_const.prodMk continuous_id)).smul continuous_const
          have hi2 : Continuous (fun t => (F2 p₀ t) • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
            (hF2_cd.continuous.comp (continuous_const.prodMk continuous_id)).smul continuous_const
          dsimp [F']
          rw [intervalIntegral.integral_add (hi1.intervalIntegrable 0 1)
            (hi2.intervalIntegrable 0 1),
            intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
        rwa [hint_lin] at hdom
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (hhas p).differentiableAt, fun h => by simp at h, ?_⟩
      have hfd_eq : fderiv ℝ (fun p => ∫ t in (0 : ℝ)..1, F p t) =
          fun p => (∫ t in (0 : ℝ)..1, F1 p t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (∫ t in (0 : ℝ)..1, F2 p t) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
        funext fun p => (hhas p).fderiv
      rw [hfd_eq]
      exact ((contDiff_unitIntegral2D_nat k hF1_cd).smul contDiff_const).add
        ((contDiff_unitIntegral2D_nat k hF2_cd).smul contDiff_const)

lemma contDiff_unitIntegral2D {F : (ℝ × ℝ) → ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F p t) :=
  contDiff_infty.mpr fun k => contDiff_unitIntegral2D_nat k hF

/-- Smooth 2D Hadamard quotient `(f(r, y) - f(r, y₀)) / (y - y₀)` with respect to the second
variable `y`, defined globally on `ℝ²` by `∫₀¹ ∂_y f(r, y₀ + t (y - y₀)) dt`. -/
def hadamardQuotY (f : ℝ → ℝ → ℝ) (y₀ r y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv (f r) (y₀ + t * (y - y₀))

lemma contDiff_hadamardQuotY {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (y₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (hadamardQuotY f y₀)) := by
  let dy : ℝ × ℝ → ℝ := fun q => fderiv ℝ (Function.uncurry f) q (0, 1)
  have hdy_cd : ContDiff ℝ (⊤ : ℕ∞) dy :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hf.fderiv_right (by simp))
  have hdy_eq : ∀ r s : ℝ, deriv (f r) s = dy (r, s) := by
    intro r s
    have hd : DifferentiableAt ℝ (Function.uncurry f) (r, s) :=
      hf.contDiffAt.differentiableAt (by simp)
    have hl : HasDerivAt (fun u : ℝ => (r, u)) (0, 1) s :=
      (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
    exact (hd.hasFDerivAt.comp_hasDerivAt s hl).deriv
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p t => dy (p.1, y₀ + t * (p.2 - y₀))
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := by
    have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ =>
        (q.1.1, y₀ + q.2 * (q.1.2 - y₀))) := by fun_prop
    exact hdy_cd.comp hmap
  have heq : Function.uncurry (hadamardQuotY f y₀) = fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F p t := by
    ext ⟨r, y⟩
    unfold hadamardQuotY
    refine intervalIntegral.integral_congr fun t _ => hdy_eq r (y₀ + t * (y - y₀))
  rw [heq]
  exact contDiff_unitIntegral2D hF_cd

lemma sub_mul_hadamardQuotY {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (y₀ r y : ℝ) :
    (y - y₀) * hadamardQuotY f y₀ r y = f r y - f r y₀ := by
  have hfr_cd : ContDiff ℝ (⊤ : ℕ∞) (f r) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  let g : ℝ → ℝ := fun t => f r (y₀ + t * (y - y₀))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv (f r) (y₀ + t * (y - y₀)) * (y - y₀)) t := by
    intro t
    have h1 : HasDerivAt (f r) (deriv (f r) (y₀ + t * (y - y₀))) (y₀ + t * (y - y₀)) :=
      (hfr_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => y₀ + s * (y - y₀)) (y - y₀) t := by
      simpa using ((hasDerivAt_id t).mul_const (y - y₀)).const_add y₀
    exact h1.comp t h2
  have hg'_cont : Continuous (fun t => deriv (f r) (y₀ + t * (y - y₀)) * (y - y₀)) := by
    have hd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (f r)) := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (f r)) := hfr_cd.fderiv_right (by simp)
      have he : deriv (f r) = fun s => fderiv ℝ (f r) s 1 := funext fun _ => rfl
      rw [he]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp h1
    exact (hd_cd.continuous.comp (by fun_prop)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
  have hscale : (∫ t in (0 : ℝ)..1, deriv (f r) (y₀ + t * (y - y₀)) * (y - y₀)) =
      (y - y₀) * hadamardQuotY f y₀ r y := by
    unfold hadamardQuotY
    simp_rw [mul_comm _ (y - y₀)]
    exact intervalIntegral.integral_const_mul (y - y₀) _
  rw [← hscale, hftc]
  dsimp [g]
  ring_nf

lemma mul_hadamardQuotY_of_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) {y₀ : ℝ}
    (h0 : ∀ r, f r y₀ = 0) (r y : ℝ) :
    (y - y₀) * hadamardQuotY f y₀ r y = f r y := by
  rw [sub_mul_hadamardQuotY hf y₀ r y, h0 r, sub_zero]

/-- Double-pole smooth Hadamard quotient `f(r, y) / (1 - y²)` for `f` vanishing at `y = ±1`. -/
def hadamardQuotY2 (f : ℝ → ℝ → ℝ) (r y : ℝ) : ℝ :=
  -hadamardQuotY (hadamardQuotY f 1) (-1) r y

lemma contDiff_hadamardQuotY2 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (hadamardQuotY2 f)) :=
  (contDiff_hadamardQuotY (contDiff_hadamardQuotY hf 1) (-1)).neg

lemma one_sub_sq_mul_hadamardQuotY2 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (h1 : ∀ r, f r 1 = 0) (hm1 : ∀ r, f r (-1) = 0) (r y : ℝ) :
    (1 - y ^ 2) * hadamardQuotY2 f r y = f r y := by
  have hq1_cd := contDiff_hadamardQuotY hf 1
  have hq1_m1 : ∀ r', hadamardQuotY f 1 r' (-1) = 0 := by
    intro r'
    have h := mul_hadamardQuotY_of_zero hf h1 r' (-1)
    rw [hm1 r'] at h
    linarith
  have h2 := mul_hadamardQuotY_of_zero hq1_cd hq1_m1 r y
  have h3 := mul_hadamardQuotY_of_zero hf h1 r y
  unfold hadamardQuotY2
  calc
    (1 - y ^ 2) * (-hadamardQuotY (hadamardQuotY f 1) (-1) r y)
      = (y - 1) * ((y - (-1)) * hadamardQuotY (hadamardQuotY f 1) (-1) r y) := by ring
    _ = (y - 1) * hadamardQuotY f 1 r y := by rw [h2]
    _ = f r y := h3

lemma hadamardQuotY2_pole_values {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (h1 : ∀ r, f r 1 = 0) (hm1 : ∀ r, f r (-1) = 0) (r : ℝ) :
    hadamardQuotY2 f r 1 = -(1 / 2 : ℝ) * deriv (f r) 1 ∧
    hadamardQuotY2 f r (-1) = (1 / 2 : ℝ) * deriv (f r) (-1) := by
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (hadamardQuotY2 f r) :=
    (contDiff_hadamardQuotY2 hf).comp (contDiff_const.prodMk contDiff_id)
  have hd_prod : ∀ y₀ : ℝ,
      HasDerivAt (fun y => (1 - y ^ 2) * hadamardQuotY2 f r y)
        ((-2 * y₀) * hadamardQuotY2 f r y₀ +
          (1 - y₀ ^ 2) * deriv (hadamardQuotY2 f r) y₀) y₀ := by
    intro y₀
    have h1y : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * y₀) y₀ := by
      exact (((hasDerivAt_id y₀).pow 2).const_sub (1 : ℝ)).congr_deriv (by simp)
    exact h1y.mul (hcd2.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hfn_eq : (fun y => (1 - y ^ 2) * hadamardQuotY2 f r y) = f r :=
    funext fun y => one_sub_sq_mul_hadamardQuotY2 hf h1 hm1 r y
  refine ⟨?_, ?_⟩
  · have hd := hd_prod 1
    rw [hfn_eq] at hd
    have heq := hd.deriv
    linarith
  · have hd := hd_prod (-1)
    rw [hfn_eq] at hd
    have heq := hd.deriv
    linarith

/-! ### 2. Four-dimensional North & South stereographic charts on `ℝ_v × ℝ_r × S²` -/

/-- Sign `ε = ±1` associated to North (`true ↦ +1`, pole `y = +1` at `(X, Y) = (0, 0)`) and South
(`false ↦ -1`, pole `y = -1` at `(X, Y) = (0, 0)`) stereographic charts on `S²`. -/
def poleSign (isNorth : Bool) : ℝ :=
  if isNorth then 1 else -1

@[simp] lemma poleSign_sq (isNorth : Bool) : (poleSign isNorth) ^ 2 = 1 := by
  cases isNorth <;> simp [poleSign]

lemma poleSign_ne_zero (isNorth : Bool) : poleSign isNorth ≠ 0 := by
  cases isNorth <;> simp [poleSign]

/-- Stereographic cosine-colatitude `y_±(X, Y) = ±(1 - (X² + Y²)) / (1 + X² + Y²)`. -/
def stereoY (isNorth : Bool) (X Y : ℝ) : ℝ :=
  poleSign isNorth * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2))

lemma one_add_sq_add_sq_pos (X Y : ℝ) : 0 < 1 + (X ^ 2 + Y ^ 2) := by positivity

lemma one_add_sq_add_sq_ne_zero (X Y : ℝ) : 1 + (X ^ 2 + Y ^ 2) ≠ 0 :=
  ne_of_gt (one_add_sq_add_sq_pos X Y)

lemma one_sub_stereoY_sq (isNorth : Bool) (X Y : ℝ) :
    1 - (stereoY isNorth X Y) ^ 2 =
      4 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) ^ 2 := by
  have hd := one_add_sq_add_sq_ne_zero X Y
  have hs := poleSign_sq isNorth
  unfold stereoY
  apply sub_eq_zero.mp
  field_simp [hd]
  linear_combination (-(1 - (X ^ 2 + Y ^ 2)) ^ 2) * hs

lemma one_sub_poleSign_mul_stereoY (isNorth : Bool) (X Y : ℝ) :
    1 - poleSign isNorth * stereoY isNorth X Y =
      2 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) := by
  have hd := one_add_sq_add_sq_ne_zero X Y
  have hs := poleSign_sq isNorth
  unfold stereoY
  apply sub_eq_zero.mp
  field_simp [hd]
  linear_combination (-(1 - (X ^ 2 + Y ^ 2))) * hs

lemma abs_stereoY_lt_one_of_ne {X Y : ℝ} (hXY : X ^ 2 + Y ^ 2 ≠ 0) (isNorth : Bool) :
    |stereoY isNorth X Y| < 1 := by
  have hpos : 0 < X ^ 2 + Y ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hXY)
  have h1my2 : 0 < 1 - (stereoY isNorth X Y) ^ 2 := by
    rw [one_sub_stereoY_sq]
    positivity
  rw [← sq_lt_one_iff_abs_lt_one]
  linarith

lemma abs_stereoY_le_one (isNorth : Bool) (X Y : ℝ) :
    |stereoY isNorth X Y| ≤ 1 := by
  have h1my2 : 0 ≤ 1 - (stereoY isNorth X Y) ^ 2 := by
    rw [one_sub_stereoY_sq]
    positivity
  rw [← sq_le_one_iff_abs_le_one]
  linarith

lemma stereoY_mem_Ioo_neg_two_two (isNorth : Bool) (X Y : ℝ) :
    stereoY isNorth X Y ∈ Ioo (-2 : ℝ) 2 := by
  have h := abs_le.mp (abs_stereoY_le_one isNorth X Y)
  exact ⟨by linarith, by linarith⟩

lemma contDiff_stereoY (isNorth : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => stereoY isNorth p.1 p.2) := by
  unfold stereoY
  exact (contDiff_const.mul
    (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).div
    (contDiff_const.add ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
    fun p => one_add_sq_add_sq_ne_zero p.1 p.2

/-- 4D stereographic transition diffeomorphism
`Θ(v, r, X, Y) = (v, r, X / (X² + Y²), Y / (X² + Y²))` between North and South charts on
`{z ∈ ℝ⁴ | (z 2)² + (z 3)² ≠ 0}`. -/
def stereoTransition4 (z : Vec4) : Vec4 :=
  let ρ2 := (z 2) ^ 2 + (z 3) ^ 2
  mkVec4 (z 0) (z 1) (z 2 / ρ2) (z 3 / ρ2)

/-- Cylinder-to-stereographic map `(v, r, y, φ) ↦ (v, r, ρ_±(y) cos φ, ρ_±(y) sin φ)` on
`nhekDomain4 = {|y| < 1}`, where `ρ_±(y) = √((1 - ε y) / (1 + ε y))`. -/
def cylToStereo4 (isNorth : Bool) (x : Vec4) : Vec4 :=
  let ε := poleSign isNorth
  let ρ := Real.sqrt ((1 - ε * x 2) / (1 + ε * x 2))
  mkVec4 (x 0) (x 1) (ρ * Real.cos (x 3)) (ρ * Real.sin (x 3))

/-- Local angular stereographic-to-cylindrical coordinate map
`(v, r, X, Y) ↦ (v, r, y_±(X, Y), arctan(Y / X))` on `{X ≠ 0}` (inverting `cylToStereo4` directly
on `{X > 0}` with `φ ∈ (-π/2, π/2)`, and up to the `π`-shift `+ π e₃` on `{X < 0}`, hence giving
exact local pullbacks for `φ`-translation-invariant axisymmetric metrics across `{X ≠ 0}`). -/
def stereoToCylX4 (isNorth : Bool) (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (z 1) (stereoY isNorth (z 2) (z 3)) (Real.arctan (z 3 / z 2))

/-- Complementary local angular stereographic-to-cylindrical coordinate map
`(v, r, X, Y) ↦ (v, r, y_±(X, Y), -arctan(X / Y))` on `{Y ≠ 0}` (inverting `cylToStereo4` up to
the constant angle shifts `+ (π/2) e₃` on `{Y > 0}` and `- (π/2) e₃` on `{Y < 0}`, hence giving
exact local pullbacks for `φ`-translation-invariant axisymmetric metrics across `{Y ≠ 0}`). -/
def stereoToCylY4 (isNorth : Bool) (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (z 1) (stereoY isNorth (z 2) (z 3)) (-Real.arctan (z 2 / z 3))

lemma contDiffOn_stereoToCylX4 (isNorth : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stereoToCylX4 isNorth) {z : Vec4 | z 2 ≠ 0} := by
  let U : Set Vec4 := {z : Vec4 | z 2 ≠ 0}
  have heq : stereoToCylX4 isNorth = fun z : Vec4 =>
      z 0 • basisVec4 0 + z 1 • basisVec4 1 +
        stereoY isNorth (z 2) (z 3) • basisVec4 2 +
        Real.arctan (z 3 / z 2) • basisVec4 3 := by
    ext z ν
    fin_cases ν <;> simp [stereoToCylX4, mkVec4, basisVec4_apply]
  rw [heq]
  have hc0 := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 0 U
  have hc1 := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1 U
  have hc2 := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2 U
  have hc3 := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 3 U
  have hsy : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => stereoY isNorth (z 2) (z 3)) U :=
    ((contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))).contDiffOn
  have hat : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.arctan (z 3 / z 2)) U :=
    Real.contDiff_arctan.comp_contDiffOn (hc3.div hc2 fun _ hz => hz)
  exact (((hc0.smul contDiffOn_const).add (hc1.smul contDiffOn_const)).add
    (hsy.smul contDiffOn_const)).add (hat.smul contDiffOn_const)

lemma contDiffOn_stereoToCylY4 (isNorth : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stereoToCylY4 isNorth) {z : Vec4 | z 3 ≠ 0} := by
  let U : Set Vec4 := {z : Vec4 | z 3 ≠ 0}
  have heq : stereoToCylY4 isNorth = fun z : Vec4 =>
      z 0 • basisVec4 0 + z 1 • basisVec4 1 +
        stereoY isNorth (z 2) (z 3) • basisVec4 2 +
        (-Real.arctan (z 2 / z 3)) • basisVec4 3 := by
    ext z ν
    fin_cases ν <;> simp [stereoToCylY4, mkVec4, basisVec4_apply]
  rw [heq]
  have hc0 := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 0 U
  have hc1 := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1 U
  have hc2 := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2 U
  have hc3 := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 3 U
  have hsy : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => stereoY isNorth (z 2) (z 3)) U :=
    ((contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))).contDiffOn
  have hat : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => -Real.arctan (z 2 / z 3)) U :=
    (Real.contDiff_arctan.comp_contDiffOn (hc2.div hc3 fun _ hz => hz)).neg
  exact (((hc0.smul contDiffOn_const).add (hc1.smul contDiffOn_const)).add
    (hsy.smul contDiffOn_const)).add (hat.smul contDiffOn_const)

lemma jacobianMat4_stereoToCylX4 (isNorth : Bool) {z : Vec4} (hz : z 2 ≠ 0) :
    let X := z 2
    let Y := z 3
    let ρ2 := X ^ 2 + Y ^ 2
    let ε := poleSign isNorth
    jacobianMat4 (stereoToCylX4 isNorth) z =
      !![1, 0, 0,                            0;
         0, 1, 0,                            0;
         0, 0, -4 * ε * X / (1 + ρ2) ^ 2,   -4 * ε * Y / (1 + ρ2) ^ 2;
         0, 0, -Y / ρ2,                      X / ρ2] := by
  dsimp only
  set X := z 2
  set Y := z 3
  set ρ2 := X ^ 2 + Y ^ 2
  set ε := poleSign isNorth
  have hρ2 : ρ2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz) (by dsimp [ρ2]; linarith [sq_nonneg Y]))
  have h1p : 1 + ρ2 ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have h1div : 1 + (Y / X) ^ 2 ≠ 0 := by positivity
  have hsy_diff : DifferentiableAt ℝ (fun w : Vec4 => stereoY isNorth (w 2) (w 3)) z :=
    (((contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))).contDiffAt).differentiableAt (by simp)
  have hat_diff : DifferentiableAt ℝ (fun w : Vec4 => Real.arctan (w 3 / w 2)) z := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.arctan (w 3 / w 2))
        {w : Vec4 | w 2 ≠ 0} :=
      Real.contDiff_arctan.comp_contDiffOn
        ((contDiffOn_coord4 3 _).div (contDiffOn_coord4 2 _) fun _ hw => hw)
    exact (hc.contDiffAt ((isOpen_ne_fun (coordCLM4 2).continuous continuous_const).mem_nhds
      hz)).differentiableAt (by simp)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      stereoToCylX4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact pderiv4_coord 0 0 z
  · exact pderiv4_coord 1 0 z
  · exact pderiv4_coord 2 0 z
  · exact pderiv4_coord 3 0 z
  · exact pderiv4_coord 0 1 z
  · exact pderiv4_coord 1 1 z
  · exact pderiv4_coord 2 1 z
  · exact pderiv4_coord 3 1 z
  · exact pderiv4_eq_zero_of_indep hsy_diff fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hsy_diff fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hsy_diff ?_
    have hsh : (fun t : ℝ => stereoY isNorth ((z + t • basisVec4 2) 2) ((z + t • basisVec4 2) 3)) =
        fun t : ℝ => ε * (1 - ((X + t) ^ 2 + Y ^ 2)) / (1 + ((X + t) ^ 2 + Y ^ 2)) := by
      ext t; simp [stereoY, basisVec4_apply, X, Y, ε]
    rw [hsh]
    have hx_t : HasDerivAt (fun t : ℝ => (X + t) ^ 2 + Y ^ 2) (2 * X) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add X).pow 2).add_const (Y ^ 2)).congr_deriv (by simp)
    have hnum : HasDerivAt (fun t : ℝ => ε * (1 - ((X + t) ^ 2 + Y ^ 2))) (-2 * ε * X) 0 :=
      ((hx_t.const_sub (1 : ℝ)).const_mul ε).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 1 + ((X + t) ^ 2 + Y ^ 2)) (2 * X) 0 :=
      hx_t.const_add (1 : ℝ)
    exact (hnum.div hden (by simpa [ρ2] using h1p)).congr_deriv (by field_simp [h1p]; ring)
  · refine pderiv4_eq_of_hasDerivAt hsy_diff ?_
    have hsh : (fun t : ℝ => stereoY isNorth ((z + t • basisVec4 3) 2) ((z + t • basisVec4 3) 3)) =
        fun t : ℝ => ε * (1 - (X ^ 2 + (Y + t) ^ 2)) / (1 + (X ^ 2 + (Y + t) ^ 2)) := by
      ext t; simp [stereoY, basisVec4_apply, X, Y, ε]
    rw [hsh]
    have hy_t : HasDerivAt (fun t : ℝ => X ^ 2 + (Y + t) ^ 2) (2 * Y) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add Y).pow 2).const_add (X ^ 2)).congr_deriv (by simp)
    have hnum : HasDerivAt (fun t : ℝ => ε * (1 - (X ^ 2 + (Y + t) ^ 2))) (-2 * ε * Y) 0 :=
      ((hy_t.const_sub (1 : ℝ)).const_mul ε).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 1 + (X ^ 2 + (Y + t) ^ 2)) (2 * Y) 0 :=
      hy_t.const_add (1 : ℝ)
    exact (hnum.div hden (by simpa [ρ2] using h1p)).congr_deriv (by field_simp [h1p]; ring)
  · exact pderiv4_eq_zero_of_indep hat_diff fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hat_diff fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hat_diff ?_
    have hsh : (fun t : ℝ => Real.arctan ((z + t • basisVec4 2) 3 / (z + t • basisVec4 2) 2)) =
        fun t : ℝ => Real.arctan (Y / (X + t)) := by
      ext t; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hq : HasDerivAt (fun t : ℝ => Y / (X + t)) (-Y / X ^ 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) Y).div ((hasDerivAt_id (0 : ℝ)).const_add X)
        (by simpa using hz)).congr_deriv (by simp)
    have hat0 : HasDerivAt Real.arctan (1 / (1 + (Y / X) ^ 2)) (Y / (X + 0)) := by
      rw [add_zero]; exact Real.hasDerivAt_arctan (Y / X)
    have hd_eq : 1 / (1 + (Y / X) ^ 2) * (-Y / X ^ 2) = -Y / ρ2 := by
      dsimp only [ρ2] at hρ2 ⊢; field_simp [hz, hX2, hρ2, h1div]
    exact (hat0.comp (0 : ℝ) hq).congr_deriv hd_eq
  · refine pderiv4_eq_of_hasDerivAt hat_diff ?_
    have hsh : (fun t : ℝ => Real.arctan ((z + t • basisVec4 3) 3 / (z + t • basisVec4 3) 2)) =
        fun t : ℝ => Real.arctan ((Y + t) / X) := by
      ext t; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hq : HasDerivAt (fun t : ℝ => (Y + t) / X) (1 / X) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add Y).div_const X).congr_deriv (by ring)
    have hat0 : HasDerivAt Real.arctan (1 / (1 + (Y / X) ^ 2)) ((Y + 0) / X) := by
      rw [add_zero]; exact Real.hasDerivAt_arctan (Y / X)
    have hd_eq : 1 / (1 + (Y / X) ^ 2) * (1 / X) = X / ρ2 := by
      dsimp only [ρ2] at hρ2 ⊢; field_simp [hz, hX2, hρ2, h1div]
    exact (hat0.comp (0 : ℝ) hq).congr_deriv hd_eq

lemma jacobianMat4_stereoToCylY4 (isNorth : Bool) {z : Vec4} (hz : z 3 ≠ 0) :
    let X := z 2
    let Y := z 3
    let ρ2 := X ^ 2 + Y ^ 2
    let ε := poleSign isNorth
    jacobianMat4 (stereoToCylY4 isNorth) z =
      !![1, 0, 0,                            0;
         0, 1, 0,                            0;
         0, 0, -4 * ε * X / (1 + ρ2) ^ 2,   -4 * ε * Y / (1 + ρ2) ^ 2;
         0, 0, -Y / ρ2,                      X / ρ2] := by
  dsimp only
  set X := z 2
  set Y := z 3
  set ρ2 := X ^ 2 + Y ^ 2
  set ε := poleSign isNorth
  have hρ2 : ρ2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz) (by dsimp [ρ2]; linarith [sq_nonneg X]))
  have h1p : 1 + ρ2 ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hY2 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have h1div : 1 + (X / Y) ^ 2 ≠ 0 := by positivity
  have hsy_diff : DifferentiableAt ℝ (fun w : Vec4 => stereoY isNorth (w 2) (w 3)) z :=
    (((contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))).contDiffAt).differentiableAt (by simp)
  have hat_diff : DifferentiableAt ℝ (fun w : Vec4 => -Real.arctan (w 2 / w 3)) z := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => -Real.arctan (w 2 / w 3))
        {w : Vec4 | w 3 ≠ 0} :=
      (Real.contDiff_arctan.comp_contDiffOn
        ((contDiffOn_coord4 2 _).div (contDiffOn_coord4 3 _) fun _ hw => hw)).neg
    exact (hc.contDiffAt ((isOpen_ne_fun (coordCLM4 3).continuous continuous_const).mem_nhds
      hz)).differentiableAt (by simp)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      stereoToCylY4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact pderiv4_coord 0 0 z
  · exact pderiv4_coord 1 0 z
  · exact pderiv4_coord 2 0 z
  · exact pderiv4_coord 3 0 z
  · exact pderiv4_coord 0 1 z
  · exact pderiv4_coord 1 1 z
  · exact pderiv4_coord 2 1 z
  · exact pderiv4_coord 3 1 z
  · exact pderiv4_eq_zero_of_indep hsy_diff fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hsy_diff fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hsy_diff ?_
    have hsh : (fun t : ℝ => stereoY isNorth ((z + t • basisVec4 2) 2) ((z + t • basisVec4 2) 3)) =
        fun t : ℝ => ε * (1 - ((X + t) ^ 2 + Y ^ 2)) / (1 + ((X + t) ^ 2 + Y ^ 2)) := by
      ext t; simp [stereoY, basisVec4_apply, X, Y, ε]
    rw [hsh]
    have hx_t : HasDerivAt (fun t : ℝ => (X + t) ^ 2 + Y ^ 2) (2 * X) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add X).pow 2).add_const (Y ^ 2)).congr_deriv (by simp)
    have hnum : HasDerivAt (fun t : ℝ => ε * (1 - ((X + t) ^ 2 + Y ^ 2))) (-2 * ε * X) 0 :=
      ((hx_t.const_sub (1 : ℝ)).const_mul ε).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 1 + ((X + t) ^ 2 + Y ^ 2)) (2 * X) 0 :=
      hx_t.const_add (1 : ℝ)
    exact (hnum.div hden (by simpa [ρ2] using h1p)).congr_deriv (by field_simp [h1p]; ring)
  · refine pderiv4_eq_of_hasDerivAt hsy_diff ?_
    have hsh : (fun t : ℝ => stereoY isNorth ((z + t • basisVec4 3) 2) ((z + t • basisVec4 3) 3)) =
        fun t : ℝ => ε * (1 - (X ^ 2 + (Y + t) ^ 2)) / (1 + (X ^ 2 + (Y + t) ^ 2)) := by
      ext t; simp [stereoY, basisVec4_apply, X, Y, ε]
    rw [hsh]
    have hy_t : HasDerivAt (fun t : ℝ => X ^ 2 + (Y + t) ^ 2) (2 * Y) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add Y).pow 2).const_add (X ^ 2)).congr_deriv (by simp)
    have hnum : HasDerivAt (fun t : ℝ => ε * (1 - (X ^ 2 + (Y + t) ^ 2))) (-2 * ε * Y) 0 :=
      ((hy_t.const_sub (1 : ℝ)).const_mul ε).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 1 + (X ^ 2 + (Y + t) ^ 2)) (2 * Y) 0 :=
      hy_t.const_add (1 : ℝ)
    exact (hnum.div hden (by simpa [ρ2] using h1p)).congr_deriv (by field_simp [h1p]; ring)
  · exact pderiv4_eq_zero_of_indep hat_diff fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hat_diff fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hat_diff ?_
    have hsh : (fun t : ℝ => -Real.arctan ((z + t • basisVec4 2) 2 / (z + t • basisVec4 2) 3)) =
        fun t : ℝ => -Real.arctan ((X + t) / Y) := by
      ext t; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hq : HasDerivAt (fun t : ℝ => (X + t) / Y) (1 / Y) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add X).div_const Y).congr_deriv (by ring)
    have hat0 : HasDerivAt Real.arctan (1 / (1 + (X / Y) ^ 2)) ((X + 0) / Y) := by
      rw [add_zero]; exact Real.hasDerivAt_arctan (X / Y)
    have hd_eq : -(1 / (1 + (X / Y) ^ 2) * (1 / Y)) = -Y / ρ2 := by
      dsimp only [ρ2] at hρ2 ⊢; field_simp [hz, hY2, hρ2, h1div]; ring
    exact ((hat0.comp (0 : ℝ) hq).neg).congr_deriv hd_eq
  · refine pderiv4_eq_of_hasDerivAt hat_diff ?_
    have hsh : (fun t : ℝ => -Real.arctan ((z + t • basisVec4 3) 2 / (z + t • basisVec4 3) 3)) =
        fun t : ℝ => -Real.arctan (X / (Y + t)) := by
      ext t; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hq : HasDerivAt (fun t : ℝ => X / (Y + t)) (-X / Y ^ 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) X).div ((hasDerivAt_id (0 : ℝ)).const_add Y)
        (by simpa using hz)).congr_deriv (by simp)
    have hat0 : HasDerivAt Real.arctan (1 / (1 + (X / Y) ^ 2)) (X / (Y + 0)) := by
      rw [add_zero]; exact Real.hasDerivAt_arctan (X / Y)
    have hd_eq : -(1 / (1 + (X / Y) ^ 2) * (-X / Y ^ 2)) = X / ρ2 := by
      dsimp only [ρ2] at hρ2 ⊢; field_simp [hz, hY2, hρ2, h1div]; ring
    exact ((hat0.comp (0 : ℝ) hq).neg).congr_deriv hd_eq

lemma jacobianMat4_stereoTransition4 {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    let X := z 2
    let Y := z 3
    let ρ2 := X ^ 2 + Y ^ 2
    jacobianMat4 stereoTransition4 z =
      !![1, 0, 0,                      0;
         0, 1, 0,                      0;
         0, 0, (Y ^ 2 - X ^ 2) / ρ2 ^ 2, -2 * X * Y / ρ2 ^ 2;
         0, 0, -2 * X * Y / ρ2 ^ 2,      (X ^ 2 - Y ^ 2) / ρ2 ^ 2] := by
  dsimp only
  set X := z 2
  set Y := z 3
  set ρ2 := X ^ 2 + Y ^ 2
  have hopen : IsOpen {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≠ 0} :=
    isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
      continuous_const
  have hd2 : DifferentiableAt ℝ (fun w : Vec4 => w 2 / ((w 2) ^ 2 + (w 3) ^ 2)) z := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 2 / ((w 2) ^ 2 + (w 3) ^ 2))
        {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≠ 0} :=
      (contDiffOn_coord4 2 _).div
        (((contDiffOn_coord4 2 _).pow 2).add ((contDiffOn_coord4 3 _).pow 2)) fun _ hw => hw
    exact (hc.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hd3 : DifferentiableAt ℝ (fun w : Vec4 => w 3 / ((w 2) ^ 2 + (w 3) ^ 2)) z := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 3 / ((w 2) ^ 2 + (w 3) ^ 2))
        {w : Vec4 | (w 2) ^ 2 + (w 3) ^ 2 ≠ 0} :=
      (contDiffOn_coord4 3 _).div
        (((contDiffOn_coord4 2 _).pow 2).add ((contDiffOn_coord4 3 _).pow 2)) fun _ hw => hw
    exact (hc.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      stereoTransition4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact pderiv4_coord 0 0 z
  · exact pderiv4_coord 1 0 z
  · exact pderiv4_coord 2 0 z
  · exact pderiv4_coord 3 0 z
  · exact pderiv4_coord 0 1 z
  · exact pderiv4_coord 1 1 z
  · exact pderiv4_coord 2 1 z
  · exact pderiv4_coord 3 1 z
  · exact pderiv4_eq_zero_of_indep hd2 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd2 fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hd2 ?_
    have hsh : (fun t : ℝ => (z + t • basisVec4 2) 2 /
        (((z + t • basisVec4 2) 2) ^ 2 + ((z + t • basisVec4 2) 3) ^ 2)) =
        fun t : ℝ => (X + t) / ((X + t) ^ 2 + Y ^ 2) := by
      ext t; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hnum : HasDerivAt (fun t : ℝ => X + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add X
    have hden : HasDerivAt (fun t : ℝ => (X + t) ^ 2 + Y ^ 2) (2 * X) 0 :=
      ((hnum.pow 2).add_const (Y ^ 2)).congr_deriv (by simp)
    exact (hnum.div hden (by simpa [ρ2] using hz)).congr_deriv (by simp; ring)
  · refine pderiv4_eq_of_hasDerivAt hd2 ?_
    have hsh : (fun t : ℝ => (z + t • basisVec4 3) 2 /
        (((z + t • basisVec4 3) 2) ^ 2 + ((z + t • basisVec4 3) 3) ^ 2)) =
        fun t : ℝ => X / (X ^ 2 + (Y + t) ^ 2) := by
      ext t; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hden : HasDerivAt (fun t : ℝ => X ^ 2 + (Y + t) ^ 2) (2 * Y) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add Y).pow 2).const_add (X ^ 2)).congr_deriv (by simp)
    exact ((hasDerivAt_const (0 : ℝ) X).div hden (by simpa [ρ2] using hz)).congr_deriv
      (by simp; ring)
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hd3 ?_
    have hsh : (fun t : ℝ => (z + t • basisVec4 2) 3 /
        (((z + t • basisVec4 2) 2) ^ 2 + ((z + t • basisVec4 2) 3) ^ 2)) =
        fun t : ℝ => Y / ((X + t) ^ 2 + Y ^ 2) := by
      ext t; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hden : HasDerivAt (fun t : ℝ => (X + t) ^ 2 + Y ^ 2) (2 * X) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add X).pow 2).add_const (Y ^ 2)).congr_deriv (by simp)
    exact ((hasDerivAt_const (0 : ℝ) Y).div hden (by simpa [ρ2] using hz)).congr_deriv
      (by simp; ring)
  · refine pderiv4_eq_of_hasDerivAt hd3 ?_
    have hsh : (fun t : ℝ => (z + t • basisVec4 3) 3 /
        (((z + t • basisVec4 3) 2) ^ 2 + ((z + t • basisVec4 3) 3) ^ 2)) =
        fun t : ℝ => (Y + t) / (X ^ 2 + (Y + t) ^ 2) := by
      ext t; simp [basisVec4_apply, X, Y]
    rw [hsh]
    have hnum : HasDerivAt (fun t : ℝ => Y + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add Y
    have hden : HasDerivAt (fun t : ℝ => X ^ 2 + (Y + t) ^ 2) (2 * Y) 0 :=
      ((hnum.pow 2).const_add (X ^ 2)).congr_deriv (by simp)
    exact (hnum.div hden (by simpa [ρ2] using hz)).congr_deriv (by simp; ring)

lemma jacobianMat4_cylToStereo4 (isNorth : Bool) {x : Vec4} (hx : |x 2| < 1) :
    let y := x 2
    let φ := x 3
    let ε := poleSign isNorth
    let ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
    let drho := -ε / ((1 + ε * y) ^ 2 * ρ)
    jacobianMat4 (cylToStereo4 isNorth) x =
      !![1, 0, 0,                        0;
         0, 1, 0,                        0;
         0, 0, drho * Real.cos φ,        -ρ * Real.sin φ;
         0, 0, drho * Real.sin φ,         ρ * Real.cos φ] := by
  dsimp only
  set y := x 2
  set φ := x 3
  set ε := poleSign isNorth
  have hlt := abs_lt.mp hx
  have h1my_pos : 0 < 1 - ε * y := by
    dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have h1py_pos : 0 < 1 + ε * y := by
    dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have hq_pos : 0 < (1 - ε * y) / (1 + ε * y) := div_pos h1my_pos h1py_pos
  set ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hq_pos
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have h1py_ne : 1 + ε * y ≠ 0 := ne_of_gt h1py_pos
  have hρ_deriv_y : HasDerivAt (fun s : ℝ => Real.sqrt ((1 - ε * s) / (1 + ε * s)))
      (-ε / ((1 + ε * y) ^ 2 * ρ)) y := by
    have hnum : HasDerivAt (fun s : ℝ => 1 - ε * s) (-ε) y :=
      (((hasDerivAt_id y).const_mul ε).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ => 1 + ε * s) ε y :=
      (((hasDerivAt_id y).const_mul ε).const_add (1 : ℝ)).congr_deriv (by ring)
    have hquot : HasDerivAt (fun s : ℝ => (1 - ε * s) / (1 + ε * s))
        (-2 * ε / (1 + ε * y) ^ 2) y :=
      (hnum.div hden h1py_ne).congr_deriv (by field_simp [h1py_ne]; ring)
    exact ((Real.hasDerivAt_sqrt (ne_of_gt hq_pos)).comp y hquot).congr_deriv
      (by field_simp [h1py_ne, hρ_ne]; ring)
  have hρ_diff4 : DifferentiableAt ℝ
      (fun w : Vec4 => Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2))) x := by
    change DifferentiableAt ℝ
      ((fun s : ℝ => Real.sqrt ((1 - ε * s) / (1 + ε * s))) ∘ (fun w : Vec4 => w 2)) x
    exact hρ_deriv_y.differentiableAt.comp x (differentiableAt_coord4 2 x)
  have hcos_diff4 : DifferentiableAt ℝ (fun w : Vec4 => Real.cos (w 3)) x :=
    (Real.differentiableAt_cos).comp x (differentiableAt_coord4 3 x)
  have hsin_diff4 : DifferentiableAt ℝ (fun w : Vec4 => Real.sin (w 3)) x :=
    (Real.differentiableAt_sin).comp x (differentiableAt_coord4 3 x)
  have hd2 : DifferentiableAt ℝ (fun w : Vec4 =>
      Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2)) * Real.cos (w 3)) x :=
    hρ_diff4.mul hcos_diff4
  have hd3 : DifferentiableAt ℝ (fun w : Vec4 =>
      Real.sqrt ((1 - ε * w 2) / (1 + ε * w 2)) * Real.sin (w 3)) x :=
    hρ_diff4.mul hsin_diff4
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      cylToStereo4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact pderiv4_coord 0 0 x
  · exact pderiv4_coord 1 0 x
  · exact pderiv4_coord 2 0 x
  · exact pderiv4_coord 3 0 x
  · exact pderiv4_coord 0 1 x
  · exact pderiv4_coord 1 1 x
  · exact pderiv4_coord 2 1 x
  · exact pderiv4_coord 3 1 x
  · exact pderiv4_eq_zero_of_indep hd2 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd2 fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hd2 ?_
    have hsh : (fun t : ℝ =>
        Real.sqrt ((1 - ε * (x + t • basisVec4 2) 2) / (1 + ε * (x + t • basisVec4 2) 2)) *
          Real.cos ((x + t • basisVec4 2) 3)) =
        fun t : ℝ => Real.sqrt ((1 - ε * (y + t)) / (1 + ε * (y + t))) * Real.cos φ := by
      ext t; simp [basisVec4_apply, y, φ, ε]
    rw [hsh]
    have h1 : HasDerivAt (fun s : ℝ => Real.sqrt ((1 - ε * s) / (1 + ε * s)))
        (-ε / ((1 + ε * y) ^ 2 * ρ)) (y + 0) := by
      rw [add_zero]; exact hρ_deriv_y
    have hρ_t : HasDerivAt (fun t : ℝ => Real.sqrt ((1 - ε * (y + t)) / (1 + ε * (y + t))))
        (-ε / ((1 + ε * y) ^ 2 * ρ)) 0 :=
      (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add y)).congr_deriv (by ring)
    exact hρ_t.mul_const (Real.cos φ)
  · refine pderiv4_eq_of_hasDerivAt hd2 ?_
    have hsh : (fun t : ℝ =>
        Real.sqrt ((1 - ε * (x + t • basisVec4 3) 2) / (1 + ε * (x + t • basisVec4 3) 2)) *
          Real.cos ((x + t • basisVec4 3) 3)) =
        fun t : ℝ => ρ * Real.cos (φ + t) := by
      ext t; simp [basisVec4_apply, y, φ, ε, ρ]
    rw [hsh]
    have h1 : HasDerivAt Real.cos (-Real.sin φ) (φ + 0) := by
      rw [add_zero]; exact Real.hasDerivAt_cos φ
    have hc_t : HasDerivAt (fun t : ℝ => Real.cos (φ + t)) (-Real.sin φ) 0 :=
      (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add φ)).congr_deriv (by ring)
    exact (hc_t.const_mul ρ).congr_deriv (by ring)
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hd3 ?_
    have hsh : (fun t : ℝ =>
        Real.sqrt ((1 - ε * (x + t • basisVec4 2) 2) / (1 + ε * (x + t • basisVec4 2) 2)) *
          Real.sin ((x + t • basisVec4 2) 3)) =
        fun t : ℝ => Real.sqrt ((1 - ε * (y + t)) / (1 + ε * (y + t))) * Real.sin φ := by
      ext t; simp [basisVec4_apply, y, φ, ε]
    rw [hsh]
    have h1 : HasDerivAt (fun s : ℝ => Real.sqrt ((1 - ε * s) / (1 + ε * s)))
        (-ε / ((1 + ε * y) ^ 2 * ρ)) (y + 0) := by
      rw [add_zero]; exact hρ_deriv_y
    have hρ_t : HasDerivAt (fun t : ℝ => Real.sqrt ((1 - ε * (y + t)) / (1 + ε * (y + t))))
        (-ε / ((1 + ε * y) ^ 2 * ρ)) 0 :=
      (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add y)).congr_deriv (by ring)
    exact hρ_t.mul_const (Real.sin φ)
  · refine pderiv4_eq_of_hasDerivAt hd3 ?_
    have hsh : (fun t : ℝ =>
        Real.sqrt ((1 - ε * (x + t • basisVec4 3) 2) / (1 + ε * (x + t • basisVec4 3) 2)) *
          Real.sin ((x + t • basisVec4 3) 3)) =
        fun t : ℝ => ρ * Real.sin (φ + t) := by
      ext t; simp [basisVec4_apply, y, φ, ε, ρ]
    rw [hsh]
    have h1 : HasDerivAt Real.sin (Real.cos φ) (φ + 0) := by
      rw [add_zero]; exact Real.hasDerivAt_sin φ
    have hs_t : HasDerivAt (fun t : ℝ => Real.sin (φ + t)) (Real.cos φ) 0 :=
      (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add φ)).congr_deriv (by ring)
    exact (hs_t.const_mul ρ).congr_deriv (by ring)

/-! ### 3. Universal division-free polar extension of axisymmetric 4D symmetric `(0, 2)` tensors -/

/-- Factored axisymmetric 4D symmetric `(0, 2)`-tensor data on `(-r_*, r_*) × [-1, 1]` with
conical-regularity Hadamard quotients `Qpos` (at `y = +1`) and `Qneg` (at `y = -1`). -/
structure AxisymPolarData4 where
  F00 : ℝ → ℝ → ℝ
  F01 : ℝ → ℝ → ℝ
  F11 : ℝ → ℝ → ℝ
  F02 : ℝ → ℝ → ℝ
  H03 : ℝ → ℝ → ℝ
  H13 : ℝ → ℝ → ℝ
  H22 : ℝ → ℝ → ℝ
  H23 : ℝ → ℝ → ℝ
  H33 : ℝ → ℝ → ℝ
  Qpos : ℝ → ℝ → ℝ
  Qneg : ℝ → ℝ → ℝ
  hQpos : ∀ r y, H22 r y - H33 r y = (1 - y) * Qpos r y
  hQneg : ∀ r y, H22 r y - H33 r y = (1 + y) * Qneg r y

/-- Cylindrical `(v, r, y, φ)` symmetric `(0, 2)`-tensor associated to `D : AxisymPolarData4`. -/
def cylSym2OfPolarData4 (D : AxisymPolarData4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let s := 1 - y ^ 2
  !![D.F00 r y,     D.F01 r y,     D.F02 r y,     s * D.H03 r y;
     D.F01 r y,     D.F11 r y,     0,             s * D.H13 r y;
     D.F02 r y,     0,             D.H22 r y / s, s * D.H23 r y;
     s * D.H03 r y, s * D.H13 r y, s * D.H23 r y, s * D.H33 r y]

/-- Global division-free North (`isNorth = true`) or South (`isNorth = false`) 4D stereographic
symmetric `(0, 2)`-tensor in `(v, r, X, Y)` coordinates across `(X, Y) = (0, 0)`. -/
def stereoSym2OfPolarData4 (isNorth : Bool) (D : AxisymPolarData4) (z : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := z 1
  let X := z 2
  let Y := z 3
  let ρ2 := X ^ 2 + Y ^ 2
  let p := 1 + ρ2
  let ε := poleSign isNorth
  let y := stereoY isNorth X Y
  let Q := if isNorth then D.Qpos r y else D.Qneg r y
  let g02 := (-4 * ε * X * D.F02 r y - 4 * Y * D.H03 r y) / p ^ 2
  let g03 := (-4 * ε * Y * D.F02 r y + 4 * X * D.H03 r y) / p ^ 2
  let g12 := -4 * Y * D.H13 r y / p ^ 2
  let g13 := 4 * X * D.H13 r y / p ^ 2
  let g22 := (4 / p ^ 2) * (D.H33 r y + (2 * X ^ 2 / p) * Q) +
    (32 * ε * X * Y / p ^ 4) * D.H23 r y
  let g23 := (8 * X * Y / p ^ 3) * Q -
    (16 * ε * (X ^ 2 - Y ^ 2) / p ^ 4) * D.H23 r y
  let g33 := (4 / p ^ 2) * (D.H33 r y + (2 * Y ^ 2 / p) * Q) -
    (32 * ε * X * Y / p ^ 4) * D.H23 r y
  !![D.F00 r y, D.F01 r y, g02, g03;
     D.F01 r y, D.F11 r y, g12, g13;
     g02,       g12,       g22, g23;
     g03,       g13,       g23, g33]

lemma stereoSym2OfPolarData4_at_pole (isNorth : Bool) (D : AxisymPolarData4) (v r : ℝ) :
    let y₀ := poleSign isNorth
    stereoSym2OfPolarData4 isNorth D (mkVec4 v r 0 0) =
      !![D.F00 r y₀, D.F01 r y₀, 0,              0;
         D.F01 r y₀, D.F11 r y₀, 0,              0;
         0,          0,          4 * D.H33 r y₀, 0;
         0,          0,          0,              4 * D.H33 r y₀] := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stereoY, stereoSym2OfPolarData4]

lemma contDiffOn_stereoSym2OfPolarData4 (isNorth : Bool) (D : AxisymPolarData4)
    {I : Set ℝ}
    (hF00 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.F00) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hF01 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.F01) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hF11 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.F11) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hF02 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.F02) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hH03 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.H03) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hH13 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.H13) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hH23 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.H23) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hH33 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.H33) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hQpos : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.Qpos) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hQneg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.Qneg) (I ×ˢ Ioo (-2 : ℝ) 2)) :
    ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => stereoSym2OfPolarData4 isNorth D z μ ν)
        {z : Vec4 | z 1 ∈ I} := by
  let Ω : Set Vec4 := {z : Vec4 | z 1 ∈ I}
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 1) Ω := contDiffOn_coord4 1 Ω
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 2) Ω := contDiffOn_coord4 2 Ω
  have hY : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 3) Ω := contDiffOn_coord4 3 Ω
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => stereoY isNorth (z 2) (z 3)) Ω :=
    ((contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))).contDiffOn
  have hpair : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1, stereoY isNorth (z 2) (z 3))) Ω :=
    hr.prodMk hy
  have hmaps : MapsTo (fun z : Vec4 => (z 1, stereoY isNorth (z 2) (z 3))) Ω (I ×ˢ Ioo (-2 : ℝ) 2) :=
    fun z hz => ⟨hz, stereoY_mem_Ioo_neg_two_two isNorth (z 2) (z 3)⟩
  have cF00 := hF00.comp hpair hmaps
  have cF01 := hF01.comp hpair hmaps
  have cF11 := hF11.comp hpair hmaps
  have cF02 := hF02.comp hpair hmaps
  have cH03 := hH03.comp hpair hmaps
  have cH13 := hH13.comp hpair hmaps
  have cH23 := hH23.comp hpair hmaps
  have cH33 := hH33.comp hpair hmaps
  have cQ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => if isNorth then D.Qpos (z 1) (stereoY isNorth (z 2) (z 3))
        else D.Qneg (z 1) (stereoY isNorth (z 2) (z 3))) Ω := by
    cases isNorth
    · exact hQneg.comp hpair hmaps
    · exact hQpos.comp hpair hmaps
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => 1 + ((z 2) ^ 2 + (z 3) ^ 2)) Ω :=
    contDiffOn_const.add ((hX.pow 2).add (hY.pow 2))
  have hp_ne : ∀ z ∈ Ω, 1 + ((z 2) ^ 2 + (z 3) ^ 2) ≠ 0 :=
    fun z _ => one_add_sq_add_sq_ne_zero (z 2) (z 3)
  have hp2_ne : ∀ z ∈ Ω, (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (hp_ne z hz)
  have hp3_ne : ∀ z ∈ Ω, (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 3 ≠ 0 :=
    fun z hz => pow_ne_zero 3 (hp_ne z hz)
  have hp4_ne : ∀ z ∈ Ω, (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 4 ≠ 0 :=
    fun z hz => pow_ne_zero 4 (hp_ne z hz)
  have cg02 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      (-4 * poleSign isNorth * z 2 * D.F02 (z 1) (stereoY isNorth (z 2) (z 3)) -
        4 * z 3 * D.H03 (z 1) (stereoY isNorth (z 2) (z 3))) /
        (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2) Ω :=
    (((contDiffOn_const.mul hX).mul cF02).sub ((contDiffOn_const.mul hY).mul cH03)).div
      (hp.pow 2) hp2_ne
  have cg03 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      (-4 * poleSign isNorth * z 3 * D.F02 (z 1) (stereoY isNorth (z 2) (z 3)) +
        4 * z 2 * D.H03 (z 1) (stereoY isNorth (z 2) (z 3))) /
        (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2) Ω :=
    (((contDiffOn_const.mul hY).mul cF02).add ((contDiffOn_const.mul hX).mul cH03)).div
      (hp.pow 2) hp2_ne
  have cg12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      -4 * z 3 * D.H13 (z 1) (stereoY isNorth (z 2) (z 3)) /
        (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2) Ω :=
    (((contDiffOn_const.mul hY).mul cH13)).div (hp.pow 2) hp2_ne
  have cg13 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      4 * z 2 * D.H13 (z 1) (stereoY isNorth (z 2) (z 3)) /
        (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2) Ω :=
    (((contDiffOn_const.mul hX).mul cH13)).div (hp.pow 2) hp2_ne
  have cg22 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      (4 / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2) *
        (D.H33 (z 1) (stereoY isNorth (z 2) (z 3)) +
          (2 * (z 2) ^ 2 / (1 + ((z 2) ^ 2 + (z 3) ^ 2))) *
            (if isNorth then D.Qpos (z 1) (stereoY isNorth (z 2) (z 3))
             else D.Qneg (z 1) (stereoY isNorth (z 2) (z 3)))) +
      (32 * poleSign isNorth * z 2 * z 3 / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 4) *
        D.H23 (z 1) (stereoY isNorth (z 2) (z 3))) Ω :=
    ((contDiffOn_const.div (hp.pow 2) hp2_ne).mul
      (cH33.add (((contDiffOn_const.mul (hX.pow 2)).div hp hp_ne).mul cQ))).add
      ((((((contDiffOn_const.mul hX).mul hY).div (hp.pow 4) hp4_ne))).mul cH23)
  have cg23 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      (8 * z 2 * z 3 / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 3) *
        (if isNorth then D.Qpos (z 1) (stereoY isNorth (z 2) (z 3))
         else D.Qneg (z 1) (stereoY isNorth (z 2) (z 3))) -
      (16 * poleSign isNorth * ((z 2) ^ 2 - (z 3) ^ 2) / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 4) *
        D.H23 (z 1) (stereoY isNorth (z 2) (z 3))) Ω :=
    (((((contDiffOn_const.mul hX).mul hY).div (hp.pow 3) hp3_ne)).mul cQ).sub
      ((((contDiffOn_const.mul ((hX.pow 2).sub (hY.pow 2))).div (hp.pow 4) hp4_ne)).mul cH23)
  have cg33 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
      (4 / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2) *
        (D.H33 (z 1) (stereoY isNorth (z 2) (z 3)) +
          (2 * (z 3) ^ 2 / (1 + ((z 2) ^ 2 + (z 3) ^ 2))) *
            (if isNorth then D.Qpos (z 1) (stereoY isNorth (z 2) (z 3))
             else D.Qneg (z 1) (stereoY isNorth (z 2) (z 3)))) -
      (32 * poleSign isNorth * z 2 * z 3 / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 4) *
        D.H23 (z 1) (stereoY isNorth (z 2) (z 3))) Ω :=
    ((contDiffOn_const.div (hp.pow 2) hp2_ne).mul
      (cH33.add (((contDiffOn_const.mul (hY.pow 2)).div hp hp_ne).mul cQ))).sub
      ((((((contDiffOn_const.mul hX).mul hY).div (hp.pow 4) hp4_ne))).mul cH23)
  intro μ ν
  fin_cases μ <;> fin_cases ν <;>
    dsimp [stereoSym2OfPolarData4]
  exacts [cF00, cF01, cg02, cg03, cF01, cF11, cg12, cg13, cg02, cg12, cg22, cg23,
    cg03, cg13, cg23, cg33]

/-! ### 4. Pullback identities, block-diagonal Lorentzian lemma, and polar Einstein vacuum theorem -/

private lemma stereo_pullback_from_cyl_alg (isNorth : Bool) (D : AxisymPolarData4)
    (r X Y : ℝ) (hXY : X ^ 2 + Y ^ 2 ≠ 0) :
    let ρ2 := X ^ 2 + Y ^ 2
    let p := 1 + ρ2
    let ε := poleSign isNorth
    let y := stereoY isNorth X Y
    let J : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0,                   0;
         0, 1, 0,                   0;
         0, 0, -4 * ε * X / p ^ 2, -4 * ε * Y / p ^ 2;
         0, 0, -Y / ρ2,             X / ρ2]
    let s := 1 - y ^ 2
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      !![D.F00 r y,     D.F01 r y,     D.F02 r y,     s * D.H03 r y;
         D.F01 r y,     D.F11 r y,     0,             s * D.H13 r y;
         D.F02 r y,     0,             D.H22 r y / s, s * D.H23 r y;
         s * D.H03 r y, s * D.H13 r y, s * D.H23 r y, s * D.H33 r y]
    Jᵀ * M * J = stereoSym2OfPolarData4 isNorth D (mkVec4 0 r X Y) := by
  dsimp only
  set ρ2 := X ^ 2 + Y ^ 2
  set p := 1 + ρ2
  set ε := poleSign isNorth
  set y := stereoY isNorth X Y
  have hp : p ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hs_eq : 1 - y ^ 2 = 4 * ρ2 / p ^ 2 := one_sub_stereoY_sq isNorth X Y
  have hs_ne : 1 - y ^ 2 ≠ 0 := by
    rw [hs_eq]; exact div_ne_zero (mul_ne_zero (by norm_num) hXY) (pow_ne_zero 2 hp)
  have hε2 : ε ^ 2 = 1 := poleSign_sq isNorth
  let Q := if isNorth then D.Qpos r y else D.Qneg r y
  have hH22 : D.H22 r y = D.H33 r y + (1 - ε * y) * Q := by
    dsimp [Q, ε, poleSign]
    cases isNorth
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [D.hQneg r y]
    · simp only [↓reduceIte]; linarith [D.hQpos r y]
  have h1mey : 1 - ε * y = 2 * ρ2 / p := one_sub_poleSign_mul_stereoY isNorth X Y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [stereoSym2OfPolarData4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mkVec4_one, mkVec4_two,
      mkVec4_three]
  all_goals
    try simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    try rfl
  all_goals
    try rw [hH22, h1mey]
    rw [hs_eq]
    dsimp [Q, ρ2, p, ε, y] at hXY hp hε2 ⊢
    apply sub_eq_zero.mp
    field_simp [hXY, hp]
    cases isNorth <;> (try simp only [poleSign, Bool.false_eq_true, ↓reduceIte]) <;> ring

lemma pullback_stereoToCylX4_eq (isNorth : Bool) (D : AxisymPolarData4)
    {z : Vec4} (hz : z 2 ≠ 0) :
    pullbackSym2_4 (stereoToCylX4 isNorth) (cylSym2OfPolarData4 D) z =
      stereoSym2OfPolarData4 isNorth D z := by
  have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz) (by linarith [sq_nonneg (z 3)]))
  unfold pullbackSym2_4
  rw [jacobianMat4_stereoToCylX4 isNorth hz]
  have hcyl : cylSym2OfPolarData4 D (stereoToCylX4 isNorth z) =
      cylSym2OfPolarData4 D (mkVec4 0 (z 1) (stereoY isNorth (z 2) (z 3)) 0) := by
    ext i j; simp [cylSym2OfPolarData4, stereoToCylX4]
  have hst : stereoSym2OfPolarData4 isNorth D z =
      stereoSym2OfPolarData4 isNorth D (mkVec4 0 (z 1) (z 2) (z 3)) := by
    ext i j; simp [stereoSym2OfPolarData4]
  rw [hcyl, hst]
  simpa [cylSym2OfPolarData4] using stereo_pullback_from_cyl_alg isNorth D (z 1) (z 2) (z 3) hXY

lemma pullback_stereoToCylY4_eq (isNorth : Bool) (D : AxisymPolarData4)
    {z : Vec4} (hz : z 3 ≠ 0) :
    pullbackSym2_4 (stereoToCylY4 isNorth) (cylSym2OfPolarData4 D) z =
      stereoSym2OfPolarData4 isNorth D z := by
  have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz) (by linarith [sq_nonneg (z 2)]))
  unfold pullbackSym2_4
  rw [jacobianMat4_stereoToCylY4 isNorth hz]
  have hcyl : cylSym2OfPolarData4 D (stereoToCylY4 isNorth z) =
      cylSym2OfPolarData4 D (mkVec4 0 (z 1) (stereoY isNorth (z 2) (z 3)) 0) := by
    ext i j; simp [cylSym2OfPolarData4, stereoToCylY4]
  have hst : stereoSym2OfPolarData4 isNorth D z =
      stereoSym2OfPolarData4 isNorth D (mkVec4 0 (z 1) (z 2) (z 3)) := by
    ext i j; simp [stereoSym2OfPolarData4]
  rw [hcyl, hst]
  simpa [cylSym2OfPolarData4] using stereo_pullback_from_cyl_alg isNorth D (z 1) (z 2) (z 3) hXY

lemma pullback_cylToStereo4_eq (isNorth : Bool) (D : AxisymPolarData4)
    {x : Vec4} (hx : |x 2| < 1) :
    pullbackSym2_4 (cylToStereo4 isNorth) (stereoSym2OfPolarData4 isNorth D) x =
      cylSym2OfPolarData4 D x := by
  set y := x 2
  set φ := x 3
  set ε := poleSign isNorth
  have hlt := abs_lt.mp hx
  have h1my_pos : 0 < 1 - ε * y := by
    dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have h1py_pos : 0 < 1 + ε * y := by
    dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have hq_pos : 0 < (1 - ε * y) / (1 + ε * y) := div_pos h1my_pos h1py_pos
  set ρ := Real.sqrt ((1 - ε * y) / (1 + ε * y))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hq_pos
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have h1py_ne : 1 + ε * y ≠ 0 := ne_of_gt h1py_pos
  have h1my_ne : 1 - ε * y ≠ 0 := ne_of_gt h1my_pos
  have hε2 : ε ^ 2 = 1 := poleSign_sq isNorth
  have h1my2_ne : 1 - y ^ 2 ≠ 0 := by nlinarith [hlt.1, hlt.2]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hρ2_eq : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = (1 - ε * y) / (1 + ε * y) := by
    calc
      (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
        = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = ρ ^ 2 := by rw [hcs, mul_one]
      _ = (1 - ε * y) / (1 + ε * y) := Real.sq_sqrt (le_of_lt hq_pos)
  have hp_eq : 1 + ((ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2) = 2 / (1 + ε * y) := by
    rw [hρ2_eq]; field_simp [h1py_ne]; ring
  have hsy_eq : stereoY isNorth (ρ * Real.cos φ) (ρ * Real.sin φ) = y := by
    unfold stereoY
    rw [hρ2_eq]
    change ε * (1 - (1 - ε * y) / (1 + ε * y)) / (1 + (1 - ε * y) / (1 + ε * y)) = y
    apply sub_eq_zero.mp
    field_simp [h1py_ne]
    linear_combination (2 * y) * hε2
  have hXY_ne : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 ≠ 0 := by
    rw [hρ2_eq]; exact ne_of_gt hq_pos
  have hst := stereo_pullback_from_cyl_alg isNorth D (x 1) (ρ * Real.cos φ) (ρ * Real.sin φ) hXY_ne
  dsimp only at hst
  unfold pullbackSym2_4
  rw [jacobianMat4_cylToStereo4 isNorth hx]
  have harg : stereoSym2OfPolarData4 isNorth D (cylToStereo4 isNorth x) =
      stereoSym2OfPolarData4 isNorth D (mkVec4 0 (x 1) (ρ * Real.cos φ) (ρ * Real.sin φ)) := by
    ext i j; simp [stereoSym2OfPolarData4, cylToStereo4, y, φ, ε, ρ]
  rw [harg, ← hst, hsy_eq]
  set J1 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, -4 * ε * (ρ * Real.cos φ) / (1 + ((ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2)) ^ 2,
             -4 * ε * (ρ * Real.sin φ) / (1 + ((ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2)) ^ 2;
       0, 0, -(ρ * Real.sin φ) / ((ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2),
              (ρ * Real.cos φ) / ((ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2)]
  set J2 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, (-ε / ((1 + ε * y) ^ 2 * ρ)) * Real.cos φ, -ρ * Real.sin φ;
       0, 0, (-ε / ((1 + ε * y) ^ 2 * ρ)) * Real.sin φ,  ρ * Real.cos φ]
  have hJ12 : J1 * J2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [J1, J2, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, mul_one,
        add_zero, zero_add]
    · rw [hp_eq]
      apply sub_eq_zero.mp
      field_simp [h1py_ne, hρ_ne]
      rw [hε2]
      linear_combination 4 * hcs
    · ring
    · ring
    · apply sub_eq_zero.mp
      field_simp [hXY_ne]
      ring
  have hassoc : J2ᵀ * (J1ᵀ * cylSym2OfPolarData4 D x * J1) * J2 =
      (J1 * J2)ᵀ * cylSym2OfPolarData4 D x * (J1 * J2) := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  change J2ᵀ * (J1ᵀ * cylSym2OfPolarData4 D x * J1) * J2 = cylSym2OfPolarData4 D x
  rw [hassoc, hJ12]
  simp

lemma pullback_stereoTransition4_eq (D : AxisymPolarData4)
    {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (stereoSym2OfPolarData4 false D) z =
      stereoSym2OfPolarData4 true D z := by
  set X := z 2
  set Y := z 3
  set ρ2 := X ^ 2 + Y ^ 2
  have hXY_m : (X / ρ2) ^ 2 + (Y / ρ2) ^ 2 ≠ 0 := by
    have h : (X / ρ2) ^ 2 + (Y / ρ2) ^ 2 = 1 / ρ2 := by
      dsimp [ρ2]; field_simp [hz]
    rw [h]; exact one_div_ne_zero hz
  have hstN := stereo_pullback_from_cyl_alg true D (z 1) X Y hz
  have hstS := stereo_pullback_from_cyl_alg false D (z 1) (X / ρ2) (Y / ρ2) hXY_m
  dsimp only at hstN hstS
  have hy_eq : stereoY false (X / ρ2) (Y / ρ2) = stereoY true X Y := by
    unfold stereoY poleSign
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hp : 1 + ρ2 ≠ 0 := one_add_sq_add_sq_ne_zero X Y
    have hpm : 1 + ((X / ρ2) ^ 2 + (Y / ρ2) ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero _ _
    apply sub_eq_zero.mp
    dsimp [ρ2] at hz hp hpm ⊢
    field_simp [hz, hp, hpm]
    ring
  unfold pullbackSym2_4
  rw [jacobianMat4_stereoTransition4 hz]
  have hargS : stereoSym2OfPolarData4 false D (stereoTransition4 z) =
      stereoSym2OfPolarData4 false D (mkVec4 0 (z 1) (X / ρ2) (Y / ρ2)) := by
    ext i j; simp [stereoSym2OfPolarData4, stereoTransition4, X, Y, ρ2]
  have hargN : stereoSym2OfPolarData4 true D z =
      stereoSym2OfPolarData4 true D (mkVec4 0 (z 1) X Y) := by
    ext i j; simp [stereoSym2OfPolarData4, X, Y]
  rw [hargS, hargN, ← hstS, ← hstN, hy_eq]
  set JS : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, -4 * poleSign false * (X / ρ2) / (1 + ((X / ρ2) ^ 2 + (Y / ρ2) ^ 2)) ^ 2,
             -4 * poleSign false * (Y / ρ2) / (1 + ((X / ρ2) ^ 2 + (Y / ρ2) ^ 2)) ^ 2;
       0, 0, -(Y / ρ2) / ((X / ρ2) ^ 2 + (Y / ρ2) ^ 2),
              (X / ρ2) / ((X / ρ2) ^ 2 + (Y / ρ2) ^ 2)]
  set JT : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, (Y ^ 2 - X ^ 2) / ρ2 ^ 2, -2 * X * Y / ρ2 ^ 2;
       0, 0, -2 * X * Y / ρ2 ^ 2,      (X ^ 2 - Y ^ 2) / ρ2 ^ 2]
  set JN : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, -4 * poleSign true * X / (1 + ρ2) ^ 2,
             -4 * poleSign true * Y / (1 + ρ2) ^ 2;
       0, 0, -Y / ρ2, X / ρ2]
  have hJ : JS * JT = JN := by
    have hp : 1 + ρ2 ≠ 0 := one_add_sq_add_sq_ne_zero X Y
    have hpm : 1 + ((X / ρ2) ^ 2 + (Y / ρ2) ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero _ _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [JS, JT, JN, poleSign, Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mul_zero, zero_mul, mul_one, add_zero, zero_add]
    all_goals
      dsimp [ρ2] at hz hp hpm hXY_m ⊢
      apply sub_eq_zero.mp
      field_simp [hz, hp, hpm, hXY_m]
      ring
  have hassoc : JTᵀ * (JSᵀ * cylSym2OfPolarData4 D (mkVec4 0 (z 1) (stereoY true X Y) 0) * JS) * JT =
      (JS * JT)ᵀ * cylSym2OfPolarData4 D (mkVec4 0 (z 1) (stereoY true X Y) 0) * (JS * JT) := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simpa [cylSym2OfPolarData4, hJ] using hassoc

lemma det_block2_2_mat4 (a b c p q r s : ℝ) :
    (!![a, b, 0, 0;
        b, c, 0, 0;
        0, 0, p, q;
        0, 0, r, s] : Matrix (Fin 4) (Fin 4) ℝ).det =
      (a * c - b ^ 2) * (p * s - q * r) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
  ring

/-- Any symmetric block-diagonal `4 × 4` matrix `diag([[a, b], [b, c]], d, d)` with
`b² - a c > 0` and `d > 0` is Lorentzian of signature `(-, +, +, +)`. -/
lemma isLorentzianMatrix4_block2_diag2 {a b c d : ℝ}
    (h2 : 0 < b ^ 2 - a * c) (hd : 0 < d) :
    IsLorentzianMatrix4
      !![a, b, 0, 0;
         b, c, 0, 0;
         0, 0, d, 0;
         0, 0, 0, d] := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![a, b, 0, 0;
       b, c, 0, 0;
       0, 0, d, 0;
       0, 0, 0, d]
  have hq : ∀ v : Vec4,
      quadForm4 M v =
        a * (v 0) ^ 2 + 2 * b * (v 0) * (v 1) + c * (v 1) ^ 2 +
          d * ((v 2) ^ 2 + (v 3) ^ 2) := by
    intro v
    unfold quadForm4 bilinForm4
    simp only [M, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue]
    ring
  refine
    { isSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp
      det_neg := by
        have hdet : M.det = -(b ^ 2 - a * c) * d ^ 2 := by
          dsimp [M]
          rw [det_block2_2_mat4]
          ring
        rw [hdet]
        have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
        nlinarith
      timelike_exists := by
        rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
        · refine ⟨mkVec4 1 0 0 0, ?_⟩
          rw [hq]; simp; linarith
        · have hb : b ≠ 0 := by intro hb0; subst hb0; norm_num at h2
          refine ⟨mkVec4 (-(c + 1) / (2 * b)) 1 0 0, ?_⟩
          rw [hq]
          simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, zero_mul, mul_one,
            zero_add, sq, add_zero, mul_zero]
          have hcalc : 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by field_simp [hb]; ring
          linarith
        · refine ⟨mkVec4 (-b) a 0 0, ?_⟩
          rw [hq]; simp
          have hcalc : a * (-b) ^ 2 + 2 * b * -b * a + c * a ^ 2 = -a * (b ^ 2 - a * c) := by
            ring
          nlinarith
      spacelike3_exists := by
        rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
        · refine ⟨mkVec4 (-b) a 0 0, mkVec4 0 0 1 0, mkVec4 0 0 0 1, ?_⟩
          intro c₁ c₂ c₃ hne
          rw [hq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one,
            mkVec4_two, mkVec4_three, mul_zero, mul_one, add_zero, zero_add]
          have hcalc : a * (c₁ * -b) ^ 2 + 2 * b * (c₁ * -b) * (c₁ * a) + c * (c₁ * a) ^ 2 =
              c₁ ^ 2 * ((-a) * (b ^ 2 - a * c)) := by ring
          rw [hcalc]
          have hpos1 : 0 < (-a) * (b ^ 2 - a * c) := mul_pos (by linarith) h2
          rcases hne with h1 | h23 | h3
          · have hc1 : 0 < c₁ ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg c₂, sq_nonneg c₃]
          · have hc2 : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h23; nlinarith [sq_nonneg c₁, sq_nonneg c₃]
          · have hc3 : 0 < c₃ ^ 2 := sq_pos_of_ne_zero h3; nlinarith [sq_nonneg c₁, sq_nonneg c₂]
        · have hb : b ≠ 0 := by intro hb0; subst hb0; norm_num at h2
          refine ⟨mkVec4 ((1 - c) / (2 * b)) 1 0 0, mkVec4 0 0 1 0, mkVec4 0 0 0 1, ?_⟩
          intro c₁ c₂ c₃ hne
          rw [hq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one,
            mkVec4_two, mkVec4_three, zero_mul, mul_zero, mul_one, add_zero, zero_add]
          have hcalc : 2 * b * (c₁ * ((1 - c) / (2 * b))) * c₁ + c * c₁ ^ 2 = c₁ ^ 2 := by
            field_simp [hb]; ring
          rw [hcalc]
          rcases hne with h1 | h23 | h3
          · have hc1 : 0 < c₁ ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg c₂, sq_nonneg c₃]
          · have hc2 : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h23; nlinarith [sq_nonneg c₁, sq_nonneg c₃]
          · have hc3 : 0 < c₃ ^ 2 := sq_pos_of_ne_zero h3; nlinarith [sq_nonneg c₁, sq_nonneg c₂]
        · refine ⟨mkVec4 1 0 0 0, mkVec4 0 0 1 0, mkVec4 0 0 0 1, ?_⟩
          intro c₁ c₂ c₃ hne
          rw [hq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one,
            mkVec4_two, mkVec4_three, mul_zero, mul_one, add_zero, zero_add]
          rcases hne with h1 | h23 | h3
          · have hc1 : 0 < c₁ ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg c₂, sq_nonneg c₃]
          · have hc2 : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h23; nlinarith [sq_nonneg c₁, sq_nonneg c₃]
          · have hc3 : 0 < c₃ ^ 2 := sq_pos_of_ne_zero h3; nlinarith [sq_nonneg c₁, sq_nonneg c₂] }

lemma det_jacobianMat4_stereoToCylX4 (isNorth : Bool) {z : Vec4} (hz : z 2 ≠ 0) :
    (jacobianMat4 (stereoToCylX4 isNorth) z).det =
      -4 * poleSign isNorth / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2 := by
  have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz) (by linarith [sq_nonneg (z 3)]))
  have hp : 1 + ((z 2) ^ 2 + (z 3) ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero (z 2) (z 3)
  rw [jacobianMat4_stereoToCylX4 isNorth hz, det_block2_2_mat4]
  apply sub_eq_zero.mp
  field_simp [hXY, hp]
  ring

lemma det_jacobianMat4_stereoToCylY4 (isNorth : Bool) {z : Vec4} (hz : z 3 ≠ 0) :
    (jacobianMat4 (stereoToCylY4 isNorth) z).det =
      -4 * poleSign isNorth / (1 + ((z 2) ^ 2 + (z 3) ^ 2)) ^ 2 := by
  have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz) (by linarith [sq_nonneg (z 2)]))
  have hp : 1 + ((z 2) ^ 2 + (z 3) ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero (z 2) (z 3)
  rw [jacobianMat4_stereoToCylY4 isNorth hz, det_block2_2_mat4]
  apply sub_eq_zero.mp
  field_simp [hXY, hp]
  ring

/-- **Universal Polar-Chart 4D Pure-Vacuum Theorem**:
If `D : AxisymPolarData4` has `C^∞` coefficients on `I × ℝ` (`I ⊆ ℝ` open), its cylindrical metric
`cylSym2OfPolarData4 D` satisfies `SatisfiesEinsteinVacuum4` on `{x | x 1 ∈ I ∧ |x 2| < 1}`, and at
the pole `y₀ = poleSign isNorth` (`±1`) the `2 × 2` `(v, r)` block satisfies
`F01(r, y₀)² - F00(r, y₀) F11(r, y₀) > 0` and `H33(r, y₀) > 0` for all `r ∈ I`, then
`stereoSym2OfPolarData4 isNorth D` is a `C^∞` 4D Lorentzian pure-vacuum (`Ric = 0`) metric on the
entire open polar chart `{z ∈ ℝ⁴ | z 1 ∈ I}` (including across the pole `(X, Y) = (0, 0)`). -/
theorem satisfiesEinsteinVacuum4_stereoSym2OfPolarData4 (isNorth : Bool) (D : AxisymPolarData4)
    {I : Set ℝ} (hI_open : IsOpen I)
    (hF00 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.F00) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hF01 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.F01) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hF11 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.F11) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hF02 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.F02) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hH03 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.H03) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hH13 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.H13) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hH23 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.H23) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hH33 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.H33) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hQpos : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.Qpos) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hQneg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry D.Qneg) (I ×ˢ Ioo (-2 : ℝ) 2))
    (hvac_cyl : SatisfiesEinsteinVacuum4 (cylSym2OfPolarData4 D)
      {x : Vec4 | x 1 ∈ I ∧ |x 2| < 1})
    (hpole_vr : ∀ r ∈ I,
      0 < (D.F01 r (poleSign isNorth)) ^ 2 -
        D.F00 r (poleSign isNorth) * D.F11 r (poleSign isNorth))
    (hpole_33 : ∀ r ∈ I, 0 < D.H33 r (poleSign isNorth)) :
    SatisfiesEinsteinVacuum4 (stereoSym2OfPolarData4 isNorth D) {z : Vec4 | z 1 ∈ I} := by
  let Ω : Set Vec4 := {z : Vec4 | z 1 ∈ I}
  let V_cyl : Set Vec4 := {x : Vec4 | x 1 ∈ I ∧ |x 2| < 1}
  have hΩ_open : IsOpen Ω := hI_open.preimage (coordCLM4 1).continuous
  have hsmooth := contDiffOn_stereoSym2OfPolarData4 isNorth D
    hF00 hF01 hF11 hF02 hH03 hH13 hH23 hH33 hQpos hQneg
  have hlor : IsLorentzianMetric4 (stereoSym2OfPolarData4 isNorth D) Ω := by
    intro z hz
    by_cases hz2 : z 2 ≠ 0
    · have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz2) (by linarith [sq_nonneg (z 3)]))
      have hmem : stereoToCylX4 isNorth z ∈ V_cyl :=
        ⟨hz, abs_stereoY_lt_one_of_ne hXY isNorth⟩
      rw [← pullback_stereoToCylX4_eq isNorth D hz2]
      refine isLorentzianMatrix4_conj (hvac_cyl.lorentzian _ hmem) ?_
      rw [isUnit_iff_ne_zero, det_jacobianMat4_stereoToCylX4 isNorth hz2]
      exact div_ne_zero (mul_ne_zero (by norm_num) (poleSign_ne_zero isNorth))
        (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero _ _))
    · by_cases hz3 : z 3 ≠ 0
      · have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz3) (by linarith [sq_nonneg (z 2)]))
        have hmem : stereoToCylY4 isNorth z ∈ V_cyl :=
          ⟨hz, abs_stereoY_lt_one_of_ne hXY isNorth⟩
        rw [← pullback_stereoToCylY4_eq isNorth D hz3]
        refine isLorentzianMatrix4_conj (hvac_cyl.lorentzian _ hmem) ?_
        rw [isUnit_iff_ne_zero, det_jacobianMat4_stereoToCylY4 isNorth hz3]
        exact div_ne_zero (mul_ne_zero (by norm_num) (poleSign_ne_zero isNorth))
          (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero _ _))
      · have hz2_0 : z 2 = 0 := not_ne_iff.mp hz2
        have hz3_0 : z 3 = 0 := not_ne_iff.mp hz3
        have hzeq : z = mkVec4 (z 0) (z 1) 0 0 := by
          ext i; fin_cases i <;> simp [hz2_0, hz3_0]
        rw [hzeq, stereoSym2OfPolarData4_at_pole]
        exact isLorentzianMatrix4_block2_diag2 (hpole_vr (z 1) hz)
          (mul_pos (by norm_num) (hpole_33 (z 1) hz))
  have hdet : ∀ z ∈ Ω, (stereoSym2OfPolarData4 isNorth D z).det ≠ 0 :=
    fun z hz => ne_of_lt (hlor z hz).det_neg
  refine
    { isOpen_domain := hΩ_open
      smooth := hsmooth
      lorentzian := hlor
      ricci_zero := ?_ }
  intro z hz μ ν
  refine eq_zero_on_of_eq_zero_off_coord_zero4 2 hΩ_open
    (contDiffOn_ricci4 hΩ_open hsmooth hdet μ ν).continuousOn ?_ z hz
  intro w hw hw2
  let U_X : Set Vec4 := {u : Vec4 | u 1 ∈ I ∧ u 2 ≠ 0}
  have hUX_open : IsOpen U_X :=
    hΩ_open.inter (isOpen_ne_fun (coordCLM4 2).continuous continuous_const)
  have hw_UX : w ∈ U_X := ⟨hw, hw2⟩
  have hmaps_UX : MapsTo (stereoToCylX4 isNorth) U_X V_cyl := by
    intro u ⟨hu1, hu2⟩
    have hXY : (u 2) ^ 2 + (u 3) ^ 2 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hu2) (by linarith [sq_nonneg (u 3)]))
    exact ⟨hu1, abs_stereoY_lt_one_of_ne hXY isNorth⟩
  have hcongr : ∀ u ∈ U_X,
      stereoSym2OfPolarData4 isNorth D u =
        pullbackSym2_4 (stereoToCylX4 isNorth) (cylSym2OfPolarData4 D) u :=
    fun u hu => (pullback_stereoToCylX4_eq isNorth D hu.2).symm
  -- Local congruence of `ricci4` on open set `U_X`:
  have hchris : ∀ u ∈ U_X, ∀ σ a b : Fin 4,
      christoffel4 (stereoSym2OfPolarData4 isNorth D) u σ a b =
        christoffel4 (pullbackSym2_4 (stereoToCylX4 isNorth) (cylSym2OfPolarData4 D)) u σ a b := by
    intro u hu σ a b
    have hev : ∀ p q : Fin 4,
        (fun v => stereoSym2OfPolarData4 isNorth D v p q) =ᶠ[𝓝 u]
          (fun v => pullbackSym2_4 (stereoToCylX4 isNorth) (cylSym2OfPolarData4 D) v p q) := by
      intro p q
      filter_upwards [hUX_open.mem_nhds hu] with v hv
      rw [hcongr v hv]
    unfold christoffel4
    rw [hcongr u hu]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_eq_of_eventuallyEq (hev a ρ) b,
      pderiv4_eq_of_eventuallyEq (hev b ρ) a,
      pderiv4_eq_of_eventuallyEq (hev a b) ρ]
  have hev_c : ∀ σ a b : Fin 4,
      (fun v => christoffel4 (stereoSym2OfPolarData4 isNorth D) v σ a b) =ᶠ[𝓝 w]
        (fun v => christoffel4
          (pullbackSym2_4 (stereoToCylX4 isNorth) (cylSym2OfPolarData4 D)) v σ a b) := by
    intro σ a b
    filter_upwards [hUX_open.mem_nhds hw_UX] with v hv
    exact hchris v hv σ a b
  have hric_eq :
      ricci4 (stereoSym2OfPolarData4 isNorth D) w μ ν =
        ricci4 (pullbackSym2_4 (stereoToCylX4 isNorth) (cylSym2OfPolarData4 D)) w μ ν := by
    unfold ricci4 riemann4
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv4_eq_of_eventuallyEq (hev_c σ ν μ) σ,
      pderiv4_eq_of_eventuallyEq (hev_c σ σ μ) ν]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hchris w hw_UX σ σ lam, hchris w hw_UX lam ν μ,
      hchris w hw_UX σ ν lam, hchris w hw_UX lam σ μ]
  rw [hric_eq]
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hJ_unit : IsUnit (jacobianMat4 (stereoToCylX4 isNorth) w).det := by
    rw [isUnit_iff_ne_zero, det_jacobianMat4_stereoToCylX4 isNorth hw2]
    exact div_ne_zero (mul_ne_zero (by norm_num) (poleSign_ne_zero isNorth))
      (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero _ _))
  have hw_cyl : stereoToCylX4 isNorth w ∈ V_cyl := hmaps_UX hw_UX
  have hG_unit : IsUnit (cylSym2OfPolarData4 D (stereoToCylX4 isNorth w)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hvac_cyl.lorentzian _ hw_cyl).det_neg)
  rw [ricci4_pullback_on hUX_open hvac_cyl.isOpen_domain hmaps_UX
    (((contDiffOn_stereoToCylX4 isNorth).mono fun _ hu => hu.2).of_le h3top)
    (fun p q => (hvac_cyl.smooth p q).of_le h2top)
    (fun u hu => (hvac_cyl.lorentzian u hu).isSymm)
    hw_UX hJ_unit hG_unit μ ν]
  simp [hvac_cyl.ricci_zero _ hw_cyl]

/-- **Universal Polar-Chart Degenerate Killing Horizon Theorem**:
Whenever `stereoSym2OfPolarData4 isNorth D` is a `C^∞` 4D Lorentzian vacuum metric on
`Ω = {z ∈ ℝ⁴ | z 1 ∈ I}` (`0 ∈ I`) whose horizon coefficients at `r = 0` satisfy
`F00(0, y) = 0`, `∂_r F00(0, y) = 0`, `F01(0, y) ≠ 0`, `F02(0, y) = 0`, and `H03(0, y) = 0`,
`H = {z ∈ ℝ⁴ | z 1 = 0}` is a smooth embedded null degenerate (`κ = 0`) Killing horizon on the
polar chart `Ω` across the pole `(X, Y) = (0, 0)`. -/
theorem isDegenerateKillingHorizon4_stereoSym2OfPolarData4 (isNorth : Bool) (D : AxisymPolarData4)
    {I : Set ℝ} (h0I : (0 : ℝ) ∈ I)
    (hvac : SatisfiesEinsteinVacuum4 (stereoSym2OfPolarData4 isNorth D) {z : Vec4 | z 1 ∈ I})
    (hF00_0 : ∀ y : ℝ, D.F00 0 y = 0)
    (hdF00_0 : ∀ y : ℝ, deriv (fun r => D.F00 r y) 0 = 0)
    (hF01_ne : ∀ y : ℝ, D.F01 0 y ≠ 0)
    (hF02_0 : ∀ y : ℝ, D.F02 0 y = 0)
    (hH03_0 : ∀ y : ℝ, D.H03 0 y = 0) :
    IsDegenerateKillingHorizon4 (stereoSym2OfPolarData4 isNorth D) horizonGeneratorVec4
      {z : Vec4 | z 1 ∈ I} {z : Vec4 | z 1 = 0} := by
  let Ω : Set Vec4 := {z : Vec4 | z 1 ∈ I}
  let H : Set Vec4 := {z : Vec4 | z 1 = 0}
  let g : Sym2Field4 := stereoSym2OfPolarData4 isNorth D
  have hsub : H ⊆ Ω := fun z hz => by show z 1 ∈ I; rw [hz]; exact h0I
  have hH_eq : H = {z ∈ Ω | z 1 = 0} := by
    ext z; exact ⟨fun hz => ⟨hsub hz, hz⟩, fun hz => hz.2⟩
  have hrow0 : ∀ z ∈ H, g z 0 0 = 0 ∧ g z 0 1 ≠ 0 ∧ g z 0 2 = 0 ∧ g z 0 3 = 0 := by
    intro z hz
    have hz1 : z 1 = 0 := hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [g, stereoSym2OfPolarData4, hz1, hF00_0]
    · simp [g, stereoSym2OfPolarData4, hz1, hF01_ne]
    · simp [g, stereoSym2OfPolarData4, hz1, hF02_0, hH03_0]
    · simp [g, stereoSym2OfPolarData4, hz1, hF02_0, hH03_0]
  have hkn_eq : killingNorm4 horizonGeneratorVec4 g = fun w : Vec4 => g w 0 0 := by
    ext w
    unfold killingNorm4 quadForm4 bilinForm4 horizonGeneratorVec4
    simp [basisVec4_apply]
  refine
    { subset_domain := hsub
      nonempty_horizon := ⟨0, by simp⟩
      embedded_null_hypersurface :=
        embedded_null_hypersurface_coord1 hH_eq
          (fun z hz => ne_of_lt (hvac.lorentzian z (hsub hz)).det_neg) hrow0
      killing := by
        intro z hz μ ν
        have hgd : DifferentiableAt ℝ (fun w => g w μ ν) z :=
          ((hvac.smooth μ ν).contDiffAt (hvac.isOpen_domain.mem_nhds hz)).differentiableAt
            (by simp)
        have hp0 : pderiv4 0 (fun w => g w μ ν) z = 0 :=
          pderiv4_eq_zero_of_indep hgd fun t => by
            simp [g, stereoSym2OfPolarData4, basisVec4_apply]
        have hpc : ∀ a σ : Fin 4, pderiv4 a (fun w : Vec4 => horizonGeneratorVec4 w σ) z = 0 :=
          fun a σ => pderiv4_const a (basisVec4 0 σ) z
        unfold lieDerivMetric4
        simp only [hpc, mul_zero, Finset.sum_const_zero, add_zero]
        have hk0 : ∀ σ : Fin 4,
            horizonGeneratorVec4 z σ * pderiv4 σ (fun w => g w μ ν) z = 0 := by
          intro σ
          fin_cases σ <;> simp [horizonGeneratorVec4, basisVec4_apply, hp0]
        exact Finset.sum_eq_zero fun σ _ => hk0 σ
      generator_nonvanishing := by
        intro z _ h0
        have := congr_arg (fun v : Vec4 => v 0) h0
        simp [horizonGeneratorVec4, basisVec4_apply] at this
      null_on_horizon := by
        intro z hz
        rw [hkn_eq]
        exact (hrow0 z hz).1
      zero_surface_gravity := by
        intro z hz μ
        have hz1 : z 1 = 0 := hz
        rw [hkn_eq]
        have hgd : DifferentiableAt ℝ (fun w => g w 0 0) z :=
          ((hvac.smooth 0 0).contDiffAt
            (hvac.isOpen_domain.mem_nhds (hsub hz))).differentiableAt (by simp)
        fin_cases μ
        · refine pderiv4_eq_of_hasDerivAt hgd ?_
          change HasDerivAt (fun t : ℝ => g (z + t • basisVec4 0) 0 0) 0 0
          have hsh : (fun t : ℝ => g (z + t • basisVec4 0) 0 0) = fun _ => (0 : ℝ) := by
            ext t; simp [g, stereoSym2OfPolarData4, basisVec4_apply, hz1, hF00_0]
          rw [hsh]; exact hasDerivAt_const 0 0
        · refine pderiv4_eq_of_hasDerivAt hgd ?_
          change HasDerivAt (fun t : ℝ => g (z + t • basisVec4 1) 0 0) 0 0
          set y := stereoY isNorth (z 2) (z 3)
          have hsh : (fun t : ℝ => g (z + t • basisVec4 1) 0 0) = fun t => D.F00 t y := by
            ext t; simp [g, stereoSym2OfPolarData4, basisVec4_apply, hz1, y]
          have hl : DifferentiableAt ℝ (fun t : ℝ => z + t • basisVec4 1) 0 :=
            (((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 1)).const_add z).differentiableAt
          have hline_diff : DifferentiableAt ℝ (fun t : ℝ => g (z + t • basisVec4 1) 0 0) 0 := by
            change DifferentiableAt ℝ
              ((fun w : Vec4 => g w 0 0) ∘ (fun t : ℝ => z + t • basisVec4 1)) 0
            exact DifferentiableAt.comp (0 : ℝ) (by simpa using hgd) hl
          rw [hsh] at hline_diff ⊢
          simpa [hdF00_0 y] using hline_diff.hasDerivAt
        · refine pderiv4_eq_of_hasDerivAt hgd ?_
          change HasDerivAt (fun t : ℝ => g (z + t • basisVec4 2) 0 0) 0 0
          have hsh : (fun t : ℝ => g (z + t • basisVec4 2) 0 0) = fun _ => (0 : ℝ) := by
            ext t; simp [g, stereoSym2OfPolarData4, basisVec4_apply, hz1, hF00_0]
          rw [hsh]; exact hasDerivAt_const 0 0
        · refine pderiv4_eq_of_hasDerivAt hgd ?_
          change HasDerivAt (fun t : ℝ => g (z + t • basisVec4 3) 0 0) 0 0
          have hsh : (fun t : ℝ => g (z + t • basisVec4 3) 0 0) = fun _ => (0 : ℝ) := by
            ext t; simp [g, stereoSym2OfPolarData4, basisVec4_apply, hz1, hF00_0]
          rw [hsh]; exact hasDerivAt_const 0 0 }

end TruthMines.BlackHoleUniqueness
