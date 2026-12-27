/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Algebra.Order.Round
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.RecordMinimizerCarlemanCalibration3

/-! # Backward Riccati construction for degenerate-horizon modes

The backward Green operator is used on a closed sup-norm ball.  A uniform
positive real gap gives a contraction even when the imaginary phase
frequency is unbounded along the sequence of mode intervals. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

private def primitive (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, 2 * K s

private theorem primitive_deriv {K : ℝ → ℝ} (hK : Continuous K) (t : ℝ) :
    HasDerivAt (primitive K) (2 * K t) t :=
  ((continuous_const.mul hK).integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem primitive_continuous {K : ℝ → ℝ} (hK : Continuous K) :
    Continuous (primitive K) :=
  continuous_iff_continuousAt.mpr fun t => (primitive_deriv hK t).continuousAt

private def green (K : ℝ → ℝ) (b : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  -(Real.exp (primitive K t) • ∫ s in t..b, Real.exp (-primitive K s) • f s)

private theorem green_hasDerivAt {K : ℝ → ℝ} {f : ℝ → ℂ}
    (hK : Continuous K) (hf : Continuous f) (b t : ℝ) :
    HasDerivAt (green K b f) ((2 * K t) • green K b f t + f t) t := by
  have hp := primitive_deriv hK t
  have hi : Continuous (fun s => Real.exp (-primitive K s) • f s) :=
    (Real.continuous_exp.comp (primitive_continuous hK).neg).smul hf
  have hj : HasDerivAt (fun x => ∫ s in x..b, Real.exp (-primitive K s) • f s)
      (-(Real.exp (-primitive K t) • f t)) t := by
    exact intervalIntegral.integral_hasDerivAt_left (hi.intervalIntegrable _ _)
      (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
  have hx := (hp.exp.smul hj).neg
  change HasDerivAt (green K b f) _ t at hx
  convert hx using 1
  simp only [green, smul_neg, smul_smul]
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
    mul_comm (Real.exp (primitive K t)) (2 * K t)]
  abel

private theorem green_continuous {K : ℝ → ℝ} {f : ℝ → ℂ}
    (hK : Continuous K) (hf : Continuous f) (b : ℝ) :
    Continuous (green K b f) :=
  continuous_iff_continuousAt.mpr fun t => (green_hasDerivAt hK hf b t).continuousAt

private theorem green_integral (K : ℝ → ℝ) (f : ℝ → ℂ) (b t : ℝ) :
    green K b f t = -(∫ s in t..b, Real.exp (primitive K t - primitive K s) • f s) := by
  rw [green, ← intervalIntegral.integral_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [smul_smul, ← Real.exp_add, sub_eq_add_neg]

private theorem green_sub {K : ℝ → ℝ} {f g : ℝ → ℂ}
    (hK : Continuous K) (hf : Continuous f) (hg : Continuous g) (b t : ℝ) :
    green K b f t - green K b g t = green K b (fun s => f s - g s) t := by
  have hp : Continuous (fun s => Real.exp (-primitive K s)) := Real.continuous_exp.comp (primitive_continuous hK).neg
  have hi := intervalIntegral.integral_sub ((hp.smul hf).intervalIntegrable (μ := volume) t b)
    ((hp.smul hg).intervalIntegrable (μ := volume) t b)
  change (∫ s in t..b, Real.exp (-primitive K s) • f s - Real.exp (-primitive K s) • g s) =
    (∫ s in t..b, Real.exp (-primitive K s) • f s) -
      (∫ s in t..b, Real.exp (-primitive K s) • g s) at hi
  unfold green
  simp_rw [smul_sub]
  rw [hi, smul_sub]
  abel

private theorem primitive_gap {K : ℝ → ℝ} (hK : Continuous K) {t s k : ℝ}
    (hts : t ≤ s) (hgap : ∀ u ∈ Icc t s, k ≤ K u) :
    2 * k * (s - t) ≤ primitive K s - primitive K t := by
  have hc : Continuous (fun x => 2 * K x) := continuous_const.mul hK
  have h := intervalIntegral.integral_mono_on hts
    (continuous_const.intervalIntegrable t s : IntervalIntegrable (fun _ => 2 * k) volume t s)
    (hc.intervalIntegrable t s) (fun x hx => show 2*k ≤ 2*K x by linarith [hgap x hx])
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t s)
  change primitive K t + (∫ u in t..s, 2*K u) = primitive K s at hadd
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s-t) (2*k)] at h
  linarith

private theorem expKernel_integral_le {k t b : ℝ} (hk : 0 < k) (_htb : t ≤ b) :
    (∫ s in t..b, Real.exp (- (2 * k) * (s - t))) ≤ 1 / (2 * k) := by
  let P : ℝ → ℝ := fun s => - Real.exp (-(2 * k) * (s - t)) / (2 * k)
  have hderiv (s : ℝ) : HasDerivAt P (Real.exp (-(2 * k) * (s - t))) s := by
    have h := ((((hasDerivAt_id s).sub_const t).const_mul (-(2 * k))).exp.neg).div_const (2 * k)
    convert h using 1
    · funext x
      rfl
    · simp only [id, mul_one]
      field_simp [hk.ne']
  have hc : Continuous (fun s => Real.exp (-(2*k)*(s-t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hc.intervalIntegrable t b)]
  dsimp [P]
  simp only [sub_self, mul_zero, Real.exp_zero]
  have : 0 ≤ Real.exp (-(2 * k) * (b - t)) / (2 * k) := by positivity
  simp only [neg_div, sub_neg_eq_add]
  linarith

private theorem green_norm_le {K : ℝ → ℝ} {f : ℝ → ℂ} (hK : Continuous K)
    (hf : Continuous f) {a b t k B : ℝ} (ht : t ∈ Icc a b) (hk : 0 < k) (hB : 0 ≤ B)
    (hgap : ∀ u ∈ Icc a b, k ≤ K u) (hfB : ∀ u ∈ Icc a b, ‖f u‖ ≤ B) :
    ‖green K b f t‖ ≤ B / (2 * k) := by
  have hc : Continuous (fun s => Real.exp (- (2 * k) * (s - t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hh : Continuous (fun s => Real.exp (primitive K t - primitive K s) • f s) :=
    (Real.continuous_exp.comp (continuous_const.sub (primitive_continuous hK))).smul hf
  rw [green_integral, norm_neg]
  calc
    ‖∫ s in t..b, Real.exp (primitive K t - primitive K s) • f s‖
      ≤ ∫ s in t..b, ‖Real.exp (primitive K t - primitive K s) • f s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.2
    _ ≤ ∫ s in t..b, B * Real.exp (-(2 * k) * (s - t)) := by
      apply intervalIntegral.integral_mono_on ht.2 (hh.norm.intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _)
      intro s hs
      have hsab : s ∈ Icc a b := ⟨ht.1.trans hs.1, hs.2⟩
      have hP := primitive_gap hK hs.1 fun u hu => hgap u ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩
      have he : Real.exp (primitive K t - primitive K s) ≤ Real.exp (-(2 * k) * (s - t)) :=
        Real.exp_le_exp.mpr (by linarith)
      change ‖Real.exp (primitive K t - primitive K s) • f s‖ ≤
        B * Real.exp (-(2*k)*(s-t))
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm B]
      exact mul_le_mul he (hfB s hsab) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ B / (2 * k) := by
      rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using expKernel_integral_le hk ht.2) hB

/-- A terminal Riccati equation on an arbitrary compact interval has a
bounded solution when the positive gap dominates the slope and quadratic
term. The proof uses the actual Volterra operator and the Banach contraction
principle, rather than assuming a solution of the mode equation. -/
theorem exists_backward_riccati
    {a b k A D R : ℝ} (hab : a < b) (hk : 0 < k) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hR : 0 ≤ R)
    {K : ℝ → ℝ} {d F : ℝ → ℂ}
    (hK : Continuous K) (hd : Continuous d) (hF : Continuous F)
    (hgap : ∀ t ∈ Icc a b, k ≤ K t)
    (hdB : ∀ t ∈ Icc a b, ‖d t‖ ≤ D)
    (hFB : ∀ t ∈ Icc a b, ‖F t‖ ≤ R)
    (hmap : R + D * A + A ^ 2 ≤ 2 * k * A)
    (hlip : D + 2 * A < 2 * k) :
    ∃ z : ℝ → ℂ, Continuous z ∧ z b = 0 ∧ (∀ t ∈ Icc a b, ‖z t‖ ≤ A) ∧
      ∀ t ∈ Icc a b,
        HasDerivAt z ((2 * K t) • z t + (F t - d t * z t - (z t)^2)) t := by
  let X := C(Icc a b, ℂ)
  let ext : X → ℝ → ℂ := fun u t => u (projIcc a b hab.le t)
  have hext (u : X) : Continuous (ext u) := u.continuous.comp continuous_projIcc
  let force : X → ℝ → ℂ := fun u t => F t - d t * ext u t - (ext u t)^2
  have hforce (u : X) : Continuous (force u) :=
    (hF.sub (hd.mul (hext u))).sub ((hext u).pow 2)
  let T : X → X := fun u =>
    ⟨fun t => green K b (force u) t,
      (green_continuous hK (hforce u) b).comp continuous_subtype_val⟩
  let S : Set X := {u | ‖u‖ ≤ A}
  have hextB (u : X) (hu : u ∈ S) (t : ℝ) : ‖ext u t‖ ≤ A :=
    (u.norm_coe_le_norm _).trans hu
  have hS : IsComplete S := (isClosed_le continuous_norm continuous_const).isComplete
  have hTS : MapsTo T S S := by
    intro u hu
    apply (ContinuousMap.norm_le _ hA).2
    intro t
    have h := green_norm_le hK (hforce u) t.2 hk
      (show 0 ≤ R + D * A + A^2 by positivity) hgap (fun s hs => by
        dsimp [force]
        calc
          ‖F s - d s * ext u s - (ext u s)^2‖
            ≤ ‖F s‖ + ‖d s * ext u s‖ + ‖(ext u s)^2‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ R + D * A + A^2 := by
            rw [norm_mul, norm_pow]
            gcongr
            exacts [hFB _ hs, hdB _ hs, hextB u hu s, hextB u hu s])
    exact h.trans ((div_le_iff₀ (by positivity : 0 < 2*k)).2 (by linarith))
  let L : ℝ≥0 := ⟨(D + 2 * A) / (2 * k), by positivity⟩
  have hL : L < 1 := by
    exact_mod_cast (div_lt_one (show 0 < 2*k by positivity)).2 hlip
  have hcon : ContractingWith L (hTS.restrict T S S) := by
    refine ⟨hL, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (T u.1) (T v.1) ≤ (L : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    change ‖green K b (force u.1) t - green K b (force v.1) t‖ ≤
      (L : ℝ) * ‖u.1 - v.1‖
    rw [green_sub hK (hforce _) (hforce _)]
    have hdif : ∀ s ∈ Icc a b,
      ‖force u.1 s - force v.1 s‖ ≤ (D + 2*A) * ‖u.1 - v.1‖ := by
      intro s hs
      have hdiff_pt : ‖ext u.1 s - ext v.1 s‖ ≤ ‖u.1-v.1‖ :=
        (u.1-v.1).norm_coe_le_norm _
      have heq : force u.1 s - force v.1 s =
        -(d s + ext u.1 s + ext v.1 s) * (ext u.1 s - ext v.1 s) := by
        dsimp [force]; ring
      rw [heq, norm_mul, norm_neg]
      apply mul_le_mul _ hdiff_pt (norm_nonneg _) (by positivity)
      calc
        ‖d s + ext u.1 s + ext v.1 s‖
          ≤ ‖d s‖ + ‖ext u.1 s‖ + ‖ext v.1 s‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ D + 2*A := by linarith [hdB s hs, hextB u.1 u.2 s, hextB v.1 v.2 s]
    have h := green_norm_le hK ((hforce _).sub (hforce _)) t.2 hk
      (show 0 ≤ (D+2*A)*‖u.1-v.1‖ by positivity) hgap hdif
    have heq : (D+2*A)*‖u.1-v.1‖/(2*k) = (L:ℝ)*‖u.1-v.1‖ := by
      change (D+2*A)*‖u.1-v.1‖/(2*k) = ((D+2*A)/(2*k))*‖u.1-v.1‖
      ring
    exact h.trans_eq heq
  have hz : (0 : X) ∈ S := by simpa [S] using hA
  obtain ⟨u, hu, hfix, -, -⟩ := ContractingWith.exists_fixedPoint' hS hTS hcon hz
    (edist_ne_top _ _)
  let z : ℝ → ℂ := green K b (force u)
  have hz_eq (t : ℝ) (ht : t ∈ Icc a b) : z t = ext u t := by
    have he : ext u t = u ⟨t, ht⟩ := by simp [ext, projIcc_of_mem _ ht]
    rw [he]
    exact congrArg (fun v : X => v ⟨t, ht⟩) hfix.eq
  refine ⟨z, green_continuous hK (hforce u) b, by simp [z, green], ?_, ?_⟩
  · intro t ht
    rw [hz_eq t ht]
    exact hextB u hu t
  · intro t ht
    have h := green_hasDerivAt hK (hforce u) b t
    change HasDerivAt z ((2*K t) • z t + force u t) t at h
    simpa only [force, ← hz_eq t ht] using h

/-- Smoothness bootstrap for a scalar first-order differential identity. -/
private theorem smooth_of_derivative {z G : ℝ → ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hz : ContinuousOn z U)
    (hd : ∀ t ∈ U, HasDerivAt z (G t) t)
    (hG : ∀ n : ℕ, ContDiffOn ℝ n z U → ContDiffOn ℝ n G U) :
    ContDiffOn ℝ (⊤ : ℕ∞) z U := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
      by simp, (hG n ih).congr ?_⟩
    exact fun t ht => (hd t ht).deriv

/-- Exact nonvanishing complex mode with quantitative logarithmic amplitude.
The reference root p need not include the bounded first-order drift. The
residual of p is corrected by the genuine backward Riccati solution. -/
theorem exists_exact_mode
    {a b k A D R : ℝ} (hab : a < b) (hk : 0 < k) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    {K : ℝ → ℝ} {p pp c q d : ℝ → ℂ}
    (hK : Continuous K) (hp : Continuous p) (hpp : Continuous pp)
    (hc : Continuous c) (hq : Continuous q) (hd : Continuous d)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) K (Ioo a b))
    (hps : ContDiffOn ℝ (⊤ : ℕ∞) p (Ioo a b))
    (hpps : ContDiffOn ℝ (⊤ : ℕ∞) pp (Ioo a b))
    (hcs : ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo a b))
    (hqs : ContDiffOn ℝ (⊤ : ℕ∞) q (Ioo a b))
    (hds : ContDiffOn ℝ (⊤ : ℕ∞) d (Ioo a b))
    (hp' : ∀ t ∈ Ioo a b, HasDerivAt p (pp t) t)
    (hlin : ∀ t ∈ Ioo a b, d t = 2*p t+c t+(2*K t : ℝ))
    (hre : ∀ t ∈ Icc a b, (p t).re = -K t)
    (hgap : ∀ t ∈ Icc a b, k ≤ K t)
    (hdB : ∀ t ∈ Icc a b, ‖d t‖ ≤ D)
    (hRB : ∀ t ∈ Icc a b, ‖pp t + (p t)^2 + c t*p t + q t‖ ≤ R)
    (hmap : R+D*A+A^2 ≤ 2*k*A) (hlip : D+2*A < 2*k) (t₀ : ℝ) :
    ∃ f z : ℝ → ℂ,
      Continuous f ∧ Continuous z ∧
      ContDiffOn ℝ (⊤ : ℕ∞) z (Ioo a b) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b) ∧
      (∀ t, f t ≠ 0) ∧ f t₀ = 1 ∧ z b = 0 ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ A ∧ |(p t+z t).re+K t| ≤ A) ∧
      (∀ t, HasDerivAt f (f t*(p t+z t)) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt (deriv f) (-(c t*deriv f t+q t*f t)) t) ∧
      (∀ t s, ‖f s‖ = ‖f t‖ * Real.exp (∫ x in t..s, (p x+z x).re)) := by
  let F : ℝ → ℂ := fun t => -(pp t + (p t)^2 + c t*p t + q t)
  have hF : Continuous F := (((hpp.add (hp.pow 2)).add (hc.mul hp)).add hq).neg
  have hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo a b) :=
    (((hpps.add (hps.pow 2)).add (hcs.mul hps)).add hqs).neg
  obtain ⟨z,hz,hzb,hzB,hzD⟩ := exists_backward_riccati hab hk hA hD hR hK hd hF
    hgap hdB (fun t ht => by rw [show F t = -(pp t + (p t)^2 + c t*p t + q t) from rfl, norm_neg]; exact hRB t ht) hmap hlip
  have hzs : ContDiffOn ℝ (⊤ : ℕ∞) z (Ioo a b) := by
    apply smooth_of_derivative isOpen_Ioo hz.continuousOn
      (fun t ht => hzD t ⟨ht.1.le, ht.2.le⟩)
    intro n hn
    have h2K : ContDiffOn ℝ n (fun t => 2*K t) (Ioo a b) :=
      contDiffOn_const.mul (hKs.of_le (by simp))
    exact (h2K.smul hn).add (((hFs.of_le (by simp)).sub
      ((hds.of_le (by simp)).mul hn)).sub (hn.pow 2))
  let g : ℝ → ℂ := fun t => p t+z t
  have hg : Continuous g := hp.add hz
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b) := hps.add hzs
  let f : ℝ → ℂ := fun t => Complex.exp (∫ x in t₀..t, g x)
  have hf' (t : ℝ) : HasDerivAt f (f t*g t) t :=
    (hg.integral_hasStrictDerivAt t₀ t).hasDerivAt.cexp
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b) := by
    apply smooth_of_derivative isOpen_Ioo hf.continuousOn (fun t _ => hf' t)
    intro n hn
    exact hn.mul (hgs.of_le (by simp))
  have hg' (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt g (-(g t)^2-c t*g t-q t) t := by
    have h := (hp' t ht).add (hzD t ⟨ht.1.le,ht.2.le⟩)
    change HasDerivAt g _ t at h
    convert h using 1
    dsimp [g,F]
    rw [hlin t ht]
    push_cast
    ring
  have hderiv_eq : deriv f = fun t => f t*g t := funext fun t => (hf' t).deriv
  refine ⟨f,z,hf,hz,hzs,hfs,fun t => Complex.exp_ne_zero _,by simp [f],hzb,?_,
    fun t => hf' t,?_,?_⟩
  · intro t ht
    refine ⟨hzB t ht,?_⟩
    rw [Complex.add_re, hre t ht, show -K t + (z t).re + K t = (z t).re by ring]
    exact (Complex.abs_re_le_norm (z t)).trans (hzB t ht)
  · intro t ht
    rw [show deriv f t = f t*g t by rw [hderiv_eq], hderiv_eq]
    have h := (hf' t).mul (hg' t ht)
    convert h using 1
    ring
  · intro t s
    have hI := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) t₀ t) (hg.intervalIntegrable t s)
    change ‖Complex.exp (∫ x in t₀..s, g x)‖ =
      ‖Complex.exp (∫ x in t₀..t, g x)‖ * Real.exp (∫ x in t..s, (g x).re)
    rw [← hI, Complex.exp_add, norm_mul]
    congr 1
    rw [Complex.norm_exp]
    congr 1
    exact (intervalIntegral.intervalIntegral_re (hg.intervalIntegrable t s)).symm

/-- Integral comparison of logarithmic rates on a switching overlap. -/
private theorem integral_rate_gap {a b δ t s : ℝ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (ht : a ≤ t) (hs : s ≤ b) (hts : t ≤ s)
    (hgap : ∀ x ∈ Icc a b, u x + δ ≤ v x) :
    (∫ x in t..s, u x) + δ*(s-t) ≤ ∫ x in t..s, v x := by
  have h := intervalIntegral.integral_mono_on hts
    ((hu.add continuous_const).intervalIntegrable (μ := volume) t s)
    (hv.intervalIntegrable t s)
    (fun x hx => hgap x ⟨ht.trans hx.1, hx.2.trans hs⟩)
  change (∫ x in t..s, u x + δ) ≤ ∫ x in t..s, v x at h
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable t s), intervalIntegral.integral_const, smul_eq_mul]
    at h
  simpa [mul_comm δ (s-t)] using h

/-- If two exact modes are normalized to the same amplitude at the center of
a switching overlap, the faster-decaying mode dominates on the left and is
dominated on the right, with the exponential separation needed for cutoff
errors. This uses the actual integrated logarithmic amplitude identities. -/
theorem mode_switch_dominance {a b t₀ δ : ℝ} {u v : ℝ → ℝ} {f g : ℝ → ℂ}
    (ht₀ : t₀ ∈ Icc a b) (hu : Continuous u) (hv : Continuous v)
    (hgap : ∀ x ∈ Icc a b, u x+δ ≤ v x)
    (hf : ∀ t s, ‖f s‖ = ‖f t‖ * Real.exp (∫ x in t..s, u x))
    (hg : ∀ t s, ‖g s‖ = ‖g t‖ * Real.exp (∫ x in t..s, v x))
    (hsync : ‖f t₀‖ = ‖g t₀‖) :
    (∀ t ∈ Icc a t₀, ‖g t‖ ≤ ‖f t‖*Real.exp (-δ*(t₀-t))) ∧
    (∀ t ∈ Icc t₀ b, ‖f t‖ ≤ ‖g t‖*Real.exp (-δ*(t-t₀))) := by
  constructor
  · intro t ht
    have hI := integral_rate_gap hu hv ht.1 ht₀.2 ht.2 hgap
    have hE : Real.exp (∫ x in t..t₀, u x) ≤
        Real.exp (∫ x in t..t₀, v x)*Real.exp (-δ*(t₀-t)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have he : ‖g t‖*Real.exp (∫ x in t..t₀, v x) =
      ‖f t‖*Real.exp (∫ x in t..t₀, u x) := (hg _ _).symm.trans (hsync.symm.trans (hf _ _))
    apply (mul_le_mul_iff_of_pos_right (Real.exp_pos (∫ x in t..t₀, v x))).mp
    calc
      ‖g t‖*Real.exp (∫ x in t..t₀, v x) = ‖f t‖*Real.exp (∫ x in t..t₀, u x) := he
      _ ≤ ‖f t‖*(Real.exp (∫ x in t..t₀, v x)*Real.exp (-δ*(t₀-t))) :=
        mul_le_mul_of_nonneg_left hE (norm_nonneg _)
      _ = _ := by ring
  · intro t ht
    have hI := integral_rate_gap hu hv ht₀.1 ht.2 ht.1 hgap
    have hE : Real.exp (∫ x in t₀..t, u x) ≤
        Real.exp (∫ x in t₀..t, v x)*Real.exp (-δ*(t-t₀)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hf t₀ t, hg t₀ t, hsync]
    exact (mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans_eq (by ring)

/-- True integer rounding for the torus lattice, not a real-frequency
substitute. -/
def roundedMode (N : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) : ℤ := round (N*v i)

theorem roundedMode_error (N : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    |(roundedMode N v i : ℝ)-N*v i| ≤ 1/2 := by
  rw [abs_sub_comm]
  exact abs_sub_round _

theorem roundedMode_dot_error (N : ℝ) (v w : Fin 2 → ℝ) :
    |∑ i, w i*((roundedMode N v i : ℝ)-N*v i)| ≤ (|w 0| + |w 1|)/2 := by
  rw [Fin.sum_univ_two]
  calc
    |w 0 * ((roundedMode N v 0 : ℝ)-N*v 0) +
      w 1 * ((roundedMode N v 1 : ℝ)-N*v 1)|
      ≤ |w 0 * ((roundedMode N v 0 : ℝ)-N*v 0)|+
        |w 1 * ((roundedMode N v 1 : ℝ)-N*v 1)| := abs_add_le _ _
    _ ≤ |w 0| * (1/2)+|w 1| * (1/2) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (roundedMode_error N v 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (roundedMode_error N v 1) (abs_nonneg _))
    _ = _ := by ring

/-- A positive limiting decay profile on the full mode interval, together
with a strict reversal at the switch, gives a single positive overlap width
and uniform margins for both inequalities. -/
theorem profile_gap_neighborhood {L ρ : ℝ} {k : ℝ → ℝ}
    (hL : 0 < L) (hk : Continuous k)
    (hpos : ∀ s ∈ Icc (-L) 0, 0 < k s)
    (hrev : ρ*k (-L) < k 0) :
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      (∀ s ∈ Icc (-L-h) h, c ≤ k s) ∧
      (∀ s ∈ Icc (-h) h, c ≤ k s-ρ*k (s-L)) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-L) (0:ℝ)).Nonempty from ⟨0, by constructor <;> linarith⟩) hk.continuousOn
  have hxpos := hpos x hx
  let G : ℝ → ℝ := fun s => k s-ρ*k (s-L)
  have hG : Continuous G := hk.sub (continuous_const.mul
    (hk.comp (continuous_id.sub continuous_const)))
  have hG0 : 0 < G 0 := by simpa [G] using sub_pos.mpr hrev
  let c := min (k x/2) (G 0/2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcx : c < k x := (min_le_left _ _).trans_lt (by linarith)
  have hcG : c < G 0 := (min_le_right _ _).trans_lt (by linarith)
  have hsubset : Icc (-L) (0:ℝ) ⊆ {s | c < k s} := fun s hs =>
    hcx.trans_le (hmin hs)
  obtain ⟨ε,hε,hthick⟩ := isCompact_Icc.exists_thickening_subset_open
    (isOpen_lt continuous_const hk) hsubset
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hG).mem_nhds hcG)
  let h := min (min ε δ/2) (L/8)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hmpos : 0 < min ε δ := lt_min hε hδ
  have hε' : h < ε := by
    exact (min_le_left _ _).trans_lt (by linarith [min_le_left ε δ, hmpos])
  have hδ' : h < δ := by
    exact (min_le_left _ _).trans_lt (by linarith [min_le_right ε δ, hmpos])
  refine ⟨h,c,hh,(min_le_right _ _).trans_lt (by linarith),hc,?_,?_⟩
  · intro s hs
    apply le_of_lt
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    by_cases hs₁ : s < -L
    · refine ⟨-L, ⟨le_rfl, by linarith⟩,?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith [hs.1,hε']
    · by_cases hs₂ : 0 < s
      · refine ⟨0, ⟨by linarith, le_rfl⟩,?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hs₂]
        exact hs.2.trans_lt hε'
      · exact ⟨s,⟨le_of_not_gt hs₁,le_of_not_gt hs₂⟩,by simpa using hε⟩
  · intro s hs
    apply le_of_lt
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hs).trans_lt hδ'

/-- Supercritical profile: the negative-time endpoint and the strict
decay-rate reversal suffice, since the radicand is positive throughout
the closed underlying mode interval. -/
theorem supercritical_profile_gap {q β L ρ : ℝ} (_hq : 0 < q) (hL : 0 < L)
    (hleft : 0 < q-β^2*(1-Real.exp (-L))^2)
    (hrev : ρ*Real.sqrt (q-β^2*(1-Real.exp (-L))^2) < Real.sqrt q) :
    let k : ℝ → ℝ := fun s => Real.sqrt (q-β^2*(1-Real.exp s)^2)
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      (∀ s ∈ Icc (-L-h) h, c ≤ k s) ∧
      (∀ s ∈ Icc (-h) h, c ≤ k s-ρ*k (s-L)) := by
  intro k
  have hk : Continuous k := Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul
      ((continuous_const.sub Real.continuous_exp).pow 2)))
  apply profile_gap_neighborhood hL hk
  · intro s hs
    have h1 : 0 ≤ 1-Real.exp s := by
      have := Real.exp_le_exp.mpr hs.2
      rw [Real.exp_zero] at this
      linarith
    have h2 : 1-Real.exp s ≤ 1-Real.exp (-L) :=
      sub_le_sub_left (Real.exp_le_exp.mpr hs.1) _
    have hp : (1-Real.exp s)^2 ≤ (1-Real.exp (-L))^2 :=
      pow_le_pow_left₀ h1 h2 2
    have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg β)
    exact Real.sqrt_pos.2 (by linarith)
  · simpa [k] using hrev

/-- Explicit critical limiting profile. The effective frequency ratio after
the square-root degeneracy is 8/√2. Choosing C=33/8 gives endpoint gaps
k(-log 2)=√2/4 and k(0)=5/2, so the reversal margin is exactly 1/2. -/
theorem critical_profile_gap :
    let L := Real.log 2
    let ρ := 8/Real.sqrt 2
    let k : ℝ → ℝ := fun s => Real.sqrt (2*((33/8:ℝ)*Real.exp s-Real.exp (-s)))
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      (∀ s ∈ Icc (-L-h) h, c ≤ k s) ∧
      (∀ s ∈ Icc (-h) h, c ≤ k s-ρ*k (s-L)) := by
  intro L ρ k
  have hL : 0 < L := Real.log_pos (by norm_num)
  have he : Real.exp L = 2 := Real.exp_log (by norm_num)
  have he' : Real.exp (-L) = 1/2 := by rw [Real.exp_neg, he, one_div]
  have hk : Continuous k := Real.continuous_sqrt.comp
    (continuous_const.mul ((continuous_const.mul Real.continuous_exp).sub
      (Real.continuous_exp.comp continuous_id.neg)))
  apply profile_gap_neighborhood hL hk
  · intro s hs
    have hs₁ := Real.exp_le_exp.mpr hs.1
    have hs₂ : Real.exp (-s) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith [hs.1])
    rw [he'] at hs₁
    rw [he] at hs₂
    exact Real.sqrt_pos.2 (by linarith)
  · have h0 : k 0 = 5/2 := by
      have hp : 0 ≤ (25/4:ℝ) := by norm_num
      dsimp [k]
      simp only [Real.exp_zero, neg_zero]
      have heq : 2*((33/8:ℝ)*1-1)=25/4 := by norm_num
      rw [heq]
      have hsq := Real.sq_sqrt hp
      nlinarith [Real.sqrt_nonneg (25/4:ℝ)]
    have h1 : k (-L) = Real.sqrt 2/4 := by
      dsimp [k]
      rw [neg_neg,he,he']
      have heq : 2*((33/8:ℝ)*(1/2)-2)=1/8 := by norm_num
      rw [heq]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/8),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (1/8:ℝ),
        Real.sqrt_nonneg 2]
    rw [h0,h1]
    dsimp [ρ]
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    field_simp [hne]
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)]

/-- Explicit two-dimensional Euclidean dot product for the mode lattice. -/
def dot2 (x y : Fin 2 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1

/-- The integer center is shifted in the nonzero stationary direction. -/
def shiftedCenter (Ω e : Fin 2 → ℝ) (η : ℝ) : Fin 2 → ℝ :=
  fun i => e i - η*Ω i/dot2 Ω Ω

theorem dot_shiftedCenter (Ω e : Fin 2 → ℝ) (η : ℝ)
    (hΩ : dot2 Ω Ω ≠ 0) (hoc : dot2 Ω e = 0) :
    dot2 Ω (shiftedCenter Ω e η) = -η := by
  dsimp [dot2, shiftedCenter] at *
  generalize hW : Ω 0*Ω 0+Ω 1*Ω 1 = W at hΩ ⊢
  field_simp [hΩ]
  linear_combination W*hoc-η*hW

theorem shiftedCenter_square (Ω e : Fin 2 → ℝ) (η : ℝ)
    (hΩ : dot2 Ω Ω ≠ 0) (hoc : dot2 Ω e = 0) :
    dot2 (shiftedCenter Ω e η) (shiftedCenter Ω e η) =
      dot2 e e + η^2/dot2 Ω Ω := by
  dsimp [dot2, shiftedCenter] at *
  generalize hW : Ω 0*Ω 0+Ω 1*Ω 1 = W at hΩ ⊢
  field_simp [hΩ]
  linear_combination -2*η*W*hoc+η^2*hW

/-- The normalized genuine lattice center is accurate to a half integer
in each coordinate. -/
def normalizedRounded (N : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (roundedMode N v i : ℝ)/N

theorem normalizedRounded_error {N : ℝ} (hN : 0 < N) (v : Fin 2 → ℝ) (i : Fin 2) :
    |normalizedRounded N v i-v i| ≤ 1/(2*N) := by
  have hEq : normalizedRounded N v i-v i =
    ((roundedMode N v i : ℝ)-N*v i)/N := by
    dsimp [normalizedRounded]
    field_simp [hN.ne']
  rw [hEq, abs_div, abs_of_pos hN]
  exact (div_le_div_iff_of_pos_right hN).2 (roundedMode_error N v i) |>.trans_eq (by ring)

theorem normalizedRounded_dot_error {N : ℝ} (hN : 0 < N) (v w : Fin 2 → ℝ) :
    |dot2 w (normalizedRounded N v)-dot2 w v| ≤ (|w 0| + |w 1|)/(2*N) := by
  have hEq : dot2 w (normalizedRounded N v)-dot2 w v =
      (∑ i, w i*((roundedMode N v i : ℝ)-N*v i))/N := by
    simp only [dot2, normalizedRounded, Fin.sum_univ_two]
    field_simp [hN.ne']
    ring
  rw [hEq, abs_div, abs_of_pos hN]
  exact (div_le_div_iff_of_pos_right hN).2 (roundedMode_dot_error N v w) |>.trans_eq (by ring)

/-- Quantitative cancellation of the fast stationary frequency for true
rounded lattice modes, uniformly for any radial frequency E and any drift
vector b. -/
theorem rounded_phase_error {N : ℝ} (hN : 0 < N)
    (Ω e b : Fin 2 → ℝ) (η E : ℝ) (hΩ : dot2 Ω Ω ≠ 0) (hoc : dot2 Ω e = 0) :
    let w : Fin 2 → ℝ := fun i => E*Ω i+b i
    |dot2 w (normalizedRounded N (shiftedCenter Ω e η)) -
      (dot2 b e - η*(E+dot2 b Ω/dot2 Ω Ω))|
      ≤ (|w 0| + |w 1|)/(2*N) := by
  intro w
  have hEq : dot2 w (shiftedCenter Ω e η) =
      dot2 b e - η*(E+dot2 b Ω/dot2 Ω Ω) := by
    dsimp [dot2,shiftedCenter,w] at *
    generalize hW : Ω 0*Ω 0+Ω 1*Ω 1 = W at hΩ ⊢
    field_simp [hΩ]
    linear_combination E*W*hoc-E*η*hW
  rw [← hEq]
  exact normalizedRounded_dot_error hN _ _

/-- The actual normalized quadratic symbol is close to its shifted center.
This bound is uniform in the direction and uses the genuine lattice
rounding, including critical small transverse scales. -/
theorem normalizedRounded_quadratic_error {N : ℝ} (hN : 0 < N) (v : Fin 2 → ℝ) :
    |dot2 (normalizedRounded N v) (normalizedRounded N v)-dot2 v v|
      ≤ (2*|v 0|+2*|v 1|+2*(1/(2*N)))/(2*N) := by
  have hp : 0 ≤ 1/(2*N) := by positivity
  have hterm (i : Fin 2) :
      |(normalizedRounded N v i)^2-(v i)^2| ≤
        (1/(2*N))*(2*|v i|+1/(2*N)) := by
    rw [show (normalizedRounded N v i)^2-(v i)^2 =
      (normalizedRounded N v i-v i)*(normalizedRounded N v i+v i) by ring,abs_mul]
    apply mul_le_mul (normalizedRounded_error hN v i) _ (abs_nonneg _) hp
    have h := abs_add_le (normalizedRounded N v i-v i) (2*v i)
    rw [show normalizedRounded N v i-v i+2*v i = normalizedRounded N v i+v i by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    linarith [normalizedRounded_error hN v i]
  rw [show dot2 (normalizedRounded N v) (normalizedRounded N v)-dot2 v v =
      ((normalizedRounded N v 0)^2-(v 0)^2)+((normalizedRounded N v 1)^2-(v 1)^2) by
        simp [dot2]; ring]
  exact (abs_add_le _ _).trans ((add_le_add (hterm 0) (hterm 1)).trans_eq (by ring))

/-- Algebraic separation of the critical normalized squared decay gap.
The first order perturbation is A and the error terms contain one extra
power of r or a rounding error; no cancellation of the leading positive
quantity has been assumed. -/
theorem critical_gap_expansion {r A E F : ℝ} (hr : r ≠ 0) :
    ((1+F)-(1-r*A+E)^2)/r =
      2*A-r*A^2+(F-2*(1-r*A)*E-E^2)/r := by
  field_simp [hr]
  ring

/-- Uniform convergence of a genuine squared gap on a domain where the
limiting square root has a strictly positive lower bound. -/
theorem positive_sqrt_uniform_limit {J : Set ℝ} {R : ℝ → ℝ} {Rₙ : ℕ → ℝ → ℝ}
    {c : ℝ} (hc : 0 < c) (hR : ∀ s ∈ J, c ≤ Real.sqrt (R s))
    (hlim : TendstoUniformlyOn Rₙ R atTop J) :
    (∀ᶠ n in atTop, ∀ s ∈ J, 0 < Rₙ n s) ∧
    TendstoUniformlyOn (fun n s => Real.sqrt (Rₙ n s)) (fun s => Real.sqrt (R s)) atTop J := by
  have hRpos (s : ℝ) (hs : s ∈ J) : 0 < R s :=
    Real.sqrt_pos.mp (hc.trans_le (hR s hs))
  have hRsq (s : ℝ) (hs : s ∈ J) : c^2 ≤ R s := by
    have h := pow_le_pow_left₀ hc.le (hR s hs) 2
    rwa [Real.sq_sqrt (hRpos s hs).le] at h
  have he := Metric.tendstoUniformlyOn_iff.mp hlim (c^2/2) (by positivity)
  have he' : ∀ᶠ n in atTop, ∀ s ∈ J, 0 < Rₙ n s := he.mono fun n hn s hs => by
    have h := hn s hs
    rw [Real.dist_eq] at h
    have h' := (abs_lt.mp h).2
    nlinarith [hRsq s hs]
  refine ⟨he', Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have heps := Metric.tendstoUniformlyOn_iff.mp hlim (ε*c) (mul_pos hε hc)
  filter_upwards [he', heps] with n hn hn'
  intro s hs
  have h_err := hn' s hs
  rw [Real.dist_eq] at h_err ⊢
  have hq : Real.sqrt (R s)^2 = R s := Real.sq_sqrt (hRpos s hs).le
  have hq' : Real.sqrt (Rₙ n s)^2 = Rₙ n s := Real.sq_sqrt (hn s hs).le
  have hc' : c ≤ Real.sqrt (R s)+Real.sqrt (Rₙ n s) :=
    (hR s hs).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have heq : |Real.sqrt (R s)-Real.sqrt (Rₙ n s)| *
      (Real.sqrt (R s)+Real.sqrt (Rₙ n s)) = |R s-Rₙ n s| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (R s)+Real.sqrt (Rₙ n s) by positivity),
      ← abs_mul]
    congr 1
    linear_combination hq-hq'
  have hmul : |Real.sqrt (R s)-Real.sqrt (Rₙ n s)| * c ≤ |R s-Rₙ n s| :=
    (mul_le_mul_of_nonneg_left hc' (abs_nonneg _)).trans_eq heq
  exact (mul_lt_mul_iff_of_pos_right hc).mp (hmul.trans_lt h_err)

/-- A uniform normalized limiting gap implies actual positive mode gaps
on all late slabs and a strict decay-rate reversal on every overlap.
The scale recurrence is exact; neither an irrationality assumption nor a
fixed low-frequency truncation is used. -/
theorem actual_mode_gap_of_uniform_limit {L h c ρ : ℝ} {k : ℝ → ℝ}
    {K : ℕ → ℝ → ℝ} {S : ℕ → ℝ}
    (hL : 0 < L) (_hh : 0 < h) (hc : 0 < c) (hρ : 0 < ρ)
    (hS : ∀ n, 0 < S n) (hSrec : ∀ n, S (n+1) = ρ*S n)
    (hprofile : ∀ s ∈ Icc (-L-h) h, c ≤ k s)
    (hrev : ∀ s ∈ Icc (-h) h, c ≤ k s-ρ*k (s-L))
    (hlim : TendstoUniformlyOn (fun n s => K n s/S n) k atTop (Icc (-L-h) h)) :
    ∀ᶠ n in atTop,
      (∀ s ∈ Icc (-L-h) h, (c/2)*S n ≤ K n s) ∧
      (∀ s ∈ Icc (-h) h, (c/2)*S n ≤ K n s-K (n+1) (s-L)) := by
  let ε : ℝ := c/(2*(1+ρ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεc : ε*(1+ρ) = c/2 := by dsimp [ε]; field_simp [show 1+ρ ≠ 0 by positivity]
  have hεhalf : ε ≤ c/2 := by nlinarith [mul_nonneg hε.le hρ.le]
  have he := Metric.tendstoUniformlyOn_iff.mp hlim ε hε
  have hsucc : ∀ᶠ n in atTop, ∀ s ∈ Icc (-L-h) h, dist (k s) (K (n+1) s/S (n+1)) < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    exact eventually_atTop.2 ⟨N,fun n hn => hN (n+1) (by omega)⟩
  filter_upwards [he,hsucc] with n hn hns
  have hposS := hS n
  have hposS' := hS (n+1)
  have hlow (s : ℝ) (hs : s ∈ Icc (-L-h) h) : k s-ε ≤ K n s/S n := by
    have h' := hn s hs
    rw [Real.dist_eq] at h'
    linarith [(abs_lt.mp h').2]
  constructor
  · intro s hs
    apply (le_div_iff₀ hposS).mp
    linarith [hlow s hs,hprofile s hs]
  · intro s hs
    have hJ : s ∈ Icc (-L-h) h := ⟨by linarith [hs.1],hs.2⟩
    have hJ' : s-L ∈ Icc (-L-h) h := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hu := hns (s-L) hJ'
    rw [Real.dist_eq] at hu
    have hUpper : K (n+1) (s-L)/S (n+1) ≤ k (s-L)+ε := by
      linarith [(abs_lt.mp hu).1]
    have h₁ := (le_div_iff₀ hposS).mp (hlow s hJ)
    have h₂ := (div_le_iff₀ hposS').mp hUpper
    rw [hSrec n] at h₂
    have h3 : c/2 ≤ (k s-ε)-ρ*(k (s-L)+ε) := by nlinarith [hrev s hs]
    have h4 := mul_le_mul_of_nonneg_right h3 hposS.le
    nlinarith


/-- Explicit uniform error estimate for the critical first-order squared gap. -/
theorem critical_gap_error_bound {r A E F X Y Z : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hX : 0 ≤ X) (_hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hA : |A| ≤ X) (hE : |E| ≤ Y*r^2) (hF : |F| ≤ Z*r^3) :
    |((1+F)-(1-r*A+E)^2)/r-2*A| ≤
      (X^2+Z+2*(1+X)*Y+Y^2)*r := by
  have hA2 : A^2 ≤ X^2 := by
    rw [← sq_abs A]
    exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hE2 : E^2 ≤ (Y*r^2)^2 := by
    rw [← sq_abs E]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hXr : |1-r*A| ≤ 1+X := by
    have h := norm_sub_le (1:ℝ) (r*A)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
      abs_mul, abs_of_pos hr] at h
    exact h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hA hr.le).trans
      (mul_le_of_le_one_left hX hr1)))
  have hterm : |F-2*(1-r*A)*E-E^2| ≤ |F|+2*|1-r*A| *|E|+E^2 := by
    calc
      |F-2*(1-r*A)*E-E^2| ≤ |F-2*(1-r*A)*E| + |E^2| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (F-2*(1-r*A)*E) (E^2)
      _ ≤ |F| + |2*(1-r*A)*E| + |E^2| := by
        exact add_le_add (by simpa only [Real.norm_eq_abs] using norm_sub_le F (2*(1-r*A)*E)) le_rfl
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
        abs_of_nonneg (sq_nonneg E)]
  rw [critical_gap_expansion hr.ne',
    show 2*A-r*A^2+(F-2*(1-r*A)*E-E^2)/r-2*A =
      -(r*A^2)+(F-2*(1-r*A)*E-E^2)/r by ring]
  calc
    |-(r*A^2)+(F-2*(1-r*A)*E-E^2)/r|
      ≤ |-(r*A^2)| + |(F-2*(1-r*A)*E-E^2)/r| := abs_add_le _ _
    _ ≤ r*X^2+(Z*r^3+2*(1+X)*(Y*r^2)+(Y*r^2)^2)/r := by
      rw [abs_neg,abs_mul,abs_of_pos hr,abs_of_nonneg (sq_nonneg A),abs_div,abs_of_pos hr]
      apply add_le_add (mul_le_mul_of_nonneg_left hA2 hr.le)
      apply (div_le_div_iff_of_pos_right hr).2
      apply hterm.trans
      exact add_le_add (add_le_add hF (by gcongr)) hE2
    _ = X^2*r+Z*r^2+2*(1+X)*Y*r+Y^2*r^3 := by field_simp [hr.ne']; ring
    _ ≤ (X^2+Z+2*(1+X)*Y+Y^2)*r := by
      have hp2 : r^2 ≤ r := by nlinarith
      have hp3 : r^3 ≤ r := by
        calc
          r^3 = r*r^2 := by ring
          _ ≤ r := mul_le_of_le_one_right hr.le (by nlinarith)
      have h₂ := mul_le_mul_of_nonneg_left hp2 hZ
      have h₃ := mul_le_mul_of_nonneg_left hp3 (sq_nonneg Y)
      linarith

private theorem dot2_smul_left (r : ℝ) (v w : Fin 2 → ℝ) :
    dot2 (fun i => r*v i) w = r*dot2 v w := by simp only [dot2]; ring

private theorem dot2_comm (v w : Fin 2 → ℝ) :
    dot2 v w = dot2 w v := by simp only [dot2]; ring

/-- The critical mode's frequency and quadratic symbol after normalization
by N = r⁻³. The angular b-vector is (1+r exp(-s))e/|e|² and
the stationary part is exp(s)Ω/r, so the underlying smooth horizon
model has twist ratio exactly one. -/
def critNormalizedDrift (Ω e : Fin 2 → ℝ) (r s : ℝ) : ℝ :=
  dot2 (fun i => Real.exp s/r*Ω i + ((1+r*Real.exp (-s))/dot2 e e)*e i)
    (normalizedRounded (1/r^3) (shiftedCenter Ω e ((33/8:ℝ)*r^2)))

def critNormalizedQuad (Ω e : Fin 2 → ℝ) (r : ℝ) : ℝ :=
  let v := normalizedRounded (1/r^3) (shiftedCenter Ω e ((33/8:ℝ)*r^2))
  dot2 v v/dot2 e e

/-- Quantitative control of the critical mode profile on any fixed bounded
offset interval. The genuine rounded mode leaves an O(r) error in the
rescaled squared gap. -/
theorem critical_mode_gap_quantitative
    (Ω e : Fin 2 → ℝ) (l u : ℝ)
    (ho : 0 < dot2 Ω Ω) (he : 0 < dot2 e e) (hoc : dot2 Ω e = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc l u,
      |(critNormalizedQuad Ω e r-(critNormalizedDrift Ω e r s)^2)/r -
        2*((33/8:ℝ)*Real.exp s-Real.exp (-s))| ≤ B*r := by
  let O := |Ω 0| + |Ω 1|
  let P := |e 0| + |e 1|
  let C : ℝ := 33/8
  let V := P+C*O/dot2 Ω Ω
  let X := C*Real.exp u+Real.exp (-l)
  let Y := (Real.exp u*O+(1+Real.exp (-l))*P/dot2 e e)/2
  let Z := (V+1/2+C^2/dot2 Ω Ω)/dot2 e e
  have hC : 0 < C := by norm_num [C]
  have hO : 0 ≤ O := by positivity
  have hP : 0 ≤ P := by positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨X^2+Z+2*(1+X)*Y+Y^2,by positivity,?_⟩
  intro r hr s hs
  have hrp := hr.1
  have hr1 := hr.2
  let N := 1/r^3
  let η := C*r^2
  let A := C*Real.exp s-Real.exp (-s)
  let E := critNormalizedDrift Ω e r s-(1-r*A)
  let F := critNormalizedQuad Ω e r-1
  have hN : 0 < N := by dsimp [N]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hr2 : r^2 ≤ 1 := pow_le_one₀ hrp.le hr1
  have hr3 : r^3 ≤ 1 := pow_le_one₀ hrp.le hr1
  have hr32 : r^3 ≤ r^2 := by
    rw [show r^3=r*r^2 by ring]
    exact mul_le_of_le_one_left (by positivity) hr1
  have hr43 : r^4 ≤ r^3 := by
    rw [show r^4=r*r^3 by ring]
    exact mul_le_of_le_one_left (by positivity) hr1
  have hNinv : 1/(2*N) = r^3/2 := by dsimp [N]; field_simp [hrp.ne']
  have hηC : η ≤ C := mul_le_of_le_one_right hC.le hr2
  have hes := Real.exp_le_exp.mpr hs.2
  have hens : Real.exp (-s) ≤ Real.exp (-l) :=
    Real.exp_le_exp.mpr (by linarith [hs.1])
  have hA : |A| ≤ X := by
    dsimp [A,X]
    have h := norm_sub_le (C*Real.exp s) (Real.exp (-s))
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos hC (Real.exp_pos _))] at h
    exact h.trans (by gcongr)
  have hE : |E| ≤ Y*r^2 := by
    let b : Fin 2 → ℝ := fun i => ((1+r*Real.exp (-s))/dot2 e e)*e i
    let w : Fin 2 → ℝ := fun i => Real.exp s/r*Ω i+b i
    have hb₁ : dot2 b e = 1+r*Real.exp (-s) := by
      change dot2 (fun i => ((1+r*Real.exp (-s))/dot2 e e)*e i) e = _
      rw [dot2_smul_left,div_mul_cancel₀ _ he.ne']
    have hb₂ : dot2 b Ω = 0 := by
      change dot2 (fun i => ((1+r*Real.exp (-s))/dot2 e e)*e i) Ω = _
      rw [dot2_smul_left,dot2_comm e Ω,hoc,mul_zero]
    have hq := rounded_phase_error hN Ω e b η (Real.exp s/r) ho.ne' hoc
    dsimp only at hq
    change |critNormalizedDrift Ω e r s -
      (dot2 b e - η*(Real.exp s/r + dot2 b Ω/dot2 Ω Ω))| ≤ (|w 0| + |w 1|)/(2*N) at hq
    rw [hb₁,hb₂,zero_div,add_zero] at hq
    have hcenter : 1+r*Real.exp (-s)-η*(Real.exp s/r) = 1-r*A := by
      dsimp [η,A]; field_simp [hrp.ne']; ring
    rw [hcenter] at hq
    have hwb (i : Fin 2) :
      |w i| ≤ (Real.exp u/r)*|Ω i|+((1+Real.exp (-l))/dot2 e e)*|e i| := by
      dsimp [w,b]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.exp s/r),
        abs_of_nonneg (by positivity : 0 ≤ (1+r*Real.exp (-s))/dot2 e e)]
      gcongr
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hr1).trans hens
    have hsum : |w 0| + |w 1| ≤ Real.exp u/r*O+((1+Real.exp (-l))/dot2 e e)*P := by
      dsimp [O,P]; linarith [hwb 0,hwb 1]
    change |E| ≤ Y*r^2
    calc
      |E| ≤ (|w 0| + |w 1|)/(2*N) := hq
      _ ≤ (Real.exp u/r*O+((1+Real.exp (-l))/dot2 e e)*P)/(2*N) :=
        (div_le_div_iff_of_pos_right (by positivity)).2 hsum
      _ = (Real.exp u*O*r^2+((1+Real.exp (-l))/dot2 e e)*P*r^3)/2 := by
        dsimp [N]; field_simp [hrp.ne']
      _ ≤ Y*r^2 := by
        have hh := mul_le_mul_of_nonneg_left hr32
          (show 0 ≤ ((1+Real.exp (-l))/dot2 e e)*P by positivity)
        calc
          _ ≤ (Real.exp u*O*r^2+((1+Real.exp (-l))/dot2 e e)*P*r^2)/2 := by linarith
          _ = Y*r^2 := by dsimp [Y]; ring
  have hF : |F| ≤ Z*r^3 := by
    let v := shiftedCenter Ω e η
    let w := normalizedRounded N v
    have hvb (i : Fin 2) : |v i| ≤ |e i|+(C/dot2 Ω Ω)*|Ω i| := by
      dsimp [v,shiftedCenter]
      have h := norm_sub_le (e i) (η*Ω i/dot2 Ω Ω)
      rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_mul,
        abs_of_nonneg hη,abs_of_pos ho] at h
      exact h.trans (by
        have hh := mul_le_mul_of_nonneg_right hηC (abs_nonneg (Ω i))
        have hh' := (div_le_div_iff_of_pos_right ho).2 hh
        linarith [show C*|Ω i|/dot2 Ω Ω=(C/dot2 Ω Ω)*|Ω i| by ring])
    have hVsum : |v 0| + |v 1| ≤ V := by
      calc
        _ ≤ (|e 0|+(C/dot2 Ω Ω)*|Ω 0|)+(|e 1|+(C/dot2 Ω Ω)*|Ω 1|) :=
          add_le_add (hvb 0) (hvb 1)
        _ = V := by dsimp [V,P,O]; ring
    have hw := normalizedRounded_quadratic_error hN v
    change |dot2 w w-dot2 v v| ≤ (2*|v 0|+2*|v 1|+2*(1/(2*N)))/(2*N) at hw
    have hwb : |dot2 w w-dot2 v v| ≤ (V+1/2)*r^3 := by
      rw [div_eq_mul_one_div,hNinv] at hw
      have hterm : 2*|v 0|+2*|v 1|+2*(r^3/2) ≤ 2*V+1 := by linarith
      exact hw.trans ((mul_le_mul_of_nonneg_right hterm (by positivity)).trans_eq (by ring))
    have hvq := shiftedCenter_square Ω e η ho.ne' hoc
    change dot2 v v = dot2 e e + η^2/dot2 Ω Ω at hvq
    have hηr : η^2 ≤ C^2*r^3 := by
      rw [show η^2=C^2*r^4 by dsimp [η]; ring]
      exact mul_le_mul_of_nonneg_left hr43 (sq_nonneg C)
    have hFeq : F=(dot2 w w-dot2 v v+η^2/dot2 Ω Ω)/dot2 e e := by
      change dot2 w w/dot2 e e-1 = _
      rw [hvq]
      field_simp [he.ne']
      ring
    rw [hFeq,abs_div,abs_of_pos he]
    have hden : Z*r^3 = ((V+1/2+C^2/dot2 Ω Ω)*r^3)/dot2 e e := by dsimp [Z]; ring
    rw [hden]
    refine (div_le_div_iff_of_pos_right he).mpr ?_
    calc
      |dot2 w w-dot2 v v+η^2/dot2 Ω Ω| ≤ |dot2 w w-dot2 v v| + |η^2/dot2 Ω Ω| :=
        abs_add_le _ _
      _ ≤ (V+1/2)*r^3+C^2*r^3/dot2 Ω Ω := by
        rw [abs_of_nonneg (by positivity : 0≤η^2/dot2 Ω Ω)]
        exact add_le_add hwb ((div_le_div_iff_of_pos_right ho).2 hηr)
      _ = (V+1/2+C^2/dot2 Ω Ω)*r^3 := by ring
  have hb := critical_gap_error_bound hrp hr1 hX hY hZ hA hE hF
  convert hb using 2; dsimp [E,F,A,C]; ring


/-- The explicit critical radial scale and its (large) gap scale. -/
def criticalRadialScale (n : ℕ) : ℝ := (1/2:ℝ)^n

def criticalGapScale (n : ℕ) : ℝ :=
  Real.sqrt (criticalRadialScale n)/(criticalRadialScale n)^3

def criticalRadicand (Ω e : Fin 2 → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  let r := criticalRadialScale n
  (critNormalizedQuad Ω e r-(critNormalizedDrift Ω e r s)^2)/r

theorem criticalRadialScale_mem (n : ℕ) : criticalRadialScale n ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold criticalRadialScale; positivity,
    pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem criticalGapScale_pos (n : ℕ) : 0 < criticalGapScale n := by
  unfold criticalGapScale
  exact div_pos (Real.sqrt_pos.2 (criticalRadialScale_mem n).1)
    (pow_pos (criticalRadialScale_mem n).1 3)

theorem criticalGapScale_succ (n : ℕ) :
    criticalGapScale (n+1) = (8/Real.sqrt 2)*criticalGapScale n := by
  have h : criticalRadialScale (n+1) = criticalRadialScale n/2 := by
    simp [criticalRadialScale,pow_succ,div_eq_mul_inv]
  unfold criticalGapScale
  rw [h,Real.sqrt_div (criticalRadialScale_mem n).1.le]
  field_simp [(criticalRadialScale_mem n).1.ne',Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ)<2)]
  ring

theorem criticalRadicand_uniform (Ω e : Fin 2 → ℝ) (l u : ℝ)
    (ho : 0 < dot2 Ω Ω) (he : 0 < dot2 e e) (hoc : dot2 Ω e = 0) :
    TendstoUniformlyOn (criticalRadicand Ω e)
      (fun s => 2*((33/8:ℝ)*Real.exp s-Real.exp (-s))) atTop (Icc l u) := by
  obtain ⟨B,hB,hbound⟩ := critical_mode_gap_quantitative Ω e l u ho he hoc
  have hlim : Tendsto (fun n : ℕ => B*criticalRadialScale n) atTop (𝓝 0) := by
    simpa [criticalRadialScale] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1/2:ℝ)<1)).const_mul B
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have heps := hlim.eventually_lt_const hε
  filter_upwards [heps] with n hn
  intro s hs
  rw [Real.dist_eq,abs_sub_comm]
  exact (hbound _ (criticalRadialScale_mem n) s hs).trans_lt hn

/-- Eventual true critical gaps and reversal, with all lattice frequencies
rounded and all estimates on the entire moving mode interval. -/
theorem critical_gap_eventually (Ω e : Fin 2 → ℝ)
    (ho : 0 < dot2 Ω Ω) (he : 0 < dot2 e e) (hoc : dot2 Ω e = 0) :
    let L := Real.log 2
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      ∀ᶠ n in atTop,
        (∀ s ∈ Icc (-L-h) h, 0 < criticalRadicand Ω e n s ∧
          (c/2)*criticalGapScale n ≤
            criticalGapScale n*Real.sqrt (criticalRadicand Ω e n s)) ∧
        (∀ s ∈ Icc (-h) h, (c/2)*criticalGapScale n ≤
          criticalGapScale n*Real.sqrt (criticalRadicand Ω e n s)-
          criticalGapScale (n+1)*Real.sqrt (criticalRadicand Ω e (n+1) (s-L))) := by
  intro L
  obtain ⟨h,c,hh,hhL,hc,hgap,hrev⟩ := critical_profile_gap
  obtain ⟨hpos,huniform⟩ := positive_sqrt_uniform_limit hc hgap
    (criticalRadicand_uniform Ω e (-L-h) h ho he hoc)
  let K : ℕ → ℝ → ℝ := fun n s =>
    criticalGapScale n*Real.sqrt (criticalRadicand Ω e n s)
  have hlim : TendstoUniformlyOn (fun n s => K n s/criticalGapScale n)
      (fun s => Real.sqrt (2*((33/8:ℝ)*Real.exp s-Real.exp (-s)))) atTop (Icc (-L-h) h) := by
    simp only [K]
    simp_rw [mul_comm (criticalGapScale _) (Real.sqrt _),
      mul_div_cancel_right₀ _ (criticalGapScale_pos _).ne']
    exact huniform
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hρ : 0 < 8/Real.sqrt 2 := by positivity
  have hActual := actual_mode_gap_of_uniform_limit hL hh hc hρ criticalGapScale_pos
    criticalGapScale_succ hgap hrev hlim
  refine ⟨h,c,hh,hhL,hc,?_⟩
  filter_upwards [hpos,hActual] with n hn hn'
  exact ⟨fun s hs => ⟨hn s hs,hn'.1 s hs⟩,hn'.2⟩


/-- The stationary angular vector and its exact perpendicular in the genuine
two-generator integer lattice coordinates. -/
def omegaPair (Ω₁ Ω₂ : ℝ) : Fin 2 → ℝ := ![Ω₁,Ω₂]

def perpendicularPair (Ω₁ Ω₂ : ℝ) : Fin 2 → ℝ := ![-Ω₂,Ω₁]

private theorem omega_sq_pos {Ω₁ Ω₂ : ℝ} (h : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    0 < Ω₁^2+Ω₂^2 := by
  rcases h with h|h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg Ω₂]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg Ω₁]

private theorem omegaPair_pos {Ω₁ Ω₂ : ℝ} (h : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    0 < dot2 (omegaPair Ω₁ Ω₂) (omegaPair Ω₁ Ω₂) := by
  simpa [dot2,omegaPair,pow_two] using omega_sq_pos h

private theorem perpendicularPair_pos {Ω₁ Ω₂ : ℝ} (h : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    0 < dot2 (perpendicularPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) := by
  have hp := omega_sq_pos h
  simp [dot2,perpendicularPair]
  nlinarith

private theorem pair_orthogonal (Ω₁ Ω₂ : ℝ) :
    dot2 (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)=0 := by
  simp [dot2,omegaPair,perpendicularPair]; ring

/-- Actual critical member of the frozen scalar model class, for every
nonzero stationary angular pair. The lower-order coefficient is chosen to
cancel the cylinder first-order radial drift. -/
def criticalModel3 (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    DegenerateHorizonModelOpData where
  r₀ := 1
  Ω₁ := Ω₁
  Ω₂ := Ω₂
  a := fun _ => 1
  c₀ := fun _ => 1
  b₁ := fun r => ((1+r)/(Ω₁^2+Ω₂^2))*(-Ω₂)
  b₂ := fun r => ((1+r)/(Ω₁^2+Ω₂^2))*Ω₁
  γInv := fun _ => Matrix.diagonal (fun _ => 1/(Ω₁^2+Ω₂^2))
  hr₀ := by norm_num
  nonzero_Ω := hΩ
  smooth_a := contDiffOn_const
  smooth_c₀ := contDiffOn_const
  smooth_b₁ := (((contDiff_const.add contDiff_id).div_const _).mul contDiff_const).contDiffOn
  smooth_b₂ := (((contDiff_const.add contDiff_id).div_const _).mul contDiff_const).contDiffOn
  smooth_γInv := fun _ _ => contDiffOn_const
  a_pos := by norm_num
  γInv_symm := fun _ _ => Matrix.isSymm_diagonal _
  γInv_pos := by
    intro v hv
    norm_num [Fin.sum_univ_two]
    have hp := omega_sq_pos hv
    have hΩp := omega_sq_pos hΩ
    have h := div_pos hp hΩp
    convert h using 1
    ring

theorem criticalModel3_twist (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    (criticalModel3 Ω₁ Ω₂ hΩ).twistRatioSq=1 := by
  have h := omega_sq_pos hΩ
  unfold DegenerateHorizonModelOpData.twistRatioSq
  norm_num [criticalModel3]
  have h₂ : (Ω₁^2+Ω₂^2)⁻¹*Ω₂^2+(Ω₁^2+Ω₂^2)⁻¹*Ω₁^2=1 := by
    field_simp [h.ne']
    ring
  have h₁ : (Ω₁^2+Ω₂^2)⁻¹*Ω₂*Ω₂+(Ω₁^2+Ω₂^2)⁻¹*Ω₁*Ω₁ = 1 := by
    convert h₂ using 1
    ring
  rw [h₁,h₂]
  norm_num

def criticalTime (n : ℕ) : ℝ := -Real.log (criticalRadialScale n)

def criticalFrequency (n : ℕ) : ℝ := 1/(criticalRadialScale n)^3

def criticalMode (Ω₁ Ω₂ : ℝ) (n : ℕ) : Fin 2 → ℤ :=
  roundedMode (criticalFrequency n)
    (shiftedCenter (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)
      ((33/8:ℝ)*(criticalRadialScale n)^2))

theorem criticalTime_succ (n : ℕ) :
    criticalTime (n+1)=criticalTime n+Real.log 2 := by
  have h : criticalRadialScale (n+1)=criticalRadialScale n/2 := by
    simp [criticalRadialScale,pow_succ,div_eq_mul_inv]
  unfold criticalTime
  rw [h,Real.log_div (criticalRadialScale_mem n).1.ne' (by norm_num)]
  ring

private theorem criticalTime_exp (n : ℕ) (s : ℝ) :
    Real.exp (criticalTime n+s)=Real.exp s/criticalRadialScale n := by
  rw [Real.exp_add,criticalTime,Real.exp_neg,Real.exp_log (criticalRadialScale_mem n).1]
  ring

private theorem criticalTime_exp_neg (n : ℕ) (s : ℝ) :
    Real.exp (-(criticalTime n+s))=criticalRadialScale n*Real.exp (-s) := by
  rw [neg_add,Real.exp_add,criticalTime,neg_neg,Real.exp_log (criticalRadialScale_mem n).1]

theorem criticalModel3_normalized_drift (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0)
    (n : ℕ) (s : ℝ) :
    (criticalModel3 Ω₁ Ω₂ hΩ).cylDrift (criticalMode Ω₁ Ω₂ n 0) (criticalMode Ω₁ Ω₂ n 1)
        (criticalTime n+s)/criticalFrequency n =
      critNormalizedDrift (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)
        (criticalRadialScale n) s := by
  have hDen : dot2 (perpendicularPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)=Ω₁^2+Ω₂^2 := by
    simp [dot2,perpendicularPair]; ring
  unfold DegenerateHorizonModelOpData.cylDrift critNormalizedDrift
  rw [criticalTime_exp,criticalTime_exp_neg,hDen]
  simp [criticalModel3,dot2,normalizedRounded,omegaPair,perpendicularPair,
    criticalMode,criticalFrequency]
  ring

theorem criticalModel3_normalized_quad (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0)
    (n : ℕ) (s : ℝ) :
    (criticalModel3 Ω₁ Ω₂ hΩ).cylQuad (criticalMode Ω₁ Ω₂ n 0) (criticalMode Ω₁ Ω₂ n 1)
        (criticalTime n+s)/(criticalFrequency n)^2 =
      critNormalizedQuad (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)
        (criticalRadialScale n) := by
  have hDen : dot2 (perpendicularPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)=Ω₁^2+Ω₂^2 := by
    simp [dot2,perpendicularPair]; ring
  unfold DegenerateHorizonModelOpData.cylQuad critNormalizedQuad
  rw [hDen]
  norm_num [criticalModel3,dot2,normalizedRounded,omegaPair,perpendicularPair,
    criticalMode,criticalFrequency,Fin.sum_univ_two]
  ring

/-- The exact positive-imaginary-frequency gap for a native cylindrical mode. -/
def nativeGap (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ) (t : ℝ) : ℝ :=
  Real.sqrt (M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2)

theorem criticalMode_native_radicand (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0)
    (n : ℕ) (s : ℝ) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    let m := criticalMode Ω₁ Ω₂ n
    let t := criticalTime n+s
    M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2 =
      (criticalFrequency n)^2*criticalRadialScale n*
        criticalRadicand (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) n s := by
  intro M m t
  have hn : 0 < criticalFrequency n := by
    unfold criticalFrequency
    positivity [criticalRadialScale_mem n |>.1]
  have hD := (div_eq_iff hn.ne').mp (criticalModel3_normalized_drift Ω₁ Ω₂ hΩ n s)
  have hQ := (div_eq_iff (pow_ne_zero 2 hn.ne')).mp (criticalModel3_normalized_quad Ω₁ Ω₂ hΩ n s)
  change M.cylDrift (m 0) (m 1) t = _ at hD
  change M.cylQuad (m 0) (m 1) t = _ at hQ
  rw [hD,hQ]
  unfold criticalRadicand
  field_simp [(criticalRadialScale_mem n).1.ne']

theorem criticalMode_native_gap (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0)
    (n : ℕ) (s : ℝ) :
    nativeGap (criticalModel3 Ω₁ Ω₂ hΩ) (criticalMode Ω₁ Ω₂ n) (criticalTime n+s) =
      criticalGapScale n*
        Real.sqrt (criticalRadicand (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) n s) := by
  have hr := (criticalRadialScale_mem n).1
  have hf : 0 ≤ criticalFrequency n := by unfold criticalFrequency; positivity
  rw [nativeGap,criticalMode_native_radicand,Real.sqrt_mul (by positivity : 0 ≤
    criticalFrequency n ^ 2*criticalRadialScale n),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hf]
  unfold criticalGapScale criticalFrequency
  ring

/-- Every nonzero stationary two-vector has a genuine critical scalar model
whose rounded integer modes exhibit positive real gap and strict rate reversal
on the entire moving intervals (not merely in the continuous-frequency limit). -/
theorem criticalModel_native_gap_eventually (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    let L := Real.log 2
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      ∀ᶠ n in atTop,
        (∀ s ∈ Icc (-L-h) h, (c/2)*criticalGapScale n ≤
          nativeGap M (criticalMode Ω₁ Ω₂ n) (criticalTime n+s)) ∧
        (∀ s ∈ Icc (-h) h, (c/2)*criticalGapScale n ≤
          nativeGap M (criticalMode Ω₁ Ω₂ n) (criticalTime n+s)-
          nativeGap M (criticalMode Ω₁ Ω₂ (n+1)) (criticalTime n+s)) := by
  intro L M
  have hp := omega_sq_pos hΩ
  have hO : 0 < dot2 (omegaPair Ω₁ Ω₂) (omegaPair Ω₁ Ω₂) := by
    simpa [dot2,omegaPair,pow_two] using hp
  have he : 0 < dot2 (perpendicularPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) := by
    simp [dot2,perpendicularPair]
    nlinarith
  obtain ⟨h,c,hh,hhL,hc,hgap⟩ := critical_gap_eventually
    (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) hO he (pair_orthogonal Ω₁ Ω₂)
  refine ⟨h,c,hh,hhL,hc,?_⟩
  filter_upwards [hgap] with n hn
  constructor
  · intro s hs
    rw [show M=criticalModel3 Ω₁ Ω₂ hΩ from rfl,criticalMode_native_gap]
    exact (hn.1 s hs).2
  · intro s hs
    have heq : criticalTime n+s=criticalTime (n+1)+(s-L) := by
      rw [criticalTime_succ]
      dsimp [L]
      ring
    rw [show M=criticalModel3 Ω₁ Ω₂ hΩ from rfl,criticalMode_native_gap,heq,
      criticalMode_native_gap]
    exact hn.2 s hs


/-- A uniform limit which is bounded on the domain gives a common eventual
bound for the approximating family. -/
private theorem uniform_eventually_bound {J : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {B : ℝ} (hlim : TendstoUniformlyOn F f atTop J)
    (hB : ∀ s ∈ J, |f s| ≤ B) :
    ∀ᶠ n in atTop, ∀ s ∈ J, |F n s| ≤ B+1 := by
  have h := Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one
  filter_upwards [h] with n hn
  intro s hs
  have he := hn s hs
  rw [Real.dist_eq,abs_sub_comm] at he
  calc
    |F n s| = |(F n s-f s)+f s| := by congr 1; ring
    _ ≤ |F n s-f s| + |f s| := abs_add_le _ _
    _ ≤ B+1 := by linarith [hB s hs]

/-- Multiplication for real uniform convergence on a domain with bounded
limits. It handles the non-group multiplication without assuming any lower
bound or nonzero frequency. -/
private theorem uniform_mul_of_bounds {J : Set ℝ} {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ s ∈ J, |f s|≤B) (hgB : ∀ s ∈ J, |g s|≤B)
    (hf : TendstoUniformlyOn F f atTop J) (hg : TendstoUniformlyOn G g atTop J) :
    TendstoUniformlyOn (fun n s => F n s*G n s) (fun s => f s*g s) atTop J := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  let δ := ε/(4*(B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδmul : δ*(4*(B+1))=ε := by dsimp [δ]; field_simp [show B+1≠0 by positivity]
  have hfε := Metric.tendstoUniformlyOn_iff.mp hf δ hδ
  have hgε := Metric.tendstoUniformlyOn_iff.mp hg δ hδ
  filter_upwards [uniform_eventually_bound hf hfB,hfε,hgε] with n hn hfn hgn
  intro s hs
  have he := hfn s hs
  have he' := hgn s hs
  rw [Real.dist_eq,abs_sub_comm] at he he' ⊢
  rw [show F n s*G n s-f s*g s =
    F n s*(G n s-g s)+(F n s-f s)*g s by ring]
  calc
    |F n s*(G n s-g s)+(F n s-f s)*g s|
      ≤ |F n s*(G n s-g s)|+|(F n s-f s)*g s| := abs_add_le _ _
    _ ≤ (B+1)*δ+δ*B := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hn s hs) he'.le (abs_nonneg _) (by positivity))
        (mul_le_mul he.le (hgB s hs) (abs_nonneg _) hδ.le)
    _ < ε := by nlinarith

private theorem continuousOn_common_bound {J : Set ℝ} (hJ : IsCompact J) (hJ' : J.Nonempty)
    {f g : ℝ → ℝ} (hf : ContinuousOn f J) (hg : ContinuousOn g J) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s ∈ J, |f s|≤B)∧(∀ s ∈ J, |g s|≤B) := by
  obtain ⟨x,hx,hxf⟩ := hJ.exists_isMaxOn hJ' hf.abs
  obtain ⟨y,hy,hyg⟩ := hJ.exists_isMaxOn hJ' hg.abs
  exact ⟨|f x|+|g y|,by positivity,
    fun s hs => (hxf hs).trans (le_add_of_nonneg_right (abs_nonneg _)),
    fun s hs => (hyg hs).trans (le_add_of_nonneg_left (abs_nonneg _))⟩

private theorem uniform_mul_compact {J : Set ℝ} (hJ : IsCompact J) (hJ' : J.Nonempty)
    {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hfc : ContinuousOn f J) (hgc : ContinuousOn g J)
    (hf : TendstoUniformlyOn F f atTop J) (hg : TendstoUniformlyOn G g atTop J) :
    TendstoUniformlyOn (fun n s => F n s*G n s) (fun s => f s*g s) atTop J := by
  obtain ⟨B,hB,hfB,hgB⟩ := continuousOn_common_bound hJ hJ' hfc hgc
  exact uniform_mul_of_bounds hB hfB hgB hf hg

private theorem uniform_constant_seq {J : Set ℝ} {x : ℕ → ℝ} {a : ℝ}
    (h : Tendsto x atTop (𝓝 a)) :
    TendstoUniformlyOn (fun n (_ : ℝ) => x n) (fun _ => a) atTop J := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have he := Metric.tendsto_nhds.mp h ε hε
  exact he.mono fun n hn s hs => by rwa [dist_comm]

private theorem uniform_of_fixed {J : Set ℝ} (f : ℝ → ℝ) :
    TendstoUniformlyOn (fun (_ : ℕ) s => f s) f atTop J :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    Eventually.of_forall fun n s hs => by simpa using hε

private theorem uniform_contAt_const {J : Set ℝ} {q : ℕ → ℝ → ℝ} {a : ℝ} {f : ℝ → ℝ}
    (hq : TendstoUniformlyOn q (fun _ => a) atTop J) (hf : ContinuousAt f a) :
    TendstoUniformlyOn (fun n s => f (q n s)) (fun _ => f a) atTop J := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hδf⟩ := Metric.continuousAt_iff.mp hf ε hε
  have h := Metric.tendstoUniformlyOn_iff.mp hq δ hδ
  exact h.mono fun n hn s hs => by rw [dist_comm]; exact hδf (by rw [dist_comm]; exact hn s hs)


/-- Two-dimensional directional coefficients of the given smooth model. -/
def modelB (M : DegenerateHorizonModelOpData) (r : ℝ) := ![M.b₁ r,M.b₂ r]

def superRadial (L : ℝ) (n : ℕ) : ℝ := Real.exp (-L)^n

def superScale (ρ : ℝ) (n : ℕ) : ℝ := ρ^n

def superTime (L : ℝ) (n : ℕ) : ℝ := (n:ℝ)*L

def superCenter (M : DegenerateHorizonModelOpData) (L : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  shiftedCenter Ω e (dot2 (modelB M 0) e * superRadial L n)

def superMode (M : DegenerateHorizonModelOpData) (L ρ : ℝ) (n : ℕ) : Fin 2 → ℤ :=
  roundedMode (superScale ρ n) (superCenter M L n)

def superNormed (M : DegenerateHorizonModelOpData) (L ρ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  normalizedRounded (superScale ρ n) (superCenter M L n)

theorem superRadial_pos (L : ℝ) (n : ℕ) : 0 < superRadial L n := by
  unfold superRadial
  positivity

theorem superRadial_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (superRadial L) atTop (𝓝 0) := by
  unfold superRadial
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL))

private theorem superInv_scale_limit {ρ : ℝ} (hρ : 1 < ρ) :
    Tendsto (fun n => 1/superScale ρ n) atTop (𝓝 0) := by
  have hpos : 0 < ρ := by linarith
  simpa only [superScale,one_div,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le) ((inv_lt_one₀ hpos).2 hρ))

private theorem superInv_phase_limit {L ρ : ℝ} (hρ : Real.exp L < ρ) :
    Tendsto (fun n => 1/(superScale ρ n*superRadial L n)) atTop (𝓝 0) := by
  have hpos : 0 < ρ*Real.exp (-L) := mul_pos ((Real.exp_pos L).trans hρ) (Real.exp_pos _)
  have hgt : 1 < ρ*Real.exp (-L) := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (one_lt_div (Real.exp_pos L)).2 hρ
  simpa only [superScale,superRadial,← mul_pow,one_div,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le)
      ((inv_lt_one₀ hpos).2 hgt))

private theorem tendsto_by_abs_error {F E : ℕ → ℝ} {a : ℝ}
    (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ n, |F n-a|≤E n) : Tendsto F atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hE.eventually_lt_const hε] with n hn
  rw [Real.dist_eq]
  exact (h n).trans_lt hn

theorem superNormed_limit (M : DegenerateHorizonModelOpData) {L ρ : ℝ}
    (hL : 0 < L) (hρ : Real.exp L < ρ) (i : Fin 2) :
    Tendsto (fun n => superNormed M L ρ n i) atTop
      (𝓝 (perpendicularPair M.Ω₁ M.Ω₂ i)) := by
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  let A := dot2 (modelB M 0) e
  have hρ1 : 1 < ρ := (Real.one_lt_exp_iff.mpr hL).trans hρ
  have hn : ∀ n, 0 < superScale ρ n := by intro n; unfold superScale; positivity
  have hcent : Tendsto (fun n => superCenter M L n i) atTop (𝓝 (e i)) := by
    have h := ((superRadial_limit hL).const_mul A).mul_const (Ω i) |>.div_const (dot2 Ω Ω)
    have h' := (tendsto_const_nhds (x := e i) (f := atTop (α := ℕ))).sub h
    simpa [superCenter,shiftedCenter,Ω,e,A] using h'
  have herr : Tendsto (fun n => superNormed M L ρ n i-superCenter M L n i) atTop (𝓝 0) := by
    apply tendsto_by_abs_error (E := fun n => (1/2:ℝ)*(1/superScale ρ n))
    · simpa using (superInv_scale_limit hρ1).const_mul (1/2:ℝ)
    · intro n
      rw [sub_zero,show (1/2:ℝ)*(1/superScale ρ n)=1/(2*superScale ρ n) by ring]
      exact normalizedRounded_error (hn n) _ _
  have he := herr.add hcent
  simpa using he

theorem superPhase_limit (M : DegenerateHorizonModelOpData) {L ρ : ℝ}
    (hL : 0 < L) (hρ : Real.exp L < ρ) :
    Tendsto (fun n => dot2 (omegaPair M.Ω₁ M.Ω₂) (superNormed M L ρ n) /
        superRadial L n) atTop
      (𝓝 (-dot2 (modelB M 0) (perpendicularPair M.Ω₁ M.Ω₂))) := by
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  let A := dot2 (modelB M 0) e
  have hρ1 : 1 < ρ := (Real.one_lt_exp_iff.mpr hL).trans hρ
  have hn : ∀ n, 0 < superScale ρ n := by intro n; unfold superScale; positivity
  apply tendsto_by_abs_error
    (E := fun n => ((|Ω 0|+|Ω 1|)/2)*(1/(superScale ρ n*superRadial L n)))
  · simpa using (superInv_phase_limit hρ).const_mul ((|Ω 0|+|Ω 1|)/2)
  · intro n
    have hr := superRadial_pos L n
    have hdot : dot2 Ω (superCenter M L n) = -(A*superRadial L n) :=
      dot_shiftedCenter Ω e _ (omegaPair_pos M.nonzero_Ω).ne'
        (pair_orthogonal M.Ω₁ M.Ω₂)
    change |dot2 Ω (superNormed M L ρ n)/superRadial L n-(-A)| ≤ _
    rw [show dot2 Ω (superNormed M L ρ n)/superRadial L n-(-A)=
      (dot2 Ω (superNormed M L ρ n)-dot2 Ω (superCenter M L n))/superRadial L n by
        rw [hdot]; field_simp [hr.ne'],
      abs_div,abs_of_pos hr]
    have h := (div_le_div_iff_of_pos_right hr).2
      (normalizedRounded_dot_error (hn n) (superCenter M L n) Ω)
    exact h.trans_eq (by ring)

private theorem superTime_exp (L : ℝ) (n : ℕ) (s : ℝ) :
    Real.exp (superTime L n+s)=Real.exp s/superRadial L n := by
  rw [superTime,superRadial,← Real.exp_nat_mul,mul_neg,Real.exp_neg,Real.exp_add]
  simp [div_eq_mul_inv,mul_comm]

private theorem superTime_exp_neg (L : ℝ) (n : ℕ) (s : ℝ) :
    Real.exp (-(superTime L n+s))=superRadial L n*Real.exp (-s) := by
  rw [neg_add,Real.exp_add,superTime,neg_mul_eq_mul_neg,superRadial,Real.exp_nat_mul]

theorem superRadial_uniform {L l u : ℝ} (hL : 0 < L) (hlu : l ≤ u) :
    TendstoUniformlyOn (fun n s => superRadial L n*Real.exp (-s))
      (fun _ => 0) atTop (Icc l u) := by
  have h := uniform_mul_compact isCompact_Icc (nonempty_Icc.mpr hlu)
    (continuous_const.continuousOn (f := fun _ : ℝ => (0:ℝ)))
    (Real.continuous_exp.comp continuous_id.neg).continuousOn
    (uniform_constant_seq (J := Icc l u) (superRadial_limit hL))
    (uniform_of_fixed (fun s => Real.exp (-s)))
  simpa using h

private theorem native_coeff_contAt (M : DegenerateHorizonModelOpData) :
    ContinuousAt (fun r => 1/M.a r) 0 ∧ ContinuousAt M.b₁ 0 ∧
    ContinuousAt M.b₂ 0 ∧ ∀ i j, ContinuousAt (fun r => M.γInv r i j) 0 := by
  have hn : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [M.hr₀],M.hr₀⟩
  exact ⟨continuousAt_const.div (M.smooth_a.contDiffAt hn).continuousAt M.a_pos.ne',
    (M.smooth_b₁.contDiffAt hn).continuousAt,
    (M.smooth_b₂.contDiffAt hn).continuousAt,
    fun i j => ((M.smooth_γInv i j).contDiffAt hn).continuousAt⟩

def superBeta (M : DegenerateHorizonModelOpData) : ℝ :=
  dot2 (modelB M 0) (perpendicularPair M.Ω₁ M.Ω₂)/M.a 0

def superQ (M : DegenerateHorizonModelOpData) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
    M.γInv 0 i j * perpendicularPair M.Ω₁ M.Ω₂ i * perpendicularPair M.Ω₁ M.Ω₂ j)/M.a 0

theorem superQ_pos (M : DegenerateHorizonModelOpData) : 0 < superQ M := by
  unfold superQ
  apply div_pos _ M.a_pos
  apply M.γInv_pos
  rcases M.nonzero_Ω with h|h
  · exact Or.inr h
  · exact Or.inl (neg_ne_zero.mpr h)

theorem superQ_twist (M : DegenerateHorizonModelOpData) (htwist : 1 < M.twistRatioSq) :
    superQ M < (superBeta M)^2 := by
  have hsym := M.γInv_symm 0 ⟨by linarith [M.hr₀],M.hr₀⟩
  have h10 : M.γInv 0 1 0 = M.γInv 0 0 1 := congr_fun (congr_fun hsym 0) 1
  have hp := superQ_pos M
  have hQ : superQ M = (M.γInv 0 0 0 * M.Ω₂ ^ 2 -
      2*M.γInv 0 0 1*M.Ω₁*M.Ω₂ + M.γInv 0 1 1*M.Ω₁^2)/M.a 0 := by
    simp [superQ,Fin.sum_univ_two,perpendicularPair,h10]
    ring
  have hB : superBeta M = (-M.b₁ 0*M.Ω₂+M.b₂ 0*M.Ω₁)/M.a 0 := by
    simp [superBeta,dot2,modelB,perpendicularPair]
  rw [hQ] at hp
  have hg := (div_pos_iff.mp hp).resolve_right (by intro hh; linarith [hh.2,M.a_pos])
  unfold DegenerateHorizonModelOpData.twistRatioSq at htwist
  have h := (one_lt_div (mul_pos M.a_pos hg.1)).mp htwist
  rw [hB,hQ,div_pow,lt_div_iff₀ (sq_pos_of_pos M.a_pos)]
  have hid : (M.γInv 0 0 0*M.Ω₂^2-2*M.γInv 0 0 1*M.Ω₁*M.Ω₂+
      M.γInv 0 1 1*M.Ω₁^2)/M.a 0*(M.a 0)^2 =
      M.a 0*(M.γInv 0 0 0*M.Ω₂^2-2*M.γInv 0 0 1*M.Ω₁*M.Ω₂+
      M.γInv 0 1 1*M.Ω₁^2) := by field_simp [M.a_pos.ne']
  rwa [hid]

/-- Exact normalized drift in terms of the slow transverse frequency and
the genuinely discrete stationary phase cancellation. -/
theorem superNormalizedDrift_eq (M : DegenerateHorizonModelOpData) (L ρ : ℝ)
    (n : ℕ) (s : ℝ) :
    let m := superMode M L ρ n
    let z := superNormed M L ρ n
    let r := superRadial L n*Real.exp (-s)
    let Ω := omegaPair M.Ω₁ M.Ω₂
    M.cylDrift (m 0) (m 1) (superTime L n+s)/superScale ρ n =
      (Real.exp s*(dot2 Ω z/superRadial L n)+M.b₁ r*z 0+M.b₂ r*z 1)/M.a r := by
  intro m z r Ω
  unfold DegenerateHorizonModelOpData.cylDrift
  rw [superTime_exp,superTime_exp_neg]
  simp only [m,z,Ω,r,superMode,superNormed,normalizedRounded,dot2,omegaPair,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem superNormalizedQuad_eq (M : DegenerateHorizonModelOpData) (L ρ : ℝ)
    (n : ℕ) (s : ℝ) :
    let m := superMode M L ρ n
    let z := superNormed M L ρ n
    let r := superRadial L n*Real.exp (-s)
    M.cylQuad (m 0) (m 1) (superTime L n+s)/(superScale ρ n)^2 =
      (M.γInv r 0 0*z 0*z 0+M.γInv r 0 1*z 0*z 1+
      M.γInv r 1 0*z 1*z 0+M.γInv r 1 1*z 1*z 1)/M.a r := by
  intro m z r
  unfold DegenerateHorizonModelOpData.cylQuad
  rw [superTime_exp_neg]
  simp only [m,z,r,superMode,superNormed,normalizedRounded,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

/-- For every smooth model, convergence of its actual normalized discrete
drifts and angular forms, uniformly over the complete offset interval. -/
theorem superNormalized_uniform (M : DegenerateHorizonModelOpData) {L ρ l u : ℝ}
    (hL : 0 < L) (hρ : Real.exp L < ρ) (hlu : l ≤ u) :
    let m := superMode M L ρ
    let t := superTime L
    TendstoUniformlyOn (fun n s => M.cylDrift (m n 0) (m n 1) (t n+s) /
        superScale ρ n) (fun s => superBeta M*(1-Real.exp s)) atTop (Icc l u) ∧
    TendstoUniformlyOn (fun n s => M.cylQuad (m n 0) (m n 1) (t n+s) /
        (superScale ρ n)^2) (fun _ => superQ M) atTop (Icc l u) := by
  intro m t
  let J := Icc l u
  let r := fun n s => superRadial L n*Real.exp (-s)
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  let z := superNormed M L ρ
  let A := dot2 (modelB M 0) e
  have hJ : IsCompact J := isCompact_Icc
  have hJn : J.Nonempty := nonempty_Icc.mpr hlu
  have hR := superRadial_uniform hL hlu
  have hZ (i : Fin 2) : TendstoUniformlyOn (fun n (_ : ℝ) => z n i)
      (fun _ => e i) atTop J := uniform_constant_seq (superNormed_limit M hL hρ i)
  have hA : TendstoUniformlyOn (fun n (_ : ℝ) => dot2 Ω (z n)/superRadial L n)
      (fun _ => -A) atTop J := uniform_constant_seq (superPhase_limit M hL hρ)
  have hI : TendstoUniformlyOn (fun n s => 1/M.a (r n s))
      (fun _ => 1/M.a 0) atTop J := uniform_contAt_const (f := fun r => 1/M.a r) hR (native_coeff_contAt M).1
  have hB₁ : TendstoUniformlyOn (fun n s => M.b₁ (r n s))
      (fun _ => M.b₁ 0) atTop J := uniform_contAt_const hR (native_coeff_contAt M).2.1
  have hB₂ : TendstoUniformlyOn (fun n s => M.b₂ (r n s))
      (fun _ => M.b₂ 0) atTop J := uniform_contAt_const hR (native_coeff_contAt M).2.2.1
  have hG (i j : Fin 2) : TendstoUniformlyOn (fun n s => M.γInv (r n s) i j)
      (fun _ => M.γInv 0 i j) atTop J :=
    uniform_contAt_const hR ((native_coeff_contAt M).2.2.2 i j)
  have hm (i j : Fin 2) :
      TendstoUniformlyOn (fun n s => M.γInv (r n s) i j*z n i*z n j)
      (fun _ => M.γInv 0 i j*e i*e j) atTop J :=
    uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
      (uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
        (hG i j) (hZ i)) (hZ j)
  constructor
  · have hexp := uniform_mul_compact hJ hJn Real.continuous_exp.continuousOn
      continuous_const.continuousOn (uniform_of_fixed Real.exp) hA
    have h1 := uniform_mul_compact hJ hJn continuous_const.continuousOn
      continuous_const.continuousOn hB₁ (hZ 0)
    have h2 := uniform_mul_compact hJ hJn continuous_const.continuousOn
      continuous_const.continuousOn hB₂ (hZ 1)
    have hsum := (hexp.add h1).add h2
    have hc : ContinuousOn (fun s => Real.exp s*(-A)+M.b₁ 0*e 0+M.b₂ 0*e 1) J :=
      (((Real.continuous_exp.mul continuous_const).add continuous_const).add continuous_const).continuousOn
    have hfinal := uniform_mul_compact hJ hJn hc continuous_const.continuousOn hsum hI
    convert hfinal using 1
    · funext n s
      rw [show m=superMode M L ρ from rfl,show t=superTime L from rfl,
        superNormalizedDrift_eq M L ρ]
      simp [div_eq_mul_inv,r,Ω,z]
    · funext s
      simp [superBeta,A,modelB,dot2,e]
      ring
  · have hsum := (((hm 0 0).add (hm 0 1)).add (hm 1 0)).add (hm 1 1)
    have hc : ContinuousOn (fun _ : ℝ =>
      M.γInv 0 0 0*e 0*e 0+M.γInv 0 0 1*e 0*e 1+
      M.γInv 0 1 0*e 1*e 0+M.γInv 0 1 1*e 1*e 1) J := continuous_const.continuousOn
    have hfinal := uniform_mul_compact hJ hJn hc continuous_const.continuousOn hsum hI
    convert hfinal using 1
    · funext n s
      rw [show m=superMode M L ρ from rfl,show t=superTime L from rfl,superNormalizedQuad_eq]
      simp [div_eq_mul_inv,r,z]
    · funext s
      simp [superQ,Fin.sum_univ_two,e,div_eq_mul_inv]
      ring
      all_goals simp

theorem superMode_native_gap_eventually (M : DegenerateHorizonModelOpData)
    (htwist : 1<M.twistRatioSq) :
    ∃ L ρ h c : ℝ, 0<L ∧ Real.exp L<ρ ∧ 0<h ∧ h<L/4 ∧ 0<c ∧
      ∀ᶠ n in atTop,
        (∀ s ∈ Icc (-L-h) h, (c/2)*superScale ρ n ≤
          nativeGap M (superMode M L ρ n) (superTime L n+s)) ∧
        (∀ s ∈ Icc (-h) h, (c/2)*superScale ρ n ≤
          nativeGap M (superMode M L ρ n) (superTime L n+s)-
          nativeGap M (superMode M L ρ (n+1)) (superTime L n+s)) := by
  obtain ⟨L,ρ,hL,hleft,hρ,hrev⟩ :=
    supercritical_twist_decay_reversal_window (superQ_pos M) (superQ_twist M htwist)
  obtain ⟨h,c,hh,hhL,hc,hpos,hreverse⟩ :=
    supercritical_profile_gap (superQ_pos M) hL hleft hrev
  let J := Icc (-L-h) h
  let m := superMode M L ρ
  let t := superTime L
  let N := superScale ρ
  let K := fun n s => nativeGap M (m n) (t n+s)
  let D := fun n s => M.cylDrift (m n 0) (m n 1) (t n+s)/N n
  let Q := fun n s => M.cylQuad (m n 0) (m n 1) (t n+s)/(N n)^2
  have hρp : 0 < ρ := (Real.exp_pos L).trans hρ
  have hN (n : ℕ) : 0 < N n := by dsimp [N,superScale]; positivity
  have hrec (n : ℕ) : N (n+1)=ρ*N n := by simp [N,superScale,pow_succ,mul_comm]
  have hJ : J.Nonempty := nonempty_Icc.mpr (by linarith)
  have hDq := superNormalized_uniform M hL hρ (l := -L-h) (u := h) (by linarith)
  have hD : TendstoUniformlyOn D (fun s => superBeta M*(1-Real.exp s)) atTop J := hDq.1
  have hQ : TendstoUniformlyOn Q (fun _ => superQ M) atTop J := hDq.2
  have hDcont : ContinuousOn (fun s => superBeta M*(1-Real.exp s)) J :=
    (continuous_const.mul (continuous_const.sub Real.continuous_exp)).continuousOn
  have hDD := uniform_mul_compact isCompact_Icc hJ hDcont hDcont hD hD
  have hR : TendstoUniformlyOn (fun n s => Q n s-(D n s)^2)
      (fun s => superQ M-(superBeta M)^2*(1-Real.exp s)^2) atTop J := by
    convert hQ.sub hDD using 1
    · funext n s
      simp [pow_two]
    · funext s
      simp [pow_two]
      ring
  have hS := (positive_sqrt_uniform_limit hc hpos hR).2
  have hEq (n : ℕ) (s : ℝ) : K n s/N n=Real.sqrt (Q n s-(D n s)^2) := by
    dsimp [K,nativeGap,Q,D]
    rw [div_pow,← sub_div,Real.sqrt_div' _ (sq_nonneg (N n)),
      Real.sqrt_sq (hN n).le]
  have hlimit : TendstoUniformlyOn (fun n s => K n s/N n)
      (fun s => Real.sqrt (superQ M-(superBeta M)^2*(1-Real.exp s)^2)) atTop J := by
    simpa only [hEq] using hS
  refine ⟨L,ρ,h,c,hL,hρ,hh,hhL,hc,?_⟩
  have hgap := actual_mode_gap_of_uniform_limit hL hh hc hρp hN hrec hpos hreverse hlimit
  filter_upwards [hgap] with n hn
  refine ⟨hn.1,fun s hs => ?_⟩
  have ht : t (n+1)+(s-L)=t n+s := by
    simp [t,superTime,Nat.cast_add]
    ring
  have hv := hn.2 s hs
  change (c/2)*N n ≤ nativeGap M (m n) (t n+s)-
    nativeGap M (m (n+1)) (t (n+1)+(s-L)) at hv
  rwa [ht] at hv

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
