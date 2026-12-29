/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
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
open scoped Interval NNReal ContDiff Topology Asymptotics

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

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
