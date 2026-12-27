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

/-- Continuous extension to the real line by nearest-point projection.
On the open interval this agrees with the original function on a whole
neighborhood, so derivatives do not pick up boundary artefacts. -/
private def clampFunction {E : Type*} (a b : ℝ) (hab : a≤b) (f : ℝ → E) (t : ℝ) : E :=
  f (projIcc a b hab t).1

private theorem clamp_eq {E : Type*} {a b : ℝ} {hab : a≤b} (f : ℝ → E)
    (t : ℝ) (ht : t∈Icc a b) : clampFunction a b hab f t = f t := by
  simp [clampFunction,projIcc_of_mem hab ht]

private theorem clamp_cont {E : Type*} [TopologicalSpace E] {a b : ℝ} {hab : a≤b}
    {f : ℝ → E} (h : ContinuousOn f (Icc a b)) :
    Continuous (clampFunction a b hab f) :=
  (continuousOn_iff_continuous_domRestrict.mp h).comp continuous_projIcc

private theorem clamp_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a≤b} {f : ℝ → E}
    (hf : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) f t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (clampFunction a b hab f) (Ioo a b) := by
  intro t ht
  apply (hf t ⟨ht.1.le,ht.2.le⟩).contDiffWithinAt.congr (fun s hs => ?_) (clamp_eq f t ⟨ht.1.le,ht.2.le⟩)
  exact clamp_eq f s ⟨hs.1.le,hs.2.le⟩

private theorem clamp_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ} {hab : a≤b} {f : ℝ → E} {v : E}
    (ht : t∈Ioo a b) (h : HasDerivAt f v t) :
    HasDerivAt (clampFunction a b hab f) v t := by
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact clamp_eq f s ⟨hs.1.le,hs.2.le⟩

/-- A genuine normalized Fourier mode for a real cylinder drift, with the
positive square-root branch, the bounded first-order radial coefficient,
and arbitrary real varying transverse quadratic coefficient. -/
theorem exists_cylindrical_mode
    {a b k A B R : ℝ} (hab : a < b) (hk : 0<k) (hA : 0≤A) (hB : 0≤B) (hR : 0≤R)
    (D Q d : ℝ → ℝ)
    (hD : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) D t)
    (hQ : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) Q t)
    (hd : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) d t)
    (hK : ∀ t∈Icc a b, k≤Real.sqrt (Q t-(D t)^2))
    (hdB : ∀ t∈Icc a b, |d t|≤B)
    (hres : ∀ t∈Icc a b, |deriv D t|+|deriv (fun s => Real.sqrt (Q s-(D s)^2)) t|+
      |d t| * (|D t|+Real.sqrt (Q t-(D t)^2)) ≤ R)
    (hmap : R+B*A+A^2≤2*k*A) (hlip : B+2*A<2*k) (t₀ : ℝ) :
    ∃ f g : ℝ → ℂ,
      Continuous f ∧ Continuous g ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b) ∧
      (∀ t, f t ≠ 0) ∧ f t₀=1 ∧
      (∀ t∈Icc a b, ‖g t-(Complex.I*(D t : ℂ)-(Real.sqrt (Q t-(D t)^2) : ℂ))‖≤A ∧
        |(g t).re+Real.sqrt (Q t-(D t)^2)|≤A) ∧
      (∀ t, HasDerivAt f (f t*g t) t) ∧
      (∀ t∈Ioo a b, HasDerivAt (deriv f) (-(((d t : ℂ)-2*Complex.I*(D t:ℂ))*deriv f t-
        (Q t:ℂ)*f t)) t) ∧
      (∀ t s, ‖f s‖=‖f t‖*Real.exp (∫ x in t..s, (g x).re)) := by
  let K : ℝ → ℝ := fun t => Real.sqrt (Q t-(D t)^2)
  let p : ℝ → ℂ := fun t => Complex.I*(D t:ℂ)-(K t:ℂ)
  let c : ℝ → ℂ := fun t => (d t:ℂ)-2*Complex.I*(D t:ℂ)
  let q : ℝ → ℂ := fun t => -(Q t:ℂ)
  let e : ℝ → ℂ := fun t => (d t:ℂ)
  have hpos (t : ℝ) (ht : t∈Icc a b) : 0<Q t-(D t)^2 := Real.sqrt_pos.mp (hk.trans_le (hK t ht))
  have hKs (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) K t :=
    ((hQ t ht).sub ((hD t ht).pow 2)).sqrt (hpos t ht).ne'
  have hcpx (F : ℝ → ℝ) (t : ℝ) (hF : ContDiffAt ℝ (⊤ : ℕ∞) F t) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (F x:ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t hF
  have hps (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) p t :=
    (contDiffAt_const.mul (hcpx D t (hD t ht))).sub (hcpx K t (hKs t ht))
  have hcs (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) c t :=
    (hcpx d t (hd t ht)).sub (contDiffAt_const.mul (hcpx D t (hD t ht)))
  have hqs (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) q t := (hcpx Q t (hQ t ht)).neg
  have hes (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) e t := hcpx d t (hd t ht)
  have hpps (t : ℝ) (ht : t∈Icc a b) : ContDiffAt ℝ (⊤ : ℕ∞) (deriv p) t :=
    (hps t ht).derivWithin (by simp)
  have hclamp (F : ℝ → ℂ) (h : ∀ t∈Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) F t) :
      Continuous (clampFunction a b hab.le F) :=
    clamp_cont fun t ht => (h t ht).continuousAt.continuousWithinAt
  let Kc := clampFunction a b hab.le K
  let pc := clampFunction a b hab.le p
  let ppc := clampFunction a b hab.le (deriv p)
  let cc := clampFunction a b hab.le c
  let qc := clampFunction a b hab.le q
  let ec := clampFunction a b hab.le e
  have hKc : Continuous Kc := clamp_cont fun t ht => (hKs t ht).continuousAt.continuousWithinAt
  have hId (F : ℝ → ℂ) (t : ℝ) (ht : t∈Icc a b) :
      clampFunction a b hab.le F t=F t := clamp_eq F t ht
  have hKId (t : ℝ) (ht : t∈Icc a b) : Kc t=K t := clamp_eq K t ht
  have hder (t : ℝ) (ht : t∈Icc a b) :
      deriv p t=Complex.I*((deriv D t : ℝ) : ℂ)-((deriv K t : ℝ) : ℂ) := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hD t ht).differentiableAt (by simp)).hasDerivAt
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hKs t ht).differentiableAt (by simp)).hasDerivAt
    exact (((h1.const_mul Complex.I).sub h2).deriv)
  have halg (t : ℝ) (ht : t∈Icc a b) : p t^2+c t*p t+q t=(d t:ℂ)*p t := by
    have hs : (K t)^2=Q t-(D t)^2 := Real.sq_sqrt (hpos t ht).le
    have hs' : (K t:ℂ)^2=(Q t:ℂ)-(D t:ℂ)^2 := by exact_mod_cast hs
    dsimp [p,c,q]
    linear_combination hs' - (D t:ℂ)^2*Complex.I_sq
  obtain ⟨f,z,hf,hz,hzs,hfs,hfz,hf0,_,hzB,hfd,hfdd,ham⟩ :=
    exists_exact_mode hab hk hA hB hR hKc (hclamp p hps) (hclamp _ hpps)
      (hclamp c hcs) (hclamp q hqs) (hclamp e hes)
      (clamp_smooth hKs) (clamp_smooth hps) (clamp_smooth hpps)
      (clamp_smooth hcs) (clamp_smooth hqs) (clamp_smooth hes)
      (hp' := fun t ht => by
        change HasDerivAt pc (ppc t) t
        rw [show ppc t=deriv p t from hId _ t ⟨ht.1.le,ht.2.le⟩]
        exact clamp_derivative ht ((hps t ⟨ht.1.le,ht.2.le⟩).differentiableAt (by simp)).hasDerivAt)
      (hlin := fun t ht => by
        have ht' : t∈Icc a b := ⟨ht.1.le,ht.2.le⟩
        change ec t=2*pc t+cc t+((2*Kc t:ℝ):ℂ)
        rw [show ec t=e t from hId _ _ ht',show pc t=p t from hId _ _ ht',
          show cc t=c t from hId _ _ ht',hKId t ht']
        dsimp [e,p,c]
        push_cast
        ring)
      (hre := fun t ht => by
        change (pc t).re= -Kc t
        rw [show pc t=p t from hId _ _ ht,hKId t ht]
        simp [p])
      (hgap := fun t ht => by rw [hKId t ht]; exact hK t ht)
      (hdB := fun t ht => by
        change ‖ec t‖≤B
        rw [show ec t=e t from hId _ _ ht]
        simpa [e] using hdB t ht)
      (hRB := fun t ht => by
        change ‖ppc t+pc t^2+cc t*pc t+qc t‖≤R
        rw [show ppc t=deriv p t from hId _ _ ht,show pc t=p t from hId _ _ ht,
          show cc t=c t from hId _ _ ht,show qc t=q t from hId _ _ ht,
          show deriv p t+p t^2+c t*p t+q t=deriv p t+(p t^2+c t*p t+q t) by ring,
          halg t ht,hder t ht]
        calc
          _ ≤ ‖Complex.I*((deriv D t : ℝ) : ℂ)-((deriv K t : ℝ) : ℂ)‖+‖(d t:ℂ)*p t‖ := norm_add_le _ _
          _ ≤ |deriv D t|+|deriv K t|+|d t| * (|D t|+K t) := by
            have h1 := norm_sub_le (Complex.I*((deriv D t : ℝ) : ℂ)) ((deriv K t : ℝ) : ℂ)
            have h2 := norm_sub_le (Complex.I*(D t:ℂ)) (K t:ℂ)
            simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h1 h2 ⊢
            rw [abs_of_nonneg (show 0≤K t from Real.sqrt_nonneg _)] at h2
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          _ ≤ R := hres t ht)
      hmap hlip t₀
  let g := fun t => pc t+z t
  refine ⟨f,g,hf,(hclamp p hps).add hz,hfs,(clamp_smooth hps).add hzs,hfz,hf0,?_,hfd,?_,ham⟩
  · intro t ht
    change ‖pc t+z t-p t‖≤A ∧ |(pc t+z t).re+K t|≤A
    rw [show pc t+z t-p t=z t by rw [show pc t=p t from hId _ _ ht]; ring]
    exact ⟨(hzB t ht).1,by simpa only [hKId t ht] using (hzB t ht).2⟩
  · intro t ht
    have ht' : t∈Icc a b := ⟨ht.1.le,ht.2.le⟩
    have hh := hfdd t ht
    change HasDerivAt (deriv f) (-(cc t*deriv f t+qc t*f t)) t at hh
    rw [show cc t=c t from hId _ _ ht',show qc t=q t from hId _ _ ht'] at hh
    convert hh using 1
    dsimp [c,q]
    ring

/-- The exact first-order radial coefficient after (r=e^{-t}) for the
original frozen operator's (c₀(r)r∂_r) term. -/
def nativeRadialDrift (M : DegenerateHorizonModelOpData) (t : ℝ) : ℝ :=
  1-M.c₀ (Real.exp (-t))/M.a (Real.exp (-t))

theorem native_cyl_coeff_smooth (M : DegenerateHorizonModelOpData)
    (m : Fin 2 → ℤ) (t : ℝ)
    (hr : Real.exp (-t)∈Ioo (-M.r₀) M.r₀) (ha : M.a (Real.exp (-t))≠0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (M.cylDrift (m 0) (m 1)) t ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (M.cylQuad (m 0) (m 1)) t ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (nativeRadialDrift M) t := by
  let r := fun t : ℝ => Real.exp (-t)
  have hrC : ContDiffAt ℝ (⊤ : ℕ∞) r t := Real.contDiff_exp.contDiffAt.comp t (contDiffAt_id.neg)
  have hn : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (r t) := isOpen_Ioo.mem_nhds hr
  have hA := (M.smooth_a.contDiffAt hn).comp t hrC
  have hb1 := (M.smooth_b₁.contDiffAt hn).comp t hrC
  have hb2 := (M.smooth_b₂.contDiffAt hn).comp t hrC
  have hc0 := (M.smooth_c₀.contDiffAt hn).comp t hrC
  have hg (i j : Fin 2) := (M.smooth_γInv i j |>.contDiffAt hn).comp t hrC
  constructor
  · unfold DegenerateHorizonModelOpData.cylDrift
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => (Real.exp x*M.Ω₁+M.b₁ (r x))*(m 0:ℝ)) t :=
      ((Real.contDiff_exp.contDiffAt.mul contDiffAt_const).add hb1).mul contDiffAt_const
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => (Real.exp x*M.Ω₂+M.b₂ (r x))*(m 1:ℝ)) t :=
      ((Real.contDiff_exp.contDiffAt.mul contDiffAt_const).add hb2).mul contDiffAt_const
    exact (h1.add h2).div hA ha
  · constructor
    · unfold DegenerateHorizonModelOpData.cylQuad
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
      have hG (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun x => M.γInv (r x) i j*(m i:ℝ)*(m j:ℝ)) t :=
        ((hg i j).mul contDiffAt_const).mul contDiffAt_const
      exact (((hG 0 0).add (hG 0 1)).add ((hG 1 0).add (hG 1 1))).div hA ha
    · exact contDiffAt_const.sub (hc0.div hA ha)

private theorem derivative_coeffs_contAt (M : DegenerateHorizonModelOpData) :
    ContinuousAt (fun r => deriv M.a r/(M.a r)^2) 0 ∧
    ContinuousAt (deriv fun r => M.b₁ r/M.a r) 0 ∧
    ContinuousAt (deriv fun r => M.b₂ r/M.a r) 0 ∧
    (∀ i j, ContinuousAt (deriv fun r => M.γInv r i j/M.a r) 0) ∧
    ContinuousAt (fun r => M.c₀ r/M.a r) 0 := by
  have hn : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [M.hr₀],M.hr₀⟩
  have hA := M.smooth_a.contDiffAt hn
  have hcA := hA.continuousAt
  have hD : ∀ f : ℝ → ℝ, ContDiffAt ℝ (⊤ : ℕ∞) f 0 →
      ContinuousAt (deriv f) 0 := fun _ hf => (hf.derivWithin (m := 0) (by simp)).continuousAt
  exact ⟨(hD _ hA).div (hcA.pow 2) (pow_ne_zero 2 M.a_pos.ne'),
    hD _ ((M.smooth_b₁.contDiffAt hn).div hA M.a_pos.ne'),
    hD _ ((M.smooth_b₂.contDiffAt hn).div hA M.a_pos.ne'),
    fun i j => hD _ (((M.smooth_γInv i j).contDiffAt hn).div hA M.a_pos.ne'),
    (M.smooth_c₀.continuousOn.continuousAt hn).div hcA M.a_pos.ne'⟩

theorem superNative_domain_eventually (M : DegenerateHorizonModelOpData)
    {L l u : ℝ} (hL : 0<L) (hlu : l≤u) :
    ∀ᶠ n in atTop, ∀ s∈Icc l u,
      Real.exp (-(superTime L n+s))∈Ioo (-M.r₀) M.r₀ ∧
      0<M.a (Real.exp (-(superTime L n+s))) := by
  have hR := superRadial_uniform hL hlu
  have hn : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [M.hr₀],M.hr₀⟩
  have hc := uniform_contAt_const hR ((M.smooth_a.contDiffAt hn).continuousAt)
  have he := Metric.tendstoUniformlyOn_iff.mp hR M.r₀ M.hr₀
  have ha := Metric.tendstoUniformlyOn_iff.mp hc (M.a 0) M.a_pos
  filter_upwards [he,ha] with n hn ha
  intro s hs
  have h1 := hn s hs
  have h2 := ha s hs
  rw [Real.dist_eq,zero_sub,abs_neg,abs_lt] at h1
  rw [Real.dist_eq,abs_lt] at h2
  rw [superTime_exp_neg]
  exact ⟨h1,by linarith [h2.2]⟩

theorem superNormalizedDriftDeriv_eq (M : DegenerateHorizonModelOpData)
    (L ρ : ℝ) (n : ℕ) (s : ℝ) :
    let m := superMode M L ρ n
    let z := superNormed M L ρ n
    let r := superRadial L n*Real.exp (-s)
    let Ω := omegaPair M.Ω₁ M.Ω₂
    M.cylDriftDeriv (m 0) (m 1) (superTime L n+s)/superScale ρ n =
      Real.exp s*(dot2 Ω z/superRadial L n)/M.a r+
      (deriv M.a r/(M.a r)^2)*superRadial L n*(dot2 Ω z/superRadial L n)-
      r*(deriv (fun x => M.b₁ x/M.a x) r*z 0+
        deriv (fun x => M.b₂ x/M.a x) r*z 1) := by
  intro m z r Ω
  have hr := (superRadial_pos L n).ne'
  unfold DegenerateHorizonModelOpData.cylDriftDeriv
  rw [superTime_exp,superTime_exp_neg]
  simp only [m,z,Ω,r,superMode,superNormed,normalizedRounded,dot2,omegaPair,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [hr]
  ring

theorem superNormalizedQuadDeriv_eq (M : DegenerateHorizonModelOpData)
    (L ρ : ℝ) (n : ℕ) (s : ℝ) :
    let m := superMode M L ρ n
    let z := superNormed M L ρ n
    let r := superRadial L n*Real.exp (-s)
    M.cylQuadDeriv (m 0) (m 1) (superTime L n+s)/(superScale ρ n)^2 =
      -r*(deriv (fun x => M.γInv x 0 0/M.a x) r*z 0*z 0+
      deriv (fun x => M.γInv x 0 1/M.a x) r*z 0*z 1+
      deriv (fun x => M.γInv x 1 0/M.a x) r*z 1*z 0+
      deriv (fun x => M.γInv x 1 1/M.a x) r*z 1*z 1) := by
  intro m z r
  unfold DegenerateHorizonModelOpData.cylQuadDeriv
  rw [superTime_exp_neg]
  simp only [m,z,r,superMode,superNormed,normalizedRounded,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem superNormalizedDeriv_uniform (M : DegenerateHorizonModelOpData) {L ρ l u : ℝ}
    (hL : 0 < L) (hρ : Real.exp L < ρ) (hlu : l ≤ u) :
    let m := superMode M L ρ
    let t := superTime L
    TendstoUniformlyOn (fun n s => M.cylDriftDeriv (m n 0) (m n 1) (t n+s) /
        superScale ρ n) (fun s => -superBeta M*Real.exp s) atTop (Icc l u) ∧
    TendstoUniformlyOn (fun n s => M.cylQuadDeriv (m n 0) (m n 1) (t n+s) /
        (superScale ρ n)^2) (fun _ => 0) atTop (Icc l u) ∧
    TendstoUniformlyOn (fun n s => nativeRadialDrift M (t n+s))
        (fun _ => 1-M.c₀ 0/M.a 0) atTop (Icc l u) := by
  intro m t
  let J := Icc l u
  let r := fun n s => superRadial L n*Real.exp (-s)
  let Ω := omegaPair M.Ω₁ M.Ω₂
  let e := perpendicularPair M.Ω₁ M.Ω₂
  let z := superNormed M L ρ
  let A := dot2 (modelB M 0) e
  have hJ : IsCompact J := isCompact_Icc
  have hJn : J.Nonempty := nonempty_Icc.mpr hlu
  have hR : TendstoUniformlyOn r (fun _ => 0) atTop J := superRadial_uniform hL hlu
  have hZ (i : Fin 2) : TendstoUniformlyOn (fun n (_ : ℝ) => z n i)
      (fun _ => e i) atTop J := uniform_constant_seq (superNormed_limit M hL hρ i)
  have hA : TendstoUniformlyOn (fun n (_ : ℝ) => dot2 Ω (z n)/superRadial L n)
      (fun _ => -A) atTop J := uniform_constant_seq (superPhase_limit M hL hρ)
  have hI : TendstoUniformlyOn (fun n s => 1/M.a (r n s))
      (fun _ => 1/M.a 0) atTop J :=
    uniform_contAt_const (f := fun r => 1/M.a r) hR (native_coeff_contAt M).1
  have hDa := uniform_contAt_const hR (derivative_coeffs_contAt M).1
  have hDb1 := uniform_contAt_const hR (derivative_coeffs_contAt M).2.1
  have hDb2 := uniform_contAt_const hR (derivative_coeffs_contAt M).2.2.1
  have hDg (i j : Fin 2) := uniform_contAt_const hR ((derivative_coeffs_contAt M).2.2.2.1 i j)
  have hc0 := uniform_contAt_const hR (derivative_coeffs_contAt M).2.2.2.2
  have hm (i j : Fin 2) :
      TendstoUniformlyOn (fun n s => deriv (fun x => M.γInv x i j/M.a x) (r n s)*z n i*z n j)
      (fun _ => deriv (fun x => M.γInv x i j/M.a x) 0*e i*e j) atTop J :=
    uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
      (uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
        (hDg i j) (hZ i)) (hZ j)
  have hE := uniform_mul_compact hJ hJn Real.continuous_exp.continuousOn
      continuous_const.continuousOn (uniform_of_fixed Real.exp) hA
  have hE' := uniform_mul_compact hJ hJn
    ((Real.continuous_exp.mul continuous_const).continuousOn) continuous_const.continuousOn hE hI
  have hterm1 := uniform_mul_compact hJ hJn continuous_const.continuousOn
    continuous_const.continuousOn (uniform_constant_seq (J := J) (superRadial_limit hL)) hA
  have hterm2 := uniform_mul_compact hJ hJn continuous_const.continuousOn
    (show ContinuousOn (fun _ : ℝ => (0:ℝ)*(-A)) J from continuous_const.continuousOn)
    hDa hterm1
  have hB1 := uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
    hDb1 (hZ 0)
  have hB2 := uniform_mul_compact hJ hJn continuous_const.continuousOn continuous_const.continuousOn
    hDb2 (hZ 1)
  have hBc : ContinuousOn (fun _ : ℝ => deriv (fun x => M.b₁ x/M.a x) 0*e 0+
      deriv (fun x => M.b₂ x/M.a x) 0*e 1) J := continuous_const.continuousOn
  have hterm3 := uniform_mul_compact hJ hJn continuous_const.continuousOn hBc hR (hB1.add hB2)
  constructor
  · have hsum := (hE'.add hterm2).sub hterm3
    convert hsum using 1
    · funext n s
      rw [show m=superMode M L ρ from rfl,show t=superTime L from rfl,superNormalizedDriftDeriv_eq]
      simp [div_eq_mul_inv,Ω,z,r]
      ring
    · funext s
      simp [superBeta,A,div_eq_mul_inv]
      ring
  constructor
  · have hsum := (((hm 0 0).add (hm 0 1)).add (hm 1 0)).add (hm 1 1)
    have hGc : ContinuousOn (fun _ : ℝ =>
      deriv (fun x => M.γInv x 0 0/M.a x) 0*e 0*e 0+
      deriv (fun x => M.γInv x 0 1/M.a x) 0*e 0*e 1+
      deriv (fun x => M.γInv x 1 0/M.a x) 0*e 1*e 0+
      deriv (fun x => M.γInv x 1 1/M.a x) 0*e 1*e 1) J := continuous_const.continuousOn
    have hfinal := uniform_mul_compact hJ hJn continuous_const.continuousOn hGc hR.neg hsum
    convert hfinal using 1
    · funext n s
      rw [show m=superMode M L ρ from rfl,show t=superTime L from rfl,superNormalizedQuadDeriv_eq]
      simp [r,z]
    · funext s
      change (0:ℝ)=(-0)*(deriv (fun x => M.γInv x 0 0/M.a x) 0*e 0*e 0+
        deriv (fun x => M.γInv x 0 1/M.a x) 0*e 0*e 1+
        deriv (fun x => M.γInv x 1 0/M.a x) 0*e 1*e 0+
        deriv (fun x => M.γInv x 1 1/M.a x) 0*e 1*e 1)
      simp
  · have hfinal := (uniform_of_fixed (J := J) (fun _ => (1:ℝ))).sub hc0
    convert hfinal using 1
    · funext n s
      rw [show t=superTime L from rfl,nativeRadialDrift,superTime_exp_neg]
      rfl

/-- Polynomial-size derivative and coefficient bounds for the native modes,
uniformly on all late moving intervals. -/
theorem superNative_symbol_bounds (M : DegenerateHorizonModelOpData) {L ρ l u : ℝ}
    (hL : 0<L) (hρ : Real.exp L<ρ) (hlu : l≤u) :
    ∃ B : ℝ, 1≤B ∧ ∀ᶠ n in atTop, ∀ s∈Icc l u,
      let t := superTime L n+s
      let m := superMode M L ρ n
      let N := superScale ρ n
      |M.cylDrift (m 0) (m 1) t|≤B*N ∧
      |M.cylDriftDeriv (m 0) (m 1) t|≤B*N ∧
      |M.cylQuad (m 0) (m 1) t|≤B*N^2 ∧
      |M.cylQuadDeriv (m 0) (m 1) t|≤B*N^2 ∧
      |nativeRadialDrift M t|≤B := by
  let J := Icc l u
  have hc : IsCompact J := isCompact_Icc
  have hn : J.Nonempty := nonempty_Icc.mpr hlu
  have hN (n : ℕ) : 0<superScale ρ n := by
    unfold superScale; positivity [(Real.exp_pos L).trans hρ]
  have h1 := superNormalized_uniform M hL hρ hlu
  have h2 := superNormalizedDeriv_uniform M hL hρ hlu
  obtain ⟨B,hB,hD,hD'⟩ := continuousOn_common_bound hc hn
    ((continuous_const.mul (continuous_const.sub Real.continuous_exp)).continuousOn :
      ContinuousOn (fun s => superBeta M*(1-Real.exp s)) J)
    ((continuous_const.mul Real.continuous_exp).continuousOn :
      ContinuousOn (fun s => -superBeta M*Real.exp s) J)
  let C := B+|superQ M|+|1-M.c₀ 0/M.a 0|+2
  have hC : 1≤C := by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)]
  refine ⟨C,hC,?_⟩
  have hD1 := uniform_eventually_bound h1.1 hD
  have hD2 := uniform_eventually_bound h2.1 hD'
  have hQ1 := uniform_eventually_bound h1.2 (B := |superQ M|) (fun _ _ => le_rfl)
  have hQ2 := uniform_eventually_bound h2.2.1 (B := 0) (fun _ _ => by simp)
  have hd := uniform_eventually_bound h2.2.2 (B := |1-M.c₀ 0/M.a 0|) (fun _ _ => le_rfl)
  filter_upwards [hD1,hD2,hQ1,hQ2,hd] with n hn1 hn2 hn3 hn4 hn5
  intro s hs
  have a := hn1 s hs
  have b := hn2 s hs
  have c := hn3 s hs
  have d := hn4 s hs
  have e := hn5 s hs
  rw [abs_div,abs_of_pos (hN n),div_le_iff₀ (hN n)] at a b
  rw [abs_div,abs_of_pos (pow_pos (hN n) 2),div_le_iff₀ (pow_pos (hN n) 2)] at c d
  exact ⟨a.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)]) (hN n).le),
    b.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)]) (hN n).le),
    c.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg (1-M.c₀ 0/M.a 0)]) (sq_nonneg _)),
    d.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)]) (sq_nonneg _)),
    e.trans (by dsimp [C]; linarith [abs_nonneg (superQ M),abs_nonneg (1-M.c₀ 0/M.a 0)])⟩

/-- Differentiating the positive native characteristic gap uses the actual
angular symbol derivatives. -/
theorem nativeGap_deriv (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ) (t : ℝ)
    (hr : Real.exp (-t)∈Ioo (-M.r₀) M.r₀) (ha : M.a (Real.exp (-t))≠0)
    (hk : 0<nativeGap M m t) :
    deriv (nativeGap M m) t =
      (M.cylQuadDeriv (m 0) (m 1) t-2*M.cylDrift (m 0) (m 1) t*
       M.cylDriftDeriv (m 0) (m 1) t)/(2*nativeGap M m t) := by
  obtain ⟨hD,hQ⟩ := M.hasDerivAt_cylDrift_and_cylQuad hr ha (m 0) (m 1)
  have hpos : 0<M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2 :=
    Real.sqrt_pos.mp hk
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp t (hQ.sub (hD.pow 2))
  have h' : HasDerivAt (nativeGap M m)
      ((1/(2*nativeGap M m t))*(M.cylQuadDeriv (m 0) (m 1) t-
        2*M.cylDrift (m 0) (m 1) t*M.cylDriftDeriv (m 0) (m 1) t)) t := by
    convert h using 1
    · rfl
    · simp [nativeGap]
  rw [h'.deriv]
  ring

theorem nativeGap_upper (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    {t B N : ℝ} (hB : 1≤B) (hN : 0<N)
    (hQ : |M.cylQuad (m 0) (m 1) t|≤B*N^2) :
    nativeGap M m t≤B*N := by
  have h : M.cylQuad (m 0) (m 1) t-M.cylDrift (m 0) (m 1) t^2≤(B*N)^2 := by
    have h1 := (le_abs_self _).trans hQ
    have h2 := mul_nonneg (show 0≤B*(B-1) by nlinarith) (sq_nonneg N)
    nlinarith [sq_nonneg (M.cylDrift (m 0) (m 1) t)]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity : 0≤B*N))

theorem superNative_residual_bound (M : DegenerateHorizonModelOpData)
    (m : Fin 2 → ℤ) {t B N κ : ℝ} (hB : 1≤B) (hN : 0<N) (hκ : 0<κ)
    (hr : Real.exp (-t)∈Ioo (-M.r₀) M.r₀) (ha : M.a (Real.exp (-t))≠0)
    (hg : κ*N≤nativeGap M m t)
    (hD : |M.cylDrift (m 0) (m 1) t|≤B*N)
    (hD' : |M.cylDriftDeriv (m 0) (m 1) t|≤B*N)
    (hQ : |M.cylQuad (m 0) (m 1) t|≤B*N^2)
    (hQ' : |M.cylQuadDeriv (m 0) (m 1) t|≤B*N^2)
    (hd : |nativeRadialDrift M t|≤B) :
    |deriv (M.cylDrift (m 0) (m 1)) t|+|deriv (nativeGap M m) t|+
      |nativeRadialDrift M t| * (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t) ≤
      (B+(B+2*B^2)/(2*κ)+2*B^2)*N := by
  have hkp : 0<nativeGap M m t := (mul_pos hκ hN).trans_le hg
  have hKup := nativeGap_upper M m hB hN hQ
  have hK' : |deriv (nativeGap M m) t|≤(B+2*B^2)/(2*κ)*N := by
    rw [nativeGap_deriv M m t hr ha hkp,abs_div,abs_of_pos (by positivity : 0<2*nativeGap M m t)]
    have hnum : |M.cylQuadDeriv (m 0) (m 1) t-2*M.cylDrift (m 0) (m 1) t*
        M.cylDriftDeriv (m 0) (m 1) t|≤(B+2*B^2)*N^2 := by
      calc
        _ ≤ |M.cylQuadDeriv (m 0) (m 1) t|+|2*M.cylDrift (m 0) (m 1) t*
          M.cylDriftDeriv (m 0) (m 1) t| := by
          have h := norm_sub_le (M.cylQuadDeriv (m 0) (m 1) t)
            (2*M.cylDrift (m 0) (m 1) t*M.cylDriftDeriv (m 0) (m 1) t)
          simpa only [Real.norm_eq_abs] using h
        _ ≤ B*N^2+2*(B*N)*(B*N) := by
          rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
          gcongr
        _ = _ := by ring
    calc
      _ ≤ ((B+2*B^2)*N^2)/(2*(κ*N)) := by
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hg (by norm_num))).trans
          (div_le_div_of_nonneg_right hnum (by positivity))
      _ = _ := by field_simp [hκ.ne',hN.ne']
  have hderD := (M.hasDerivAt_cylDrift_and_cylQuad hr ha (m 0) (m 1)).1.deriv
  rw [hderD]
  have hprod : |nativeRadialDrift M t| *
      (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t)≤2*B^2*N := by
    calc
      _ ≤ B*(B*N+B*N) := by
        exact mul_le_mul hd (add_le_add hD hKup) (by positivity) (by positivity)
      _ = _ := by ring
  linarith [hD',hK',hprod]

/-- Exact nonvanishing mode data for a specified native integer Fourier mode
on one cylinder interval, with no hidden choice of frequencies or potential. -/
structure NativeExactMode (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    (a b A : ℝ) where
  f : ℝ → ℂ
  g : ℝ → ℂ
  continuous_f : Continuous f
  continuous_g : Continuous g
  smooth_f : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b)
  smooth_g : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo a b)
  nonzero_f : ∀ t, f t≠0
  root_error : ∀ t∈Icc a b,
    ‖g t-(Complex.I*(M.cylDrift (m 0) (m 1) t:ℂ)-(nativeGap M m t:ℂ))‖≤A
  rate_error : ∀ t∈Icc a b, |(g t).re+nativeGap M m t|≤A
  df : ∀ t, HasDerivAt f (f t*g t) t
  ode : ∀ t∈Ioo a b, HasDerivAt (deriv f) (-(((nativeRadialDrift M t:ℂ)-
    2*Complex.I*(M.cylDrift (m 0) (m 1) t:ℂ))*deriv f t-
      (M.cylQuad (m 0) (m 1) t:ℂ)*f t)) t
  amplitude : ∀ t s, ‖f s‖=‖f t‖*Real.exp (∫ x in t..s, (g x).re)

theorem exists_native_exact_mode (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    {a b k A B R : ℝ} (hab : a<b) (hk : 0<k) (hA : 0≤A) (hB : 0≤B) (hR : 0≤R)
    (hdom : ∀ t∈Icc a b, Real.exp (-t)∈Ioo (-M.r₀) M.r₀ ∧ 0<M.a (Real.exp (-t)))
    (hg : ∀ t∈Icc a b, k≤nativeGap M m t)
    (hd : ∀ t∈Icc a b, |nativeRadialDrift M t|≤B)
    (hres : ∀ t∈Icc a b,
      |deriv (M.cylDrift (m 0) (m 1)) t|+|deriv (nativeGap M m) t|+
      |nativeRadialDrift M t| * (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t)≤R)
    (hmap : R+B*A+A^2≤2*k*A) (hlip : B+2*A<2*k) :
    Nonempty (NativeExactMode M m a b A) := by
  have hs (t : ℝ) (ht : t∈Icc a b) := native_cyl_coeff_smooth M m t
    (hdom t ht).1 (hdom t ht).2.ne'
  obtain ⟨f,g,hf,hg',hfs,hgs,hfz,_,herr,hdf,hode,hamp⟩ :=
    exists_cylindrical_mode hab hk hA hB hR (M.cylDrift (m 0) (m 1)) (M.cylQuad (m 0) (m 1))
      (nativeRadialDrift M) (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2.1)
      (fun t ht => (hs t ht).2.2) hg hd hres hmap hlip a
  exact ⟨⟨f,g,hf,hg',hfs,hgs,hfz,fun t ht => (herr t ht).1,
    fun t ht => (herr t ht).2,hdf,hode,hamp⟩⟩

/-- Late actual supercritical modes exist on their full moving intervals,
with bounded logarithmic correction, domination and a common positive
decay-rate reversal. -/
theorem superNative_exact_modes_eventually (M : DegenerateHorizonModelOpData)
    (htwist : 1<M.twistRatioSq) :
    ∃ L ρ h κ A : ℝ, 0<L ∧ Real.exp L<ρ ∧ 0<h ∧ h<L/4 ∧ 0<κ ∧ 0<A ∧
      ∀ᶠ n in atTop,
        Nonempty (NativeExactMode M (superMode M L ρ n)
          (superTime L n-L-h) (superTime L n+h) A) ∧
        (∀ s∈Icc (-L-h) h, κ*superScale ρ n≤
          nativeGap M (superMode M L ρ n) (superTime L n+s)) ∧
        (∀ s∈Icc (-h) h, κ*superScale ρ n≤
          nativeGap M (superMode M L ρ n) (superTime L n+s)-
          nativeGap M (superMode M L ρ (n+1)) (superTime L n+s)) := by
  obtain ⟨L,ρ,h,c,hL,hρ,hh,hhL,hc,hgaps⟩ := superMode_native_gap_eventually M htwist
  let κ := c/2
  have hκ : 0<κ := by dsimp [κ]; positivity
  obtain ⟨B,hB,hbounds⟩ := superNative_symbol_bounds M hL hρ (l := -L-h) (u := h) (by linarith)
  have hdom := superNative_domain_eventually M hL (l := -L-h) (u := h) (by linarith)
  let R0 := B+(B+2*B^2)/(2*κ)+2*B^2
  have hR0 : 0≤R0 := by dsimp [R0]; positivity
  let A := (R0+1)/κ
  have hA : 0<A := by dsimp [A]; positivity
  have hAN : κ*A=R0+1 := by dsimp [A]; field_simp [hκ.ne']
  have hρ1 : 1<ρ := (Real.one_lt_exp_iff.mpr hL).trans hρ
  have hlarge : Tendsto (superScale ρ) atTop atTop := by
    exact tendsto_pow_atTop_atTop_of_one_lt hρ1
  have hmap := hlarge.eventually_ge_atTop (B*A+A^2)
  have hlip := hlarge.eventually_gt_atTop ((B+2*A)/(2*κ))
  refine ⟨L,ρ,h,κ,A,hL,hρ,hh,hhL,hκ,hA,?_⟩
  filter_upwards [hgaps,hbounds,hdom,hmap,hlip] with n hn hbounds hdom hmap hlip
  let N := superScale ρ n
  have hN : 0<N := by dsimp [N,superScale]; positivity
  let t₀ := superTime L n
  let a := t₀-L-h
  let b := t₀+h
  let m := superMode M L ρ n
  have hconv (t : ℝ) (ht : t∈Icc a b) : t-t₀∈Icc (-L-h) h ∧ t=t₀+(t-t₀) := by
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by ring⟩
  refine ⟨?_,hn.1,hn.2⟩
  apply exists_native_exact_mode M m (k := κ*N) (B := B) (R := R0*N)
    (by linarith) (mul_pos hκ hN) hA.le (by linarith) (mul_nonneg hR0 hN.le)
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    exact hdom _ hs
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    exact hn.1 _ hs
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    exact (hbounds _ hs).2.2.2.2
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    have hb := hbounds _ hs
    exact superNative_residual_bound M m hB hN hκ (hdom _ hs).1 (hdom _ hs).2.ne'
      (hn.1 _ hs) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
  · change B*A+A^2≤N at hmap
    calc
      R0*N+B*A+A^2≤(R0+1)*N := by linarith
      _ = κ*A*N := by rw [hAN]
      _ ≤ 2*(κ*N)*A := by nlinarith [mul_nonneg (mul_nonneg hκ.le hN.le) hA.le]
  · exact (div_lt_iff₀ (by positivity : 0<2*κ)).mp hlip |>.trans_eq (by ring)

/-- Rounded modes in the critical example, normalized by their genuine
angular-frequency scale. -/
def criticalNormed (Ω₁ Ω₂ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  normalizedRounded (criticalFrequency n)
    (shiftedCenter (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)
      ((33/8:ℝ)*(criticalRadialScale n)^2))

theorem criticalRadial_limit : Tendsto criticalRadialScale atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)

theorem criticalNormed_limit (Ω₁ Ω₂ : ℝ) (i : Fin 2) :
    Tendsto (fun n => criticalNormed Ω₁ Ω₂ n i) atTop
      (𝓝 (perpendicularPair Ω₁ Ω₂ i)) := by
  let Ω := omegaPair Ω₁ Ω₂
  let e := perpendicularPair Ω₁ Ω₂
  let v := fun n => shiftedCenter Ω e ((33/8:ℝ)*(criticalRadialScale n)^2)
  have hN (n : ℕ) : 0<criticalFrequency n := by unfold criticalFrequency; positivity [(criticalRadialScale_mem n).1]
  have hv : Tendsto (fun n => v n i) atTop (𝓝 (e i)) := by
    have h := ((criticalRadial_limit.pow 2).const_mul (33/8:ℝ)).mul_const (Ω i)
      |>.div_const (dot2 Ω Ω)
    have h' := (tendsto_const_nhds (x := e i) (f := atTop (α := ℕ))).sub h
    simpa [v,shiftedCenter] using h'
  have herr : Tendsto (fun n => criticalNormed Ω₁ Ω₂ n i-v n i) atTop (𝓝 0) := by
    apply tendsto_by_abs_error (E := fun n => (criticalRadialScale n)^3/2)
    · simpa using (criticalRadial_limit.pow 3).div_const (2:ℝ)
    · intro n
      have hid : (criticalRadialScale n)^3/2=1/(2*criticalFrequency n) := by
        unfold criticalFrequency
        field_simp [(criticalRadialScale_mem n).1.ne']
      rw [sub_zero,hid]
      exact normalizedRounded_error (hN n) _ _
  simpa using herr.add hv

theorem criticalPhase_limit (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0) :
    Tendsto (fun n => dot2 (omegaPair Ω₁ Ω₂) (criticalNormed Ω₁ Ω₂ n)/
      (criticalRadialScale n)^2) atTop (𝓝 (-(33/8:ℝ))) := by
  let Ω := omegaPair Ω₁ Ω₂
  let e := perpendicularPair Ω₁ Ω₂
  let v := fun n => shiftedCenter Ω e ((33/8:ℝ)*(criticalRadialScale n)^2)
  have hN (n : ℕ) : 0<criticalFrequency n := by unfold criticalFrequency; positivity [(criticalRadialScale_mem n).1]
  apply tendsto_by_abs_error (E := fun n => ((|Ω 0|+|Ω 1|)/2)*criticalRadialScale n)
  · simpa using criticalRadial_limit.const_mul ((|Ω 0|+|Ω 1|)/2)
  · intro n
    have hr := (criticalRadialScale_mem n).1
    have heq : dot2 Ω (v n)= -((33/8:ℝ)*(criticalRadialScale n)^2) :=
      dot_shiftedCenter Ω e _ (omegaPair_pos hΩ).ne' (pair_orthogonal Ω₁ Ω₂)
    change |dot2 Ω (criticalNormed Ω₁ Ω₂ n)/(criticalRadialScale n)^2-(-(33/8:ℝ))|≤_
    rw [show dot2 Ω (criticalNormed Ω₁ Ω₂ n)/(criticalRadialScale n)^2-(-(33/8:ℝ))=
      (dot2 Ω (criticalNormed Ω₁ Ω₂ n)-dot2 Ω (v n))/(criticalRadialScale n)^2 by
        rw [heq]; field_simp [hr.ne'],
      abs_div,abs_of_pos (sq_pos_of_pos hr)]
    have hb := (div_le_div_iff_of_pos_right (sq_pos_of_pos hr)).2
      (normalizedRounded_dot_error (hN n) (v n) Ω)
    exact hb.trans_eq (by unfold criticalFrequency; field_simp [hr.ne'])

theorem criticalTime_eq_super (n : ℕ) : criticalTime n=superTime (Real.log 2) n := by
  induction n with
  | zero => simp [criticalTime,criticalRadialScale,superTime]
  | succ n ih => rw [criticalTime_succ,ih]; simp [superTime,Nat.cast_add,add_mul]

theorem criticalModel_native_domain_eventually (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0)
    {l u : ℝ} (hlu : l≤u) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    ∀ᶠ n in atTop, ∀ s∈Icc l u,
      Real.exp (-(criticalTime n+s))∈Ioo (-M.r₀) M.r₀ ∧
      0<M.a (Real.exp (-(criticalTime n+s))) := by
  intro M
  simpa only [criticalTime_eq_super] using
    superNative_domain_eventually M (Real.log_pos (by norm_num : (1:ℝ)<2)) hlu

private theorem affine_critical_b_deriv (C E : ℝ) (r : ℝ) :
    deriv (fun x => ((1+x)/C)*E) r=E/C := by
  simp [div_eq_mul_inv,mul_comm]

theorem criticalModel3_native_deriv_eq (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0) (n : ℕ) (s : ℝ) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    let m := criticalMode Ω₁ Ω₂ n
    let z := criticalNormed Ω₁ Ω₂ n
    let r := criticalRadialScale n
    let Ω := omegaPair Ω₁ Ω₂
    let e := perpendicularPair Ω₁ Ω₂
    M.cylDriftDeriv (m 0) (m 1) (criticalTime n+s)/(criticalFrequency n*r)=
      Real.exp s*(dot2 Ω z/r^2)-Real.exp (-s)*(dot2 e z/dot2 e e) := by
  intro M m z r Ω e
  have hr := (criticalRadialScale_mem n).1
  have hDen : dot2 e e=Ω₁^2+Ω₂^2 := by
    simp [e,dot2,perpendicularPair]; ring
  unfold DegenerateHorizonModelOpData.cylDriftDeriv
  rw [criticalTime_exp,criticalTime_exp_neg,hDen]
  simp only [M,criticalModel3,m,z,r,Ω,e,criticalMode,criticalNormed,normalizedRounded,
    dot2,omegaPair,perpendicularPair,Matrix.cons_val_zero,Matrix.cons_val_one,
    div_one,one_pow,deriv_const,add_zero,affine_critical_b_deriv]
  field_simp [hr.ne']
  ring

theorem criticalModel3_native_quad_deriv_zero (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0)
    (n : ℕ) (s : ℝ) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    let m := criticalMode Ω₁ Ω₂ n
    M.cylQuadDeriv (m 0) (m 1) (criticalTime n+s)=0 := by
  simp [DegenerateHorizonModelOpData.cylQuadDeriv,criticalModel3]

theorem criticalRadial_eq_super (n : ℕ) : criticalRadialScale n=superRadial (Real.log 2) n := by
  simp [criticalRadialScale,superRadial,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]

theorem critNormalizedDrift_phase (Ω e : Fin 2 → ℝ) (r s : ℝ) (hr : 0<r) :
    let w := normalizedRounded (1/r^3) (shiftedCenter Ω e ((33/8:ℝ)*r^2))
    critNormalizedDrift Ω e r s =
      Real.exp s*(dot2 Ω w/r^2)*r+(1+r*Real.exp (-s))*(dot2 e w/dot2 e e) := by
  intro w
  change dot2 (fun i => Real.exp s/r*Ω i+((1+r*Real.exp (-s))/dot2 e e)*e i) w = _
  unfold dot2
  field_simp [hr.ne']
  ring

theorem criticalNative_symbol_bounds (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0)
    {l u : ℝ} (hlu : l≤u) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    ∃ B : ℝ, 1≤B ∧ ∀ᶠ n in atTop, ∀ s∈Icc l u,
      let t := criticalTime n+s
      let m := criticalMode Ω₁ Ω₂ n
      let N := criticalFrequency n
      let r := criticalRadialScale n
      |M.cylDrift (m 0) (m 1) t|≤B*N ∧
      |M.cylDriftDeriv (m 0) (m 1) t|≤B*N*r ∧
      |M.cylQuad (m 0) (m 1) t|≤B*N^2 ∧
      M.cylQuadDeriv (m 0) (m 1) t=0 ∧
      |nativeRadialDrift M t|≤B := by
  intro M
  let J := Icc l u
  let r := criticalRadialScale
  let N := criticalFrequency
  let Ω := omegaPair Ω₁ Ω₂
  let e := perpendicularPair Ω₁ Ω₂
  let z := criticalNormed Ω₁ Ω₂
  let m := criticalMode Ω₁ Ω₂
  have hJ : IsCompact J := isCompact_Icc
  have hJn : J.Nonempty := nonempty_Icc.mpr hlu
  have he : 0<dot2 e e := perpendicularPair_pos hΩ
  have hr (n : ℕ) : 0<r n := (criticalRadialScale_mem n).1
  have hN (n : ℕ) : 0<N n := by unfold N criticalFrequency; positivity [hr n]
  have hR : TendstoUniformlyOn (fun n s => r n*Real.exp (-s)) (fun _ => 0) atTop J := by
    simpa only [r,criticalRadial_eq_super] using
      superRadial_uniform (Real.log_pos (by norm_num : (1:ℝ)<2)) hlu
  have hZ (i : Fin 2) := criticalNormed_limit Ω₁ Ω₂ i
  have hdotE : Tendsto (fun n => dot2 e (z n)/dot2 e e) atTop (𝓝 1) := by
    have h := (((hZ 0).const_mul (e 0)).add ((hZ 1).const_mul (e 1))).div_const (dot2 e e)
    change Tendsto (fun n => dot2 e (z n)/dot2 e e) atTop (𝓝 (dot2 e e/dot2 e e)) at h
    rw [div_self he.ne'] at h
    exact h
  have hdotZ : Tendsto (fun n => dot2 (z n) (z n)/dot2 e e) atTop (𝓝 1) := by
    have h := (((hZ 0).mul (hZ 0)).add ((hZ 1).mul (hZ 1))).div_const (dot2 e e)
    change Tendsto (fun n => dot2 (z n) (z n)/dot2 e e) atTop (𝓝 (dot2 e e/dot2 e e)) at h
    rw [div_self he.ne'] at h
    exact h
  have hE := uniform_mul_compact hJ hJn Real.continuous_exp.continuousOn
    continuous_const.continuousOn (uniform_of_fixed Real.exp)
    (uniform_constant_seq (J := J) (criticalPhase_limit Ω₁ Ω₂ hΩ))
  have hE' := uniform_mul_compact hJ hJn
    (show ContinuousOn (fun s => Real.exp s*(-(33/8:ℝ))) J from
      (Real.continuous_exp.mul continuous_const).continuousOn)
    continuous_const.continuousOn hE (uniform_constant_seq (J := J) criticalRadial_limit)
  have hB := uniform_mul_compact hJ hJn
    (show ContinuousOn (fun _ : ℝ => (1:ℝ)+0) J from continuous_const.continuousOn)
    continuous_const.continuousOn ((uniform_of_fixed (J := J) (fun _ => (1:ℝ))).add hR)
    (uniform_constant_seq (J := J) hdotE)
  have hD : TendstoUniformlyOn (fun n s => M.cylDrift (m n 0) (m n 1) (criticalTime n+s)/N n)
      (fun _ => 1) atTop J := by
    have h := hE'.add hB
    convert h using 1
    · funext n s
      rw [show M=criticalModel3 Ω₁ Ω₂ hΩ from rfl,show m=criticalMode Ω₁ Ω₂ from rfl,
        show N=criticalFrequency from rfl,criticalModel3_normalized_drift,critNormalizedDrift_phase
          _ _ _ _ (hr n)]
      rfl
    · funext s
      simp
  have hQ : TendstoUniformlyOn (fun n s => M.cylQuad (m n 0) (m n 1) (criticalTime n+s)/(N n)^2)
      (fun _ => 1) atTop J := by
    have h := uniform_constant_seq (J := J) hdotZ
    convert h using 1
    · funext n s
      rw [show M=criticalModel3 Ω₁ Ω₂ hΩ from rfl,show m=criticalMode Ω₁ Ω₂ from rfl,
        show N=criticalFrequency from rfl,criticalModel3_normalized_quad]
      rfl
  have hE2 := uniform_mul_compact hJ hJn
    (Real.continuous_exp.comp continuous_id.neg).continuousOn continuous_const.continuousOn
    (uniform_of_fixed (fun s => Real.exp (-s))) (uniform_constant_seq (J := J) hdotE)
  have hD' : TendstoUniformlyOn (fun n s => M.cylDriftDeriv (m n 0) (m n 1)
      (criticalTime n+s)/(N n*r n))
      (fun s => -(33/8:ℝ)*Real.exp s-Real.exp (-s)) atTop J := by
    convert hE.sub hE2 using 1
    · funext n s
      exact criticalModel3_native_deriv_eq Ω₁ Ω₂ hΩ n s
    · funext s
      simp
      ring
  have hd : TendstoUniformlyOn (fun n s => nativeRadialDrift M (criticalTime n+s))
      (fun _ => 0) atTop J := by
    have heq : (fun n s => nativeRadialDrift M (criticalTime n+s))=(fun (_ : ℕ) (_ : ℝ) => 0) := by
      funext n s
      simp [nativeRadialDrift,M,criticalModel3]
    rw [heq]
    exact uniform_of_fixed _
  obtain ⟨B,hB,hBD',_⟩ := continuousOn_common_bound hJ hJn
    ((continuous_const.mul Real.continuous_exp).sub
      (Real.continuous_exp.comp continuous_id.neg)).continuousOn
    (continuous_const.continuousOn (f := fun _ : ℝ => (1:ℝ)))
  let C := B+2
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  have h1 := uniform_eventually_bound hD (B := 1) (fun _ _ => by simp)
  have h2 := uniform_eventually_bound hD' hBD'
  have h3 := uniform_eventually_bound hQ (B := 1) (fun _ _ => by simp)
  have h4 := uniform_eventually_bound hd (B := 0) (fun _ _ => by simp)
  filter_upwards [h1,h2,h3,h4] with n hn1 hn2 hn3 hn4
  intro s hs
  have a := hn1 s hs
  have b := hn2 s hs
  have c := hn3 s hs
  have d := hn4 s hs
  rw [abs_div,abs_of_pos (hN n),div_le_iff₀ (hN n)] at a
  rw [abs_div,abs_of_pos (mul_pos (hN n) (hr n)),div_le_iff₀ (mul_pos (hN n) (hr n))] at b
  rw [abs_div,abs_of_pos (pow_pos (hN n) 2),div_le_iff₀ (pow_pos (hN n) 2)] at c
  refine ⟨a.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (hN n).le),
    b.trans ?_, c.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)),
    criticalModel3_native_quad_deriv_zero Ω₁ Ω₂ hΩ n s, d.trans (by dsimp [C]; linarith)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (mul_pos (hN n) (hr n)).le

/-- At the critical ratio, the small derivative of the true drift
compensates the degenerating characteristic discriminant. -/
theorem criticalNative_residual_bound (M : DegenerateHorizonModelOpData)
    (m : Fin 2 → ℤ) {t B N r κ : ℝ} (hB : 1≤B) (hN : 0<N) (hr : 0<r) (hr1 : r≤1) (hκ : 0<κ)
    (hdom : Real.exp (-t)∈Ioo (-M.r₀) M.r₀) (ha : M.a (Real.exp (-t))≠0)
    (hg : κ*N*Real.sqrt r≤nativeGap M m t)
    (hD : |M.cylDrift (m 0) (m 1) t|≤B*N)
    (hD' : |M.cylDriftDeriv (m 0) (m 1) t|≤B*N*r)
    (hQ : |M.cylQuad (m 0) (m 1) t|≤B*N^2)
    (hQ' : M.cylQuadDeriv (m 0) (m 1) t=0)
    (hd : |nativeRadialDrift M t|≤B) :
    |deriv (M.cylDrift (m 0) (m 1)) t|+|deriv (nativeGap M m) t|+
      |nativeRadialDrift M t| * (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t)≤
      (B+B^2/κ+2*B^2)*N := by
  have hx := Real.sqrt_pos.mpr hr
  have hx1 : Real.sqrt r≤1 := by simpa using Real.sqrt_le_sqrt hr1
  have hkp := (mul_pos (mul_pos hκ hN) hx).trans_le hg
  have hKup := nativeGap_upper M m hB hN hQ
  have hK' : |deriv (nativeGap M m) t|≤B^2/κ*N := by
    rw [nativeGap_deriv M m t hdom ha hkp,hQ',zero_sub,abs_div,abs_neg,
      abs_of_pos (by positivity : 0<2*nativeGap M m t)]
    have hnum : |2*M.cylDrift (m 0) (m 1) t*M.cylDriftDeriv (m 0) (m 1) t|
        ≤ 2*(B*N)*(B*N*r) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      gcongr
    calc
      _ ≤ (2*(B*N)*(B*N*r))/(2*(κ*N*Real.sqrt r)) :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hg (by norm_num))).trans
          (div_le_div_of_nonneg_right hnum (by positivity))
      _ = B^2/κ*N*Real.sqrt r := by
        field_simp [hκ.ne',hN.ne',hx.ne']
        nlinarith [Real.sq_sqrt hr.le]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hx1
  have hderD := (M.hasDerivAt_cylDrift_and_cylQuad hdom ha (m 0) (m 1)).1.deriv
  rw [hderD]
  have hprod : |nativeRadialDrift M t| *
      (|M.cylDrift (m 0) (m 1) t|+nativeGap M m t)≤2*B^2*N := by
    calc
      _ ≤ B*(B*N+B*N) := mul_le_mul hd (add_le_add hD hKup) (by positivity) (by positivity)
      _ = _ := by ring
  linarith [hD'.trans (mul_le_of_le_one_right (by positivity) hr1),hK',hprod]

def criticalCorrectionScale (n : ℕ) : ℝ := 1/(criticalRadialScale n)^2

theorem criticalCorrectionScale_pos (n : ℕ) : 0<criticalCorrectionScale n := by
  unfold criticalCorrectionScale
  positivity [(criticalRadialScale_mem n).1]

theorem critical_scales_sqrt (n : ℕ) :
    let x := Real.sqrt (criticalRadialScale n)
    criticalCorrectionScale n=1/x^4 ∧ criticalFrequency n=1/x^6 ∧ criticalGapScale n=1/x^5 := by
  intro x
  have hr := (criticalRadialScale_mem n).1
  have hx : 0<x := Real.sqrt_pos.mpr hr
  have hxx : x^2=criticalRadialScale n := Real.sq_sqrt hr.le
  rw [criticalCorrectionScale,criticalFrequency,criticalGapScale,← hxx,Real.sqrt_sq hx.le]
  change 1/(x^2)^2=1/x^4 ∧ 1/(x^2)^3=1/x^6 ∧ x/(x^2)^3=1/x^5
  refine ⟨by ring,by ring,?_⟩
  field_simp [hx.ne']

theorem criticalRiccati_window {R B κ : ℝ} (hκ : 0<κ) :
    ∀ᶠ n in atTop,
      R*criticalFrequency n+B*criticalCorrectionScale n+(criticalCorrectionScale n)^2≤
        2*(κ*criticalGapScale n)*criticalCorrectionScale n ∧
      B+2*criticalCorrectionScale n<2*(κ*criticalGapScale n) := by
  let x := fun n => Real.sqrt (criticalRadialScale n)
  have hzero : Tendsto x atTop (𝓝 0) := by
    simpa [x,Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp criticalRadial_limit)
  have h1 : Tendsto (fun n => R*(x n)^3+B*(x n)^5+x n) atTop (𝓝 0) := by
    simpa using (((hzero.pow 3).const_mul R).add ((hzero.pow 5).const_mul B)).add hzero
  have h2 : Tendsto (fun n => B*(x n)^5+2*x n) atTop (𝓝 0) := by
    simpa using ((hzero.pow 5).const_mul B).add (hzero.const_mul (2:ℝ))
  filter_upwards [h1.eventually_lt_const (show 0<2*κ by positivity),
    h2.eventually_lt_const (show 0<2*κ by positivity)] with n hn1 hn2
  have hx : 0<x n := Real.sqrt_pos.mpr (criticalRadialScale_mem n).1
  obtain ⟨hA,hN,hS⟩ := critical_scales_sqrt n
  change criticalCorrectionScale n=1/(x n)^4 at hA
  change criticalFrequency n=1/(x n)^6 at hN
  change criticalGapScale n=1/(x n)^5 at hS
  rw [hA,hN,hS]
  constructor
  · apply le_of_lt
    apply (mul_lt_mul_iff_of_pos_right (pow_pos hx 9)).mp
    calc
      _ = R*(x n)^3+B*(x n)^5+x n := by field_simp [hx.ne']
      _ < 2*κ := hn1
      _ = _ := by field_simp [hx.ne']
  · apply (mul_lt_mul_iff_of_pos_right (pow_pos hx 5)).mp
    calc
      _ = B*(x n)^5+2*x n := by field_simp [hx.ne']
      _ < 2*κ := hn2
      _ = _ := by field_simp [hx.ne']

theorem criticalNative_exact_modes_eventually (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    let L := Real.log 2
    ∃ h κ : ℝ, 0<h ∧ h<L/4 ∧ 0<κ ∧
      ∀ᶠ n in atTop,
        Nonempty (NativeExactMode M (criticalMode Ω₁ Ω₂ n)
          (criticalTime n-L-h) (criticalTime n+h) (criticalCorrectionScale n)) ∧
        (∀ s∈Icc (-L-h) h, κ*criticalGapScale n≤
          nativeGap M (criticalMode Ω₁ Ω₂ n) (criticalTime n+s)) ∧
        (∀ s∈Icc (-h) h, κ*criticalGapScale n≤
          nativeGap M (criticalMode Ω₁ Ω₂ n) (criticalTime n+s)-
          nativeGap M (criticalMode Ω₁ Ω₂ (n+1)) (criticalTime n+s)) := by
  intro M L
  have hL : 0<L := Real.log_pos (by norm_num)
  obtain ⟨h,c,hh,hhL,hc,hg⟩ := criticalModel_native_gap_eventually Ω₁ Ω₂ hΩ
  let κ := c/2
  have hκ : 0<κ := by dsimp [κ]; positivity
  have hlu : -L-h≤h := by linarith
  obtain ⟨B,hB,hbound⟩ := criticalNative_symbol_bounds Ω₁ Ω₂ hΩ hlu
  have hd := criticalModel_native_domain_eventually Ω₁ Ω₂ hΩ hlu
  let R0 := B+B^2/κ+2*B^2
  have hR0 : 0≤R0 := by dsimp [R0]; positivity
  have hwindow := criticalRiccati_window (R := R0) (B := B) hκ
  refine ⟨h,κ,hh,hhL,hκ,?_⟩
  filter_upwards [hg,hbound,hd,hwindow] with n hn hbound hdom hw
  let r := criticalRadialScale n
  let N := criticalFrequency n
  let S := criticalGapScale n
  let A := criticalCorrectionScale n
  have hr := criticalRadialScale_mem n
  have hN : 0<N := by unfold N criticalFrequency; positivity [hr.1]
  have hS := criticalGapScale_pos n
  have hA := criticalCorrectionScale_pos n
  have hSeq : S=N*Real.sqrt r := by unfold S N r criticalGapScale criticalFrequency; ring
  let t₀ := criticalTime n
  let a := t₀-L-h
  let b := t₀+h
  let m := criticalMode Ω₁ Ω₂ n
  have hconv (t : ℝ) (ht : t∈Icc a b) : t-t₀∈Icc (-L-h) h ∧ t=t₀+(t-t₀) := by
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by ring⟩
  refine ⟨?_,hn.1,hn.2⟩
  apply exists_native_exact_mode M m (k := κ*S) (B := B) (R := R0*N)
    (by linarith) (mul_pos hκ hS) hA.le (by linarith) (mul_nonneg hR0 hN.le)
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]; exact hdom _ hs
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]; exact hn.1 _ hs
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]; exact (hbound _ hs).2.2.2.2
  · intro t ht
    obtain ⟨hs,he⟩ := hconv t ht
    rw [he]
    have hgap : κ*N*Real.sqrt r≤nativeGap M m (t₀+(t-t₀)) := by
      rw [mul_assoc,← hSeq]; exact hn.1 _ hs
    have hb := hbound _ hs
    exact criticalNative_residual_bound M m hB hN hr.1 hr.2 hκ
      (hdom _ hs).1 (hdom _ hs).2.ne' hgap hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
  · exact hw.1
  · exact hw.2

namespace NativeExactMode

/-- The exact logarithmic derivative itself obeys the true cylinder Riccati
equation. This follows from the verified second-order mode equation and
nonvanishing, not from an assumed auxiliary solution. -/
theorem g_ode {M : DegenerateHorizonModelOpData} {m : Fin 2 → ℤ} {a b A : ℝ}
    (F : NativeExactMode M m a b A) (t : ℝ) (ht : t∈Ioo a b) :
    HasDerivAt F.g (-(F.g t)^2-((nativeRadialDrift M t:ℂ)-
      2*Complex.I*(M.cylDrift (m 0) (m 1) t:ℂ))*F.g t+
      (M.cylQuad (m 0) (m 1) t:ℂ)) t := by
  have hg : DifferentiableAt ℝ F.g t :=
    (F.smooth_g.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  have hdf : deriv F.f = fun t => F.f t*F.g t := funext fun t => (F.df t).deriv
  have hode := F.ode t ht
  rw [hdf] at hode
  have hei := ((F.df t).mul hg.hasDerivAt).unique hode
  have hge : deriv F.g t=-(F.g t)^2-((nativeRadialDrift M t:ℂ)-
      2*Complex.I*(M.cylDrift (m 0) (m 1) t:ℂ))*F.g t+(M.cylQuad (m 0) (m 1) t:ℂ) := by
    apply mul_left_cancel₀ (F.nonzero_f t)
    linear_combination hei
  rw [← hge]
  exact hg.hasDerivAt

/-- Positive real rescaling preserves the full exact equation and
logarithmic derivative, including all nodal-relevant rates. -/
def rescale {M : DegenerateHorizonModelOpData} {m : Fin 2 → ℤ} {a b A : ℝ}
    (F : NativeExactMode M m a b A) (c : ℝ) (hc : 0<c) : NativeExactMode M m a b A where
  f := fun t => (c:ℂ)*F.f t
  g := F.g
  continuous_f := continuous_const.mul F.continuous_f
  continuous_g := F.continuous_g
  smooth_f := contDiffOn_const.mul F.smooth_f
  smooth_g := F.smooth_g
  nonzero_f := fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (F.nonzero_f t)
  root_error := F.root_error
  rate_error := F.rate_error
  df := by
    intro t
    convert (F.df t).const_mul (c:ℂ) using 1
    ring
  ode := by
    intro t ht
    have hd : deriv (fun x => (c:ℂ)*F.f x)=fun x => (c:ℂ)*deriv F.f x := by
      ext x
      exact (((F.df x).const_mul (c:ℂ)).deriv).trans (by rw [(F.df x).deriv])
    rw [hd]
    convert (F.ode t ht).const_mul (c:ℂ) using 1
    ring
  amplitude := by
    intro t s
    rw [norm_mul,F.amplitude t s,norm_mul]
    ring

end NativeExactMode

/-- An infinite chain of actual native modes, overlapping by a fixed time
width. The large scale has exact geometric growth; all decay and reversal
inequalities refer to the corrected logarithmic derivative. -/
structure NativeModeChain (M : DegenerateHorizonModelOpData) where
  L : ℝ
  h : ℝ
  κ : ℝ
  ρ : ℝ
  L_pos : 0<L
  h_pos : 0<h
  h_small : h<L/4
  κ_pos : 0<κ
  ρ_gt : 1<ρ
  t : ℕ → ℝ
  S : ℕ → ℝ
  A : ℕ → ℝ
  m : ℕ → Fin 2 → ℤ
  time_succ : ∀ n, t (n+1)=t n+L
  scale_pos : ∀ n, 0<S n
  scale_succ : ∀ n, S (n+1)=ρ*S n
  mode : ∀ n, NativeExactMode M (m n) (t n-L-h) (t n+h) (A n)
  frequencyBound : ∃ B P : ℝ, 1≤B ∧ 1≤P ∧ ∀ n i, |(m n i:ℝ)|≤B*P^n
  nonzero_mode : ∀ n, m n 0≠0 ∨ m n 1≠0
  correction : ∀ n, 0≤A n ∧ A n≤(κ/2)*S n
  gap : ∀ n x, x∈Icc (t n-L-h) (t n+h) → κ*S n≤nativeGap M (m n) x
  domain : ∀ n x, x∈Icc (t n-L-h) (t n+h) →
    Real.exp (-x)∈Ioo (-M.r₀) M.r₀ ∧ 0<M.a (Real.exp (-x))
  decay : ∀ n x, x∈Icc (t n-L-h) (t n+h) →
    ((mode n).g x).re≤ -(κ/2)*S n
  reversal : ∀ n x, x∈Icc (t n-h) (t n+h) →
    ((mode n).g x).re+(κ/2)*S n≤((mode (n+1)).g x).re

/-- Normalized convergence to a nonzero direction supplies an eventual
linear frequency bound and rules out the zero mode. -/
theorem actual_frequency_eventually (m : ℕ→Fin 2→ℤ) (N : ℕ→ℝ)
    (e : Fin 2→ℝ) (hN : ∀ n, 0<N n)
    (hZ : ∀ i, Tendsto (fun n => (m n i:ℝ)/N n) atTop (𝓝 (e i)))
    (he : e 0≠0 ∨ e 1≠0) :
    ∃ B : ℝ, 1≤B ∧ ∀ᶠ n in atTop,
      (∀ i, |(m n i:ℝ)|≤B*N n) ∧ (m n 0≠0 ∨ m n 1≠0) := by
  let B := |e 0|+|e 1|+1
  have hB : 1≤B := by dsimp [B]; linarith [abs_nonneg (e 0),abs_nonneg (e 1)]
  refine ⟨B,hB,?_⟩
  have hbound (i : Fin 2) : ∀ᶠ n in atTop, |(m n i:ℝ)|≤B*N n := by
    have h := Metric.tendsto_nhds.mp (hZ i) 1 zero_lt_one
    filter_upwards [h] with n hn
    rw [Real.dist_eq] at hn
    have hb : |(m n i:ℝ)/N n|≤B := by
      calc
        _ = |((m n i:ℝ)/N n-e i)+e i| := by ring_nf
        _ ≤ |(m n i:ℝ)/N n-e i|+|e i| := abs_add_le _ _
        _ ≤ B := by
          have hEi : |e i|≤|e 0|+|e 1| := by
            fin_cases i
            · exact le_add_of_nonneg_right (abs_nonneg _)
            · exact le_add_of_nonneg_left (abs_nonneg _)
          dsimp [B]
          linarith
    rwa [abs_div,abs_of_pos (hN n),div_le_iff₀ (hN n)] at hb
  have hnz (i : Fin 2) (hi : e i≠0) : ∀ᶠ n in atTop, m n i≠0 := by
    have hp := abs_pos.mpr hi
    have h := Metric.tendsto_nhds.mp (hZ i) |e i| hp
    filter_upwards [h] with n hn hm
    rw [Real.dist_eq,hm,Int.cast_zero,zero_div,zero_sub,abs_neg] at hn
    exact (lt_irrefl _ hn)
  have hz : ∀ᶠ n in atTop, m n 0≠0 ∨ m n 1≠0 := by
    rcases he with h|h
    · exact (hnz 0 h).mono fun n hn => Or.inl hn
    · exact (hnz 1 h).mono fun n hn => Or.inr hn
  filter_upwards [hbound 0,hbound 1,hz] with n hn0 hn1 hne
  exact ⟨fun i => by fin_cases i <;> assumption,hne⟩

/-- Discarding finitely many initial intervals makes eventual mode data a
genuine entire chain. The small Riccati correction is absorbed strictly
in both decay and reversal. -/
theorem nativeModeChain_of_eventually (M : DegenerateHorizonModelOpData)
    {L h κ ρ : ℝ} (hL : 0<L) (hh : 0<h) (hhL : h<L/4) (hκ : 0<κ) (hρ : 1<ρ)
    (T S A : ℕ → ℝ) (m : ℕ → Fin 2 → ℤ)
    (hT : ∀ n, T (n+1)=T n+L)
    (hS : ∀ n, 0<S n) (hSrec : ∀ n, S (n+1)=ρ*S n)
    (hmode : ∀ᶠ n in atTop,
      Nonempty (NativeExactMode M (m n) (T n-L-h) (T n+h) (A n)) ∧
      (∀ s∈Icc (-L-h) h, κ*S n≤nativeGap M (m n) (T n+s)) ∧
      (∀ s∈Icc (-h) h, κ*S n≤nativeGap M (m n) (T n+s)-
        nativeGap M (m (n+1)) (T n+s)))
    (hdom : ∀ᶠ n in atTop, ∀ s∈Icc (-L-h) h,
      Real.exp (-(T n+s))∈Ioo (-M.r₀) M.r₀ ∧ 0<M.a (Real.exp (-(T n+s))))
    (hA : ∀ᶠ n in atTop, 0≤A n ∧ A n+A (n+1)≤(κ/2)*S n)
    (hfreq : ∃ B P : ℝ, 1≤B ∧ 1≤P ∧ ∀ᶠ n in atTop,
      (∀ i, |(m n i:ℝ)|≤B*P^n) ∧ (m n 0≠0 ∨ m n 1≠0)) :
    Nonempty (NativeModeChain M) := by
  classical
  obtain ⟨B,P,hB,hP,hfreq⟩ := hfreq
  have hall := (hmode.and (hdom.and hA)).and hfreq
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  let idx := fun n : ℕ => N+n
  have hidx (n : ℕ) : N ≤ idx n := by dsimp [idx]; omega
  have hi (n : ℕ) := (hN (idx n) (hidx n)).1
  have hfr (n : ℕ) := (hN (idx n) (hidx n)).2
  have hi' (n : ℕ) : idx (n+1)=idx n+1 := by simp [idx,Nat.add_assoc]
  let F (n : ℕ) : NativeExactMode M (m (idx n)) (T (idx n)-L-h) (T (idx n)+h) (A (idx n)) :=
    Classical.choice (hi n).1.1
  refine ⟨{
    L := L, h := h, κ := κ, ρ := ρ,
    L_pos := hL, h_pos := hh, h_small := hhL, κ_pos := hκ, ρ_gt := hρ,
    t := fun n => T (idx n), S := fun n => S (idx n), A := fun n => A (idx n),
    m := fun n => m (idx n), time_succ := fun n => by rw [hi',hT],
    scale_pos := fun n => hS (idx n), scale_succ := fun n => by rw [hi',hSrec],
    mode := F, frequencyBound := ?_, nonzero_mode := fun n => (hfr n).2,
    correction := ?_, gap := ?_, domain := ?_, decay := ?_, reversal := ?_ }⟩
  · refine ⟨B*P^N,P,one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hP),hP,?_⟩
    intro n i
    exact ((hfr n).1 i).trans_eq (by simp [idx,pow_add,mul_assoc])
  · intro n
    have hnon := (hi (n+1)).2.2.1
    rw [hi'] at hnon
    exact ⟨(hi n).2.2.1,by linarith [(hi n).2.2.2]⟩
  · intro n x hx
    have hs : x-T (idx n)∈Icc (-L-h) h := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hg := (hi n).1.2.1 _ hs
    rw [show T (idx n)+(x-T (idx n))=x by ring] at hg
    exact hg
  · intro n x hx
    have hs : x-T (idx n)∈Icc (-L-h) h := by exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have he : T (idx n)+(x-T (idx n))=x := by ring
    have hd := (hi n).2.1 _ hs
    rwa [he] at hd
  · intro n x hx
    have hs : x-T (idx n)∈Icc (-L-h) h := by exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have he : T (idx n)+(x-T (idx n))=x := by ring
    have hgap := (hi n).1.2.1 _ hs
    rw [he] at hgap
    have herr := abs_le.mp ((F n).rate_error x hx)
    have hbound := (hi n).2.2.2
    have hnon := (hi (n+1)).2.2.1
    rw [hi'] at hnon
    linarith [herr.2,hbound,hnon]
  · intro n x hx
    have hs : x-T (idx n)∈Icc (-h) h := by exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have he : T (idx n)+(x-T (idx n))=x := by ring
    have hgap := (hi n).1.2.2 _ hs
    rw [he,← hi'] at hgap
    have hx1 : x∈Icc (T (idx n)-L-h) (T (idx n)+h) :=
      ⟨by linarith [hx.1],hx.2⟩
    have hsucc : T (idx (n+1))=T (idx n)+L := by rw [hi',hT]
    have hx2 : x∈Icc (T (idx (n+1))-L-h) (T (idx (n+1))+h) :=
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have he1 := abs_le.mp ((F n).rate_error x hx1)
    have he2 := abs_le.mp ((F (n+1)).rate_error x hx2)
    have hbound := (hi n).2.2.2
    rw [← hi'] at hbound
    linarith [he1.2,he2.1,hbound]

namespace NativeModeChain

variable {M : DegenerateHorizonModelOpData}

theorem time_eq (C : NativeModeChain M) (n : ℕ) :
    C.t n=C.t 0+(n:ℝ)*C.L := by
  induction n with
  | zero => simp
  | succ n ih => rw [C.time_succ,ih]; push_cast; ring

theorem scale_eq (C : NativeModeChain M) (n : ℕ) :
    C.S n=C.S 0*C.ρ^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [C.scale_succ,ih,pow_succ]; ring

/-- Unique positive relative amplitude synchronization across each adjacent
overlap, starting with coefficient one. -/
def weight (C : NativeModeChain M) : ℕ → ℝ
  | 0 => 1
  | n+1 => C.weight n * ‖(C.mode n).f (C.t n)‖ / ‖(C.mode (n+1)).f (C.t n)‖

theorem weight_pos (C : NativeModeChain M) (n : ℕ) : 0<C.weight n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight]
    exact div_pos (mul_pos ih (norm_pos_iff.mpr ((C.mode n).nonzero_f _)))
      (norm_pos_iff.mpr ((C.mode (n+1)).nonzero_f _))

def aligned (C : NativeModeChain M) (n : ℕ) :
    NativeExactMode M (C.m n) (C.t n-C.L-C.h) (C.t n+C.h) (C.A n) :=
  (C.mode n).rescale (C.weight n) (C.weight_pos n)

theorem aligned_sync (C : NativeModeChain M) (n : ℕ) :
    ‖(C.aligned n).f (C.t n)‖=‖(C.aligned (n+1)).f (C.t n)‖ := by
  have h := norm_ne_zero_iff.mpr ((C.mode (n+1)).nonzero_f (C.t n))
  simp only [aligned,NativeExactMode.rescale,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (C.weight_pos _)]
  rw [weight,div_mul_cancel₀ _ h]

theorem aligned_dominance (C : NativeModeChain M) (n : ℕ) :
    (∀ x∈Icc (C.t n-C.h) (C.t n),
      ‖(C.aligned (n+1)).f x‖≤‖(C.aligned n).f x‖*
      Real.exp (-(C.κ/2)*C.S n*(C.t n-x))) ∧
    (∀ x∈Icc (C.t n) (C.t n+C.h),
      ‖(C.aligned n).f x‖≤‖(C.aligned (n+1)).f x‖*
      Real.exp (-(C.κ/2)*C.S n*(x-C.t n))) := by
  have h := mode_switch_dominance (a := C.t n-C.h) (b := C.t n+C.h) (t₀ := C.t n)
    (δ := (C.κ/2)*C.S n) (by constructor <;> linarith [C.h_pos])
    (Complex.continuous_re.comp (C.aligned n).continuous_g) (Complex.continuous_re.comp (C.aligned (n+1)).continuous_g)
    (fun x hx => C.reversal n x hx)
    (C.aligned n).amplitude (C.aligned (n+1)).amplitude (C.aligned_sync n)
  simpa only [neg_mul] using h

theorem aligned_decay (C : NativeModeChain M) (n : ℕ) {x y : ℝ}
    (hx : C.t n-C.L-C.h≤x) (hy : y≤C.t n+C.h) (hxy : x≤y) :
    ‖(C.aligned n).f y‖≤‖(C.aligned n).f x‖*
      Real.exp (-(C.κ/2)*C.S n*(y-x)) := by
  rw [(C.aligned n).amplitude x y]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hcont := (Complex.continuous_re.comp (C.aligned n).continuous_g).intervalIntegrable (μ := volume) x y
  have h := intervalIntegral.integral_mono_on hxy hcont
    (continuous_const.intervalIntegrable x y) (fun t ht => C.decay n t ⟨hx.trans ht.1,ht.2.trans hy⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  simpa [Function.comp_def,mul_comm] using h

theorem aligned_center_decay (C : NativeModeChain M) (n : ℕ) :
    ‖(C.aligned (n+1)).f (C.t (n+1))‖≤‖(C.aligned n).f (C.t n)‖*
      Real.exp (-(C.κ/2)*C.S (n+1)*C.L) := by
  have ht := C.time_succ n
  have h := C.aligned_decay (n+1) (x := C.t n) (y := C.t (n+1))
    (by linarith [C.h_pos]) (by linarith [C.h_pos]) (by linarith [C.L_pos])
  have he : C.t (n+1)-C.t n=C.L := by linarith
  rwa [he,← C.aligned_sync n] at h

/-- A single exponential at the growing gap scale bounds every later
synchronized center amplitude. -/
theorem aligned_center_superDecay (C : NativeModeChain M) (n : ℕ) :
    ‖(C.aligned (n+1)).f (C.t (n+1))‖≤‖(C.aligned 0).f (C.t 0)‖*
      Real.exp (-(C.κ/2)*C.S (n+1)*C.L) := by
  have hle (n : ℕ) : ‖(C.aligned n).f (C.t n)‖≤‖(C.aligned 0).f (C.t 0)‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      exact ((C.aligned_center_decay n).trans
        (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
          (by nlinarith [mul_pos (mul_pos C.κ_pos (C.scale_pos (n+1))) C.L_pos])))).trans ih
  exact (C.aligned_center_decay n).trans (mul_le_mul_of_nonneg_right (hle n) (Real.exp_pos _).le)

end NativeModeChain

theorem supercritical_native_chain (M : DegenerateHorizonModelOpData) (htwist : 1<M.twistRatioSq) :
    Nonempty (NativeModeChain M) := by
  obtain ⟨L,ρ,h,κ,A,hL,hρ,hh,hhL,hκ,hA,hmode⟩ := superNative_exact_modes_eventually M htwist
  have hρ1 : 1<ρ := (Real.one_lt_exp_iff.mpr hL).trans hρ
  apply nativeModeChain_of_eventually M hL hh hhL hκ hρ1
    (superTime L) (superScale ρ) (fun _ => A) (superMode M L ρ)
  · intro n
    simp [superTime,Nat.cast_add,add_mul]
  · intro n; unfold superScale; positivity
  · intro n; simp [superScale,pow_succ,mul_comm]
  · exact hmode
  · exact superNative_domain_eventually M hL (by linarith)
  · have h := (tendsto_pow_atTop_atTop_of_one_lt hρ1).eventually_ge_atTop (4*A/κ)
    filter_upwards [h] with n hn
    refine ⟨hA.le,?_⟩
    have hh := (div_le_iff₀ hκ).mp hn
    dsimp [superScale]
    linarith
  · have he : perpendicularPair M.Ω₁ M.Ω₂ 0≠0 ∨ perpendicularPair M.Ω₁ M.Ω₂ 1≠0 := by
      rcases M.nonzero_Ω with h|h
      · exact Or.inr h
      · exact Or.inl (neg_ne_zero.mpr h)
    obtain ⟨B,hB,hf⟩ := actual_frequency_eventually (superMode M L ρ) (superScale ρ)
      (perpendicularPair M.Ω₁ M.Ω₂) (fun n => by unfold superScale; positivity)
      (superNormed_limit M hL hρ) he
    exact ⟨B,ρ,hB,hρ1.le,hf⟩

theorem criticalCorrectionScale_succ (n : ℕ) :
    criticalCorrectionScale (n+1)=4*criticalCorrectionScale n := by
  unfold criticalCorrectionScale criticalRadialScale
  rw [pow_succ]
  ring

theorem critical_mode_relative_correction (n : ℕ) :
    criticalCorrectionScale n=criticalGapScale n*Real.sqrt (criticalRadialScale n) := by
  unfold criticalCorrectionScale criticalGapScale
  have hr := (criticalRadialScale_mem n).1
  field_simp [hr.ne']
  nlinarith [Real.sq_sqrt hr.le]

theorem criticalFrequency_eq_pow (n : ℕ) : criticalFrequency n=(8:ℝ)^n := by
  unfold criticalFrequency criticalRadialScale
  rw [← pow_mul, Nat.mul_comm, pow_mul, one_div, ← inv_pow]
  norm_num

theorem critical_native_chain (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁≠0 ∨ Ω₂≠0) :
    Nonempty (NativeModeChain (criticalModel3 Ω₁ Ω₂ hΩ)) := by
  let M := criticalModel3 Ω₁ Ω₂ hΩ
  let L := Real.log 2
  let ρ := 8/Real.sqrt 2
  have hL : 0<L := Real.log_pos (by norm_num)
  have hρ : 1<ρ := by
    unfold ρ
    rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  obtain ⟨h,κ,hh,hhL,hκ,hmode⟩ := criticalNative_exact_modes_eventually Ω₁ Ω₂ hΩ
  apply nativeModeChain_of_eventually M hL hh hhL hκ hρ criticalTime criticalGapScale
    criticalCorrectionScale (criticalMode Ω₁ Ω₂)
    criticalTime_succ criticalGapScale_pos criticalGapScale_succ hmode
  · exact criticalModel_native_domain_eventually Ω₁ Ω₂ hΩ (by linarith)
  · have hzero : Tendsto (fun n => Real.sqrt (criticalRadialScale n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp criticalRadial_limit
    have h0 := hzero.eventually_lt_const (show 0<κ/10 by positivity)
    filter_upwards [h0] with n hn
    refine ⟨(criticalCorrectionScale_pos n).le,?_⟩
    rw [criticalCorrectionScale_succ,critical_mode_relative_correction]
    have hS := criticalGapScale_pos n
    nlinarith [mul_le_mul_of_nonneg_left hn.le hS.le]
  · have he : perpendicularPair Ω₁ Ω₂ 0≠0 ∨ perpendicularPair Ω₁ Ω₂ 1≠0 := by
      rcases hΩ with h|h
      · exact Or.inr h
      · exact Or.inl (neg_ne_zero.mpr h)
    obtain ⟨B,hB,hf⟩ := actual_frequency_eventually (criticalMode Ω₁ Ω₂) criticalFrequency
      (perpendicularPair Ω₁ Ω₂) (fun n => by unfold criticalFrequency; positivity [(criticalRadialScale_mem n).1])
      (criticalNormed_limit Ω₁ Ω₂) he
    exact ⟨B,8,hB,by norm_num,by simpa only [criticalFrequency_eq_pow] using hf⟩

/-- Native angular phase as a continuous linear map, preserving the actual
integer torus frequencies. -/
def phaseAngle (m : Fin 2 → ℤ) : Vec3 →L[ℝ] ℝ :=
  (m 0:ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3) +
    (m 1:ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)

def phaseFactor (m : Fin 2 → ℤ) (z : Vec3) : ℂ :=
  Complex.exp ((phaseAngle m z:ℂ)*Complex.I)

def nativeWave (m : Fin 2 → ℤ) (F : ℝ → ℂ) (z : Vec3) : ℝ :=
  (F (z 0)*phaseFactor m z).re

theorem phaseFactor_norm (m : Fin 2 → ℤ) (z : Vec3) : ‖phaseFactor m z‖=1 := by
  simp [phaseFactor,Complex.norm_exp,Complex.mul_re]

theorem phaseAngle_eq (m : Fin 2 → ℤ) (z : Vec3) :
    phaseAngle m z=(m 0:ℝ)*z 1+(m 1:ℝ)*z 2 := by
  simp [phaseAngle,EuclideanSpace.proj]

theorem nativeWave_periodic (m : Fin 2 → ℤ) (F : ℝ → ℂ) : IsPeriodicT2_3 (nativeWave m F) := by
  intro r φ₁ φ₂
  have h1 : phaseFactor m (mkVec3 r (φ₁+2*Real.pi) φ₂)=phaseFactor m (mkVec3 r φ₁ φ₂) := by
    unfold phaseFactor
    rw [phaseAngle_eq,phaseAngle_eq]
    change Complex.exp (((m 0:ℝ)*(φ₁+2*Real.pi)+(m 1:ℝ)*φ₂:ℝ)*Complex.I)=
      Complex.exp (((m 0:ℝ)*φ₁+(m 1:ℝ)*φ₂:ℝ)*Complex.I)
    push_cast
    rw [show (((m 0:ℂ)*((φ₁:ℂ)+2*Real.pi)+(m 1:ℂ)*φ₂))*Complex.I=
      ((m 0:ℂ)*φ₁+(m 1:ℂ)*φ₂)*Complex.I+(m 0:ℂ)*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have h2 : phaseFactor m (mkVec3 r φ₁ (φ₂+2*Real.pi))=phaseFactor m (mkVec3 r φ₁ φ₂) := by
    unfold phaseFactor
    rw [phaseAngle_eq,phaseAngle_eq]
    change Complex.exp (((m 0:ℝ)*φ₁+(m 1:ℝ)*(φ₂+2*Real.pi):ℝ)*Complex.I)=
      Complex.exp (((m 0:ℝ)*φ₁+(m 1:ℝ)*φ₂:ℝ)*Complex.I)
    push_cast
    rw [show (((m 0:ℂ)*φ₁+(m 1:ℂ)*((φ₂:ℂ)+2*Real.pi)))*Complex.I=
      ((m 0:ℂ)*φ₁+(m 1:ℂ)*φ₂)*Complex.I+(m 1:ℂ)*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  constructor
  · unfold nativeWave
    rw [h1]
    rfl
  · unfold nativeWave
    rw [h2]
    rfl

theorem nativeWave_contDiffAt (m : Fin 2 → ℤ) {F : ℝ → ℂ} {z : Vec3}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (z 0)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (nativeWave m F) z := by
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec3 => w 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffAt
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) (phaseFactor m) z := by
    unfold phaseFactor
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (phaseAngle m w:ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (phaseAngle m).contDiff.contDiffAt
    exact (hc.mul contDiffAt_const).cexp
  exact Complex.reCLM.contDiff.contDiffAt.comp z ((hF.comp z hP).mul hA)

/-- Take a native coordinate derivative by differentiating the genuine
complex Fourier lift before taking the real part. -/
def wavePartial (m : Fin 2 → ℤ) (i : Fin 3) (F : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((basisVec3 i) 0:ℂ)*deriv F r + (phaseAngle m (basisVec3 i):ℂ)*Complex.I*F r

theorem nativeWave_pderiv (m : Fin 2 → ℤ) (i : Fin 3) {F : ℝ → ℂ} {z : Vec3}
    (hF : DifferentiableAt ℝ F (z 0)) :
    pderiv3 i (nativeWave m F) z=nativeWave m (wavePartial m i F) z := by
  let P : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)
  have hF' : HasDerivAt F (deriv F (P z)) (P z) := by
    rw [show P z=z 0 from rfl]
    exact hF.hasDerivAt
  have h1 := hF'.hasFDerivAt.comp z P.hasFDerivAt
  have h2a := Complex.ofRealCLM.hasFDerivAt.comp z (phaseAngle m).hasFDerivAt
  have h2 := (h2a.mul_const Complex.I).cexp
  have h3 := Complex.reCLM.hasFDerivAt.comp z (h1.mul h2)
  have h4 := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 i)) h3.fderiv
  change fderiv ℝ (nativeWave m F) z (basisVec3 i)=_ at h4
  change fderiv ℝ (nativeWave m F) z (basisVec3 i)=_
  rw [h4]
  simp [nativeWave,wavePartial,phaseFactor,P,Algebra.smul_def]
  ring_nf

theorem wavePartial_zero (m : Fin 2 → ℤ) (F : ℝ → ℂ) :
    wavePartial m 0 F=deriv F := by
  funext r
  simp [wavePartial,phaseAngle_eq,basisVec3,EuclideanSpace.single]

theorem wavePartial_one (m : Fin 2 → ℤ) (F : ℝ → ℂ) :
    wavePartial m 1 F=fun r => (m 0:ℂ)*Complex.I*F r := by
  funext r
  simp [wavePartial,phaseAngle_eq,basisVec3,EuclideanSpace.single]

theorem wavePartial_two (m : Fin 2 → ℤ) (F : ℝ → ℂ) :
    wavePartial m 2 F=fun r => (m 1:ℂ)*Complex.I*F r := by
  funext r
  simp [wavePartial,phaseAngle_eq,basisVec3,EuclideanSpace.single]

theorem wavePartial_smooth (m : Fin 2 → ℤ) (i : Fin 3) {F : ℝ → ℂ} {r : ℝ}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F r) : ContDiffAt ℝ (⊤ : ℕ∞) (wavePartial m i F) r := by
  unfold wavePartial
  exact (contDiffAt_const.mul (hF.derivWithin (by simp))).add (contDiffAt_const.mul hF)

theorem nativeWave_pderiv2 (m : Fin 2 → ℤ) (i j : Fin 3)
    {F : ℝ → ℂ} {z : Vec3}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (z 0)) :
    pderiv3 i (pderiv3 j (nativeWave m F)) z =
      nativeWave m (wavePartial m i (wavePartial m j F)) z := by
  have hF1 : ContDiffAt ℝ 1 F (z 0) := hF.of_le (by simp)
  have hloc := hF1.eventually (by simp)
  have hp : pderiv3 j (nativeWave m F)=ᶠ[𝓝 z] nativeWave m (wavePartial m j F) := by
    have hP : Continuous (fun w : Vec3 => w 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
    filter_upwards [hP.continuousAt.tendsto.eventually hloc] with w hw
    exact nativeWave_pderiv m j (hw.differentiableAt (by simp))
  have heq : pderiv3 i (pderiv3 j (nativeWave m F)) z=
      pderiv3 i (nativeWave m (wavePartial m j F)) z := by
    change fderiv ℝ _ _ _=fderiv ℝ _ _ _
    rw [hp.fderiv_eq]
  rw [heq]
  exact nativeWave_pderiv m i ((wavePartial_smooth m j hF).differentiableAt (by simp))

/-- Exact radial ordinary differential expression of the original frozen
operator on integer Fourier mode (m). -/
def radialOperator (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    (F : ℝ → ℂ) (r : ℝ) : ℂ :=
  (M.a r*r^2:ℝ)*(deriv (deriv F) r)+
    2*Complex.I*(((M.Ω₁+r*M.b₁ r)*(m 0:ℝ)+(M.Ω₂+r*M.b₂ r)*(m 1:ℝ)):ℝ)*deriv F r+
    (M.c₀ r*r:ℝ)*deriv F r-
    (∑ i : Fin 2, ∑ j : Fin 2, (M.γInv r i j*(m i:ℝ)*(m j:ℝ):ℝ))*F r

theorem nativeWave_applyP0 (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    {F : ℝ → ℂ} {z : Vec3} (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (z 0)) :
    M.applyP0 (nativeWave m F) z=nativeWave m (radialOperator M m F) z := by
  unfold DegenerateHorizonModelOpData.applyP0
  simp only [Fin.sum_univ_two,Fin.isValue]
  rw [nativeWave_pderiv2 m 0 0 hF,nativeWave_pderiv2 m 1 0 hF,
    nativeWave_pderiv2 m 2 0 hF,
    nativeWave_pderiv2 m (0:Fin 2).succ (0:Fin 2).succ hF,
    nativeWave_pderiv2 m (0:Fin 2).succ (1:Fin 2).succ hF,
    nativeWave_pderiv2 m (1:Fin 2).succ (0:Fin 2).succ hF,
    nativeWave_pderiv2 m (1:Fin 2).succ (1:Fin 2).succ hF,
    nativeWave_pderiv m 0 (hF.differentiableAt (by simp))]
  simp only [show (0:Fin 2).succ=(1:Fin 3) by decide,show (1:Fin 2).succ=(2:Fin 3) by decide,
    wavePartial_zero,wavePartial_one,wavePartial_two]
  simp [radialOperator,nativeWave,Fin.sum_univ_two,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

namespace NativeExactMode

variable {M : DegenerateHorizonModelOpData} {m : Fin 2 → ℤ} {a b A : ℝ}

def radial (F : NativeExactMode M m a b A) (r : ℝ) : ℂ := F.f (-Real.log r)

def wave (F : NativeExactMode M m a b A) : Vec3 → ℝ := nativeWave m F.radial

theorem wave_periodic (F : NativeExactMode M m a b A) : IsPeriodicT2_3 F.wave :=
  nativeWave_periodic m F.radial

theorem radial_smooth (F : NativeExactMode M m a b A) {r : ℝ}
    (hr : 0<r) (ht : -Real.log r∈Ioo a b) :
    ContDiffAt ℝ (⊤ : ℕ∞) F.radial r :=
  (F.smooth_f.contDiffAt (isOpen_Ioo.mem_nhds ht)).comp r
    ((Real.contDiffAt_log.mpr hr.ne').neg)

theorem wave_smooth (F : NativeExactMode M m a b A) {z : Vec3}
    (hr : 0<z 0) (ht : -Real.log (z 0)∈Ioo a b) :
    ContDiffAt ℝ (⊤ : ℕ∞) F.wave z :=
  nativeWave_contDiffAt m (F.radial_smooth hr ht)

theorem radial_deriv (F : NativeExactMode M m a b A) {r : ℝ} (hr : 0<r) :
    deriv F.radial r= -(deriv F.f (-Real.log r))/(r:ℂ) := by
  have hl := (Real.hasDerivAt_log hr.ne').neg
  have h := (F.df (-Real.log r)).scomp r hl
  change HasDerivAt F.radial _ r at h
  rw [h.deriv,(F.df (-Real.log r)).deriv]
  simp [Algebra.smul_def,div_eq_mul_inv]
  ring

theorem radial_second (F : NativeExactMode M m a b A) {r : ℝ}
    (hr : 0<r) (ht : -Real.log r∈Ioo a b) :
    deriv (deriv F.radial) r =
      (deriv (deriv F.f) (-Real.log r)+deriv F.f (-Real.log r))/(r:ℂ)^2 := by
  let t := -Real.log r
  have hl := (Real.hasDerivAt_log hr.ne').neg
  have hd : HasDerivAt (deriv F.f) (deriv (deriv F.f) t) t := by
    have h := F.ode t ht
    rw [h.deriv]; exact h
  have hcomp := hd.scomp r hl
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).inv hrC
  have h := (hcomp.neg.mul hinv)
  have heq : (fun s => -(deriv F.f (-Real.log s))*(s:ℂ)⁻¹)=ᶠ[𝓝 r] deriv F.radial := by
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [F.radial_deriv hs,div_eq_mul_inv]
  change HasDerivAt (fun s => -(deriv F.f (-Real.log s))*(s:ℂ)⁻¹) _ r at h
  have h' := h.congr_of_eventuallyEq heq.symm
  rw [h'.deriv]
  simp [Algebra.smul_def,t]
  field_simp [hrC]

theorem radialOperator_zero (F : NativeExactMode M m a b A) {r : ℝ}
    (hr : 0<r) (ha : M.a r≠0) (ht : -Real.log r∈Ioo a b) :
    radialOperator M m F.radial r=0 := by
  let t := -Real.log r
  have he1 : Real.exp (-t)=r := by dsimp [t]; rw [neg_neg,Real.exp_log hr]
  have he2 : Real.exp t=1/r := by dsimp [t]; rw [Real.exp_neg,Real.exp_log hr,one_div]
  have hODE := (F.ode t ht).deriv
  unfold nativeRadialDrift DegenerateHorizonModelOpData.cylDrift
    DegenerateHorizonModelOpData.cylQuad at hODE
  rw [he1,he2] at hODE
  unfold radialOperator
  rw [F.radial_second hr ht,F.radial_deriv hr]
  change _=0
  rw [show -Real.log r=t from rfl, hODE]
  simp only [radial,t,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_intCast,Complex.ofReal_one]
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have haC : (M.a r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha
  field_simp [hrC,haC]
  ring

theorem wave_solves (F : NativeExactMode M m a b A) {z : Vec3} (hr : 0<z 0)
    (ha : M.a (z 0)≠0) (ht : -Real.log (z 0)∈Ioo a b) :
    M.applyP0 F.wave z=0 := by
  rw [wave,nativeWave_applyP0 M m (F.radial_smooth hr ht)]
  simp [nativeWave,F.radialOperator_zero hr ha ht]

end NativeExactMode

/-- Smoothness of the actual degenerate model operator on a region
where its coefficient functions are smooth. -/
theorem native_applyP0_smooth (M : DegenerateHorizonModelOpData) {U : Set Vec3}
    (hU : IsOpen U) (hr : ∀ z∈U, z 0∈Ioo (-M.r₀) M.r₀)
    {f : Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (M.applyP0 f) U := by
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffOn
  have hA := M.smooth_a.comp hR hr
  have hB₁ := M.smooth_b₁.comp hR hr
  have hB₂ := M.smooth_b₂.comp hR hr
  have hc := M.smooth_c₀.comp hR hr
  have hG (i j : Fin 2) := (M.smooth_γInv i j).comp hR hr
  have hD (i : Fin 3) := contDiffOn_pderiv3 hU hf i
  have hDD (i j : Fin 3) := contDiffOn_pderiv3 hU (hD j) i
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec3 => ∑ i : Fin 2, ∑ j : Fin 2, M.γInv (z 0) i j*
        pderiv3 i.succ (pderiv3 j.succ f) z) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hG i j).mul (hDD i.succ j.succ)
  unfold DegenerateHorizonModelOpData.applyP0
  exact (((((hA.mul (hR.pow 2)).mul (hDD 0 0)).add
    ((contDiffOn_const.mul (contDiffOn_const.add (hR.mul hB₁))).mul (hDD 1 0))).add
    ((contDiffOn_const.mul (contDiffOn_const.add (hR.mul hB₂))).mul (hDD 2 0))).add
    ((hc.mul hR).mul (hD 0))).add hsum

theorem native_carre_smooth (M : DegenerateHorizonModelOpData) {U : Set Vec3}
    (hU : IsOpen U) (hr : ∀ z∈U, z 0∈Ioo (-M.r₀) M.r₀)
    {f g : Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (M.carreDuChamp f g) U := by
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffOn
  have hA := M.smooth_a.comp hR hr
  have hB₁ := M.smooth_b₁.comp hR hr
  have hB₂ := M.smooth_b₂.comp hR hr
  have hG (i j : Fin 2) := (M.smooth_γInv i j).comp hR hr
  have hD (i : Fin 3) := contDiffOn_pderiv3 hU hf i
  have hE (i : Fin 3) := contDiffOn_pderiv3 hU hg i
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec3 => ∑ i : Fin 2, ∑ j : Fin 2, M.γInv (z 0) i j*
        pderiv3 i.succ f z*pderiv3 j.succ g z) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((hG i j).mul (hD i.succ)).mul (hE j.succ)
  unfold DegenerateHorizonModelOpData.carreDuChamp
  have h00 := ((hA.mul (hR.pow 2)).mul (hD 0)).mul (hE 0)
  have h01 := ((contDiffOn_const (c := M.Ω₁)).add (hR.mul hB₁)).mul (((hD 0).mul (hE 1)).add ((hD 1).mul (hE 0)))
  have h02 := ((contDiffOn_const (c := M.Ω₂)).add (hR.mul hB₂)).mul (((hD 0).mul (hE 2)).add ((hD 2).mul (hE 0)))
  exact ((h00.add h01).add h02).add hsum

def nodalCut (x : ℝ) : ℝ := 1-Real.smoothTransition ((16*x^2-1)/3)

theorem nodalCut_smooth : ContDiff ℝ (⊤ : ℕ∞) nodalCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const _))

theorem nodalCut_val (x : ℝ) : nodalCut x∈Icc (0:ℝ) 1 := by
  unfold nodalCut
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),by linarith [Real.smoothTransition.nonneg ((16*x^2-1)/3)]⟩

theorem nodalCut_one {x : ℝ} (hx : |x|≤1/4) : nodalCut x=1 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  unfold nodalCut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem nodalCut_zero {x : ℝ} (hx : 1/2≤|x|) : nodalCut x=0 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hx 2
  rw [sq_abs] at h
  unfold nodalCut
  rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self]

def outerQuot (x : ℝ) : ℝ := (1-nodalCut x)/x

theorem outerQuot_mul (x : ℝ) : outerQuot x*x=1-nodalCut x := by
  by_cases hx : x=0
  · subst x
    simp [outerQuot,nodalCut_one (by norm_num : |(0:ℝ)|≤1/4)]
  · unfold outerQuot
    field_simp [hx]

theorem outerQuot_smooth : ContDiff ℝ (⊤ : ℕ∞) outerQuot := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have h : ∀ᶠ y : ℝ in 𝓝 0, |y|<1/4 := by
      have h := (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.eventually_lt_const
        (show |(0:ℝ)|<1/4 by norm_num)
      exact h
    filter_upwards [h] with y hy
    simp [outerQuot,nodalCut_one hy.le]
  · exact (contDiffAt_const.sub nodalCut_smooth.contDiffAt).div contDiffAt_id hx

/-- The completely division-by-node-free correction of the frozen real
operator. Division at a zero of the principal symbol is harmless because
the nodal cutoff vanishes on an entire neighborhood of such a point. -/
def nodalH (M : DegenerateHorizonModelOpData) (A F : Vec3 → ℝ) (z : Vec3) : ℝ :=
  -(nodalCut (F z)*M.applyP0 (fun y => A y*F y) z)/
    (2*A z*M.carreDuChamp F F z)

def nodalU (M : DegenerateHorizonModelOpData) (A F : Vec3 → ℝ) (z : Vec3) : ℝ :=
  A z*F z*(1+nodalH M A F z*F z)

def nodalW (M : DegenerateHorizonModelOpData) (A F : Vec3 → ℝ) (z : Vec3) : ℝ :=
  let H := nodalH M A F;
  -(outerQuot (F z)*M.applyP0 (fun y => A y*F y) z+
    2*A z*H z*M.applyP0 F z+
    F z*M.applyP0 (fun y => A y*H y) z+
    4*M.carreDuChamp (fun y => A y*H y) F z)/(A z*(1+H z*F z))

theorem nodalH_smooth (M : DegenerateHorizonModelOpData) {U : Set Vec3}
    (hU : IsOpen U) (hr : ∀ z∈U, z 0∈Ioo (-M.r₀) M.r₀)
    {A F : Vec3 → ℝ} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hApos : ∀ z∈U, 0<A z)
    (hP : ∀ z∈U, |F z|≤1/2 → 0<M.carreDuChamp F F z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nodalH M A F) U := by
  intro z hz
  by_cases h : |F z|≤1/2
  · have hE := native_applyP0_smooth M hU hr (hA.mul hF)
    have hp := native_carre_smooth M hU hr hF hF
    apply ContDiffAt.contDiffWithinAt
    unfold nodalH
    exact (((nodalCut_smooth.contDiffAt.comp z (hF.contDiffAt (hU.mem_nhds hz))).mul
      (hE.contDiffAt (hU.mem_nhds hz))).neg).div
      ((contDiffAt_const.mul (hA.contDiffAt (hU.mem_nhds hz))).mul (hp.contDiffAt (hU.mem_nhds hz)))
      (mul_ne_zero (mul_ne_zero (by norm_num) (hApos z hz).ne') (hP z hz h).ne')
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hc : Tendsto (fun w => |F w|) (𝓝 z) (𝓝 |F z|) :=
      (hF.contDiffAt (hU.mem_nhds hz)).continuousAt.abs
    filter_upwards [hc.eventually (lt_mem_nhds (lt_of_not_ge h))] with w hw
    simp [nodalH,nodalCut_zero hw.le]

theorem nodalH_identity (M : DegenerateHorizonModelOpData) {A F : Vec3 → ℝ} {z : Vec3}
    (hA : 0<A z) (hP : |F z|≤1/2 → 0<M.carreDuChamp F F z) :
    nodalCut (F z)*M.applyP0 (fun y => A y*F y) z+
      2*A z*nodalH M A F z*M.carreDuChamp F F z=0 := by
  by_cases hz : |F z|≤1/2
  · unfold nodalH
    field_simp [hA.ne',(hP hz).ne']
    ring
  · simp [nodalH,nodalCut_zero (lt_of_not_ge hz).le]

theorem nodalH_small (M : DegenerateHorizonModelOpData) {A F : Vec3 → ℝ} {z : Vec3}
    (hA : 0<A z) (hP : |F z|≤1/2 → 0<M.carreDuChamp F F z)
    (hE : |F z|≤1/2 → |M.applyP0 (fun y => A y*F y) z|≤A z*M.carreDuChamp F F z) :
    |nodalH M A F z*F z|≤1/4 := by
  by_cases hz : |F z|≤1/2
  · have hp := hP hz
    have hb : |nodalH M A F z|≤1/2 := by
      unfold nodalH
      have hp2 : 0<2*A z*M.carreDuChamp F F z := by positivity
      rw [abs_div,abs_neg,abs_mul,abs_of_nonneg (nodalCut_val _).1,abs_of_pos hp2,
        div_le_iff₀ hp2]
      have h1 := mul_le_of_le_one_left (abs_nonneg (M.applyP0 (fun y => A y*F y) z)) (nodalCut_val (F z)).2
      linarith [h1,hE hz]
    rw [abs_mul]
    exact (mul_le_mul hb hz (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · simp [nodalH,nodalCut_zero (lt_of_not_ge hz).le]

/-- Exact smooth local real nodal patch, with the small denominator
certified strictly positive throughout the region. -/
theorem native_nodal_patch (M : DegenerateHorizonModelOpData) {U : Set Vec3}
    (hU : IsOpen U) (hr : ∀ z∈U, z 0∈Ioo (-M.r₀) M.r₀)
    {A F : Vec3 → ℝ} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hApos : ∀ z∈U, 0<A z)
    (hP : ∀ z∈U, |F z|≤1/2 → 0<M.carreDuChamp F F z)
    (hE : ∀ z∈U, |F z|≤1/2 → |M.applyP0 (fun y => A y*F y) z|≤A z*M.carreDuChamp F F z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nodalU M A F) U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (nodalW M A F) U ∧
    (∀ z∈U, M.applyP0 (nodalU M A F) z+nodalW M A F z*nodalU M A F z=0) ∧
    (∀ z∈U, 3/4≤1+nodalH M A F z*F z) := by
  have hH := nodalH_smooth M hU hr hA hF hApos hP
  have hsmall (z : Vec3) (hz : z∈U) : 3/4≤1+nodalH M A F z*F z := by
    have h := (abs_le.mp (nodalH_small M (hApos z hz) (hP z hz) (hE z hz))).1
    linarith
  have hne (z : Vec3) (hz : z∈U) : 1+nodalH M A F z*F z≠0 := by linarith [hsmall z hz]
  have hAH := hA.mul hH
  have hQE := (outerQuot_smooth.contDiffOn.comp hF (mapsTo_univ _ _)).mul
    (native_applyP0_smooth M hU hr (hA.mul hF))
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => 1+nodalH M A F z*F z) U :=
    contDiffOn_const.add (hH.mul hF)
  refine ⟨(hA.mul hF).mul hprod,?_,?_,hsmall⟩
  · unfold nodalW
    refine ((((hQE.add (((contDiffOn_const.mul hA).mul hH).mul
      (native_applyP0_smooth M hU hr hF))).add
      (hF.mul (native_applyP0_smooth M hU hr hAH))).add
      (contDiffOn_const.mul (native_carre_smooth M hU hr hAH hF))).neg).div
      (hA.mul hprod) (fun z hz => mul_ne_zero (hApos z hz).ne' (hne z hz))
  · exact M.nodal_singularity_removal_applyP0_identity hU hr hA hF hH
      (fun z hz => (hApos z hz).ne') hne
      (fun z hz => nodalH_identity M (hApos z hz) (hP z hz))
      (fun z _ => (outerQuot_mul (F z)).symm)

/-- A convenient all-order zero extension criterion. The proof is a
genuine Fréchet smoothness bootstrap at every point of the degenerate
hypersurface; pointwise decay of the function alone would not suffice. -/
theorem smooth_flat_zero_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r₀ : ℝ} (hr₀ : 0<r₀) (f : Vec3 → F)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelPosSlab3 r₀))
    (hzero : ∀ z, z 0≤0 → f z=0)
    (hjets : ∀ k : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ z∈modelPosSlab3 r₀,
      ‖iteratedFDeriv ℝ k f z‖≤B*(z 0)^2) :
    ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀) := by
  classical
  let U := modelSlab3 r₀
  let V := modelPosSlab3 r₀
  have hU : IsOpen U := isOpen_modelSlab3 r₀
  have hV : IsOpen V := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
  let J (k : ℕ) (z : Vec3) : ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec3) F :=
    if 0<z 0 then iteratedFDeriv ℝ k f z else 0
  have hpos (k : ℕ) (z : Vec3) (hz : 0<z 0) :
      J k=ᶠ[𝓝 z] iteratedFDeriv ℝ k f := by
    have hc : Continuous (fun w : Vec3 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
    filter_upwards [hc.continuousAt.tendsto.eventually (lt_mem_nhds hz)] with w hw
    simp [J,hw]
  have hneg (k : ℕ) (z : Vec3) (hz : z 0<0) :
      J k=ᶠ[𝓝 z] fun _ => 0 := by
    have hc : Continuous (fun w : Vec3 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
    filter_upwards [hc.continuousAt.tendsto.eventually (gt_mem_nhds hz)] with w hw
    simp [J,not_lt_of_ge hw.le]
  have hzero_der (k : ℕ) (z : Vec3) (hz : z 0=0) :
      HasFDerivAt (J k) (0 : Vec3 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec3) F) z := by
    obtain ⟨B,hB,hB'⟩ := hjets k
    have hB0 : ∀ᶠ w in 𝓝 z, ‖J k w‖≤B*‖w-z‖^2 := by
      have hzU : z∈U := by change z 0<r₀; rw [hz]; exact hr₀
      filter_upwards [hU.mem_nhds hzU] with w hw
      have hcoord : |w 0|≤‖w-z‖ := by
        have h := PiLp.norm_apply_le (w-z) (0:Fin 3)
        simpa [Real.norm_eq_abs,hz] using h
      by_cases hp : 0<w 0
      · have hwV : w∈V := ⟨hp,hw⟩
        have heq : J k w=iteratedFDeriv ℝ k f w := by simp [J,hp]
        rw [heq]
        exact (hB' _ hwV).trans (mul_le_mul_of_nonneg_left
          (by rw [← sq_abs (w 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2) hB)
      · simp [J,hp]
        positivity
    have hBig : (J k) =O[𝓝 z] (fun w => ‖w-z‖^2) :=
      Asymptotics.IsBigO.of_bound B (hB0.mono fun w hw => by simpa [abs_of_nonneg (sq_nonneg ‖w-z‖)] using hw)
    have hLittle : (fun w : Vec3 => ‖w-z‖^2) =o[𝓝 z] (fun w => w-z) := by
      have htend : Tendsto (fun w : Vec3 => w-z) (𝓝 z) (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr tendsto_id
      exact (Asymptotics.isLittleO_norm_pow_id (E' := Vec3) (n := 2) (by omega)).comp_tendsto htend
    apply HasFDerivAt.of_isLittleO
    simpa [J,hz] using hBig.trans_isLittleO hLittle
  have hder (k : ℕ) (z : Vec3) (hz : z∈U) :
      HasFDerivAt (J k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Vec3) F (J (k+1) z)) z := by
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Vec3) F).toContinuousLinearEquiv.toContinuousLinearMap
    change HasFDerivAt (J k) (L (J (k+1) z)) z
    rcases lt_trichotomy (z 0) 0 with hn|hn|hp
    · have hd : HasFDerivAt (J k) 0 z :=
        (hasFDerivAt_const (𝕜 := ℝ) (0:ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec3) F) z).congr_of_eventuallyEq
          (hneg k z hn)
      rw [show J (k+1) z=0 by simp [J,not_lt_of_ge hn.le],L.map_zero]
      exact hd
    · rw [show J (k+1) z=0 by simp [J,hn],L.map_zero]
      exact hzero_der k z hn
    · have hzV : z∈V := ⟨hp,hz⟩
      have hs := hf.contDiffAt (hV.mem_nhds hzV)
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z :=
        (hs.iteratedFDeriv_right (i := k) (m := 1) (by simp)).differentiableAt (by simp)
      have hd' := hd.hasFDerivAt.congr_of_eventuallyEq (hpos k z hp)
      rw [fderiv_iteratedFDeriv] at hd'
      simpa [J,L,hp,Function.comp_def] using hd'
  have hEq (k : ℕ) : ∀ z∈U, iteratedFDeriv ℝ k f z=J k z := by
    induction k with
    | zero =>
      intro z hz
      by_cases hp : 0<z 0
      · simp [J,hp]
      · rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,hzero z (le_of_not_gt hp)]
        have hh : J 0 z=0 := by simp [J,hp]
        rw [hh]
        exact (continuousMultilinearCurryFin0 ℝ Vec3 F).symm.map_zero
    | succ k ih =>
      intro z hz
      have heq : iteratedFDeriv ℝ k f=ᶠ[𝓝 z] J k := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact ih w hw
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,heq.fderiv_eq,(hder k z hz).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Vec3) F).symm_apply_apply _
  apply contDiffOn_of_differentiableOn (n := ⊤)
  intro k hk z hz
  have heq : iteratedFDerivWithin ℝ k f U =ᶠ[𝓝 z] J k := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (iteratedFDerivWithin_of_isOpen k hU hw).trans (hEq k w hw)
  exact ((hder k z hz).differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt


/-- Uniform all-order bounds on a family of moving open domains. A
polynomial in the exponentially large frequencies has an exponential
bound in the slab index. The auxiliary weight distinguishes bounded
symbols from the superexponentially small switching errors. -/
def JetBoundUpTo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : ℕ → Set E) (f : ℕ → E → F) (w : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ B P : ℝ, 1≤B ∧ 1≤P ∧
    ∀ n z, z∈U n → ∀ j≤k, ‖iteratedFDeriv ℝ j (f n) z‖≤B*P^n*w n

def JetBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : ℕ → Set E) (f : ℕ → E → F) (w : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, JetBoundUpTo U f w k

namespace JetBound

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : ℕ → Set E} {f g : ℕ → E → F} {w : ℕ → ℝ}

theorem mono (hf : JetBound U f w) {V : ℕ → Set E}
    (hUV : ∀ n, V n⊆U n) : JetBound V f w := by
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf k
  exact ⟨B,P,hB,hP,fun n z hz j hj => h n z (hUV n hz) j hj⟩

theorem congr (hf : JetBound U f w) (hfg : ∀ n z, z∈U n → f n=ᶠ[𝓝 z] g n) :
    JetBound U g w := by
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf k
  exact ⟨B,P,hB,hP,fun n z hz j hj => by
    rw [← ((hfg n z hz).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact h n z hz j hj⟩

theorem add_up_to {k : ℕ} (hf : JetBoundUpTo U f w k) (hg : JetBoundUpTo U g w k)
    (hU : ∀ n, IsOpen (U n)) (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n)) (hw : ∀ n, 0≤w n) :
    JetBoundUpTo U (fun n z => f n z+g n z) w k := by
  obtain ⟨B,P,hB,hP,hfB⟩ := hf
  obtain ⟨C,Q,hC,hQ,hgB⟩ := hg
  refine ⟨B+C,max P Q,by linarith,(le_max_left _ _).trans' hP,?_⟩
  intro n z hz j hj
  change ‖iteratedFDeriv ℝ j (f n+g n) z‖≤_
  rw [iteratedFDeriv_add_apply ((hsf n).contDiffAt ((hU n).mem_nhds hz) |>.of_le (by simp))
    ((hsg n).contDiffAt ((hU n).mem_nhds hz) |>.of_le (by simp))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (f n) z‖+‖iteratedFDeriv ℝ j (g n) z‖ := norm_add_le _ _
    _ ≤ B*P^n*w n+C*Q^n*w n := add_le_add (hfB n z hz j hj) (hgB n z hz j hj)
    _ ≤ B*(max P Q)^n*w n+C*(max P Q)^n*w n := by
      have hpowP := pow_le_pow_left₀ (show 0≤P by linarith) (le_max_left P Q) n
      have hpowQ := pow_le_pow_left₀ (show 0≤Q by linarith) (le_max_right P Q) n
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowP (by linarith)) (hw n))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowQ (by linarith)) (hw n))
    _ = _ := by ring

theorem add (hf : JetBound U f w) (hg : JetBound U g w)
    (hU : ∀ n, IsOpen (U n)) (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n)) (hw : ∀ n, 0≤w n) :
    JetBound U (fun n z => f n z+g n z) w :=
  fun k => add_up_to (hf k) (hg k) hU hsf hsg hw

theorem clm (hf : JetBound U f w) (L : F →L[ℝ] G)
    (hU : ∀ n, IsOpen (U n)) (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hw : ∀ n, 0≤w n) : JetBound U (fun n z => L (f n z)) w := by
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf k
  refine ⟨(1+‖L‖)*B,P,by nlinarith [norm_nonneg L],hP,?_⟩
  intro n z hz j hj
  have h1 := L.norm_iteratedFDeriv_comp_left (n := j) ((hsf n).contDiffAt ((hU n).mem_nhds hz) |>.of_le
    (show (j:ℕ∞ω)≤∞ by simp)) (le_refl _)
  change ‖iteratedFDeriv ℝ j (L ∘ f n) z‖≤_
  exact h1.trans ((mul_le_mul_of_nonneg_left (h n z hz j hj) (norm_nonneg L)).trans (by
    have hh := mul_nonneg (mul_nonneg (show 0≤B by linarith) (by positivity : 0≤P^n)) (hw n)
    nlinarith))

theorem fderiv (hf : JetBound U f w) : JetBound U (fun n z => fderiv ℝ (f n) z) w := by
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf (k+1)
  refine ⟨B,P,hB,hP,?_⟩
  intro n z hz j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact h n z hz (j+1) (by omega)

theorem mul_up_to {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → E → A}
    {w v : ℕ → ℝ} {k : ℕ} (hf : JetBoundUpTo U f w k) (hg : JetBoundUpTo U g v k)
    (hU : ∀ n, IsOpen (U n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n))
    (hw : ∀ n, 0≤w n) (hv : ∀ n, 0≤v n) :
    JetBoundUpTo U (fun n z => f n z*g n z) (fun n => w n*v n) k := by
  obtain ⟨B,P,hB,hP,hfB⟩ := hf
  obtain ⟨C,Q,hC,hQ,hgB⟩ := hg
  refine ⟨(2:ℝ)^k*B*C,P*Q,by
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB) hC,
    one_le_mul_of_one_le_of_one_le hP hQ,?_⟩
  intro n z hz j hj
  have hsf' := (hsf n).contDiffAt ((hU n).mem_nhds hz)
  have hsg' := (hsg n).contDiffAt ((hU n).mem_nhds hz)
  have hmul := norm_iteratedFDerivWithin_mul_le (hsf n) (hsg n) (hU n).uniqueDiffOn hz
    (n := j) (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn ((hsf'.mul hsg').of_le (by simp)) hz] at hmul
  calc
    _ ≤ _ := hmul
    _ ≤ ∑ i∈Finset.range (j+1), (j.choose i:ℝ)*(B*P^n*w n)*(C*Q^n*v n) := by
      apply Finset.sum_le_sum
      intro i hi
      have hii : i≤j := by simpa using Finset.mem_range.mp hi
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn (hsf'.of_le (by simp)) hz,
        iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn (hsg'.of_le (by simp)) hz]
      have h1 := hfB n z hz i (hii.trans hj)
      have h2 := hgB n z hz (j-i) ((Nat.sub_le j i).trans hj)
      have hc : 0≤(j.choose i:ℝ) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _) (by positivity [hw n])
    _ = (2:ℝ)^j*(B*P^n*w n)*(C*Q^n*v n) := by
      rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum, Nat.sum_range_choose,Nat.cast_pow]
      norm_num
    _ ≤ _ := by
      have hp : (2:ℝ)^j≤(2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hj
      rw [mul_pow]
      calc
        _ ≤ (2:ℝ)^k*(B*P^n*w n)*(C*Q^n*v n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity [hw n])) (by positivity [hv n])
        _ = _ := by ring

theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → E → A}
    {w v : ℕ → ℝ} (hf : JetBound U f w) (hg : JetBound U g v)
    (hU : ∀ n, IsOpen (U n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n))
    (hw : ∀ n, 0≤w n) (hv : ∀ n, 0≤v n) :
    JetBound U (fun n z => f n z*g n z) (fun n => w n*v n) :=
  fun k => mul_up_to (hf k) (hg k) hU hsf hsg hw hv

end JetBound

namespace NativeExactMode

variable {M : DegenerateHorizonModelOpData} {m : Fin 2 → ℤ} {a b A : ℝ}

theorem amplitude_deriv (F : NativeExactMode M m a b A) (t : ℝ) :
    HasDerivAt (fun s => ‖F.f s‖) (‖F.f t‖*(F.g t).re) t := by
  have hfun := funext (F.amplitude t)
  rw [hfun]
  have hc : Continuous (fun x => (F.g x).re) := Complex.continuous_re.comp F.continuous_g
  have h := ((hc.integral_hasStrictDerivAt t t).hasDerivAt.exp).const_mul ‖F.f t‖
  simpa using h

/-- Unit complex phase of a nonvanishing mode. Its derivative depends only
on the imaginary logarithmic rate, so no reciprocal exponentially small
amplitude is needed for any derivative estimate. -/
def unitPhase (F : NativeExactMode M m a b A) (t : ℝ) : ℂ := F.f t/(‖F.f t‖:ℂ)

theorem unitPhase_norm (F : NativeExactMode M m a b A) (t : ℝ) : ‖F.unitPhase t‖=1 := by
  rw [unitPhase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (F.nonzero_f t))]

theorem unitPhase_smooth (F : NativeExactMode M m a b A) :
    ContDiffOn ℝ (⊤ : ℕ∞) F.unitPhase (Ioo a b) := by
  intro t ht
  have h := F.smooth_f.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hn := ContDiffAt.norm ℂ h (F.nonzero_f t)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (‖F.f s‖:ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t hn
  unfold unitPhase
  simpa only [div_eq_mul_inv] using
    (h.mul (hc.fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (F.nonzero_f t))))).contDiffWithinAt

theorem relative_deriv {m' : Fin 2 → ℤ} {a' b' A' : ℝ}
    (F : NativeExactMode M m a b A) (G : NativeExactMode M m' a' b' A') (t : ℝ) :
    HasDerivAt (fun s => F.f s/(‖G.f s‖:ℂ))
      ((F.f t/(‖G.f t‖:ℂ))*(F.g t-((G.g t).re:ℂ))) t := by
  have hnorm' : HasDerivAt (fun s => (‖G.f s‖:ℂ))
      ((‖G.f t‖:ℂ)*((G.g t).re:ℂ)) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (G.amplitude_deriv t)
    change HasDerivAt (fun s => (‖G.f s‖:ℂ)) _ t at h
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul] using h
  have hne : (‖G.f t‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (G.nonzero_f t))
  have h := (F.df t).div hnorm' hne
  convert h using 1
  field_simp [hne]

theorem unitPhase_deriv (F : NativeExactMode M m a b A) (t : ℝ) :
    HasDerivAt F.unitPhase (F.unitPhase t*(Complex.I*((F.g t).im:ℂ))) t := by
  have h := F.relative_deriv F t
  have hG : F.g t-((F.g t).re:ℂ)=Complex.I*((F.g t).im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [hG] at h
  exact h

/-- Radial phase, of modulus one at every positive physical radius. -/
def unitRadial (F : NativeExactMode M m a b A) (r : ℝ) : ℂ := F.unitPhase (-Real.log r)

def unitWave (F : NativeExactMode M m a b A) : Vec3→ℝ := nativeWave m F.unitRadial

theorem unitRadial_deriv (F : NativeExactMode M m a b A) {r : ℝ} (hr : 0<r) :
    HasDerivAt F.unitRadial (-(F.unitRadial r*(Complex.I*((F.g (-Real.log r)).im:ℂ)))/(r:ℂ)) r := by
  have h := (F.unitPhase_deriv (-Real.log r)).scomp r (Real.hasDerivAt_log hr.ne').neg
  change HasDerivAt F.unitRadial _ r at h
  convert h using 1
  simp [unitRadial,Algebra.smul_def,div_eq_mul_inv]
  ring

theorem unitRadial_norm (F : NativeExactMode M m a b A) (r : ℝ) :
    ‖F.unitRadial r‖=1 := F.unitPhase_norm _

theorem unitWave_periodic (F : NativeExactMode M m a b A) : IsPeriodicT2_3 F.unitWave :=
  nativeWave_periodic m _

theorem unitWave_smooth (F : NativeExactMode M m a b A) {z : Vec3}
    (hr : 0<z 0) (ht : -Real.log (z 0)∈Ioo a b) : ContDiffAt ℝ (⊤ : ℕ∞) F.unitWave z := by
  apply nativeWave_contDiffAt m
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => -Real.log r) (z 0) := (Real.contDiffAt_log.mpr hr.ne').neg
  exact (F.unitPhase_smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)).comp (z 0) hl

theorem unitWave_norm_phase (F : NativeExactMode M m a b A) (z : Vec3) :
    ‖F.unitRadial (z 0)*phaseFactor m z‖=1 := by
  rw [norm_mul,F.unitRadial_norm,phaseFactor_norm,one_mul]

theorem unitWave_pderiv_zero (F : NativeExactMode M m a b A) {z : Vec3} (hr : 0<z 0) :
    pderiv3 0 F.unitWave z=(F.g (-Real.log (z 0))).im/(z 0)*
      (F.unitRadial (z 0)*phaseFactor m z).im := by
  rw [unitWave,nativeWave_pderiv m 0 (F.unitRadial_deriv hr).differentiableAt,wavePartial_zero]
  unfold nativeWave
  rw [(F.unitRadial_deriv hr).deriv]
  simp [div_eq_mul_inv,Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  field_simp [hr.ne']

theorem unitWave_pderiv_one (F : NativeExactMode M m a b A) {z : Vec3} (hr : 0<z 0) :
    pderiv3 1 F.unitWave z= -(m 0:ℝ)*(F.unitRadial (z 0)*phaseFactor m z).im := by
  rw [unitWave,nativeWave_pderiv m 1 (F.unitRadial_deriv hr).differentiableAt,wavePartial_one]
  simp [nativeWave,Complex.mul_re,Complex.mul_im]
  ring

theorem unitWave_pderiv_two (F : NativeExactMode M m a b A) {z : Vec3} (hr : 0<z 0) :
    pderiv3 2 F.unitWave z= -(m 1:ℝ)*(F.unitRadial (z 0)*phaseFactor m z).im := by
  rw [unitWave,nativeWave_pderiv m 2 (F.unitRadial_deriv hr).differentiableAt,wavePartial_two]
  simp [nativeWave,Complex.mul_re,Complex.mul_im]
  ring

/-- Exact principal symbol identity at the dominant unit phase. In the
nodal region its positive term is precisely the actual squared native gap. -/
theorem unitWave_carre (F : NativeExactMode M m a b A) {z : Vec3}
    (hr : 0<z 0) (ha : M.a (z 0)≠0) :
    let t := -Real.log (z 0)
    let η := (F.g t).im
    let D := M.cylDrift (m 0) (m 1) t
    let Q := M.cylQuad (m 0) (m 1) t
    M.carreDuChamp F.unitWave F.unitWave z =
      M.a (z 0)*(F.unitRadial (z 0)*phaseFactor m z).im^2*((η-D)^2+Q-D^2) := by
  intro t η D Q
  have he1 : Real.exp (-t)=z 0 := by dsimp [t]; rw [neg_neg,Real.exp_log hr]
  have he2 : Real.exp t=1/(z 0) := by dsimp [t]; rw [Real.exp_neg,Real.exp_log hr,one_div]
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp only [Fin.sum_univ_two,Fin.isValue,
    show (0:Fin 2).succ=(1:Fin 3) by decide,show (1:Fin 2).succ=(2:Fin 3) by decide]
  rw [F.unitWave_pderiv_zero hr,F.unitWave_pderiv_one hr,F.unitWave_pderiv_two hr]
  dsimp [D,Q,DegenerateHorizonModelOpData.cylDrift,DegenerateHorizonModelOpData.cylQuad]
  rw [he1,he2]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [hr.ne',ha]
  ring

theorem unitWave_nodal_gap (F : NativeExactMode M m a b A) {z : Vec3}
    (hr : 0<z 0) (ha : 0<M.a (z 0))
    (hgap : 0<nativeGap M m (-Real.log (z 0))) (hnod : |F.unitWave z|≤3/4) :
    (7/16:ℝ)*M.a (z 0)*(nativeGap M m (-Real.log (z 0)))^2≤
      M.carreDuChamp F.unitWave F.unitWave z := by
  let p := F.unitRadial (z 0)*phaseFactor m z
  let t := -Real.log (z 0)
  have hnorm := F.unitWave_norm_phase z
  have hnq : p.re^2+p.im^2=1 := by
    change ‖p‖=1 at hnorm
    have h := Complex.normSq_eq_norm_sq p
    rw [hnorm] at h
    simpa [Complex.normSq_apply,pow_two] using h
  have hn : |p.re|≤3/4 := hnod
  have hp : 7/16≤p.im^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg p.re) hn 2
    rw [sq_abs] at h
    nlinarith
  have hgpos : 0<M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2 :=
    Real.sqrt_pos.mp hgap
  have hg : (nativeGap M m t)^2=M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2 :=
    Real.sq_sqrt hgpos.le
  rw [F.unitWave_carre hr ha.ne',show -Real.log (z 0)=t from rfl,hg]
  change (7/16:ℝ)*M.a (z 0)*_≤M.a (z 0)*p.im^2*_
  calc
    _ ≤ M.a (z 0)*p.im^2*(M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2) := by
      rw [mul_comm (7/16:ℝ) (M.a (z 0))]
      gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [sq_nonneg ((F.g t).im-M.cylDrift (m 0) (m 1) t)]

end NativeExactMode

namespace NativeModeChain

variable {M : DegenerateHorizonModelOpData}

theorem time_mono (C : NativeModeChain M) : Monotone C.t := by
  intro n j h
  rw [C.time_eq n,C.time_eq j]
  have hh : (n:ℝ)≤(j:ℝ) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hh C.L_pos.le]

/-- Two separated transition windows; the old mode is switched off
strictly to the right of amplitude synchronization and the new one
switched on strictly to the left. In the middle both are exact modes. -/
def leftRamp (C : NativeModeChain M) (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (4*(t-(C.t n-C.L))/C.h+3)

def rightRamp (C : NativeModeChain M) (n : ℕ) (t : ℝ) : ℝ :=
  1-Real.smoothTransition (4*(t-C.t n)/C.h-2)

def cut (C : NativeModeChain M) (n : ℕ) (t : ℝ) : ℝ :=
  C.leftRamp n t*C.rightRamp n t

theorem leftRamp_zero (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : t≤C.t n-C.L-3*C.h/4) : C.leftRamp n t=0 := by
  unfold leftRamp
  apply Real.smoothTransition.zero_of_nonpos
  have h1 := (div_le_iff₀ C.h_pos).mpr (show 4*(t-(C.t n-C.L))≤(-3)*C.h by linarith)
  linarith

theorem leftRamp_one (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : C.t n-C.L-C.h/2≤t) : C.leftRamp n t=1 := by
  unfold leftRamp
  apply Real.smoothTransition.one_of_one_le
  have h1 := (le_div_iff₀ C.h_pos).mpr (show (-2)*C.h≤4*(t-(C.t n-C.L)) by linarith)
  linarith

theorem rightRamp_zero (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : C.t n+3*C.h/4≤t) : C.rightRamp n t=0 := by
  unfold rightRamp
  have hh := (le_div_iff₀ C.h_pos).mpr (show (3:ℝ)*C.h≤4*(t-C.t n) by linarith)
  rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem rightRamp_one (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : t≤C.t n+C.h/2) : C.rightRamp n t=1 := by
  unfold rightRamp
  rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos,div_le_iff₀ C.h_pos]; linarith),sub_zero]

theorem ramps_smooth (C : NativeModeChain M) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (C.leftRamp n) ∧ ContDiff ℝ (⊤ : ℕ∞) (C.rightRamp n) := by
  exact ⟨Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).add contDiff_const),
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).sub contDiff_const))⟩

theorem cut_smooth (C : NativeModeChain M) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (C.cut n) :=
  (C.ramps_smooth n).1.mul (C.ramps_smooth n).2

theorem cut_zero_left (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : t≤C.t n-C.L-3*C.h/4) : C.cut n t=0 := by
  simp [cut,C.leftRamp_zero n ht]

theorem cut_zero_right (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : C.t n+3*C.h/4≤t) : C.cut n t=0 := by
  simp [cut,C.rightRamp_zero n ht]

theorem cut_one (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (h1 : C.t n-C.L-C.h/2≤t) (h2 : t≤C.t n+C.h/2) : C.cut n t=1 := by
  simp [cut,C.leftRamp_one n h1,C.rightRamp_one n h2]

def cutWave (C : NativeModeChain M) (n : ℕ) (z : Vec3) : ℝ :=
  C.cut n (-Real.log (z 0))*(C.aligned n).wave z

/-- Each compactly supported time-band contribution is smooth even though
the exact radial mode itself is only required to be smooth inside its
larger Riccati interval. -/
theorem cutWave_smooth (C : NativeModeChain M) (n : ℕ) {z : Vec3} (hr : 0<z 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (C.cutWave n) z := by
  let t := -Real.log (z 0)
  have hproj : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec3 => w 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffAt
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => -Real.log r) (z 0) := (Real.contDiffAt_log.mpr hr.ne').neg
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec3 => -Real.log (w 0)) z :=
    ContDiffAt.comp (f := fun w : Vec3 => w 0) (g := fun r : ℝ => -Real.log r) z hl hproj
  by_cases ht : t∈Ioo (C.t n-C.L-C.h) (C.t n+C.h)
  · exact ((C.cut_smooth n).contDiffAt.comp z hlog).mul ((C.aligned n).wave_smooth hr ht)
  · have hc := hlog.continuousAt
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    rcases le_or_gt t (C.t n-C.L-C.h) with h|h
    · have hh : t<C.t n-C.L-3*C.h/4 := by linarith [C.h_pos]
      filter_upwards [hc.tendsto.eventually (gt_mem_nhds hh)] with w hw
      simp [cutWave,C.cut_zero_left n hw.le]
    · have h' : C.t n+C.h≤t := by
        by_contra hlt
        exact ht ⟨h,lt_of_not_ge hlt⟩
      have hh : C.t n+3*C.h/4<t := by linarith [C.h_pos]
      filter_upwards [hc.tendsto.eventually (lt_mem_nhds hh)] with w hw
      simp [cutWave,C.cut_zero_right n hw.le]

/-- Locally finite sum of the exact modes with the actual transition
cutoffs. On each cylinder interval only three indices can occur in
a neighborhood, and at each point at most two are nonzero. -/
def switchSum (C : NativeModeChain M) (z : Vec3) : ℝ := ∑' n, C.cutWave n z

theorem time_exists_cell (C : NativeModeChain M) {t : ℝ} (ht : C.t 0≤t) :
    ∃ n : ℕ, C.t n≤t ∧ t<C.t (n+1) := by
  let x := (t-C.t 0)/C.L
  let n := ⌊x⌋₊
  have hx : 0≤x := div_nonneg (sub_nonneg.mpr ht) C.L_pos.le
  refine ⟨n,?_,?_⟩
  · have hn := Nat.floor_le hx
    have hn' := (le_div_iff₀ C.L_pos).mp hn
    rw [C.time_eq]
    linarith
  · have hn := Nat.lt_floor_add_one x
    have hn' := (div_lt_iff₀ C.L_pos).mp hn
    rw [C.time_eq,Nat.cast_add,Nat.cast_one]
    linarith

theorem cut_support_three (C : NativeModeChain M) (n j : ℕ) {t : ℝ}
    (ht : t∈Ioo (C.t n-C.h/4) (C.t (n+1)+C.h/4))
    (hj : j∉({n,n+1,n+2}:Finset ℕ)) : C.cut j t=0 := by
  by_cases h : j<n
  · have hj' : j+1≤n := by omega
    have ht' := C.time_mono hj'
    rw [C.time_succ j] at ht'
    apply C.cut_zero_right
    linarith [ht.1,C.h_small,C.L_pos]
  · have hj' : n+3≤j := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      omega
    have ht' := C.time_mono hj'
    rw [show n+3=(n+2)+1 by omega,C.time_succ (n+2)] at ht'
    have h2 := C.time_succ (n+1)
    apply C.cut_zero_left
    linarith [ht.2,C.h_small,C.L_pos]

theorem switchSum_eq_three (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h/4) (C.t (n+1)+C.h/4)) :
    C.switchSum z=∑ j∈({n,n+1,n+2}:Finset ℕ), C.cutWave j z := by
  unfold switchSum
  apply tsum_eq_sum
  intro j hj
  simp [cutWave,C.cut_support_three n j ht hj]

theorem switchSum_smooth (C : NativeModeChain M) {z : Vec3} (hr : 0<z 0)
    (ht : C.t 0≤ -Real.log (z 0)) :
    ContDiffAt ℝ (⊤ : ℕ∞) C.switchSum z := by
  obtain ⟨n,hn1,hn2⟩ := C.time_exists_cell ht
  have ht' : -Real.log (z 0)∈Ioo (C.t n-C.h/4) (C.t (n+1)+C.h/4) :=
    ⟨by linarith [C.h_pos],by linarith [C.h_pos]⟩
  have hproj : Continuous (fun w : Vec3 => w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
  have hl : ContinuousAt (fun r => -Real.log r) (z 0) := (Real.continuousAt_log hr.ne').neg
  have hlog : ContinuousAt (fun w : Vec3 => -Real.log (w 0)) z :=
    ContinuousAt.comp (f := fun w : Vec3 => w 0) (g := fun r : ℝ => -Real.log r) hl hproj.continuousAt
  have heq : C.switchSum=ᶠ[𝓝 z] fun w => ∑ j∈({n,n+1,n+2}:Finset ℕ), C.cutWave j w := by
    filter_upwards [hlog.tendsto.eventually (isOpen_Ioo.mem_nhds ht')] with w hw
    exact C.switchSum_eq_three n hw
  exact (ContDiffAt.sum fun j _ => C.cutWave_smooth j hr).congr_of_eventuallyEq heq

theorem switchSum_periodic (C : NativeModeChain M) : IsPeriodicT2_3 C.switchSum := by
  intro r φ₁ φ₂
  constructor
  · apply tsum_congr
    intro n
    unfold cutWave
    rw [((C.aligned n).wave_periodic r φ₁ φ₂).1]
    rfl
  · apply tsum_congr
    intro n
    unfold cutWave
    rw [((C.aligned n).wave_periodic r φ₁ φ₂).2]
    rfl

end NativeModeChain

namespace NativeModeChain

variable {M : DegenerateHorizonModelOpData}

theorem cut_support_two (C : NativeModeChain M) (n j : ℕ) {t : ℝ}
    (ht : t∈Ioo (C.t n-C.h) (C.t n+C.h))
    (hj : j∉({n,n+1}:Finset ℕ)) : C.cut j t=0 := by
  by_cases h : j<n
  · have hh := C.time_mono (show j+1≤n by omega)
    rw [C.time_succ j] at hh
    apply C.cut_zero_right
    linarith [ht.1,C.h_small,C.h_pos]
  · have hj' : n+2≤j := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      omega
    have hh := C.time_mono hj'
    rw [show n+2=(n+1)+1 by omega,C.time_succ (n+1),C.time_succ n] at hh
    apply C.cut_zero_left
    linarith [ht.2,C.h_small,C.h_pos]

theorem switchSum_eq_two (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h) (C.t n+C.h)) :
    C.switchSum z=C.cutWave n z+C.cutWave (n+1) z := by
  have h : C.switchSum z=∑ j∈({n,n+1}:Finset ℕ), C.cutWave j z := by
    unfold switchSum
    apply tsum_eq_sum
    intro j hj
    simp [cutWave,C.cut_support_two n j ht hj]
  rw [h,Finset.sum_insert (by simp),Finset.sum_singleton]

theorem switchSum_eq_left (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h) (C.t n+C.h/2)) :
    C.switchSum z=(C.aligned n).wave z+C.leftRamp (n+1) (-Real.log (z 0))*(C.aligned (n+1)).wave z := by
  have ht' : -Real.log (z 0)∈Ioo (C.t n-C.h) (C.t n+C.h) :=
    ⟨ht.1,by linarith [ht.2,C.h_pos]⟩
  rw [C.switchSum_eq_two n ht']
  unfold cutWave
  rw [C.cut_one n (by linarith [ht.1,C.h_small,C.h_pos]) ht.2.le,one_mul]
  unfold cut
  rw [C.rightRamp_one (n+1) (by linarith [C.time_succ n,ht.2,C.L_pos]),mul_one]

theorem switchSum_eq_right (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h/2) (C.t n+C.h)) :
    C.switchSum z=C.rightRamp n (-Real.log (z 0))*(C.aligned n).wave z+(C.aligned (n+1)).wave z := by
  have ht' : -Real.log (z 0)∈Ioo (C.t n-C.h) (C.t n+C.h) :=
    ⟨by linarith [ht.1,C.h_pos],ht.2⟩
  rw [C.switchSum_eq_two n ht']
  unfold cutWave
  rw [C.cut_one (n+1) (by linarith [C.time_succ n,ht.1]) (by linarith [C.time_succ n,ht.2,C.h_small,C.h_pos]),
    one_mul]
  unfold cut
  rw [C.leftRamp_one n (by linarith [ht.1,C.L_pos]),one_mul]

theorem switchSum_eq_middle (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n+3*C.h/4) (C.t (n+1)-3*C.h/4)) :
    C.switchSum z=(C.aligned (n+1)).wave z := by
  have ht' : -Real.log (z 0)∈Ioo (C.t n-C.h/4) (C.t (n+1)+C.h/4) :=
    ⟨by linarith [ht.1,C.h_pos],by linarith [ht.2,C.h_pos]⟩
  rw [C.switchSum_eq_three n ht']
  rw [Finset.sum_insert (by simp),Finset.sum_insert (by simp),Finset.sum_singleton]
  unfold cutWave
  rw [C.cut_zero_right n ht.1.le,C.cut_zero_left (n+2) (by
      linarith [ht.2,C.time_succ (n+1)]),
    C.cut_one (n+1) (by linarith [C.time_succ n,ht.1,C.h_pos]) (by linarith [ht.2,C.h_pos])]
  ring

theorem switchSum_eq_center (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h/2) (C.t n+C.h/2)) :
    C.switchSum z=(C.aligned n).wave z+(C.aligned (n+1)).wave z := by
  have h := C.switchSum_eq_left n (z := z) ⟨by linarith [ht.1,C.h_pos],ht.2⟩
  rw [C.leftRamp_one (n+1) (by linarith [ht.1,C.time_succ n]),one_mul] at h
  exact h

/-- The cover by left/right patch intervals and by the two exact-mode
regions. All inequalities use open domains so equality at a cutoff
endpoint never creates a differentiability issue. -/
theorem switching_cover (C : NativeModeChain M) {t : ℝ} (ht : C.t 0≤t) :
    (∃ n, t∈Ioo (C.t n-C.h) (C.t n-C.h/4)) ∨
    (∃ n, t∈Ioo (C.t n+C.h/4) (C.t n+C.h)) ∨
    (∃ n, t∈Ioo (C.t n-C.h/2) (C.t n+C.h/2)) ∨
    ∃ n, t∈Ioo (C.t n+3*C.h/4) (C.t (n+1)-3*C.h/4) := by
  obtain ⟨n,hn1,hn2⟩ := C.time_exists_cell ht
  have hh := C.h_pos
  by_cases h1 : t<C.t n+C.h/2
  · exact Or.inr (Or.inr (Or.inl ⟨n,⟨by linarith,h1⟩⟩))
  by_cases h2 : t<C.t n+C.h
  · exact Or.inr (Or.inl ⟨n,⟨by linarith [le_of_not_gt h1],h2⟩⟩)
  by_cases h3 : t<C.t (n+1)-3*C.h/4
  · exact Or.inr (Or.inr (Or.inr ⟨n,⟨by linarith [le_of_not_gt h2],h3⟩⟩))
  by_cases h4 : t<C.t (n+1)-C.h/4
  · exact Or.inl ⟨n+1,⟨by linarith [le_of_not_gt h3],h4⟩⟩
  · exact Or.inr (Or.inr (Or.inl ⟨n+1,⟨by linarith [le_of_not_gt h4],by linarith⟩⟩))

end NativeModeChain

private theorem partial_congr_local {f g : Vec3→ℝ} {z : Vec3}
    (h : f=ᶠ[𝓝 z] g) (i : Fin 3) : pderiv3 i f z=pderiv3 i g z := by
  change fderiv ℝ f z (basisVec3 i)=fderiv ℝ g z (basisVec3 i)
  rw [h.fderiv_eq]

private theorem partial_congr_eventually {f g : Vec3→ℝ} {z : Vec3}
    (h : f=ᶠ[𝓝 z] g) (i : Fin 3) : pderiv3 i f=ᶠ[𝓝 z] pderiv3 i g := by
  exact h.fderiv (𝕜 := ℝ) |>.mono fun w hw => congrArg (fun L => L (basisVec3 i)) hw

theorem native_applyP0_congr_local (M : DegenerateHorizonModelOpData) {f g : Vec3→ℝ} {z : Vec3}
    (h : f=ᶠ[𝓝 z] g) : M.applyP0 f z=M.applyP0 g z := by
  unfold DegenerateHorizonModelOpData.applyP0
  simp only [Fin.sum_univ_two]
  simp_rw [partial_congr_local (partial_congr_eventually h _) _,partial_congr_local h _]

theorem native_carre_congr_local (M : DegenerateHorizonModelOpData) {f g v w : Vec3→ℝ} {z : Vec3}
    (hf : f=ᶠ[𝓝 z] g) (hv : v=ᶠ[𝓝 z] w) :
    M.carreDuChamp f v z=M.carreDuChamp g w z := by
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp_rw [partial_congr_local hf _,partial_congr_local hv _]

theorem native_applyP0_zero (M : DegenerateHorizonModelOpData) (z : Vec3) :
    M.applyP0 (fun _ => 0) z=0 := by
  have h (i : Fin 3) : pderiv3 i (fun _ => 0)=fun _ => 0 := by
    funext w
    simp [pderiv3,TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong]
  simp [DegenerateHorizonModelOpData.applyP0,h]

theorem native_carre_zero_left (M : DegenerateHorizonModelOpData) (f : Vec3→ℝ) (z : Vec3) :
    M.carreDuChamp (fun _ => 0) f z=0 := by
  simp [DegenerateHorizonModelOpData.carreDuChamp,pderiv3,TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong]

/-- A patch is exactly inactive wherever the uncorrected switched sum
already solves the true PDE in a whole neighborhood. -/
theorem nodal_patch_inactive (M : DegenerateHorizonModelOpData) (A F : Vec3→ℝ) (z : Vec3)
    (h : M.applyP0 (fun y => A y*F y)=ᶠ[𝓝 z] fun _ => 0) :
    nodalU M A F z=A z*F z ∧ nodalW M A F z=0 := by
  have hH : nodalH M A F=ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h] with w hw
    simp [nodalH,hw]
  have hAH : (fun w => A w*nodalH M A F w)=ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hH] with w hw
    simp [hw]
  have hP : M.applyP0 (fun w => A w*nodalH M A F w) z=0 :=
    (native_applyP0_congr_local M hAH).trans (native_applyP0_zero M z)
  have hC : M.carreDuChamp (fun w => A w*nodalH M A F w) F z=0 :=
    (native_carre_congr_local M hAH EventuallyEq.rfl).trans (native_carre_zero_left M F z)
  constructor
  · simp [nodalU,hH.eq_of_nhds]
  · simp [nodalW,h.eq_of_nhds,hH.eq_of_nhds,hP,hC]

namespace JetBound

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : ℕ→Set E} {f g : ℕ→E→F} {w : ℕ→ℝ}

theorem neg_up_to {k : ℕ} (hf : JetBoundUpTo U f w k) :
    JetBoundUpTo U (fun n x => -f n x) w k := by
  obtain ⟨B,P,hB,hP,h⟩ := hf
  refine ⟨B,P,hB,hP,?_⟩
  intro n z hz j hj
  change ‖iteratedFDeriv ℝ j (-f n) z‖≤_
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact h n z hz j hj

theorem neg (hf : JetBound U f w) : JetBound U (fun n x => -f n x) w :=
  fun k => neg_up_to (hf k)

theorem const_family (p : ℕ→F) (B P : ℝ) (hB : 1≤B) (hP : 1≤P)
    (hw : ∀ n, 0≤w n) (hb : ∀ n, ‖p n‖≤B*P^n*w n) :
    JetBound U (fun n (_ : E) => p n) w := by
  intro k
  refine ⟨B,P,hB,hP,?_⟩
  intro n z hz j hj
  by_cases h : j=0
  · subst j
    simpa only [norm_iteratedFDeriv_zero] using hb n
  · rw [iteratedFDeriv_const_of_ne h]
    simp only [Pi.zero_apply,norm_zero]
    positivity [hw n]

theorem comp {V : ℕ→Set F} {g : ℕ→F→G} {f : ℕ→E→F}
    (hg : JetBound V g w) (hf : JetBound U f (fun _ => 1))
    (hU : ∀ n, IsOpen (U n)) (hV : ∀ n, IsOpen (V n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (V n))
    (hmaps : ∀ n, MapsTo (f n) (U n) (V n)) (hw : ∀ n, 0≤w n) :
    JetBound U (fun n x => g n (f n x)) w := by
  intro k
  obtain ⟨B,P,hB,hP,hgB⟩ := hg k
  obtain ⟨C,Q,hC,hQ,hfB⟩ := hf k
  refine ⟨(k.factorial:ℝ)*B*C^k,P*Q^k,?_,one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hQ),?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) hB)
      (one_le_pow₀ hC)
  intro n z hz j hj
  let D := C*Q^n
  have hD : 1≤D := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hQ)
  have hsf' := (hsf n).contDiffAt ((hU n).mem_nhds hz)
  have hsg' := (hsg n).contDiffAt ((hV n).mem_nhds (hmaps n hz))
  have hcomp := norm_iteratedFDerivWithin_comp_le (hsg n) (hsf n) (n := j) (by simp)
    (hV n).uniqueDiffOn (hU n).uniqueDiffOn (hmaps n) hz
    (C := B*P^n*w n) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (hV n).uniqueDiffOn (hsg'.of_le (by simp)) (hmaps n hz)]
      exact hgB n _ (hmaps n hz) i (hi.trans hj))
    (fun i hi hi' => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn (hsf'.of_le (by simp)) hz]
      exact (by simpa [D] using hfB n z hz i (hi'.trans hj) : _≤D).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hD hi))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn
    ((hsg'.comp z hsf').of_le (by simp)) hz] at hcomp
  change ‖iteratedFDeriv ℝ j (g n ∘ f n) z‖≤_
  refine hcomp.trans ?_
  have hfac : (j.factorial:ℝ)≤(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hpow := pow_le_pow_right₀ hD hj
  have hB0 : 0≤B*P^n*w n := by positivity [hw n]
  calc
    _ ≤ (k.factorial:ℝ)*(B*P^n*w n)*D^k :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfac hB0) hpow (by positivity) (by positivity)
    _ = _ := by
      have hpowEq : (Q^n)^k=(Q^k)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      dsimp [D]
      rw [mul_pow,mul_pow,hpowEq]
      ring

theorem fixed_on_compact {K : Set E} (hK : IsCompact K) (_hU : ∀ n, IsOpen (U n))
    (hsub : ∀ n, U n⊆K) (f₀ : E→F)
    (hf : ∀ x∈K, ContDiffAt ℝ (⊤ : ℕ∞) f₀ x) :
    JetBound U (fun _ => f₀) (fun _ => 1) := by
  intro k
  have hbound (j : ℕ) : ∃ B≥0, ∀ x∈K, ‖iteratedFDeriv ℝ j f₀ x‖≤B := by
    by_cases hne : K.Nonempty
    · have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j f₀ x‖) K := fun x hx =>
        ((hf x hx).iteratedFDeriv_right (i := j) (m := 0) (by simp)).continuousAt.norm.continuousWithinAt
      obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne hc
      exact ⟨‖iteratedFDeriv ℝ j f₀ x‖,norm_nonneg _,fun y hy => hmax hy⟩
    · exact ⟨0,le_rfl,fun x hx => False.elim (hne ⟨x,hx⟩)⟩
  choose B hB hB' using hbound
  let S := 1+∑ j∈Finset.range (k+1), B j
  have hS : 1≤S := by
    dsimp [S]
    have := Finset.sum_nonneg (fun j (_ : j∈Finset.range (k+1)) => hB j)
    linarith
  refine ⟨S,1,hS,le_rfl,?_⟩
  intro n z hz j hj
  simp only [one_pow,mul_one]
  exact (hB' j z (hsub n hz)).trans ((Finset.single_le_sum (fun i _ => hB i)
    (Finset.mem_range.mpr (by omega : j<k+1))).trans (by dsimp [S]; linarith))

theorem extend_order {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : ℕ→Set ℝ} {f g : ℕ→ℝ→A} {k : ℕ} {w : ℕ→ℝ}
    (hU : ∀ n, IsOpen (U n)) (hD : ∀ n x, x∈U n → deriv (f n) x=g n x)
    (hf : JetBoundUpTo U f w k) (hg : JetBoundUpTo U g w k) (hw : ∀ n, 0≤w n) :
    JetBoundUpTo U f w (k+1) := by
  obtain ⟨B,P,hB,hP,hfB⟩ := hf
  obtain ⟨C,Q,hC,hQ,hgB⟩ := hg
  refine ⟨B+C,max P Q,by linarith,hP.trans (le_max_left _ _),?_⟩
  intro n z hz j hj
  by_cases h : j≤k
  · have hp := pow_le_pow_left₀ (show 0≤P by linarith) (le_max_left P Q) n
    exact (hfB n z hz j h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hp (by positivity) (by linarith)) (hw n))
  · have hJ : j=k+1 := by omega
    subst j
    have heq : deriv (f n)=ᶠ[𝓝 z] g n := by
      filter_upwards [(hU n).mem_nhds hz] with x hx
      exact hD n x hx
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',
      heq.iteratedDeriv_eq,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hq := pow_le_pow_left₀ (show 0≤Q by linarith) (le_max_right P Q) n
    exact (hgB n z hz k le_rfl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hq (by positivity) (by linarith)) (hw n))

/-- All-order mode bounds from the genuine first-order linear ODE.
The weight is retained at every derivative order, so a small amplitude
or small relative mode stays small after differentiation. -/
theorem linear_ode {U : ℕ→Set ℝ} {f g : ℕ→ℝ→ℂ} {w : ℕ→ℝ}
    (hU : ∀ n, IsOpen (U n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n))
    (hD : ∀ n x, x∈U n → deriv (f n) x=f n x*g n x)
    (hf : JetBoundUpTo U f w 0) (hg : JetBound U g (fun _ => 1)) (hw : ∀ n, 0≤w n) :
    JetBound U f w := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    apply extend_order hU hD ih _ hw
    simpa only [mul_one] using mul_up_to ih (hg k) hU hsf hsg hw (fun _ => zero_le_one)

/-- The logarithmic derivative is governed by the native polynomial
Riccati equation. Polynomial symbol growth bootstraps to all orders. -/
theorem quadratic_ode {U : ℕ→Set ℝ} {f c q : ℕ→ℝ→ℂ}
    (hU : ∀ n, IsOpen (U n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsc : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (c n) (U n))
    (hsq : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (q n) (U n))
    (hD : ∀ n x, x∈U n → deriv (f n) x= -(f n x*f n x)-(c n x*f n x)+q n x)
    (hf : JetBoundUpTo U f (fun _ => 1) 0)
    (hc : JetBound U c (fun _ => 1)) (hq : JetBound U q (fun _ => 1)) :
    JetBound U f (fun _ => 1) := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    apply extend_order hU hD ih _ (fun _ => zero_le_one)
    have hff : JetBoundUpTo U (fun n x => f n x*f n x) (fun _ => 1) k := by
      simpa only [one_mul] using mul_up_to ih ih hU hsf hsf (fun _ => zero_le_one) (fun _ => zero_le_one)
    have hcf : JetBoundUpTo U (fun n x => c n x*f n x) (fun _ => 1) k := by
      simpa only [one_mul] using mul_up_to (hc k) ih hU hsc hsf (fun _ => zero_le_one) (fun _ => zero_le_one)
    have h1 := add_up_to (neg_up_to hff) (neg_up_to hcf) hU
      (fun n => ((hsf n).mul (hsf n)).neg) (fun n => ((hsc n).mul (hsf n)).neg) (fun _ => zero_le_one)
    exact add_up_to h1 (hq k) hU
      (fun n => (((hsf n).mul (hsf n)).neg).add (((hsc n).mul (hsf n)).neg)) hsq (fun _ => zero_le_one)

end JetBound

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
