/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiNativeMode3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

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

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
