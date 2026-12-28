module

public import TruthMines.Core.RingTheory.LocalHomological.GeometricMoments

@[expose] public section

namespace TruthMines.Core.RingTheory.LocalHomological

open Filter
open scoped Topology

/-- A choice of window apertures approaching one and normalized boundary
tolerances approaching zero. -/
noncomputable def aperture (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 2)
noncomputable def tolerance (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem aperture_pos (j : ℕ) : 0 < aperture j := by
  unfold aperture
  apply sub_pos.mpr
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  exact (div_lt_iff₀ (by linarith : 0 < (j:ℝ)+2)).mpr (by linarith)

theorem aperture_lt_one (j : ℕ) : aperture j < 1 := by
  unfold aperture
  have : 0 < 1/((j:ℝ)+2) := by positivity
  linarith

theorem tolerance_pos (j : ℕ) : 0 < tolerance j := by unfold tolerance; positivity

theorem tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem aperture_tendsto : Tendsto aperture atTop (𝓝 1) := by
  have h : Tendsto (fun j : ℕ => 1 / ((j : ℝ)+2)) atTop (𝓝 0) := by
    apply ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr
    intro j
    norm_num [Function.comp_apply, Nat.cast_add, add_assoc]
  unfold aperture
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- No constant multiple of the degree-q polynomial bounds this normalized
sequence. -/
def UnboundedMoment (v : ℕ → ℝ) (q : ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, C * ((N+1 : ℕ) : ℝ)^q < v N

/-- Stronger centers simultaneously suppress the initial boundary and a
specified polynomial moment. -/
theorem exists_center_moment {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r t ε : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t < 1) (hε : 0 < ε)
    (hg : SubexpUpper (normalized b r)) (q : ℕ)
    (hu : UnboundedMoment (normalized b r) q) :
    ∃ N : ℕ, coefficient b r t N 0 * b 0 ≤ ε ∧
      (∑' n : ℕ, coefficient b r t N n * (((n+1 : ℕ) : ℝ)^q * r^n)) ≤ ε := by
  let P := polynomialMoment q t
  have hP : 1 ≤ P := polynomialMoment_ge_one q ht ht'
  let C := (2*P+b 0+1)/ε
  have hC : 0 < C := by dsimp [C]; exact div_pos (by linarith [hb 0]) hε
  obtain ⟨N,hN⟩ := hu C hC
  have hp := mass_pos hb hr ht ht' hg N
  have hm : C*((N+1 : ℕ) : ℝ)^q ≤ mass b r t N :=
    hN.le.trans (mass_ge_center (fun n => (hb n).le) hr ht ht' hg N)
  have hpow : 1 ≤ ((N+1 : ℕ) : ℝ)^q := one_le_pow₀ (show (1:ℝ) ≤ ((N+1:ℕ):ℝ) by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N)))
  have hCe : C*ε = 2*P+b 0+1 := by dsimp [C]; field_simp
  have hprod : (2*P+b 0+1)*((N+1 : ℕ) : ℝ)^q ≤ ε*mass b r t N := by
    rw [← hCe]
    nlinarith [mul_le_mul_of_nonneg_left hm hε.le]
  refine ⟨N, ?_, ?_⟩
  · rw [coefficient_mul hr, normalized, pow_zero, div_one, window, Nat.dist_zero_left]
    apply (div_le_iff₀ hp).mpr
    have htn := pow_le_one₀ ht.le ht'.le (n := N)
    calc
      b 0 * t^N ≤ b 0 := by simpa using mul_le_mul_of_nonneg_left htn (hb 0).le
      _ ≤ (2*P+b 0+1)*((N+1 : ℕ) : ℝ)^q := by
        have hnonneg : 0 ≤ 2*P+b 0+1 := by linarith [hb 0]
        calc
          b 0 ≤ 2*P+b 0+1 := by linarith
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hpow hnonneg
      _ ≤ ε*mass b r t N := hprod
  · apply (coefficient_polynomial_moment hb hr ht ht' hg q N).2.trans
    apply (div_le_iff₀ hp).mpr
    change 2 * ((N+1 : ℕ) : ℝ)^q * P ≤ _
    calc
      _ ≤ (2*P+b 0+1)*((N+1 : ℕ) : ℝ)^q := by
        have hle : 2*P ≤ 2*P+b 0+1 := by linarith [hb 0]
        have := mul_le_mul_of_nonneg_right hle
          (by positivity : 0 ≤ ((N+1 : ℕ) : ℝ)^q)
        nlinarith
      _ ≤ _ := hprod

/-- A rate-adapted positive mean, constructed from summable weights and
one ultrafilter. Its invariance is a verified property, not an assumption
on the eventual Betti sequence. -/
structure RateMean (b : ℕ → ℝ) (r : ℝ) where
  scheme : WeightScheme b
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  error : ℕ → ℝ
  error_nonneg : ∀ j, 0 ≤ error j
  error_lim : Tendsto error atTop (𝓝 0)
  boundary_lim : Tendsto (fun j => scheme.weight j 0 * b 0) atTop (𝓝 0)
  step : ∀ j n, |scheme.weight j n - r*scheme.weight j (n+1)| ≤
    error j * scheme.weight j (n+1)

namespace RateMean

variable {b : ℕ → ℝ} {r : ℝ} (A : RateMean b r)

noncomputable def value (f : ℕ → ℝ) : ℝ := A.scheme.mean A.U f

theorem shift {f : ℕ → ℝ} (hf : Controlled b f)
    (hfs : Controlled b (fun n => f (n+1))) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r) :
    A.value (fun n => f (n+1)) = r * A.value f :=
  A.scheme.mean_shift A.U A.hU hf hfs hb hr A.error A.error_nonneg
    A.error_lim A.boundary_lim A.step

theorem add {f g : ℕ → ℝ} (hf : Controlled b f) (hg : Controlled b g) :
    A.value (f+g) = A.value f + A.value g :=
  A.scheme.mean_add A.U hf hg

theorem smul {f : ℕ → ℝ} (hf : Controlled b f) (c : ℝ) :
    A.value (c • f) = c * A.value f := A.scheme.mean_smul A.U hf c

theorem mono {f g : ℕ → ℝ} (hf : Controlled b f) (hg : Controlled b g)
    (hle : ∀ n, f n ≤ g n) : A.value f ≤ A.value g :=
  A.scheme.mean_mono A.U hf hg hle

theorem self (hb : ∀ n, 0 ≤ b n) : A.value b = 1 := A.scheme.mean_self A.U hb

theorem nonneg {f : ℕ → ℝ} (hf : Controlled b f) (h : ∀ n, 0 ≤ f n) : 0 ≤ A.value f :=
  A.scheme.mean_nonneg A.U hf h

/-- If the normalized bounding moment tends to zero, it annihilates every
controlled profile bounded by a multiple of that moment. -/
theorem kills_moment {f g : ℕ → ℝ} (hf : Controlled b f)
    (hs : ∀ j, Summable (fun n => A.scheme.weight j n * g n))
    (hlim : Tendsto (fun j => ∑' n, A.scheme.weight j n * g n) atTop (𝓝 0))
    {C : ℝ} (_hC : 0 ≤ C) (hle : ∀ n, |f n| ≤ C*g n) :
    A.value f = 0 := by
  have habs : ∀ j, |A.scheme.avg j f| ≤ C * (∑' n, A.scheme.weight j n * g n) := by
    intro j
    have hnorm : Summable (fun n => ‖A.scheme.weight j n * f n‖) := by
      have h := A.scheme.summable_controlled hf.abs j
      convert h using 1
      funext n
      simp [Real.norm_eq_abs, abs_of_nonneg (A.scheme.nonneg j n)]
    rw [← Real.norm_eq_abs]
    apply (norm_tsum_le_tsum_norm hnorm).trans
    rw [← tsum_mul_left]
    apply hnorm.tsum_mono ((hs j).mul_left C)
    intro n
    change ‖A.scheme.weight j n * f n‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (A.scheme.nonneg j n)]
    calc
      _ ≤ A.scheme.weight j n * (C*g n) :=
        mul_le_mul_of_nonneg_left (hle n) (A.scheme.nonneg j n)
      _ = _ := by ring
  have hl : Tendsto (fun j => C*(∑' n, A.scheme.weight j n*g n))
      (A.U : Filter ℕ) (𝓝 0) := by
    simpa using (hlim.mono_left A.hU).const_mul C
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto'
    (A.scheme.tendsto_mean A.U hf).abs hl habs)

end RateMean

/-- Construct the positive mean, using an arbitrary sequence of centers
whose initial boundary masses tend to zero. -/
noncomputable def buildRateMean {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r : ℝ} (hr : 0 < r) (hg : SubexpUpper (normalized b r))
    (center : ℕ → ℕ)
    (hcenter : ∀ j, coefficient b r (aperture j) (center j) 0 * b 0 ≤ tolerance j) :
    RateMean b r where
  scheme := {
    weight := fun j n => coefficient b r (aperture j) (center j) n
    nonneg := fun j n => coefficient_nonneg hb hr (aperture_pos j)
      (aperture_lt_one j) hg _ _
    summable := fun j => coefficient_summable (fun n => (hb n).le) hr
      (aperture_pos j) (aperture_lt_one j) hg _
    total := fun j => coefficient_total hb hr (aperture_pos j)
      (aperture_lt_one j) hg _
  }
  U := Classical.choose (Filter.exists_ultrafilter_le (f := (atTop : Filter ℕ)))
  hU := Classical.choose_spec (Filter.exists_ultrafilter_le (f := (atTop : Filter ℕ)))
  error := fun j => r*((aperture j)⁻¹-1)
  error_nonneg := fun j => mul_nonneg hr.le
    (sub_nonneg.mpr ((one_lt_inv₀ (aperture_pos j)).mpr (aperture_lt_one j)).le)
  error_lim := by
    have h := aperture_tendsto.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa using (h.sub (tendsto_const_nhds (x := (1:ℝ)))).const_mul r
  boundary_lim := tendsto_const_nhds.squeeze tolerance_tendsto
    (fun j => mul_nonneg (coefficient_nonneg hb hr (aperture_pos j)
      (aperture_lt_one j) hg _ _) (hb 0).le) hcenter
  step := fun j n => coefficient_step hb hr (aperture_pos j) (aperture_lt_one j) hg _ _

theorem exists_rateMean_moment {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {r : ℝ} (hr : 0 < r) (hg : SubexpUpper (normalized b r))
    (q : ℕ) (hu : UnboundedMoment (normalized b r) q) :
    ∃ A : RateMean b r, ∀ f : ℕ → ℝ, Controlled b f →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C * (((n+1 : ℕ) : ℝ)^q * r^n)) →
      A.value f = 0 := by
  choose center hboundary hm using fun j => exists_center_moment hb hr (aperture_pos j)
    (aperture_lt_one j) (tolerance_pos j) hg q hu
  let A := buildRateMean hb hr hg center hboundary
  refine ⟨A, ?_⟩
  intro f hf hdom
  obtain ⟨C,hC,hCf⟩ := hdom
  refine A.kills_moment (g := fun n => ((n+1 : ℕ) : ℝ)^q * r^n) hf ?_ ?_ hC hCf
  · intro j
    exact (coefficient_polynomial_moment hb hr (aperture_pos j)
      (aperture_lt_one j) hg q _).1
  · apply tendsto_const_nhds.squeeze tolerance_tendsto
    · intro j
      exact tsum_nonneg (fun n => mul_nonneg
        (coefficient_nonneg hb hr (aperture_pos j) (aperture_lt_one j) hg _ _)
        (by positivity))
    · exact hm

end TruthMines.Core.RingTheory.LocalHomological
