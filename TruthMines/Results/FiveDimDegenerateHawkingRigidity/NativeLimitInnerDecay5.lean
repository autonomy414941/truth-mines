/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLimitBand5

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The actual density and capped exponential weight used in the
native signed-shell energy inequality. -/
def nativeLimitWeighted5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (δ η τ t₀ : ℝ) (F : Vec4→ℝ) (X : Vec4) : ℝ :=
  (nativeCappedAmplitude4 S g δ η τ t₀ X)^2 * F X * nativeLogDensity4 S X

/-- Arbitrary order vanishing in the genuine, uncalibrated defining
function at the horizon, uniformly on the compact native shell. -/
def NativeLimitFlatEnergy5 (S : CompactT2HorizonShell3) (F : Vec4→ℝ) : Prop :=
  ∀ n : ℕ, ∃ C≥0, ∀ X∈compactNativeShell S ∩ nativeSignedShell4 S,
    F X≤C*|S.r_fn X|^n

lemma nativeLimitWeighted_continuous5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ : ℝ) {F : Vec4→ℝ}
    (hF : ContinuousOn F (nativeSignedShell4 S)) :
    ContinuousOn (nativeLimitWeighted5 S g δ η τ t₀ F) (nativeSignedShell4 S) :=
  (((nativeCappedAmplitude_contDiff_two4 D δ η τ t₀).continuousOn.pow 2).mul hF).mul
    (nativeLogDensity_smooth4 S).continuousOn

lemma nativeLimitWeighted_nonneg5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (δ η τ t₀ : ℝ) {F : Vec4→ℝ} {X : Vec4}
    (hX : X∈nativeSignedShell4 S) (hF : 0≤F X) :
    0≤nativeLimitWeighted5 S g δ η τ t₀ F X :=
  mul_nonneg (mul_nonneg (sq_nonneg _) hF) (nativeLogDensity_pos4 S hX).le

lemma nativeLimitWeighted_band_integrable5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ : ℝ) {F : Vec4→ℝ}
    (hF : ContinuousOn F (nativeSignedShell4 S)) (a b : ℝ) :
    IntegrableOn (nativeLimitWeighted5 S g δ η τ t₀ F) (nativeLimitBand5 S g a b) :=
  ((nativeLimitWeighted_continuous5 D δ η τ t₀ hF).mono
    (nativeLimitBand_signed5 S g a b)).integrableOn_compact (nativeLimitBand_compact5 D a b)

/-- On the shrinking inner annulus all weighted flat source energies
are bounded by an exponentially decaying scalar, despite the singular
logarithmic density and the linearly growing phase. -/
theorem nativeLimitInner_pointwise_bound5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {δ η τ t₀ : ℝ} (hδ : 0≤δ) (hτ : 0<τ)
    {G : Vec4→ℝ} (hG : ∀ X∈nativeSignedShell4 S,0≤G X)
    (hflat : NativeLimitFlatEnergy5 S G) :
    ∃ C≥0, ∀ N : ℕ, 1-(N:ℝ)≤t₀ →
      ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (1-(N:ℝ)),
      nativeLimitWeighted5 S g δ η τ t₀ G X≤C*Real.exp (-(N:ℝ)) := by
  obtain ⟨A,B,hA,hB,hρ,hμ⟩ := nativeLimitRadiusDensity_bounds5 D
  obtain ⟨m,hm⟩ := exists_nat_ge (2*τ+1)
  obtain ⟨M,hM,hGflat⟩ := hflat (m+1)
  let C := M*B*A^m*Real.exp (2*τ*t₀+(m:ℝ))
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,fun N hN X hX=>?_⟩
  have hmem := (nativeLimitBand_mem_iff5 S g (-(N:ℝ)) (1-(N:ℝ)) X).1 hX
  obtain ⟨hK,hS,ha,hb⟩ := hmem
  have hr : 0 < |S.r_fn X| := abs_pos.mpr hS.2
  have hμ0 := (nativeLogDensity_pos4 S hS).le
  have h1 : G X*nativeLogDensity4 S X≤M*B*|S.r_fn X|^m := by
    calc
      _ ≤ (M*|S.r_fn X|^(m+1))*(B/|S.r_fn X|) :=
        mul_le_mul (hGflat X ⟨hK,hS⟩) (hμ X ⟨hK,hS⟩) hμ0 (by positivity)
      _ = _ := by rw [pow_succ]; field_simp [hr.ne']
  have hrB : |S.r_fn X|≤A*Real.exp (1-(N:ℝ)) :=
    (hρ X hK).trans (mul_le_mul_of_nonneg_left hX.2.2 hA.le)
  have hp : |S.r_fn X|^m≤A^m*Real.exp ((m:ℝ)*(1-(N:ℝ))) := by
    calc
      _ ≤ (A*Real.exp (1-(N:ℝ)))^m := pow_le_pow_left₀ hr.le hrB _
      _ = _ := by rw [mul_pow,Real.exp_nat_mul]
  have he : (nativeCappedAmplitude4 S g δ η τ t₀ X)^2≤
      Real.exp (2*τ*(t₀+(N:ℝ))) := by
    rw [nativeCappedAmplitude_sq5]
    apply Real.exp_le_exp.mpr
    have hphase := cappedPhase_upper_linear5 (η:=η) hδ hτ (hb.trans hN)
    nlinarith only [hphase,mul_nonneg (sub_nonneg.mpr ha) hτ.le]
  have hE : G X*nativeLogDensity4 S X≤M*B*(A^m*Real.exp ((m:ℝ)*(1-(N:ℝ)))) :=
    h1.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hM hB))
  unfold nativeLimitWeighted5
  calc
    _ = (nativeCappedAmplitude4 S g δ η τ t₀ X)^2*(G X*nativeLogDensity4 S X) := by ring
    _ ≤ Real.exp (2*τ*(t₀+(N:ℝ)))*
        (M*B*(A^m*Real.exp ((m:ℝ)*(1-(N:ℝ))))) :=
      mul_le_mul he hE (mul_nonneg (hG X hS) hμ0) (Real.exp_pos _).le
    _ = (M*B*A^m)*Real.exp (2*τ*(t₀+(N:ℝ))+(m:ℝ)*(1-(N:ℝ))) := by rw [Real.exp_add]; ring
    _ = C*Real.exp ((2*τ-(m:ℝ))*(N:ℝ)) := by
      unfold C
      rw [show 2*τ*(t₀+(N:ℝ))+(m:ℝ)*(1-(N:ℝ)) =
        (2*τ*t₀+(m:ℝ))+(2*τ-(m:ℝ))*(N:ℝ) by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg N)]

/-- For every fixed admissible capped phase the genuine inner-band
source term tends to zero. This is a finite-volume estimate on the
actual compact Euclidean shell, not a formal log-coordinate limit. -/
theorem nativeLimitInner_integral_tendsto_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {δ η τ t₀ : ℝ} (hδ : 0≤δ) (hτ : 0<τ)
    {G : Vec4→ℝ} (hG : ∀ X∈nativeSignedShell4 S,0≤G X)
    (hGc : ContinuousOn G (nativeSignedShell4 S))
    (hflat : NativeLimitFlatEnergy5 S G) :
    Tendsto (fun N : ℕ=>∫ X in nativeLimitBand5 S g (-(N:ℝ)) (1-(N:ℝ)),
      nativeLimitWeighted5 S g δ η τ t₀ G X) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbd⟩ := nativeLimitInner_pointwise_bound5 D hδ hτ hG hflat
  let K := compactNativeShell S
  let I (N : ℕ) := nativeLimitBand5 S g (-(N:ℝ)) (1-(N:ℝ))
  let f := nativeLimitWeighted5 S g δ η τ t₀ G
  let V := volume.real K
  have hK := compactNativeShell_compact S
  have hV : 0≤V := measureReal_nonneg
  have hnonneg (N : ℕ) : 0≤∫ X in I N,f X := by
    apply setIntegral_nonneg (nativeLimitBand_compact5 D _ _).measurableSet
    intro X hx
    exact nativeLimitWeighted_nonneg5 δ η τ t₀ (nativeLimitBand_signed5 S g _ _ hx)
      (hG X (nativeLimitBand_signed5 S g _ _ hx))
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (1-t₀)
  have hupper : ∀ᶠ N : ℕ in atTop, (∫ X in I N,f X)≤V*C*Real.exp (-(N:ℝ)) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN' : 1-(N:ℝ)≤t₀ := by
      have h := Nat.cast_le (α:=ℝ).mpr hN
      linarith only [h,hN₀]
    have hIc : IsCompact (I N) := nativeLimitBand_compact5 D _ _
    have hfint : IntegrableOn f (I N) := nativeLimitWeighted_band_integrable5 D δ η τ t₀ hGc _ _
    have hcint : IntegrableOn (fun _ : Vec4=>C*Real.exp (-(N:ℝ))) (I N) :=
      continuousOn_const.integrableOn_compact hIc
    have hle := setIntegral_mono_on hfint hcint hIc.measurableSet (fun X hX=>hbd N hN' X hX)
    rw [setIntegral_const,smul_eq_mul] at hle
    have hv : volume.real (I N)≤V := measureReal_mono inter_subset_left hK.measure_lt_top.ne
    exact hle.trans ((mul_le_mul_of_nonneg_right hv (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring))
  have ht : Tendsto (fun N : ℕ=>Real.exp (-(N:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hv : Tendsto (fun N : ℕ=> V*C*Real.exp (-(N:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (V*C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall hnonneg) hupper

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
