module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.Force
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeReflectionAction
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.NoncommRing

/-!
# Invariance of the Wilson gradient under site reflection and gauge change

Use the original site reflection and local gauge action. The ambient
extensions preserve the polynomial Wilson action and real trace pairing,
and the projected logarithmic force transforms accordingly.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

open Matrix Set Metric Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology

noncomputable section

def reflectMatrixConfig {N : ℕ} {L : Fin 4 → ℕ} (U : WilsonMatrixConfig N L) : WilsonMatrixConfig N L :=
  fun e => if e.2 = 0 then (U (reflectPartnerLink e))ᴴ else U (reflectPartnerLink e)

theorem reflectMatrixConfig_on_SUN {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) :
    reflectMatrixConfig (fun e => (U e).1) = fun e => (siteReflectConfig U e).1 := by
  funext e
  by_cases h : e.2 = 0
  · simp only [reflectMatrixConfig, siteReflectConfig, h, ↓reduceIte]
    rfl
  · simp only [reflectMatrixConfig, siteReflectConfig, h, ↓reduceIte]

/-- Reflecting a matrix-link field twice returns the original field. -/
theorem reflectMatrixConfig_involutive {N : ℕ} {L : Fin 4 → ℕ} (U : WilsonMatrixConfig N L) :
    reflectMatrixConfig (reflectMatrixConfig U) = U := by
  funext e
  unfold reflectMatrixConfig
  by_cases h : e.2 = 0
  · simp only [h, ↓reduceIte, reflectPartnerLink_snd, reflectPartnerLink_involutive, conjTranspose_conjTranspose]
  · simp only [h, ↓reduceIte, reflectPartnerLink_snd, reflectPartnerLink_involutive]

theorem norm_reflectMatrixConfig_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : WilsonMatrixConfig N L) : ‖reflectMatrixConfig U‖ ≤ ‖U‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg U)]
  intro e
  apply (Matrix.norm_le_iff (norm_nonneg U)).2
  intro i j
  by_cases h : e.2 = 0
  · simp only [reflectMatrixConfig, h, ↓reduceIte, conjTranspose_apply, norm_star]
    exact (Matrix.norm_entry_le_entrywise_sup_norm (U (reflectPartnerLink e))).trans
      (norm_le_pi_norm U _)
  · simp only [reflectMatrixConfig, h, ↓reduceIte]
    exact (Matrix.norm_entry_le_entrywise_sup_norm (U (reflectPartnerLink e))).trans
      (norm_le_pi_norm U _)

def reflectMatrixConfigCLM {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    WilsonMatrixConfig N L →L[ℝ] WilsonMatrixConfig N L :=
  ({ toFun := reflectMatrixConfig
     map_add' := fun U V => by
       funext e
       by_cases h : e.2 = 0 <;> simp [reflectMatrixConfig, h, conjTranspose_add]
     map_smul' := fun r U => by
       funext e
       by_cases h : e.2 = 0 <;> simp [reflectMatrixConfig, h, conjTranspose_smul] } :
       WilsonMatrixConfig N L →ₗ[ℝ] WilsonMatrixConfig N L).mkContinuous 1
    (fun U => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_reflectMatrixConfig_le U)

theorem reflect_time_shift {L : Fin 4 → ℕ} (x : Site4D L) :
    siteReflect (shiftSite x 0) = siteReflectShift x := by
  ext τ
  by_cases hτ : τ = 0
  · subst hτ
    simp only [siteReflect, shiftSite, siteReflectShift, Function.update_self]
    ring
  · simp [siteReflect, shiftSite, siteReflectShift, Function.update_of_ne hτ]

theorem shift_reflect_time {L : Fin 4 → ℕ} (x : Site4D L) :
    shiftSite (siteReflectShift x) 0 = siteReflect x := by
  ext τ
  by_cases hτ : τ = 0
  · subst hτ
    simp only [siteReflect, shiftSite, siteReflectShift, Function.update_self]
    ring
  · simp [siteReflect, shiftSite, siteReflectShift, Function.update_of_ne hτ]

theorem reflect_spatial_shift {L : Fin 4 → ℕ} (x : Site4D L) {μ : Fin 4} (hμ : μ ≠ 0) :
    siteReflect (shiftSite x μ) = shiftSite (siteReflect x) μ := by
  ext τ
  by_cases hτ0 : τ = 0
  · subst hτ0
    simp [siteReflect, shiftSite, Function.update_of_ne (Ne.symm hμ)]
  · by_cases hτμ : τ = μ
    · subst hτμ
      simp [siteReflect, shiftSite, Function.update_of_ne hμ]
    · simp [siteReflect, shiftSite, Function.update_of_ne hτ0, Function.update_of_ne hτμ]

private theorem reflectShift_spatial_shift {L : Fin 4 → ℕ} (x : Site4D L)
    {μ : Fin 4} (hμ : μ ≠ 0) :
    siteReflectShift (shiftSite x μ) = shiftSite (siteReflectShift x) μ := by
  ext τ
  by_cases hτ0 : τ = 0
  · subst hτ0
    simp [siteReflectShift, shiftSite, Function.update_of_ne (Ne.symm hμ)]
  · by_cases hτμ : τ = μ
    · subst hτμ
      simp [siteReflectShift, shiftSite, Function.update_of_ne hμ]
    · simp [siteReflectShift, shiftSite, Function.update_of_ne hτ0, Function.update_of_ne hτμ]

private theorem trace_re_temporalPlaquette_mirror {N : ℕ}
    (A B C D : Matrix (Fin N) (Fin N) ℂ) :
    (Aᴴ * B * C * Dᴴ).trace.re = (A * D * Cᴴ * Bᴴ).trace.re := by
  have h : (Aᴴ * B * C * Dᴴ).trace = ((A * D * Cᴴ * Bᴴ)ᴴ).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    symm
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B * C * Dᴴ) Aᴴ
  rw [h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private theorem ambientPlaquetteWord_reflect_re_trace {N : ℕ} {L : Fin 4 → ℕ}
    (U : WilsonMatrixConfig N L) (p : Plaquette4D L) :
    (ambientPlaquetteWord (reflectMatrixConfig U) p).trace.re =
      (ambientPlaquetteWord U (reflectPlaquette p)).trace.re := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = 0
  · subst hμ
    have hν : ν ≠ 0 := ne_of_gt hlt
    unfold ambientPlaquetteWord reflectMatrixConfig reflectPartnerLink reflectPlaquette
    dsimp only
    simp only [↓reduceIte, hν, reflect_time_shift, reflectShift_spatial_shift _ hν,
      ← shift_reflect_time x, conjTranspose_conjTranspose]
    exact trace_re_temporalPlaquette_mirror _ _ _ _
  · have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    unfold ambientPlaquetteWord reflectMatrixConfig reflectPartnerLink reflectPlaquette
    dsimp only
    simp only [hμ, hν, ↓reduceIte, reflect_spatial_shift _ hμ, reflect_spatial_shift _ hν]

private theorem ambientWilsonAction_reflectMatrixConfig {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (U : WilsonMatrixConfig N L) :
    ambientWilsonAction β (reflectMatrixConfig U) = ambientWilsonAction β U := by
  unfold ambientWilsonAction
  apply congrArg (β * ·)
  simp_rw [ambientPlaquetteWord_reflect_re_trace]
  let P : Plaquette4D L ≃ Plaquette4D L :=
    ⟨reflectPlaquette, reflectPlaquette, reflectPlaquette_involutive, reflectPlaquette_involutive⟩
  exact Fintype.sum_equiv P _ _ (fun _ => rfl)



private theorem ambientWilson_fderiv_reflect_pair {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (U W : WilsonMatrixConfig N L) :
    fderiv ℝ (ambientWilsonAction β) (reflectMatrixConfig U) W =
      fderiv ℝ (ambientWilsonAction β) U (reflectMatrixConfig W) := by
  let R : WilsonMatrixConfig N L →L[ℝ] WilsonMatrixConfig N L := reflectMatrixConfigCLM
  have hRD : HasFDerivAt (ambientWilsonAction β ∘ R)
      ((fderiv ℝ (ambientWilsonAction β) (reflectMatrixConfig U)).comp R) U :=
    ((contDiff_ambientWilsonAction β).differentiable (by simp)
      (reflectMatrixConfig U)).hasFDerivAt.comp U R.hasFDerivAt
  have heq : ambientWilsonAction β ∘ R = ambientWilsonAction β :=
    funext (ambientWilsonAction_reflectMatrixConfig β)
  have hd := hRD.fderiv
  rw [heq] at hd
  have he := DFunLike.congr_fun hd (reflectMatrixConfig W)
  change fderiv ℝ (ambientWilsonAction β) U (reflectMatrixConfig W) =
    fderiv ℝ (ambientWilsonAction β) (reflectMatrixConfig U)
      (reflectMatrixConfig (reflectMatrixConfig W)) at he
  rw [reflectMatrixConfig_involutive] at he
  exact he.symm

private theorem reflectMatrixConfig_bumpEntry {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (i j : Fin N) (z : ℂ) :
    reflectMatrixConfig (bumpEntry (e,(i,j)) z) =
      if e.2 = 0 then bumpEntry (reflectPartnerLink e,(j,i)) (star z)
      else bumpEntry (reflectPartnerLink e,(i,j)) z := by
  funext f a b
  have hEq : reflectPartnerLink f = e ↔ f = reflectPartnerLink e := by
    constructor <;> intro h <;>
      simpa [reflectPartnerLink_involutive] using congrArg reflectPartnerLink h
  by_cases hf : f.2 = 0 <;> by_cases he : e.2 = 0
  · simp [reflectMatrixConfig, bumpEntry, hf, he, conjTranspose_apply, hEq, and_comm, and_assoc,
      apply_ite (f := star)]
  · have hF : f ≠ reflectPartnerLink e := by
      intro h
      have hs := congrArg Prod.snd h
      rw [reflectPartnerLink_snd] at hs
      exact he (hs ▸ hf)
    simp [reflectMatrixConfig, bumpEntry, hf, he, conjTranspose_apply, hEq, hF]
  · have hF : f ≠ reflectPartnerLink e := by
      intro h
      have hs := congrArg Prod.snd h
      rw [reflectPartnerLink_snd] at hs
      exact hf (hs.trans he)
    simp [reflectMatrixConfig, bumpEntry, hf, he, hEq, hF]
  · simp [reflectMatrixConfig, bumpEntry, hf, he, hEq]

private theorem bumpEntry_neg {N : ℕ} {L : Fin 4 → ℕ} (k : EntryIndex N L) (z : ℂ) :
    bumpEntry k (-z) = -(bumpEntry k z) := by
  funext e i j
  simp only [bumpEntry, Pi.neg_apply, Matrix.neg_apply]
  split <;> simp

private theorem ambientWilsonGradient_reflectMatrixConfig {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (U : WilsonMatrixConfig N L) :
    ambientWilsonGradient β (reflectMatrixConfig U) = reflectMatrixConfig (ambientWilsonGradient β U) := by
  funext e i j
  have h1 := ambientWilson_fderiv_reflect_pair β U (bumpEntry (e,(i,j)) 1)
  have hI := ambientWilson_fderiv_reflect_pair β U (bumpEntry (e,(i,j)) Complex.I)
  rw [reflectMatrixConfig_bumpEntry] at h1 hI
  by_cases he : e.2 = 0
  · simp only [he, ↓reduceIte, star_one] at h1
    simp only [he, ↓reduceIte, Complex.star_def, Complex.conj_I, bumpEntry_neg, map_neg] at hI
    simp only [reflectMatrixConfig, he, ↓reduceIte, conjTranspose_apply]
    apply Complex.ext
    · simpa only [ambientWilsonGradient, Complex.star_def, Complex.conj_re] using h1
    · simpa only [ambientWilsonGradient, Complex.star_def, Complex.conj_im] using hI
  · simp only [he, ↓reduceIte] at h1 hI
    simp only [reflectMatrixConfig, he, ↓reduceIte]
    exact Complex.ext h1 hI

private theorem lieProjection_conjTranspose_input {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    lieProjection Bᴴ = -(lieProjection B) := by
  have h : Bᴴ - Bᴴᴴ = -(B - Bᴴ) := by simp [neg_sub]
  dsimp only [lieProjection]
  rw [h, Matrix.trace_neg, neg_div, neg_smul]
  have he : -(B - Bᴴ) - -(((B - Bᴴ).trace / (N : ℂ)) • 1) =
      -((B - Bᴴ) - ((B - Bᴴ).trace / (N : ℂ)) • 1) := by
    simp [sub_eq_add_neg, add_comm]
  rw [he, smul_neg]

private theorem lieProjection_unitary_conj {N : ℕ} (U G : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    lieProjection (Uᴴ * G * U) = Uᴴ * lieProjection G * U := by
  have huR : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have huL : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hH : Uᴴ * G * U - (Uᴴ * G * U)ᴴ = Uᴴ * (G - Gᴴ) * U := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  have hT : (Uᴴ * (G - Gᴴ) * U).trace = (G - Gᴴ).trace := by
    rw [Matrix.trace_mul_cycle, huR, Matrix.one_mul]
  dsimp only [lieProjection]
  rw [hH, hT]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, huL]

theorem wilsonFlowVectorField_reflect {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : WilsonMatrixConfig N L) (hU : ∀ e, U e ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    wilsonFlowVectorField β (reflectMatrixConfig U) =
      reflectMatrixConfig (wilsonFlowVectorField β U) := by
  funext e
  unfold wilsonFlowVectorField wilsonLeftLogForce
  rw [ambientWilsonGradient_reflectMatrixConfig]
  by_cases he : e.2 = 0
  · simp only [reflectMatrixConfig, he, ↓reduceIte, conjTranspose_conjTranspose]
    let b := U (reflectPartnerLink e)
    let g := ambientWilsonGradient β U (reflectPartnerLink e)
    have hb₁ : bᴴ * b = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU _)
    have hb₂ : b * bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU _)
    have hKey : (bᴴ * (g * bᴴ) * b)ᴴ = gᴴ * b := by
      have hb : bᴴ * (g * bᴴ) * b = bᴴ * g := by simp only [Matrix.mul_assoc, hb₁, Matrix.mul_one]
      rw [hb, conjTranspose_mul, conjTranspose_conjTranspose]
    change -(lieProjection (gᴴ * b)) * bᴴ = (-(lieProjection (g * bᴴ)) * b)ᴴ
    rw [← hKey, lieProjection_conjTranspose_input, neg_neg, lieProjection_unitary_conj b _ (hU _)]
    simp only [Matrix.mul_assoc, hb₂, Matrix.mul_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_neg, lieProjection_conjTranspose, neg_neg]
  · simp only [reflectMatrixConfig, he, ↓reduceIte]

def gaugeMatrixConfig {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (A : WilsonMatrixConfig N L) : WilsonMatrixConfig N L :=
  fun e => (g e.1).1 * A e * (g (shiftSite e.1 e.2)).1ᴴ

def gaugeMatrixConfigCLM {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (g : Site4D L → SUN N) :
    WilsonMatrixConfig N L →L[ℝ] WilsonMatrixConfig N L :=
  ({ toFun := gaugeMatrixConfig g
     map_add' := fun A B => by
       funext e
       simp only [gaugeMatrixConfig, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun r U => by
       funext e
       simp only [gaugeMatrixConfig, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] } :
       WilsonMatrixConfig N L →ₗ[ℝ] WilsonMatrixConfig N L).toContinuousLinearMap

theorem gaugeMatrixConfig_on_SUN {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    gaugeMatrixConfig g (rawGaugeConfig U) = rawGaugeConfig (gaugeTransform g U) := rfl

private theorem sun_mul_conjTranspose_eq_one {N : ℕ} (g : SUN N) :
    g.1 * g.1ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1

private theorem sun_conjTranspose_mul_eq_one {N : ℕ} (g : SUN N) :
    g.1ᴴ * g.1 = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1

private theorem gauge_leg_mul {N : ℕ} (a b c : SUN N) (A B : Matrix (Fin N) (Fin N) ℂ) :
    (a.1 * A * b.1ᴴ) * (b.1 * B * c.1ᴴ) = a.1 * (A * B) * c.1ᴴ := by
  calc
    _ = a.1 * (A * (b.1ᴴ * b.1) * B) * c.1ᴴ := by noncomm_ring
    _ = _ := by rw [sun_conjTranspose_mul_eq_one, Matrix.mul_one]

private theorem gauge_leg_adj {N : ℕ} (a b : SUN N) (A : Matrix (Fin N) (Fin N) ℂ) :
    (a.1 * A * b.1ᴴ)ᴴ = b.1 * Aᴴ * a.1ᴴ := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem ambientPlaquetteWord_gaugeMatrixConfig {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : WilsonMatrixConfig N L) (p : Plaquette4D L) :
    ambientPlaquetteWord (gaugeMatrixConfig g U) p =
      (g p.1.1).1 * ambientPlaquetteWord U p * (g p.1.1).1ᴴ := by
  unfold ambientPlaquetteWord gaugeMatrixConfig
  dsimp only
  rw [shiftSite_comm p.1.1 p.1.2.2 p.1.2.1]
  simp only [gauge_leg_adj, gauge_leg_mul]

private theorem ambientWilsonAction_gaugeMatrixConfig {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (g : Site4D L → SUN N) (U : WilsonMatrixConfig N L) :
    ambientWilsonAction β (gaugeMatrixConfig g U) = ambientWilsonAction β U := by
  unfold ambientWilsonAction
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ambientPlaquetteWord_gaugeMatrixConfig, Matrix.trace_mul_cycle,
    sun_conjTranspose_mul_eq_one, Matrix.one_mul]

private theorem gaugeMatrixConfig_inv {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : WilsonMatrixConfig N L) :
    gaugeMatrixConfig g (gaugeMatrixConfig (fun x => (g x)⁻¹) U) = U := by
  funext e
  let a := g e.1
  let b := g (shiftSite e.1 e.2)
  change a.1 * (a.1ᴴ * U e * b.1ᴴᴴ) * b.1ᴴ = U e
  rw [conjTranspose_conjTranspose]
  calc
    _ = (a.1 * a.1ᴴ) * U e * (b.1 * b.1ᴴ) := by noncomm_ring
    _ = _ := by rw [sun_mul_conjTranspose_eq_one, sun_mul_conjTranspose_eq_one,
      Matrix.one_mul, Matrix.mul_one]

private theorem realTrace_pair_gaugeMatrixConfig {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U V : WilsonMatrixConfig N L) (e : Link4D L) :
    (((gaugeMatrixConfig g U e)ᴴ * gaugeMatrixConfig g V e).trace).re =
      (((U e)ᴴ * V e).trace).re := by
  let a := g e.1
  let b := g (shiftSite e.1 e.2)
  change (((a.1 * U e * b.1ᴴ)ᴴ * (a.1 * V e * b.1ᴴ)).trace).re = _
  rw [gauge_leg_adj, gauge_leg_mul, Matrix.trace_mul_cycle, sun_conjTranspose_mul_eq_one,
    Matrix.one_mul]

private theorem ambientWilsonAction_fderiv_gauge {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (g : Site4D L → SUN N) (U V : WilsonMatrixConfig N L) :
    fderiv ℝ (ambientWilsonAction β) (gaugeMatrixConfig g U) (gaugeMatrixConfig g V) =
      fderiv ℝ (ambientWilsonAction β) U V := by
  let G : WilsonMatrixConfig N L →L[ℝ] WilsonMatrixConfig N L := gaugeMatrixConfigCLM g
  have h := (((contDiff_ambientWilsonAction β).differentiable (by simp) (G U)).hasFDerivAt.comp
    U G.hasFDerivAt)
  have hEq : ambientWilsonAction β ∘ (G : WilsonMatrixConfig N L → WilsonMatrixConfig N L) =
      ambientWilsonAction β := funext (ambientWilsonAction_gaugeMatrixConfig β g)
  have hh := DFunLike.congr_fun h.fderiv V
  rw [hEq] at hh
  exact hh.symm


private theorem trace_gram_real_eq_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (h : (Aᴴ * A).trace.re = 0) : A = 0 := by
  classical
  change Complex.reAddGroupHom (∑ j : Fin N, ∑ i : Fin N, star (A i j) * A i j) = 0 at h
  have hReal (z : ℂ) : (star z * z).re = Complex.normSq z := by
    simp [Complex.mul_re, Complex.normSq_apply]
  simp only [map_sum] at h
  change (∑ j : Fin N, ∑ i : Fin N, (star (A i j) * A i j).re) = 0 at h
  simp only [hReal] at h
  ext i j
  have hcol : (∑ k : Fin N, Complex.normSq (A k j)) ≤ 0 :=
    (Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin N => ∑ i : Fin N, Complex.normSq (A i j))
      (fun j _ => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))
      (Finset.mem_univ j)).trans_eq h
  have hi : Complex.normSq (A i j) ≤ 0 :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun k : Fin N => Complex.normSq (A k j))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans hcol
  rw [Matrix.zero_apply, ← Complex.normSq_eq_zero]
  exact le_antisymm hi (Complex.normSq_nonneg _)

private theorem ambientWilsonGradient_gauge {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (g : Site4D L → SUN N) (U : WilsonMatrixConfig N L) :
    ambientWilsonGradient β (gaugeMatrixConfig g U) = gaugeMatrixConfig g (ambientWilsonGradient β U) := by
  let H := ambientWilsonGradient β (gaugeMatrixConfig g U)
  let K := gaugeMatrixConfig g (ambientWilsonGradient β U)
  let P (X Y : WilsonMatrixConfig N L) : ℝ := ∑ e, ((X e)ᴴ * Y e).trace.re
  have hP (V : WilsonMatrixConfig N L) : P H (gaugeMatrixConfig g V) = P K (gaugeMatrixConfig g V) := by
    have h := ambientWilsonAction_fderiv_gauge β g U V
    rw [ambientWilsonGradient_realTracePairing, ambientWilsonGradient_realTracePairing] at h
    change P H (gaugeMatrixConfig g V) = P (ambientWilsonGradient β U) V at h
    exact h.trans (Finset.sum_congr rfl (fun e _ => (realTrace_pair_gaugeMatrixConfig g _ V e).symm))
  have hE (V : WilsonMatrixConfig N L) : P H V = P K V := by
    simpa only [gaugeMatrixConfig_inv] using hP (gaugeMatrixConfig (fun x => (g x)⁻¹) V)
  let Δ := H-K
  have h0 : ∑ e, ((Δ e)ᴴ * Δ e).trace.re = 0 := by
    change P Δ Δ = 0
    simp only [P, Δ, Pi.sub_apply, conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub,
      Complex.sub_re, Finset.sum_sub_distrib]
    have he := hE Δ
    dsimp only [P, Δ] at he
    simp only [Pi.sub_apply] at he
    rw [he, sub_self]
  funext e
  have hsum := Finset.single_le_sum (fun e _ => trace_gram_real_nonneg (Δ e)) (Finset.mem_univ e)
  have he := trace_gram_real_eq_zero (Δ e) (le_antisymm (hsum.trans_eq h0) (trace_gram_real_nonneg _))
  exact sub_eq_zero.mp he

private theorem lieProjection_unitary_conj' {N : ℕ} (G : SUN N) (A : Matrix (Fin N) (Fin N) ℂ) :
    lieProjection (G.1 * A * G.1ᴴ) = G.1 * lieProjection A * G.1ᴴ := by
  have hU : G.1ᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change G.1ᴴ * G.1ᴴᴴ = 1
    rw [conjTranspose_conjTranspose, sun_conjTranspose_mul_eq_one]
  simpa only [conjTranspose_conjTranspose] using lieProjection_unitary_conj G.1ᴴ A hU

private theorem wilsonLeftLogForce_gauge {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (g : Site4D L → SUN N) (U : WilsonMatrixConfig N L) (e : Link4D L) :
    wilsonLeftLogForce β (gaugeMatrixConfig g U) e =
      (g e.1).1 * wilsonLeftLogForce β U e * (g e.1).1ᴴ := by
  let a := g e.1
  let b := g (shiftSite e.1 e.2)
  let H := ambientWilsonGradient β U e
  unfold wilsonLeftLogForce
  rw [ambientWilsonGradient_gauge]
  change -lieProjection ((a.1 * H * b.1ᴴ) * (a.1 * U e * b.1ᴴ)ᴴ) =
    a.1 * -lieProjection (H * (U e)ᴴ) * a.1ᴴ
  rw [gauge_leg_adj, gauge_leg_mul, lieProjection_unitary_conj']
  simp only [Matrix.mul_neg, Matrix.neg_mul]

theorem wilsonFlowVectorField_gauge {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (g : Site4D L → SUN N) (U : WilsonMatrixConfig N L) :
    wilsonFlowVectorField β (gaugeMatrixConfig g U) = gaugeMatrixConfig g (wilsonFlowVectorField β U) := by
  funext e
  change wilsonLeftLogForce β (gaugeMatrixConfig g U) e * gaugeMatrixConfig g U e =
    gaugeMatrixConfig g (fun e => wilsonLeftLogForce β U e * U e) e
  rw [wilsonLeftLogForce_gauge]
  simp only [gaugeMatrixConfig, gauge_leg_mul]

end

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
