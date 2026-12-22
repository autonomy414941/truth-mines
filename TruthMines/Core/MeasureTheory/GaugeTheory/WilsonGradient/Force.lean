module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Module

/-!
# The finite Wilson gradient and its actual first variation

The matrix extension restricts to the existing Wilson action. The force
is projected to the genuine special-unitary Lie algebra, and the real
trace first variation is computed in every tangent direction.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

open Matrix Set Metric Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology

noncomputable section

/-- The finite ambient space of complex matrix link assignments. -/
abbrev WilsonMatrixConfig (N : ℕ) (L : Fin 4 → ℕ) :=
  Link4D L → Matrix (Fin N) (Fin N) ℂ

/-- The actual Wilson plaquette word, using adjoints on negatively oriented links. -/
def ambientPlaquetteWord {N : ℕ} {L : Fin 4 → ℕ} (U : WilsonMatrixConfig N L)
    (p : Plaquette4D L) : Matrix (Fin N) (Fin N) ℂ :=
  U (p.1.1, p.1.2.1) * U (shiftSite p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))ᴴ * (U (p.1.1, p.1.2.2))ᴴ

private theorem ambientPlaquetteWord_on_SUN {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    ambientPlaquetteWord (fun e => (U e).1) p = (plaquetteHolonomy U p).1 := rfl

/-- Wilson action extended to the full finite matrix space. -/
def ambientWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : WilsonMatrixConfig N L) : ℝ :=
  β * ∑ p : Plaquette4D L, (1 - (ambientPlaquetteWord U p).trace.re / (N : ℝ))

theorem ambientWilsonAction_on_SUN {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    ambientWilsonAction β (fun e => (U e).1) = wilsonAction β U := rfl


private theorem contDiff_finite_sum {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {f : ι → E → F} (s : Finset ι) (h : ∀ k ∈ s, ContDiff ℝ n (f k)) :
    ContDiff ℝ n (fun u => ∑ k ∈ s, f k u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiff_const (c := (0 : F)))
  | insert e s he ih =>
    simp only [Finset.sum_insert he]
    exact (h e (Finset.mem_insert_self _ _)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {n : ℕ∞ω} {f g : E → Matrix (Fin N) (Fin N) ℂ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun u => f u * g u) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  simp only [Matrix.mul_apply]
  exact contDiff_finite_sum _ (fun k _ =>
    (contDiff_pi.1 (contDiff_pi.1 hf i) k).mul (contDiff_pi.1 (contDiff_pi.1 hg k) j))

private theorem contDiff_matrix_conjTranspose {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {n : ℕ∞ω} {f : E → Matrix (Fin N) (Fin N) ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun u => (f u)ᴴ) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (contDiff_pi.1 (contDiff_pi.1 hf j) i)

private theorem contDiff_ambientPlaquetteWord {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (p : Plaquette4D L) :
    ContDiff ℝ ⊤ (fun U : WilsonMatrixConfig N L => ambientPlaquetteWord U p) := by
  unfold ambientPlaquetteWord
  apply contDiff_matrix_mul
  · apply contDiff_matrix_mul
    · exact contDiff_matrix_mul (contDiff_apply ℝ (fun _ : Link4D L => Matrix (Fin N) (Fin N) ℂ) _) (contDiff_apply ℝ (fun _ : Link4D L => Matrix (Fin N) (Fin N) ℂ) _)
    · exact contDiff_matrix_conjTranspose (contDiff_apply ℝ (fun _ : Link4D L => Matrix (Fin N) (Fin N) ℂ) _)
  · exact contDiff_matrix_conjTranspose (contDiff_apply ℝ (fun _ : Link4D L => Matrix (Fin N) (Fin N) ℂ) _)

theorem contDiff_ambientWilsonAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) : ContDiff ℝ ⊤ (ambientWilsonAction (N := N) (L := L) β) := by
  unfold ambientWilsonAction
  apply contDiff_const.mul
  apply contDiff_finite_sum
  intro p _
  apply contDiff_const.sub
  apply ContDiff.div_const
  apply Complex.reCLM.contDiff.comp
  simp only [Matrix.trace, Matrix.diag]
  exact contDiff_finite_sum _ (fun i _ =>
    contDiff_pi.1 (contDiff_pi.1 (contDiff_ambientPlaquetteWord p) i) i)

/-- Orthogonal real-trace projection onto traceless skew-Hermitian matrices. -/
def lieProjection {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let H := A - Aᴴ
  (1/2 : ℂ) • (H - (H.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))

theorem lieProjection_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (lieProjection A)ᴴ = -(lieProjection A) := by
  let H := A - Aᴴ
  have hH : Hᴴ = -H := by
    simp [H, conjTranspose_sub, neg_sub]
  have ht : star H.trace = -H.trace := by
    rw [← trace_conjTranspose, hH, trace_neg]
  have hτ : star (H.trace / (N : ℂ)) = -(H.trace / (N : ℂ)) := by
    rw [star_div₀, ht, star_natCast, neg_div]
  have hhalf : star (1/2 : ℂ) = (1/2 : ℂ) := by simp
  change (((1/2 : ℂ) • (H - (H.trace / (N : ℂ)) • 1)) : Matrix (Fin N) (Fin N) ℂ)ᴴ =
    -((1/2 : ℂ) • (H - (H.trace / (N : ℂ)) • 1))
  rw [conjTranspose_smul, hhalf, conjTranspose_sub, hH, conjTranspose_smul, hτ,
    conjTranspose_one, neg_smul]
  have he : -H - -((H.trace / (N : ℂ)) • 1) = -(H - (H.trace / (N : ℂ)) • 1) := by
    simp [sub_eq_add_neg, add_comm]
  rw [he, smul_neg]

private theorem lieProjection_trace {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) :
    (lieProjection A).trace = 0 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [lieProjection, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, div_mul_cancel₀ _ hn]


private theorem lieProjection_realTrace_pairing {N : ℕ} (A X : Matrix (Fin N) (Fin N) ℂ)
    (hs : Xᴴ = -X) (ht : X.trace = 0) :
    (((lieProjection A)ᴴ * X).trace).re = ((Aᴴ * X).trace).re := by
  have hstar : star (A * X).trace = - (Aᴴ * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hs, Matrix.neg_mul,
      Matrix.trace_neg, Matrix.trace_mul_comm X Aᴴ]
  have hre : (A * X).trace.re = - (Aᴴ * X).trace.re := by
    simpa [Complex.star_def] using congrArg Complex.re hstar
  rw [lieProjection_conjTranspose]
  simp only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
    lieProjection, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.trace_sub, smul_eq_mul, ht, mul_zero, sub_zero, Complex.mul_re,
    Complex.sub_re, hre]
  have hhalf : (1/2 : ℂ).re = 1/2 := by norm_num [Complex.div_re]
  have hhalf' : (1/2 : ℂ).im = 0 := by norm_num [Complex.div_im]
  rw [hhalf, hhalf']
  ring



abbrev EntryIndex (N : ℕ) (L : Fin 4 → ℕ) := Link4D L × (Fin N × Fin N)

def bumpEntry {N : ℕ} {L : Fin 4 → ℕ} (k : EntryIndex N L) (z : ℂ) :
    WilsonMatrixConfig N L := fun e i j => if (e, (i,j)) = k then z else 0

private theorem ambientEntryExpansion {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (V : WilsonMatrixConfig N L) :
    (∑ k : EntryIndex N L, ((V k.1 k.2.1 k.2.2).re • bumpEntry k 1 +
      (V k.1 k.2.1 k.2.2).im • bumpEntry k Complex.I)) = V := by
  funext e i j
  rw [Finset.sum_apply, Matrix.sum_apply]
  have h (k : EntryIndex N L) :
      (V k.1 k.2.1 k.2.2).re • bumpEntry k 1 e i j +
        (V k.1 k.2.1 k.2.2).im • bumpEntry k Complex.I e i j =
      if (e, (i,j)) = k then V e i j else 0 := by
    by_cases hk : (e, (i,j)) = k
    · subst k
      simp [bumpEntry, Complex.real_smul, Complex.re_add_im]
    · simp [bumpEntry, hk]
  trans ∑ k : EntryIndex N L, if (e, (i,j)) = k then V e i j else 0
  · exact Finset.sum_congr rfl (fun k _ => h k)
  · simp

def ambientWilsonGradient {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : WilsonMatrixConfig N L) : WilsonMatrixConfig N L := fun e i j =>
  let D := fderiv ℝ (ambientWilsonAction β) U
  Complex.mk (D (bumpEntry (e, (i,j)) 1)) (D (bumpEntry (e, (i,j)) Complex.I))

private theorem ambientWilsonGradient_entryPairing {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (U V : WilsonMatrixConfig N L) :
    fderiv ℝ (ambientWilsonAction β) U V =
      ∑ k : EntryIndex N L, ((V k.1 k.2.1 k.2.2).re * (ambientWilsonGradient β U k.1 k.2.1 k.2.2).re +
        (V k.1 k.2.1 k.2.2).im * (ambientWilsonGradient β U k.1 k.2.1 k.2.2).im) := by
  conv_lhs => rw [← ambientEntryExpansion V]
  simp [map_sum, ambientWilsonGradient, smul_eq_mul]

private theorem contDiff_ambientWilsonGradient {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) : ContDiff ℝ 1 (ambientWilsonGradient (N := N) (L := L) β) := by
  let S : (Link4D L → Fin N → Fin N → ℂ) → ℝ :=
    fun U => ambientWilsonAction (N := N) (L := L) β U
  have hS : ContDiff ℝ ⊤ S := contDiff_ambientWilsonAction β
  have hD : ContDiff ℝ 1 (fderiv ℝ S) := hS.fderiv_right (by simp)
  have hE (B : WilsonMatrixConfig N L) :
      ContDiff ℝ 1 (fun U => fderiv ℝ (ambientWilsonAction β) U B) :=
    (ContinuousLinearMap.apply ℝ ℝ (show Link4D L → Fin N → Fin N → ℂ from B)).contDiff.comp hD
  apply contDiff_pi.2
  intro e
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  let b1 := bumpEntry (e, (i,j)) 1
  let bI := bumpEntry (e, (i,j)) Complex.I
  have heq : (fun U : WilsonMatrixConfig N L => ambientWilsonGradient β U e i j) =
      fun U => ((fderiv ℝ (ambientWilsonAction β) U b1 : ℝ) : ℂ) +
        (fderiv ℝ (ambientWilsonAction β) U bI) • Complex.I := by
    funext U
    apply Complex.ext <;> simp [ambientWilsonGradient, b1, bI]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp (hE b1)).add ((hE bI).smul contDiff_const)

/-- Negative Wilson action differential in left logarithmic coordinates. -/
def wilsonLeftLogForce {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : WilsonMatrixConfig N L) (e : Link4D L) : Matrix (Fin N) (Fin N) ℂ :=
  -(lieProjection (ambientWilsonGradient β U e * (U e)ᴴ))

theorem wilsonLeftLogForce_in_LieAlgebra {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (β : ℝ) (U : WilsonMatrixConfig N L) (e : Link4D L) :
    (wilsonLeftLogForce β U e)ᴴ = -(wilsonLeftLogForce β U e) ∧ (wilsonLeftLogForce β U e).trace = 0 := by
  simp [wilsonLeftLogForce, lieProjection_conjTranspose, lieProjection_trace hN]


theorem ambientWilsonGradient_realTracePairing {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (U V : WilsonMatrixConfig N L) :
    fderiv ℝ (ambientWilsonAction β) U V =
      ∑ e : Link4D L, (((ambientWilsonGradient β U e)ᴴ * V e).trace).re := by
  rw [ambientWilsonGradient_entryPairing, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin N, ∑ j : Fin N, ((V e i j).re * (ambientWilsonGradient β U e i j).re +
    (V e i j).im * (ambientWilsonGradient β U e i j).im)) =
      Complex.reAddGroupHom (∑ j : Fin N, ∑ i : Fin N,
        star (ambientWilsonGradient β U e i j) * V e i j)
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  change _ = (star (ambientWilsonGradient β U e j i) * V e j i).re
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem wilsonLeftLogForce_exact_firstVariation {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (U Z : WilsonMatrixConfig N L)
    (hz : ∀ e, (Z e)ᴴ = -(Z e) ∧ (Z e).trace = 0) :
    fderiv ℝ (ambientWilsonAction β) U (fun e => Z e * U e) =
      -∑ e : Link4D L, ((wilsonLeftLogForce β U e)ᴴ * Z e).trace.re := by
  rw [ambientWilsonGradient_realTracePairing, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  let H := ambientWilsonGradient β U e
  have hcyc : (Hᴴ * (Z e * U e)).trace = (((H * (U e)ᴴ)ᴴ) * Z e).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (Hᴴ * Z e) (U e), Matrix.mul_assoc]
  change (Hᴴ * (Z e * U e)).trace.re = -((wilsonLeftLogForce β U e)ᴴ * Z e).trace.re
  rw [hcyc]
  simpa only [wilsonLeftLogForce, H, conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg,
    Complex.neg_re, neg_neg] using
    (lieProjection_realTrace_pairing (H * (U e)ᴴ) (Z e) (hz e).1 (hz e).2).symm


private theorem contDiff_lieProjection_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} {n : ℕ∞ω} {f : E → Matrix (Fin N) (Fin N) ℂ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x => lieProjection (f x)) := by
  let H x := f x - (f x)ᴴ
  have hH : ContDiff ℝ n H := hf.sub (contDiff_matrix_conjTranspose hf)
  have hT : ContDiff ℝ n (fun x => (H x).trace) :=
    contDiff_finite_sum _ (fun i _ => contDiff_pi.1 (contDiff_pi.1 hH i) i)
  exact (hH.sub ((hT.div_const (N : ℂ)).smul contDiff_const)).const_smul (1 / 2 : ℂ)

/-- The ambient Wilson gradient vector field used in the link ODE. -/
def wilsonFlowVectorField {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : WilsonMatrixConfig N L) : WilsonMatrixConfig N L := fun e => wilsonLeftLogForce β U e * U e

theorem contDiff_wilsonFlowVectorField {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) : ContDiff ℝ 1 (wilsonFlowVectorField (N := N) (L := L) β) := by
  apply contDiff_pi.2
  intro e
  let E := fun _ : Link4D L => Matrix (Fin N) (Fin N) ℂ
  have hU : ContDiff ℝ 1 (fun U : WilsonMatrixConfig N L => U e) := contDiff_apply ℝ E e
  have hG : ContDiff ℝ 1 (fun U : WilsonMatrixConfig N L => ambientWilsonGradient β U e) :=
    (contDiff_apply ℝ E e).comp (contDiff_ambientWilsonGradient β)
  exact contDiff_matrix_mul (contDiff_lieProjection_comp
    (contDiff_matrix_mul hG (contDiff_matrix_conjTranspose hU))).neg hU

theorem trace_gram_real_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ (Aᴴ * A).trace.re := by
  change 0 ≤ Complex.reAddGroupHom (∑ j : Fin N, ∑ i : Fin N, star (A i j) * A i j)
  simp only [map_sum]
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ (star (A i j) * A i j).re
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith only [sq_nonneg (A i j).re, sq_nonneg (A i j).im]

/-- Forget the unitary and determinant witnesses of a genuine link configuration. -/
abbrev rawGaugeConfig {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    WilsonMatrixConfig N L := fun e => (U e).1

end

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
