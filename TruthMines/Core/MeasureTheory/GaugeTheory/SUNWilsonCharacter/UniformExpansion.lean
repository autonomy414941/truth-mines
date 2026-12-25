module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.Toeplitz
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactCentralFourierFusion
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransferKernel
public import Mathlib.Analysis.Matrix.Order

/-! # The full positive and uniformly convergent Wilson character series

The existing positive feature expansion of the native Wilson kinetic
kernel supplies positivity of every finite Gram matrix. Apply the
compact group Bochner theorem using the newly proved genuine SU(N)
character classification. The exact Toeplitz–Bessel coefficients are
the nonnegative Haar coefficients, with no omitted irreducibles.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Finset MeasureTheory Filter Topology
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter

open SUNWeylIntegration SUNWeylCharacter CompactGraph CompactHarmonic WilsonTransfer
variable {N : ℕ}

theorem wilsonUnshifted_inv (β : ℝ) (g : SUN N) :
    wilsonUnshifted β g⁻¹ = wilsonUnshifted β g := by
  have he : (g⁻¹ : SUN N).val = g.valᴴ := rfl
  rw [wilsonUnshifted_apply,wilsonUnshifted_apply,he,Matrix.trace_conjTranspose,
    Complex.star_def,Complex.conj_re]

theorem irrepCharacter_inv (a : IrrepClass (SUN N)) (g : SUN N) :
    irrepCharacter a g⁻¹ = star (irrepCharacter a g) := by
  rw [irrepCharacter_apply,irrepCharacter_apply,map_inv]
  change ((a.representative.matrices g).valᴴ).trace = _
  rw [Matrix.trace_conjTranspose]

/-- The native one-plaquette weight as a continuous complex function. -/
def wilsonWeight (β : ℝ) : C(SUN N,ℂ) :=
  (Real.exp (-β):ℂ) • wilsonUnshifted β

@[simp] theorem wilsonWeight_apply (β : ℝ) (g : SUN N) :
    wilsonWeight β g = (Real.exp (-β*(1-g.val.trace.re/N)):ℂ) := by
  rw [wilsonWeight,ContinuousMap.smul_apply,smul_eq_mul,wilsonUnshifted_apply,
    ← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

/-- Positive type of the exact native Wilson weight for nonnegative
couplings, using the established feature expansion. -/
theorem wilsonWeight_positive (β : ℝ) (hβ : 0≤β) :
    IsPositiveType (wilsonWeight (N := N) β) := by
  intro n xs
  let e (i : Fin n) : Unit → SUN N := fun _ => xs i
  obtain ⟨W,a,b,ha,_,_,he⟩ :=
    wilsonKernelSquareExpansion (E := Unit) (N := N) hβ (1 : C(Unit → SUN N,ℂ))
  let A (w : W) : Matrix (Fin n) (Fin n) ℂ :=
    (a w:ℂ) • Matrix.vecMulVec (star (fun i => b w (e i))) (fun j => b w (e j))
  have hEntry (i j : Fin n) :
      HasSum (fun w => A w i j) (wilsonWeight β ((xs i)⁻¹ * xs j)) := by
    have h := he (e j) (e i)
    have henergy : wilsonKernelEnergy (e j) (e i) =
        1-(((xs i)⁻¹*xs j).val.trace.re)/N := by
      simp only [wilsonKernelEnergy,Fintype.sum_unique,e]
      change 1-((xs j).val*((xs i)⁻¹).val).trace.re/N =
        1-(((xs i)⁻¹).val*(xs j).val).trace.re/N
      rw [Matrix.trace_mul_comm]
    rw [henergy,← wilsonWeight_apply] at h
    simp only [ContinuousMap.one_apply,star_one,mul_one] at h
    convert h using 1
    funext w
    simp only [A,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply]
    ring
  have hMat : HasSum A (Matrix.of fun i j : Fin n => wilsonWeight β ((xs i)⁻¹*xs j)) := by
    change HasSum (fun w (i j : Fin n) => A w i j)
      (fun i j : Fin n => wilsonWeight β ((xs i)⁻¹*xs j))
    simp only [HasSum,tendsto_pi_nhds,Finset.sum_apply]
    intro i j
    exact hEntry i j
  have hA (w : W) : (A w).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_star_self (fun i : Fin n => b w (e i))).smul
      (RCLike.ofReal_nonneg.2 (ha w))
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hMat
    (Filter.Eventually.of_forall fun s => Matrix.posSemidef_sum s fun w _ => hA w)

/-- The unshifted weight is also positive type (positive scalar
multiple of the native Wilson weight). -/
theorem wilsonUnshifted_positive (β : ℝ) (hβ : 0≤β) :
    IsPositiveType (wilsonUnshifted (N := N) β) := by
  intro n xs
  have hc : (0:ℂ) ≤ (Real.exp β:ℂ) := RCLike.ofReal_nonneg.2 (Real.exp_pos β).le
  have h := (wilsonWeight_positive (N := N) β hβ n xs).smul hc
  have he : (Real.exp β:ℂ) •
      (Matrix.of fun i j : Fin n => wilsonWeight β ((xs i)⁻¹*xs j)) =
      (Matrix.of fun i j : Fin n => wilsonUnshifted β ((xs i)⁻¹*xs j)) := by
    ext i j
    change (Real.exp β:ℂ)*((Real.exp (-β):ℂ)*wilsonUnshifted β ((xs i)⁻¹*xs j)) = _
    rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,
      Complex.ofReal_one,one_mul]
    rfl
  change Matrix.PosSemidef ((Real.exp β:ℂ) •
    (Matrix.of fun i j : Fin n => wilsonWeight β ((xs i)⁻¹*xs j))) at h
  change Matrix.PosSemidef (Matrix.of fun i j : Fin n => wilsonUnshifted β ((xs i)⁻¹*xs j))
  exact (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.PosSemidef) he).mp h

private theorem bochner_coefficient (β : ℝ) (a : IrrepClass (SUN N)) :
    bochnerWeightedTrace (sunHaar N) (wilsonUnshifted β) a =
      (a.dimension:ℂ) * characterPair (wilsonUnshifted β) (irrepCharacter a) := by
  rw [bochnerWeightedTrace_eq_integral,characterPair_apply]
  congr 1
  rw [← integral_inv_eq_self (fun g : SUN N => wilsonUnshifted β g *
    (euclideanIrrep a).character g) (sunHaar N)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    change wilsonUnshifted β g⁻¹ * (euclideanIrrep a).character g⁻¹ =
      wilsonUnshifted β g * star (irrepCharacter a g)
    rw [euclideanIrrep_character,wilsonUnshifted_inv]
    have he : (asRepresentation a.representative.matrices).character g⁻¹ =
        irrepCharacter a g⁻¹ := by
      rw [irrepCharacter_apply]
      change LinearMap.trace ℂ (Fin a.dimension → ℂ) (a.representative.matrices g⁻¹).val.toLin' = _
      simp
    rw [he,irrepCharacter_inv]

private theorem weightedTrace_nonneg (β : ℝ) (hβ : 0≤β) (a : IrrepClass (SUN N)) :
    0 ≤ (a.dimension:ℂ)*characterPair (wilsonUnshifted β) (irrepCharacter a) := by
  rw [← bochner_coefficient]
  exact bochnerWeightedTrace_nonneg_of_positive (sunHaar N) (wilsonUnshifted_positive β hβ) a

/-- Every exact Bessel Toeplitz coefficient is a nonnegative real
number at nonnegative real Wilson coupling. -/
theorem wilsonCoefficient_nonneg (hN : 0<N) (β : ℝ) (hβ : 0≤β) (k : AlternantIndex N) :
    0 ≤ wilsonCoefficient hN β k := by
  have h := weightedTrace_nonneg β hβ (weylIrrepEquiv hN k)
  have hd : (0:ℝ) < ((weylIrrepEquiv hN k).dimension:ℝ) := by positivity
  change 0 ≤ ((weylIrrepEquiv hN k).dimension:ℂ) * wilsonCoefficient hN β k at h
  have hr := Complex.nonneg_iff.mp h
  simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero] at hr
  refine Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right hr.1 hd,?_⟩
  exact ((mul_eq_zero.mp hr.2.symm).resolve_left (ne_of_gt hd)).symm

private theorem bochner_term_inv (β : ℝ) (a : IrrepClass (SUN N)) (g : SUN N) :
    bochnerFourierTerm (sunHaar N) (wilsonUnshifted β) a g⁻¹ =
      characterPair (wilsonUnshifted β) (irrepCharacter a) * irrepCharacter a g := by
  rw [bochnerFourierTerm,inverseFourierBlock_central (sunHaar N) _ (wilsonUnshifted_central β)]
  rw [ContinuousMap.smul_apply,smul_eq_mul,bochner_coefficient,normalizedCharacter_apply,inv_inv]
  have he : (asRepresentation a.representative.matrices).character g = irrepCharacter a g := by
    rw [irrepCharacter_apply]
    change LinearMap.trace ℂ (Fin a.dimension → ℂ) (a.representative.matrices g).val.toLin' = _
    simp
  rw [he]
  have hn : (a.dimension:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a.representative.dimensionMinusOne
  field_simp

/-- The **full Wilson character expansion** for all positive integer
N and nonnegative real coupling, convergent in the continuous
function norm on the actual compact group. -/
theorem hasSum_wilson_character (hN : 0<N) (β : ℝ) (hβ : 0≤β) :
    HasSum (fun k : AlternantIndex N => wilsonCoefficient hN β k •
      irrepCharacter (weylIrrepEquiv hN k)) (wilsonUnshifted β) := by
  let f := wilsonUnshifted (N := N) β
  have h := ((compactHausdorffGroupBochner (sunHaar N) f).2 (wilsonUnshifted_positive β hβ)).2.2.1
  have hk := (weylIrrepEquiv hN).hasSum_iff.mpr h
  let invMap : C(SUN N,SUN N) := ⟨Inv.inv,continuous_inv⟩
  let E := ContinuousMap.compRightAlgHom ℂ ℂ invMap
  have hE := ContinuousMap.compRightAlgHom_continuous ℂ ℂ invMap
  have hsum := hk.map E.toAddMonoidHom hE
  have hf : E f=f := by ext g; exact wilsonUnshifted_inv β g
  change HasSum (fun k => E (bochnerFourierTerm (sunHaar N) f (weylIrrepEquiv hN k))) (E f) at hsum
  rw [hf] at hsum
  convert hsum using 1
  funext k
  ext g
  symm
  exact bochner_term_inv β (weylIrrepEquiv hN k) g

/-- The sum of the nonnegative character coefficients weighted by
their actual dimensions is exactly exp(β). -/
theorem hasSum_wilson_dimension_coeff (hN : 0<N) (β : ℝ) (hβ : 0≤β) :
    HasSum (fun k : AlternantIndex N => ((weylIrrepEquiv hN k).dimension:ℂ) * wilsonCoefficient hN β k)
      (Real.exp β:ℂ) := by
  have h := ((compactHausdorffGroupBochner (sunHaar N) (wilsonUnshifted (N := N) β)).2
    (wilsonUnshifted_positive β hβ)).2.2.2
  have hk := (weylIrrepEquiv hN).hasSum_iff.mpr h
  have h1 : wilsonUnshifted (N := N) β 1 = (Real.exp β:ℂ) := by
    rw [wilsonUnshifted_apply]
    change (Real.exp (β*((1 : Matrix (Fin N) (Fin N) ℂ).trace).re/N):ℂ) = _
    rw [Matrix.trace_one,Fintype.card_fin,Complex.natCast_re]
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  change HasSum (fun k => bochnerWeightedTrace (sunHaar N) (wilsonUnshifted β) (weylIrrepEquiv hN k)) _ at hk
  rw [h1] at hk
  simpa only [bochner_coefficient,wilsonCoefficient] using hk

theorem character_norm_point (a : IrrepClass (SUN N)) (g : SUN N) :
    ‖irrepCharacter a g‖ ≤ (a.dimension:ℝ) := by
  simp only [irrepCharacter_apply,Matrix.trace,Matrix.diag]
  exact (norm_sum_le _ _).trans (by
    calc
      (∑ i : Fin a.dimension, ‖(a.representative.matrices g).val i i‖) ≤
        ∑ _ : Fin a.dimension, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary (a.representative.matrices g).prop i i
      _ = _ := by simp)

/-- Absolute uniform convergence of the ordinary Wilson character
series. In particular it may be integrated against arbitrary finite
Haar lattice tensor networks. -/
theorem summable_wilson_character_norm (hN : 0<N) (β : ℝ) (hβ : 0≤β) :
    Summable (fun k : AlternantIndex N => ‖wilsonCoefficient hN β k •
      irrepCharacter (weylIrrepEquiv hN k)‖) := by
  have hsum := Complex.reCLM.hasSum (hasSum_wilson_dimension_coeff hN β hβ)
  have hmajor : Summable (fun k : AlternantIndex N =>
      ‖wilsonCoefficient hN β k‖ * ((weylIrrepEquiv hN k).dimension:ℝ)) := by
    apply hsum.summable.congr
    intro k
    have hre : (wilsonCoefficient hN β k).re = ‖wilsonCoefficient hN β k‖ := by
      rw [← Complex.ofReal_re (‖wilsonCoefficient hN β k‖),← Complex.eq_coe_norm_of_nonneg (wilsonCoefficient_nonneg hN β hβ k)]
    change (((weylIrrepEquiv hN k).dimension:ℂ)*wilsonCoefficient hN β k).re = _
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,hre,mul_comm]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hmajor
  intro k
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (ContinuousMap.norm_le _ (Nat.cast_nonneg _)).2
  exact character_norm_point _
end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter
