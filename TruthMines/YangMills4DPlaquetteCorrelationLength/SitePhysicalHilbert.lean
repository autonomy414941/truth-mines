module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import TruthMines.YangMills4DPlaquetteCorrelationLength.OSReflectionPositivity

/-!
# The completed physical Hilbert space of the periodic Wilson site reflection

We use the exact SU(N) Wilson Gibbs expectation and reflection positivity in
`OSReflectionPositivity`, not a postulated Gram matrix. No invariance of the
positive-time half under a translation around a finite time circle is asserted.
References: Osterwalder–Seiler (1978); Neeb–Ólafsson, Definition 2.1.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory

variable (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (M : ℕ)

/-- Continuous observables determined by the links of the closed positive half.
The submodule operations are the usual pointwise ones, not a new gauge model. -/
def siteObservables : Submodule ℂ (GaugeConfig N L → ℂ) where
  carrier := {F | Continuous F ∧ ∀ U V : GaugeConfig N L,
    (∀ e : Link4D L, IsClosedPosHalfLink M e → U e = V e) → F U = F V}
  zero_mem' := ⟨continuous_const, fun _ _ _ => rfl⟩
  add_mem' := by
    intro F G hF hG
    exact ⟨hF.1.add hG.1, fun U V h => congrArg₂ (· + ·) (hF.2 U V h) (hG.2 U V h)⟩
  smul_mem' := by
    intro c F hF
    exact ⟨hF.1.const_smul c, fun U V h => congrArg (c • ·) (hF.2 U V h)⟩

variable {N L M}

/-- Actual Wilson site-reflected form with normalized complex Gibbs expectations. -/
@[instance_reducible] def wilsonSiteForm (heven : L 0 = 2 * M) (β : ℝ) :
    PreInnerProductSpace.Core ℂ (siteObservables N L M) where
  inner F G := wilsonExpectationC N L β fun U => star (F.val (siteReflectConfig U)) * G.val U
  conj_inner_symm F G := (wilsonExpectationC_siteReflect_symm β G.val F.val).symm
  re_inner_nonneg F := (wilsonExpectationC_siteReflect_pos heven β F.property.1 F.property.2).2
  add_left F G H := by
    change wilsonExpectationC N L β (fun U =>
      star (F.val (siteReflectConfig U) + G.val (siteReflectConfig U)) * H.val U) = _
    simp only [star_add, add_mul]
    exact wilsonExpectationC_add β
      ((F.property.1.comp continuous_siteReflectConfig).star.mul H.property.1)
      ((G.property.1.comp continuous_siteReflectConfig).star.mul H.property.1)
  smul_left F G c := by
    change wilsonExpectationC N L β (fun U => star (c * F.val (siteReflectConfig U)) * G.val U) =
      star c * _
    convert wilsonExpectationC_const_mul β (star c)
      (fun U => star (F.val (siteReflectConfig U)) * G.val U) using 2
    funext U
    rw [star_mul]
    ring

/-- Physical Hilbert space for the actual site-reflected Wilson measure. -/
abbrev WilsonSitePhysicalHilbert (heven : L 0 = 2 * M) (β : ℝ) :=
  FormDomain.PhysicalHilbert (wilsonSiteForm (N := N) heven β)

/-- All normalized site-reflected Wilson correlators are Hilbert inner products,
with an exact null-space condition and dense span without a finite-channel cutoff. -/
theorem wilsonSitePhysicalHilbert_realization (heven : L 0 = 2 * M) (β : ℝ) :
    ∃ q : siteObservables N L M →ₗ[ℂ] WilsonSitePhysicalHilbert (N := N) heven β,
      DenseRange q ∧
      (∀ F G, inner ℂ (q F) (q G) =
        wilsonExpectationC N L β (fun U => star (F.val (siteReflectConfig U)) * G.val U)) ∧
      (∀ F, q F = 0 ↔
        wilsonExpectationC N L β (fun U => star (F.val (siteReflectConfig U)) * F.val U) = 0) :=
  let form := wilsonSiteForm (N := N) heven β
  ⟨FormDomain.quantize form, FormDomain.denseRange_quantize form,
    FormDomain.inner_quantize form, FormDomain.quantize_eq_zero_iff form⟩

/-- The constant observable is in the positive half: it does not require even a single link. -/
def siteOne : siteObservables N L M :=
  ⟨fun _ => 1, continuous_const, fun _ _ _ => rfl⟩

/-- The physical vacuum of the finite normalized Gibbs measure is a unit vector (hence
the constructed Hilbert space is genuinely nonzero, also at `β = 0`). -/
theorem wilsonSiteVacuum_inner (heven : L 0 = 2 * M) (β : ℝ) :
    let q := FormDomain.quantize (wilsonSiteForm (N := N) heven β)
    inner ℂ (q siteOne) (q siteOne) = 1 := by
  dsimp only
  rw [FormDomain.inner_quantize]
  change wilsonExpectationC N L β (fun _ => star (1 : ℂ) * 1) = 1
  simp only [star_one, wilsonExpectationC, mul_one, integral_complex_ofReal]
  exact div_self (Complex.ofReal_ne_zero.mpr (partitionFunction_pos N L β).ne')

end TruthMines.YangMills4DPlaquetteCorrelationLength
