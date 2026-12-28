module

public import TruthMines.Results.VacuumTrappedSurfaces.Statement.Defs

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Three-dimensional Einstein vacuum initial data, trapped 2-surfaces, and `H^{3/2} × H^{1/2}` norms

Core coordinate-geometric and functional-analytic definitions on `ℝ³`
(`Vec3 := EuclideanSpace ℝ (Fin 3)`) for the unconditional negative resolution of the open
question of Jonathan Luk and Georgios Moschidis (*Pure Appl. Math. Q.* **20** (2024), no. 4,
1463–1504, `arXiv:2204.09855v3`, Section 1, p. 2):

* Exact nonlinear 3D Einstein vacuum constraint equations (`SatisfiesVacuumConstraints3`):
  `R(g) + (tr_g k)² - |k|_g² = 0` and `(div_g k)_i - ∂_i (tr_g k) = 0`.
* Compact embedded closed `2`-surfaces (`ClosedSurface3`) and Penrose / Luk–Moschidis
  trapped-surface condition (`IsTrappedSurface3`, Definition 3.3 of `arXiv:2204.09855v3`):
  `tr_{S,g} k + H_g < 0` and `tr_{S,g} k - H_g < 0` everywhere on `S`.
* Inhomogeneous Bessel-potential spaces `H^{3/2}(ℝ³)` (`MemH32_3`, `h32Norm3`) and `H^{1/2}(ℝ³)`
  (`MemH12_3`, `h12Norm3`) via Mathlib's `L²`-Plancherel Fourier transform
  `𝓕 u (ξ) = ∫ e^{-2πi ⟨x, ξ⟩} u(x) dx` with weight `(1 + ‖ξ‖²)^s` (equivalent up to fixed
  `s`-dependent constants, including `2π` frequency-scaling factors, to the Littlewood–Paley
  `B^s_{2,2}(ℝ³)` norm of Definition 3.8), together with Luk–Moschidis's open-domain restriction
  norms `‖·‖_{H^s(Ω)} = inf { ‖ũ‖_{H^s(ℝ³)} : ũ|_Ω = u }` (`h32RestrictNorm3`,
  `h12RestrictNorm3`, `sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`, Definitions 3.8–3.9, p. 7
  of `arXiv:2204.09855v3`).
-/

@[expose] public section

noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real SchwartzMap LineDeriv

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Coordinate differential geometry and 3D Einstein vacuum constraints on `ℝ³` -/















lemma SatisfiesVacuumConstraints3.mono {g k : Sym2Field3} {Ω₁ Ω₂ : Set Vec3}
    (h : SatisfiesVacuumConstraints3 g k Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    SatisfiesVacuumConstraints3 g k Ω₁ where
  riemannian x hx := h.riemannian x (hsub hx)
  symExtrinsic x hx := h.symExtrinsic x (hsub hx)
  hamiltonian x hx := h.hamiltonian x (hsub hx)
  momentum x hx := h.momentum x (hsub hx)









/-! ### 2. `L²` Plancherel Fourier transform and `H^{3/2} × H^{1/2}` restriction norms on `Ω ⊆ ℝ³` -/



lemma l2Fourier3_eq_of_memLp {f : Vec3 → ℝ} (hf : MemLp f 2 (volume : Measure Vec3)) :
    l2Fourier3 f =
      (((𝓕 ((Complex.ofRealCLM.comp_memLp' hf).toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C) :
        Vec3 →ₘ[volume] ℂ) : Vec3 → ℂ) := by
  simp only [l2Fourier3, hf, ↓reduceDIte]

lemma memLp_l2Fourier3 (f : Vec3 → ℝ) :
    MemLp (l2Fourier3 f) 2 (volume : Measure Vec3) := by
  by_cases hf : MemLp f 2 (volume : Measure Vec3)
  · rw [l2Fourier3_eq_of_memLp hf]
    exact Lp.memLp _
  · have h0 : l2Fourier3 f = 0 := by
      simp only [l2Fourier3, hf, ↓reduceDIte]
    rw [h0]
    exact MemLp.zero

lemma integrable_norm_sq_l2Fourier3 (f : Vec3 → ℝ) :
    Integrable (fun ξ : Vec3 => ‖l2Fourier3 f ξ‖ ^ 2) (volume : Measure Vec3) :=
  (memLp_l2Fourier3 f).integrable_norm_pow (by norm_num)

lemma norm_sq_L2Vec3C (w : L2Vec3C) :
    ‖w‖ ^ 2 = ∫ x : Vec3, ‖w x‖ ^ 2 := by
  have hintw : Integrable (fun x : Vec3 => ‖w x‖ ^ 2) volume :=
    (Lp.memLp w).integrable_norm_pow (by norm_num)
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable w)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast _ 2, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hintw.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

/-- Plancherel identity on `L²(ℝ³)`: `∫ ‖𝓕 f (ξ)‖² dξ = ∫ f(x)² dx`. -/
theorem integral_norm_sq_l2Fourier3 {f : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3)) :
    (∫ ξ : Vec3, ‖l2Fourier3 f ξ‖ ^ 2) = ∫ x : Vec3, (f x) ^ 2 := by
  rw [l2Fourier3_eq_of_memLp hf]
  let hfC : MemLp (fun x : Vec3 => (f x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hf
  obtain ⟨u, hu⟩ : ∃ u : L2Vec3C, u = hfC.toLp (fun x : Vec3 => (f x : ℂ)) := ⟨_, rfl⟩
  rw [← hu]
  have hnorm : ‖(𝓕 u : L2Vec3C)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [Lp.norm_fourier_eq]
  rw [← norm_sq_L2Vec3C (𝓕 u), hnorm, norm_sq_L2Vec3C u, hu]
  refine integral_congr_ae ?_
  filter_upwards [hfC.coeFn_toLp] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]




lemma h12Norm3_nonneg (f : Vec3 → ℝ) : 0 ≤ h12Norm3 f :=
  Real.sqrt_nonneg _




lemma h32Norm3_nonneg (f : Vec3 → ℝ) : 0 ≤ h32Norm3 f :=
  Real.sqrt_nonneg _







lemma h12RestrictNorm3_le_of_eqOn {Ω : Set Vec3} {f u : Vec3 → ℝ}
    (hu : MemH12_3 u) (heq : Set.EqOn u f Ω) :
    h12RestrictNorm3 Ω f ≤ h12Norm3 u := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨v, -, -, rfl⟩
    exact h12Norm3_nonneg v
  · exact ⟨u, hu, heq, rfl⟩

lemma h32RestrictNorm3_le_of_eqOn {Ω : Set Vec3} {f u : Vec3 → ℝ}
    (hu : MemH32_3 u) (heq : Set.EqOn u f Ω) :
    h32RestrictNorm3 Ω f ≤ h32Norm3 u := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨v, -, -, rfl⟩
    exact h32Norm3_nonneg v
  · exact ⟨u, hu, heq, rfl⟩

end TruthMines.VacuumTrappedSurfaces
