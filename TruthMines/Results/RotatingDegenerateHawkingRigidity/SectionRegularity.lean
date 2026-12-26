module

import Mathlib.Analysis.InnerProductSpace.Calculus
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.GaussianNullJets

/-!
# Regularity of the section Gram matrix and generator

The augmented Gram matrix is defined without a choice of polar coordinates. A
nonzero determinant at the point suffices to differentiate the generator there.
The same argument applies to a general smooth section and the Kerr witness.
-/

@[expose] public noncomputable section

open Filter Matrix Set TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

lemma contDiff_sphereTangentProj3_const (v : Vec3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => sphereTangentProj3 q v) := by
  have h_in : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => @inner ℝ Vec3 _ q v) :=
    contDiff_id.inner ℝ contDiff_const
  exact contDiff_const.sub (h_in.smul contDiff_id)

private lemma contDiffOn_sectionGramMat3_entry
    {g : Sym2Field4} {Ω : Set Vec4} {ι : Vec3 → Vec4}
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι)
    (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => sectionGramMat3 g ι q i j) (ι ⁻¹' Ω) := by
  have hq (a : Fin 3) : ContDiff ℝ ∞ (fun q : Vec3 => q a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff
  have hd : ContDiff ℝ ∞ (fderiv ℝ ι) := hι_sm.fderiv_right (by simp)
  have hV (a : Fin 3) (μ : Fin 4) : ContDiff ℝ ∞
      (fun q : Vec3 => fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 a)) μ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp
      (hd.clm_apply (contDiff_sphereTangentProj3_const (basisVec3 a)))
  unfold sectionGramMat3 bilinForm4
  refine ((hq i).mul (hq j)).contDiffOn.add (ContDiffOn.sum fun μ _ =>
    ContDiffOn.sum fun ν _ => ?_)
  exact (((hg_sm μ ν).comp hι_sm.contDiffOn (mapsTo_preimage ι Ω)).mul
    (hV i μ).contDiffOn).mul (hV j ν).contDiffOn

lemma contDiffOn_sectionGramMat3_det
    {g : Sym2Field4} {Ω : Set Vec4} {ι : Vec3 → Vec4}
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (sectionGramMat3 g ι q).det) (ι ⁻¹' Ω) := by
  exact Coordinate.smooth_det (contDiffOn_sectionGramMat3_entry hg_sm hι_sm)

lemma contDiffOn_sectionShiftParam3
    {g : Sym2Field4} {T : VecField4} {Ω : Set Vec4} {ι : Vec3 → Vec4} {U₃ : Set Vec3}
    (hU_sub : U₃ ⊆ ι ⁻¹' Ω)
    (hdet_ne : ∀ q ∈ U₃, (sectionGramMat3 g ι q).det ≠ 0)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T Ω)
    (hι_sm : ContDiff ℝ (⊤ : ℕ∞) ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sectionShiftParam3 g T ι) U₃ := by
  have hGinv := Coordinate.smooth_inv (g := sectionGramMat3 g ι)
    (fun i j => (contDiffOn_sectionGramMat3_entry hg_sm hι_sm i j).mono hU_sub) hdet_ne
  have hdfι : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ι) :=
    hι_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hT_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => T (ι q)) U₃ :=
    hT_sm.comp hι_sm.contDiffOn (mapsTo_preimage ι Ω |>.mono_left hU_sub)
  have hb : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 =>
        bilinForm4 (g (ι q)) (T (ι q)) (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)))) U₃ := by
    intro j
    have hVj : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j))) :=
      hdfι.clm_apply (contDiff_sphereTangentProj3_const (basisVec3 j))
    unfold bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hg_sm μ ν).comp hι_sm.contDiffOn (mapsTo_preimage ι Ω |>.mono_left hU_sub)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hT_comp)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp hVj).contDiffOn
  unfold sectionShiftParam3
  exact ContDiffOn.sum fun i _ =>
    (ContDiffOn.sum fun j _ => (hGinv i j).mul (hb j)).smul
      (contDiff_sphereTangentProj3_const (basisVec3 i)).contDiffOn

lemma contDiffOn_sectionGeneratorVec4
    {g : Sym2Field4} {T : VecField4} {Ω : Set Vec4} {ι : Vec3 → Vec4} {U : Set Vec3}
    (hU : U ⊆ ι ⁻¹' Ω) (hdet : ∀ q ∈ U, (sectionGramMat3 g ι q).det ≠ 0)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hT : ContDiffOn ℝ ∞ T Ω) (hι : ContDiff ℝ ∞ ι) :
    ContDiffOn ℝ ∞ (sectionGeneratorVec4 g T ι) U := by
  have hshift := contDiffOn_sectionShiftParam3 hU hdet hg hT hι
  have hd : ContDiff ℝ ∞ (fderiv ℝ ι) := hι.fderiv_right (by simp)
  exact (hT.comp hι.contDiffOn (fun _ hz => hU hz)).sub (hd.contDiffOn.clm_apply hshift)

lemma differentiableAt_sectionGenerator_coord
    {g : Sym2Field4} {T : VecField4} {Ω : Set Vec4} {ι : Vec3 → Vec4} {q : Vec3}
    (ho : IsOpen Ω) (hq : ι q ∈ Ω) (hdet : (sectionGramMat3 g ι q).det ≠ 0)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hT : ContDiffOn ℝ ∞ T Ω) (hι : ContDiff ℝ ∞ ι) (i : Fin 4) :
    DifferentiableAt ℝ (fun w => sectionGeneratorVec4 g T ι w i) q := by
  let U := {z ∈ ι ⁻¹' Ω | (sectionGramMat3 g ι z).det ≠ 0}
  have hU : IsOpen U := (contDiffOn_sectionGramMat3_det hg hι).continuousOn.isOpen_inter_preimage
    (ho.preimage hι.continuous) isOpen_compl_singleton
  have hgen := contDiffOn_sectionGeneratorVec4 (U := U) (fun _ hz => hz.1)
    (fun _ hz => hz.2) hg hT hι
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp q
    ((hgen.contDiffAt (hU.mem_nhds ⟨hq, hdet⟩)).differentiableAt (by simp))

end TruthMines.Results.RotatingDegenerateHawkingRigidity
