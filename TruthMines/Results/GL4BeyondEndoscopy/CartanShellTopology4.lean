-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanUnitCoordinates4

/-! # Compact positive-volume reference shells of the three native Cartans

The actual group ranges are closed as the invertible parts of finite-dimensional
real linear subspaces. Their reference shells are closed and bounded in entry
coordinates, with determinant bounded away from zero; an explicit open shell
inside each gives nonempty interior. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Set Topology MeasureTheory
open scoped Classical Matrix Matrix.Norms.Operator ENNReal Topology BigOperators
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

theorem isClosed_splitTorus4 : IsClosed (splitTorus4 : Set RealGL4) := by
  let f : V4 →ₗ[ℝ] M4 := (Matrix.diagonalAlgHom (n := Fin 4) (α := ℝ) ℝ).toLinearMap
  have he : (splitTorus4 : Set RealGL4) = (fun g : RealGL4 => g.val) ⁻¹' (f.range : Set M4) := by
    ext g
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨fun i => (u i:ℝ),rfl⟩
    · rintro ⟨u,hu⟩
      exact splitBlock_mem4 g u hu.symm
  rw [he]
  exact (Submodule.closed_of_finiteDimensional f.range).preimage (realGL_chart 4).continuous

theorem isClosed_mixedTorus4 : IsClosed (mixedTorus4 : Set RealGL4) := by
  let f := mixedCartanAlg4.toLinearMap
  have he : (mixedTorus4 : Set RealGL4) = (fun g : RealGL4 => g.val) ⁻¹' (f.range : Set M4) := by
    ext g
    constructor
    · rintro ⟨⟨a,b,z⟩,rfl⟩
      exact ⟨((a:ℝ),(b:ℝ),(z:ℂ)),rfl⟩
    · rintro ⟨⟨a,b,z⟩,h⟩
      exact mixedBlock_mem4 g a b z h.symm
  rw [he]
  exact (Submodule.closed_of_finiteDimensional f.range).preimage (realGL_chart 4).continuous

theorem isClosed_ellipticTorus4 : IsClosed (ellipticTorus4 : Set RealGL4) := by
  let f := ellipticCartanAlg4.toLinearMap
  have he : (ellipticTorus4 : Set RealGL4) = (fun g : RealGL4 => g.val) ⁻¹' (f.range : Set M4) := by
    ext g
    constructor
    · rintro ⟨⟨z,w⟩,rfl⟩
      exact ⟨((z:ℂ),(w:ℂ)),rfl⟩
    · rintro ⟨⟨z,w⟩,h⟩
      exact ellipticBlock_mem4 g z w h.symm
  rw [he]
  exact (Submodule.closed_of_finiteDimensional f.range).preimage (realGL_chart 4).continuous

private theorem compact_group_shell4 (H : Subgroup RealGL4)
    (hH : IsClosed (H : Set RealGL4)) (B : Set H) (hB : IsClosed B) (R : ℝ)
    (hb : ∀ g ∈ B, ∀ i j : Fin 4, |g.val.val i j| ≤ R)
    (hd : ∀ g ∈ B, 1 ≤ |g.val.val.det|) : IsCompact B := by
  let K₀ : Set M4 := Set.pi Set.univ (fun _ : Fin 4 => Set.pi Set.univ (fun _ : Fin 4 => Icc (-R) R))
  let K : Set M4 := K₀ ∩ {A | 1 ≤ |A.det|}
  have hK₀ : IsCompact K₀ := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact K := hK₀.inter_right (isClosed_le continuous_const continuous_id.matrix_det.abs)
  let v : RealGL4 → M4 := fun g => g.val
  have hi : K ⊆ Set.range v := by
    intro A hA
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (by
      intro h; have h' := hA.2; change 1 ≤ |A.det| at h'; rw [h,abs_zero] at h'; norm_num at h'),rfl⟩
  have hL : IsCompact (v ⁻¹' K) := by
    apply (realGL_chart 4).isEmbedding.isCompact_iff.mpr
    change IsCompact (v '' (v ⁻¹' K))
    rw [Set.image_preimage_eq_inter_range,Set.inter_eq_self_of_subset_left hi]
    exact hK
  have hM := hH.isClosedEmbedding_subtypeVal.isCompact_preimage hL
  refine hM.of_isClosed_subset hB ?_
  intro g hg
  refine ⟨?_,hd g hg⟩
  intro i _ j _
  exact abs_le.mp (hb g hg i j)

/-- Reference shells, definitionally the sets used in the frozen quotient
normalizations 16, 8π and 4π². -/
def splitShell4 : Set splitTorus4 :=
  {t | ∀ i : Fin 4, |t.val.val i i| ∈ Icc (1:ℝ) (Real.exp 1)}

def mixedShell4 : Set mixedTorus4 :=
  {t | |t.val.val 0 0| ∈ Icc (1:ℝ) (Real.exp 1) ∧
    |t.val.val 1 1| ∈ Icc (1:ℝ) (Real.exp 1) ∧
    t.val.val 2 2 ^ 2 + t.val.val 3 2 ^ 2 ∈ Icc (1:ℝ) (Real.exp 1)}

def ellipticShell4 : Set ellipticTorus4 :=
  {t | t.val.val 0 0 ^ 2 + t.val.val 1 0 ^ 2 ∈ Icc (1:ℝ) (Real.exp 1) ∧
    t.val.val 2 2 ^ 2 + t.val.val 3 2 ^ 2 ∈ Icc (1:ℝ) (Real.exp 1)}

private theorem continuous_cartan_entry4 (H : Subgroup RealGL4) (i j : Fin 4) :
    Continuous (fun t : H => t.val.val i j) := by
  exact (continuous_apply j).comp ((continuous_apply i).comp
    ((realGL_chart 4).continuous.comp continuous_subtype_val))

private theorem isClosed_splitShell4 : IsClosed splitShell4 := by
  rw [show splitShell4 = (⋂ i : Fin 4, (fun t : splitTorus4 => |t.val.val i i|) ⁻¹' Icc 1 (Real.exp 1)) by
    ext t
    simp [splitShell4]]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_cartan_entry4 splitTorus4 i i).abs

private theorem isClosed_mixedShell4 : IsClosed mixedShell4 := by
  exact (isClosed_Icc.preimage (continuous_cartan_entry4 mixedTorus4 0 0).abs).inter
    ((isClosed_Icc.preimage (continuous_cartan_entry4 mixedTorus4 1 1).abs).inter
      (isClosed_Icc.preimage ((continuous_cartan_entry4 mixedTorus4 2 2).pow 2 |>.add
        ((continuous_cartan_entry4 mixedTorus4 3 2).pow 2))))

private theorem isClosed_ellipticShell4 : IsClosed ellipticShell4 := by
  exact (isClosed_Icc.preimage ((continuous_cartan_entry4 ellipticTorus4 0 0).pow 2 |>.add
      ((continuous_cartan_entry4 ellipticTorus4 1 0).pow 2))).inter
    (isClosed_Icc.preimage ((continuous_cartan_entry4 ellipticTorus4 2 2).pow 2 |>.add
      ((continuous_cartan_entry4 ellipticTorus4 3 2).pow 2)))

private theorem real_exp_one_ge_one4 : (1:ℝ) ≤ Real.exp 1 := by
  simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ)≤1 by norm_num)

private theorem complex_components_le_shell4 (z : ℂ) (h : z.re^2+z.im^2 ≤ Real.exp 1) :
    |z.re| ≤ Real.exp 1 ∧ |z.im| ≤ Real.exp 1 := by
  have he := real_exp_one_ge_one4
  have hn : ‖z‖^2 ≤ Real.exp 1 := by rw [Complex.sq_norm,Complex.normSq_apply]; nlinarith
  have hnorm : ‖z‖ ≤ Real.exp 1 := by nlinarith [norm_nonneg z]
  exact ⟨(Complex.abs_re_le_norm z).trans hnorm,(Complex.abs_im_le_norm z).trans hnorm⟩

theorem isCompact_splitShell4 : IsCompact splitShell4 := by
  apply compact_group_shell4 splitTorus4 isClosed_splitTorus4 _ isClosed_splitShell4 (Real.exp 1)
  · rintro ⟨_,a,rfl⟩ ha i j
    by_cases hij : i=j
    · subst j; exact (ha i).2
    · change |(Matrix.diagonal (fun i => (a i:ℝ))) i j| ≤ _
      simp [hij,(Real.exp_pos 1).le]
  · rintro ⟨_,a,rfl⟩ ha
    change 1 ≤ |(Matrix.diagonal (fun i => (a i:ℝ))).det|
    rw [Matrix.det_diagonal,Finset.abs_prod]
    have h : ∀ i : Fin 4, 1 ≤ |(a i:ℝ)| := fun i => by
      have hi := (ha i).1
      change 1 ≤ |(Matrix.diagonal (fun i => (a i:ℝ))) i i| at hi
      rwa [Matrix.diagonal_apply_eq] at hi
    rw [Fin.prod_univ_four]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (h 0) (h 1)) (h 2)) (h 3)

theorem isCompact_mixedShell4 : IsCompact mixedShell4 := by
  apply compact_group_shell4 mixedTorus4 isClosed_mixedTorus4 _ isClosed_mixedShell4 (Real.exp 1)
  · rintro ⟨_,⟨a,b,z⟩,rfl⟩ h i j
    have ha : |(a:ℝ)| ≤ Real.exp 1 := h.1.2
    have hb : |(b:ℝ)| ≤ Real.exp 1 := h.2.1.2
    have hc : |(z:ℂ).re| ≤ Real.exp 1 ∧ |(z:ℂ).im| ≤ Real.exp 1 := complex_components_le_shell4 _ h.2.2.2
    change |mixedMat4 (a:ℝ) (b:ℝ) (z:ℂ) i j| ≤ _
    fin_cases i <;> fin_cases j <;> simp [mixedMat4,ha,hb,hc,(Real.exp_pos 1).le]
  · rintro ⟨_,⟨a,b,z⟩,rfl⟩ h
    have ha : 1 ≤ |(a:ℝ)| := h.1.1
    have hb : 1 ≤ |(b:ℝ)| := h.2.1.1
    have hz : 1 ≤ ‖(z:ℂ)‖^2 := by
      have hZ : 1 ≤ (z:ℂ).re^2+(z:ℂ).im^2 := h.2.2.1
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa only [pow_two] using hZ
    change 1 ≤ |(mixedMat4 (a:ℝ) (b:ℝ) (z:ℂ)).det|
    rw [det_mixedMat4,abs_mul,abs_mul,show |‖(z:ℂ)‖^2| = ‖(z:ℂ)‖^2 from abs_of_nonneg (sq_nonneg _)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hz

theorem isCompact_ellipticShell4 : IsCompact ellipticShell4 := by
  apply compact_group_shell4 ellipticTorus4 isClosed_ellipticTorus4 _ isClosed_ellipticShell4 (Real.exp 1)
  · rintro ⟨_,⟨z,w⟩,rfl⟩ h i j
    have hz := complex_components_le_shell4 (z:ℂ) h.1.2
    have hw := complex_components_le_shell4 (w:ℂ) h.2.2
    change |ellipticMat4 (z:ℂ) (w:ℂ) i j| ≤ _
    fin_cases i <;> fin_cases j <;> simp [ellipticMat4,hz,hw,(Real.exp_pos 1).le]
  · rintro ⟨_,⟨z,w⟩,rfl⟩ h
    have hz : 1 ≤ ‖(z:ℂ)‖^2 := by
      have hZ : 1 ≤ (z:ℂ).re^2+(z:ℂ).im^2 := h.1.1
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa only [pow_two] using hZ
    have hw : 1 ≤ ‖(w:ℂ)‖^2 := by
      have hW : 1 ≤ (w:ℂ).re^2+(w:ℂ).im^2 := h.2.1
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa only [pow_two] using hW
    change 1 ≤ |(ellipticMat4 (z:ℂ) (w:ℂ)).det|
    rw [det_ellipticMat4,abs_of_nonneg (by positivity)]
    exact one_le_mul_of_one_le_of_one_le hz hw

private def shellRho4 : ℝ := Real.exp (1/4 : ℝ)
private theorem shellRho_mem4 : shellRho4 ∈ Ioo (1:ℝ) (Real.exp 1) := by
  exact ⟨by simpa [shellRho4,← Real.exp_zero] using Real.exp_lt_exp.mpr (show (0:ℝ)<1/4 by norm_num),
    Real.exp_lt_exp.mpr (by norm_num)⟩
private theorem shellRho_sq_mem4 : shellRho4^2 ∈ Ioo (1:ℝ) (Real.exp 1) := by
  rw [show shellRho4^2 = Real.exp (1/2:ℝ) by dsimp [shellRho4]; rw [← Real.exp_nat_mul]; norm_num]
  exact ⟨by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0:ℝ)<1/2 by norm_num),
    Real.exp_lt_exp.mpr (by norm_num)⟩
private def shellRealUnit4 : ℝˣ := Units.mk0 shellRho4 (Real.exp_ne_zero _)
private def shellComplexUnit4 : ℂˣ := Units.mk0 (shellRho4:ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

theorem splitShell4_interior_nonempty : (interior splitShell4).Nonempty := by
  let U : Set splitTorus4 := ⋂ i : Fin 4, (fun t : splitTorus4 => |t.val.val i i|) ⁻¹' Ioo 1 (Real.exp 1)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_cartan_entry4 splitTorus4 i i).abs
  have hsub : U ⊆ splitShell4 := by
    intro g hg i
    have hi := Set.mem_iInter.mp hg i
    exact ⟨hi.1.le,hi.2.le⟩
  let t : splitTorus4 := ⟨splitTorusHom4 (fun _ => shellRealUnit4),⟨_,rfl⟩⟩
  refine ⟨t,interior_mono hsub ?_⟩
  rw [hU.interior_eq]
  apply Set.mem_iInter.mpr
  intro i
  change |(Matrix.diagonal (fun _ : Fin 4 => shellRho4)) i i| ∈ Ioo 1 (Real.exp 1)
  rw [Matrix.diagonal_apply_eq,abs_of_pos (show 0 < shellRho4 from Real.exp_pos _)]
  exact shellRho_mem4

theorem mixedShell4_interior_nonempty : (interior mixedShell4).Nonempty := by
  let U : Set mixedTorus4 := {t | |t.val.val 0 0| ∈ Ioo (1:ℝ) (Real.exp 1) ∧
    |t.val.val 1 1| ∈ Ioo (1:ℝ) (Real.exp 1) ∧
    t.val.val 2 2 ^ 2 + t.val.val 3 2 ^ 2 ∈ Ioo (1:ℝ) (Real.exp 1)}
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_cartan_entry4 mixedTorus4 0 0).abs).inter
      ((isOpen_Ioo.preimage (continuous_cartan_entry4 mixedTorus4 1 1).abs).inter
        (isOpen_Ioo.preimage ((continuous_cartan_entry4 mixedTorus4 2 2).pow 2 |>.add
          ((continuous_cartan_entry4 mixedTorus4 3 2).pow 2))))
  have hsub : U ⊆ mixedShell4 := fun t ht =>
    ⟨⟨ht.1.1.le,ht.1.2.le⟩,⟨ht.2.1.1.le,ht.2.1.2.le⟩,⟨ht.2.2.1.le,ht.2.2.2.le⟩⟩
  let t : mixedTorus4 := ⟨mixedTorusHom4 (shellRealUnit4,shellRealUnit4,shellComplexUnit4),⟨_,rfl⟩⟩
  refine ⟨t,interior_mono hsub ?_⟩
  rw [hU.interior_eq]
  change |shellRho4| ∈ Ioo 1 (Real.exp 1) ∧ |shellRho4| ∈ Ioo 1 (Real.exp 1) ∧
    (shellRho4:ℂ).re^2+(shellRho4:ℂ).im^2 ∈ Ioo 1 (Real.exp 1)
  rw [abs_of_pos (show 0 < shellRho4 from Real.exp_pos _)]
  simpa using And.intro shellRho_mem4 (And.intro shellRho_mem4 shellRho_sq_mem4)

theorem ellipticShell4_interior_nonempty : (interior ellipticShell4).Nonempty := by
  let U : Set ellipticTorus4 := {t | t.val.val 0 0 ^ 2 + t.val.val 1 0 ^ 2 ∈ Ioo (1:ℝ) (Real.exp 1) ∧
    t.val.val 2 2 ^ 2 + t.val.val 3 2 ^ 2 ∈ Ioo (1:ℝ) (Real.exp 1)}
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage ((continuous_cartan_entry4 ellipticTorus4 0 0).pow 2 |>.add
      ((continuous_cartan_entry4 ellipticTorus4 1 0).pow 2))).inter
    (isOpen_Ioo.preimage ((continuous_cartan_entry4 ellipticTorus4 2 2).pow 2 |>.add
      ((continuous_cartan_entry4 ellipticTorus4 3 2).pow 2)))
  have hsub : U ⊆ ellipticShell4 := fun t ht => ⟨⟨ht.1.1.le,ht.1.2.le⟩,⟨ht.2.1.le,ht.2.2.le⟩⟩
  let t : ellipticTorus4 := ⟨ellipticTorusHom4 (shellComplexUnit4,shellComplexUnit4),⟨_,rfl⟩⟩
  refine ⟨t,interior_mono hsub ?_⟩
  rw [hU.interior_eq]
  change (shellRho4:ℂ).re^2+(shellRho4:ℂ).im^2 ∈ Ioo 1 (Real.exp 1) ∧
    (shellRho4:ℂ).re^2+(shellRho4:ℂ).im^2 ∈ Ioo 1 (Real.exp 1)
  simpa using And.intro shellRho_sq_mem4 shellRho_sq_mem4

end TruthMines.Results.GL4BeyondEndoscopy
