-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticArchRescale4
public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalCompactSupport4
public import TruthMines.Results.GL4BeyondEndoscopy.RegularCentralizerUnitCompact4
public import TruthMines.Results.GL4BeyondEndoscopy.RationalQuarticClasses4
public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrbitalConjugacy4

/-! # Compact coefficient support and exact finite arithmetic sampling -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Set MeasureTheory
open scoped Classical Matrix Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Compact support modulo the positive center gives compact support of
the actual normalized coefficient density on each determinant-one slice.
There is no need to assume a global bound on its discriminant derivatives. -/
theorem normalizedOrbital_compactCoefficients4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε|=1) :
    ∃ K : Set (Fin 3→ℝ), IsCompact K ∧
      ∀ b : Fin 3→ℝ, b∉K → archNormalizedOrbital4 f ε b=0 := by
  obtain ⟨L,hL,hLtest⟩ := admissibleArchTest4_compact_detOne f hf
  have hcont : Continuous (matrixQuarticCoeff4 (R := ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_charpolyCoeff4 3).neg
    · exact continuous_charpolyCoeff4 2
    · exact (continuous_charpolyCoeff4 1).neg
  refine ⟨matrixQuarticCoeff4 '' L,hL.image hcont,?_⟩
  intro b hb
  by_cases hD : quarticDiscPoly b ε=0
  · simp [archNormalizedOrbital4,hD]
  have hc : ε≠0 := by intro h; rw [h,abs_zero] at hε; exact zero_ne_one hε
  rw [archNormalizedOrbital4_eq_frameIntegral f (admissibleArchTest4_continuous f hf).measurable b ε hc hD]
  unfold companionFrameIntegral4
  rw [show (0:ℂ) = ∫ (_ : Fin 3→Fin 4→ℝ), (0:ℂ) ∂frameHaarMeasure4 by simp]
  apply integral_congr_ae
  filter_upwards with u
  by_contra hne
  let g := companionFrameOrbit4 b ε hc u
  have hpoly : g.val.charpoly=steinbergCharPoly 4 b ε := by
    change ((unitsOfMatrix4 (freeFrame4 u))*quarticCompanionGL4 b ε hc*
      (unitsOfMatrix4 (freeFrame4 u))⁻¹).val.charpoly=_
    rw [gl4_groupConj_charpoly,quarticCompanionGL4_val,quarticCompanion_charpoly4]
  have hdet : g.val.det=ε := by
    have hh := congrArg (fun q : ℝ[X]=>q.coeff 0) hpoly
    have hd := Matrix.det_eq_sign_charpoly_coeff g.val
    norm_num [steinbergCharPoly4_eq,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] at hh
    norm_num at hd
    exact hd.trans hh
  have hcoeff : matrixQuarticCoeff4 g.val=b :=
    (steinbergCharPoly4_inj ((matrix_charpoly_eq_steinberg4 g.val).symm.trans hpoly)).1
  exact hb ⟨g.val,hLtest g (hdet.symm ▸ hε) hne,hcoeff⟩

/-- The integer sampling lattice under the fixed nonsingular arithmetic
rescaling meets a compact coefficient set in finitely many points. -/
theorem finite_rescaledIntegerSample4 (p k : ℕ) (hp : p.Prime)
    (K : Set (Fin 3→ℝ)) (hK : IsCompact K) :
    Set.Finite {a : Fin 3→ℤ | rescaleQuarticCoeff4 p k (fun i => (a i:ℝ))∈K} := by
  let r (i : Fin 3) : ℝ := (p:ℝ)^(-(((i.val+1)*k:ℕ):ℝ)/4)
  have hr (i : Fin 3) : 0<r i := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hbound (i : Fin 3) : ∃ R : ℝ, ∀ b∈K, |b i|≤R := by
    obtain ⟨R,hR⟩ := hK.bddAbove_image (continuous_apply i).abs.continuousOn
    exact ⟨R,fun b hb => hR ⟨b,hb,rfl⟩⟩
  choose R hR using hbound
  let B (i : Fin 3) : ℤ := ⌈R i/r i⌉
  let S := Set.pi Set.univ (fun i : Fin 3 => Set.Icc (-B i) (B i))
  have hS : S.Finite := Set.Finite.pi fun i => Set.finite_Icc _ _
  apply hS.subset
  intro a ha
  apply Set.mem_pi.mpr
  intro i _
  have h := hR i _ ha
  change |r i*(a i:ℝ)|≤R i at h
  rw [abs_mul,abs_of_pos (hr i)] at h
  have h' : |(a i:ℝ)|≤R i/r i := (le_div_iff₀ (hr i)).mpr (by rwa [mul_comm])
  have h'' : |(a i:ℝ)|≤(B i:ℝ) := h'.trans (Int.le_ceil _)
  have hZ : |a i|≤B i := by exact_mod_cast h''
  exact abs_le.mp hZ

end TruthMines.Results.GL4BeyondEndoscopy
