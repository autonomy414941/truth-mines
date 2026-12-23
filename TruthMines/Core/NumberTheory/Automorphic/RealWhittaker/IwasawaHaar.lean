/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RealIwasawa
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.PositiveBorelHaar
public import TruthMines.Core.MeasureTheory.FactorizationHaar
public import TruthMines.Core.MeasureTheory.OrthogonalHaar

import Mathlib.Tactic.Group
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHomogeneousHaar

/-!
# The normalized Iwasawa integration formula for real GL

We use the genuine matrix group, its positive upper subgroup, and probability
Haar on the orthogonal subgroup. The change from ordinary upper entries to
unipotent coordinates gives the inverse Borel modulus. With Lebesgue measure
on real entries, the signed torus convention contributes 2 per positive
diagonal entry.

Reference: Peter Humphries, *Archimedean Newform Theory for GL_n*, section 2.1.4.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open TruthMines.Core.NumberTheory.Automorphic TruthMines.Core.OrthogonalHaar
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.HaarFactorization
open Matrix Set Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

def orthToGL (n : ℕ) : Orth n →* Gn n ℝ :=
  MonoidHom.toHomUnits (Matrix.orthogonalGroup (Fin n) ℝ).subtype

@[simp] theorem orthToGL_val (n : ℕ) (k : Orth n) : (orthToGL n k).val = k.val := rfl

theorem orthToGL_continuous (n : ℕ) : Continuous (orthToGL n) := by
  apply (generalLinearGroup_val_isEmbedding (F := ℝ) n).isInducing.continuous_iff.mpr
  exact continuous_subtype_val

def orthInGL (n : ℕ) : Subgroup (Gn n ℝ) := (orthToGL n).range

theorem isCompact_orthInGL (n : ℕ) : IsCompact (orthInGL n : Set (Gn n ℝ)) :=
  isCompact_range (orthToGL_continuous n)

theorem orthInGL_iff (n : ℕ) (g : Gn n ℝ) :
    g ∈ orthInGL n ↔ g.val ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  constructor
  · rintro ⟨k, rfl⟩
    exact k.property
  · intro hg
    exact ⟨⟨g.val, hg⟩, Units.ext rfl⟩

def orthRangeHom (n : ℕ) : Orth n →* orthInGL n := (orthToGL n).rangeRestrict

theorem orthRangeHom_continuous (n : ℕ) : Continuous (orthRangeHom n) :=
  (orthToGL_continuous n).subtype_mk _

theorem orthRangeHom_surjective (n : ℕ) : Function.Surjective (orthRangeHom n) := by
  rintro ⟨y, x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

def realCompactHaar (n : ℕ) : Measure (orthInGL n) :=
  (orthHaar n).map (orthRangeHom n)

theorem realCompactHaar_isHaar (n : ℕ) : IsHaarMeasure (realCompactHaar n) := by
  let : IsHaarMeasure (orthHaar n) :=
    (inferInstance : IsHaarMeasure (haarMeasure (orthUniv n)))
  exact isHaarMeasure_map_of_isFiniteMeasure (orthHaar n) (orthRangeHom n)
    (orthRangeHom_continuous n) (orthRangeHom_surjective n)

theorem realCompactHaar_isProbability (n : ℕ) :
    IsProbabilityMeasure (realCompactHaar n) := by
  constructor
  rw [realCompactHaar, Measure.map_apply (orthRangeHom_continuous n).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem realFactors_bijective (n : ℕ)
    (hex : ∀ g : Gn n ℝ, ∃ (b : positiveBorel n) (k : orthInGL n), g = b.val * k.val)
    (hint : ∀ g : Gn n ℝ, g ∈ positiveBorel n → g ∈ orthInGL n → g = 1) :
    Function.Bijective (fun p : positiveBorel n × orthInGL n => p.1.val * (p.2.val)⁻¹) := by
  constructor
  · intro p q hp
    change p.1.val * (p.2.val)⁻¹ = q.1.val * (q.2.val)⁻¹ at hp
    have h : q.1.val⁻¹ * p.1.val = q.2.val⁻¹ * p.2.val := by
      calc
        _ = q.1.val⁻¹ * (p.1.val * p.2.val⁻¹) * p.2.val := by group
        _ = q.1.val⁻¹ * (q.1.val * q.2.val⁻¹) * p.2.val := by rw [hp]
        _ = _ := by group
    have h1 := hint (q.1.val⁻¹ * p.1.val)
      ((positiveBorel n).mul_mem ((positiveBorel n).inv_mem q.1.property) p.1.property)
      (h.symm ▸ (orthInGL n).mul_mem ((orthInGL n).inv_mem q.2.property) p.2.property)
    have h2 : q.2.val⁻¹ * p.2.val = 1 := h.symm.trans h1
    apply Prod.ext <;> apply Subtype.ext
    · calc
        _ = q.1.val * (q.1.val⁻¹ * p.1.val) := by group
        _ = _ := by rw [h1, mul_one]
    · calc
        _ = q.2.val * (q.2.val⁻¹ * p.2.val) := by group
        _ = _ := by rw [h2, mul_one]
  · intro g
    obtain ⟨b, k, rfl⟩ := hex g
    refine ⟨⟨b, k⁻¹⟩, ?_⟩
    change b.val * (k.val⁻¹)⁻¹ = _
    rw [inv_inv]

def realFactorHomeomorph (n : ℕ)
    (h : Function.Bijective (fun p : positiveBorel n × orthInGL n => p.1.val * (p.2.val)⁻¹)) :
    (positiveBorel n × orthInGL n) ≃ₜ Gn n ℝ :=
  let : CompactSpace (orthInGL n) := isCompact_iff_compactSpace.mp (isCompact_orthInGL n)
  factorization (positiveBorel n) (orthInGL n)
    (isClosed_positiveBorel n) h

def realFactorMeasure (n : ℕ)
    (h : Function.Bijective (fun p : positiveBorel n × orthInGL n => p.1.val * (p.2.val)⁻¹)) :
    Measure (Gn n ℝ) :=
  ((realPositiveBorelHaar n).prod (realCompactHaar n)).map (realFactorHomeomorph n h)

open scoped Matrix.Norms.Operator in
private theorem realGL_locallyCompact (n : ℕ) : LocallyCompactSpace (Gn n ℝ) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  exact (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℝ)).locallyCompactSpace

theorem realFactorMeasure_isHaar (n : ℕ)
    (h : Function.Bijective (fun p : positiveBorel n × orthInGL n => p.1.val * (p.2.val)⁻¹)) :
    IsHaarMeasure (realFactorMeasure n h) := by
  let : LocallyCompactSpace (Gn n ℝ) := realGL_locallyCompact n
  let : SecondCountableTopology (Gn n ℝ) := generalLinearGroup_secondCountable n
  let : LocallyCompactSpace (positiveBorel n) := (upperCoordinate_isOpenEmbedding n).locallyCompactSpace
  let : IsHaarMeasure (realPositiveBorelHaar n) := realPositiveBorelHaar_isHaar n
  let : IsHaarMeasure (realCompactHaar n) := realCompactHaar_isHaar n
  let : IsProbabilityMeasure (realCompactHaar n) := realCompactHaar_isProbability n
  let : SecondCountableTopology (positiveBorel n) :=
    (upperCoordinate_isOpenEmbedding n).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (orthInGL n) :=
    (isCompact_orthInGL n).isClosed.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : BorelSpace (positiveBorel n) :=
    inferInstanceAs (BorelSpace {g : Gn n ℝ // g ∈ positiveBorel n})
  let : BorelSpace (orthInGL n) :=
    inferInstanceAs (BorelSpace {g : Gn n ℝ // g ∈ orthInGL n})
  let : MeasurableMul₂ (positiveBorel n) := ⟨continuous_mul.measurable⟩
  let : MeasurableMul₂ (orthInGL n) := ⟨continuous_mul.measurable⟩
  let C : PositiveCompacts (Gn n ℝ) := Classical.choice inferInstance
  exact factorization_pushforward_isHaar (positiveBorel n) (orthInGL n)
    (isCompact_orthInGL n) C (realFactorHomeomorph n h) (by intro p; rfl)
    (realPositiveBorelHaar n) (realCompactHaar n)

/-- Product disintegration in the genuine positive upper and orthogonal
factors, prior to rewriting the upper entries as unipotent and diagonal
coordinates. -/
theorem realFactorMeasure_lintegral (n : ℕ)
    (h : Function.Bijective (fun p : positiveBorel n × orthInGL n => p.1.val * (p.2.val)⁻¹))
    (f : Gn n ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ g, f g ∂realFactorMeasure n h) =
      ∫⁻ b, (∫⁻ k, f (b.val * (k.val)⁻¹) ∂realCompactHaar n) ∂realPositiveBorelHaar n := by
  let : IsProbabilityMeasure (realCompactHaar n) := realCompactHaar_isProbability n
  let : SecondCountableTopology (Gn n ℝ) := generalLinearGroup_secondCountable n
  let : MeasurableMul₂ (Gn n ℝ) := ⟨continuous_mul.measurable⟩
  let : MeasurableInv (Gn n ℝ) := ⟨continuous_inv.measurable⟩
  have hm : Measurable (realFactorHomeomorph n h) := by
    change Measurable (fun p : positiveBorel n × orthInGL n => p.1.val * p.2.val⁻¹)
    exact (measurable_subtype_coe.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd).inv
  rw [realFactorMeasure, lintegral_map hf hm]
  exact lintegral_prod _ ((hf.comp hm).aemeasurable)

local notation "UpperRoots" => Unitriangular.UpperIndex

def offRoot {n : ℕ} (j : Fin n) (i : Fin (j.val + 1))
    (hi : i ≠ Fin.last j.val) : UpperRoots n :=
  ⟨(columnIndex j i, j), lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (by
    intro h
    exact hi (Fin.ext (congrArg (fun x : Fin n => x.val) h)))⟩

/-- Split the actual upper-entry coordinates into their diagonal and the
existing strict-upper root coordinates. -/
def splitColumns (n : ℕ) : Columns n ≃ₗ[ℝ] ((Fin n → ℝ) × (UpperRoots n → ℝ)) where
  toFun U := (fun j => U j (Fin.last j.val),
    fun p => U p.val.2 (asColumnIndex p.property.le))
  invFun p j i := if h : i = Fin.last j.val then p.1 j else p.2 (offRoot j i h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv U := by
    funext j i
    dsimp
    by_cases hi : i = Fin.last j.val
    · subst i
      simp
    · rw [dite_eq_right hi]
      rfl
  right_inv p := by
    apply Prod.ext
    · funext j
      simp
    · funext r
      have h : asColumnIndex r.property.le ≠ Fin.last r.val.2.val := by
        intro hi
        have he := congrArg Fin.val hi
        exact (ne_of_lt r.property) (Fin.ext he)
      change (if hh : asColumnIndex r.property.le = Fin.last r.val.2.val
        then p.1 r.val.2 else p.2 (offRoot r.val.2 (asColumnIndex r.property.le) hh)) = p.2 r
      rw [dite_eq_right h]
      rfl

private def unitColumnCube (n : ℕ) : Set (Columns n) :=
  Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1))

theorem splitColumns_measurePreserving (n : ℕ) : MeasurePreserving (splitColumns n) := by
  let e := (splitColumns n).toContinuousLinearEquiv
  let ν := (volume : Measure (Columns n)).map e
  let C : PositiveCompacts ((Fin n → ℝ) × (UpperRoots n → ℝ)) :=
    PositiveCompacts.piIcc01 (Fin n) ×ˢ PositiveCompacts.piIcc01 (UpperRoots n)
  have hpre : e ⁻¹' (C : Set _) = unitColumnCube n := by
    ext U
    change ((fun j => U j (Fin.last j.val)) ∈
      (Set.pi univ fun _ : Fin n => Icc (0 : ℝ) 1)) ∧
      ((fun p : UpperRoots n => U p.val.2 (asColumnIndex p.property.le)) ∈
        (Set.pi univ fun _ : UpperRoots n => Icc (0 : ℝ) 1)) ↔ _
    simp only [unitColumnCube, mem_pi, mem_univ, true_implies]
    constructor
    · rintro ⟨hdiag, hroot⟩ j i
      by_cases hi : i = Fin.last j.val
      · simpa [hi] using hdiag j
      · exact hroot (offRoot j i hi)
    · intro h
      exact ⟨fun j => h j _, fun r => h r.val.2 _⟩
  let : IsAddHaarMeasure ν := e.isAddHaarMeasure_map volume
  have hv (ι : Type) [Fintype ι] :
      (volume : Measure (ι → ℝ)) (Set.pi (univ : Set ι) (fun _ => Icc (0 : ℝ) 1)) = 1 := by
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hν : ν (C : Set _) = 1 := by
    change ((volume : Measure (Columns n)).map e) _ = _
    rw [Measure.map_apply e.continuous.measurable C.isCompact.measurableSet, hpre, unitColumnCube]
    rw [volume_pi_pi]
    simp only [hv, Finset.prod_const_one]
  have hvol : (volume : Measure ((Fin n → ℝ) × (UpperRoots n → ℝ))) (C : Set _) = 1 := by
    change ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (UpperRoots n → ℝ)))
      ((Set.pi univ fun _ : Fin n => Icc (0 : ℝ) 1) ×ˢ
        (Set.pi univ fun _ : UpperRoots n => Icc (0 : ℝ) 1)) = 1
    rw [Measure.prod_prod, hv (Fin n), hv (UpperRoots n), mul_one]
  let : IsAddHaarMeasure (volume : Measure ((Fin n → ℝ) × (UpperRoots n → ℝ))) :=
    inferInstanceAs (IsAddHaarMeasure
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (UpperRoots n → ℝ))))
  have h₁ := addHaarMeasure_unique ν C
  have h₂ := addHaarMeasure_unique (volume : Measure ((Fin n → ℝ) × (UpperRoots n → ℝ))) C
  rw [hν, one_smul] at h₁
  rw [hvol, one_smul] at h₂
  exact ⟨e.continuous.measurable, h₁.trans h₂.symm⟩

def rootSigmaEquiv (n : ℕ) : (Σ j : Fin n, Fin j.val) ≃ UpperRoots n where
  toFun p := ⟨(⟨p.2.val, p.2.isLt.trans p.1.isLt⟩, p.1), p.2.isLt⟩
  invFun p := ⟨p.val.2, ⟨p.val.1.val, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def diagonalJacobian {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, ∏ i : Fin (j.val + 1), a (columnIndex j i)

theorem diagonalJacobian_split {n : ℕ} (a : Fin n → ℝ) :
    diagonalJacobian a = (∏ p : UpperRoots n, a p.val.1) * ∏ j, a j := by
  unfold diagonalJacobian
  simp_rw [Fin.prod_univ_castSucc]
  have he : (∏ j : Fin n, ∏ i : Fin j.val, a (columnIndex j i.castSucc)) =
      ∏ p : UpperRoots n, a p.val.1 := by
    calc
      _ = ∏ p : Σ j : Fin n, Fin j.val, a (columnIndex p.1 p.2.castSucc) :=
        (Fintype.prod_sigma _).symm
      _ = _ := (rootSigmaEquiv n).prod_comp (fun p => a p.val.1)
  change (∏ j : Fin n, (∏ i : Fin j.val, a (columnIndex j i.castSucc)) * a j) = _
  rw [Finset.prod_mul_distrib, he]

def strictScale {n : ℕ} (a : Fin n → ℝ) (u : UpperRoots n → ℝ) (p : UpperRoots n) : ℝ :=
  a p.val.2 * u p

def strictJacobian {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∏ p : UpperRoots n, a p.val.2

theorem strictJacobian_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    0 < strictJacobian a :=
  Finset.prod_pos fun p _ => ha p.val.2

theorem map_strictScale_volume {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (volume : Measure (UpperRoots n → ℝ)).map (strictScale a) =
      ENNReal.ofReal (strictJacobian a)⁻¹ • volume := by
  let L := Matrix.toLin' (Matrix.diagonal (fun p : UpperRoots n => a p.val.2))
  have hL : (L : (UpperRoots n → ℝ) → (UpperRoots n → ℝ)) = strictScale a := by
    funext u p
    change (Matrix.toLin' (Matrix.diagonal (fun r : UpperRoots n => a r.val.2))) u p = _
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
    rfl
  have hd : L.det = strictJacobian a := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
    rfl
  have h : L.det ≠ 0 := by rw [hd]; exact (strictJacobian_pos ha).ne'
  rw [← hL, map_linearMap_addHaar_eq_smul_addHaar volume h, hd,
    abs_of_pos (inv_pos.mpr (strictJacobian_pos ha))]

/-- Conversion from the ordinary upper matrix entries to the classical
inverse Borel modulus times the signed diagonal normalization. -/
theorem positiveBorel_iwasawa_density {n : ℕ} (a : Fin n → ℝ) :
    (2 : ℝ) ^ n * (diagonalJacobian a)⁻¹ * strictJacobian a =
      (∏ j, 2 / a j) * (∏ p : UpperRoots n, a p.val.2 / a p.val.1) := by
  rw [diagonalJacobian_split, Finset.prod_div_distrib, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_inv]
  unfold strictJacobian
  ring

theorem actualRealFactors_bijective (n : ℕ) :
    Function.Bijective (fun p : positiveBorel n × orthInGL n => p.1.val * p.2.val⁻¹) := by
  apply realFactors_bijective
  · intro g
    obtain ⟨u, k, hk, h⟩ := realIwasawa_exists g
    let b := ((longestUnipotentEquiv n ℝ) u).val * Gn.diag (positiveTorus g)
    have hb : b ∈ positiveBorel n := (mem_positiveBorel_iff n b).2 ⟨?_, ?_⟩
    · exact ⟨⟨b, hb⟩, ⟨k, (orthInGL_iff n k).2 hk⟩, h⟩
    · intro i j hij
      change (u.toMatrix * (Gn.diag (positiveTorus g)).val) i j = 0
      change j < i at hij
      rw [Gn.val_diag, Matrix.mul_diagonal, u.below_diag_zero hij, zero_mul]
    · intro i
      change 0 < (u.toMatrix * (Gn.diag (positiveTorus g)).val) i i
      rw [Gn.val_diag, Matrix.mul_diagonal, u.diag_one, one_mul]
      exact diagonalCoordinate_pos g i
  · intro g hb hk
    exact positiveUpper_orthogonal_eq_one g
      ((mem_positiveBorel_iff n g).1 hb).1 ((mem_positiveBorel_iff n g).1 hb).2
      ((orthInGL_iff n g).1 hk)

def realGLHaar (n : ℕ) : Measure (Gn n ℝ) :=
  realFactorMeasure n (actualRealFactors_bijective n)

theorem realGLHaar_isHaar (n : ℕ) : IsHaarMeasure (realGLHaar n) :=
  realFactorMeasure_isHaar n (actualRealFactors_bijective n)

/-- Every actual left Haar measure is a positive, finite rescaling of
the normalized real Iwasawa measure. -/
theorem isHaarMeasure_eq_smul_realGLHaar (n : ℕ) (μ : Measure (Gn n ℝ)) [IsHaarMeasure μ] :
    ∃ c : NNReal, 0 < c ∧ μ = c • realGLHaar n := by
  let : LocallyCompactSpace (Gn n ℝ) := realGL_locallyCompact n
  let : SecondCountableTopology (Gn n ℝ) := generalLinearGroup_secondCountable n
  let : IsHaarMeasure (realGLHaar n) := realGLHaar_isHaar n
  exact ⟨haarScalarFactor μ (realGLHaar n), haarScalarFactor_pos_of_isHaarMeasure _ _,
    isMulLeftInvariant_eq_smul _ _⟩

def positiveDiagonal (n : ℕ) : Set (Fin n → ℝ) := {a | ∀ i, 0 < a i}

theorem isOpen_positiveDiagonal (n : ℕ) : IsOpen (positiveDiagonal n) := by
  have h : positiveDiagonal n =
      ⋂ i : Fin n, (fun a : Fin n → ℝ => a i) ⁻¹' Ioi 0 := by
    ext a
    simp [positiveDiagonal]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

def positiveDiagonalLebesgue (n : ℕ) : Measure (positiveDiagonal n) :=
  (volume : Measure (Fin n → ℝ)).comap Subtype.val

def splitColumnsHomeomorph (n : ℕ) : Columns n ≃ₜ ((Fin n → ℝ) × UpperCoordinates n) :=
  (splitColumns n).toContinuousLinearEquiv.toHomeomorph

theorem splitColumns_image (n : ℕ) :
    splitColumnsHomeomorph n '' positiveColumns n = positiveDiagonal n ×ˢ (univ : Set (UpperCoordinates n)) := by
  rw [← (splitColumnsHomeomorph n).image_preimage
    (positiveDiagonal n ×ˢ (univ : Set (UpperCoordinates n)))]
  congr 1
  ext U
  change (∀ i, 0 < U i (Fin.last i.val)) ↔
    (∀ i, 0 < U i (Fin.last i.val)) ∧ (fun p : UpperRoots n =>
      U p.val.2 (asColumnIndex p.property.le)) ∈ univ
  simp

def rawBorelHomeomorph (n : ℕ) : positiveBorel n ≃ₜ (positiveDiagonal n) × UpperCoordinates n :=
  (upperEntriesHomeomorph n).trans <|
    ((splitColumnsHomeomorph n).image (positiveColumns n)).trans <|
    (Homeomorph.setCongr (splitColumns_image n)).trans <|
    (Homeomorph.Set.prod (positiveDiagonal n) (univ : Set (UpperCoordinates n))).trans <|
    (Homeomorph.refl (positiveDiagonal n)).prodCongr (Homeomorph.Set.univ _)

@[simp] theorem rawBorelHomeomorph_fst (n : ℕ) (b : positiveBorel n) (i : Fin n) :
    (rawBorelHomeomorph n b).1.val i = b.val.val i i := rfl

@[simp] theorem rawBorelHomeomorph_snd (n : ℕ) (b : positiveBorel n) (p : UpperRoots n) :
    (rawBorelHomeomorph n b).2 p = b.val.val p.val.1 p.val.2 := rfl

theorem map_rawBorelHomeomorph (n : ℕ) :
    (upperAddMeasure n).map (rawBorelHomeomorph n) =
      (positiveDiagonalLebesgue n).prod volume := by
  let e : (positiveDiagonal n) × UpperCoordinates n →
      (Fin n → ℝ) × UpperCoordinates n := Prod.map Subtype.val id
  let S : Set ((Fin n → ℝ) × UpperCoordinates n) := positiveDiagonal n ×ˢ univ
  have he₁ := (isOpen_positiveDiagonal n).isOpenEmbedding_subtypeVal.measurableEmbedding
  have he : MeasurableEmbedding e := he₁.prodMap MeasurableEmbedding.id
  have hφ := (upperCoordinate_isOpenEmbedding n).measurableEmbedding
  have hsφ : range (upperCoordinate n) = positiveColumns n := by
    ext U
    constructor
    · rintro ⟨b, rfl⟩
      exact (upperEntries b).property
    · intro hU
      refine ⟨upperOfEntries ⟨U,hU⟩, ?_⟩
      exact congrArg Subtype.val ((upperEntriesEquiv n).apply_symm_apply ⟨U,hU⟩)
  have hsE : S = splitColumnsHomeomorph n '' positiveColumns n := (splitColumns_image n).symm
  apply he.map_injective
  rw [Measure.map_map he.measurable (rawBorelHomeomorph n).continuous.measurable]
  have comp : e ∘ rawBorelHomeomorph n = (splitColumnsHomeomorph n) ∘ upperCoordinate n := rfl
  rw [comp, ← Measure.map_map (splitColumnsHomeomorph n).continuous.measurable hφ.measurable]
  unfold upperAddMeasure
  rw [hφ.map_comap, hsφ]
  have hC := (splitColumnsHomeomorph n).isOpenEmbedding.measurableEmbedding
  have hsPre : (splitColumnsHomeomorph n) ⁻¹' S = positiveColumns n := by
    rw [hsE, Set.preimage_image_eq _ (splitColumnsHomeomorph n).injective]
  rw [← hsPre, ← hC.restrict_map]
  change (((volume : Measure (Columns n)).map (splitColumns n)).restrict S) = _
  rw [(splitColumns_measurePreserving n).map_eq]
  change ((volume : Measure (Fin n → ℝ)).prod
    (volume : Measure (UpperCoordinates n))).restrict S =
    ((positiveDiagonalLebesgue n).prod volume).map (Prod.map Subtype.val id)
  rw [← Measure.map_prod_map _ _ he₁.measurable measurable_id, Measure.map_id]
  unfold positiveDiagonalLebesgue
  rw [he₁.map_comap, Subtype.range_coe, Measure.restrict_prod_eq_prod_univ]

theorem upperDensity_raw {n : ℕ} (a : positiveDiagonal n) (x : UpperCoordinates n) :
    upperDensity ((rawBorelHomeomorph n).symm (a,x)) =
      ENNReal.ofReal (diagonalJacobian a.val)⁻¹ := by
  let g := (rawBorelHomeomorph n).symm (a,x)
  have h (i : Fin n) : g.val.val i i = a.val i := by
    rw [← rawBorelHomeomorph_fst n g, show rawBorelHomeomorph n g = (a,x) from
      (rawBorelHomeomorph n).apply_symm_apply _]
  change ENNReal.ofReal (∏ j : Fin n, ∏ i : Fin (j.val + 1),
    g.val.val (columnIndex j i) (columnIndex j i))⁻¹ =
      ENNReal.ofReal (∏ j : Fin n, ∏ i : Fin (j.val + 1), a.val (columnIndex j i))⁻¹
  simp only [h]

private theorem realPositiveBorel_raw_lintegral_columns {n : ℕ}
    (f : positiveBorel n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, f b ∂realPositiveBorelHaar n) =
      ∫⁻ a, ENNReal.ofReal ((2 : ℝ)^n * (diagonalJacobian a.val)⁻¹) *
        (∫⁻ x, f ((rawBorelHomeomorph n).symm (a,x)) ∂volume) ∂positiveDiagonalLebesgue n := by
  let e := rawBorelHomeomorph n
  let G : positiveBorel n → ℝ≥0∞ := fun b => (2 : ℝ≥0∞)^n * (upperDensity b * f b)
  have hG : Measurable G := measurable_const.mul ((upperDensity_measurable n).mul hf)
  let H : (positiveDiagonal n) × UpperCoordinates n → ℝ≥0∞ := G ∘ e.symm
  have hH : Measurable H := hG.comp e.symm.continuous.measurable
  have heq : G = H ∘ e := by funext b; change _ = G _; rw [e.symm_apply_apply]
  calc
    _ = ∫⁻ b, G b ∂upperAddMeasure n := by
      unfold realPositiveBorelHaar upperWeightedMeasure
      rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (upperDensity_measurable n) hf]
      change (2 : ℝ≥0∞)^n * (∫⁻ b, upperDensity b * f b ∂upperAddMeasure n) =
        ∫⁻ b, (2 : ℝ≥0∞)^n * (upperDensity b * f b) ∂upperAddMeasure n
      exact (lintegral_const_mul _ ((upperDensity_measurable n).mul hf)).symm
    _ = ∫⁻ p, H p ∂(positiveDiagonalLebesgue n).prod volume := by
      rw [heq, ← map_rawBorelHomeomorph, lintegral_map hH e.continuous.measurable]
      rfl
    _ = _ := by
      rw [lintegral_prod H hH.aemeasurable]
      apply lintegral_congr
      intro a
      have hW (x : UpperCoordinates n) :
          H (a,x) = ENNReal.ofReal ((2 : ℝ)^n * (diagonalJacobian a.val)⁻¹) *
            f (e.symm (a,x)) := by
        change (2 : ℝ≥0∞)^n * (upperDensity (e.symm (a,x)) * f (e.symm (a,x))) = _
        rw [upperDensity_raw a x, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat, mul_assoc]
      simp only [hW]
      exact lintegral_const_mul _ (hf.comp
        (e.symm.continuous.measurable.comp (measurable_const.prodMk measurable_id)))

/-- The positive Borel Haar formula in ordinary upper matrix entries.
This is the zero-based weight ∏ aᵢ⁻⁽ⁿ⁻ⁱ⁾, with signed-torus normalization. -/
theorem realPositiveBorel_raw_lintegral {n : ℕ}
    (f : positiveBorel n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, f b ∂realPositiveBorelHaar n) =
      ∫⁻ a, ENNReal.ofReal ((2 : ℝ)^n * (∏ i : Fin n, a.val i ^ (n - i.val))⁻¹) *
        (∫⁻ x, f ((rawBorelHomeomorph n).symm (a,x)) ∂volume) ∂positiveDiagonalLebesgue n := by
  rw [realPositiveBorel_raw_lintegral_columns f hf]
  apply lintegral_congr
  intro a
  let b := (rawBorelHomeomorph n).symm (a, 0)
  have hb (i : Fin n) : b.val.val i i = a.val i := by
    rw [← rawBorelHomeomorph_fst n b, show rawBorelHomeomorph n b = (a, 0) from
      (rawBorelHomeomorph n).apply_symm_apply _]
  have he : diagonalJacobian a.val = columnJacobian b.val := by
    simp only [diagonalJacobian, columnJacobian, hb]
  simp only [he, columnJacobian_eq_diagPowers, hb]

theorem realCompactHaar_invInvariant (n : ℕ) : IsInvInvariant (realCompactHaar n) := by
  let K := orthInGL n
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_orthInGL n)
  let : BorelSpace K := inferInstanceAs (BorelSpace {g : Gn n ℝ // g ∈ orthInGL n})
  let : IsHaarMeasure (realCompactHaar n) := realCompactHaar_isHaar n
  let : IsProbabilityMeasure (realCompactHaar n) := realCompactHaar_isProbability n
  exact TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous.compactHaarInvInvariant
    (realCompactHaar n)

/-- The native diagonal element for positive real torus coordinates. -/
def positiveDiagonalGL {n : ℕ} (a : positiveDiagonal n) : Gn n ℝ :=
  Gn.diag fun i => Units.mk0 (a.val i) (a.property i).ne'

/-- The product of the actual standard upper-unitriangular and diagonal factors. -/
def realBorelOfNA {n : ℕ} (a : positiveDiagonal n) (u : UpperCoordinates n) :
    positiveBorel n :=
  ⟨(rootChart n u).val * positiveDiagonalGL a, (mem_positiveBorel_iff n _).2 ⟨by
    intro i j hij
    change j < i at hij
    change ((Unitriangular.ofUpper u).toMatrix * (positiveDiagonalGL a).val) i j = _
    rw [positiveDiagonalGL, Gn.val_diag, Matrix.mul_diagonal,
      (Unitriangular.ofUpper u).below_diag_zero hij, zero_mul], by
    intro i
    change 0 < ((Unitriangular.ofUpper u).toMatrix * (positiveDiagonalGL a).val) i i
    rw [positiveDiagonalGL, Gn.val_diag, Matrix.mul_diagonal,
      (Unitriangular.ofUpper u).diag_one, one_mul]
    exact a.property i⟩⟩

theorem realBorelOfNA_eq_raw {n : ℕ} (a : positiveDiagonal n) (u : UpperCoordinates n) :
    realBorelOfNA a u = (rawBorelHomeomorph n).symm (a, strictScale a.val u) := by
  apply (rawBorelHomeomorph n).injective
  rw [(rawBorelHomeomorph n).apply_symm_apply]
  have hv (i j : Fin n) : (realBorelOfNA a u).val.val i j =
      (Unitriangular.ofUpper u).toMatrix i j * a.val j := by
    change ((Unitriangular.ofUpper u).toMatrix * (positiveDiagonalGL a).val) i j = _
    rw [positiveDiagonalGL, Gn.val_diag, Matrix.mul_diagonal]
    rfl
  apply Prod.ext
  · apply Subtype.ext
    funext i
    rw [rawBorelHomeomorph_fst, hv, (Unitriangular.ofUpper u).diag_one, one_mul]
  · funext p
    rw [rawBorelHomeomorph_snd, hv, Unitriangular.ofUpper_apply u p.property]
    exact mul_comm _ _

theorem measurable_rawScale {n : ℕ} (a : Fin n → ℝ) : Measurable (strictScale a) :=
  (continuous_pi (fun p : UpperRoots n => continuous_const.mul (continuous_apply p))).measurable

/-- The inverse positive Borel modulus times the full signed-torus
normalization. Both Euclidean coordinate spaces have ordinary Lebesgue
measure, and all signs of the diagonal entries reside in the compact factor. -/
def realIwasawaDensity {n : ℕ} (a : positiveDiagonal n) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i, (2 : ℝ) / a.val i) *
    ∏ p : UpperRoots n, a.val p.val.2 / a.val p.val.1)

theorem realIwasawaDensity_measurable (n : ℕ) :
    Measurable (realIwasawaDensity (n := n)) := by
  unfold realIwasawaDensity
  have h (i : Fin n) : Measurable (fun a : positiveDiagonal n => a.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  exact ((Finset.measurable_prod _ (fun i _ => measurable_const.div (h i))).mul
    (Finset.measurable_prod _ (fun p _ => (h (p : UpperRoots n).val.2).div (h p.val.1)))).ennreal_ofReal

theorem realPositiveBorel_iwasawa_lintegral {n : ℕ}
    (f : positiveBorel n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, f b ∂realPositiveBorelHaar n) =
      ∫⁻ a, realIwasawaDensity a * (∫⁻ u, f (realBorelOfNA a u) ∂volume)
        ∂positiveDiagonalLebesgue n := by
  rw [realPositiveBorel_raw_lintegral_columns f hf]
  apply lintegral_congr
  intro a
  let F := fun x : UpperCoordinates n => f ((rawBorelHomeomorph n).symm (a,x))
  have hF : Measurable F := hf.comp ((rawBorelHomeomorph n).symm.continuous.measurable.comp
    (measurable_const.prodMk measurable_id))
  simp_rw [realBorelOfNA_eq_raw a]
  change _ = realIwasawaDensity a * ∫⁻ u, F (strictScale a.val u) ∂volume
  rw [← lintegral_map hF (measurable_rawScale a.val), map_strictScale_volume a.property,
    lintegral_smul_measure]
  let J := strictJacobian a.val
  have hp : 0 < J := strictJacobian_pos a.property
  have hw : 0 ≤ (2 : ℝ)^n * (diagonalJacobian a.val)⁻¹ := by
    have hJ : 0 ≤ diagonalJacobian a.val := by
      unfold diagonalJacobian
      exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg (fun _ _ => (a.property _).le)
    exact mul_nonneg (by positivity) (inv_nonneg.mpr hJ)
  unfold realIwasawaDensity
  rw [← positiveBorel_iwasawa_density, ENNReal.ofReal_mul hw]
  change _ = (ENNReal.ofReal ((2 : ℝ)^n * (diagonalJacobian a.val)⁻¹) * ENNReal.ofReal J) *
    (ENNReal.ofReal J⁻¹ * ∫⁻ x, F x ∂volume)
  rw [mul_assoc, ← mul_assoc (ENNReal.ofReal J), ← ENNReal.ofReal_mul hp.le,
    mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

/-- Iwasawa's integration formula for real GL with the positive
diagonal, ordinary unipotent entry Lebesgue, and probability Haar
on the actual orthogonal subgroup. No modular-character normalization
is left as a parameter. -/
theorem realGLHaar_iwasawa_lintegral (n : ℕ) (f : Gn n ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ g, f g ∂realGLHaar n) =
      ∫⁻ a, realIwasawaDensity a * (∫⁻ u, (∫⁻ k,
        f ((rootChart n u).val * positiveDiagonalGL a * k.val)
          ∂realCompactHaar n) ∂volume) ∂positiveDiagonalLebesgue n := by
  rw [realGLHaar, realFactorMeasure_lintegral n (actualRealFactors_bijective n) f hf]
  let μ := realCompactHaar n
  let : IsProbabilityMeasure μ := realCompactHaar_isProbability n
  let : IsInvInvariant μ := realCompactHaar_invInvariant n
  let : SecondCountableTopology (Gn n ℝ) := generalLinearGroup_secondCountable n
  let : MeasurableMul₂ (Gn n ℝ) := ⟨continuous_mul.measurable⟩
  let : MeasurableInv (orthInGL n) := ⟨continuous_inv.measurable⟩
  have hg (b : positiveBorel n) :
      Measurable (fun k : orthInGL n => f (b.val * k.val)) :=
    hf.comp (measurable_const.mul measurable_subtype_coe)
  have h (b : positiveBorel n) :
      (∫⁻ k, f (b.val * k.val⁻¹) ∂μ) = ∫⁻ k, f (b.val * k.val) ∂μ :=
    (measurePreserving_inv μ).lintegral_comp (hg b)
  have hF : Measurable (fun p : positiveBorel n × orthInGL n => f (p.1.val * p.2.val)) :=
    hf.comp ((measurable_subtype_coe.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd))
  calc
    _ = ∫⁻ b, (∫⁻ k, f (b.val * k.val) ∂μ) ∂realPositiveBorelHaar n :=
      lintegral_congr h
    _ = _ := realPositiveBorel_iwasawa_lintegral _ hF.lintegral_prod_right'

theorem continuous_realBorelOfNA (n : ℕ) :
    Continuous (fun p : positiveDiagonal n × UpperCoordinates n => realBorelOfNA p.1 p.2) := by
  simp_rw [realBorelOfNA_eq_raw]
  refine (rawBorelHomeomorph n).symm.continuous.comp
    (continuous_fst.prodMk (continuous_pi (fun p : UpperRoots n => ?_)))
  exact ((continuous_apply p.val.2).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply p).comp continuous_snd)

/-- Multiplication of the actual factors, in the order used by the integral. -/
def realIwasawaMap (n : ℕ) (p : positiveDiagonal n × (UpperCoordinates n × orthInGL n)) : Gn n ℝ :=
  (rootChart n p.2.1).val * positiveDiagonalGL p.1 * p.2.2.val

theorem continuous_realIwasawaMap (n : ℕ) : Continuous (realIwasawaMap n) := by
  change Continuous (fun p : positiveDiagonal n × (UpperCoordinates n × orthInGL n) =>
    (realBorelOfNA p.1 p.2.1).val * p.2.2.val)
  exact (continuous_subtype_val.comp
    ((continuous_realBorelOfNA n).comp (continuous_fst.prodMk continuous_snd.fst))).mul
    (continuous_subtype_val.comp continuous_snd.snd)

/-- The classical weighted torus measure with entry Lebesgue and compact
probability Haar. Its pushforward is the native GL Haar measure. -/
def realIwasawaProductMeasure (n : ℕ) :
    Measure (positiveDiagonal n × (UpperCoordinates n × orthInGL n)) :=
  ((positiveDiagonalLebesgue n).withDensity realIwasawaDensity).prod
    ((volume : Measure (UpperCoordinates n)).prod (realCompactHaar n))

theorem realIwasawaMap_measurePreserving (n : ℕ) :
    MeasurePreserving (realIwasawaMap n) (realIwasawaProductMeasure n) (realGLHaar n) := by
  let μ := realCompactHaar n
  let : IsProbabilityMeasure μ := realCompactHaar_isProbability n
  let : SecondCountableTopology (Gn n ℝ) := generalLinearGroup_secondCountable n
  have hm := (continuous_realIwasawaMap n).measurable
  refine ⟨hm, ?_⟩
  have h {f : Gn n ℝ → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ g, f g ∂(realIwasawaProductMeasure n).map (realIwasawaMap n)) =
        ∫⁻ g, f g ∂realGLHaar n := by
    rw [lintegral_map hf hm, realGLHaar_iwasawa_lintegral n f hf]
    let F := f ∘ realIwasawaMap n
    have hF : Measurable F := hf.comp hm
    change (∫⁻ z, F z ∂((positiveDiagonalLebesgue n).withDensity realIwasawaDensity).prod
      ((volume : Measure (UpperCoordinates n)).prod μ)) = _
    rw [lintegral_prod F hF.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ (realIwasawaDensity_measurable n) hF.lintegral_prod_right']
    apply lintegral_congr
    intro a
    change realIwasawaDensity a * (∫⁻ p, F (a,p) ∂volume.prod μ) = _
    have hFa : Measurable (fun p => F (a,p)) := hF.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod (fun p => F (a,p)) hFa.aemeasurable]
    rfl
  ext s hs
  simpa only [lintegral_indicator_fun_one hs] using h (measurable_const.indicator hs :
    Measurable (s.indicator fun _ : Gn n ℝ => (1 : ℝ≥0∞)))

/-- The ordinary strict upper entries differ from the unitriangular entries by
column multiplication by the positive diagonal. This makes the two coordinate
systems homeomorphic. -/
def realBorelNAHomeomorph (n : ℕ) : positiveDiagonal n × UpperCoordinates n ≃ₜ positiveBorel n := by
  let scale : (positiveDiagonal n × UpperCoordinates n) ≃ₜ
      (positiveDiagonal n × UpperCoordinates n) := {
    toFun p := (p.1, strictScale p.1.val p.2)
    invFun p := (p.1, fun r => (p.1.val r.val.2)⁻¹ * p.2 r)
    left_inv p := by
      apply Prod.ext
      · rfl
      · funext r
        change (p.1.val r.val.2)⁻¹ * (p.1.val r.val.2 * p.2 r) = _
        rw [← mul_assoc, inv_mul_cancel₀ (p.1.property r.val.2).ne', one_mul]
    right_inv p := by
      apply Prod.ext
      · rfl
      · funext r
        change p.1.val r.val.2 * ((p.1.val r.val.2)⁻¹ * p.2 r) = _
        rw [← mul_assoc, mul_inv_cancel₀ (p.1.property r.val.2).ne', one_mul]
    continuous_toFun := continuous_fst.prodMk
      (continuous_pi fun r => ((continuous_apply r.val.2).comp
        (continuous_subtype_val.comp continuous_fst)).mul ((continuous_apply r).comp continuous_snd))
    continuous_invFun := continuous_fst.prodMk (continuous_pi fun r => by
      have hc : Continuous (fun p : positiveDiagonal n × UpperCoordinates n => p.1.val r.val.2) :=
        (continuous_apply r.val.2).comp (continuous_subtype_val.comp continuous_fst)
      exact (hc.inv₀ (fun p => (p.1.property r.val.2).ne')).mul
        ((continuous_apply r).comp continuous_snd)) }
  exact scale.trans (rawBorelHomeomorph n).symm

theorem realBorelNAHomeomorph_apply {n : ℕ} (a : positiveDiagonal n) (u : UpperCoordinates n) :
    realBorelNAHomeomorph n (a,u) = realBorelOfNA a u :=
  (realBorelOfNA_eq_raw a u).symm

/-- The native positive real Iwasawa factors, including uniqueness and
continuous dependence of all coordinates on the matrix. -/
def realIwasawaHomeomorph (n : ℕ) :
    positiveDiagonal n × (UpperCoordinates n × orthInGL n) ≃ₜ Gn n ℝ := by
  let A : positiveDiagonal n × (UpperCoordinates n × orthInGL n) ≃ₜ
      (positiveDiagonal n × UpperCoordinates n) × orthInGL n :=
    ⟨(Equiv.prodAssoc _ _ _).symm,
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd,
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)⟩
  let Ki : orthInGL n ≃ₜ orthInGL n :=
    ⟨⟨Inv.inv, Inv.inv, inv_involutive, inv_involutive⟩,continuous_inv,continuous_inv⟩
  exact A.trans (((realBorelNAHomeomorph n).prodCongr Ki).trans
    (realFactorHomeomorph n (actualRealFactors_bijective n)))

@[simp] theorem realIwasawaHomeomorph_apply (n : ℕ)
    (p : positiveDiagonal n × (UpperCoordinates n × orthInGL n)) :
    realIwasawaHomeomorph n p = realIwasawaMap n p := by
  change (realBorelNAHomeomorph n (p.1,p.2.1)).val * (p.2.2.val⁻¹)⁻¹ = _
  rw [realBorelNAHomeomorph_apply, inv_inv]
  rfl

/-- The factor coordinates are a measure-preserving homeomorphism, so the
nonnegative formula also transports genuine integrability and Bochner integrals. -/
theorem realIwasawaHomeomorph_measurePreserving (n : ℕ) :
    MeasurePreserving (realIwasawaHomeomorph n) (realIwasawaProductMeasure n) (realGLHaar n) := by
  have h : (realIwasawaHomeomorph n : _ → _) = realIwasawaMap n :=
    funext (realIwasawaHomeomorph_apply n)
  rw [h]
  exact realIwasawaMap_measurePreserving n

/-- Native integrability is equivalent to integrability in the exact
weighted real Iwasawa coordinates. -/
theorem realGLHaar_integrable_iff (n : ℕ) {E : Type*} [NormedAddCommGroup E] (f : Gn n ℝ → E) :
    Integrable f (realGLHaar n) ↔
      Integrable (f ∘ realIwasawaHomeomorph n) (realIwasawaProductMeasure n) :=
  ((realIwasawaHomeomorph_measurePreserving n).integrable_comp_emb
    (realIwasawaHomeomorph n).isOpenEmbedding.measurableEmbedding).symm

/-- Bochner integration transports to the same product measure; in
particular this is the complex-valued formula used by local zeta integrals. -/
theorem realGLHaar_integral (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Gn n ℝ → E) :
    (∫ g, f g ∂realGLHaar n) =
      ∫ p, f (realIwasawaHomeomorph n p) ∂realIwasawaProductMeasure n :=
  ((realIwasawaHomeomorph_measurePreserving n).integral_comp
    (realIwasawaHomeomorph n).isOpenEmbedding.measurableEmbedding f).symm

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
