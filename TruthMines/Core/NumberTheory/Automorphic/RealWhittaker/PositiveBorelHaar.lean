/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Iwasawa
public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Haar measure in the ordinary entries of the real positive Borel

Left multiplication acts on the nested columns by the leading principal blocks.
The additive Jacobian is the product of these block determinants.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Matrix Set Topology MeasureTheory MeasureTheory.Measure
open scoped Matrix ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

/-- The true upper triangular subgroup with strictly positive diagonal. -/
def positiveBorel (n : ℕ) : Subgroup (Gn n ℝ) :=
  let part : Subgroup (upperBorel (F := ℝ) n) := {
    carrier := {b | ∀ i, 0 < (upperBorelDiagonal n b i : ℝ)}
    one_mem' := by
      intro i
      change 0 < ((upperBorelDiagonal n 1 i : ℝˣ) : ℝ)
      rw [map_one]
      exact zero_lt_one
    mul_mem' := by
      intro b c hb hc i
      change 0 < (upperBorelDiagonal n (b * c) i : ℝ)
      rw [map_mul, Pi.mul_apply, Units.val_mul]
      exact mul_pos (hb i) (hc i)
    inv_mem' := by
      intro b hb i
      change 0 < (upperBorelDiagonal n b⁻¹ i : ℝ)
      rw [map_inv, Pi.inv_apply, Units.val_inv_eq_inv_val]
      exact inv_pos.mpr (hb i) }
  part.map (upperBorel (F := ℝ) n).subtype

theorem mem_positiveBorel_iff (n : ℕ) (g : Gn n ℝ) :
    g ∈ positiveBorel n ↔ g.val.IsUpperTriangular ∧ ∀ i, 0 < g.val i i := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.property.1, hb⟩
  · rintro ⟨htri, hdiag⟩
    exact ⟨⟨g, mem_upperBorel_of_triangular g htri⟩, hdiag, rfl⟩

theorem isClosed_positiveBorel (n : ℕ) : IsClosed (positiveBorel n : Set (Gn n ℝ)) := by
  have hv := (generalLinearGroup_val_isEmbedding (F := ℝ) n).continuous
  have hentry (i j : Fin n) : Continuous (fun g : Gn n ℝ => g.val i j) := by
    have he : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) := by
      change Continuous (fun A : Fin n → Fin n → ℝ => A i j)
      exact (continuous_apply j).comp (continuous_apply i)
    exact he.comp hv
  have hset : (positiveBorel n : Set (Gn n ℝ)) =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : j < i), {g : Gn n ℝ | g.val i j = 0}) ∩
        (⋂ i : Fin n, {g : Gn n ℝ | 0 ≤ g.val i i}) := by
    ext g
    simp only [SetLike.mem_coe, mem_positiveBorel_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨htri, hp⟩
      exact ⟨fun _ _ h => htri h, fun i => (hp i).le⟩
    · rintro ⟨htri, hp⟩
      have htri' : g.val.IsUpperTriangular := fun i j h => htri i j h
      have hz := htri'.det_ne_zero_iff.mp g.det_ne_zero
      exact ⟨htri', fun i => lt_of_le_of_ne (hp i) (hz i).symm⟩
  rw [hset]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq (hentry i j) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (hentry i i))

/-- The ordinary finite product of columns, ending at the diagonal. This is
a coordinate space for the native subgroup, not a second group model. -/
abbrev Columns (n : ℕ) := (j : Fin n) → Fin (j.val + 1) → ℝ

def positiveColumns (n : ℕ) : Set (Columns n) :=
  { U | ∀ j, 0 < U j (Fin.last j.val) }

def columnIndex {n : ℕ} (j : Fin n) (i : Fin (j.val + 1)) : Fin n :=
  ⟨i.val, i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩

def asColumnIndex {n : ℕ} {i j : Fin n} (h : i ≤ j) : Fin (j.val + 1) :=
  ⟨i.val, Nat.lt_succ_of_le h⟩

/-- Insert zeros below the diagonal in the ordinary column coordinates. -/
def columnMatrix {n : ℕ} (U : Columns n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then U j (asColumnIndex h) else 0

def upperEntries {n : ℕ} (g : positiveBorel n) : positiveColumns n :=
  ⟨fun j i => g.val.val (columnIndex j i) j, by
    intro j
    have h := ((mem_positiveBorel_iff n g.val).1 g.property).2 j
    simpa [columnIndex, Fin.last] using h⟩

def upperOfEntries {n : ℕ} (U : positiveColumns n) : positiveBorel n :=
  let A := columnMatrix U.val
  have ht : A.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [A, columnMatrix, not_le.mpr h]
  have hp (i : Fin n) : 0 < A i i := by
    simpa [A, columnMatrix, asColumnIndex, Fin.last] using U.property i
  have hd : A.det ≠ 0 := ht.det_ne_zero_iff.mpr (fun i => (hp i).ne')
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hd,
    (mem_positiveBorel_iff n _).2 ⟨ht, hp⟩⟩

def upperEntriesEquiv (n : ℕ) : positiveBorel n ≃ positiveColumns n where
  toFun := upperEntries
  invFun := upperOfEntries
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    change columnMatrix (upperEntries g).val i j = g.val.val i j
    by_cases hij : i ≤ j
    · simp only [columnMatrix, Matrix.of_apply, dite_eq_left hij]
      change g.val.val (columnIndex j (asColumnIndex hij)) j = g.val.val i j
      rfl
    · simp [columnMatrix, hij, ((mem_positiveBorel_iff n g.val).1 g.property).1 (not_le.mp hij)]
  right_inv U := by
    apply Subtype.ext
    funext j i
    have h : columnIndex j i ≤ j := Nat.le_of_lt_succ i.isLt
    change columnMatrix U.val (columnIndex j i) j = U.val j i
    rw [columnMatrix, Matrix.of_apply, dite_eq_left h]
    congr 1

def upperEntriesHomeomorph (n : ℕ) : positiveBorel n ≃ₜ positiveColumns n where
  toEquiv := upperEntriesEquiv n
  continuous_toFun := by
    change Continuous (upperEntries (n := n))
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun j => continuous_pi fun i => ?_
    have hE : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A (columnIndex j i) j) := by
      change Continuous (fun A : Fin n → Fin n → ℝ => A (columnIndex j i) j)
      exact (continuous_apply j).comp (continuous_apply (columnIndex j i))
    have hV := (generalLinearGroup_val_isEmbedding (F := ℝ) n).continuous
    exact hE.comp (hV.comp continuous_subtype_val)
  continuous_invFun := by
    change Continuous (upperOfEntries (n := n))
    refine Continuous.subtype_mk ?_ _
    refine (generalLinearGroup_val_isEmbedding (F := ℝ) n).isInducing.continuous_iff.mpr ?_
    change Continuous (fun U : positiveColumns n => columnMatrix U.val)
    change Continuous (fun U : positiveColumns n => fun i j => columnMatrix U.val i j)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hij : i ≤ j
    · simp only [columnMatrix, Matrix.of_apply, dite_eq_left hij]
      exact (continuous_apply (asColumnIndex hij)).comp
        ((continuous_apply j).comp continuous_subtype_val)
    · simpa [columnMatrix, hij] using
        (continuous_const : Continuous (fun _ : positiveColumns n => (0 : ℝ)))

private def leadingBlock {n : ℕ} (g : Gn n ℝ) (j : Fin n) :
    Matrix (Fin (j.val + 1)) (Fin (j.val + 1)) ℝ :=
  g.val.submatrix (columnIndex j) (columnIndex j)

private def leftColumns {n : ℕ} (g : Gn n ℝ) : Columns n →ₗ[ℝ] Columns n :=
  LinearMap.pi fun j => (Matrix.toLin' (leadingBlock g j)).comp (LinearMap.proj j)

def columnJacobian {n : ℕ} (g : Gn n ℝ) : ℝ :=
  ∏ j : Fin n, ∏ i : Fin (j.val + 1), g.val (columnIndex j i) (columnIndex j i)

private theorem det_leftColumns {n : ℕ} (g : positiveBorel n) :
    LinearMap.det (leftColumns g.val) = columnJacobian g.val := by
  let M (j : Fin n) := leadingBlock g.val j
  let D := Matrix.blockDiagonal' M
  let e : ((Σ j : Fin n, Fin (j.val + 1)) → ℝ) ≃ₗ[ℝ] Columns n :=
    LinearEquiv.piCurry ℝ (fun _ _ => ℝ)
  have hL : leftColumns g.val =
      (e : _ →ₗ[ℝ] _).comp ((Matrix.toLin' D).comp (e.symm : _ →ₗ[ℝ] _)) := by
    apply LinearMap.ext
    intro x
    funext j i
    change (Matrix.toLin' (M j) (x j)) i = (Matrix.toLin' D (e.symm x)) ⟨j,i⟩
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_apply]
    change (∑ l, M j i l * x j l) = ∑ p, D ⟨j, i⟩ p * x p.1 p.2
    symm
    rw [Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp [D, Matrix.blockDiagonal'_apply_eq]
    · intro k _ hk
      simp [D, Matrix.blockDiagonal'_apply_ne, Ne.symm hk]
    · simp
  calc
    _ = D.det := by rw [hL, LinearMap.det_conj, LinearMap.det_toLin']
    _ = _ := by
      have hD := (Matrix.blockTriangular_blockDiagonal' M).det_fintype
      change D.det = ∏ j, (D.toSquareBlock Sigma.fst j).det at hD
      rw [hD]
      unfold columnJacobian
      apply Finset.prod_congr rfl
      intro j _
      let E : Fin (j.val + 1) ≃ {p : Σ k : Fin n, Fin (k.val + 1) // p.1 = j} :=
        { toFun := fun i => ⟨⟨j, i⟩, rfl⟩
          invFun := fun p => cast (congrArg (fun k : Fin n => Fin (k.val + 1)) p.property) p.val.2
          left_inv := fun _ => rfl
          right_inv := by rintro ⟨⟨k, i⟩, hk⟩; change k = j at hk; subst k; rfl }
      rw [← Matrix.det_submatrix_equiv_self E]
      have hM : (D.toSquareBlock Sigma.fst j).submatrix E E = M j := by
        ext a b
        simp [E, D, Matrix.toSquareBlock_def, Matrix.blockDiagonal'_apply_eq]
      rw [hM, Matrix.det_of_isUpperTriangular]
      · rfl
      · intro a b hab
        have h := ((mem_positiveBorel_iff n g.val).1 g.property).1
        exact h (show columnIndex j b < columnIndex j a from hab)

theorem columnJacobian_pos {n : ℕ} (g : positiveBorel n) : 0 < columnJacobian g.val := by
  unfold columnJacobian
  apply Finset.prod_pos
  intro j _
  apply Finset.prod_pos
  intro i _
  exact ((mem_positiveBorel_iff n g.val).1 g.property).2 (columnIndex j i)

private theorem map_columnVolume_left {n : ℕ} (g : positiveBorel n) :
    MeasureTheory.Measure.map (leftColumns g.val) (volume : MeasureTheory.Measure (Columns n)) =
      ENNReal.ofReal (columnJacobian g.val)⁻¹ • (volume : MeasureTheory.Measure (Columns n)) := by
  have hd := det_leftColumns g
  have hp := columnJacobian_pos g
  have hnz : (leftColumns g.val).det ≠ 0 := by rw [hd]; exact hp.ne'
  calc
    _ = ENNReal.ofReal |((leftColumns g.val).det)⁻¹| •
        (volume : MeasureTheory.Measure (Columns n)) :=
      MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar _ hnz
    _ = _ := by rw [hd, abs_of_pos (inv_pos.mpr hp)]

private theorem leftColumns_upperEntries {n : ℕ} (b g : positiveBorel n) :
    leftColumns b.val (upperEntries g).val = (upperEntries (b * g)).val := by
  funext j i
  change (Matrix.toLin' (leadingBlock b.val j) ((upperEntries g).val j)) i =
    (b.val.val * g.val.val) (columnIndex j i) j
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  let e : Fin (j.val + 1) ↪ Fin n :=
    ⟨columnIndex j, fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  let f : Fin n → ℝ := fun l => b.val.val (columnIndex j i) l * g.val.val l j
  change (∑ l : Fin (j.val + 1), f (e l)) = ∑ l : Fin n, f l
  have he : Finset.univ.map e = Finset.Iic j := by
    ext l
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iic]
    constructor
    · rintro ⟨k, rfl⟩
      exact Nat.le_of_lt_succ k.isLt
    · intro hl
      exact ⟨asColumnIndex hl, Fin.ext rfl⟩
  rw [← Finset.sum_map, he]
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
  have hlt : j < l := not_le.mp (fun hh => hl (Finset.mem_Iic.mpr hh))
  have htri := ((mem_positiveBorel_iff n g.val).1 g.property).1
  simp [f, htri hlt]

theorem isOpen_positiveColumns (n : ℕ) : IsOpen (positiveColumns n) := by
  have hset : positiveColumns n =
      ⋂ j : Fin n, (fun U : Columns n => U j (Fin.last j.val)) ⁻¹' Ioi 0 := by
    ext U
    simp [positiveColumns]
  rw [hset]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_Ioi.preimage ((continuous_apply (Fin.last j.val)).comp (continuous_apply j))

def upperCoordinate (n : ℕ) (g : positiveBorel n) : Columns n :=
  (upperEntries g).val

theorem upperCoordinate_isOpenEmbedding (n : ℕ) : IsOpenEmbedding (upperCoordinate n) :=
  (isOpen_positiveColumns n).isOpenEmbedding_subtypeVal.comp (upperEntriesHomeomorph n).isOpenEmbedding

def upperAddMeasure (n : ℕ) : Measure (positiveBorel n) :=
  (volume : Measure (Columns n)).comap (upperCoordinate n)

theorem columnJacobian_mul {n : ℕ} (b g : positiveBorel n) :
    columnJacobian (b * g).val = columnJacobian b.val * columnJacobian g.val := by
  let B : upperBorel (F := ℝ) n := ⟨b.val,
    mem_upperBorel_of_triangular b.val ((mem_positiveBorel_iff n b.val).1 b.property).1⟩
  let G : upperBorel (F := ℝ) n := ⟨g.val,
    mem_upperBorel_of_triangular g.val ((mem_positiveBorel_iff n g.val).1 g.property).1⟩
  have h (i : Fin n) : (b * g).val.val i i = b.val.val i i * g.val.val i i :=
    congrArg Units.val (congrFun (map_mul (upperBorelDiagonal n) B G) i)
  simp only [columnJacobian, h, Finset.prod_mul_distrib]

/-- The native subgroup's additive coordinate measure is relatively
invariant under its genuine left multiplication. -/
theorem map_upperAddMeasure_mul_left {n : ℕ} (g : positiveBorel n) :
    (upperAddMeasure n).map (g * ·) =
      ENNReal.ofReal (columnJacobian g.val)⁻¹ • upperAddMeasure n := by
  let φ := upperCoordinate n
  let L := leftColumns g.val
  have hφ : MeasurableEmbedding φ := (upperCoordinate_isOpenEmbedding n).measurableEmbedding
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hg : Measurable (g * ·) := (MeasurableEquiv.mulLeft g).measurable
  have hLinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hn
    have hd := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn
    exact (columnJacobian_pos g).ne' ((det_leftColumns g).symm.trans hd)
  ext S hS
  have hpre : φ '' ((g * ·) ⁻¹' S) = L ⁻¹' (φ '' S) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨g * a, ha, (leftColumns_upperEntries g a).symm⟩
    · rintro ⟨b, hb, he⟩
      refine ⟨g⁻¹ * b, ?_, ?_⟩
      · change g * (g⁻¹ * b) ∈ S
        simpa [← mul_assoc] using hb
      · apply hLinj
        calc
          _ = φ (g * (g⁻¹ * b)) := leftColumns_upperEntries g _
          _ = φ b := by simp [← mul_assoc]
          _ = _ := he
  change ((volume.comap φ).map (g * ·)) S = (ENNReal.ofReal (columnJacobian g.val)⁻¹ •
    volume.comap φ) S
  rw [Measure.map_apply hg hS, hφ.comap_apply, hpre,
    ← Measure.map_apply hL (hφ.measurableSet_image' hS)]
  change ((volume : Measure (Columns n)).map (leftColumns g.val)) (φ '' S) = _
  rw [map_columnVolume_left, Measure.smul_apply, Measure.smul_apply, hφ.comap_apply]

def upperDensity {n : ℕ} (g : positiveBorel n) : ℝ≥0∞ :=
  ENNReal.ofReal (columnJacobian g.val)⁻¹

theorem continuous_upperDensityReal (n : ℕ) :
    Continuous (fun g : positiveBorel n => (columnJacobian g.val)⁻¹) := by
  have hV := (generalLinearGroup_val_isEmbedding (F := ℝ) n).continuous
  have hA : Continuous (fun g : positiveBorel n => g.val.val) :=
    hV.comp continuous_subtype_val
  have hEntry (i : Fin n) :
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A i i) := by
    change Continuous (fun A : Fin n → Fin n → ℝ => A i i)
    exact (continuous_apply i).comp (continuous_apply i)
  have hJ : Continuous (fun g : positiveBorel n => columnJacobian g.val) := by
    unfold columnJacobian
    exact continuous_finsetProd _ fun j _ =>
      continuous_finsetProd _ fun i _ => (hEntry (columnIndex j i)).comp hA
  exact hJ.inv₀ fun g => (columnJacobian_pos g).ne'

theorem upperDensity_measurable (n : ℕ) :
    Measurable (upperDensity (n := n)) :=
  (ENNReal.continuous_ofReal.comp (continuous_upperDensityReal n)).measurable

theorem upperDensity_mul {n : ℕ} (g h : positiveBorel n) :
    upperDensity (g * h) = upperDensity g * upperDensity h := by
  unfold upperDensity
  rw [columnJacobian_mul, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr (columnJacobian_pos g).le)]

theorem upperDensity_one (n : ℕ) : upperDensity (1 : positiveBorel n) = 1 := by
  simp [upperDensity, columnJacobian]

def upperWeightedMeasure (n : ℕ) : Measure (positiveBorel n) :=
  (upperAddMeasure n).withDensity upperDensity

private theorem map_weighted_equiv {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, setLIntegral_map hS (hf.comp e.symm.measurable) e.measurable]
  simp

theorem upperWeightedMeasure_isMulLeftInvariant (n : ℕ) :
    IsMulLeftInvariant (upperWeightedMeasure n) := by
  constructor
  intro g
  let e := MeasurableEquiv.mulLeft g
  change ((upperAddMeasure n).withDensity upperDensity).map e =
    (upperAddMeasure n).withDensity upperDensity
  rw [map_weighted_equiv e _ (upperDensity_measurable n)]
  change ((upperAddMeasure n).map (g * ·)).withDensity
    (fun h => upperDensity (g⁻¹ * h)) = _
  rw [map_upperAddMeasure_mul_left]
  change (upperDensity g • upperAddMeasure n).withDensity (fun h => upperDensity (g⁻¹ * h)) = _
  rw [withDensity_smul_measure]
  have he : (fun h => upperDensity (g⁻¹ * h)) = upperDensity g⁻¹ • upperDensity :=
    funext fun h => upperDensity_mul g⁻¹ h
  rw [he, withDensity_smul _ (upperDensity_measurable n), smul_smul,
    ← upperDensity_mul, mul_inv_cancel, upperDensity_one, one_smul]

theorem upperWeightedMeasure_isHaar (n : ℕ) :
    IsHaarMeasure (upperWeightedMeasure n) := by
  let : IsMulLeftInvariant (upperWeightedMeasure n) := upperWeightedMeasure_isMulLeftInvariant n
  let eo := upperCoordinate_isOpenEmbedding n
  let : LocallyCompactSpace (positiveBorel n) := eo.locallyCompactSpace
  let P : TopologicalSpace.PositiveCompacts (positiveBorel n) := Classical.choice inferInstance
  let S := (P : Set (positiveBorel n))
  let μ := upperAddMeasure n
  let f : positiveBorel n → ℝ := fun g => (columnJacobian g.val)⁻¹
  have hS : IsCompact S := P.isCompact
  have hmS : MeasurableSet S := hS.measurableSet
  have hμS : 0 < μ S := by
    change 0 < (volume.comap (upperCoordinate n)) S
    rw [eo.measurableEmbedding.comap_apply]
    have hi : IsOpen (upperCoordinate n '' interior S) := eo.isOpenMap _ isOpen_interior
    exact (hi.measure_pos (volume : Measure (Columns n))
      (P.interior_nonempty.image (upperCoordinate n))).trans_le
      (measure_mono (image_mono interior_subset))
  have hμTop : μ S ≠ ⊤ := by
    change (volume.comap (upperCoordinate n)) S ≠ ⊤
    rw [eo.measurableEmbedding.comap_apply]
    exact (hS.image eo.continuous).measure_ne_top
  obtain ⟨lo, _, hmin⟩ := hS.exists_isMinOn P.nonempty (continuous_upperDensityReal n).continuousOn
  obtain ⟨hi, _, hmax⟩ := hS.exists_isMaxOn P.nonempty (continuous_upperDensityReal n).continuousOn
  have hlo : 0 < f lo := inv_pos.mpr (columnJacobian_pos lo)
  have hlower : ENNReal.ofReal (f lo) * μ S ≤ upperWeightedMeasure n S := by
    change _ ≤ (μ.withDensity upperDensity) S
    rw [withDensity_apply _ hmS]
    calc
      _ = ∫⁻ _ in S, ENNReal.ofReal (f lo) ∂μ := by simp
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hmS] with g hg
        exact ENNReal.ofReal_le_ofReal (hmin hg)
  have hupper : upperWeightedMeasure n S ≤ ENNReal.ofReal (f hi) * μ S := by
    change (μ.withDensity upperDensity) S ≤ _
    rw [withDensity_apply _ hmS]
    calc
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal (f hi) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hmS] with g hg
        exact ENNReal.ofReal_le_ofReal (hmax hg)
      _ = _ := by simp
  refine isHaarMeasure_of_isCompact_nonempty_interior (upperWeightedMeasure n)
    S hS P.interior_nonempty ?_ ?_
  · intro hz
    have hzero : ENNReal.ofReal (f lo) * μ S = 0 :=
      le_antisymm (hlower.trans_eq hz) zero_le
    exact (mul_ne_zero (ENNReal.ofReal_pos.mpr hlo).ne' hμS.ne') hzero
  · exact ne_of_lt (hupper.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμTop)))

/-- Real Borel Haar in physical upper-entry coordinates, with the
sign normalization for the fully signed real diagonal measure. -/
def realPositiveBorelHaar (n : ℕ) : Measure (positiveBorel n) :=
  (2 : ℝ≥0∞) ^ n • upperWeightedMeasure n

theorem realPositiveBorelHaar_isHaar (n : ℕ) :
    IsHaarMeasure (realPositiveBorelHaar n) := by
  let : IsHaarMeasure (upperWeightedMeasure n) := upperWeightedMeasure_isHaar n
  exact IsHaarMeasure.smul (upperWeightedMeasure n) (pow_ne_zero _ (by norm_num)) (by simp)

/-- Each diagonal appears exactly once for every column to its right or
on it. This gives the precise classical upper-triangular Haar weight. -/
theorem columnJacobian_eq_diagPowers {n : ℕ} (g : Gn n ℝ) :
    columnJacobian g = ∏ i : Fin n, (g.val i i) ^ (n - i.val) := by
  classical
  let a (i : Fin n) := g.val i i
  have hInner (j : Fin n) :
      (∏ k : Fin (j.val + 1), a (columnIndex j k)) = ∏ i ∈ Finset.Iic j, a i := by
    let e : Fin (j.val + 1) ↪ Fin n :=
      ⟨columnIndex j, fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
    have he : Finset.univ.map e = Finset.Iic j := by
      ext l
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iic]
      constructor
      · rintro ⟨k, rfl⟩
        exact Nat.le_of_lt_succ k.isLt
      · intro hl
        exact ⟨asColumnIndex hl, Fin.ext rfl⟩
    change (∏ k : Fin (j.val + 1), a (e k)) = _
    rw [← Finset.prod_map, he]
  have hFilter (j : Fin n) : Finset.Iic j = Finset.univ.filter (· ≤ j) := by
    ext i
    simp
  change (∏ j : Fin n, ∏ k : Fin (j.val + 1), a (columnIndex j k)) = ∏ i, a i ^ (n - i.val)
  simp_rw [hInner, hFilter, Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  have hTail : Finset.univ.filter (i ≤ ·) = Finset.Ici i := by
    ext j
    simp
  rw [← Finset.prod_filter, hTail, Finset.prod_const, Fin.card_Ici]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
