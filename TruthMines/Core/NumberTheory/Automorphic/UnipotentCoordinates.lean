/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Root-entry coordinate Haar on unipotent pattern groups

Over the adeles and over a single local field, upper-unitriangular
multiplication in raw entries is a triangular shear of a product of
translation-invariant additive measures. This file shares the same
coordinate construction and shear proof between those settings.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix Filter MeasureTheory MeasureTheory.Measure Set Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped ENNReal Classical

section TriangularShear

private theorem measurePreserving_coordShear
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [AddCommGroup R] [MeasurableSpace R] [MeasurableAdd₂ R]
    (μ : Measure R) [SigmaFinite μ] [IsAddLeftInvariant μ]
    (i₀ : ι) (δ : (ι → R) → R)
    (hδ_meas : Measurable δ)
    (hδ_indep : ∀ (x : ι → R) (a : R), δ (Function.update x i₀ a) = δ x) :
    MeasurePreserving (fun x : ι → R => Function.update x i₀ (x i₀ + δ x))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  let πμ : Measure (ι → R) := Measure.pi fun _ : ι => μ
  let P : ι → Prop := fun i => i = i₀
  let _ : Fintype (Subtype P) := Subtype.fintype P
  let _ : Fintype {i : ι // ¬ P i} := Subtype.fintype fun i => ¬ P i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => R) P
  have hmp_e := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) P
  let μ₁ : Measure (Subtype P → R) := Measure.pi fun _ => μ
  let μ₂ : Measure ({i : ι // ¬ P i} → R) := Measure.pi fun _ => μ
  let δ₂ : ({i : ι // ¬ P i} → R) → (Subtype P → R) :=
    fun w _ => δ (e.symm (0, w))
  have hδ₂_meas : Measurable δ₂ :=
    Measurable.of_eval fun _ =>
      hδ_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  let Φ : ((Subtype P → R) × ({i : ι // ¬ P i} → R)) →
      ((Subtype P → R) × ({i : ι // ¬ P i} → R)) :=
    fun p => (p.1 + δ₂ p.2, p.2)
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.add (hδ₂_meas.comp measurable_snd)).prodMk measurable_snd
  have hΦ_mp : MeasurePreserving Φ (μ₁.prod μ₂) (μ₁.prod μ₂) := by
    refine ⟨hΦ_meas, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply hΦ_meas (hs.prod ht), Measure.prod_apply_symm (hΦ_meas (hs.prod ht))]
    have hslice : ∀ w : {i : ι // ¬ P i} → R,
        μ₁ ((Prod.mk · w) ⁻¹' (Φ ⁻¹' (s ×ˢ t))) =
          t.indicator (fun _ => μ₁ s) w := by
      intro w
      by_cases hw : w ∈ t
      · rw [Set.indicator_of_mem hw]
        have hpre : ((Prod.mk · w) ⁻¹' (Φ ⁻¹' (s ×ˢ t))) = (· + δ₂ w) ⁻¹' s := by
          ext u
          change (u + δ₂ w ∈ s ∧ w ∈ t) ↔ u + δ₂ w ∈ s
          exact and_iff_left hw
        rw [hpre, measure_preimage_add_right]
      · rw [Set.indicator_of_notMem hw]
        have hpre : ((Prod.mk · w) ⁻¹' (Φ ⁻¹' (s ×ˢ t))) = ∅ := by
          ext u
          change (u + δ₂ w ∈ s ∧ w ∈ t) ↔ False
          exact ⟨fun h => hw h.2, False.elim⟩
        rw [hpre, measure_empty]
    rw [lintegral_congr hslice, lintegral_indicator_const ht, mul_comm]
  have hcomp : (fun x : ι → R => Function.update x i₀ (x i₀ + δ x)) =
      (e.symm ∘ Φ ∘ e) := by
    funext x
    have hupd : e.symm (0, (e x).2) = Function.update x i₀ 0 := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        have hP : P i := rfl
        change (if h : P i then (0 : Subtype P → R) ⟨i, h⟩ else ((e x).2) ⟨i, h⟩) =
          Function.update x i 0 i
        rw [dite_eq_left hP, Function.update_self]
        rfl
      · have hP : ¬ P i := hi
        change (if h : P i then (0 : Subtype P → R) ⟨i, h⟩ else ((e x).2) ⟨i, h⟩) =
          Function.update x i₀ 0 i
        rw [dite_eq_right hP, Function.update_of_ne hi]
        rfl
    have hδx : δ (e.symm (0, (e x).2)) = δ x := by
      rw [hupd, hδ_indep x 0]
    funext i
    by_cases hi : i = i₀
    · subst hi
      have hP : P i := rfl
      change Function.update x i (x i + δ x) i =
        (if h : P i then ((Φ (e x)).1) ⟨i, h⟩ else ((Φ (e x)).2) ⟨i, h⟩)
      rw [Function.update_self, dite_eq_left hP]
      change x i + δ x = x i + δ (e.symm (0, (e x).2))
      rw [hδx]
    · have hP : ¬ P i := hi
      change Function.update x i₀ (x i₀ + δ x) i =
        (if h : P i then ((Φ (e x)).1) ⟨i, h⟩ else ((Φ (e x)).2) ⟨i, h⟩)
      rw [Function.update_of_ne hi, dite_eq_right hP]
      rfl
  rw [hcomp]
  exact hmp_e.symm.comp (hΦ_mp.comp hmp_e)

open Classical in
private theorem measurePreserving_triangular_shear
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [AddCommGroup R] [MeasurableSpace R] [MeasurableAdd₂ R]
    (μ : Measure R) [SigmaFinite μ] [IsAddLeftInvariant μ]
    (weight : ι → ℕ)
    (δ : ι → (ι → R) → R)
    (hδ_meas : ∀ i : ι, Measurable (δ i))
    (hδ_strict : ∀ (i : ι) (x y : ι → R),
      (∀ j : ι, weight i < weight j → x j = y j) → δ i x = δ i y) :
    MeasurePreserving (fun x : ι → R => fun i : ι => x i + δ i x)
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  let πμ : Measure (ι → R) := Measure.pi fun _ : ι => μ
  let partialMap : Finset ι → (ι → R) → (ι → R) :=
    fun S x i => if i ∈ S then x i + δ i x else x i
  let stepSet : ℕ → Finset ι := fun k =>
    Nat.rec ∅ (fun _ S =>
      if h : (Finset.univ \ S).Nonempty then
        insert (Classical.choose (Finset.exists_min_image (Finset.univ \ S) weight h)) S
      else S) k
  have hstep : ∀ k : ℕ,
      (∀ a ∈ stepSet k, ∀ b : ι, b ∉ stepSet k → weight a ≤ weight b) ∧
      MeasurePreserving (partialMap (stepSet k)) πμ πμ ∧
      min k (Fintype.card ι) ≤ (stepSet k).card := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [stepSet], ?_, by simp [stepSet]⟩
      have hid : partialMap (stepSet 0) = id := by
        funext x i
        simp [partialMap, stepSet]
      rw [hid]
      exact MeasurePreserving.id πμ
    | succ k ih =>
      rcases ih with ⟨hord, hmp, hcard⟩
      have hdef : stepSet (k + 1) =
          if h : (Finset.univ \ stepSet k).Nonempty then
            insert (Classical.choose (Finset.exists_min_image (Finset.univ \ stepSet k) weight h))
              (stepSet k)
          else stepSet k := rfl
      by_cases hne : (Finset.univ \ stepSet k).Nonempty
      · have hnext : stepSet (k + 1) =
            insert (Classical.choose (Finset.exists_min_image (Finset.univ \ stepSet k) weight hne))
              (stepSet k) := by
          rw [hdef, dite_eq_left_of_eq_true (eq_true hne)]
        rw [hnext]
        let i₀ := Classical.choose (Finset.exists_min_image (Finset.univ \ stepSet k) weight hne)
        have hi₀_spec := Classical.choose_spec
          (Finset.exists_min_image (Finset.univ \ stepSet k) weight hne)
        have hi₀_not : i₀ ∉ stepSet k := (Finset.mem_sdiff.mp hi₀_spec.1).2
        have hi₀_min : ∀ b : ι, b ∉ stepSet k → weight i₀ ≤ weight b :=
          fun b hb => hi₀_spec.2 b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
        refine ⟨?_, ?_, ?_⟩
        · intro a ha b hb
          have hb_not_S : b ∉ stepSet k := fun hbs => hb (Finset.mem_insert_of_mem hbs)
          rcases Finset.mem_insert.mp ha with rfl | haS
          · exact hi₀_min b hb_not_S
          · exact hord a haS b hb_not_S
        · have hδ_indep : ∀ (x : ι → R) (a : R),
              δ i₀ (Function.update x i₀ a) = δ i₀ x := by
            intro x a
            refine hδ_strict i₀ _ _ fun j hj => ?_
            have hne_ji : j ≠ i₀ := fun h => hj.ne (congrArg weight h).symm
            exact Function.update_of_ne hne_ji a x
          have hshear := measurePreserving_coordShear μ i₀ (δ i₀) (hδ_meas i₀) hδ_indep
          have hcomp : partialMap (insert i₀ (stepSet k)) =
              ((fun y : ι → R => Function.update y i₀ (y i₀ + δ i₀ y)) ∘
                partialMap (stepSet k)) := by
            funext x j
            dsimp only [Function.comp_apply]
            by_cases hji : j = i₀
            · rw [hji, Function.update_self]
              have hδ_eq : δ i₀ (partialMap (stepSet k) x) = δ i₀ x := by
                refine hδ_strict i₀ _ _ fun l hl => ?_
                have hl_not : l ∉ stepSet k := fun hls => hl.not_ge (hord l hls i₀ hi₀_not)
                dsimp only [partialMap]
                simp [hl_not]
              rw [hδ_eq]
              have hmem_ins : i₀ ∈ insert i₀ (stepSet k) := Finset.mem_insert_self i₀ (stepSet k)
              dsimp only [partialMap]
              simp [hmem_ins, hi₀_not]
            · rw [Function.update_of_ne hji]
              dsimp only [partialMap]
              have hmem_iff : (j ∈ insert i₀ (stepSet k)) ↔ (j ∈ stepSet k) := by
                rw [Finset.mem_insert]
                exact or_iff_right hji
              rcases Classical.em (j ∈ stepSet k) with hjS | hjS
              · have h1 : j ∈ insert i₀ (stepSet k) := hmem_iff.mpr hjS
                simp only [h1, hjS, ↓reduceIte]
              · have h1 : j ∉ insert i₀ (stepSet k) := mt hmem_iff.mp hjS
                simp only [h1, hjS, ↓reduceIte]
          rw [hcomp]
          exact hshear.comp hmp
        · rw [Finset.card_insert_of_notMem hi₀_not]
          have hlt : (stepSet k).card < Fintype.card ι := by
            have hsub : stepSet k ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_of_subset (Finset.subset_univ (stepSet k))]
              obtain ⟨w, hw⟩ := hne
              exact ⟨w, Finset.mem_univ w, (Finset.mem_sdiff.mp hw).2⟩
            simpa using Finset.card_lt_card hsub
          omega
      · have hnext : stepSet (k + 1) = stepSet k := by
          rw [hdef, dite_eq_right_of_eq_false (eq_false hne)]
        rw [hnext]
        have hS_univ : stepSet k = Finset.univ :=
          Finset.Subset.antisymm (Finset.subset_univ _)
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne))
        refine ⟨?_, hmp, ?_⟩
        · intro a _ b hb
          rw [hS_univ] at hb
          exact (hb (Finset.mem_univ b)).elim
        · rw [hS_univ, Finset.card_univ]
          exact min_le_right _ _
  obtain ⟨-, hmp_full, hcard_full⟩ := hstep (Fintype.card ι)
  have hfull_univ : stepSet (Fintype.card ι) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (stepSet (Fintype.card ι)).card ≤ Fintype.card ι := Finset.card_le_univ _
    have hge : Fintype.card ι ≤ (stepSet (Fintype.card ι)).card := by simpa using hcard_full
    omega
  have hmap_eq : partialMap (stepSet (Fintype.card ι)) =
      (fun x : ι → R => fun i : ι => x i + δ i x) := by
    funext x i
    simp [partialMap, hfull_univ]
  rwa [← hmap_eq]

end TriangularShear

namespace PatternUnipotent

variable {n : ℕ} (r : Pattern n)

/-- Strictly ordered root coordinates `(i, j)` of a unipotent pattern `r`. -/
abbrev Index : Type := {ij : Fin n × Fin n // r.lt ij.1 ij.2}

open Classical in
noncomputable instance : Fintype (Index r) := Subtype.fintype _

open Classical in
/-- Assemble a unitriangular matrix fitting `r` from its root coordinates. -/
def matrixOfCoords {R : Type*} [CommRing R] (x : Index r → R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if h : r.lt i j then x ⟨(i, j), h⟩ else (1 : Matrix (Fin n) (Fin n) R) i j

theorem fits_matrixOfCoords {R : Type*} [CommRing R] (x : Index r → R) :
    r.Fits (matrixOfCoords r x) := by
  intro i j hij
  simp [matrixOfCoords, hij]

/-- Assemble an element of `r.grp R` from its root coordinates using `det = 1` and `adjugate`. -/
def grpOfCoords {R : Type*} [CommRing R] (x : Index r → R) : r.grp R :=
  let A := matrixOfCoords r x
  have ha : r.Fits A := fits_matrixOfCoords r x
  ⟨⟨A, A.adjugate,
    by rw [Matrix.mul_adjugate, ha.det, one_smul],
    by rw [Matrix.adjugate_mul, ha.det, one_smul]⟩, ha⟩

@[simp] theorem grpOfCoords_apply_of_lt {R : Type*} [CommRing R]
    (x : Index r → R) {i j : Fin n} (hij : r.lt i j) :
    (grpOfCoords r x).val i j = x ⟨(i, j), hij⟩ := by
  change matrixOfCoords r x i j = _
  simp [matrixOfCoords, hij]

/-- Extract root coordinates from an element of `r.grp R`. -/
def coordsOfGrp {R : Type*} [CommRing R] (u : r.grp R) (ij : Index r) : R :=
  u.val ij.1.1 ij.1.2

/-- Coordinate bijection between `r.grp R` and `Index r → R`. -/
def equivCoords (R : Type*) [CommRing R] : r.grp R ≃ (Index r → R) where
  toFun := coordsOfGrp r
  invFun := grpOfCoords r
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    exact (fits_matrixOfCoords r (coordsOfGrp r u)).ext_mat u.property fun i j hij => by
      simp [matrixOfCoords, hij, coordsOfGrp]
  right_inv x := by
    funext ⟨⟨i, j⟩, hij⟩
    simp [coordsOfGrp, hij]

/-- The root-entry chart is a homeomorphism over any topological ring. -/
def homeomorphCoordsRing (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    r.grp R ≃ₜ (Index r → R) where
  toEquiv := equivCoords r R
  continuous_toFun := by
    refine continuous_pi fun ij => ?_
    have hval : Continuous (fun u : r.grp R => (u.val.val : Matrix (Fin n) (Fin n) R)) :=
      (Units.continuous_val : Continuous fun g : Gn n R => g.val).comp continuous_subtype_val
    exact (continuous_apply ij.1.2).comp ((continuous_apply ij.1.1).comp hval)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    have hmat : Continuous (fun x : Index r → R => matrixOfCoords r x) := by
      refine continuous_matrix fun i j => ?_
      classical
      by_cases hij : r.lt i j
      · have heq : (fun x : Index r → R => matrixOfCoords r x i j) =
            fun x => x (⟨(i, j), hij⟩ : Index r) := by
          funext x
          simp [matrixOfCoords, hij]
        rw [heq]
        exact continuous_apply (⟨(i, j), hij⟩ : Index r)
      · have heq : (fun x : Index r → R => matrixOfCoords r x i j) =
            fun _ => (1 : Matrix (Fin n) (Fin n) R) i j := by
          funext x
          simp [matrixOfCoords, hij]
        rw [heq]
        exact continuous_const
    apply Units.continuous_iff.mpr
    constructor
    · exact hmat
    · exact hmat.matrix_adjugate


section Measure

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [MeasurableSpace (r.grp R)] [BorelSpace (r.grp R)] (μ : Measure R) [SigmaFinite μ]

/-- The pushforward of the raw root-entry product measure. -/
def coordinateMeasure : Measure (r.grp R) :=
  Measure.map (homeomorphCoordsRing r R).symm (Measure.pi fun _ : Index r => μ)

/-- The root-entry product measure is left invariant on the pattern group. -/
theorem coordinateMeasure_isMulLeftInvariant [IsAddLeftInvariant μ] :
    (coordinateMeasure r μ).IsMulLeftInvariant := by
  classical
  refine ⟨fun v => ?_⟩
  let e := homeomorphCoordsRing r R
  let πμ : Measure (Index r → R) := Measure.pi fun _ : Index r => μ
  let δ (ij : Index r) (x : Index r → R) : R :=
    v.val ij.1.1 ij.1.2 +
      ∑ k ∈ (r.between ij.1.1 ij.1.2).attach,
        v.val ij.1.1 k.1 * x ⟨(k.1, ij.1.2), ((r.mem_between ij.1.1 ij.1.2 k.1).mp k.2).2⟩
  have hδ_meas : ∀ ij : Index r, Measurable (δ ij) := by
    intro ij
    refine measurable_const.add ?_
    refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
    exact (continuous_apply _).measurable
  have hδ_strict : ∀ (ij : Index r) (x y : Index r → R),
      (∀ kl : Index r, r.rank ij.1.1 < r.rank kl.1.1 → x kl = y kl) → δ ij x = δ ij y := by
    intro ij x y hxy
    dsimp [δ]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := (r.mem_between ij.1.1 ij.1.2 k.1).mp k.2
    rw [hxy ⟨(k.1, ij.1.2), hk.2⟩ (r.rank_lt hk.1)]
  have hmp_L := measurePreserving_triangular_shear μ (fun ij : Index r => r.rank ij.1.1)
    δ hδ_meas hδ_strict
  have hcomp : ((v * ·) ∘ e.symm) = (e.symm ∘ fun x : Index r → R => fun ij => x ij + δ ij x) := by
    funext x
    dsimp only [Function.comp_apply]
    apply e.injective
    rw [e.apply_symm_apply]
    funext ⟨⟨i, j⟩, hij⟩
    change (v.val.val * (e.symm x).val.val) i j = x ⟨(i, j), hij⟩ + δ ⟨(i, j), hij⟩ x
    rw [v.property.mul_apply_of_lt (e.symm x).property hij]
    have hxij : (e.symm x).val i j = x ⟨(i, j), hij⟩ :=
      congrFun (e.apply_symm_apply x) ⟨(i, j), hij⟩
    rw [hxij]
    dsimp [δ]
    rw [← Finset.sum_attach (r.between i j)]
    have hsum : (∑ k ∈ (r.between i j).attach, v.val i k.1 * (e.symm x).val k.1 j) =
        ∑ k ∈ (r.between i j).attach,
          v.val i k.1 * x ⟨(k.1, j), ((r.mem_between i j k.1).mp k.2).2⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hxk : (e.symm x).val k.1 j = x ⟨(k.1, j), ((r.mem_between i j k.1).mp k.2).2⟩ :=
        congrFun (e.apply_symm_apply x) ⟨(k.1, j), ((r.mem_between i j k.1).mp k.2).2⟩
      rw [hxk]
    rw [hsum]
    abel
  change Measure.map (v * ·) (Measure.map e.symm πμ) = Measure.map e.symm πμ
  have hm : Measurable (fun x : r.grp R => v * x) := (continuous_const.mul continuous_id).measurable
  rw [Measure.map_map hm e.symm.continuous.measurable, hcomp,
    ← Measure.map_map e.symm.continuous.measurable hmp_L.measurable, hmp_L.map_eq]

/-- The root-entry product measure is right invariant on the pattern group. -/
theorem coordinateMeasure_isMulRightInvariant [IsAddLeftInvariant μ] :
    (coordinateMeasure r μ).IsMulRightInvariant := by
  classical
  refine ⟨fun v => ?_⟩
  let e := homeomorphCoordsRing r R
  let πμ : Measure (Index r → R) := Measure.pi fun _ : Index r => μ
  let δ (ij : Index r) (x : Index r → R) : R :=
    v.val ij.1.1 ij.1.2 +
      ∑ k ∈ (r.between ij.1.1 ij.1.2).attach,
        x ⟨(ij.1.1, k.1), ((r.mem_between ij.1.1 ij.1.2 k.1).mp k.2).1⟩ * v.val k.1 ij.1.2
  have hδ_meas : ∀ ij : Index r, Measurable (δ ij) := by
    intro ij
    refine measurable_const.add ?_
    refine Finset.measurable_sum _ fun k _ => ?_
    exact ((continuous_apply _).measurable).mul measurable_const
  have hrank_le : ∀ i : Fin n, r.rank i ≤ n := by
    intro i
    dsimp [Pattern.rank]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
  have hδ_strict : ∀ (ij : Index r) (x y : Index r → R),
      (∀ kl : Index r, n - r.rank ij.1.2 < n - r.rank kl.1.2 → x kl = y kl) → δ ij x = δ ij y := by
    intro ij x y hxy
    dsimp [δ]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := (r.mem_between ij.1.1 ij.1.2 k.1).mp k.2
    have hlt : r.rank k.1 < r.rank ij.1.2 := r.rank_lt hk.2
    have hle : r.rank ij.1.2 ≤ n := hrank_le ij.1.2
    have hle_k : r.rank k.1 ≤ n := hrank_le k.1
    have hsub_lt : n - r.rank ij.1.2 < n - r.rank k.1 := by omega
    exact congrArg (· * v.val k.1 ij.1.2) (hxy ⟨(ij.1.1, k.1), hk.1⟩ hsub_lt)
  have hmp_R := measurePreserving_triangular_shear μ (fun ij : Index r => n - r.rank ij.1.2)
    δ hδ_meas hδ_strict
  have hcomp : ((· * v) ∘ e.symm) = (e.symm ∘ fun x : Index r → R => fun ij => x ij + δ ij x) := by
    funext x
    dsimp only [Function.comp_apply]
    apply e.injective
    rw [e.apply_symm_apply]
    funext ⟨⟨i, j⟩, hij⟩
    change ((e.symm x).val.val * v.val.val) i j = x ⟨(i, j), hij⟩ + δ ⟨(i, j), hij⟩ x
    rw [(e.symm x).property.mul_apply_of_lt v.property hij]
    have hxij : (e.symm x).val i j = x ⟨(i, j), hij⟩ :=
      congrFun (e.apply_symm_apply x) ⟨(i, j), hij⟩
    rw [hxij]
    dsimp [δ]
    rw [← Finset.sum_attach (r.between i j)]
    have hsum : (∑ k ∈ (r.between i j).attach, (e.symm x).val i k.1 * v.val k.1 j) =
        ∑ k ∈ (r.between i j).attach,
          x ⟨(i, k.1), ((r.mem_between i j k.1).mp k.2).1⟩ * v.val k.1 j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hxk : (e.symm x).val i k.1 = x ⟨(i, k.1), ((r.mem_between i j k.1).mp k.2).1⟩ :=
        congrFun (e.apply_symm_apply x) ⟨(i, k.1), ((r.mem_between i j k.1).mp k.2).1⟩
      rw [hxk]
    rw [hsum]
    abel
  change Measure.map (· * v) (Measure.map e.symm πμ) = Measure.map e.symm πμ
  have hm : Measurable (fun x : r.grp R => x * v) := (continuous_id.mul continuous_const).measurable
  rw [Measure.map_map hm e.symm.continuous.measurable, hcomp,
    ← Measure.map_map e.symm.continuous.measurable hmp_R.measurable, hmp_R.map_eq]

/-- Additive Haar in the root-entry chart gives Haar on the unipotent group. -/
theorem coordinateMeasure_isHaar [T2Space R] [IsAddHaarMeasure μ] :
    (coordinateMeasure r μ).IsHaarMeasure := by
  classical
  let e := homeomorphCoordsRing r R
  let πμ : Measure (Index r → R) := Measure.pi fun _ : Index r => μ
  have hfin : IsFiniteMeasureOnCompacts (coordinateMeasure r μ) :=
    ⟨fun C hC => by
      dsimp [coordinateMeasure]
      rw [Measure.map_apply e.symm.continuous.measurable hC.isClosed.measurableSet]
      exact (e.symm.isCompact_preimage.mpr hC).measure_lt_top⟩
  have hopen : (coordinateMeasure r μ).IsOpenPosMeasure :=
    ⟨fun U hU hn => by
      dsimp [coordinateMeasure]
      rw [Measure.map_apply e.symm.continuous.measurable hU.measurableSet]
      exact (hU.preimage e.symm.continuous).measure_ne_zero πμ (hn.preimage e.symm.surjective)⟩
  exact { toIsFiniteMeasureOnCompacts := hfin,
          toIsOpenPosMeasure := hopen,
          toIsMulLeftInvariant := coordinateMeasure_isMulLeftInvariant r μ }

end Measure

end PatternUnipotent

end TruthMines.Core.NumberTheory.Automorphic
