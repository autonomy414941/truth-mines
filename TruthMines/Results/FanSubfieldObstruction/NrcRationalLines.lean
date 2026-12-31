module

public import TruthMines.Results.FanSubfieldObstruction.NrcSubfieldExclusion
public import TruthMines.Results.FanSubfieldObstruction.NrcHeightClassification

/-!
# Base-field chart lines for full normal 10-arc lifts over `GF(81)`

Every admissible height on the 10-point rational normal quartic over `GF(9)`
normalizes on its first six labels and cannot lie wholly in the 9-element
subfield. Over `GF(81)`, its first nonrational coordinate parameterizes a
unique reduced `GF(9)`-rational chart line. This reduces `FullNormalH4` and
`FullNormalHeightRigidity` strictly to admissible base-field chart lines.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

noncomputable def parameter (φ : F9 →+* GaloisField 3 4) (t : GaloisField 3 4) (c : F9 × F9) : GaloisField 3 4 :=
  φ c.1 + t * φ c.2

private theorem parameter_bijective (φ : F9 →+* GaloisField 3 4) (t : GaloisField 3 4) (ht : ∀ s, t ≠ φ s) :
    Function.Bijective (parameter φ t) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 3 4)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ he
    change φ a + t * φ b = φ c + t * φ d at he
    by_cases h : b = d
    · subst d
      exact Prod.ext (φ.injective (add_right_cancel he)) rfl
    · exfalso
      apply ht ((c - a) / (b - d))
      rw [map_div₀, map_sub, map_sub, eq_div_iff (sub_ne_zero.mpr (φ.injective.ne h))]
      linear_combination he
  · rw [Fintype.card_prod, F9.card_F9, ← Nat.card_eq_fintype_card,
      GaloisField.card _ _ (by decide)]
    decide

/-- Reduced row-echelon pair of base-field vectors in the five-dimensional
quotient height chart of the full rational normal 10-arc. -/
structure NormalChartLine where
  origin : Fin 10 → F9
  direction : Fin 10 → F9
  pivot : Fin 10
  frame : ∀ i : Fin 5, origin (frameIndex i) = 0 ∧ direction (frameIndex i) = 0
  unit : origin 5 = 1 ∧ direction 5 = 0
  pivot_gt : 5 < pivot.val
  pivot_entry : origin pivot = 0 ∧ direction pivot = 1
  before : ∀ i : Fin 10, i.val < pivot.val → direction i = 0

/-- Evaluate a base-field chart line at a parameter in an extension field. -/
def NormalChartLine.eval {L : Type*} [Field L] (line : NormalChartLine) (φ : F9 →+* L)
    (t : L) (u : Fin 10) : L :=
  φ (line.origin u) + t * φ (line.direction u)

/-- Five-point quartic interpolation residual of a base-field height vector. -/
def lineResidual (g : Fin 10 → F9) (d : Fin 252) (p : Fin 10) : F9 :=
  g p - ∑ i : Fin 5, weights d p i * g (label d i)

/-- Base-field admissibility predicate certifying nonvanishing of all 210
six-point minors along every nonrational point of the line. -/
def NormalChartLine.Admissible (line : NormalChartLine) : Prop :=
  ∀ (d : Fin 252) (p : Fin 10), p.succ ∉ (row d).val →
    lineResidual line.origin d p ≠ 0 ∨ lineResidual line.direction d p ≠ 0

private theorem line_slope_eq {L : Type*} [Field L] (line : NormalChartLine) (φ : F9 →+* L)
    (t : L) (d : Fin 252) (p : Fin 10) :
    detRow (normalLift φ (line.eval φ t)) p.succ (row d).val /
      detRow (normalLift φ (line.eval φ t)) 0 (row d).val =
      φ (lineResidual line.origin d p) + t * φ (lineResidual line.direction d p) := by
  rw [height_slope_eq]
  simp [NormalChartLine.eval, lineResidual, Fin.sum_univ_succ]
  ring

private theorem separate {L : Type*} [Field L] (φ : F9 →+* L) {t : L} (ht : ∀ s, t ≠ φ s)
    {a b : F9} (h : a ≠ 0 ∨ b ≠ 0) : φ a + t * φ b ≠ 0 := by
  by_cases hb : b = 0
  · simpa [hb] using (map_ne_zero φ).mpr (h.resolve_right (not_not.mpr hb))
  intro e
  apply ht (-a / b)
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr hb)]
  linear_combination e

private theorem reorder {L : Type*} [Field L] {f g : Fin 6 → Fin 11} (hf : Function.Injective f)
    (he : univ.image f = univ.image g) (v : Fin 11 → Fin 6 → L)
    (hg : (Matrix.of (fun i => v (g i))).det ≠ 0) :
    (Matrix.of (fun i => v (f i))).det ≠ 0 := by
  classical
  have hh (i) : ∃ j, g j = f i := by
    have hm : f i ∈ univ.image g := he ▸ mem_image_of_mem f (mem_univ i)
    simpa using hm
  choose σ hσ using hh
  have hi : Function.Injective σ :=
    fun i j eq => hf ((hσ i).symm.trans ((congrArg g eq).trans (hσ j)))
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi)
  have hm : Matrix.of (fun i => v (f i)) = (Matrix.of (fun i => v (g i))).submatrix e id := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun k => v k j) (hσ i).symm
  rw [hm, Matrix.det_permute]
  exact mul_ne_zero
    (by rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he' | he' <;> rw [he'] <;> simp) hg

private theorem labels_cover (a : Fin 11) (d : Fin 252) :
    univ.image (minorLabels a d) = insert a (row d).val := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    cases j using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ j =>
      refine mem_insert_of_mem ?_
      change (label d j).succ ∈ (row d).val
      rw [← ordered_label]
      exact (row d).val.orderEmbOfFin_mem _ _
  · intro hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
    have hr : x ∈ Set.range ((row d).val.orderEmbOfFin (row d).property.1) := by
      simpa [Finset.range_orderEmbOfFin] using h
    obtain ⟨j, rfl⟩ := hr
    exact mem_image.mpr ⟨j.succ, mem_univ _, (ordered_label d j).symm⟩

private theorem minorLabels_injective (d : Fin 252) (p : Fin 10)
    (hout : p.succ ∉ (row d).val) : Function.Injective (minorLabels p.succ d) := by
  intro x y hxy
  have hmem (j : Fin 5) : (label d j).succ ∈ (row d).val := by
    rw [← ordered_label]
    exact (row d).val.orderEmbOfFin_mem _ _
  cases x using Fin.cases with
  | zero =>
    cases y using Fin.cases with
    | zero => rfl
    | succ j =>
      exfalso
      simp only [minorLabels, Fin.cons_zero, Fin.cons_succ] at hxy
      exact hout (hxy ▸ hmem j)
  | succ i =>
    cases y using Fin.cases with
    | zero =>
      exfalso
      simp only [minorLabels, Fin.cons_zero, Fin.cons_succ] at hxy
      exact hout (hxy.symm ▸ hmem i)
    | succ j =>
      apply congrArg Fin.succ
      simp only [minorLabels, Fin.cons_succ] at hxy
      have hemb : (row d).val.orderEmbOfFin (row d).property.1 i =
          (row d).val.orderEmbOfFin (row d).property.1 j := by
        rw [ordered_label, ordered_label]
        exact hxy
      exact ((row d).val.orderEmbOfFin (row d).property.1).injective hemb

/-- For every nonrational parameter in any extension field, arc admissibility on a
chart line coincides with `NormalChartLine.Admissible`. -/
theorem NormalChartLine.arc_iff {L : Type*} [Field L] (line : NormalChartLine)
    (φ : F9 →+* L) (t : L) (ht : ∀ s : F9, t ≠ φ s) :
    IsArc (normalLift φ (line.eval φ t)) ↔ line.Admissible := by
  constructor
  · intro ha d p hout
    have hdet := ha (minorLabels p.succ d) (minorLabels_injective d p hout)
    rw [sampled_det] at hdet
    have hdiv : detRow (normalLift φ (line.eval φ t)) p.succ (row d).val /
        detRow (normalLift φ (line.eval φ t)) 0 (row d).val ≠ 0 :=
      div_ne_zero hdet (height_center_det_ne φ (line.eval φ t) d)
    rw [line_slope_eq] at hdiv
    by_contra! hboth
    rcases hboth with ⟨h0, h1⟩
    simp [h0, h1] at hdiv
  · intro hadm
    classical
    intro f hf
    let S := univ.image f
    have hc : S.card = 6 := by simp [S, card_image_of_injective _ hf]
    let a : Fin 11 := if 0 ∈ S then 0 else f 0
    have ha : a ∈ S := by by_cases h : 0 ∈ S <;> simp [a, h, S, mem_image]
    have hz : 0 ∉ S.erase a := by by_cases h : 0 ∈ S <;> simp [a, h]
    let R : GlynnRow := ⟨S.erase a, by simp [card_erase_of_mem ha, hc], hz⟩
    obtain ⟨d, hd⟩ := row.surjective R
    have he : S = univ.image (minorLabels a d) := by
      rw [labels_cover, hd]
      exact (insert_erase ha).symm
    apply reorder hf he _
    rw [sampled_det]
    cases h : a using Fin.cases with
    | zero => exact height_center_det_ne φ (line.eval φ t) d
    | succ p =>
      have hout : p.succ ∉ (row d).val := by
        rw [hd]
        exact h ▸ notMem_erase a S
      have hn := separate φ ht (hadm d p hout)
      rw [← line_slope_eq line φ t d p] at hn
      exact fun z => hn (by rw [z, zero_div])

/-- Every admissible `GF(81)` height belongs to the projective height class of a
reduced admissible `GF(9)`-rational chart line at a nonrational parameter. -/
theorem normal_chart_line_of_arc (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4)
    (ha : IsArc (normalLift φ h)) :
    ∃ (line : NormalChartLine) (t : GaloisField 3 4),
      (∀ s : F9, t ≠ φ s) ∧ line.Admissible ∧ SameHeightClass φ h (line.eval φ t) := by
  classical
  obtain ⟨g, hclass, hf, hu⟩ := normalLift_chart_normalize φ h ha
  have hg_arc : IsArc (normalLift φ g) :=
    (height_class_invariants φ hclass).1.mp ha
  have some_outside : ∃ i : Fin 10, ∀ s : F9, g i ≠ φ s := by
    by_contra! hall
    choose v hv using hall
    have hmap : g = fun u => φ (v u) := funext hv
    exact no_subfield_normalLift_arc φ v (hmap ▸ hg_arc)
  let U := univ.filter fun i : Fin 10 => ∀ s : F9, g i ≠ φ s
  have hU : U.Nonempty := by
    obtain ⟨i, hi⟩ := some_outside
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let r := U.min' hU
  let t := g r
  have ht : ∀ s : F9, t ≠ φ s := (mem_filter.mp (U.min'_mem hU)).2
  have before (i : Fin 10) (hi : i.val < r.val) : ∃ s : F9, g i = φ s := by
    by_contra! hn
    have hiU : i ∈ U := mem_filter.mpr ⟨mem_univ i, hn⟩
    exact (not_lt_of_ge (U.min'_le i hiU)) hi
  have hr : 5 < r.val := by
    by_contra! hn
    rcases lt_or_eq_of_le hn with hlt | heq
    · have hval : g (frameIndex ⟨r.val, hlt⟩) = 0 := hf ⟨r.val, hlt⟩
      have hfeq : frameIndex ⟨r.val, hlt⟩ = r := Fin.ext rfl
      rw [hfeq] at hval
      exact ht 0 (hval.trans (map_zero φ).symm)
    · have hval : g 5 = 1 := hu
      have hr5 : (5 : Fin 10) = r := Fin.ext heq.symm
      rw [hr5] at hval
      exact ht 1 (hval.trans (map_one φ).symm)
  let e := Equiv.ofBijective (parameter φ t) (parameter_bijective φ t ht)
  let v := fun i => e.symm (g i)
  have coordinates (i : Fin 10) : g i = parameter φ t (v i) := (e.apply_symm_apply _).symm
  have coordinates_of (i : Fin 10) (a b : F9) (hEq : g i = φ a + t * φ b) :
      v i = (a, b) := e.injective ((coordinates i).symm.trans hEq)
  have vframe (i : Fin 5) : v (frameIndex i) = (0, 0) :=
    coordinates_of _ _ _ (by simp [hf i])
  have vunit : v 5 = (1, 0) := coordinates_of _ _ _ (by simp [hu])
  have vpivot : v r = (0, 1) := coordinates_of _ _ _ (by simp [t])
  let line : NormalChartLine :=
    { origin := fun i => (v i).1
      direction := fun i => (v i).2
      pivot := r
      frame := fun i => by simp [vframe i]
      unit := by simp [vunit]
      pivot_gt := hr
      pivot_entry := by simp [vpivot]
      before := fun i hi => by
        obtain ⟨s, hs⟩ := before i hi
        exact congrArg Prod.snd (coordinates_of i s 0 (by simpa using hs)) }
  have he : g = line.eval φ t := funext coordinates
  rw [he] at hg_arc hclass
  exact ⟨line, t, ht, (line.arc_iff φ t ht).mp hg_arc, hclass⟩

/-- Equivalence of `FullNormalHeightRigidity.Statement` with parent rigidity along
every admissible base-field chart line. -/
theorem fullNormalHeightRigidity_iff_admissible_lines :
    FullNormalHeightRigidity.Statement ↔
      ∀ (line : NormalChartLine), line.Admissible →
        ∀ (φ : F9 →+* GaloisField 3 4) (t : GaloisField 3 4), (∀ s : F9, t ≠ φ s) →
          ((∃ y, InChowdhuryLeftKernel (normalLift φ (line.eval φ t)) 2 y ∧
            ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
              ReciprocalClass φ (line.eval φ t)) := by
  constructor
  · intro h line hadm φ t ht
    exact h φ (line.eval φ t) ((line.arc_iff φ t ht).mpr hadm)
  · intro h φ g ha
    obtain ⟨line, t, ht, hadm, hclass⟩ := normal_chart_line_of_arc φ g ha
    obtain ⟨_, hrec, _, hdef⟩ := height_class_invariants φ hclass
    have hswap : (∃ y, InChowdhuryLeftKernel (normalLift φ g) 2 y ∧ ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
        (∃ y, InChowdhuryLeftKernel (normalLift φ (line.eval φ t)) 2 y ∧
          ∃ C, C.card = 5 ∧ y C ≠ 0) := by
      simpa only [and_comm] using hdef
    exact hswap.trans ((h line hadm φ t ht).trans hrec.symm)

end TruthMines.FanSubfieldObstruction.NrcSecant
