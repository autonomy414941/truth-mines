module

public import TruthMines.Results.FanSubfieldObstruction.NrcRationalLines
public import TruthMines.Results.FanSubfieldObstruction.GlynnMonomialActions

/-!
# `PGL(2, 9)` monomial symmetries and line transport on rational normal quartic lifts

Projectivities of `PG(1, 9)` act by monomial matrices on the 10-point rational
normal quartic `base` in `PG(4, 9)`, pulling back to a monomial action on
10-point height vectors over every extension field `K` of `GF(9)`. Combining a
monomial symmetry with a nonsingular `2 × 2` base-field parameter change and
quartic coordinate shifts transports height rigidity between reduced
`NormalChartLine`s across every `PGL(2, 9)` orbit edge.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

/-- Parent height-rigidity predicate matching `FullNormalHeightRigidity.Statement`. -/
def NormalHeightRigid {K : Type*} [Field K] (φ : F9 →+* K) (h : Fin 10 → K) : Prop :=
  (∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧ ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
    ReciprocalClass φ h

/-- A monomial projectivity fixing the 10-point rational normal quartic `base` over `GF(9)`. -/
structure NrcMonomial where
  perm : Equiv.Perm (Fin 10)
  scale : Fin 10 → F9
  nonzero : ∀ i, scale i ≠ 0
  change : Matrix (Fin 5) (Fin 5) F9
  invertible : change.det ≠ 0
  preserves : ∀ i, scale i • change.mulVec (base (perm i)) = base i

/-- Pullback action of `NrcMonomial` on 10-point height vectors over an extension field. -/
def NrcMonomial.act {K : Type*} [Field K] (g : NrcMonomial) (φ : F9 →+* K)
    (h : Fin 10 → K) (i : Fin 10) : K :=
  φ (g.scale i) * h (g.perm i)

private def fixCenter (σ : Equiv.Perm (Fin 10)) : Equiv.Perm (Fin 11) where
  toFun := Fin.cons 0 (fun i => (σ i).succ)
  invFun := Fin.cons 0 (fun i => (σ.symm i).succ)
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

private theorem isArc_comp_equiv {K : Type*} [Field K] {m k : ℕ}
    (v : Fin m → Fin k → K) (σ : Equiv.Perm (Fin m)) :
    IsArc (v ∘ σ) ↔ IsArc v := by
  constructor
  · intro h f hf
    simpa [Function.comp_def] using h (σ.symm ∘ f) (σ.symm.injective.comp hf)
  · intro h f hf
    exact h (σ ∘ f) (σ.injective.comp hf)

private theorem liesOnNRC_comp_equiv_iff {K : Type*} [Field K] {m k : ℕ}
    (v : Fin m → Fin k → K) (σ : Equiv.Perm (Fin m)) :
    LiesOnNRC (v ∘ σ) ↔ LiesOnNRC v := by
  constructor
  · intro h
    simpa [Function.comp_def] using liesOnNRC_comp_equiv h σ.symm
  · intro h
    exact liesOnNRC_comp_equiv h σ

/-- Every monomial projectivity of the rational normal quartic preserves arc
admissibility, `LiesOnNRC`, degree-two Chowdhury deficiency, and (on arcs)
`ReciprocalClass` and `NormalHeightRigid` over every extension field. -/
theorem NrcMonomial.invariants {K : Type*} [Field K] (g : NrcMonomial)
    (φ : F9 →+* K) (h : Fin 10 → K) :
    (IsArc (normalLift φ (g.act φ h)) ↔ IsArc (normalLift φ h)) ∧
    (LiesOnNRC (normalLift φ (g.act φ h)) ↔ LiesOnNRC (normalLift φ h)) ∧
    (DegreeTwoDeficientArc (normalLift φ (g.act φ h)) ↔
      DegreeTwoDeficientArc (normalLift φ h)) := by
  let P : Matrix (Fin 6) (Fin 6) K := Matrix.of
    (Fin.cons (Pi.single 0 1) (fun i => Fin.cons 0 (fun j => φ (g.change i j))))
  let s : Fin 11 → K := Fin.cons 1 (fun i => φ (g.scale i))
  have hm : P.submatrix Fin.succ Fin.succ = g.change.map φ := rfl
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero, hm]
    simp [P]
    exact (RingHom.map_det φ g.change) ▸ (map_ne_zero φ).mpr g.invertible
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    cases i using Fin.cases <;> simp [s, g.nonzero]
  let v := normalLift φ h ∘ fixCenter g.perm
  have he : normalLift φ (g.act φ h) = fun i => s i • P.mulVec (v i) := by
    funext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases <;> simp [s, P, v, fixCenter, normalLift]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp [s, P, v, fixCenter, normalLift, NrcMonomial.act, mulVec, dotProduct,
          Pi.single_apply]
      | succ j =>
        have hh := congrArg φ (congrFun (g.preserves i) j)
        simpa [s, P, v, fixCenter, normalLift, mulVec, dotProduct, Fin.sum_univ_succ]
          using hh.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [he, isArc_transform_iff hP hs]
    exact isArc_comp_equiv (normalLift φ h) (fixCenter g.perm)
  · rw [he, liesOnNRC_transform_iff hP hs]
    exact liesOnNRC_comp_equiv_iff (normalLift φ h) (fixCenter g.perm)
  · rw [he]
    exact degreeTwoDeficientArc_monomial_iff (normalLift φ h) (fixCenter g.perm) P s hP hs

/-- On admissible lifts, `NrcMonomial.act` preserves `NormalHeightRigid`. -/
theorem NrcMonomial.rigid_iff {K : Type*} [Field K] (g : NrcMonomial)
    (φ : F9 →+* K) (h : Fin 10 → K) (ha : IsArc (normalLift φ h)) :
    NormalHeightRigid φ (g.act φ h) ↔ NormalHeightRigid φ h := by
  obtain ⟨harc, hnrc, hdef⟩ := g.invariants φ h
  have ha' : IsArc (normalLift φ (g.act φ h)) := harc.mpr ha
  have hrec : ReciprocalClass φ (g.act φ h) ↔ ReciprocalClass φ h :=
    (normalLift_nrc_iff_reciprocal φ (g.act φ h) ha').symm.trans
      (hnrc.trans (normalLift_nrc_iff_reciprocal φ h ha))
  have hker :
      (∃ y, InChowdhuryLeftKernel (normalLift φ (g.act φ h)) 2 y ∧
        ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
      (∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧
        ∃ C, C.card = 5 ∧ y C ≠ 0) := by
    constructor
    · intro hk
      obtain ⟨y, ⟨C, hC, hne⟩, hy⟩ :=
        (hdef.mp ⟨ha', by obtain ⟨y, hy, hc⟩ := hk; exact ⟨y, hc, hy⟩⟩).2
      exact ⟨y, hy, C, hC, hne⟩
    · intro hk
      obtain ⟨y, ⟨C, hC, hne⟩, hy⟩ :=
        (hdef.mpr ⟨ha, by obtain ⟨y, hy, hc⟩ := hk; exact ⟨y, hc, hy⟩⟩).2
      exact ⟨y, hy, C, hC, hne⟩
  unfold NormalHeightRigid
  exact ⟨fun h1 => hker.symm.trans (h1.trans hrec),
    fun h2 => hker.trans (h2.trans hrec.symm)⟩

def nrcPermTable : Fin 3 → Fin 10 → Fin 10 :=
  ![![1, 2, 0, 4, 5, 3, 7, 8, 6, 9],
    ![0, 4, 8, 5, 6, 1, 7, 2, 3, 9],
    ![9, 1, 2, 6, 5, 4, 3, 8, 7, 0]]

def nrcInvPermTable : Fin 3 → Fin 10 → Fin 10 :=
  ![![2, 0, 1, 5, 3, 4, 8, 6, 7, 9],
    ![0, 5, 7, 8, 1, 3, 4, 6, 2, 9],
    ![9, 1, 2, 6, 5, 4, 3, 8, 7, 0]]

def nrcScaleTable : Fin 3 → Fin 10 → Fin 9 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 2],
    ![1, 1, 1, 1, 2, 2, 1, 2, 2, 1]]

def nrcCoordTable : Fin 3 → Fin 5 → Fin 5 → Fin 9 :=
  ![![![1, 0, 0, 0, 0], ![2, 1, 0, 0, 0], ![1, 1, 1, 0, 0], ![2, 0, 0, 1, 0], ![1, 2, 0, 2, 1]],
    ![![1, 0, 0, 0, 0], ![0, 5, 0, 0, 0], ![0, 0, 3, 0, 0], ![0, 0, 0, 8, 0], ![0, 0, 0, 0, 2]],
    ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]]

def nrcInvCoordTable : Fin 3 → Fin 5 → Fin 5 → Fin 9 :=
  ![![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 2, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 1, 0, 1, 1]],
    ![![1, 0, 0, 0, 0], ![0, 4, 0, 0, 0], ![0, 0, 6, 0, 0], ![0, 0, 0, 7, 0], ![0, 0, 0, 0, 2]],
    ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]]

theorem nrc_undo_label : ∀ g i, nrcInvPermTable g (nrcPermTable g i) = i := by decide
theorem nrc_redo_label : ∀ g i, nrcPermTable g (nrcInvPermTable g i) = i := by decide

def nrcChangeOf (g : Fin 3) : Matrix (Fin 5) (Fin 5) F9 :=
  fun i j => fin9ToF9 (nrcCoordTable g i j)

def nrcUndoChange (g : Fin 3) : Matrix (Fin 5) (Fin 5) F9 :=
  fun i j => fin9ToF9 (nrcInvCoordTable g i j)

theorem nrc_undo_change : ∀ g, nrcUndoChange g * nrcChangeOf g = 1 := by
  intro g; funext i j; fin_cases g <;> fin_cases i <;> fin_cases j <;> decide

theorem nrc_nonzero_factors : ∀ g i, fin9ToF9 (nrcScaleTable g i) ≠ 0 := by
  intro g i; fin_cases g <;> fin_cases i <;> decide

theorem nrc_fixed_points : ∀ g i,
    fin9ToF9 (nrcScaleTable g i) •
      (nrcChangeOf g).mulVec (base (nrcPermTable g i)) = base i := by
  intro g i; funext j; fin_cases g <;> fin_cases i <;> fin_cases j <;> decide

/-- Translation (`x ↦ x + 1`), primitive dilation, and inversion (`x ↦ x⁻¹`)
generating the order-720 `PGL(2, 9)` action on the rational normal quartic. -/
def nrcMonomialGenerator (g : Fin 3) : NrcMonomial where
  perm := ⟨nrcPermTable g, nrcInvPermTable g, nrc_undo_label g, nrc_redo_label g⟩
  scale := fun i => fin9ToF9 (nrcScaleTable g i)
  nonzero := nrc_nonzero_factors g
  change := nrcChangeOf g
  invertible := Matrix.det_ne_zero_of_left_inverse (nrc_undo_change g)
  preserves := nrc_fixed_points g

/-- Base-field change of basis between two `NormalChartLine`s modulo the five
quartic coordinate functions after applying a monomial symmetry to the source. -/
structure NormalLineTransport (source target : NormalChartLine) where
  symmetry : NrcMonomial
  a : F9
  b : F9
  c : F9
  d : F9
  nonsingular : a * d - b * c ≠ 0
  originShift : Fin 5 → F9
  directionShift : Fin 5 → F9
  origin_eq : ∀ i, target.origin i =
    a * symmetry.act (.id F9) source.origin i +
      b * symmetry.act (.id F9) source.direction i +
      ∑ j, originShift j * base i j
  direction_eq : ∀ i, target.direction i =
    c * symmetry.act (.id F9) source.origin i +
      d * symmetry.act (.id F9) source.direction i +
      ∑ j, directionShift j * base i j

private theorem independent_param {K : Type*} [Field K] (φ : F9 →+* K)
    (t : K) (ht : ∀ s, t ≠ φ s) {x y : F9} (he : φ x + t * φ y = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · exact ⟨φ.injective (by simpa [hy] using he : φ x = φ 0), hy⟩
  · exfalso
    apply ht (-x / y)
    rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr hy)]
    linear_combination he

/-- Fractional-linear substitution along a `NormalLineTransport` maps every
nonrational parameter on `target` to the projective height class of `symmetry`
applied to `source` at an explicit nonrational parameter. -/
theorem NormalLineTransport.eval_class {K : Type*} [Field K]
    {source target : NormalChartLine} (e : NormalLineTransport source target)
    (φ : F9 →+* K) (t : K) (ht : ∀ s, t ≠ φ s) :
    ∃ u : K, (∀ s, u ≠ φ s) ∧
      SameHeightClass φ (target.eval φ t) (e.symmetry.act φ (source.eval φ u)) := by
  let A := φ e.a + t * φ e.c
  let B := φ e.b + t * φ e.d
  have hA : A ≠ 0 := by
    intro he
    obtain ⟨ha, hc⟩ := independent_param φ t ht he
    exact e.nonsingular (by simp [ha, hc])
  let u := B / A
  have hmul : A * u = B := by dsimp [u]; field_simp
  have hu (s : F9) (hs : u = φ s) : False := by
    rw [hs] at hmul
    have he : φ (e.b - e.a * s) + t * φ (e.d - e.c * s) = 0 := by
      simp only [map_sub, map_mul]
      dsimp [A, B] at hmul
      linear_combination -hmul
    obtain ⟨hb, hd⟩ := independent_param φ t ht he
    apply e.nonsingular
    rw [sub_eq_zero.mp hb, sub_eq_zero.mp hd]
    ring
  let l (j : Fin 5) := φ (e.originShift j) + t * φ (e.directionShift j)
  refine ⟨u, hu, A, hA, l, ?_⟩
  funext i
  simp only [NormalChartLine.eval, changeHeight, e.origin_eq, e.direction_eq,
    NrcMonomial.act, RingHom.id_apply, map_add, map_mul, map_sum]
  simp only [l, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  dsimp [A, B] at hmul
  dsimp [A]
  linear_combination -(φ (e.symmetry.scale i) * φ (source.direction (e.symmetry.perm i))) * hmul

/-- Parent height rigidity on `source` at all nonrational parameters transports
to parent height rigidity on an admissible `target` at all nonrational parameters. -/
theorem NormalLineTransport.pullback_rigidity {K : Type*} [Field K]
    {source target : NormalChartLine} (e : NormalLineTransport source target)
    (hadm : target.Admissible) (φ : F9 →+* K)
    (hsrc : ∀ u : K, (∀ s, u ≠ φ s) → NormalHeightRigid φ (source.eval φ u))
    (t : K) (ht : ∀ s, t ≠ φ s) :
    NormalHeightRigid φ (target.eval φ t) := by
  obtain ⟨u, hu, hclass⟩ := e.eval_class φ t ht
  obtain ⟨harc_c, hrec_c, _, hdef_c⟩ := height_class_invariants φ hclass
  have ht_arc : IsArc (normalLift φ (target.eval φ t)) :=
    (target.arc_iff φ t ht).mpr hadm
  have hact_arc : IsArc (normalLift φ (e.symmetry.act φ (source.eval φ u))) :=
    harc_c.mp ht_arc
  have hu_arc : IsArc (normalLift φ (source.eval φ u)) :=
    (e.symmetry.invariants φ (source.eval φ u)).1.mp hact_arc
  have hact_rig : NormalHeightRigid φ (e.symmetry.act φ (source.eval φ u)) :=
    (e.symmetry.rigid_iff φ (source.eval φ u) hu_arc).mpr (hsrc u hu)
  have hswap :
      (∃ y, InChowdhuryLeftKernel (normalLift φ (target.eval φ t)) 2 y ∧
        ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
      (∃ y, InChowdhuryLeftKernel (normalLift φ (e.symmetry.act φ (source.eval φ u))) 2 y ∧
        ∃ C, C.card = 5 ∧ y C ≠ 0) := by
    simpa only [and_comm] using hdef_c
  exact hswap.trans (hact_rig.trans hrec_c.symm)

end TruthMines.FanSubfieldObstruction.NrcSecant
