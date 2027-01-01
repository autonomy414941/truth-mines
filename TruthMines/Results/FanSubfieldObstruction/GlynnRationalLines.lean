module

public import TruthMines.Results.FanSubfieldObstruction.GlynnPencilCertificate

/-!
# Rational lines in the normalized height chart

The sixth height is one. The first height outside the subfield is the
parameter of its line. It occurs among the next three affine labels because
the nine affine heights cannot all be rational. This gives exactly the two
reduced rows used by the finite line enumeration.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev K := GaloisField 3 4

private noncomputable def parameter (φ : F9 →+* K) (t : K) (c : F9 × F9) := φ c.1 + t * φ c.2

private theorem parameter_bijective (φ : F9 →+* K) (t : K) (ht : ∀ s, t ≠ φ s) :
    Function.Bijective (parameter φ t) := by
  classical
  let _ := Fintype.ofFinite K
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    change φ a + t * φ b = φ c + t * φ d at he
    by_cases h : b = d
    · subst d
      exact Prod.ext (φ.injective (add_right_cancel he)) rfl
    · exfalso
      apply ht ((c-a)/(b-d))
      rw [map_div₀, map_sub, map_sub, eq_div_iff (sub_ne_zero.mpr (φ.injective.ne h))]
      linear_combination he
  · rw [Fintype.card_prod, F9.card_F9, ← Nat.card_eq_fintype_card, GaloisField.card _ _ (by decide)]
    decide

/-- The pair of rows in reduced echelon form in the quotient height chart.
The pivot label belongs to the nine affine points of the Glynn configuration. -/
structure GlynnChartLine where
  origin : Fin 10 → F9
  direction : Fin 10 → F9
  pivot : Fin 9
  frame : ∀ j, origin (glynnFrameLabel j) = 0 ∧ direction (glynnFrameLabel j) = 0
  unit : origin 5 = 1 ∧ direction 5 = 0
  pivot_gt : 5 < pivot.val
  pivot_entry : origin pivot.castSucc = 0 ∧ direction pivot.castSucc = 1
  before : ∀ i : Fin 10, i.val < pivot.val → direction i = 0

/-- Evaluate a chart line in an extension field. -/
def GlynnChartLine.eval {L : Type*} [Field L] (line : GlynnChartLine) (φ : F9 →+* L)
    (t : L) (i : Fin 10) : L := φ (line.origin i) + t * φ (line.direction i)

/-- A line is admissible exactly when every six-set has a nonzero minor
coefficient. This predicate is entirely over the 9-element field. -/
def GlynnChartLine.Admissible (line : GlynnChartLine) : Prop :=
  ∀ f : Fin 6 → Fin 11, Function.Injective f →
    (Matrix.of (fun i => glynnLift (.id F9) line.origin (f i))).det ≠ 0 ∨
    (Matrix.of (fun i => glynnDirection line.direction (f i))).det ≠ 0

theorem GlynnChartLine.arc_iff {L : Type*} [Field L] (line : GlynnChartLine) (φ : F9 →+* L)
    (t : L) (ht : ∀ s, t ≠ φ s) :
    IsArc (glynnLift φ (line.eval φ t)) ↔ line.Admissible :=
  glynn_arc_on_line_iff φ _ _ t ht

/-- Every normalized arc lies on a reduced admissible line, with its first
nonrational affine height as parameter. -/
theorem glynn_chart_line_of_arc (φ : F9 →+* K) (g : Fin 10 → K)
    (hf : ∀ j, g (glynnFrameLabel j) = 0) (hu : g 5 = 1) (ha : IsArc (glynnLift φ g)) :
    ∃ (line : GlynnChartLine) (t : K), (∀ s, t ≠ φ s) ∧ line.Admissible ∧ g = line.eval φ t := by
  classical
  have some_outside : ∃ i : Fin 9, ∀ s, g i.castSucc ≠ φ s := by
    by_contra! h
    choose v hv using h
    exact glynn_affine_9_forbid_rational_ratios φ g 0 1 v (by simpa using hv) ha
  let U := univ.filter fun i : Fin 9 => ∀ s, g i.castSucc ≠ φ s
  have hU : U.Nonempty := by
    obtain ⟨i,hi⟩ := some_outside
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  let r := U.min' hU
  let t := g r.castSucc
  have ht : ∀ s, t ≠ φ s := (mem_filter.mp (U.min'_mem hU)).2
  have before (i : Fin 10) (hi : i.val < r.val) : ∃ s, g i = φ s := by
    by_contra! hn
    let j : Fin 9 := ⟨i.val, by have := r.isLt; omega⟩
    have hj : j ∈ U := mem_filter.mpr ⟨mem_univ _, hn⟩
    have hle : r ≤ j := U.min'_le j hj
    exact (not_lt_of_ge hle) hi
  have hr : 5 < r.val := by
    by_contra! hn
    rcases lt_or_eq_of_le hn with h | h
    · exact ht 0 ((hf ⟨r.val,h⟩).trans (map_zero φ).symm)
    · have he : r.castSucc = 5 := Fin.ext h
      exact ht 1 (by simpa [t,he] using hu)
  let e := Equiv.ofBijective (parameter φ t) (parameter_bijective φ t ht)
  let v := fun i => e.symm (g i)
  have coordinates (i : Fin 10) : g i = parameter φ t (v i) := (e.apply_symm_apply _).symm
  have coordinates_of (i : Fin 10) (a b : F9) (h : g i = φ a + t * φ b) :
      v i = (a,b) := e.injective ((coordinates i).symm.trans h)
  have vframe (j) : v (glynnFrameLabel j) = (0,0) := coordinates_of _ _ _ (by simp [hf])
  have vunit : v 5 = (1,0) := coordinates_of _ _ _ (by simp [hu])
  have vpivot : v r.castSucc = (0,1) := coordinates_of _ _ _ (by simp [t])
  let line : GlynnChartLine :=
    { origin := fun i => (v i).1
      direction := fun i => (v i).2
      pivot := r
      frame := fun j => by simp [vframe]
      unit := by simp [vunit]
      pivot_gt := hr
      pivot_entry := by simp [vpivot]
      before := fun i hi => by
        obtain ⟨s,hs⟩ := before i hi
        exact congrArg Prod.snd (coordinates_of i s 0 (by simpa using hs)) }
  have he : g = line.eval φ t := funext coordinates
  exact ⟨line,t,ht,(line.arc_iff φ t ht).mp (he ▸ ha),he⟩

/-- Full equivalence to the base-field line search. The only extension-field
variable on a fixed line is its nonrational parameter. -/
theorem glynnLiftExclusionStatement_iff_admissible_lines :
    GlynnLiftExclusionStatement ↔
      ∀ (line : GlynnChartLine), line.Admissible → ∀ (φ : F9 →+* K) (t : K),
        (∀ s, t ≠ φ s) → ¬ DeficientGlynnHeight φ (line.eval φ t) := by
  constructor
  · intro h line _ φ t _ hd
    obtain ⟨y,⟨C,hC,hn⟩,hy⟩ := hd.2
    exact hn (h φ _ hd.1 y hy C hC)
  · intro h
    apply glynnLiftExclusionStatement_iff_chart.mpr
    intro φ g hf hu hd
    obtain ⟨line,t,ht,ha,he⟩ := glynn_chart_line_of_arc φ g hf hu hd.1
    exact h line ha φ t ht (he ▸ hd)

end TruthMines.FanSubfieldObstruction
