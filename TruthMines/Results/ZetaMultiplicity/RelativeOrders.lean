module

public import TruthMines.Results.ZetaMultiplicity.Statement
public import TruthMines.Core.NumberTheory.Arith.Artin.RelativeLFunctions

/-!
# Zeta orders of intermediate fields

The order of the trivial Hecke L-function is an additive invariant of
permutation characters. For a quadratic extension its increase is the
order of a single Hecke L-function.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem ord_one (K : IntermediateField ℚ ℂ) [NumberField K] (s : ℂ) :
    (1 : GalChar K).toArtin.ordL ∅ s = zetaOrder K s := by
  rw [ordL, Euler.complex_char _ Match.one]
  rfl

theorem ord_ind (e : K ≤ L) (s : ℂ) :
    ((1 : GalChar L).toArtin.ind e).ordL ∅ s = zetaOrder L s := by
  rw [ordL_ind, show overPlaces (inc e) ∅ = ∅ by ext; simp, ord_one]

theorem order_perm (e : K ≤ L) (s : ℂ) :
    (perm qbar (isOpen_GKrel (K := K) (L := L))).ordL ∅ s = zetaOrder L s := by
  rw [ordL,Artin.complexL_perm e,zetaOrder]

private theorem char_nonneg (χ : GalChar K) {s : ℂ} (hs : s ≠ 1) :
    0 ≤ χ.toArtin.ordL ∅ s := by
  rw [← WithTop.coe_nonneg, ← ordL_eq, Euler.complex_char _ χ.match_hecke]
  exact (χ.hecke.L_analyticAt ∅ (fun _ => hs)).meromorphicOrderAt_nonneg

theorem quadratic (e : K ≤ L) (h : (GKrel K L).index = 2) {s : ℂ} (hs : s ≠ 1) :
    zetaOrder K s ≤ zetaOrder L s := by
  obtain ⟨η, _, he⟩ := Artin.character_ind_one_of_index_two e h
  rw [← ord_ind e s, ← ord_one K]
  have hm := isAdditive_ordL (K := K) ∅ s
  have ha := (hm.congr he).trans (hm.prod η.toArtin (1 : GalChar K).toArtin)
  rw [ha]
  exact le_add_of_nonneg_left (char_nonneg _ hs)

end TruthMines.ZetaMultiplicity
