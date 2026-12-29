-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticLead
public import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI

/-! # Relative permutation and quadratic L-functions

The actual permutation L-function of an intermediate-field inclusion is its
trivial Hecke series. In index two, induction decomposes through the nontrivial
quadratic character, and the corresponding L-series factors. These are the
already verified identities shared by the Dedekind zeta multiplicity and
nonnormal quartic divisibility proofs. -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT NumberField
open scoped Classical

namespace TruthMines.Core.NumberTheory.Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

section Quadratic

private def sign (h : (GKrel K L).index = 2) : GalChar K where
  toFun g := if g ∈ GKrel K L then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    rw [Subgroup.mul_mem_iff_of_index_two h]
    by_cases hx : x ∈ GKrel K L <;> by_cases hy : y ∈ GKrel K L <;> simp [hx, hy]
  isOpen_ker := by
    convert isOpen_GKrel (K := K) (L := L) using 1
    ext x
    change (if x ∈ GKrel K L then (1 : qbar) else -1) = 1 ↔ x ∈ GKrel K L
    split <;> simp_all
    norm_num

omit [NumberField K] in
private theorem sign_ne (h : (GKrel K L).index = 2) : sign h ≠ 1 := by
  obtain ⟨x, hx, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp h
  intro he
  have ht := DFunLike.congr_fun he x
  change (if x ∈ GKrel K L then (1 : qbar) else -1) = 1 at ht
  norm_num [hx] at ht

omit [NumberField K] in
private theorem sign_trivial (e : K ≤ L) (h : (GKrel K L).index = 2) :
    (sign h).baseChange e = 1 := by
  apply CFT.Char.ext
  intro g
  change (if inclusion_GK e g ∈ GKrel K L then (1 : qbar) else -1) = 1
  exact ite_eq_left g.property

end Quadratic

/-- Induction of the trivial character through an index-two relative Galois subgroup
decomposes into the base trivial character and a nontrivial quadratic character. -/
theorem character_ind_one_of_index_two (e : K ≤ L) (h : (GKrel K L).index = 2) :
    ∃ η : GalChar K, η ≠ 1 ∧
      ((1 : GalChar L).toArtin.ind e).character =
        (η.toArtin.prod (1 : GalChar K).toArtin).character := by
  let χ : Bool → GalChar K := fun b => if b then sign h else 1
  have hχ : ∀ b, (χ b).baseChange e = 1 := by
    rintro (_|_)
    · rfl
    · exact sign_trivial e h
  have hi : Function.Injective χ := by
    rintro (_|_) (_|_) <;> simp [χ, sign_ne h, Ne.symm (sign_ne h)]
  have he := character_ind_sum e χ 1 hχ hi (by rw [← index_GKrel e, h]; rfl)
  refine ⟨sign h, sign_ne h, ?_⟩
  simpa [χ, Fintype.sum_bool, add_comm] using he

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

/-- Exact complex L-function of the rational permutation representation. -/
theorem complexL_perm (e : K ≤ L) :
    (perm qbar (isOpen_GKrel (K := K) (L := L))).complexL ∅ = (1 : Hecke L).L ∅ := by
  have h : (perm qbar (isOpen_GKrel (K := K) (L := L))).character =
      ((1 : GalChar L).toArtin.ind e).character := by
    rw [← character_triv_ind e]
    apply character_ind_congr
    rw [character_triv, Char.toArtin_character]
    rfl
  rw [Euler.complex_congr _ _ ∅ h,Euler.complex_ind,show overPlaces (inc e) ∅ = ∅ by ext; simp,
    Euler.complex_char _ Match.one]

/-- An actual quadratic relative zeta Euler product is the product of
the base trivial Hecke series and its nontrivial quadratic companion. -/
theorem quadratic_L_factor (e : K ≤ L) (h : (GKrel K L).index = 2) :
    ∃ ψ : Hecke K, ψ≠1 ∧ ∀ s : ℂ, 1<s.re →
      (1 : Hecke L).L ∅ s=(1 : Hecke K).L ∅ s*ψ.L ∅ s := by
  obtain ⟨η, hη, he⟩ := character_ind_one_of_index_two e h
  refine ⟨η.hecke,fun hn=>hη (GalChar.injective_hecke (hn.trans GalChar.hecke_one.symm)),?_⟩
  intro s hs
  have hm := isMultiplicative_complexL (K := K) ∅ hs
  have hh := (hm.congr he).trans (hm.prod η.toArtin (1 : GalChar K).toArtin)
  rw [Euler.complex_ind,show overPlaces (inc e) ∅ = ∅ by ext; simp,
    Euler.complex_char _ Match.one] at hh
  change (1 : Hecke L).L ∅ s =
    η.toArtin.complexL ∅ s * (1 : GalChar K).toArtin.complexL ∅ s at hh
  rwa [Euler.complex_char _ Match.one,Euler.complex_char _ η.match_hecke,mul_comm] at hh

end TruthMines.Core.NumberTheory.Artin
