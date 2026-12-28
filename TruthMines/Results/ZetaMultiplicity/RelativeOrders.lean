module

public import TruthMines.Results.ZetaMultiplicity.Statement
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticLead
public import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
public import TruthMines.Core.NumberTheory.Arith.CFT.Field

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

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem ord_one (K : IntermediateField ℚ ℂ) [NumberField K] (s : ℂ) :
    (1 : GalChar K).toArtin.ordL ∅ s = zetaOrder K s := by
  rw [ordL, Euler.complex_char _ Match.one]
  rfl

theorem ord_ind (e : K ≤ L) (s : ℂ) :
    ((1 : GalChar L).toArtin.ind e).ordL ∅ s = zetaOrder L s := by
  rw [ordL_ind, show overPlaces (inc e) ∅ = ∅ by ext; simp, ord_one]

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

theorem order_perm (e : K ≤ L) (s : ℂ) :
    (perm qbar (isOpen_GKrel (K := K) (L := L))).ordL ∅ s = zetaOrder L s := by
  rw [ordL,complexL_perm e,zetaOrder]

private theorem char_nonneg (χ : GalChar K) {s : ℂ} (hs : s ≠ 1) :
    0 ≤ χ.toArtin.ordL ∅ s := by
  rw [← WithTop.coe_nonneg, ← ordL_eq, Euler.complex_char _ χ.match_hecke]
  exact (χ.hecke.L_analyticAt ∅ (fun _ => hs)).meromorphicOrderAt_nonneg

/-- An actual quadratic relative zeta Euler product is the product of
the base trivial Hecke series and its nontrivial quadratic companion. -/
theorem quadratic_L_factor (e : K ≤ L) (h : (GKrel K L).index = 2) :
    ∃ ψ : Hecke K, ψ≠1 ∧ ∀ s : ℂ, 1<s.re →
      (1 : Hecke L).L ∅ s=(1 : Hecke K).L ∅ s*ψ.L ∅ s := by
  let χ : Bool → GalChar K := fun b => if b then sign h else 1
  have hχ : ∀ b, (χ b).baseChange e = 1 := by
    rintro (_|_)
    · rfl
    · exact sign_trivial e h
  have hi : Function.Injective χ := by
    rintro (_|_) (_|_) <;> simp [χ, sign_ne h, Ne.symm (sign_ne h)]
  have he := character_ind_sum e χ 1 hχ hi (by rw [← index_GKrel e, h]; rfl)
  refine ⟨(sign h).hecke,fun hn=>sign_ne h (GalChar.injective_hecke (hn.trans GalChar.hecke_one.symm)),?_⟩
  intro s hs
  have hh := (isMultiplicative_complexL (K := K) ∅ hs).of_sum Finset.univ
    (fun b => (χ b).toArtin) (A := (1 : GalChar L).toArtin.ind e)
    (by simpa only [Char.toArtin_character] using he)
  rw [Euler.complex_ind,show overPlaces (inc e) ∅ = ∅ by ext; simp,
    Euler.complex_char _ Match.one,Fintype.prod_bool] at hh
  change (1 : Hecke L).L ∅ s =
    (sign h).toArtin.complexL ∅ s * (1 : GalChar K).toArtin.complexL ∅ s at hh
  rwa [Euler.complex_char _ Match.one,Euler.complex_char _ (sign h).match_hecke,mul_comm] at hh

theorem quadratic (e : K ≤ L) (h : (GKrel K L).index = 2) {s : ℂ} (hs : s ≠ 1) :
    zetaOrder K s ≤ zetaOrder L s := by
  let χ : Bool → GalChar K := fun b => if b then sign h else 1
  have hχ : ∀ b, (χ b).baseChange e = 1 := by
    rintro (_|_)
    · rfl
    · exact sign_trivial e h
  have hi : Function.Injective χ := by
    rintro (_|_) (_|_) <;> simp [χ, sign_ne h, Ne.symm (sign_ne h)]
  have he := character_ind_sum e χ 1 hχ hi (by rw [← index_GKrel e, h]; rfl)
  rw [← ord_ind e s, ← ord_one K]
  have ha := (isAdditive_ordL ∅ s).of_sum Finset.univ
    (fun b => (χ b).toArtin) (A := (1 : GalChar L).toArtin.ind e)
    (by simpa only [Char.toArtin_character] using he)
  rw [ha, Fintype.sum_bool]
  exact le_add_of_nonneg_left (char_nonneg _ hs)

end TruthMines.ZetaMultiplicity
