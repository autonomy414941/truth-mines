import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import TruthMines.OddNearMdsPglCodes.Defs
import TruthMines.OddNearMdsPglCodes.InducedAndLucas

/-!
# The Canonical `[10, 6]` Near-MDS `PGL(2, 9)`-Invariant Code and Absence of `4`-Designs

This module constructs the concrete `9`-element field `FieldNine = 𝔽_3[i]/(i^2 + 1)`, proves that
every `9`-element finite field `F` is ring-isomorphic to `FieldNine`, and establishes all coding-
theoretic, invariance, and `4`-design properties of `canonicalCodeNine F` and its dual
`dualCode (canonicalCodeNine F)`:

1. `finrank_canonicalCodeNine` and `dualCode_canonicalCodeNine`: `canonicalCodeNine F` has
   dimension `6` and its dual equals `dualSpanNine F = span {m_0, m_1, m_3, m_4}` of dimension `4`.
2. `isPglInvariant_canonicalCodeNine` and `isPglInvariant_dualSpanNine`: both codes are invariant
   under the canonical degree-`4`, determinant-weight-`2` monomial `PGL(2, F)`-action.
3. `hasMinDist_dualSpanNine`, `weightShell_dualSpanNine_seven_empty`, and
   `hasMinDist_canonicalCodeNine`: `canonicalCodeNine F` is `[10, 6, 4]` and its dual is `[10, 4, 6]`
   (with empty weight-`7` shell), so `IsNearMds (canonicalCodeNine F)`.
4. `canonicalCodeNine_no_nontrivial_fourDesign` and `dualCode_canonicalCodeNine_no_nontrivial_fourDesign`:
   for every weight `wt : ℕ`, neither `weightShell (canonicalCodeNine F) wt` nor
   `weightShell (dualCode (canonicalCodeNine F)) wt` is a nontrivial `4`-design.
-/

set_option autoImplicit false

namespace OddNearMdsPglCodes

open scoped BigOperators

section FieldNineModel

/-- Concrete `9`-element field `𝔽_3[i] / (i^2 + 1)`, represented as pairs `(re, im) : ZMod 3 × ZMod 3`. -/
@[ext]
structure FieldNine where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

/-- The imaginary unit `i` in `FieldNine`, satisfying `imagUnit ^ 2 = -1`. -/
def imagUnit : FieldNine := ⟨0, 1⟩

instance : Zero FieldNine := ⟨⟨0, 0⟩⟩
instance : One FieldNine := ⟨⟨1, 0⟩⟩
instance : Add FieldNine := ⟨fun left right => ⟨left.re + right.re, left.im + right.im⟩⟩
instance : Neg FieldNine := ⟨fun val => ⟨-val.re, -val.im⟩⟩
instance : Sub FieldNine := ⟨fun left right => ⟨left.re - right.re, left.im - right.im⟩⟩
instance : Mul FieldNine :=
  ⟨fun left right => ⟨left.re * right.re - left.im * right.im, left.re * right.im + left.im * right.re⟩⟩

/-- Multiplicative inverse on `FieldNine`: since `norm = re^2 + im^2 ∈ {0, 1, 2}` in `ZMod 3`
satisfies `norm * norm = 1` whenever `norm ≠ 0`, `inv (re, im) = (re * norm, -(im * norm))`. -/
instance : Inv FieldNine :=
  ⟨fun val =>
    let norm := val.re * val.re + val.im * val.im
    ⟨val.re * norm, -(val.im * norm)⟩⟩

/-- Natural-number scalar multiplication on `FieldNine`. -/
instance : SMul ℕ FieldNine := ⟨fun coeff val => ⟨coeff • val.re, coeff • val.im⟩⟩

/-- Integer scalar multiplication on `FieldNine`. -/
instance : SMul ℤ FieldNine := ⟨fun coeff val => ⟨coeff • val.re, coeff • val.im⟩⟩

private lemma zmodThree_sq_add_sq_mul_self (a b : ZMod 3) (hne : a ≠ 0 ∨ b ≠ 0) :
    (a * a + b * b) * (a * a + b * b) = 1 := by
  revert a b hne
  decide

instance : CommRing FieldNine where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by
    ext
    · change (n + 1) • a.re = n • a.re + a.re
      rw [succ_nsmul]
    · change (n + 1) • a.im = n • a.im + a.im
      rw [succ_nsmul]
  add_comm a b := by ext <;> exact add_comm _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    · change ((n.succ : ℤ) • a.re) = (n : ℤ) • a.re + a.re
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
    · change ((n.succ : ℤ) • a.im) = (n : ℤ) • a.im + a.im
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext
    · change (Int.negSucc n • a.re) = -(((n.succ : ℕ) : ℤ) • a.re)
      rw [negSucc_zsmul]
      rfl
    · change (Int.negSucc n • a.im) = -(((n.succ : ℕ) : ℤ) • a.im)
      rw [negSucc_zsmul]
      rfl
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  left_distrib a b c := by
    ext
    · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
      ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
      ring
  right_distrib a b c := by
    ext
    · change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
        (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im)
      ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
        (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)
      ring
  zero_mul a := by
    ext
    · change (0 : ZMod 3) * a.re - (0 : ZMod 3) * a.im = 0; ring
    · change (0 : ZMod 3) * a.im + (0 : ZMod 3) * a.re = 0; ring
  mul_zero a := by
    ext
    · change a.re * (0 : ZMod 3) - a.im * (0 : ZMod 3) = 0; ring
    · change a.re * (0 : ZMod 3) + a.im * (0 : ZMod 3) = 0; ring
  mul_assoc a b c := by
    ext
    · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
      ring
    · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
      ring
  one_mul a := by
    ext
    · change (1 : ZMod 3) * a.re - (0 : ZMod 3) * a.im = a.re; ring
    · change (1 : ZMod 3) * a.im + (0 : ZMod 3) * a.re = a.im; ring
  mul_one a := by
    ext
    · change a.re * (1 : ZMod 3) - a.im * (0 : ZMod 3) = a.re; ring
    · change a.re * (0 : ZMod 3) + a.im * (1 : ZMod 3) = a.im; ring
  mul_comm a b := by
    ext
    · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring
    · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring

instance : Field FieldNine where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := by
    have hne : a.re ≠ 0 ∨ a.im ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply ha
      ext
      · exact hboth.1
      · exact hboth.2
    have hnorm := zmodThree_sq_add_sq_mul_self a.re a.im hne
    ext
    · change a.re * (a.re * (a.re * a.re + a.im * a.im)) -
        a.im * -(a.im * (a.re * a.re + a.im * a.im)) = 1
      calc
        a.re * (a.re * (a.re * a.re + a.im * a.im)) -
            a.im * -(a.im * (a.re * a.re + a.im * a.im))
            = (a.re * a.re + a.im * a.im) * (a.re * a.re + a.im * a.im) := by ring
        _ = 1 := hnorm
    · change a.re * -(a.im * (a.re * a.re + a.im * a.im)) +
        a.im * (a.re * (a.re * a.re + a.im * a.im)) = 0
      ring
  inv_zero := by decide
  nnqsmul := _
  qsmul := _

/-- Equivalence between `FieldNine` and `ZMod 3 × ZMod 3`. -/
def fieldNineEquivProd : FieldNine ≃ ZMod 3 × ZMod 3 where
  toFun val := (val.re, val.im)
  invFun pair := ⟨pair.1, pair.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype FieldNine := Fintype.ofEquiv (ZMod 3 × ZMod 3) fieldNineEquivProd.symm

lemma card_fieldNine : Fintype.card FieldNine = 9 := by
  rw [Fintype.card_congr fieldNineEquivProd, Fintype.card_prod, ZMod.card]

lemma imagUnit_sq : imagUnit ^ 2 = -1 := by decide

/-- Polynomial evaluation for the explicit weight-`5` witness over `FieldNine`. -/
def fiveWitPolyNine (elem : FieldNine) : FieldNine :=
  1 + (1 + imagUnit) * elem + (1 - imagUnit) * elem ^ 2 +
    (1 - imagUnit) * elem ^ 3 - elem ^ 4 + (1 + imagUnit) * elem ^ 6

lemma fiveWitPolyNine_ne_zero_iff (elem : FieldNine) :
    fiveWitPolyNine elem ≠ 0 ↔ elem ∈ ({0, 1, imagUnit, 1 - imagUnit} : Finset FieldNine) := by
  revert elem
  decide

end FieldNineModel

section GeneralNineField

variable {F : Type*} [Field F] [Fintype F]

/-- The dual candidate space `span {m_0, m_1, m_3, m_4}` on `PG(1, F)`. -/
def dualSpanNine (F : Type*) [Field F] : Submodule F (ProjLine F → F) :=
  Submodule.span F
    ({monomEval 4 0, monomEval 4 1, monomEval 4 3, monomEval 4 4} : Set (ProjLine F → F))

lemma ringChar_eq_three_of_card_nine (hcard : Fintype.card F = 9) : ringChar F = 3 := by
  obtain ⟨height, hprime, hheightPos, hcardPow⟩ := ringChar_prime_and_card_pow (F := F)
  have hpow : ringChar F ^ height = 9 := by omega
  have hdvdNine : ringChar F ∣ 3 ^ 2 := by
    rw [show 3 ^ 2 = 9 by decide, ← hpow]
    exact dvd_pow_self _ (by omega)
  have hdvdThree : ringChar F ∣ 3 := hprime.dvd_of_dvd_pow hdvdNine
  have hle : ringChar F ≤ 3 := Nat.le_of_dvd (by decide) hdvdThree
  have hge : 2 ≤ ringChar F := hprime.two_le
  have hneTwo : ringChar F ≠ 2 := by
    intro htwo
    rw [htwo] at hdvdThree
    omega
  omega

lemma three_eq_zero_of_card_nine (hcard : Fintype.card F = 9) : (3 : F) = 0 := by
  have hch := ringChar_eq_three_of_card_nine hcard
  have hspec := ringChar.spec F 3
  rw [hch] at hspec
  exact hspec.mpr (dvd_refl 3)

lemma two_eq_neg_one_of_card_nine (hcard : Fintype.card F = 9) : (2 : F) = -1 := by
  have hthree := three_eq_zero_of_card_nine hcard
  linear_combination hthree

lemma charP_three_of_card_nine (hcard : Fintype.card F = 9) : CharP F 3 := by
  have hch := ringChar_eq_three_of_card_nine hcard
  rw [← hch]
  exact ringChar.charP F

lemma one_ne_neg_one_of_card_nine (hcard : Fintype.card F = 9) : (1 : F) ≠ -1 := by
  intro heq
  have htwo : (2 : F) = 0 := by linear_combination heq
  have hthree := three_eq_zero_of_card_nine hcard
  have hone : (1 : F) = 0 := by linear_combination hthree - htwo
  exact one_ne_zero hone

lemma exists_imag_of_card_nine (hcard : Fintype.card F = 9) : ∃ imag : F, imag ^ 2 = -1 := by
  classical
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf gen = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  refine ⟨((gen ^ 2 : Fˣ) : F), ?_⟩
  have hpowFour : ((gen ^ 2 : Fˣ) : F) ^ 4 = 1 := by
    have hu : (gen ^ 2) ^ 4 = (1 : Fˣ) := by
      rw [← pow_mul, show 2 * 4 = 8 by decide, ← hord, pow_orderOf_eq_one]
    have hval := congr_arg Units.val hu
    simpa [Units.val_pow_eq_pow_val] using hval
  have hsqNeOne : ((gen ^ 2 : Fˣ) : F) ^ 2 ≠ 1 := by
    intro heq
    have hu : gen ^ 4 = (1 : Fˣ) := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val, ← pow_mul] using heq
    have hdvd : orderOf gen ∣ 4 := orderOf_dvd_of_pow_eq_one hu
    rw [hord] at hdvd
    omega
  have hfac : (((gen ^ 2 : Fˣ) : F) ^ 2 - 1) * (((gen ^ 2 : Fˣ) : F) ^ 2 + 1) = 0 := by
    linear_combination hpowFour
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exfalso
    exact hsqNeOne (sub_eq_zero.mp hsub)
  · linear_combination hadd

/-- Explicit ring isomorphism `FieldNine ≃+* F` for any `9`-element field `F`. -/
noncomputable def fieldNineRingEquiv (hcard : Fintype.card F = 9) : FieldNine ≃+* F := by
  haveI : CharP F 3 := charP_three_of_card_nine hcard
  let imag : F := Classical.choose (exists_imag_of_card_nine hcard)
  have himag : imag ^ 2 = -1 := Classical.choose_spec (exists_imag_of_card_nine hcard)
  let castThree : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  let hom : FieldNine →+* F :=
    { toFun := fun val => castThree val.re + castThree val.im * imag
      map_one' := by
        change castThree 1 + castThree 0 * imag = 1
        simp
      map_mul' := fun left right => by
        change castThree (left.re * right.re - left.im * right.im) +
            castThree (left.re * right.im + left.im * right.re) * imag =
          (castThree left.re + castThree left.im * imag) *
            (castThree right.re + castThree right.im * imag)
        rw [map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
        linear_combination -(castThree left.im * castThree right.im) * himag
      map_zero' := by
        change castThree 0 + castThree 0 * imag = 0
        simp
      map_add' := fun left right => by
        change castThree (left.re + right.re) + castThree (left.im + right.im) * imag =
          (castThree left.re + castThree left.im * imag) +
            (castThree right.re + castThree right.im * imag)
        rw [map_add, map_add]
        ring }
  have hbij : Function.Bijective hom := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hom.injective, by rw [card_fieldNine, hcard]⟩
  exact RingEquiv.ofBijective hom hbij

omit [Field F] in
lemma card_projLine_nine (hcard : Fintype.card F = 9) : Fintype.card (ProjLine F) = 10 := by
  simp [ProjLine, hcard]

lemma pow_eight_eq_one_of_ne_zero (hcard : Fintype.card F = 9) {elem : F} (hne : elem ≠ 0) :
    elem ^ 8 = 1 := by
  classical
  let unit : Fˣ := Units.mk0 elem hne
  have hpow : unit ^ 8 = 1 := by
    have hcu : Fintype.card Fˣ = 8 := by rw [Fintype.card_units, hcard]
    simpa [hcu] using pow_card_eq_one (x := unit)
  simpa [unit] using congr_arg Units.val hpow

lemma pow_nine_eq_self (hcard : Fintype.card F = 9) (elem : F) : elem ^ 9 = elem := by
  by_cases hz : elem = 0
  · subst hz; simp
  · rw [show (9 : ℕ) = 8 + 1 by decide, pow_add, pow_one,
      pow_eight_eq_one_of_ne_zero hcard hz, one_mul]

lemma add_pow_three_of_card_nine (hcard : Fintype.card F = 9) (left right : F) :
    (left + right) ^ 3 = left ^ 3 + right ^ 3 := by
  have hthree := three_eq_zero_of_card_nine hcard
  linear_combination (left ^ 2 * right + left * right ^ 2) * hthree

lemma sub_pow_three_of_card_nine (hcard : Fintype.card F = 9) (left right : F) :
    (left - right) ^ 3 = left ^ 3 - right ^ 3 := by
  have hthree := three_eq_zero_of_card_nine hcard
  linear_combination (-(left ^ 2 * right) + left * right ^ 2) * hthree

private def primalIdxMap : Fin 6 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩

private lemma primalIdxMap_injective : Function.Injective primalIdxMap := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [primalIdxMap]

private def dualIdxMap : Fin 4 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩

private lemma dualIdxMap_injective : Function.Injective dualIdxMap := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [dualIdxMap]

lemma finrank_canonicalCodeNine (hcard : Fintype.card F = 9) :
    Module.finrank F (canonicalCodeNine F) = 6 := by
  have hliAll := linearIndependent_monomEval (F := F) (deg := 4) (by omega)
  let castIdx : Fin 8 ≃ Fin (Fintype.card F - 1) := finCongr (by omega)
  let fam : Fin 6 → ProjLine F → F := fun idx => monomEval (F := F) 4 (primalIdxMap idx).val
  have hli : LinearIndependent F fam := by
    have hcomp := hliAll.comp (castIdx ∘ primalIdxMap) (castIdx.injective.comp primalIdxMap_injective)
    convert hcomp using 1
    ext idx
    simp [fam, castIdx]
  have hspan : canonicalCodeNine F = Submodule.span F (Set.range fam) := by
    unfold canonicalCodeNine
    congr 1
    ext vec
    constructor
    · intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
      · exact ⟨⟨4, by decide⟩, rfl⟩
      · exact ⟨⟨5, by decide⟩, rfl⟩
    · rintro ⟨idx, rfl⟩
      fin_cases idx <;> simp [fam, primalIdxMap]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

lemma finrank_dualSpanNine (hcard : Fintype.card F = 9) :
    Module.finrank F (dualSpanNine F) = 4 := by
  have hliAll := linearIndependent_monomEval (F := F) (deg := 4) (by omega)
  let castIdx : Fin 8 ≃ Fin (Fintype.card F - 1) := finCongr (by omega)
  let fam : Fin 4 → ProjLine F → F := fun idx => monomEval (F := F) 4 (dualIdxMap idx).val
  have hli : LinearIndependent F fam := by
    have hcomp := hliAll.comp (castIdx ∘ dualIdxMap) (castIdx.injective.comp dualIdxMap_injective)
    convert hcomp using 1
    ext idx
    simp [fam, castIdx]
  have hspan : dualSpanNine F = Submodule.span F (Set.range fam) := by
    unfold dualSpanNine
    congr 1
    ext vec
    constructor
    · intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
    · rintro ⟨idx, rfl⟩
      fin_cases idx <;> simp [fam, dualIdxMap]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma sum_projLine_monomEval_mul [DecidableEq F] (hcard : Fintype.card F = 9)
    (expLeft expRight : ℕ) :
    ∑ pt : ProjLine F, monomEval (F := F) 4 expLeft pt * monomEval (F := F) 4 expRight pt =
      (if expLeft = 4 then (1 : F) else 0) * (if expRight = 4 then (1 : F) else 0) +
      (0 : F) ^ (expLeft + expRight) +
      (if 8 ∣ (expLeft + expRight) then (-1 : F) else 0) := by
  rw [Fintype.sum_option]
  have hsumF : ∑ elem : F, elem ^ expLeft * elem ^ expRight =
      (0 : F) ^ (expLeft + expRight) + ∑ unit : Fˣ, (unit : F) ^ (expLeft + expRight) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), ← pow_add]
    congr 1
    refine (Finset.sum_nbij (fun unit : Fˣ => (unit : F)) ?_ ?_ ?_ ?_).symm
    · intro unit _
      exact Finset.mem_erase.mpr ⟨unit.ne_zero, Finset.mem_univ _⟩
    · intro left _ right _ heq
      exact Units.ext heq
    · intro elem helem
      have hne : elem ≠ 0 := (Finset.mem_erase.mp helem).1
      exact ⟨Units.mk0 elem hne, Finset.mem_univ _, rfl⟩
    · intro unit _
      rw [← pow_add]
  have hunits := sum_units_pow (F := F) (expLeft + expRight)
  rw [hcard] at hunits
  change (if expLeft = 4 then (1 : F) else 0) * (if expRight = 4 then (1 : F) else 0) +
      ∑ elem : F, elem ^ expLeft * elem ^ expRight = _
  rw [hsumF, hunits]
  ring

lemma dualCode_canonicalCodeNine (hcard : Fintype.card F = 9) :
    dualCode (canonicalCodeNine F) = dualSpanNine F := by
  classical
  have hle : dualSpanNine F ≤ dualCode (canonicalCodeNine F) := by
    rw [dualSpanNine, Submodule.span_le]
    intro dualVec hdual vec hvec
    have hinner : ∀ expDual expCode : ℕ,
        expDual ∈ ({0, 1, 3, 4} : Finset ℕ) → expCode ∈ ({0, 1, 2, 3, 4, 6} : Finset ℕ) →
          ∑ pt : ProjLine F, monomEval (F := F) 4 expDual pt * monomEval (F := F) 4 expCode pt = 0 := by
      intro expDual expCode hd hc
      rw [sum_projLine_monomEval_mul hcard]
      fin_cases hd <;> fin_cases hc <;> simp
    have hdualMem : ∃ expDual ∈ ({0, 1, 3, 4} : Finset ℕ), dualVec = monomEval (F := F) 4 expDual := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdual
      rcases hdual with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
    obtain ⟨expDual, hexpDual, rfl⟩ := hdualMem
    induction hvec using Submodule.span_induction with
    | mem gen hgen =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hinner expDual 0 hexpDual (by decide)
        · exact hinner expDual 1 hexpDual (by decide)
        · exact hinner expDual 2 hexpDual (by decide)
        · exact hinner expDual 3 hexpDual (by decide)
        · exact hinner expDual 4 hexpDual (by decide)
        · exact hinner expDual 6 hexpDual (by decide)
    | zero => simp
    | add left right _ _ hLeft hRight =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hLeft, hRight, add_zero]
    | smul scalar sub _ hSub =>
        simp only [Pi.smul_apply, smul_eq_mul]
        calc
          ∑ pt : ProjLine F, monomEval 4 expDual pt * (scalar * sub pt)
              = scalar * ∑ pt : ProjLine F, monomEval 4 expDual pt * sub pt := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun pt _ => by ring
          _ = 0 := by rw [hSub, mul_zero]
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hsum := finrank_dualCode_add_finrank (canonicalCodeNine F)
  rw [finrank_canonicalCodeNine hcard, card_projLine_nine hcard] at hsum
  rw [finrank_dualSpanNine hcard]
  omega

/-- The canonical degree-`4`, determinant-weight-`2` `PGL(2, F)` action when `|F| = 9`. -/
noncomputable def canonicalPglActionNine (hcard : Fintype.card F = 9) : PglMonomialAction F :=
  canonicalPglAction 4 2 (by rw [hcard])

omit [Fintype F] in
private lemma twistedFun_diagMat_monomEval (deg detPow exp : ℕ) (alpha : Fˣ) :
    twistedFun deg detPow (diagMat alpha) (monomEval (F := F) deg exp) =
      ((alpha : F) ^ detPow * ((alpha⁻¹ : Fˣ) : F) ^ exp) • monomEval deg exp := by
  ext pt
  cases pt with
  | none =>
      unfold twistedFun monomEval
      rw [det_diagMat, diagMat_inv, cocycleVal_diagMat_none, mobiusAct_diagMat_none]
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs with heq
      · subst heq; simp
      · simp
  | some elem =>
      unfold twistedFun monomEval
      rw [det_diagMat, diagMat_inv, cocycleVal_diagMat_some, mobiusAct_diagMat_some]
      simp only [one_pow, mul_one, Pi.smul_apply, smul_eq_mul, mul_pow]
      ring

omit [Fintype F] in
private lemma twistedFun_transMat_monomEval_zero (shift : F) :
    twistedFun 4 2 (transMat shift) (monomEval (F := F) 4 0) = monomEval 4 0 := by
  ext pt
  cases pt <;> simp [twistedFun, transMat_inv, monomEval]

omit [Fintype F] in
private lemma twistedFun_transMat_monomEval_one (shift : F) :
    twistedFun 4 2 (transMat shift) (monomEval (F := F) 4 1) =
      monomEval 4 1 - shift • monomEval 4 0 := by
  ext pt
  cases pt with
  | none => simp [twistedFun, transMat_inv, monomEval]
  | some elem =>
      simp [twistedFun, transMat_inv, monomEval]
      ring

omit [Fintype F] in
private lemma twistedFun_transMat_monomEval_two (shift : F) :
    twistedFun 4 2 (transMat shift) (monomEval (F := F) 4 2) =
      monomEval 4 2 - (2 * shift) • monomEval 4 1 + (shift ^ 2) • monomEval 4 0 := by
  ext pt
  cases pt with
  | none => simp [twistedFun, transMat_inv, monomEval]
  | some elem =>
      simp [twistedFun, transMat_inv, monomEval]
      ring

private lemma twistedFun_transMat_monomEval_three (hcard : Fintype.card F = 9) (shift : F) :
    twistedFun 4 2 (transMat shift) (monomEval (F := F) 4 3) =
      monomEval 4 3 - (shift ^ 3) • monomEval 4 0 := by
  have hthree := three_eq_zero_of_card_nine hcard
  ext pt
  cases pt with
  | none => simp [twistedFun, transMat_inv, monomEval]
  | some elem =>
      simp only [twistedFun, det_transMat, transMat_inv, cocycleVal_transMat_some,
        mobiusAct_transMat_some, Units.val_one, one_pow, mul_one, one_mul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, monomEval, pow_zero]
      linear_combination (-(elem ^ 2 * shift) + elem * shift ^ 2) * hthree

private lemma twistedFun_transMat_monomEval_four (hcard : Fintype.card F = 9) (shift : F) :
    twistedFun 4 2 (transMat shift) (monomEval (F := F) 4 4) =
      monomEval 4 4 - shift • monomEval 4 3 - (shift ^ 3) • monomEval 4 1 +
        (shift ^ 4) • monomEval 4 0 := by
  have hthree := three_eq_zero_of_card_nine hcard
  ext pt
  cases pt with
  | none => simp [twistedFun, transMat_inv, monomEval]
  | some elem =>
      simp only [twistedFun, det_transMat, transMat_inv, cocycleVal_transMat_some,
        mobiusAct_transMat_some, Units.val_one, one_pow, mul_one, one_mul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monomEval, pow_zero, pow_one]
      linear_combination (-(elem ^ 3 * shift) + 2 * elem ^ 2 * shift ^ 2 - elem * shift ^ 3) * hthree

private lemma twistedFun_transMat_monomEval_six (hcard : Fintype.card F = 9) (shift : F) :
    twistedFun 4 2 (transMat shift) (monomEval (F := F) 4 6) =
      monomEval 4 6 + (shift ^ 3) • monomEval 4 3 + (shift ^ 6) • monomEval 4 0 := by
  have hthree := three_eq_zero_of_card_nine hcard
  ext pt
  cases pt with
  | none => simp [twistedFun, transMat_inv, monomEval]
  | some elem =>
      simp only [twistedFun, det_transMat, transMat_inv, cocycleVal_transMat_some,
        mobiusAct_transMat_some, Units.val_one, one_pow, mul_one, one_mul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, monomEval, pow_zero]
      have hsub := sub_pow_three_of_card_nine hcard elem shift
      have hsq : (elem + -shift) ^ 6 = (elem ^ 3 - shift ^ 3) ^ 2 := by
        rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, show elem + -shift = elem - shift by ring, hsub]
      rw [hsq]
      linear_combination -(elem ^ 3 * shift ^ 3) * hthree

private lemma isPglInvariant_canonicalNine_of_generators (hcard : Fintype.card F = 9)
    (code : Submodule F (ProjLine F → F))
    (hdiag : ∀ (alpha : Fˣ) {vec : ProjLine F → F}, vec ∈ code →
      twistedFun 4 2 (diagMat alpha) vec ∈ code)
    (htrans : ∀ (shift : F) {vec : ProjLine F → F}, vec ∈ code →
      twistedFun 4 2 (transMat shift) vec ∈ code)
    (hswap : ∀ {vec : ProjLine F → F}, vec ∈ code →
      twistedFun 4 2 (swapMat F) vec ∈ code) :
    IsPglInvariant (canonicalPglActionNine hcard) code := by
  intro elem vec hvec
  induction elem using Matrix.ProjGenLinGroup.induction_on with
  | mk mat =>
      change twistedFun 4 2 mat vec ∈ code
      have hsc : ∀ (unit : Fˣ) {sub : ProjLine F → F}, sub ∈ code →
          twistedFun 4 2 (Matrix.GeneralLinearGroup.scalar (Fin 2) unit) sub ∈ code := by
        intro unit sub hsub
        have heq := twistedActionHom_scalar (F := F) 4 2 (by rw [hcard]) unit
        have happ : twistedFun 4 2 (Matrix.GeneralLinearGroup.scalar (Fin 2) unit) sub = sub := by
          exact congr_arg (fun lin => lin sub) heq
        rwa [happ]
      obtain ⟨unit, alpha, shiftLeft, shiftRight, hbruhat | hbruhat⟩ := glTwo_bruhat mat
      · rw [hbruhat, twistedFun_mul, twistedFun_mul]
        exact hsc unit (hdiag alpha (htrans shiftLeft hvec))
      · rw [hbruhat, twistedFun_mul, twistedFun_mul, twistedFun_mul, twistedFun_mul]
        exact hsc unit (htrans shiftLeft (hdiag alpha (hswap (htrans shiftRight hvec))))

lemma isPglInvariant_canonicalCodeNine (hcard : Fintype.card F = 9) :
    IsPglInvariant (canonicalPglActionNine hcard) (canonicalCodeNine F) := by
  have hmZero : monomEval (F := F) 4 0 ∈ canonicalCodeNine F := Submodule.subset_span (by simp)
  have hmOne : monomEval (F := F) 4 1 ∈ canonicalCodeNine F := Submodule.subset_span (by simp)
  have hmTwo : monomEval (F := F) 4 2 ∈ canonicalCodeNine F := Submodule.subset_span (by simp)
  have hmThree : monomEval (F := F) 4 3 ∈ canonicalCodeNine F := Submodule.subset_span (by simp)
  have hmFour : monomEval (F := F) 4 4 ∈ canonicalCodeNine F := Submodule.subset_span (by simp)
  have hmSix : monomEval (F := F) 4 6 ∈ canonicalCodeNine F := Submodule.subset_span (by simp)
  refine isPglInvariant_canonicalNine_of_generators hcard (canonicalCodeNine F) ?_ ?_ ?_
  · intro alpha vec hvec
    change twistedLinearEquiv 4 2 (diagMat alpha) vec ∈ canonicalCodeNine F
    induction hvec using Submodule.span_induction with
    | mem gen hgen =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with rfl | rfl | rfl | rfl | rfl | rfl
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 0) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmZero
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 1) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmOne
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 2) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmTwo
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 3) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmThree
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 4) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmFour
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 6) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmSix
    | zero => simp
    | add _ _ _ _ hL hR => rw [map_add]; exact Submodule.add_mem _ hL hR
    | smul _ _ _ hS => rw [map_smul]; exact Submodule.smul_mem _ _ hS
  · intro shift vec hvec
    change twistedLinearEquiv 4 2 (transMat shift) vec ∈ canonicalCodeNine F
    induction hvec using Submodule.span_induction with
    | mem gen hgen =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with rfl | rfl | rfl | rfl | rfl | rfl
        · change twistedFun 4 2 (transMat shift) (monomEval 4 0) ∈ _
          rw [twistedFun_transMat_monomEval_zero]; exact hmZero
        · change twistedFun 4 2 (transMat shift) (monomEval 4 1) ∈ _
          rw [twistedFun_transMat_monomEval_one]
          exact Submodule.sub_mem _ hmOne (Submodule.smul_mem _ _ hmZero)
        · change twistedFun 4 2 (transMat shift) (monomEval 4 2) ∈ _
          rw [twistedFun_transMat_monomEval_two]
          exact Submodule.add_mem _
            (Submodule.sub_mem _ hmTwo (Submodule.smul_mem _ _ hmOne))
            (Submodule.smul_mem _ _ hmZero)
        · change twistedFun 4 2 (transMat shift) (monomEval 4 3) ∈ _
          rw [twistedFun_transMat_monomEval_three hcard]
          exact Submodule.sub_mem _ hmThree (Submodule.smul_mem _ _ hmZero)
        · change twistedFun 4 2 (transMat shift) (monomEval 4 4) ∈ _
          rw [twistedFun_transMat_monomEval_four hcard]
          exact Submodule.add_mem _
            (Submodule.sub_mem _
              (Submodule.sub_mem _ hmFour (Submodule.smul_mem _ _ hmThree))
              (Submodule.smul_mem _ _ hmOne))
            (Submodule.smul_mem _ _ hmZero)
        · change twistedFun 4 2 (transMat shift) (monomEval 4 6) ∈ _
          rw [twistedFun_transMat_monomEval_six hcard]
          exact Submodule.add_mem _
            (Submodule.add_mem _ hmSix (Submodule.smul_mem _ _ hmThree))
            (Submodule.smul_mem _ _ hmZero)
    | zero => simp
    | add _ _ _ _ hL hR => rw [map_add]; exact Submodule.add_mem _ hL hR
    | smul _ _ _ hS => rw [map_smul]; exact Submodule.smul_mem _ _ hS
  · intro vec hvec
    change twistedLinearEquiv 4 2 (swapMat F) vec ∈ canonicalCodeNine F
    induction hvec using Submodule.span_induction with
    | mem gen hgen =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with rfl | rfl | rfl | rfl | rfl | rfl
        · change twistedFun 4 2 (swapMat F) (monomEval 4 0) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmFour
        · change twistedFun 4 2 (swapMat F) (monomEval 4 1) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmThree
        · change twistedFun 4 2 (swapMat F) (monomEval 4 2) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmTwo
        · change twistedFun 4 2 (swapMat F) (monomEval 4 3) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmOne
        · change twistedFun 4 2 (swapMat F) (monomEval 4 4) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmZero
        · change twistedFun 4 2 (swapMat F) (monomEval 4 6) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmSix
    | zero => simp
    | add _ _ _ _ hL hR => rw [map_add]; exact Submodule.add_mem _ hL hR
    | smul _ _ _ hS => rw [map_smul]; exact Submodule.smul_mem _ _ hS

lemma isPglInvariant_dualSpanNine (hcard : Fintype.card F = 9) :
    IsPglInvariant (canonicalPglActionNine hcard) (dualSpanNine F) := by
  have hmZero : monomEval (F := F) 4 0 ∈ dualSpanNine F := Submodule.subset_span (by simp)
  have hmOne : monomEval (F := F) 4 1 ∈ dualSpanNine F := Submodule.subset_span (by simp)
  have hmThree : monomEval (F := F) 4 3 ∈ dualSpanNine F := Submodule.subset_span (by simp)
  have hmFour : monomEval (F := F) 4 4 ∈ dualSpanNine F := Submodule.subset_span (by simp)
  refine isPglInvariant_canonicalNine_of_generators hcard (dualSpanNine F) ?_ ?_ ?_
  · intro alpha vec hvec
    change twistedLinearEquiv 4 2 (diagMat alpha) vec ∈ dualSpanNine F
    induction hvec using Submodule.span_induction with
    | mem gen hgen =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with rfl | rfl | rfl | rfl
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 0) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmZero
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 1) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmOne
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 3) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmThree
        · change twistedFun 4 2 (diagMat alpha) (monomEval 4 4) ∈ _
          rw [twistedFun_diagMat_monomEval]; exact Submodule.smul_mem _ _ hmFour
    | zero => simp
    | add _ _ _ _ hL hR => rw [map_add]; exact Submodule.add_mem _ hL hR
    | smul _ _ _ hS => rw [map_smul]; exact Submodule.smul_mem _ _ hS
  · intro shift vec hvec
    change twistedLinearEquiv 4 2 (transMat shift) vec ∈ dualSpanNine F
    induction hvec using Submodule.span_induction with
    | mem gen hgen =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with rfl | rfl | rfl | rfl
        · change twistedFun 4 2 (transMat shift) (monomEval 4 0) ∈ _
          rw [twistedFun_transMat_monomEval_zero]; exact hmZero
        · change twistedFun 4 2 (transMat shift) (monomEval 4 1) ∈ _
          rw [twistedFun_transMat_monomEval_one]
          exact Submodule.sub_mem _ hmOne (Submodule.smul_mem _ _ hmZero)
        · change twistedFun 4 2 (transMat shift) (monomEval 4 3) ∈ _
          rw [twistedFun_transMat_monomEval_three hcard]
          exact Submodule.sub_mem _ hmThree (Submodule.smul_mem _ _ hmZero)
        · change twistedFun 4 2 (transMat shift) (monomEval 4 4) ∈ _
          rw [twistedFun_transMat_monomEval_four hcard]
          exact Submodule.add_mem _
            (Submodule.sub_mem _
              (Submodule.sub_mem _ hmFour (Submodule.smul_mem _ _ hmThree))
              (Submodule.smul_mem _ _ hmOne))
            (Submodule.smul_mem _ _ hmZero)
    | zero => simp
    | add _ _ _ _ hL hR => rw [map_add]; exact Submodule.add_mem _ hL hR
    | smul _ _ _ hS => rw [map_smul]; exact Submodule.smul_mem _ _ hS
  · intro vec hvec
    change twistedLinearEquiv 4 2 (swapMat F) vec ∈ dualSpanNine F
    induction hvec using Submodule.span_induction with
    | mem gen hgen =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with rfl | rfl | rfl | rfl
        · change twistedFun 4 2 (swapMat F) (monomEval 4 0) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmFour
        · change twistedFun 4 2 (swapMat F) (monomEval 4 1) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmThree
        · change twistedFun 4 2 (swapMat F) (monomEval 4 3) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmOne
        · change twistedFun 4 2 (swapMat F) (monomEval 4 4) ∈ _
          rw [twistedFun_swapMat_monomEval (by omega) (by omega), hcard]
          simpa using hmZero
    | zero => simp
    | add _ _ _ _ hL hR => rw [map_add]; exact Submodule.add_mem _ hL hR
    | smul _ _ _ hS => rw [map_smul]; exact Submodule.smul_mem _ _ hS

end GeneralNineField

section TransitivityAndDistance

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- `3`-transitivity of `PGL(2, F)` on `PG(1, F)`: any three pairwise distinct points map to
`(∞, 0, 1)`. -/
lemma pgl_three_transitive (ptA ptB ptC : ProjLine F)
    (hab : ptA ≠ ptB) (hac : ptA ≠ ptC) (hbc : ptB ≠ ptC) :
    ∃ elem : PGLTwo F,
      pglMobiusAct elem ptA = none ∧
      pglMobiusAct elem ptB = some 0 ∧
      pglMobiusAct elem ptC = some 1 := by
  let stepA : PGLTwo F := (Matrix.ProjGenLinGroup.mk (glToPoint ptA))⁻¹
  have hA : pglMobiusAct stepA ptA = none := by
    have h := pglMobiusAct_inv_mul (Matrix.ProjGenLinGroup.mk (glToPoint ptA)) none
    simpa [stepA] using h
  have hBne : pglMobiusAct stepA ptB ≠ none := by
    intro heq
    apply hab
    have h := congr_arg (pglMobiusAct stepA⁻¹) (hA.trans heq.symm)
    simpa using h
  have hCne : pglMobiusAct stepA ptC ≠ none := by
    intro heq
    apply hac
    have h := congr_arg (pglMobiusAct stepA⁻¹) (hA.trans heq.symm)
    simpa using h
  obtain ⟨valB, hB⟩ := Option.ne_none_iff_exists'.mp hBne
  obtain ⟨valC, hC⟩ := Option.ne_none_iff_exists'.mp hCne
  have hvalNe : valB ≠ valC := by
    intro heq
    apply hbc
    have h := congr_arg (pglMobiusAct stepA⁻¹) (hB.trans (heq ▸ hC.symm))
    simpa using h
  have hdiffNe : valC - valB ≠ 0 := sub_ne_zero.mpr hvalNe.symm
  let stepB : PGLTwo F := Matrix.ProjGenLinGroup.mk (transMat (-valB))
  let stepC : PGLTwo F := Matrix.ProjGenLinGroup.mk (diagMat (Units.mk0 (valC - valB)⁻¹ (inv_ne_zero hdiffNe)))
  refine ⟨stepC * stepB * stepA, ?_, ?_, ?_⟩
  · rw [pglMobiusAct_mul, pglMobiusAct_mul, hA]
    simp [stepB, stepC]
  · rw [pglMobiusAct_mul, pglMobiusAct_mul, hB]
    simp [stepB, stepC]
  · rw [pglMobiusAct_mul, pglMobiusAct_mul, hC]
    simp only [stepB, stepC, pglMobiusAct_mk, mobiusAct_transMat_some, mobiusAct_diagMat_some,
      Units.val_mk0]
    congr 1
    rw [show valC + -valB = valC - valB by ring, inv_mul_cancel₀ hdiffNe]

/-- `2`-transitivity of `PGL(2, F)` on `PG(1, F)`: any two distinct points are the image of `(∞, 0)`. -/
lemma pgl_two_transitive (ptA ptB : ProjLine F) (hab : ptA ≠ ptB) :
    ∃ elem : PGLTwo F,
      pglMobiusAct elem none = ptA ∧
      pglMobiusAct elem (some 0) = ptB := by
  have hcardGe : 3 ≤ Fintype.card (ProjLine F) := by
    have htwo : 2 ≤ Fintype.card F := Fintype.one_lt_card
    simp [ProjLine]; omega
  classical
  have hpairLt : ({ptA, ptB} : Finset (ProjLine F)).card < Fintype.card (ProjLine F) := by
    have hle : ({ptA, ptB} : Finset (ProjLine F)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ptC, hptC⟩ : ∃ ptC : ProjLine F, ptC ∉ ({ptA, ptB} : Finset (ProjLine F)) := by
    by_contra hall
    push Not at hall
    have huniv : (Finset.univ : Finset (ProjLine F)) ⊆ {ptA, ptB} := fun pt _ => hall pt
    have hcardLe := Finset.card_le_card huniv
    rw [Finset.card_univ] at hcardLe
    omega
  have hac : ptA ≠ ptC := fun h => hptC (by simp [h])
  have hbc : ptB ≠ ptC := fun h => hptC (by simp [h])
  obtain ⟨elem, hA, hB, _⟩ := pgl_three_transitive ptA ptB ptC hab hac hbc
  refine ⟨elem⁻¹, ?_, ?_⟩
  · rw [← hA, pglMobiusAct_inv_mul]
  · rw [← hB, pglMobiusAct_inv_mul]

lemma codeSupport_pglAction (action : PglMonomialAction F) (elem : PGLTwo F) (vec : ProjLine F → F) :
    codeSupport (action.act elem vec) = (codeSupport vec).map (pglMobiusHom elem).toEmbedding := by
  classical
  ext pt
  simp only [mem_codeSupport, Finset.mem_map, Equiv.coe_toEmbedding]
  obtain ⟨scalar, hscalar⟩ := action.monomial elem pt
  rw [hscalar vec]
  constructor
  · intro hne
    refine ⟨pglMobiusAct elem⁻¹ pt, right_ne_zero_of_mul hne, ?_⟩
    exact pglMobiusAct_mul_inv elem pt
  · rintro ⟨pre, hpre, rfl⟩
    have hinv : pglMobiusAct elem⁻¹ (pglMobiusHom elem pre) = pre := pglMobiusAct_inv_mul elem pre
    rw [hinv]
    exact mul_ne_zero scalar.ne_zero hpre

lemma hammingWeight_pglAction (action : PglMonomialAction F) (elem : PGLTwo F) (vec : ProjLine F → F) :
    hammingWeight (action.act elem vec) = hammingWeight vec := by
  unfold hammingWeight
  rw [codeSupport_pglAction, Finset.card_map]

omit [Fintype F] in
lemma mem_dualSpanNine_iff (vec : ProjLine F → F) :
    vec ∈ dualSpanNine F ↔
      ∃ coeffZero coeffOne coeffThree coeffFour : F,
        vec = coeffZero • monomEval 4 0 + coeffOne • monomEval 4 1 +
          coeffThree • monomEval 4 3 + coeffFour • monomEval 4 4 := by
  constructor
  · intro hvec
    induction hvec using Submodule.span_induction with
    | mem gen hgen =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, 0, by ext pt; simp⟩
        · exact ⟨0, 1, 0, 0, by ext pt; simp⟩
        · exact ⟨0, 0, 1, 0, by ext pt; simp⟩
        · exact ⟨0, 0, 0, 1, by ext pt; simp⟩
    | zero => exact ⟨0, 0, 0, 0, by ext pt; simp⟩
    | add _ _ _ _ hL hR =>
        obtain ⟨aZero, aOne, aThree, aFour, rfl⟩ := hL
        obtain ⟨bZero, bOne, bThree, bFour, rfl⟩ := hR
        refine ⟨aZero + bZero, aOne + bOne, aThree + bThree, aFour + bFour, ?_⟩
        ext pt; simp [add_mul]; ring
    | smul scalar _ _ hS =>
        obtain ⟨aZero, aOne, aThree, aFour, rfl⟩ := hS
        refine ⟨scalar * aZero, scalar * aOne, scalar * aThree, scalar * aFour, ?_⟩
        ext pt; simp [mul_add]; ring
  · rintro ⟨coeffZero, coeffOne, coeffThree, coeffFour, rfl⟩
    have hmZero : monomEval (F := F) 4 0 ∈ dualSpanNine F := Submodule.subset_span (by simp)
    have hmOne : monomEval (F := F) 4 1 ∈ dualSpanNine F := Submodule.subset_span (by simp)
    have hmThree : monomEval (F := F) 4 3 ∈ dualSpanNine F := Submodule.subset_span (by simp)
    have hmFour : monomEval (F := F) 4 4 ∈ dualSpanNine F := Submodule.subset_span (by simp)
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hmZero) (Submodule.smul_mem _ _ hmOne))
        (Submodule.smul_mem _ _ hmThree))
      (Submodule.smul_mem _ _ hmFour)

/-- Every nonzero vector in `dualSpanNine F` with Hamming weight at most `7` has weight exactly `6`. -/
lemma hammingWeight_eq_six_of_le_seven_dualSpanNine (hcard : Fintype.card F = 9)
    {vec : ProjLine F → F} (hvec : vec ∈ dualSpanNine F) (hne : vec ≠ 0)
    (hle : hammingWeight vec ≤ 7) :
    hammingWeight vec = 6 := by
  classical
  have hcomplCard : 3 ≤ (codeSupport vec)ᶜ.card := by
    rw [Finset.card_compl, card_projLine_nine hcard]
    unfold hammingWeight at hle
    omega
  obtain ⟨tri, htriSub, htriCard⟩ := Finset.exists_subset_card_eq hcomplCard
  obtain ⟨ptA, ptB, ptC, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htriCard
  have hzeroA : vec ptA = 0 := by
    have hmem : ptA ∈ (codeSupport vec)ᶜ := htriSub (by simp)
    simpa [mem_codeSupport] using hmem
  have hzeroB : vec ptB = 0 := by
    have hmem : ptB ∈ (codeSupport vec)ᶜ := htriSub (by simp)
    simpa [mem_codeSupport] using hmem
  have hzeroC : vec ptC = 0 := by
    have hmem : ptC ∈ (codeSupport vec)ᶜ := htriSub (by simp)
    simpa [mem_codeSupport] using hmem
  obtain ⟨elem, hA, hB, hC⟩ := pgl_three_transitive ptA ptB ptC hab hac hbc
  let act := canonicalPglActionNine hcard
  let img := act.act elem vec
  have himgMem : img ∈ dualSpanNine F := isPglInvariant_dualSpanNine hcard elem hvec
  have himgNe : img ≠ 0 := by
    intro hz
    have := (act.act elem).injective (by simpa [img] using hz)
    exact hne this
  have hwtEq : hammingWeight img = hammingWeight vec := hammingWeight_pglAction act elem vec
  have himgZero : ∀ pt : ProjLine F, vec (pglMobiusAct elem⁻¹ pt) = 0 → img pt = 0 := by
    intro pt hpre
    obtain ⟨scalar, hscalar⟩ := act.monomial elem pt
    change act.act elem vec pt = 0
    rw [hscalar vec, hpre, mul_zero]
  have himgNone : img none = 0 := himgZero none (by rw [← hA, pglMobiusAct_inv_mul]; exact hzeroA)
  have himgZeroPt : img (some 0) = 0 :=
    himgZero (some 0) (by rw [← hB, pglMobiusAct_inv_mul]; exact hzeroB)
  have himgOnePt : img (some 1) = 0 :=
    himgZero (some 1) (by rw [← hC, pglMobiusAct_inv_mul]; exact hzeroC)
  obtain ⟨coeffZero, coeffOne, coeffThree, coeffFour, himgEq⟩ := (mem_dualSpanNine_iff img).mp himgMem
  have hfour : coeffFour = 0 := by
    have h := congr_fun himgEq none
    simpa [himgNone, monomEval] using h.symm
  have hzero : coeffZero = 0 := by
    have h := congr_fun himgEq (some 0)
    simpa [himgZeroPt, hfour, monomEval] using h.symm
  have hone : coeffOne = -coeffThree := by
    have h := congr_fun himgEq (some 1)
    simp only [himgOnePt, hzero, hfour, zero_smul, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, monomEval, one_pow, mul_one] at h
    linear_combination -h
  have hthreeNe : coeffThree ≠ 0 := by
    intro hz
    apply himgNe
    rw [himgEq, hzero, hfour, hone, hz, neg_zero]
    ext pt; simp
  have hsuppEq : codeSupport img = ({none, some (0 : F), some 1, some (-1)} : Finset (ProjLine F))ᶜ := by
    ext pt
    rw [mem_codeSupport, Finset.mem_compl, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton, himgEq]
    cases pt with
    | none => simp [hfour, monomEval]
    | some elem =>
        have heval : ((coeffZero • monomEval (F := F) 4 0 + coeffOne • monomEval 4 1 +
            coeffThree • monomEval 4 3 + coeffFour • monomEval 4 4) : ProjLine F → F) (some elem) =
            coeffThree * elem * (elem - 1) * (elem + 1) := by
          simp only [hzero, hfour, hone, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomEval,
            zero_mul, zero_add, add_zero]
          ring
        rw [heval]
        simp only [Option.some.injEq, reduceCtorEq, false_or, not_or]
        constructor
        · intro hprod
          refine ⟨?_, ?_, ?_⟩
          · intro hz; subst hz; simp at hprod
          · intro hz; subst hz; simp at hprod
          · intro hz; subst hz; simp at hprod
        · rintro ⟨hz, ho, hn⟩
          have hsub : elem - 1 ≠ 0 := sub_ne_zero.mpr ho
          have hadd : elem + 1 ≠ 0 := by
            intro h; apply hn; linear_combination h
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hthreeNe hz) hsub) hadd
  have hbaerCard : ({none, some (0 : F), some 1, some (-1)} : Finset (ProjLine F)).card = 4 := by
    have honeNeNegOne : (1 : F) ≠ -1 := one_ne_neg_one_of_card_nine hcard
    simp [honeNeNegOne]
  rw [← hwtEq, hammingWeight, hsuppEq, Finset.card_compl, card_projLine_nine hcard, hbaerCard]

lemma hasMinDist_dualSpanNine (hcard : Fintype.card F = 9) :
    HasMinDist (dualSpanNine F) 6 := by
  classical
  refine ⟨?_, ?_⟩
  · intro vec hvec hne
    by_cases hle : hammingWeight vec ≤ 7
    · rw [hammingWeight_eq_six_of_le_seven_dualSpanNine hcard hvec hne hle]
    · omega
  · let wit : ProjLine F → F := monomEval 4 3 - monomEval 4 1
    have hwitMem : wit ∈ dualSpanNine F :=
      Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    obtain ⟨imag, himag⟩ := exists_imag_of_card_nine hcard
    have himagCube : imag ^ 3 - imag ≠ 0 := by
      have htwo := two_eq_neg_one_of_card_nine hcard
      have hcalc : imag ^ 3 - imag = imag := by
        calc
          imag ^ 3 - imag = imag * imag ^ 2 - imag := by ring
          _ = imag * (-1) - imag := by rw [himag]
          _ = -(2 : F) * imag := by ring
          _ = imag := by rw [htwo]; ring
      rw [hcalc]
      intro hz
      rw [hz] at himag
      simp at himag
    have hwitNe : wit ≠ 0 := by
      intro hz
      have h := congr_fun hz (some imag)
      exact himagCube (by simpa [wit, monomEval] using h)
    have hsuppSub : codeSupport wit ⊆ ({none, some (0 : F), some 1, some (-1)} : Finset (ProjLine F))ᶜ := by
      intro pt hpt
      rw [mem_codeSupport] at hpt
      rw [Finset.mem_compl]
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · simp [wit, monomEval] at hpt
      · simp [wit, monomEval] at hpt
      · simp [wit, monomEval] at hpt
      · exact hpt (by simp only [wit, Pi.sub_apply, monomEval]; ring)
    have hbaerCard : ({none, some (0 : F), some 1, some (-1)} : Finset (ProjLine F)).card = 4 := by
      have honeNeNegOne : (1 : F) ≠ -1 := one_ne_neg_one_of_card_nine hcard
      simp [honeNeNegOne]
    have hleSix : hammingWeight wit ≤ 6 := by
      calc
        hammingWeight wit ≤ ({none, some (0 : F), some 1, some (-1)} : Finset (ProjLine F))ᶜ.card :=
          Finset.card_le_card hsuppSub
        _ = 6 := by rw [Finset.card_compl, card_projLine_nine hcard, hbaerCard]
    exact ⟨wit, hwitMem, hwitNe,
      hammingWeight_eq_six_of_le_seven_dualSpanNine hcard hwitMem hwitNe (by omega)⟩

lemma weightShell_dualSpanNine_seven_empty (hcard : Fintype.card F = 9) :
    weightShell (dualSpanNine F) 7 = ∅ := by
  classical
  ext supp
  simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_exists, not_and]
  intro vec hvec hsupp hcardSeven
  have hwt : hammingWeight vec = 7 := by rw [hammingWeight, hsupp, hcardSeven]
  have hne : vec ≠ 0 := hammingWeight_pos_iff.mp (by omega)
  have hsix := hammingWeight_eq_six_of_le_seven_dualSpanNine hcard hvec hne (by omega)
  omega

/-- Explicit weight-`4` codeword `m_0 + m_2 + m_4 + m_6 ∈ canonicalCodeNine F`, supported on
the Baer subline `{∞, 0, 1, -1}`. -/
def baerCodeword (F : Type*) [Field F] : ProjLine F → F :=
  monomEval 4 0 + monomEval 4 2 + monomEval 4 4 + monomEval 4 6

lemma baerCodeword_mem (F : Type*) [Field F] : baerCodeword F ∈ canonicalCodeNine F :=
  Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp)))
    (Submodule.subset_span (by simp))

lemma codeSupport_baerCodeword [DecidableEq F] (hcard : Fintype.card F = 9) :
    codeSupport (baerCodeword F) = ({none, some (0 : F), some 1, some (-1)} : Finset (ProjLine F)) := by
  classical
  have hthree := three_eq_zero_of_card_nine hcard
  ext pt
  rw [mem_codeSupport, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  cases pt with
  | none => simp [baerCodeword, monomEval]
  | some elem =>
      simp only [baerCodeword, Pi.add_apply, monomEval, Option.some.injEq, reduceCtorEq, false_or]
      constructor
      · intro hne
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hz, ho, hm⟩
        have hsqNe : elem ^ 2 - 1 ≠ 0 := by
          intro hsq
          have hfac : (elem - 1) * (elem + 1) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hfac with hl | hr
          · exact ho (sub_eq_zero.mp hl)
          · exact hm (by linear_combination hr)
        have hmul : (elem ^ 2 - 1) * (elem ^ 0 + elem ^ 2 + elem ^ 4 + elem ^ 6) = 0 := by
          calc
            (elem ^ 2 - 1) * (elem ^ 0 + elem ^ 2 + elem ^ 4 + elem ^ 6) = elem ^ 8 - 1 := by ring
            _ = 0 := by rw [pow_eight_eq_one_of_ne_zero hcard hz, sub_self]
        exact hne ((mul_eq_zero.mp hmul).resolve_left hsqNe)
      · rintro (rfl | rfl | rfl)
        · simp
        · have hfour : (1 : F) ^ 0 + 1 ^ 2 + 1 ^ 4 + 1 ^ 6 = 1 := by linear_combination hthree
          rw [hfour]; exact one_ne_zero
        · have hfour : (-1 : F) ^ 0 + (-1) ^ 2 + (-1) ^ 4 + (-1) ^ 6 = 1 := by
            linear_combination hthree
          rw [hfour]; exact one_ne_zero

lemma hasMinDist_canonicalCodeNine (hcard : Fintype.card F = 9) :
    HasMinDist (canonicalCodeNine F) 4 := by
  classical
  refine ⟨?_, ?_⟩
  · intro vec hvec hne
    by_contra hlt
    have hcardLe : (codeSupport vec).card ≤ 3 := by unfold hammingWeight at hlt; omega
    obtain ⟨tri, hsub, htriCard⟩ : ∃ tri : Finset (ProjLine F), codeSupport vec ⊆ tri ∧ tri.card = 3 := by
      have hrem : 3 - (codeSupport vec).card ≤ (codeSupport vec)ᶜ.card := by
        rw [Finset.card_compl, card_projLine_nine hcard]; omega
      obtain ⟨extra, hextraSub, hextraCard⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint (codeSupport vec) extra :=
        Finset.disjoint_left.mpr fun pt hpt hex => (Finset.mem_compl.mp (hextraSub hex)) hpt
      refine ⟨codeSupport vec ∪ extra, Finset.subset_union_left, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hextraCard]; omega
    obtain ⟨ptA, ptB, ptC, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htriCard
    obtain ⟨elem, hA, hB, hC⟩ := pgl_three_transitive ptA ptB ptC hab hac hbc
    let act := canonicalPglActionNine hcard
    let img := act.act elem vec
    have himgMem : img ∈ canonicalCodeNine F := isPglInvariant_canonicalCodeNine hcard elem hvec
    have himgNe : img ≠ 0 := by
      intro hz; exact hne ((act.act elem).injective (by simpa [img] using hz))
    have himgSupp : codeSupport img ⊆ ({none, some (0 : F), some 1} : Finset (ProjLine F)) := by
      rw [codeSupport_pglAction]
      intro pt hpt
      obtain ⟨pre, hpre, rfl⟩ := Finset.mem_map.mp hpt
      have hmem := hsub hpre
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr hC)
    have horth : ∀ dualVec ∈ dualSpanNine F, ∑ pt : ProjLine F, dualVec pt * img pt = 0 := by
      intro dualVec hdual
      rw [← dualCode_canonicalCodeNine hcard] at hdual
      exact hdual img himgMem
    have hsumThree : ∀ dualVec : ProjLine F → F,
        ∑ pt : ProjLine F, dualVec pt * img pt =
          dualVec none * img none + dualVec (some 0) * img (some 0) +
            dualVec (some 1) * img (some 1) := by
      intro dualVec
      have hzeroOut : ∀ pt ∈ (Finset.univ : Finset (ProjLine F)),
          pt ∉ ({none, some (0 : F), some 1} : Finset (ProjLine F)) → dualVec pt * img pt = 0 := by
        intro pt _ hnot
        have hnotSupp : pt ∉ codeSupport img := fun h => hnot (himgSupp h)
        have hzero : img pt = 0 := by simpa [mem_codeSupport] using hnotSupp
        rw [hzero, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({none, some (0 : F), some 1} : Finset (ProjLine F)))
        hzeroOut]
      have hneZeroOne : (some (0 : F) : ProjLine F) ≠ some 1 := by
        intro h; exact zero_ne_one (Option.some.inj h)
      simp [hneZeroOne, add_assoc]
    have hmOne : ∑ pt : ProjLine F, monomEval 4 1 pt * img pt = 0 :=
      horth (monomEval 4 1) (Submodule.subset_span (by simp))
    have hmZero : ∑ pt : ProjLine F, monomEval 4 0 pt * img pt = 0 :=
      horth (monomEval 4 0) (Submodule.subset_span (by simp))
    have hmFour : ∑ pt : ProjLine F, monomEval 4 4 pt * img pt = 0 :=
      horth (monomEval 4 4) (Submodule.subset_span (by simp))
    rw [hsumThree] at hmOne hmZero hmFour
    simp only [monomEval, pow_zero, pow_one, one_pow, zero_mul, one_mul, zero_add, add_zero,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte] at hmOne hmZero hmFour
    have hvalOne : img (some 1) = 0 := hmOne
    have hvalZero : img (some 0) = 0 := by linear_combination hmZero - hvalOne
    have hvalNone : img none = 0 := by linear_combination hmFour - hvalOne
    apply himgNe
    ext pt
    by_cases hmem : pt ∈ ({none, some (0 : F), some 1} : Finset (ProjLine F))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hvalNone
      · exact hvalZero
      · exact hvalOne
    · have hnotSupp : pt ∉ codeSupport img := fun h => hmem (himgSupp h)
      simpa [mem_codeSupport] using hnotSupp
  · refine ⟨baerCodeword F, baerCodeword_mem F, ?_, ?_⟩
    · intro hz
      have h := congr_fun hz none
      simp [baerCodeword, monomEval] at h
    · have honeNeNegOne : (1 : F) ≠ -1 := one_ne_neg_one_of_card_nine hcard
      rw [hammingWeight, codeSupport_baerCodeword hcard]
      simp [honeNeNegOne]

lemma isNearMds_canonicalCodeNine (hcard : Fintype.card F = 9) :
    IsNearMds (canonicalCodeNine F) := by
  refine ⟨?_, ?_⟩
  · unfold IsAlmostMds
    rw [card_projLine_nine hcard, finrank_canonicalCodeNine hcard]
    exact hasMinDist_canonicalCodeNine hcard
  · unfold IsAlmostMds
    rw [dualCode_canonicalCodeNine hcard, card_projLine_nine hcard, finrank_dualSpanNine hcard]
    exact hasMinDist_dualSpanNine hcard

end TransitivityAndDistance

section NoFourDesignsPrimal

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private lemma isCompleteDesign_weightShell_zero {ι : Type*} [Fintype ι]
    (code : Submodule F (ι → F)) :
    IsCompleteDesign 0 (weightShell code 0) := by
  classical
  unfold IsCompleteDesign weightShell
  ext supp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ, Finset.card_eq_zero]
  constructor
  · rintro ⟨_, _, _, hzero⟩
    exact hzero
  · rintro rfl
    refine ⟨0, code.zero_mem, ?_, rfl⟩
    ext pt; simp [mem_codeSupport]

omit [Fintype F] in
private lemma weightShell_empty_of_lt_minDist {ι : Type*} [Fintype ι]
    {code : Submodule F (ι → F)} {dist wt : ℕ}
    (hmin : HasMinDist code dist) (hpos : 0 < wt) (hlt : wt < dist) :
    weightShell code wt = ∅ := by
  classical
  ext supp
  simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_exists, not_and]
  intro vec hvec hsupp hcard
  have hwt : hammingWeight vec = wt := by rw [hammingWeight, hsupp, hcard]
  have hne : vec ≠ 0 := hammingWeight_pos_iff.mp (by omega)
  have hge := hmin.1 vec hvec hne
  omega

omit [Fintype F] in
private lemma weightShell_empty_of_card_lt {ι : Type*} [Fintype ι]
    (code : Submodule F (ι → F)) {wt : ℕ} (hgt : Fintype.card ι < wt) :
    weightShell code wt = ∅ := by
  classical
  ext supp
  simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_exists, not_and]
  intro vec _ _ hcard
  have hle : supp.card ≤ Fintype.card ι := Finset.card_le_univ supp
  omega

/-- Subspace of codewords in `code` supported inside `supp`. -/
private def supportedSubspace {ι : Type*} [Fintype ι]
    (code : Submodule F (ι → F)) (supp : Finset ι) : Submodule F (ι → F) where
  carrier := {vec | vec ∈ code ∧ ∀ pt : ι, pt ∉ supp → vec pt = 0}
  add_mem' {left right} hL hR :=
    ⟨code.add_mem hL.1 hR.1, fun pt hpt => by simp [hL.2 pt hpt, hR.2 pt hpt]⟩
  zero_mem' := ⟨code.zero_mem, fun _ _ => rfl⟩
  smul_mem' scalar vec hvec :=
    ⟨code.smul_mem scalar hvec.1, fun pt hpt => by simp [hvec.2 pt hpt]⟩

omit [Fintype F] in
/-- When `|suppᶜ| < d(C⊥)`, restricting `C` to `suppᶜ` is surjective, so
`dim {c ∈ C | supp(c) ⊆ supp} = dim C - |suppᶜ|`. -/
private lemma finrank_supportedSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {code : Submodule F (ι → F)} {dualDist : ℕ}
    (hdualMin : HasMinDist (dualCode code) dualDist)
    (supp : Finset ι) (hcomplLt : suppᶜ.card < dualDist) :
    Module.finrank F (supportedSubspace code supp) + suppᶜ.card = Module.finrank F code := by
  let restMap : code →ₗ[F] ({pt : ι // pt ∈ suppᶜ} → F) :=
    { toFun := fun vec pt => vec.val pt.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective restMap := by
    by_contra hnot
    have hlt : LinearMap.range restMap < ⊤ :=
      lt_top_iff_ne_top.mpr (fun htop => hnot (LinearMap.range_eq_top.mp htop))
    obtain ⟨comp, hcomp⟩ := (LinearMap.range restMap).exists_isCompl
    have hcompNe : comp ≠ ⊥ := by
      intro hbot
      have htop : LinearMap.range restMap = ⊤ := by
        have hsup := hcomp.sup_eq_top
        simpa [hbot] using hsup
      exact hlt.ne htop
    obtain ⟨nz, hnzMem, hnzNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcompNe
    obtain ⟨idx, hidx⟩ : ∃ idx : {pt : ι // pt ∈ suppᶜ}, nz idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hnzNe (funext hall)
    let projFunc : ({pt : ι // pt ∈ suppᶜ} → F) →ₗ[F] F :=
      (LinearMap.proj idx).comp ((comp.subtype).comp (Submodule.projectionOnto comp _ hcomp.symm))
    let dualVec : ι → F := fun pt =>
      if hmem : pt ∈ suppᶜ then projFunc (Pi.single ⟨pt, hmem⟩ (1 : F)) else 0
    have hdualNe : dualVec ≠ 0 := by
      intro hzero
      have hdecomp : nz = ∑ sub : {pt : ι // pt ∈ suppᶜ}, nz sub • Pi.single sub (1 : F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hprojNz : projFunc nz = nz idx := by
        simp [projFunc, Submodule.projectionOnto_apply_left hcomp.symm ⟨nz, hnzMem⟩]
      have hprojZero : projFunc nz = 0 := by
        rw [hdecomp, map_sum]
        refine Finset.sum_eq_zero fun sub _ => ?_
        rw [map_smul]
        have hsubZero : projFunc (Pi.single sub (1 : F)) = 0 := by
          have h := congr_fun hzero sub.val
          dsimp only [dualVec] at h
          rw [dif_pos sub.property] at h
          exact h
        rw [hsubZero, smul_zero]
      exact hidx (hprojNz.symm.trans hprojZero)
    have hdualMem : dualVec ∈ dualCode code := by
      intro vec hvec
      have hzeroOut : ∀ pt ∈ (Finset.univ : Finset ι), pt ∉ suppᶜ → dualVec pt * vec pt = 0 := by
        intro pt _ hnot
        dsimp only [dualVec]
        rw [dif_neg hnot, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ suppᶜ) hzeroOut]
      have hattach : ∑ pt ∈ suppᶜ, dualVec pt * vec pt =
          ∑ sub : {pt : ι // pt ∈ suppᶜ},
            vec sub.val * projFunc (Pi.single sub (1 : F)) := by
        rw [← Finset.sum_attach suppᶜ]
        refine Finset.sum_congr rfl fun sub _ => ?_
        dsimp only [dualVec]
        rw [dif_pos sub.property, mul_comm]
      rw [hattach]
      have hdecomp : restMap ⟨vec, hvec⟩ =
          ∑ sub : {pt : ι // pt ∈ suppᶜ}, vec sub.val • Pi.single sub (1 : F) := by
        ext j; simp [restMap, Finset.sum_apply, Pi.single_apply]
      have hsumEq : ∑ sub : {pt : ι // pt ∈ suppᶜ}, vec sub.val * projFunc (Pi.single sub (1 : F)) =
          projFunc (restMap ⟨vec, hvec⟩) := by
        rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun sub _ => by simp
      rw [hsumEq]
      have hmemRange : restMap ⟨vec, hvec⟩ ∈ LinearMap.range restMap := ⟨⟨vec, hvec⟩, rfl⟩
      have hprojZero : Submodule.projectionOnto comp (LinearMap.range restMap) hcomp.symm
          (restMap ⟨vec, hvec⟩) = 0 :=
        Submodule.projectionOnto_apply_right hcomp.symm ⟨restMap ⟨vec, hvec⟩, hmemRange⟩
      simp [projFunc, hprojZero]
    have hsuppSub : codeSupport dualVec ⊆ suppᶜ := by
      intro pt hpt
      rw [mem_codeSupport] at hpt
      by_contra hnot
      dsimp only [dualVec] at hpt
      rw [dif_neg hnot] at hpt
      exact hpt rfl
    have hwtLt : hammingWeight dualVec < dualDist :=
      lt_of_le_of_lt (Finset.card_le_card hsuppSub) hcomplLt
    exact absurd (hdualMin.1 dualVec hdualMem hdualNe) (not_le.mpr hwtLt)
  have hkerEquiv : LinearMap.ker restMap ≃ₗ[F] supportedSubspace code supp :=
    { toFun := fun ⟨⟨vec, hvec⟩, hker⟩ => ⟨vec, ⟨hvec, fun pt hnot => by
        have hmem : pt ∈ suppᶜ := Finset.mem_compl.mpr hnot
        exact congr_fun hker ⟨pt, hmem⟩⟩⟩
      invFun := fun ⟨vec, ⟨hvec, hzero⟩⟩ => ⟨⟨vec, hvec⟩, by
        ext ⟨pt, hmem⟩
        exact hzero pt (Finset.mem_compl.mp hmem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hrk := LinearMap.finrank_range_add_finrank_ker restMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype,
    hkerEquiv.finrank_eq] at hrk
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, mul_one] at hrk
  simpa [add_comm] using hrk

lemma isCompleteDesign_canonicalCodeNine_of_range (hcard : Fintype.card F = 9) {wt : ℕ}
    (hlo : 6 ≤ wt) (hhi : wt ≤ 9) :
    IsCompleteDesign wt (weightShell (canonicalCodeNine F) wt) := by
  classical
  unfold IsCompleteDesign weightShell
  ext supp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  constructor
  · rintro ⟨_, _, _, hwt⟩; exact hwt
  · intro hwt
    have hdualMin : HasMinDist (dualCode (canonicalCodeNine F)) 6 := by
      rw [dualCode_canonicalCodeNine hcard]
      exact hasMinDist_dualSpanNine hcard
    have hcomplCard : suppᶜ.card = 10 - wt := by
      rw [Finset.card_compl, card_projLine_nine hcard, hwt]
    have hdimFull : Module.finrank F (supportedSubspace (canonicalCodeNine F) supp) = wt - 4 := by
      have h := finrank_supportedSubspace hdualMin supp (by omega)
      rw [finrank_canonicalCodeNine hcard, hcomplCard] at h
      omega
    have hdimErase : ∀ pt ∈ supp,
        Module.finrank F (supportedSubspace (canonicalCodeNine F) (supp.erase pt)) = wt - 5 := by
      intro pt hpt
      have heraseCard : (supp.erase pt)ᶜ.card = 11 - wt := by
        rw [Finset.card_compl, card_projLine_nine hcard, Finset.card_erase_of_mem hpt, hwt]
        omega
      have h := finrank_supportedSubspace hdualMin (supp.erase pt) (by omega)
      rw [finrank_canonicalCodeNine hcard, heraseCard] at h
      omega
    let fullSet : Finset (ProjLine F → F) :=
      Finset.univ.filter (fun vec => vec ∈ supportedSubspace (canonicalCodeNine F) supp)
    let subSet : ProjLine F → Finset (ProjLine F → F) := fun pt =>
      Finset.univ.filter (fun vec => vec ∈ supportedSubspace (canonicalCodeNine F) (supp.erase pt))
    have hcardFull : fullSet.card = 9 ^ (wt - 4) := by
      have h := Module.card_eq_pow_finrank (K := F) (V := supportedSubspace (canonicalCodeNine F) supp)
      rw [hcard, hdimFull] at h
      simpa [fullSet, Fintype.card_subtype] using h
    have hcardSub : ∀ pt ∈ supp, (subSet pt).card = 9 ^ (wt - 5) := by
      intro pt hpt
      have h := Module.card_eq_pow_finrank (K := F)
        (V := supportedSubspace (canonicalCodeNine F) (supp.erase pt))
      rw [hcard, hdimErase pt hpt] at h
      simpa [subSet, Fintype.card_subtype] using h
    let unionBad : Finset (ProjLine F → F) :=
      insert 0 (supp.biUnion (fun pt => (subSet pt).erase 0))
    have hbadLt : unionBad.card < fullSet.card := by
      have hzeroMem : ∀ pt ∈ supp, (0 : ProjLine F → F) ∈ subSet pt := fun pt _ => by
        simp [subSet]
      have hleInsert : unionBad.card ≤ 1 + (supp.biUnion (fun pt => (subSet pt).erase 0)).card := by
        calc
          unionBad.card ≤ (supp.biUnion (fun pt => (subSet pt).erase 0)).card + 1 :=
            Finset.card_insert_le _ _
          _ = 1 + (supp.biUnion (fun pt => (subSet pt).erase 0)).card := add_comm _ _
      have hleBiUnion : (supp.biUnion (fun pt => (subSet pt).erase 0)).card ≤
          ∑ pt ∈ supp, ((subSet pt).erase 0).card := Finset.card_biUnion_le
      have hsumEq : ∑ pt ∈ supp, ((subSet pt).erase 0).card = wt * (9 ^ (wt - 5) - 1) := by
        calc
          ∑ pt ∈ supp, ((subSet pt).erase 0).card
              = ∑ _pt ∈ supp, (9 ^ (wt - 5) - 1) := by
                refine Finset.sum_congr rfl fun pt hpt => ?_
                rw [Finset.card_erase_of_mem (hzeroMem pt hpt), hcardSub pt hpt]
          _ = wt * (9 ^ (wt - 5) - 1) := by simp [hwt]
      have hpowPos : 1 ≤ 9 ^ (wt - 5) := Nat.one_le_pow _ _ (by decide)
      have hpowStep : 9 ^ (wt - 4) = 9 * 9 ^ (wt - 5) := by
        rw [show wt - 4 = (wt - 5) + 1 by omega, pow_succ, mul_comm]
      have hstrict : 1 + wt * (9 ^ (wt - 5) - 1) < 9 * 9 ^ (wt - 5) := by
        have hmulSub : wt * (9 ^ (wt - 5) - 1) = wt * 9 ^ (wt - 5) - wt := Nat.mul_sub_one _ _
        have hmulLe : wt * 9 ^ (wt - 5) ≤ 9 * 9 ^ (wt - 5) := Nat.mul_le_mul_right _ hhi
        have hleProd : wt ≤ wt * 9 ^ (wt - 5) := Nat.le_mul_of_pos_right wt (by omega)
        omega
      rw [hcardFull, hpowStep]
      omega
    obtain ⟨vec, hvecFull, hvecNotBad⟩ : ∃ vec ∈ fullSet, vec ∉ unionBad := by
      by_contra hall
      push Not at hall
      have hsub : fullSet ⊆ unionBad := fun vec hvec => hall vec hvec
      have hle := Finset.card_le_card hsub
      omega
    have hvecSup : vec ∈ supportedSubspace (canonicalCodeNine F) supp :=
      (Finset.mem_filter.mp hvecFull).2
    refine ⟨vec, hvecSup.1, ?_, hwt⟩
    ext pt
    rw [mem_codeSupport]
    constructor
    · intro hne
      by_contra hnot
      exact hne (hvecSup.2 pt hnot)
    · intro hpt hzero
      apply hvecNotBad
      by_cases hvZero : vec = 0
      · subst hvZero; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨pt, hpt, ?_⟩)
        refine Finset.mem_erase.mpr ⟨hvZero, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        refine ⟨hvecSup.1, fun q hq => ?_⟩
        by_cases hqp : q = pt
        · subst hqp; exact hzero
        · exact hvecSup.2 q (fun hmem => hq (Finset.mem_erase.mpr ⟨hqp, hmem⟩))

lemma isCompleteDesign_canonicalCodeNine_ten (hcard : Fintype.card F = 9) :
    IsCompleteDesign 10 (weightShell (canonicalCodeNine F) 10) := by
  classical
  obtain ⟨imag, himag⟩ := exists_imag_of_card_nine hcard
  let wit : ProjLine F → F := monomEval 4 0 + imag • monomEval 4 4
  have hwitMem : wit ∈ canonicalCodeNine F :=
    Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hwitSupp : codeSupport wit = Finset.univ := by
    ext pt
    rw [mem_codeSupport]
    simp only [Finset.mem_univ, iff_true]
    cases pt with
    | none =>
        simp only [wit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomEval, OfNat.zero_ne_ofNat,
          ↓reduceIte, zero_add, mul_one]
        intro hz; rw [hz] at himag; simp at himag
    | some elem =>
        simp only [wit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomEval, pow_zero]
        by_cases hz : elem = 0
        · subst hz; simp
        · intro heq
          have hpowEight := pow_eight_eq_one_of_ne_zero hcard hz
          have hpowFourSq : (elem ^ 4 - 1) * (elem ^ 4 + 1) = 0 := by
            linear_combination hpowEight
          have himagNeOne : imag ≠ 1 := by
            intro h; rw [h, one_pow] at himag; exact one_ne_neg_one_of_card_nine hcard himag
          have himagNeNeg : imag ≠ -1 := by
            intro h; rw [h] at himag
            have : (1 : F) = -1 := by linear_combination himag
            exact one_ne_neg_one_of_card_nine hcard this
          rcases mul_eq_zero.mp hpowFourSq with hpos | hneg
          · have hfour : elem ^ 4 = 1 := sub_eq_zero.mp hpos
            rw [hfour, mul_one] at heq
            exact himagNeNeg (by linear_combination heq)
          · have hfour : elem ^ 4 = -1 := by linear_combination hneg
            rw [hfour] at heq
            exact himagNeOne (by linear_combination -heq)
  unfold IsCompleteDesign weightShell
  ext supp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  constructor
  · rintro ⟨_, _, _, hwt⟩; exact hwt
  · intro hwt
    have heqUniv : supp = Finset.univ :=
      Finset.eq_univ_of_card supp (by rw [card_projLine_nine hcard, hwt])
    subst heqUniv
    exact ⟨wit, hwitMem, hwitSupp, hwt⟩

lemma not_isTDesign_canonicalCodeNine_four (hcard : Fintype.card F = 9) :
    ¬ IsTDesign 4 4 (weightShell (canonicalCodeNine F) 4) := by
  classical
  obtain ⟨imag, himag⟩ := exists_imag_of_card_nine hcard
  have honeNeNegOne : (1 : F) ≠ -1 := one_ne_neg_one_of_card_nine hcard
  have himagNeZero : imag ≠ 0 := fun hz => by rw [hz] at himag; simp at himag
  have himagNeOne : imag ≠ 1 := fun h => by
    rw [h, one_pow] at himag; exact honeNeNegOne himag
  let baerSet : Finset (ProjLine F) := {none, some 0, some 1, some (-1)}
  let nonBaerSet : Finset (ProjLine F) := {none, some 0, some 1, some imag}
  have hbaerCard : baerSet.card = 4 := by
    simp [baerSet, honeNeNegOne]
  have hnonBaerCard : nonBaerSet.card = 4 := by
    simp [nonBaerSet, himagNeZero.symm, himagNeOne.symm]
  have hbaerMem : baerSet ∈ weightShell (canonicalCodeNine F) 4 := by
    simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨baerCodeword F, baerCodeword_mem F, codeSupport_baerCodeword hcard, hbaerCard⟩
  have hnonBaerNotMem : nonBaerSet ∉ weightShell (canonicalCodeNine F) 4 := by
    simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro vec hvec hsupp _
    have horth : ∀ dualVec ∈ dualSpanNine F, ∑ pt : ProjLine F, dualVec pt * vec pt = 0 := by
      intro dualVec hdual
      rw [← dualCode_canonicalCodeNine hcard] at hdual
      exact hdual vec hvec
    have hsumFour : ∀ dualVec : ProjLine F → F,
        ∑ pt : ProjLine F, dualVec pt * vec pt =
          dualVec none * vec none + dualVec (some 0) * vec (some 0) +
            dualVec (some 1) * vec (some 1) + dualVec (some imag) * vec (some imag) := by
      intro dualVec
      have hzeroOut : ∀ pt ∈ (Finset.univ : Finset (ProjLine F)),
          pt ∉ nonBaerSet → dualVec pt * vec pt = 0 := by
        intro pt _ hnot
        have hnotSupp : pt ∉ codeSupport vec := by rwa [hsupp]
        have hzero : vec pt = 0 := by simpa [mem_codeSupport] using hnotSupp
        rw [hzero, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ nonBaerSet) hzeroOut]
      simp [nonBaerSet, himagNeZero.symm, himagNeOne.symm, add_assoc]
    have hmOne := horth (monomEval 4 1) (Submodule.subset_span (by simp))
    have hmThree := horth (monomEval 4 3) (Submodule.subset_span (by simp))
    rw [hsumFour] at hmOne hmThree
    simp only [monomEval, pow_one, one_pow, zero_mul, one_mul, zero_add, add_zero,
      OfNat.one_ne_ofNat, (by decide : 3 ≠ 4), ↓reduceIte] at hmOne hmThree
    have hdiff : (imag ^ 3 - imag) * vec (some imag) = 0 := by linear_combination hmThree - hmOne
    have htwo := two_eq_neg_one_of_card_nine hcard
    have hcoeffNe : imag ^ 3 - imag ≠ 0 := by
      have hcalc : imag ^ 3 - imag = imag := by
        calc
          imag ^ 3 - imag = imag * imag ^ 2 - imag := by ring
          _ = imag * (-1) - imag := by rw [himag]
          _ = -(2 : F) * imag := by ring
          _ = imag := by rw [htwo]; ring
      rw [hcalc]; exact himagNeZero
    have hvalZero : vec (some imag) = 0 := (mul_eq_zero.mp hdiff).resolve_left hcoeffNe
    have hmemSupp : some imag ∈ codeSupport vec := by rw [hsupp]; simp [nonBaerSet]
    exact (mem_codeSupport.mp hmemSupp) hvalZero
  intro hdes
  obtain ⟨hcardDes, lam, hlam⟩ := hdes
  have hcountBaer : blockCountContaining (weightShell (canonicalCodeNine F) 4) baerSet = 1 := by
    rw [blockCountContaining_eq]
    have hfilt : (weightShell (canonicalCodeNine F) 4).filter (fun blk => baerSet ⊆ blk) =
        {baerSet} := by
      ext blk
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hblk, hsub⟩
        have hblkCard : blk.card = 4 := hcardDes blk hblk
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      · rintro rfl
        exact ⟨hbaerMem, Finset.Subset.refl _⟩
    rw [hfilt, Finset.card_singleton]
  have hcountNonBaer :
      blockCountContaining (weightShell (canonicalCodeNine F) 4) nonBaerSet = 0 := by
    rw [blockCountContaining_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro blk hblk hsub
    have hblkCard : blk.card = 4 := hcardDes blk hblk
    have heq : nonBaerSet = blk := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hnonBaerNotMem (heq ▸ hblk)
  have hL := hlam baerSet hbaerCard
  have hR := hlam nonBaerSet hnonBaerCard
  omega

lemma not_isTDesign_canonicalCodeNine_five (hcard : Fintype.card F = 9) :
    ¬ IsTDesign 4 5 (weightShell (canonicalCodeNine F) 5) := by
  classical
  let equiv : FieldNine ≃+* F := fieldNineRingEquiv hcard
  let imag : F := equiv imagUnit
  have himag : imag ^ 2 = -1 := by
    calc
      imag ^ 2 = equiv (imagUnit ^ 2) := (map_pow equiv imagUnit 2).symm
      _ = equiv (-1) := by rw [imagUnit_sq]
      _ = -1 := by simp
  have honeNeNegOne : (1 : F) ≠ -1 := one_ne_neg_one_of_card_nine hcard
  have himagNeZero : imag ≠ 0 := fun hz => by rw [hz] at himag; simp at himag
  have himagNeOne : imag ≠ 1 := fun h => by rw [h, one_pow] at himag; exact honeNeNegOne himag
  let baerSet : Finset (ProjLine F) := {none, some 0, some 1, some (-1)}
  let nonBaerSet : Finset (ProjLine F) := {none, some 0, some 1, some imag}
  have hbaerCard : baerSet.card = 4 := by
    simp [baerSet, honeNeNegOne]
  have hnonBaerCard : nonBaerSet.card = 4 := by
    simp [nonBaerSet, himagNeZero.symm, himagNeOne.symm]
  have hcountBaer : blockCountContaining (weightShell (canonicalCodeNine F) 5) baerSet = 0 := by
    rw [blockCountContaining_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro blk hblk hsub
    simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and] at hblk
    obtain ⟨vec, hvec, hsupp, hblkCard⟩ := hblk
    have hsdiffCard : (blk \ baerSet).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hblkCard, hbaerCard]
    obtain ⟨extra, hextraEq⟩ := Finset.card_eq_one.mp hsdiffCard
    have hextraMem : extra ∈ blk \ baerSet := by rw [hextraEq]; simp
    have hextraInBlk : extra ∈ blk := (Finset.mem_sdiff.mp hextraMem).1
    have hextraNotBaer : extra ∉ baerSet := (Finset.mem_sdiff.mp hextraMem).2
    have hblkEq : blk = insert extra baerSet := by
      ext pt
      simp only [Finset.mem_insert]
      constructor
      · intro hpt
        by_cases hmem : pt ∈ baerSet
        · exact Or.inr hmem
        · have hs : pt ∈ blk \ baerSet := Finset.mem_sdiff.mpr ⟨hpt, hmem⟩
          rw [hextraEq, Finset.mem_singleton] at hs
          exact Or.inl hs
      · rintro (rfl | hmem)
        · exact hextraInBlk
        · exact hsub hmem
    let dualWit : ProjLine F → F := monomEval 4 3 - monomEval 4 1
    have hdualMem : dualWit ∈ dualCode (canonicalCodeNine F) := by
      rw [dualCode_canonicalCodeNine hcard]
      exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    have horth := hdualMem vec hvec
    have hzeroOthers : ∀ pt ∈ (Finset.univ : Finset (ProjLine F)),
        pt ≠ extra → dualWit pt * vec pt = 0 := by
      intro pt _ hneExtra
      by_cases hptBaer : pt ∈ baerSet
      · simp only [baerSet, Finset.mem_insert, Finset.mem_singleton] at hptBaer
        rcases hptBaer with rfl | rfl | rfl | rfl
        · simp [dualWit, monomEval]
        · simp [dualWit, monomEval]
        · simp [dualWit, monomEval]
        · have hzero : dualWit (some (-1)) = 0 := by
            simp only [dualWit, Pi.sub_apply, monomEval]; ring
          rw [hzero, zero_mul]
      · have hnotBlk : pt ∉ blk := by
          rw [hblkEq, Finset.mem_insert]
          exact not_or.mpr ⟨hneExtra, hptBaer⟩
        have hnotSupp : pt ∉ codeSupport vec := by rwa [hsupp]
        have hzero : vec pt = 0 := by simpa [mem_codeSupport] using hnotSupp
        rw [hzero, mul_zero]
    rw [Finset.sum_eq_single_of_mem extra (Finset.mem_univ extra) hzeroOthers] at horth
    cases extra with
    | none => exact hextraNotBaer (by simp [baerSet])
    | some elem =>
        have hnotZero : elem ≠ 0 := fun h => hextraNotBaer (by simp [baerSet, h])
        have hnotOne : elem ≠ 1 := fun h => hextraNotBaer (by simp [baerSet, h])
        have hnotNeg : elem ≠ -1 := fun h => hextraNotBaer (by simp [baerSet, h])
        have hdualNe : dualWit (some elem) ≠ 0 := by
          have heq : dualWit (some elem) = elem * (elem - 1) * (elem + 1) := by
            simp only [dualWit, Pi.sub_apply, monomEval]
            ring
          rw [heq]
          exact mul_ne_zero (mul_ne_zero hnotZero (sub_ne_zero.mpr hnotOne))
            (fun h => hnotNeg (by linear_combination h))
        have hvalZero : vec (some elem) = 0 := (mul_eq_zero.mp horth).resolve_left hdualNe
        have hmemSupp : some elem ∈ codeSupport vec := by rw [hsupp]; exact hextraInBlk
        exact (mem_codeSupport.mp hmemSupp) hvalZero
  let fiveWit : ProjLine F → F :=
    monomEval 4 0 + (1 + imag) • monomEval 4 1 + (1 - imag) • monomEval 4 2 +
      (1 - imag) • monomEval 4 3 + (-1 : F) • monomEval 4 4 + (1 + imag) • monomEval 4 6
  have hfiveMem : fiveWit ∈ canonicalCodeNine F :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.add_mem _
              (Submodule.subset_span (by simp))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hfiveSupp : codeSupport fiveWit =
      ({none, some 0, some 1, some imag, some (1 - imag)} : Finset (ProjLine F)) := by
    ext pt
    rw [mem_codeSupport]
    cases pt with
    | none =>
        simp [fiveWit, monomEval]
    | some elem =>
        obtain ⟨pre, rfl⟩ := equiv.surjective elem
        have heval : fiveWit (some (equiv pre)) = equiv (fiveWitPolyNine pre) := by
          simp only [fiveWit, fiveWitPolyNine, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            monomEval, pow_zero, pow_one, map_add, map_sub, map_mul, map_pow, map_one, imag]
          ring
        rw [heval]
        have hneEquiv : equiv (fiveWitPolyNine pre) ≠ 0 ↔ fiveWitPolyNine pre ≠ 0 := by
          constructor
          · intro h hz; exact h (by rw [hz, map_zero])
          · intro h hz; exact h (equiv.injective (by rwa [map_zero]))
        rw [hneEquiv, fiveWitPolyNine_ne_zero_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq,
          false_or]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl (map_zero equiv)
          · exact Or.inr (Or.inl (map_one equiv))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (by simp [imag])))
        · rintro (h | h | h | h)
          · exact Or.inl (equiv.injective (by rwa [map_zero]))
          · exact Or.inr (Or.inl (equiv.injective (by rwa [map_one])))
          · exact Or.inr (Or.inr (Or.inl (equiv.injective h)))
          · exact Or.inr (Or.inr (Or.inr (equiv.injective (by simpa [imag] using h))))
  let fiveBlk : Finset (ProjLine F) := {none, some 0, some 1, some imag, some (1 - imag)}
  have hfiveCard : fiveBlk.card = 5 := by
    have hzeroNeSub : (0 : F) ≠ 1 - imag := fun h => himagNeOne (by linear_combination h)
    have honeNeSub : (1 : F) ≠ 1 - imag := fun h => himagNeZero (by linear_combination h)
    have hisub : imag ≠ 1 - imag := by
      intro h
      have htwo := two_eq_neg_one_of_card_nine hcard
      have heq : imag = -1 := by linear_combination -h + htwo * imag
      rw [heq] at himag; exact honeNeNegOne (by linear_combination himag)
    simp [fiveBlk, himagNeZero.symm, himagNeOne.symm, hzeroNeSub, honeNeSub, hisub]
  have hfiveBlkMem : fiveBlk ∈ weightShell (canonicalCodeNine F) 5 := by
    simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fiveWit, hfiveMem, hfiveSupp, hfiveCard⟩
  have hnonBaerSub : nonBaerSet ⊆ fiveBlk := by
    intro pt hpt
    simp only [nonBaerSet, fiveBlk, Finset.mem_insert, Finset.mem_singleton] at hpt ⊢
    rcases hpt with rfl | rfl | rfl | rfl <;> simp
  have hcountNonBaerPos :
      0 < blockCountContaining (weightShell (canonicalCodeNine F) 5) nonBaerSet := by
    rw [blockCountContaining_eq, Finset.card_pos]
    exact ⟨fiveBlk, Finset.mem_filter.mpr ⟨hfiveBlkMem, hnonBaerSub⟩⟩
  intro hdes
  obtain ⟨_, lam, hlam⟩ := hdes
  have hL := hlam baerSet hbaerCard
  have hR := hlam nonBaerSet hnonBaerCard
  omega

/-- No weight shell of `canonicalCodeNine F` is a nontrivial `4`-design. -/
theorem canonicalCodeNine_no_nontrivial_fourDesign (hcard : Fintype.card F = 9) (wt : ℕ) :
    ¬ IsNontrivialTDesign 4 wt (weightShell (canonicalCodeNine F) wt) := by
  intro ⟨hdes, hne, hnotComp⟩
  by_cases hwZero : wt = 0
  · subst hwZero
    exact hnotComp (isCompleteDesign_weightShell_zero (canonicalCodeNine F))
  · by_cases hwLt : wt < 4
    · have hempty := weightShell_empty_of_lt_minDist (hasMinDist_canonicalCodeNine hcard)
        (by omega) hwLt
      rw [hempty] at hne
      exact Finset.not_nonempty_empty hne
    · by_cases hwFour : wt = 4
      · subst hwFour
        exact not_isTDesign_canonicalCodeNine_four hcard hdes
      · by_cases hwFive : wt = 5
        · subst hwFive
          exact not_isTDesign_canonicalCodeNine_five hcard hdes
        · by_cases hwLeNine : wt ≤ 9
          · exact hnotComp (isCompleteDesign_canonicalCodeNine_of_range hcard (by omega) hwLeNine)
          · by_cases hwTen : wt = 10
            · subst hwTen
              exact hnotComp (isCompleteDesign_canonicalCodeNine_ten hcard)
            · have hgt : Fintype.card (ProjLine F) < wt := by
                rw [card_projLine_nine hcard]; omega
              have hempty := weightShell_empty_of_card_lt (canonicalCodeNine F) hgt
              rw [hempty] at hne
              exact Finset.not_nonempty_empty hne

end NoFourDesignsPrimal

section NoFourDesignsDual

variable {F : Type*} [Field F] [Fintype F]

/-- Elementary symmetric sum of pairwise products `e_2(pts)` on a finite subset `pts : Finset K`. -/
def sumPairProd {K : Type*} [CommRing K] (pts : Finset K) : K :=
  ∑ pair ∈ pts.powersetCard 2, ∏ val ∈ pair, val

private lemma sumPairProd_insert {K : Type*} [CommRing K] [DecidableEq K]
    (elem : K) (pts : Finset K) (hnot : elem ∉ pts) :
    sumPairProd (insert elem pts) = sumPairProd pts + elem * ∑ val ∈ pts, val := by
  unfold sumPairProd
  rw [Finset.powersetCard_succ_insert hnot, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · rw [Finset.powersetCard_one, Finset.sum_map]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun val hval => ?_
      have hne : elem ≠ val := fun heq => hnot (heq ▸ hval)
      change ∏ x ∈ insert elem {val}, x = elem * val
      rw [Finset.prod_insert (by simp [hne]), Finset.prod_singleton]
    · intro left hleft right hright heq
      have hleftNot : elem ∉ left := fun h => hnot ((Finset.mem_powersetCard.mp hleft).1 h)
      have hrightNot : elem ∉ right := fun h => hnot ((Finset.mem_powersetCard.mp hright).1 h)
      have h := congr_arg (fun s => Finset.erase s elem) heq
      simpa [Finset.erase_insert hleftNot, Finset.erase_insert hrightNot] using h
  · rw [Finset.disjoint_left]
    intro pair hpair hmemImg
    obtain ⟨sub, _, rfl⟩ := Finset.mem_image.mp hmemImg
    exact hnot ((Finset.mem_powersetCard.mp hpair).1 (Finset.mem_insert_self elem sub))

private lemma sumPairProd_four {K : Type*} [CommRing K] [DecidableEq K]
    (a b c d : K) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sumPairProd ({a, b, c, d} : Finset K) = a * b + a * c + a * d + b * c + b * d + c * d := by
  have haNot : a ∉ ({b, c, d} : Finset K) := by simp [hab, hac, had]
  have hbNot : b ∉ ({c, d} : Finset K) := by simp [hbc, hbd]
  have hcNot : c ∉ ({d} : Finset K) := by simp [hcd]
  rw [sumPairProd_insert a _ haNot, sumPairProd_insert b _ hbNot, sumPairProd_insert c _ hcNot]
  have hdZero : sumPairProd ({d} : Finset K) = 0 := by
    unfold sumPairProd
    have hempty : ({d} : Finset K).powersetCard 2 = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simp
    rw [hempty, Finset.sum_empty]
  rw [hdZero, Finset.sum_insert hbNot, Finset.sum_insert hcNot, Finset.sum_singleton]
  ring

private lemma cubic_vanishing_four_coeff_zero {K : Type*} [Field K]
    (a b c d : K) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (cThree cTwo cOne cZero : K)
    (ha : cThree * a ^ 3 + cTwo * a ^ 2 + cOne * a + cZero = 0)
    (hb : cThree * b ^ 3 + cTwo * b ^ 2 + cOne * b + cZero = 0)
    (hc : cThree * c ^ 3 + cTwo * c ^ 2 + cOne * c + cZero = 0)
    (hd : cThree * d ^ 3 + cTwo * d ^ 2 + cOne * d + cZero = 0) :
    cTwo = 0 := by
  have hqb : cThree * (b ^ 2 + b * a + a ^ 2) + cTwo * (b + a) + cOne = 0 := by
    have hmul : (b - a) * (cThree * (b ^ 2 + b * a + a ^ 2) + cTwo * (b + a) + cOne) = 0 := by
      linear_combination hb - ha
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab.symm)
  have hqc : cThree * (c ^ 2 + c * a + a ^ 2) + cTwo * (c + a) + cOne = 0 := by
    have hmul : (c - a) * (cThree * (c ^ 2 + c * a + a ^ 2) + cTwo * (c + a) + cOne) = 0 := by
      linear_combination hc - ha
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hac.symm)
  have hqd : cThree * (d ^ 2 + d * a + a ^ 2) + cTwo * (d + a) + cOne = 0 := by
    have hmul : (d - a) * (cThree * (d ^ 2 + d * a + a ^ 2) + cTwo * (d + a) + cOne) = 0 := by
      linear_combination hd - ha
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr had.symm)
  have hrc : cThree * (c + b + a) + cTwo = 0 := by
    have hmul : (c - b) * (cThree * (c + b + a) + cTwo) = 0 := by linear_combination hqc - hqb
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hbc.symm)
  have hrd : cThree * (d + b + a) + cTwo = 0 := by
    have hmul : (d - b) * (cThree * (d + b + a) + cTwo) = 0 := by linear_combination hqd - hqb
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hbd.symm)
  have hthreeZero : cThree = 0 := by
    have hmul : (d - c) * cThree = 0 := by linear_combination hrd - hrc
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hcd.symm)
  linear_combination hrc - (c + b + a) * hthreeZero

/-- Characterization of weight-`6` blocks of `dualSpanNine F` containing `∞`: a `6`-subset
`supp = (zFin.image some)ᶜ` (`|zFin| = 4`) belongs to `weightShell (dualSpanNine F) 6` iff
`sumPairProd zFin = 0`. -/
lemma mem_weightShell_dualSpanNine_six_iff [DecidableEq F] (hcard : Fintype.card F = 9)
    (zFin : Finset F) (hzCard : zFin.card = 4) :
    (zFin.image (some : F → ProjLine F))ᶜ ∈ weightShell (dualSpanNine F) 6 ↔
      sumPairProd zFin = 0 := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hzCard
  have hpairEq := sumPairProd_four a b c d hab hac had hbc hbd hcd
  have hsuppCard : (({a, b, c, d} : Finset F).image (some : F → ProjLine F))ᶜ.card = 6 := by
    rw [Finset.card_compl, card_projLine_nine hcard,
      Finset.card_image_of_injective _ (Option.some_injective F)]
    simp [hab, hac, had, hbc, hbd, hcd]
  simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨vec, hvec, hsupp, _⟩
    obtain ⟨coeffZero, coeffOne, coeffThree, coeffFour, rfl⟩ := (mem_dualSpanNine_iff vec).mp hvec
    have hnoneMem : (none : ProjLine F) ∈
        (({a, b, c, d} : Finset F).image (some : F → ProjLine F))ᶜ := by
      simp
    have hnoneNe : coeffFour ≠ 0 := by
      have hmem : (none : ProjLine F) ∈ codeSupport
          (coeffZero • monomEval (F := F) 4 0 + coeffOne • monomEval 4 1 +
            coeffThree • monomEval 4 3 + coeffFour • monomEval 4 4) := by
        rw [hsupp]; exact hnoneMem
      simpa [mem_codeSupport, monomEval] using hmem
    have hzeroAt : ∀ root : F, root ∈ ({a, b, c, d} : Finset F) →
        root ^ 4 + (coeffFour⁻¹ * coeffThree) * root ^ 3 +
          (coeffFour⁻¹ * coeffOne) * root + (coeffFour⁻¹ * coeffZero) = 0 := by
      intro root hroot
      have hnotMem : (some root : ProjLine F) ∉
          (({a, b, c, d} : Finset F).image (some : F → ProjLine F))ᶜ := by
        simp only [Finset.mem_compl, Finset.mem_image, not_not]
        exact ⟨root, hroot, rfl⟩
      have hnotSupp : (some root : ProjLine F) ∉ codeSupport
          (coeffZero • monomEval (F := F) 4 0 + coeffOne • monomEval 4 1 +
            coeffThree • monomEval 4 3 + coeffFour • monomEval 4 4) := by
        rwa [hsupp]
      have hvalZero : coeffZero + coeffOne * root + coeffThree * root ^ 3 +
          coeffFour * root ^ 4 = 0 := by
        simpa [mem_codeSupport, monomEval] using hnotSupp
      calc
        root ^ 4 + (coeffFour⁻¹ * coeffThree) * root ^ 3 +
            (coeffFour⁻¹ * coeffOne) * root + (coeffFour⁻¹ * coeffZero)
            = coeffFour⁻¹ * (coeffZero + coeffOne * root + coeffThree * root ^ 3 +
                coeffFour * root ^ 4) := by
              field_simp [hnoneNe]; ring
        _ = 0 := by rw [hvalZero, mul_zero]
    have hsubRoot : ∀ root : F, root ∈ ({a, b, c, d} : Finset F) →
        (coeffFour⁻¹ * coeffThree + (a + b + c + d)) * root ^ 3 +
        (-(a * b + a * c + a * d + b * c + b * d + c * d)) * root ^ 2 +
        (coeffFour⁻¹ * coeffOne + (a * b * c + a * b * d + a * c * d + b * c * d)) * root +
        (coeffFour⁻¹ * coeffZero - a * b * c * d) = 0 := by
      intro root hroot
      have hprodZero : (root - a) * (root - b) * (root - c) * (root - d) = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hroot
        rcases hroot with rfl | rfl | rfl | rfl <;> ring
      linear_combination hzeroAt root hroot - hprodZero
    have hnegZero := cubic_vanishing_four_coeff_zero a b c d hab hac had hbc hbd hcd
      (coeffFour⁻¹ * coeffThree + (a + b + c + d))
      (-(a * b + a * c + a * d + b * c + b * d + c * d))
      (coeffFour⁻¹ * coeffOne + (a * b * c + a * b * d + a * c * d + b * c * d))
      (coeffFour⁻¹ * coeffZero - a * b * c * d)
      (hsubRoot a (by simp)) (hsubRoot b (by simp)) (hsubRoot c (by simp)) (hsubRoot d (by simp))
    rw [hpairEq]
    linear_combination -hnegZero
  · intro hpairZero
    rw [hpairEq] at hpairZero
    let vec : ProjLine F → F :=
      (a * b * c * d) • monomEval 4 0 +
        (-(a * b * c + a * b * d + a * c * d + b * c * d)) • monomEval 4 1 +
        (-(a + b + c + d)) • monomEval 4 3 +
        (1 : F) • monomEval 4 4
    have hvecMem : vec ∈ dualSpanNine F :=
      (mem_dualSpanNine_iff vec).mpr ⟨_, _, _, _, rfl⟩
    refine ⟨vec, hvecMem, ?_, hsuppCard⟩
    ext pt
    rw [mem_codeSupport, Finset.mem_compl, Finset.mem_image]
    cases pt with
    | none =>
        simp [vec, monomEval]
    | some elem =>
        have heval : vec (some elem) = (elem - a) * (elem - b) * (elem - c) * (elem - d) := by
          simp only [vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomEval, pow_zero, pow_one]
          linear_combination -(elem ^ 2) * hpairZero
        rw [heval]
        simp only [Option.some.injEq, exists_eq_right, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        constructor
        · intro hne
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; subst h; simp at hne
          · intro h; subst h; simp at hne
          · intro h; subst h; simp at hne
          · intro h; subst h; simp at hne
        · rintro ⟨haNe, hbNe, hcNe, hdNe⟩
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr haNe) (sub_ne_zero.mpr hbNe))
            (sub_ne_zero.mpr hcNe)) (sub_ne_zero.mpr hdNe)

lemma isCompleteDesign_dualSpanNine_eight (hcard : Fintype.card F = 9) :
    IsCompleteDesign 8 (weightShell (dualSpanNine F) 8) := by
  classical
  obtain ⟨imag, himag⟩ := exists_imag_of_card_nine hcard
  have hthree := three_eq_zero_of_card_nine hcard
  let wit : ProjLine F → F := monomEval 4 3 - (1 + imag) • monomEval 4 1
  have hwitMem : wit ∈ dualSpanNine F :=
    Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hwitSupp : codeSupport wit = ({none, some (0 : F)} : Finset (ProjLine F))ᶜ := by
    ext pt
    rw [mem_codeSupport, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    cases pt with
    | none => simp [wit, monomEval]
    | some elem =>
        simp only [wit, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monomEval, pow_one,
          Option.some.injEq, reduceCtorEq, false_or]
        constructor
        · intro hne hz; subst hz; simp at hne
        · intro hne hzero
          have hfac : elem * (elem ^ 2 - (1 + imag)) = 0 := by linear_combination hzero
          have hsq : elem ^ 2 = 1 + imag := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
          have hpowEight := pow_eight_eq_one_of_ne_zero hcard hne
          have hsqImg : (1 + imag) ^ 2 = -imag := by linear_combination himag + imag * hthree
          have hfourImg : (1 + imag) ^ 4 = -1 := by
            calc
              (1 + imag) ^ 4 = ((1 + imag) ^ 2) ^ 2 := by ring
              _ = (-imag) ^ 2 := by rw [hsqImg]
              _ = -1 := by linear_combination himag
          have hcontra : (1 : F) = -1 := by
            calc
              (1 : F) = elem ^ 8 := hpowEight.symm
              _ = (elem ^ 2) ^ 4 := by ring
              _ = (1 + imag) ^ 4 := by rw [hsq]
              _ = -1 := hfourImg
          exact one_ne_neg_one_of_card_nine hcard hcontra
  unfold IsCompleteDesign weightShell
  ext supp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  constructor
  · rintro ⟨_, _, _, hwt⟩; exact hwt
  · intro hwt
    have hcomplCard : suppᶜ.card = 2 := by
      rw [Finset.card_compl, card_projLine_nine hcard, hwt]
    obtain ⟨ptA, ptB, hab, hcomplEq⟩ := Finset.card_eq_two.mp hcomplCard
    obtain ⟨elem, hA, hB⟩ := pgl_two_transitive ptA ptB hab
    let act := canonicalPglActionNine hcard
    refine ⟨act.act elem wit, isPglInvariant_dualSpanNine hcard elem hwitMem, ?_, hwt⟩
    rw [codeSupport_pglAction, hwitSupp]
    ext pt
    simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨pre, hpre, rfl⟩
      by_contra hnotSupp
      have hmemCompl : pglMobiusHom elem pre ∈ suppᶜ := Finset.mem_compl.mpr hnotSupp
      rw [hcomplEq, Finset.mem_insert, Finset.mem_singleton] at hmemCompl
      rcases hmemCompl with hEqA | hEqB
      · have hpreNone : pre = none := by
          have h := congr_arg (pglMobiusAct elem⁻¹) (hEqA.trans hA.symm)
          simpa [pglMobiusAct] using h
        exact hpre (Or.inl hpreNone)
      · have hpreZero : pre = some 0 := by
          have h := congr_arg (pglMobiusAct elem⁻¹) (hEqB.trans hB.symm)
          simpa [pglMobiusAct] using h
        exact hpre (Or.inr hpreZero)
    · intro hpt
      refine ⟨pglMobiusAct elem⁻¹ pt, ?_, pglMobiusAct_mul_inv elem pt⟩
      rintro (hNone | hZero)
      · have hptA : pt = ptA := by
          have h := congr_arg (pglMobiusAct elem) hNone
          simpa [hA] using h
        have hmemCompl : pt ∈ suppᶜ := by rw [hcomplEq, hptA]; simp
        exact Finset.mem_compl.mp hmemCompl hpt
      · have hptB : pt = ptB := by
          have h := congr_arg (pglMobiusAct elem) hZero
          simpa [hB] using h
        have hmemCompl : pt ∈ suppᶜ := by rw [hcomplEq, hptB]; simp
        exact Finset.mem_compl.mp hmemCompl hpt

lemma isCompleteDesign_dualSpanNine_nine (hcard : Fintype.card F = 9) :
    IsCompleteDesign 9 (weightShell (dualSpanNine F) 9) := by
  classical
  obtain ⟨imag, himag⟩ := exists_imag_of_card_nine hcard
  have htwo := two_eq_neg_one_of_card_nine hcard
  let wit : ProjLine F → F := monomEval 4 3 + monomEval 4 1 + imag • monomEval 4 0
  have hwitMem : wit ∈ dualSpanNine F :=
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hwitSupp : codeSupport wit = ({none} : Finset (ProjLine F))ᶜ := by
    ext pt
    rw [mem_codeSupport, Finset.mem_compl, Finset.mem_singleton]
    cases pt with
    | none => simp [wit, monomEval]
    | some elem =>
        simp only [wit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomEval, pow_one, pow_zero,
          mul_one, reduceCtorEq, not_false_eq_true, iff_true]
        intro hzero
        have himagEq : imag = -(elem ^ 3 + elem) := by linear_combination hzero
        have himagCube : imag ^ 3 = imag := by
          calc
            imag ^ 3 = (-(elem ^ 3 + elem)) ^ 3 := by rw [himagEq]
            _ = -((elem ^ 3 + elem) ^ 3) := by ring
            _ = -((elem ^ 3) ^ 3 + elem ^ 3) := by rw [add_pow_three_of_card_nine hcard]
            _ = -(elem ^ 9 + elem ^ 3) := by ring
            _ = -(elem + elem ^ 3) := by rw [pow_nine_eq_self hcard]
            _ = -(elem ^ 3 + elem) := by ring
            _ = imag := himagEq.symm
        have himagZero : imag = 0 := by
          calc
            imag = -(2 : F) * imag := by rw [htwo]; ring
            _ = imag * (-1) - imag := by ring
            _ = imag * imag ^ 2 - imag := by rw [himag]
            _ = imag ^ 3 - imag := by ring
            _ = 0 := by rw [himagCube, sub_self]
        rw [himagZero] at himag; simp at himag
  unfold IsCompleteDesign weightShell
  ext supp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  constructor
  · rintro ⟨_, _, _, hwt⟩; exact hwt
  · intro hwt
    have hcomplCard : suppᶜ.card = 1 := by
      rw [Finset.card_compl, card_projLine_nine hcard, hwt]
    obtain ⟨ptA, hcomplEq⟩ := Finset.card_eq_one.mp hcomplCard
    let elem : PGLTwo F := Matrix.ProjGenLinGroup.mk (glToPoint ptA)
    have hA : pglMobiusAct elem none = ptA := mobiusAct_glToPoint_none ptA
    let act := canonicalPglActionNine hcard
    refine ⟨act.act elem wit, isPglInvariant_dualSpanNine hcard elem hwitMem, ?_, hwt⟩
    rw [codeSupport_pglAction, hwitSupp]
    ext pt
    simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_singleton, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨pre, hpre, rfl⟩
      by_contra hnotSupp
      have hmemCompl : pglMobiusHom elem pre ∈ suppᶜ := Finset.mem_compl.mpr hnotSupp
      rw [hcomplEq, Finset.mem_singleton] at hmemCompl
      have hpreNone : pre = none := by
        have h := congr_arg (pglMobiusAct elem⁻¹) (hmemCompl.trans hA.symm)
        simpa [pglMobiusAct] using h
      exact hpre hpreNone
    · intro hpt
      refine ⟨pglMobiusAct elem⁻¹ pt, ?_, pglMobiusAct_mul_inv elem pt⟩
      intro hNone
      have hptA : pt = ptA := by
        have h := congr_arg (pglMobiusAct elem) hNone
        simpa [hA] using h
      have hmemCompl : pt ∈ suppᶜ := by rw [hcomplEq, hptA]; simp
      exact Finset.mem_compl.mp hmemCompl hpt

lemma isCompleteDesign_dualSpanNine_ten (hcard : Fintype.card F = 9) :
    IsCompleteDesign 10 (weightShell (dualSpanNine F) 10) := by
  classical
  obtain ⟨imag, himag⟩ := exists_imag_of_card_nine hcard
  let wit : ProjLine F → F := monomEval 4 0 + imag • monomEval 4 4
  have hwitMem : wit ∈ dualSpanNine F :=
    Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hwitSupp : codeSupport wit = Finset.univ := by
    ext pt
    rw [mem_codeSupport]
    simp only [Finset.mem_univ, iff_true]
    cases pt with
    | none =>
        simp only [wit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomEval, OfNat.zero_ne_ofNat,
          ↓reduceIte, zero_add, mul_one]
        intro hz; rw [hz] at himag; simp at himag
    | some elem =>
        simp only [wit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomEval, pow_zero]
        by_cases hz : elem = 0
        · subst hz; simp
        · intro heq
          have hpowEight := pow_eight_eq_one_of_ne_zero hcard hz
          have hpowFourSq : (elem ^ 4 - 1) * (elem ^ 4 + 1) = 0 := by
            linear_combination hpowEight
          have himagNeOne : imag ≠ 1 := by
            intro h; rw [h, one_pow] at himag; exact one_ne_neg_one_of_card_nine hcard himag
          have himagNeNeg : imag ≠ -1 := by
            intro h; rw [h] at himag
            exact one_ne_neg_one_of_card_nine hcard (by linear_combination himag)
          rcases mul_eq_zero.mp hpowFourSq with hpos | hneg
          · have hfour : elem ^ 4 = 1 := sub_eq_zero.mp hpos
            rw [hfour, mul_one] at heq
            exact himagNeNeg (by linear_combination heq)
          · have hfour : elem ^ 4 = -1 := by linear_combination hneg
            rw [hfour] at heq
            exact himagNeOne (by linear_combination -heq)
  unfold IsCompleteDesign weightShell
  ext supp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  constructor
  · rintro ⟨_, _, _, hwt⟩; exact hwt
  · intro hwt
    have heqUniv : supp = Finset.univ :=
      Finset.eq_univ_of_card supp (by rw [card_projLine_nine hcard, hwt])
    subst heqUniv
    exact ⟨wit, hwitMem, hwitSupp, hwt⟩

private lemma count_baer_complements_fieldNine :
    ((({⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩} : Finset FieldNine).powersetCard 4).filter
      (fun zFin => sumPairProd zFin = 0)).card = 3 := by
  decide

private lemma count_nonBaer_complements_fieldNine :
    ((({⟨2, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩} : Finset FieldNine).powersetCard 4).filter
      (fun zFin => sumPairProd zFin = 0)).card = 2 := by
  decide

private lemma blockCount_dualSpanNine_six_eq [DecidableEq F] (hcard : Fintype.card F = 9)
    (finPts : Finset F) :
    blockCountContaining (weightShell (dualSpanNine F) 6)
        (insert (none : ProjLine F) (finPts.image some)) =
      ((finPtsᶜ.powersetCard 4).filter (fun zFin => sumPairProd zFin = 0)).card := by
  rw [blockCountContaining_eq]
  refine Finset.card_bij (fun blk _ => Finset.univ.filter (fun elem : F => (some elem : ProjLine F) ∉ blk))
    ?_ ?_ ?_
  · intro blk hblk
    obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp hblk
    have hblkCard : blk.card = 6 := by
      simp only [weightShell, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨_, _, _, hc⟩ := hmem
      exact hc
    have hnoneInBlk : (none : ProjLine F) ∈ blk := hsub (Finset.mem_insert_self _ _)
    let zFin : Finset F := Finset.univ.filter (fun elem : F => (some elem : ProjLine F) ∉ blk)
    have hcomplEq : blkᶜ = zFin.image some := by
      ext pt
      cases pt with
      | none =>
          simp [hnoneInBlk]
      | some elem =>
          simp [zFin]
    have hzCard : zFin.card = 4 := by
      have hcardC : blkᶜ.card = 4 := by
        rw [Finset.card_compl, card_projLine_nine hcard, hblkCard]
      rw [hcomplEq, Finset.card_image_of_injective _ (Option.some_injective F)] at hcardC
      exact hcardC
    have hzSub : zFin ⊆ finPtsᶜ := by
      intro elem helem
      rw [Finset.mem_compl]
      intro hmemFin
      have hsomeInBlk : (some elem : ProjLine F) ∈ blk :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hmemFin))
      exact (Finset.mem_filter.mp helem).2 hsomeInBlk
    have hblkEq : blk = (zFin.image some)ᶜ := by rw [← hcomplEq, compl_compl]
    have hpairZero : sumPairProd zFin = 0 := by
      rw [hblkEq] at hmem
      exact (mem_weightShell_dualSpanNine_six_iff hcard zFin hzCard).mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hzSub, hzCard⟩, hpairZero⟩
  · intro blkLeft hLeft blkRight hRight heq
    have hnoneLeft : (none : ProjLine F) ∈ blkLeft :=
      (Finset.mem_filter.mp hLeft).2 (Finset.mem_insert_self _ _)
    have hnoneRight : (none : ProjLine F) ∈ blkRight :=
      (Finset.mem_filter.mp hRight).2 (Finset.mem_insert_self _ _)
    have hcomplEq : blkLeftᶜ = blkRightᶜ := by
      ext pt
      cases pt with
      | none => simp [hnoneLeft, hnoneRight]
      | some elem =>
          have h := Finset.ext_iff.mp heq elem
          simpa using h
    exact compl_inj_iff.mp hcomplEq
  · intro zFin hzFin
    obtain ⟨hpow, hpairZero⟩ := Finset.mem_filter.mp hzFin
    obtain ⟨hzSub, hzCard⟩ := Finset.mem_powersetCard.mp hpow
    refine ⟨(zFin.image some)ᶜ, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact (mem_weightShell_dualSpanNine_six_iff hcard zFin hzCard).mpr hpairZero
      · intro pt hpt
        rw [Finset.mem_compl]
        simp only [Finset.mem_insert, Finset.mem_image] at hpt
        rcases hpt with rfl | ⟨elem, helem, rfl⟩
        · simp
        · intro hmemImg
          obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hmemImg
          have hEq : z = elem := Option.some.inj hzeq
          subst hEq
          exact Finset.mem_compl.mp (hzSub hz) helem
    · ext elem
      simp

lemma not_isTDesign_dualSpanNine_six (hcard : Fintype.card F = 9) :
    ¬ IsTDesign 4 6 (weightShell (dualSpanNine F) 6) := by
  classical
  let equiv : FieldNine ≃+* F := fieldNineRingEquiv hcard
  have hsumPairMap : ∀ s : Finset FieldNine,
      sumPairProd (s.image equiv) = equiv (sumPairProd s) := by
    intro s
    unfold sumPairProd
    rw [map_sum]
    refine (Finset.sum_bij (fun pair _ => pair.image equiv) ?_ ?_ ?_ ?_).symm
    · intro pair hpair
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hpair
      exact Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image hsub, by
        rw [Finset.card_image_of_injective _ equiv.injective, hc]⟩
    · intro left _ right _ heq
      ext x
      have h := Finset.ext_iff.mp heq (equiv x)
      simpa [equiv.injective.eq_iff] using h
    · intro pair hpair
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hpair
      refine ⟨pair.preimage equiv (fun _ _ _ _ h => equiv.injective h), ?_, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          have hmem := hsub (Finset.mem_preimage.mp hx)
          obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hmem
          have : y = x := equiv.injective hyEq
          rwa [← this]
        · have himg : (pair.preimage equiv (fun _ _ _ _ h => equiv.injective h)).image equiv = pair := by
            ext y
            constructor
            · rintro hmem
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
              exact Finset.mem_preimage.mp hx
            · intro hy
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hy)
              exact Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr hy)
          rw [← Finset.card_image_of_injective _ equiv.injective, himg, hc]
      · ext y
        constructor
        · intro hmem
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
          exact Finset.mem_preimage.mp hx
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hy)
          exact Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr hy)
    · intro pair _
      rw [Finset.prod_image (fun _ _ _ _ h => equiv.injective h), map_prod]
  have hcountTransport : ∀ base : Finset FieldNine,
      (((base.image equiv).powersetCard 4).filter (fun zFin => sumPairProd zFin = 0)).card =
        ((base.powersetCard 4).filter (fun zFin => sumPairProd zFin = 0)).card := by
    intro base
    refine (Finset.card_bij (fun zFin _ => zFin.image equiv) ?_ ?_ ?_).symm
    · intro zFin hzFin
      obtain ⟨hpow, hzero⟩ := Finset.mem_filter.mp hzFin
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hpow
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image hsub, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ equiv.injective, hc]
      · rw [hsumPairMap, hzero, map_zero]
    · intro left _ right _ heq
      ext x
      have h := Finset.ext_iff.mp heq (equiv x)
      simpa [equiv.injective.eq_iff] using h
    · intro zFin hzFin
      obtain ⟨hpow, hzero⟩ := Finset.mem_filter.mp hzFin
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hpow
      let pre : Finset FieldNine := zFin.preimage equiv (fun _ _ _ _ h => equiv.injective h)
      have himg : pre.image equiv = zFin := by
        ext y
        constructor
        · intro hmem
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
          exact Finset.mem_preimage.mp hx
        · intro hy
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hsub hy)
          exact Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr hy)
      refine ⟨pre, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, himg⟩
      · intro x hx
        obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp (hsub (Finset.mem_preimage.mp hx))
        have : y = x := equiv.injective hyEq
        rwa [← this]
      · rw [← Finset.card_image_of_injective _ equiv.injective, himg, hc]
      · apply equiv.injective
        rw [map_zero, ← hsumPairMap, himg, hzero]
  let baerBase : Finset FieldNine := {⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩}
  let nonBaerBase : Finset FieldNine := {⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩}
  have hbaerComp : baerBaseᶜ = ({⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩} : Finset FieldNine) := by
    decide
  have hnonBaerComp : nonBaerBaseᶜ =
      ({⟨2, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩} : Finset FieldNine) := by
    decide
  have hcomplImg : ∀ s : Finset FieldNine, (s.image equiv)ᶜ = sᶜ.image equiv := by
    intro s
    ext y
    obtain ⟨x, rfl⟩ := equiv.surjective y
    simp [equiv.injective.eq_iff]
  let baerFin : Finset F := baerBase.image equiv
  let nonBaerFin : Finset F := nonBaerBase.image equiv
  have hbaerFinCard : baerFin.card = 3 := by
    rw [Finset.card_image_of_injective _ equiv.injective]; decide
  have hnonBaerFinCard : nonBaerFin.card = 3 := by
    rw [Finset.card_image_of_injective _ equiv.injective]; decide
  let baerFour : Finset (ProjLine F) := insert none (baerFin.image some)
  let nonBaerFour : Finset (ProjLine F) := insert none (nonBaerFin.image some)
  have hbaerFourCard : baerFour.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective F), hbaerFinCard]
  have hnonBaerFourCard : nonBaerFour.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective F), hnonBaerFinCard]
  have hcountBaer : blockCountContaining (weightShell (dualSpanNine F) 6) baerFour = 3 := by
    rw [blockCount_dualSpanNine_six_eq hcard baerFin, hcomplImg, hcountTransport,
      hbaerComp, count_baer_complements_fieldNine]
  have hcountNonBaer : blockCountContaining (weightShell (dualSpanNine F) 6) nonBaerFour = 2 := by
    rw [blockCount_dualSpanNine_six_eq hcard nonBaerFin, hcomplImg, hcountTransport,
      hnonBaerComp, count_nonBaer_complements_fieldNine]
  intro hdes
  obtain ⟨_, lam, hlam⟩ := hdes
  have hL := hlam baerFour hbaerFourCard
  have hR := hlam nonBaerFour hnonBaerFourCard
  omega

/-- No weight shell of `dualCode (canonicalCodeNine F)` is a nontrivial `4`-design. -/
theorem dualCode_canonicalCodeNine_no_nontrivial_fourDesign (hcard : Fintype.card F = 9) (wt : ℕ) :
    ¬ IsNontrivialTDesign 4 wt (weightShell (dualCode (canonicalCodeNine F)) wt) := by
  rw [dualCode_canonicalCodeNine hcard]
  intro ⟨hdes, hne, hnotComp⟩
  by_cases hwZero : wt = 0
  · subst hwZero
    exact hnotComp (isCompleteDesign_weightShell_zero (dualSpanNine F))
  · by_cases hwLt : wt < 6
    · have hempty := weightShell_empty_of_lt_minDist (hasMinDist_dualSpanNine hcard)
        (by omega) hwLt
      rw [hempty] at hne
      exact Finset.not_nonempty_empty hne
    · by_cases hwSix : wt = 6
      · subst hwSix
        exact not_isTDesign_dualSpanNine_six hcard hdes
      · by_cases hwSeven : wt = 7
        · subst hwSeven
          rw [weightShell_dualSpanNine_seven_empty hcard] at hne
          exact Finset.not_nonempty_empty hne
        · by_cases hwEight : wt = 8
          · subst hwEight
            exact hnotComp (isCompleteDesign_dualSpanNine_eight hcard)
          · by_cases hwNine : wt = 9
            · subst hwNine
              exact hnotComp (isCompleteDesign_dualSpanNine_nine hcard)
            · by_cases hwTen : wt = 10
              · subst hwTen
                exact hnotComp (isCompleteDesign_dualSpanNine_ten hcard)
              · have hgt : Fintype.card (ProjLine F) < wt := by
                  rw [card_projLine_nine hcard]; omega
                have hempty := weightShell_empty_of_card_lt (dualSpanNine F) hgt
                rw [hempty] at hne
                exact Finset.not_nonempty_empty hne

end NoFourDesignsDual

end OddNearMdsPglCodes
