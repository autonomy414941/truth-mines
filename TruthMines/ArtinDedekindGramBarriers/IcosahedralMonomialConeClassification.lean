import TruthMines.ArtinDedekindGramBarriers.GaloisGramAndIcosahedralBarriers

/-!
# Complete Subgroup and Monomial-Cone Classification for `alternatingGroup (Fin 5)`

This module establishes the full group-theoretic characterization of the monomial, permutation, and
cyclic character cones of `A₅ = alternatingGroup (Fin 5)`, bridging the 17-row multiplicity matrix
`a5MonomialMult` and arbitrary pairs `(H : Subgroup (alternatingGroup (Fin 5)), φ : H →* ℂˣ)`:

1. **Burnside completeness and regular-character decomposition on `A₅`**
   (`a5_burnside_degree_sq_sum`, `a5_regularChar_eq_sum_degree_mul_irrep`):
   `1² + 3² + 3² + 4² + 5² = 60 = Fintype.card (alternatingGroup (Fin 5))`, identifying
   `regularChar (alternatingGroup (Fin 5))` pointwise with `∑ i : Fin 5, d_i χ_i`.
2. **Booker's 7-generator theorem for the `A₅` monomial cone**
   (`a5BookerGenerators`, `a5MonomialMult_eq_booker_sum`,
   `isA5MonomialNonneg_iff_bookerGenerators`):
   every one of the 17 rows of `a5MonomialMult` is an explicit non-negative integer combination of
   Booker's 7 generators (rows `16, 15, 14, 13, 8, 9, 11`, Booker 2006, Prop. 2.3, p. 390).
3. **Complete pure-kernel classification of all subgroups `H : Subgroup (alternatingGroup (Fin 5))`
   up to conjugacy** (`a5CanonSubgroup`, `a5_subgroup_conj_eq_canon`):
   every subgroup `H ≤ alternatingGroup (Fin 5)` is conjugate in `alternatingGroup (Fin 5)` to one
   of the 9 canonical subgroups `C₁, C₂, C₃, V₄, C₅, S₃, D₁₀, A₄, A₅`.
4. **Exact bidirectional classification of induced-character multiplicities**
   (`a5InducedMultiplicity`, `a5_frobenius_reciprocity`,
   `a5_inducedMultiplicity_eq_monomialRow`, `a5_monomialRow_realized`,
   `a5_trivialChar_inducedMultiplicity_eq_permutationRow`,
   `a5_cyclicSubgroup_inducedMultiplicity_eq_cyclicRow`,
   `isA5MonomialNonneg_iff_forall_subgroup_linearChar`,
   `isA5PermutationNonneg_iff_forall_subgroup`,
   `isA5CyclicTableNonneg_iff_forall_cyclic_linearChar`):
   - For **every** `H : Subgroup (alternatingGroup (Fin 5))` and **every** `φ : H →* ℂˣ`, the
     induced-character multiplicity vector `(⟨Ind_H^{A₅} φ, χ_i⟩)_{i : Fin 5}` equals one of the
     17 rows of `a5MonomialMult` (with the two nontrivial linear characters of `A₄` both yielding
     row `15`).
   - Conversely, **every** row `m : Fin 17` is realized by an explicit subgroup `H ≤ A₅` and
     homomorphism `φ : H →* ℂˣ`, and `a5PermutationIndices` / `a5CyclicMonomialIndices` are
     precisely the rows realized by `(H, 1)` / `(Subgroup.zpowers g, φ)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinDedekindGramBarriers

section BurnsideAndBookerCone

/-- Burnside degree-square completeness `1² + 3² + 3² + 4² + 5² = 60 = |A₅|` for
`a5CharacterSystem`. -/
theorem a5_burnside_degree_sq_sum :
    (∑ i : Fin 5, (a5CharacterSystem.d i) ^ 2) =
      Fintype.card (alternatingGroup (Fin 5)) := by
  rw [card_alternatingGroup_fin5]
  decide

/-- Pointwise regular-character decomposition on `alternatingGroup (Fin 5)`. -/
theorem a5_regularChar_eq_sum_degree_mul_irrep (g : alternatingGroup (Fin 5)) :
    regularChar (alternatingGroup (Fin 5)) g =
      ∑ i : Fin 5, (a5CharacterSystem.d i : ℂ) * a5CharacterSystem.χ i g :=
  regularChar_eq_sum_degree_mul_irrep a5CharacterSystem a5_burnside_degree_sq_sum g

/-- Booker's 7 generators of the `A₅` monomial cone (Booker 2006, Proposition 2.3, p. 390):
rows `16` (`A₅(1)`), `15` (`A₄(ω)`), `14` (`A₄(1)`), `13` (`D₁₀(sgn)`), `8` (`C₅(ψ₁)`),
`9` (`C₅(ψ₂)`), and `11` (`S₃(sgn)`). -/
def a5BookerGenerators : Fin 7 → Fin 17 :=
  ![16, 15, 14, 13, 8, 9, 11]

/-- Explicit non-negative integer coefficients expressing all 17 rows of `a5MonomialMult` in terms
of Booker's 7 generators `![16, 15, 14, 13, 8, 9, 11]`. -/
def a5BookerDecomp : Fin 17 → Fin 7 → ℕ
  | ⟨0, _⟩  => ![0, 3, 1, 1, 1, 1, 1]
  | ⟨1, _⟩  => ![0, 3, 1, 0, 0, 0, 1]
  | ⟨2, _⟩  => ![0, 0, 0, 1, 1, 1, 0]
  | ⟨3, _⟩  => ![0, 1, 1, 0, 0, 0, 1]
  | ⟨4, _⟩  => ![0, 2, 0, 0, 0, 0, 1]
  | ⟨5, _⟩  => ![0, 2, 1, 0, 0, 0, 0]
  | ⟨6, _⟩  => ![0, 1, 0, 0, 0, 0, 1]
  | ⟨7, _⟩  => ![1, 1, 0, 1, 0, 0, 0]
  | ⟨8, _⟩  => ![0, 0, 0, 0, 1, 0, 0]
  | ⟨9, _⟩  => ![0, 0, 0, 0, 0, 1, 0]
  | ⟨10, _⟩ => ![0, 1, 1, 0, 0, 0, 0]
  | ⟨11, _⟩ => ![0, 0, 0, 0, 0, 0, 1]
  | ⟨12, _⟩ => ![1, 1, 0, 0, 0, 0, 0]
  | ⟨13, _⟩ => ![0, 0, 0, 1, 0, 0, 0]
  | ⟨14, _⟩ => ![0, 0, 1, 0, 0, 0, 0]
  | ⟨15, _⟩ => ![0, 1, 0, 0, 0, 0, 0]
  | ⟨16, _⟩ => ![1, 0, 0, 0, 0, 0, 0]
  | ⟨m + 17, hm⟩ => absurd hm (by omega)

/-- Every row of `a5MonomialMult` is an exact non-negative integer linear combination of Booker's 7
generator rows. -/
theorem a5MonomialMult_eq_booker_sum (m : Fin 17) (i : Fin 5) :
    a5MonomialMult m i =
      ∑ j : Fin 7, (a5BookerDecomp m j : ℤ) * a5MonomialMult (a5BookerGenerators j) i := by
  fin_cases m <;> fin_cases i <;> decide

/-- `IsA5MonomialNonneg n` (all 17 rows) holds if and only if non-negativity holds on Booker's 7
generators. -/
theorem isA5MonomialNonneg_iff_bookerGenerators (n : Fin 5 → ℤ) :
    IsA5MonomialNonneg n ↔
      ∀ j : Fin 7, 0 ≤ ∑ i : Fin 5, a5MonomialMult (a5BookerGenerators j) i * n i := by
  constructor
  · intro h j
    exact h (a5BookerGenerators j)
  · intro h7 m
    have hrew :
        (∑ i : Fin 5, a5MonomialMult m i * n i) =
          ∑ j : Fin 7, (a5BookerDecomp m j : ℤ) *
            (∑ i : Fin 5, a5MonomialMult (a5BookerGenerators j) i * n i) := by
      simp_rw [a5MonomialMult_eq_booker_sum m, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (h7 j)

end BurnsideAndBookerCone

section SubgroupConjugacyClassification

private abbrev A5G := alternatingGroup (Fin 5)

private def mkEvenPerm (f g : Fin 5 → Fin 5)
    (hl : ∀ x : Fin 5, g (f x) = x) (hr : ∀ x : Fin 5, f (g x) = x)
    (heven : Equiv.Perm.sign ⟨f, g, hl, hr⟩ = 1) : A5G :=
  ⟨⟨f, g, hl, hr⟩, Equiv.Perm.mem_alternatingGroup.mpr heven⟩

/-- Canonical order-2 generator `(0 1)(2 3) ∈ A₅`. -/
def a5Gen2 : A5G :=
  mkEvenPerm ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Companion Klein-four involution `(0 2)(1 3) ∈ A₅`. -/
def a5KleinB : A5G :=
  mkEvenPerm ![2, 3, 0, 1, 4] ![2, 3, 0, 1, 4]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Third Klein-four involution `(0 3)(1 2) = a5Gen2 * a5KleinB ∈ A₅`. -/
def a5KleinC : A5G :=
  mkEvenPerm ![3, 2, 1, 0, 4] ![3, 2, 1, 0, 4]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Canonical order-3 generator `(0 1 2) ∈ A₅`. -/
def a5Gen3 : A5G :=
  mkEvenPerm ![1, 2, 0, 3, 4] ![2, 0, 1, 3, 4]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Canonical order-5 generator `(0 1 2 3 4) ∈ A₅`. -/
def a5Gen5 : A5G :=
  mkEvenPerm ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Reflection `(0 1)(3 4) ∈ A₅` normalizing `⟨a5Gen3⟩` to form `S₃ = Stab_{A₅}({3, 4})`. -/
def a5ReflS3 : A5G :=
  mkEvenPerm ![1, 0, 2, 4, 3] ![1, 0, 2, 4, 3]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

/-- Reflection `(1 4)(2 3) ∈ A₅` normalizing `⟨a5Gen5⟩` to form `D₁₀`. -/
def a5ReflD10 : A5G :=
  mkEvenPerm ![0, 4, 3, 2, 1] ![0, 4, 3, 2, 1]
    (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl) (by decide)

private def evalPosWord {G : Type*} [Monoid G] (a b : G) : List Bool → G :=
  List.foldl (fun acc bit => acc * (if bit then a else b)) 1

private lemma foldl_pos_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) :
    ∀ (w : List Bool) (acc : G), acc ∈ H →
      List.foldl (fun cur bit => cur * (if bit then a else b)) acc w ∈ H
  | [], _acc, hacc => hacc
  | true :: rest, acc, hacc => foldl_pos_mem H ha hb rest (acc * a) (H.mul_mem hacc ha)
  | false :: rest, acc, hacc => foldl_pos_mem H ha hb rest (acc * b) (H.mul_mem hacc hb)

private lemma evalPosWord_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) (w : List Bool) :
    evalPosWord a b w ∈ H :=
  foldl_pos_mem H ha hb w 1 H.one_mem

private def word35Table (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 1, 2, 3 => []
  | 0, 1, 3, 4 => [true, true, false]
  | 0, 1, 4, 2 => [false, false, false, false, true]
  | 0, 2, 1, 4 => [false, true, false, true, false, false, false]
  | 0, 2, 3, 1 => [false, true, false, false, false, false]
  | 0, 2, 4, 3 => [false, true, false, false, false, true]
  | 0, 3, 1, 2 => [false, false, false, true, false]
  | 0, 3, 2, 4 => [true, false, true]
  | 0, 3, 4, 1 => [true, false, false]
  | 0, 4, 1, 3 => [true, false, true, true, false, false]
  | 0, 4, 2, 1 => [true, true, false, true, false, false]
  | 0, 4, 3, 2 => [true, true, false, true, false, true]
  | 1, 0, 2, 4 => [false, true, false, true, true, false, false]
  | 1, 0, 3, 2 => [true, false, true, false, false, false, false]
  | 1, 0, 4, 3 => [true, false, true, false, false, false, true]
  | 1, 2, 0, 3 => [true]
  | 1, 2, 3, 4 => [false]
  | 1, 2, 4, 0 => [false, true, true, false]
  | 1, 3, 0, 4 => [true, true, false, true]
  | 1, 3, 2, 0 => [true, false, false, false, true, false]
  | 1, 3, 4, 2 => [true, true, false, false]
  | 1, 4, 0, 2 => [false, true, false, false]
  | 1, 4, 2, 3 => [false, false, false, false, true, false]
  | 1, 4, 3, 0 => [false, true, false, true]
  | 2, 0, 1, 3 => [true, true]
  | 2, 0, 3, 4 => [true, false]
  | 2, 0, 4, 1 => [true, false, true, true, false]
  | 2, 1, 0, 4 => [true, false, true, false, true, true, false, false]
  | 2, 1, 3, 0 => [true, true, false, true, false, false, false, false]
  | 2, 1, 4, 3 => [true, true, false, true, false, false, false, true]
  | 2, 3, 0, 1 => [false, false, true, true, false]
  | 2, 3, 1, 4 => [false, true]
  | 2, 3, 4, 0 => [false, false]
  | 2, 4, 0, 3 => [false, true, true, false, false]
  | 2, 4, 1, 0 => [true, false, true, false, false]
  | 2, 4, 3, 1 => [true, false, true, false, true]
  | 3, 0, 1, 4 => [true, true, false, true, true]
  | 3, 0, 2, 1 => [false, true, false, true, false, false]
  | 3, 0, 4, 2 => [true, true, false, true, false]
  | 3, 1, 0, 2 => [false, true, false, true, true, false]
  | 3, 1, 2, 4 => [false, true, true]
  | 3, 1, 4, 0 => [false, true, false]
  | 3, 2, 0, 4 => [true, false, true, true]
  | 3, 2, 1, 0 => [true, false, true, false, true, true, false]
  | 3, 2, 4, 1 => [true, false, true, false]
  | 3, 4, 0, 1 => [false, false, false]
  | 3, 4, 1, 2 => [true, false, false, false]
  | 3, 4, 2, 0 => [false, false, true]
  | 4, 0, 1, 2 => [false, false, false, false]
  | 4, 0, 2, 3 => [false, true, false, false, false]
  | 4, 0, 3, 1 => [false, false, false, true]
  | 4, 1, 0, 3 => [true, false, true, false, false, false]
  | 4, 1, 2, 0 => [true, false, false, false, false]
  | 4, 1, 3, 2 => [true, false, false, false, true]
  | 4, 2, 0, 1 => [false, false, true, false]
  | 4, 2, 1, 3 => [true, true, false, true, false, false, false]
  | 4, 2, 3, 0 => [false, false, true, true]
  | 4, 3, 0, 2 => [false, true, false, true, false]
  | 4, 3, 1, 0 => [false, true, false, true, true]
  | 4, 3, 2, 1 => [true, false, true, false, true, true]
  | _, _, _, _ => []

private def conjToCanonTable (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 1, 2, 3 => []
  | 0, 1, 3, 4 => [false, false, true]
  | 0, 1, 4, 2 => [false, true, false, true, true]
  | 0, 2, 1, 4 => [false, false, true, true]
  | 0, 2, 3, 1 => [false, false, true, false]
  | 0, 2, 4, 3 => [false, true, true]
  | 0, 3, 1, 2 => [false, true, false, true, true, false]
  | 0, 3, 2, 4 => [false, false, true, true]
  | 0, 3, 4, 1 => [false, false, false, true]
  | 0, 4, 1, 3 => [false, true, false, false, false]
  | 0, 4, 2, 1 => [false, true, false]
  | 0, 4, 3, 2 => [false, false, true, false]
  | 1, 0, 2, 4 => [false, false]
  | 1, 0, 3, 2 => []
  | 1, 0, 4, 3 => [false, true]
  | 1, 2, 0, 3 => []
  | 1, 2, 3, 4 => []
  | 1, 2, 4, 0 => [true, true, false, true]
  | 1, 3, 0, 4 => [true]
  | 1, 3, 2, 0 => [false, true, true, false]
  | 1, 3, 4, 2 => [true, true, false, true, false]
  | 1, 4, 0, 2 => [true, true, false, false]
  | 1, 4, 2, 3 => [false]
  | 1, 4, 3, 0 => [true, true, false]
  | 2, 0, 1, 3 => [false, true, false, true, true, false, false]
  | 2, 0, 3, 4 => [true, false, true]
  | 2, 0, 4, 1 => [true, false, true, false]
  | 2, 1, 0, 4 => [false, false, true]
  | 2, 1, 3, 0 => [false, false, true, true, false]
  | 2, 1, 4, 3 => [false, true, true, false, false]
  | 2, 3, 0, 1 => [true]
  | 2, 3, 1, 4 => [true, false, true, true]
  | 2, 3, 4, 0 => []
  | 2, 4, 0, 3 => [true, false]
  | 2, 4, 1, 0 => [true, true, false, true, false]
  | 2, 4, 3, 1 => [true, false]
  | 3, 0, 1, 4 => [true, false]
  | 3, 0, 2, 1 => [false, true, false, false, false, false]
  | 3, 0, 4, 2 => [true, false, true, true]
  | 3, 1, 0, 2 => [false, true, false, false]
  | 3, 1, 2, 4 => [false, false]
  | 3, 1, 4, 0 => [true, false, false, false]
  | 3, 2, 0, 4 => [true, true]
  | 3, 2, 1, 0 => [true, true]
  | 3, 2, 4, 1 => [true, true, false, false]
  | 3, 4, 0, 1 => [true, true, false, true, false, true]
  | 3, 4, 1, 2 => [true]
  | 3, 4, 2, 0 => [true, false, false]
  | 4, 0, 1, 2 => [true, true, false, true, false, true]
  | 4, 0, 2, 3 => [false, true, false, false, false, true]
  | 4, 0, 3, 1 => [true, true]
  | 4, 1, 0, 3 => [false, true]
  | 4, 1, 2, 0 => [false, true, false, true]
  | 4, 1, 3, 2 => [false, false, false]
  | 4, 2, 0, 1 => [true, true, false]
  | 4, 2, 1, 3 => [false]
  | 4, 2, 3, 0 => [true, false, true, false]
  | 4, 3, 0, 2 => [true, true, false, true]
  | 4, 3, 1, 0 => [true, false, true]
  | 4, 3, 2, 1 => [false, true, false]
  | _, _, _, _ => []

private def wordAToG3Table (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 1, 3, 4 => [true, false, false]
  | 0, 1, 4, 2 => [true, false]
  | 0, 2, 1, 4 => [true, true, false, true, true, true, false]
  | 0, 2, 3, 1 => [true, true, true, true, false, true]
  | 0, 2, 4, 3 => [false, true, true, false, true]
  | 0, 3, 1, 2 => [false, true, false, true, true]
  | 0, 3, 2, 4 => [false, true, false, true, false]
  | 0, 3, 4, 1 => [false, true, true, true]
  | 0, 4, 1, 3 => [false, false, true, true, false, false, true]
  | 0, 4, 2, 1 => [false, true, true, true, false]
  | 1, 0, 2, 4 => [false, true, true, true, false, true, true]
  | 1, 0, 3, 2 => [false, true, false, true, true, true, false]
  | 1, 2, 0, 3 => [false]
  | 1, 2, 4, 0 => [true, true, false, true, true]
  | 1, 3, 0, 4 => [false, false, true, true]
  | 1, 3, 2, 0 => [true, false, true, true, false]
  | 1, 3, 4, 2 => [true, true, true, false, true]
  | 1, 4, 0, 2 => [true, false, true, false]
  | 1, 4, 2, 3 => [true, false, true, true, true, true]
  | 1, 4, 3, 0 => [false, false, false, true, false]
  | 2, 0, 1, 3 => [false, false]
  | 2, 0, 3, 4 => [false, false, true, false]
  | 2, 0, 4, 1 => [false, false, false, true, true]
  | 2, 1, 3, 0 => [false, true, false, true, true, true]
  | 2, 1, 4, 3 => [true, true, true, false, true, false]
  | 2, 3, 0, 1 => [true, false, true, true]
  | 2, 3, 1, 4 => [false, true, false, false]
  | 2, 4, 0, 3 => [true, true, false, true]
  | 2, 4, 1, 0 => [true, true, false, false, false]
  | 2, 4, 3, 1 => [false, true, false]
  | 3, 0, 1, 4 => [true, false, true]
  | 3, 0, 2, 1 => [true, false, false, true, true, false, false]
  | 3, 0, 4, 2 => [true, true, true, true, false, false]
  | 3, 1, 0, 2 => [false, true, true, true, false, false, true, true]
  | 3, 1, 2, 4 => [false, false, true]
  | 3, 1, 4, 0 => [true, false, true, true, false, true]
  | 3, 2, 0, 4 => [true, true, false, false]
  | 3, 2, 4, 1 => [false, true, false, false, false]
  | 3, 4, 1, 2 => [false, true, true]
  | 3, 4, 2, 0 => [true, true, true, false]
  | 4, 0, 2, 3 => [true, true, false, true, false]
  | 4, 0, 3, 1 => [true, true, false]
  | 4, 1, 0, 3 => [true, true, true, false, false, true, false, false]
  | 4, 1, 2, 0 => [false, true]
  | 4, 1, 3, 2 => [true, false, true, true, true, false, true]
  | 4, 2, 0, 1 => [false, true, false, true]
  | 4, 2, 1, 3 => [false, true, true, true, false, true, false]
  | 4, 2, 3, 0 => [true, false, true, true, true]
  | 4, 3, 0, 2 => [true, false, false, false, true]
  | 4, 3, 1, 0 => [false, false, true, true, true, true]
  | _, _, _, _ => []

private def wordBOutTo5Table (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 1, 3, 4 => [true, false]
  | 0, 1, 4, 2 => [true, false]
  | 0, 3, 2, 4 => [true, false]
  | 0, 3, 4, 1 => [true, false]
  | 0, 4, 2, 1 => [true, false]
  | 0, 4, 3, 2 => [true, false]
  | 1, 2, 3, 4 => [false]
  | 1, 2, 4, 0 => [false]
  | 1, 3, 0, 4 => [false]
  | 1, 3, 4, 2 => [false]
  | 1, 4, 0, 2 => [false]
  | 1, 4, 3, 0 => [false]
  | 2, 0, 3, 4 => [false]
  | 2, 0, 4, 1 => [false]
  | 2, 3, 1, 4 => [false]
  | 2, 3, 4, 0 => [false]
  | 2, 4, 1, 0 => [false]
  | 2, 4, 3, 1 => [false]
  | 3, 0, 1, 4 => [false]
  | 3, 0, 4, 2 => [false]
  | 3, 1, 2, 4 => [true, false]
  | 3, 1, 4, 0 => [true, false]
  | 3, 2, 0, 4 => [false]
  | 3, 2, 4, 1 => [false]
  | 3, 4, 0, 1 => [false]
  | 3, 4, 1, 2 => [false]
  | 3, 4, 2, 0 => [true, false]
  | 4, 0, 1, 2 => [false]
  | 4, 0, 3, 1 => [false]
  | 4, 1, 2, 0 => [true, false]
  | 4, 1, 3, 2 => [true, false]
  | 4, 2, 0, 1 => [false]
  | 4, 2, 3, 0 => [false]
  | 4, 3, 0, 2 => [false]
  | 4, 3, 1, 0 => [false]
  | 4, 3, 2, 1 => [true, false]
  | _, _, _, _ => []

private def wordA4ToG2Table (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 2, 3, 1 => [true, false]
  | 0, 3, 1, 2 => [true, false, false]
  | 1, 0, 3, 2 => [false]
  | 1, 3, 2, 0 => [true, false, false, true]
  | 2, 1, 3, 0 => [true, true, false]
  | 2, 3, 0, 1 => [true, false, true, true]
  | 3, 0, 2, 1 => [true, false, true]
  | 3, 1, 0, 2 => [false, true]
  | 3, 2, 1, 0 => [true, true, false, true]
  | _, _, _, _ => []

private def wordS3ToTS3Table (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 2, 1, 4 => [true, false]
  | 1, 0, 2, 4 => [false]
  | 2, 1, 0, 4 => [false, true]
  | _, _, _, _ => []

private def wordA4From32Table (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 1, 2, 3 => []
  | 0, 2, 3, 1 => [true, true, false]
  | 0, 3, 1, 2 => [false, true]
  | 1, 0, 3, 2 => [false]
  | 1, 2, 0, 3 => [true]
  | 1, 3, 2, 0 => [true, false, true]
  | 2, 0, 1, 3 => [true, true]
  | 2, 1, 3, 0 => [true, false]
  | 2, 3, 0, 1 => [true, true, false, true]
  | 3, 0, 2, 1 => [false, true, false]
  | 3, 1, 0, 2 => [false, true, true]
  | 3, 2, 1, 0 => [true, false, true, true]
  | _, _, _, _ => []

private def wordD10ToTD10Table (p : Equiv.Perm (Fin 5)) : List Bool :=
  match (p 0).1, (p 1).1, (p 2).1, (p 3).1 with
  | 0, 4, 3, 2 => [false]
  | 1, 0, 4, 3 => [false, true]
  | 2, 1, 0, 4 => [false, true, true]
  | 3, 2, 1, 0 => [true, true, false]
  | 4, 3, 2, 1 => [true, false]
  | _, _, _, _ => []

private lemma eval_word35_eq :
    ∀ z : A5G, evalPosWord a5Gen3 a5Gen5 (word35Table z.1) = z := by
  decide

private lemma a5Class_conj_gen3 :
    ∀ g : A5G, a5Class (a5Gen3 * g * a5Gen3⁻¹) = a5Class g := by
  decide

private lemma a5Class_conj_gen5 :
    ∀ g : A5G, a5Class (a5Gen5 * g * a5Gen5⁻¹) = a5Class g := by
  decide

/-- `a5Class` is invariant under conjugation by every `u ∈ alternatingGroup (Fin 5)`. -/
theorem a5Class_conj (u g : alternatingGroup (Fin 5)) :
    a5Class (u * g * u⁻¹) = a5Class g := by
  have hfold : ∀ (w : List Bool) (acc : A5G),
      (∀ x : A5G, a5Class (acc * x * acc⁻¹) = a5Class x) →
      ∀ x : A5G,
        a5Class (List.foldl (fun cur bit => cur * (if bit then a5Gen3 else a5Gen5)) acc w * x *
          (List.foldl (fun cur bit => cur * (if bit then a5Gen3 else a5Gen5)) acc w)⁻¹) =
          a5Class x := by
    intro w
    induction w with
    | nil => intro acc hacc x; exact hacc x
    | cons bit rest ih =>
      intro acc hacc x
      refine ih (acc * if bit then a5Gen3 else a5Gen5) (fun y => ?_) x
      have hstep :
          acc * (if bit then a5Gen3 else a5Gen5) * y *
              (acc * (if bit then a5Gen3 else a5Gen5))⁻¹ =
            acc * ((if bit then a5Gen3 else a5Gen5) * y *
              (if bit then a5Gen3 else a5Gen5)⁻¹) * acc⁻¹ := by
        group
      rw [hstep, hacc]
      cases bit
      · exact a5Class_conj_gen5 y
      · exact a5Class_conj_gen3 y
  have hu := eval_word35_eq u
  rw [← hu]
  exact hfold (word35Table u.1) 1 (fun x => by simp) g

/-- Explicit duplicate-free element lists for the 8 proper canonical subgroups of `A₅`:
`0`: `C₁` (size 1), `1`: `C₂` (size 2), `2`: `C₃` (size 3), `3`: `V₄` (size 4),
`4`: `C₅` (size 5), `5`: `S₃` (size 6), `6`: `D₁₀` (size 10), `7`: `A₄` (size 12). -/
def a5ProperCanonList : Fin 8 → List (alternatingGroup (Fin 5))
  | ⟨0, _⟩ => [1]
  | ⟨1, _⟩ => [1, a5Gen2]
  | ⟨2, _⟩ => [1, a5Gen3, a5Gen3 ^ 2]
  | ⟨3, _⟩ => [1, a5Gen2, a5KleinB, a5KleinC]
  | ⟨4, _⟩ => [1, a5Gen5, a5Gen5 ^ 2, a5Gen5 ^ 3, a5Gen5 ^ 4]
  | ⟨5, _⟩ => [1, a5Gen3, a5Gen3 ^ 2, a5ReflS3, a5Gen3 * a5ReflS3, a5Gen3 ^ 2 * a5ReflS3]
  | ⟨6, _⟩ => [1, a5Gen5, a5Gen5 ^ 2, a5Gen5 ^ 3, a5Gen5 ^ 4,
               a5ReflD10, a5Gen5 * a5ReflD10, a5Gen5 ^ 2 * a5ReflD10,
               a5Gen5 ^ 3 * a5ReflD10, a5Gen5 ^ 4 * a5ReflD10]
  | ⟨7, _⟩ => [1, a5Gen2, a5KleinB, a5KleinC,
               a5Gen3, a5Gen3 * a5Gen2, a5Gen3 * a5KleinB, a5Gen3 * a5KleinC,
               a5Gen3 ^ 2, a5Gen3 ^ 2 * a5Gen2, a5Gen3 ^ 2 * a5KleinB, a5Gen3 ^ 2 * a5KleinC]

lemma a5ProperCanonList_nodup (t : Fin 8) : (a5ProperCanonList t).Nodup := by
  fin_cases t <;> decide

private lemma a5ProperCanonList_one_mem (t : Fin 8) : (1 : A5G) ∈ a5ProperCanonList t := by
  fin_cases t <;> decide

set_option maxRecDepth 16384 in
private lemma a5ProperCanonList_mul_mem (t : Fin 8) :
    ∀ x ∈ a5ProperCanonList t, ∀ y ∈ a5ProperCanonList t, x * y ∈ a5ProperCanonList t := by
  fin_cases t <;> decide

private lemma a5ProperCanonList_inv_mem (t : Fin 8) :
    ∀ x ∈ a5ProperCanonList t, x⁻¹ ∈ a5ProperCanonList t := by
  fin_cases t <;> decide

/-- The 9 canonical representative subgroups of `alternatingGroup (Fin 5)` (`0..7` proper via
`a5ProperCanonList`, and `8` equal to `⊤ = A₅`). -/
def a5CanonSubgroup (t : Fin 9) : Subgroup (alternatingGroup (Fin 5)) :=
  if h : t.1 < 8 then
    { carrier := {x | x ∈ a5ProperCanonList ⟨t.1, h⟩}
      one_mem' := a5ProperCanonList_one_mem ⟨t.1, h⟩
      mul_mem' := fun {x y} hx hy => a5ProperCanonList_mul_mem ⟨t.1, h⟩ x hx y hy
      inv_mem' := fun {x} hx => a5ProperCanonList_inv_mem ⟨t.1, h⟩ x hx }
  else ⊤

lemma mem_a5CanonSubgroup_castSucc (t : Fin 8) (x : alternatingGroup (Fin 5)) :
    x ∈ a5CanonSubgroup t.castSucc ↔ x ∈ a5ProperCanonList t := by
  unfold a5CanonSubgroup
  simp [t.isLt]

lemma a5CanonSubgroup_eight_eq_top : a5CanonSubgroup 8 = ⊤ := by
  unfold a5CanonSubgroup
  simp

private lemma conjToCanon_spec :
    ∀ x : A5G,
      let u := evalPosWord a5Gen3 a5Gen5 (conjToCanonTable x.1)
      (a5Class x = 0 → u * x * u⁻¹ = 1) ∧
      (a5Class x = 1 → u * x * u⁻¹ = a5Gen2) ∧
      (a5Class x = 2 → u * x * u⁻¹ = a5Gen3) ∧
      (a5Class x = 3 → u * x * u⁻¹ = a5Gen5) ∧
      (a5Class x = 4 → u * x * u⁻¹ = a5Gen5 ^ 2) := by
  decide

private lemma gen5_sq_cube : (a5Gen5 ^ 2) ^ 3 = a5Gen5 := by decide

set_option maxRecDepth 16384 in
private lemma caseA_outside_d10_reaches_gen3 :
    ∀ y : A5G, y ∉ a5ProperCanonList 6 →
      evalPosWord a5Gen5 y (wordAToG3Table y.1) = a5Gen3 := by
  decide

private lemma caseA_inside_d10_reaches_refl :
    ∀ y : A5G, y ∈ a5ProperCanonList 6 → y ∉ a5ProperCanonList 4 →
      evalPosWord a5Gen5 y (wordD10ToTD10Table y.1) = a5ReflD10 := by
  decide

private lemma caseC_outside_v4_hits_higher_order :
    ∀ y : A5G, y ∉ a5ProperCanonList 3 →
      (a5Class y ≠ 0 ∧ a5Class y ≠ 1) ∨
        (a5Class (a5Gen2 * y) ≠ 0 ∧ a5Class (a5Gen2 * y) ≠ 1) := by
  decide

private lemma caseC_v4_other_reaches_all :
    ∀ y : A5G, y ∈ a5ProperCanonList 3 → y ∉ a5ProperCanonList 1 →
      (y = a5KleinB ∧ a5Gen2 * y = a5KleinC) ∨
        (y = a5KleinC ∧ a5Gen2 * y = a5KleinB) := by
  decide

private def inA4Fix3 (y : A5G) : Bool := y.1 3 == 3

private lemma caseB_outside_three_branches_hits_five :
    ∀ y : A5G,
      y ∉ a5ProperCanonList 5 → y ∉ a5ProperCanonList 7 → inA4Fix3 y = false →
      let z := evalPosWord a5Gen3 y (wordBOutTo5Table y.1)
      a5Class z = 3 ∨ a5Class z = 4 := by
  decide

private lemma caseB_s3_reaches_refl :
    ∀ y : A5G, y ∈ a5ProperCanonList 5 → y ∉ a5ProperCanonList 2 →
      evalPosWord a5Gen3 y (wordS3ToTS3Table y.1) = a5ReflS3 := by
  decide

private lemma caseB_reflS3_incompatible_with_a4 :
    ∀ z : A5G, (z ∈ a5ProperCanonList 7 ∨ inA4Fix3 z = true) → z ∉ a5ProperCanonList 2 →
      (a5Class (a5ReflS3 * z) = 3 ∨ a5Class (a5ReflS3 * z) = 4) ∨
      (a5Class (a5Gen3 * (a5ReflS3 * z)) = 3 ∨ a5Class (a5Gen3 * (a5ReflS3 * z)) = 4) ∨
      (a5Class ((a5Gen3 * a5Gen3) * (a5ReflS3 * z)) = 3 ∨
        a5Class ((a5Gen3 * a5Gen3) * (a5ReflS3 * z)) = 4) ∨
      (a5Class (a5ReflS3 * (a5Gen3 * z)) = 3 ∨ a5Class (a5ReflS3 * (a5Gen3 * z)) = 4) ∨
      (a5Class (z * a5ReflS3) = 3 ∨ a5Class (z * a5ReflS3) = 4) := by
  decide

private lemma caseB_a4_reaches_gen2 :
    ∀ y : A5G, y ∈ a5ProperCanonList 7 → y ∉ a5ProperCanonList 2 →
      evalPosWord a5Gen3 y (wordA4ToG2Table y.1) = a5Gen2 := by
  decide

private lemma caseB_a4_generated_by_32 :
    ∀ z : A5G, z ∈ a5ProperCanonList 7 →
      evalPosWord a5Gen3 a5Gen2 (wordA4From32Table z.1) = z := by
  decide

private lemma caseB_gen2_incompatible_with_fix3 :
    ∀ z : A5G, inA4Fix3 z = true → z ∉ a5ProperCanonList 2 →
      (a5Class (a5Gen2 * z) = 3 ∨ a5Class (a5Gen2 * z) = 4) ∨
      (a5Class (a5Gen3 * (a5Gen2 * z)) = 3 ∨ a5Class (a5Gen3 * (a5Gen2 * z)) = 4) ∨
      (a5Class ((a5Gen3 * a5Gen3) * (a5Gen2 * z)) = 3 ∨
        a5Class ((a5Gen3 * a5Gen3) * (a5Gen2 * z)) = 4) ∨
      (a5Class (a5Gen2 * (a5Gen3 * z)) = 3 ∨ a5Class (a5Gen2 * (a5Gen3 * z)) = 4) ∨
      (a5Class (z * a5Gen2) = 3 ∨ a5Class (z * a5Gen2) = 4) := by
  decide

private lemma caseB_fix3_conj_by_reflS3 :
    (a5ReflS3 * a5Gen3 * a5ReflS3⁻¹) * (a5ReflS3 * a5Gen3 * a5ReflS3⁻¹) = a5Gen3 ∧
    ∀ y : A5G, inA4Fix3 y = true → y ∉ a5ProperCanonList 2 →
      a5ReflS3 * y * a5ReflS3⁻¹ ∈ a5ProperCanonList 7 ∧
        a5ReflS3 * y * a5ReflS3⁻¹ ∉ a5ProperCanonList 2 := by
  decide

private lemma subgroup_map_conj_apply (H : Subgroup A5G) (u z : A5G) :
    z ∈ H.map (MulAut.conj u).toMonoidHom ↔ u⁻¹ * z * u ∈ H := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change u⁻¹ * (u * x * u⁻¹) * u ∈ H
    have hsimp : u⁻¹ * (u * x * u⁻¹) * u = x := by group
    rwa [hsimp]
  · intro hz
    refine ⟨u⁻¹ * z * u, hz, ?_⟩
    change u * (u⁻¹ * z * u) * u⁻¹ = z
    group

private lemma subgroup_map_conj_comp (H : Subgroup A5G) (u v : A5G) :
    (H.map (MulAut.conj u).toMonoidHom).map (MulAut.conj v).toMonoidHom =
      H.map (MulAut.conj (v * u)).toMonoidHom := by
  ext z
  simp only [subgroup_map_conj_apply]
  have h : u⁻¹ * (v⁻¹ * z * v) * u = (v * u)⁻¹ * z * (v * u) := by group
  rw [h]

private lemma no_five_cycle_preserved (H : Subgroup A5G) (u : A5G)
    (hno5 : ∀ x ∈ H, a5Class x ≠ 3 ∧ a5Class x ≠ 4) :
    ∀ z ∈ H.map (MulAut.conj u).toMonoidHom, a5Class z ≠ 3 ∧ a5Class z ≠ 4 := by
  rintro _ ⟨x, hx, rfl⟩
  change a5Class (u * x * u⁻¹) ≠ 3 ∧ a5Class (u * x * u⁻¹) ≠ 4
  rw [a5Class_conj]
  exact hno5 x hx

/-- **Complete pure-kernel subgroup conjugacy theorem for `alternatingGroup (Fin 5)`**:
every subgroup `H : Subgroup (alternatingGroup (Fin 5))` is conjugate in `alternatingGroup (Fin 5)`
to one of the 9 canonical subgroups `a5CanonSubgroup t` (`t : Fin 9`). -/
theorem a5_subgroup_conj_eq_canon (H : Subgroup (alternatingGroup (Fin 5))) :
    ∃ (t : Fin 9) (u : alternatingGroup (Fin 5)),
      H.map (MulAut.conj u).toMonoidHom = a5CanonSubgroup t := by
  classical
  by_cases h5 : ∃ x ∈ H, a5Class x = 3 ∨ a5Class x = 4
  · obtain ⟨x, hxH, hx5⟩ := h5
    let u := evalPosWord a5Gen3 a5Gen5 (conjToCanonTable x.1)
    let H₁ := H.map (MulAut.conj u).toMonoidHom
    have hux_mem : u * x * u⁻¹ ∈ H₁ := ⟨x, hxH, rfl⟩
    have hg5_mem : a5Gen5 ∈ H₁ := by
      have hsp := conjToCanon_spec x
      rcases hx5 with hc3 | hc4
      · rwa [hsp.2.2.2.1 hc3] at hux_mem
      · have hsq : a5Gen5 ^ 2 ∈ H₁ := by rwa [hsp.2.2.2.2 hc4] at hux_mem
        rw [← gen5_sq_cube]
        exact H₁.pow_mem hsq 3
    have hC5_le : a5CanonSubgroup (4 : Fin 8).castSucc ≤ H₁ := by
      intro z hz
      rw [mem_a5CanonSubgroup_castSucc (4 : Fin 8)] at hz
      simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact H₁.one_mem
      · exact hg5_mem
      · exact H₁.pow_mem hg5_mem 2
      · exact H₁.pow_mem hg5_mem 3
      · exact H₁.pow_mem hg5_mem 4
    by_cases houtD10 : ∃ y ∈ H₁, y ∉ a5ProperCanonList 6
    · obtain ⟨y, hyH₁, hynot⟩ := houtD10
      have hg3_mem : a5Gen3 ∈ H₁ := by
        rw [← caseA_outside_d10_reaches_gen3 y hynot]
        exact evalPosWord_mem H₁ hg5_mem hyH₁ _
      refine ⟨8, u, ?_⟩
      rw [a5CanonSubgroup_eight_eq_top, eq_top_iff]
      intro z _
      rw [← eval_word35_eq z]
      exact evalPosWord_mem H₁ hg3_mem hg5_mem _
    · have houtD10' : ∀ y ∈ H₁, y ∈ a5ProperCanonList 6 := fun y hy =>
        Classical.not_not.mp (fun hn => houtD10 ⟨y, hy, hn⟩)
      by_cases hinD10 : ∃ y ∈ H₁, y ∉ a5ProperCanonList 4
      · obtain ⟨y, hyH₁, hynot4⟩ := hinD10
        have hrefl_mem : a5ReflD10 ∈ H₁ := by
          rw [← caseA_inside_d10_reaches_refl y (houtD10' y hyH₁) hynot4]
          exact evalPosWord_mem H₁ hg5_mem hyH₁ _
        refine ⟨(6 : Fin 8).castSucc, u, le_antisymm ?_ ?_⟩
        · intro z hz
          exact (mem_a5CanonSubgroup_castSucc (6 : Fin 8) z).mpr (houtD10' z hz)
        · intro z hz
          rw [mem_a5CanonSubgroup_castSucc (6 : Fin 8)] at hz
          simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact H₁.one_mem
          · exact hg5_mem
          · exact H₁.pow_mem hg5_mem 2
          · exact H₁.pow_mem hg5_mem 3
          · exact H₁.pow_mem hg5_mem 4
          · exact hrefl_mem
          · exact H₁.mul_mem hg5_mem hrefl_mem
          · exact H₁.mul_mem (H₁.pow_mem hg5_mem 2) hrefl_mem
          · exact H₁.mul_mem (H₁.pow_mem hg5_mem 3) hrefl_mem
          · exact H₁.mul_mem (H₁.pow_mem hg5_mem 4) hrefl_mem
      · have hinD10' : ∀ y ∈ H₁, y ∈ a5ProperCanonList 4 := fun y hy =>
          Classical.not_not.mp (fun hn => hinD10 ⟨y, hy, hn⟩)
        refine ⟨(4 : Fin 8).castSucc, u, le_antisymm ?_ hC5_le⟩
        intro z hz
        exact (mem_a5CanonSubgroup_castSucc (4 : Fin 8) z).mpr (hinD10' z hz)
  have hno5 : ∀ x ∈ H, a5Class x ≠ 3 ∧ a5Class x ≠ 4 := by
    intro x hx
    constructor <;> intro hc
    · exact h5 ⟨x, hx, Or.inl hc⟩
    · exact h5 ⟨x, hx, Or.inr hc⟩
  by_cases h3 : ∃ x ∈ H, a5Class x = 2
  · obtain ⟨x, hxH, hx3⟩ := h3
    let u := evalPosWord a5Gen3 a5Gen5 (conjToCanonTable x.1)
    let H₁ := H.map (MulAut.conj u).toMonoidHom
    have hno5_1 : ∀ z ∈ H₁, a5Class z ≠ 3 ∧ a5Class z ≠ 4 := no_five_cycle_preserved H u hno5
    have hg3_mem : a5Gen3 ∈ H₁ := by
      have hux_mem : u * x * u⁻¹ ∈ H₁ := ⟨x, hxH, rfl⟩
      rwa [(conjToCanon_spec x).2.2.1 hx3] at hux_mem
    have hC3_le : ∀ M : Subgroup A5G, a5Gen3 ∈ M → a5CanonSubgroup (2 : Fin 8).castSucc ≤ M := by
      intro M hg3M z hz
      rw [mem_a5CanonSubgroup_castSucc (2 : Fin 8)] at hz
      simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact M.one_mem
      · exact hg3M
      · exact M.pow_mem hg3M 2
    have hA4_eq : ∀ (M : Subgroup A5G),
        (∀ z ∈ M, a5Class z ≠ 3 ∧ a5Class z ≠ 4) →
        a5Gen3 ∈ M →
        (∃ y ∈ M, y ∈ a5ProperCanonList 7 ∧ y ∉ a5ProperCanonList 2) →
        M = a5CanonSubgroup (7 : Fin 8).castSucc := by
      intro M hMno5 hg3M ⟨y, hyM, hy7, hynot2⟩
      have hg2M : a5Gen2 ∈ M := by
        rw [← caseB_a4_reaches_gen2 y hy7 hynot2]
        exact evalPosWord_mem M hg3M hyM _
      apply le_antisymm
      · intro z hzM
        rw [mem_a5CanonSubgroup_castSucc (7 : Fin 8)]
        by_contra hznot7
        by_cases hz5 : z ∈ a5ProperCanonList 5
        · have hznot2 : z ∉ a5ProperCanonList 2 := by
            intro hz2
            have h27 : ∀ w ∈ a5ProperCanonList 2, w ∈ a5ProperCanonList 7 := by decide
            exact hznot7 (h27 z hz2)
          have hreflM : a5ReflS3 ∈ M := by
            rw [← caseB_s3_reaches_refl z hz5 hznot2]
            exact evalPosWord_mem M hg3M hzM _
          have hg2_7 : a5Gen2 ∈ a5ProperCanonList 7 ∧ a5Gen2 ∉ a5ProperCanonList 2 := by decide
          have hinc := caseB_reflS3_incompatible_with_a4 a5Gen2 (Or.inl hg2_7.1) hg2_7.2
          have hm1 := M.mul_mem hreflM hg2M
          have hm2 := M.mul_mem hg3M hm1
          have hm3 := M.mul_mem (M.mul_mem hg3M hg3M) hm1
          have hm4 := M.mul_mem hreflM (M.mul_mem hg3M hg2M)
          have hm5 := M.mul_mem hg2M hreflM
          rcases hinc with (h | h) | (h | h) | (h | h) | (h | h) | (h | h)
          · exact (hMno5 _ hm1).1 h
          · exact (hMno5 _ hm1).2 h
          · exact (hMno5 _ hm2).1 h
          · exact (hMno5 _ hm2).2 h
          · exact (hMno5 _ hm3).1 h
          · exact (hMno5 _ hm3).2 h
          · exact (hMno5 _ hm4).1 h
          · exact (hMno5 _ hm4).2 h
          · exact (hMno5 _ hm5).1 h
          · exact (hMno5 _ hm5).2 h
        · by_cases hzfix3 : inA4Fix3 z = true
          · have hznot2 : z ∉ a5ProperCanonList 2 := by
              intro hz2
              have h27 : ∀ w ∈ a5ProperCanonList 2, w ∈ a5ProperCanonList 7 := by decide
              exact hznot7 (h27 z hz2)
            have hinc := caseB_gen2_incompatible_with_fix3 z hzfix3 hznot2
            have hm1 := M.mul_mem hg2M hzM
            have hm2 := M.mul_mem hg3M hm1
            have hm3 := M.mul_mem (M.mul_mem hg3M hg3M) hm1
            have hm4 := M.mul_mem hg2M (M.mul_mem hg3M hzM)
            have hm5 := M.mul_mem hzM hg2M
            rcases hinc with (h | h) | (h | h) | (h | h) | (h | h) | (h | h)
            · exact (hMno5 _ hm1).1 h
            · exact (hMno5 _ hm1).2 h
            · exact (hMno5 _ hm2).1 h
            · exact (hMno5 _ hm2).2 h
            · exact (hMno5 _ hm3).1 h
            · exact (hMno5 _ hm3).2 h
            · exact (hMno5 _ hm4).1 h
            · exact (hMno5 _ hm4).2 h
            · exact (hMno5 _ hm5).1 h
            · exact (hMno5 _ hm5).2 h
          · have hfalse : inA4Fix3 z = false := Bool.eq_false_iff.mpr hzfix3
            have hwM := evalPosWord_mem M hg3M hzM (wordBOutTo5Table z.1)
            rcases caseB_outside_three_branches_hits_five z hz5 hznot7 hfalse with hc | hc
            · exact (hMno5 _ hwM).1 hc
            · exact (hMno5 _ hwM).2 hc
      · intro z hz
        rw [mem_a5CanonSubgroup_castSucc (7 : Fin 8)] at hz
        rw [← caseB_a4_generated_by_32 z hz]
        exact evalPosWord_mem M hg3M hg2M _
    by_cases hs3 : ∃ y ∈ H₁, y ∈ a5ProperCanonList 5 ∧ y ∉ a5ProperCanonList 2
    · obtain ⟨y, hyH₁, hy5, hynot2⟩ := hs3
      have hrefl_mem : a5ReflS3 ∈ H₁ := by
        rw [← caseB_s3_reaches_refl y hy5 hynot2]
        exact evalPosWord_mem H₁ hg3_mem hyH₁ _
      refine ⟨(5 : Fin 8).castSucc, u, le_antisymm ?_ ?_⟩
      · intro z hzH₁
        rw [mem_a5CanonSubgroup_castSucc (5 : Fin 8)]
        by_contra hznot5
        have hznot2 : z ∉ a5ProperCanonList 2 := by
          intro hz2
          have h25 : ∀ w ∈ a5ProperCanonList 2, w ∈ a5ProperCanonList 5 := by decide
          exact hznot5 (h25 z hz2)
        by_cases hza4 : z ∈ a5ProperCanonList 7 ∨ inA4Fix3 z = true
        · have hinc := caseB_reflS3_incompatible_with_a4 z hza4 hznot2
          have hm1 := H₁.mul_mem hrefl_mem hzH₁
          have hm2 := H₁.mul_mem hg3_mem hm1
          have hm3 := H₁.mul_mem (H₁.mul_mem hg3_mem hg3_mem) hm1
          have hm4 := H₁.mul_mem hrefl_mem (H₁.mul_mem hg3_mem hzH₁)
          have hm5 := H₁.mul_mem hzH₁ hrefl_mem
          rcases hinc with (h | h) | (h | h) | (h | h) | (h | h) | (h | h)
          · exact (hno5_1 _ hm1).1 h
          · exact (hno5_1 _ hm1).2 h
          · exact (hno5_1 _ hm2).1 h
          · exact (hno5_1 _ hm2).2 h
          · exact (hno5_1 _ hm3).1 h
          · exact (hno5_1 _ hm3).2 h
          · exact (hno5_1 _ hm4).1 h
          · exact (hno5_1 _ hm4).2 h
          · exact (hno5_1 _ hm5).1 h
          · exact (hno5_1 _ hm5).2 h
        · have hza4_1 : z ∉ a5ProperCanonList 7 := fun h => hza4 (Or.inl h)
          have hfalse : inA4Fix3 z = false :=
            Bool.eq_false_iff.mpr (fun h => hza4 (Or.inr h))
          have hwH₁ := evalPosWord_mem H₁ hg3_mem hzH₁ (wordBOutTo5Table z.1)
          rcases caseB_outside_three_branches_hits_five z hznot5 hza4_1 hfalse with hc | hc
          · exact (hno5_1 _ hwH₁).1 hc
          · exact (hno5_1 _ hwH₁).2 hc
      · intro z hz
        rw [mem_a5CanonSubgroup_castSucc (5 : Fin 8)] at hz
        simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact H₁.one_mem
        · exact hg3_mem
        · exact H₁.pow_mem hg3_mem 2
        · exact hrefl_mem
        · exact H₁.mul_mem hg3_mem hrefl_mem
        · exact H₁.mul_mem (H₁.pow_mem hg3_mem 2) hrefl_mem
    · by_cases ha4 : ∃ y ∈ H₁, y ∈ a5ProperCanonList 7 ∧ y ∉ a5ProperCanonList 2
      · exact ⟨(7 : Fin 8).castSucc, u, hA4_eq H₁ hno5_1 hg3_mem ha4⟩
      · by_cases hfix3 : ∃ y ∈ H₁, inA4Fix3 y = true ∧ y ∉ a5ProperCanonList 2
        · obtain ⟨y, hyH₁, hyfix3, hynot2⟩ := hfix3
          let H₂ := H₁.map (MulAut.conj a5ReflS3).toMonoidHom
          have hno5_2 := no_five_cycle_preserved H₁ a5ReflS3 hno5_1
          have hg3_2 : a5Gen3 ∈ H₂ := by
            have hconj3 : a5ReflS3 * a5Gen3 * a5ReflS3⁻¹ ∈ H₂ := ⟨a5Gen3, hg3_mem, rfl⟩
            rw [← caseB_fix3_conj_by_reflS3.1]
            exact H₂.mul_mem hconj3 hconj3
          have hy2_mem : a5ReflS3 * y * a5ReflS3⁻¹ ∈ H₂ := ⟨y, hyH₁, rfl⟩
          have hy2_7 := caseB_fix3_conj_by_reflS3.2 y hyfix3 hynot2
          have heq2 := hA4_eq H₂ hno5_2 hg3_2 ⟨_, hy2_mem, hy2_7.1, hy2_7.2⟩
          dsimp only [H₂, H₁] at heq2
          rw [subgroup_map_conj_comp] at heq2
          exact ⟨(7 : Fin 8).castSucc, a5ReflS3 * u, heq2⟩
        · refine ⟨(2 : Fin 8).castSucc, u, le_antisymm ?_ (hC3_le H₁ hg3_mem)⟩
          intro z hzH₁
          rw [mem_a5CanonSubgroup_castSucc (2 : Fin 8)]
          by_contra hznot2
          have hznot5 : z ∉ a5ProperCanonList 5 := fun hz5 => hs3 ⟨z, hzH₁, hz5, hznot2⟩
          have hznot7 : z ∉ a5ProperCanonList 7 := fun hz7 => ha4 ⟨z, hzH₁, hz7, hznot2⟩
          have hznotfix : inA4Fix3 z = false :=
            Bool.eq_false_iff.mpr (fun hzf => hfix3 ⟨z, hzH₁, hzf, hznot2⟩)
          have hwH₁ := evalPosWord_mem H₁ hg3_mem hzH₁ (wordBOutTo5Table z.1)
          rcases caseB_outside_three_branches_hits_five z hznot5 hznot7 hznotfix with hc | hc
          · exact (hno5_1 _ hwH₁).1 hc
          · exact (hno5_1 _ hwH₁).2 hc
  have honly01 : ∀ x ∈ H, a5Class x = 0 ∨ a5Class x = 1 := by
    intro x hx
    have hne5 := hno5 x hx
    have hne3 : a5Class x ≠ 2 := fun hc2 => h3 ⟨x, hx, hc2⟩
    rcases hc : a5Class x with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by
      have hne2' : v ≠ 2 := fun h => hne3 (hc.trans (Fin.ext h))
      have hne3' : v ≠ 3 := fun h => hne5.1 (hc.trans (Fin.ext h))
      have hne4' : v ≠ 4 := fun h => hne5.2 (hc.trans (Fin.ext h))
      omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h2 : ∃ x ∈ H, a5Class x = 1
  · obtain ⟨x, hxH, hx2⟩ := h2
    let u := evalPosWord a5Gen3 a5Gen5 (conjToCanonTable x.1)
    let H₁ := H.map (MulAut.conj u).toMonoidHom
    have h01_1 : ∀ z ∈ H₁, a5Class z = 0 ∨ a5Class z = 1 := by
      rintro _ ⟨w, hw, rfl⟩
      change a5Class (u * w * u⁻¹) = 0 ∨ a5Class (u * w * u⁻¹) = 1
      rw [a5Class_conj]
      exact honly01 w hw
    have hg2_mem : a5Gen2 ∈ H₁ := by
      have hux_mem : u * x * u⁻¹ ∈ H₁ := ⟨x, hxH, rfl⟩
      rwa [(conjToCanon_spec x).2.1 hx2] at hux_mem
    have hsub3 : ∀ z ∈ H₁, z ∈ a5ProperCanonList 3 := by
      intro z hz
      by_contra hznot3
      rcases caseC_outside_v4_hits_higher_order z hznot3 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rcases h01_1 z hz with hc | hc
        · exact h0 hc
        · exact h1 hc
      · rcases h01_1 (a5Gen2 * z) (H₁.mul_mem hg2_mem hz) with hc | hc
        · exact h0 hc
        · exact h1 hc
    by_cases hv4 : ∃ y ∈ H₁, y ∉ a5ProperCanonList 1
    · obtain ⟨y, hyH₁, hynot1⟩ := hv4
      have hBC : a5KleinB ∈ H₁ ∧ a5KleinC ∈ H₁ := by
        rcases caseC_v4_other_reaches_all y (hsub3 y hyH₁) hynot1 with ⟨rfl, hmul⟩ | ⟨rfl, hmul⟩
        · exact ⟨hyH₁, hmul ▸ H₁.mul_mem hg2_mem hyH₁⟩
        · exact ⟨hmul ▸ H₁.mul_mem hg2_mem hyH₁, hyH₁⟩
      refine ⟨(3 : Fin 8).castSucc, u, le_antisymm ?_ ?_⟩
      · intro z hz
        exact (mem_a5CanonSubgroup_castSucc (3 : Fin 8) z).mpr (hsub3 z hz)
      · intro z hz
        rw [mem_a5CanonSubgroup_castSucc (3 : Fin 8)] at hz
        simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact H₁.one_mem
        · exact hg2_mem
        · exact hBC.1
        · exact hBC.2
    · have hv4' : ∀ y ∈ H₁, y ∈ a5ProperCanonList 1 := fun y hy =>
        Classical.not_not.mp (fun hn => hv4 ⟨y, hy, hn⟩)
      refine ⟨(1 : Fin 8).castSucc, u, le_antisymm ?_ ?_⟩
      · intro z hz
        exact (mem_a5CanonSubgroup_castSucc (1 : Fin 8) z).mpr (hv4' z hz)
      · intro z hz
        rw [mem_a5CanonSubgroup_castSucc (1 : Fin 8)] at hz
        simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact H₁.one_mem
        · exact hg2_mem
  · have hclass0_eq_one : ∀ x : A5G, a5Class x = 0 → x = 1 := by decide
    refine ⟨(0 : Fin 8).castSucc, 1, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx0 : a5Class x = 0 :=
        (honly01 x hx).resolve_right (fun hc1 => h2 ⟨x, hx, hc1⟩)
      have hx1 : x = 1 := hclass0_eq_one x hx0
      subst hx1
      exact (a5CanonSubgroup (0 : Fin 8).castSucc).one_mem
    · intro z hz
      rw [mem_a5CanonSubgroup_castSucc (0 : Fin 8)] at hz
      simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz
      exact (H.map (MulAut.conj 1).toMonoidHom).one_mem

/-- Every cyclic subgroup `Subgroup.zpowers g` (`g ∈ alternatingGroup (Fin 5)`) is conjugate in
`alternatingGroup (Fin 5)` to one of the 4 canonical cyclic subgroups
`a5CanonSubgroup 0` (`C₁`), `a5CanonSubgroup 1` (`C₂`), `a5CanonSubgroup 2` (`C₃`), or
`a5CanonSubgroup 4` (`C₅`). -/
private lemma zpowers_le_of_mem_sub {G : Type*} [Group G] {H : Subgroup G} {x : G} (hx : x ∈ H) :
    Subgroup.zpowers x ≤ H := by
  intro z hz
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact H.zpow_mem hx k

theorem a5_cyclicSubgroup_conj_eq_canon (g : alternatingGroup (Fin 5)) :
    ∃ (t : Fin 8) (u : alternatingGroup (Fin 5)),
      t ∈ ({0, 1, 2, 4} : Finset (Fin 8)) ∧
        (Subgroup.zpowers g).map (MulAut.conj u).toMonoidHom = a5CanonSubgroup t.castSucc := by
  have hsp := conjToCanon_spec g
  dsimp only at hsp
  generalize hu : evalPosWord a5Gen3 a5Gen5 (conjToCanonTable g.1) = u at hsp
  have hmap_zp :
      (Subgroup.zpowers g).map (MulAut.conj u).toMonoidHom = Subgroup.zpowers (u * g * u⁻¹) :=
    MonoidHom.map_zpowers (MulAut.conj u).toMonoidHom g
  have hc_cases : a5Class g = 0 ∨ a5Class g = 1 ∨ a5Class g = 2 ∨ a5Class g = 3 ∨ a5Class g = 4 := by
    have hv : (a5Class g).1 = 0 ∨ (a5Class g).1 = 1 ∨ (a5Class g).1 = 2 ∨
        (a5Class g).1 = 3 ∨ (a5Class g).1 = 4 := by omega
    rcases hv with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  rcases hc_cases with hc | hc | hc | hc | hc
  · refine ⟨0, u, by decide, ?_⟩
    rw [hmap_zp, hsp.1 hc]
    apply le_antisymm
    · exact zpowers_le_of_mem_sub (a5CanonSubgroup (0 : Fin 8).castSucc).one_mem
    · intro z hz
      rw [mem_a5CanonSubgroup_castSucc (0 : Fin 8)] at hz
      simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
      subst hz; exact (Subgroup.zpowers (1 : A5G)).one_mem
  · refine ⟨1, u, by decide, ?_⟩
    rw [hmap_zp, hsp.2.1 hc]
    apply le_antisymm
    · exact zpowers_le_of_mem_sub ((mem_a5CanonSubgroup_castSucc (1 : Fin 8) a5Gen2).mpr (.tail _ (.head _)))
    · intro z hz
      rw [mem_a5CanonSubgroup_castSucc (1 : Fin 8)] at hz
      simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact (Subgroup.zpowers a5Gen2).one_mem
      · exact Subgroup.mem_zpowers a5Gen2
  · refine ⟨2, u, by decide, ?_⟩
    rw [hmap_zp, hsp.2.2.1 hc]
    apply le_antisymm
    · exact zpowers_le_of_mem_sub ((mem_a5CanonSubgroup_castSucc (2 : Fin 8) a5Gen3).mpr (.tail _ (.head _)))
    · intro z hz
      rw [mem_a5CanonSubgroup_castSucc (2 : Fin 8)] at hz
      simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact (Subgroup.zpowers a5Gen3).one_mem
      · exact Subgroup.mem_zpowers a5Gen3
      · exact (Subgroup.zpowers a5Gen3).pow_mem (Subgroup.mem_zpowers a5Gen3) 2
  · have h4_eq : Subgroup.zpowers a5Gen5 = a5CanonSubgroup (4 : Fin 8).castSucc := by
      apply le_antisymm
      · exact zpowers_le_of_mem_sub
          ((mem_a5CanonSubgroup_castSucc (4 : Fin 8) a5Gen5).mpr (.tail _ (.head _)))
      · intro z hz
        rw [mem_a5CanonSubgroup_castSucc (4 : Fin 8)] at hz
        simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact Subgroup.mem_zpowers_iff.mpr ⟨0, rfl⟩
        · exact Subgroup.mem_zpowers_iff.mpr ⟨1, zpow_one _⟩
        · exact Subgroup.mem_zpowers_iff.mpr ⟨2, rfl⟩
        · exact Subgroup.mem_zpowers_iff.mpr ⟨3, rfl⟩
        · exact Subgroup.mem_zpowers_iff.mpr ⟨4, rfl⟩
    refine ⟨4, u, by decide, ?_⟩
    rw [hmap_zp, hsp.2.2.2.1 hc, h4_eq]
  · have h4_eq : Subgroup.zpowers a5Gen5 = a5CanonSubgroup (4 : Fin 8).castSucc := by
      apply le_antisymm
      · exact zpowers_le_of_mem_sub
          ((mem_a5CanonSubgroup_castSucc (4 : Fin 8) a5Gen5).mpr (.tail _ (.head _)))
      · intro z hz
        rw [mem_a5CanonSubgroup_castSucc (4 : Fin 8)] at hz
        simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact Subgroup.mem_zpowers_iff.mpr ⟨0, rfl⟩
        · exact Subgroup.mem_zpowers_iff.mpr ⟨1, zpow_one _⟩
        · exact Subgroup.mem_zpowers_iff.mpr ⟨2, rfl⟩
        · exact Subgroup.mem_zpowers_iff.mpr ⟨3, rfl⟩
        · exact Subgroup.mem_zpowers_iff.mpr ⟨4, rfl⟩
    have hzp_eq : Subgroup.zpowers (a5Gen5 ^ 2) = Subgroup.zpowers a5Gen5 := by
      apply le_antisymm
      · exact Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨2, rfl⟩)
      · exact Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨3, gen5_sq_cube⟩)
    refine ⟨4, u, by decide, ?_⟩
    rw [hmap_zp, hsp.2.2.2.2 hc, hzp_eq, h4_eq]

end SubgroupConjugacyClassification

section InducedMultiplicityClassification

/-- Induced-character multiplicity `⟨Ind_H^{A₅} φ, χ_i⟩_{A₅} = |H|⁻¹ ∑_{h ∈ H} φ(h) conj(χ_i(h))`
for any subgroup `H : Subgroup (alternatingGroup (Fin 5))` and linear character `φ : H →* ℂˣ`,
expressed over `alternatingGroup (Fin 5)` without requiring a `[Fintype H]` typeclass parameter. -/
noncomputable def a5InducedMultiplicity
    (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ) (i : Fin 5) : ℂ :=
  open Classical in
  (((Finset.univ.filter (· ∈ H)).card : ℂ)⁻¹) *
    ∑ g : alternatingGroup (Fin 5),
      if hg : g ∈ H then (φ ⟨g, hg⟩ : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ i g) else 0

/-- Induced class function `(Ind_H^{A₅} φ)(g) = |H|⁻¹ ∑_{x ∈ A₅, x⁻¹ g x ∈ H} φ(x⁻¹ g x)` on the
full group `alternatingGroup (Fin 5)`. -/
noncomputable def a5InducedClassFun
    (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ)
    (g : alternatingGroup (Fin 5)) : ℂ :=
  open Classical in
  (((Finset.univ.filter (· ∈ H)).card : ℂ)⁻¹) *
    ∑ x : alternatingGroup (Fin 5),
      if hx : x⁻¹ * g * x ∈ H then (φ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0

/-- **Frobenius reciprocity on `alternatingGroup (Fin 5)`**: the inner product of
`a5InducedClassFun H φ` against `a5CharacterSystem.χ i` over `alternatingGroup (Fin 5)` equals
`a5InducedMultiplicity H φ i`. -/
theorem a5_frobenius_reciprocity
    (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ) (i : Fin 5) :
    (Fintype.card (alternatingGroup (Fin 5)) : ℂ)⁻¹ *
        (∑ g : alternatingGroup (Fin 5),
          a5InducedClassFun H φ g * starRingEnd ℂ (a5CharacterSystem.χ i g)) =
      a5InducedMultiplicity H φ i := by
  classical
  unfold a5InducedClassFun a5InducedMultiplicity
  have hstep1 :
      (∑ g : alternatingGroup (Fin 5),
        ((((Finset.univ.filter (· ∈ H)).card : ℂ)⁻¹) *
          ∑ x : alternatingGroup (Fin 5),
            if hx : x⁻¹ * g * x ∈ H then (φ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0) *
          starRingEnd ℂ (a5CharacterSystem.χ i g)) =
      (((Finset.univ.filter (· ∈ H)).card : ℂ)⁻¹) *
        ∑ g : alternatingGroup (Fin 5), ∑ x : alternatingGroup (Fin 5),
          (if hx : x⁻¹ * g * x ∈ H then (φ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0) *
            starRingEnd ℂ (a5CharacterSystem.χ i g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_assoc, Finset.sum_mul]
  rw [hstep1, ← mul_assoc, mul_comm (Fintype.card (alternatingGroup (Fin 5)) : ℂ)⁻¹, mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  have hinner : ∀ x : A5G,
      (∑ g : A5G,
          (if hx : x⁻¹ * g * x ∈ H then (φ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0) *
            starRingEnd ℂ (a5CharacterSystem.χ i g)) =
        ∑ y : A5G,
          if hy : y ∈ H then (φ ⟨y, hy⟩ : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ i y) else 0 := by
    intro x
    let eConj : A5G ≃ A5G :=
      { toFun := fun g => x⁻¹ * g * x
        invFun := fun y => x * y * x⁻¹
        left_inv := fun g => by group
        right_inv := fun y => by group }
    refine Fintype.sum_equiv eConj _ _ fun g => ?_
    dsimp [eConj]
    have hχ : a5CharacterSystem.χ i (x⁻¹ * g * x) = a5CharacterSystem.χ i g := by
      dsimp [a5CharacterSystem]
      have hcls : a5Class (x⁻¹ * g * x) = a5Class g := by
        simpa using a5Class_conj x⁻¹ g
      rw [hcls]
    rw [hχ]
    split_ifs <;> simp
  have hsum_x :
      (∑ x : alternatingGroup (Fin 5), ∑ g : alternatingGroup (Fin 5),
          (if hx : x⁻¹ * g * x ∈ H then (φ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0) *
            starRingEnd ℂ (a5CharacterSystem.χ i g)) =
        ∑ _x : alternatingGroup (Fin 5), ∑ y : alternatingGroup (Fin 5),
          if hy : y ∈ H then (φ ⟨y, hy⟩ : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ i y) else 0 :=
    Finset.sum_congr rfl fun x _ => hinner x
  rw [hsum_x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0 : (Fintype.card A5G : ℂ) ≠ 0 := by
    rw [card_alternatingGroup_fin5]; norm_num
  rw [inv_mul_cancel_left₀ hG0]

/-- Transporting `(H, φ)` along an equality `hEq : H₁ = H₂` preserves `a5InducedMultiplicity`. -/
lemma a5InducedMultiplicity_congr_eq {H₁ H₂ : Subgroup (alternatingGroup (Fin 5))}
    (hEq : H₁ = H₂) (φ : H₁ →* ℂˣ) :
    let φ₂ : H₂ →* ℂˣ := φ.comp (MulEquiv.subgroupCongr hEq).symm.toMonoidHom
    (φ = 1 → φ₂ = 1) ∧
    ∀ i : Fin 5, a5InducedMultiplicity H₁ φ i = a5InducedMultiplicity H₂ φ₂ i := by
  subst hEq
  refine ⟨fun h1 => by subst h1; ext x; rfl, fun _ => rfl⟩

/-- Conjugating `(H, φ)` by any `u ∈ alternatingGroup (Fin 5)` preserves `a5InducedMultiplicity`
and sends trivial `φ = 1` to trivial `φ' = 1`. -/
lemma a5InducedMultiplicity_conj (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ)
    (u : alternatingGroup (Fin 5)) :
    ∃ φ' : H.map (MulAut.conj u).toMonoidHom →* ℂˣ,
      (φ = 1 → φ' = 1) ∧
      ∀ i : Fin 5,
        a5InducedMultiplicity H φ i =
          a5InducedMultiplicity (H.map (MulAut.conj u).toMonoidHom) φ' i := by
  classical
  let eSub : H ≃* H.map (MulAut.conj u).toMonoidHom :=
    { toFun := fun h => ⟨u * h.1 * u⁻¹, ⟨h.1, h.2, rfl⟩⟩
      invFun := fun h' => ⟨u⁻¹ * h'.1 * u, (subgroup_map_conj_apply H u h'.1).mp h'.2⟩
      left_inv := fun h => Subtype.ext (by change u⁻¹ * (u * h.1 * u⁻¹) * u = h.1; group)
      right_inv := fun h' => Subtype.ext (by change u * (u⁻¹ * h'.1 * u) * u⁻¹ = h'.1; group)
      map_mul' := fun a b => Subtype.ext (by
        change u * (a.1 * b.1) * u⁻¹ = (u * a.1 * u⁻¹) * (u * b.1 * u⁻¹)
        group) }
  let φ' : H.map (MulAut.conj u).toMonoidHom →* ℂˣ := φ.comp eSub.symm.toMonoidHom
  refine ⟨φ', fun h1 => by subst h1; ext x; rfl, fun i => ?_⟩
  · unfold a5InducedMultiplicity
    have hcard :
        (Finset.univ.filter (· ∈ H)).card =
          (Finset.univ.filter (· ∈ H.map (MulAut.conj u).toMonoidHom)).card := by
      refine Finset.card_bij (fun g _ => u * g * u⁻¹) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact ⟨g, hg, rfl⟩
      · intro g₁ _ g₂ _ heq
        calc g₁ = u⁻¹ * (u * g₁ * u⁻¹) * u := by group
          _ = u⁻¹ * (u * g₂ * u⁻¹) * u := by rw [heq]
          _ = g₂ := by group
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact ⟨u⁻¹ * z * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (subgroup_map_conj_apply H u z).mp hz⟩, by group⟩
    rw [hcard]
    congr 1
    let eG : A5G ≃ A5G :=
      { toFun := fun g => u * g * u⁻¹
        invFun := fun z => u⁻¹ * z * u
        left_inv := fun g => by group
        right_inv := fun z => by group }
    refine Fintype.sum_equiv eG _ _ fun g => ?_
    have hχ : a5CharacterSystem.χ i (eG g) = a5CharacterSystem.χ i g := by
      dsimp [a5CharacterSystem, eG]
      rw [a5Class_conj u g]
    by_cases hg : g ∈ H
    · have hug : eG g ∈ H.map (MulAut.conj u).toMonoidHom := ⟨g, hg, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hg), dite_eq_left_of_eq_true (eq_true hug), hχ]
      have hφ : φ' ⟨eG g, hug⟩ = φ ⟨g, hg⟩ := by
        change φ (eSub.symm (eSub ⟨g, hg⟩)) = φ ⟨g, hg⟩
        rw [MulEquiv.symm_apply_apply]
      rw [hφ]
    · have hug : eG g ∉ H.map (MulAut.conj u).toMonoidHom := by
        intro hmem
        have := (subgroup_map_conj_apply H u (u * g * u⁻¹)).mp hmem
        have hsimp : u⁻¹ * (u * g * u⁻¹) * u = g := by group
        rw [hsimp] at this
        exact hg this
      rw [dite_eq_right_of_eq_false (eq_false hg), dite_eq_right_of_eq_false (eq_false hug)]

lemma mem_a5CanonSubgroup_of_lt (t : Fin 9) (ht : t.1 < 8) (x : alternatingGroup (Fin 5)) :
    x ∈ a5CanonSubgroup t ↔ x ∈ a5ProperCanonList ⟨t.1, ht⟩ := by
  unfold a5CanonSubgroup
  simp [ht]

private lemma eval_canonSubgroup (t : Fin 9) (ht : t.1 < 8)
    (φ : a5CanonSubgroup t →* ℂˣ) (i : Fin 5) :
    a5InducedMultiplicity (a5CanonSubgroup t) φ i =
      (((a5ProperCanonList ⟨t.1, ht⟩).length : ℂ)⁻¹) *
        (((a5ProperCanonList ⟨t.1, ht⟩).attach.map
          (fun x => (φ ⟨x.1, (mem_a5CanonSubgroup_of_lt t ht x.1).mpr x.2⟩ : ℂ) *
            ((a5CharRealTable i (a5Class x.1) : ℝ) : ℂ))).sum) := by
  classical
  let t8 : Fin 8 := ⟨t.1, ht⟩
  unfold a5InducedMultiplicity
  have hnodup : (a5ProperCanonList t8).Nodup := a5ProperCanonList_nodup t8
  have hnodup_att : (a5ProperCanonList t8).attach.Nodup := hnodup.attach
  have hfilt_eq :
      (Finset.univ : Finset A5G).filter (· ∈ a5CanonSubgroup t) =
        (a5ProperCanonList t8).toFinset := by
    ext g
    simp [mem_a5CanonSubgroup_of_lt t ht g, t8]
  have hcard :
      ((Finset.univ : Finset A5G).filter (· ∈ a5CanonSubgroup t)).card =
        (a5ProperCanonList t8).length := by
    rw [hfilt_eq, List.card_toFinset, List.dedup_eq_self.mpr hnodup]
  rw [hcard]
  congr 1
  have hsum_filt :
      (∑ g : A5G,
          if hg : g ∈ a5CanonSubgroup t then
            (φ ⟨g, hg⟩ : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ i g)
          else 0) =
        ∑ g ∈ (a5ProperCanonList t8).toFinset,
          if hg : g ∈ a5CanonSubgroup t then
            (φ ⟨g, hg⟩ : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ i g)
          else 0 := by
    rw [← hfilt_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ a5CanonSubgroup t <;> simp [hg]
  rw [hsum_filt, ← Finset.sum_attach (a5ProperCanonList t8).toFinset]
  let eAtt : {x // x ∈ (a5ProperCanonList t8).toFinset} ≃ {x // x ∈ a5ProperCanonList t8} :=
    { toFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
      invFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hto_att :
      (∑ x ∈ (a5ProperCanonList t8).toFinset.attach,
          if hg : x.1 ∈ a5CanonSubgroup t then
            (φ ⟨x.1, hg⟩ : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ i x.1)
          else 0) =
        ∑ y ∈ (a5ProperCanonList t8).attach.toFinset,
          (φ ⟨y.1, (mem_a5CanonSubgroup_of_lt t ht y.1).mpr y.2⟩ : ℂ) *
            ((a5CharRealTable i (a5Class y.1) : ℝ) : ℂ) := by
    have huniv1 : (a5ProperCanonList t8).toFinset.attach = Finset.univ := rfl
    have huniv2 : (a5ProperCanonList t8).attach.toFinset = Finset.univ := by ext y; simp
    rw [huniv1, huniv2]
    refine Fintype.sum_equiv eAtt _ _ fun x => ?_
    have hx : x.1 ∈ a5CanonSubgroup t :=
      (mem_a5CanonSubgroup_of_lt t ht x.1).mpr (List.mem_toFinset.mp x.2)
    split_ifs
    dsimp [eAtt, a5CharacterSystem]
    rw [Complex.conj_ofReal]
  rw [hto_att, List.sum_toFinset _ hnodup_att]

private lemma complex_unit_sq_eq_one {u : ℂˣ} (hu : u ^ 2 = 1) :
    (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  have hc : (u : ℂ) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val : ℂˣ → ℂ) hu
  exact sq_eq_one_iff.mp hc

private lemma complex_unit_cube_sum {u : ℂˣ} (hu3 : u ^ 3 = 1) (hne : (u : ℂ) ≠ 1) :
    (u : ℂ) + (u : ℂ) ^ 2 = -1 := by
  have hc : (u : ℂ) ^ 3 - 1 = 0 := by
    have : (u : ℂ) ^ 3 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val : ℂˣ → ℂ) hu3
    rw [this, sub_self]
  have hfac : ((u : ℂ) - 1) * ((u : ℂ) ^ 2 + (u : ℂ) + 1) = 0 := by
    linear_combination hc
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hne
  · linear_combination h2

private lemma complex_unit_fifth_pairs {u : ℂˣ} (hu5 : u ^ 5 = 1) (hne : (u : ℂ) ≠ 1) :
    let φg : ℂ := (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)
    let ψg : ℂ := (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)
    ((u : ℂ) + (u : ℂ) ^ 4 = φg - 1 ∧ (u : ℂ) ^ 2 + (u : ℂ) ^ 3 = ψg - 1) ∨
      ((u : ℂ) + (u : ℂ) ^ 4 = ψg - 1 ∧ (u : ℂ) ^ 2 + (u : ℂ) ^ 3 = φg - 1) := by
  intro φg ψg
  have hu5c : (u : ℂ) ^ 5 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val : ℂˣ → ℂ) hu5
  have hsum4 : (u : ℂ) ^ 4 + (u : ℂ) ^ 3 + (u : ℂ) ^ 2 + (u : ℂ) + 1 = 0 := by
    have hsub : (u : ℂ) ^ 5 - 1 = 0 := by rw [hu5c, sub_self]
    have hfac : ((u : ℂ) - 1) * ((u : ℂ) ^ 4 + (u : ℂ) ^ 3 + (u : ℂ) ^ 2 + (u : ℂ) + 1) = 0 := by
      linear_combination hsub
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact h2
  set α : ℂ := (u : ℂ) + (u : ℂ) ^ 4
  set β : ℂ := (u : ℂ) ^ 2 + (u : ℂ) ^ 3
  have hαβ_sum : α + β = -1 := by
    dsimp [α, β]; linear_combination hsum4
  have hαβ_mul : α * β = -1 := by
    dsimp [α, β]
    calc ((u : ℂ) + (u : ℂ) ^ 4) * ((u : ℂ) ^ 2 + (u : ℂ) ^ 3)
        = (u : ℂ) ^ 3 + (u : ℂ) ^ 4 + (u : ℂ) ^ 5 * (u : ℂ) + (u : ℂ) ^ 5 * (u : ℂ) ^ 2 := by ring
      _ = (u : ℂ) ^ 3 + (u : ℂ) ^ 4 + (u : ℂ) + (u : ℂ) ^ 2 := by rw [hu5c]; ring
      _ = -1 := by linear_combination hsum4
  have hsq5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hquad : (2 * α + 1) ^ 2 = ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 := by
    rw [hsq5]
    have hβ : β = -1 - α := by linear_combination hαβ_sum
    rw [hβ] at hαβ_mul
    linear_combination -4 * hαβ_mul
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hpos | hneg
  · left
    have hα : α = φg - 1 := by
      dsimp [φg]; push_cast; linear_combination hpos / 2
    refine ⟨hα, ?_⟩
    dsimp [φg, ψg] at hα ⊢; push_cast at hα ⊢
    linear_combination hαβ_sum - hα
  · right
    have hα : α = ψg - 1 := by
      dsimp [ψg]; push_cast; linear_combination hneg / 2
    refine ⟨hα, ?_⟩
    dsimp [φg, ψg] at hα ⊢; push_cast at hα ⊢
    linear_combination hαβ_sum - hα

private lemma comm_eq_one_in_comm_group {A : Type*} [CommGroup A] (x y : A) :
    x * y * x⁻¹ * y⁻¹ = 1 := by
  rw [mul_comm x y]; group

private lemma a5_hom_top_trivial (φ : (⊤ : Subgroup A5G) →* ℂˣ) (x : (⊤ : Subgroup A5G)) :
    φ x = 1 := by
  let u₀ : A5G := mkEvenPerm ![0, 2, 1, 4, 3] ![0, 2, 1, 4, 3]
    (by intro y; fin_cases y <;> rfl) (by intro y; fin_cases y <;> rfl) (by decide)
  let v₀ : A5G := a5ReflS3
  have hcomm3 : u₀ * v₀ * u₀⁻¹ * v₀⁻¹ = a5Gen3 := by decide
  have hcomm5 : a5ReflD10 * (a5Gen5 ^ 2) * a5ReflD10⁻¹ * (a5Gen5 ^ 2)⁻¹ = a5Gen5 := by decide
  have hφ3 : φ ⟨a5Gen3, trivial⟩ = 1 := by
    have hsub : (⟨u₀, trivial⟩ : (⊤ : Subgroup A5G)) * ⟨v₀, trivial⟩ *
        (⟨u₀, trivial⟩)⁻¹ * (⟨v₀, trivial⟩)⁻¹ = ⟨a5Gen3, trivial⟩ := Subtype.ext hcomm3
    rw [← hsub, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact comm_eq_one_in_comm_group _ _
  have hφ5 : φ ⟨a5Gen5, trivial⟩ = 1 := by
    have hsub : (⟨a5ReflD10, trivial⟩ : (⊤ : Subgroup A5G)) * ⟨a5Gen5 ^ 2, trivial⟩ *
        (⟨a5ReflD10, trivial⟩)⁻¹ * (⟨a5Gen5 ^ 2, trivial⟩)⁻¹ = ⟨a5Gen5, trivial⟩ :=
      Subtype.ext hcomm5
    rw [← hsub, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact comm_eq_one_in_comm_group _ _
  have hfold : ∀ (w : List Bool) (acc : A5G),
      φ ⟨acc, trivial⟩ = 1 →
      φ ⟨List.foldl (fun cur bit => cur * (if bit then a5Gen3 else a5Gen5)) acc w, trivial⟩ = 1 := by
    intro w
    induction w with
    | nil => intro acc hacc; exact hacc
    | cons bit rest ih =>
      intro acc hacc
      refine ih (acc * if bit then a5Gen3 else a5Gen5) ?_
      have hmul : (⟨acc * if bit then a5Gen3 else a5Gen5, trivial⟩ : (⊤ : Subgroup A5G)) =
          ⟨acc, trivial⟩ * ⟨if bit then a5Gen3 else a5Gen5, trivial⟩ := rfl
      rw [hmul, map_mul, hacc, one_mul]
      cases bit
      · exact hφ5
      · exact hφ3
  have hx_eq : (⟨evalPosWord a5Gen3 a5Gen5 (word35Table x.1.1), trivial⟩ :
      (⊤ : Subgroup A5G)) = x := Subtype.ext (eval_word35_eq x.1)
  rw [← hx_eq]
  exact hfold (word35Table x.1.1) 1 (φ.map_one)

private lemma canon_classes_table :
    a5Class 1 = 0 ∧
    a5Class a5Gen2 = 1 ∧ a5Class a5KleinB = 1 ∧ a5Class a5KleinC = 1 ∧
    a5Class a5Gen3 = 2 ∧ a5Class (a5Gen3 ^ 2) = 2 ∧
    a5Class a5Gen5 = 3 ∧ a5Class (a5Gen5 ^ 2) = 4 ∧
    a5Class (a5Gen5 ^ 3) = 4 ∧ a5Class (a5Gen5 ^ 4) = 3 ∧
    a5Class a5ReflS3 = 1 ∧ a5Class (a5Gen3 * a5ReflS3) = 1 ∧
    a5Class (a5Gen3 ^ 2 * a5ReflS3) = 1 ∧
    a5Class a5ReflD10 = 1 ∧ a5Class (a5Gen5 * a5ReflD10) = 1 ∧
    a5Class (a5Gen5 ^ 2 * a5ReflD10) = 1 ∧ a5Class (a5Gen5 ^ 3 * a5ReflD10) = 1 ∧
    a5Class (a5Gen5 ^ 4 * a5ReflD10) = 1 ∧
    a5Class (a5Gen3 * a5Gen2) = 2 ∧ a5Class (a5Gen3 * a5KleinB) = 2 ∧
    a5Class (a5Gen3 * a5KleinC) = 2 ∧
    a5Class (a5Gen3 ^ 2 * a5Gen2) = 2 ∧ a5Class (a5Gen3 ^ 2 * a5KleinB) = 2 ∧
    a5Class (a5Gen3 ^ 2 * a5KleinC) = 2 := by
  decide

private lemma canon_elem_relations :
    a5Gen2 ^ 2 = 1 ∧ a5KleinB ^ 2 = 1 ∧ a5Gen2 * a5KleinB = a5KleinC ∧
    a5Gen3 ^ 3 = 1 ∧ a5Gen5 ^ 5 = 1 ∧
    a5ReflS3 ^ 2 = 1 ∧ a5ReflS3 * a5Gen3 * a5ReflS3⁻¹ * a5Gen3⁻¹ = a5Gen3 ∧
    a5ReflD10 ^ 2 = 1 ∧ a5ReflD10 * (a5Gen5 ^ 2) * a5ReflD10⁻¹ * (a5Gen5 ^ 2)⁻¹ = a5Gen5 ∧
    a5Gen3 * a5Gen2 * a5Gen3⁻¹ * a5Gen2⁻¹ = a5KleinB ∧
    a5Gen3 * a5KleinB * a5Gen3⁻¹ * a5KleinB⁻¹ = a5KleinC ∧
    a5Gen3 * a5KleinC * a5Gen3⁻¹ * a5KleinC⁻¹ = a5Gen2 := by
  decide

/-- Exact subset of rows of `a5MonomialMult` realized on `a5CanonSubgroup t` (`t : Fin 9`). -/
def a5CanonRowSet : Fin 9 → Finset (Fin 17)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1, 2}
  | ⟨2, _⟩ => {3, 4}
  | ⟨3, _⟩ => {5, 6}
  | ⟨4, _⟩ => {7, 8, 9}
  | ⟨5, _⟩ => {10, 11}
  | ⟨6, _⟩ => {12, 13}
  | ⟨7, _⟩ => {14, 15}
  | ⟨8, _⟩ => {16}

/-- Classification of `a5InducedMultiplicity (a5CanonSubgroup t) φ` across all 9 canonical
subgroups `t : Fin 9` and all `φ : a5CanonSubgroup t →* ℂˣ`. -/
theorem a5_canon_inducedMultiplicity_eq_monomialRow
    (t : Fin 9) (φ : a5CanonSubgroup t →* ℂˣ) :
    ∃ m ∈ a5CanonRowSet t,
      (φ = 1 → m ∈ a5PermutationIndices) ∧
      (t ∈ ({0, 1, 2, 4} : Finset (Fin 9)) → m ∈ a5CyclicMonomialIndices) ∧
      ∀ i : Fin 5, a5InducedMultiplicity (a5CanonSubgroup t) φ i = (a5MonomialMult m i : ℂ) := by
  rcases canon_classes_table with
    ⟨hc1, hcg2, hckB, hckC, hcg3, hcg3_2, hcg5, hcg5_2, hcg5_3, hcg5_4,
     hcrs3, hcg3rs3, hcg32rs3, hcrd10, hcg5rd10, hcg52rd10, hcg53rd10, hcg54rd10,
     hca4_1, hca4_2, hca4_3, hca4_4, hca4_5, hca4_6⟩
  rcases canon_elem_relations with
    ⟨hrg2, hrkB, hrkBC, hrg3, hrg5, hrrs3, hrcomms3, hrrd10, hrcommd10,
     hrcomma4_1, hrcomma4_2, hrcomma4_3⟩
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by
    fin_cases t <;> simp
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, by decide, fun _ => by decide, fun _ => by decide, fun i => ?_⟩
    rw [eval_canonSubgroup _ (by decide) φ i]
    have h1 : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 0) = 1 := fun _ => rfl
    simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton, h1, map_one,
      Units.val_one, one_mul, hc1]
    fin_cases i <;> simp [a5CharRealTable, a5MonomialMult]
  · let x2 : a5CanonSubgroup 1 :=
      ⟨a5Gen2, (mem_a5CanonSubgroup_of_lt 1 (by decide) a5Gen2).mpr (.tail _ (.head _))⟩
    have h1 : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 1) = 1 := fun _ => rfl
    have hx2 : ∀ p, (⟨a5Gen2, p⟩ : a5CanonSubgroup 1) = x2 := fun _ => rfl
    have hx2_sq : x2 ^ 2 = 1 := Subtype.ext hrg2
    rcases complex_unit_sq_eq_one (by rw [← map_pow, hx2_sq, map_one] : (φ x2) ^ 2 = 1) with hp | hm
    · refine ⟨1, by decide, fun _ => by decide, fun _ => by decide, fun i => ?_⟩
      rw [eval_canonSubgroup _ (by decide) φ i]
      simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        h1, hx2, map_one, Units.val_one, hc1, hcg2]
      rw [hp]
      fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
    · refine ⟨2, by decide, fun htriv => ?_, fun _ => by decide, fun i => ?_⟩
      · exfalso; rw [htriv] at hm; norm_num at hm
      · rw [eval_canonSubgroup _ (by decide) φ i]
        simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
          h1, hx2, map_one, Units.val_one, hc1, hcg2]
        rw [hm]
        fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
  · let x3 : a5CanonSubgroup 2 :=
      ⟨a5Gen3, (mem_a5CanonSubgroup_of_lt 2 (by decide) a5Gen3).mpr (.tail _ (.head _))⟩
    have h1 : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 2) = 1 := fun _ => rfl
    have hx3 : ∀ p, (⟨a5Gen3, p⟩ : a5CanonSubgroup 2) = x3 := fun _ => rfl
    have hx3_sq : ∀ p, (⟨a5Gen3 ^ 2, p⟩ : a5CanonSubgroup 2) = x3 ^ 2 := fun _ => rfl
    have hx3_cube : x3 ^ 3 = 1 := Subtype.ext hrg3
    have hφ3 : (φ x3) ^ 3 = 1 := by rw [← map_pow, hx3_cube, map_one]
    by_cases hω1 : (φ x3 : ℂ) = 1
    · refine ⟨3, by decide, fun _ => by decide, fun _ => by decide, fun i => ?_⟩
      rw [eval_canonSubgroup _ (by decide) φ i]
      simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        h1, hx3, hx3_sq, map_one, map_pow, Units.val_one, Units.val_pow_eq_pow_val,
        hc1, hcg3, hcg3_2]
      rw [hω1]
      fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
    · have hωsum := complex_unit_cube_sum hφ3 hω1
      refine ⟨4, by decide, fun htriv => ?_, fun _ => by decide, fun i => ?_⟩
      · exfalso; apply hω1; rw [htriv]; rfl
      · rw [eval_canonSubgroup _ (by decide) φ i]
        simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
          h1, hx3, hx3_sq, map_one, map_pow, Units.val_one, Units.val_pow_eq_pow_val,
          hc1, hcg3, hcg3_2]
        have hcomb : (φ x3 : ℂ) * ((a5CharRealTable i 2 : ℝ) : ℂ) +
            ((φ x3 : ℂ) ^ 2 * ((a5CharRealTable i 2 : ℝ) : ℂ) + 0) =
            ((φ x3 : ℂ) + (φ x3 : ℂ) ^ 2) * ((a5CharRealTable i 2 : ℝ) : ℂ) := by ring
        rw [hcomb, hωsum]
        fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
  · let xa : a5CanonSubgroup 3 :=
      ⟨a5Gen2, (mem_a5CanonSubgroup_of_lt 3 (by decide) a5Gen2).mpr (.tail _ (.head _))⟩
    let xb : a5CanonSubgroup 3 :=
      ⟨a5KleinB, (mem_a5CanonSubgroup_of_lt 3 (by decide) a5KleinB).mpr (.tail _ (.tail _ (.head _)))⟩
    let xc : a5CanonSubgroup 3 :=
      ⟨a5KleinC, (mem_a5CanonSubgroup_of_lt 3 (by decide) a5KleinC).mpr (.tail _ (.tail _ (.tail _ (.head _))))⟩
    have h1 : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 3) = 1 := fun _ => rfl
    have hxa : ∀ p, (⟨a5Gen2, p⟩ : a5CanonSubgroup 3) = xa := fun _ => rfl
    have hxb : ∀ p, (⟨a5KleinB, p⟩ : a5CanonSubgroup 3) = xb := fun _ => rfl
    have hxc : ∀ p, (⟨a5KleinC, p⟩ : a5CanonSubgroup 3) = xc := fun _ => rfl
    have hxc_eq : xc = xa * xb := Subtype.ext hrkBC.symm
    have hφa := complex_unit_sq_eq_one (by
      have : xa ^ 2 = 1 := Subtype.ext hrg2
      rw [← map_pow, this, map_one] : (φ xa) ^ 2 = 1)
    have hφb := complex_unit_sq_eq_one (by
      have : xb ^ 2 = 1 := Subtype.ext hrkB
      rw [← map_pow, this, map_one] : (φ xb) ^ 2 = 1)
    have hφc_val : (φ xc : ℂ) = (φ xa : ℂ) * (φ xb : ℂ) := by
      rw [hxc_eq, map_mul, Units.val_mul]
    have hv4_sum :
        ((φ xa : ℂ) = 1 ∧ (φ xb : ℂ) = 1 ∧ (φ xa : ℂ) + (φ xb : ℂ) + (φ xc : ℂ) = 3) ∨
        (((φ xa : ℂ) ≠ 1 ∨ (φ xb : ℂ) ≠ 1) ∧ (φ xa : ℂ) + (φ xb : ℂ) + (φ xc : ℂ) = -1) := by
      rw [hφc_val]
      rcases hφa with ha | ha <;> rcases hφb with hb | hb <;> rw [ha, hb] <;> norm_num
    rcases hv4_sum with ⟨_, _, hsum3⟩ | ⟨hne, hsum_neg1⟩
    · refine ⟨5, by decide, fun _ => by decide, fun h => by simp at h, fun i => ?_⟩
      rw [eval_canonSubgroup _ (by decide) φ i]
      simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        h1, hxa, hxb, hxc, map_one, Units.val_one, hc1, hcg2, hckB, hckC]
      have hcomb :
          (φ xa : ℂ) * ((a5CharRealTable i 1 : ℝ) : ℂ) +
            ((φ xb : ℂ) * ((a5CharRealTable i 1 : ℝ) : ℂ) +
              ((φ xc : ℂ) * ((a5CharRealTable i 1 : ℝ) : ℂ) + 0)) =
            ((φ xa : ℂ) + (φ xb : ℂ) + (φ xc : ℂ)) * ((a5CharRealTable i 1 : ℝ) : ℂ) := by ring
      rw [hcomb, hsum3]
      fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
    · refine ⟨6, by decide, fun htriv => ?_, fun h => by simp at h, fun i => ?_⟩
      · exfalso; rcases hne with h | h <;> apply h <;> rw [htriv] <;> rfl
      · rw [eval_canonSubgroup _ (by decide) φ i]
        simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
          h1, hxa, hxb, hxc, map_one, Units.val_one, hc1, hcg2, hckB, hckC]
        have hcomb :
            (φ xa : ℂ) * ((a5CharRealTable i 1 : ℝ) : ℂ) +
              ((φ xb : ℂ) * ((a5CharRealTable i 1 : ℝ) : ℂ) +
                ((φ xc : ℂ) * ((a5CharRealTable i 1 : ℝ) : ℂ) + 0)) =
              ((φ xa : ℂ) + (φ xb : ℂ) + (φ xc : ℂ)) * ((a5CharRealTable i 1 : ℝ) : ℂ) := by ring
        rw [hcomb, hsum_neg1]
        fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
  · let x5 : a5CanonSubgroup 4 :=
      ⟨a5Gen5, (mem_a5CanonSubgroup_of_lt 4 (by decide) a5Gen5).mpr (.tail _ (.head _))⟩
    have h1 : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 4) = 1 := fun _ => rfl
    have hx5 : ∀ p, (⟨a5Gen5, p⟩ : a5CanonSubgroup 4) = x5 := fun _ => rfl
    have hp2 : ∀ p, (⟨a5Gen5 ^ 2, p⟩ : a5CanonSubgroup 4) = x5 ^ 2 := fun _ => rfl
    have hp3 : ∀ p, (⟨a5Gen5 ^ 3, p⟩ : a5CanonSubgroup 4) = x5 ^ 3 := fun _ => rfl
    have hp4 : ∀ p, (⟨a5Gen5 ^ 4, p⟩ : a5CanonSubgroup 4) = x5 ^ 4 := fun _ => rfl
    have hx5_pow : x5 ^ 5 = 1 := Subtype.ext hrg5
    have hφ5 : (φ x5) ^ 5 = 1 := by rw [← map_pow, hx5_pow, map_one]
    have hsq5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    by_cases hζ1 : (φ x5 : ℂ) = 1
    · refine ⟨7, by decide, fun _ => by decide, fun _ => by decide, fun i => ?_⟩
      rw [eval_canonSubgroup _ (by decide) φ i]
      simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        h1, hx5, hp2, hp3, hp4, map_one, map_pow, Units.val_one, Units.val_pow_eq_pow_val,
        hc1, hcg5, hcg5_2, hcg5_3, hcg5_4]
      rw [hζ1]
      fin_cases i <;> { simp [a5CharRealTable, a5MonomialMult]; try ring }
    · rcases complex_unit_fifth_pairs hφ5 hζ1 with ⟨h14, h23⟩ | ⟨h14, h23⟩
      · refine ⟨8, by decide, fun htriv => ?_, fun _ => by decide, fun i => ?_⟩
        · exfalso; apply hζ1; rw [htriv]; rfl
        · rw [eval_canonSubgroup _ (by decide) φ i]
          simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
            h1, hx5, hp2, hp3, hp4, map_one, map_pow, Units.val_one, Units.val_pow_eq_pow_val,
            hc1, hcg5, hcg5_2, hcg5_3, hcg5_4]
          have hgroup :
              (φ x5 : ℂ) * ((a5CharRealTable i 3 : ℝ) : ℂ) +
                ((φ x5 : ℂ) ^ 2 * ((a5CharRealTable i 4 : ℝ) : ℂ) +
                  ((φ x5 : ℂ) ^ 3 * ((a5CharRealTable i 4 : ℝ) : ℂ) +
                    ((φ x5 : ℂ) ^ 4 * ((a5CharRealTable i 3 : ℝ) : ℂ) + 0))) =
                ((φ x5 : ℂ) + (φ x5 : ℂ) ^ 4) * ((a5CharRealTable i 3 : ℝ) : ℂ) +
                ((φ x5 : ℂ) ^ 2 + (φ x5 : ℂ) ^ 3) * ((a5CharRealTable i 4 : ℝ) : ℂ) := by ring
          rw [hgroup, h14, h23]
          fin_cases i <;>
            { simp [a5CharRealTable, a5MonomialMult]; try { ring_nf; try rw [hsq5]; try norm_num } }
      · refine ⟨9, by decide, fun htriv => ?_, fun _ => by decide, fun i => ?_⟩
        · exfalso; apply hζ1; rw [htriv]; rfl
        · rw [eval_canonSubgroup _ (by decide) φ i]
          simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
            h1, hx5, hp2, hp3, hp4, map_one, map_pow, Units.val_one, Units.val_pow_eq_pow_val,
            hc1, hcg5, hcg5_2, hcg5_3, hcg5_4]
          have hgroup :
              (φ x5 : ℂ) * ((a5CharRealTable i 3 : ℝ) : ℂ) +
                ((φ x5 : ℂ) ^ 2 * ((a5CharRealTable i 4 : ℝ) : ℂ) +
                  ((φ x5 : ℂ) ^ 3 * ((a5CharRealTable i 4 : ℝ) : ℂ) +
                    ((φ x5 : ℂ) ^ 4 * ((a5CharRealTable i 3 : ℝ) : ℂ) + 0))) =
                ((φ x5 : ℂ) + (φ x5 : ℂ) ^ 4) * ((a5CharRealTable i 3 : ℝ) : ℂ) +
                ((φ x5 : ℂ) ^ 2 + (φ x5 : ℂ) ^ 3) * ((a5CharRealTable i 4 : ℝ) : ℂ) := by ring
          rw [hgroup, h14, h23]
          fin_cases i <;>
            { simp [a5CharRealTable, a5MonomialMult]; try { ring_nf; try rw [hsq5]; try norm_num } }
  · let x3 : a5CanonSubgroup 5 :=
      ⟨a5Gen3, (mem_a5CanonSubgroup_of_lt 5 (by decide) a5Gen3).mpr (.tail _ (.head _))⟩
    let xs : a5CanonSubgroup 5 :=
      ⟨a5ReflS3, (mem_a5CanonSubgroup_of_lt 5 (by decide) a5ReflS3).mpr (.tail _ (.tail _ (.tail _ (.head _))))⟩
    have hφ3_eq1 : φ x3 = 1 := by
      have hcomm : xs * x3 * xs⁻¹ * x3⁻¹ = x3 := Subtype.ext hrcomms3
      rw [← hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact comm_eq_one_in_comm_group _ _
    have hφs := complex_unit_sq_eq_one (by
      have : xs ^ 2 = 1 := Subtype.ext hrrs3
      rw [← map_pow, this, map_one] : (φ xs) ^ 2 = 1)
    have h1 : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 5) = 1 := fun _ => rfl
    have hx3 : ∀ p, (⟨a5Gen3, p⟩ : a5CanonSubgroup 5) = x3 := fun _ => rfl
    have hp2 : ∀ p, (⟨a5Gen3 ^ 2, p⟩ : a5CanonSubgroup 5) = x3 ^ 2 := fun _ => rfl
    have hxs : ∀ p, (⟨a5ReflS3, p⟩ : a5CanonSubgroup 5) = xs := fun _ => rfl
    have hps1 : ∀ p, (⟨a5Gen3 * a5ReflS3, p⟩ : a5CanonSubgroup 5) = x3 * xs := fun _ => rfl
    have hps2 : ∀ p, (⟨a5Gen3 ^ 2 * a5ReflS3, p⟩ : a5CanonSubgroup 5) = x3 ^ 2 * xs := fun _ => rfl
    rcases hφs with hs1 | hsm1
    · refine ⟨10, by decide, fun _ => by decide, fun h => by simp at h, fun i => ?_⟩
      rw [eval_canonSubgroup _ (by decide) φ i]
      simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        h1, hx3, hp2, hxs, hps1, hps2, map_one, map_mul, map_pow, hφ3_eq1, one_pow, one_mul,
        Units.val_one, hc1, hcg3, hcg3_2, hcrs3, hcg3rs3, hcg32rs3]
      rw [hs1]
      fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
    · refine ⟨11, by decide, fun htriv => ?_, fun h => by simp at h, fun i => ?_⟩
      · exfalso; rw [htriv] at hsm1; norm_num at hsm1
      · rw [eval_canonSubgroup _ (by decide) φ i]
        simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
          h1, hx3, hp2, hxs, hps1, hps2, map_one, map_mul, map_pow, hφ3_eq1, one_pow, one_mul,
          Units.val_one, hc1, hcg3, hcg3_2, hcrs3, hcg3rs3, hcg32rs3]
        rw [hsm1]
        fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
  · let x5 : a5CanonSubgroup 6 :=
      ⟨a5Gen5, (mem_a5CanonSubgroup_of_lt 6 (by decide) a5Gen5).mpr (.tail _ (.head _))⟩
    let xt : a5CanonSubgroup 6 :=
      ⟨a5ReflD10, (mem_a5CanonSubgroup_of_lt 6 (by decide) a5ReflD10).mpr (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    have hφ5_eq1 : φ x5 = 1 := by
      have hcomm : xt * (x5 ^ 2) * xt⁻¹ * (x5 ^ 2)⁻¹ = x5 := Subtype.ext hrcommd10
      rw [← hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact comm_eq_one_in_comm_group _ _
    have hφt := complex_unit_sq_eq_one (by
      have : xt ^ 2 = 1 := Subtype.ext hrrd10
      rw [← map_pow, this, map_one] : (φ xt) ^ 2 = 1)
    have h1 : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 6) = 1 := fun _ => rfl
    have hx5 : ∀ p, (⟨a5Gen5, p⟩ : a5CanonSubgroup 6) = x5 := fun _ => rfl
    have hp2 : ∀ p, (⟨a5Gen5 ^ 2, p⟩ : a5CanonSubgroup 6) = x5 ^ 2 := fun _ => rfl
    have hp3 : ∀ p, (⟨a5Gen5 ^ 3, p⟩ : a5CanonSubgroup 6) = x5 ^ 3 := fun _ => rfl
    have hp4 : ∀ p, (⟨a5Gen5 ^ 4, p⟩ : a5CanonSubgroup 6) = x5 ^ 4 := fun _ => rfl
    have hxt : ∀ p, (⟨a5ReflD10, p⟩ : a5CanonSubgroup 6) = xt := fun _ => rfl
    have hpt1 : ∀ p, (⟨a5Gen5 * a5ReflD10, p⟩ : a5CanonSubgroup 6) = x5 * xt := fun _ => rfl
    have hpt2 : ∀ p, (⟨a5Gen5 ^ 2 * a5ReflD10, p⟩ : a5CanonSubgroup 6) = x5 ^ 2 * xt := fun _ => rfl
    have hpt3 : ∀ p, (⟨a5Gen5 ^ 3 * a5ReflD10, p⟩ : a5CanonSubgroup 6) = x5 ^ 3 * xt := fun _ => rfl
    have hpt4 : ∀ p, (⟨a5Gen5 ^ 4 * a5ReflD10, p⟩ : a5CanonSubgroup 6) = x5 ^ 4 * xt := fun _ => rfl
    rcases hφt with ht1 | htm1
    · refine ⟨12, by decide, fun _ => by decide, fun h => by simp at h, fun i => ?_⟩
      rw [eval_canonSubgroup _ (by decide) φ i]
      simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        h1, hx5, hp2, hp3, hp4, hxt, hpt1, hpt2, hpt3, hpt4, map_one, map_mul, map_pow,
        hφ5_eq1, one_pow, one_mul, Units.val_one, hc1, hcg5, hcg5_2, hcg5_3, hcg5_4,
        hcrd10, hcg5rd10, hcg52rd10, hcg53rd10, hcg54rd10]
      rw [ht1]
      fin_cases i <;> { simp [a5CharRealTable, a5MonomialMult]; try ring }
    · refine ⟨13, by decide, fun htriv => ?_, fun h => by simp at h, fun i => ?_⟩
      · exfalso; rw [htriv] at htm1; norm_num at htm1
      · rw [eval_canonSubgroup _ (by decide) φ i]
        simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
          h1, hx5, hp2, hp3, hp4, hxt, hpt1, hpt2, hpt3, hpt4, map_one, map_mul, map_pow,
          hφ5_eq1, one_pow, one_mul, Units.val_one, hc1, hcg5, hcg5_2, hcg5_3, hcg5_4,
          hcrd10, hcg5rd10, hcg52rd10, hcg53rd10, hcg54rd10]
        rw [htm1]
        fin_cases i <;> { simp [a5CharRealTable, a5MonomialMult]; try ring }
  · let x3 : a5CanonSubgroup 7 :=
      ⟨a5Gen3, (mem_a5CanonSubgroup_of_lt 7 (by decide) a5Gen3).mpr (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
    let xa : a5CanonSubgroup 7 :=
      ⟨a5Gen2, (mem_a5CanonSubgroup_of_lt 7 (by decide) a5Gen2).mpr (.tail _ (.head _))⟩
    let xb : a5CanonSubgroup 7 :=
      ⟨a5KleinB, (mem_a5CanonSubgroup_of_lt 7 (by decide) a5KleinB).mpr (.tail _ (.tail _ (.head _)))⟩
    let xc : a5CanonSubgroup 7 :=
      ⟨a5KleinC, (mem_a5CanonSubgroup_of_lt 7 (by decide) a5KleinC).mpr (.tail _ (.tail _ (.tail _ (.head _))))⟩
    have hφb1 : φ xb = 1 := by
      have hcomm : x3 * xa * x3⁻¹ * xa⁻¹ = xb := Subtype.ext hrcomma4_1
      rw [← hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact comm_eq_one_in_comm_group _ _
    have hφc1 : φ xc = 1 := by
      have hcomm : x3 * xb * x3⁻¹ * xb⁻¹ = xc := Subtype.ext hrcomma4_2
      rw [← hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact comm_eq_one_in_comm_group _ _
    have hφa1 : φ xa = 1 := by
      have hcomm : x3 * xc * x3⁻¹ * xc⁻¹ = xa := Subtype.ext hrcomma4_3
      rw [← hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact comm_eq_one_in_comm_group _ _
    have hφ3 : (φ x3) ^ 3 = 1 := by
      have : x3 ^ 3 = 1 := Subtype.ext hrg3
      rw [← map_pow, this, map_one]
    have h1 : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 7) = 1 := fun _ => rfl
    have hx3 : ∀ p, (⟨a5Gen3, p⟩ : a5CanonSubgroup 7) = x3 := fun _ => rfl
    have hxa : ∀ p, (⟨a5Gen2, p⟩ : a5CanonSubgroup 7) = xa := fun _ => rfl
    have hxb : ∀ p, (⟨a5KleinB, p⟩ : a5CanonSubgroup 7) = xb := fun _ => rfl
    have hxc : ∀ p, (⟨a5KleinC, p⟩ : a5CanonSubgroup 7) = xc := fun _ => rfl
    have hc1_a : ∀ p, (⟨a5Gen3 * a5Gen2, p⟩ : a5CanonSubgroup 7) = x3 * xa := fun _ => rfl
    have hc1_b : ∀ p, (⟨a5Gen3 * a5KleinB, p⟩ : a5CanonSubgroup 7) = x3 * xb := fun _ => rfl
    have hc1_c : ∀ p, (⟨a5Gen3 * a5KleinC, p⟩ : a5CanonSubgroup 7) = x3 * xc := fun _ => rfl
    have hp2 : ∀ p, (⟨a5Gen3 ^ 2, p⟩ : a5CanonSubgroup 7) = x3 ^ 2 := fun _ => rfl
    have hc2_a : ∀ p, (⟨a5Gen3 ^ 2 * a5Gen2, p⟩ : a5CanonSubgroup 7) = x3 ^ 2 * xa := fun _ => rfl
    have hc2_b : ∀ p, (⟨a5Gen3 ^ 2 * a5KleinB, p⟩ : a5CanonSubgroup 7) = x3 ^ 2 * xb := fun _ => rfl
    have hc2_c : ∀ p, (⟨a5Gen3 ^ 2 * a5KleinC, p⟩ : a5CanonSubgroup 7) = x3 ^ 2 * xc := fun _ => rfl
    by_cases hω1 : (φ x3 : ℂ) = 1
    · refine ⟨14, by decide, fun _ => by decide, fun h => by simp at h, fun i => ?_⟩
      rw [eval_canonSubgroup _ (by decide) φ i]
      simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
        h1, hx3, hxa, hxb, hxc, hc1_a, hc1_b, hc1_c, hp2, hc2_a, hc2_b, hc2_c,
        map_one, map_mul, map_pow, hφa1, hφb1, hφc1, mul_one, Units.val_one,
        Units.val_pow_eq_pow_val, hc1, hcg2, hckB, hckC, hcg3, hcg3_2,
        hca4_1, hca4_2, hca4_3, hca4_4, hca4_5, hca4_6]
      rw [hω1]
      fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
    · have hωsum := complex_unit_cube_sum hφ3 hω1
      refine ⟨15, by decide, fun htriv => ?_, fun h => by simp at h, fun i => ?_⟩
      · exfalso; apply hω1; rw [htriv]; rfl
      · rw [eval_canonSubgroup _ (by decide) φ i]
        simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
          h1, hx3, hxa, hxb, hxc, hc1_a, hc1_b, hc1_c, hp2, hc2_a, hc2_b, hc2_c,
          map_one, map_mul, map_pow, hφa1, hφb1, hφc1, mul_one, Units.val_one,
          Units.val_pow_eq_pow_val, hc1, hcg2, hckB, hckC, hcg3, hcg3_2,
          hca4_1, hca4_2, hca4_3, hca4_4, hca4_5, hca4_6]
        have hcomb :
            (φ x3 : ℂ) * ((a5CharRealTable i 2 : ℝ) : ℂ) +
              ((φ x3 : ℂ) * ((a5CharRealTable i 2 : ℝ) : ℂ) +
                ((φ x3 : ℂ) * ((a5CharRealTable i 2 : ℝ) : ℂ) +
                  ((φ x3 : ℂ) * ((a5CharRealTable i 2 : ℝ) : ℂ) +
                    ((φ x3 : ℂ) ^ 2 * ((a5CharRealTable i 2 : ℝ) : ℂ) +
                      ((φ x3 : ℂ) ^ 2 * ((a5CharRealTable i 2 : ℝ) : ℂ) +
                        ((φ x3 : ℂ) ^ 2 * ((a5CharRealTable i 2 : ℝ) : ℂ) +
                          ((φ x3 : ℂ) ^ 2 * ((a5CharRealTable i 2 : ℝ) : ℂ) + 0))))))) =
              4 * ((φ x3 : ℂ) + (φ x3 : ℂ) ^ 2) * ((a5CharRealTable i 2 : ℝ) : ℂ) := by ring
        rw [hcomb, hωsum]
        fin_cases i <;> simp [a5CharRealTable, a5MonomialMult] <;> norm_num
  · refine ⟨16, by decide, fun _ => by decide, fun h => by simp at h, fun i => ?_⟩
    classical
    unfold a5InducedMultiplicity
    let eTop : (a5CanonSubgroup 8) ≃* (⊤ : Subgroup A5G) :=
      MulEquiv.subgroupCongr a5CanonSubgroup_eight_eq_top
    have hmem8 : ∀ g : A5G, g ∈ a5CanonSubgroup 8 := by
      intro g; rw [a5CanonSubgroup_eight_eq_top]; trivial
    have hfilt8 : (Finset.univ : Finset A5G).filter (· ∈ a5CanonSubgroup 8) = Finset.univ := by
      ext g; simp [hmem8 g]
    have hφ_all : ∀ h : a5CanonSubgroup 8, (φ h : ℂ) = 1 := by
      intro h
      let φTop : (⊤ : Subgroup A5G) →* ℂˣ := φ.comp eTop.symm.toMonoidHom
      have := a5_hom_top_trivial φTop (eTop h)
      dsimp [φTop] at this
      rw [MulEquiv.symm_apply_apply] at this
      simpa using congrArg (Units.val : ℂˣ → ℂ) this
    rw [hfilt8, Finset.card_univ]
    have hsum_eq :
        (∑ g : A5G,
            if hg : g ∈ a5CanonSubgroup 8 then
              (φ ⟨g, hg⟩ : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ i g)
            else 0) =
          ∑ g : A5G, a5CharacterSystem.χ 0 g * starRingEnd ℂ (a5CharacterSystem.χ i g) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [dite_eq_left_of_eq_true (eq_true (hmem8 g)), hφ_all ⟨g, hmem8 g⟩]
      dsimp [a5CharacterSystem, a5CharRealTable]
    rw [hsum_eq, a5CharacterSystem.hortho 0 i, card_alternatingGroup_fin5]
    fin_cases i <;> simp [a5MonomialMult]

/-- **Main exhaustiveness theorem**: for **every** subgroup `H : Subgroup (alternatingGroup (Fin 5))`
and **every** linear character `φ : H →* ℂˣ`, the induced-character multiplicity vector
`a5InducedMultiplicity H φ` equals one of the 17 rows of `a5MonomialMult`. -/
theorem a5_inducedMultiplicity_eq_monomialRow
    (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ) :
    ∃ m : Fin 17, ∀ i : Fin 5, a5InducedMultiplicity H φ i = (a5MonomialMult m i : ℂ) := by
  obtain ⟨t, u, hconj⟩ := a5_subgroup_conj_eq_canon H
  obtain ⟨φ', _, hmult⟩ := a5InducedMultiplicity_conj H φ u
  have ⟨_, heq⟩ := a5InducedMultiplicity_congr_eq hconj φ'
  obtain ⟨m, _, _, _, hm⟩ :=
    a5_canon_inducedMultiplicity_eq_monomialRow t (φ'.comp (MulEquiv.subgroupCongr hconj).symm.toMonoidHom)
  exact ⟨m, fun i => (hmult i).trans ((heq i).trans (hm i))⟩

/-- **Permutation-character exhaustiveness**: for **every** subgroup
`H : Subgroup (alternatingGroup (Fin 5))`, `a5InducedMultiplicity H 1` equals one of the 9
permutation rows `m ∈ a5PermutationIndices`. -/
theorem a5_trivialChar_inducedMultiplicity_eq_permutationRow
    (H : Subgroup (alternatingGroup (Fin 5))) :
    ∃ m ∈ a5PermutationIndices,
      ∀ i : Fin 5, a5InducedMultiplicity H 1 i = (a5MonomialMult m i : ℂ) := by
  obtain ⟨t, u, hconj⟩ := a5_subgroup_conj_eq_canon H
  obtain ⟨φ', htriv, hmult⟩ := a5InducedMultiplicity_conj H 1 u
  have hφ'1 : φ' = 1 := htriv rfl
  subst hφ'1
  have ⟨htriv2, heq⟩ := a5InducedMultiplicity_congr_eq hconj (1 : H.map (MulAut.conj u).toMonoidHom →* ℂˣ)
  obtain ⟨m, _, hperm, _, hm⟩ :=
    a5_canon_inducedMultiplicity_eq_monomialRow t
      ((1 : H.map (MulAut.conj u).toMonoidHom →* ℂˣ).comp (MulEquiv.subgroupCongr hconj).symm.toMonoidHom)
  exact ⟨m, hperm (htriv2 rfl), fun i => (hmult i).trans ((heq i).trans (hm i))⟩

/-- **Cyclic-subgroup exhaustiveness**: for **every** `g : alternatingGroup (Fin 5)` and **every**
`φ : Subgroup.zpowers g →* ℂˣ`, `a5InducedMultiplicity (Subgroup.zpowers g) φ` equals one of the
8 cyclic rows `m ∈ a5CyclicMonomialIndices`. -/
theorem a5_cyclicSubgroup_inducedMultiplicity_eq_cyclicRow
    (g : alternatingGroup (Fin 5)) (φ : Subgroup.zpowers g →* ℂˣ) :
    ∃ m ∈ a5CyclicMonomialIndices,
      ∀ i : Fin 5,
        a5InducedMultiplicity (Subgroup.zpowers g) φ i = (a5MonomialMult m i : ℂ) := by
  obtain ⟨t, u, ht_cyc, hconj⟩ := a5_cyclicSubgroup_conj_eq_canon g
  obtain ⟨φ', _, hmult⟩ := a5InducedMultiplicity_conj (Subgroup.zpowers g) φ u
  have ⟨_, heq⟩ := a5InducedMultiplicity_congr_eq hconj φ'
  have ht9 : t.castSucc ∈ ({0, 1, 2, 4} : Finset (Fin 9)) := by
    fin_cases t <;> simp_all
  obtain ⟨m, _, _, hcyc, hm⟩ :=
    a5_canon_inducedMultiplicity_eq_monomialRow t.castSucc
      (φ'.comp (MulEquiv.subgroupCongr hconj).symm.toMonoidHom)
  exact ⟨m, hcyc ht9, fun i => (hmult i).trans ((heq i).trans (hm i))⟩

end InducedMultiplicityClassification

section ExplicitRealizabilityAndEquivalences

private lemma a5InducedMultiplicity_zero_of_triv (H : Subgroup A5G) :
    a5InducedMultiplicity H 1 0 = 1 := by
  classical
  unfold a5InducedMultiplicity
  have h1 : ∀ g : A5G,
      (if hg : g ∈ H then ((1 : H →* ℂˣ) ⟨g, hg⟩ : ℂ) *
        starRingEnd ℂ (a5CharacterSystem.χ 0 g) else 0) =
      if g ∈ H then (1 : ℂ) else 0 := by
    intro g
    split_ifs with hg
    · dsimp [a5CharacterSystem, a5CharRealTable]; simp
    · rfl
  simp_rw [h1, Finset.sum_boole]
  have hne : ((Finset.univ.filter (· ∈ H)).card : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, ?_⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ 1, H.one_mem⟩
  exact inv_mul_cancel₀ hne

private lemma a5InducedMultiplicity_zero_of_nontriv (H : Subgroup A5G) (φ : H →* ℂˣ)
    (h₀ : H) (hne : (φ h₀ : ℂ) ≠ 1) :
    a5InducedMultiplicity H φ 0 = 0 := by
  classical
  unfold a5InducedMultiplicity
  have h1 : ∀ g : A5G,
      (if hg : g ∈ H then (φ ⟨g, hg⟩ : ℂ) * starRingEnd ℂ (a5CharacterSystem.χ 0 g) else 0) =
        if hg : g ∈ H then (φ ⟨g, hg⟩ : ℂ) else 0 := by
    intro g
    split_ifs with hg
    · dsimp [a5CharacterSystem, a5CharRealTable]; simp
    · rfl
  simp_rw [h1]
  set S : ℂ := ∑ g : A5G, if hg : g ∈ H then (φ ⟨g, hg⟩ : ℂ) else 0
  have hshift : (φ h₀ : ℂ) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h₀.1) _ _ fun g => ?_
    dsimp
    split_ifs with hg hmul hmul
    · have hsub : (⟨h₀.1 * g, hmul⟩ : H) = h₀ * ⟨g, hg⟩ := rfl
      rw [hsub, map_mul, Units.val_mul]
    · exact absurd (H.mul_mem h₀.2 hg) hmul
    · exfalso
      exact hg (by have := H.mul_mem (H.inv_mem h₀.2) hmul; simpa using this)
    · exact mul_zero _
  have hS0 : S = 0 := by
    have hfac : ((φ h₀ : ℂ) - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  rw [hS0, mul_zero]

private def modHomToUnits {H : Type*} [Group H] {d : ℕ}
    (idx : H → ℕ) (h1 : idx 1 % d = 0)
    (hmul : ∀ x y : H, idx (x * y) % d = (idx x + idx y) % d)
    (ζ : ℂˣ) (hζ : ζ ^ d = 1) : H →* ℂˣ where
  toFun x := ζ ^ (idx x % d)
  map_one' := by rw [h1, pow_zero]
  map_mul' x y := by
    rw [hmul x y]
    have hdiv := Nat.div_add_mod (idx x % d + idx y % d) d
    have hmod_eq : (idx x % d + idx y % d) % d = (idx x + idx y) % d := (Nat.add_mod _ _ _).symm
    rw [← hmod_eq]
    have hpow : ζ ^ (idx x % d + idx y % d) = ζ ^ ((idx x % d + idx y % d) % d) := by
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul, hζ, one_pow, one_mul]
    rw [← hpow, pow_add]

private noncomputable def unitNegOne : ℂˣ :=
  ⟨-1, -1, by norm_num, by norm_num⟩

private lemma unitNegOne_spec : unitNegOne ^ 2 = 1 ∧ (unitNegOne : ℂ) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · ext; dsimp [unitNegOne]; norm_num
  · dsimp [unitNegOne]; norm_num

private noncomputable def unitOmega3 : ℂˣ :=
  let w : ℂ := ((-1 / 2 : ℝ) : ℂ) + (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
  let wi : ℂ := ((-1 / 2 : ℝ) : ℂ) - (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
  ⟨w, wi, by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    dsimp [w, wi]
    calc (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
          (((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
        = (1 / 4 : ℂ) - (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * (Complex.I ^ 2) := by
          push_cast; ring
      _ = 1 := by rw [h3, Complex.I_sq]; norm_num,
   by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    dsimp [w, wi]
    calc (((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
          (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
        = (1 / 4 : ℂ) - (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * (Complex.I ^ 2) := by
          push_cast; ring
      _ = 1 := by rw [h3, Complex.I_sq]; norm_num⟩

private lemma unitOmega3_spec : unitOmega3 ^ 3 = 1 ∧ (unitOmega3 : ℂ) ≠ 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · ext
    change (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 3 = 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    calc ((-1 / 2 : ℂ) + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * Complex.I) ^ 3
        = (-1 / 8 : ℂ) + (3 / 8 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I +
          (-3 / 8 : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) * (Complex.I ^ 2) +
          (1 / 8 : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) * ((Real.sqrt 3 : ℝ) : ℂ) *
            (Complex.I ^ 2) * Complex.I := by ring
      _ = 1 := by rw [h3, hI2]; ring
  · intro heq
    have hre := congrArg Complex.re heq
    simp [unitOmega3] at hre
    norm_num at hre

private noncomputable def unitZeta5 : ℂˣ :=
  let c : ℝ := (Real.sqrt 5 - 1) / 4
  let s : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)
  ⟨(c : ℂ) + (s : ℂ) * Complex.I, (c : ℂ) - (s : ℂ) * Complex.I, by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs2 : s ^ 2 = (5 + Real.sqrt 5) / 8 := by
      dsimp [s]; refine Real.sq_sqrt (by have := Real.sqrt_nonneg 5; linarith)
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c]; rw [hs2]; linear_combination h5 / 16
    calc ((c : ℂ) + (s : ℂ) * Complex.I) * ((c : ℂ) - (s : ℂ) * Complex.I)
        = ((c ^ 2 : ℝ) : ℂ) - ((s ^ 2 : ℝ) : ℂ) * (Complex.I ^ 2) := by push_cast; ring
      _ = (((c ^ 2 + s ^ 2 : ℝ)) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
      _ = 1 := by rw [hcs]; norm_num,
   by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs2 : s ^ 2 = (5 + Real.sqrt 5) / 8 := by
      dsimp [s]; refine Real.sq_sqrt (by have := Real.sqrt_nonneg 5; linarith)
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c]; rw [hs2]; linear_combination h5 / 16
    calc ((c : ℂ) - (s : ℂ) * Complex.I) * ((c : ℂ) + (s : ℂ) * Complex.I)
        = ((c ^ 2 : ℝ) : ℂ) - ((s ^ 2 : ℝ) : ℂ) * (Complex.I ^ 2) := by push_cast; ring
      _ = (((c ^ 2 + s ^ 2 : ℝ)) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
      _ = 1 := by rw [hcs]; norm_num⟩

private lemma unitZeta5_spec :
    unitZeta5 ^ 5 = 1 ∧
    (unitZeta5 : ℂ) ≠ 1 ∧
    ((unitZeta5 : ℂ) + (unitZeta5 : ℂ) ^ 4 = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) - 1) ∧
    ((unitZeta5 ^ 2 : ℂˣ) : ℂ) ≠ 1 ∧
    (((unitZeta5 ^ 2 : ℂˣ) : ℂ) + ((unitZeta5 ^ 2 : ℂˣ) : ℂ) ^ 4 =
      (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) - 1) := by
  let c : ℝ := (Real.sqrt 5 - 1) / 4
  let s : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : s ^ 2 = (5 + Real.sqrt 5) / 8 := by
    dsimp [s]; refine Real.sq_sqrt (by have := Real.sqrt_nonneg 5; linarith)
  have hr3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by linear_combination Real.sqrt 5 * h5
  have hr4 : (Real.sqrt 5) ^ 4 = 25 := by linear_combination ((Real.sqrt 5) ^ 2 + 5) * h5
  have hr5 : (Real.sqrt 5) ^ 5 = 25 * Real.sqrt 5 := by linear_combination Real.sqrt 5 * hr4
  have hre5 : c ^ 5 - 10 * c ^ 3 * s ^ 2 + 5 * c * (s ^ 2) ^ 2 = 1 := by
    rw [hs2]; dsimp [c]
    ring_nf
    rw [hr5, hr4, hr3, h5]
    ring
  have him5 : 5 * c ^ 4 - 10 * c ^ 2 * s ^ 2 + (s ^ 2) ^ 2 = 0 := by
    rw [hs2]; dsimp [c]
    ring_nf
    rw [hr4, hr3, h5]
    ring
  have hpow5 : unitZeta5 ^ 5 = 1 := by
    ext
    change ((c : ℂ) + (s : ℂ) * Complex.I) ^ 5 = 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hexp :
        ((c : ℂ) + (s : ℂ) * Complex.I) ^ 5 =
          (((c ^ 5 - 10 * c ^ 3 * s ^ 2 + 5 * c * (s ^ 2) ^ 2 : ℝ)) : ℂ) +
          (((s * (5 * c ^ 4 - 10 * c ^ 2 * s ^ 2 + (s ^ 2) ^ 2) : ℝ)) : ℂ) * Complex.I := by
      push_cast
      calc ((c : ℂ) + (s : ℂ) * Complex.I) ^ 5
          = (c : ℂ) ^ 5 + 5 * (c : ℂ) ^ 4 * (s : ℂ) * Complex.I +
            10 * (c : ℂ) ^ 3 * (s : ℂ) ^ 2 * (Complex.I ^ 2) +
            10 * (c : ℂ) ^ 2 * (s : ℂ) ^ 3 * (Complex.I ^ 2) * Complex.I +
            5 * (c : ℂ) * (s : ℂ) ^ 4 * (Complex.I ^ 2) ^ 2 +
            (s : ℂ) ^ 5 * (Complex.I ^ 2) ^ 2 * Complex.I := by ring
        _ = _ := by rw [hI2]; ring
    rw [hexp, hre5, him5, mul_zero]
    norm_num
  have hinv : (unitZeta5 : ℂ) ^ 4 = ((c : ℂ) - (s : ℂ) * Complex.I) := by
    have h4 : unitZeta5 ^ 4 = unitZeta5⁻¹ := by
      apply mul_left_cancel (a := unitZeta5)
      rw [← pow_succ', hpow5, mul_inv_cancel]
    exact congrArg Units.val h4
  have hsum14 : (unitZeta5 : ℂ) + (unitZeta5 : ℂ) ^ 4 = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) - 1 := by
    rw [hinv]
    change ((c : ℂ) + (s : ℂ) * Complex.I) + ((c : ℂ) - (s : ℂ) * Complex.I) = _
    dsimp [c]; push_cast; ring
  have hne1 : (unitZeta5 : ℂ) ≠ 1 := by
    intro heq
    have : (unitZeta5 : ℂ) + (unitZeta5 : ℂ) ^ 4 = 2 := by rw [heq]; norm_num
    rw [hsum14] at this
    have hre := congrArg Complex.re this
    simp at hre
    nlinarith [h5]
  have hsum23 :
      ((unitZeta5 ^ 2 : ℂˣ) : ℂ) + ((unitZeta5 ^ 2 : ℂˣ) : ℂ) ^ 4 =
        (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) - 1 := by
    simp only [Units.val_pow_eq_pow_val]
    have h8 : (unitZeta5 : ℂ) ^ 8 = (unitZeta5 : ℂ) ^ 3 := by
      have hc5 : (unitZeta5 : ℂ) ^ 5 = 1 := by simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val : ℂˣ → ℂ) hpow5
      calc (unitZeta5 : ℂ) ^ 8 = (unitZeta5 : ℂ) ^ 5 * (unitZeta5 : ℂ) ^ 3 := by ring
        _ = (unitZeta5 : ℂ) ^ 3 := by rw [hc5, one_mul]
    rw [show ((unitZeta5 : ℂ) ^ 2) ^ 4 = (unitZeta5 : ℂ) ^ 8 by ring, h8]
    rcases complex_unit_fifth_pairs hpow5 hne1 with ⟨_, h23⟩ | ⟨h14_bad, _⟩
    · exact h23
    · exfalso
      rw [hsum14] at h14_bad
      have hre := congrArg Complex.re h14_bad
      simp at hre
      have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  have hne2 : ((unitZeta5 ^ 2 : ℂˣ) : ℂ) ≠ 1 := by
    intro heq
    have : ((unitZeta5 ^ 2 : ℂˣ) : ℂ) + ((unitZeta5 ^ 2 : ℂˣ) : ℂ) ^ 4 = 2 := by
      rw [heq]; norm_num
    rw [hsum23] at this
    have hre := congrArg Complex.re this
    simp at hre
    nlinarith [h5]
  exact ⟨hpow5, hne1, hsum14, hne2, hsum23⟩

private def idxMod (L : List A5G) (g : A5G) : ℕ := L.idxOf g

private lemma idx_c2_hom :
    idxMod (a5ProperCanonList 1) 1 % 2 = 0 ∧
    ∀ x ∈ a5ProperCanonList 1, ∀ y ∈ a5ProperCanonList 1,
      idxMod (a5ProperCanonList 1) (x * y) % 2 =
        (idxMod (a5ProperCanonList 1) x + idxMod (a5ProperCanonList 1) y) % 2 := by
  decide

private lemma idx_c3_hom :
    idxMod (a5ProperCanonList 2) 1 % 3 = 0 ∧
    ∀ x ∈ a5ProperCanonList 2, ∀ y ∈ a5ProperCanonList 2,
      idxMod (a5ProperCanonList 2) (x * y) % 3 =
        (idxMod (a5ProperCanonList 2) x + idxMod (a5ProperCanonList 2) y) % 3 := by
  decide

private def v4CharIdx (g : A5G) : ℕ :=
  if g == 1 || g == a5KleinB then 0 else 1

private lemma idx_v4_hom :
    v4CharIdx 1 % 2 = 0 ∧
    ∀ x ∈ a5ProperCanonList 3, ∀ y ∈ a5ProperCanonList 3,
      v4CharIdx (x * y) % 2 = (v4CharIdx x + v4CharIdx y) % 2 := by
  decide

set_option maxRecDepth 16384 in
private lemma idx_c5_hom :
    idxMod (a5ProperCanonList 4) 1 % 5 = 0 ∧
    ∀ x ∈ a5ProperCanonList 4, ∀ y ∈ a5ProperCanonList 4,
      idxMod (a5ProperCanonList 4) (x * y) % 5 =
        (idxMod (a5ProperCanonList 4) x + idxMod (a5ProperCanonList 4) y) % 5 := by
  decide

private def s3SignIdx (g : A5G) : ℕ :=
  if g ∈ a5ProperCanonList 2 then 0 else 1

set_option maxRecDepth 16384 in
private lemma idx_s3_hom :
    s3SignIdx 1 % 2 = 0 ∧
    ∀ x ∈ a5ProperCanonList 5, ∀ y ∈ a5ProperCanonList 5,
      s3SignIdx (x * y) % 2 = (s3SignIdx x + s3SignIdx y) % 2 := by
  decide

private def d10SignIdx (g : A5G) : ℕ :=
  if g ∈ a5ProperCanonList 4 then 0 else 1

set_option maxRecDepth 16384 in
private lemma idx_d10_hom :
    d10SignIdx 1 % 2 = 0 ∧
    ∀ x ∈ a5ProperCanonList 6, ∀ y ∈ a5ProperCanonList 6,
      d10SignIdx (x * y) % 2 = (d10SignIdx x + d10SignIdx y) % 2 := by
  decide

private def a4CosetIdx (g : A5G) : ℕ :=
  if g ∈ a5ProperCanonList 3 then 0
  else if g ∈ [a5Gen3, a5Gen3 * a5Gen2, a5Gen3 * a5KleinB, a5Gen3 * a5KleinC] then 1
  else 2

set_option maxRecDepth 16384 in
private lemma idx_a4_hom :
    a4CosetIdx 1 % 3 = 0 ∧
    ∀ x ∈ a5ProperCanonList 7, ∀ y ∈ a5ProperCanonList 7,
      a4CosetIdx (x * y) % 3 = (a4CosetIdx x + a4CosetIdx y) % 3 := by
  decide

private lemma a5CanonSubgroup_eq_zpowers_0 :
    a5CanonSubgroup 0 = Subgroup.zpowers (1 : A5G) := by
  apply le_antisymm
  · intro z hz
    rw [mem_a5CanonSubgroup_of_lt 0 (by decide)] at hz
    simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz; exact (Subgroup.zpowers 1).one_mem
  · exact zpowers_le_of_mem_sub (a5CanonSubgroup 0).one_mem

private lemma a5CanonSubgroup_eq_zpowers_1 :
    a5CanonSubgroup 1 = Subgroup.zpowers a5Gen2 := by
  apply le_antisymm
  · intro z hz
    rw [mem_a5CanonSubgroup_of_lt 1 (by decide)] at hz
    simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact (Subgroup.zpowers a5Gen2).one_mem
    · exact Subgroup.mem_zpowers a5Gen2
  · exact zpowers_le_of_mem_sub ((mem_a5CanonSubgroup_of_lt 1 (by decide) a5Gen2).mpr (.tail _ (.head _)))

private lemma a5CanonSubgroup_eq_zpowers_2 :
    a5CanonSubgroup 2 = Subgroup.zpowers a5Gen3 := by
  apply le_antisymm
  · intro z hz
    rw [mem_a5CanonSubgroup_of_lt 2 (by decide)] at hz
    simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact (Subgroup.zpowers a5Gen3).one_mem
    · exact Subgroup.mem_zpowers a5Gen3
    · exact (Subgroup.zpowers a5Gen3).pow_mem (Subgroup.mem_zpowers a5Gen3) 2
  · exact zpowers_le_of_mem_sub ((mem_a5CanonSubgroup_of_lt 2 (by decide) a5Gen3).mpr (.tail _ (.head _)))

private lemma a5CanonSubgroup_eq_zpowers_4 :
    a5CanonSubgroup 4 = Subgroup.zpowers a5Gen5 := by
  apply le_antisymm
  · intro z hz
    rw [mem_a5CanonSubgroup_of_lt 4 (by decide)] at hz
    simp only [a5ProperCanonList, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact (Subgroup.zpowers a5Gen5).one_mem
    · exact Subgroup.mem_zpowers a5Gen5
    · exact (Subgroup.zpowers a5Gen5).pow_mem (Subgroup.mem_zpowers a5Gen5) 2
    · exact (Subgroup.zpowers a5Gen5).pow_mem (Subgroup.mem_zpowers a5Gen5) 3
    · exact (Subgroup.zpowers a5Gen5).pow_mem (Subgroup.mem_zpowers a5Gen5) 4
  · exact zpowers_le_of_mem_sub ((mem_a5CanonSubgroup_of_lt 4 (by decide) a5Gen5).mpr (.tail _ (.head _)))

private lemma a5_realize_row8 :
    ∃ φ : a5CanonSubgroup 4 →* ℂˣ,
      ∀ i : Fin 5, a5InducedMultiplicity (a5CanonSubgroup 4) φ i = (a5MonomialMult 8 i : ℂ) := by
  let φ : a5CanonSubgroup 4 →* ℂˣ :=
    modHomToUnits (fun h => idxMod (a5ProperCanonList 4) h.1) idx_c5_hom.1
      (fun x y => idx_c5_hom.2 x.1 ((mem_a5CanonSubgroup_of_lt 4 (by decide) _).mp x.2)
        y.1 ((mem_a5CanonSubgroup_of_lt 4 (by decide) _).mp y.2))
      unitZeta5 unitZeta5_spec.1
  refine ⟨φ, ?_⟩
  obtain ⟨r, hr_in, _, _, hr⟩ := a5_canon_inducedMultiplicity_eq_monomialRow 4 φ
  let h₀ : a5CanonSubgroup 4 :=
    ⟨a5Gen5, (mem_a5CanonSubgroup_of_lt 4 (by decide) a5Gen5).mpr (.tail _ (.head _))⟩
  have hx1 : idxMod (a5ProperCanonList 4) a5Gen5 % 5 = 1 := by decide
  have hφ_gen : φ h₀ = unitZeta5 := by
    dsimp [φ, modHomToUnits, h₀]; rw [hx1, pow_one]
  have hne : (φ h₀ : ℂ) ≠ 1 := by
    rw [hφ_gen]; exact unitZeta5_spec.2.1
  have hr0 : a5MonomialMult r 0 = 0 := by
    have hc := (a5InducedMultiplicity_zero_of_nontriv _ φ h₀ hne).symm.trans (hr 0)
    exact_mod_cast hc.symm
  have h1 := hr 1
  rw [eval_canonSubgroup _ (by decide) φ 1] at h1
  rcases canon_classes_table with ⟨hc_1, _, _, _, _, _, hc_5, hc_52, hc_53, hc_54, _⟩
  have h0_eq : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 4) = 1 := fun _ => rfl
  have h1_eq : ∀ p, (⟨a5Gen5, p⟩ : a5CanonSubgroup 4) = h₀ := fun _ => rfl
  have h2_eq : ∀ p, (⟨a5Gen5 ^ 2, p⟩ : a5CanonSubgroup 4) = h₀ ^ 2 := fun _ => rfl
  have h3_eq : ∀ p, (⟨a5Gen5 ^ 3, p⟩ : a5CanonSubgroup 4) = h₀ ^ 3 := fun _ => rfl
  have h4_eq : ∀ p, (⟨a5Gen5 ^ 4, p⟩ : a5CanonSubgroup 4) = h₀ ^ 4 := fun _ => rfl
  have hsq5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rcases complex_unit_fifth_pairs unitZeta5_spec.1 unitZeta5_spec.2.1 with ⟨h14, h23⟩ | ⟨hbad, _⟩
  · simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
      h0_eq, h1_eq, h2_eq, h3_eq, h4_eq, map_one, map_pow, hφ_gen,
      Units.val_one, Units.val_pow_eq_pow_val, hc_1, hc_5, hc_52, hc_53, hc_54] at h1
    have hgroup :
        (unitZeta5 : ℂ) * ((a5CharRealTable 1 3 : ℝ) : ℂ) +
          ((unitZeta5 : ℂ) ^ 2 * ((a5CharRealTable 1 4 : ℝ) : ℂ) +
            ((unitZeta5 : ℂ) ^ 3 * ((a5CharRealTable 1 4 : ℝ) : ℂ) +
              ((unitZeta5 : ℂ) ^ 4 * ((a5CharRealTable 1 3 : ℝ) : ℂ) + 0))) =
          ((unitZeta5 : ℂ) + (unitZeta5 : ℂ) ^ 4) * ((a5CharRealTable 1 3 : ℝ) : ℂ) +
          ((unitZeta5 : ℂ) ^ 2 + (unitZeta5 : ℂ) ^ 3) * ((a5CharRealTable 1 4 : ℝ) : ℂ) := by ring
    rw [hgroup, h14, h23] at h1
    have h1' : (a5MonomialMult r 1 : ℂ) = 1 := by
      rw [← h1]
      simp [a5CharRealTable]
      ring_nf
      try rw [hsq5]
      try norm_num
    have hr1_z : a5MonomialMult r 1 = 1 := by exact_mod_cast h1'
    have : r = 8 := by fin_cases r <;> simp_all [a5CanonRowSet, a5MonomialMult]
    subst this; exact hr
  · exfalso
    rw [unitZeta5_spec.2.2.1] at hbad
    have hre := congrArg Complex.re hbad; simp at hre
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5); linarith

private lemma a5_realize_row9 :
    ∃ φ : a5CanonSubgroup 4 →* ℂˣ,
      ∀ i : Fin 5, a5InducedMultiplicity (a5CanonSubgroup 4) φ i = (a5MonomialMult 9 i : ℂ) := by
  let u2 : ℂˣ := unitZeta5 ^ 2
  have hsq_pow5 : u2 ^ 5 = 1 := by
    dsimp [u2]; rw [← pow_mul, mul_comm 2 5, pow_mul, unitZeta5_spec.1, one_pow]
  let φ : a5CanonSubgroup 4 →* ℂˣ :=
    modHomToUnits (fun h => idxMod (a5ProperCanonList 4) h.1) idx_c5_hom.1
      (fun x y => idx_c5_hom.2 x.1 ((mem_a5CanonSubgroup_of_lt 4 (by decide) _).mp x.2)
        y.1 ((mem_a5CanonSubgroup_of_lt 4 (by decide) _).mp y.2))
      u2 hsq_pow5
  refine ⟨φ, ?_⟩
  obtain ⟨r, hr_in, _, _, hr⟩ := a5_canon_inducedMultiplicity_eq_monomialRow 4 φ
  let h₀ : a5CanonSubgroup 4 :=
    ⟨a5Gen5, (mem_a5CanonSubgroup_of_lt 4 (by decide) a5Gen5).mpr (.tail _ (.head _))⟩
  have hx1 : idxMod (a5ProperCanonList 4) a5Gen5 % 5 = 1 := by decide
  have hφ_gen : φ h₀ = u2 := by
    dsimp [φ, modHomToUnits, h₀]; rw [hx1, pow_one]
  have hu2_ne1 : (u2 : ℂ) ≠ 1 := unitZeta5_spec.2.2.2.1
  have hne : (φ h₀ : ℂ) ≠ 1 := by
    rw [hφ_gen]; exact hu2_ne1
  have hr0 : a5MonomialMult r 0 = 0 := by
    have hc := (a5InducedMultiplicity_zero_of_nontriv _ φ h₀ hne).symm.trans (hr 0)
    exact_mod_cast hc.symm
  have h1 := hr 1
  rw [eval_canonSubgroup _ (by decide) φ 1] at h1
  rcases canon_classes_table with ⟨hc_1, _, _, _, _, _, hc_5, hc_52, hc_53, hc_54, _⟩
  have h0_eq : ∀ p, (⟨1, p⟩ : a5CanonSubgroup 4) = 1 := fun _ => rfl
  have h1_eq : ∀ p, (⟨a5Gen5, p⟩ : a5CanonSubgroup 4) = h₀ := fun _ => rfl
  have h2_eq : ∀ p, (⟨a5Gen5 ^ 2, p⟩ : a5CanonSubgroup 4) = h₀ ^ 2 := fun _ => rfl
  have h3_eq : ∀ p, (⟨a5Gen5 ^ 3, p⟩ : a5CanonSubgroup 4) = h₀ ^ 3 := fun _ => rfl
  have h4_eq : ∀ p, (⟨a5Gen5 ^ 4, p⟩ : a5CanonSubgroup 4) = h₀ ^ 4 := fun _ => rfl
  have hsq5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rcases complex_unit_fifth_pairs hsq_pow5 hu2_ne1 with ⟨hbad, _⟩ | ⟨h14, h23⟩
  · exfalso
    change ((unitZeta5 ^ 2 : ℂˣ) : ℂ) + ((unitZeta5 ^ 2 : ℂˣ) : ℂ) ^ 4 = _ at hbad
    rw [unitZeta5_spec.2.2.2.2] at hbad
    have hre := congrArg Complex.re hbad; simp at hre
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5); linarith
  · simp only [a5ProperCanonList, List.attach_cons, List.attach_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
      h0_eq, h1_eq, h2_eq, h3_eq, h4_eq, map_one, map_pow, hφ_gen,
      Units.val_one, Units.val_pow_eq_pow_val, hc_1, hc_5, hc_52, hc_53, hc_54] at h1
    have hgroup :
        (u2 : ℂ) * ((a5CharRealTable 1 3 : ℝ) : ℂ) +
          ((u2 : ℂ) ^ 2 * ((a5CharRealTable 1 4 : ℝ) : ℂ) +
            ((u2 : ℂ) ^ 3 * ((a5CharRealTable 1 4 : ℝ) : ℂ) +
              ((u2 : ℂ) ^ 4 * ((a5CharRealTable 1 3 : ℝ) : ℂ) + 0))) =
          ((u2 : ℂ) + (u2 : ℂ) ^ 4) * ((a5CharRealTable 1 3 : ℝ) : ℂ) +
          ((u2 : ℂ) ^ 2 + (u2 : ℂ) ^ 3) * ((a5CharRealTable 1 4 : ℝ) : ℂ) := by ring
    rw [hgroup, h14, h23] at h1
    have h1' : (a5MonomialMult r 1 : ℂ) = 0 := by
      rw [← h1]
      simp [a5CharRealTable]
      ring_nf
      try rw [hsq5]
      try norm_num
    have hr1_z : a5MonomialMult r 1 = 0 := by exact_mod_cast h1'
    have : r = 9 := by fin_cases r <;> simp_all [a5CanonRowSet, a5MonomialMult]
    subst this; exact hr

/-- **Complete realizability theorem**: every one of the 17 rows `m : Fin 17` of `a5MonomialMult`
is realized as `a5InducedMultiplicity H φ` for an explicit subgroup
`H : Subgroup (alternatingGroup (Fin 5))` and linear character `φ : H →* ℂˣ` (with `φ = 1` whenever
`m ∈ a5PermutationIndices`, and `H = Subgroup.zpowers g` whenever `m ∈ a5CyclicMonomialIndices`). -/
theorem a5_monomialRow_realized (m : Fin 17) :
    ∃ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
      (m ∈ a5PermutationIndices → φ = 1) ∧
      (m ∈ a5CyclicMonomialIndices → ∃ g : alternatingGroup (Fin 5), H = Subgroup.zpowers g) ∧
      ∀ i : Fin 5, a5InducedMultiplicity H φ i = (a5MonomialMult m i : ℂ) := by
  have htriv_row : ∀ (t : Fin 9) (r : Fin 17),
      (∀ s ∈ a5CanonRowSet t, s ∈ a5PermutationIndices → s = r) →
      ∀ i : Fin 5, a5InducedMultiplicity (a5CanonSubgroup t) 1 i = (a5MonomialMult r i : ℂ) := by
    intro t r huniq
    obtain ⟨s, hs_in, hperm, _, hs⟩ := a5_canon_inducedMultiplicity_eq_monomialRow t 1
    rw [← huniq s hs_in (hperm rfl)]
    exact hs
  have hnontriv_row : ∀ (t : Fin 9) (φ : a5CanonSubgroup t →* ℂˣ)
      (h₀ : a5CanonSubgroup t) (_hne : (φ h₀ : ℂ) ≠ 1) (r : Fin 17),
      (∀ s ∈ a5CanonRowSet t, a5MonomialMult s 0 = 0 → s = r) →
      ∀ i : Fin 5, a5InducedMultiplicity (a5CanonSubgroup t) φ i = (a5MonomialMult r i : ℂ) := by
    intro t φ h₀ hne r huniq
    obtain ⟨s, hs_in, _, _, hs⟩ := a5_canon_inducedMultiplicity_eq_monomialRow t φ
    have hs0 : a5MonomialMult s 0 = 0 := by
      have hc := (a5InducedMultiplicity_zero_of_nontriv _ φ h₀ hne).symm.trans (hs 0)
      exact_mod_cast hc.symm
    rw [← huniq s hs_in hs0]
    exact hs
  fin_cases m
  · exact ⟨a5CanonSubgroup 0, 1, fun _ => rfl, fun _ => ⟨1, a5CanonSubgroup_eq_zpowers_0⟩,
      htriv_row 0 0 (by decide)⟩
  · exact ⟨a5CanonSubgroup 1, 1, fun _ => rfl, fun _ => ⟨a5Gen2, a5CanonSubgroup_eq_zpowers_1⟩,
      htriv_row 1 1 (by decide)⟩
  · let φ : a5CanonSubgroup 1 →* ℂˣ :=
      modHomToUnits (fun h => idxMod (a5ProperCanonList 1) h.1) idx_c2_hom.1
        (fun x y => idx_c2_hom.2 x.1 ((mem_a5CanonSubgroup_of_lt 1 (by decide) _).mp x.2)
          y.1 ((mem_a5CanonSubgroup_of_lt 1 (by decide) _).mp y.2))
        unitNegOne unitNegOne_spec.1
    let h₀ : a5CanonSubgroup 1 :=
      ⟨a5Gen2, (mem_a5CanonSubgroup_of_lt 1 (by decide) a5Gen2).mpr (.tail _ (.head _))⟩
    have hidx : idxMod (a5ProperCanonList 1) a5Gen2 % 2 = 1 := by decide
    have hne : (φ h₀ : ℂ) ≠ 1 := by
      dsimp [φ, modHomToUnits, h₀]; rw [hidx, pow_one]; exact unitNegOne_spec.2
    exact ⟨a5CanonSubgroup 1, φ, fun h => by simp [a5PermutationIndices] at h,
      fun _ => ⟨a5Gen2, a5CanonSubgroup_eq_zpowers_1⟩, hnontriv_row 1 φ h₀ hne 2 (by decide)⟩
  · exact ⟨a5CanonSubgroup 2, 1, fun _ => rfl, fun _ => ⟨a5Gen3, a5CanonSubgroup_eq_zpowers_2⟩,
      htriv_row 2 3 (by decide)⟩
  · let φ : a5CanonSubgroup 2 →* ℂˣ :=
      modHomToUnits (fun h => idxMod (a5ProperCanonList 2) h.1) idx_c3_hom.1
        (fun x y => idx_c3_hom.2 x.1 ((mem_a5CanonSubgroup_of_lt 2 (by decide) _).mp x.2)
          y.1 ((mem_a5CanonSubgroup_of_lt 2 (by decide) _).mp y.2))
        unitOmega3 unitOmega3_spec.1
    let h₀ : a5CanonSubgroup 2 :=
      ⟨a5Gen3, (mem_a5CanonSubgroup_of_lt 2 (by decide) a5Gen3).mpr (.tail _ (.head _))⟩
    have hidx : idxMod (a5ProperCanonList 2) a5Gen3 % 3 = 1 := by decide
    have hne : (φ h₀ : ℂ) ≠ 1 := by
      dsimp [φ, modHomToUnits, h₀]; rw [hidx, pow_one]; exact unitOmega3_spec.2
    exact ⟨a5CanonSubgroup 2, φ, fun h => by simp [a5PermutationIndices] at h,
      fun _ => ⟨a5Gen3, a5CanonSubgroup_eq_zpowers_2⟩, hnontriv_row 2 φ h₀ hne 4 (by decide)⟩
  · exact ⟨a5CanonSubgroup 3, 1, fun _ => rfl,
      fun h => by simp [a5CyclicMonomialIndices] at h, htriv_row 3 5 (by decide)⟩
  · let φ : a5CanonSubgroup 3 →* ℂˣ :=
      modHomToUnits (fun h => v4CharIdx h.1) idx_v4_hom.1
        (fun x y => idx_v4_hom.2 x.1 ((mem_a5CanonSubgroup_of_lt 3 (by decide) _).mp x.2)
          y.1 ((mem_a5CanonSubgroup_of_lt 3 (by decide) _).mp y.2))
        unitNegOne unitNegOne_spec.1
    let h₀ : a5CanonSubgroup 3 :=
      ⟨a5Gen2, (mem_a5CanonSubgroup_of_lt 3 (by decide) a5Gen2).mpr (.tail _ (.head _))⟩
    have hidx : v4CharIdx a5Gen2 % 2 = 1 := by decide
    have hne : (φ h₀ : ℂ) ≠ 1 := by
      dsimp [φ, modHomToUnits, h₀]; rw [hidx, pow_one]; exact unitNegOne_spec.2
    exact ⟨a5CanonSubgroup 3, φ, fun h => by simp [a5PermutationIndices] at h,
      fun h => by simp [a5CyclicMonomialIndices] at h, hnontriv_row 3 φ h₀ hne 6 (by decide)⟩
  · exact ⟨a5CanonSubgroup 4, 1, fun _ => rfl, fun _ => ⟨a5Gen5, a5CanonSubgroup_eq_zpowers_4⟩,
      htriv_row 4 7 (by decide)⟩
  · obtain ⟨φ, hφ⟩ := a5_realize_row8
    exact ⟨a5CanonSubgroup 4, φ, fun h => by simp [a5PermutationIndices] at h,
      fun _ => ⟨a5Gen5, a5CanonSubgroup_eq_zpowers_4⟩, hφ⟩
  · obtain ⟨φ, hφ⟩ := a5_realize_row9
    exact ⟨a5CanonSubgroup 4, φ, fun h => by simp [a5PermutationIndices] at h,
      fun _ => ⟨a5Gen5, a5CanonSubgroup_eq_zpowers_4⟩, hφ⟩
  · exact ⟨a5CanonSubgroup 5, 1, fun _ => rfl,
      fun h => by simp [a5CyclicMonomialIndices] at h, htriv_row 5 10 (by decide)⟩
  · let φ : a5CanonSubgroup 5 →* ℂˣ :=
      modHomToUnits (fun h => s3SignIdx h.1) idx_s3_hom.1
        (fun x y => idx_s3_hom.2 x.1 ((mem_a5CanonSubgroup_of_lt 5 (by decide) _).mp x.2)
          y.1 ((mem_a5CanonSubgroup_of_lt 5 (by decide) _).mp y.2))
        unitNegOne unitNegOne_spec.1
    let h₀ : a5CanonSubgroup 5 :=
      ⟨a5ReflS3, (mem_a5CanonSubgroup_of_lt 5 (by decide) a5ReflS3).mpr (.tail _ (.tail _ (.tail _ (.head _))))⟩
    have hidx : s3SignIdx a5ReflS3 % 2 = 1 := by decide
    have hne : (φ h₀ : ℂ) ≠ 1 := by
      dsimp [φ, modHomToUnits, h₀]; rw [hidx, pow_one]; exact unitNegOne_spec.2
    exact ⟨a5CanonSubgroup 5, φ, fun h => by simp [a5PermutationIndices] at h,
      fun h => by simp [a5CyclicMonomialIndices] at h, hnontriv_row 5 φ h₀ hne 11 (by decide)⟩
  · exact ⟨a5CanonSubgroup 6, 1, fun _ => rfl,
      fun h => by simp [a5CyclicMonomialIndices] at h, htriv_row 6 12 (by decide)⟩
  · let φ : a5CanonSubgroup 6 →* ℂˣ :=
      modHomToUnits (fun h => d10SignIdx h.1) idx_d10_hom.1
        (fun x y => idx_d10_hom.2 x.1 ((mem_a5CanonSubgroup_of_lt 6 (by decide) _).mp x.2)
          y.1 ((mem_a5CanonSubgroup_of_lt 6 (by decide) _).mp y.2))
        unitNegOne unitNegOne_spec.1
    let h₀ : a5CanonSubgroup 6 :=
      ⟨a5ReflD10, (mem_a5CanonSubgroup_of_lt 6 (by decide) a5ReflD10).mpr (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    have hidx : d10SignIdx a5ReflD10 % 2 = 1 := by decide
    have hne : (φ h₀ : ℂ) ≠ 1 := by
      dsimp [φ, modHomToUnits, h₀]; rw [hidx, pow_one]; exact unitNegOne_spec.2
    exact ⟨a5CanonSubgroup 6, φ, fun h => by simp [a5PermutationIndices] at h,
      fun h => by simp [a5CyclicMonomialIndices] at h, hnontriv_row 6 φ h₀ hne 13 (by decide)⟩
  · exact ⟨a5CanonSubgroup 7, 1, fun _ => rfl,
      fun h => by simp [a5CyclicMonomialIndices] at h, htriv_row 7 14 (by decide)⟩
  · let φ : a5CanonSubgroup 7 →* ℂˣ :=
      modHomToUnits (fun h => a4CosetIdx h.1) idx_a4_hom.1
        (fun x y => idx_a4_hom.2 x.1 ((mem_a5CanonSubgroup_of_lt 7 (by decide) _).mp x.2)
          y.1 ((mem_a5CanonSubgroup_of_lt 7 (by decide) _).mp y.2))
        unitOmega3 unitOmega3_spec.1
    let h₀ : a5CanonSubgroup 7 :=
      ⟨a5Gen3, (mem_a5CanonSubgroup_of_lt 7 (by decide) a5Gen3).mpr (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
    have hidx : a4CosetIdx a5Gen3 % 3 = 1 := by decide
    have hne : (φ h₀ : ℂ) ≠ 1 := by
      dsimp [φ, modHomToUnits, h₀]; rw [hidx, pow_one]; exact unitOmega3_spec.2
    exact ⟨a5CanonSubgroup 7, φ, fun h => by simp [a5PermutationIndices] at h,
      fun h => by simp [a5CyclicMonomialIndices] at h, hnontriv_row 7 φ h₀ hne 15 (by decide)⟩
  · exact ⟨a5CanonSubgroup 8, 1, fun _ => rfl,
      fun h => by simp [a5CyclicMonomialIndices] at h, htriv_row 8 16 (by decide)⟩

/-- **Full group-theoretic characterization of `IsA5MonomialNonneg`**:
`IsA5MonomialNonneg n` holds if and only if for **every** subgroup
`H : Subgroup (alternatingGroup (Fin 5))` and **every** linear character `φ : H →* ℂˣ`,
`0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n i : ℂ)).re`. -/
theorem isA5MonomialNonneg_iff_forall_subgroup_linearChar (n : Fin 5 → ℤ) :
    IsA5MonomialNonneg n ↔
      ∀ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
        0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n i : ℂ)).re := by
  constructor
  · intro hmon H φ
    obtain ⟨m, hm⟩ := a5_inducedMultiplicity_eq_monomialRow H φ
    simp_rw [hm]
    have hcast :
        (∑ i : Fin 5, (a5MonomialMult m i : ℂ) * (n i : ℂ)) =
          ((∑ i : Fin 5, a5MonomialMult m i * n i : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.intCast_re]
    exact_mod_cast hmon m
  · intro hall m
    obtain ⟨H, φ, _, _, hm⟩ := a5_monomialRow_realized m
    have hre := hall H φ
    simp_rw [hm] at hre
    have hcast :
        (∑ i : Fin 5, (a5MonomialMult m i : ℂ) * (n i : ℂ)) =
          ((∑ i : Fin 5, a5MonomialMult m i * n i : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.intCast_re] at hre
    exact_mod_cast hre

/-- **Full group-theoretic characterization of `IsA5PermutationNonneg`**:
`IsA5PermutationNonneg n` holds if and only if `0 ≤ (∑ i, a5InducedMultiplicity H 1 i * n i).re`
for **every** subgroup `H : Subgroup (alternatingGroup (Fin 5))`. -/
theorem isA5PermutationNonneg_iff_forall_subgroup (n : Fin 5 → ℤ) :
    IsA5PermutationNonneg n ↔
      ∀ H : Subgroup (alternatingGroup (Fin 5)),
        0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H 1 i * (n i : ℂ)).re := by
  constructor
  · intro hperm H
    obtain ⟨m, hm_in, hm⟩ := a5_trivialChar_inducedMultiplicity_eq_permutationRow H
    simp_rw [hm]
    have hcast :
        (∑ i : Fin 5, (a5MonomialMult m i : ℂ) * (n i : ℂ)) =
          ((∑ i : Fin 5, a5MonomialMult m i * n i : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.intCast_re]
    exact_mod_cast hperm m hm_in
  · intro hall m hm_in
    obtain ⟨H, φ, htriv, _, hm⟩ := a5_monomialRow_realized m
    have hφ1 : φ = 1 := htriv hm_in
    subst hφ1
    have hre := hall H
    simp_rw [hm] at hre
    have hcast :
        (∑ i : Fin 5, (a5MonomialMult m i : ℂ) * (n i : ℂ)) =
          ((∑ i : Fin 5, a5MonomialMult m i * n i : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.intCast_re] at hre
    exact_mod_cast hre

/-- **Full group-theoretic characterization of `IsA5CyclicTableNonneg`**:
`IsA5CyclicTableNonneg n` holds if and only if
`0 ≤ (∑ i, a5InducedMultiplicity (Subgroup.zpowers g) φ i * n i).re` for **every** element
`g : alternatingGroup (Fin 5)` and **every** linear character `φ : Subgroup.zpowers g →* ℂˣ`. -/
theorem isA5CyclicTableNonneg_iff_forall_cyclic_linearChar (n : Fin 5 → ℤ) :
    IsA5CyclicTableNonneg n ↔
      ∀ (g : alternatingGroup (Fin 5)) (φ : Subgroup.zpowers g →* ℂˣ),
        0 ≤ (∑ i : Fin 5, a5InducedMultiplicity (Subgroup.zpowers g) φ i * (n i : ℂ)).re := by
  constructor
  · intro hcyc g φ
    obtain ⟨m, hm_in, hm⟩ := a5_cyclicSubgroup_inducedMultiplicity_eq_cyclicRow g φ
    simp_rw [hm]
    have hcast :
        (∑ i : Fin 5, (a5MonomialMult m i : ℂ) * (n i : ℂ)) =
          ((∑ i : Fin 5, a5MonomialMult m i * n i : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.intCast_re]
    exact_mod_cast hcyc m hm_in
  · intro hall m hm_in
    obtain ⟨H, φ, _, hcyc_ex, hm⟩ := a5_monomialRow_realized m
    obtain ⟨g, rfl⟩ := hcyc_ex hm_in
    have hre := hall g φ
    simp_rw [hm] at hre
    have hcast :
        (∑ i : Fin 5, (a5MonomialMult m i : ℂ) * (n i : ℂ)) =
          ((∑ i : Fin 5, a5MonomialMult m i * n i : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.intCast_re] at hre
    exact_mod_cast hre

/-- **Subgroup-quantified Stage 2 pole exclusion (`ord ζ_L ≤ 2`)**: if `n : Fin 5 → ℤ` has
non-negative pairing with `a5InducedMultiplicity H φ` for every subgroup `H ≤ A₅` and every
`φ : H →* ℂˣ`, and `heilbronnZetaOrder a5CharacterSystem n ≤ 2`, then `0 ≤ n i` for all `i`. -/
theorem a5_all_subgroups_monomial_eliminates_poles_le_two (n : Fin 5 → ℤ)
    (hmon : ∀ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
      0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n i : ℂ)).re)
    (hzeta : heilbronnZetaOrder a5CharacterSystem n ≤ 2) :
    ∀ i : Fin 5, 0 ≤ n i :=
  a5_monomial_hecke_eliminates_poles_le_two n
    ((isA5MonomialNonneg_iff_forall_subgroup_linearChar n).mpr hmon) hzeta

/-- **Subgroup-quantified Stage 3b pole exclusion (`ord ζ_L ≤ 3`)**: combining non-negativity across
all subgroups `H ≤ A₅` and linear characters `φ : H →* ℂˣ` with `ℚ`-rational Galois-orbit
non-negativity excludes all poles up to `heilbronnZetaOrder a5CharacterSystem n ≤ 3`. -/
theorem a5_all_subgroups_monomial_and_orbit_eliminates_poles_le_three (n : Fin 5 → ℤ)
    (hmon : ∀ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
      0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n i : ℂ)).re)
    (hrat : IsA5RationalOrbitNonneg n)
    (hzeta : heilbronnZetaOrder a5CharacterSystem n ≤ 3) :
    ∀ i : Fin 5, 0 ≤ n i :=
  a5_monomial_and_rational_orbit_eliminates_poles_le_three n
    ((isA5MonomialNonneg_iff_forall_subgroup_linearChar n).mpr hmon) hrat hzeta

/-- **Subgroup-quantified Stage 3b Galois-conjugate dipole barrier (`ord ζ_L = 4`)**:
`n_blind = ![0, -1, 1, 1, 0]` (`Θ_blind = -χ_{3a} + χ_{3b} + χ₄`) satisfies
`0 ≤ (∑ i, a5InducedMultiplicity H φ i * n_blind i).re` for **every** subgroup
`H : Subgroup (alternatingGroup (Fin 5))` and **every** linear character `φ : H →* ℂˣ`, as well as
`IsA5RationalOrbitNonneg n_blind`, while carrying `n_blind 1 = -1 < 0`. -/
theorem a5_all_subgroups_galois_dipole_barrier_at_zetaOrder_four :
    let n_blind : Fin 5 → ℤ := ![0, -1, 1, 1, 0]
    heilbronnZetaOrder a5CharacterSystem n_blind = 4 ∧
      (∀ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
        0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n_blind i : ℂ)).re) ∧
      IsA5RationalOrbitNonneg n_blind ∧
      n_blind 1 = -1 := by
  have h := a5_galois_dipole_barrier_at_zetaOrder_four
  exact ⟨h.1,
    (isA5MonomialNonneg_iff_forall_subgroup_linearChar ![0, -1, 1, 1, 0]).mp h.2.1,
    h.2.2.2.1,
    h.2.2.2.2⟩

end ExplicitRealizabilityAndEquivalences

end TruthMines.ArtinDedekindGramBarriers
