module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Budget

/-!
# The field of totally p-adic algebraic numbers

We work in one algebraic closure of the rationals. A number is totally
p-adic if every embedding into an algebraic closure of the p-adics carries
it into the base p-adic field. Height is the absolute logarithmic Weil height.
-/

@[expose] public noncomputable section

namespace TruthMines.TotallyPadic

open Core.NumberTheory.Arith Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

abbrev A := AlgebraicClosure ℚ

/-- The maximal totally p-adic field in the chosen algebraic closure. -/
def totallyPadic (p : Nat.Primes) : Subfield A :=
  ⨅ σ : A →+* PadicAlgCl p.val,
    (algebraMap ℚ_[p.val] (PadicAlgCl p.val)).fieldRange.comap σ

theorem mem_totallyPadic {p : Nat.Primes} {x : A} :
    x ∈ totallyPadic p ↔ ∀ σ : A →+* PadicAlgCl p.val,
      ∃ u : ℚ_[p.val], algebraMap ℚ_[p.val] (PadicAlgCl p.val) u = σ x := by
  rw [totallyPadic, Subfield.mem_iInf]
  rfl

/-- Degree over the entire totally p-adic field. -/
def relativeDegree (p : Nat.Primes) (x : A) :=
  (minpoly (totallyPadic p) x).natDegree

lemma integral_rel (p : Nat.Primes) (x : A) : IsIntegral (totallyPadic p) x :=
  (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top

lemma relativeDegree_pos (p : Nat.Primes) (x : A) : 0 < relativeDegree p x :=
  minpoly.natDegree_pos (integral_rel p x)

def conjugates (p : Nat.Primes) (x : A) := ((minpoly (totallyPadic p) x).aroots A).toFinset

variable {p : Nat.Primes} {x y : A}

theorem mem_conjugates : y ∈ conjugates p x ↔ IsConjRoot (totallyPadic p) x y :=
  Multiset.mem_toFinset.trans (isConjRoot_iff_mem_minpoly_aroots (integral_rel p x)).symm

lemma absolute_conjugate (h : y ∈ conjugates p x) : IsConjRoot ℚ x y :=
  (mem_conjugates.mp h).of_isScalarTower (Algebra.IsIntegral.isIntegral x)

lemma height_conjugate (h : y ∈ conjugates p x) : height y = height x := by
  obtain ⟨σ,rfl⟩ := (absolute_conjugate h).exists_algEquiv
  exact (height_map σ y).symm

private lemma roots_nodup (p : Nat.Primes) (x : A) :
    ((minpoly (totallyPadic p) x).aroots A).Nodup :=
  nodup_roots ((minpoly.irreducible (integral_rel p x)).separable.map)

theorem card_conjugates (p : Nat.Primes) (x : A) :
    #(conjugates p x) = relativeDegree p x := by
  rw [conjugates, Multiset.toFinset_card_of_nodup (roots_nodup p x), aroots_def,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rfl

theorem factorization (p : Nat.Primes) (x : A) :
    (minpoly (totallyPadic p) x).map (algebraMap (totallyPadic p) A) =
      ∏ y ∈ conjugates p x, (X - C y) := by
  have he := (IsAlgClosed.splits _).eq_prod_roots_of_monic
    ((minpoly.monic (integral_rel p x)).map (algebraMap (totallyPadic p) A))
  convert he using 1
  change (Multiset.map _ (conjugates p x).val).prod = _
  rw [conjugates, Multiset.toFinset_val, (roots_nodup p x).dedup]

/-- Nonzero and not a root of unity. -/
def Nontorsion (x : A) : Prop := x ≠ 0 ∧ ∀ j : ℕ, 0 < j → x^j ≠ 1

private lemma injective_powers (h : Nontorsion x) :
    Function.Injective (fun n : ℕ ↦ x^n) := by
  intro i j he
  change x^i = x^j at he
  wlog hij : i ≤ j generalizing i j
  · exact (this he.symm (le_of_not_ge hij)).symm
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hij
  by_cases ha : a = 0
  · simp [ha]
  rw [pow_add] at he
  exact (h.2 a (Nat.pos_of_ne_zero ha) (mul_left_cancel₀ (pow_ne_zero i h.1)
    (he.symm.trans (mul_one _).symm))).elim

private lemma collision (a : ℕ) {n : ℕ} (hd : relativeDegree p x = n) (h : x^a ∈ conjugates p x) :
    ∃ i j : Fin (n+1), i ≠ j ∧ x^(a^i.val) = x^(a^j.val) := by
  have := IsGalois.tower_top_of_isGalois ℚ (totallyPadic p) A
  obtain ⟨σ,hσ⟩ := (mem_conjugates.mp h).symm.exists_algEquiv
  have hin (i : ℕ) : x^(a^i) ∈ conjugates p x := by
    rw [mem_conjugates]
    induction i with
    | zero => simp [isConjRoot_def]
    | succ i ih =>
      rw [pow_succ', pow_mul, ← hσ, ← map_pow]
      exact ih.trans (isConjRoot_of_algEquiv _ σ)
  have hc : #(conjugates p x) < #(univ : Finset (Fin (n+1))) := by
    rw [card_conjugates, hd, card_univ, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i,_,j,_,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i : Fin (n+1) ↦ x^(a^i.val)) hc (fun i _ ↦ hin i.val)
  exact ⟨i,j,hne,he⟩

lemma power_notMem_of_one_lt (p : Nat.Primes) (h : Nontorsion x) {a : ℕ} (ha : 1 < a) :
    x^a ∉ conjugates p x := by
  intro hc
  obtain ⟨i,j,hij,he⟩ := collision a rfl hc
  exact hij (Fin.ext ((pow_right_strictMono₀ ha).injective (injective_powers h he)))

lemma power_notMem (p : Nat.Primes) (h : Nontorsion x) : x^p.val ∉ conjugates p x :=
  power_notMem_of_one_lt p h p.property.one_lt

/-- At fixed relative degree, only finitely many points can lose the
Frobenius estimate through a zero of the auxiliary product. -/
theorem finite_collisions (p : Nat.Primes) (n : ℕ) :
    {x : A | relativeDegree p x = n ∧ x^p.val ∈ conjugates p x}.Finite := by
  let S := fun i j : Fin (n+1) ↦
    {x : A | i ≠ j ∧ x^(p.val^i.val) = x^(p.val^j.val)}
  have hs (i j : Fin (n+1)) : (S i j).Finite := by
    by_cases hij : i = j
    · simp [S, hij]
    have hn : (X^(p.val^i.val) - X^(p.val^j.val) : A[X]) ≠ 0 := by
      intro h
      have hh := congrArg natDegree (sub_eq_zero.mp h)
      rw [natDegree_X_pow, natDegree_X_pow] at hh
      exact hij (Fin.ext ((pow_right_strictMono₀ p.property.one_lt).injective hh))
    apply (finite_setOfPred_isRoot hn).subset
    rintro z ⟨_,hz⟩
    simp [IsRoot,hz]
  refine (Set.finite_iUnion fun i ↦ Set.finite_iUnion (hs i)).subset ?_
  rintro z ⟨hd,h⟩
  obtain ⟨i,j,hij,he⟩ := collision p.val hd h
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hij,he⟩⟩


end TruthMines.TotallyPadic
