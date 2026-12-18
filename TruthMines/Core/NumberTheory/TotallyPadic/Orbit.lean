module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Budget

/-!
# Relative Galois orbits and the maximal totally p-adic field

We work inside `A := AlgebraicClosure ℚ`. For any subfield `F : Subfield A`,
`degreeOver F x` and `orbit F x` record the relative minimal-polynomial degree
and conjugate set of `x`, with height invariance, linear factorization,
automorphism transitivity, and power-collision bounds. Specializing to the
maximal totally `p`-adic subfield `totallyPadic p` yields `relativeDegree`,
`conjugates`, and their properties as one-line corollaries.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.TotallyPadic

open Core.NumberTheory.Arith Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

abbrev A := AlgebraicClosure ℚ

abbrev Aut := A ≃ₐ[ℚ] A

def Fixes (F : Subfield A) (σ : Aut) : Prop := ∀ a ∈ F, σ a = a

/-- Relative degree over an arbitrary subfield of `A`. -/
def degreeOver (F : Subfield A) (x : A) : ℕ :=
  (minpoly F x).natDegree

lemma integral_over (F : Subfield A) (x : A) : IsIntegral F x :=
  (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top

lemma degreeOver_pos (F : Subfield A) (x : A) : 0 < degreeOver F x :=
  minpoly.natDegree_pos (integral_over F x)

/-- Galois conjugates of `x` over `F` inside `A`. -/
def orbit (F : Subfield A) (x : A) : Finset A :=
  ((minpoly F x).aroots A).toFinset

variable {F : Subfield A} {x y : A}

theorem mem_orbit : y ∈ orbit F x ↔ IsConjRoot F x y :=
  Multiset.mem_toFinset.trans (isConjRoot_iff_mem_minpoly_aroots (integral_over F x)).symm

private lemma abs_conj (h : y ∈ orbit F x) : IsConjRoot ℚ x y :=
  (mem_orbit.mp h).of_isScalarTower (Algebra.IsIntegral.isIntegral x)

lemma orbit_height (h : y ∈ orbit F x) : height y = height x := by
  obtain ⟨σ, rfl⟩ := (abs_conj h).exists_algEquiv
  exact (height_map σ y).symm

private lemma roots_nodup (F : Subfield A) (x : A) :
    ((minpoly F x).aroots A).Nodup :=
  nodup_roots ((minpoly.irreducible (integral_over F x)).separable.map)

theorem card_orbit (F : Subfield A) (x : A) :
    #(orbit F x) = degreeOver F x := by
  rw [orbit, Multiset.toFinset_card_of_nodup (roots_nodup F x), aroots_def,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rfl

theorem split_orbit (F : Subfield A) (x : A) :
    (minpoly F x).map (algebraMap F A) =
      ∏ y ∈ orbit F x, (X - C y) := by
  have he := (IsAlgClosed.splits _).eq_prod_roots_of_monic
    ((minpoly.monic (integral_over F x)).map (algebraMap F A))
  convert he using 1
  change (Multiset.map _ (orbit F x).val).prod = _
  rw [orbit, Multiset.toFinset_val, (roots_nodup F x).dedup]

lemma orbit_aut (hy : y ∈ orbit F x) : ∃ σ : A ≃ₐ[F] A, σ x = y := by
  have := IsGalois.tower_top_of_isGalois ℚ F A
  exact (mem_orbit.mp hy).symm.exists_algEquiv

lemma orbit_of_fixes {σ : Aut} (h : Fixes F σ) (x : A) : σ x ∈ orbit F x := by
  let τ : A ≃ₐ[F] A := { σ.toRingEquiv with commutes' := fun a ↦ h a a.property }
  exact mem_orbit.mpr (isConjRoot_of_algEquiv x τ)

lemma get_aut (hy : y ∈ orbit F x) : ∃ σ : Aut, Fixes F σ ∧ σ x = y := by
  obtain ⟨σ, rfl⟩ := orbit_aut hy
  exact ⟨σ.restrictScalars ℚ, fun a ha ↦ σ.commutes ⟨a, ha⟩, rfl⟩

/-- Nonzero and not a root of unity. -/
def Nontorsion (x : A) : Prop := x ≠ 0 ∧ ∀ j : ℕ, 0 < j → x ^ j ≠ 1

lemma power_nt (hx : Nontorsion x) {a : ℕ} (ha : 0 < a) : Nontorsion (x ^ a) :=
  ⟨pow_ne_zero _ hx.1, fun j hj he ↦ hx.2 _ (Nat.mul_pos ha hj) (by rwa [pow_mul])⟩

private lemma injective_powers (h : Nontorsion x) :
    Function.Injective (fun n : ℕ ↦ x ^ n) := by
  intro i j he
  change x ^ i = x ^ j at he
  wlog hij : i ≤ j generalizing i j
  · exact (this he.symm (le_of_not_ge hij)).symm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hij
  by_cases ha : a = 0
  · simp [ha]
  rw [pow_add] at he
  exact (h.2 a (Nat.pos_of_ne_zero ha) (mul_left_cancel₀ (pow_ne_zero i h.1)
    (he.symm.trans (mul_one _).symm))).elim

lemma orbit_collision (F : Subfield A) (a : ℕ) {n : ℕ} (hd : degreeOver F x = n)
    (h : x ^ a ∈ orbit F x) :
    ∃ i j : Fin (n + 1), i ≠ j ∧ x ^ (a ^ i.val) = x ^ (a ^ j.val) := by
  have := IsGalois.tower_top_of_isGalois ℚ F A
  obtain ⟨σ, hσ⟩ := (mem_orbit.mp h).symm.exists_algEquiv
  have hin (i : ℕ) : x ^ (a ^ i) ∈ orbit F x := by
    rw [mem_orbit]
    induction i with
    | zero => simp [isConjRoot_def]
    | succ i ih =>
      rw [pow_succ', pow_mul, ← hσ, ← map_pow]
      exact ih.trans (isConjRoot_of_algEquiv _ σ)
  have hc : #(orbit F x) < #(univ : Finset (Fin (n + 1))) := by
    rw [card_orbit, hd, card_univ, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i, _, j, _, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i : Fin (n + 1) ↦ x ^ (a ^ i.val)) hc (fun i _ ↦ hin i.val)
  exact ⟨i, j, hne, he⟩

private lemma orbit_power_notMem_of_one_lt (F : Subfield A) (h : Nontorsion x) {a : ℕ} (ha : 1 < a) :
    x ^ a ∉ orbit F x := by
  intro hc
  obtain ⟨i, j, hij, he⟩ := orbit_collision F a rfl hc
  exact hij (Fin.ext ((pow_right_strictMono₀ ha).injective (injective_powers h he)))

/-- The maximal totally `p`-adic subfield in the chosen algebraic closure. -/
def totallyPadic (p : Nat.Primes) : Subfield A :=
  ⨅ σ : A →+* PadicAlgCl p.val,
    (algebraMap ℚ_[p.val] (PadicAlgCl p.val)).fieldRange.comap σ

theorem mem_totallyPadic {p : Nat.Primes} {x : A} :
    x ∈ totallyPadic p ↔ ∀ σ : A →+* PadicAlgCl p.val,
      ∃ u : ℚ_[p.val], algebraMap ℚ_[p.val] (PadicAlgCl p.val) u = σ x := by
  rw [totallyPadic, Subfield.mem_iInf]
  rfl

/-- Degree over the entire totally `p`-adic field. -/
def relativeDegree (p : Nat.Primes) (x : A) : ℕ :=
  degreeOver (totallyPadic p) x

lemma relativeDegree_pos (p : Nat.Primes) (x : A) : 0 < relativeDegree p x :=
  degreeOver_pos (totallyPadic p) x

/-- Conjugates of `x` over the totally `p`-adic field. -/
def conjugates (p : Nat.Primes) (x : A) : Finset A :=
  orbit (totallyPadic p) x

variable {p : Nat.Primes}

theorem mem_conjugates : y ∈ conjugates p x ↔ IsConjRoot (totallyPadic p) x y :=
  mem_orbit

lemma height_conjugate (h : y ∈ conjugates p x) : height y = height x :=
  orbit_height h

theorem card_conjugates (p : Nat.Primes) (x : A) :
    #(conjugates p x) = relativeDegree p x :=
  card_orbit (totallyPadic p) x

theorem factorization (p : Nat.Primes) (x : A) :
    (minpoly (totallyPadic p) x).map (algebraMap (totallyPadic p) A) =
      ∏ y ∈ conjugates p x, (X - C y) :=
  split_orbit (totallyPadic p) x

lemma power_notMem_of_one_lt (p : Nat.Primes) (h : Nontorsion x) {a : ℕ} (ha : 1 < a) :
    x ^ a ∉ conjugates p x :=
  orbit_power_notMem_of_one_lt (totallyPadic p) h ha

lemma power_notMem (p : Nat.Primes) (h : Nontorsion x) : x ^ p.val ∉ conjugates p x :=
  power_notMem_of_one_lt p h p.property.one_lt

end TruthMines.Core.NumberTheory.TotallyPadic
