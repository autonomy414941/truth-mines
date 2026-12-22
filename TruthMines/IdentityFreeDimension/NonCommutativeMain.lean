import TruthMines.IdentityFreeDimension.NonCommutative
import TruthMines.IdentityFreeDimension.Main

/-!
# The dimension of a non-commutative non-associative algebra without low-degree identities

Mukhopadhyay, Ramya and Shastri (*Efficient Polynomial Identity Testing Over Nonassociative
Algebras*, APPROX/RANDOM 2025, arXiv:2509.11349) also construct a unital non-associative,
non-commutative algebra of dimension `d (d + 1) ^ 2 + 1` without identities of degree `≤ d` in
the free non-associative algebra (no commutativity; Section 3.1, Lemma 10), and ask for the
smallest possible dimension of a *unital* algebra in this setting as well (Section 5,
Question 2, last sentence).

Write `d = k + 2`.  The statements proved here are:

* `noncommutative_dimension_of_infinite`: over every infinite field `K` (characteristic two
  included), the unital hull of `T (d - 1) K`, of dimension `3 d - 2`, satisfies no non-zero
  polynomial identity whose monomials have degree `≤ d`, and neither does the algebra
  `T (d - 1) K` itself, of dimension `3 (d - 1)`, which has no identity element; while every
  algebra of dimension `≤ d - 1` satisfies a non-zero multilinear identity of degree `d`.
* `exists_multilinear_identity_of_unital_nc`: a unital algebra of even dimension `d` satisfies a
  non-zero multilinear identity of degree `d`.
* `noncommutative_dimension`: the statements of the first item for multilinear identities over
  an arbitrary field.

So the answer to the question of the source, the smallest dimension of a unital algebra without
identities of degree `≤ d`, lies between `d` (`d + 1` if `d` is even) and `3 d - 2`.  If no
identity element is required, the smallest dimension lies between `d` and `3 (d - 1)`.  In both
forms it grows linearly in `d`.

The lower bound is the alternating left-normed product
`altLeftNormed K k = ∑ σ, sign σ • ((⋯((x_{σ 0} * x_{σ 1}) * x_{σ 2}) ⋯) * x_{σ k})` of degree
`k + 1`, an alternating multilinear function of `k + 1` vectors, which therefore vanishes on
every algebra of dimension at most `k`.  Its monomials are pairwise distinct planar trees, so it
is a non-zero element of the free non-associative algebra.

Unlike in the commutative case the lower bound `d` is not sharp for large `d`: an algebra `A` of
dimension `m` without multilinear identities of degree `d` embeds the `d ! * C_{d - 1}`
multilinear monomials (`C` the Catalan numbers) linearly independently into the space of
multilinear maps `A ^ d → A`, of dimension `m ^ (d + 1)`, which forces `m` to be at least about
`4 d / e` and exceeds `d` from `d = 18` on.  This counting remark is not formalised here.
-/

namespace TruthMines.IdentityFreeDimension

universe u v w x

/-! ### The left-normed product of all arguments -/

section multilinear

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The left-normed product `v ↦ ((⋯((v 0 * v 1) * v 2) ⋯) * v n)` as a multilinear map in all
of its `n + 1` arguments. -/
noncomputable def lnMultilinear : ∀ n : ℕ, MultilinearMap K (fun _ : Fin (n + 1) => A) A
  | 0 => MultilinearMap.ofSubsingleton K A A (0 : Fin 1) LinearMap.id
  | n + 1 =>
    MultilinearMap.uncurryRight (M := fun _ : Fin (n + 2) => A)
      ((LinearMap.mul K A).compMultilinearMap (lnMultilinear n))

theorem lnMultilinear_apply :
    ∀ (n : ℕ) (v : Fin (n + 1) → A), lnMultilinear K n v = lprod (v 0) n (fun i => v i.succ)
  | 0, _ => rfl
  | n + 1, v => by
    have h : lnMultilinear K (n + 1) v
        = lnMultilinear K n (fun i => v i.castSucc) * v (Fin.last (n + 1)) := rfl
    rw [h, lnMultilinear_apply n, lprod_succ]
    rfl

end multilinear

/-! ### The alternating left-normed product -/

/-- The left-normed monomial `((⋯((x_{σ 0} * x_{σ 1}) * x_{σ 2}) ⋯) * x_{σ k})`. -/
def lnTree {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) : FreeMagma (Fin (k + 1)) :=
  lprod (FreeMagma.of (σ 0)) k (fun i => FreeMagma.of (σ i.succ))

/-- The alternating left-normed product
`∑ σ, sign σ • ((⋯((x_{σ 0} * x_{σ 1}) * x_{σ 2}) ⋯) * x_{σ k})`. -/
noncomputable def altLeftNormed (R : Type*) [Ring R] (k : ℕ) :
    FreeNonUnitalNonAssocAlgebra R (Fin (k + 1)) :=
  ∑ σ : Equiv.Perm (Fin (k + 1)),
    ((Equiv.Perm.sign σ : ℤ) : R) • MonoidAlgebra.single (lnTree σ) (1 : R)

/-- Every left-normed monomial is multilinear. -/
theorem leaves_lnTree {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    leaves (lnTree σ) = (Finset.univ : Finset (Fin (k + 1))).val := by
  have h1 : (Finset.univ : Finset (Fin (k + 1))).val
      = (0 : Fin (k + 1)) ::ₘ (Finset.univ : Finset (Fin k)).val.map Fin.succ :=
    congrArg Finset.val (Fin.univ_succ k)
  rw [lnTree, leaves_lprod_of, ← Multiset.map_univ_val_equiv σ, h1, Multiset.map_cons,
    Multiset.map_map]
  rfl

/-- Left-normed monomials in variables determine their variables. -/
theorem lprod_of_injective {X : Type*} : ∀ (n : ℕ) (a a' : X) (v v' : Fin n → X),
    lprod (FreeMagma.of a) n (fun i => FreeMagma.of (v i))
      = lprod (FreeMagma.of a') n (fun i => FreeMagma.of (v' i)) → a = a' ∧ v = v'
  | 0, a, a', v, v', h => by
    have h' : FreeMagma.of a = FreeMagma.of a' := h
    injection h' with h''
    exact ⟨h'', funext fun i => i.elim0⟩
  | n + 1, a, a', v, v', h => by
    have h' : FreeMagma.mul (lprod (FreeMagma.of a) n (fun i => FreeMagma.of (v i.castSucc)))
          (FreeMagma.of (v (Fin.last n)))
        = FreeMagma.mul (lprod (FreeMagma.of a') n (fun i => FreeMagma.of (v' i.castSucc)))
          (FreeMagma.of (v' (Fin.last n))) := h
    injection h' with h1 h2
    injection h2 with h3
    obtain ⟨ha, hv⟩ := lprod_of_injective n a a' (fun i => v i.castSucc)
      (fun i => v' i.castSucc) h1
    refine ⟨ha, funext fun i => ?_⟩
    refine Fin.lastCases h3 (fun j => ?_) i
    exact congrFun hv j

theorem lnTree_injective {k : ℕ} : Function.Injective (lnTree (k := k)) := by
  intro σ σ' h
  obtain ⟨h0, hs⟩ := lprod_of_injective k (σ 0) (σ' 0) (fun i => σ i.succ)
    (fun i => σ' i.succ) h
  refine Equiv.ext fun i => ?_
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun hs j

/-- The alternating left-normed product is multilinear. -/
theorem isMultilinear_altLeftNormed (R : Type*) [CommRing R] (k : ℕ) :
    IsMultilinear (altLeftNormed R k) := by
  intro t ht
  by_contra hne
  have hσ : ∀ σ : Equiv.Perm (Fin (k + 1)), lnTree σ ≠ t := fun σ h =>
    hne (h ▸ leaves_lnTree σ)
  rw [Finsupp.mem_support_iff] at ht
  apply ht
  simp [altLeftNormed, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, hσ]

/-- The alternating left-normed product is a non-zero element of the free non-associative
algebra: the coefficient of the monomial of the identity permutation is `1`. -/
theorem altLeftNormed_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    altLeftNormed R k ≠ 0 := by
  classical
  intro h
  have h1 : (altLeftNormed R k).coeff (lnTree (1 : Equiv.Perm (Fin (k + 1)))) = 1 := by
    have hσ : ∀ σ : Equiv.Perm (Fin (k + 1)), σ ≠ 1 → lnTree σ ≠ lnTree 1 := fun σ hne h' =>
      hne (lnTree_injective h')
    rw [altLeftNormed, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (1 : Equiv.Perm (Fin (k + 1)))]
    · simp [MonoidAlgebra.coeff_single]
    · intro σ _ hne
      simp [MonoidAlgebra.coeff_single, hσ σ hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h] at h1
  exact zero_ne_one h1

/-- The value of the alternating left-normed product at `x`. -/
theorem lift_altLeftNormed (R : Type*) [Ring R] {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (k : ℕ) (x : Fin (k + 1) → A) :
    FreeNonUnitalNonAssocAlgebra.lift R x (altLeftNormed R k)
      = ∑ σ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign σ : ℤ) : R) • lprod (x (σ 0)) k (fun i => x (σ i.succ)) := by
  rw [altLeftNormed, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, lift_single_one, lnTree, map_lprod]
  simp only [FreeMagma.lift_of]

/-- **The alternating left-normed product is an identity of every algebra of dimension at most
`k`.**  No commutativity or associativity is assumed. -/
theorem altLeftNormed_eq_zero (K : Type*) [Field K] (k : ℕ) (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : Module.finrank K A ≤ k) (x : Fin (k + 1) → A) :
    FreeNonUnitalNonAssocAlgebra.lift K x (altLeftNormed K k) = 0 := by
  have key : FreeNonUnitalNonAssocAlgebra.lift K x (altLeftNormed K k)
      = MultilinearMap.alternatization (lnMultilinear K k) x := by
    rw [lift_altLeftNormed, MultilinearMap.alternatization_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MultilinearMap.domDomCongr_apply, lnMultilinear_apply, Units.smul_def,
      Int.cast_smul_eq_zsmul]
  rw [key]
  refine AlternatingMap.map_linearDependent _ _ fun hli => ?_
  have h2 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  omega

/-- With a left identity as its first factor, a left-normed product is the left-normed product
of the remaining factors. -/
theorem lprod_of_left_identity {M : Type*} [Mul M] (one : M) (hone : ∀ a : M, one * a = a) :
    ∀ (n : ℕ) (v : Fin (n + 1) → M), lprod one (n + 1) v = lprod (v 0) n (fun i => v i.succ)
  | 0, v => by
    rw [lprod_succ, lprod_zero, lprod_zero, hone]
    rfl
  | n + 1, v => by
    rw [lprod_succ, lprod_of_left_identity one hone n, lprod_succ]
    rfl

/-- **Unital algebras of even dimension.**  Let `k` be odd.  In a unital algebra of dimension at
most `k + 1` the alternating left-normed product of degree `k + 1` vanishes: it is the value of
the alternating caterpillar of degree `k + 2` at `x = 1`. -/
theorem altLeftNormed_eq_zero_of_unital (K : Type*) [Field K] (k : ℕ) (hk : Odd k) (A : Type*)
    [NonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : Module.finrank K A ≤ k + 1) (x : Fin (k + 1) → A) :
    FreeNonUnitalNonAssocAlgebra.lift K x (altLeftNormed K k) = 0 := by
  have h := altCaterpillar_eq_zero_of_unital K k hk A 1 mul_one hA
    (Fin.cons (α := fun _ => A) 1 x)
  rw [lift_altCaterpillar] at h
  rw [lift_altLeftNormed]
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [lprod_of_left_identity (1 : A) one_mul]

/-! ### Main statements -/

/-- **Lower bound.**  Every algebra of dimension at most `k` over a field (no commutativity or
associativity is assumed) satisfies a non-zero multilinear identity of degree `k + 1` of the
free non-associative algebra. -/
theorem exists_multilinear_identity_of_finrank_le_nc (K : Type*) [Field K] (k : ℕ) (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : Module.finrank K A ≤ k) :
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 1)), IsMultilinear f ∧ f ≠ 0 ∧
      ∀ x : Fin (k + 1) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0 :=
  ⟨altLeftNormed K k, isMultilinear_altLeftNormed K k, altLeftNormed_ne_zero K k,
    altLeftNormed_eq_zero K k A hA⟩

/-- **Lower bound for unital algebras of even dimension.**  Let `k` be odd.  Every unital
`K`-algebra of dimension at most `k + 1` (no commutativity or associativity is assumed) satisfies
a non-zero multilinear identity of degree `k + 1` of the free non-associative algebra.  So for
even `d` a unital algebra without identities of degree `≤ d` has dimension at least `d + 1`. -/
theorem exists_multilinear_identity_of_unital_nc (K : Type*) [Field K] (k : ℕ) (hk : Odd k)
    (A : Type*) [NonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : Module.finrank K A ≤ k + 1) :
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 1)), IsMultilinear f ∧ f ≠ 0 ∧
      ∀ x : Fin (k + 1) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0 :=
  ⟨altLeftNormed K k, isMultilinear_altLeftNormed K k, altLeftNormed_ne_zero K k,
    altLeftNormed_eq_zero_of_unital K k hk A hA⟩

/-- **Non-commutative identities: the minimal dimension of a unital algebra is between `d` and
`3 d - 2`**, and between `d` and `3 (d - 1)` if no identity element is required, where
`d = k + 2`.

Let `K` be an infinite field, of any characteristic.  The non-associative algebra `T (k + 1) K`
has dimension `3 (k + 1) = 3 (d - 1)`, its unital hull has dimension `3 (k + 1) + 1 = 3 d - 2`
(and has an identity element), and a polynomial of the free non-associative algebra (no
commutativity) whose monomials have degree at most `k + 2` and which vanishes identically on one
of them is zero.  On the other hand, every `K`-algebra of dimension at most `k + 1`, unital or
not, satisfies a non-zero multilinear identity of degree `k + 2`. -/
theorem noncommutative_dimension_of_infinite (K : Type u) [Field K] [Infinite K] (k : ℕ) :
    Module.finrank K (T (k + 1) K) = 3 * (k + 1) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → T (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    Module.finrank K (Unitization K (T (k + 1) K)) = 3 * (k + 1) + 1 ∧
    (∀ a : Unitization K (T (k + 1) K), 1 * a = a ∧ a * 1 = a) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → Unitization K (T (k + 1) K), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A], Module.finrank K A ≤ k + 1 →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧ f ≠ 0 ∧
        (∀ t ∈ f.coeff.support, Multiset.card (leaves t) = k + 2) ∧
        ∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨T.finrank_eq, fun _ _ hdeg hT => identity_of_T (Nat.succ_pos k) hdeg hT,
    finrank_unitization_T, fun a => ⟨one_mul a, mul_one a⟩,
    fun _ _ hdeg hU => identity_of_unitization_T (Nat.succ_pos k) hdeg hU,
    fun A _ _ _ _ _ hA => by
      obtain ⟨f, hf, hne, h0⟩ := exists_multilinear_identity_of_finrank_le_nc K (k + 1) A hA
      exact ⟨f, hf, hne, fun t ht => hf.card_leaves ht, h0⟩⟩

/-- **Multilinear non-commutative identities over an arbitrary field.**  With `d = k + 2`: the
algebra `T (k + 1) K` of dimension `3 (k + 1) = 3 (d - 1)` and its unital hull of dimension
`3 (k + 1) + 1 = 3 d - 2` satisfy no non-zero multilinear identity of degree `n ≤ k + 2` of the
free non-associative algebra, while every `K`-algebra of dimension at most `k + 1` satisfies a
non-zero multilinear identity of degree `k + 2`. -/
theorem noncommutative_dimension (K : Type u) [Field K] (k : ℕ) :
    Module.finrank K (T (k + 1) K) = 3 * (k + 1) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → T (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    Module.finrank K (Unitization K (T (k + 1) K)) = 3 * (k + 1) + 1 ∧
    (∀ a : Unitization K (T (k + 1) K), 1 * a = a ∧ a * 1 = a) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → Unitization K (T (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A], Module.finrank K A ≤ k + 1 →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧ f ≠ 0 ∧
        ∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨T.finrank_eq, fun _ _ hn hf hT => multilinear_identity_of_T (Nat.succ_pos k) hn hf hT,
    finrank_unitization_T, fun a => ⟨one_mul a, mul_one a⟩,
    fun _ _ hn hf hU => multilinear_identity_of_unitization_T (Nat.succ_pos k) hn hf hU,
    fun A _ _ _ _ _ hA => exists_multilinear_identity_of_finrank_le_nc K (k + 1) A hA⟩

end TruthMines.IdentityFreeDimension
