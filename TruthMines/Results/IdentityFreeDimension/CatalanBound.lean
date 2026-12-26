module

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import TruthMines.Results.IdentityFreeDimension.LowerBound
public import TruthMines.Results.IdentityFreeDimension.UpperBound

@[expose] public section

/-!
# A lower bound from alternating polynomials: `m * choose m d ≥ catalan (d - 1)`

In the free non-associative algebra (no commutativity) there is one alternating multilinear
polynomial of degree `d` for every *shape*, that is for every planar binary tree with `d` leaves:
the signed sum of the `d !` monomials of that shape.  These `catalan (d - 1)` polynomials are
linearly independent, and each of them induces on an algebra `A` of dimension `m` an alternating
`d`-linear map `A ^ d → A`.  The space of such maps has dimension `m * choose m d`.  Hence:

* `exists_multilinear_identity_of_choose_lt_catalan`: if `m * choose m d < catalan (d - 1)`, then
  `A` satisfies a non-zero multilinear identity of degree `d` (a linear combination of the
  alternating polynomials of the shapes, depending on `A`).
* `exists_multilinear_identity_of_two_pow_lt`: this is the case as soon as
  `2 * d ^ 2 * 2 ^ m < 4 ^ (d - 1)`, that is for `m < 2 d - 3 - 2 log₂ d`.

So an algebra over a field without identities of degree `≤ d` has dimension at least the least
`m` with `m * choose m d ≥ catalan (d - 1)`, which is `1, 2, 3, 5, 6, 7, 9, 10, 12, 14` for
`d = 1, …, 10`, and at least `2 d - 2 log₂ d - 3`.  The closed form is weaker: it exceeds `d`
only from `d = 10` on.  For `m ≤ d - 1` the binomial coefficient vanishes
(`mul_choose_lt_catalan_of_le`).

A count of the same kind over all multilinear polynomials is due to Malev and Pines
(arXiv:2006.04517, Section 5): the `d ! * catalan (d - 1)` coefficients of a multilinear
polynomial of degree `d` against `m ^ (d + 1)` linear equations, which gives a lower bound
growing like `4 d / e`.  Restricting to alternating polynomials and alternating maps, as is done
here, gives a bound growing like `2 d`.  The comparison is spelled out in
`TruthMines.Results.IdentityFreeDimension.NonCommutativeMain`.

Here `d = n + 1`, and shapes are the trees of `BinaryTree.treesOfNumNodesEq n`.
-/

namespace TruthMines.Results.IdentityFreeDimension

open Finset

/-! ### Shapes and numbered monomials -/

section Shape

variable {α β : Type*}

/-- The shape of a monomial: the underlying planar binary tree. -/
def shape : FreeMagma α → BinaryTree Unit
  | .of _ => .nil
  | .mul x y => .node () (shape x) (shape y)

theorem shape_tmap (f : α → β) (t : FreeMagma α) : shape (tmap f t) = shape t := by
  induction t using FreeMagma.rec with
  | of a => rfl
  | mul x y ihx ihy => simp only [tmap, shape, ihx, ihy]

/-- A substitution of variables that fixes a monomial fixes its variables. -/
theorem eq_of_tmap_eq_self {f : α → α} {t : FreeMagma α} (h : tmap f t = t) :
    ∀ a ∈ leaves t, f a = a := by
  induction t using FreeMagma.rec with
  | of b =>
    intro a ha
    have hab : a = b := by simpa [leaves] using ha
    have h' : FreeMagma.of (f b) = FreeMagma.of b := h
    injection h' with h''
    rw [hab, h'']
  | mul x y ihx ihy =>
    intro a ha
    have h' : FreeMagma.mul (tmap f x) (tmap f y) = FreeMagma.mul x y := h
    injection h' with h1 h2
    simp only [leaves, Multiset.mem_add] at ha
    rcases ha with ha | ha
    exacts [ihx h1 a ha, ihy h2 a ha]

/-- The monomial of shape `t` whose leaves are numbered `s, s + 1, …` from left to right. -/
def numTree : BinaryTree Unit → ℕ → FreeMagma ℕ
  | .nil, s => .of s
  | .node _ l r, s => .mul (numTree l s) (numTree r (s + (l.numNodes + 1)))

theorem shape_numTree (t : BinaryTree Unit) : ∀ s : ℕ, shape (numTree t s) = t := by
  induction t with
  | nil => intro s; rfl
  | node a l r ihl ihr => intro s; simp only [numTree, shape, ihl, ihr]

theorem leaves_numTree (t : BinaryTree Unit) :
    ∀ s : ℕ, leaves (numTree t s) = (List.range' s (t.numNodes + 1) : Multiset ℕ) := by
  induction t with
  | nil => intro s; rfl
  | node a l r ihl ihr =>
    intro s
    have e : (BinaryTree.node a l r).numNodes + 1 = (l.numNodes + 1) + (r.numNodes + 1) := by
      simp only [BinaryTree.numNodes]
      omega
    rw [e, ← List.range'_append_1, ← Multiset.coe_add, ← ihl, ← ihr]
    rfl

/-- The multilinear monomial of shape `t` in the variables `Fin (n + 1)`, numbered from left to
right. -/
def shapeMonomial (n : ℕ) (t : BinaryTree Unit) : FreeMagma (Fin (n + 1)) :=
  tmap (Fin.ofNat (n + 1)) (numTree t 0)

theorem shape_shapeMonomial (n : ℕ) (t : BinaryTree Unit) : shape (shapeMonomial n t) = t := by
  rw [shapeMonomial, shape_tmap, shape_numTree]

theorem leaves_shapeMonomial {n : ℕ} {t : BinaryTree Unit} (ht : t.numNodes = n) :
    leaves (shapeMonomial n t) = (Finset.univ : Finset (Fin (n + 1))).val := by
  have hlist : (List.range' 0 (n + 1)).map (Fin.ofNat (n + 1)) = List.finRange (n + 1) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < n + 1 := by simpa using h1
    simp [Fin.ext_iff, Nat.mod_eq_of_lt hi]
  rw [shapeMonomial, leaves_tmap, leaves_numTree, ht, Fin.univ_def, Multiset.map_coe, hlist]

end Shape

/-! ### Evaluation of a multilinear monomial is multilinear -/

section Multilinear

variable {K : Type*} [CommSemiring K] {A : Type*} [NonUnitalNonAssocSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem lift_tmap {κ : Type*} (x : κ → A) (f : ι → κ) (w : FreeMagma ι) :
    FreeMagma.lift x (tmap f w) = FreeMagma.lift (fun a => x (f a)) w := by
  induction w using FreeMagma.rec with
  | of a => rfl
  | mul u v ihu ihv =>
    show FreeMagma.lift x (tmap f u * tmap f v) = FreeMagma.lift _ (u * v)
    rw [map_mul, map_mul, ihu, ihv]

theorem lift_update_of_notMem (w : FreeMagma ι) (x : ι → A) (i : ι) (a : A)
    (hi : i ∉ leaves w) :
    FreeMagma.lift (Function.update x i a) w = FreeMagma.lift x w := by
  induction w using FreeMagma.rec with
  | of j =>
    have hji : j ≠ i := fun h => hi (by simp [leaves, h])
    simp only [FreeMagma.lift_of]
    exact Function.update_of_ne hji a x
  | mul u v ihu ihv =>
    have hu : i ∉ leaves u := fun h => hi (by simp [leaves, h])
    have hv : i ∉ leaves v := fun h => hi (by simp [leaves, h])
    show FreeMagma.lift _ (u * v) = FreeMagma.lift _ (u * v)
    rw [map_mul, map_mul, ihu hu, ihv hv]

theorem lift_update_add (w : FreeMagma ι) (hnd : (leaves w).Nodup) (x : ι → A) (i : ι)
    (a b : A) (hi : i ∈ leaves w) :
    FreeMagma.lift (Function.update x i (a + b)) w
      = FreeMagma.lift (Function.update x i a) w + FreeMagma.lift (Function.update x i b) w := by
  induction w using FreeMagma.rec with
  | of j =>
    have hij : i = j := by simpa [leaves] using hi
    subst hij
    simp only [FreeMagma.lift_of, Function.update_self]
  | mul u v ihu ihv =>
    simp only [leaves] at hnd hi
    obtain ⟨hu, hv, hdis⟩ := Multiset.nodup_add.mp hnd
    show FreeMagma.lift _ (u * v) = FreeMagma.lift _ (u * v) + FreeMagma.lift _ (u * v)
    rw [map_mul, map_mul, map_mul]
    rcases Multiset.mem_add.mp hi with h | h
    · have hv' : i ∉ leaves v := fun h' => Multiset.disjoint_left.mp hdis h h'
      rw [ihu hu h, lift_update_of_notMem v x i _ hv', lift_update_of_notMem v x i _ hv',
        lift_update_of_notMem v x i _ hv', add_mul]
    · have hu' : i ∉ leaves u := fun h' => Multiset.disjoint_left.mp hdis h' h
      rw [ihv hv h, lift_update_of_notMem u x i _ hu', lift_update_of_notMem u x i _ hu',
        lift_update_of_notMem u x i _ hu', mul_add]

theorem lift_update_smul (w : FreeMagma ι) (hnd : (leaves w).Nodup) (x : ι → A) (i : ι)
    (c : K) (a : A) (hi : i ∈ leaves w) :
    FreeMagma.lift (Function.update x i (c • a)) w
      = c • FreeMagma.lift (Function.update x i a) w := by
  induction w using FreeMagma.rec with
  | of j =>
    have hij : i = j := by simpa [leaves] using hi
    subst hij
    simp only [FreeMagma.lift_of, Function.update_self]
  | mul u v ihu ihv =>
    simp only [leaves] at hnd hi
    obtain ⟨hu, hv, hdis⟩ := Multiset.nodup_add.mp hnd
    show FreeMagma.lift _ (u * v) = c • FreeMagma.lift _ (u * v)
    rw [map_mul, map_mul]
    rcases Multiset.mem_add.mp hi with h | h
    · have hv' : i ∉ leaves v := fun h' => Multiset.disjoint_left.mp hdis h h'
      rw [ihu hu h, lift_update_of_notMem v x i _ hv', lift_update_of_notMem v x i _ hv',
        smul_mul_assoc]
    · have hu' : i ∉ leaves u := fun h' => Multiset.disjoint_left.mp hdis h' h
      rw [ihv hv h, lift_update_of_notMem u x i _ hu', lift_update_of_notMem u x i _ hu',
        mul_smul_comm]

variable (K) in
/-- Evaluation of a multilinear monomial `w`, as a multilinear map of the values of the
variables. -/
def monomialMultilinear {N : ℕ} (w : FreeMagma (Fin N))
    (hw : leaves w = (Finset.univ : Finset (Fin N)).val) :
    MultilinearMap K (fun _ : Fin N => A) A where
  toFun x := FreeMagma.lift x w
  map_update_add' := by
    intro _ x i a b
    have hnd : (leaves w).Nodup := hw ▸ (Finset.univ : Finset (Fin N)).nodup
    have hi : i ∈ leaves w := hw ▸ Finset.mem_univ_val i
    convert lift_update_add w hnd x i a b hi
  map_update_smul' := by
    intro _ x i c a
    have hnd : (leaves w).Nodup := hw ▸ (Finset.univ : Finset (Fin N)).nodup
    have hi : i ∈ leaves w := hw ▸ Finset.mem_univ_val i
    convert lift_update_smul (K := K) w hnd x i c a hi

end Multilinear

/-! ### The alternating polynomial of a monomial -/

/-- The signed sum of the monomials obtained from `w` by permuting the variables. -/
noncomputable def altPoly (R : Type*) [Ring R] {N : ℕ} (w : FreeMagma (Fin N)) :
    FreeNonUnitalNonAssocAlgebra R (Fin N) :=
  ∑ σ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ : ℤ) : R) • MonoidAlgebra.single (tmap σ w) (1 : R)

/-- The value of the alternating polynomial of a multilinear monomial is the alternatization of
the evaluation of the monomial. -/
theorem lift_altPoly (K : Type*) [CommRing K] {A : Type*} [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] {N : ℕ} (w : FreeMagma (Fin N))
    (hw : leaves w = (Finset.univ : Finset (Fin N)).val) (x : Fin N → A) :
    FreeNonUnitalNonAssocAlgebra.lift K x (altPoly K w)
      = MultilinearMap.alternatization (monomialMultilinear K w hw) x := by
  rw [altPoly, map_sum, MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, lift_single_one, lift_tmap, MultilinearMap.domDomCongr_apply, Units.smul_def,
    Int.cast_smul_eq_zsmul]
  rfl

/-- Monomials of a different shape do not occur in the alternating polynomial. -/
theorem coeff_altPoly_of_shape_ne (R : Type*) [CommRing R] {N : ℕ} (w w' : FreeMagma (Fin N))
    (h : shape w ≠ shape w') : (altPoly R w).coeff w' = 0 := by
  have hσ : ∀ σ : Equiv.Perm (Fin N), tmap σ w ≠ w' := fun σ e =>
    h (by rw [← e, shape_tmap])
  simp [altPoly, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, hσ]

/-- A multilinear monomial occurs in its alternating polynomial with coefficient one. -/
theorem coeff_altPoly_self (R : Type*) [CommRing R] {N : ℕ} (w : FreeMagma (Fin N))
    (hw : leaves w = (Finset.univ : Finset (Fin N)).val) : (altPoly R w).coeff w = 1 := by
  classical
  have hσ : ∀ σ : Equiv.Perm (Fin N), σ ≠ 1 → tmap σ w ≠ w := fun σ hne e =>
    hne (Equiv.ext fun i => eq_of_tmap_eq_self e i (hw ▸ Finset.mem_univ_val i))
  have h1 : tmap id w = w := tmap_id' fun a _ => rfl
  rw [altPoly, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · simp [MonoidAlgebra.coeff_single, h1]
  · intro σ _ hne
    simp [MonoidAlgebra.coeff_single, hσ σ hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ### The counting bound -/

/-- **Alternating polynomials against alternating maps.**  Let `A` be an algebra of dimension
`m` over a field `K` (no commutativity or associativity assumed).  If
`m * choose m (n + 1) < catalan n`, then `A` satisfies a non-zero multilinear identity of degree
`n + 1`: the `catalan n` alternating polynomials of the shapes with `n + 1` leaves induce
alternating maps `A ^ (n + 1) → A`, which form a space of dimension `choose m (n + 1) * m`. -/
theorem exists_multilinear_identity_of_choose_lt_catalan (K : Type*) [Field K] (n : ℕ)
    (A : Type*) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : Module.finrank K A * (Module.finrank K A).choose (n + 1) < catalan n) :
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (n + 1)), IsMultilinear f ∧ f ≠ 0 ∧
      ∀ x : Fin (n + 1) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0 := by
  classical
  have hw : ∀ t : BinaryTree.treesOfNumNodesEq n,
      leaves (shapeMonomial n t.1) = (Finset.univ : Finset (Fin (n + 1))).val := fun t =>
    leaves_shapeMonomial (BinaryTree.mem_treesOfNumNodesEq.mp t.2)
  let φ : BinaryTree.treesOfNumNodesEq n → (A [⋀^Fin (n + 1)]→ₗ[K] A) := fun t =>
    MultilinearMap.alternatization (monomialMultilinear K (shapeMonomial n t.1) (hw t))
  let e : (A [⋀^Fin (n + 1)]→ₗ[K] A) ≃ₗ[K] (⋀[K]^(n + 1) A →ₗ[K] A) :=
    exteriorPower.alternatingMapLinearEquiv
  have hfin : Module.finrank K (A [⋀^Fin (n + 1)]→ₗ[K] A)
      = (Module.finrank K A).choose (n + 1) * Module.finrank K A := by
    rw [e.finrank_eq, Module.finrank_linearMap, exteriorPower.finrank_eq]
  have : Module.Finite K (A [⋀^Fin (n + 1)]→ₗ[K] A) := Module.Finite.equiv e.symm
  have hdep : ¬ LinearIndependent K φ := fun hli => by
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan, hfin, mul_comm] at h
    omega
  obtain ⟨g, hg, t0, ht0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨∑ t : BinaryTree.treesOfNumNodesEq n, g t • altPoly K (shapeMonomial n t.1),
    ?_, ?_, ?_⟩
  · -- every monomial is a permuted numbered monomial
    intro w hwsupp
    by_contra hne
    have hσ : ∀ (t : BinaryTree.treesOfNumNodesEq n) (σ : Equiv.Perm (Fin (n + 1))),
        tmap σ (shapeMonomial n t.1) ≠ w := fun t σ h =>
      hne (by rw [← h, leaves_tmap, hw t]; exact Multiset.map_univ_val_equiv σ)
    rw [Finsupp.mem_support_iff] at hwsupp
    apply hwsupp
    simp [altPoly, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, hσ]
  · -- the coefficient of the numbered monomial of the shape `t0` is `g t0`
    intro h0
    have hc : (∑ t : BinaryTree.treesOfNumNodesEq n,
        g t • altPoly K (shapeMonomial n t.1)).coeff (shapeMonomial n t0.1) = g t0 := by
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single t0]
      · simp [coeff_altPoly_self K _ (hw t0)]
      · intro t _ hne
        have hs : shape (shapeMonomial n t.1) ≠ shape (shapeMonomial n t0.1) := by
          rw [shape_shapeMonomial, shape_shapeMonomial]
          exact fun h => hne (Subtype.ext h)
        simp [coeff_altPoly_of_shape_ne K _ _ hs]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [h0] at hc
    exact ht0 hc.symm
  · intro x
    let ev : (A [⋀^Fin (n + 1)]→ₗ[K] A) →ₗ[K] A :=
      { toFun := fun ψ => ψ x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hx : ev (∑ t, g t • φ t) = 0 := by
      rw [hg]
      rfl
    rw [map_sum] at hx
    rw [map_sum, ← hx]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, map_smul, lift_altPoly K _ (hw t)]
    rfl

/-! ### An explicit form of the bound -/

/-- For `m ≤ 2 n + 1` the binomial coefficient `choose m (n + 1)` at least doubles when `m`
increases by one. -/
theorem two_mul_choose_le (m n : ℕ) (h : m ≤ 2 * n + 1) :
    2 * m.choose (n + 1) ≤ (m + 1).choose (n + 1) := by
  have h1 : m.choose (n + 1) ≤ m.choose n := by
    have h2 := Nat.choose_succ_right_eq m n
    have h3 : m.choose n * (m - n) ≤ m.choose n * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [← h2] at h3
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos n)
  rw [Nat.choose_succ_succ']
  omega

theorem choose_mul_two_pow_le (n : ℕ) : ∀ t m : ℕ, m + t = 2 * n →
    m.choose (n + 1) * 2 ^ t ≤ (2 * n).choose (n + 1)
  | 0, m, h => by
    have hm : m = 2 * n := by omega
    rw [hm, pow_zero, mul_one]
  | t + 1, m, h => by
    have h1 := two_mul_choose_le m n (by omega)
    have h2 := choose_mul_two_pow_le n t (m + 1) (by omega)
    calc m.choose (n + 1) * 2 ^ (t + 1) = 2 * m.choose (n + 1) * 2 ^ t := by ring
      _ ≤ (m + 1).choose (n + 1) * 2 ^ t := Nat.mul_le_mul_right _ h1
      _ ≤ (2 * n).choose (n + 1) := h2

theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  have hcat : (n + 1) * catalan n = n.centralBinom := succ_mul_catalan_eq_centralBinom n
  rcases Nat.eq_zero_or_pos (catalan n) with h0 | h0
  · rw [h0, mul_zero] at hcat
    exact absurd hcat.symm (Nat.centralBinom_ne_zero n)
  · exact h0

/-- The inequality `m * choose m (n + 1) < catalan n` holds for `m ≤ n`: the binomial coefficient
vanishes. -/
theorem mul_choose_lt_catalan_of_le {m n : ℕ} (h : m ≤ n) :
    m * m.choose (n + 1) < catalan n := by
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le h), mul_zero]
  exact catalan_pos n

/-- The inequality `m * choose m (n + 1) < catalan n` holds as soon as
`2 * (n + 1) ^ 2 * 2 ^ m < 4 ^ n`. -/
theorem mul_choose_lt_catalan {m n : ℕ} (h : 2 * (n + 1) ^ 2 * 2 ^ m < 4 ^ n) :
    m * m.choose (n + 1) < catalan n := by
  have hcat : (n + 1) * catalan n = n.centralBinom := succ_mul_catalan_eq_centralBinom n
  have hpos : 0 < catalan n := catalan_pos n
  rcases Nat.lt_or_ge m (n + 1) with hm | hm
  · exact mul_choose_lt_catalan_of_le (Nat.lt_succ_iff.mp hm)
  · have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
      rw [pow_mul]
      norm_num
    have hm2 : m ≤ 2 * n := by
      by_contra hlt
      have h5 : 2 ^ (2 * n) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h6 : 2 ^ m ≤ 2 * (n + 1) ^ 2 * 2 ^ m :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    obtain ⟨t, ht⟩ : ∃ t, m + t = 2 * n := ⟨2 * n - m, by omega⟩
    have hpow : 2 ^ t * 2 ^ m = 4 ^ n := by rw [← pow_add, add_comm, ht, h4]
    have h7 : 2 * (n + 1) ^ 2 < 2 ^ t := by
      rw [← hpow] at h
      exact Nat.lt_of_mul_lt_mul_right h
    have h5 := choose_mul_two_pow_le n t m ht
    have h6 : (2 * n).choose (n + 1) ≤ n.centralBinom := Nat.choose_le_centralBinom (n + 1) n
    by_contra hcon
    have hcon' : catalan n ≤ m * m.choose (n + 1) := Nat.le_of_not_lt hcon
    have h8 : catalan n * 2 ^ t ≤ m * ((n + 1) * catalan n) := by
      calc catalan n * 2 ^ t ≤ m * m.choose (n + 1) * 2 ^ t := Nat.mul_le_mul_right _ hcon'
        _ = m * (m.choose (n + 1) * 2 ^ t) := by ring
        _ ≤ m * n.centralBinom := Nat.mul_le_mul_left _ (h5.trans h6)
        _ = m * ((n + 1) * catalan n) := by rw [hcat]
    have h9 : m * ((n + 1) * catalan n) < catalan n * 2 ^ t := by
      calc m * ((n + 1) * catalan n) ≤ 2 * n * ((n + 1) * catalan n) :=
            Nat.mul_le_mul_right _ hm2
        _ ≤ 2 * (n + 1) ^ 2 * catalan n := by nlinarith [Nat.zero_le (n * catalan n)]
        _ < 2 ^ t * catalan n := Nat.mul_lt_mul_of_pos_right h7 hpos
        _ = catalan n * 2 ^ t := mul_comm _ _
    omega

/-- **Dimension at least `2 d - 2 log₂ d - 3`.**  An algebra of dimension `m` over a field with
`2 * d ^ 2 * 2 ^ m < 4 ^ (d - 1)`, where `d = n + 1`, satisfies a non-zero multilinear identity
of degree `d`. -/
theorem exists_multilinear_identity_of_two_pow_lt (K : Type*) [Field K] (n : ℕ)
    (A : Type*) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : 2 * (n + 1) ^ 2 * 2 ^ Module.finrank K A < 4 ^ n) :
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (n + 1)), IsMultilinear f ∧ f ≠ 0 ∧
      ∀ x : Fin (n + 1) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0 :=
  exists_multilinear_identity_of_choose_lt_catalan K n A (mul_choose_lt_catalan hA)

end TruthMines.Results.IdentityFreeDimension
