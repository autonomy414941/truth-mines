module

public import TruthMines.Results.IdentityFreeDimension.Algebra
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# The alternating caterpillar identity

Fix `k : ℕ` and variables indexed by `Fin (k + 2)`: the variable `0` is called `x` and the
variables `Fin.succ i`, `i : Fin (k + 1)`, are called `y_0, …, y_k`.  For a permutation `σ` of
`Fin (k + 1)` the *caterpillar* `caterpillar σ` is the left-normed monomial
`((⋯((x * y_{σ 0}) * y_{σ 1}) ⋯) * y_{σ k})`, and the *alternating caterpillar* is the
non-associative polynomial

`altCaterpillar R k = ∑ σ, sign σ • caterpillar σ`.

It is multilinear of degree `k + 2` (`leaves_caterpillar`).

* `altCaterpillar_eq_zero`: it is an identity of every (not necessarily commutative or
  associative) algebra of dimension at most `k` over a field.  Indeed, for fixed `x` the value is
  an alternating multilinear function of the `k + 1` vectors `y_0, …, y_k`.
* `altCaterpillar_ne_zero`: it is not an identity of the commutative algebra `W (k + 1) R` of
  rank `k + 1`; in particular it is not a consequence of commutativity.  The witness is `x = e_k`,
  `y_i = e_{k - i}`: the monomial of `σ` evaluates to a vector whose coordinate `0` is `1` when
  `σ = 1` and `0` otherwise.
-/

namespace TruthMines.Results.IdentityFreeDimension

/-! ### Left-normed products -/

section lprod

variable {M : Type*} [Mul M]

/-- The left-normed product `((⋯((a * v 0) * v 1) ⋯) * v (n - 1))`. -/
def lprod (a : M) : ∀ n : ℕ, (Fin n → M) → M
  | 0, _ => a
  | n + 1, v => lprod a n (fun i => v i.castSucc) * v (Fin.last n)

theorem lprod_zero (a : M) (v : Fin 0 → M) : lprod a 0 v = a := rfl

theorem lprod_succ (a : M) (n : ℕ) (v : Fin (n + 1) → M) :
    lprod a (n + 1) v = lprod a n (fun i => v i.castSucc) * v (Fin.last n) := rfl

/-- Multiplicative maps commute with left-normed products. -/
theorem map_lprod {N F : Type*} [Mul N] [FunLike F M N] [MulHomClass F M N] (f : F) (a : M) :
    ∀ (n : ℕ) (v : Fin n → M), f (lprod a n v) = lprod (f a) n (fun i => f (v i))
  | 0, _ => rfl
  | n + 1, v => by
    rw [lprod_succ, map_mul, map_lprod f a n, lprod_succ]

end lprod

/-- The leaves of a left-normed product of variables. -/
theorem leaves_lprod_of {X : Type*} (x : X) : ∀ (n : ℕ) (w : Fin n → X),
    leaves (lprod (FreeMagma.of x) n (fun i => FreeMagma.of (w i)))
      = x ::ₘ (Finset.univ : Finset (Fin n)).val.map w
  | 0, w => by
    show ({x} : Multiset X) = x ::ₘ (Finset.univ : Finset (Fin 0)).val.map w
    simp
  | n + 1, w => by
    have h : (Finset.univ : Finset (Fin (n + 1))).val.map w
        = w (Fin.last n) ::ₘ (Finset.univ : Finset (Fin n)).val.map (fun i => w i.castSucc) := by
      rw [Fin.univ_castSuccEmb n, Finset.cons_val, Multiset.map_cons, Finset.map_val,
        Multiset.map_map]
      rfl
    show leaves (lprod (FreeMagma.of x) n (fun i => FreeMagma.of (w i.castSucc)))
        + {w (Fin.last n)} = x ::ₘ (Finset.univ : Finset (Fin (n + 1))).val.map w
    rw [leaves_lprod_of x n (fun i => w i.castSucc), h, Multiset.cons_swap, add_comm,
      Multiset.singleton_add]

/-! ### The caterpillar and its alternating sum -/

/-- The caterpillar `((⋯((x * y_{σ 0}) * y_{σ 1}) ⋯) * y_{σ k})`, where `x` is the variable `0`
and `y_i` is the variable `Fin.succ i`. -/
def caterpillar {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) : FreeMagma (Fin (k + 2)) :=
  lprod (FreeMagma.of 0) (k + 1) (fun i => FreeMagma.of (σ i).succ)

/-- The alternating caterpillar `∑ σ, sign σ • ((⋯((x * y_{σ 0}) * y_{σ 1}) ⋯) * y_{σ k})`. -/
noncomputable def altCaterpillar (R : Type*) [Ring R] (k : ℕ) :
    FreeNonUnitalNonAssocAlgebra R (Fin (k + 2)) :=
  ∑ σ : Equiv.Perm (Fin (k + 1)),
    ((Equiv.Perm.sign σ : ℤ) : R) • MonoidAlgebra.single (caterpillar σ) (1 : R)

/-- Every caterpillar is multilinear: each of the `k + 2` variables occurs exactly once. -/
theorem leaves_caterpillar {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    leaves (caterpillar σ) = (Finset.univ : Finset (Fin (k + 2))).val := by
  have h1 : (Finset.univ : Finset (Fin (k + 2))).val
      = (0 : Fin (k + 2)) ::ₘ (Finset.univ : Finset (Fin (k + 1))).val.map Fin.succ :=
    congrArg Finset.val (Fin.univ_succ (k + 1))
  have h2 : (Finset.univ : Finset (Fin (k + 1))).val.map (fun i => (σ i).succ)
      = (Finset.univ : Finset (Fin (k + 1))).val.map Fin.succ :=
    calc (Finset.univ : Finset (Fin (k + 1))).val.map (fun i => (σ i).succ)
        = ((Finset.univ : Finset (Fin (k + 1))).val.map σ).map Fin.succ :=
          (Multiset.map_map Fin.succ σ _).symm
      _ = (Finset.univ : Finset (Fin (k + 1))).val.map Fin.succ := by
          rw [Multiset.map_univ_val_equiv]
  rw [caterpillar, leaves_lprod_of, h1, h2]

/-! ### Evaluation -/

/-- The universal map of the free algebra sends a monomial to the corresponding product. -/
theorem lift_single_one (R : Type*) [Semiring R] {X A : Type*} [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x : X → A) (w : FreeMagma X) :
    FreeNonUnitalNonAssocAlgebra.lift R x (MonoidAlgebra.single w (1 : R))
      = FreeMagma.lift x w :=
  DFunLike.congr_fun
    ((MonoidAlgebra.liftMagma R (A := A)).symm_apply_apply (FreeMagma.lift x)) w

/-- The value of the alternating caterpillar at `x`. -/
theorem lift_altCaterpillar (R : Type*) [Ring R] {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (k : ℕ) (x : Fin (k + 2) → A) :
    FreeNonUnitalNonAssocAlgebra.lift R x (altCaterpillar R k)
      = ∑ σ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign σ : ℤ) : R) • lprod (x 0) (k + 1) (fun i => x (σ i).succ) := by
  rw [altCaterpillar, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, lift_single_one, caterpillar, map_lprod]
  simp only [FreeMagma.lift_of]

/-! ### The identity holds in dimension at most `k` -/

section multilinear

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The left-normed product `v ↦ ((⋯((a * v 0) * v 1) ⋯) * v (n - 1))` as a multilinear map. -/
noncomputable def lprodMultilinear (a : A) : ∀ n : ℕ, MultilinearMap K (fun _ : Fin n => A) A
  | 0 => MultilinearMap.constOfIsEmpty K (fun _ : Fin 0 => A) a
  | n + 1 =>
    MultilinearMap.uncurryRight (M := fun _ : Fin (n + 1) => A)
      ((LinearMap.mul K A).compMultilinearMap (lprodMultilinear a n))

theorem lprodMultilinear_apply (a : A) :
    ∀ (n : ℕ) (v : Fin n → A), lprodMultilinear K a n v = lprod a n v
  | 0, _ => rfl
  | n + 1, v => by
    have h : lprodMultilinear K a (n + 1) v
        = lprodMultilinear K a n (fun i => v i.castSucc) * v (Fin.last n) := rfl
    rw [h, lprodMultilinear_apply a n, lprod_succ]

end multilinear

/-- The value of the alternating caterpillar is the alternatization of the left-normed product
in its last `k + 1` arguments. -/
theorem lift_altCaterpillar_eq_alternatization (K : Type*) [Field K] (k : ℕ) (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (x : Fin (k + 2) → A) :
    FreeNonUnitalNonAssocAlgebra.lift K x (altCaterpillar K k)
      = MultilinearMap.alternatization (lprodMultilinear K (x 0) (k + 1))
          (fun i => x i.succ) := by
  rw [lift_altCaterpillar, MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, lprodMultilinear_apply, Units.smul_def,
    Int.cast_smul_eq_zsmul]

/-- **The alternating caterpillar is an identity of every algebra of dimension at most `k`.**
No commutativity or associativity is assumed. -/
theorem altCaterpillar_eq_zero (K : Type*) [Field K] (k : ℕ) (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : Module.finrank K A ≤ k) (x : Fin (k + 2) → A) :
    FreeNonUnitalNonAssocAlgebra.lift K x (altCaterpillar K k) = 0 := by
  rw [lift_altCaterpillar_eq_alternatization]
  refine AlternatingMap.map_linearDependent _ _ fun hli => ?_
  have h2 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  omega

/-! ### The identity fails in the suffix-sum algebra of rank `k + 1` -/

/-- A monotone permutation of `Fin n` is the identity. -/
theorem perm_eq_one_of_monotone {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Monotone σ) : σ = 1 := by
  have hs : StrictMono σ := h.strictMono_of_injective σ.injective
  have hs' : StrictMono σ.symm := fun a b hab => by
    have h3 := hs.lt_iff_lt (a := σ.symm a) (b := σ.symm b)
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at h3
    exact h3.1 hab
  refine Equiv.ext fun i => ?_
  rw [Equiv.Perm.one_apply]
  refine le_antisymm ?_ hs.le_apply
  have h4 := hs'.le_apply (x := σ i)
  rwa [σ.symm_apply_apply] at h4

namespace W

variable {k : ℕ} {R : Type*} [CommRing R]

/-- Multiplying by a basis vector: `(z * e j) ρ = z j` if `ρ ≤ j` and `0` otherwise. -/
theorem mul_e_apply (z : W k R) (j ρ : Fin k) :
    (z * e j : W k R) ρ = if ρ ≤ j then z j else 0 := by
  rw [mul_apply, Fintype.sum_eq_single j]
  · rw [e_apply, ite_eq_left rfl, mul_one]
  · intro l hl
    rw [e_apply, ite_eq_right hl, mul_zero, ite_self]

/-- Coordinates of a left-normed product of basis vectors: the product
`((⋯((z * e (g 0)) * e (g 1)) ⋯) * e (g n))` is `z (g 0) • (e 0 + ⋯ + e (g n))` if
`g 0 ≥ g 1 ≥ ⋯ ≥ g n`, and `0` otherwise. -/
theorem lprod_e_apply (z : W k R) : ∀ (n : ℕ) (g : Fin (n + 1) → Fin k) (ρ : Fin k),
    (lprod z (n + 1) (fun i => (e (g i) : W k R))) ρ
      = if (∀ i : Fin n, g i.succ ≤ g i.castSucc) ∧ ρ ≤ g (Fin.last n) then z (g 0) else 0
  | 0, g, ρ => by
    have hv : ∀ i : Fin 0, g i.succ ≤ g i.castSucc := fun i => i.elim0
    rw [lprod_succ, lprod_zero, mul_e_apply]
    show (if ρ ≤ g 0 then z (g 0) else 0)
      = if (∀ i : Fin 0, g i.succ ≤ g i.castSucc) ∧ ρ ≤ g 0 then z (g 0) else 0
    by_cases h1 : ρ ≤ g 0
    · rw [ite_eq_left h1, ite_eq_left (And.intro hv h1)]
    · have h3 : ¬((∀ i : Fin 0, g i.succ ≤ g i.castSucc) ∧ ρ ≤ g 0) := fun h => h1 h.2
      rw [ite_eq_right h1, ite_eq_right h3]
  | n + 1, g, ρ => by
    have hstep : (lprod z (n + 1) (fun i => (e (g i.castSucc) : W k R))) (g (Fin.last (n + 1)))
        = if (∀ i : Fin n, g i.succ.castSucc ≤ g i.castSucc.castSucc)
              ∧ g (Fin.last (n + 1)) ≤ g (Fin.last n).castSucc
          then z (g 0) else 0 :=
      lprod_e_apply z n (fun i => g i.castSucc) (g (Fin.last (n + 1)))
    have hiff : (∀ i : Fin (n + 1), g i.succ ≤ g i.castSucc) ↔
        ((∀ i : Fin n, g i.succ.castSucc ≤ g i.castSucc.castSucc)
          ∧ g (Fin.last (n + 1)) ≤ g (Fin.last n).castSucc) :=
      Fin.forall_fin_succ' (P := fun i => g i.succ ≤ g i.castSucc)
    rw [lprod_succ, mul_e_apply, hstep]
    by_cases h1 : ρ ≤ g (Fin.last (n + 1))
    · rw [ite_eq_left h1]
      by_cases h2 : (∀ i : Fin n, g i.succ.castSucc ≤ g i.castSucc.castSucc)
          ∧ g (Fin.last (n + 1)) ≤ g (Fin.last n).castSucc
      · rw [ite_eq_left h2, ite_eq_left (And.intro (hiff.2 h2) h1)]
      · have h3 : ¬((∀ i : Fin (n + 1), g i.succ ≤ g i.castSucc)
            ∧ ρ ≤ g (Fin.last (n + 1))) := fun h => h2 (hiff.1 h.1)
        rw [ite_eq_right h2, ite_eq_right h3]
    · have h3 : ¬((∀ i : Fin (n + 1), g i.succ ≤ g i.castSucc)
          ∧ ρ ≤ g (Fin.last (n + 1))) := fun h => h1 h.2
      rw [ite_eq_right h1, ite_eq_right h3]

/-- The caterpillar of the identity permutation at the witness has coordinate `0` equal to `1`. -/
theorem lprod_e_rev_apply_zero :
    (lprod (e (Fin.last k) : W (k + 1) R) (k + 1) (fun i => (e (Fin.rev i) : W (k + 1) R))) 0
      = 1 := by
  have h1 : (∀ i : Fin k, Fin.rev i.succ ≤ Fin.rev i.castSucc)
      ∧ (0 : Fin (k + 1)) ≤ Fin.rev (Fin.last k) :=
    ⟨fun i => Fin.rev_le_rev.2 (Fin.castSucc_le_succ i), Fin.zero_le _⟩
  rw [lprod_e_apply, ite_eq_left h1, e_apply, ite_eq_left (Fin.rev_zero k)]

/-- The caterpillar of a non-identity permutation at the witness has coordinate `0` equal
to `0`. -/
theorem lprod_e_rev_perm_apply_zero (σ : Equiv.Perm (Fin (k + 1))) (hσ : σ ≠ 1) :
    (lprod (e (Fin.last k) : W (k + 1) R) (k + 1)
      (fun i => (e (Fin.rev (σ i)) : W (k + 1) R))) 0 = 0 := by
  have h1 : ¬((∀ i : Fin k, Fin.rev (σ i.succ) ≤ Fin.rev (σ i.castSucc))
      ∧ (0 : Fin (k + 1)) ≤ Fin.rev (σ (Fin.last k))) := fun h =>
    hσ (perm_eq_one_of_monotone σ
      (Fin.monotone_iff_le_succ.2 fun i => Fin.rev_le_rev.1 (h.1 i)))
  rw [lprod_e_apply, ite_eq_right h1]

end W

/-- At `x = e_k`, `y_i = e_{k - i}` the alternating caterpillar has coordinate `0` equal
to `1`. -/
theorem lift_altCaterpillar_apply_zero (R : Type*) [CommRing R] (k : ℕ)
    (x : Fin (k + 2) → W (k + 1) R) (hx0 : x 0 = W.e (Fin.last k))
    (hxs : ∀ i : Fin (k + 1), x i.succ = W.e (Fin.rev i)) :
    (FreeNonUnitalNonAssocAlgebra.lift R x (altCaterpillar R k)) 0 = 1 := by
  rw [lift_altCaterpillar, W.sum_apply, Fintype.sum_eq_single (1 : Equiv.Perm (Fin (k + 1)))]
  · rw [W.smul_apply, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hx0]
    simp only [hxs, Equiv.Perm.one_apply]
    exact W.lprod_e_rev_apply_zero
  · intro σ hσ
    rw [W.smul_apply, hx0]
    simp only [hxs]
    rw [W.lprod_e_rev_perm_apply_zero σ hσ, mul_zero]

/-- **The alternating caterpillar is not an identity of the commutative algebra `W (k + 1) R`**
of rank `k + 1`; in particular it does not follow from commutativity. -/
theorem altCaterpillar_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    ∃ x : Fin (k + 2) → W (k + 1) R,
      FreeNonUnitalNonAssocAlgebra.lift R x (altCaterpillar R k) ≠ 0 := by
  refine ⟨Fin.cons (α := fun _ => W (k + 1) R) (W.e (Fin.last k)) (fun i => W.e (Fin.rev i)),
    fun h => ?_⟩
  have key := lift_altCaterpillar_apply_zero R k
    (Fin.cons (α := fun _ => W (k + 1) R) (W.e (Fin.last k)) (fun i => W.e (Fin.rev i)))
    (Fin.cons_zero _ _) (fun i => Fin.cons_succ _ _ i)
  rw [h, W.zero_apply] at key
  exact zero_ne_one key

end TruthMines.Results.IdentityFreeDimension
