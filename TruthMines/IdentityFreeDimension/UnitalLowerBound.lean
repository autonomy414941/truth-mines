import TruthMines.IdentityFreeDimension.LowerBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.SuccPred
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The alternating caterpillar in algebras with a right identity element

`altCaterpillar_eq_zero` shows that the alternating caterpillar of degree `k + 2` is an identity
of every algebra of dimension at most `k`.  In the presence of a right identity element the bound
improves by one when `k + 1` is even:

* `altCaterpillar_eq_zero_of_unital`: if `k` is odd, the alternating caterpillar of degree `k + 2`
  vanishes on every (not necessarily commutative or associative) algebra of dimension at most
  `k + 1` that has a right identity element `one`.

For fixed `x` the value is an alternating multilinear function `φ` of the `k + 1` vectors
`y_0, …, y_k`.  If these are linearly dependent, `φ y = 0`.  Otherwise they form a basis, so
`one = ∑ i, c i • y i`, and replacing `y_j` by `one` multiplies `φ y` by `c j`
(`alternatingMap_update_sum_smul`).  Hence it suffices to show that `φ` vanishes as soon as
one argument equals `one` (`alternatization_lprodMultilinear_eq_zero`): pair the positions
`{0, 1}, {2, 3}, …, {k - 1, k}` (`partner`) and exchange the factor `one` with the factor at the
partner position.  This is a sign-reversing involution without fixed points on the permutations,
and it does not change the left-normed product, because `(z * one) * b = z * b = (z * b) * one`
(`lprod_swap_adjacent`).
-/

namespace TruthMines.IdentityFreeDimension

/-! ### Exchanging adjacent factors, one of which is a right identity -/

section swap

variable {M : Type*} [Mul M]

/-- Exchanging the adjacent factors at positions `p` and `q = p + 1` of a left-normed product does
not change the product if one of the two factors is a right identity element. -/
theorem lprod_swap_succ (one : M) (hone : ∀ a : M, a * one = a) (a : M) :
    ∀ (n : ℕ) (u : Fin n → M) (p q : Fin n), (q : ℕ) = p + 1 → (u p = one ∨ u q = one) →
      lprod a n (fun l => u (Equiv.swap p q l)) = lprod a n u
  | 0, _, p, _, _, _ => p.elim0
  | 1, _, p, q, hpq, _ => by
    have hp := p.isLt
    have hq := q.isLt
    omega
  | n + 2, u, p, q, hpq, h => by
    rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
    · -- the last factor is not involved
      have hp : (p : ℕ) < n + 1 := by
        have hq := q'.isLt
        rw [Fin.val_castSucc] at hpq
        omega
      obtain ⟨p', rfl⟩ : ∃ p' : Fin (n + 1), p = p'.castSucc := ⟨⟨p, hp⟩, rfl⟩
      have h1 : Equiv.swap p'.castSucc q'.castSucc (Fin.last (n + 1)) = Fin.last (n + 1) :=
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last p').symm (Fin.castSucc_ne_last q').symm
      have h2 : ∀ l : Fin (n + 1),
          Equiv.swap p'.castSucc q'.castSucc l.castSucc = (Equiv.swap p' q' l).castSucc :=
        fun l => (Fin.castSucc_injective (n + 1)).swap_apply p' q' l
      have h3 := lprod_swap_succ one hone a (n + 1) (fun l => u l.castSucc) p' q' hpq h
      show lprod a (n + 1) (fun l => u (Equiv.swap p'.castSucc q'.castSucc l.castSucc))
            * u (Equiv.swap p'.castSucc q'.castSucc (Fin.last (n + 1)))
          = lprod a (n + 1) (fun l => u l.castSucc) * u (Fin.last (n + 1))
      simp only [h1, h2]
      rw [h3]
    · -- the two exchanged factors are the last two
      obtain rfl : p = (Fin.last n).castSucc := by
        apply Fin.ext
        rw [Fin.val_last] at hpq
        rw [Fin.val_castSucc, Fin.val_last]
        omega
      have h1 : ∀ i : Fin n,
          Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) i.castSucc.castSucc
            = i.castSucc.castSucc := fun i =>
        Equiv.swap_apply_of_ne_of_ne
          ((Fin.castSucc_injective (n + 1)).ne (Fin.castSucc_ne_last i))
          (Fin.castSucc_ne_last _)
      show lprod a n
            (fun i => u (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) i.castSucc.castSucc))
            * u (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.last n).castSucc)
            * u (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.last (n + 1)))
          = lprod a n (fun i => u i.castSucc.castSucc) * u (Fin.last n).castSucc
            * u (Fin.last (n + 1))
      simp only [h1, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rcases h with h | h
      · rw [h, hone, hone]
      · rw [h, hone, hone]

/-- Exchanging two adjacent factors of a left-normed product does not change the product if one
of the two factors is a right identity element. -/
theorem lprod_swap_adjacent (one : M) (hone : ∀ a : M, a * one = a) (a : M) (n : ℕ)
    (u : Fin n → M) (p q : Fin n) (hpq : (q : ℕ) = p + 1 ∨ (p : ℕ) = q + 1)
    (h : u p = one ∨ u q = one) :
    lprod a n (fun l => u (Equiv.swap p q l)) = lprod a n u := by
  rcases hpq with hpq | hpq
  · exact lprod_swap_succ one hone a n u p q hpq h
  · rw [Equiv.swap_comm p q]
    exact lprod_swap_succ one hone a n u q p hpq h.symm

end swap

/-! ### The pairing of the positions -/

/-- The partner of a position under the pairing `{0, 1}, {2, 3}, …` of `Fin n`, for even `n`. -/
def partner {n : ℕ} (hn : Even n) (p : Fin n) : Fin n :=
  if h : (p : ℕ) % 2 = 0 then
    ⟨p + 1, by
      have h1 := p.isLt
      have h2 := Nat.even_iff.1 hn
      omega⟩
  else
    ⟨p - 1, by
      have h1 := p.isLt
      omega⟩

theorem partner_val {n : ℕ} (hn : Even n) (p : Fin n) :
    (partner hn p : ℕ) = if (p : ℕ) % 2 = 0 then (p : ℕ) + 1 else (p : ℕ) - 1 := by
  by_cases h : (p : ℕ) % 2 = 0 <;> simp [partner, h]

theorem partner_adjacent {n : ℕ} (hn : Even n) (p : Fin n) :
    (partner hn p : ℕ) = p + 1 ∨ (p : ℕ) = partner hn p + 1 := by
  have h1 := partner_val hn p
  split at h1 <;> omega

theorem partner_ne {n : ℕ} (hn : Even n) (p : Fin n) : partner hn p ≠ p := by
  intro h
  have h1 := partner_adjacent hn p
  rw [h] at h1
  omega

theorem partner_partner {n : ℕ} (hn : Even n) (p : Fin n) : partner hn (partner hn p) = p := by
  have h1 := partner_val hn p
  have h2 := partner_val hn (partner hn p)
  apply Fin.ext
  split at h1 <;> split at h2 <;> omega

/-! ### The alternating sum vanishes when one argument is a right identity -/

/-- The alternating sum of the left-normed products `((⋯((a * v_{σ 0}) * v_{σ 1}) ⋯) * v_{σ k})`
over the permutations `σ` of the `k + 1` factors vanishes if `k + 1` is even and one of the `v_i`
is a right identity element. -/
theorem alternatization_lprodMultilinear_eq_zero (K : Type*) [Field K] {k : ℕ} (hk : Odd k)
    {A : Type*} [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] (one : A) (hone : ∀ a : A, a * one = a) (a : A)
    (v : Fin (k + 1) → A) (j : Fin (k + 1)) (hj : v j = one) :
    MultilinearMap.alternatization (lprodMultilinear K a (k + 1)) v = 0 := by
  have hn : Even (k + 1) := hk.add_one
  rw [MultilinearMap.alternatization_apply]
  refine Finset.sum_involution
    (fun σ _ => σ * Equiv.swap (σ.symm j) (partner hn (σ.symm j))) ?_ ?_ ?_ ?_
  · intro σ _
    have h1 : lprod a (k + 1)
          (fun i => v ((σ * Equiv.swap (σ.symm j) (partner hn (σ.symm j))) i))
        = lprod a (k + 1) (fun i => v (σ i)) :=
      lprod_swap_adjacent one hone a (k + 1) (fun i => v (σ i)) (σ.symm j)
        (partner hn (σ.symm j)) (partner_adjacent hn _)
        (Or.inl (by rw [Equiv.apply_symm_apply, hj]))
    rw [MultilinearMap.domDomCongr_apply, MultilinearMap.domDomCongr_apply,
      lprodMultilinear_apply, lprodMultilinear_apply, h1, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (partner_ne hn _).symm, mul_neg_one, Units.neg_smul, add_neg_cancel]
  · intro σ _ _ h
    exact partner_ne hn (σ.symm j) (Equiv.mul_swap_eq_iff.1 h).symm
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _
    have h2 : (σ * Equiv.swap (σ.symm j) (partner hn (σ.symm j))).symm j
        = partner hn (σ.symm j) := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.apply_symm_apply]
    show σ * Equiv.swap (σ.symm j) (partner hn (σ.symm j))
        * Equiv.swap ((σ * Equiv.swap (σ.symm j) (partner hn (σ.symm j))).symm j)
          (partner hn ((σ * Equiv.swap (σ.symm j) (partner hn (σ.symm j))).symm j)) = σ
    rw [h2, partner_partner, Equiv.swap_comm (partner hn (σ.symm j)) (σ.symm j),
      Equiv.mul_swap_mul_self]

/-! ### Replacing an argument of an alternating map by a linear combination -/

/-- Replacing the argument `y j` of an alternating map by a linear combination `∑ i, c i • y i`
of all arguments multiplies the value by `c j`. -/
theorem alternatingMap_update_sum_smul {R M N ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι]
    (φ : M [⋀^ι]→ₗ[R] N) (y : ι → M) (c : ι → R) (j : ι) :
    φ (Function.update y j (∑ i, c i • y i)) = c j • φ y := by
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single j]
  · rw [AlternatingMap.map_update_smul, Function.update_eq_self]
  · intro i _ hij
    rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self φ y hij.symm, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-! ### The identity holds in dimension `k + 1` in the presence of a right identity -/

/-- In an algebra of dimension at most `k + 1` with a right identity element, where `k + 1` is
even, the alternating caterpillar of degree `k + 2` vanishes. -/
theorem altCaterpillar_eq_zero_of_unital (K : Type*) [Field K] (k : ℕ) (hk : Odd k) (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (one : A) (hone : ∀ a : A, a * one = a)
    (hA : Module.finrank K A ≤ k + 1) (x : Fin (k + 2) → A) :
    FreeNonUnitalNonAssocAlgebra.lift K x (altCaterpillar K k) = 0 := by
  by_cases hA' : Module.finrank K A ≤ k
  · exact altCaterpillar_eq_zero K k A hA' x
  have hfin : Module.finrank K A = k + 1 := by omega
  have h1 : FreeNonUnitalNonAssocAlgebra.lift K x (altCaterpillar K k)
      = MultilinearMap.alternatization (lprodMultilinear K (x 0) (k + 1))
          (fun i => x i.succ) := by
    rw [lift_altCaterpillar, MultilinearMap.alternatization_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MultilinearMap.domDomCongr_apply, lprodMultilinear_apply, Units.smul_def,
      Int.cast_smul_eq_zsmul]
  rw [h1]
  generalize hy : (fun i : Fin (k + 1) => x i.succ) = y
  by_contra hne
  -- the arguments `y` form a basis of `A`
  have hli : LinearIndependent K y := by
    by_contra hli
    exact hne (AlternatingMap.map_linearDependent _ _ hli)
  have hspan : Submodule.span K (Set.range y) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  have hmem : one ∈ Submodule.span K (Set.range y) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  -- every coefficient of `one` vanishes, since replacing `y j` by `one` kills the value
  have hc0 : ∀ j, c j = 0 := by
    intro j
    have h2 := alternatization_lprodMultilinear_eq_zero K hk one hone (x 0)
      (Function.update y j one) j (Function.update_self j one y)
    rw [← hc, alternatingMap_update_sum_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_right hne
  have hone0 : one = 0 := by
    rw [← hc]
    exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
  apply hne
  rw [← hone (MultilinearMap.alternatization (lprodMultilinear K (x 0) (k + 1)) y), hone0,
    mul_zero]

end TruthMines.IdentityFreeDimension
