import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Characteristic-Zero Group Ring Involution, Von Neumann Trace, and Zero-Divisor Framework

Foundational definitions and algebraic lemmas for Kaplansky's zero-divisor and unit conjectures
in characteristic zero (`MonoidAlgebra R G` for torsion-free groups `G` and ordered / characteristic-zero
domains `R`):

1. Group-theoretic hypotheses: `IsTorsionFreeGroup`, `IsTwoTorsionFreeGroup`, `HasUniqueProducts`,
   and `IsTrivialUnit` on `(MonoidAlgebra R G)ˣ`.
2. The canonical group-inversion `⋆`-anti-automorphism `groupRingStar` (`(∑ r_g g)* = ∑ r_g g⁻¹`),
   its pointwise coefficient formula `(groupRingStar x).coeff g = x.coeff g⁻¹`, involution law
   `groupRingStar (groupRingStar x) = x`, and anti-multiplicativity
   `groupRingStar (x * y) = groupRingStar y * groupRingStar x`.
3. The identity-coefficient von Neumann trace `groupRingTrace` (`τ(x) = x.coeff 1`) and `ℓ²` Gram
   energy `groupRingEnergy` (`‖x‖₂² = ∑_{g ∈ x.coeff.support} (x.coeff g)^2`), together with
   traciality `groupRingTrace (x * y) = groupRingTrace (y * x)`, the exact Gram identity
   `groupRingTrace (groupRingStar x * x) = groupRingEnergy x`, and strict `ℓ²` positivity over
   strictly ordered commutative rings (`0 < groupRingEnergy x ↔ x ≠ 0`).
-/

set_option autoImplicit false

namespace TruthMines.KaplanskyZeroDivisorCharZero

open scoped BigOperators

/-- A group `G` is torsion-free if every element of finite positive order is the identity. -/
def IsTorsionFreeGroup (G : Type*) [Group G] : Prop :=
  ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1

/-- A group `G` is `2`-torsion-free if `g^2 = 1` implies `g = 1`. -/
def IsTwoTorsionFreeGroup (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ^ 2 = 1 → g = 1

theorem IsTorsionFreeGroup.isTwoTorsionFree {G : Type*} [Group G] (hG : IsTorsionFreeGroup G) :
    IsTwoTorsionFreeGroup G :=
  fun g hg => hG g 2 (by decide) hg

/-- A group `G` has the unique-product property if every pair of nonempty finite subsets `A, B ⊆ G`
admits at least one element `w ∈ G` uniquely representable as `a * b` with `a ∈ A` and `b ∈ B`. -/
def HasUniqueProducts (G : Type*) [Mul G] : Prop :=
  ∀ (A B : Finset G), A.Nonempty → B.Nonempty →
    ∃ a ∈ A, ∃ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a' * b' = a * b → a' = a ∧ b' = b

/-- A unit `u ∈ (R[G])ˣ` is trivial if `(u : R[G]) = r • g` (`MonoidAlgebra.single g (r : R)`) for
some unit `r ∈ Rˣ` and group element `g ∈ G`. -/
def IsTrivialUnit {R G : Type*} [Semiring R] [Monoid G] (u : (MonoidAlgebra R G)ˣ) : Prop :=
  ∃ (r : Rˣ) (g : G), (u : MonoidAlgebra R G) = MonoidAlgebra.single g (r : R)

/-! ## Canonical group-inversion `⋆`-anti-automorphism -/

/-- The canonical group-inversion anti-automorphism `x* = ∑ r_g g⁻¹` on `MonoidAlgebra R G`. -/
noncomputable def groupRingStar {R G : Type*} [Semiring R] [InvolutiveInv G]
    (x : MonoidAlgebra R G) : MonoidAlgebra R G :=
  MonoidAlgebra.ofCoeff (x.coeff.equivMapDomain (Equiv.inv G))

@[simp]
theorem coeff_groupRingStar {R G : Type*} [Semiring R] [InvolutiveInv G]
    (x : MonoidAlgebra R G) (g : G) :
    (groupRingStar x).coeff g = x.coeff g⁻¹ := by
  change (x.coeff.equivMapDomain (Equiv.inv G)) g = x.coeff g⁻¹
  rw [Finsupp.equivMapDomain_apply]
  rfl

@[simp]
theorem groupRingStar_zero {R G : Type*} [Semiring R] [InvolutiveInv G] :
    groupRingStar (0 : MonoidAlgebra R G) = 0 := by
  ext g
  simp

@[simp]
theorem groupRingStar_add {R G : Type*} [Semiring R] [InvolutiveInv G]
    (x y : MonoidAlgebra R G) :
    groupRingStar (x + y) = groupRingStar x + groupRingStar y := by
  ext g
  simp

@[simp]
theorem groupRingStar_neg {R G : Type*} [Ring R] [InvolutiveInv G]
    (x : MonoidAlgebra R G) :
    groupRingStar (-x) = -groupRingStar x := by
  ext g
  simp

@[simp]
theorem groupRingStar_sub {R G : Type*} [Ring R] [InvolutiveInv G]
    (x y : MonoidAlgebra R G) :
    groupRingStar (x - y) = groupRingStar x - groupRingStar y := by
  ext g
  simp

@[simp]
theorem groupRingStar_smul {R G : Type*} [CommSemiring R] [InvolutiveInv G]
    (c : R) (x : MonoidAlgebra R G) :
    groupRingStar (c • x) = c • groupRingStar x := by
  ext g
  simp

@[simp]
theorem groupRingStar_star {R G : Type*} [Semiring R] [InvolutiveInv G]
    (x : MonoidAlgebra R G) :
    groupRingStar (groupRingStar x) = x := by
  ext g
  simp

@[simp]
theorem groupRingStar_single {R G : Type*} [Semiring R] [Group G] [DecidableEq G]
    (g : G) (r : R) :
    groupRingStar (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ r := by
  ext h
  simp only [coeff_groupRingStar, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hgh : g = h⁻¹
  · subst hgh
    simp
  · have hgh' : g⁻¹ ≠ h := fun heq => hgh (by rw [← heq, inv_inv])
    simp [hgh, hgh']

@[simp]
theorem groupRingStar_one {R G : Type*} [Semiring R] [Group G] :
    groupRingStar (1 : MonoidAlgebra R G) = 1 := by
  classical
  rw [MonoidAlgebra.one_def, groupRingStar_single, inv_one]

@[simp]
theorem groupRingStar_algebraMap {R G : Type*} [CommSemiring R] [Group G] (r : R) :
    groupRingStar (algebraMap R (MonoidAlgebra R G) r) = algebraMap R (MonoidAlgebra R G) r := by
  classical
  change groupRingStar (MonoidAlgebra.single 1 r) = MonoidAlgebra.single 1 r
  rw [groupRingStar_single, inv_one]

/-- Anti-multiplicativity `(x * y)* = y* * x*` over any commutative coefficient semiring. -/
theorem groupRingStar_mul {R G : Type*} [CommSemiring R] [Group G]
    (x y : MonoidAlgebra R G) :
    groupRingStar (x * y) = groupRingStar y * groupRingStar x := by
  classical
  ext g
  rw [coeff_groupRingStar, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
  rw [Finsupp.sum, Finsupp.sum]
  have hL :
      (∑ a ∈ x.coeff.support, ∑ b ∈ y.coeff.support,
          if a * b = g⁻¹ then x.coeff a * y.coeff b else 0) =
      ∑ b ∈ y.coeff.support, ∑ a ∈ x.coeff.support,
          if b⁻¹ * a⁻¹ = g then y.coeff b * x.coeff a else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hiff : (a * b = g⁻¹) ↔ (b⁻¹ * a⁻¹ = g) := by
      constructor
      · intro h
        calc b⁻¹ * a⁻¹ = (a * b)⁻¹ := (mul_inv_rev a b).symm
          _ = (g⁻¹)⁻¹ := by rw [h]
          _ = g := inv_inv g
      · intro h
        calc a * b = (b⁻¹ * a⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv, inv_inv]
          _ = g⁻¹ := by rw [h]
    by_cases hab : a * b = g⁻¹
    · have hab' : b⁻¹ * a⁻¹ = g := hiff.mp hab
      simp [hab, hab', mul_comm]
    · have hab' : b⁻¹ * a⁻¹ ≠ g := mt hiff.mpr hab
      simp [hab, hab']
  have hsupp_y : (groupRingStar y).coeff.support = y.coeff.support.map ⟨Inv.inv, inv_injective⟩ := by
    ext u
    simp only [Finsupp.mem_support_iff, coeff_groupRingStar, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hu => ⟨u⁻¹, hu, inv_inv u⟩, fun ⟨b, hb, hbu⟩ => by rwa [← hbu, inv_inv]⟩
  have hsupp_x : (groupRingStar x).coeff.support = x.coeff.support.map ⟨Inv.inv, inv_injective⟩ := by
    ext v
    simp only [Finsupp.mem_support_iff, coeff_groupRingStar, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hv => ⟨v⁻¹, hv, inv_inv v⟩, fun ⟨a, ha, hav⟩ => by rwa [← hav, inv_inv]⟩
  simp only [Finsupp.sum]
  rw [hL, hsupp_y, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsupp_x, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [coeff_groupRingStar]

theorem groupRingStar_pow {R G : Type*} [CommSemiring R] [Group G]
    (x : MonoidAlgebra R G) (n : ℕ) :
    groupRingStar (x ^ n) = (groupRingStar x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, groupRingStar_mul, ih, pow_succ']

/-! ## Identity-coefficient von Neumann trace and `ℓ²` Gram energy -/

/-- The identity-coefficient von Neumann trace `τ(x) = x.coeff 1` on `MonoidAlgebra R G`. -/
def groupRingTrace {R G : Type*} [Semiring R] [One G] (x : MonoidAlgebra R G) : R :=
  x.coeff 1

/-- The `ℓ²` Gram energy `‖x‖₂² = ∑_{g ∈ supp(x)} (x.coeff g)^2` on `MonoidAlgebra R G`. -/
noncomputable def groupRingEnergy {R G : Type*} [Semiring R] (x : MonoidAlgebra R G) : R :=
  ∑ g ∈ x.coeff.support, x.coeff g * x.coeff g

@[simp]
theorem groupRingTrace_zero {R G : Type*} [Semiring R] [One G] :
    groupRingTrace (0 : MonoidAlgebra R G) = 0 :=
  rfl

@[simp]
theorem groupRingTrace_one {R G : Type*} [Semiring R] [Group G] :
    groupRingTrace (1 : MonoidAlgebra R G) = 1 := by
  classical
  simp [groupRingTrace, MonoidAlgebra.one_def]

@[simp]
theorem groupRingTrace_algebraMap {R G : Type*} [CommSemiring R] [Group G] (r : R) :
    groupRingTrace (algebraMap R (MonoidAlgebra R G) r) = r := by
  classical
  change (MonoidAlgebra.single (1 : G) r).coeff 1 = r
  simp

@[simp]
theorem groupRingTrace_add {R G : Type*} [Semiring R] [One G]
    (x y : MonoidAlgebra R G) :
    groupRingTrace (x + y) = groupRingTrace x + groupRingTrace y :=
  rfl

@[simp]
theorem groupRingTrace_neg {R G : Type*} [Ring R] [One G]
    (x : MonoidAlgebra R G) :
    groupRingTrace (-x) = -groupRingTrace x :=
  rfl

@[simp]
theorem groupRingTrace_sub {R G : Type*} [Ring R] [One G]
    (x y : MonoidAlgebra R G) :
    groupRingTrace (x - y) = groupRingTrace x - groupRingTrace y :=
  rfl

@[simp]
theorem groupRingTrace_smul {R G : Type*} [CommSemiring R] [One G]
    (c : R) (x : MonoidAlgebra R G) :
    groupRingTrace (c • x) = c * groupRingTrace x := by
  simp [groupRingTrace]

@[simp]
theorem groupRingTrace_star {R G : Type*} [Semiring R] [Group G]
    (x : MonoidAlgebra R G) :
    groupRingTrace (groupRingStar x) = groupRingTrace x := by
  simp [groupRingTrace]

/-- Exact product-at-identity formula `τ(x * y) = ∑_{g ∈ supp(x)} x_g · y_{g⁻¹}`. -/
theorem groupRingTrace_mul_eq_sum {R G : Type*} [Semiring R] [Group G]
    (x y : MonoidAlgebra R G) :
    groupRingTrace (x * y) = ∑ g ∈ x.coeff.support, x.coeff g * y.coeff g⁻¹ := by
  classical
  simp only [groupRingTrace, MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hgy : g⁻¹ ∈ y.coeff.support
  · rw [Finset.sum_eq_single g⁻¹]
    · simp
    · intro b _ hbg
      have hmul : g * b ≠ 1 := fun h => hbg (eq_inv_of_mul_eq_one_right h)
      simp [hmul]
    · intro hnot
      exact False.elim (hnot hgy)
  · have hy0 : y.coeff g⁻¹ = 0 := Finsupp.notMem_support_iff.mp hgy
    rw [hy0, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbg : b ≠ g⁻¹ := fun heq => hgy (heq ▸ hb)
    have hmul : g * b ≠ 1 := fun h => hbg (eq_inv_of_mul_eq_one_right h)
    simp [hmul]

/-- Traciality `τ(x * y) = τ(y * x)` of the identity-coefficient trace over a commutative semiring. -/
theorem groupRingTrace_mul_comm {R G : Type*} [CommSemiring R] [Group G]
    (x y : MonoidAlgebra R G) :
    groupRingTrace (x * y) = groupRingTrace (y * x) := by
  classical
  rw [groupRingTrace_mul_eq_sum, groupRingTrace_mul_eq_sum]
  set S : Finset G := x.coeff.support ∪ y.coeff.support.map ⟨Inv.inv, inv_injective⟩
  have h1 :
      ∑ g ∈ x.coeff.support, x.coeff g * y.coeff g⁻¹ =
      ∑ g ∈ S, x.coeff g * y.coeff g⁻¹ := by
    refine Finset.sum_subset Finset.subset_union_left fun g _ hgx => ?_
    rw [Finsupp.notMem_support_iff.mp hgx, zero_mul]
  have h2 :
      ∑ h ∈ y.coeff.support, y.coeff h * x.coeff h⁻¹ =
      ∑ g ∈ S, x.coeff g * y.coeff g⁻¹ := by
    have hsub : y.coeff.support ⊆ S.map ⟨Inv.inv, inv_injective⟩ := by
      intro h hh
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨h⁻¹, Finset.mem_union_right _ ?_, inv_inv h⟩
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨h, hh, rfl⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [mul_comm]
    · intro h _ hhy
      rw [Finsupp.notMem_support_iff.mp hhy, zero_mul]
  rw [h1, h2]

/-- Exact Gram trace identity `τ(x* * x) = ∑_{g ∈ supp(x)} (x_g)^2 = groupRingEnergy x`. -/
theorem groupRingTrace_star_mul_self {R G : Type*} [CommSemiring R] [Group G]
    (x : MonoidAlgebra R G) :
    groupRingTrace (groupRingStar x * x) = groupRingEnergy x := by
  rw [groupRingTrace_mul_comm, groupRingTrace_mul_eq_sum, groupRingEnergy]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp

/-- Symmetric Gram trace identity `τ(x * x*) = groupRingEnergy x`. -/
theorem groupRingTrace_mul_star_self {R G : Type*} [CommSemiring R] [Group G]
    (x : MonoidAlgebra R G) :
    groupRingTrace (x * groupRingStar x) = groupRingEnergy x := by
  rw [← groupRingTrace_star_mul_self, groupRingTrace_mul_comm]

/-- For a self-adjoint element `A* = A`, `τ(A^2) = groupRingEnergy A`. -/
theorem groupRingTrace_sq_of_star_eq {R G : Type*} [CommSemiring R] [Group G]
    {A : MonoidAlgebra R G} (hA : groupRingStar A = A) :
    groupRingTrace (A ^ 2) = groupRingEnergy A := by
  rw [sq, ← groupRingTrace_star_mul_self A, hA]

@[simp]
theorem groupRingEnergy_zero {R G : Type*} [Semiring R] :
    groupRingEnergy (0 : MonoidAlgebra R G) = 0 := by
  simp [groupRingEnergy]

@[simp]
theorem groupRingEnergy_star {R G : Type*} [CommSemiring R] [Group G]
    (x : MonoidAlgebra R G) :
    groupRingEnergy (groupRingStar x) = groupRingEnergy x := by
  rw [← groupRingTrace_star_mul_self, groupRingStar_star, groupRingTrace_mul_star_self]

/-- Nonnegativity `0 ≤ ‖x‖₂²` in any linearly ordered commutative ring. -/
theorem groupRingEnergy_nonneg {R G : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : MonoidAlgebra R G) :
    0 ≤ groupRingEnergy x :=
  Finset.sum_nonneg fun g _ => mul_self_nonneg (x.coeff g)

/-- Nonnegativity `0 ≤ τ(x* * x)` in any linearly ordered commutative ring. -/
theorem groupRingTrace_star_mul_self_nonneg {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    (x : MonoidAlgebra R G) :
    0 ≤ groupRingTrace (groupRingStar x * x) := by
  rw [groupRingTrace_star_mul_self]
  exact groupRingEnergy_nonneg x

/-- Strict `ℓ²` positivity `0 < ‖x‖₂²` for every nonzero `x ∈ R[G]` over a linearly ordered
commutative ring. -/
theorem groupRingEnergy_pos_of_ne_zero {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : MonoidAlgebra R G} (hx : x ≠ 0) :
    0 < groupRingEnergy x := by
  have hsupp : x.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hzero
    apply hx
    ext g
    simp [hzero]
  obtain ⟨g₀, hg₀⟩ := hsupp
  have hg₀_pos : 0 < x.coeff g₀ * x.coeff g₀ :=
    mul_self_pos.mpr (Finsupp.mem_support_iff.mp hg₀)
  exact Finset.sum_pos' (fun g _ => mul_self_nonneg (x.coeff g)) ⟨g₀, hg₀, hg₀_pos⟩

theorem groupRingEnergy_eq_zero_iff {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : MonoidAlgebra R G) :
    groupRingEnergy x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (ne_of_gt (groupRingEnergy_pos_of_ne_zero hx)) h
  · rintro rfl
    exact groupRingEnergy_zero

/-- Non-degeneracy of the `⋆`-involution in characteristic zero / ordered rings:
`x* * x = 0 ↔ x = 0` and `x * x* = 0 ↔ x = 0`. -/
theorem star_mul_self_eq_zero_iff {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    (x : MonoidAlgebra R G) :
    groupRingStar x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have htr : groupRingEnergy x = 0 := by
      rw [← groupRingTrace_star_mul_self, h, groupRingTrace_zero]
    exact (groupRingEnergy_eq_zero_iff x).mp htr
  · rintro rfl
    simp

theorem mul_star_self_eq_zero_iff {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    (x : MonoidAlgebra R G) :
    x * groupRingStar x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have htr : groupRingEnergy x = 0 := by
      rw [← groupRingTrace_mul_star_self, h, groupRingTrace_zero]
    exact (groupRingEnergy_eq_zero_iff x).mp htr
  · rintro rfl
    simp

end TruthMines.KaplanskyZeroDivisorCharZero
