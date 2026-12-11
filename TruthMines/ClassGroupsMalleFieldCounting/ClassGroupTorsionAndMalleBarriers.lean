import TruthMines.ClassGroupsMalleFieldCounting.MalleIndexAndQuadraticClassification
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Abelian Class-Group Torsion Filtration, Ellenberg–Venkatesh Coset-Packing Barriers, and Klüners' Malle Logarithmic Slack Dichotomy

This module develops the group-theoretic and analytic reduction/barrier framework for the remaining
two open directions of `ClassGroupsAndFields.lean` (`(e) ClassGroupTorsionWith` for `d ≥ 2` and
`(d) MalleUpperWith` for `1 ≤ a < d`):

1. **Abelian `l`-Torsion Subgroup Structure and Prime-Power Filtration on `ClassGroup (𝓞 K)`**
   (`torsionSubgroup`,
    `card_torsion_dvd_card`,
    `card_torsion_eq_one_of_coprime`,
    `card_torsion_mul_of_coprime`,
    `card_torsion_mul_le`,
    `card_torsion_pow_le`,
    `classGroup_torsion_structure`):
   - In any finite commutative group `A` (instantiated to `ClassGroup (𝓞 K)`), `A[l] = {c : A // c ^ l = 1}`
     is the kernel subgroup of `c ↦ c ^ l`, so `#A[l] ∣ |A|` (`#Cl(𝓞_K)[l] ∣ classNumber K`) and
     `Nat.Coprime l |A| → #A[l] = 1`.
   - When `Nat.Coprime l₁ l₂`, Bézout idempotents yield an explicit bijection
     `A[l₁ * l₂] ≃ A[l₁] × A[l₂]`, proving `#A[l₁ * l₂] = #A[l₁] * #A[l₂]`.
   - For arbitrary `l₁, l₂ : ℕ`, fiber counting over `c ↦ c ^ l₁ : A[l₁ * l₂] → A[l₂]` proves
     `#A[l₁ * l₂] ≤ #A[l₁] * #A[l₂]` and `#A[p ^ k] ≤ (#A[p]) ^ k`, reducing `ClassGroupTorsionWith`
     from general exponents `l` to prime exponents `p`.

2. **Ellenberg–Venkatesh Coset-Packing Reflection Inequality and the `1 / (2 * l)` Single-Prime
   Exponent Barrier**
   (`ellenberg_venkatesh_coset_reflection_bound`,
    `classGroup_coset_reflection_bound`,
    `single_prime_reflection_exponent_barrier`,
    `single_prime_reflection_asymptotic_obstruction`):
   - Proves that for any finite subset `S ⊆ A` meeting every `A[l]`-coset in at most `r` elements
     (`∀ s₀ ∈ S, (S.filter (fun s => (s * s₀⁻¹) ^ l = 1)).card ≤ r`), double-counting `S × A[l]`
     under group multiplication yields `S.card * Nat.card {c : A // c ^ l = 1} ≤ r * Fintype.card A`
     (hence `S.card * #Cl(𝓞_K)[l] ≤ r * classNumber K`, [Ellenberg–Venkatesh 2007, Lemma 2.1]).
   - Proves the sharp quantitative threshold barrier `single_prime_reflection_exponent_barrier` and
     its asymptotic corollary `single_prime_reflection_asymptotic_obstruction`: whenever
     collision-freeness (`r = 1`) constrains the norm cutoff `Y ≥ 1` by `Y ^ (2 * l) ≤ Δ` and
     `M ≤ Y` prime classes are packed (`0 < M`), the resulting upper bound `h / M` cannot drop
     below `h * Δ ^ (-1 / (2 * l))` — so at the Minkowski/Brauer–Siegel scale `h ≥ c₀ * Δ ^ (1 / 2)`
     it satisfies `h / M ≥ c₀ * Δ ^ (1 / 2 - 1 / (2 * l))` (for `l = 3`, exponent `1 / 3`),
     strictly exceeding `C * Δ ^ (1 / (g + 1))` for all sufficiently large `Δ` whenever
     `1 / (g + 1) < 1 / 2 - 1 / (2 * l)` (e.g. `l = 3, g ≥ 3`), even under full
     `ExtendedRiemannHypothesis` split-prime supply.

3. **Klüners' `C₃ ≀ C₂ ≤ S₆` Minimum Nonidentity Cycle Index `2` and Strong-vs-Weak Malle
   Logarithmic Slack Dichotomy**
   (`klunersWreathSubgroup`,
    `kluners_wreath_generators_cycle_indices`,
    `kluners_wreath_subgroup_min_cycle_index`,
    `strong_vs_weak_malle_log_dichotomy`):
   - Defines Klüners' counterexample subgroup `klunersWreathSubgroup = Subgroup.closure {klunersThreeCycle, klunersBlockSwap}`
     (`C₃ ≀ C₂ ≤ S₆`, [Klüners 2005]), computes the exact permutation cycle indices `2` and `3` on
     its generators `(0 1 2)` and `(0 3)(1 4)(2 5)`, and proves `2 ≤ permCycleIndex π` for every
     nonidentity element `π ∈ klunersWreathSubgroup`, certifying minimum nonidentity index `a = 2`
     across the entire generated subgroup.
   - Proves that no pure-power bound `C * X ^ (1 / a)` can dominate `X ^ (1 / a) * log X` on
     `X ≥ 1`, whereas Alpöge's weak-Malle `+ 1 / (g + 1)` exponent slack in `ClassGroupsAndFields`
     universally absorbs `X ^ (1 / a) * log X ≤ (g + 1) * X ^ (1 / a + 1 / (g + 1))` for all `X ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ClassGroupsMalleFieldCounting

open NumberField
open scoped BigOperators Classical

noncomputable section

section AbelianTorsionFiltration

/-- The `l`-th power endomorphism `c ↦ c ^ l` of a commutative group `A`. -/
def powMonoidEnd (A : Type*) [CommGroup A] (l : ℕ) : A →* A where
  toFun c := c ^ l
  map_one' := one_pow l
  map_mul' a b := mul_pow a b l

/-- The `l`-torsion subgroup `{c : A | c ^ l = 1}` of a commutative group `A`. -/
def torsionSubgroup (A : Type*) [CommGroup A] (l : ℕ) : Subgroup A :=
  (powMonoidEnd A l).ker

theorem mem_torsionSubgroup_iff {A : Type*} [CommGroup A] (l : ℕ) (c : A) :
    c ∈ torsionSubgroup A l ↔ c ^ l = 1 :=
  Iff.rfl

/-- Lagrange divisibility: in any finite commutative group `A`,
`Nat.card {c : A // c ^ l = 1} ∣ Fintype.card A`. -/
theorem card_torsion_dvd_card (A : Type*) [CommGroup A] [Fintype A] (l : ℕ) :
    Nat.card {c : A // c ^ l = 1} ∣ Fintype.card A := by
  have heq : Nat.card {c : A // c ^ l = 1} = Nat.card ↥(torsionSubgroup A l) := rfl
  rw [heq, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card (torsionSubgroup A l)

private lemma eq_one_of_pow_coprime {A : Type*} [CommGroup A] {c : A} {l₁ l₂ : ℕ}
    (hcop : Nat.Coprime l₁ l₂) (h1 : c ^ l₁ = 1) (h2 : c ^ l₂ = 1) :
    c = 1 := by
  have hbez : (Nat.gcd l₁ l₂ : ℤ) = (l₁ : ℤ) * Nat.gcdA l₁ l₂ + (l₂ : ℤ) * Nat.gcdB l₁ l₂ :=
    Nat.gcd_eq_gcd_ab l₁ l₂
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hz1 : c ^ (l₁ : ℤ) = 1 := by simpa using h1
  have hz2 : c ^ (l₂ : ℤ) = 1 := by simpa using h2
  calc c = c ^ (1 : ℤ) := (zpow_one c).symm
    _ = c ^ ((l₁ : ℤ) * Nat.gcdA l₁ l₂ + (l₂ : ℤ) * Nat.gcdB l₁ l₂) := by rw [← hbez]
    _ = (c ^ (l₁ : ℤ)) ^ Nat.gcdA l₁ l₂ * (c ^ (l₂ : ℤ)) ^ Nat.gcdB l₁ l₂ := by
        rw [zpow_add, zpow_mul, zpow_mul]
    _ = 1 := by rw [hz1, hz2, one_zpow, one_zpow, mul_one]

/-- If `Nat.Coprime l (Fintype.card A)`, then `A[l]` is trivial (`Nat.card {c : A // c ^ l = 1} = 1`). -/
theorem card_torsion_eq_one_of_coprime (A : Type*) [CommGroup A] [Fintype A] {l : ℕ}
    (hcop : Nat.Coprime l (Fintype.card A)) :
    Nat.card {c : A // c ^ l = 1} = 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  exact ⟨⟨1, one_pow l⟩, fun x => Subtype.ext (eq_one_of_pow_coprime hcop x.2 pow_card_eq_one)⟩

/-- **Chinese Remainder Multiplicativity of Abelian Torsion**:
for coprime `l₁, l₂ : ℕ` in any commutative group `A`,
`{c : A // c ^ (l₁ * l₂) = 1} ≃ ({c : A // c ^ l₁ = 1} × {c : A // c ^ l₂ = 1})`, and when `A`
is finite, `Nat.card {c : A // c ^ (l₁ * l₂) = 1} = Nat.card {c : A // c ^ l₁ = 1} * Nat.card {c : A // c ^ l₂ = 1}`. -/
theorem card_torsion_mul_of_coprime (A : Type*) [CommGroup A] [Fintype A] {l₁ l₂ : ℕ}
    (hcop : Nat.Coprime l₁ l₂) :
    Nat.card {c : A // c ^ (l₁ * l₂) = 1} =
      Nat.card {c : A // c ^ l₁ = 1} * Nat.card {c : A // c ^ l₂ = 1} := by
  let u : ℤ := Nat.gcdA l₁ l₂
  let v : ℤ := Nat.gcdB l₁ l₂
  have hbez : (1 : ℤ) = (l₁ : ℤ) * u + (l₂ : ℤ) * v := by
    have h := Nat.gcd_eq_gcd_ab l₁ l₂
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  let mulMap : ({c : A // c ^ l₁ = 1} × {c : A // c ^ l₂ = 1}) → {c : A // c ^ (l₁ * l₂) = 1} :=
    fun xy =>
      ⟨xy.1.1 * xy.2.1, by
        rw [mul_pow, pow_mul, xy.1.2, one_pow, one_mul, mul_comm l₁ l₂, pow_mul, xy.2.2, one_pow]⟩
  have hbij : Function.Bijective mulMap := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
      have hval : x₁.1 * y₁.1 = x₂.1 * y₂.1 := congrArg Subtype.val heq
      let z : A := x₁.1 * (x₂.1)⁻¹
      have hz_eq : z = y₂.1 * (y₁.1)⁻¹ := by
        dsimp [z]
        calc x₁.1 * (x₂.1)⁻¹
            = (x₁.1 * y₁.1) * (y₁.1)⁻¹ * (x₂.1)⁻¹ := by
                rw [mul_assoc x₁.1 y₁.1 (y₁.1)⁻¹, mul_inv_cancel, mul_one]
          _ = (x₂.1 * y₂.1) * (y₁.1)⁻¹ * (x₂.1)⁻¹ := by rw [hval]
          _ = y₂.1 * (y₁.1)⁻¹ := by
              rw [mul_comm x₂.1 y₂.1, mul_assoc y₂.1 x₂.1 (y₁.1)⁻¹,
                mul_comm x₂.1 (y₁.1)⁻¹, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      have hz1 : z ^ l₁ = 1 := by
        dsimp [z]
        rw [mul_pow, inv_pow, x₁.2, x₂.2, inv_one, mul_one]
      have hz2 : z ^ l₂ = 1 := by
        rw [hz_eq, mul_pow, inv_pow, y₂.2, y₁.2, inv_one, mul_one]
      have hz_one : z = 1 := eq_one_of_pow_coprime hcop hz1 hz2
      have hx_eq : x₁ = x₂ := Subtype.ext (mul_inv_eq_one.mp hz_one)
      have hy_eq : y₁ = y₂ := Subtype.ext (mul_inv_eq_one.mp (hz_eq.symm.trans hz_one)).symm
      exact Prod.ext hx_eq hy_eq
    · intro c
      have hcl : c.1 ^ ((l₁ * l₂ : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast]
        exact c.2
      let x : A := c.1 ^ ((l₂ : ℤ) * v)
      let y : A := c.1 ^ ((l₁ : ℤ) * u)
      have hx1 : x ^ l₁ = 1 := by
        have hx_z : x ^ (l₁ : ℤ) = 1 := by
          dsimp [x]
          calc (c.1 ^ ((l₂ : ℤ) * v)) ^ (l₁ : ℤ)
              = c.1 ^ (((l₁ : ℤ) * (l₂ : ℤ)) * v) := by
                rw [← zpow_mul]
                congr 1
                ring
            _ = (c.1 ^ ((l₁ * l₂ : ℕ) : ℤ)) ^ v := by
                rw [Nat.cast_mul, zpow_mul]
            _ = 1 := by rw [hcl, one_zpow]
        simpa using hx_z
      have hy2 : y ^ l₂ = 1 := by
        have hy_z : y ^ (l₂ : ℤ) = 1 := by
          dsimp [y]
          calc (c.1 ^ ((l₁ : ℤ) * u)) ^ (l₂ : ℤ)
              = c.1 ^ (((l₁ : ℤ) * (l₂ : ℤ)) * u) := by
                rw [← zpow_mul]
                congr 1
                ring
            _ = (c.1 ^ ((l₁ * l₂ : ℕ) : ℤ)) ^ u := by
                rw [Nat.cast_mul, zpow_mul]
            _ = 1 := by rw [hcl, one_zpow]
        simpa using hy_z
      refine ⟨(⟨x, hx1⟩, ⟨y, hy2⟩), Subtype.ext ?_⟩
      dsimp [mulMap, x, y]
      rw [← zpow_add]
      have hexp : (l₂ : ℤ) * v + (l₁ : ℤ) * u = 1 := by linarith [hbez]
      rw [hexp, zpow_one]
  let e := Equiv.ofBijective mulMap hbij
  rw [← Nat.card_congr e, Nat.card_prod]

/-- **General Submultiplicativity of Abelian Torsion**:
for arbitrary `l₁, l₂ : ℕ` in any finite commutative group `A`,
`Nat.card {c : A // c ^ (l₁ * l₂) = 1} ≤ Nat.card {c : A // c ^ l₁ = 1} * Nat.card {c : A // c ^ l₂ = 1}`. -/
theorem card_torsion_mul_le (A : Type*) [CommGroup A] [Fintype A] (l₁ l₂ : ℕ) :
    Nat.card {c : A // c ^ (l₁ * l₂) = 1} ≤
      Nat.card {c : A // c ^ l₁ = 1} * Nat.card {c : A // c ^ l₂ = 1} := by
  let T₁ : Finset A := Finset.univ.filter (fun c : A => c ^ l₁ = 1)
  let T₂ : Finset A := Finset.univ.filter (fun d : A => d ^ l₂ = 1)
  let T₁₂ : Finset A := Finset.univ.filter (fun c : A => c ^ (l₁ * l₂) = 1)
  have hcard1 : Nat.card {c : A // c ^ l₁ = 1} = T₁.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcard2 : Nat.card {c : A // c ^ l₂ = 1} = T₂.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcard12 : Nat.card {c : A // c ^ (l₁ * l₂) = 1} = T₁₂.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard1, hcard2, hcard12, mul_comm]
  have hmaps : ∀ c ∈ T₁₂, c ^ l₁ ∈ T₂ := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul]
    exact (Finset.mem_filter.mp hc).2
  have hfib : ∀ d ∈ T₂, (T₁₂.filter (fun c => c ^ l₁ = d)).card ≤ T₁.card := by
    intro d _
    by_cases hne : (T₁₂.filter (fun c => c ^ l₁ = d)).Nonempty
    · obtain ⟨c₀, hc₀⟩ := hne
      have hc₀_eq : c₀ ^ l₁ = d := (Finset.mem_filter.mp hc₀).2
      refine Finset.card_le_card_of_injOn (fun c => c * c₀⁻¹) ?_ ?_
      · intro c hc
        have hc_eq : c ^ l₁ = d := (Finset.mem_filter.mp hc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [mul_pow, inv_pow, hc_eq, hc₀_eq, mul_inv_cancel]
      · intro a _ b _ hab
        exact mul_right_cancel hab
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hpart : T₁₂.card = ∑ d ∈ T₂, (T₁₂.filter (fun c => c ^ l₁ = d)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart]
  calc ∑ d ∈ T₂, (T₁₂.filter (fun c => c ^ l₁ = d)).card
      ≤ ∑ _d ∈ T₂, T₁.card := Finset.sum_le_sum hfib
    _ = T₂.card * T₁.card := by rw [Finset.sum_const, smul_eq_mul]

/-- **Prime-Power Torsion Filtration**:
for every `p, k : ℕ` in any finite commutative group `A`,
`Nat.card {c : A // c ^ (p ^ k) = 1} ≤ (Nat.card {c : A // c ^ p = 1}) ^ k`. -/
theorem card_torsion_pow_le (A : Type*) [CommGroup A] [Fintype A] (p k : ℕ) :
    Nat.card {c : A // c ^ (p ^ k) = 1} ≤ (Nat.card {c : A // c ^ p = 1}) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    have h1 : Nat.card {c : A // c ^ 1 = 1} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨⟨1, pow_one 1⟩, fun x => Subtype.ext ((pow_one x.1).symm.trans x.2)⟩
    rw [h1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (card_torsion_mul_le A (p ^ k) p) (Nat.mul_le_mul_right _ ih)

/-- Instantiation of the torsion subgroup divisibility, CRT multiplicativity, and prime-power
filtration directly to `ClassGroup (𝓞 K)` of an arbitrary number field `K`. -/
theorem classGroup_torsion_structure (K : Type*) [Field K] [NumberField K] :
    (∀ l : ℕ, Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ∣ NumberField.classNumber K) ∧
    (∀ l : ℕ, Nat.Coprime l (NumberField.classNumber K) →
      Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} = 1) ∧
    (∀ l₁ l₂ : ℕ, Nat.Coprime l₁ l₂ →
      Nat.card {c : ClassGroup (𝓞 K) // c ^ (l₁ * l₂) = 1} =
        Nat.card {c : ClassGroup (𝓞 K) // c ^ l₁ = 1} *
          Nat.card {c : ClassGroup (𝓞 K) // c ^ l₂ = 1}) ∧
    (∀ p k : ℕ,
      Nat.card {c : ClassGroup (𝓞 K) // c ^ (p ^ k) = 1} ≤
        (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1}) ^ k) :=
  ⟨card_torsion_dvd_card (ClassGroup (𝓞 K)),
   fun _ hcop => card_torsion_eq_one_of_coprime (ClassGroup (𝓞 K)) hcop,
   fun _ _ hcop => card_torsion_mul_of_coprime (ClassGroup (𝓞 K)) hcop,
   card_torsion_pow_le (ClassGroup (𝓞 K))⟩

end AbelianTorsionFiltration

section EllenbergVenkateshReflectionAndBarrier

/-- **Ellenberg–Venkatesh Coset-Packing Reflection Bound**:
in any finite commutative group `A`, if a finite test set `S : Finset A` meets each coset of `A[l]`
in at most `r` elements (`∀ s₀ ∈ S, (S.filter (fun s => (s * s₀⁻¹) ^ l = 1)).card ≤ r`), then
`S.card * Nat.card {c : A // c ^ l = 1} ≤ r * Fintype.card A`. -/
theorem ellenberg_venkatesh_coset_reflection_bound {A : Type*} [CommGroup A] [Fintype A]
    (S : Finset A) (l r : ℕ)
    (hcoset : ∀ s₀ ∈ S, (S.filter (fun s => (s * s₀⁻¹) ^ l = 1)).card ≤ r) :
    S.card * Nat.card {c : A // c ^ l = 1} ≤ r * Fintype.card A := by
  let T : Finset A := Finset.univ.filter (fun t : A => t ^ l = 1)
  have hT_card : Nat.card {c : A // c ^ l = 1} = T.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hT_card, ← Finset.card_product]
  let P : Finset (A × A) := S ×ˢ T
  have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ (Finset.univ : Finset A) := fun _ _ => Finset.mem_univ _
  have hpart : P.card = ∑ a ∈ (Finset.univ : Finset A), (P.filter (fun p => p.1 * p.2 = a)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ a ∈ (Finset.univ : Finset A), (P.filter (fun p => p.1 * p.2 = a)).card ≤ r := by
    intro a _
    by_cases hne : (P.filter (fun p => p.1 * p.2 = a)).Nonempty
    · obtain ⟨⟨s₀, t₀⟩, hp₀⟩ := hne
      obtain ⟨hst₀, heq₀⟩ := Finset.mem_filter.mp hp₀
      obtain ⟨hs₀, ht₀⟩ := Finset.mem_product.mp hst₀
      have ht₀_pow : t₀ ^ l = 1 := (Finset.mem_filter.mp ht₀).2
      have hcard_le :
          (P.filter (fun p => p.1 * p.2 = a)).card ≤
            (S.filter (fun s => (s * s₀⁻¹) ^ l = 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · rintro ⟨s, t⟩ hp
          obtain ⟨hst, heq⟩ := Finset.mem_filter.mp hp
          obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
          have ht_pow : t ^ l = 1 := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨hs, ?_⟩
          have hrel : s * s₀⁻¹ = t₀ * t⁻¹ := by
            have h1 : s * t = s₀ * t₀ := heq.trans heq₀.symm
            calc s * s₀⁻¹
                = (s * t) * t⁻¹ * s₀⁻¹ := by
                  rw [mul_assoc s t t⁻¹, mul_inv_cancel, mul_one]
              _ = (s₀ * t₀) * t⁻¹ * s₀⁻¹ := by rw [h1]
              _ = t₀ * t⁻¹ := by
                  rw [mul_comm s₀ t₀, mul_assoc, mul_assoc, mul_comm t⁻¹ s₀⁻¹,
                    ← mul_assoc s₀, mul_inv_cancel, one_mul]
          rw [hrel, mul_pow, inv_pow, ht₀_pow, ht_pow, inv_one, mul_one]
        · rintro ⟨s₁, t₁⟩ hp₁ ⟨s₂, t₂⟩ hp₂ hs_eq
          dsimp at hs_eq
          have heq₁ : s₁ * t₁ = a := (Finset.mem_filter.mp hp₁).2
          have heq₂ : s₂ * t₂ = a := (Finset.mem_filter.mp hp₂).2
          subst hs_eq
          have ht_eq : t₁ = t₂ := mul_left_cancel (heq₁.trans heq₂.symm)
          exact Prod.ext rfl ht_eq
      exact le_trans hcard_le (hcoset s₀ hs₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le r
  rw [hpart]
  calc ∑ a ∈ (Finset.univ : Finset A), (P.filter (fun p => p.1 * p.2 = a)).card
      ≤ ∑ _a ∈ (Finset.univ : Finset A), r := Finset.sum_le_sum hfib
    _ = r * Fintype.card A := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Specialization of `ellenberg_venkatesh_coset_reflection_bound` to `ClassGroup (𝓞 K)`. -/
theorem classGroup_coset_reflection_bound {K : Type*} [Field K] [NumberField K]
    (S : Finset (ClassGroup (𝓞 K))) (l r : ℕ)
    (hcoset : ∀ s₀ ∈ S, (S.filter (fun s => (s * s₀⁻¹) ^ l = 1)).card ≤ r) :
    S.card * Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ r * NumberField.classNumber K :=
  ellenberg_venkatesh_coset_reflection_bound S l r hcoset

/-- **Single-Prime Coset-Packing `1 / (2 * l)` Exponent Barrier**:
for any discriminant scale `1 ≤ Δ`, torsion exponent `1 ≤ l`, class-number scale `0 < h`, and
collision-free norm cutoff `1 ≤ Y` with `Y ^ (2 * l) ≤ Δ` packing `0 < M ≤ Y` prime classes, the
coset-reflection upper bound `h / M` satisfies `h * Δ ^ (-(1 / (2 * l : ℝ))) ≤ h / M`; in
particular, at the Brauer–Siegel scale `c₀ * Δ ^ (1 / 2 : ℝ) ≤ h` (`0 < c₀`), it is bounded below
by `c₀ * Δ ^ (1 / 2 - 1 / (2 * l : ℝ))`, strictly exceeding `C * Δ ^ (1 / (g + 1 : ℝ))` for
arbitrarily large `Δ` whenever `1 / (g + 1 : ℝ) < 1 / 2 - 1 / (2 * l : ℝ)`. -/
theorem single_prime_reflection_exponent_barrier {Δ h M Y c₀ : ℝ} {l : ℕ}
    (hΔ : 1 ≤ Δ) (hl : 1 ≤ l) (hh : 0 < h) (hM_pos : 0 < M) (hMY : M ≤ Y)
    (hY_collision : Y ^ (2 * l) ≤ Δ) (_hc₀ : 0 < c₀)
    (hBS : c₀ * Δ ^ (1 / 2 : ℝ) ≤ h) :
    h * Δ ^ (-(1 / (2 * (l : ℝ)))) ≤ h / M ∧
    c₀ * Δ ^ ((1 / 2 : ℝ) - 1 / (2 * (l : ℝ))) ≤ h / M := by
  have hY_pos : 0 < Y := lt_of_lt_of_le hM_pos hMY
  have h2l_pos : (0 : ℝ) < 2 * (l : ℝ) := by
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hY_le_rpow : Y ≤ Δ ^ (1 / (2 * (l : ℝ))) := by
    have hrpow :=
      Real.rpow_le_rpow (by positivity) hY_collision (by positivity : (0 : ℝ) ≤ 1 / (2 * (l : ℝ)))
    have hlhs : (Y ^ (2 * l)) ^ (1 / (2 * (l : ℝ))) = Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hY_pos)]
      have hexp : ((2 * l : ℕ) : ℝ) * (1 / (2 * (l : ℝ))) = 1 := by
        push_cast
        exact mul_one_div_cancel (ne_of_gt h2l_pos)
      rw [hexp, Real.rpow_one]
    rwa [hlhs] at hrpow
  have hM_le_rpow : M ≤ Δ ^ (1 / (2 * (l : ℝ))) := le_trans hMY hY_le_rpow
  have hΔ_pos : 0 < Δ := by linarith
  have hinv_le : Δ ^ (-(1 / (2 * (l : ℝ)))) ≤ M⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hΔ_pos)]
    exact inv_anti₀ hM_pos hM_le_rpow
  have hfirst : h * Δ ^ (-(1 / (2 * (l : ℝ)))) ≤ h / M := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_le (le_of_lt hh)
  refine ⟨hfirst, ?_⟩
  have hsecond :
      c₀ * Δ ^ ((1 / 2 : ℝ) - 1 / (2 * (l : ℝ))) ≤ h * Δ ^ (-(1 / (2 * (l : ℝ)))) := by
    rw [sub_eq_add_neg, Real.rpow_add hΔ_pos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBS (by positivity)
  exact le_trans hsecond hfirst

/-- **Asymptotic Single-Prime Reflection Obstruction**:
under the strict exponent inequality `1 / ((g : ℝ) + 1) < 1 / 2 - 1 / (2 * (l : ℝ))` (with
`1 ≤ l`, `0 < c₀`, `0 < C`), there exists an explicit threshold `Δ₀ ≥ 1` such that for every
`Δ ≥ Δ₀` and every `h, M, Y : ℝ` satisfying `0 < h`, `0 < M`, `M ≤ Y`, `Y ^ (2 * l) ≤ Δ`, and
`c₀ * Δ ^ (1 / 2 : ℝ) ≤ h`, the single-prime coset-reflection bound strictly exceeds the target
power bound: `C * Δ ^ (1 / ((g : ℝ) + 1)) < h / M`. -/
theorem single_prime_reflection_asymptotic_obstruction {c₀ C : ℝ} {l g : ℕ}
    (hl : 1 ≤ l) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hexp : 1 / ((g : ℝ) + 1) < (1 / 2 : ℝ) - 1 / (2 * (l : ℝ))) :
    ∃ Δ₀ : ℝ, 1 ≤ Δ₀ ∧ ∀ ⦃Δ h M Y : ℝ⦄, Δ₀ ≤ Δ →
      0 < h → 0 < M → M ≤ Y → Y ^ (2 * l) ≤ Δ → c₀ * Δ ^ (1 / 2 : ℝ) ≤ h →
        C * Δ ^ (1 / ((g : ℝ) + 1)) < h / M := by
  let δ : ℝ := ((1 / 2 : ℝ) - 1 / (2 * (l : ℝ))) - 1 / ((g : ℝ) + 1)
  have hδ_pos : 0 < δ := sub_pos.mpr hexp
  let A : ℝ := C / c₀ + 1
  have hA_gt1 : 1 < A := by
    dsimp [A]
    have : 0 < C / c₀ := div_pos hC hc₀
    linarith
  have hA_pos : 0 < A := by linarith
  let Δ₀ : ℝ := A ^ (1 / δ)
  have hΔ₀_ge1 : 1 ≤ Δ₀ := Real.one_le_rpow (le_of_lt hA_gt1) (by positivity)
  refine ⟨Δ₀, hΔ₀_ge1, ?_⟩
  intro Δ h M Y hΔ₀ hh hM_pos hMY hY_collision hBS
  have hΔ_ge1 : 1 ≤ Δ := le_trans hΔ₀_ge1 hΔ₀
  have hΔ_pos : 0 < Δ := by linarith
  have hbar :=
    (single_prime_reflection_exponent_barrier hΔ_ge1 hl hh hM_pos hMY hY_collision hc₀ hBS).2
  have hΔ_δ_ge : A ≤ Δ ^ δ := by
    have hrpow := Real.rpow_le_rpow (by linarith) hΔ₀ (le_of_lt hδ_pos)
    have hlhs : Δ₀ ^ δ = A := by
      dsimp [Δ₀]
      rw [← Real.rpow_mul (le_of_lt hA_pos), one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one]
    rwa [hlhs] at hrpow
  have hc₀_gt : C < c₀ * Δ ^ δ := by
    have hmul : c₀ * A ≤ c₀ * Δ ^ δ := mul_le_mul_of_nonneg_left hΔ_δ_ge (le_of_lt hc₀)
    have hc₀A : c₀ * A = C + c₀ := by
      dsimp [A]
      rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hc₀)]
    linarith
  have hrpow_pos : 0 < Δ ^ (1 / ((g : ℝ) + 1)) := Real.rpow_pos_of_pos hΔ_pos _
  have hstrict : C * Δ ^ (1 / ((g : ℝ) + 1)) < c₀ * Δ ^ ((1 / 2 : ℝ) - 1 / (2 * (l : ℝ))) := by
    calc C * Δ ^ (1 / ((g : ℝ) + 1))
        < (c₀ * Δ ^ δ) * Δ ^ (1 / ((g : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right hc₀_gt hrpow_pos
      _ = c₀ * (Δ ^ δ * Δ ^ (1 / ((g : ℝ) + 1))) := by ring
      _ = c₀ * Δ ^ (δ + 1 / ((g : ℝ) + 1)) := by rw [← Real.rpow_add hΔ_pos]
      _ = c₀ * Δ ^ ((1 / 2 : ℝ) - 1 / (2 * (l : ℝ))) := by
          congr 2
          dsimp [δ]
          ring
  exact lt_of_lt_of_le hstrict hbar

end EllenbergVenkateshReflectionAndBarrier

section KlunersWreathAndLogarithmicSlack

/-- `3`-cycle generator `(0 1 2)` of the base `C₃ × C₃` inside Klüners' wreath group
`C₃ ≀ C₂ ≤ Equiv.Perm (Fin 6)`. -/
def klunersThreeCycle : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- Block-swapping involution `(0 3)(1 4)(2 5)` of Klüners' wreath group
`C₃ ≀ C₂ ≤ Equiv.Perm (Fin 6)`. -/
def klunersBlockSwap : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

/-- Klüners' counterexample subgroup `C₃ ≀ C₂ ≤ Equiv.Perm (Fin 6)` generated by `(0 1 2)` and
`(0 3)(1 4)(2 5)`. -/
def klunersWreathSubgroup : Subgroup (Equiv.Perm (Fin 6)) :=
  Subgroup.closure ({klunersThreeCycle, klunersBlockSwap} : Set (Equiv.Perm (Fin 6)))

/-- Exact Malle permutation indices on Klüners' `C₃ ≀ C₂ ≤ S₆` generators:
`(0 1 2)` has index `2` and `(0 3)(1 4)(2 5)` has index `3`. -/
theorem kluners_wreath_generators_cycle_indices :
    klunersThreeCycle ≠ 1 ∧
    permCycleIndex klunersThreeCycle = 2 ∧
    klunersBlockSwap ≠ 1 ∧
    permCycleIndex klunersBlockSwap = 3 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private def klunersTriplesList : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2), (1, 2, 0), (2, 0, 1), (3, 4, 5), (4, 5, 3), (5, 3, 4)]

private def preservesKlunersTriplesBool (π : Equiv.Perm (Fin 6)) : Bool :=
  klunersTriplesList.all fun t => decide ((π t.1, π t.2.1, π t.2.2) ∈ klunersTriplesList)

private lemma preservesKlunersTriples_of_bool {π : Equiv.Perm (Fin 6)}
    (h : preservesKlunersTriplesBool π = true) :
    ∀ t ∈ klunersTriplesList, (π t.1, π t.2.1, π t.2.2) ∈ klunersTriplesList := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

private def preservesKlunersTriples (π : Equiv.Perm (Fin 6)) : Prop :=
  ∀ t ∈ klunersTriplesList, (π t.1, π t.2.1, π t.2.2) ∈ klunersTriplesList

private def klunersInvariantSubgroup : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {π | preservesKlunersTriples π ∧ preservesKlunersTriples π⁻¹}
  one_mem' := ⟨fun _ ht => ht, fun _ ht => by simpa using ht⟩
  mul_mem' {σ τ} hσ hτ :=
    ⟨fun t ht => hσ.1 _ (hτ.1 t ht),
     fun t ht => by
       simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
       exact hτ.2 _ (hσ.2 t ht)⟩
  inv_mem' {σ} hσ := ⟨hσ.2, by simpa using hσ.1⟩

private lemma klunersWreathSubgroup_le_invariant :
    klunersWreathSubgroup ≤ klunersInvariantSubgroup := by
  rw [klunersWreathSubgroup, Subgroup.closure_le]
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg2
  · exact ⟨preservesKlunersTriples_of_bool (by decide),
      preservesKlunersTriples_of_bool (by decide)⟩
  · rw [Set.mem_singleton_iff] at hg2
    subst hg2
    exact ⟨preservesKlunersTriples_of_bool (by decide),
      preservesKlunersTriples_of_bool (by decide)⟩

/-- **Minimum Nonidentity Cycle Index `2` Across Klüners' Whole Wreath Subgroup `C₃ ≀ C₂ ≤ S₆`**:
`klunersThreeCycle` belongs to `klunersWreathSubgroup` with nonidentity cycle index `2`, and
**every** nonidentity element `π ∈ klunersWreathSubgroup` satisfies `2 ≤ permCycleIndex π`
(so `∀ π ∈ klunersWreathSubgroup, permCycleIndex π = 0 ∨ 2 ≤ permCycleIndex π`). -/
theorem kluners_wreath_subgroup_min_cycle_index :
    (klunersThreeCycle ∈ klunersWreathSubgroup ∧
      klunersThreeCycle ≠ 1 ∧ permCycleIndex klunersThreeCycle = 2) ∧
    (∀ π ∈ klunersWreathSubgroup, π ≠ 1 → 2 ≤ permCycleIndex π) ∧
    (∀ π ∈ klunersWreathSubgroup, permCycleIndex π = 0 ∨ 2 ≤ permCycleIndex π) := by
  have hmem3 : klunersThreeCycle ∈ klunersWreathSubgroup :=
    Subgroup.subset_closure (by simp)
  have hgen := kluners_wreath_generators_cycle_indices
  have hmin : ∀ π ∈ klunersWreathSubgroup, π ≠ 1 → 2 ≤ permCycleIndex π := by
    intro π hπ hne
    have hinv := (klunersWreathSubgroup_le_invariant hπ).1
    have h012 : (π 0, π 1, π 2) ∈ klunersTriplesList :=
      hinv (0, 1, 2) (by decide)
    have h345 : (π 3, π 4, π 5) ∈ klunersTriplesList :=
      hinv (3, 4, 5) (by decide)
    have hsupp3 : 3 ≤ π.support.card := by
      by_cases hfix012 : (π 0, π 1, π 2) = (0, 1, 2)
      · have hnot345 : (π 3, π 4, π 5) ≠ (3, 4, 5) := by
          intro hfix345
          apply hne
          ext i
          have h0 : π 0 = 0 := by simpa using congrArg Prod.fst hfix012
          have h12 : (π 1, π 2) = (1, 2) := congrArg Prod.snd hfix012
          have h1 : π 1 = 1 := congrArg Prod.fst h12
          have h2 : π 2 = 2 := congrArg Prod.snd h12
          have h3 : π 3 = 3 := by simpa using congrArg Prod.fst hfix345
          have h45 : (π 4, π 5) = (4, 5) := congrArg Prod.snd hfix345
          have h4 : π 4 = 4 := congrArg Prod.fst h45
          have h5 : π 5 = 5 := congrArg Prod.snd h45
          fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
        have hmove345 : π 3 ≠ 3 ∧ π 4 ≠ 4 ∧ π 5 ≠ 5 := by
          simp only [klunersTriplesList, List.mem_cons, List.not_mem_nil, or_false] at h345
          rcases h345 with h | h | h | h | h | h
          · rcases Prod.mk.inj h with ⟨h3, h⟩
            rcases Prod.mk.inj h with ⟨h4, h5⟩
            omega
          · rcases Prod.mk.inj h with ⟨h3, h⟩
            rcases Prod.mk.inj h with ⟨h4, h5⟩
            omega
          · rcases Prod.mk.inj h with ⟨h3, h⟩
            rcases Prod.mk.inj h with ⟨h4, h5⟩
            omega
          · exact absurd h hnot345
          · rcases Prod.mk.inj h with ⟨h3, h⟩
            rcases Prod.mk.inj h with ⟨h4, h5⟩
            omega
          · rcases Prod.mk.inj h with ⟨h3, h⟩
            rcases Prod.mk.inj h with ⟨h4, h5⟩
            omega
        have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ π.support := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Equiv.Perm.mem_support]
          rcases hx with rfl | rfl | rfl
          · exact hmove345.1
          · exact hmove345.2.1
          · exact hmove345.2.2
        exact le_trans (by decide : 3 ≤ ({3, 4, 5} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
      · have hmove012 : π 0 ≠ 0 ∧ π 1 ≠ 1 ∧ π 2 ≠ 2 := by
          simp only [klunersTriplesList, List.mem_cons, List.not_mem_nil, or_false] at h012
          rcases h012 with h | h | h | h | h | h
          · exact absurd h hfix012
          · rcases Prod.mk.inj h with ⟨h0, h⟩
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            omega
          · rcases Prod.mk.inj h with ⟨h0, h⟩
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            omega
          · rcases Prod.mk.inj h with ⟨h0, h⟩
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            omega
          · rcases Prod.mk.inj h with ⟨h0, h⟩
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            omega
          · rcases Prod.mk.inj h with ⟨h0, h⟩
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            omega
        have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ π.support := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Equiv.Perm.mem_support]
          rcases hx with rfl | rfl | rfl
          · exact hmove012.1
          · exact hmove012.2.1
          · exact hmove012.2.2
        exact le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 6)).card) (Finset.card_le_card hsub)
    by_contra hlt
    have h0_ne : permCycleIndex π ≠ 0 := mt (permCycleIndex_eq_zero_iff π).mp hne
    have h1 : permCycleIndex π = 1 := by omega
    have hct : π.cycleType = {2} := (permCycleIndex_eq_one_iff_cycleType_two π).mp h1
    have hident := permCycleIndex_add_card_cycleType_eq_support π
    rw [h1, hct, Multiset.card_singleton] at hident
    omega
  refine ⟨⟨hmem3, hgen.1, hgen.2.1⟩, hmin, ?_⟩
  intro π hπ
  by_cases h1 : π = 1
  · exact Or.inl ((permCycleIndex_eq_zero_iff π).mpr h1)
  · exact Or.inr (hmin π hπ h1)

/-- **Strong-vs-Weak Malle Logarithmic Slack Dichotomy**:
1. (**Pure-power failure without `+ 1 / (g + 1)`**): for every `a > 0` and every constant `C > 0`,
   there exists `X ≥ 1` (`X = exp (C + 1)`) such that `C * X ^ (1 / a) < X ^ (1 / a) * log X`
   (so Klüners-type extra `log X` factors violate any pure `C * X ^ (1 / a)` upper bound);
2. (**Universal absorption by Alpöge's `+ 1 / (g + 1)` slack**): for every `a > 0`, every `g : ℕ`,
   and **every** `X ≥ 1`,
   `X ^ (1 / (a : ℝ)) * Real.log X ≤ (g + 1 : ℝ) * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ))`. -/
theorem strong_vs_weak_malle_log_dichotomy {a : ℕ} (_ha : 0 < a) (g : ℕ) :
    (∀ C : ℝ, 0 < C →
      ∃ X : ℝ, 1 ≤ X ∧ C * X ^ (1 / (a : ℝ)) < X ^ (1 / (a : ℝ)) * Real.log X) ∧
    (∀ X : ℝ, 1 ≤ X →
      X ^ (1 / (a : ℝ)) * Real.log X ≤
        ((g : ℝ) + 1) * X ^ (1 / (a : ℝ) + 1 / ((g : ℝ) + 1))) := by
  refine ⟨?_, ?_⟩
  · intro C hC
    let X : ℝ := Real.exp (C + 1)
    have hX_ge1 : 1 ≤ X := Real.one_le_exp (by linarith)
    have hX_pos : 0 < X := Real.exp_pos (C + 1)
    have hrpow_pos : 0 < X ^ (1 / (a : ℝ)) := Real.rpow_pos_of_pos hX_pos _
    refine ⟨X, hX_ge1, ?_⟩
    have hlog : Real.log X = C + 1 := Real.log_exp (C + 1)
    rw [hlog]
    nlinarith
  · intro X hX
    have hX_pos : 0 < X := by linarith
    let ε : ℝ := 1 / ((g : ℝ) + 1)
    have hu_pos : 0 < X ^ ε := Real.rpow_pos_of_pos hX_pos ε
    have hlog_u : Real.log (X ^ ε) ≤ X ^ ε - 1 := Real.log_le_sub_one_of_pos hu_pos
    rw [Real.log_rpow hX_pos] at hlog_u
    have hε_log : ε * Real.log X ≤ X ^ ε := by linarith
    have hg_pos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hlog_le : Real.log X ≤ ((g : ℝ) + 1) * X ^ ε := by
      have hmul := mul_le_mul_of_nonneg_left hε_log (le_of_lt hg_pos)
      have hcancel : ((g : ℝ) + 1) * (ε * Real.log X) = Real.log X := by
        dsimp [ε]
        field_simp [ne_of_gt hg_pos]
      rwa [hcancel] at hmul
    have hrpow_nonneg : 0 ≤ X ^ (1 / (a : ℝ)) := by positivity
    calc X ^ (1 / (a : ℝ)) * Real.log X
        ≤ X ^ (1 / (a : ℝ)) * (((g : ℝ) + 1) * X ^ ε) :=
          mul_le_mul_of_nonneg_left hlog_le hrpow_nonneg
      _ = ((g : ℝ) + 1) * (X ^ (1 / (a : ℝ)) * X ^ ε) := by ring
      _ = ((g : ℝ) + 1) * X ^ (1 / (a : ℝ) + 1 / ((g : ℝ) + 1)) := by
          rw [← Real.rpow_add hX_pos]

end KlunersWreathAndLogarithmicSlack

end

end TruthMines.ClassGroupsMalleFieldCounting
