module

public import Mathlib.GroupTheory.PGroup
public import TruthMines.Core.NumberTheory.Arith.Adelic.Often
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.IndexTwoCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NormalConjugation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Control
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.QuadraticBaseChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.PointModelChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.ShaFiniteness

/-!
# Tate–Shafarevich Base-Change Descent, Quadratic-Twist Splitting, and `2`-Power Ratio Theorem

Establishes unconditional base-change and quadratic-twist theorems for the Tate–Shafarevich group
`pointSha` across algebraic number fields `K ≤ L` in `IntermediateField ℚ ℂ`:

1. **Arbitrary Number-Field Base-Change Descent (`finite_pointSha_of_le`, `card_pointSha_le_of_le`)**:
   Across *any* finite extension `hFL : F ≤ L` of number fields (Galois or non-Galois), continuous
   corestriction shows that `ker(Ш(W/F) → Ш(W/L))` is annihilated by `[L : F]` (hence injective on
   all torsion prime to `[L : F]` and bounded by `#Ш(W/F)[[L : F]] < ∞`). Consequently,
   `Finite (pointSha L (W.baseChange L))` unconditionally implies `Finite (pointSha F W)`.
2. **Quadratic Weil-Restriction `[2]`-Isogeny on `Ш` (`pointShaQuadraticSplit`, `pointShaQuadraticCombine`)**:
   For any quadratic extension `hKL : K ≤ L` (`[L : K] = 2`), elliptic curve `W / K` with short
   model `C • W = shortWeierstrassCurve A B`, and quadratic twist
   `W_tw = shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)`, explicit index-`2` Galois trace and
   twist transport yield homomorphisms
   `Φ : Ш(W/L) →+ Ш(W/K) × Ш(W_tw/K)` and `Ψ : Ш(W/K) × Ш(W_tw/K) →+ Ш(W/L)`
   satisfying `Φ ∘ Ψ = 2 • id` and `Ψ ∘ Φ = 2 • id` across all primes (including wild dyadic and
   archimedean places).
3. **Unconditional Quadratic `Ш`-Finiteness Equivalence, Odd-Primary Splitting, and `2`-Power Ratio**:
   - `finite_pointSha_quadraticBaseChange_iff`:
     `Finite (pointSha L (W.baseChange L)) ↔ Finite (pointSha K W) ∧ Finite (pointSha K W_tw)`.
   - `pointShaN_quadraticBaseChange_odd_equiv` & `card_pointShaN_quadraticBaseChange_of_odd`:
     `Ш(W/L)[m] ≃+ Ш(W/K)[m] × Ш(W_tw/K)[m]` for every odd `m ≥ 1`.
   - `pointShaPrimary_quadraticBaseChange_odd_equiv`:
     `Ш(W/L)[p^∞] ≃+ Ш(W/K)[p^∞] × Ш(W_tw/K)[p^∞]` for every odd prime `p`.
   - `exists_two_pow_card_pointSha_quadraticBaseChange`:
     whenever `Ш(W/K)` and `Ш(W_tw/K)` are finite, there exist `a, b : ℕ` such that
     `2 ^ a * #Ш(W/L) = 2 ^ b * (#Ш(W/K) * #Ш(W_tw/K))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open CategoryTheory groupCohomology Module WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NormalConjugation
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical WeierstrassCurve.Affine

/-! ## Section 1: Abstract `[2]`-Isogeny Splitting on Torsion Abelian Groups -/

section TwoIsogenyGroupAlgebra

/-- If `Φ : M₁ →+ M₂` and `Ψ : M₂ →+ M₁` satisfy `Φ ∘ Ψ = 2 • id` and `Ψ ∘ Φ = 2 • id`, then for
every odd `m : ℕ` they induce an additive equivalence on `m`-torsion subgroups. -/
def torsionBy_odd_equiv_of_two_isogeny {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (Φ : M₁ →+ M₂) (Ψ : M₂ →+ M₁)
    (hΦΨ : ∀ x : M₂, Φ (Ψ x) = (2 : ℕ) • x)
    (hΨΦ : ∀ y : M₁, Ψ (Φ y) = (2 : ℕ) • y)
    {m : ℕ} (hm : Odd m) :
    AddSubgroup.torsionBy M₁ (m : ℤ) ≃+ AddSubgroup.torsionBy M₂ (m : ℤ) := by
  let c : ℕ := (m + 1) / 2
  have hc2 : 2 * c = m + 1 := by
    obtain ⟨k, rfl⟩ := hm
    dsimp [c]
    omega
  have h_to (y : AddSubgroup.torsionBy M₁ (m : ℤ)) :
      c • Φ y.1 ∈ AddSubgroup.torsionBy M₂ (m : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    have hy : m • y.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp y.2
    rw [← mul_nsmul, mul_comm c m, mul_nsmul, ← map_nsmul, hy, map_zero, nsmul_zero]
  have h_inv (x : AddSubgroup.torsionBy M₂ (m : ℤ)) :
      Ψ x.1 ∈ AddSubgroup.torsionBy M₁ (m : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    have hx : m • x.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp x.2
    rw [← map_nsmul, hx, map_zero]
  refine
    { toFun := fun y ↦ ⟨c • Φ y.1, h_to y⟩
      invFun := fun x ↦ ⟨Ψ x.1, h_inv x⟩
      left_inv := fun y ↦ Subtype.ext <| by
        have hy : m • y.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp y.2
        change Ψ (c • Φ y.1) = y.1
        rw [map_nsmul, hΨΦ y.1, ← mul_nsmul, hc2, add_nsmul, hy, zero_add, one_nsmul]
      right_inv := fun x ↦ Subtype.ext <| by
        have hx : m • x.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp x.2
        change c • Φ (Ψ x.1) = x.1
        rw [hΦΨ x.1, ← mul_nsmul, hc2, add_nsmul, hx, zero_add, one_nsmul]
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change c • Φ (y₁.1 + y₂.1) = c • Φ y₁.1 + c • Φ y₂.1
        rw [map_add, nsmul_add] }

/-- If `Φ : M₁ →+ M₂` and `Ψ : M₂ →+ M₁` satisfy `Φ ∘ Ψ = 2 • id` and `Ψ ∘ Φ = 2 • id`, then for
every odd `p : ℕ` they induce an additive equivalence on `p`-primary torsion subgroups. -/
def primary_odd_equiv_of_two_isogeny {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (Φ : M₁ →+ M₂) (Ψ : M₂ →+ M₁)
    (hΦΨ : ∀ x : M₂, Φ (Ψ x) = (2 : ℕ) • x)
    (hΨΦ : ∀ y : M₁, Ψ (Φ y) = (2 : ℕ) • y)
    {p : ℕ} (hp : Odd p)
    (P₁ : AddSubgroup M₁) (hP₁ : ∀ y : M₁, y ∈ P₁ ↔ ∃ k : ℕ, (p ^ k) • y = 0)
    (P₂ : AddSubgroup M₂) (hP₂ : ∀ x : M₂, x ∈ P₂ ↔ ∃ k : ℕ, (p ^ k) • x = 0) :
    P₁ ≃+ P₂ := by
  let ψ_hom : P₂ →+ P₁ :=
    (Ψ.comp P₂.subtype).codRestrict P₁ fun x ↦ by
      obtain ⟨k, hk⟩ := (hP₂ x.1).mp x.2
      exact (hP₁ (Ψ x.1)).mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  have hbij : Function.Bijective ψ_hom := by
    refine ⟨fun x₁ x₂ h12 ↦ ?_, fun y ↦ ?_⟩
    · have hsub : Ψ (x₁ - x₂).1 = 0 := by
        have h' : Ψ x₁.1 = Ψ x₂.1 := congrArg (fun z : P₁ ↦ z.1) h12
        rw [AddSubgroup.coe_sub, map_sub, h', sub_self]
      obtain ⟨k, hk⟩ := (hP₂ (x₁ - x₂).1).mp (x₁ - x₂).2
      let c : ℕ := (p ^ k + 1) / 2
      have hc2 : 2 * c = p ^ k + 1 := by
        obtain ⟨m, hm⟩ := hp.pow (n := k)
        dsimp [c]
        omega
      have h0 : (x₁ - x₂).1 = 0 := by
        calc (x₁ - x₂).1
            = (p ^ k + 1) • (x₁ - x₂).1 := by rw [add_nsmul, hk, zero_add, one_nsmul]
          _ = (2 * c) • (x₁ - x₂).1 := by rw [hc2]
          _ = c • Φ (Ψ (x₁ - x₂).1) := by rw [mul_nsmul, hΦΨ]
          _ = 0 := by rw [hsub, map_zero, nsmul_zero]
      exact sub_eq_zero.mp (Subtype.ext h0)
    · obtain ⟨k, hk⟩ := (hP₁ y.1).mp y.2
      let c : ℕ := (p ^ k + 1) / 2
      have hc2 : 2 * c = p ^ k + 1 := by
        obtain ⟨m, hm⟩ := hp.pow (n := k)
        dsimp [c]
        omega
      have hx_mem : c • Φ y.1 ∈ P₂ :=
        (hP₂ _).mpr ⟨k, by
          rw [← mul_nsmul, mul_comm c (p ^ k), mul_nsmul, ← map_nsmul, hk, map_zero, nsmul_zero]⟩
      refine ⟨⟨c • Φ y.1, hx_mem⟩, Subtype.ext ?_⟩
      change Ψ (c • Φ y.1) = y.1
      rw [map_nsmul, hΨΦ y.1, ← mul_nsmul, hc2, add_nsmul, hk, zero_add, one_nsmul]
  exact (AddEquiv.ofBijective ψ_hom hbij).symm

/-- Coprime Chinese-Remainder decomposition `G ≃+ G[a] × G[b]` of an abelian group killed by `a * b`
whenever `Nat.Coprime a b`. -/
def addGroupEquivTorsionByProd {G : Type*} [AddCommGroup G] {a b : ℕ}
    (hcop : Nat.Coprime a b) (hkill : ∀ g : G, (a * b) • g = 0) :
    G ≃+ AddSubgroup.torsionBy G (a : ℤ) × AddSubgroup.torsionBy G (b : ℤ) := by
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := hcop.isCoprime
  let u : ℤ := Classical.choose hcopZ
  let v : ℤ := Classical.choose (Classical.choose_spec hcopZ)
  have huv : u * (a : ℤ) + v * (b : ℤ) = 1 :=
    Classical.choose_spec (Classical.choose_spec hcopZ)
  have hkillZ (g : G) : ((a : ℤ) * (b : ℤ)) • g = 0 := by
    have h1 : (((a * b : ℕ) : ℤ)) • g = 0 := by simpa only [natCast_zsmul] using hkill g
    simpa only [Nat.cast_mul] using h1
  have h_fst (g : G) : (v * (b : ℤ)) • g ∈ AddSubgroup.torsionBy G (a : ℤ) := by
    change (a : ℤ) • ((v * (b : ℤ)) • g) = 0
    rw [← mul_smul, show (a : ℤ) * (v * (b : ℤ)) = v * ((a : ℤ) * (b : ℤ)) by ring,
      mul_smul, hkillZ g, smul_zero]
  have h_snd (g : G) : (u * (a : ℤ)) • g ∈ AddSubgroup.torsionBy G (b : ℤ) := by
    change (b : ℤ) • ((u * (a : ℤ)) • g) = 0
    rw [← mul_smul, show (b : ℤ) * (u * (a : ℤ)) = u * ((a : ℤ) * (b : ℤ)) by ring,
      mul_smul, hkillZ g, smul_zero]
  refine
    { toFun := fun g ↦ (⟨(v * (b : ℤ)) • g, h_fst g⟩, ⟨(u * (a : ℤ)) • g, h_snd g⟩)
      invFun := fun xy ↦ xy.1.1 + xy.2.1
      left_inv := fun g ↦ by
        change (v * (b : ℤ)) • g + (u * (a : ℤ)) • g = g
        rw [← add_smul, show v * (b : ℤ) + u * (a : ℤ) = u * (a : ℤ) + v * (b : ℤ) by ring,
          huv, one_smul]
      right_inv := fun ⟨x, y⟩ ↦ by
        have hx : (a : ℤ) • x.1 = 0 := x.2
        have hy : (b : ℤ) • y.1 = 0 := y.2
        apply Prod.ext <;> apply Subtype.ext
        · change (v * (b : ℤ)) • (x.1 + y.1) = x.1
          have hv : v * (b : ℤ) = 1 - u * (a : ℤ) := by linarith
          rw [smul_add, mul_smul v (b : ℤ) y.1, hy, smul_zero, add_zero, hv, sub_smul, one_smul,
            mul_smul u (a : ℤ) x.1, hx, smul_zero, sub_zero]
        · change (u * (a : ℤ)) • (x.1 + y.1) = y.1
          have hu : u * (a : ℤ) = 1 - v * (b : ℤ) := by linarith
          rw [smul_add, mul_smul u (a : ℤ) x.1, hx, smul_zero, zero_add, hu, sub_smul, one_smul,
            mul_smul v (b : ℤ) y.1, hy, smul_zero, sub_zero]
      map_add' := fun g₁ g₂ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> simp [smul_add] }

/-- If `Φ : M₁ →+ M₂` and `Ψ : M₂ →+ M₁` satisfy `Φ ∘ Ψ = 2 • id` and `Ψ ∘ Φ = 2 • id` between
finite abelian groups, then `Nat.card M₁` and `Nat.card M₂` differ solely by powers of `2`. -/
theorem exists_two_pow_card_of_two_isogeny {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Finite M₁] [Finite M₂] (Φ : M₁ →+ M₂) (Ψ : M₂ →+ M₁)
    (hΦΨ : ∀ x : M₂, Φ (Ψ x) = (2 : ℕ) • x)
    (hΨΦ : ∀ y : M₁, Ψ (Φ y) = (2 : ℕ) • y) :
    ∃ a b : ℕ, 2 ^ a * Nat.card M₁ = 2 ^ b * Nat.card M₂ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k₁, m₁, hm₁_odd, hcard₁⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := M₁)).ne'
  obtain ⟨k₂, m₂, hm₂_odd, hcard₂⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := M₂)).ne'
  let M : ℕ := m₁ * m₂
  have hM_odd : Odd M := hm₁_odd.mul hm₂_odd
  have hcop₁ : Nat.Coprime (2 ^ k₁) M :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hM_odd.not_two_dvd_nat).pow_left k₁
  have hcop₂ : Nat.Coprime (2 ^ k₂) M :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hM_odd.not_two_dvd_nat).pow_left k₂
  have hkill₁ (y : M₁) : (2 ^ k₁ * M) • y = 0 := by
    dsimp [M]
    rw [← mul_assoc, ← hcard₁, mul_nsmul, card_nsmul_eq_zero' (x := y), nsmul_zero]
  have hkill₂ (x : M₂) : (2 ^ k₂ * M) • x = 0 := by
    dsimp [M]
    rw [show 2 ^ k₂ * (m₁ * m₂) = (2 ^ k₂ * m₂) * m₁ by ring, ← hcard₂, mul_nsmul,
      card_nsmul_eq_zero' (x := x), nsmul_zero]
  let e₁ := addGroupEquivTorsionByProd hcop₁ hkill₁
  let e₂ := addGroupEquivTorsionByProd hcop₂ hkill₂
  have hpg₁ : IsPGroup 2 (Multiplicative (AddSubgroup.torsionBy M₁ ((2 ^ k₁ : ℕ) : ℤ))) := by
    intro z
    refine ⟨k₁, Multiplicative.toAdd.injective ?_⟩
    change (2 ^ k₁) • Multiplicative.toAdd z = 0
    exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp (Multiplicative.toAdd z).2)
  have hpg₂ : IsPGroup 2 (Multiplicative (AddSubgroup.torsionBy M₂ ((2 ^ k₂ : ℕ) : ℤ))) := by
    intro z
    refine ⟨k₂, Multiplicative.toAdd.injective ?_⟩
    change (2 ^ k₂) • Multiplicative.toAdd z = 0
    exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp (Multiplicative.toAdd z).2)
  obtain ⟨r₁, hr₁⟩ := IsPGroup.iff_card.mp hpg₁
  obtain ⟨r₂, hr₂⟩ := IsPGroup.iff_card.mp hpg₂
  rw [Nat.card_congr Multiplicative.toAdd] at hr₁ hr₂
  have hM_eq :
      Nat.card (AddSubgroup.torsionBy M₁ (M : ℤ)) =
        Nat.card (AddSubgroup.torsionBy M₂ (M : ℤ)) :=
    Nat.card_congr (torsionBy_odd_equiv_of_two_isogeny Φ Ψ hΦΨ hΨΦ hM_odd).toEquiv
  have hc₁ : Nat.card M₁ = 2 ^ r₁ * Nat.card (AddSubgroup.torsionBy M₁ (M : ℤ)) := by
    rw [Nat.card_congr e₁.toEquiv, Nat.card_prod, hr₁]
  have hc₂ : Nat.card M₂ = 2 ^ r₂ * Nat.card (AddSubgroup.torsionBy M₂ (M : ℤ)) := by
    rw [Nat.card_congr e₂.toEquiv, Nat.card_prod, hr₂]
  refine ⟨r₂, r₁, ?_⟩
  rw [hc₁, hc₂, hM_eq]
  ring

end TwoIsogenyGroupAlgebra

/-! ## Section 2: Arbitrary Number-Field Base-Change Descent on `Ш` -/

section ArbitraryExtensionShaDescent

attribute [local instance] qbAlg

/-- Natural Tate–Shafarevich restriction homomorphism `Ш(W/F) →+ Ш(W/L)` across any extension
`hFL : F ≤ L` of algebraic number fields. -/
def pointShaRestrict {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) :
    letI := incAlg hFL
    pointSha F W →+ pointSha L (W.baseChange L) :=
  letI := incAlg hFL
  ((fullH1Restrict hFL W).comp (pointSha F W).subtype).codRestrict
    (pointSha L (W.baseChange L)) fun x w ↦
      placePointH1Map_fullH1Restrict_eq_zero_of_eq_zero hFL W rfl (x.2 (w.comap (inc hFL)))

/-- The kernel of `pointShaRestrict hFL W` is annihilated by `[L : F] = Module.finrank F L`. -/
theorem finrank_nsmul_eq_zero_of_pointShaRestrict_eq_zero
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) (x : pointSha F W)
    (hx : letI := incAlg hFL; pointShaRestrict hFL W x = 0) :
    (letI := incAlg hFL; Module.finrank F L) • x = 0 := by
  let := incAlg hFL
  let S : OpenSubgroup (GK F) := ⟨GKrel F L, isOpen_GKrel⟩
  have hres0 : nativeOpenSubgroupRestriction S (pointRep W) 1 x.1 = 0 := by
    have hval : fullH1Restrict hFL W x.1 = 0 :=
      congrArg (fun z : pointSha L (W.baseChange L) ↦ z.1) hx
    exact (pointH1RelEquiv hFL W).symm.injective
      (hval.trans (map_zero (pointH1RelEquiv hFL W).symm).symm)
  have hcores := continuousCorestriction_restriction S (pointRep W) 1 x.1
  rw [hres0, map_zero] at hcores
  have hidx : S.toSubgroup.index = Module.finrank F L := index_GKrel hFL
  rw [hidx] at hcores
  exact Subtype.ext hcores.symm

/-- `pointShaRestrict hFL W` is injective on `m`-torsion whenever `m` is coprime to `[L : F]`. -/
theorem pointShaRestrict_injective_of_coprime
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) {m : ℕ}
    (hcop : letI := incAlg hFL; Nat.Coprime m (Module.finrank F L))
    {x y : pointSha F W} (hx : m • x = 0) (hy : m • y = 0)
    (hxy : letI := incAlg hFL; pointShaRestrict hFL W x = pointShaRestrict hFL W y) :
    x = y := by
  let := incAlg hFL
  let z := x - y
  have hmz : m • z = 0 := by rw [smul_sub, hx, hy, sub_self]
  have hrz : pointShaRestrict hFL W z = 0 := by rw [map_sub, hxy, sub_self]
  have hdz : Module.finrank F L • z = 0 :=
    finrank_nsmul_eq_zero_of_pointShaRestrict_eq_zero hFL W z hrz
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  have hmzZ : (m : ℤ) • z = 0 := by simpa only [natCast_zsmul] using hmz
  have hdzZ : (Module.finrank F L : ℤ) • z = 0 := by simpa only [natCast_zsmul] using hdz
  have hz0 : z = 0 := by
    calc z = (1 : ℤ) • z := (one_smul ℤ z).symm
      _ = (u * (m : ℤ) + v * (Module.finrank F L : ℤ)) • z := by rw [huv]
      _ = u • ((m : ℤ) • z) + v • ((Module.finrank F L : ℤ) • z) := by
          rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by rw [hmzZ, hdzZ, smul_zero, smul_zero, add_zero]
  exact sub_eq_zero.mp hz0

/-- **Unconditional Descent of `Ш`-Finiteness Across Arbitrary Number-Field Extensions**:
For *any* extension `hFL : F ≤ L` of number fields (Galois or non-Galois),
`Finite (pointSha L (W.baseChange L))` implies `Finite (pointSha F W)`. -/
theorem finite_pointSha_of_le
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) [W.IsElliptic]
    (hfin : letI := incAlg hFL; Finite (pointSha L (W.baseChange L))) :
    Finite (pointSha F W) := by
  let := incAlg hFL
  have _ : Finite (pointSha L (W.baseChange L)) := hfin
  have _ : Nonempty (pointSha L (W.baseChange L)) := ⟨0⟩
  let N : ℕ := Nat.card (pointSha L (W.baseChange L))
  have hN : N ≠ 0 := Nat.card_pos.ne'
  have hd : Module.finrank F L ≠ 0 := Module.finrank_pos.ne'
  rw [finite_pointSha_iff_bounded_exponent]
  refine ⟨Module.finrank F L * N, mul_ne_zero hd hN, fun x ↦ ?_⟩
  have hNx : pointShaRestrict hFL W (N • x) = 0 := by
    rw [map_nsmul]
    exact card_nsmul_eq_zero' (x := pointShaRestrict hFL W x)
  rw [mul_comm, mul_nsmul]
  exact finrank_nsmul_eq_zero_of_pointShaRestrict_eq_zero hFL W (N • x) hNx

/-- Quantitative cardinality bound `#Ш(W/F) ≤ #Ш(W/F)[[L : F]] · #Ш(W/L)` across any finite
extension `hFL : F ≤ L` of number fields when `Ш(W/L)` is finite. -/
theorem card_pointSha_le_of_le
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) [W.IsElliptic]
    (hfin : letI := incAlg hFL; Finite (pointSha L (W.baseChange L))) :
    letI := incAlg hFL
    Nat.card (pointSha F W) ≤
      Nat.card (pointShaN F W (Module.finrank F L)) *
        Nat.card (pointSha L (W.baseChange L)) := by
  let := incAlg hFL
  have _ : Finite (pointSha L (W.baseChange L)) := hfin
  have _ : Finite (pointSha F W) := finite_pointSha_of_le hFL W hfin
  let d := Module.finrank F L
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  have _ : Finite (pointShaN F W d) := finite_pointShaN F W hd
  have _ : Nonempty (pointShaN F W d) := ⟨0⟩
  let φ := pointShaRestrict hFL W
  let toShaN : φ.ker → pointShaN F W d := fun k ↦
    ⟨k.1, AddSubgroup.torsionBy.nsmul_iff.mpr
      (finrank_nsmul_eq_zero_of_pointShaRestrict_eq_zero hFL W k.1 k.2)⟩
  have hker_le : Nat.card φ.ker ≤ Nat.card (pointShaN F W d) :=
    Nat.card_le_card_of_injective toShaN fun a b hab ↦
      Subtype.ext (congrArg (fun z : pointShaN F W d ↦ z.1) hab)
  have hrange_le : Nat.card φ.range ≤ Nat.card (pointSha L (W.baseChange L)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hquot : Nat.card (pointSha F W) = Nat.card (pointSha F W ⧸ φ.ker) * Nat.card φ.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have hiso : Nat.card (pointSha F W ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  rw [hquot, hiso, mul_comm]
  exact Nat.mul_le_mul hker_le hrange_le

end ArbitraryExtensionShaDescent



/-! ## Section 4: Quadratic Base-Change Conjugation, Local Coboundary, and Trace on `Ш` -/

section QuadraticShaTrace

attribute [local instance] qbAlg

set_option maxHeartbeats 1200000 in
private theorem exists_local_coboundary_on_GKrel
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) [(GKrel F L).Normal] (W : WeierstrassCurve F) (v : Place F)
    {y : letI := incAlg hFL; nativeH1 (pointRep (W.baseChange L))}
    (hy : letI := incAlg hFL; y ∈ pointSha L (W.baseChange L))
    (z : cocycles₁ (Rep.res (GKrel F L).subtype (pointRep W)))
    (hz : H1π (Rep.res (GKrel F L).subtype (pointRep W)) z =
      (discreteH1Comparison _
        (restricted_orbit_locallyConstant (pointRep W) (GKrel F L)
          (locallyConstant_pointOrbit W))
        (letI := incAlg hFL; pointH1RelEquiv hFL W y)).val) :
    ∃ b₀ : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point,
      ∀ (σ₀ : Field.absoluteGaloisGroup v.Completion)
        (hσ₀ : gkPlaceRestriction F v σ₀ ∈ GKrel F L),
        Point.map (W' := W.toAffine) (placeQbarMap F v)
          (z ⟨gkPlaceRestriction F v σ₀, hσ₀⟩) =
        Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom b₀ - b₀ := by
  let := incAlg hFL
  have : IsGalois F L := galoisRel hFL
  obtain ⟨w, hw⟩ := Place.comap_surjective (inc hFL) v
  let : NormedAlgebra v.Completion w.Completion := Place.mapAlgebra (inc hFL) hw
  have : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite (inc hFL) hw
  have : IsGalois v.Completion w.Completion := Place.mapAlgebra_isGalois hw
  let : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  obtain ⟨Ψ_F, u, hΨ_F, hΨ_u, hconj_u⟩ := exists_placeClosureCompat hFL hw
  have hfix_base (σ₀ : Field.absoluteGaloisGroup v.Completion)
      (hσ₀ : gkPlaceRestriction F v σ₀ ∈ GKrel F L) (c : w.Completion) :
      conjugateKrull (localClosureEquiv (E₀ := v.Completion) (E₁ := w.Completion)) σ₀
        (algebraMap w.Completion (AlgebraicClosure w.Completion) c) =
      algebraMap w.Completion (AlgebraicClosure w.Completion) c := by
    let τ₁ := conjugateKrull (localClosureEquiv (E₀ := v.Completion) (E₁ := w.Completion)) σ₀
    let γ : Gal(w.Completion / v.Completion) := AlgEquiv.restrictNormalHom w.Completion τ₁
    have hγ_L (a : L) : γ (algebraMap L w.Completion a) = algebraMap L w.Completion a := by
      let s₁ : GK F := u⁻¹ * gkPlaceRestriction F v σ₀ * u
      have hs₁_mem : s₁ ∈ GKrel F L := by
        simpa only [s₁, mul_assoc] using
          Subgroup.Normal.conj_mem' ‹_› (gkPlaceRestriction F v σ₀) hσ₀ u
      have hs₁_fix : (s₁ : GQ) (inclAlg L a) = inclAlg L a := mem_GK_iff_alg.mp hs₁_mem a
      have h_gu : ((gkPlaceRestriction F v σ₀ : GK F) : GQ) ((u : GQ) (inclAlg L a)) =
          (u : GQ) (inclAlg L a) := by
        have hmul : gkPlaceRestriction F v σ₀ * u = u * s₁ := by dsimp [s₁]; group
        change ((gkPlaceRestriction F v σ₀ * u : GK F) : GQ) (inclAlg L a) = _
        rw [hmul]
        exact congrArg (u : GQ) hs₁_fix
      apply (algebraMap w.Completion (AlgebraicClosure w.Completion)).injective
      have hcomm_rn : algebraMap w.Completion (AlgebraicClosure w.Completion)
          (γ (algebraMap L w.Completion a)) =
        τ₁ (algebraMap w.Completion (AlgebraicClosure w.Completion)
          (algebraMap L w.Completion a)) :=
        AlgEquiv.restrictNormal_commutes τ₁ w.Completion (algebraMap L w.Completion a)
      rw [hcomm_rn]
      have halg_Lw : algebraMap w.Completion (AlgebraicClosure w.Completion)
          (algebraMap L w.Completion a) = placeQbarMap L w (inclAlg L a) := by
        let : Algebra L qbar := qbAlg L
        exact ((placeQbarMap L w).commutes a).symm
      rw [halg_Lw, ← hΨ_u (inclAlg L a)]
      let σ₀_aut : AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion :=
        σ₀
      have hτ₁_Ψ (ω : AlgebraicClosure v.Completion) : τ₁ (Ψ_F ω) = Ψ_F (σ₀_aut ω) := by
        rw [hΨ_F, hΨ_F]
        change localClosureEquiv (σ₀_aut ((localClosureEquiv).symm (localClosureEquiv ω))) =
          localClosureEquiv (σ₀_aut ω)
        rw [AlgEquiv.symm_apply_apply]
      rw [hτ₁_Ψ]
      have hc₀ := AlgHom.congr_fun (placeQbarMap_commutes F v σ₀) ((u : GQ) (inclAlg L a))
      change placeQbarMap F v (((gkPlaceRestriction F v σ₀ : GK F) : GQ)
        ((u : GQ) (inclAlg L a))) =
        σ₀_aut (placeQbarMap F v ((u : GQ) (inclAlg L a))) at hc₀
      rw [← hc₀, h_gu]
    let σ_st := (Place.stabilizerEquiv hw).symm γ
    have hst_apply : Place.stabilizerEquiv hw σ_st = γ :=
      (Place.stabilizerEquiv hw).apply_symm_apply γ
    have hσ_st_eq : σ_st = 1 := by
      apply Subtype.ext
      apply AlgEquiv.ext
      intro a
      apply (algebraMap L w.Completion).injective
      change algebraMap L w.Completion (σ_st.val a) =
        algebraMap L w.Completion ((1 : Gal(L / F)) a)
      have hmap_st : Place.map σ_st.val.toRingHom (Place.stabilizer_comap σ_st)
          (algebraMap L w.Completion a) = algebraMap L w.Completion (σ_st.val a) :=
        Place.map_algebraMap σ_st.val.toRingHom (Place.stabilizer_comap σ_st) a
      rw [AlgEquiv.one_apply, ← hmap_st]
      change Place.stabilizerEquiv hw σ_st (algebraMap L w.Completion a) =
        algebraMap L w.Completion a
      rw [hst_apply]
      exact hγ_L a
    have hγ1 : γ = 1 := by rw [← hst_apply, hσ_st_eq, map_one]
    exact (AlgEquiv.restrictNormal_commutes τ₁ w.Completion c).symm.trans
      (by change algebraMap _ _ (γ c) = _; rw [hγ1]; rfl)
  let y_inv := pointH1Conj hFL W u⁻¹ y
  have hy_inv : y_inv ∈ pointSha L (W.baseChange L) :=
    pointH1Conj_mem_pointSha hFL W u⁻¹ hy
  let hL_lc := locallyConstant_pointOrbit (W.baseChange L)
  let hF_lc := locallyConstant_pointOrbit W
  let hAN := restricted_orbit_locallyConstant (pointRep W) (GKrel F L) hF_lc
  obtain ⟨zL, _, hzL⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison _ hL_lc y_inv).prop
  obtain ⟨b₁, hb₁⟩ := (nativeH1_map_eq_zero_iff (gkPlaceRestriction L w)
    (placePointCoeff L w (W.baseChange L)) hL_lc
    (absPointRep_locallyConstant L w.Completion (W.baseChange L)) y_inv zL hzL).mp (hy_inv w)
  let f_to := repEquivHomForward (gkRelHomeo hFL)
    (A₁ := pointRep (W.baseChange L))
    (A₂ := Rep.res (GKrel F L).subtype (pointRep W))
    (geomPointEquiv hFL W)
    (fun g P ↦ geomPointEquiv_intertwines hFL W g P)
  let φ_inv : GKrel F L →ₜ* GK L := (gkRelHomeo hFL).symm
  let conj_u : GKrel F L →ₜ* GKrel F L := conjGroupHom (GKrel F L) u
  let coeff_u := conjCoeffHom (pointRep W) (GKrel F L) u
  let z_rel := mapCocycles₁ (φ_inv : GKrel F L →* GK L) f_to zL
  let z_u := mapCocycles₁ (conj_u : GKrel F L →* GKrel F L) coeff_u z_rel
  have hzu_cls : H1π (Rep.res (GKrel F L).subtype (pointRep W)) z_u =
      H1π (Rep.res (GKrel F L).subtype (pointRep W)) z := by
    have hd_rel : pointH1RelEquiv hFL W y_inv =
        _root_.ContinuousCohomology.map φ_inv (discreteTopHom f_to) 1 y_inv := rfl
    have hm_rel := discreteH1Comparison_map φ_inv f_to hL_lc hAN y_inv
    have hm_u := discreteH1Comparison_map conj_u coeff_u hAN hAN (pointH1RelEquiv hFL W y_inv)
    have h_yinv_eq : nativeConjMap (pointRep W) (GKrel F L) u (pointH1RelEquiv hFL W y_inv) =
        pointH1RelEquiv hFL W y := by
      dsimp [y_inv, pointH1Conj]
      rw [AddEquiv.apply_symm_apply, nativeConjMap_mul _ hF_lc, mul_inv_cancel,
        nativeConjMap_mem_eq_self _ hF_lc _ (GKrel F L).one_mem]
    rw [hz, ← h_yinv_eq]
    change H1π _ z_u =
      (discreteH1Comparison _ hAN
        (_root_.ContinuousCohomology.map conj_u (discreteTopHom coeff_u) 1
          (pointH1RelEquiv hFL W y_inv))).val
    rw [congrArg Subtype.val hm_u]
    change H1π _ z_u =
      (groupCohomology.map (conj_u : GKrel F L →* GKrel F L) coeff_u 1)
        ((discreteH1Comparison _ hAN (pointH1RelEquiv hFL W y_inv)).val)
    rw [hd_rel, congrArg Subtype.val hm_rel]
    change H1π _ z_u =
      (groupCohomology.map (conj_u : GKrel F L →* GKrel F L) coeff_u 1)
        ((groupCohomology.map (φ_inv : GKrel F L →* GK L) f_to 1)
          ((discreteH1Comparison _ hL_lc y_inv).val))
    rw [← hzL, H1π_comp_map_apply, H1π_comp_map_apply]
  obtain ⟨P₀, hP₀⟩ := (H1π_eq_iff _ _).mp hzu_cls.symm
  let T_pt := placeClosurePointEquiv hFL W Ψ_F
  let T_inv := T_pt.symm
  let b₁_pt : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point := b₁
  let P₀_v : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point :=
    Point.map (W' := W.toAffine) (placeQbarMap F v) (show GeometricPoints W from P₀)
  refine ⟨T_inv b₁_pt + P₀_v, fun σ₀ hσ₀ ↦ ?_⟩
  let s_F : GKrel F L := ⟨gkPlaceRestriction F v σ₀, hσ₀⟩
  have hP₀_s : z s_F = z_u s_F + ((pointRep W).ρ s_F.val P₀ - P₀) := by
    have h1 : (pointRep W).ρ s_F.val P₀ - P₀ = z s_F - z_u s_F := congrFun hP₀ s_F
    calc z s_F = z_u s_F + (z s_F - z_u s_F) := by abel
      _ = z_u s_F + ((pointRep W).ρ s_F.val P₀ - P₀) := by rw [← h1]
  let τ₁ := conjugateKrull (localClosureEquiv (E₀ := v.Completion) (E₁ := w.Completion)) σ₀
  let σ₁ : Field.absoluteGaloisGroup w.Completion :=
    AlgEquiv.ofRingEquiv (f := τ₁.toRingEquiv) (hfix_base σ₀ hσ₀)
  let σ₀_aut : AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion := σ₀
  let σ₁_aut : AlgebraicClosure w.Completion ≃ₐ[w.Completion] AlgebraicClosure w.Completion := σ₁
  have hΨ_σ (ω : AlgebraicClosure v.Completion) : Ψ_F (σ₀_aut ω) = σ₁_aut (Ψ_F ω) := by
    change Ψ_F (σ₀_aut ω) = τ₁ (Ψ_F ω)
    rw [hΨ_F, hΨ_F]
    change localClosureEquiv (σ₀_aut ω) =
      localClosureEquiv (σ₀_aut ((localClosureEquiv).symm (localClosureEquiv ω)))
    rw [AlgEquiv.symm_apply_apply]
  have hconj_eq : (gkRelHomeo hFL).symm (conjGroupHom (GKrel F L) u s_F) =
      gkPlaceRestriction L w σ₁ := by
    have hc_u := hconj_u σ₀ σ₁ hΨ_σ
    apply (gkRelHomeo hFL).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [conjGroupHom_coe]
    dsimp [s_F]
    calc u⁻¹ * gkPlaceRestriction F v σ₀ * u
        = u⁻¹ * (gkPlaceRestriction F v σ₀ * u) := by group
      _ = u⁻¹ * (u * (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val) := by rw [← hc_u]
      _ = (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val := inv_mul_cancel_left _ _
  have hzu_eval : z_u s_F =
      (pointRep W).ρ u (geomPointEquiv hFL W (zL (gkPlaceRestriction L w σ₁))) := by
    change (pointRep W).ρ u
      (geomPointEquiv hFL W (zL ((gkRelHomeo hFL).symm (conjGroupHom (GKrel F L) u s_F)))) = _
    rw [hconj_eq]
  have hmap_u_inv (P : GeometricPoints W) :
      Point.map (W' := W.toAffine) (placeQbarMap F v) ((pointRep W).ρ u P) =
        T_inv (Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
          ((geomPointEquiv hFL W).symm P)) := by
    apply T_pt.injective
    rw [T_pt.apply_symm_apply]
    exact (placeClosurePointEquiv_placeQbarMap hFL W Ψ_F u hΨ_u P).symm
  have hT_inv_aut (Q : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point) :
      T_inv (Point.map (W' := (W.baseChange L).toAffine)
        (absAutOver L w.Completion σ₁).toAlgHom Q) =
      Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom (T_inv Q) := by
    apply T_pt.injective
    rw [T_pt.apply_symm_apply]
    exact (congrArg (Point.map (W' := (W.baseChange L).toAffine)
      (absAutOver L w.Completion σ₁).toAlgHom) (T_pt.apply_symm_apply Q)).symm.trans
      (baseChangeAlgEquivPointEquiv_comm_map W Ψ_F rfl (by ext <;> rfl)
        (absAutOver F v.Completion σ₀).toAlgHom
        (absAutOver L w.Completion σ₁).toAlgHom hΨ_σ (T_inv Q)).symm
  let Q_zL : GeometricPoints (W.baseChange L) := zL (gkPlaceRestriction L w σ₁)
  have hzu_pt : (show GeometricPoints W from z s_F) =
      (show GeometricPoints W from (pointRep W).ρ u (geomPointEquiv hFL W Q_zL)) +
      ((show GeometricPoints W from (pointRep W).ρ s_F.val P₀) -
        (show GeometricPoints W from P₀)) := by
    rw [← hzu_eval]
    exact hP₀_s
  change Point.map (W' := W.toAffine) (placeQbarMap F v) (show GeometricPoints W from z s_F) = _
  rw [hzu_pt, map_add, map_sub,
    hmap_u_inv (geomPointEquiv hFL W Q_zL),
    AddEquiv.symm_apply_apply (geomPointEquiv hFL W) Q_zL]
  have hb₁' : Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      (show GeometricPoints (W.baseChange L) from zL (gkPlaceRestriction L w σ₁)) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom b₁_pt -
      b₁_pt := hb₁ σ₁
  have hP₀_inter : Point.map (W' := W.toAffine) (placeQbarMap F v) ((pointRep W).ρ s_F.val P₀) =
      Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom P₀_v :=
    placePointMap_intertwines F v W σ₀ P₀
  rw [hb₁', hP₀_inter, map_sub, hT_inv_aut b₁_pt, map_add]
  abel

private theorem idx2_cov_of_finrank_two
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    [(GKrel K L).Normal] (g₀ : GK K) (hg₀ : g₀ ∉ GKrel K L) (x : GK K) :
    x ∈ GKrel K L ∨ x * g₀⁻¹ ∈ GKrel K L := by
  let := incAlg hKL
  have : IsGalois K L := galoisRel hKL
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  have hc : Nat.card Gal(L / K) = 2 := (IsGalois.card_aut_eq_finrank K L).trans d
  obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (1 : Gal(L / K))).mp hc
  have hg₀_ne : restrictRel hKL g₀ ≠ 1 := by
    intro h1
    apply hg₀
    rw [← ker_restrictRel hKL]
    exact h1
  by_cases hx : restrictRel hKL x = 1
  · left
    rw [← ker_restrictRel hKL]
    exact hx
  · right
    rw [← ker_restrictRel hKL, MonoidHom.mem_ker, map_mul, map_inv,
      (hu _ hx).trans (hu _ hg₀_ne).symm, mul_inv_cancel]

/-- Degree-one corestriction on the actual geometric point representation. -/
def quadCorestrictH1 {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (W : WeierstrassCurve K) :
    letI := incAlg hKL
    nativeH1 (pointRep (W.baseChange L)) →+ nativeH1 (pointRep W) :=
  letI := incAlg hKL
  (nativeCorestrictionH1 (GKrel K L) isOpen_GKrel (pointRep W)).comp
    (pointH1RelEquiv hKL W).toAddMonoidHom

/-- The canonical restriction/corestriction identity specialized to a quadratic extension. -/
theorem quadCorestrictH1_comp_fullH1Restrict
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (W : WeierstrassCurve K) (x : nativeH1 (pointRep W)) :
    letI := incAlg hKL
    quadCorestrictH1 hKL W (fullH1Restrict hKL W x) = (2 : ℕ) • x := by
  let := incAlg hKL
  let S : OpenSubgroup (GK K) := ⟨GKrel K L, isOpen_GKrel⟩
  have hrel : pointH1RelEquiv hKL W (fullH1Restrict hKL W x) =
      nativeOpenSubgroupRestriction S (pointRep W) 1 x :=
    (pointH1RelEquiv hKL W).apply_symm_apply _
  change continuousCorestriction S (pointRep W) 1
    (pointH1RelEquiv hKL W (fullH1Restrict hKL W x)) = _
  rw [hrel, continuousCorestriction_restriction, show S.toSubgroup.index = 2 from
    (index_GKrel hKL).trans d]

/-- In index two the normal-subgroup case of the continuous Mackey formula
has a particularly explicit degree-one expression. This follows directly
from the canonical transfer's cocycle comparison, also used for the
local and anti-invariant arguments below. -/
private theorem nativeRestriction_corestrictionH1
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [LocallyCompactSpace G]
    (N : Subgroup G) [N.Normal] (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A : Rep ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (y_rel : nativeH1 (Rep.res N.subtype A)) :
    nativeRestriction A N (nativeCorestrictionH1 N hN_open A y_rel) =
      y_rel + nativeConjMap A N g₀⁻¹ y_rel := by
  let hAN := restricted_orbit_locallyConstant A N hA
  let tr_y := nativeCorestrictionH1 N hN_open A y_rel
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN y_rel).prop
  have htr := nativeCorestrictionH1_idx2_cocycle N hN_open g₀ hg₀ hcov A hA y_rel z hz
  let inc_hom : N →ₜ* G := ⟨N.subtype, continuous_subtype_val⟩
  have hm_res := discreteH1Comparison_map inc_hom (𝟙 (Rep.res N.subtype A)) hA hAN tr_y
  have hd_res : nativeRestriction A N tr_y =
      _root_.ContinuousCohomology.map inc_hom
        (discreteTopHom (𝟙 (Rep.res N.subtype A))) 1 tr_y := rfl
  let conj_hom : N →ₜ* N := conjGroupHom N g₀⁻¹
  let coeff_hom := conjCoeffHom A N g₀⁻¹
  have hm_conj := discreteH1Comparison_map conj_hom coeff_hom hAN hAN y_rel
  have hd_conj : nativeConjMap A N g₀⁻¹ y_rel =
      _root_.ContinuousCohomology.map conj_hom (discreteTopHom coeff_hom) 1 y_rel := rfl
  rw [hd_res, congrArg Subtype.val hm_res, map_add, Submodule.coe_add,
    hd_conj, congrArg Subtype.val hm_conj]
  change (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1)
      ((discreteH1Comparison A hA tr_y).val) =
    (discreteH1Comparison _ hAN y_rel).val +
      (groupCohomology.map (conj_hom : N →* N) coeff_hom 1)
        ((discreteH1Comparison _ hAN y_rel).val)
  rw [htr, ← hz, H1π_comp_map_apply, H1π_comp_map_apply, ← map_add]
  congr 1
  apply Subtype.ext
  funext s
  have hmem := idx2TraceFun_of_mem N g₀ hg₀ hcov A z s.prop
  have hconj_s : conjGroupHom N g₀⁻¹ s =
      ⟨g₀ * s.val * g₀⁻¹, Subgroup.Normal.conj_mem ‹_› s.val s.prop g₀⟩ := by
    apply Subtype.ext
    rw [conjGroupHom_coe, inv_inv]
  change idx2TraceFun N g₀ hcov A z s.val =
    z s + A.ρ g₀⁻¹ (z (conjGroupHom N g₀⁻¹ s))
  rw [hmem, hconj_s]

set_option maxHeartbeats 800000 in
theorem fullH1Restrict_comp_quadCorestrictH1
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) [(GKrel K L).Normal]
    (g₀ : GK K) (hg₀ : g₀ ∉ GKrel K L)
    (hcov : ∀ x : GK K, x ∈ GKrel K L ∨ x * g₀⁻¹ ∈ GKrel K L)
    (W : WeierstrassCurve K)
    (y : letI := incAlg hKL; nativeH1 (pointRep (W.baseChange L))) :
    letI := incAlg hKL
    fullH1Restrict hKL W (quadCorestrictH1 hKL W y) =
      y + pointH1Conj hKL W g₀⁻¹ y := by
  let := incAlg hKL
  have h := nativeRestriction_corestrictionH1 (GKrel K L) isOpen_GKrel g₀ hg₀ hcov
    (pointRep W) (locallyConstant_pointOrbit W) (pointH1RelEquiv hKL W y)
  have h' := congrArg (pointH1RelEquiv hKL W).symm h
  rw [map_add, (pointH1RelEquiv hKL W).symm_apply_apply] at h'
  exact h'

set_option maxHeartbeats 1200000 in
theorem quadCorestrictH1_mem_pointSha
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    [(GKrel K L).Normal]
    (g₀ : GK K) (hg₀ : g₀ ∉ GKrel K L)
    (hcov : ∀ x : GK K, x ∈ GKrel K L ∨ x * g₀⁻¹ ∈ GKrel K L)
    (W : WeierstrassCurve K)
    {y : letI := incAlg hKL; nativeH1 (pointRep (W.baseChange L))}
    (hy : letI := incAlg hKL; y ∈ pointSha L (W.baseChange L)) :
    letI := incAlg hKL
    quadCorestrictH1 hKL W y ∈ pointSha K W := by
  let := incAlg hKL
  intro v
  let N := GKrel K L
  let hK_lc := locallyConstant_pointOrbit W
  let hAN := restricted_orbit_locallyConstant (pointRep W) N hK_lc
  let y_rel := pointH1RelEquiv hKL W y
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype (pointRep W)) hAN y_rel).prop
  let Z_tr := idx2TraceCocycle N g₀ hg₀ hcov (pointRep W) z
  have hZ_tr : H1π (pointRep W) Z_tr =
      (discreteH1Comparison (pointRep W) hK_lc (quadCorestrictH1 hKL W y)).val :=
    (nativeCorestrictionH1_idx2_cocycle N isOpen_GKrel g₀ hg₀ hcov (pointRep W) hK_lc y_rel z hz).symm
  unfold placePointH1Map
  rw [nativeH1_map_eq_zero_iff (gkPlaceRestriction K v) (placePointCoeff K v W)
    hK_lc (absPointRep_locallyConstant K v.Completion W)
    (quadCorestrictH1 hKL W y) Z_tr hZ_tr]
  obtain ⟨b₀, hb₀⟩ := exists_local_coboundary_on_GKrel hKL W v hy z hz
  by_cases hsplit : ∀ σ₀ : Field.absoluteGaloisGroup v.Completion,
      gkPlaceRestriction K v σ₀ ∈ N
  · let y' := pointH1Conj hKL W g₀⁻¹ y
    have hy' : y' ∈ pointSha L (W.baseChange L) :=
      pointH1Conj_mem_pointSha hKL W g₀⁻¹ hy
    let conj_hom : N →ₜ* N := conjGroupHom N g₀⁻¹
    let coeff_hom := conjCoeffHom (pointRep W) N g₀⁻¹
    let z' := mapCocycles₁ (conj_hom : N →* N) coeff_hom z
    have hz' : H1π (Rep.res N.subtype (pointRep W)) z' =
        (discreteH1Comparison _ hAN (pointH1RelEquiv hKL W y')).val := by
      have hm := discreteH1Comparison_map conj_hom coeff_hom hAN hAN y_rel
      have hy'_rel : pointH1RelEquiv hKL W y' =
          _root_.ContinuousCohomology.map conj_hom (discreteTopHom coeff_hom) 1 y_rel := by
        dsimp [y', pointH1Conj]
        rw [AddEquiv.apply_symm_apply]
        rfl
      rw [hy'_rel, congrArg Subtype.val hm]
      change H1π _ z' =
        (groupCohomology.map (conj_hom : N →* N) coeff_hom 1)
          ((discreteH1Comparison _ hAN y_rel).val)
      rw [← hz, H1π_comp_map_apply]
    obtain ⟨b₀', hb₀'⟩ := exists_local_coboundary_on_GKrel hKL W v hy' z' hz'
    let b₀_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point := b₀
    let b₀'_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point := b₀'
    refine ⟨b₀_pt + b₀'_pt, fun σ₀ ↦ ?_⟩
    have hx : gkPlaceRestriction K v σ₀ ∈ N := hsplit σ₀
    have hmem := idx2TraceFun_of_mem N g₀ hg₀ hcov (pointRep W) z hx
    have hconj_x : conjGroupHom N g₀⁻¹ ⟨gkPlaceRestriction K v σ₀, hx⟩ =
        ⟨g₀ * gkPlaceRestriction K v σ₀ * g₀⁻¹,
          Subgroup.Normal.conj_mem ‹_› _ hx g₀⟩ := by
      apply Subtype.ext
      rw [conjGroupHom_coe, inv_inv]
    have hZ_split : (show GeometricPoints W from Z_tr (gkPlaceRestriction K v σ₀)) =
        (show GeometricPoints W from z ⟨gkPlaceRestriction K v σ₀, hx⟩) +
          (show GeometricPoints W from z' ⟨gkPlaceRestriction K v σ₀, hx⟩) := by
      change idx2TraceFun N g₀ hcov (pointRep W) z (gkPlaceRestriction K v σ₀) =
        z ⟨gkPlaceRestriction K v σ₀, hx⟩ +
          (pointRep W).ρ g₀⁻¹ (z (conjGroupHom N g₀⁻¹ ⟨gkPlaceRestriction K v σ₀, hx⟩))
      rw [hmem, hconj_x]
    change Point.map (W' := W.toAffine) (placeQbarMap K v)
        (show GeometricPoints W from Z_tr (gkPlaceRestriction K v σ₀)) =
      Point.map (W' := W.toAffine) (absAutOver K v.Completion σ₀).toAlgHom (b₀_pt + b₀'_pt) -
        (b₀_pt + b₀'_pt)
    rw [hZ_split, map_add, hb₀ σ₀ hx, hb₀' σ₀ hx, map_add]
    abel
  · rw [not_forall] at hsplit
    obtain ⟨τ₀, hτ₀⟩ := hsplit
    let g₁ : GK K := gkPlaceRestriction K v τ₀
    have hg₁ : g₁ ∉ N := hτ₀
    have hcov₁ := idx2_cov_of_finrank_two hKL d g₁ hg₁
    obtain ⟨c₀, hc₀⟩ := idx2TraceFun_change_rep N g₀ hg₀ hcov g₁ hg₁ hcov₁ (pointRep W) z
    let G_v := Field.absoluteGaloisGroup v.Completion
    let N_v : Subgroup G_v := N.comap (gkPlaceRestriction K v : G_v →* GK K)
    have _ : N_v.Normal :=
      ⟨fun n hn g ↦ by
        rw [Subgroup.mem_comap] at hn ⊢
        rw [map_mul, map_mul, map_inv]
        exact Subgroup.Normal.conj_mem ‹_› _ hn _⟩
    have hτ₀_v : τ₀ ∉ N_v := hτ₀
    have hcov_v (σ : G_v) : σ ∈ N_v ∨ σ * τ₀⁻¹ ∈ N_v := by
      rcases hcov₁ (gkPlaceRestriction K v σ) with h1 | h2
      · exact Or.inl h1
      · right
        rw [Subgroup.mem_comap, map_mul, map_inv]
        exact h2
    let A_v := absPointRep K v.Completion W
    let b₀_av : A_v := b₀
    let z_v : N_v → A_v := fun s ↦
      Point.map (W' := W.toAffine) (placeQbarMap K v)
        (show GeometricPoints W from z ⟨gkPlaceRestriction K v s.val, s.prop⟩)
    have hz_v (s : N_v) : z_v s = A_v.ρ s.val b₀_av - b₀_av := hb₀ s.val s.prop
    have hret (σ : G_v) :
        idx2Retract N g₁ hcov₁ (gkPlaceRestriction K v σ) =
          ⟨gkPlaceRestriction K v (idx2Retract N_v τ₀ hcov_v σ).val,
            (idx2Retract N_v τ₀ hcov_v σ).prop⟩ := by
      by_cases hσ : σ ∈ N_v
      · have hσ' : gkPlaceRestriction K v σ ∈ N := hσ
        rw [idx2Retract_of_mem N g₁ hcov₁ hσ', idx2Retract_of_mem N_v τ₀ hcov_v hσ]
      · have hσ' : gkPlaceRestriction K v σ ∉ N := hσ
        rw [idx2Retract_of_not_mem N g₁ hcov₁ hσ', idx2Retract_of_not_mem N_v τ₀ hcov_v hσ]
        apply Subtype.ext
        dsimp [g₁]
        rw [map_mul, map_inv]
    let b_tr_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point :=
      b₀ + Point.map (W' := W.toAffine) (absAutOver K v.Completion τ₀⁻¹).toAlgHom b₀
    let c₀_pt : GeometricPoints W := c₀
    let c₀_v_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point :=
      Point.map (W' := W.toAffine) (placeQbarMap K v) c₀_pt
    refine ⟨b_tr_pt - c₀_v_pt, fun σ₀ ↦ ?_⟩
    have hZ_diff_rep :
        Z_tr (gkPlaceRestriction K v σ₀) =
          idx2TraceFun N g₁ hcov₁ (pointRep W) z (gkPlaceRestriction K v σ₀) -
            ((pointRep W).ρ (gkPlaceRestriction K v σ₀) c₀ - c₀) := by
      have h1 := hc₀ (gkPlaceRestriction K v σ₀)
      change idx2TraceFun N g₀ hcov (pointRep W) z (gkPlaceRestriction K v σ₀) = _
      calc idx2TraceFun N g₀ hcov (pointRep W) z (gkPlaceRestriction K v σ₀)
          = idx2TraceFun N g₁ hcov₁ (pointRep W) z (gkPlaceRestriction K v σ₀) -
            (idx2TraceFun N g₁ hcov₁ (pointRep W) z (gkPlaceRestriction K v σ₀) -
              idx2TraceFun N g₀ hcov (pointRep W) z (gkPlaceRestriction K v σ₀)) := by abel
        _ = _ := by rw [h1]
    have hZ_diff : (show GeometricPoints W from Z_tr (gkPlaceRestriction K v σ₀)) =
        (show GeometricPoints W from
          idx2TraceFun N g₁ hcov₁ (pointRep W) z (gkPlaceRestriction K v σ₀)) -
        ((show GeometricPoints W from (pointRep W).ρ (gkPlaceRestriction K v σ₀) c₀_pt) -
          c₀_pt) := hZ_diff_rep
    have hg₁_mul : g₁ * gkPlaceRestriction K v σ₀ = gkPlaceRestriction K v (τ₀ * σ₀) := by
      dsimp [g₁]
      rw [map_mul]
    have hg₁_inv : g₁⁻¹ = gkPlaceRestriction K v τ₀⁻¹ := by
      dsimp [g₁]
      rw [map_inv]
    have htr_map :
        Point.map (W' := W.toAffine) (placeQbarMap K v)
          (show GeometricPoints W from
            idx2TraceFun N g₁ hcov₁ (pointRep W) z (gkPlaceRestriction K v σ₀)) =
        (show (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point from
          idx2TraceFun N_v τ₀ hcov_v A_v z_v σ₀) := by
      let P₁ : GeometricPoints W := z (idx2Retract N g₁ hcov₁ (gkPlaceRestriction K v σ₀))
      let P₂ : GeometricPoints W := z (idx2Retract N g₁ hcov₁ (g₁ * gkPlaceRestriction K v σ₀))
      let P₂' : GeometricPoints W := (pointRep W).ρ (gkPlaceRestriction K v τ₀⁻¹) P₂
      have h_unfold :
          (show GeometricPoints W from
            idx2TraceFun N g₁ hcov₁ (pointRep W) z (gkPlaceRestriction K v σ₀)) =
          P₁ + (show GeometricPoints W from (pointRep W).ρ g₁⁻¹ P₂) := rfl
      rw [h_unfold, map_add]
      have h₁ : Point.map (W' := W.toAffine) (placeQbarMap K v) P₁ =
          (show (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point from
            z_v (idx2Retract N_v τ₀ hcov_v σ₀)) := by
        dsimp only [P₁, z_v]
        rw [hret σ₀]
      have h₂ : Point.map (W' := W.toAffine) (placeQbarMap K v)
            (show GeometricPoints W from (pointRep W).ρ g₁⁻¹ P₂) =
          (show (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point from
            A_v.ρ τ₀⁻¹ (z_v (idx2Retract N_v τ₀ hcov_v (τ₀ * σ₀)))) := by
        have hP₂ : P₂ = z ⟨gkPlaceRestriction K v
            (idx2Retract N_v τ₀ hcov_v (τ₀ * σ₀)).val,
            (idx2Retract N_v τ₀ hcov_v (τ₀ * σ₀)).prop⟩ := by
          dsimp only [P₂]
          rw [hg₁_mul, hret (τ₀ * σ₀)]
        have h_g1_P2 : (show GeometricPoints W from (pointRep W).ρ g₁⁻¹ P₂) = P₂' :=
          congrArg (fun g : GK K ↦ (show GeometricPoints W from (pointRep W).ρ g P₂)) hg₁_inv
        have hinter₂ : Point.map (W' := W.toAffine) (placeQbarMap K v) P₂' =
            Point.map (W' := W.toAffine) (absAutOver K v.Completion τ₀⁻¹).toAlgHom
              (Point.map (W' := W.toAffine) (placeQbarMap K v) P₂) :=
          placePointMap_intertwines K v W τ₀⁻¹ P₂
        rw [h_g1_P2, hinter₂, hP₂]
        rfl
      rw [h₁, h₂]
      rfl
    have htr_cob : (show (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point from
        idx2TraceFun N_v τ₀ hcov_v A_v z_v σ₀) =
      Point.map (W' := W.toAffine) (absAutOver K v.Completion σ₀).toAlgHom b_tr_pt - b_tr_pt :=
      idx2TraceFun_coboundary N_v τ₀ hτ₀_v hcov_v A_v z_v b₀_av hz_v σ₀
    have hc₀_inter :
        Point.map (W' := W.toAffine) (placeQbarMap K v)
          ((pointRep W).ρ (gkPlaceRestriction K v σ₀) c₀_pt) =
        Point.map (W' := W.toAffine) (absAutOver K v.Completion σ₀).toAlgHom c₀_v_pt :=
      placePointMap_intertwines K v W σ₀ c₀_pt
    change Point.map (W' := W.toAffine) (placeQbarMap K v)
        (show GeometricPoints W from Z_tr (gkPlaceRestriction K v σ₀)) =
      Point.map (W' := W.toAffine) (absAutOver K v.Completion σ₀).toAlgHom (b_tr_pt - c₀_v_pt) -
        (b_tr_pt - c₀_v_pt)
    rw [hZ_diff, map_sub, map_sub, htr_map, htr_cob, hc₀_inter, map_sub]
    abel

end QuadraticShaTrace

/-! ## Section 5: Quadratic-Twist `[2]`-Isogeny on `Ш`, Finiteness Equivalence, and `2`-Power Ratio -/

section QuadraticTwistShaSplitting

attribute [local instance] qbAlg

private def shortTwistGeomEquiv
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (A B e : K) (s : L) (hs0 : s ≠ 0)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e) :
    GeometricPoints (shortWeierstrassCurve A B) ≃+
      GeometricPoints (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) :=
  letI := incAlg hKL
  (geomPointEquiv hKL (shortWeierstrassCurve A B)).symm.trans
    ((eqVariableChangePointEquiv (Ω := qbar) (⟨Units.mk0 s hs0, 0, 0, 0⟩ : VariableChange L)
        (short_twist_change A B e s hs0 hs)).trans
      (geomPointEquiv hKL (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))))

private theorem shortTwistGeomEquiv_some
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (A B e : K) (s : L) (hs0 : s ≠ 0)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    (x y : qbar)
    (hns : ((shortWeierstrassCurve A B).toAffine ⁄ qbar).Nonsingular x y) :
    ∃ hns' : ((shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine ⁄ qbar).Nonsingular
        ((inclAlg L s) ^ 2 * x + 0)
        ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0),
      shortTwistGeomEquiv hKL A B e s hs0 hs (Point.some x y hns) =
        Point.some ((inclAlg L s) ^ 2 * x + 0)
          ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0) hns' :=
  ⟨_, rfl⟩

private theorem shortTwistGeomEquiv_comm_of_mem
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (A B e : K) (s : L) (hs0 : s ≠ 0)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    {γ : GK K} (hγ : γ ∈ GKrel K L)
    (P : GeometricPoints (shortWeierstrassCurve A B)) :
    shortTwistGeomEquiv hKL A B e s hs0 hs
        ((pointRep (shortWeierstrassCurve A B)).ρ γ P) =
      (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ
        (shortTwistGeomEquiv hKL A B e s hs0 hs P) := by
  let := incAlg hKL
  cases P with
  | zero => rfl
  | some x y hns =>
    have hγ_s : (γ : GQ) (inclAlg L s) = inclAlg L s := mem_GK_iff_alg.mp hγ s
    have hρ₀ : ∃ h₁, (pointRep (shortWeierstrassCurve A B)).ρ γ (Point.some x y hns) =
        Point.some ((γ : GQ) x) ((γ : GQ) y) h₁ := by
      have heq : (pointRep (shortWeierstrassCurve A B)).ρ γ (Point.some x y hns) =
          Point.map (W' := (shortWeierstrassCurve A B).toAffine)
            (GKEquiv K γ).toAlgHom (Point.some x y hns) := rfl
      rw [heq, Point.map_some]
      exact ⟨_, rfl⟩
    obtain ⟨h₁, hρ₀⟩ := hρ₀
    obtain ⟨h₂, hE₂⟩ := shortTwistGeomEquiv_some hKL A B e s hs0 hs ((γ : GQ) x) ((γ : GQ) y) h₁
    obtain ⟨h₃, hE₃⟩ := shortTwistGeomEquiv_some hKL A B e s hs0 hs x y hns
    have hρ_tw : ∃ h₄,
        (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ
          (Point.some ((inclAlg L s) ^ 2 * x + 0)
            ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0) h₃) =
        Point.some ((γ : GQ) ((inclAlg L s) ^ 2 * x + 0))
          ((γ : GQ) ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0)) h₄ := by
      have heq :
          (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ
            (Point.some ((inclAlg L s) ^ 2 * x + 0)
              ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0) h₃) =
          Point.map (W' := (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine)
            (GKEquiv K γ).toAlgHom
            (Point.some ((inclAlg L s) ^ 2 * x + 0)
              ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0) h₃) := rfl
      rw [heq, Point.map_some]
      exact ⟨_, rfl⟩
    obtain ⟨h₄, hρ_tw⟩ := hρ_tw
    rw [hρ₀, hE₂, hE₃, hρ_tw, Point.some.injEq]
    simp only [map_add, map_mul, map_pow, map_zero, hγ_s]
    exact ⟨trivial, trivial⟩

private theorem shortTwistGeomEquiv_anticomm_of_not_mem
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    [(GKrel K L).Normal]
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (A B e : K) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    {γ : GK K} (hγ : γ ∉ GKrel K L)
    (P : GeometricPoints (shortWeierstrassCurve A B)) :
    shortTwistGeomEquiv hKL A B e s hs0 hs
        ((pointRep (shortWeierstrassCurve A B)).ρ γ P) =
      - (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ
          (shortTwistGeomEquiv hKL A B e s hs0 hs P) := by
  let := incAlg hKL
  cases P with
  | zero => rfl
  | some x y hns =>
    have : IsGalois K L := galoisRel hKL
    have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
    have hc : Nat.card Gal(L / K) = 2 := (IsGalois.card_aut_eq_finrank K L).trans d
    obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (1 : Gal(L / K))).mp hc
    have hg_ne : g ≠ 1 := by
      rintro rfl
      exact hs0 (self_eq_neg.mp hsg)
    have hγ_ne : restrictRel hKL γ ≠ 1 := by
      intro h1
      apply hγ
      rw [← ker_restrictRel hKL]
      exact h1
    have hγ_g : restrictRel hKL γ = g := (hu _ hγ_ne).trans (hu g hg_ne).symm
    have hγ_s : (γ : GQ) (inclAlg L s) = - inclAlg L s := by
      rw [← inclAlg_restrictRel hKL γ s, hγ_g, hsg, map_neg]
    have hρ₀ : ∃ h₁, (pointRep (shortWeierstrassCurve A B)).ρ γ (Point.some x y hns) =
        Point.some ((γ : GQ) x) ((γ : GQ) y) h₁ := by
      have heq : (pointRep (shortWeierstrassCurve A B)).ρ γ (Point.some x y hns) =
          Point.map (W' := (shortWeierstrassCurve A B).toAffine)
            (GKEquiv K γ).toAlgHom (Point.some x y hns) := rfl
      rw [heq, Point.map_some]
      exact ⟨_, rfl⟩
    obtain ⟨h₁, hρ₀⟩ := hρ₀
    obtain ⟨h₂, hE₂⟩ := shortTwistGeomEquiv_some hKL A B e s hs0 hs ((γ : GQ) x) ((γ : GQ) y) h₁
    obtain ⟨h₃, hE₃⟩ := shortTwistGeomEquiv_some hKL A B e s hs0 hs x y hns
    have hρ_tw : ∃ h₄,
        (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ
          (Point.some ((inclAlg L s) ^ 2 * x + 0)
            ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0) h₃) =
        Point.some ((γ : GQ) ((inclAlg L s) ^ 2 * x + 0))
          ((γ : GQ) ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0)) h₄ := by
      have heq :
          (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ
            (Point.some ((inclAlg L s) ^ 2 * x + 0)
              ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0) h₃) =
          Point.map (W' := (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine)
            (GKEquiv K γ).toAlgHom
            (Point.some ((inclAlg L s) ^ 2 * x + 0)
              ((inclAlg L s) ^ 3 * y + (inclAlg L s) ^ 2 * 0 * x + 0) h₃) := rfl
      rw [heq, Point.map_some]
      exact ⟨_, rfl⟩
    obtain ⟨h₄, hρ_tw⟩ := hρ_tw
    rw [hρ₀, hE₂, hE₃, hρ_tw]
    change Point.some _ _ h₂ =
      - (Point.some _ _ h₄ : GeometricPoints (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    rw [Point.neg_some, Point.some.injEq]
    simp only [Affine.negY, shortWeierstrassCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, map_add, map_mul, map_pow, map_zero, hγ_s]
    constructor <;> ring

private theorem shortTwistGeomEquiv_symm_comm_of_mem
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (A B e : K) (s : L) (hs0 : s ≠ 0)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    {γ : GK K} (hγ : γ ∈ GKrel K L)
    (Q : GeometricPoints (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    (shortTwistGeomEquiv hKL A B e s hs0 hs).symm
        ((pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ Q) =
      (pointRep (shortWeierstrassCurve A B)).ρ γ
        ((shortTwistGeomEquiv hKL A B e s hs0 hs).symm Q) := by
  let P := (shortTwistGeomEquiv hKL A B e s hs0 hs).symm Q
  have hQ : Q = shortTwistGeomEquiv hKL A B e s hs0 hs P :=
    ((shortTwistGeomEquiv hKL A B e s hs0 hs).apply_symm_apply Q).symm
  have hcomm := shortTwistGeomEquiv_comm_of_mem hKL A B e s hs0 hs hγ P
  apply (shortTwistGeomEquiv hKL A B e s hs0 hs).injective
  have hlhs : shortTwistGeomEquiv hKL A B e s hs0 hs
      ((shortTwistGeomEquiv hKL A B e s hs0 hs).symm
        ((pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ Q)) =
      (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ Q :=
    (shortTwistGeomEquiv hKL A B e s hs0 hs).apply_symm_apply _
  rw [hlhs, hcomm]
  exact congrArg (fun R : GeometricPoints _ ↦
    (show GeometricPoints _ from (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ R))
    hQ

private theorem shortTwistGeomEquiv_symm_anticomm_of_not_mem
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    [(GKrel K L).Normal]
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (A B e : K) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    {γ : GK K} (hγ : γ ∉ GKrel K L)
    (Q : GeometricPoints (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    (shortTwistGeomEquiv hKL A B e s hs0 hs).symm
        ((pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ Q) =
      - (pointRep (shortWeierstrassCurve A B)).ρ γ
          ((shortTwistGeomEquiv hKL A B e s hs0 hs).symm Q) := by
  let P := (shortTwistGeomEquiv hKL A B e s hs0 hs).symm Q
  have hQ : Q = shortTwistGeomEquiv hKL A B e s hs0 hs P :=
    ((shortTwistGeomEquiv hKL A B e s hs0 hs).apply_symm_apply Q).symm
  have hanti := shortTwistGeomEquiv_anticomm_of_not_mem hKL d g A B e s hs0 hsg hs hγ P
  apply (shortTwistGeomEquiv hKL A B e s hs0 hs).injective
  have hlhs : shortTwistGeomEquiv hKL A B e s hs0 hs
      ((shortTwistGeomEquiv hKL A B e s hs0 hs).symm
        ((pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ Q)) =
      (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ Q :=
    (shortTwistGeomEquiv hKL A B e s hs0 hs).apply_symm_apply _
  have hrhs : shortTwistGeomEquiv hKL A B e s hs0 hs
      (- (show GeometricPoints _ from (pointRep (shortWeierstrassCurve A B)).ρ γ P)) =
      - shortTwistGeomEquiv hKL A B e s hs0 hs
          ((pointRep (shortWeierstrassCurve A B)).ρ γ P) :=
    map_neg (shortTwistGeomEquiv hKL A B e s hs0 hs) _
  let EP_γ : GeometricPoints (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) :=
    (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ
      (shortTwistGeomEquiv hKL A B e s hs0 hs P)
  have hanti' : shortTwistGeomEquiv hKL A B e s hs0 hs
      ((pointRep (shortWeierstrassCurve A B)).ρ γ P) = - EP_γ := hanti
  change shortTwistGeomEquiv hKL A B e s hs0 hs
      ((shortTwistGeomEquiv hKL A B e s hs0 hs).symm
        ((pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ Q)) =
    shortTwistGeomEquiv hKL A B e s hs0 hs
      (- (show GeometricPoints _ from (pointRep (shortWeierstrassCurve A B)).ρ γ P))
  rw [hlhs, hrhs, hanti', neg_neg]
  exact congrArg (fun R : GeometricPoints _ ↦
    (show GeometricPoints _ from (pointRep (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))).ρ γ R))
    hQ

private theorem nativeH1TransportEquiv_nativeCoeffMap
    {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
    [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
    (φ : H₁ ≃ₜ* H₂) {B₁ B₂ : Rep ℤ H₁} {C₁ C₂ : Rep ℤ H₂}
    (hB₁ : ∀ a : B₁, IsLocallyConstant (fun g : H₁ ↦ B₁.ρ g a))
    (hB₂ : ∀ a : B₂, IsLocallyConstant (fun g : H₁ ↦ B₂.ρ g a))
    (hC₁ : ∀ a : C₁, IsLocallyConstant (fun g : H₂ ↦ C₁.ρ g a))
    (hC₂ : ∀ a : C₂, IsLocallyConstant (fun g : H₂ ↦ C₂.ρ g a))
    (e₁ : B₁ ≃+ C₁) (he₁ : ∀ g : H₁, ∀ a : B₁, e₁ (B₁.ρ g a) = C₁.ρ (φ g) (e₁ a))
    (e₂ : B₂ ≃+ C₂) (he₂ : ∀ g : H₁, ∀ a : B₂, e₂ (B₂.ρ g a) = C₂.ρ (φ g) (e₂ a))
    (f_B : B₁ ⟶ B₂) (f_C : C₁ ⟶ C₂)
    (hcomm : ∀ b : B₁, f_C.hom (e₁ b) = e₂ (f_B.hom b))
    (y : nativeH1 B₁) :
    nativeH1Equiv φ hB₂ hC₂ e₂ he₂ (nativeCoeffMap f_B y) =
      nativeCoeffMap f_C (nativeH1Equiv φ hB₁ hC₁ e₁ he₁ y) :=
  nativeH1Equiv_natural φ hB₁ hB₂ hC₁ hC₂ e₁ he₁ e₂ he₂ f_B f_C
    (fun b ↦ (hcomm b).symm) y

private def resIntertwiner {G : Type} [Group G] (N : Subgroup G) {A₁ A₂ : Rep ℤ G}
    (E : A₁ →ₗ[ℤ] A₂)
    (hE_mem : ∀ {s : G}, s ∈ N → ∀ a : A₁, E (A₁.ρ s a) = A₂.ρ s (E a)) :
    Rep.res N.subtype A₁ ⟶ Rep.res N.subtype A₂ :=
  Rep.ofHom ⟨E, fun s ↦ LinearMap.ext fun a ↦ hE_mem s.prop a⟩

private theorem nativeCoeffMap_res_nativeConjH1Map
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (A₁ A₂ : Rep ℤ G)
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : G ↦ A₁.ρ g a))
    (hA₂ : ∀ a : A₂, IsLocallyConstant (fun g : G ↦ A₂.ρ g a))
    (E : A₁ →ₗ[ℤ] A₂)
    (hE_mem : ∀ {s : G}, s ∈ N → ∀ a : A₁, E (A₁.ρ s a) = A₂.ρ s (E a))
    (hE_not : ∀ {x : G}, x ∉ N → ∀ a : A₁, E (A₁.ρ x a) = - A₂.ρ x (E a))
    (y_rel : nativeH1 (Rep.res N.subtype A₁)) :
    nativeCoeffMap (resIntertwiner N E hE_mem) (nativeConjMap A₁ N g₀⁻¹ y_rel) =
      - nativeConjMap A₂ N g₀⁻¹ (nativeCoeffMap (resIntertwiner N E hE_mem) y_rel) := by
  let hAN₁ := restricted_orbit_locallyConstant A₁ N hA₁
  let hAN₂ := restricted_orbit_locallyConstant A₂ N hA₂
  let f_E := resIntertwiner N E hE_mem
  let conj_hom : N →ₜ* N := conjGroupHom N g₀⁻¹
  let coeff₁ := conjCoeffHom A₁ N g₀⁻¹
  let coeff₂ := conjCoeffHom A₂ N g₀⁻¹
  have hg₀_inv : g₀⁻¹ ∉ N := fun h ↦ hg₀ (N.inv_mem_iff.mp h)
  apply (discreteH1Comparison (Rep.res N.subtype A₂) hAN₂).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A₁) hAN₁ y_rel).prop
  have hm₁ := discreteH1Comparison_natural f_E hAN₁ hAN₂ (nativeConjMap A₁ N g₀⁻¹ y_rel)
  have hm_c₁ := discreteH1Comparison_map conj_hom coeff₁ hAN₁ hAN₁ y_rel
  have hm_c₂ := discreteH1Comparison_map conj_hom coeff₂ hAN₂ hAN₂ (nativeCoeffMap f_E y_rel)
  have hm₂ := discreteH1Comparison_natural f_E hAN₁ hAN₂ y_rel
  rw [congrArg Subtype.val hm₁, map_neg, Submodule.coe_neg]
  change (groupCohomology.map (MonoidHom.id N) f_E 1)
      ((discreteH1Comparison _ hAN₁ (nativeConjMap A₁ N g₀⁻¹ y_rel)).val) =
    - ((discreteH1Comparison _ hAN₂ (nativeConjMap A₂ N g₀⁻¹ (nativeCoeffMap f_E y_rel))).val)
  have hd_c₁ : nativeConjMap A₁ N g₀⁻¹ y_rel =
      _root_.ContinuousCohomology.map conj_hom (discreteTopHom coeff₁) 1 y_rel := rfl
  have hd_c₂ : nativeConjMap A₂ N g₀⁻¹ (nativeCoeffMap f_E y_rel) =
      _root_.ContinuousCohomology.map conj_hom (discreteTopHom coeff₂) 1
        (nativeCoeffMap f_E y_rel) := rfl
  rw [hd_c₁, congrArg Subtype.val hm_c₁, hd_c₂, congrArg Subtype.val hm_c₂]
  change (groupCohomology.map (MonoidHom.id N) f_E 1)
      ((groupCohomology.map (conj_hom : N →* N) coeff₁ 1)
        ((discreteH1Comparison _ hAN₁ y_rel).val)) =
    - ((groupCohomology.map (conj_hom : N →* N) coeff₂ 1)
        ((discreteH1Comparison _ hAN₂ (nativeCoeffMap f_E y_rel)).val))
  rw [congrArg Subtype.val hm₂]
  change (groupCohomology.map (MonoidHom.id N) f_E 1)
      ((groupCohomology.map (conj_hom : N →* N) coeff₁ 1)
        ((discreteH1Comparison _ hAN₁ y_rel).val)) =
    - ((groupCohomology.map (conj_hom : N →* N) coeff₂ 1)
        ((groupCohomology.map (MonoidHom.id N) f_E 1)
          ((discreteH1Comparison _ hAN₁ y_rel).val)))
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply,
    ← map_neg]
  congr 1
  apply Subtype.ext
  funext s
  change E (A₁.ρ g₀⁻¹ (z (conjGroupHom N g₀⁻¹ s))) =
    - A₂.ρ g₀⁻¹ (E (z (conjGroupHom N g₀⁻¹ s)))
  exact hE_not hg₀_inv (z (conjGroupHom N g₀⁻¹ s))

private theorem corestrictionH1_twisted_restriction
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [LocallyCompactSpace G]
    (N : Subgroup G) [N.Normal] (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A₁ A₂ : Rep ℤ G)
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : G ↦ A₁.ρ g a))
    (hA₂ : ∀ a : A₂, IsLocallyConstant (fun g : G ↦ A₂.ρ g a))
    (E : A₁ →ₗ[ℤ] A₂)
    (hE_mem : ∀ {s : G}, s ∈ N → ∀ a : A₁, E (A₁.ρ s a) = A₂.ρ s (E a))
    (hE_not : ∀ {x : G}, x ∉ N → ∀ a : A₁, E (A₁.ρ x a) = - A₂.ρ x (E a))
    (x : nativeH1 A₁) :
    nativeCorestrictionH1 N hN_open A₂
      (nativeCoeffMap (resIntertwiner N E hE_mem) (nativeRestriction A₁ N x)) = 0 := by
  let hAN₁ := restricted_orbit_locallyConstant A₁ N hA₁
  let hAN₂ := restricted_orbit_locallyConstant A₂ N hA₂
  let f_E := resIntertwiner N E hE_mem
  let inc_hom : N →ₜ* G := ⟨N.subtype, continuous_subtype_val⟩
  apply (discreteH1Comparison A₂ hA₂).injective
  apply Subtype.ext
  obtain ⟨Z, _, hZ⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison A₁ hA₁ x).prop
  let z_res := mapCocycles₁ N.subtype (𝟙 (Rep.res N.subtype A₁)) Z
  let z₂ := mapCocycles₁ (MonoidHom.id N) f_E z_res
  have hz₂ : H1π (Rep.res N.subtype A₂) z₂ =
      (discreteH1Comparison _ hAN₂ (nativeCoeffMap f_E (nativeRestriction A₁ N x))).val := by
    have hm_E := discreteH1Comparison_natural f_E hAN₁ hAN₂ (nativeRestriction A₁ N x)
    have hm_res := discreteH1Comparison_map inc_hom (𝟙 (Rep.res N.subtype A₁)) hA₁ hAN₁ x
    have hd_res : nativeRestriction A₁ N x =
        _root_.ContinuousCohomology.map inc_hom (discreteTopHom (𝟙 (Rep.res N.subtype A₁))) 1 x :=
      rfl
    rw [congrArg Subtype.val hm_E]
    change H1π _ z₂ =
      (groupCohomology.map (MonoidHom.id N) f_E 1)
        ((discreteH1Comparison _ hAN₁ (nativeRestriction A₁ N x)).val)
    rw [hd_res, congrArg Subtype.val hm_res]
    change H1π _ z₂ =
      (groupCohomology.map (MonoidHom.id N) f_E 1)
        ((groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A₁)) 1)
          ((discreteH1Comparison A₁ hA₁ x).val))
    rw [← hZ, H1π_comp_map_apply, H1π_comp_map_apply]
  have htr := nativeCorestrictionH1_idx2_cocycle N hN_open g₀ hg₀ hcov A₂ hA₂
    (nativeCoeffMap f_E (nativeRestriction A₁ N x)) z₂ hz₂
  rw [map_zero, Submodule.coe_zero, htr, ← map_zero (ConcreteCategory.hom (H1π A₂)), H1π_eq_iff]
  refine ⟨E (A₁.ρ g₀⁻¹ (Z g₀)), funext fun γ ↦ ?_⟩
  have htw := idx2TraceFun_comp_twisted_res N g₀ hg₀ hcov A₁ A₂ E.toAddMonoidHom hE_mem hE_not Z γ
  change A₂.ρ γ (E (A₁.ρ g₀⁻¹ (Z g₀))) - E (A₁.ρ g₀⁻¹ (Z g₀)) =
    idx2TraceFun N g₀ hcov A₂ (fun s : N ↦ E (Z s.val)) γ - 0
  rw [sub_zero]
  exact htw.symm

private theorem pointH1RelEquiv_shortTwist
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (A B e : K) (s : L) (hs0 : s ≠ 0)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    (y : letI := incAlg hKL;
      nativeH1 (pointRep ((shortWeierstrassCurve A B).baseChange L))) :
    letI := incAlg hKL
    pointH1RelEquiv hKL (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))
      (pointH1Equiv_eqVariableChange L (⟨Units.mk0 s hs0, 0, 0, 0⟩ : VariableChange L)
        (short_twist_change A B e s hs0 hs) y) =
    nativeCoeffMap
      (resIntertwiner (GKrel K L) (shortTwistGeomEquiv hKL A B e s hs0 hs).toIntLinearEquiv.toLinearMap
        (fun hγ P ↦ shortTwistGeomEquiv_comm_of_mem hKL A B e s hs0 hs hγ P))
      (pointH1RelEquiv hKL (shortWeierstrassCurve A B) y) := by
  let := incAlg hKL
  let W₀ := shortWeierstrassCurve A B
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let C_s : VariableChange L := ⟨Units.mk0 s hs0, 0, 0, 0⟩
  let h_tw := short_twist_change A B e s hs0 hs
  have hy_eq : pointH1Equiv_eqVariableChange L C_s h_tw y =
      nativeCoeffMap (pointRepHom_eqVariableChange L C_s h_tw) y := rfl
  have hcomm (P : GeometricPoints (W₀.baseChange L)) :
      shortTwistGeomEquiv hKL A B e s hs0 hs (geomPointEquiv hKL W₀ P) =
        geomPointEquiv hKL W_tw (eqVariableChangePointEquiv (Ω := qbar) C_s h_tw P) := by
    dsimp only [shortTwistGeomEquiv, AddEquiv.trans_apply]
    rw [(geomPointEquiv hKL W₀).symm_apply_apply]
  have hmain := nativeH1TransportEquiv_nativeCoeffMap (gkRelHomeo hKL)
    (B₁ := pointRep (W₀.baseChange L)) (B₂ := pointRep (W_tw.baseChange L))
    (C₁ := Rep.res (GKrel K L).subtype (pointRep W₀))
    (C₂ := Rep.res (GKrel K L).subtype (pointRep W_tw))
    (locallyConstant_pointOrbit (W₀.baseChange L))
    (locallyConstant_pointOrbit (W_tw.baseChange L))
    (restricted_orbit_locallyConstant (pointRep W₀) (GKrel K L) (locallyConstant_pointOrbit W₀))
    (restricted_orbit_locallyConstant (pointRep W_tw) (GKrel K L)
      (locallyConstant_pointOrbit W_tw))
    (geomPointEquiv hKL W₀) (fun g P ↦ geomPointEquiv_intertwines hKL W₀ g P)
    (geomPointEquiv hKL W_tw) (fun g P ↦ geomPointEquiv_intertwines hKL W_tw g P)
    (pointRepHom_eqVariableChange L C_s h_tw)
    (resIntertwiner (GKrel K L) (shortTwistGeomEquiv hKL A B e s hs0 hs).toIntLinearEquiv.toLinearMap
      (fun hγ P ↦ shortTwistGeomEquiv_comm_of_mem hKL A B e s hs0 hs hγ P))
    hcomm y
  rw [hy_eq]
  exact hmain

private theorem pointH1RelEquiv_shortTwist_symm
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (A B e : K) (s : L) (hs0 : s ≠ 0)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    (y : letI := incAlg hKL;
      nativeH1 (pointRep ((shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).baseChange L))) :
    letI := incAlg hKL
    pointH1RelEquiv hKL (shortWeierstrassCurve A B)
      ((pointH1Equiv_eqVariableChange L (⟨Units.mk0 s hs0, 0, 0, 0⟩ : VariableChange L)
        (short_twist_change A B e s hs0 hs)).symm y) =
    nativeCoeffMap
      (resIntertwiner (GKrel K L) (shortTwistGeomEquiv hKL A B e s hs0 hs).symm.toIntLinearEquiv.toLinearMap
        (fun hγ Q ↦ shortTwistGeomEquiv_symm_comm_of_mem hKL A B e s hs0 hs hγ Q))
      (pointH1RelEquiv hKL (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) y) := by
  let := incAlg hKL
  let W₀ := shortWeierstrassCurve A B
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let C_s : VariableChange L := ⟨Units.mk0 s hs0, 0, 0, 0⟩
  let h_tw := short_twist_change A B e s hs0 hs
  have hy_eq : (pointH1Equiv_eqVariableChange L C_s h_tw).symm y =
      nativeCoeffMap (pointRepInv_eqVariableChange L C_s h_tw) y := rfl
  have hcomm (Q : GeometricPoints (W_tw.baseChange L)) :
      (shortTwistGeomEquiv hKL A B e s hs0 hs).symm (geomPointEquiv hKL W_tw Q) =
        geomPointEquiv hKL W₀ ((eqVariableChangePointEquiv (Ω := qbar) C_s h_tw).symm Q) := by
    dsimp only [shortTwistGeomEquiv, AddEquiv.symm_trans_apply]
    rw [(geomPointEquiv hKL W_tw).symm_apply_apply, AddEquiv.symm_symm]
  have hmain := nativeH1TransportEquiv_nativeCoeffMap (gkRelHomeo hKL)
    (B₁ := pointRep (W_tw.baseChange L)) (B₂ := pointRep (W₀.baseChange L))
    (C₁ := Rep.res (GKrel K L).subtype (pointRep W_tw))
    (C₂ := Rep.res (GKrel K L).subtype (pointRep W₀))
    (locallyConstant_pointOrbit (W_tw.baseChange L))
    (locallyConstant_pointOrbit (W₀.baseChange L))
    (restricted_orbit_locallyConstant (pointRep W_tw) (GKrel K L)
      (locallyConstant_pointOrbit W_tw))
    (restricted_orbit_locallyConstant (pointRep W₀) (GKrel K L) (locallyConstant_pointOrbit W₀))
    (geomPointEquiv hKL W_tw) (fun g P ↦ geomPointEquiv_intertwines hKL W_tw g P)
    (geomPointEquiv hKL W₀) (fun g P ↦ geomPointEquiv_intertwines hKL W₀ g P)
    (pointRepInv_eqVariableChange L C_s h_tw)
    (resIntertwiner (GKrel K L) (shortTwistGeomEquiv hKL A B e s hs0 hs).symm.toIntLinearEquiv.toLinearMap
      (fun hγ Q ↦ shortTwistGeomEquiv_symm_comm_of_mem hKL A B e s hs0 hs hγ Q))
    hcomm y
  rw [hy_eq]
  exact hmain

/-- The intrinsic corestriction restricted to Sha. The index-two coset
witness is used only to prove local vanishing; the underlying homomorphism
is independent of it. -/
def quadPointShaCorestrict
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    [(GKrel K L).Normal]
    (g₀ : GK K) (hg₀ : g₀ ∉ GKrel K L)
    (hcov : ∀ x : GK K, x ∈ GKrel K L ∨ x * g₀⁻¹ ∈ GKrel K L)
    (W : WeierstrassCurve K) :
    letI := incAlg hKL
    pointSha L (W.baseChange L) →+ pointSha K W :=
  letI := incAlg hKL
  ((quadCorestrictH1 hKL W).comp (pointSha L (W.baseChange L)).subtype).codRestrict
    (pointSha K W) fun y ↦ quadCorestrictH1_mem_pointSha hKL d g₀ hg₀ hcov W y.2

/-- The coset witness in the local-vanishing argument does not change the
induced map on Sha. -/
theorem quadPointShaCorestrict_choice_independent
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    [(GKrel K L).Normal] (g₀ g₁ : GK K)
    (h₀ : g₀ ∉ GKrel K L) (h₁ : g₁ ∉ GKrel K L)
    (hc₀ : ∀ x : GK K, x ∈ GKrel K L ∨ x * g₀⁻¹ ∈ GKrel K L)
    (hc₁ : ∀ x : GK K, x ∈ GKrel K L ∨ x * g₁⁻¹ ∈ GKrel K L)
    (W : WeierstrassCurve K) :
    letI := incAlg hKL
    quadPointShaCorestrict hKL d g₀ h₀ hc₀ W =
      quadPointShaCorestrict hKL d g₁ h₁ hc₁ W := by
  let := incAlg hKL
  ext y
  rfl

theorem exists_quad_galois_lift
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L) {s : L} (hs0 : s ≠ 0) (hsg : g s = -s) :
    letI := incAlg hKL
    ∃ (_ : (GKrel K L).Normal) (g₀ : GK K), g₀ ∉ GKrel K L ∧
      (∀ x : GK K, x ∈ GKrel K L ∨ x * g₀⁻¹ ∈ GKrel K L) := by
  let := incAlg hKL
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  have : Algebra.IsQuadraticExtension K L := ⟨d⟩
  have : IsGalois K L := inferInstance
  have hnorm : (GKrel K L).Normal := (normal_GKrel_iff hKL).mpr inferInstance
  obtain ⟨g₀, hg₀_eq⟩ := restrictRel_surjective hKL g
  have hg_ne : g ≠ 1 := by
    rintro rfl
    exact hs0 (self_eq_neg.mp hsg)
  have hg₀ : g₀ ∉ GKrel K L := by
    intro hmem
    rw [← ker_restrictRel hKL, MonoidHom.mem_ker, hg₀_eq] at hmem
    exact hg_ne hmem
  exact ⟨hnorm, g₀, hg₀, idx2_cov_of_finrank_two hKL d g₀ hg₀⟩

/-- Explicit `[2]`-isogeny splitting map
`Φ : Ш(W/L) →+ Ш(W/K) × Ш(W_tw/K)` across a quadratic extension `hKL : K ≤ L`
(`Module.finrank K L = 2`), where `C • W = shortWeierstrassCurve A B` and
`W_tw = shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)`. -/
def pointShaQuadraticSplit
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e) :
    letI := incAlg hKL
    pointSha L (W.baseChange L) →+
      pointSha K W × pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) := by
  let := incAlg hKL
  let W₀ := shortWeierstrassCurve A B
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  have hex := exists_quad_galois_lift hKL d g hs0 hsg
  let _ : (GKrel K L).Normal := Classical.choose hex
  let g₀ : GK K := Classical.choose (Classical.choose_spec hex)
  have hg₀ := (Classical.choose_spec (Classical.choose_spec hex)).1
  have hcov := (Classical.choose_spec (Classical.choose_spec hex)).2
  have hC_bc : (C.baseChange L) • W.baseChange L = W₀.baseChange L :=
    (W.map_variableChange C (algebraMap K L)).trans (congrArg (fun V ↦ V.baseChange L) hm)
  let eL : pointSha L (W.baseChange L) ≃+ pointSha L (W₀.baseChange L) :=
    (pointShaEquiv_eqVariableChange L (C.baseChange L) hC_bc).symm
  let eK : pointSha K W₀ ≃+ pointSha K W :=
    pointShaEquiv_eqVariableChange K C hm
  let T_sha : pointSha L (W₀.baseChange L) ≃+ pointSha L (W_tw.baseChange L) :=
    pointShaEquiv_eqVariableChange L (⟨Units.mk0 s hs0, 0, 0, 0⟩ : VariableChange L)
      (short_twist_change A B e s hs0 hs)
  let cor₀ := quadPointShaCorestrict hKL d g₀ hg₀ hcov W₀
  let cor_tw := quadPointShaCorestrict hKL d g₀ hg₀ hcov W_tw
  exact (eK.toAddMonoidHom.comp (cor₀.comp eL.toAddMonoidHom)).prod
    (cor_tw.comp (T_sha.toAddMonoidHom.comp eL.toAddMonoidHom))

/-- The supplied automorphism only certifies the local-vanishing proof;
the splitting homomorphism is independent of that choice. -/
theorem pointShaQuadraticSplit_choice_independent
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g₀ g₁ : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hsg₀ : g₀ s = -s) (hsg₁ : g₁ s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e) :
    letI := incAlg hKL
    pointShaQuadraticSplit hKL d g₀ W C A B e hm s hs0 hsg₀ hs =
      pointShaQuadraticSplit hKL d g₁ W C A B e hm s hs0 hsg₁ hs := by
  let := incAlg hKL
  apply AddMonoidHom.ext
  intro x
  apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- Explicit dual `[2]`-isogeny combination map
`Ψ : Ш(W/K) × Ш(W_tw/K) →+ Ш(W/L)` across a quadratic extension `hKL : K ≤ L`. -/
def pointShaQuadraticCombine
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L)
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e) :
    letI := incAlg hKL
    pointSha K W × pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) →+
      pointSha L (W.baseChange L) := by
  let := incAlg hKL
  let W₀ := shortWeierstrassCurve A B
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  have hC_bc : (C.baseChange L) • W.baseChange L = W₀.baseChange L :=
    (W.map_variableChange C (algebraMap K L)).trans (congrArg (fun V ↦ V.baseChange L) hm)
  let eL : pointSha L (W.baseChange L) ≃+ pointSha L (W₀.baseChange L) :=
    (pointShaEquiv_eqVariableChange L (C.baseChange L) hC_bc).symm
  let eK : pointSha K W₀ ≃+ pointSha K W :=
    pointShaEquiv_eqVariableChange K C hm
  let T_sha : pointSha L (W₀.baseChange L) ≃+ pointSha L (W_tw.baseChange L) :=
    pointShaEquiv_eqVariableChange L (⟨Units.mk0 s hs0, 0, 0, 0⟩ : VariableChange L)
      (short_twist_change A B e s hs0 hs)
  let res₀ := pointShaRestrict hKL W₀
  let res_tw := pointShaRestrict hKL W_tw
  exact eL.symm.toAddMonoidHom.comp
    ((res₀.comp eK.symm.toAddMonoidHom).coprod
      (T_sha.symm.toAddMonoidHom.comp res_tw))

set_option maxHeartbeats 800000 in
theorem pointShaQuadraticSplit_comp_combine
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    (x : pointSha K W × pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    letI := incAlg hKL
    pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs
      (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs x) = (2 : ℕ) • x := by
  let := incAlg hKL
  let W₀ := shortWeierstrassCurve A B
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  have hex := exists_quad_galois_lift hKL d g hs0 hsg
  let _ : (GKrel K L).Normal := Classical.choose hex
  let g₀ : GK K := Classical.choose (Classical.choose_spec hex)
  have hg₀ := (Classical.choose_spec (Classical.choose_spec hex)).1
  have hcov := (Classical.choose_spec (Classical.choose_spec hex)).2
  have hC_bc : (C.baseChange L) • W.baseChange L = W₀.baseChange L :=
    (W.map_variableChange C (algebraMap K L)).trans (congrArg (fun V ↦ V.baseChange L) hm)
  let eL : pointSha L (W.baseChange L) ≃+ pointSha L (W₀.baseChange L) :=
    (pointShaEquiv_eqVariableChange L (C.baseChange L) hC_bc).symm
  let eK : pointSha K W₀ ≃+ pointSha K W :=
    pointShaEquiv_eqVariableChange K C hm
  let C_s : VariableChange L := ⟨Units.mk0 s hs0, 0, 0, 0⟩
  let h_tw := short_twist_change A B e s hs0 hs
  let T_H1 := pointH1Equiv_eqVariableChange L C_s h_tw
  let T_sha : pointSha L (W₀.baseChange L) ≃+ pointSha L (W_tw.baseChange L) :=
    pointShaEquiv_eqVariableChange L C_s h_tw
  let x₀ : pointSha K W₀ := eK.symm x.1
  let x_tw : pointSha K W_tw := x.2
  have h_cross₁ : quadCorestrictH1 hKL W₀
      (T_H1.symm (fullH1Restrict hKL W_tw x_tw.1)) = 0 := by
    dsimp only [quadCorestrictH1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [pointH1RelEquiv_shortTwist_symm hKL A B e s hs0 hs]
    have hrel_tw : pointH1RelEquiv hKL W_tw (fullH1Restrict hKL W_tw x_tw.1) =
        nativeRestriction (pointRep W_tw) (GKrel K L) x_tw.1 :=
      (pointH1RelEquiv hKL W_tw).apply_symm_apply _
    rw [hrel_tw]
    exact corestrictionH1_twisted_restriction (GKrel K L) isOpen_GKrel g₀ hg₀ hcov
      (pointRep W_tw) (pointRep W₀) (locallyConstant_pointOrbit W_tw)
      (locallyConstant_pointOrbit W₀) (shortTwistGeomEquiv hKL A B e s hs0 hs).symm.toIntLinearEquiv.toLinearMap
      (fun hγ Q ↦ shortTwistGeomEquiv_symm_comm_of_mem hKL A B e s hs0 hs hγ Q)
      (fun hγ Q ↦ shortTwistGeomEquiv_symm_anticomm_of_not_mem hKL d g A B e s hs0 hsg hs hγ Q)
      x_tw.1
  have h_cross₂ : quadCorestrictH1 hKL W_tw
      (T_H1 (fullH1Restrict hKL W₀ x₀.1)) = 0 := by
    dsimp only [quadCorestrictH1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [pointH1RelEquiv_shortTwist hKL A B e s hs0 hs]
    have hrel₀ : pointH1RelEquiv hKL W₀ (fullH1Restrict hKL W₀ x₀.1) =
        nativeRestriction (pointRep W₀) (GKrel K L) x₀.1 :=
      (pointH1RelEquiv hKL W₀).apply_symm_apply _
    rw [hrel₀]
    exact corestrictionH1_twisted_restriction (GKrel K L) isOpen_GKrel g₀ hg₀ hcov
      (pointRep W₀) (pointRep W_tw) (locallyConstant_pointOrbit W₀)
      (locallyConstant_pointOrbit W_tw) (shortTwistGeomEquiv hKL A B e s hs0 hs).toIntLinearEquiv.toLinearMap
      (fun hγ P ↦ shortTwistGeomEquiv_comm_of_mem hKL A B e s hs0 hs hγ P)
      (fun hγ P ↦ shortTwistGeomEquiv_anticomm_of_not_mem hKL d g A B e s hs0 hsg hs hγ P)
      x₀.1
  have h_mid : eL (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs x) =
      pointShaRestrict hKL W₀ x₀ + T_sha.symm (pointShaRestrict hKL W_tw x_tw) := by
    unfold pointShaQuadraticCombine
    dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coprod_apply]
    exact eL.apply_symm_apply _
  unfold pointShaQuadraticSplit
  apply Prod.ext
  · change eK (quadPointShaCorestrict hKL d g₀ hg₀ hcov W₀
      (eL (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs x))) = (2 : ℕ) • x.1
    rw [h_mid, map_add]
    have h_fst : quadPointShaCorestrict hKL d g₀ hg₀ hcov W₀
        (pointShaRestrict hKL W₀ x₀) +
      quadPointShaCorestrict hKL d g₀ hg₀ hcov W₀
        (T_sha.symm (pointShaRestrict hKL W_tw x_tw)) = (2 : ℕ) • x₀ := by
      apply Subtype.ext
      change quadCorestrictH1 hKL W₀ (fullH1Restrict hKL W₀ x₀.1) +
        quadCorestrictH1 hKL W₀ (T_H1.symm (fullH1Restrict hKL W_tw x_tw.1)) =
        (2 : ℕ) • x₀.1
      rw [quadCorestrictH1_comp_fullH1Restrict hKL d W₀, h_cross₁, add_zero]
    rw [h_fst, map_nsmul]
    change (2 : ℕ) • eK (eK.symm x.1) = (2 : ℕ) • x.1
    rw [eK.apply_symm_apply]
  · change quadPointShaCorestrict hKL d g₀ hg₀ hcov W_tw
      (T_sha (eL (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs x))) = (2 : ℕ) • x.2
    rw [h_mid, map_add, T_sha.apply_symm_apply, map_add]
    apply Subtype.ext
    change quadCorestrictH1 hKL W_tw (T_H1 (fullH1Restrict hKL W₀ x₀.1)) +
      quadCorestrictH1 hKL W_tw (fullH1Restrict hKL W_tw x_tw.1) =
      (2 : ℕ) • x.2.1
    rw [h_cross₂, zero_add, quadCorestrictH1_comp_fullH1Restrict hKL d W_tw]

set_option maxHeartbeats 800000 in
theorem pointShaQuadraticCombine_comp_split
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    (y : letI := incAlg hKL; pointSha L (W.baseChange L)) :
    letI := incAlg hKL
    pointShaQuadraticCombine hKL W C A B e hm s hs0 hs
      (pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs y) = (2 : ℕ) • y := by
  let := incAlg hKL
  let W₀ := shortWeierstrassCurve A B
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  have hex := exists_quad_galois_lift hKL d g hs0 hsg
  let _ : (GKrel K L).Normal := Classical.choose hex
  let g₀ : GK K := Classical.choose (Classical.choose_spec hex)
  have hg₀ := (Classical.choose_spec (Classical.choose_spec hex)).1
  have hcov := (Classical.choose_spec (Classical.choose_spec hex)).2
  have hC_bc : (C.baseChange L) • W.baseChange L = W₀.baseChange L :=
    (W.map_variableChange C (algebraMap K L)).trans (congrArg (fun V ↦ V.baseChange L) hm)
  let eL : pointSha L (W.baseChange L) ≃+ pointSha L (W₀.baseChange L) :=
    (pointShaEquiv_eqVariableChange L (C.baseChange L) hC_bc).symm
  let eK : pointSha K W₀ ≃+ pointSha K W :=
    pointShaEquiv_eqVariableChange K C hm
  let C_s : VariableChange L := ⟨Units.mk0 s hs0, 0, 0, 0⟩
  let h_tw := short_twist_change A B e s hs0 hs
  let T_H1 := pointH1Equiv_eqVariableChange L C_s h_tw
  let T_sha : pointSha L (W₀.baseChange L) ≃+ pointSha L (W_tw.baseChange L) :=
    pointShaEquiv_eqVariableChange L C_s h_tw
  let y₀ : pointSha L (W₀.baseChange L) := eL y
  have h_anticomm : T_H1 (pointH1Conj hKL W₀ g₀⁻¹ y₀.1) =
      - pointH1Conj hKL W_tw g₀⁻¹ (T_H1 y₀.1) := by
    apply (pointH1RelEquiv hKL W_tw).injective
    rw [map_neg, pointH1RelEquiv_shortTwist hKL A B e s hs0 hs]
    have hc₀ : pointH1RelEquiv hKL W₀ (pointH1Conj hKL W₀ g₀⁻¹ y₀.1) =
        nativeConjMap (pointRep W₀) (GKrel K L) g₀⁻¹ (pointH1RelEquiv hKL W₀ y₀.1) :=
      (pointH1RelEquiv hKL W₀).apply_symm_apply _
    have hc_tw : pointH1RelEquiv hKL W_tw (pointH1Conj hKL W_tw g₀⁻¹ (T_H1 y₀.1)) =
        nativeConjMap (pointRep W_tw) (GKrel K L) g₀⁻¹
          (pointH1RelEquiv hKL W_tw (T_H1 y₀.1)) :=
      (pointH1RelEquiv hKL W_tw).apply_symm_apply _
    rw [hc₀, hc_tw, pointH1RelEquiv_shortTwist hKL A B e s hs0 hs]
    exact nativeCoeffMap_res_nativeConjH1Map (GKrel K L) g₀ hg₀
      (pointRep W₀) (pointRep W_tw) (locallyConstant_pointOrbit W₀)
      (locallyConstant_pointOrbit W_tw) (shortTwistGeomEquiv hKL A B e s hs0 hs).toIntLinearEquiv.toLinearMap
      (fun hγ P ↦ shortTwistGeomEquiv_comm_of_mem hKL A B e s hs0 hs hγ P)
      (fun hγ P ↦ shortTwistGeomEquiv_anticomm_of_not_mem hKL d g A B e s hs0 hsg hs hγ P)
      (pointH1RelEquiv hKL W₀ y₀.1)
  apply eL.injective
  rw [map_nsmul]
  have hlhs : eL (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs
        (pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs y)) =
      pointShaRestrict hKL W₀ (quadPointShaCorestrict hKL d g₀ hg₀ hcov W₀ y₀) +
        T_sha.symm (pointShaRestrict hKL W_tw
          (quadPointShaCorestrict hKL d g₀ hg₀ hcov W_tw (T_sha y₀))) := by
    unfold pointShaQuadraticCombine pointShaQuadraticSplit
    dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coprod_apply,
      AddMonoidHom.prod_apply]
    rw [eL.apply_symm_apply, eK.symm_apply_apply]
  rw [hlhs]
  apply Subtype.ext
  change fullH1Restrict hKL W₀ (quadCorestrictH1 hKL W₀ y₀.1) +
    T_H1.symm (fullH1Restrict hKL W_tw (quadCorestrictH1 hKL W_tw (T_H1 y₀.1))) =
    (2 : ℕ) • y₀.1
  rw [fullH1Restrict_comp_quadCorestrictH1 hKL g₀ hg₀ hcov W₀,
    fullH1Restrict_comp_quadCorestrictH1 hKL g₀ hg₀ hcov W_tw]
  have h_tw_neg : pointH1Conj hKL W_tw g₀⁻¹ (T_H1 y₀.1) =
      - T_H1 (pointH1Conj hKL W₀ g₀⁻¹ y₀.1) := by
    rw [h_anticomm, neg_neg]
  rw [h_tw_neg, map_add, map_neg, T_H1.symm_apply_apply, T_H1.symm_apply_apply, two_nsmul]
  abel

/-- **Unconditional Quadratic Base-Change `Ш`-Finiteness Equivalence**:
For any quadratic extension `hKL : K ≤ L` (`Module.finrank K L = 2`) of algebraic number fields,
elliptic curve `W / K` with `C • W = shortWeierstrassCurve A B`, and nonzero quadratic twist
`W_tw = shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)` (`L = K(√e)`), `Ш(W/L)` is finite if and
only if both `Ш(W/K)` and `Ш(W_tw/K)` are finite. -/
theorem finite_pointSha_quadraticBaseChange_iff
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e) :
    letI := incAlg hKL
    Finite (pointSha L (W.baseChange L)) ↔
      Finite (pointSha K W) ∧
        Finite (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) := by
  let := incAlg hKL
  let W₀ := shortWeierstrassCurve A B
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  have _ : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
  have _ : W_tw.IsElliptic := short_twist_elliptic A B e he
  let Φ := pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs
  let Ψ := pointShaQuadraticCombine hKL W C A B e hm s hs0 hs
  have hΦΨ := pointShaQuadraticSplit_comp_combine hKL d g W C A B e hm s hs0 hsg hs
  have hΨΦ := pointShaQuadraticCombine_comp_split hKL d g W C A B e hm s hs0 hsg hs
  constructor
  · intro hfinL
    have _ : Finite (pointSha L (W.baseChange L)) := hfinL
    have _ : Nonempty (pointSha L (W.baseChange L)) := ⟨0⟩
    let N := Nat.card (pointSha L (W.baseChange L))
    have hN : 2 * N ≠ 0 := mul_ne_zero two_ne_zero Nat.card_pos.ne'
    refine ⟨(finite_pointSha_iff_bounded_exponent K W).mpr ⟨2 * N, hN, fun x₁ ↦ ?_⟩,
      (finite_pointSha_iff_bounded_exponent K W_tw).mpr ⟨2 * N, hN, fun x₂ ↦ ?_⟩⟩
    · have h := hΦΨ (x₁, 0)
      have h2N : (2 * N) • (x₁, (0 : pointSha K W_tw)) = 0 := by
        rw [mul_nsmul, ← h, ← map_nsmul, card_nsmul_eq_zero' (x := Ψ (x₁, 0)), map_zero]
      exact congrArg Prod.fst h2N
    · have h := hΦΨ (0, x₂)
      have h2N : (2 * N) • ((0 : pointSha K W), x₂) = 0 := by
        rw [mul_nsmul, ← h, ← map_nsmul, card_nsmul_eq_zero' (x := Ψ (0, x₂)), map_zero]
      exact congrArg Prod.snd h2N
  · rintro ⟨hfin₁, hfin₂⟩
    have _ : Finite (pointSha K W) := hfin₁
    have _ : Finite (pointSha K W_tw) := hfin₂
    have _ : Nonempty (pointSha K W × pointSha K W_tw) := ⟨0⟩
    let N := Nat.card (pointSha K W × pointSha K W_tw)
    have hN : 2 * N ≠ 0 := mul_ne_zero two_ne_zero Nat.card_pos.ne'
    refine (finite_pointSha_iff_bounded_exponent L (W.baseChange L)).mpr ⟨2 * N, hN, fun y ↦ ?_⟩
    rw [mul_nsmul, ← hΨΦ y, ← map_nsmul, card_nsmul_eq_zero' (x := Φ y), map_zero]

/-- Product decomposition of the actual torsion-by subgroup. -/
def torsionByProdEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] (m : ℤ) :
    AddSubgroup.torsionBy (M₁ × M₂) m ≃+
      AddSubgroup.torsionBy M₁ m × AddSubgroup.torsionBy M₂ m :=
  (AddEquiv.addSubgroupCongr (show AddSubgroup.torsionBy (M₁ × M₂) m =
    (AddSubgroup.torsionBy M₁ m).prod (AddSubgroup.torsionBy M₂ m) from by
      ext x
      exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
        fun h ↦ Prod.ext h.1 h.2⟩)).trans (AddSubgroup.prodEquiv _ _)

/-- **Odd-Torsion Splitting `Ш(W/L)[m] ≃+ Ш(W/K)[m] × Ш(W_tw/K)[m]`**:
For every odd `m : ℕ`, `pointShaN` splits as a direct sum across any quadratic extension `L / K`. -/
def pointShaN_quadraticBaseChange_odd_equiv
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    {m : ℕ} (hodd : Odd m) :
    letI := incAlg hKL
    pointShaN L (W.baseChange L) m ≃+
      pointShaN K W m ×
        pointShaN K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) m :=
  letI := incAlg hKL
  (torsionBy_odd_equiv_of_two_isogeny
      (pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs)
      (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs)
      (pointShaQuadraticSplit_comp_combine hKL d g W C A B e hm s hs0 hsg hs)
      (pointShaQuadraticCombine_comp_split hKL d g W C A B e hm s hs0 hsg hs)
      hodd).trans
    (torsionByProdEquiv (m : ℤ))

/-- Exact odd-torsion cardinality factorization `#Ш(W/L)[m] = #Ш(W/K)[m] · #Ш(W_tw/K)[m]`. -/
theorem card_pointShaN_quadraticBaseChange_of_odd
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    {m : ℕ} (hodd : Odd m) :
    letI := incAlg hKL
    Nat.card (pointShaN L (W.baseChange L) m) =
      Nat.card (pointShaN K W m) *
        Nat.card (pointShaN K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) m) := by
  let := incAlg hKL
  rw [Nat.card_congr
      (pointShaN_quadraticBaseChange_odd_equiv hKL d g W C A B e hm s hs0 hsg hs hodd).toEquiv,
    Nat.card_prod]

/-- **Odd-Primary Splitting `Ш(W/L)[p^∞] ≃+ Ш(W/K)[p^∞] × Ш(W_tw/K)[p^∞]`**:
For every odd integer `p` (in particular every odd prime `p`), the `p`-primary subgroup of `Ш`
splits as a direct sum across any quadratic extension `L / K`. -/
def pointShaPrimary_quadraticBaseChange_odd_equiv
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    {p : ℕ} (hp : Odd p) :
    letI := incAlg hKL
    pointPrimarySha L (W.baseChange L) p ≃+
      pointPrimarySha K W p ×
        pointPrimarySha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) p := by
  let := incAlg hKL
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let P₁ := pointPrimarySha K W p
  let P₂ := pointPrimarySha K W_tw p
  have hP_prod (x : pointSha K W × pointSha K W_tw) :
      x ∈ P₁.prod P₂ ↔ ∃ k : ℕ, (p ^ k) • x = 0 := by
    constructor
    · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      refine ⟨k₁ + k₂, Prod.ext ?_ ?_⟩
      · change (p ^ (k₁ + k₂)) • x.1 = 0
        rw [pow_add, mul_nsmul, hk₁, nsmul_zero]
      · change (p ^ (k₁ + k₂)) • x.2 = 0
        rw [pow_add, mul_comm, mul_nsmul, hk₂, nsmul_zero]
    · rintro ⟨k, hk⟩
      exact ⟨⟨k, congrArg Prod.fst hk⟩, ⟨k, congrArg Prod.snd hk⟩⟩
  exact (primary_odd_equiv_of_two_isogeny
      (pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs)
      (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs)
      (pointShaQuadraticSplit_comp_combine hKL d g W C A B e hm s hs0 hsg hs)
      (pointShaQuadraticCombine_comp_split hKL d g W C A B e hm s hs0 hsg hs)
      hp (pointPrimarySha L (W.baseChange L) p) (fun _ ↦ AddCommGroup.mem_primaryComponent)
      (P₁.prod P₂) hP_prod).trans
    (AddSubgroup.prodEquiv P₁ P₂)

/-- **`2`-Power Tate–Shafarevich Cardinality Ratio Across Quadratic Base Change**:
Whenever `Ш(W/K)` and `Ш(W_tw/K)` are finite, `Ш(W/L)` is finite and `#Ш(W/L)` differs from
`#Ш(W/K) · #Ш(W_tw/K)` exclusively by powers of `2`. -/
theorem exists_two_pow_card_pointSha_quadraticBaseChange
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    (hfin₁ : Finite (pointSha K W))
    (hfin₂ : Finite (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))) :
    letI := incAlg hKL
    ∃ a b : ℕ,
      2 ^ a * Nat.card (pointSha L (W.baseChange L)) =
        2 ^ b * (Nat.card (pointSha K W) *
          Nat.card (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))) := by
  let := incAlg hKL
  have _ : Finite (pointSha K W) := hfin₁
  have _ : Finite (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) := hfin₂
  have _ : Finite (pointSha L (W.baseChange L)) :=
    (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s hs0 hsg hs).mpr
      ⟨hfin₁, hfin₂⟩
  obtain ⟨a, b, hab⟩ := exists_two_pow_card_of_two_isogeny
    (pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs)
    (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs)
    (pointShaQuadraticSplit_comp_combine hKL d g W C A B e hm s hs0 hsg hs)
    (pointShaQuadraticCombine_comp_split hKL d g W C A B e hm s hs0 hsg hs)
  refine ⟨a, b, ?_⟩
  rwa [Nat.card_prod] at hab

/-- Every elliptic curve over every quadratic extension admits the actual
twist comparison, with both maps induced by the intrinsic restriction and
corestriction. The finiteness equivalence requires no additional model
or splitting hypotheses. -/
theorem exists_quadraticSha_split
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    letI := incAlg hKL
    ∃ (C : VariableChange K) (A B e : K) (g : L ≃ₐ[K] L) (s : L)
      (hm : C • W = shortWeierstrassCurve A B) (_he : e ≠ 0) (hs0 : s ≠ 0)
      (hsg : g s = -s) (hs : s ^ 2 = algebraMap K L e),
      (∀ x, pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs
        (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs x) = (2 : ℕ) • x) ∧
      (∀ y, pointShaQuadraticCombine hKL W C A B e hm s hs0 hs
        (pointShaQuadraticSplit hKL d g W C A B e hm s hs0 hsg hs y) = (2 : ℕ) • y) ∧
      (Finite (pointSha L (W.baseChange L)) ↔ Finite (pointSha K W) ∧
        Finite (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))) := by
  let := incAlg hKL
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  obtain ⟨C, A, B, hm⟩ := exists_short_model W
  obtain ⟨g, _, s, e, hs0, he, hsg, hs⟩ := quadratic_extension_anti_fixed_sqrt (L := L) d
  exact ⟨C, A, B, e, g, s, hm, he, hs0, hsg, hs,
    pointShaQuadraticSplit_comp_combine hKL d g W C A B e hm s hs0 hsg hs,
    pointShaQuadraticCombine_comp_split hKL d g W C A B e hm s hs0 hsg hs,
    finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s hs0 hsg hs⟩

end QuadraticTwistShaSplitting

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

end
