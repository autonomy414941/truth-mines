module

public import Mathlib.GroupTheory.PGroup
public import TruthMines.Core.NumberTheory.Arith.Adelic.Often
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.QuadraticBaseChange
public import TruthMines.Results.BirchSwinnertonDyer.ModelInvariance
public import TruthMines.Results.BirchSwinnertonDyer.SelmerShaStructure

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

namespace TruthMines.Results.BirchSwinnertonDyer

open CategoryTheory groupCohomology Module WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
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

private theorem card_nsmul_eq_zero_of_finite {A : Type*} [AddGroup A] [Finite A] (x : A) :
    Nat.card A • x = 0 := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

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
    rw [← mul_assoc, ← hcard₁, mul_nsmul, card_nsmul_eq_zero_of_finite y, nsmul_zero]
  have hkill₂ (x : M₂) : (2 ^ k₂ * M) • x = 0 := by
    dsimp [M]
    rw [show 2 ^ k₂ * (m₁ * m₂) = (2 ^ k₂ * m₂) * m₁ by ring, ← hcard₂, mul_nsmul,
      card_nsmul_eq_zero_of_finite x, nsmul_zero]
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

def repEquivForward {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁]
    [Group H₂] [TopologicalSpace H₂]
    (φ : H₁ ≃ₜ* H₂) {A₁ : Rep ℤ H₁} {A₂ : Rep ℤ H₂} (e : A₁ ≃+ A₂)
    (he : ∀ g : H₁, ∀ a : A₁, e (A₁.ρ g a) = A₂.ρ (φ g) (e a)) :
    Rep.res ((φ.symm : H₂ →ₜ* H₁) : H₂ →* H₁) A₁ ⟶ A₂ :=
  Rep.ofHom ⟨e.toIntLinearEquiv.toLinearMap, fun h₂ ↦ LinearMap.ext fun a ↦ by
    change e (A₁.ρ (φ.symm h₂) a) = A₂.ρ h₂ (e a)
    rw [he (φ.symm h₂) a, ContinuousMulEquiv.apply_symm_apply]⟩

def repEquivBackward {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁]
    [Group H₂] [TopologicalSpace H₂]
    (φ : H₁ ≃ₜ* H₂) {A₁ : Rep ℤ H₁} {A₂ : Rep ℤ H₂} (e : A₁ ≃+ A₂)
    (he : ∀ g : H₁, ∀ a : A₁, e (A₁.ρ g a) = A₂.ρ (φ g) (e a)) :
    Rep.res ((φ : H₁ →ₜ* H₂) : H₁ →* H₂) A₂ ⟶ A₁ :=
  Rep.ofHom ⟨e.symm.toIntLinearEquiv.toLinearMap, fun h₁ ↦ LinearMap.ext fun a ↦ by
    change e.symm (A₂.ρ (φ h₁) a) = A₁.ρ h₁ (e.symm a)
    apply e.injective
    rw [AddEquiv.apply_symm_apply, he h₁ (e.symm a), AddEquiv.apply_symm_apply]⟩

def nativeH1TransportEquiv {H₁ H₂ : Type}
    [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
    [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
    (φ : H₁ ≃ₜ* H₂) {A₁ : Rep ℤ H₁} {A₂ : Rep ℤ H₂}
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : H₁ ↦ A₁.ρ g a))
    (hA₂ : ∀ a : A₂, IsLocallyConstant (fun g : H₂ ↦ A₂.ρ g a))
    (e : A₁ ≃+ A₂) (he : ∀ g : H₁, ∀ a : A₁, e (A₁.ρ g a) = A₂.ρ (φ g) (e a)) :
    nativeH1 A₁ ≃+ nativeH1 A₂ := by
  let φ_inv : H₂ →ₜ* H₁ := φ.symm
  let φ_to : H₁ →ₜ* H₂ := φ
  let f_to := repEquivForward φ e he
  let f_inv := repEquivBackward φ e he
  let toF := _root_.ContinuousCohomology.map φ_inv (discreteTopHom f_to) 1
  let invF := _root_.ContinuousCohomology.map φ_to (discreteTopHom f_inv) 1
  refine
    { toFun := ConcreteCategory.hom toF
      invFun := ConcreteCategory.hom invF
      left_inv := fun x ↦ by
        apply (discreteH1Comparison A₁ hA₁).injective
        apply Subtype.ext
        obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison A₁ hA₁ x).prop
        have hm₁ := discreteH1Comparison_map φ_inv f_to hA₁ hA₂ x
        have hm₂ := discreteH1Comparison_map φ_to f_inv hA₂ hA₁ (toF x)
        rw [congrArg Subtype.val hm₂]
        change (groupCohomology.map (φ_to : H₁ →* H₂) f_inv 1)
          ((discreteH1Comparison A₂ hA₂ (toF x)).val) = _
        rw [congrArg Subtype.val hm₁]
        change (groupCohomology.map (φ_to : H₁ →* H₂) f_inv 1)
          ((groupCohomology.map (φ_inv : H₂ →* H₁) f_to 1)
            ((discreteH1Comparison A₁ hA₁ x).val)) =
          (discreteH1Comparison A₁ hA₁ x).val
        rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply]
        congr 1
        ext g
        change e.symm (e (z (φ.symm (φ g)))) = z g
        rw [ContinuousMulEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      right_inv := fun y ↦ by
        apply (discreteH1Comparison A₂ hA₂).injective
        apply Subtype.ext
        obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison A₂ hA₂ y).prop
        have hm₁ := discreteH1Comparison_map φ_to f_inv hA₂ hA₁ y
        have hm₂ := discreteH1Comparison_map φ_inv f_to hA₁ hA₂ (invF y)
        rw [congrArg Subtype.val hm₂]
        change (groupCohomology.map (φ_inv : H₂ →* H₁) f_to 1)
          ((discreteH1Comparison A₁ hA₁ (invF y)).val) = _
        rw [congrArg Subtype.val hm₁]
        change (groupCohomology.map (φ_inv : H₂ →* H₁) f_to 1)
          ((groupCohomology.map (φ_to : H₁ →* H₂) f_inv 1)
            ((discreteH1Comparison A₂ hA₂ y).val)) =
          (discreteH1Comparison A₂ hA₂ y).val
        rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply]
        congr 1
        ext h
        change e (e.symm (z (φ (φ.symm h)))) = z h
        rw [ContinuousMulEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      map_add' := fun x y ↦ map_add (ConcreteCategory.hom toF) x y }

def gkRelHomeo {F L : IntermediateField ℚ ℂ} (hFL : F ≤ L) :
    GK L ≃ₜ* GKrel F L where
  toMulEquiv := (Subgroup.subgroupOfEquivOfLe (GK_antitone hFL)).symm
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

def geomPointEquiv {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) :
    letI := incAlg hFL
    GeometricPoints (W.baseChange L) ≃+ GeometricPoints W :=
  letI := incAlg hFL
  affineCurveEqPointEquiv (F := qbar) (by ext <;> rfl)

theorem geomPointEquiv_intertwines {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F) (g : GK L) :
    letI := incAlg hFL
    ∀ P : GeometricPoints (W.baseChange L),
      geomPointEquiv hFL W ((pointRep (W.baseChange L)).ρ g P) =
        (pointRep W).ρ (gkRelHomeo hFL g).val (geomPointEquiv hFL W P) := by
  let := incAlg hFL
  intro P
  cases P with
  | zero => rfl
  | some _ _ _ => rfl

def pointH1RelEquiv {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) :
    letI := incAlg hFL
    nativeH1 (pointRep (W.baseChange L)) ≃+
      nativeH1 (Rep.res (GKrel F L).subtype (pointRep W)) :=
  letI := incAlg hFL
  nativeH1TransportEquiv (gkRelHomeo hFL)
    (locallyConstant_pointOrbit (W.baseChange L))
    (restricted_orbit_locallyConstant (pointRep W) (GKrel F L) (locallyConstant_pointOrbit W))
    (geomPointEquiv hFL W)
    (fun g P ↦ geomPointEquiv_intertwines hFL W g P)

def fullH1Restrict {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) :
    letI := incAlg hFL
    nativeH1 (pointRep W) →+ nativeH1 (pointRep (W.baseChange L)) :=
  letI := incAlg hFL
  (pointH1RelEquiv hFL W).symm.toAddMonoidHom.comp
    (nativeRestriction (pointRep W) (GKrel F L)).hom.toLinearMap.toAddMonoidHom

private theorem nativeH1TransportEquiv_restrict_cocycle {G H : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (N : Subgroup G) (φ : H ≃ₜ* N)
    {A₁ : Rep ℤ H} (A : Rep ℤ G)
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : H ↦ A₁.ρ g a))
    (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (e : A₁ ≃+ Rep.res N.subtype A)
    (he : ∀ g : H, ∀ a : A₁, e (A₁.ρ g a) = (Rep.res N.subtype A).ρ (φ g) (e a))
    (y : nativeH1 A) (z : cocycles₁ A)
    (hz : H1π A z = (discreteH1Comparison A hA y).val) :
    ∃ zL : cocycles₁ A₁,
      (∀ g : H, zL g = e.symm (z (φ g).val)) ∧
      H1π A₁ zL =
        (discreteH1Comparison A₁ hA₁
          ((nativeH1TransportEquiv φ hA₁ (restricted_orbit_locallyConstant A N hA) e he).symm
            (nativeRestriction A N y))).val := by
  let hAN := restricted_orbit_locallyConstant A N hA
  let φ_to : H →ₜ* N := φ
  let f_inv := repEquivBackward φ e he
  let z_res := mapCocycles₁ N.subtype (𝟙 (Rep.res N.subtype A)) z
  let zL := mapCocycles₁ (φ_to : H →* N) f_inv z_res
  refine ⟨zL, fun _ ↦ rfl, ?_⟩
  let eqv := nativeH1TransportEquiv φ hA₁ hAN e he
  have hm₁ := discreteH1Comparison_map ⟨N.subtype, continuous_subtype_val⟩
    (𝟙 (Rep.res N.subtype A)) hA hAN y
  have hm₂ := discreteH1Comparison_map φ_to f_inv hAN hA₁ (nativeRestriction A N y)
  have hd : eqv.symm (nativeRestriction A N y) =
      _root_.ContinuousCohomology.map φ_to (discreteTopHom f_inv) 1
        (nativeRestriction A N y) := rfl
  change H1π A₁ zL = (discreteH1Comparison A₁ hA₁ (eqv.symm (nativeRestriction A N y))).val
  rw [hd, congrArg Subtype.val hm₂]
  change H1π A₁ zL = (groupCohomology.map (φ_to : H →* N) f_inv 1)
    ((discreteH1Comparison _ hAN (nativeRestriction A N y)).val)
  have hd_res : nativeRestriction A N y =
      _root_.ContinuousCohomology.map ⟨N.subtype, continuous_subtype_val⟩
        (discreteTopHom (𝟙 (Rep.res N.subtype A))) 1 y := rfl
  rw [hd_res, congrArg Subtype.val hm₁]
  change H1π A₁ zL = (groupCohomology.map (φ_to : H →* N) f_inv 1)
    ((groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1)
      ((discreteH1Comparison A hA y).val))
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply]

private def localClosureEquiv {E₀ E₁ : Type} [Field E₀] [Field E₁] [Algebra E₀ E₁]
    [FiniteDimensional E₀ E₁] :
    AlgebraicClosure E₀ ≃ₐ[E₀] AlgebraicClosure E₁ := by
  letI : Algebra (AlgebraicClosure E₀) (AlgebraicClosure E₁) := (closureEmbedding E₀ E₁).toAlgebra
  have : IsScalarTower E₀ (AlgebraicClosure E₀) (AlgebraicClosure E₁) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ (closureEmbedding E₀ E₁).commutes _ |>.symm
  have : Algebra.IsAlgebraic E₀ (AlgebraicClosure E₁) :=
    Algebra.IsAlgebraic.trans E₀ E₁ (AlgebraicClosure E₁)
  have : Algebra.IsAlgebraic (AlgebraicClosure E₀) (AlgebraicClosure E₁) :=
    @Algebra.IsAlgebraic.tower_top E₀ (AlgebraicClosure E₀) (AlgebraicClosure E₁)
      _ _ _ _ _ _ _ _
  exact AlgEquiv.ofBijective (closureEmbedding E₀ E₁)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicClosure E₀)
      (K := AlgebraicClosure E₁))

private theorem exists_gk_comp_base (K : IntermediateField ℚ ℂ) [NumberField K]
    {Ω : Type} [Field Ω] [CharZero Ω] (ι ι' : qbar →+* Ω)
    (hK : ∀ a : K, ι (inclAlg K a) = ι' (inclAlg K a)) :
    ∃ u : GK K, ∀ y : qbar, ι ((u : GQ) y) = ι' y := by
  obtain ⟨σ, hσ⟩ := Emb.exists_comp_galois ι ι'
  have hσ_app (y : qbar) : ι (σ y) = ι' y := RingHom.congr_fun hσ y
  have hσK : σ ∈ GK K := mem_GK_iff_alg.mpr fun a ↦
    ι.injective ((hσ_app (inclAlg K a)).trans (hK a).symm)
  exact ⟨⟨σ, hσK⟩, hσ_app⟩

private theorem exists_placeClosureCompat
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) {v : Place F} {w : Place L} (hw : w.comap (inc hFL) = v) :
    letI := incAlg hFL
    letI : NormedAlgebra v.Completion w.Completion := Place.mapAlgebra (inc hFL) hw
    haveI : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite (inc hFL) hw
    letI : Algebra F (AlgebraicClosure w.Completion) :=
      ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
    ∃ (Ψ_F : AlgebraicClosure v.Completion ≃ₐ[F] AlgebraicClosure w.Completion) (u : GK F),
      (∀ ω : AlgebraicClosure v.Completion,
        (Ψ_F ω : AlgebraicClosure w.Completion) =
          localClosureEquiv (E₀ := v.Completion) (E₁ := w.Completion) ω) ∧
      (∀ x : qbar, Ψ_F (placeQbarMap F v ((u : GQ) x)) = placeQbarMap L w x) ∧
      (∀ (σ₀ : Field.absoluteGaloisGroup v.Completion)
          (σ₁ : Field.absoluteGaloisGroup w.Completion),
        (∀ ω : AlgebraicClosure v.Completion,
          Ψ_F ((show AlgebraicClosure v.Completion ≃ₐ[v.Completion]
            AlgebraicClosure v.Completion from σ₀) ω) =
          (show AlgebraicClosure w.Completion ≃ₐ[w.Completion]
            AlgebraicClosure w.Completion from σ₁) (Ψ_F ω)) →
        u * (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val =
          gkPlaceRestriction F v σ₀ * u) := by
  let := incAlg hFL
  let : NormedAlgebra v.Completion w.Completion := Place.mapAlgebra (inc hFL) hw
  have : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite (inc hFL) hw
  let : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  let Ψ := localClosureEquiv (E₀ := v.Completion) (E₁ := w.Completion)
  let Ψ_F : AlgebraicClosure v.Completion ≃ₐ[F] AlgebraicClosure w.Completion :=
    AlgEquiv.ofRingEquiv (f := Ψ.toRingEquiv) fun a ↦ by
      change Ψ (algebraMap F (AlgebraicClosure v.Completion) a) =
        algebraMap F (AlgebraicClosure w.Completion) a
      rw [IsScalarTower.algebraMap_apply F v.Completion (AlgebraicClosure v.Completion) a,
        Ψ.commutes (algebraMap F v.Completion a)]
      change algebraMap w.Completion (AlgebraicClosure w.Completion)
        (Place.map (inc hFL) hw (algebraMap F v.Completion a)) =
        algebraMap L (AlgebraicClosure w.Completion) (inc hFL a)
      rw [Place.map_algebraMap (inc hFL) hw a,
        ← IsScalarTower.algebraMap_apply L w.Completion (AlgebraicClosure w.Completion)]
  let ι₁ : qbar →+* AlgebraicClosure w.Completion := (placeQbarMap L w).toRingHom
  let ι₂ : qbar →+* AlgebraicClosure w.Completion :=
    Ψ_F.toRingEquiv.toRingHom.comp (placeQbarMap F v).toRingHom
  have hι_F (a : F) : ι₂ (inclAlg F a) = ι₁ (inclAlg F a) := by
    change Ψ_F (placeQbarMap F v (inclAlg F a)) = placeQbarMap L w (inclAlg F a)
    have hFv : placeQbarMap F v (inclAlg F a) = algebraMap F (AlgebraicClosure v.Completion) a := by
      let : Algebra F qbar := qbAlg F
      exact (placeQbarMap F v).commutes a
    have hLw : placeQbarMap L w (inclAlg F a) =
        algebraMap L (AlgebraicClosure w.Completion) (inc hFL a) := by
      let : Algebra L qbar := qbAlg L
      exact (placeQbarMap L w).commutes (inc hFL a)
    rw [hFv, Ψ_F.commutes a, hLw]
    rfl
  obtain ⟨u, hu⟩ := exists_gk_comp_base F ι₂ ι₁ hι_F
  have hΨ_u (x : qbar) : Ψ_F (placeQbarMap F v ((u : GQ) x)) = placeQbarMap L w x := hu x
  refine ⟨Ψ_F, u, fun _ ↦ rfl, hΨ_u, fun σ₀ σ₁ hΨ_σ ↦ ?_⟩
  let σ₁_aut : AlgebraicClosure w.Completion ≃ₐ[w.Completion] AlgebraicClosure w.Completion := σ₁
  let σ₀_aut : AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion := σ₀
  let gL : GK F := (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val
  let gF : GK F := gkPlaceRestriction F v σ₀
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply (placeQbarMap F v).injective
  apply Ψ_F.injective
  change Ψ_F (placeQbarMap F v ((u : GQ) ((gL : GQ) x))) =
    Ψ_F (placeQbarMap F v ((gF : GQ) ((u : GQ) x)))
  rw [hΨ_u ((gL : GQ) x)]
  have hc₁ := AlgHom.congr_fun (placeQbarMap_commutes L w σ₁) x
  change placeQbarMap L w ((gL : GQ) x) = σ₁_aut (placeQbarMap L w x) at hc₁
  have hc₀ := AlgHom.congr_fun (placeQbarMap_commutes F v σ₀) ((u : GQ) x)
  change placeQbarMap F v ((gF : GQ) ((u : GQ) x)) =
    σ₀_aut (placeQbarMap F v ((u : GQ) x)) at hc₀
  rw [hc₁, hc₀, hΨ_σ, hΨ_u]

private def placeClosurePointEquiv {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F)
    {v : Place F} {w : Place L}
    (Ψ_F : letI := incAlg hFL;
      letI : Algebra F (AlgebraicClosure w.Completion) :=
        ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra;
      AlgebraicClosure v.Completion ≃ₐ[F] AlgebraicClosure w.Completion) :
    letI := incAlg hFL
    (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point ≃+
      ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point :=
  letI := incAlg hFL
  letI : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  baseChangeAlgEquivPointEquiv W Ψ_F rfl (by ext <;> rfl)

private theorem placeClosurePointEquiv_placeQbarMap {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) (W : WeierstrassCurve F)
    {v : Place F} {w : Place L}
    (Ψ_F : letI := incAlg hFL;
      letI : Algebra F (AlgebraicClosure w.Completion) :=
        ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra;
      AlgebraicClosure v.Completion ≃ₐ[F] AlgebraicClosure w.Completion)
    (u : GK F)
    (hΨ_u : letI := incAlg hFL;
      ∀ x : qbar, Ψ_F (placeQbarMap F v ((u : GQ) x)) = placeQbarMap L w x)
    (P : GeometricPoints W) :
    letI := incAlg hFL
    Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
        ((geomPointEquiv hFL W).symm P) =
      placeClosurePointEquiv hFL W Ψ_F
        (Point.map (W' := W.toAffine) (placeQbarMap F v) ((pointRep W).ρ u P)) := by
  let := incAlg hFL
  let : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  cases P with
  | zero => rfl
  | some x y h =>
    have h₁ : ((W.baseChange L).toAffine ⁄ qbar).Nonsingular x y := by
      have hc : ((W.baseChange L).toAffine ⁄ qbar) = (W.toAffine ⁄ qbar) := by ext <;> rfl
      exact hc ▸ h
    have heq₁ : (geomPointEquiv hFL W).symm (.some x y h) = .some x y h₁ := rfl
    have hρ_ex : ∃ h₂, (pointRep W).ρ u (.some x y h) = .some ((u : GQ) x) ((u : GQ) y) h₂ := by
      have heq : (pointRep W).ρ u (.some x y h) =
          Point.map (W' := W.toAffine) (GKEquiv F u).toAlgHom (.some x y h) := rfl
      rw [heq, Point.map_some]
      exact ⟨_, rfl⟩
    obtain ⟨h₂, hρ⟩ := hρ_ex
    rw [heq₁, hρ, Point.map_some, Point.map_some]
    dsimp only [placeClosurePointEquiv]
    obtain ⟨h₃, hT₃⟩ :=
      baseChangeAlgEquivPointEquiv_some W Ψ_F
        (rfl : (W.toAffine ⁄ (AlgebraicClosure v.Completion)) =
          (W.baseChange (AlgebraicClosure v.Completion)).toAffine)
        (by ext <;> rfl :
          (W.baseChange (AlgebraicClosure w.Completion)).toAffine =
            ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)))
        (x := placeQbarMap F v ((u : GQ) x)) (y := placeQbarMap F v ((u : GQ) y)) _
    rw [hT₃]
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨(hΨ_u x).symm, (hΨ_u y).symm⟩

set_option maxHeartbeats 600000 in
theorem placePointH1Map_fullH1Restrict_eq_zero
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F)
    {v : Place F} {w : Place L} (hw : w.comap (inc hFL) = v)
    {y : nativeH1 (pointRep W)} (hy : placePointH1Map F v W y = 0) :
    letI := incAlg hFL
    placePointH1Map L w (W.baseChange L) (fullH1Restrict hFL W y) = 0 := by
  let := incAlg hFL
  let : NormedAlgebra v.Completion w.Completion := Place.mapAlgebra (inc hFL) hw
  have : FiniteDimensional v.Completion w.Completion := Place.mapAlgebra_finite (inc hFL) hw
  let : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  obtain ⟨Ψ_F, u, hΨ_F, hΨ_u, hconj_u⟩ := exists_placeClosureCompat hFL hw
  let hF_lc := locallyConstant_pointOrbit W
  let hL_lc := locallyConstant_pointOrbit (W.baseChange L)
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison _ hF_lc y).prop
  obtain ⟨b₀, hb₀⟩ := (nativeH1_map_eq_zero_iff (gkPlaceRestriction F v) (placePointCoeff F v W)
    hF_lc (absPointRep_locallyConstant F v.Completion W) y z hz).mp hy
  obtain ⟨zL, hzL_eval, hzL_cls⟩ := nativeH1TransportEquiv_restrict_cocycle (GKrel F L)
    (gkRelHomeo hFL) (A₁ := pointRep (W.baseChange L)) (pointRep W) hL_lc hF_lc
    (geomPointEquiv hFL W) (fun g P ↦ geomPointEquiv_intertwines hFL W g P) y z hz
  unfold placePointH1Map
  rw [nativeH1_map_eq_zero_iff (gkPlaceRestriction L w) (placePointCoeff L w (W.baseChange L))
    hL_lc (absPointRep_locallyConstant L w.Completion (W.baseChange L))
    (fullH1Restrict hFL W y) zL hzL_cls]
  let T_pt := placeClosurePointEquiv hFL W Ψ_F
  let b₀_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point := b₀
  let zu_pt : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point :=
    Point.map (W' := W.toAffine) (placeQbarMap F v) (show GeometricPoints W from z u)
  let b₁ : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)).Point :=
    T_pt (b₀_pt + zu_pt)
  refine ⟨b₁, fun σ₁ ↦ ?_⟩
  let σ₀ : Field.absoluteGaloisGroup v.Completion := absRestrict v.Completion w.Completion σ₁
  let σ₁_aut : AlgebraicClosure w.Completion ≃ₐ[w.Completion] AlgebraicClosure w.Completion := σ₁
  let σ₀_aut : AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion := σ₀
  have hΨ_σ (ω : AlgebraicClosure v.Completion) : Ψ_F (σ₀_aut ω) = σ₁_aut (Ψ_F ω) := by
    rw [hΨ_F, hΨ_F]
    exact absRestrict_closureEmbedding v.Completion w.Completion σ₁ ω
  let gL : GK F := (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val
  let gF : GK F := gkPlaceRestriction F v σ₀
  have hconj_g : u * gL = gF * u := hconj_u σ₀ σ₁ hΨ_σ
  have e₁ := (mem_cocycles₁_iff z).mp z.prop u gL
  have e₂ := (mem_cocycles₁_iff z).mp z.prop gF u
  rw [hconj_g] at e₁
  have hzu_rel : (pointRep W).ρ u (z gL) = z gF + ((pointRep W).ρ gF (z u) - z u) := by
    have heq : (pointRep W).ρ u (z gL) + z u = (pointRep W).ρ gF (z u) + z gF := e₁.symm.trans e₂
    calc (pointRep W).ρ u (z gL)
        = ((pointRep W).ρ u (z gL) + z u) - z u := by abel
      _ = ((pointRep W).ρ gF (z u) + z gF) - z u := by rw [← heq]
      _ = z gF + ((pointRep W).ρ gF (z u) - z u) := by abel
  have hmap_u := placeClosurePointEquiv_placeQbarMap hFL W Ψ_F u hΨ_u
  have hT_aut (Q : (W.toAffine ⁄ (AlgebraicClosure v.Completion)).Point) :
      T_pt (Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom Q) =
        Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom
          (T_pt Q) :=
    baseChangeAlgEquivPointEquiv_comm_map W Ψ_F rfl (by ext <;> rfl)
      (absAutOver F v.Completion σ₀).toAlgHom
      (absAutOver L w.Completion σ₁).toAlgHom hΨ_σ Q
  change Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      (zL (gkPlaceRestriction L w σ₁)) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom b₁ - b₁
  rw [hzL_eval]
  let PgL : GeometricPoints W := z gL
  let PgF : GeometricPoints W := z gF
  let Pzu : GeometricPoints W := z u
  change Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      ((geomPointEquiv hFL W).symm PgL) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom b₁ - b₁
  rw [hmap_u PgL]
  have hzu_pt_eq : (show GeometricPoints W from (pointRep W).ρ u PgL) =
      PgF + ((show GeometricPoints W from (pointRep W).ρ gF Pzu) - Pzu) := hzu_rel
  change T_pt (Point.map (W' := W.toAffine) (placeQbarMap F v)
      (show GeometricPoints W from (pointRep W).ρ u PgL)) = _
  rw [hzu_pt_eq, map_add, map_sub]
  have hb₀' : Point.map (W' := W.toAffine) (placeQbarMap F v) PgF =
      Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom b₀_pt - b₀_pt :=
    hb₀ σ₀
  have hzu_inter : Point.map (W' := W.toAffine) (placeQbarMap F v) ((pointRep W).ρ gF Pzu) =
      Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom zu_pt :=
    placePointMap_intertwines F v W σ₀ Pzu
  rw [hb₀', hzu_inter]
  have hsum : (Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom b₀_pt -
        b₀_pt) +
      (Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom zu_pt - zu_pt) =
    Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom (b₀_pt + zu_pt) -
      (b₀_pt + zu_pt) := by
    rw [map_add]
    abel
  change T_pt ((Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom b₀_pt -
        b₀_pt) +
      (Point.map (W' := W.toAffine) (absAutOver F v.Completion σ₀).toAlgHom zu_pt - zu_pt)) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion σ₁).toAlgHom b₁ - b₁
  rw [hsum, map_sub, hT_aut (b₀_pt + zu_pt)]

/-- Natural Tate–Shafarevich restriction homomorphism `Ш(W/F) →+ Ш(W/L)` across any extension
`hFL : F ≤ L` of algebraic number fields. -/
def pointShaRestrict {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) :
    letI := incAlg hFL
    pointSha F W →+ pointSha L (W.baseChange L) :=
  letI := incAlg hFL
  ((fullH1Restrict hFL W).comp (pointSha F W).subtype).codRestrict
    (pointSha L (W.baseChange L)) fun x w ↦
      placePointH1Map_fullH1Restrict_eq_zero hFL W rfl (x.2 (w.comap (inc hFL)))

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
    exact card_nsmul_eq_zero_of_finite (pointShaRestrict hFL W x)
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

/-! ## Section 3: Explicit Degree-`1` Trace for Index-`2` Open Normal Subgroups -/

section IndexTwoContinuousTrace

open scoped Topology

variable {G : Type} [Group G]

theorem idx2_sq_mem (N : Subgroup G) (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) :
    g₀ * g₀ ∈ N := by
  rcases hcov g₀⁻¹ with h1 | h2
  · exact absurd (N.inv_mem_iff.mp h1) hg₀
  · have h3 := N.inv_mem h2
    simpa only [mul_inv_rev, inv_inv] using h3

theorem idx2_mul_mem_of_not_mem (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) {x : G} (hx : x ∉ N) :
    g₀ * x ∈ N := by
  have hx' : x * g₀⁻¹ ∈ N := (hcov x).resolve_left hx
  have hc : g₀ * (x * g₀⁻¹) * g₀⁻¹ ∈ N := Subgroup.Normal.conj_mem ‹_› _ hx' g₀
  have hm : (g₀ * (x * g₀⁻¹) * g₀⁻¹) * (g₀ * g₀) ∈ N :=
    N.mul_mem hc (idx2_sq_mem N g₀ hg₀ hcov)
  convert hm using 1
  group

theorem idx2_mul_not_mem_of_mem (N : Subgroup G) (g₀ : G) (hg₀ : g₀ ∉ N)
    {x : G} (hx : x ∈ N) :
    g₀ * x ∉ N := by
  intro h
  apply hg₀
  have h1 := N.mul_mem h (N.inv_mem hx)
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using h1

def idx2Retract (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (x : G) : N :=
  if hx : x ∈ N then ⟨x, hx⟩ else ⟨x * g₀⁻¹, (hcov x).resolve_left hx⟩

theorem idx2Retract_of_mem (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    {x : G} (hx : x ∈ N) :
    idx2Retract N g₀ hcov x = ⟨x, hx⟩ := by
  simp only [idx2Retract, hx, ↓reduceDIte]

theorem idx2Retract_of_not_mem (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    {x : G} (hx : x ∉ N) :
    idx2Retract N g₀ hcov x = ⟨x * g₀⁻¹, (hcov x).resolve_left hx⟩ := by
  simp only [idx2Retract, hx, ↓reduceDIte]

theorem idx2Retract_left_mul (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (s : N) (x : G) :
    idx2Retract N g₀ hcov (s.val * x) = s * idx2Retract N g₀ hcov x := by
  by_cases hx : x ∈ N
  · have hsx : s.val * x ∈ N := N.mul_mem s.prop hx
    rw [idx2Retract_of_mem N g₀ hcov hsx, idx2Retract_of_mem N g₀ hcov hx]
    rfl
  · have hsx : s.val * x ∉ N := by
      intro h
      apply hx
      have h1 := N.mul_mem (N.inv_mem s.prop) h
      simpa only [inv_mul_cancel_left] using h1
    rw [idx2Retract_of_not_mem N g₀ hcov hsx, idx2Retract_of_not_mem N g₀ hcov hx]
    ext
    exact mul_assoc s.val x g₀⁻¹

theorem continuous_idx2Retract [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) :
    Continuous (idx2Retract N g₀ hcov) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_) _
  by_cases hx₀ : x₀ ∈ N
  · have h_ev : (fun x : G ↦ (idx2Retract N g₀ hcov x : G)) =ᶠ[𝓝 x₀] id :=
      Filter.eventually_of_mem (hN_open.mem_nhds hx₀) fun x hx ↦
        congrArg Subtype.val (idx2Retract_of_mem N g₀ hcov hx)
    exact continuousAt_id.congr h_ev.symm
  · have h_closed : IsClosed (N : Set G) := N.isClosed_of_isOpen hN_open
    have h_ev : (fun x : G ↦ (idx2Retract N g₀ hcov x : G)) =ᶠ[𝓝 x₀] fun x : G ↦ x * g₀⁻¹ :=
      Filter.eventually_of_mem (h_closed.isOpen_compl.mem_nhds hx₀) fun x hx ↦
        congrArg Subtype.val (idx2Retract_of_not_mem N g₀ hcov hx)
    exact (continuous_id.mul continuous_const).continuousAt.congr h_ev.symm

def idx2TraceFun (N : Subgroup G) (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A : Rep ℤ G) (z : N → A) (x : G) : A :=
  z (idx2Retract N g₀ hcov x) + A.ρ g₀⁻¹ (z (idx2Retract N g₀ hcov (g₀ * x)))

theorem idx2TraceFun_of_mem (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G) (z : N → A)
    {x : G} (hx : x ∈ N) :
    idx2TraceFun N g₀ hcov A z x =
      z ⟨x, hx⟩ + A.ρ g₀⁻¹ (z ⟨g₀ * x * g₀⁻¹, Subgroup.Normal.conj_mem ‹_› x hx g₀⟩) := by
  unfold idx2TraceFun
  rw [idx2Retract_of_mem N g₀ hcov hx,
    idx2Retract_of_not_mem N g₀ hcov (idx2_mul_not_mem_of_mem N g₀ hg₀ hx)]

theorem idx2TraceFun_of_not_mem (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G) (z : N → A)
    {x : G} (hx : x ∉ N) :
    idx2TraceFun N g₀ hcov A z x =
      z ⟨x * g₀⁻¹, (hcov x).resolve_left hx⟩ +
        A.ρ g₀⁻¹ (z ⟨g₀ * x, idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hx⟩) := by
  unfold idx2TraceFun
  rw [idx2Retract_of_not_mem N g₀ hcov hx,
    idx2Retract_of_mem N g₀ hcov (idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hx)]

theorem idx2TraceFun_isLocallyConstant [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    {z : N → A} (hz : IsLocallyConstant z) :
    IsLocallyConstant (idx2TraceFun N g₀ hcov A z) := by
  have hret := continuous_idx2Retract N hN_open g₀ hcov
  have h₁ : IsLocallyConstant (fun x : G ↦ z (idx2Retract N g₀ hcov x)) :=
    hz.comp_continuous hret
  have h₂ : IsLocallyConstant (fun x : G ↦ z (idx2Retract N g₀ hcov (g₀ * x))) :=
    hz.comp_continuous (hret.comp (continuous_const.mul continuous_id))
  exact h₁.add (h₂.comp (A.ρ g₀⁻¹))

theorem idx2TraceFun_mem_cocycles₁ (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    (z : cocycles₁ (Rep.res N.subtype A)) :
    idx2TraceFun N g₀ hcov A z ∈ cocycles₁ A := by
  rw [mem_cocycles₁_iff]
  intro g₁ g₂
  have hzcoc := (mem_cocycles₁_iff z).mp z.prop
  by_cases hg₁ : g₁ ∈ N
  · let s₁ : N := ⟨g₁, hg₁⟩
    let u₁ : N := ⟨g₀ * g₁ * g₀⁻¹, Subgroup.Normal.conj_mem ‹_› g₁ hg₁ g₀⟩
    have hr₁ : idx2Retract N g₀ hcov (g₁ * g₂) = s₁ * idx2Retract N g₀ hcov g₂ :=
      idx2Retract_left_mul N g₀ hcov s₁ g₂
    have hmul_u : g₀ * (g₁ * g₂) = u₁.val * (g₀ * g₂) := by dsimp [u₁]; group
    have hr₂ : idx2Retract N g₀ hcov (g₀ * (g₁ * g₂)) = u₁ * idx2Retract N g₀ hcov (g₀ * g₂) := by
      rw [hmul_u]
      exact idx2Retract_left_mul N g₀ hcov u₁ (g₀ * g₂)
    have hr₁0 : idx2Retract N g₀ hcov g₁ = s₁ := idx2Retract_of_mem N g₀ hcov hg₁
    have hr₂0 : idx2Retract N g₀ hcov (g₀ * g₁) = u₁ :=
      idx2Retract_of_not_mem N g₀ hcov (idx2_mul_not_mem_of_mem N g₀ hg₀ hg₁)
    unfold idx2TraceFun
    rw [hr₁, hr₂, hr₁0, hr₂0, hzcoc s₁ _, hzcoc u₁ _]
    have hρ₁ : (Rep.res N.subtype A).ρ s₁ (z (idx2Retract N g₀ hcov g₂)) =
        A.ρ g₁ (z (idx2Retract N g₀ hcov g₂)) := rfl
    have hρ₂ : (Rep.res N.subtype A).ρ u₁ (z (idx2Retract N g₀ hcov (g₀ * g₂))) =
        A.ρ (g₀ * g₁ * g₀⁻¹) (z (idx2Retract N g₀ hcov (g₀ * g₂))) := rfl
    rw [hρ₁, hρ₂, map_add, map_add]
    have hcomm : A.ρ g₀⁻¹ (A.ρ (g₀ * g₁ * g₀⁻¹) (z (idx2Retract N g₀ hcov (g₀ * g₂)))) =
        A.ρ g₁ (A.ρ g₀⁻¹ (z (idx2Retract N g₀ hcov (g₀ * g₂)))) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, ← Module.End.mul_apply, ← A.ρ.map_mul]
      congr 1
      group
    rw [hcomm]
    abel
  · let v₁ : N := ⟨g₁ * g₀⁻¹, (hcov g₁).resolve_left hg₁⟩
    let w₁ : N := ⟨g₀ * g₁, idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hg₁⟩
    have hmul_v : g₁ * g₂ = v₁.val * (g₀ * g₂) := by dsimp [v₁]; group
    have hr₁ : idx2Retract N g₀ hcov (g₁ * g₂) = v₁ * idx2Retract N g₀ hcov (g₀ * g₂) := by
      rw [hmul_v]
      exact idx2Retract_left_mul N g₀ hcov v₁ (g₀ * g₂)
    have hmul_w : g₀ * (g₁ * g₂) = w₁.val * g₂ := by dsimp [w₁]; group
    have hr₂ : idx2Retract N g₀ hcov (g₀ * (g₁ * g₂)) = w₁ * idx2Retract N g₀ hcov g₂ := by
      rw [hmul_w]
      exact idx2Retract_left_mul N g₀ hcov w₁ g₂
    have hr₁0 : idx2Retract N g₀ hcov g₁ = v₁ := idx2Retract_of_not_mem N g₀ hcov hg₁
    have hr₂0 : idx2Retract N g₀ hcov (g₀ * g₁) = w₁ :=
      idx2Retract_of_mem N g₀ hcov (idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hg₁)
    unfold idx2TraceFun
    rw [hr₁, hr₂, hr₁0, hr₂0, hzcoc v₁ _, hzcoc w₁ _]
    have hρ₁ : (Rep.res N.subtype A).ρ v₁ (z (idx2Retract N g₀ hcov (g₀ * g₂))) =
        A.ρ (g₁ * g₀⁻¹) (z (idx2Retract N g₀ hcov (g₀ * g₂))) := rfl
    have hρ₂ : (Rep.res N.subtype A).ρ w₁ (z (idx2Retract N g₀ hcov g₂)) =
        A.ρ (g₀ * g₁) (z (idx2Retract N g₀ hcov g₂)) := rfl
    rw [hρ₁, hρ₂, map_add, map_add]
    have hc₁ : A.ρ (g₁ * g₀⁻¹) (z (idx2Retract N g₀ hcov (g₀ * g₂))) =
        A.ρ g₁ (A.ρ g₀⁻¹ (z (idx2Retract N g₀ hcov (g₀ * g₂)))) := by
      rw [A.ρ.map_mul, Module.End.mul_apply]
    have hc₂ : A.ρ g₀⁻¹ (A.ρ (g₀ * g₁) (z (idx2Retract N g₀ hcov g₂))) =
        A.ρ g₁ (z (idx2Retract N g₀ hcov g₂)) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel_left]
    rw [hc₁, hc₂]
    abel

theorem idx2TraceFun_coboundary (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    (z : N → A) (b : A) (hz : ∀ s : N, z s = A.ρ s.val b - b) (x : G) :
    idx2TraceFun N g₀ hcov A z x = A.ρ x (b + A.ρ g₀⁻¹ b) - (b + A.ρ g₀⁻¹ b) := by
  by_cases hx : x ∈ N
  · rw [idx2TraceFun_of_mem N g₀ hg₀ hcov A z hx, hz, hz, map_sub]
    have hc : A.ρ g₀⁻¹ (A.ρ (g₀ * x * g₀⁻¹) b) = A.ρ x (A.ρ g₀⁻¹ b) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, ← Module.End.mul_apply, ← A.ρ.map_mul]
      congr 1
      group
    rw [hc, map_add]
    abel
  · rw [idx2TraceFun_of_not_mem N g₀ hg₀ hcov A z hx, hz, hz, map_sub]
    have hc₁ : A.ρ (x * g₀⁻¹) b = A.ρ x (A.ρ g₀⁻¹ b) := by
      rw [A.ρ.map_mul, Module.End.mul_apply]
    have hc₂ : A.ρ g₀⁻¹ (A.ρ (g₀ * x) b) = A.ρ x b := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel_left]
    rw [hc₁, hc₂, map_add]
    abel

theorem idx2TraceFun_change_rep (N : Subgroup G) [N.Normal]
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (g₁ : G) (hg₁ : g₁ ∉ N) (hcov₁ : ∀ x : G, x ∈ N ∨ x * g₁⁻¹ ∈ N)
    (A : Rep ℤ G) (z : cocycles₁ (Rep.res N.subtype A)) :
    ∃ c₀ : A, ∀ x : G,
      idx2TraceFun N g₁ hcov₁ A z x - idx2TraceFun N g₀ hcov A z x = A.ρ x c₀ - c₀ := by
  have hs₀_mem : g₀ * g₁⁻¹ ∈ N :=
    idx2_mul_mem_of_not_mem N g₀ hg₀ hcov fun h ↦ hg₁ (N.inv_mem_iff.mp h)
  let s₀ : N := ⟨g₀ * g₁⁻¹, hs₀_mem⟩
  have hzcoc := (mem_cocycles₁_iff z).mp z.prop
  have hz_inv : z s₀⁻¹ = - A.ρ s₀⁻¹.val (z s₀) := by
    have h1 := hzcoc s₀⁻¹ s₀
    rw [inv_mul_cancel, cocycles₁_map_one] at h1
    have hρ : (Rep.res N.subtype A).ρ s₀⁻¹ (z s₀) = A.ρ s₀⁻¹.val (z s₀) := rfl
    rw [hρ] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hc_s₀ (a : A) : A.ρ g₁⁻¹ (A.ρ s₀⁻¹.val a) = A.ρ g₀⁻¹ a := by
    rw [← Module.End.mul_apply, ← A.ρ.map_mul]
    congr 1
    dsimp [s₀]
    group
  refine ⟨A.ρ g₀⁻¹ (z s₀), fun x ↦ ?_⟩
  by_cases hx : x ∈ N
  · rw [idx2TraceFun_of_mem N g₁ hg₁ hcov₁ A z hx,
      idx2TraceFun_of_mem N g₀ hg₀ hcov A z hx]
    let u₀ : N := ⟨g₀ * x * g₀⁻¹, Subgroup.Normal.conj_mem ‹_› x hx g₀⟩
    let u₁ : N := ⟨g₁ * x * g₁⁻¹, Subgroup.Normal.conj_mem ‹_› x hx g₁⟩
    have hu_eq : u₁ = s₀⁻¹ * u₀ * s₀ := by
      ext
      dsimp [u₁, u₀, s₀]
      group
    change (z ⟨x, hx⟩ + A.ρ g₁⁻¹ (z u₁)) - (z ⟨x, hx⟩ + A.ρ g₀⁻¹ (z u₀)) = _
    rw [hu_eq, hzcoc (s₀⁻¹ * u₀) s₀, hzcoc s₀⁻¹ u₀, hz_inv]
    have hρ_a : (Rep.res N.subtype A).ρ (s₀⁻¹ * u₀) (z s₀) =
        A.ρ (s₀⁻¹ * u₀).val (z s₀) := rfl
    have hρ_b : (Rep.res N.subtype A).ρ s₀⁻¹ (z u₀) = A.ρ s₀⁻¹.val (z u₀) := rfl
    rw [hρ_a, hρ_b, map_add, map_add, map_neg]
    have hc₁ : A.ρ g₁⁻¹ (A.ρ (s₀⁻¹ * u₀).val (z s₀)) = A.ρ x (A.ρ g₀⁻¹ (z s₀)) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, ← Module.End.mul_apply, ← A.ρ.map_mul]
      congr 1
      dsimp [s₀, u₀]
      group
    rw [hc₁, hc_s₀ (z u₀), hc_s₀ (z s₀)]
    abel
  · rw [idx2TraceFun_of_not_mem N g₁ hg₁ hcov₁ A z hx,
      idx2TraceFun_of_not_mem N g₀ hg₀ hcov A z hx]
    let v₀ : N := ⟨x * g₀⁻¹, (hcov x).resolve_left hx⟩
    let v₁ : N := ⟨x * g₁⁻¹, (hcov₁ x).resolve_left hx⟩
    let w₀ : N := ⟨g₀ * x, idx2_mul_mem_of_not_mem N g₀ hg₀ hcov hx⟩
    let w₁ : N := ⟨g₁ * x, idx2_mul_mem_of_not_mem N g₁ hg₁ hcov₁ hx⟩
    have hv_eq : v₁ = v₀ * s₀ := by
      ext
      dsimp [v₁, v₀, s₀]
      group
    have hw_eq : w₁ = s₀⁻¹ * w₀ := by
      ext
      dsimp [w₁, w₀, s₀]
      group
    change (z v₁ + A.ρ g₁⁻¹ (z w₁)) - (z v₀ + A.ρ g₀⁻¹ (z w₀)) = _
    rw [hv_eq, hw_eq, hzcoc v₀ s₀, hzcoc s₀⁻¹ w₀, hz_inv]
    have hρ_v : (Rep.res N.subtype A).ρ v₀ (z s₀) = A.ρ (x * g₀⁻¹) (z s₀) := rfl
    have hρ_w : (Rep.res N.subtype A).ρ s₀⁻¹ (z w₀) = A.ρ s₀⁻¹.val (z w₀) := rfl
    rw [hρ_v, hρ_w, map_add, map_neg]
    have hc₁ : A.ρ (x * g₀⁻¹) (z s₀) = A.ρ x (A.ρ g₀⁻¹ (z s₀)) := by
      rw [A.ρ.map_mul, Module.End.mul_apply]
    rw [hc₁, hc_s₀ (z w₀), hc_s₀ (z s₀)]
    abel

theorem idx2TraceFun_comp_res (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    (Z : cocycles₁ A) (x : G) :
    idx2TraceFun N g₀ hcov A (mapCocycles₁ N.subtype (𝟙 (Rep.res N.subtype A)) Z) x =
      (2 : ℕ) • Z x - (A.ρ x (A.ρ g₀⁻¹ (Z g₀)) - A.ρ g₀⁻¹ (Z g₀)) := by
  have hZcoc := (mem_cocycles₁_iff Z).mp Z.prop
  have hZ_inv : Z g₀⁻¹ = - A.ρ g₀⁻¹ (Z g₀) := by
    have h1 := hZcoc g₀⁻¹ g₀
    rw [inv_mul_cancel, cocycles₁_map_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  by_cases hx : x ∈ N
  · rw [idx2TraceFun_of_mem N g₀ hg₀ hcov A _ hx]
    change Z x + A.ρ g₀⁻¹ (Z (g₀ * x * g₀⁻¹)) = _
    rw [hZcoc (g₀ * x) g₀⁻¹, hZcoc g₀ x, hZ_inv, map_add, map_add, map_neg, map_neg]
    have hc₁ : A.ρ g₀⁻¹ (A.ρ (g₀ * x) (A.ρ g₀⁻¹ (Z g₀))) = A.ρ x (A.ρ g₀⁻¹ (Z g₀)) := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel_left]
    have hc₂ : A.ρ g₀⁻¹ (A.ρ g₀ (Z x)) = Z x := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hc₁, hc₂, two_nsmul]
    abel
  · rw [idx2TraceFun_of_not_mem N g₀ hg₀ hcov A _ hx]
    change Z (x * g₀⁻¹) + A.ρ g₀⁻¹ (Z (g₀ * x)) = _
    rw [hZcoc x g₀⁻¹, hZcoc g₀ x, hZ_inv, map_neg, map_add]
    have hc : A.ρ g₀⁻¹ (A.ρ g₀ (Z x)) = Z x := by
      rw [← Module.End.mul_apply, ← A.ρ.map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hc, two_nsmul]
    abel

theorem idx2TraceFun_comp_twisted_res (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A₁ A₂ : Rep ℤ G)
    (E : A₁ →+ A₂)
    (hE_mem : ∀ {s : G}, s ∈ N → ∀ a : A₁, E (A₁.ρ s a) = A₂.ρ s (E a))
    (hE_not : ∀ {x : G}, x ∉ N → ∀ a : A₁, E (A₁.ρ x a) = - A₂.ρ x (E a))
    (Z : cocycles₁ A₁) (x : G) :
    idx2TraceFun N g₀ hcov A₂ (fun s : N ↦ E (Z s.val)) x =
      A₂.ρ x (E (A₁.ρ g₀⁻¹ (Z g₀))) - E (A₁.ρ g₀⁻¹ (Z g₀)) := by
  have hZcoc := (mem_cocycles₁_iff Z).mp Z.prop
  have hZ_inv : Z g₀⁻¹ = - A₁.ρ g₀⁻¹ (Z g₀) := by
    have h1 := hZcoc g₀⁻¹ g₀
    rw [inv_mul_cancel, cocycles₁_map_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hg₀_inv : g₀⁻¹ ∉ N := fun h ↦ hg₀ (N.inv_mem_iff.mp h)
  have hE_g₀_inv (a : A₁) : A₂.ρ g₀⁻¹ (E a) = - E (A₁.ρ g₀⁻¹ a) := by
    have h := hE_not hg₀_inv a
    rw [← neg_neg (A₂.ρ g₀⁻¹ (E a)), ← h]
  by_cases hx : x ∈ N
  · rw [idx2TraceFun_of_mem N g₀ hg₀ hcov A₂ _ hx]
    dsimp only
    rw [hE_g₀_inv, ← sub_eq_add_neg, ← map_sub]
    have hsub : Z x - A₁.ρ g₀⁻¹ (Z (g₀ * x * g₀⁻¹)) =
        A₁.ρ x (A₁.ρ g₀⁻¹ (Z g₀)) - A₁.ρ g₀⁻¹ (Z g₀) := by
      rw [hZcoc (g₀ * x) g₀⁻¹, hZcoc g₀ x, hZ_inv, map_add, map_add, map_neg, map_neg]
      have hc₁ : A₁.ρ g₀⁻¹ (A₁.ρ (g₀ * x) (A₁.ρ g₀⁻¹ (Z g₀))) =
          A₁.ρ x (A₁.ρ g₀⁻¹ (Z g₀)) := by
        rw [← Module.End.mul_apply, ← A₁.ρ.map_mul, inv_mul_cancel_left]
      have hc₂ : A₁.ρ g₀⁻¹ (A₁.ρ g₀ (Z x)) = Z x := by
        rw [← Module.End.mul_apply, ← A₁.ρ.map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply]
      rw [hc₁, hc₂]
      abel
    rw [hsub, map_sub, hE_mem hx]
  · rw [idx2TraceFun_of_not_mem N g₀ hg₀ hcov A₂ _ hx]
    dsimp only
    rw [hE_g₀_inv, ← sub_eq_add_neg, ← map_sub]
    have hsub : Z (x * g₀⁻¹) - A₁.ρ g₀⁻¹ (Z (g₀ * x)) =
        - A₁.ρ x (A₁.ρ g₀⁻¹ (Z g₀)) - A₁.ρ g₀⁻¹ (Z g₀) := by
      rw [hZcoc x g₀⁻¹, hZcoc g₀ x, hZ_inv, map_neg, map_add]
      have hc : A₁.ρ g₀⁻¹ (A₁.ρ g₀ (Z x)) = Z x := by
        rw [← Module.End.mul_apply, ← A₁.ρ.map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply]
      rw [hc]
      abel
    rw [hsub, map_sub, map_neg, hE_not hx, neg_neg]

def idx2TraceCocycle (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G) :
    cocycles₁ (Rep.res N.subtype A) →+ cocycles₁ A where
  toFun z := ⟨idx2TraceFun N g₀ hcov A z, idx2TraceFun_mem_cocycles₁ N g₀ hg₀ hcov A z⟩
  map_zero' := by
    ext x
    change (0 : A) + A.ρ g₀⁻¹ 0 = 0
    rw [map_zero, add_zero]
  map_add' z₁ z₂ := by
    ext x
    change (z₁ _ + z₂ _) + A.ρ g₀⁻¹ (z₁ _ + z₂ _) =
      (z₁ _ + A.ρ g₀⁻¹ (z₁ _)) + (z₂ _ + A.ρ g₀⁻¹ (z₂ _))
    rw [map_add]
    abel

theorem idx2TraceCocycle_class_eq (N : Subgroup G) [N.Normal] (g₀ : G) (hg₀ : g₀ ∉ N)
    (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N) (A : Rep ℤ G)
    {z₁ z₂ : cocycles₁ (Rep.res N.subtype A)}
    (h12 : H1π (Rep.res N.subtype A) z₁ = H1π (Rep.res N.subtype A) z₂) :
    H1π A (idx2TraceCocycle N g₀ hg₀ hcov A z₁) =
      H1π A (idx2TraceCocycle N g₀ hg₀ hcov A z₂) := by
  rw [H1π_eq_iff] at h12 ⊢
  obtain ⟨b, hb⟩ := h12
  refine ⟨b + A.ρ g₀⁻¹ b, funext fun x ↦ ?_⟩
  change A.ρ x (b + A.ρ g₀⁻¹ b) - (b + A.ρ g₀⁻¹ b) =
    idx2TraceFun N g₀ hcov A z₁ x - idx2TraceFun N g₀ hcov A z₂ x
  have hcb := idx2TraceFun_coboundary N g₀ hg₀ hcov A (fun s ↦ z₁ s - z₂ s) b
    (fun s ↦ (congrFun hb s).symm) x
  rw [← hcb]
  dsimp only [idx2TraceFun]
  rw [map_sub]
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm]

def idx2NativeTrace [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A : Rep ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a)) :
    nativeH1 (Rep.res N.subtype A) →+ nativeH1 A := by
  let hAN := restricted_orbit_locallyConstant A N hA
  have hex (y : nativeH1 (Rep.res N.subtype A)) :
      ∃ z : cocycles₁ (Rep.res N.subtype A),
        IsLocallyConstant (z : N → A) ∧
          H1π (Rep.res N.subtype A) z = (discreteH1Comparison _ hAN y).val :=
    (mem_continuousClasses_iff _ _).mp (discreteH1Comparison _ hAN y).prop
  let z_of (y) := Classical.choose (hex y)
  have hz_lc (y) : IsLocallyConstant (z_of y : N → A) := (Classical.choose_spec (hex y)).1
  have hz_cls (y) : H1π (Rep.res N.subtype A) (z_of y) = (discreteH1Comparison _ hAN y).val :=
    (Classical.choose_spec (hex y)).2
  let toCls (y : nativeH1 (Rep.res N.subtype A)) : continuousClasses A :=
    ⟨H1π A (idx2TraceCocycle N g₀ hg₀ hcov A (z_of y)),
      idx2TraceCocycle N g₀ hg₀ hcov A (z_of y),
      idx2TraceFun_isLocallyConstant N hN_open g₀ hcov A (hz_lc y), rfl⟩
  refine
    { toFun := fun y ↦ (discreteH1Comparison A hA).symm (toCls y)
      map_zero' := by
        apply (discreteH1Comparison A hA).injective
        rw [LinearEquiv.apply_symm_apply, map_zero]
        apply Subtype.ext
        change H1π A (idx2TraceCocycle N g₀ hg₀ hcov A (z_of 0)) = 0
        have h0 : H1π (Rep.res N.subtype A) (z_of 0) = H1π (Rep.res N.subtype A) 0 := by
          rw [hz_cls 0, map_zero, map_zero]
          rfl
        rw [idx2TraceCocycle_class_eq N g₀ hg₀ hcov A h0, map_zero, map_zero]
      map_add' := fun y₁ y₂ ↦ by
        apply (discreteH1Comparison A hA).injective
        rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
        apply Subtype.ext
        change H1π A (idx2TraceCocycle N g₀ hg₀ hcov A (z_of (y₁ + y₂))) =
          H1π A (idx2TraceCocycle N g₀ hg₀ hcov A (z_of y₁)) +
            H1π A (idx2TraceCocycle N g₀ hg₀ hcov A (z_of y₂))
        have hadd : H1π (Rep.res N.subtype A) (z_of (y₁ + y₂)) =
            H1π (Rep.res N.subtype A) (z_of y₁ + z_of y₂) := by
          rw [hz_cls (y₁ + y₂), map_add, Submodule.coe_add, ← hz_cls y₁, ← hz_cls y₂, map_add]
        rw [idx2TraceCocycle_class_eq N g₀ hg₀ hcov A hadd, map_add, map_add] }

theorem idx2NativeTrace_cocycle [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A : Rep ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (y : nativeH1 (Rep.res N.subtype A))
    (z : cocycles₁ (Rep.res N.subtype A))
    (hz : H1π (Rep.res N.subtype A) z =
      (discreteH1Comparison _ (restricted_orbit_locallyConstant A N hA) y).val) :
    (discreteH1Comparison A hA (idx2NativeTrace N hN_open g₀ hg₀ hcov A hA y)).val =
      H1π A (idx2TraceCocycle N g₀ hg₀ hcov A z) := by
  let hAN := restricted_orbit_locallyConstant A N hA
  have hex : ∃ z' : cocycles₁ (Rep.res N.subtype A),
      IsLocallyConstant (z' : N → A) ∧
        H1π (Rep.res N.subtype A) z' = (discreteH1Comparison _ hAN y).val :=
    (mem_continuousClasses_iff _ _).mp (discreteH1Comparison _ hAN y).prop
  have hz' : H1π (Rep.res N.subtype A) (Classical.choose hex) =
      H1π (Rep.res N.subtype A) z :=
    (Classical.choose_spec hex).2.trans hz.symm
  unfold idx2NativeTrace
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [LinearEquiv.apply_symm_apply]
  exact idx2TraceCocycle_class_eq N g₀ hg₀ hcov A hz'

end IndexTwoContinuousTrace

/-! ## Section 4: Quadratic Base-Change Conjugation, Local Coboundary, and Trace on `Ш` -/

section QuadraticShaTrace

attribute [local instance] qbAlg

def conjSubgroupHom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (g₀ : G) : N →ₜ* N where
  toMonoidHom := (MulAut.conjNormal (H := N) g₀⁻¹).toMonoidHom
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem conjSubgroupHom_coe {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (g₀ : G) (n : N) :
    (conjSubgroupHom N g₀ n : G) = g₀⁻¹ * n.val * g₀ := by
  change (MulAut.conjNormal g₀⁻¹ n : G) = _
  rw [MulAut.conjNormal_apply, inv_inv]

theorem conjSubgroupHom_mul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (g₁ g₂ : G) (n : N) :
    conjSubgroupHom N g₂ (conjSubgroupHom N g₁ n) = conjSubgroupHom N (g₁ * g₂) n := by
  ext
  simp [conjSubgroupHom_coe, mul_assoc]

def conjSubgroupCoeffHom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep ℤ G) (N : Subgroup G) [N.Normal] (g₀ : G) :
    Rep.res (conjSubgroupHom N g₀ : N →* N) (Rep.res N.subtype A) ⟶ Rep.res N.subtype A :=
  Rep.ofHom ⟨A.ρ g₀, fun n ↦ LinearMap.ext fun a ↦ by
    change A.ρ g₀ (A.ρ (conjSubgroupHom N g₀ n).val a) = A.ρ n.val (A.ρ g₀ a)
    rw [conjSubgroupHom_coe, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      ← mul_assoc, mul_inv_cancel_left]⟩

def nativeConjH1Map {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep ℤ G) (N : Subgroup G) [N.Normal] (g₀ : G) :
    nativeH1 (Rep.res N.subtype A) ⟶ nativeH1 (Rep.res N.subtype A) :=
  _root_.ContinuousCohomology.map (conjSubgroupHom N g₀)
    (discreteTopHom (conjSubgroupCoeffHom A N g₀)) 1

private theorem nativeConjH1Map_mul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (N : Subgroup G) [N.Normal] (g₁ g₂ : G) (x : nativeH1 (Rep.res N.subtype A)) :
    nativeConjH1Map A N g₁ (nativeConjH1Map A N g₂ x) = nativeConjH1Map A N (g₁ * g₂) x := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN x).prop
  have hm₂ : discreteH1Comparison _ hAN (nativeConjH1Map A N g₂ x) =
      mapContinuous (conjSubgroupHom N g₂ : N →* N) (conjSubgroupHom N g₂).continuous_toFun
        (conjSubgroupCoeffHom A N g₂) (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjSubgroupHom N g₂) (conjSubgroupCoeffHom A N g₂) hAN hAN x
  have hm₁ : discreteH1Comparison _ hAN (nativeConjH1Map A N g₁ (nativeConjH1Map A N g₂ x)) =
      mapContinuous (conjSubgroupHom N g₁ : N →* N) (conjSubgroupHom N g₁).continuous_toFun
        (conjSubgroupCoeffHom A N g₁) (discreteH1Comparison _ hAN (nativeConjH1Map A N g₂ x)) :=
    discreteH1Comparison_map (conjSubgroupHom N g₁) (conjSubgroupCoeffHom A N g₁) hAN hAN
      (nativeConjH1Map A N g₂ x)
  have hm₁₂ : discreteH1Comparison _ hAN (nativeConjH1Map A N (g₁ * g₂) x) =
      mapContinuous (conjSubgroupHom N (g₁ * g₂) : N →* N)
        (conjSubgroupHom N (g₁ * g₂)).continuous_toFun (conjSubgroupCoeffHom A N (g₁ * g₂))
        (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjSubgroupHom N (g₁ * g₂))
      (conjSubgroupCoeffHom A N (g₁ * g₂)) hAN hAN x
  rw [hm₁, hm₂, hm₁₂]
  change (groupCohomology.map (conjSubgroupHom N g₁ : N →* N) (conjSubgroupCoeffHom A N g₁) 1)
      ((groupCohomology.map (conjSubgroupHom N g₂ : N →* N) (conjSubgroupCoeffHom A N g₂) 1)
        (discreteH1Comparison _ hAN x).val) =
    (groupCohomology.map (conjSubgroupHom N (g₁ * g₂) : N →* N)
      (conjSubgroupCoeffHom A N (g₁ * g₂)) 1) (discreteH1Comparison _ hAN x).val
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply]
  congr 1
  ext n
  change A.ρ g₁ (A.ρ g₂ (z (conjSubgroupHom N g₂ (conjSubgroupHom N g₁ n)))) =
    A.ρ (g₁ * g₂) (z (conjSubgroupHom N (g₁ * g₂) n))
  rw [conjSubgroupHom_mul, map_mul, Module.End.mul_apply]

private theorem nativeConjH1Map_mem_eq_self
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (N : Subgroup G) [N.Normal] {n₀ : G} (hn₀ : n₀ ∈ N)
    (x : nativeH1 (Rep.res N.subtype A)) :
    nativeConjH1Map A N n₀ x = x := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN x).prop
  have hm : discreteH1Comparison _ hAN (nativeConjH1Map A N n₀ x) =
      mapContinuous (conjSubgroupHom N n₀ : N →* N) (conjSubgroupHom N n₀).continuous_toFun
        (conjSubgroupCoeffHom A N n₀) (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjSubgroupHom N n₀) (conjSubgroupCoeffHom A N n₀) hAN hAN x
  rw [hm]
  change (groupCohomology.map (conjSubgroupHom N n₀ : N →* N) (conjSubgroupCoeffHom A N n₀) 1)
    (discreteH1Comparison _ hAN x).val = (discreteH1Comparison _ hAN x).val
  rw [← hz, H1π_comp_map_apply, H1π_eq_iff]
  let m : N := ⟨n₀, hn₀⟩
  refine ⟨z m, funext fun n ↦ ?_⟩
  let n' : N := conjSubgroupHom N n₀ n
  have hcomm : m * n' = n * m := by
    ext
    change n₀ * (conjSubgroupHom N n₀ n).val = n.val * n₀
    rw [conjSubgroupHom_coe, ← mul_assoc, mul_inv_cancel_left]
  have e₁ := (mem_cocycles₁_iff z).mp z.prop m n'
  have e₂ := (mem_cocycles₁_iff z).mp z.prop n m
  rw [hcomm] at e₁
  have heq : (Rep.res N.subtype A).ρ m (z n') + z m =
      (Rep.res N.subtype A).ρ n (z m) + z n := e₁.symm.trans e₂
  change (Rep.res N.subtype A).ρ n (z m) - z m = A.ρ n₀ (z n') - z n
  have hρm : (Rep.res N.subtype A).ρ m (z n') = A.ρ n₀ (z n') := rfl
  rw [hρm] at heq
  calc (Rep.res N.subtype A).ρ n (z m) - z m
      = ((Rep.res N.subtype A).ρ n (z m) + z n) - z n - z m := by abel
    _ = (A.ρ n₀ (z n') + z m) - z n - z m := by rw [← heq]
    _ = A.ρ n₀ (z n') - z n := by abel

def pointH1ConjHom {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) [(GKrel F L).Normal] (W : WeierstrassCurve F) (g₀ : GK F) :
    letI := incAlg hFL
    nativeH1 (pointRep (W.baseChange L)) →+ nativeH1 (pointRep (W.baseChange L)) :=
  letI := incAlg hFL
  (pointH1RelEquiv hFL W).symm.toAddMonoidHom.comp
    ((nativeConjH1Map (pointRep W) (GKrel F L) g₀).hom.toLinearMap.toAddMonoidHom.comp
      (pointH1RelEquiv hFL W).toAddMonoidHom)

private theorem nativeH1TransportEquiv_conj_cocycle
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (N : Subgroup G) [N.Normal] (φ : H ≃ₜ* N)
    {A₁ : Rep ℤ H} (A : Rep ℤ G)
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : H ↦ A₁.ρ g a))
    (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (e : A₁ ≃+ Rep.res N.subtype A)
    (he : ∀ g : H, ∀ a : A₁, e (A₁.ρ g a) = (Rep.res N.subtype A).ρ (φ g) (e a))
    (g₁ : G) (y : nativeH1 A₁) (z : cocycles₁ A₁)
    (hz : H1π A₁ z = (discreteH1Comparison A₁ hA₁ y).val) :
    ∃ z₁ : cocycles₁ A₁,
      (∀ g : H, z₁ g = e.symm (A.ρ g₁ (e (z (φ.symm (conjSubgroupHom N g₁ (φ g))))))) ∧
      H1π A₁ z₁ =
        (discreteH1Comparison A₁ hA₁
          ((nativeH1TransportEquiv φ hA₁ (restricted_orbit_locallyConstant A N hA) e he).symm
            (nativeConjH1Map A N g₁
              (nativeH1TransportEquiv φ hA₁ (restricted_orbit_locallyConstant A N hA) e he y)))).val := by
  let hAN := restricted_orbit_locallyConstant A N hA
  let φ_inv : N →ₜ* H := φ.symm
  let φ_to : H →ₜ* N := φ
  let f_to := repEquivForward φ e he
  let f_inv := repEquivBackward φ e he
  let z_rel := mapCocycles₁ (φ_inv : N →* H) f_to z
  let z_conj := mapCocycles₁ (conjSubgroupHom N g₁ : N →* N) (conjSubgroupCoeffHom A N g₁) z_rel
  let z₁ := mapCocycles₁ (φ_to : H →* N) f_inv z_conj
  refine ⟨z₁, fun _ ↦ rfl, ?_⟩
  let eqv := nativeH1TransportEquiv φ hA₁ hAN e he
  have hm₁ := discreteH1Comparison_map φ_inv f_to hA₁ hAN y
  have hm₂ : discreteH1Comparison _ hAN (nativeConjH1Map A N g₁ (eqv y)) =
      mapContinuous (conjSubgroupHom N g₁ : N →* N) (conjSubgroupHom N g₁).continuous_toFun
        (conjSubgroupCoeffHom A N g₁) (discreteH1Comparison _ hAN (eqv y)) :=
    discreteH1Comparison_map (conjSubgroupHom N g₁) (conjSubgroupCoeffHom A N g₁) hAN hAN (eqv y)
  have hm₃ := discreteH1Comparison_map φ_to f_inv hAN hA₁ (nativeConjH1Map A N g₁ (eqv y))
  have hd : eqv.symm (nativeConjH1Map A N g₁ (eqv y)) =
      _root_.ContinuousCohomology.map φ_to (discreteTopHom f_inv) 1
        (nativeConjH1Map A N g₁ (eqv y)) := rfl
  have hd_rel : eqv y = _root_.ContinuousCohomology.map φ_inv (discreteTopHom f_to) 1 y := rfl
  change H1π A₁ z₁ = (discreteH1Comparison A₁ hA₁ (eqv.symm (nativeConjH1Map A N g₁ (eqv y)))).val
  rw [hd, congrArg Subtype.val hm₃]
  change H1π A₁ z₁ = (groupCohomology.map (φ_to : H →* N) f_inv 1)
    ((discreteH1Comparison _ hAN (nativeConjH1Map A N g₁ (eqv y))).val)
  rw [congrArg Subtype.val hm₂]
  change H1π A₁ z₁ = (groupCohomology.map (φ_to : H →* N) f_inv 1)
    ((groupCohomology.map (conjSubgroupHom N g₁ : N →* N) (conjSubgroupCoeffHom A N g₁) 1)
      ((discreteH1Comparison _ hAN (eqv y)).val))
  rw [hd_rel, congrArg Subtype.val hm₁]
  change H1π A₁ z₁ = (groupCohomology.map (φ_to : H →* N) f_inv 1)
    ((groupCohomology.map (conjSubgroupHom N g₁ : N →* N) (conjSubgroupCoeffHom A N g₁) 1)
      ((groupCohomology.map (φ_inv : N →* H) f_to 1)
        ((discreteH1Comparison A₁ hA₁ y).val)))
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply]

set_option maxHeartbeats 600000 in
theorem pointH1ConjHom_mem_pointSha {F L : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField L] (hFL : F ≤ L) [(GKrel F L).Normal]
    (W : WeierstrassCurve F) (g₀ : GK F)
    {y : letI := incAlg hFL; nativeH1 (pointRep (W.baseChange L))}
    (hy : letI := incAlg hFL; y ∈ pointSha L (W.baseChange L)) :
    letI := incAlg hFL
    pointH1ConjHom hFL W g₀ y ∈ pointSha L (W.baseChange L) := by
  let := incAlg hFL
  intro w
  let σ₀ : Gal(L / F) := restrictRel hFL g₀
  let w' : Place L := w.comap σ₀.toRingHom
  have hw' : w.comap σ₀.toRingEquiv.toRingHom = w' := rfl
  let e_comp : w'.Completion ≃+* w.Completion := Place.mapEquiv σ₀.toRingEquiv hw'
  have he_alg (a : L) :
      e_comp (algebraMap L w'.Completion a) = algebraMap L w.Completion (σ₀ a) :=
    Place.map_algebraMap σ₀.toRingHom hw' a
  let : Algebra F (AlgebraicClosure w'.Completion) :=
    ((algebraMap L (AlgebraicClosure w'.Completion)).comp (inc hFL)).toAlgebra
  let : Algebra F (AlgebraicClosure w.Completion) :=
    ((algebraMap L (AlgebraicClosure w.Completion)).comp (inc hFL)).toAlgebra
  let eAlg := IsAlgClosure.equivOfEquiv (AlgebraicClosure w'.Completion)
    (AlgebraicClosure w.Completion) e_comp
  have hbase (c : w'.Completion) :
      eAlg (algebraMap w'.Completion (AlgebraicClosure w'.Completion) c) =
        algebraMap w.Completion (AlgebraicClosure w.Completion) (e_comp c) :=
    IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure w'.Completion)
      (AlgebraicClosure w.Completion) e_comp c
  let Etil_F : AlgebraicClosure w'.Completion ≃ₐ[F] AlgebraicClosure w.Completion :=
    AlgEquiv.ofRingEquiv (f := eAlg) fun a ↦ by
      have hσa : σ₀ (inc hFL a) = inc hFL a := σ₀.commutes a
      change eAlg (algebraMap L (AlgebraicClosure w'.Completion) (inc hFL a)) =
        algebraMap L (AlgebraicClosure w.Completion) (inc hFL a)
      rw [IsScalarTower.algebraMap_apply L w'.Completion (AlgebraicClosure w'.Completion),
        hbase, he_alg, hσa,
        ← IsScalarTower.algebraMap_apply L w.Completion (AlgebraicClosure w.Completion)]
  have hEtil_base (c : w'.Completion) :
      Etil_F (algebraMap w'.Completion (AlgebraicClosure w'.Completion) c) =
        algebraMap w.Completion (AlgebraicClosure w.Completion) (e_comp c) :=
    hbase c
  let ι₁ : qbar →+* AlgebraicClosure w.Completion :=
    (placeQbarMap L w).toRingHom.comp (g₀ : GQ).toRingHom
  let ι₂ : qbar →+* AlgebraicClosure w.Completion :=
    Etil_F.toRingEquiv.toRingHom.comp (placeQbarMap L w').toRingHom
  have hι_eq_L (a : L) : ι₂ (inclAlg L a) = ι₁ (inclAlg L a) := by
    let : Algebra L qbar := qbAlg L
    change Etil_F (placeQbarMap L w' (inclAlg L a)) =
      placeQbarMap L w ((g₀ : GQ) (inclAlg L a))
    rw [← inclAlg_restrictRel hFL g₀ a]
    have hL_alg (b : L) : inclAlg L b = algebraMap L qbar b := rfl
    rw [hL_alg a, hL_alg (σ₀ a), (placeQbarMap L w').commutes a,
      (placeQbarMap L w).commutes (σ₀ a),
      IsScalarTower.algebraMap_apply L w.Completion (AlgebraicClosure w.Completion),
      IsScalarTower.algebraMap_apply L w'.Completion (AlgebraicClosure w'.Completion)]
    exact (hEtil_base (algebraMap L w'.Completion a)).trans
      (congrArg (algebraMap w.Completion _) (he_alg a))
  obtain ⟨u, hu⟩ := exists_gk_comp_base L ι₂ ι₁ hι_eq_L
  let u_rel : GKrel F L := gkRelHomeo hFL u
  let g₁ : GK F := g₀ * (u_rel.val)⁻¹
  have hconj_eq : pointH1ConjHom hFL W g₀ y = pointH1ConjHom hFL W g₁ y := by
    apply (pointH1RelEquiv hFL W).injective
    dsimp [pointH1ConjHom]
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hmul := nativeConjH1Map_mul (pointRep W) (locallyConstant_pointOrbit W)
      (GKrel F L) g₀ (u_rel.val)⁻¹ (pointH1RelEquiv hFL W y)
    rw [← hmul]
    exact congrArg (nativeConjH1Map (pointRep W) (GKrel F L) g₀)
      (nativeConjH1Map_mem_eq_self (pointRep W) (locallyConstant_pointOrbit W)
        (GKrel F L) ((GKrel F L).inv_mem u_rel.prop) (pointH1RelEquiv hFL W y)).symm
  rw [hconj_eq]
  have hqbar_g₁ (x : qbar) :
      placeQbarMap L w ((g₁ : GQ) x) = Etil_F (placeQbarMap L w' x) := by
    have hu' := hu ((u⁻¹ : GK L).val x)
    change Etil_F (placeQbarMap L w' ((u : GQ) ((u⁻¹ : GK L).val x))) =
      placeQbarMap L w ((g₀ : GQ) ((u⁻¹ : GK L).val x)) at hu'
    have hcan : (u : GQ) ((u⁻¹ : GK L).val x) = x := by
      change ((u * u⁻¹ : GK L) : GQ) x = x
      simp
    rw [hcan] at hu'
    exact hu'.symm
  let hL_lc := locallyConstant_pointOrbit (W.baseChange L)
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison _ hL_lc y).prop
  have hy_w' : placePointH1Map L w' (W.baseChange L) y = 0 := hy w'
  obtain ⟨b', hb'⟩ := (nativeH1_map_eq_zero_iff (gkPlaceRestriction L w')
    (placePointCoeff L w' (W.baseChange L)) hL_lc
    (absPointRep_locallyConstant L w'.Completion (W.baseChange L)) y z hz).mp hy_w'
  obtain ⟨z₁, hz₁_eval, hz₁_cls⟩ := nativeH1TransportEquiv_conj_cocycle (GKrel F L)
    (gkRelHomeo hFL) (A₁ := pointRep (W.baseChange L)) (pointRep W) hL_lc
    (locallyConstant_pointOrbit W) (geomPointEquiv hFL W)
    (fun g P ↦ geomPointEquiv_intertwines hFL W g P) g₁ y z hz
  unfold placePointH1Map
  rw [nativeH1_map_eq_zero_iff (gkPlaceRestriction L w)
    (placePointCoeff L w (W.baseChange L)) hL_lc
    (absPointRep_locallyConstant L w.Completion (W.baseChange L))
    (pointH1ConjHom hFL W g₁ y) z₁ hz₁_cls]
  have cEq_w' : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w'.Completion)) =
      (W.baseChange (AlgebraicClosure w'.Completion)).toAffine := by ext <;> rfl
  have cEq_w : (W.baseChange (AlgebraicClosure w.Completion)).toAffine =
      ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w.Completion)) := by ext <;> rfl
  let T_pt := baseChangeAlgEquivPointEquiv W Etil_F cEq_w' cEq_w
  refine ⟨T_pt b', fun τ ↦ ?_⟩
  let τ_aut : AlgebraicClosure w.Completion ≃ₐ[w.Completion] AlgebraicClosure w.Completion := τ
  have hfix (c : w'.Completion) :
      Etil_F.toRingEquiv.symm (τ_aut (Etil_F
        (algebraMap w'.Completion (AlgebraicClosure w'.Completion) c))) =
        algebraMap w'.Completion (AlgebraicClosure w'.Completion) c := by
    rw [hEtil_base c, τ_aut.commutes (e_comp c), ← hEtil_base c]
    exact Etil_F.symm_apply_apply _
  let τ' : Field.absoluteGaloisGroup w'.Completion :=
    AlgEquiv.ofRingEquiv
      (f := Etil_F.toRingEquiv.trans (τ_aut.toRingEquiv.trans Etil_F.toRingEquiv.symm)) hfix
  let τ'_aut : AlgebraicClosure w'.Completion ≃ₐ[w'.Completion] AlgebraicClosure w'.Completion := τ'
  have hτ_Etil (ω : AlgebraicClosure w'.Completion) : Etil_F (τ'_aut ω) = τ_aut (Etil_F ω) :=
    Etil_F.apply_symm_apply (τ_aut (Etil_F ω))
  have hgk_eq : (gkRelHomeo hFL).symm
      (conjSubgroupHom (GKrel F L) g₁ (gkRelHomeo hFL (gkPlaceRestriction L w τ))) =
    gkPlaceRestriction L w' τ' := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply (placeQbarMap L w').injective
    apply Etil_F.injective
    have hlhs : Etil_F (placeQbarMap L w' (((gkRelHomeo hFL).symm
        (conjSubgroupHom (GKrel F L) g₁ (gkRelHomeo hFL (gkPlaceRestriction L w τ))) : GK L).val x)) =
      τ_aut (Etil_F (placeQbarMap L w' x)) := by
      rw [← hqbar_g₁]
      have hg_cancel : (g₁ : GQ) (((gkRelHomeo hFL).symm
          (conjSubgroupHom (GKrel F L) g₁
            (gkRelHomeo hFL (gkPlaceRestriction L w τ))) : GK L).val x) =
        (gkPlaceRestriction L w τ : GK L).val ((g₁ : GQ) x) := by
        have hval : (((gkRelHomeo hFL).symm
            (conjSubgroupHom (GKrel F L) g₁
              (gkRelHomeo hFL (gkPlaceRestriction L w τ))) : GK L).val) =
          (g₁ : GQ)⁻¹ * (gkPlaceRestriction L w τ : GK L).val * (g₁ : GQ) := by
          have hc := conjSubgroupHom_coe (GKrel F L) g₁
            (gkRelHomeo hFL (gkPlaceRestriction L w τ))
          exact congrArg Subtype.val hc
        rw [hval]
        let u₀ : GQ := (gkPlaceRestriction L w τ : GK L).val
        change ((g₁ : GQ) * ((g₁ : GQ)⁻¹ * u₀ * (g₁ : GQ))) x = (u₀ * (g₁ : GQ)) x
        rw [← mul_assoc (g₁ : GQ), mul_inv_cancel_left]
      rw [hg_cancel]
      have hcomm_w := AlgHom.congr_fun (placeQbarMap_commutes L w τ) ((g₁ : GQ) x)
      change placeQbarMap L w ((gkPlaceRestriction L w τ : GK L).val ((g₁ : GQ) x)) =
        τ_aut (placeQbarMap L w ((g₁ : GQ) x)) at hcomm_w
      rw [hcomm_w, hqbar_g₁]
    have hrhs : Etil_F (placeQbarMap L w' ((gkPlaceRestriction L w' τ' : GK L).val x)) =
        τ_aut (Etil_F (placeQbarMap L w' x)) := by
      have hcomm_w' := AlgHom.congr_fun (placeQbarMap_commutes L w' τ') x
      change placeQbarMap L w' ((gkPlaceRestriction L w' τ' : GK L).val x) =
        τ'_aut (placeQbarMap L w' x) at hcomm_w'
      rw [hcomm_w']
      exact hτ_Etil (placeQbarMap L w' x)
    exact hlhs.trans hrhs.symm
  change Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      (z₁ (gkPlaceRestriction L w τ)) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion τ).toAlgHom (T_pt b') -
      T_pt b'
  rw [hz₁_eval, hgk_eq]
  have hmap_pt (P : GeometricPoints (W.baseChange L)) :
      Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
        ((geomPointEquiv hFL W).symm ((pointRep W).ρ g₁ (geomPointEquiv hFL W P))) =
      T_pt (Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w') P) := by
    cases P with
    | zero => rfl
    | some x y h =>
      have h₁ : (W.toAffine ⁄ qbar).Nonsingular x y := by
        have hc : ((W.baseChange L).toAffine ⁄ qbar) = (W.toAffine ⁄ qbar) := by ext <;> rfl
        exact hc ▸ h
      have heq₁ : geomPointEquiv hFL W (.some x y h) = .some x y h₁ := rfl
      have hρ_ex : ∃ h₂, (pointRep W).ρ g₁ (.some x y h₁) = .some ((g₁ : GQ) x) ((g₁ : GQ) y) h₂ := by
        have heq : (pointRep W).ρ g₁ (.some x y h₁) =
            Point.map (W' := W.toAffine) (GKEquiv F g₁).toAlgHom (.some x y h₁) := rfl
        rw [heq, Point.map_some]
        exact ⟨_, rfl⟩
      obtain ⟨h₂, hρ⟩ := hρ_ex
      have h₃ : ((W.baseChange L).toAffine ⁄ qbar).Nonsingular ((g₁ : GQ) x) ((g₁ : GQ) y) := by
        have hc : ((W.baseChange L).toAffine ⁄ qbar) = (W.toAffine ⁄ qbar) := by ext <;> rfl
        exact hc ▸ h₂
      have heq₃ : (geomPointEquiv hFL W).symm (.some ((g₁ : GQ) x) ((g₁ : GQ) y) h₂) =
          .some ((g₁ : GQ) x) ((g₁ : GQ) y) h₃ := rfl
      rw [heq₁, hρ, heq₃, Point.map_some, Point.map_some]
      obtain ⟨h₄, hT₄⟩ := baseChangeAlgEquivPointEquiv_some W Etil_F cEq_w' cEq_w _
      rw [hT₄]
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hqbar_g₁ x, hqbar_g₁ y⟩
  let P₀ : GeometricPoints (W.baseChange L) := z (gkPlaceRestriction L w' τ')
  let b'_pt : ((W.baseChange L).toAffine ⁄ (AlgebraicClosure w'.Completion)).Point := b'
  have hb'' : Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w') P₀ =
      Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w'.Completion τ').toAlgHom b'_pt -
        b'_pt := hb' τ'
  change Point.map (W' := (W.baseChange L).toAffine) (placeQbarMap L w)
      ((geomPointEquiv hFL W).symm ((pointRep W).ρ g₁ (geomPointEquiv hFL W P₀))) =
    Point.map (W' := (W.baseChange L).toAffine) (absAutOver L w.Completion τ).toAlgHom
      (T_pt b'_pt) - T_pt b'_pt
  rw [hmap_pt P₀, hb'', map_sub]
  congr 1
  exact baseChangeAlgEquivPointEquiv_comm_map W Etil_F cEq_w' cEq_w
    (absAutOver L w'.Completion τ').toAlgHom (absAutOver L w.Completion τ).toAlgHom
    hτ_Etil b'_pt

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
  let y_inv := pointH1ConjHom hFL W u⁻¹ y
  have hy_inv : y_inv ∈ pointSha L (W.baseChange L) :=
    pointH1ConjHom_mem_pointSha hFL W u⁻¹ hy
  let hL_lc := locallyConstant_pointOrbit (W.baseChange L)
  let hF_lc := locallyConstant_pointOrbit W
  let hAN := restricted_orbit_locallyConstant (pointRep W) (GKrel F L) hF_lc
  obtain ⟨zL, _, hzL⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison _ hL_lc y_inv).prop
  obtain ⟨b₁, hb₁⟩ := (nativeH1_map_eq_zero_iff (gkPlaceRestriction L w)
    (placePointCoeff L w (W.baseChange L)) hL_lc
    (absPointRep_locallyConstant L w.Completion (W.baseChange L)) y_inv zL hzL).mp (hy_inv w)
  let f_to := repEquivForward (gkRelHomeo hFL)
    (A₁ := pointRep (W.baseChange L))
    (A₂ := Rep.res (GKrel F L).subtype (pointRep W))
    (geomPointEquiv hFL W)
    (fun g P ↦ geomPointEquiv_intertwines hFL W g P)
  let φ_inv : GKrel F L →ₜ* GK L := (gkRelHomeo hFL).symm
  let conj_u : GKrel F L →ₜ* GKrel F L := conjSubgroupHom (GKrel F L) u
  let coeff_u := conjSubgroupCoeffHom (pointRep W) (GKrel F L) u
  let z_rel := mapCocycles₁ (φ_inv : GKrel F L →* GK L) f_to zL
  let z_u := mapCocycles₁ (conj_u : GKrel F L →* GKrel F L) coeff_u z_rel
  have hzu_cls : H1π (Rep.res (GKrel F L).subtype (pointRep W)) z_u =
      H1π (Rep.res (GKrel F L).subtype (pointRep W)) z := by
    have hd_rel : pointH1RelEquiv hFL W y_inv =
        _root_.ContinuousCohomology.map φ_inv (discreteTopHom f_to) 1 y_inv := rfl
    have hm_rel := discreteH1Comparison_map φ_inv f_to hL_lc hAN y_inv
    have hm_u := discreteH1Comparison_map conj_u coeff_u hAN hAN (pointH1RelEquiv hFL W y_inv)
    have h_yinv_eq : nativeConjH1Map (pointRep W) (GKrel F L) u (pointH1RelEquiv hFL W y_inv) =
        pointH1RelEquiv hFL W y := by
      dsimp [y_inv, pointH1ConjHom]
      rw [AddEquiv.apply_symm_apply, nativeConjH1Map_mul _ hF_lc, mul_inv_cancel,
        nativeConjH1Map_mem_eq_self _ hF_lc _ (GKrel F L).one_mem]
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
  have hconj_eq : (gkRelHomeo hFL).symm (conjSubgroupHom (GKrel F L) u s_F) =
      gkPlaceRestriction L w σ₁ := by
    have hc_u := hconj_u σ₀ σ₁ hΨ_σ
    apply (gkRelHomeo hFL).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [conjSubgroupHom_coe]
    dsimp [s_F]
    calc u⁻¹ * gkPlaceRestriction F v σ₀ * u
        = u⁻¹ * (gkPlaceRestriction F v σ₀ * u) := by group
      _ = u⁻¹ * (u * (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val) := by rw [← hc_u]
      _ = (gkRelHomeo hFL (gkPlaceRestriction L w σ₁)).val := inv_mul_cancel_left _ _
  have hzu_eval : z_u s_F =
      (pointRep W).ρ u (geomPointEquiv hFL W (zL (gkPlaceRestriction L w σ₁))) := by
    change (pointRep W).ρ u
      (geomPointEquiv hFL W (zL ((gkRelHomeo hFL).symm (conjSubgroupHom (GKrel F L) u s_F)))) = _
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

def quadCorestrictH1 {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) [(GKrel K L).Normal]
    (g₀ : GK K) (hg₀ : g₀ ∉ GKrel K L)
    (hcov : ∀ x : GK K, x ∈ GKrel K L ∨ x * g₀⁻¹ ∈ GKrel K L)
    (W : WeierstrassCurve K) :
    letI := incAlg hKL
    nativeH1 (pointRep (W.baseChange L)) →+ nativeH1 (pointRep W) :=
  letI := incAlg hKL
  (idx2NativeTrace (GKrel K L) isOpen_GKrel g₀ hg₀ hcov
    (pointRep W) (locallyConstant_pointOrbit W)).comp
    (pointH1RelEquiv hKL W).toAddMonoidHom

set_option maxHeartbeats 800000 in
theorem quadCorestrictH1_comp_fullH1Restrict
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) [(GKrel K L).Normal]
    (g₀ : GK K) (hg₀ : g₀ ∉ GKrel K L)
    (hcov : ∀ x : GK K, x ∈ GKrel K L ∨ x * g₀⁻¹ ∈ GKrel K L)
    (W : WeierstrassCurve K) (x : nativeH1 (pointRep W)) :
    letI := incAlg hKL
    quadCorestrictH1 hKL g₀ hg₀ hcov W (fullH1Restrict hKL W x) = (2 : ℕ) • x := by
  let := incAlg hKL
  let N := GKrel K L
  let hK_lc := locallyConstant_pointOrbit W
  let hAN := restricted_orbit_locallyConstant (pointRep W) N hK_lc
  apply (discreteH1Comparison (pointRep W) hK_lc).injective
  apply Subtype.ext
  obtain ⟨Z, _, hZ⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (pointRep W) hK_lc x).prop
  let inc_hom : N →ₜ* GK K := ⟨N.subtype, continuous_subtype_val⟩
  let z_res := mapCocycles₁ N.subtype (𝟙 (Rep.res N.subtype (pointRep W))) Z
  have hrel : pointH1RelEquiv hKL W (fullH1Restrict hKL W x) =
      nativeRestriction (pointRep W) N x :=
    (pointH1RelEquiv hKL W).apply_symm_apply (nativeRestriction (pointRep W) N x)
  have hz_res : H1π (Rep.res N.subtype (pointRep W)) z_res =
      (discreteH1Comparison _ hAN (pointH1RelEquiv hKL W (fullH1Restrict hKL W x))).val := by
    rw [hrel]
    have hm := discreteH1Comparison_map inc_hom
      (𝟙 (Rep.res N.subtype (pointRep W))) hK_lc hAN x
    have hd : nativeRestriction (pointRep W) N x =
        _root_.ContinuousCohomology.map inc_hom
          (discreteTopHom (𝟙 (Rep.res N.subtype (pointRep W)))) 1 x := rfl
    rw [hd, congrArg Subtype.val hm]
    change H1π _ z_res =
      (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype (pointRep W))) 1)
        ((discreteH1Comparison (pointRep W) hK_lc x).val)
    rw [← hZ, H1π_comp_map_apply]
  have htr := idx2NativeTrace_cocycle N isOpen_GKrel g₀ hg₀ hcov (pointRep W) hK_lc
    (pointH1RelEquiv hKL W (fullH1Restrict hKL W x)) z_res hz_res
  change (discreteH1Comparison (pointRep W) hK_lc
    (idx2NativeTrace N isOpen_GKrel g₀ hg₀ hcov (pointRep W) hK_lc
      (pointH1RelEquiv hKL W (fullH1Restrict hKL W x)))).val =
    (discreteH1Comparison (pointRep W) hK_lc ((2 : ℕ) • x)).val
  rw [htr, map_nsmul, Submodule.coe_smul_of_tower, ← hZ, ← map_nsmul, H1π_eq_iff]
  refine ⟨- (pointRep W).ρ g₀⁻¹ (Z g₀), funext fun γ ↦ ?_⟩
  have hcomp := idx2TraceFun_comp_res N g₀ hg₀ hcov (pointRep W) Z γ
  change (pointRep W).ρ γ (- (pointRep W).ρ g₀⁻¹ (Z g₀)) - (- (pointRep W).ρ g₀⁻¹ (Z g₀)) =
    idx2TraceFun N g₀ hcov (pointRep W) z_res γ - (2 : ℕ) • Z γ
  rw [hcomp, map_neg]
  abel

private theorem nativeRestriction_idx2NativeTrace
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A : Rep ℤ G) (hA : ∀ a : A, IsLocallyConstant (fun g : G ↦ A.ρ g a))
    (y_rel : nativeH1 (Rep.res N.subtype A)) :
    nativeRestriction A N (idx2NativeTrace N hN_open g₀ hg₀ hcov A hA y_rel) =
      y_rel + nativeConjH1Map A N g₀⁻¹ y_rel := by
  let hAN := restricted_orbit_locallyConstant A N hA
  let tr_y := idx2NativeTrace N hN_open g₀ hg₀ hcov A hA y_rel
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN y_rel).prop
  have htr := idx2NativeTrace_cocycle N hN_open g₀ hg₀ hcov A hA y_rel z hz
  let inc_hom : N →ₜ* G := ⟨N.subtype, continuous_subtype_val⟩
  have hm_res := discreteH1Comparison_map inc_hom (𝟙 (Rep.res N.subtype A)) hA hAN tr_y
  have hd_res : nativeRestriction A N tr_y =
      _root_.ContinuousCohomology.map inc_hom
        (discreteTopHom (𝟙 (Rep.res N.subtype A))) 1 tr_y := rfl
  let conj_hom : N →ₜ* N := conjSubgroupHom N g₀⁻¹
  let coeff_hom := conjSubgroupCoeffHom A N g₀⁻¹
  have hm_conj := discreteH1Comparison_map conj_hom coeff_hom hAN hAN y_rel
  have hd_conj : nativeConjH1Map A N g₀⁻¹ y_rel =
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
  have hconj_s : conjSubgroupHom N g₀⁻¹ s =
      ⟨g₀ * s.val * g₀⁻¹, Subgroup.Normal.conj_mem ‹_› s.val s.prop g₀⟩ := by
    apply Subtype.ext
    rw [conjSubgroupHom_coe, inv_inv]
  change idx2TraceFun N g₀ hcov A z s.val =
    z s + A.ρ g₀⁻¹ (z (conjSubgroupHom N g₀⁻¹ s))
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
    fullH1Restrict hKL W (quadCorestrictH1 hKL g₀ hg₀ hcov W y) =
      y + pointH1ConjHom hKL W g₀⁻¹ y := by
  let := incAlg hKL
  have h := nativeRestriction_idx2NativeTrace (GKrel K L) isOpen_GKrel g₀ hg₀ hcov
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
    quadCorestrictH1 hKL g₀ hg₀ hcov W y ∈ pointSha K W := by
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
      (discreteH1Comparison (pointRep W) hK_lc (quadCorestrictH1 hKL g₀ hg₀ hcov W y)).val :=
    (idx2NativeTrace_cocycle N isOpen_GKrel g₀ hg₀ hcov (pointRep W) hK_lc y_rel z hz).symm
  unfold placePointH1Map
  rw [nativeH1_map_eq_zero_iff (gkPlaceRestriction K v) (placePointCoeff K v W)
    hK_lc (absPointRep_locallyConstant K v.Completion W)
    (quadCorestrictH1 hKL g₀ hg₀ hcov W y) Z_tr hZ_tr]
  obtain ⟨b₀, hb₀⟩ := exists_local_coboundary_on_GKrel hKL W v hy z hz
  by_cases hsplit : ∀ σ₀ : Field.absoluteGaloisGroup v.Completion,
      gkPlaceRestriction K v σ₀ ∈ N
  · let y' := pointH1ConjHom hKL W g₀⁻¹ y
    have hy' : y' ∈ pointSha L (W.baseChange L) :=
      pointH1ConjHom_mem_pointSha hKL W g₀⁻¹ hy
    let conj_hom : N →ₜ* N := conjSubgroupHom N g₀⁻¹
    let coeff_hom := conjSubgroupCoeffHom (pointRep W) N g₀⁻¹
    let z' := mapCocycles₁ (conj_hom : N →* N) coeff_hom z
    have hz' : H1π (Rep.res N.subtype (pointRep W)) z' =
        (discreteH1Comparison _ hAN (pointH1RelEquiv hKL W y')).val := by
      have hm := discreteH1Comparison_map conj_hom coeff_hom hAN hAN y_rel
      have hy'_rel : pointH1RelEquiv hKL W y' =
          _root_.ContinuousCohomology.map conj_hom (discreteTopHom coeff_hom) 1 y_rel := by
        dsimp [y', pointH1ConjHom]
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
    have hconj_x : conjSubgroupHom N g₀⁻¹ ⟨gkPlaceRestriction K v σ₀, hx⟩ =
        ⟨g₀ * gkPlaceRestriction K v σ₀ * g₀⁻¹,
          Subgroup.Normal.conj_mem ‹_› _ hx g₀⟩ := by
      apply Subtype.ext
      rw [conjSubgroupHom_coe, inv_inv]
    have hZ_split : (show GeometricPoints W from Z_tr (gkPlaceRestriction K v σ₀)) =
        (show GeometricPoints W from z ⟨gkPlaceRestriction K v σ₀, hx⟩) +
          (show GeometricPoints W from z' ⟨gkPlaceRestriction K v σ₀, hx⟩) := by
      change idx2TraceFun N g₀ hcov (pointRep W) z (gkPlaceRestriction K v σ₀) =
        z ⟨gkPlaceRestriction K v σ₀, hx⟩ +
          (pointRep W).ρ g₀⁻¹ (z (conjSubgroupHom N g₀⁻¹ ⟨gkPlaceRestriction K v σ₀, hx⟩))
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

def eqVariableChangePointEquiv {F Ω : Type*} [Field F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    (W₁.toAffine ⁄ Ω).Point ≃+ (W₂.toAffine ⁄ Ω).Point :=
  (affineCurveEqPointEquiv (F := Ω) (by rw [← hCW])).trans
    (baseChangedVariableChangePointEquiv C W₂)

theorem eqVariableChangePointEquiv_comm_map
    {F Ω₁ Ω₂ : Type*} [Field F] [Field Ω₁] [Field Ω₂] [DecidableEq Ω₁] [DecidableEq Ω₂]
    [Algebra F Ω₁] [Algebra F Ω₂]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁)
    (σ : Ω₁ →ₐ[F] Ω₂) (P : (W₁.toAffine ⁄ Ω₁).Point) :
    eqVariableChangePointEquiv C hCW (Point.map (W' := W₁.toAffine) σ P) =
      Point.map (W' := W₂.toAffine) σ (eqVariableChangePointEquiv C hCW P) := by
  have h1 : affineCurveEqPointEquiv (F := Ω₂) (by rw [← hCW])
        (Point.map (W' := W₁.toAffine) σ P) =
      Point.map (W' := (C • W₂).toAffine) σ
        (affineCurveEqPointEquiv (F := Ω₁) (by rw [← hCW]) P) := by
    cases P with
    | zero => rfl
    | some x y h =>
      rw [Point.map_some]
      change Point.some (σ x) (σ y) _ = Point.map σ (Point.some x y _)
      rw [Point.map_some]
  dsimp only [eqVariableChangePointEquiv, AddEquiv.trans_apply]
  rw [h1, baseChangedVariableChangePointEquiv_comm_map]

theorem eqVariableChangePointEquiv_symm_comm_map
    {F Ω₁ Ω₂ : Type*} [Field F] [Field Ω₁] [Field Ω₂] [DecidableEq Ω₁] [DecidableEq Ω₂]
    [Algebra F Ω₁] [Algebra F Ω₂]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁)
    (σ : Ω₁ →ₐ[F] Ω₂) (P : (W₂.toAffine ⁄ Ω₁).Point) :
    (eqVariableChangePointEquiv C hCW).symm (Point.map (W' := W₂.toAffine) σ P) =
      Point.map (W' := W₁.toAffine) σ ((eqVariableChangePointEquiv C hCW).symm P) := by
  apply (eqVariableChangePointEquiv C hCW).injective
  rw [AddEquiv.apply_symm_apply, eqVariableChangePointEquiv_comm_map,
    AddEquiv.apply_symm_apply]

def pointRepHom_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    pointRep W₁ ⟶ pointRep W₂ :=
  Rep.ofHom ⟨(eqVariableChangePointEquiv (Ω := qbar) C hCW).toIntLinearEquiv.toLinearMap,
    fun g ↦ LinearMap.ext fun P ↦
      eqVariableChangePointEquiv_comm_map C hCW (GKEquiv F g).toAlgHom P⟩

def pointRepInv_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    pointRep W₂ ⟶ pointRep W₁ :=
  Rep.ofHom ⟨(eqVariableChangePointEquiv (Ω := qbar) C hCW).symm.toIntLinearEquiv.toLinearMap,
    fun g ↦ LinearMap.ext fun P ↦
      eqVariableChangePointEquiv_symm_comm_map C hCW (GKEquiv F g).toAlgHom P⟩

def absPointRepHom_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    absPointRep F v.Completion W₁ ⟶ absPointRep F v.Completion W₂ :=
  Rep.ofHom
    ⟨(eqVariableChangePointEquiv (Ω := AlgebraicClosure v.Completion) C
        hCW).toIntLinearEquiv.toLinearMap,
      fun σ ↦ LinearMap.ext fun P ↦
        eqVariableChangePointEquiv_comm_map C hCW (absAutOver F v.Completion σ).toAlgHom P⟩

def absPointRepInv_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    absPointRep F v.Completion W₂ ⟶ absPointRep F v.Completion W₁ :=
  Rep.ofHom
    ⟨(eqVariableChangePointEquiv (Ω := AlgebraicClosure v.Completion) C
        hCW).symm.toIntLinearEquiv.toLinearMap,
      fun σ ↦ LinearMap.ext fun P ↦
        eqVariableChangePointEquiv_symm_comm_map C hCW (absAutOver F v.Completion σ).toAlgHom P⟩

def pointH1Equiv_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    nativeH1 (pointRep W₁) ≃+ nativeH1 (pointRep W₂) where
  toFun := ConcreteCategory.hom (nativeCoeffMap (pointRepHom_eqVariableChange F C hCW))
  invFun := ConcreteCategory.hom (nativeCoeffMap (pointRepInv_eqVariableChange F C hCW))
  left_inv x := by
    let fHom := pointRepHom_eqVariableChange F C hCW
    let fInv := pointRepInv_eqVariableChange F C hCW
    have hLC₁ := locallyConstant_pointOrbit W₁
    have hLC₂ := locallyConstant_pointOrbit W₂
    apply (discreteH1Comparison (pointRep W₁) hLC₁).injective
    apply Subtype.ext
    obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
      (discreteH1Comparison (pointRep W₁) hLC₁ x).prop
    rw [discreteH1Comparison_natural fInv hLC₂ hLC₁,
      discreteH1Comparison_natural fHom hLC₁ hLC₂]
    change groupCohomology.map (MonoidHom.id (GK F)) fInv 1
      (groupCohomology.map (MonoidHom.id (GK F)) fHom 1
        (discreteH1Comparison _ hLC₁ x).val) = (discreteH1Comparison _ hLC₁ x).val
    rw [← hz, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply]
    congr 1
    apply Subtype.ext
    funext g
    exact (eqVariableChangePointEquiv (Ω := qbar) C hCW).symm_apply_apply (z g)
  right_inv y := by
    let fHom := pointRepHom_eqVariableChange F C hCW
    let fInv := pointRepInv_eqVariableChange F C hCW
    have hLC₁ := locallyConstant_pointOrbit W₁
    have hLC₂ := locallyConstant_pointOrbit W₂
    apply (discreteH1Comparison (pointRep W₂) hLC₂).injective
    apply Subtype.ext
    obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
      (discreteH1Comparison (pointRep W₂) hLC₂ y).prop
    rw [discreteH1Comparison_natural fHom hLC₁ hLC₂,
      discreteH1Comparison_natural fInv hLC₂ hLC₁]
    change groupCohomology.map (MonoidHom.id (GK F)) fHom 1
      (groupCohomology.map (MonoidHom.id (GK F)) fInv 1
        (discreteH1Comparison _ hLC₂ y).val) = (discreteH1Comparison _ hLC₂ y).val
    rw [← hz, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply]
    congr 1
    apply Subtype.ext
    funext g
    exact (eqVariableChangePointEquiv (Ω := qbar) C hCW).apply_symm_apply (z g)
  map_add' x y :=
    map_add (ConcreteCategory.hom (nativeCoeffMap (pointRepHom_eqVariableChange F C hCW))) x y

def pointShaEquiv_eqVariableChange (F : IntermediateField ℚ ℂ) [NumberField F]
    {W₁ W₂ : WeierstrassCurve F} (C : VariableChange F) (hCW : C • W₂ = W₁) :
    pointSha F W₁ ≃+ pointSha F W₂ := by
  let fHom := pointRepHom_eqVariableChange F C hCW
  let fInv := pointRepInv_eqVariableChange F C hCW
  let fvHom := fun v : Place F ↦ absPointRepHom_eqVariableChange F v C hCW
  let fvInv := fun v : Place F ↦ absPointRepInv_eqVariableChange F v C hCW
  let eH1 := pointH1Equiv_eqVariableChange F C hCW
  exact
    { toFun := fun x ↦ ⟨eH1 x.1, fun v ↦
        placePointH1Map_nativeCoeffMap_eq_zero F v fHom (fvHom v)
          (fun P ↦ (eqVariableChangePointEquiv_comm_map C hCW (placeQbarMap F v) P).symm)
          x.1 (x.2 v)⟩
      invFun := fun y ↦ ⟨eH1.symm y.1, fun v ↦
        placePointH1Map_nativeCoeffMap_eq_zero F v fInv (fvInv v)
          (fun P ↦ (eqVariableChangePointEquiv_symm_comm_map C hCW (placeQbarMap F v) P).symm)
          y.1 (y.2 v)⟩
      left_inv := fun x ↦ Subtype.ext (eH1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eH1.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eH1 x.1 y.1) }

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
    nativeH1TransportEquiv φ hB₂ hC₂ e₂ he₂ (nativeCoeffMap f_B y) =
      nativeCoeffMap f_C (nativeH1TransportEquiv φ hB₁ hC₁ e₁ he₁ y) := by
  let φ_inv : H₂ →ₜ* H₁ := φ.symm
  let f_to₁ := repEquivForward φ e₁ he₁
  let f_to₂ := repEquivForward φ e₂ he₂
  apply (discreteH1Comparison C₂ hC₂).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison B₁ hB₁ y).prop
  have hd₁ : nativeH1TransportEquiv φ hB₁ hC₁ e₁ he₁ y =
      _root_.ContinuousCohomology.map φ_inv (discreteTopHom f_to₁) 1 y := rfl
  have hd₂ : nativeH1TransportEquiv φ hB₂ hC₂ e₂ he₂ (nativeCoeffMap f_B y) =
      _root_.ContinuousCohomology.map φ_inv (discreteTopHom f_to₂) 1 (nativeCoeffMap f_B y) := rfl
  have hm_t₂ := discreteH1Comparison_map φ_inv f_to₂ hB₂ hC₂ (nativeCoeffMap f_B y)
  have hm_B := discreteH1Comparison_natural f_B hB₁ hB₂ y
  have hm_C := discreteH1Comparison_natural f_C hC₁ hC₂
    (nativeH1TransportEquiv φ hB₁ hC₁ e₁ he₁ y)
  have hm_t₁ := discreteH1Comparison_map φ_inv f_to₁ hB₁ hC₁ y
  rw [hd₂, congrArg Subtype.val hm_t₂]
  change (groupCohomology.map (φ_inv : H₂ →* H₁) f_to₂ 1)
      ((discreteH1Comparison B₂ hB₂ (nativeCoeffMap f_B y)).val) =
    (discreteH1Comparison C₂ hC₂
      (nativeCoeffMap f_C (nativeH1TransportEquiv φ hB₁ hC₁ e₁ he₁ y))).val
  rw [congrArg Subtype.val hm_B, congrArg Subtype.val hm_C]
  change (groupCohomology.map (φ_inv : H₂ →* H₁) f_to₂ 1)
      ((groupCohomology.map (MonoidHom.id H₁) f_B 1) ((discreteH1Comparison B₁ hB₁ y).val)) =
    (groupCohomology.map (MonoidHom.id H₂) f_C 1)
      ((discreteH1Comparison C₁ hC₁ (nativeH1TransportEquiv φ hB₁ hC₁ e₁ he₁ y)).val)
  rw [hd₁, congrArg Subtype.val hm_t₁]
  change (groupCohomology.map (φ_inv : H₂ →* H₁) f_to₂ 1)
      ((groupCohomology.map (MonoidHom.id H₁) f_B 1) ((discreteH1Comparison B₁ hB₁ y).val)) =
    (groupCohomology.map (MonoidHom.id H₂) f_C 1)
      ((groupCohomology.map (φ_inv : H₂ →* H₁) f_to₁ 1) ((discreteH1Comparison B₁ hB₁ y).val))
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply]
  congr 1
  apply Subtype.ext
  funext h
  exact (hcomm (z (φ.symm h))).symm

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
    nativeCoeffMap (resIntertwiner N E hE_mem) (nativeConjH1Map A₁ N g₀⁻¹ y_rel) =
      - nativeConjH1Map A₂ N g₀⁻¹ (nativeCoeffMap (resIntertwiner N E hE_mem) y_rel) := by
  let hAN₁ := restricted_orbit_locallyConstant A₁ N hA₁
  let hAN₂ := restricted_orbit_locallyConstant A₂ N hA₂
  let f_E := resIntertwiner N E hE_mem
  let conj_hom : N →ₜ* N := conjSubgroupHom N g₀⁻¹
  let coeff₁ := conjSubgroupCoeffHom A₁ N g₀⁻¹
  let coeff₂ := conjSubgroupCoeffHom A₂ N g₀⁻¹
  have hg₀_inv : g₀⁻¹ ∉ N := fun h ↦ hg₀ (N.inv_mem_iff.mp h)
  apply (discreteH1Comparison (Rep.res N.subtype A₂) hAN₂).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A₁) hAN₁ y_rel).prop
  have hm₁ := discreteH1Comparison_natural f_E hAN₁ hAN₂ (nativeConjH1Map A₁ N g₀⁻¹ y_rel)
  have hm_c₁ := discreteH1Comparison_map conj_hom coeff₁ hAN₁ hAN₁ y_rel
  have hm_c₂ := discreteH1Comparison_map conj_hom coeff₂ hAN₂ hAN₂ (nativeCoeffMap f_E y_rel)
  have hm₂ := discreteH1Comparison_natural f_E hAN₁ hAN₂ y_rel
  rw [congrArg Subtype.val hm₁, map_neg, Submodule.coe_neg]
  change (groupCohomology.map (MonoidHom.id N) f_E 1)
      ((discreteH1Comparison _ hAN₁ (nativeConjH1Map A₁ N g₀⁻¹ y_rel)).val) =
    - ((discreteH1Comparison _ hAN₂ (nativeConjH1Map A₂ N g₀⁻¹ (nativeCoeffMap f_E y_rel))).val)
  have hd_c₁ : nativeConjH1Map A₁ N g₀⁻¹ y_rel =
      _root_.ContinuousCohomology.map conj_hom (discreteTopHom coeff₁) 1 y_rel := rfl
  have hd_c₂ : nativeConjH1Map A₂ N g₀⁻¹ (nativeCoeffMap f_E y_rel) =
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
  change E (A₁.ρ g₀⁻¹ (z (conjSubgroupHom N g₀⁻¹ s))) =
    - A₂.ρ g₀⁻¹ (E (z (conjSubgroupHom N g₀⁻¹ s)))
  exact hE_not hg₀_inv (z (conjSubgroupHom N g₀⁻¹ s))

private theorem idx2NativeTrace_nativeCoeffMap_nativeRestriction
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN_open : IsOpen (N : Set G))
    (g₀ : G) (hg₀ : g₀ ∉ N) (hcov : ∀ x : G, x ∈ N ∨ x * g₀⁻¹ ∈ N)
    (A₁ A₂ : Rep ℤ G)
    (hA₁ : ∀ a : A₁, IsLocallyConstant (fun g : G ↦ A₁.ρ g a))
    (hA₂ : ∀ a : A₂, IsLocallyConstant (fun g : G ↦ A₂.ρ g a))
    (E : A₁ →ₗ[ℤ] A₂)
    (hE_mem : ∀ {s : G}, s ∈ N → ∀ a : A₁, E (A₁.ρ s a) = A₂.ρ s (E a))
    (hE_not : ∀ {x : G}, x ∉ N → ∀ a : A₁, E (A₁.ρ x a) = - A₂.ρ x (E a))
    (x : nativeH1 A₁) :
    idx2NativeTrace N hN_open g₀ hg₀ hcov A₂ hA₂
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
  have htr := idx2NativeTrace_cocycle N hN_open g₀ hg₀ hcov A₂ hA₂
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
  ((quadCorestrictH1 hKL g₀ hg₀ hcov W).comp (pointSha L (W.baseChange L)).subtype).codRestrict
    (pointSha K W) fun y ↦ quadCorestrictH1_mem_pointSha hKL d g₀ hg₀ hcov W y.2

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
  have h_cross₁ : quadCorestrictH1 hKL g₀ hg₀ hcov W₀
      (T_H1.symm (fullH1Restrict hKL W_tw x_tw.1)) = 0 := by
    dsimp only [quadCorestrictH1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [pointH1RelEquiv_shortTwist_symm hKL A B e s hs0 hs]
    have hrel_tw : pointH1RelEquiv hKL W_tw (fullH1Restrict hKL W_tw x_tw.1) =
        nativeRestriction (pointRep W_tw) (GKrel K L) x_tw.1 :=
      (pointH1RelEquiv hKL W_tw).apply_symm_apply _
    rw [hrel_tw]
    exact idx2NativeTrace_nativeCoeffMap_nativeRestriction (GKrel K L) isOpen_GKrel g₀ hg₀ hcov
      (pointRep W_tw) (pointRep W₀) (locallyConstant_pointOrbit W_tw)
      (locallyConstant_pointOrbit W₀) (shortTwistGeomEquiv hKL A B e s hs0 hs).symm.toIntLinearEquiv.toLinearMap
      (fun hγ Q ↦ shortTwistGeomEquiv_symm_comm_of_mem hKL A B e s hs0 hs hγ Q)
      (fun hγ Q ↦ shortTwistGeomEquiv_symm_anticomm_of_not_mem hKL d g A B e s hs0 hsg hs hγ Q)
      x_tw.1
  have h_cross₂ : quadCorestrictH1 hKL g₀ hg₀ hcov W_tw
      (T_H1 (fullH1Restrict hKL W₀ x₀.1)) = 0 := by
    dsimp only [quadCorestrictH1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [pointH1RelEquiv_shortTwist hKL A B e s hs0 hs]
    have hrel₀ : pointH1RelEquiv hKL W₀ (fullH1Restrict hKL W₀ x₀.1) =
        nativeRestriction (pointRep W₀) (GKrel K L) x₀.1 :=
      (pointH1RelEquiv hKL W₀).apply_symm_apply _
    rw [hrel₀]
    exact idx2NativeTrace_nativeCoeffMap_nativeRestriction (GKrel K L) isOpen_GKrel g₀ hg₀ hcov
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
      change quadCorestrictH1 hKL g₀ hg₀ hcov W₀ (fullH1Restrict hKL W₀ x₀.1) +
        quadCorestrictH1 hKL g₀ hg₀ hcov W₀ (T_H1.symm (fullH1Restrict hKL W_tw x_tw.1)) =
        (2 : ℕ) • x₀.1
      rw [quadCorestrictH1_comp_fullH1Restrict, h_cross₁, add_zero]
    rw [h_fst, map_nsmul]
    change (2 : ℕ) • eK (eK.symm x.1) = (2 : ℕ) • x.1
    rw [eK.apply_symm_apply]
  · change quadPointShaCorestrict hKL d g₀ hg₀ hcov W_tw
      (T_sha (eL (pointShaQuadraticCombine hKL W C A B e hm s hs0 hs x))) = (2 : ℕ) • x.2
    rw [h_mid, map_add, T_sha.apply_symm_apply, map_add]
    apply Subtype.ext
    change quadCorestrictH1 hKL g₀ hg₀ hcov W_tw (T_H1 (fullH1Restrict hKL W₀ x₀.1)) +
      quadCorestrictH1 hKL g₀ hg₀ hcov W_tw (fullH1Restrict hKL W_tw x_tw.1) =
      (2 : ℕ) • x.2.1
    rw [h_cross₂, zero_add, quadCorestrictH1_comp_fullH1Restrict]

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
  have h_anticomm : T_H1 (pointH1ConjHom hKL W₀ g₀⁻¹ y₀.1) =
      - pointH1ConjHom hKL W_tw g₀⁻¹ (T_H1 y₀.1) := by
    apply (pointH1RelEquiv hKL W_tw).injective
    rw [map_neg, pointH1RelEquiv_shortTwist hKL A B e s hs0 hs]
    have hc₀ : pointH1RelEquiv hKL W₀ (pointH1ConjHom hKL W₀ g₀⁻¹ y₀.1) =
        nativeConjH1Map (pointRep W₀) (GKrel K L) g₀⁻¹ (pointH1RelEquiv hKL W₀ y₀.1) :=
      (pointH1RelEquiv hKL W₀).apply_symm_apply _
    have hc_tw : pointH1RelEquiv hKL W_tw (pointH1ConjHom hKL W_tw g₀⁻¹ (T_H1 y₀.1)) =
        nativeConjH1Map (pointRep W_tw) (GKrel K L) g₀⁻¹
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
  change fullH1Restrict hKL W₀ (quadCorestrictH1 hKL g₀ hg₀ hcov W₀ y₀.1) +
    T_H1.symm (fullH1Restrict hKL W_tw (quadCorestrictH1 hKL g₀ hg₀ hcov W_tw (T_H1 y₀.1))) =
    (2 : ℕ) • y₀.1
  rw [fullH1Restrict_comp_quadCorestrictH1, fullH1Restrict_comp_quadCorestrictH1]
  have h_tw_neg : pointH1ConjHom hKL W_tw g₀⁻¹ (T_H1 y₀.1) =
      - T_H1 (pointH1ConjHom hKL W₀ g₀⁻¹ y₀.1) := by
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
        rw [mul_nsmul, ← h, ← map_nsmul, card_nsmul_eq_zero_of_finite (Ψ (x₁, 0)), map_zero]
      exact congrArg Prod.fst h2N
    · have h := hΦΨ (0, x₂)
      have h2N : (2 * N) • ((0 : pointSha K W), x₂) = 0 := by
        rw [mul_nsmul, ← h, ← map_nsmul, card_nsmul_eq_zero_of_finite (Ψ (0, x₂)), map_zero]
      exact congrArg Prod.snd h2N
  · rintro ⟨hfin₁, hfin₂⟩
    have _ : Finite (pointSha K W) := hfin₁
    have _ : Finite (pointSha K W_tw) := hfin₂
    have _ : Nonempty (pointSha K W × pointSha K W_tw) := ⟨0⟩
    let N := Nat.card (pointSha K W × pointSha K W_tw)
    have hN : 2 * N ≠ 0 := mul_ne_zero two_ne_zero Nat.card_pos.ne'
    refine (finite_pointSha_iff_bounded_exponent L (W.baseChange L)).mpr ⟨2 * N, hN, fun y ↦ ?_⟩
    rw [mul_nsmul, ← hΨΦ y, ← map_nsmul, card_nsmul_eq_zero_of_finite (Φ y), map_zero]

def torsionByProdEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] (m : ℤ) :
    AddSubgroup.torsionBy (M₁ × M₂) m ≃+
      AddSubgroup.torsionBy M₁ m × AddSubgroup.torsionBy M₂ m where
  toFun z := (⟨z.1.1, congrArg Prod.fst z.2⟩, ⟨z.1.2, congrArg Prod.snd z.2⟩)
  invFun xy := ⟨(xy.1.1, xy.2.1), Prod.ext xy.1.2 xy.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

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

def addSubgroupProdEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (P₁ : AddSubgroup M₁) (P₂ : AddSubgroup M₂) :
    ↥(P₁.prod P₂) ≃+ P₁ × P₂ where
  toFun z := (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
  invFun xy := ⟨(xy.1.1, xy.2.1), ⟨xy.1.2, xy.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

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
    pointShaPrimary L (W.baseChange L) p ≃+
      pointShaPrimary K W p ×
        pointShaPrimary K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) p := by
  let := incAlg hKL
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  let P₁ := pointShaPrimary K W p
  let P₂ := pointShaPrimary K W_tw p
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
      hp (pointShaPrimary L (W.baseChange L) p) (fun _ ↦ Iff.rfl)
      (P₁.prod P₂) hP_prod).trans
    (addSubgroupProdEquiv P₁ P₂)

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

end QuadraticTwistShaSplitting

end TruthMines.Results.BirchSwinnertonDyer

end
