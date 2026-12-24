/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.MirabolicOrbit
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PeterssonResidue

/-! # Integral unfolding onto the rational mirabolic subgroup -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate
open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global


attribute [local instance] countable_rationalMatrixGroup

def mirabolicNormOneSubgroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Subgroup (normOneGL n K) :=
  ((rationalNormOneGL n K).comp (mirabolicSubgroup n K).subtype).range

instance discreteTopology_mirabolicNormOneSubgroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    DiscreteTopology (mirabolicNormOneSubgroup n K) := by
  let ι : mirabolicNormOneSubgroup n K → (rationalNormOneGL n K).range :=
    fun g => ⟨g.1, by
      obtain ⟨p, hp⟩ := g.2
      exact ⟨p.1, hp⟩⟩
  have hcont : Continuous ι := continuous_subtype_val.subtype_mk _
  have hinj : Function.Injective ι := by
    intro g₁ g₂ h
    have hv : (ι g₁).1 = (ι g₂).1 := congrArg Subtype.val h
    exact Subtype.ext hv
  apply discreteTopology_of_isOpen_singleton_one
  have he : ι ⁻¹' {ι 1} = ({1} : Set (mirabolicNormOneSubgroup n K)) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hg => hinj hg, fun hg => hg ▸ rfl⟩
  rw [← he]
  exact (isOpen_discrete {ι 1}).preimage hcont

instance countable_mirabolicNormOneSubgroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Countable (mirabolicNormOneSubgroup n K) :=
  Set.countable_coe_iff.mpr
    (Set.countable_range ((rationalNormOneGL n K).comp (mirabolicSubgroup n K).subtype))

private theorem rationalNormOne_injective (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Function.Injective (rationalNormOneGL n K) :=
  fun _ _ h => rationalGL_injective n K (congrArg Subtype.val h)

/-- Coset translate `(Quotient.out c)⁻¹ • exactDomain (rationalNormOneGL (m+1) K).range` inside
`normOneGL (m + 1) K` for a left coset
`c ∈ GL_{m+1}(K) ⧸ mirabolicSubgroup (m + 1) K`. -/
def mirabolicCosetTile (m : ℕ) (K : Type*) [Field K] [NumberField K]
    (c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) :
    Set (normOneGL (m + 1) K) :=
  (fun g : normOneGL (m + 1) K =>
    rationalNormOneGL (m + 1) K (Quotient.out c)⁻¹ * g) '' exactDomain (rationalNormOneGL (m+1) K).range

/-- Countable disjoint union of coset tiles forming an explicit Borel fundamental domain for
`P_{m+1}(K)` in `normOneGL (m + 1) K`. -/
def mirabolicTiledFundDomain (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    Set (normOneGL (m + 1) K) :=
  ⋃ c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K,
    mirabolicCosetTile m K c

instance countable_mirabolicCosetQuotient (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    Countable (Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) :=
  Quotient.countable

theorem measurableSet_mirabolicCosetTile (m : ℕ) (K : Type*) [Field K] [NumberField K]
    (c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) :
    MeasurableSet (mirabolicCosetTile m K c) :=
  (Homeomorph.mulLeft (rationalNormOneGL (m + 1) K (Quotient.out c)⁻¹)).toMeasurableEquiv
    |>.measurableSet_image.mpr (measurableSet_exactDomain (rationalNormOneGL (m + 1) K).range)

theorem measurableSet_mirabolicTiledFundDomain (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (mirabolicTiledFundDomain m K) :=
  MeasurableSet.iUnion (measurableSet_mirabolicCosetTile m K)

theorem pairwise_disjoint_mirabolicCosetTile (m : ℕ) (K : Type*) [Field K] [NumberField K] :
    Pairwise (Function.onFun Disjoint (mirabolicCosetTile m K)) := by
  intro c₁ c₂ hc_ne
  change Disjoint (mirabolicCosetTile m K c₁) (mirabolicCosetTile m K c₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases hx₁ with ⟨g₁, hg₁, rfl⟩
  rcases hx₂ with ⟨g₂, hg₂, hEq⟩
  dsimp only at hEq
  let γ₁ := Quotient.out c₁
  let γ₂ := Quotient.out c₂
  have hEq' : rationalNormOneGL (m + 1) K γ₂⁻¹ * g₂ = rationalNormOneGL (m + 1) K γ₁⁻¹ * g₁ := hEq
  have htrans : rationalNormOneGL (m + 1) K (γ₂ * γ₁⁻¹) * g₁ = g₂ := by
    rw [map_mul, mul_assoc, ← hEq', ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  obtain ⟨u₀, _, huniq⟩ := exactDomain_unique (rationalNormOneGL (m + 1) K).range g₁
  let u_id : (rationalNormOneGL (m + 1) K).range := ⟨1, ⟨1, map_one _⟩⟩
  let u_δ : (rationalNormOneGL (m + 1) K).range :=
    ⟨rationalNormOneGL (m + 1) K (γ₂ * γ₁⁻¹), ⟨γ₂ * γ₁⁻¹, rfl⟩⟩
  have hid_mem : (u_id : normOneGL (m + 1) K) * g₁ ∈ exactDomain (rationalNormOneGL (m+1) K).range := by
    change 1 * g₁ ∈ exactDomain (rationalNormOneGL (m+1) K).range
    rwa [one_mul]
  have hδ_mem : (u_δ : normOneGL (m + 1) K) * g₁ ∈ exactDomain (rationalNormOneGL (m+1) K).range := by
    change rationalNormOneGL (m + 1) K (γ₂ * γ₁⁻¹) * g₁ ∈ exactDomain (rationalNormOneGL (m+1) K).range
    rwa [htrans]
  have hu_eq : u_δ = u_id := (huniq u_δ hδ_mem).trans (huniq u_id hid_mem).symm
  have hγ_prod : γ₂ * γ₁⁻¹ = 1 := by
    apply rationalNormOne_injective (m + 1) K
    have hv_eq : (u_δ : normOneGL (m + 1) K) = (u_id : normOneGL (m + 1) K) :=
      congrArg Subtype.val hu_eq
    simpa only [u_δ, u_id, map_one] using hv_eq
  have hγ_eq : γ₁ = γ₂ := (mul_inv_eq_one.mp hγ_prod).symm
  apply hc_ne
  calc c₁ = ⟦γ₁⟧ := (Quotient.out_eq c₁).symm
    _ = ⟦γ₂⟧ := by rw [hγ_eq]
    _ = c₂ := Quotient.out_eq c₂

theorem isFundamentalDomain_mirabolicTiledFundDomain
    (m : ℕ) (K : Type*) [Field K] [NumberField K] (μ : Measure (normOneGL (m+1) K)) :
    IsFundamentalDomain (mirabolicNormOneSubgroup (m + 1) K)
      (mirabolicTiledFundDomain m K) μ := by
  refine IsFundamentalDomain.mk' (measurableSet_mirabolicTiledFundDomain m K).nullMeasurableSet
    fun x => ?_
  obtain ⟨u₀, hu₀, huniq⟩ := exactDomain_unique (rationalNormOneGL (m + 1) K).range x
  obtain ⟨γ₀, hγ₀⟩ := u₀.2
  let c₀ : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K := ⟦γ₀⟧
  let δ₀ : Matrix.GeneralLinearGroup (Fin (m + 1)) K := Quotient.out c₀
  have hrel₀ : δ₀⁻¹ * γ₀ ∈ mirabolicSubgroup (m + 1) K := by
    have hq : (⟦δ₀⟧ :
        Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) = ⟦γ₀⟧ :=
      Quotient.out_eq c₀
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
  let p₀ : mirabolicSubgroup (m + 1) K := ⟨δ₀⁻¹ * γ₀, hrel₀⟩
  let v₀ : mirabolicNormOneSubgroup (m + 1) K :=
    ⟨rationalNormOneGL (m + 1) K p₀.1, ⟨p₀, rfl⟩⟩
  refine ⟨v₀, ?_, ?_⟩
  · change (v₀ : normOneGL (m + 1) K) * x ∈ mirabolicTiledFundDomain m K
    refine Set.mem_iUnion.mpr ⟨c₀, (u₀ : normOneGL (m + 1) K) * x, hu₀, ?_⟩
    change rationalNormOneGL (m + 1) K δ₀⁻¹ * ((u₀ : normOneGL (m + 1) K) * x) =
      rationalNormOneGL (m + 1) K (δ₀⁻¹ * γ₀) * x
    rw [← hγ₀, ← mul_assoc, ← map_mul]
  · intro v hv
    have hv' : (v : normOneGL (m + 1) K) * x ∈ mirabolicTiledFundDomain m K := hv
    obtain ⟨p, hp⟩ := v.2
    obtain ⟨c, g, hg_mem, hg_eq⟩ := Set.mem_iUnion.mp hv'
    let δ := Quotient.out c
    have hg_prod : rationalNormOneGL (m + 1) K (δ * p.1) * x = g := by
      have h1 : rationalNormOneGL (m + 1) K δ *
          (rationalNormOneGL (m + 1) K δ⁻¹ * g) =
          rationalNormOneGL (m + 1) K δ * ((v : normOneGL (m + 1) K) * x) :=
        congrArg (fun y => rationalNormOneGL (m + 1) K δ * y) hg_eq
      have hv_val : (v : normOneGL (m + 1) K) = rationalNormOneGL (m + 1) K p.1 := by
        rw [← hp]; rfl
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul,
        hv_val, ← mul_assoc, ← map_mul] at h1
      exact h1.symm
    let u_cand : (rationalNormOneGL (m + 1) K).range :=
      ⟨rationalNormOneGL (m + 1) K (δ * p.1), ⟨δ * p.1, rfl⟩⟩
    have hcand_mem : (u_cand : normOneGL (m + 1) K) * x ∈ exactDomain (rationalNormOneGL (m+1) K).range := by
      change rationalNormOneGL (m + 1) K (δ * p.1) * x ∈ exactDomain (rationalNormOneGL (m+1) K).range
      rwa [hg_prod]
    have hu_eq : u_cand = u₀ := huniq u_cand hcand_mem
    have hγ_eq : δ * p.1 = γ₀ := by
      apply rationalNormOne_injective (m + 1) K
      have hv_eq : (u_cand : normOneGL (m + 1) K) = (u₀ : normOneGL (m + 1) K) :=
        congrArg Subtype.val hu_eq
      rwa [← hγ₀] at hv_eq
    have hc_eq : c = c₀ := by
      have hq : (⟦δ⟧ :
          Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K) = ⟦γ₀⟧ := by
        rw [← hγ_eq]
        apply Quotient.sound
        refine QuotientGroup.leftRel_apply.mpr ?_
        have hsimp : δ⁻¹ * (δ * p.1) = p.1 := by group
        rw [hsimp]
        exact p.2
      exact (Quotient.out_eq c).symm.trans hq
    have hδ_eq : δ = δ₀ := congrArg Quotient.out hc_eq
    have hp_eq : p.1 = δ₀⁻¹ * γ₀ := by
      rw [← hγ_eq, ← hδ_eq]
      group
    apply Subtype.ext
    change (v : normOneGL (m + 1) K) = rationalNormOneGL (m + 1) K (δ₀⁻¹ * γ₀)
    have hv_val : (v : normOneGL (m + 1) K) = rationalNormOneGL (m + 1) K p.1 := by
      rw [← hp]; rfl
    rw [hv_val, hp_eq]

/-- Unfolded inner Mirabolic pairing over `P_{m+1}(K) \ G¹` at scale `t ∈ 𝔸_K^×`:
`∫_{exactDomain (mirabolicNormOneSubgroup (m+1) K)} φ₁(g) conj(φ₂(g)) Φ(t · e_{last} g) dμ(g)`. -/
def mirabolicUnfoldedInner {m : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin (m + 1) → Adele K) → ℂ)
    {μ : Measure (normOneGL (m+1) K)} [μ.IsHaarMeasure]
    (φ₁ φ₂ : GlobalRapidInput μ) (t : Idele K) : ℂ :=
  ∫ g in exactDomain (mirabolicNormOneSubgroup (m+1) K),
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))
    ∂μ

/-- Uniform `(g, t)`-bound on the absolute `GL_{m+1}(K) ⧸ P_{m+1}(K)` coset series of `Φ`:
there exist `C ≥ 0` and `N : ℕ` such that for all `g ∈ G¹` and `t ∈ 𝔸_K^×`:
- if `1 ≤ |t|_{𝔸_K}` and `M : ℕ` (with `C_M, N_M`), the absolute coset sum is bounded by
  `C_M * (adelicGLHeight g)^{N_M} * |t|^{-M}`;
- if `|t|_{𝔸_K} ≤ 1`, the absolute coset sum is bounded by
  `C * (adelicGLHeight g)^N * |t|^{-(m + 1)}`. -/
theorem tsum_norm_mirabolicCoset_eq_sub
    {m : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin (m + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (m + 1)) K)
    (g : AdelicGL (m + 1) K) (t : Idele K) :
    Summable (fun c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K =>
      ‖Φ (rowScaleRight t
        (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
        (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖) ∧
    (∑' c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K,
      ‖Φ (rowScaleRight t
        (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
        (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖) =
      ∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K ξ.1))‖ := by
  have hfull : Summable (fun ξ : Fin (m + 1) → K =>
      ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K ξ))‖) :=
    (vector_poisson (schwartzBruhat_rowScaleRight t g hΦ)).1
  have hsub : Summable (fun ξ : {x : Fin (m + 1) → K // x ≠ 0} =>
      ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K ξ.1))‖) :=
    hfull.comp_injective Subtype.val_injective
  have hterm_eq : ∀ c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K,
      ‖Φ (rowScaleRight t
        (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
        (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖ =
      ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K (mirabolicCosetEquiv m K c).1))‖ := by
    intro c
    have hrow := mirabolicCosetEquiv_out m K c
    rw [hrow, ← rowScaleRight_rationalGL_mul]
  have hcoset_sum : Summable
      (fun c : Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K =>
        ‖Φ (rowScaleRight t
          (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g)
          (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖) := by
    simp_rw [hterm_eq]
    exact (mirabolicCosetEquiv m K).summable_iff.mpr hsub
  refine ⟨hcoset_sum, ?_⟩
  simp_rw [hterm_eq]
  exact (mirabolicCosetEquiv m K).tsum_eq
    (fun ξ : {x : Fin (m + 1) → K // x ≠ 0} =>
      ‖Φ (rowScaleRight t g (diagVec (Fin (m + 1)) K ξ.1))‖)

/-- Exact fixed-scale Poincaré–Mirabolic unfolding identity on `G¹`:
for every `t ∈ 𝔸_K^×`, integrating `(φ₁ * conj φ₂) * Φ(t · e_{last} g)` over
`P_{m+1}(K) \ G¹` equals integrating `(φ₁ * conj φ₂) * mirabolicTheta Φ g t` over
`GL_{m+1}(K) \ G¹`. -/
theorem mirabolicUnfoldedInner_eq_integral_mirabolicTheta
    {m : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin (m + 1) → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin (m + 1)) K)
    {μ : Measure (normOneGL (m+1) K)} [μ.IsHaarMeasure]
    (φ₁ φ₂ : GlobalRapidInput μ) (t : Idele K) :
    mirabolicUnfoldedInner Φ φ₁ φ₂ t =
      ∫ g in exactDomain (rationalNormOneGL (m+1) K).range,
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) * mirabolicTheta Φ g.val t
        ∂μ := by
  let D_G := exactDomain (rationalNormOneGL (m+1) K).range
  let D_P := exactDomain (mirabolicNormOneSubgroup (m+1) K)
  let k_t : normOneGL (m + 1) K → ℂ := fun g =>
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))
  have hΦ_cont : Continuous Φ := (schwartzBruhat_summation hΦ).1
  have hk_cont : Continuous k_t := by
    refine (φ₁.continuous_on_norm_one.mul (Complex.continuous_conj.comp φ₂.continuous_on_norm_one)).mul ?_
    refine hΦ_cont.comp (continuous_pi fun j => ?_)
    have hvec : Continuous (fun g : normOneGL (m + 1) K =>
        (diagVec (Fin (m + 1)) K (bottomBasisRow m K) ᵥ* g.val.val) j) := by
      change Continuous (fun g : normOneGL (m + 1) K =>
        ∑ i : Fin (m + 1),
          diagVec (Fin (m + 1)) K (bottomBasisRow m K) i * g.val.val i j)
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      have hrow : Continuous (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) (Adele K) => M i) :=
        continuous_apply i
      exact continuous_const.mul
        ((continuous_apply j).comp (hrow.comp (Units.continuous_val.comp continuous_subtype_val)))
    exact continuous_const.mul hvec
  have hk_inv : ∀ (v : mirabolicNormOneSubgroup (m + 1) K) (g : normOneGL (m + 1) K),
      k_t (v • g) = k_t g := by
    intro v g
    obtain ⟨p, hp⟩ := v.2
    have hvg : (v • g).val = rationalGL (m + 1) K p.1 * g.val := by
      change ((v : normOneGL (m + 1) K) * g).val = rationalGL (m + 1) K p.1 * g.val
      rw [Subgroup.coe_mul, ← hp]
      rfl
    have hrow_fix : bottomBasisRow m K ᵥ* p.1.val = bottomBasisRow m K :=
      (mem_mirabolicSubgroup_iff_vecMul_bottomBasisRow p.1).mp p.2
    dsimp only [k_t]
    rw [hvg, φ₁.automorphic_left, φ₂.automorphic_left,
      rowScaleRight_rationalGL_mul, hrow_fix]
  have hfull_raw : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ h : AdelicGL (m + 1) K,
        (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
          ‖Φ (rowScaleRight t h (diagVec (Fin (m + 1)) K ξ.1))‖) ≤
          C * (adelicGLHeight h) ^ N := by
    by_cases ht_ge : 1 ≤ Idele.moduleCharacter t
    · obtain ⟨C₀, hC₀_nn, hbd₀⟩ :=
        tsum_norm_rowScaleRight_ge_one_le (n := m + 1) (K := K) hΦ 0
      refine ⟨C₀, (m + 1) * (0 + 3), hC₀_nn, fun h => ?_⟩
      simpa only [pow_zero, inv_one, mul_one] using (hbd₀ h t ht_ge).2
    · have ht_le : Idele.moduleCharacter t ≤ 1 := (not_le.mp ht_ge).le
      obtain ⟨C₀, hC₀_nn, hbd₀⟩ :=
        tsum_norm_rowScaleRight_le_one_le (n := m + 1) (K := K) hΦ
      have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
      refine ⟨C₀ * ((Idele.moduleCharacter t) ^ (m + 1))⁻¹, 3 * (m + 1),
        mul_nonneg hC₀_nn (inv_nonneg.mpr (pow_nonneg ht_pos.le _)), fun h => ?_⟩
      calc (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
              ‖Φ (rowScaleRight t h (diagVec (Fin (m + 1)) K ξ.1))‖)
          ≤ C₀ * (adelicGLHeight h) ^ (3 * (m + 1)) *
              ((Idele.moduleCharacter t) ^ (m + 1))⁻¹ := (hbd₀ h t ht_le).2
        _ = (C₀ * ((Idele.moduleCharacter t) ^ (m + 1))⁻¹) *
              (adelicGLHeight h) ^ (3 * (m + 1)) := by ring
  obtain ⟨C_t, N_t, hC_nn, htsum_raw⟩ := hfull_raw
  have htsum_bd : ∀ g : normOneGL (m + 1) K,
      (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
        ‖Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K ξ.1))‖) ≤
        C_t * (quotientGLHeight g.val) ^ N_t := by
    intro g
    refine le_const_mul_quotientGLHeight_pow_of_rationalGL_le hC_nn g.val fun γ => ?_
    let eγ : {x : Fin (m + 1) → K // x ≠ 0} ≃ {x : Fin (m + 1) → K // x ≠ 0} :=
      { toFun := fun ξ => ⟨ξ.1 ᵥ* γ.val, fun h0 => ξ.2 (by
            have h1 := congrArg (fun v => v ᵥ* (γ⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) K).val) h0
            simpa [Matrix.vecMul_vecMul] using h1)⟩
        invFun := fun ξ => ⟨ξ.1 ᵥ* (γ⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) K).val, fun h0 => ξ.2 (by
            have h1 := congrArg (fun v => v ᵥ* γ.val) h0
            simpa [Matrix.vecMul_vecMul] using h1)⟩
        left_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul])
        right_inv := fun ξ => Subtype.ext (by simp [Matrix.vecMul_vecMul]) }
    have hinv_sum :
        (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
          ‖Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K ξ.1))‖) =
        (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
          ‖Φ (rowScaleRight t (rationalGL (m + 1) K γ * g.val)
            (diagVec (Fin (m + 1)) K ξ.1))‖) := by
      rw [← eγ.tsum_eq]
      refine tsum_congr fun ξ => ?_
      rw [rowScaleRight_rationalGL_mul]
      rfl
    rw [hinv_sum]
    exact htsum_raw (rationalGL (m + 1) K γ * g.val)
  let Q := Matrix.GeneralLinearGroup (Fin (m + 1)) K ⧸ mirabolicSubgroup (m + 1) K
  let F_c : Q → normOneGL (m + 1) K → ℂ := fun c g =>
    k_t (rationalNormOneGL (m + 1) K (Quotient.out c)⁻¹ * g)
  have hF_eq : ∀ (c : Q) (g : normOneGL (m + 1) K),
      F_c c g =
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          Φ (rowScaleRight t (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g.val)
            (diagVec (Fin (m + 1)) K (bottomBasisRow m K))) := by
    intro c g
    dsimp only [F_c, k_t]
    rw [Subgroup.coe_mul, rationalNormOneGL_apply_coe,
      φ₁.automorphic_left, φ₂.automorphic_left]
  have hsum_F_le : ∀ g : normOneGL (m + 1) K,
      Summable (fun c : Q => ‖F_c c g‖) ∧
        (∑' c : Q, ‖F_c c g‖) ≤
          C_t * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N_t) := by
    intro g
    obtain ⟨hcs, hceq⟩ := tsum_norm_mirabolicCoset_eq_sub hΦ g.val t
    have hnorm_c : ∀ c : Q,
        ‖F_c c g‖ =
          (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
            ‖Φ (rowScaleRight t (rationalGL (m + 1) K (Quotient.out c)⁻¹ * g.val)
              (diagVec (Fin (m + 1)) K (bottomBasisRow m K)))‖ := by
      intro c
      rw [hF_eq, norm_mul, norm_mul, RCLike.norm_conj]
    simp_rw [hnorm_c]
    refine ⟨hcs.mul_left _, ?_⟩
    rw [tsum_mul_left, hceq]
    calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
            (∑' ξ : {x : Fin (m + 1) → K // x ≠ 0},
              ‖Φ (rowScaleRight t g.val (diagVec (Fin (m + 1)) K ξ.1))‖)
        ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) * (C_t * (quotientGLHeight g.val) ^ N_t) :=
          mul_le_mul_of_nonneg_left (htsum_bd g)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C_t * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N_t) := by
          ring
  have htile_mp : ∀ c : Q,
      MeasurePreserving
        (fun g : normOneGL (m + 1) K =>
          rationalNormOneGL (m + 1) K (Quotient.out c)⁻¹ * g) μ μ :=
    fun c =>
      ⟨(measurable_const_mul _), map_mul_left_eq_self μ _⟩
  have hk_int_tiled : IntegrableOn k_t (mirabolicTiledFundDomain m K) μ := by
    refine ⟨hk_cont.aestronglyMeasurable, ?_⟩
    change (∫⁻ x in mirabolicTiledFundDomain m K, ‖k_t x‖ₑ ∂μ) < ⊤
    unfold mirabolicTiledFundDomain
    rw [lintegral_iUnion (measurableSet_mirabolicCosetTile m K)
      (pairwise_disjoint_mirabolicCosetTile m K)]
    have hpiece_lint : ∀ c : Q,
        (∫⁻ x in mirabolicCosetTile m K c, ‖k_t x‖ₑ ∂μ) =
          ∫⁻ g in D_G, ‖F_c c g‖ₑ ∂μ := by
      intro c
      let L_c := Homeomorph.mulLeft (rationalNormOneGL (m + 1) K (Quotient.out c)⁻¹)
      have htile_meas : MeasurableSet (mirabolicCosetTile m K c) :=
        measurableSet_mirabolicCosetTile m K c
      have hDG_meas : MeasurableSet D_G := measurableSet_exactDomain (rationalNormOneGL (m + 1) K).range
      have hmem_iff : ∀ g : normOneGL (m + 1) K,
          L_c g ∈ mirabolicCosetTile m K c ↔ g ∈ D_G := by
        intro g
        unfold mirabolicCosetTile
        change L_c g ∈ L_c '' D_G ↔ g ∈ D_G
        exact ⟨fun ⟨y, hy, hEq⟩ => L_c.injective hEq ▸ hy, fun hg => ⟨g, hg, rfl⟩⟩
      calc (∫⁻ x in mirabolicCosetTile m K c, ‖k_t x‖ₑ ∂μ)
          = ∫⁻ x, (mirabolicCosetTile m K c).indicator (fun y => ‖k_t y‖ₑ) x ∂μ :=
            (lintegral_indicator htile_meas _).symm
        _ = ∫⁻ x, (mirabolicCosetTile m K c).indicator (fun y => ‖k_t y‖ₑ) x ∂(μ.map L_c) := by
            have hmap_L : μ.map L_c = μ :=
              map_mul_left_eq_self μ (rationalNormOneGL (m + 1) K (Quotient.out c)⁻¹)
            rw [hmap_L]
        _ = ∫⁻ g, (mirabolicCosetTile m K c).indicator (fun y => ‖k_t y‖ₑ) (L_c g) ∂μ :=
            lintegral_map ((hk_cont.enorm.measurable).indicator htile_meas)
              L_c.continuous.measurable
        _ = ∫⁻ g, D_G.indicator (fun g => ‖F_c c g‖ₑ) g ∂μ := by
            refine lintegral_congr fun g => ?_
            by_cases hg : g ∈ D_G
            · rw [Set.indicator_of_mem ((hmem_iff g).mpr hg), Set.indicator_of_mem hg]
              rfl
            · have hnot : L_c g ∉ mirabolicCosetTile m K c := fun h => hg ((hmem_iff g).mp h)
              rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hg]
        _ = ∫⁻ g in D_G, ‖F_c c g‖ₑ ∂μ := lintegral_indicator hDG_meas _
    simp_rw [hpiece_lint]
    have hFc_aemeas : ∀ c : Q, AEMeasurable (fun g => ‖F_c c g‖ₑ) (μ.restrict D_G) :=
      fun c => ((hk_cont.comp (continuous_const.mul continuous_id)).enorm.measurable).aemeasurable
    rw [← lintegral_tsum hFc_aemeas]
    have hdom_int : IntegrableOn
        (fun g : normOneGL (m + 1) K =>
          C_t * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N_t)) D_G μ :=
      (φ₁.integrableOn_pair_norm_height_pow φ₂ N_t).const_mul C_t
    refine lt_of_le_of_lt (lintegral_mono fun g => ?_) hdom_int.2
    have hnn_dom : 0 ≤ C_t *
        (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N_t) :=
      mul_nonneg hC_nn
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (pow_nonneg (quotientGLHeight_pos g.val).le N_t))
    have htsum_enn :
        (∑' c : Q, ‖F_c c g‖ₑ) = ENNReal.ofReal (∑' c : Q, ‖F_c c g‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsum_F_le g).1]
      exact tsum_congr fun c => (ofReal_norm (F_c c g)).symm
    rw [htsum_enn, ← ofReal_norm, Real.norm_of_nonneg hnn_dom]
    exact ENNReal.ofReal_le_ofReal (hsum_F_le g).2
  unfold mirabolicUnfoldedInner
  change (∫ g in D_P, k_t g ∂μ) = _
  rw [IsFundamentalDomain.setIntegral_eq
    (isFundamentalDomain_exactDomain (mirabolicNormOneSubgroup (m+1) K) μ)
    (isFundamentalDomain_mirabolicTiledFundDomain m K μ) hk_inv]
  unfold mirabolicTiledFundDomain
  rw [MeasureTheory.integral_iUnion (measurableSet_mirabolicCosetTile m K)
    (pairwise_disjoint_mirabolicCosetTile m K) hk_int_tiled]
  have hpiece_int : ∀ c : Q,
      (∫ x in mirabolicCosetTile m K c, k_t x ∂μ) = ∫ g in D_G, F_c c g ∂μ := by
    intro c
    let L_c := Homeomorph.mulLeft (rationalNormOneGL (m + 1) K (Quotient.out c)⁻¹)
    exact (htile_mp c).setIntegral_image_emb L_c.measurableEmbedding k_t D_G
  simp_rw [hpiece_int]
  have hhasSum := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := μ.restrict D_G)
    (F := F_c)
    (f := fun g => (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) * mirabolicTheta Φ g.val t)
    (bound := fun c g => ‖F_c c g‖)
    (fun c => (hk_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (fun _ => .of_forall fun _ => le_rfl)
    (.of_forall fun g => (hsum_F_le g).1)
    (by
      have hdom_int : Integrable
          (fun g : normOneGL (m + 1) K =>
            C_t * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N_t))
          (μ.restrict D_G) :=
        (φ₁.integrableOn_pair_norm_height_pow φ₂ N_t).const_mul C_t
      have htsum_meas : Measurable (fun g : normOneGL (m + 1) K => ∑' c : Q, ‖F_c c g‖) :=
        Measurable.tsum fun c =>
          (hk_cont.comp (continuous_const.mul continuous_id)).norm.measurable
      refine hdom_int.mono' htsum_meas.aestronglyMeasurable (.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
      exact (hsum_F_le g).2)
    (.of_forall fun g => by
      have hsumm_c : Summable (fun c : Q => F_c c g) := (hsum_F_le g).1.of_norm
      have htsum_val : (∑' c : Q, F_c c g) =
          (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) * mirabolicTheta Φ g.val t := by
        simp_rw [hF_eq]
        rw [tsum_mul_left, mirabolicTheta_eq_tsum_mirabolicCoset]
      rw [← htsum_val]
      exact hsumm_c.hasSum)
  exact hhasSum.tsum_eq


end TruthMines.Core.NumberTheory.Automorphic.Global
