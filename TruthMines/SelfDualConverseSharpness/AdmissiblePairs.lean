module

public import TruthMines.SelfDualConverseSharpness.TateGamma
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Tame Admissible Pairs, Self-Duality, Parity, and Double-Coset Twisted Gamma Factors

Building on `LocalField.lean` and `TateGamma.lean`, this module develops:
1. Discrete valuation step characterization `mem_idealPow_succ_iff_lt` and isometric field-isomorphism
   transport of uniformizer norms (`unifNorm_eq_of_algEquiv`), valuations (`ordInt_map_algEquiv`),
   fractional ideals (`mem_idealPow_map_algEquiv`), `SmoothChar.mapEquiv`, and positive-depth
   representing elements (`RepresentsAtIntDepth.mapEquiv`).
2. Norm pullback `SmoothChar.normPullback` (`χ_K = χ ∘ N_{K/E}`), preservation of positive-depth
   representing elements under tamely ramified base change (`RepresentsAtIntDepth.normPullback`),
   unconditional existence of representing elements for arbitrary positive-depth smooth characters
   via local Fourier inversion (`SmoothChar.exists_depth_zero_or_representsAtIntDepth`), and
   compositum product representation theorems (`[AS26, Lemma 2.3(ii)]`).
3. Howe's tame `AdmissiblePair F d` (`[How77]`, `[AS26, Definition 2.1]`), `IsConjugatePair`,
   `SelfDualParity` (`orthogonal` / `symplectic`), and Moy's self-duality and parity criterion
   `AdmissiblePair.IsSelfDualOfParity` (`[Moy84, Theorem 1]`, `[AS26, Proposition 2.11]`).
4. Canonical tame Langlands constants `tameLanglandsLambda` (`[BF83, §10.1]`, `[BH06, §30.4]`),
   the finite Galois double-coset space `DoubleCosetQuot F E L` (`G_L \ G_F / G_E`), and the
   Mackey–Langlands tensor-product `twistedGammaFactor` (`[ALST18, Lemmas 2.4–2.5]`,
   `[AS26, Lemma 2.6]`).
5. Double-coset norm-product and twisted `γ`-factor ratio theorems
   (`twistedGammaFactor_ratio_of_triv_proP` and `twistedGammaFactor_ratio_of_pos_depth`)
   generalizing `[AS26, Proposition 2.7]` to non-totally-ramified extensions `E / F` and `L / F`
   with `p ≠ 2`, `e(E | F) < p`, and `e(L | F) < p`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SelfDualConverseSharpness

open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Classical Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### 1. Discrete valuation step and isometric field-isomorphism transport -/

section AlgEquivTransport

theorem mem_idealPow_succ_iff_lt (M : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] M] (k : ℤ) (z : M) :
    z ∈ idealPow M (k + 1) ↔ ‖z‖ < unifNorm M ^ k := by
  constructor
  · intro hz
    rw [mem_idealPow_iff] at hz
    have hlt : unifNorm M ^ (k + 1) < unifNorm M ^ k := by
      have h1 : ¬ (unifNorm M ^ k ≤ unifNorm M ^ (k + 1)) := by
        rw [zpow_unifNorm_anti_iff M]
        omega
      exact lt_of_not_ge h1
    exact lt_of_le_of_lt hz hlt
  · intro hlt
    by_cases hz : z = 0
    · subst hz; exact (idealPow M (k + 1)).zero_mem
    · rw [mem_idealPow_iff_ordInt M hz]
      have hnorm : ‖z‖ = unifNorm M ^ ordInt M (Units.mk0 z hz) :=
        norm_eq_unifNorm_zpow M (Units.mk0 z hz)
      rw [hnorm] at hlt
      have hnot : ¬ (ordInt M (Units.mk0 z hz) ≤ k) := by
        intro hle
        exact not_le_of_gt hlt ((zpow_unifNorm_anti_iff M).mpr hle)
      omega

theorem norm_add_eq_max_of_ne_ultrametric {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : K} (hne : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply le_antisymm
    · exact (IsUltrametricDist.norm_add_le_max x y).trans_eq (by rw [max_eq_right hlt.le]) |>
        fun h => h.trans_eq (max_eq_right hlt.le).symm
    · rw [max_eq_right hlt.le]
      have hy : y = (x + y) + (-x) := by abel
      have hle := IsUltrametricDist.norm_add_le_max (x + y) (-x)
      rw [← hy, norm_neg] at hle
      rcases le_max_iff.mp hle with h1 | h2
      · exact h1
      · linarith
  · rw [add_comm, max_comm]
    apply le_antisymm
    · exact (IsUltrametricDist.norm_add_le_max y x).trans_eq (by rw [max_eq_right hgt.le]) |>
        fun h => h.trans_eq (max_eq_right hgt.le).symm
    · rw [max_eq_right hgt.le]
      have hx : x = (y + x) + (-y) := by abel
      have hle := IsUltrametricDist.norm_add_le_max (y + x) (-y)
      rw [← hx, norm_neg] at hle
      rcases le_max_iff.mp hle with h1 | h2
      · exact h1
      · linarith

theorem norm_algEquiv_apply {M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    (σ : M₁ ≃ₐ[ℚ_[p]] M₂) (x : M₁) :
    ‖σ x‖ = ‖x‖ :=
  norm_algHom_of_isAlgebraic σ.toAlgHom (Algebra.IsAlgebraic.isAlgebraic x)

theorem unifNorm_eq_of_algEquiv {M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] M₁] [FiniteDimensional ℚ_[p] M₂]
    (σ : M₁ ≃ₐ[ℚ_[p]] M₂) :
    unifNorm M₁ = unifNorm M₂ := by
  have hle : ∀ {A B : IntermediateField ℚ_[p] (Qpbar p)}
      [FiniteDimensional ℚ_[p] A] [FiniteDimensional ℚ_[p] B]
      (τ : A ≃ₐ[ℚ_[p]] B), unifNorm A ≤ unifNorm B := by
    intro A B _ _ τ
    let uB : Bˣ := Units.map τ.toRingHom.toMonoidHom (unifUnit A)
    have hnorm : ‖(uB : B)‖ = unifNorm A := by
      change ‖τ (unifUnit A : A)‖ = unifNorm A
      rw [norm_algEquiv_apply, norm_val_unifUnit]
    have hpos : 0 < ordInt B uB := by
      rw [ordInt_pos_iff B, hnorm]
      exact unifNorm_lt_one A
    have h1 : 1 ≤ ordInt B uB := by omega
    have hz : unifNorm B ^ ordInt B uB ≤ unifNorm B ^ (1 : ℤ) :=
      (zpow_unifNorm_anti_iff B).mpr h1
    rw [← norm_eq_unifNorm_zpow B uB, hnorm, zpow_one] at hz
    exact hz
  exact le_antisymm (hle σ) (hle σ.symm)

theorem ordInt_map_algEquiv {M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] M₁] [FiniteDimensional ℚ_[p] M₂]
    (σ : M₁ ≃ₐ[ℚ_[p]] M₂) (u : M₁ˣ) :
    ordInt M₂ (Units.map σ.toRingHom.toMonoidHom u) = ordInt M₁ u := by
  apply zpow_unifNorm_inj M₂
  rw [← norm_eq_unifNorm_zpow M₂, ← unifNorm_eq_of_algEquiv σ, ← norm_eq_unifNorm_zpow M₁]
  exact norm_algEquiv_apply σ (u : M₁)

theorem mem_idealPow_map_algEquiv {M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] M₁] [FiniteDimensional ℚ_[p] M₂]
    (σ : M₁ ≃ₐ[ℚ_[p]] M₂) (k : ℤ) (x : M₁) :
    σ x ∈ idealPow M₂ k ↔ x ∈ idealPow M₁ k := by
  rw [mem_idealPow_iff, mem_idealPow_iff, norm_algEquiv_apply, unifNorm_eq_of_algEquiv σ]

/-- Pushforward `(^σ θ)` of a smooth character `θ : SmoothChar M₁` along `σ : M₁ ≃ₐ[ℚ_[p]] M₂`,
defined by `(^σ θ)(u) = θ(σ⁻¹(u))`. -/
def SmoothChar.mapEquiv {M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] M₁] [FiniteDimensional ℚ_[p] M₂]
    (σ : M₁ ≃ₐ[ℚ_[p]] M₂) (θ : SmoothChar M₁) : SmoothChar M₂ where
  toHom := θ.toHom.comp (Units.map σ.symm.toRingHom.toMonoidHom)
  smooth' := by
    obtain ⟨m, hm, h⟩ := θ.smooth'
    refine ⟨m, hm, fun u hu => ?_⟩
    apply h (Units.map σ.symm.toRingHom.toMonoidHom u)
    have hval : ((Units.map σ.symm.toRingHom.toMonoidHom u : M₁ˣ) : M₁) - 1 =
        σ.symm ((u : M₂) - 1) := by
      rw [map_sub, map_one]; rfl
    rw [hval]
    exact (mem_idealPow_map_algEquiv σ.symm (m : ℤ) ((u : M₂) - 1)).mpr hu

@[simp]
theorem SmoothChar.mapEquiv_toHom_apply {M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] M₁] [FiniteDimensional ℚ_[p] M₂]
    (σ : M₁ ≃ₐ[ℚ_[p]] M₂) (θ : SmoothChar M₁) (u : M₂ˣ) :
    (θ.mapEquiv σ).toHom u = θ.toHom (Units.map σ.symm.toRingHom.toMonoidHom u) := rfl

@[simp]
theorem SmoothChar.mapEquiv_apply_map {M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] M₁] [FiniteDimensional ℚ_[p] M₂]
    (σ : M₁ ≃ₐ[ℚ_[p]] M₂) (θ : SmoothChar M₁) (u : M₁ˣ) :
    (θ.mapEquiv σ).toHom (Units.map σ.toRingHom.toMonoidHom u) = θ.toHom u := by
  rw [SmoothChar.mapEquiv_toHom_apply]
  congr 1
  apply Units.ext
  exact σ.symm_apply_apply (u : M₁)

theorem RepresentsAtIntDepth.mapEquiv {M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] M₁] [FiniteDimensional ℚ_[p] M₂]
    (σ : M₁ ≃ₐ[ℚ_[p]] M₂) {ψ₁ : AddChar M₁ ℂ} {ψ₂ : AddChar M₂ ℂ}
    (hψ_eq : ∀ x : M₁, ψ₂ (σ x) = ψ₁ x)
    {θ : SmoothChar M₁} {n : ℕ} {c : M₁ˣ}
    (hrep : RepresentsAtIntDepth M₁ ψ₁ θ n c) :
    RepresentsAtIntDepth M₂ ψ₂ (θ.mapEquiv σ) n (Units.map σ.toRingHom.toMonoidHom c) := by
  obtain ⟨hn1, htriv, ⟨u₀, hu₀_mem, hu₀_ne⟩, hord, hchar⟩ := hrep
  refine ⟨hn1, ?_, ?_, ?_, ?_⟩
  · intro u hu
    apply htriv (Units.map σ.symm.toRingHom.toMonoidHom u)
    have hval : ((Units.map σ.symm.toRingHom.toMonoidHom u : M₁ˣ) : M₁) - 1 =
        σ.symm ((u : M₂) - 1) := by rw [map_sub, map_one]; rfl
    rw [hval]
    exact (mem_idealPow_map_algEquiv σ.symm _ _).mpr hu
  · refine ⟨Units.map σ.toRingHom.toMonoidHom u₀, ?_, ?_⟩
    · have hval : ((Units.map σ.toRingHom.toMonoidHom u₀ : M₂ˣ) : M₂) - 1 =
          σ ((u₀ : M₁) - 1) := by rw [map_sub, map_one]; rfl
      rw [hval]
      exact (mem_idealPow_map_algEquiv σ _ _).mpr hu₀_mem
    · rw [SmoothChar.mapEquiv_apply_map]
      exact hu₀_ne
  · rw [ordInt_map_algEquiv σ c, hord]
  · intro u hu
    have hu' : ((Units.map σ.symm.toRingHom.toMonoidHom u : M₁ˣ) : M₁) - 1 ∈
        idealPow M₁ ((n / 2 + 1 : ℕ) : ℤ) := by
      have hval : ((Units.map σ.symm.toRingHom.toMonoidHom u : M₁ˣ) : M₁) - 1 =
          σ.symm ((u : M₂) - 1) := by rw [map_sub, map_one]; rfl
      rw [hval]
      exact (mem_idealPow_map_algEquiv σ.symm _ _).mpr hu
    have hc' := hchar (Units.map σ.symm.toRingHom.toMonoidHom u) hu'
    rw [SmoothChar.mapEquiv_toHom_apply, hc']
    have hval_c : ((Units.map σ.toRingHom.toMonoidHom c : M₂ˣ) : M₂) = σ (c : M₁) := rfl
    have hval_u : ((Units.map σ.symm.toRingHom.toMonoidHom u : M₁ˣ) : M₁) = σ.symm (u : M₂) := rfl
    rw [hval_c, hval_u, ← hψ_eq ((c : M₁) * (σ.symm (u : M₂) - 1))]
    congr 1
    rw [map_mul, map_sub, map_one, σ.apply_symm_apply]

end AlgEquivTransport

/-! ### 2. Norm pullback, Fourier-inversion existence of representatives, and composita -/

section NormAndRepresentatives

/-- Multiplicative norm homomorphism `N_{K/E} : Kˣ →* Eˣ` for `hEK : E ≤ K`. -/
def normUnitsHom {E K : IntermediateField ℚ_[p] (Qpbar p)} (hEK : E ≤ K) : Kˣ →* Eˣ :=
  letI := inclusionAlgebra hEK
  Units.map (Algebra.norm E (S := K))

theorem norm_map_mem_proPUnits {E K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] K]
    (hEK : E ≤ K) {u : Kˣ} (hu : u ∈ proPUnits K) :
    normUnitsHom hEK u ∈ proPUnits E := by
  have h0 := unitFiltrationPlus_zero_eq_proPUnits E
  rw [← unitFiltrationPlus_zero_eq_proPUnits E K] at hu
  rw [← h0]
  exact norm_map_mem_unitFiltrationPlus E hEK le_rfl hu

private theorem unifNorm_zpow_ramIdxRel_mul {E K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] K]
    (hEK : E ≤ K) (k : ℤ) :
    unifNorm K ^ ((ramIdxRel hEK : ℤ) * k) = unifNorm E ^ k := by
  rw [zpow_mul, zpow_natCast, unifNorm_pow_ramIdxRel hEK]

/-- Pullback `θ_K = θ ∘ N_{K/E}` of `θ : SmoothChar E` to `K` (`hEK : E ≤ K`). -/
def SmoothChar.normPullback {E K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] K]
    (hEK : E ≤ K) (θ : SmoothChar E) : SmoothChar K where
  toHom := θ.toHom.comp (normUnitsHom hEK)
  smooth' := by
    obtain ⟨m, hm, h⟩ := θ.smooth'
    refine ⟨ramIdxRel hEK * m, Nat.mul_pos (ramIdxRel_pos hEK) (by omega), fun u hu => ?_⟩
    let _ := inclusionAlgebra hEK
    apply h (normUnitsHom hEK u)
    rw [mem_idealPow_iff] at hu ⊢
    have hpow : unifNorm K ^ ((ramIdxRel hEK * m : ℕ) : ℤ) = unifNorm E ^ (m : ℤ) := by
      rw [Nat.cast_mul, unifNorm_zpow_ramIdxRel_mul hEK]
    rw [hpow] at hu
    have hle1 : unifNorm E ^ (m : ℤ) ≤ 1 := by
      rw [← zpow_zero (unifNorm E), zpow_unifNorm_anti_iff E]
      omega
    have hy : (u : K) = 1 + ((u : K) - 1) := by ring
    have h1 := (norm_algebraNorm_one_add_approx hEK ((u : K) - 1) (hu.trans hle1)).1
    have hval : ((normUnitsHom hEK u : Eˣ) : E) = Algebra.norm E (u : K) := rfl
    rw [hval, hy]
    exact h1.trans hu

@[simp]
theorem SmoothChar.normPullback_toHom_apply {E K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] K]
    (hEK : E ≤ K) (θ : SmoothChar E) (u : Kˣ) :
    (θ.normPullback hEK).toHom u = θ.toHom (normUnitsHom hEK u) := rfl

/-- Tame base-change of positive-depth representing elements (`[AS26, §2.1, p. 8]`):
if `c ∈ Eˣ` represents `θ : SmoothChar E` at integer depth `n ≥ 1` w.r.t. `ψ_E` and `K / E` is
tamely ramified, then `c` (viewed in `Kˣ`) represents `θ ∘ N_{K/E}` at integer depth
`e(K | E) * n` w.r.t. `ψ_K = ψ_E ∘ Tr_{K/E}`. -/
theorem RepresentsAtIntDepth.normPullback {E K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] K]
    (hEK : E ≤ K) (htame : IsTamelyRamified hEK)
    {ψE : AddChar E ℂ} (hψE : IsLevelOneChar E ψE)
    {θ : SmoothChar E} {n : ℕ} {c : Eˣ}
    (hrep : RepresentsAtIntDepth E ψE θ n c) :
    RepresentsAtIntDepth K (traceAddChar hEK ψE) (θ.normPullback hEK)
      (ramIdxRel hEK * n)
      (Units.map (IntermediateField.inclusion hEK).toRingHom.toMonoidHom c) := by
  let _ := inclusionAlgebra hEK
  have hψK : IsLevelOneChar K (traceAddChar hEK ψE) :=
    isLevelOneChar_traceAddChar hEK htame hψE
  obtain ⟨hn1, htriv, _, hord_c, hchar⟩ := hrep
  let e : ℕ := ramIdxRel hEK
  have he_pos : 0 < e := ramIdxRel_pos hEK
  let M : ℕ := e * n
  have hM1 : 1 ≤ M := Nat.mul_pos he_pos (by omega)
  let cK : Kˣ := Units.map (IntermediateField.inclusion hEK).toRingHom.toMonoidHom c
  have hord_cK : ordInt K cK = -(M : ℤ) := by
    apply zpow_unifNorm_inj K
    rw [← norm_eq_unifNorm_zpow K cK]
    have hpow : unifNorm K ^ (-(M : ℤ)) = unifNorm E ^ (-(n : ℤ)) := by
      have h1 : (-(M : ℤ)) = (ramIdxRel hEK : ℤ) * (-(n : ℤ)) := by
        change -(((ramIdxRel hEK * n : ℕ) : ℤ)) = _; rw [Nat.cast_mul]; ring
      rw [h1, unifNorm_zpow_ramIdxRel_mul hEK]
    rw [hpow, ← hord_c, ← norm_eq_unifNorm_zpow E c]
    rfl
  have hchar_K : ∀ u : Kˣ, (u : K) - 1 ∈ idealPow K ((M / 2 + 1 : ℕ) : ℤ) →
      (((θ.normPullback hEK).toHom u : ℂˣ) : ℂ) =
        traceAddChar hEK ψE ((cK : K) * ((u : K) - 1)) := by
    intro u hu
    set y : K := (u : K) - 1
    have hy_u : (u : K) = 1 + y := by ring
    have hy_norm : ‖y‖ ≤ unifNorm K ^ ((M / 2 + 1 : ℕ) : ℤ) := (mem_idealPow_iff K).mp hu
    have hy_le1 : ‖y‖ ≤ 1 := by
      refine hy_norm.trans ?_
      rw [← zpow_zero (unifNorm K), zpow_unifNorm_anti_iff K]
      omega
    have happrox := norm_algebraNorm_one_add_approx hEK y hy_le1
    have hw_val : ((normUnitsHom hEK u : Eˣ) : E) - 1 = Algebra.norm E (1 + y) - 1 := by
      rw [← hy_u]; rfl
    have he_div : e * (n / 2) ≤ M / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
      have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      calc
        e * (n / 2) * 2 = e * (2 * (n / 2)) := by ring
        _ ≤ e * n := Nat.mul_le_mul_left e h2
    have hw_mem : ((normUnitsHom hEK u : Eˣ) : E) - 1 ∈ idealPow E ((n / 2 + 1 : ℕ) : ℤ) := by
      have hcast : ((n / 2 + 1 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) + 1 := Nat.cast_add_one (n / 2)
      rw [hcast, mem_idealPow_succ_iff_lt E, hw_val]
      have hlt_pow : unifNorm K ^ ((M / 2 + 1 : ℕ) : ℤ) <
          unifNorm K ^ ((e * (n / 2) : ℕ) : ℤ) := by
        have hnot : ¬ (unifNorm K ^ ((e * (n / 2) : ℕ) : ℤ) ≤
            unifNorm K ^ ((M / 2 + 1 : ℕ) : ℤ)) := by
          rw [zpow_unifNorm_anti_iff K]
          exact_mod_cast not_le.mpr (Nat.lt_succ_of_le he_div)
        exact lt_of_not_ge hnot
      have heq_pow : unifNorm K ^ ((e * (n / 2) : ℕ) : ℤ) =
          unifNorm E ^ ((n / 2 : ℕ) : ℤ) := by
        have hc : ((e * (n / 2) : ℕ) : ℤ) = (ramIdxRel hEK : ℤ) * ((n / 2 : ℕ) : ℤ) :=
          Nat.cast_mul (ramIdxRel hEK) (n / 2)
        rw [hc, unifNorm_zpow_ramIdxRel_mul hEK]
      exact lt_of_le_of_lt (happrox.1.trans hy_norm) (hlt_pow.trans_eq heq_pow)
    have hrem_mem :
        (Algebra.norm E (1 + y) - 1) - Algebra.trace E K y ∈ idealPow E ((n + 1 : ℕ) : ℤ) := by
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := Nat.cast_add_one n
      rw [hcast, mem_idealPow_succ_iff_lt E]
      have hsub_eq : (Algebra.norm E (1 + y) - 1) - Algebra.trace E K y =
          Algebra.norm E (1 + y) - (1 + Algebra.trace E K y) := by ring
      rw [hsub_eq]
      have hsq : ‖y‖ ^ 2 ≤ unifNorm K ^ ((2 * (M / 2 + 1) : ℕ) : ℤ) := by
        calc
          ‖y‖ ^ 2 ≤ (unifNorm K ^ ((M / 2 + 1 : ℕ) : ℤ)) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg y, zpow_pos (unifNorm_pos K) ((M / 2 + 1 : ℕ) : ℤ)])
              hy_norm
          _ = unifNorm K ^ ((2 * (M / 2 + 1) : ℕ) : ℤ) := by
            rw [← zpow_natCast, ← zpow_mul]
            congr 1; push_cast; ring
      have hlt_pow : unifNorm K ^ ((2 * (M / 2 + 1) : ℕ) : ℤ) <
          unifNorm K ^ (M : ℤ) := by
        have hnot : ¬ (unifNorm K ^ (M : ℤ) ≤
            unifNorm K ^ ((2 * (M / 2 + 1) : ℕ) : ℤ)) := by
          rw [zpow_unifNorm_anti_iff K]; omega
        exact lt_of_not_ge hnot
      have heq_pow : unifNorm K ^ (M : ℤ) = unifNorm E ^ (n : ℤ) := by
        have hM_eq : (M : ℤ) = (ramIdxRel hEK : ℤ) * (n : ℤ) := Nat.cast_mul (ramIdxRel hEK) n
        rw [hM_eq, unifNorm_zpow_ramIdxRel_mul hEK]
      exact lt_of_le_of_lt (happrox.2.trans hsq) (hlt_pow.trans_eq heq_pow)
    rw [SmoothChar.normPullback_toHom_apply, hchar (normUnitsHom hEK u) hw_mem, hw_val]
    have hc_mem : (c : E) ∈ idealPow E (-(n : ℤ)) := by
      rw [mem_idealPow_iff_ordInt E c.ne_zero]
      have hmk : Units.mk0 (c : E) c.ne_zero = c := Units.ext rfl
      rw [hmk, hord_c]
    have hprod_mem :
        (c : E) * ((Algebra.norm E (1 + y) - 1) - Algebra.trace E K y) ∈ idealPow E 1 := by
      have hidx : -(n : ℤ) + ((n + 1 : ℕ) : ℤ) = 1 := by omega
      rw [← hidx]
      exact mul_mem_idealPow E hc_mem hrem_mem
    have htr_lin : Algebra.trace E K ((cK : K) * y) = (c : E) * Algebra.trace E K y := by
      have hsmul : (cK : K) * y = (c : E) • y := rfl
      rw [hsmul, LinearMap.map_smul, smul_eq_mul]
    change ψE ((c : E) * (Algebra.norm E (1 + y) - 1)) =
      ψE (Algebra.trace E K ((cK : K) * y))
    rw [htr_lin]
    have hdecomp : (c : E) * (Algebra.norm E (1 + y) - 1) =
        (c : E) * Algebra.trace E K y +
          (c : E) * ((Algebra.norm E (1 + y) - 1) - Algebra.trace E K y) := by ring
    rw [hdecomp, AddChar.map_add_eq_mul,
      hψE.1 _ ((mem_idealPow_one_iff E).mp hprod_mem), mul_one]
  refine ⟨hM1, ?_, ?_, hord_cK, hchar_K⟩
  · intro u hu
    apply htriv (normUnitsHom hEK u)
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := Nat.cast_add_one n
    rw [hcast, mem_idealPow_succ_iff_lt E]
    have hy_norm : ‖(u : K) - 1‖ ≤ unifNorm K ^ ((M + 1 : ℕ) : ℤ) :=
      (mem_idealPow_iff K).mp hu
    have hy_le1 : ‖(u : K) - 1‖ ≤ 1 := by
      refine hy_norm.trans ?_
      rw [← zpow_zero (unifNorm K), zpow_unifNorm_anti_iff K]; omega
    have hy_u : (u : K) = 1 + ((u : K) - 1) := by ring
    have h1 := (norm_algebraNorm_one_add_approx hEK ((u : K) - 1) hy_le1).1
    have hval : ((normUnitsHom hEK u : Eˣ) : E) = Algebra.norm E (u : K) := rfl
    rw [hval, hy_u]
    have hlt_pow : unifNorm K ^ ((M + 1 : ℕ) : ℤ) < unifNorm K ^ (M : ℤ) := by
      have hnot : ¬ (unifNorm K ^ (M : ℤ) ≤ unifNorm K ^ ((M + 1 : ℕ) : ℤ)) := by
        rw [zpow_unifNorm_anti_iff K]; omega
      exact lt_of_not_ge hnot
    have heq_pow : unifNorm K ^ (M : ℤ) = unifNorm E ^ (n : ℤ) := by
      have hM_eq : (M : ℤ) = (ramIdxRel hEK : ℤ) * (n : ℤ) := Nat.cast_mul (ramIdxRel hEK) n
      rw [hM_eq, unifNorm_zpow_ramIdxRel_mul hEK]
    exact lt_of_le_of_lt (h1.trans hy_norm) (hlt_pow.trans_eq heq_pow)
  · obtain ⟨z, hz_norm, hz_ne⟩ := hψK.2
    let y : K := ((cK⁻¹ : Kˣ) : K) * z
    have hcK_inv_mem : ((cK⁻¹ : Kˣ) : K) ∈ idealPow K (M : ℤ) := by
      rw [mem_idealPow_iff_ordInt K (cK⁻¹).ne_zero]
      have hmk : Units.mk0 ((cK⁻¹ : Kˣ) : K) (cK⁻¹).ne_zero = cK⁻¹ := Units.ext rfl
      rw [hmk, ordInt_inv, hord_cK, neg_neg]
    have hy_M : y ∈ idealPow K (M : ℤ) := by
      have hidx : (M : ℤ) + 0 = (M : ℤ) := add_zero _
      rw [← hidx]
      exact mul_mem_idealPow K hcK_inv_mem ((mem_idealPow_zero_iff K).mpr hz_norm)
    have hy_1 : y ∈ idealPow K 1 := idealPow_antitone K (by omega) hy_M
    have h1y_ne : (1 : K) + y ≠ 0 := by
      intro h0
      have hy_lt : ‖y‖ < 1 := (mem_idealPow_one_iff K).mp hy_1
      have hy_eq : y = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hy_eq, norm_neg, norm_one] at hy_lt
      exact lt_irrefl 1 hy_lt
    let u₀ : Kˣ := Units.mk0 (1 + y) h1y_ne
    have hu₀_sub : (u₀ : K) - 1 = y := by change (1 + y) - 1 = y; ring
    refine ⟨u₀, hu₀_sub.symm ▸ hy_M, ?_⟩
    intro h1
    apply hz_ne
    have hu₀_half : (u₀ : K) - 1 ∈ idealPow K ((M / 2 + 1 : ℕ) : ℤ) := by
      rw [hu₀_sub]
      exact idealPow_antitone K (by omega) hy_M
    have heval := hchar_K u₀ hu₀_half
    rw [h1, Units.val_one, hu₀_sub] at heval
    have hmul : (cK : K) * y = z := by
      dsimp [y]
      rw [← mul_assoc]
      have hinv : (cK : K) * ((cK⁻¹ : Kˣ) : K) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hinv, one_mul]
    rw [hmul] at heval
    exact heval.symm

/-- Every `θ : SmoothChar M` is either trivial on `U_M^{0+} = 1 + 𝒫_M^1` (depth `0`) or admits a
representing element `c ∈ Mˣ` at some positive integer depth `n ≥ 1` w.r.t. any level-one additive
character `ψ` (proved via local Fourier inversion `fourierTransform_fourierTransform`). -/
theorem SmoothChar.exists_depth_zero_or_representsAtIntDepth
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ) (θ : SmoothChar M) :
    (∀ u : Mˣ, (u : M) - 1 ∈ idealPow M 1 → θ.toHom u = 1) ∨
      ∃ (n : ℕ) (c : Mˣ), RepresentsAtIntDepth M ψ θ n c := by
  classical
  by_cases h0 : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M 1 → θ.toHom u = 1
  · exact Or.inl h0
  · right
    push Not at h0
    obtain ⟨m₀, hm₀, htriv₀⟩ := θ.smooth'
    have hex : ∃ k : ℕ, ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M ((k + 1 : ℕ) : ℤ) → θ.toHom u = 1 := by
      refine ⟨m₀ - 1, ?_⟩
      have hmk : m₀ - 1 + 1 = m₀ := by omega
      simpa [hmk] using htriv₀
    let n : ℕ := Nat.find hex
    have htriv : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M ((n + 1 : ℕ) : ℤ) → θ.toHom u = 1 :=
      Nat.find_spec hex
    have hn_ne0 : n ≠ 0 := by
      intro hn0
      obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ := h0
      apply hu₁_ne
      have htr0 := htriv u₁
      rw [hn0] at htr0
      exact htr0 (by simpa using hu₁_mem)
    have hn1 : 1 ≤ n := by omega
    have hnt : ∃ u : Mˣ, (u : M) - 1 ∈ idealPow M (n : ℤ) ∧ θ.toHom u ≠ 1 := by
      have hmin := Nat.find_min hex (show n - 1 < n by omega)
      push Not at hmin
      have hsub : ((n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
      simpa [hsub] using hmin
    let a : ℤ := ((n / 2 + 1 : ℕ) : ℤ)
    let b : ℤ := ((n + 1 : ℕ) : ℤ)
    have hab : a ≤ b := by omega
    have ha1 : 1 ≤ a := by omega
    have hb2a : b ≤ 2 * a := by omega
    have h1_add_ne : ∀ {y : M}, y ∈ idealPow M a → (1 : M) + y ≠ 0 := by
      intro y hy h0'
      have hy1 : ‖y‖ < 1 := (mem_idealPow_one_iff M).mp (idealPow_antitone M ha1 hy)
      have hyeq : y = -1 := eq_neg_of_add_eq_zero_right h0'
      rw [hyeq, norm_neg, norm_one] at hy1
      exact lt_irrefl 1 hy1
    let Φ : M → ℂ := fun y =>
      if hy : y ∈ idealPow M a then
        (((θ.toHom (Units.mk0 (1 + y) (h1_add_ne hy)))⁻¹ : ℂˣ) : ℂ)
      else 0
    have hΦ_win : IsAdaptedWindow M Φ a b := by
      refine ⟨hab, fun y hy => by simp [Φ, hy], fun x w hw => ?_⟩
      have hwa : w ∈ idealPow M a := idealPow_antitone M hab hw
      by_cases hx : x ∈ idealPow M a
      · have hxw : x + w ∈ idealPow M a := (idealPow M a).add_mem hx hwa
        dsimp [Φ]
        simp only [hx, hxw, ↓reduceDIte]
        let ux : Mˣ := Units.mk0 (1 + x) (h1_add_ne hx)
        let uxw : Mˣ := Units.mk0 (1 + (x + w)) (h1_add_ne hxw)
        have hquot_mem : ((uxw * ux⁻¹ : Mˣ) : M) - 1 ∈ idealPow M b := by
          have hux_norm : ‖(ux : M)‖ = 1 :=
            norm_one_of_norm_sub_one_lt
              ((mem_idealPow_one_iff M).mp (by
                have : (ux : M) - 1 = x := by change (1 + x) - 1 = x; ring
                rw [this]; exact idealPow_antitone M ha1 hx))
          have hux_inv0 : ((ux⁻¹ : Mˣ) : M) ∈ idealPow M 0 := by
            rw [mem_idealPow_zero_iff]
            have hmul : ‖(ux : M)‖ * ‖((ux⁻¹ : Mˣ) : M)‖ = 1 := by
              rw [← norm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, norm_one]
            rw [hux_norm, one_mul] at hmul
            exact hmul.le
          have hcalc : ((uxw * ux⁻¹ : Mˣ) : M) - 1 = w * ((ux⁻¹ : Mˣ) : M) := by
            have h1 : (ux : M) * ((ux⁻¹ : Mˣ) : M) = 1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            calc
              ((uxw * ux⁻¹ : Mˣ) : M) - 1
                = (1 + (x + w)) * ((ux⁻¹ : Mˣ) : M) - (ux : M) * ((ux⁻¹ : Mˣ) : M) := by
                    rw [h1]; rfl
              _ = ((1 + (x + w)) - (1 + x)) * ((ux⁻¹ : Mˣ) : M) := by
                    change (1 + (x + w)) * _ - (1 + x) * _ = _; ring
              _ = w * ((ux⁻¹ : Mˣ) : M) := by ring
          rw [hcalc]
          have hidx : b + 0 = b := add_zero b
          rw [← hidx]
          exact mul_mem_idealPow M hw hux_inv0
        have heq_hom : θ.toHom uxw = θ.toHom ux :=
          mul_inv_eq_one.mp (by rw [← map_inv, ← map_mul]; exact htriv _ hquot_mem)
        change (((θ.toHom uxw)⁻¹ : ℂˣ) : ℂ) = (((θ.toHom ux)⁻¹ : ℂˣ) : ℂ)
        rw [heq_hom]
      · have hxw : x + w ∉ idealPow M a := fun h =>
          hx (by simpa using (idealPow M a).sub_mem h hwa)
        simp [Φ, hx, hxw]
    have hΦ0 : Φ 0 = 1 := by
      have h0a : (0 : M) ∈ idealPow M a := (idealPow M a).zero_mem
      dsimp [Φ]
      simp only [h0a, ↓reduceDIte]
      have hmk1 : Units.mk0 ((1 : M) + 0) (h1_add_ne h0a) = 1 := by
        apply Units.ext; simp
      rw [hmk1, map_one, inv_one, Units.val_one]
    have hinv := fourierTransform_fourierTransform M hψ hΦ_win.isBruhatSchwartz 0
    rw [neg_zero, hΦ0] at hinv
    have hex_c : ∃ c₀ : M, fourierTransform M ψ Φ c₀ ≠ 0 := by
      by_contra! hall
      have hzero : fourierTransform M ψ (fourierTransform M ψ Φ) 0 = 0 := by
        change haarIntegral M (fun x => fourierTransform M ψ Φ x * ψ (x * 0)) = 0
        have hfn0 : (fun x : M => fourierTransform M ψ Φ x * ψ (x * 0)) = fun _ => 0 := by
          ext x; simp [hall x]
        rw [hfn0, haarIntegral_zero]
      rw [hzero] at hinv
      exact zero_ne_one hinv
    obtain ⟨c₀, hc₀_ne_ft⟩ := hex_c
    have hchar_c₀ : ∀ (y₀ : M) (hy₀ : y₀ ∈ idealPow M a),
        ((θ.toHom (Units.mk0 (1 + y₀) (h1_add_ne hy₀)) : ℂˣ) : ℂ) = ψ (c₀ * y₀) := by
      intro y₀ hy₀
      let f : M → ℂ := fun y => Φ y * ψ (y * c₀)
      have hf_BS : IsBruhatSchwartz M f :=
        isBruhatSchwartz_mul_psi M hψ hΦ_win.isBruhatSchwartz c₀
      have hshift := (haarIntegral_add_right M hf_BS y₀).2
      let uy₀ : Mˣ := Units.mk0 (1 + y₀) (h1_add_ne hy₀)
      let μ : ℂ := (((θ.toHom uy₀)⁻¹ : ℂˣ) : ℂ) * ψ (c₀ * y₀)
      have hf_eq : (fun y => f (y + y₀)) = (fun y => μ * f y) := by
        ext y
        by_cases hy : y ∈ idealPow M a
        · have hyy₀ : y + y₀ ∈ idealPow M a := (idealPow M a).add_mem hy hy₀
          dsimp [f, Φ, μ]
          simp only [hy, hyy₀, ↓reduceDIte]
          let uy : Mˣ := Units.mk0 (1 + y) (h1_add_ne hy)
          let uyy₀ : Mˣ := Units.mk0 (1 + (y + y₀)) (h1_add_ne hyy₀)
          have hmul_b : ((uy * uy₀ * uyy₀⁻¹ : Mˣ) : M) - 1 ∈ idealPow M b := by
            have huyy₀_norm : ‖(uyy₀ : M)‖ = 1 :=
              norm_one_of_norm_sub_one_lt
                ((mem_idealPow_one_iff M).mp (by
                  have : (uyy₀ : M) - 1 = y + y₀ := by change (1 + (y + y₀)) - 1 = _; ring
                  rw [this]; exact idealPow_antitone M ha1 hyy₀))
            have huyy₀_inv0 : ((uyy₀⁻¹ : Mˣ) : M) ∈ idealPow M 0 := by
              rw [mem_idealPow_zero_iff]
              have hmul : ‖(uyy₀ : M)‖ * ‖((uyy₀⁻¹ : Mˣ) : M)‖ = 1 := by
                rw [← norm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, norm_one]
              rw [huyy₀_norm, one_mul] at hmul
              exact hmul.le
            have hcalc : ((uy * uy₀ * uyy₀⁻¹ : Mˣ) : M) - 1 =
                (y * y₀) * ((uyy₀⁻¹ : Mˣ) : M) := by
              have h1 : (uyy₀ : M) * ((uyy₀⁻¹ : Mˣ) : M) = 1 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              calc
                ((uy * uy₀ * uyy₀⁻¹ : Mˣ) : M) - 1
                  = ((1 + y) * (1 + y₀)) * ((uyy₀⁻¹ : Mˣ) : M) -
                      (uyy₀ : M) * ((uyy₀⁻¹ : Mˣ) : M) := by rw [h1]; rfl
                _ = (((1 + y) * (1 + y₀)) - (1 + (y + y₀))) * ((uyy₀⁻¹ : Mˣ) : M) := by
                      change _ - (1 + (y + y₀)) * _ = _; ring
                _ = (y * y₀) * ((uyy₀⁻¹ : Mˣ) : M) := by ring
            rw [hcalc]
            have hyy₀_2a : y * y₀ ∈ idealPow M (2 * a) := by
              have hidx : a + a = 2 * a := (two_mul a).symm
              rw [← hidx]
              exact mul_mem_idealPow M hy hy₀
            refine idealPow_antitone M hb2a ?_
            have hidx0 : 2 * a + 0 = 2 * a := add_zero _
            rw [← hidx0]
            exact mul_mem_idealPow M hyy₀_2a huyy₀_inv0
          have hhom_eq : θ.toHom uyy₀ = θ.toHom uy * θ.toHom uy₀ := by
            have h1 := htriv _ hmul_b
            rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h1
            exact h1.symm
          change (((θ.toHom uyy₀)⁻¹ : ℂˣ) : ℂ) * ψ ((y + y₀) * c₀) =
            ((((θ.toHom uy₀)⁻¹ : ℂˣ) : ℂ) * ψ (c₀ * y₀)) *
              ((((θ.toHom uy)⁻¹ : ℂˣ) : ℂ) * ψ (y * c₀))
          rw [hhom_eq, mul_inv, Units.val_mul, add_mul, AddChar.map_add_eq_mul, mul_comm y₀ c₀]
          ring
        · have hyy₀ : y + y₀ ∉ idealPow M a := fun h =>
            hy (by simpa using (idealPow M a).sub_mem h hy₀)
          simp [f, Φ, hy, hyy₀]
      rw [hf_eq, haarIntegral_const_mul M μ hf_BS] at hshift
      have hsub0 : (μ - 1) * fourierTransform M ψ Φ c₀ = 0 := by
        change (μ - 1) * haarIntegral M f = 0
        linear_combination hshift
      have hμ1 : μ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hc₀_ne_ft)
      have hval_inv : ((θ.toHom uy₀ : ℂˣ) : ℂ) * (((θ.toHom uy₀)⁻¹ : ℂˣ) : ℂ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        ((θ.toHom uy₀ : ℂˣ) : ℂ) = ((θ.toHom uy₀ : ℂˣ) : ℂ) * μ := by rw [hμ1, mul_one]
        _ = (((θ.toHom uy₀ : ℂˣ) : ℂ) * (((θ.toHom uy₀)⁻¹ : ℂˣ) : ℂ)) * ψ (c₀ * y₀) := by
            dsimp [μ]; ring
        _ = ψ (c₀ * y₀) := by rw [hval_inv, one_mul]
    have hc₀_not_gt : c₀ ∉ idealPow M (-(n : ℤ) + 1) := by
      intro hc_mem
      obtain ⟨u₁, hu₁_n, hu₁_ne⟩ := hnt
      apply hu₁_ne
      have han : a ≤ (n : ℤ) := by omega
      have hu₁_a : (u₁ : M) - 1 ∈ idealPow M a := idealPow_antitone M han hu₁_n
      have hmk_u₁ : Units.mk0 (1 + ((u₁ : M) - 1)) (h1_add_ne hu₁_a) = u₁ := by
        apply Units.ext; change (1 : M) + ((u₁ : M) - 1) = (u₁ : M); ring
      have heval := hchar_c₀ ((u₁ : M) - 1) hu₁_a
      rw [hmk_u₁] at heval
      have hprod1 : c₀ * ((u₁ : M) - 1) ∈ idealPow M 1 := by
        have hidx : (-(n : ℤ) + 1) + (n : ℤ) = 1 := by omega
        rw [← hidx]
        exact mul_mem_idealPow M hc_mem hu₁_n
      rw [hψ.1 _ ((mem_idealPow_one_iff M).mp hprod1)] at heval
      exact Units.ext heval
    have hc₀_ne0 : c₀ ≠ 0 := by
      intro h0'; subst h0'; exact hc₀_not_gt (idealPow M _).zero_mem
    let c : Mˣ := Units.mk0 c₀ hc₀_ne0
    have hord_le : ordInt M c ≤ -(n : ℤ) := by
      by_contra! hgt
      apply hc₀_not_gt
      rw [mem_idealPow_iff_ordInt M hc₀_ne0]
      change -(n : ℤ) + 1 ≤ ordInt M c
      omega
    have hord_ge : -(n : ℤ) ≤ ordInt M c := by
      by_contra! hlt
      obtain ⟨z, hz_norm, hz_ne⟩ := hψ.2
      let y : M := ((c⁻¹ : Mˣ) : M) * z
      have hcinv_b : ((c⁻¹ : Mˣ) : M) ∈ idealPow M b := by
        rw [mem_idealPow_iff_ordInt M (c⁻¹).ne_zero]
        have hmk : Units.mk0 ((c⁻¹ : Mˣ) : M) (c⁻¹).ne_zero = c⁻¹ := Units.ext rfl
        rw [hmk, ordInt_inv]
        dsimp [b]
        omega
      have hy_b : y ∈ idealPow M b := by
        have hidx : b + 0 = b := add_zero b
        rw [← hidx]
        exact mul_mem_idealPow M hcinv_b ((mem_idealPow_zero_iff M).mpr hz_norm)
      have hy_a : y ∈ idealPow M a := idealPow_antitone M hab hy_b
      let uy : Mˣ := Units.mk0 (1 + y) (h1_add_ne hy_a)
      have huy_1 : θ.toHom uy = 1 := htriv uy (by
        have : (uy : M) - 1 = y := by change (1 + y) - 1 = y; ring
        rw [this]; exact hy_b)
      have heval := hchar_c₀ y hy_a
      change ((θ.toHom uy : ℂˣ) : ℂ) = ψ ((c : M) * y) at heval
      have hmul : (c : M) * y = z := by
        dsimp [y]
        rw [← mul_assoc]
        have h1 : (c : M) * ((c⁻¹ : Mˣ) : M) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [h1, one_mul]
      rw [huy_1, Units.val_one, hmul] at heval
      exact hz_ne heval.symm
    refine ⟨n, c, hn1, htriv, hnt, le_antisymm hord_le hord_ge, fun u hu => ?_⟩
    have hmk_u : Units.mk0 (1 + ((u : M) - 1)) (h1_add_ne hu) = u := by
      apply Units.ext; change (1 : M) + ((u : M) - 1) = (u : M); ring
    have hev := hchar_c₀ ((u : M) - 1) hu
    rw [hmk_u] at hev
    exact hev

/-- Product of a positive-depth character with a character trivial on `1 + 𝒫_M^1` preserves
depth and representing element (`[AS26, Lemma 2.3(ii)]`, depth-zero twist case). -/
theorem representsAtIntDepth_mul_of_triv_proP
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    {ψ : AddChar M ℂ} {θ₁ θ₂ : SmoothChar M} {n : ℕ} {c : Mˣ}
    (hrep₁ : RepresentsAtIntDepth M ψ θ₁ n c)
    (htriv₂ : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M 1 → θ₂.toHom u = 1) :
    RepresentsAtIntDepth M ψ (θ₁ * θ₂) n c := by
  obtain ⟨hn1, htriv₁, ⟨u₀, hu₀_n, hu₀_ne⟩, hord, hchar₁⟩ := hrep₁
  refine ⟨hn1, ?_, ?_, hord, ?_⟩
  · intro u hu
    change θ₁.toHom u * θ₂.toHom u = 1
    rw [htriv₁ u hu, htriv₂ u (idealPow_antitone M (by omega) hu), mul_one]
  · refine ⟨u₀, hu₀_n, ?_⟩
    change θ₁.toHom u₀ * θ₂.toHom u₀ ≠ 1
    rw [htriv₂ u₀ (idealPow_antitone M (by omega) hu₀_n), mul_one]
    exact hu₀_ne
  · intro u hu
    change ((θ₁.toHom u * θ₂.toHom u : ℂˣ) : ℂ) = _
    rw [htriv₂ u (idealPow_antitone M (by omega) hu), mul_one]
    exact hchar₁ u hu

/-- Product of two positive-depth characters of distinct integer depths `n₁ ≠ n₂` (`[AS26,
Lemma 2.3(ii)]`): `(c₁ : M) + (c₂ : M) ≠ 0`, and `θ₁ * θ₂` has depth `max n₁ n₂` represented
by `c₁ + c₂`. -/
theorem representsAtIntDepth_mul_of_ne_depth
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    {θ₁ θ₂ : SmoothChar M} {n₁ n₂ : ℕ} {c₁ c₂ : Mˣ}
    (hrep₁ : RepresentsAtIntDepth M ψ θ₁ n₁ c₁)
    (hrep₂ : RepresentsAtIntDepth M ψ θ₂ n₂ c₂)
    (hne : n₁ ≠ n₂) :
    ∃ hsum : (c₁ : M) + (c₂ : M) ≠ 0,
      RepresentsAtIntDepth M ψ (θ₁ * θ₂) (max n₁ n₂) (Units.mk0 ((c₁ : M) + (c₂ : M)) hsum) := by
  obtain ⟨hn₁, htriv₁, _, hord₁, hchar₁⟩ := hrep₁
  obtain ⟨hn₂, htriv₂, _, hord₂, hchar₂⟩ := hrep₂
  have hnorm_ne : ‖(c₁ : M)‖ ≠ ‖(c₂ : M)‖ := by
    intro heq
    rw [norm_eq_unifNorm_zpow M c₁, norm_eq_unifNorm_zpow M c₂, hord₁, hord₂] at heq
    have hinj := zpow_unifNorm_inj M heq
    omega
  have hnorm_add : ‖(c₁ : M) + (c₂ : M)‖ = max ‖(c₁ : M)‖ ‖(c₂ : M)‖ :=
    norm_add_eq_max_of_ne_ultrametric hnorm_ne
  have hmax_norm : max ‖(c₁ : M)‖ ‖(c₂ : M)‖ = unifNorm M ^ (-(max n₁ n₂ : ℕ) : ℤ) := by
    rw [norm_eq_unifNorm_zpow M c₁, norm_eq_unifNorm_zpow M c₂, hord₁, hord₂]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.max_eq_right hlt.le, max_eq_right]
      rw [zpow_unifNorm_anti_iff M]; omega
    · rw [Nat.max_eq_left hgt.le, max_eq_left]
      rw [zpow_unifNorm_anti_iff M]; omega
  have hsum : (c₁ : M) + (c₂ : M) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, hmax_norm] at hnorm_add
    exact (zpow_pos (unifNorm_pos M) _).ne hnorm_add
  refine ⟨hsum, ?_⟩
  let N : ℕ := max n₁ n₂
  let c : Mˣ := Units.mk0 ((c₁ : M) + (c₂ : M)) hsum
  have hN1 : 1 ≤ N := le_trans hn₁ (le_max_left _ _)
  have hord_c : ordInt M c = -(N : ℤ) := by
    apply zpow_unifNorm_inj M
    rw [← norm_eq_unifNorm_zpow M c]
    change ‖(c₁ : M) + (c₂ : M)‖ = unifNorm M ^ (-(N : ℤ))
    rw [hnorm_add, hmax_norm]
  have hchar_c : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M ((N / 2 + 1 : ℕ) : ℤ) →
      (((θ₁ * θ₂).toHom u : ℂˣ) : ℂ) = ψ ((c : M) * ((u : M) - 1)) := by
    intro u hu
    have hle₁ : ((n₁ / 2 + 1 : ℕ) : ℤ) ≤ ((N / 2 + 1 : ℕ) : ℤ) := by
      have : n₁ ≤ N := le_max_left _ _
      exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right this) 1
    have hle₂ : ((n₂ / 2 + 1 : ℕ) : ℤ) ≤ ((N / 2 + 1 : ℕ) : ℤ) := by
      have : n₂ ≤ N := le_max_right _ _
      exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right this) 1
    change ((θ₁.toHom u * θ₂.toHom u : ℂˣ) : ℂ) = ψ (((c₁ : M) + (c₂ : M)) * ((u : M) - 1))
    rw [Units.val_mul, hchar₁ u (idealPow_antitone M hle₁ hu),
      hchar₂ u (idealPow_antitone M hle₂ hu), add_mul, AddChar.map_add_eq_mul]
  refine ⟨hN1, ?_, ?_, hord_c, hchar_c⟩
  · intro u hu
    have h1 : ((n₁ + 1 : ℕ) : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by
      have : n₁ ≤ N := le_max_left _ _
      omega
    have h2 : ((n₂ + 1 : ℕ) : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by
      have : n₂ ≤ N := le_max_right _ _
      omega
    change θ₁.toHom u * θ₂.toHom u = 1
    rw [htriv₁ u (idealPow_antitone M h1 hu), htriv₂ u (idealPow_antitone M h2 hu), mul_one]
  · obtain ⟨z, hz_norm, hz_ne⟩ := hψ.2
    let y : M := ((c⁻¹ : Mˣ) : M) * z
    have hcinv_N : ((c⁻¹ : Mˣ) : M) ∈ idealPow M (N : ℤ) := by
      rw [mem_idealPow_iff_ordInt M (c⁻¹).ne_zero]
      have hmk : Units.mk0 ((c⁻¹ : Mˣ) : M) (c⁻¹).ne_zero = c⁻¹ := Units.ext rfl
      rw [hmk, ordInt_inv, hord_c, neg_neg]
    have hy_N : y ∈ idealPow M (N : ℤ) := by
      have hidx : (N : ℤ) + 0 = (N : ℤ) := add_zero _
      rw [← hidx]
      exact mul_mem_idealPow M hcinv_N ((mem_idealPow_zero_iff M).mpr hz_norm)
    have h1y_ne : (1 : M) + y ≠ 0 := by
      intro h0
      have hy1 : ‖y‖ < 1 := (mem_idealPow_one_iff M).mp (idealPow_antitone M (by omega) hy_N)
      have hyeq : y = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hyeq, norm_neg, norm_one] at hy1
      exact lt_irrefl 1 hy1
    let u₀ : Mˣ := Units.mk0 (1 + y) h1y_ne
    have hu₀_sub : (u₀ : M) - 1 = y := by change (1 + y) - 1 = y; ring
    refine ⟨u₀, hu₀_sub.symm ▸ hy_N, ?_⟩
    intro h1
    apply hz_ne
    have heval := hchar_c u₀ (by rw [hu₀_sub]; exact idealPow_antitone M (by omega) hy_N)
    have hmul : (c : M) * y = z := by
      dsimp [y]
      rw [← mul_assoc]
      have hc1 : (c : M) * ((c⁻¹ : Mˣ) : M) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hc1, one_mul]
    rw [h1, Units.val_one, hu₀_sub, hmul] at heval
    exact heval.symm

/-- Product of two positive-depth characters of equal integer depth `n ≥ 1` whose representing
elements experience no leading-term cancellation (`ord_M(c₁ + c₂) = -n`). -/
theorem representsAtIntDepth_mul_same_depth_of_add_ord
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    {θ₁ θ₂ : SmoothChar M} {n : ℕ} {c₁ c₂ : Mˣ}
    (hrep₁ : RepresentsAtIntDepth M ψ θ₁ n c₁)
    (hrep₂ : RepresentsAtIntDepth M ψ θ₂ n c₂)
    (hsum : (c₁ : M) + (c₂ : M) ≠ 0)
    (hord : ordInt M (Units.mk0 ((c₁ : M) + (c₂ : M)) hsum) = -(n : ℤ)) :
    RepresentsAtIntDepth M ψ (θ₁ * θ₂) n (Units.mk0 ((c₁ : M) + (c₂ : M)) hsum) := by
  obtain ⟨hn, htriv₁, _, _, hchar₁⟩ := hrep₁
  obtain ⟨_, htriv₂, _, _, hchar₂⟩ := hrep₂
  let c : Mˣ := Units.mk0 ((c₁ : M) + (c₂ : M)) hsum
  have hchar_c : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M ((n / 2 + 1 : ℕ) : ℤ) →
      (((θ₁ * θ₂).toHom u : ℂˣ) : ℂ) = ψ ((c : M) * ((u : M) - 1)) := by
    intro u hu
    change ((θ₁.toHom u * θ₂.toHom u : ℂˣ) : ℂ) = ψ (((c₁ : M) + (c₂ : M)) * ((u : M) - 1))
    rw [Units.val_mul, hchar₁ u hu, hchar₂ u hu, add_mul, AddChar.map_add_eq_mul]
  refine ⟨hn, ?_, ?_, hord, hchar_c⟩
  · intro u hu
    change θ₁.toHom u * θ₂.toHom u = 1
    rw [htriv₁ u hu, htriv₂ u hu, mul_one]
  · obtain ⟨z, hz_norm, hz_ne⟩ := hψ.2
    let y : M := ((c⁻¹ : Mˣ) : M) * z
    have hcinv_n : ((c⁻¹ : Mˣ) : M) ∈ idealPow M (n : ℤ) := by
      rw [mem_idealPow_iff_ordInt M (c⁻¹).ne_zero]
      have hmk : Units.mk0 ((c⁻¹ : Mˣ) : M) (c⁻¹).ne_zero = c⁻¹ := Units.ext rfl
      rw [hmk, ordInt_inv, hord, neg_neg]
    have hy_n : y ∈ idealPow M (n : ℤ) := by
      have hidx : (n : ℤ) + 0 = (n : ℤ) := add_zero _
      rw [← hidx]
      exact mul_mem_idealPow M hcinv_n ((mem_idealPow_zero_iff M).mpr hz_norm)
    have h1y_ne : (1 : M) + y ≠ 0 := by
      intro h0
      have hy1 : ‖y‖ < 1 := (mem_idealPow_one_iff M).mp (idealPow_antitone M (by omega) hy_n)
      have hyeq : y = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hyeq, norm_neg, norm_one] at hy1
      exact lt_irrefl 1 hy1
    let u₀ : Mˣ := Units.mk0 (1 + y) h1y_ne
    have hu₀_sub : (u₀ : M) - 1 = y := by change (1 + y) - 1 = y; ring
    refine ⟨u₀, hu₀_sub.symm ▸ hy_n, ?_⟩
    intro h1
    apply hz_ne
    have heval := hchar_c u₀ (by rw [hu₀_sub]; exact idealPow_antitone M (by omega) hy_n)
    have hmul : (c : M) * y = z := by
      dsimp [y]
      rw [← mul_assoc]
      have hc1 : (c : M) * ((c⁻¹ : Mˣ) : M) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hc1, one_mul]
    rw [h1, Units.val_one, hu₀_sub, hmul] at heval
    exact heval.symm

end NormAndRepresentatives

/-! ### 3. Howe admissible pairs, conjugacy, self-duality, and parity -/

section AdmissiblePairsDef

/-- Howe's tame admissible pair `(E / F, χ)` of degree `d` (`[How77]`, `[AS26, Definition 2.1]`):
- `E / F` is a tamely ramified extension of degree `[E : F] = d`;
- (i) `χ` does not factor through `N_{E/M} : Eˣ → Mˣ` for any proper subfield `F ≤ M < E`;
- (ii) if `χ|_{U_E^{0+}}` factors through `N_{E/M} : U_E^{0+} → U_M^{0+}` for an intermediate
  subfield `F ≤ M ≤ E`, then `E / M` is unramified (`e(E | M) = 1`). -/
structure AdmissiblePair (F : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] F] (d : ℕ) where
  E : IntermediateField ℚ_[p] (Qpbar p)
  [finDimE : FiniteDimensional ℚ_[p] E]
  hFE : F ≤ E
  htame : IsTamelyRamified hFE
  hdeg :
    let _ := inclusionAlgebra hFE
    Module.finrank F E = d
  χ : SmoothChar E
  not_norm_proper :
    ∀ (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M],
      F ≤ M → ∀ hME : M ≤ E, M ≠ E → ∀ θ : SmoothChar M, χ ≠ θ.normPullback hME
  unram_of_proP_norm :
    ∀ (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M],
      F ≤ M → ∀ hME : M ≤ E, ∀ θ₀ : proPUnits M →* ℂˣ,
      (∀ u : proPUnits E,
        χ.toHom u.1 = θ₀ ⟨normUnitsHom hME u.1, norm_map_mem_proPUnits hME u.2⟩) →
      ramIdxRel hME = 1

attribute [instance] AdmissiblePair.finDimE

/-- Two admissible pairs `(E₁ / F, χ₁)` and `(E₂ / F, χ₂)` are conjugate over `F`
(`[AS26, Definition 2.1]`) if there is an `F`-isomorphism `σ : E₁ ≃ E₂` sending `χ₁` to `χ₂`.
By Moy's parametrization (`[Moy86, Theorem 2.2.2]`, `[AS26, Theorem 2.2]`), two tame admissible
pairs induce isomorphic irreducible representations of `W_F` (hence isomorphic supercuspidal
representations of `GL_d(F)` under LLC) if and only if they are `F`-conjugate. -/
def IsConjugatePair {F : IntermediateField ℚ_[p] (Qpbar p)} [FiniteDimensional ℚ_[p] F]
    {d : ℕ} (P₁ P₂ : AdmissiblePair F d) : Prop :=
  ∃ σ : P₁.E ≃ₐ[ℚ_[p]] P₂.E,
    (∀ x : F, σ (IntermediateField.inclusion P₁.hFE x) = IntermediateField.inclusion P₂.hFE x) ∧
    P₁.χ.mapEquiv σ = P₂.χ

/-- Orthogonal vs. symplectic parity of a self-dual irreducible representation / admissible pair
(`[Moy84, Theorem 1]`, `[AS26, Proposition 2.11]`). -/
inductive SelfDualParity where
  | orthogonal
  | symplectic
  deriving DecidableEq, Repr

/-- Moy's self-duality and parity characterization for an admissible pair `(E / F, χ)` with
`E ≠ F` (`[Moy84, Theorem 1]`, `[AS26, Proposition 2.11, p. 14]`):
`ρ_χ = Ind_{E/F} χ` is self-dual of parity `par` (`p ≠ 2`) iff there exists an intermediate field
`F ≤ L ≤ E` with `[E : L] = 2` and non-trivial involution `σ ∈ Gal(E / L)` (`σ ≠ id`, fixing `L`)
such that `^σ χ = χ⁻¹`, with `χ|_{Lˣ}` trivial in the orthogonal case and non-trivial in the
symplectic case (since `χ ∘ σ = χ⁻¹` forces `χ` to kill `N_{E/L}(Eˣ)`, a non-trivial `χ|_{Lˣ}`
necessarily equals the quadratic class-field character `ω_{E/L}`). -/
def AdmissiblePair.IsSelfDualOfParity
    {F : IntermediateField ℚ_[p] (Qpbar p)} [FiniteDimensional ℚ_[p] F]
    {d : ℕ} (P : AdmissiblePair F d) (par : SelfDualParity) : Prop :=
  ∃ (L : IntermediateField ℚ_[p] (Qpbar p)) (_ : FiniteDimensional ℚ_[p] L)
    (_hFL : F ≤ L) (hLE : L ≤ P.E) (σ : P.E ≃ₐ[ℚ_[p]] P.E),
    (let _ := inclusionAlgebra hLE; Module.finrank L P.E = 2) ∧
    σ ≠ AlgEquiv.refl ∧
    (∀ x : L, σ (IntermediateField.inclusion hLE x) = IntermediateField.inclusion hLE x) ∧
    P.χ.mapEquiv σ = P.χ⁻¹ ∧
    match par with
    | .orthogonal =>
        ∀ u : Lˣ, P.χ.toHom (Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom u) = 1
    | .symplectic =>
        ∃ u : Lˣ, P.χ.toHom (Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom u) ≠ 1

end AdmissiblePairsDef

/-! ### 4. Canonical tame Langlands constants and double-coset twisted gamma factors -/

section LanglandsConstantAndDoubleCosets

@[instance_reducible]
def fintypeRes (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M] :
    Fintype (res M) :=
  haveI : Finite (res M) := Module.finite_of_finite (res ℚ_[p])
  Fintype.ofFinite (res M)

/-- Induced additive character on the residue field `res F` of a level-one character `ψ_F`. -/
def resAddChar (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
    (ψF : AddChar F ℂ) (r : res F) : ℂ :=
  ψF (((IsLocalRing.residue_surjective r).choose : integers F) : F)

theorem resAddChar_residue {F : IntermediateField ℚ_[p] (Qpbar p)} [FiniteDimensional ℚ_[p] F]
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) (x : integers F) :
    resAddChar F ψF (residue (integers F) x) = ψF (x : F) := by
  dsimp [resAddChar]
  set y : integers F := (IsLocalRing.residue_surjective (residue (integers F) x)).choose
  have hy : residue (integers F) y = residue (integers F) x :=
    (IsLocalRing.residue_surjective (residue (integers F) x)).choose_spec
  have hlt : ‖(y : F) - (x : F)‖ < 1 := residue_eq_iff_norm.mp hy
  have hdecomp : (y : F) = ((y : F) - (x : F)) + (x : F) := by ring
  rw [hdecomp, AddChar.map_add_eq_mul, hψF.1 _ hlt, one_mul]

theorem resAddChar_zero {F : IntermediateField ℚ_[p] (Qpbar p)} [FiniteDimensional ℚ_[p] F]
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) :
    resAddChar F ψF 0 = 1 := by
  rw [← map_zero (residue (integers F)), resAddChar_residue hψF, ZeroMemClass.coe_zero,
    AddChar.map_zero_eq_one]

theorem resAddChar_add {F : IntermediateField ℚ_[p] (Qpbar p)} [FiniteDimensional ℚ_[p] F]
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) (r₁ r₂ : res F) :
    resAddChar F ψF (r₁ + r₂) = resAddChar F ψF r₁ * resAddChar F ψF r₂ := by
  obtain ⟨x₁, rfl⟩ := residue_surjective r₁
  obtain ⟨x₂, rfl⟩ := residue_surjective r₂
  rw [← map_add, resAddChar_residue hψF, resAddChar_residue hψF, resAddChar_residue hψF,
    Subring.coe_add, AddChar.map_add_eq_mul]

theorem resAddChar_nontrivial {F : IntermediateField ℚ_[p] (Qpbar p)} [FiniteDimensional ℚ_[p] F]
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) :
    ∃ r : res F, resAddChar F ψF r ≠ 1 := by
  obtain ⟨z, hz_le, hz_ne⟩ := hψF.2
  refine ⟨residue (integers F) ⟨z, hz_le⟩, ?_⟩
  rw [resAddChar_residue hψF]
  exact hz_ne

/-- Residue trace character `x ↦ ψ̄_F(Tr_{res K / res F}(x))` on `res K` (`hFK : F ≤ K`). -/
def resTraceChar {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) (ψF : AddChar F ℂ) (x : res K) : ℂ :=
  letI := inclusionAlgebra hFK
  resAddChar F ψF (Algebra.trace (res F) (res K) x)

theorem resTraceChar_zero {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) :
    resTraceChar hFK ψF 0 = 1 := by
  let _ := inclusionAlgebra hFK
  dsimp [resTraceChar]
  rw [map_zero, resAddChar_zero hψF]

theorem resTraceChar_add {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) (x y : res K) :
    resTraceChar hFK ψF (x + y) = resTraceChar hFK ψF x * resTraceChar hFK ψF y := by
  let _ := inclusionAlgebra hFK
  dsimp [resTraceChar]
  rw [map_add, resAddChar_add hψF]

theorem resTraceChar_nontrivial {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) :
    ∃ x : res K, resTraceChar hFK ψF x ≠ 1 := by
  let _ := inclusionAlgebra hFK
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ_[p] F K
  have : Algebra.IsSeparable (res F) (res K) := inferInstance
  obtain ⟨r, hr⟩ := resAddChar_nontrivial hψF
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (res F) (res K) r
  refine ⟨x, ?_⟩
  dsimp [resTraceChar]
  rwa [hx]

private theorem sum_resTraceChar_mul {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) (a : res K) :
    (∑ v ∈ (fintypeRes K).elems, resTraceChar hFK ψF (a * v)) =
      if a = 0 then (resCard K : ℂ) else 0 := by
  let _ : Fintype (res K) := fintypeRes K
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, zero_mul, resTraceChar_zero hFK hψF, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : (fintypeRes K).elems.card = resCard K := by
      change @Fintype.card (res K) (fintypeRes K) = Nat.card (res K)
      exact (@Nat.card_eq_fintype_card (res K) (fintypeRes K)).symm
    rw [hcard]
  · simp only [ha, ↓reduceIte]
    obtain ⟨x₀, hx₀⟩ := resTraceChar_nontrivial hFK hψF
    let v₀ : res K := a⁻¹ * x₀
    have hshift :
        (∑ v : res K, resTraceChar hFK ψF (a * v)) =
          (∑ v : res K, resTraceChar hFK ψF (a * (v + v₀))) :=
      (Fintype.sum_equiv (Equiv.addRight v₀)
        (fun v => resTraceChar hFK ψF (a * (v + v₀)))
        (fun v => resTraceChar hFK ψF (a * v))
        (fun _ => rfl)).symm
    have hfactor :
        (∑ v : res K, resTraceChar hFK ψF (a * (v + v₀))) =
          resTraceChar hFK ψF x₀ * (∑ v : res K, resTraceChar hFK ψF (a * v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hav₀ : a * v₀ = x₀ := mul_inv_cancel_left₀ ha x₀
      rw [mul_add, resTraceChar_add hFK hψF, hav₀, mul_comm]
    rw [hfactor] at hshift
    have hsub : (resTraceChar hFK ψF x₀ - 1) * (∑ v : res K, resTraceChar hFK ψF (a * v)) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hx₀)

/-- Normalized residue quadratic Gauss sum `q_K^{-1/2} ∑_{x ∈ res K} ψ̄_0(x^2)` (`[BF83, §10.1]`,
`[BH06, (23.6.3)]`). -/
def quadGaussSum {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) (ψF : AddChar F ℂ) : ℂ :=
  (qHalf K)⁻¹ * ∑ x ∈ (fintypeRes K).elems, resTraceChar hFK ψF (x ^ 2)

theorem quadGaussSum_ne_zero {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hp2 : p ≠ 2) (hFK : F ≤ K) {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) :
    quadGaussSum hFK ψF ≠ 0 := by
  let _ : Fintype (res K) := fintypeRes K
  have : CharP (res K) p := charP_res p K
  have hp_prime : Nat.Prime p := Fact.out
  have h2_ne : (2 : res K) ≠ 0 := by
    change ((2 : ℕ) : res K) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff (res K) p]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd; have := hp_prime.two_le; omega
  let e : res K × res K ≃ res K × res K :=
    { toFun := fun xy => (xy.1 - xy.2, xy.1 + xy.2)
      invFun := fun uv => ((2 : res K)⁻¹ * (uv.1 + uv.2), (2 : res K)⁻¹ * (uv.2 - uv.1))
      left_inv := fun ⟨x, y⟩ => by
        ext
        · dsimp
          have h : (x - y) + (x + y) = (2 : res K) * x := by ring
          rw [h, inv_mul_cancel_left₀ h2_ne]
        · dsimp
          have h : (x + y) - (x - y) = (2 : res K) * y := by ring
          rw [h, inv_mul_cancel_left₀ h2_ne]
      right_inv := fun ⟨u, v⟩ => by
        ext
        · dsimp
          calc
            (2 : res K)⁻¹ * (u + v) - (2 : res K)⁻¹ * (v - u)
              = (2 : res K)⁻¹ * ((2 : res K) * u) := by ring
            _ = u := inv_mul_cancel_left₀ h2_ne u
        · dsimp
          calc
            (2 : res K)⁻¹ * (u + v) + (2 : res K)⁻¹ * (v - u)
              = (2 : res K)⁻¹ * ((2 : res K) * v) := by ring
            _ = v := inv_mul_cancel_left₀ h2_ne v }
  have hprod :
      (∑ x : res K, resTraceChar hFK ψF (x ^ 2)) *
        (∑ y : res K, resTraceChar hFK ψF (-(y ^ 2))) = (resCard K : ℂ) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    have hbij :
        (∑ xy : res K × res K, resTraceChar hFK ψF (xy.1 ^ 2) * resTraceChar hFK ψF (-(xy.2 ^ 2))) =
          ∑ uv : res K × res K, resTraceChar hFK ψF (uv.1 * uv.2) := by
      refine Fintype.sum_equiv e _ _ fun ⟨x, y⟩ => ?_
      rw [← resTraceChar_add hFK hψF]
      congr 1
      dsimp [e]
      ring
    rw [hbij, Fintype.sum_prod_type]
    have hinner : ∀ u : res K,
        (∑ v : res K, resTraceChar hFK ψF (u * v)) =
          if u = 0 then (resCard K : ℂ) else 0 :=
      sum_resTraceChar_mul hFK hψF
    simp_rw [hinner]
    have h0mem : (0 : res K) ∈ (Finset.univ : Finset (res K)) := Finset.mem_univ 0
    rw [Finset.sum_ite_eq' Finset.univ (0 : res K) (fun _ => (resCard K : ℂ))]
    simp [h0mem]
  have hS_ne : (∑ x ∈ (fintypeRes K).elems, resTraceChar hFK ψF (x ^ 2)) ≠ 0 := by
    intro h0
    change (∑ x : res K, resTraceChar hFK ψF (x ^ 2)) = 0 at h0
    rw [h0, zero_mul] at hprod
    exact resCard_ne_zero K hprod.symm
  exact mul_ne_zero (inv_ne_zero (qHalf_ne_zero K)) hS_ne

/-- Canonical tame Langlands constant `λ_{K/F}(ψ_F)` (`[BF83, Propositions 10.1.5–10.1.6]`,
`[Moy86, (2.4.4), (2.5.3)]`, `[BH06, §30.4]`, `[LS26, Lemma A.2]`):
for a tamely ramified extension `K / F` of odd residual characteristic `p` with ramification index
`e = e(K | F)`, residue degree `f = f(K | F)`, and residue cardinality `q_0 = |res K| = q_F^f`:
- if `e` is odd: `λ_{K/F}(ψ_F) = J(q_0 | e) * (-1)^{f - 1}`;
- if `e` is even: `λ_{K/F}(ψ_F) = J(e / 2 | q_0) * ((-1)^{(q_0 - 1)/2})^{[2 ∣ (e/2)]} * g(ψ_{K_0})`.
Note: In this development `tameLanglandsLambda` is defined directly by this closed form and proved
nonzero (`tameLanglandsLambda_ne_zero`), rather than derived from `ε(Ind 1)/ε(1)`; because it
depends only on `(K / F, ψ_F)` and not on `χ`, it cancels identically in all `χ₁` vs. `χ₂`
twisted `γ`-factor ratio, equality, and separation theorems. -/
def tameLanglandsLambda {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) (ψF : AddChar F ℂ) : ℂ :=
  let e : ℕ := ramIdxRel hFK
  let f : ℕ := resDegRel hFK
  let q₀ : ℕ := resCard K
  if Odd e then
    ((jacobiSym (q₀ : ℤ) e : ℤ) : ℂ) * (-1 : ℂ) ^ (f - 1)
  else
    ((jacobiSym ((e / 2 : ℕ) : ℤ) q₀ : ℤ) : ℂ) *
      (if Even (e / 2) then (-1 : ℂ) ^ ((q₀ - 1) / 2) else 1) *
      quadGaussSum hFK ψF

theorem resCard_eq_p_pow (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M] :
    resCard M = p ^ Module.finrank (res ℚ_[p]) (res M) := by
  rw [resCard, Module.natCard_eq_pow_finrank (K := res ℚ_[p]) (V := res M), card_res_qp]

theorem tameLanglandsLambda_ne_zero {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hp2 : p ≠ 2) (hFK : F ≤ K) (htame : IsTamelyRamified hFK)
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF) :
    tameLanglandsLambda hFK ψF ≠ 0 := by
  unfold tameLanglandsLambda
  set e : ℕ := ramIdxRel hFK
  set f : ℕ := resDegRel hFK
  set q₀ : ℕ := resCard K
  have hq₀_pow : q₀ = p ^ Module.finrank (res ℚ_[p]) (res K) := resCard_eq_p_pow K
  have hp_prime : Nat.Prime p := Fact.out
  have hnot_pe : ¬ p ∣ e := htame
  have hcop_pe : p.Coprime e := hp_prime.coprime_iff_not_dvd.mpr hnot_pe
  by_cases hodd : Odd e
  · simp only [hodd, ↓reduceIte]
    have hcop : Nat.Coprime q₀ e := by
      rw [hq₀_pow]
      exact hcop_pe.pow_left _
    have hj_ne : jacobiSym (q₀ : ℤ) e ≠ 0 := by
      apply jacobiSym.ne_zero
      rw [Int.gcd_natCast_natCast]
      exact hcop
    exact mul_ne_zero (Int.cast_ne_zero.mpr hj_ne) (pow_ne_zero _ (by norm_num))
  · simp only [hodd, ↓reduceIte]
    have he_even : Even e := Nat.not_odd_iff_even.mp hodd
    have hnot_dvd_half : ¬ p ∣ (e / 2) := by
      intro hd
      apply hnot_pe
      obtain ⟨k, hk⟩ := he_even
      have hdiv : e / 2 = k := by omega
      rw [hdiv] at hd
      have he2 : e = 2 * k := by omega
      rw [he2]
      exact dvd_mul_of_dvd_right hd 2
    have hcop_half : Nat.Coprime (e / 2) q₀ := by
      rw [hq₀_pow]
      exact (hp_prime.coprime_iff_not_dvd.mpr hnot_dvd_half).symm.pow_right _
    have hj_ne : jacobiSym ((e / 2 : ℕ) : ℤ) q₀ ≠ 0 := by
      apply jacobiSym.ne_zero
      rw [Int.gcd_natCast_natCast]
      exact hcop_half
    have hsign_ne : (if Even (e / 2) then (-1 : ℂ) ^ ((q₀ - 1) / 2) else 1) ≠ 0 := by
      split_ifs
      · exact pow_ne_zero _ (by norm_num)
      · exact one_ne_zero
    exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hj_ne) hsign_ne)
      (quadGaussSum_ne_zero hp2 hFK hψF)

theorem ramIdxRel_eq_of_algEquiv {F K₁ K₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K₁] [FiniteDimensional ℚ_[p] K₂]
    (hFK₁ : F ≤ K₁) (hFK₂ : F ≤ K₂) (σ : K₁ ≃ₐ[ℚ_[p]] K₂) :
    ramIdxRel hFK₁ = ramIdxRel hFK₂ := by
  have h1 := unifNorm_pow_ramIdxRel hFK₁
  have h2 := unifNorm_pow_ramIdxRel hFK₂
  rw [← unifNorm_eq_of_algEquiv σ] at h2
  have hz : unifNorm K₁ ^ (ramIdxRel hFK₁ : ℤ) = unifNorm K₁ ^ (ramIdxRel hFK₂ : ℤ) := by
    rw [zpow_natCast, zpow_natCast, h1, h2]
  exact Int.ofNat.inj (zpow_unifNorm_inj K₁ hz)

/-- Inertia-index bound on composita: `e(M₁ ⊔ M₂ | M₁) ≤ e(M₂ | F)` whenever `F ≤ M₁` and
`F ≤ M₂`. -/
theorem ramIdxRel_sup_le_right {F M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M₂]
    (hFM₁ : F ≤ M₁) (hFM₂ : F ≤ M₂) :
    ramIdxRel (le_sup_left : M₁ ≤ M₁ ⊔ M₂) ≤ ramIdxRel hFM₂ := by
  let I₀ : Subgroup (inertia p) := F.fixingSubgroup.subgroupOf (inertia p)
  let I₁ : Subgroup (inertia p) := M₁.fixingSubgroup.subgroupOf (inertia p)
  let I₂ : Subgroup (inertia p) := M₂.fixingSubgroup.subgroupOf (inertia p)
  have hI₁₀ : I₁ ≤ I₀ := Subgroup.subgroupOf_mono (inertia p) (fixingSubgroup_antitone hFM₁)
  have hsup : (M₁ ⊔ M₂).fixingSubgroup.subgroupOf (inertia p) = I₁ ⊓ I₂ := by
    ext g
    change g.1 ∈ (M₁ ⊔ M₂).fixingSubgroup ↔ g.1 ∈ M₁.fixingSubgroup ∧ g.1 ∈ M₂.fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup]
    rfl
  have hfin_I₀ : Finite (I₀ ⧸ I₂.subgroupOf I₀) :=
    Nat.finite_of_card_ne_zero (ramIdxRel_pos hFM₂).ne'
  dsimp [ramIdxRel, Subgroup.relIndex, Subgroup.index]
  rw [hsup]
  let f : (I₁ ⧸ (I₁ ⊓ I₂).subgroupOf I₁) → (I₀ ⧸ I₂.subgroupOf I₀) :=
    Quotient.lift
      (fun a : I₁ => QuotientGroup.mk (⟨a.1, hI₁₀ a.2⟩ : I₀))
      (fun a b hab => by
        have hrel : a⁻¹ * b ∈ (I₁ ⊓ I₂).subgroupOf I₁ :=
          (QuotientGroup.leftRel_apply (s := (I₁ ⊓ I₂).subgroupOf I₁)).mp hab
        exact QuotientGroup.eq.mpr hrel.2)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    have hrel : (⟨a.1, hI₁₀ a.2⟩ : I₀)⁻¹ * ⟨b.1, hI₁₀ b.2⟩ ∈ I₂.subgroupOf I₀ :=
      QuotientGroup.eq.mp hq
    exact QuotientGroup.eq.mpr ⟨(a⁻¹ * b).2, hrel⟩
  exact Nat.card_le_card_of_injective f hf_inj

theorem ramIdxRel_sup_le_left {F M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M₁]
    (hFM₁ : F ≤ M₁) (hFM₂ : F ≤ M₂) :
    ramIdxRel (le_sup_right : M₂ ≤ M₁ ⊔ M₂) ≤ ramIdxRel hFM₁ := by
  have hcomm : M₁ ⊔ M₂ = M₂ ⊔ M₁ := sup_comm M₁ M₂
  have hle := ramIdxRel_sup_le_right hFM₂ hFM₁
  convert hle using 1
  dsimp [ramIdxRel]
  rw [hcomm]

theorem isTamelyRamified_compositum_of_lt {F M₁ M₂ : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M₁] [FiniteDimensional ℚ_[p] M₂]
    (hFM₁ : F ≤ M₁) (hFM₂ : F ≤ M₂)
    (hlt₁ : ramIdxRel hFM₁ < p) (hlt₂ : ramIdxRel hFM₂ < p) :
    IsTamelyRamified (le_sup_left : M₁ ≤ M₁ ⊔ M₂) ∧
      IsTamelyRamified (le_sup_right : M₂ ≤ M₁ ⊔ M₂) ∧
      IsTamelyRamified (hFM₁.trans le_sup_left : F ≤ M₁ ⊔ M₂) := by
  have ht₁ : IsTamelyRamified (le_sup_left : M₁ ≤ M₁ ⊔ M₂) := by
    intro hdvd
    have hpos : 0 < ramIdxRel (le_sup_left : M₁ ≤ M₁ ⊔ M₂) := ramIdxRel_pos le_sup_left
    have hle := Nat.le_of_dvd hpos hdvd
    have hle' := ramIdxRel_sup_le_right hFM₁ hFM₂
    omega
  have ht₂ : IsTamelyRamified (le_sup_right : M₂ ≤ M₁ ⊔ M₂) := by
    intro hdvd
    have hpos : 0 < ramIdxRel (le_sup_right : M₂ ≤ M₁ ⊔ M₂) := ramIdxRel_pos le_sup_right
    have hle := Nat.le_of_dvd hpos hdvd
    have hle' := ramIdxRel_sup_le_left hFM₁ hFM₂
    omega
  have htF₁ : IsTamelyRamified hFM₁ := by
    intro hdvd
    have := Nat.le_of_dvd (ramIdxRel_pos hFM₁) hdvd
    omega
  exact ⟨ht₁, ht₂, isTamelyRamified_trans hFM₁ le_sup_left htF₁ ht₁⟩

/-- Setoid on `G_F = F.fixingSubgroup` for the Galois double-coset space `G_L \ G_F / G_E`. -/
def doubleCosetSetoid (F E L : IntermediateField ℚ_[p] (Qpbar p)) :
    Setoid F.fixingSubgroup where
  r g₁ g₂ :=
    ∃ (hL hE : GQp p), hL ∈ L.fixingSubgroup ∧ hE ∈ E.fixingSubgroup ∧ g₂.1 = hL * g₁.1 * hE
  iseqv :=
    { refl := fun g => ⟨1, 1, L.fixingSubgroup.one_mem, E.fixingSubgroup.one_mem, by simp⟩
      symm := fun ⟨hL, hE, hhL, hhE, h⟩ =>
        ⟨hL⁻¹, hE⁻¹, L.fixingSubgroup.inv_mem hhL, E.fixingSubgroup.inv_mem hhE, by
          rw [h]; group⟩
      trans := fun ⟨hL₁, hE₁, hhL₁, hhE₁, h₁⟩ ⟨hL₂, hE₂, hhL₂, hhE₂, h₂⟩ =>
        ⟨hL₂ * hL₁, hE₁ * hE₂, L.fixingSubgroup.mul_mem hhL₂ hhL₁,
          E.fixingSubgroup.mul_mem hhE₁ hhE₂, by rw [h₂, h₁]; group⟩ }

/-- Finite Galois double-coset space `G_L \ G_F / G_E` (`[AS26, Lemma 2.6]`). -/
abbrev DoubleCosetQuot (F E L : IntermediateField ℚ_[p] (Qpbar p)) : Type :=
  Quotient (doubleCosetSetoid F E L)

@[instance_reducible]
def fintypeDoubleCosetQuot {F E : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
    (hFE : F ≤ E) (L : IntermediateField ℚ_[p] (Qpbar p)) :
    Fintype (DoubleCosetQuot F E L) := by
  let HE : Subgroup F.fixingSubgroup := E.fixingSubgroup.subgroupOf F.fixingSubgroup
  have hHE_fin : HE.FiniteIndex := by
    refine ⟨?_⟩
    have hmul : E.fixingSubgroup.relIndex F.fixingSubgroup * F.fixingSubgroup.index =
        E.fixingSubgroup.index :=
      Subgroup.relIndex_mul_index (fixingSubgroup_antitone hFE)
    have hE_ne : E.fixingSubgroup.index ≠ 0 := by
      rw [← finrank_eq_fixingSubgroup_index]
      exact Module.finrank_pos.ne'
    change E.fixingSubgroup.relIndex F.fixingSubgroup ≠ 0
    intro h0
    rw [h0, zero_mul] at hmul
    exact hE_ne hmul.symm
  let _ : Fintype (F.fixingSubgroup ⧸ HE) := @Subgroup.fintypeQuotientOfFiniteIndex _ _ HE hHE_fin
  let π : (F.fixingSubgroup ⧸ HE) → DoubleCosetQuot F E L :=
    Quotient.lift (fun g : F.fixingSubgroup => (⟦g⟧ : DoubleCosetQuot F E L))
      (fun g₁ g₂ hrel => by
        apply Quotient.sound
        have hmem : (g₁⁻¹ * g₂).1 ∈ E.fixingSubgroup :=
          (QuotientGroup.leftRel_apply (s := HE)).mp hrel
        refine ⟨1, (g₁⁻¹ * g₂).1, L.fixingSubgroup.one_mem, hmem, ?_⟩
        change g₂.1 = 1 * g₁.1 * (g₁.1⁻¹ * g₂.1)
        group)
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact ⟨QuotientGroup.mk g, rfl⟩
  exact Fintype.ofSurjective π hπ_surj

/-- Conjugate subfield `E_g = g(E)` for `g ∈ G_F`. -/
abbrev conjField (E : IntermediateField ℚ_[p] (Qpbar p))
    {F : IntermediateField ℚ_[p] (Qpbar p)} (g : F.fixingSubgroup) :
    IntermediateField ℚ_[p] (Qpbar p) :=
  E.map g.1.toAlgHom

theorem le_conjField {F E : IntermediateField ℚ_[p] (Qpbar p)} (hFE : F ≤ E)
    (g : F.fixingSubgroup) :
    F ≤ conjField E g := by
  intro x hx
  refine ⟨x, hFE hx, ?_⟩
  exact (F.mem_fixingSubgroup_iff g.1).mp g.2 x hx

instance finiteDimensional_conjField (E : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] E] {F : IntermediateField ℚ_[p] (Qpbar p)} (g : F.fixingSubgroup) :
    FiniteDimensional ℚ_[p] (conjField E g) :=
  Module.Finite.equiv (IntermediateField.equivMap E g.1.toAlgHom).toLinearEquiv

/-- Compositum `K_g = g(E) ⊔ L` for `g ∈ G_F` (`[AS26, Lemma 2.6]`). -/
abbrev compositumField (E L : IntermediateField ℚ_[p] (Qpbar p))
    {F : IntermediateField ℚ_[p] (Qpbar p)} (g : F.fixingSubgroup) :
    IntermediateField ℚ_[p] (Qpbar p) :=
  conjField E g ⊔ L

instance finiteDimensional_compositumField (E L : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    {F : IntermediateField ℚ_[p] (Qpbar p)} (g : F.fixingSubgroup) :
    FiniteDimensional ℚ_[p] (compositumField E L g) := by
  let _ : FiniteDimensional ℚ_[p] (conjField E g) := finiteDimensional_conjField E g
  exact IntermediateField.finiteDimensional_sup (conjField E g) L

theorem le_compositumField {F E L : IntermediateField ℚ_[p] (Qpbar p)} (hFE : F ≤ E)
    (g : F.fixingSubgroup) :
    F ≤ compositumField E L g :=
  (le_conjField hFE g).trans le_sup_left

/-- Conjugate norm-pullback character `(^g χ)_{K_g}` on `K_g = g(E) ⊔ L`. -/
def conjPullbackChar (E L : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (χ : SmoothChar E) {F : IntermediateField ℚ_[p] (Qpbar p)} (g : F.fixingSubgroup) :
    SmoothChar (compositumField E L g) :=
  (χ.mapEquiv (IntermediateField.equivMap E g.1.toAlgHom)).normPullback
    (le_sup_left : conjField E g ≤ compositumField E L g)

/-- Compositum character `θ_g = (^g χ)_{K_g} * η_{K_g}` on `K_g = g(E) ⊔ L`
(`[AS26, Lemma 2.6]`). -/
def compositumChar (E L : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (χ : SmoothChar E) (η : SmoothChar L)
    {F : IntermediateField ℚ_[p] (Qpbar p)} (g : F.fixingSubgroup) :
    SmoothChar (compositumField E L g) :=
  conjPullbackChar E L χ g *
    η.normPullback (le_sup_right : L ≤ compositumField E L g)

/-- Individual double-coset factor `λ_{K_g / F}(ψ_F) * γ(s, θ_g, ψ_{K_g})` at `g ∈ G_F`. -/
def rawCosetGammaFactor {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (hFE : F ≤ E) (χ : SmoothChar E) (_hFL : F ≤ L) (η : SmoothChar L)
    (ψF : AddChar F ℂ) (s : ℂ) (g : F.fixingSubgroup) : ℂ :=
  tameLanglandsLambda (le_compositumField (L := L) hFE g) ψF *
    tateGamma (compositumField E L g)
      (traceAddChar (le_compositumField (L := L) hFE g) ψF)
      s (compositumChar E L χ η g)

/-- Canonical Mackey–Langlands tensor-product twisted `γ`-factor `γ(s, ρ_χ ⊗ ρ_η, ψ_F)`
(`[ALST18, Lemmas 2.4–2.5]`, `[AS26, Lemma 2.6]`):
`∏_{[g] ∈ G_L \ G_F / G_E} λ_{K_g / F}(ψ_F) * γ(s, (^g χ)_{K_g} * η_{K_g}, ψ_{K_g})`.
Each factor's `tateGamma` is validated against `tate_functional_equation` when every compositum
character `compositumChar E L χ η g` is ramified (`IsRamified`), as formally proved for all twists
used in the ratio, equality, and separation theorems. -/
def twistedGammaFactor {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (hFE : F ≤ E) (χ : SmoothChar E) (hFL : F ≤ L) (η : SmoothChar L)
    (ψF : AddChar F ℂ) (s : ℂ) : ℂ :=
  ∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems,
    rawCosetGammaFactor hFE χ hFL η ψF s (Quotient.out q)

end LanglandsConstantAndDoubleCosets

/-! ### 5. General double-coset norm-product and twisted gamma ratio theorem -/

section DoubleCosetRatio

theorem lift_algHom_to_fixingSubgroup {F M : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M] (hFM : F ≤ M)
    (σ : letI := inclusionAlgebra hFM; M →ₐ[F] Qpbar p) :
    ∃ h : F.fixingSubgroup, ∀ y : M, h.1 (y : Qpbar p) = σ y := by
  let _ := inclusionAlgebra hFM
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
  have : IsScalarTower F M (Qpbar p) := inclusionAlgebra_tower hFM
  let ι : M →ₐ[F] Qpbar p := IsScalarTower.toAlgHom F M (Qpbar p)
  let S := (⊤ : IntermediateField F (Qpbar p))
  let eS : S ≃ₐ[F] Qpbar p := IntermediateField.topEquiv
  let ιS : M →ₐ[F] S := eS.symm.toAlgHom.comp ι
  let _ : Algebra M S := ιS.toRingHom.toAlgebra
  let _ : Algebra M (Qpbar p) := σ.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic F S := ⟨fun x => by
    obtain ⟨f, hf0, hfx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) (eS x)
    refine ⟨f, hf0, eS.injective ?_⟩
    rw [map_zero]
    change eS.toAlgHom (Polynomial.aeval x f) = 0
    rw [← Polynomial.aeval_algHom_apply eS.toAlgHom x f]
    exact hfx⟩
  have : IsScalarTower F M S := IsScalarTower.of_algebraMap_eq' ιS.comp_algebraMap.symm
  have : Algebra.IsAlgebraic M S := Algebra.IsAlgebraic.tower_top (K := F) M
  let f_lift : S →ₐ[M] Qpbar p := IsAlgClosed.lift
  let fF : Qpbar p →ₐ[F] Qpbar p :=
    { f_lift.toRingHom.comp eS.symm.toRingHom with
      commutes' := fun k => by
        change f_lift (eS.symm (algebraMap F (Qpbar p) k)) = algebraMap F (Qpbar p) k
        have hk : eS.symm (algebraMap F (Qpbar p) k) = ιS (algebraMap F M k) := by
          rw [AlgEquiv.commutes]
          exact (ιS.commutes k).symm
        rw [hk]
        change f_lift (algebraMap M S (algebraMap F M k)) = _
        rw [f_lift.commutes]
        exact σ.commutes k }
  let ψF : Qpbar p ≃ₐ[F] Qpbar p :=
    AlgEquiv.ofBijective fF (Algebra.IsAlgebraic.algHom_bijective fF)
  let g : GQp p :=
    { ψF.toRingEquiv with
      commutes' := fun q => by
        change ψF (algebraMap F (Qpbar p) (algebraMap ℚ_[p] F q)) = algebraMap ℚ_[p] (Qpbar p) q
        rw [ψF.commutes]
        rfl }
  have hgF : g ∈ F.fixingSubgroup :=
    (F.mem_fixingSubgroup_iff g).mpr fun z hz => ψF.commutes ⟨z, hz⟩
  refine ⟨⟨g, hgF⟩, fun y => ?_⟩
  change f_lift (eS.symm (ι y)) = σ y
  change f_lift (algebraMap M S y) = algebraMap M (Qpbar p) y
  exact f_lift.commutes y

theorem prod_embeddings_mem_field {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (hFE : F ≤ E) (hFL : F ≤ L) (β : E) (α : L) :
    letI := inclusionAlgebra hFL
    haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
    (∏ σ : L →ₐ[F] Qpbar p, ((β : Qpbar p) + σ α)) ∈ E := by
  let _ := inclusionAlgebra hFL
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
  have hmem : (∏ σ : L →ₐ[F] Qpbar p, ((β : Qpbar p) + σ α)) ∈
      fixedField E.fixingSubgroup := by
    rw [mem_fixedField_iff]
    intro k hk
    have hkF : k ∈ F.fixingSubgroup := fixingSubgroup_antitone hFE hk
    have hkβ : k (β : Qpbar p) = (β : Qpbar p) :=
      (E.mem_fixingSubgroup_iff k).mp hk (β : Qpbar p) β.2
    change k (∏ σ : L →ₐ[F] Qpbar p, ((β : Qpbar p) + σ α)) =
      ∏ σ : L →ₐ[F] Qpbar p, ((β : Qpbar p) + σ α)
    rw [map_prod]
    let actEquiv : (L →ₐ[F] Qpbar p) ≃ (L →ₐ[F] Qpbar p) :=
      { toFun := fun σ =>
          { k.toRingEquiv.toRingHom.comp σ.toRingHom with
            commutes' := fun x => by
              change k (σ (algebraMap F L x)) = (x : Qpbar p)
              rw [σ.commutes]
              exact (F.mem_fixingSubgroup_iff k).mp hkF x.1 x.2 }
        invFun := fun σ =>
          { k⁻¹.toRingEquiv.toRingHom.comp σ.toRingHom with
            commutes' := fun x => by
              change k⁻¹ (σ (algebraMap F L x)) = (x : Qpbar p)
              rw [σ.commutes]
              exact (F.mem_fixingSubgroup_iff k⁻¹).mp (F.fixingSubgroup.inv_mem hkF) x.1 x.2 }
        left_inv := fun σ => AlgHom.ext fun y => k.symm_apply_apply (σ y)
        right_inv := fun σ => AlgHom.ext fun y => k.apply_symm_apply (σ y) }
    have hterm : ∀ σ : L →ₐ[F] Qpbar p,
        k ((β : Qpbar p) + σ α) = (β : Qpbar p) + actEquiv σ α := by
      intro σ
      rw [map_add, hkβ]
      rfl
    simp_rw [hterm]
    exact Fintype.prod_equiv actEquiv _ _ (fun _ => rfl)
  rwa [InfiniteGalois.fixedField_fixingSubgroup E] at hmem

theorem prod_embeddings_ne_zero {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (_hFE : F ≤ E) (hFL : F ≤ L) (β : E) (α : L)
    (hne : ∀ g : F.fixingSubgroup, g.1 (β : Qpbar p) + (α : Qpbar p) ≠ 0) :
    letI := inclusionAlgebra hFL
    haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
    (∏ σ : L →ₐ[F] Qpbar p, ((β : Qpbar p) + σ α)) ≠ 0 := by
  let _ := inclusionAlgebra hFL
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
  rw [Finset.prod_ne_zero_iff]
  intro σ _
  obtain ⟨h, hh⟩ := lift_algHom_to_fixingSubgroup hFL σ
  intro h0
  apply hne h⁻¹
  have h1 : h.1 ((h⁻¹ : F.fixingSubgroup).1 (β : Qpbar p) + (α : Qpbar p)) =
      (β : Qpbar p) + σ α := by
    rw [map_add, ← hh α]
    congr 1
    exact h.1.apply_symm_apply (β : Qpbar p)
  apply h.1.injective
  rw [h1, h0, map_zero]

/-- Unit `(-1)^{[L:F]} f_{L/F, α}(-β) = ∏_{σ : L →ₐ[F] Qpbar p} (β + σ(α)) ∈ Eˣ`
(`[AS26, §2.3, p. 10]`). -/
def charpolyEvalUnit {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (hFE : F ≤ E) (hFL : F ≤ L) (β : E) (α : L)
    (hne : ∀ g : F.fixingSubgroup, g.1 (β : Qpbar p) + (α : Qpbar p) ≠ 0) : Eˣ :=
  letI := inclusionAlgebra hFL
  haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
  Units.mk0
    ⟨∏ σ : L →ₐ[F] Qpbar p, ((β : Qpbar p) + σ α),
      prod_embeddings_mem_field hFE hFL β α⟩
    (fun h0 => prod_embeddings_ne_zero hFE hFL β α hne (congrArg Subtype.val h0))

@[simp]
theorem val_charpolyEvalUnit {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (hFE : F ≤ E) (hFL : F ≤ L) (β : E) (α : L)
    (hne : ∀ g : F.fixingSubgroup, g.1 (β : Qpbar p) + (α : Qpbar p) ≠ 0) :
    letI := inclusionAlgebra hFL
    haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
    (((charpolyEvalUnit hFE hFL β α hne : Eˣ) : E) : Qpbar p) =
      ∏ σ : L →ₐ[F] Qpbar p, ((β : Qpbar p) + σ α) := rfl

/-- General double-coset norm-product identity (`[Adr23, after (4.3)]`, `[AS26, Proposition 2.7]`),
valid for **arbitrary** finite extensions `E / F` and `L / F` inside `Qpbar p` (requiring no
total-ramification hypothesis on `E / F`):
`∏_{[g] ∈ G_L \ G_F / G_E} (^g χ)_{K_g}(g(β) + α) = χ(∏_{σ : L →ₐ[F] Qpbar p} (β + σ(α)))`. -/
theorem prod_conjPullbackChar_eq_charpolyEvalUnit
    {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (hFE : F ≤ E) (hFL : F ≤ L) (χ : SmoothChar E) (β : E) (α : L)
    (hne : ∀ g : F.fixingSubgroup, g.1 (β : Qpbar p) + (α : Qpbar p) ≠ 0) :
    (∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems,
      let g := Quotient.out q
      let c_g : compositumField E L g :=
        IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom β) +
          IntermediateField.inclusion le_sup_right α
      have hc_ne : c_g ≠ 0 := fun h0 => hne g (congrArg Subtype.val h0)
      (conjPullbackChar E L χ g).toHom (Units.mk0 c_g hc_ne)) =
      χ.toHom (charpolyEvalUnit hFE hFL β α hne) := by
  let _ : Fintype (DoubleCosetQuot F E L) := fintypeDoubleCosetQuot hFE L
  let _ := inclusionAlgebra hFL
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
  let dcOfEmb (σ : L →ₐ[F] Qpbar p) : DoubleCosetQuot F E L :=
    ⟦(lift_algHom_to_fixingSubgroup hFL σ).choose⁻¹⟧
  have hdcOfEmb_eq : ∀ (σ : L →ₐ[F] Qpbar p) (h : F.fixingSubgroup),
      (∀ y : L, h.1 (y : Qpbar p) = σ y) → dcOfEmb σ = ⟦h⁻¹⟧ := by
    intro σ h hh
    let h₀ := (lift_algHom_to_fixingSubgroup hFL σ).choose
    have hh₀ := (lift_algHom_to_fixingSubgroup hFL σ).choose_spec
    apply Quotient.sound
    have huL : h.1⁻¹ * h₀.1 ∈ L.fixingSubgroup := by
      rw [L.mem_fixingSubgroup_iff]
      intro y hy
      change h.1⁻¹ (h₀.1 y) = y
      rw [hh₀ ⟨y, hy⟩, ← hh ⟨y, hy⟩]
      exact h.1.symm_apply_apply y
    refine ⟨h.1⁻¹ * h₀.1, 1, huL, E.fixingSubgroup.one_mem, ?_⟩
    change h.1⁻¹ = (h.1⁻¹ * h₀.1) * h₀.1⁻¹ * 1
    group
  have hfactor : ∀ q : DoubleCosetQuot F E L,
      (let g := Quotient.out q
       let c_g : compositumField E L g :=
         IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom β) +
           IntermediateField.inclusion le_sup_right α
       have hc_ne : c_g ≠ 0 := fun h0 => hne g (congrArg Subtype.val h0)
       (((Units.map (equivMap E g.1.toAlgHom).symm.toRingHom.toMonoidHom
         (normUnitsHom le_sup_left (Units.mk0 c_g hc_ne)) : Eˣ) : E) : Qpbar p)) =
        ∏ σ ∈ Finset.univ.filter (fun σ : L →ₐ[F] Qpbar p => dcOfEmb σ = q),
          ((β : Qpbar p) + σ α) := by
    intro q
    set g : F.fixingSubgroup := Quotient.out q
    have hq_out : (⟦g⟧ : DoubleCosetQuot F E L) = q := Quotient.out_eq q
    let Eg : IntermediateField ℚ_[p] (Qpbar p) := conjField E g
    let Kg : IntermediateField ℚ_[p] (Qpbar p) := compositumField E L g
    let _ := inclusionAlgebra (le_sup_left : Eg ≤ Kg)
    have : FiniteDimensional Eg Kg := Module.Finite.of_restrictScalars_finite ℚ_[p] Eg Kg
    have : CharZero Eg := charZero p Eg
    have : Algebra.IsSeparable Eg Kg := Algebra.IsSeparable.of_integral Eg Kg
    have : IsScalarTower Eg Kg (Qpbar p) := inclusionAlgebra_tower (le_sup_left : Eg ≤ Kg)
    let c_g : Kg :=
      IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom β) +
        IntermediateField.inclusion le_sup_right α
    have hc_ne : c_g ≠ 0 := fun h0 => hne g (congrArg Subtype.val h0)
    have hnorm_emb :
        (((Units.map (equivMap E g.1.toAlgHom).symm.toRingHom.toMonoidHom
          (normUnitsHom le_sup_left (Units.mk0 c_g hc_ne)) : Eˣ) : E) : Qpbar p) =
          g.1⁻¹ (algebraMap Eg (Qpbar p) (Algebra.norm Eg c_g)) := by
      set w : Eg := Algebra.norm Eg c_g
      obtain ⟨x, hx, hwx⟩ := w.2
      have hw_eq : w = equivMap E g.1.toAlgHom ⟨x, hx⟩ := by ext; exact hwx.symm
      change (((equivMap E g.1.toAlgHom).symm w : E) : Qpbar p) = g.1⁻¹ (w : Qpbar p)
      rw [hw_eq, AlgEquiv.symm_apply_apply]
      change x = g.1⁻¹ (g.1 x)
      exact (g.1.symm_apply_apply x).symm
    rw [hnorm_emb, Algebra.norm_eq_prod_embeddings Eg (Qpbar p) c_g, map_prod]
    let res_g (τ : Kg →ₐ[Eg] Qpbar p) : L →ₐ[F] Qpbar p :=
      { toFun := fun y => g.1⁻¹ (τ (IntermediateField.inclusion le_sup_right y))
        map_one' := by simp
        map_mul' := fun x y => by simp
        map_zero' := by simp
        map_add' := fun x y => by simp
        commutes' := fun x => by
          have hx_eq : IntermediateField.inclusion (le_sup_right : L ≤ Kg) (algebraMap F L x) =
              algebraMap Eg Kg (IntermediateField.inclusion (le_conjField hFE g) x) := by
            apply Subtype.ext; rfl
          rw [hx_eq, τ.commutes]
          change g.1⁻¹ (x : Qpbar p) = (x : Qpbar p)
          exact (F.mem_fixingSubgroup_iff g.1⁻¹).mp (F.fixingSubgroup.inv_mem g.2) x.1 x.2 }
    refine Finset.prod_bij (fun τ _ => res_g τ) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨v, hv⟩ := lift_algHom_to_fixingSubgroup (le_sup_left : Eg ≤ Kg) τ
      have hvF : v.1 ∈ F.fixingSubgroup :=
        fixingSubgroup_antitone (le_conjField hFE g) v.2
      let h_sub : F.fixingSubgroup := ⟨g.1⁻¹ * v.1,
        F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem g.2) hvF⟩
      rw [hdcOfEmb_eq (res_g τ) h_sub (fun y => by
        change (g.1⁻¹ * v.1) • (y : Qpbar p) = g.1⁻¹ (τ (IntermediateField.inclusion le_sup_right y))
        rw [mul_smul, ← hv (IntermediateField.inclusion le_sup_right y)]
        rfl), ← hq_out]
      apply Quotient.sound
      have hkE : g.1⁻¹ * v.1 * g.1 ∈ E.fixingSubgroup := by
        rw [E.mem_fixingSubgroup_iff]
        intro z hz
        have hgz : g.1 z ∈ Eg := ⟨z, hz, rfl⟩
        have hv_gz : v.1 (g.1 z) = g.1 z :=
          (Eg.mem_fixingSubgroup_iff v.1).mp v.2 (g.1 z) hgz
        change (g.1⁻¹ * v.1 * g.1) • z = z
        rw [mul_assoc, mul_smul, mul_smul]
        change g.1⁻¹ (v.1 (g.1 z)) = z
        rw [hv_gz]
        exact g.1.symm_apply_apply z
      refine ⟨1, g.1⁻¹ * v.1 * g.1, L.fixingSubgroup.one_mem, hkE, ?_⟩
      change g.1 = 1 * (g.1⁻¹ * v.1)⁻¹ * (g.1⁻¹ * v.1 * g.1)
      group
    · intro τ₁ _ τ₂ _ h12
      let M_eq : IntermediateField ℚ_[p] Kg :=
        { carrier := { w : Kg | τ₁ w = τ₂ w }
          add_mem' := fun {a b} ha hb => by change τ₁ (a + b) = τ₂ (a + b); rw [map_add, map_add, ha, hb]
          mul_mem' := fun {a b} ha hb => by change τ₁ (a * b) = τ₂ (a * b); rw [map_mul, map_mul, ha, hb]
          inv_mem' := fun {a} ha => by change τ₁ a⁻¹ = τ₂ a⁻¹; rw [map_inv₀, map_inv₀, ha]
          algebraMap_mem' := fun q => by
            have hq : algebraMap ℚ_[p] Kg q = algebraMap Eg Kg (algebraMap ℚ_[p] Eg q) := rfl
            change τ₁ (algebraMap ℚ_[p] Kg q) = τ₂ (algebraMap ℚ_[p] Kg q)
            rw [hq, τ₁.commutes, τ₂.commutes] }
      let M_sub : IntermediateField ℚ_[p] (Qpbar p) := M_eq.map (Kg.val)
      have hEg_le : Eg ≤ M_sub := by
        intro z hz
        refine ⟨⟨z, (le_sup_left : Eg ≤ Kg) hz⟩, ?_, rfl⟩
        change τ₁ (algebraMap Eg Kg ⟨z, hz⟩) = τ₂ (algebraMap Eg Kg ⟨z, hz⟩)
        rw [τ₁.commutes, τ₂.commutes]
      have hL_le : L ≤ M_sub := by
        intro y hy
        refine ⟨⟨y, (le_sup_right : L ≤ Kg) hy⟩, ?_, rfl⟩
        have hres := AlgHom.congr_fun h12 ⟨y, hy⟩
        exact g.1⁻¹.injective hres
      have hKg_le : Kg ≤ M_sub := sup_le hEg_le hL_le
      ext w
      obtain ⟨w', hw', hw_eq⟩ := hKg_le w.2
      have hww' : w' = w := Subtype.ext hw_eq
      rw [← hww']
      exact hw'
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨h, hh⟩ := lift_algHom_to_fixingSubgroup hFL σ
      have hcoset : (⟦h⁻¹⟧ : DoubleCosetQuot F E L) = ⟦g⟧ := by
        rw [← hdcOfEmb_eq σ h hh, hσ.2, hq_out]
      obtain ⟨hL, hE, hhL, hhE, hrel⟩ := Quotient.exact hcoset
      let v : GQp p := g.1 * hE * g.1⁻¹
      have hv_Eg : v ∈ Eg.fixingSubgroup := by
        rw [Eg.mem_fixingSubgroup_iff]
        rintro _ ⟨z, hz, rfl⟩
        have hzE : hE z = z := (E.mem_fixingSubgroup_iff hE).mp hhE z hz
        change (g.1 * hE * g.1⁻¹) • (g.1 z) = g.1 z
        have hcancel : (g.1 * hE * g.1⁻¹) • (g.1 • z) = (g.1 * hE) • z := by
          rw [← mul_smul]; congr 1; group
        change (g.1 * hE * g.1⁻¹) • (g.1 • z) = g.1 • z
        rw [hcancel, mul_smul, show hE • z = hE z from rfl, hzE]
      let τ : Kg →ₐ[Eg] Qpbar p :=
        { toFun := fun w => v (w : Qpbar p)
          map_one' := map_one v
          map_mul' := fun x y => map_mul v (x : Qpbar p) (y : Qpbar p)
          map_zero' := map_zero v
          map_add' := fun x y => map_add v (x : Qpbar p) (y : Qpbar p)
          commutes' := fun a => (Eg.mem_fixingSubgroup_iff v).mp hv_Eg a.1 a.2 }
      refine ⟨τ, Finset.mem_univ _, AlgHom.ext fun y => ?_⟩
      change g.1⁻¹ (v (y : Qpbar p)) = σ y
      rw [← hh y]
      have hyL : hL (y : Qpbar p) = (y : Qpbar p) :=
        (L.mem_fixingSubgroup_iff hL).mp hhL y.1 y.2
      have hh_eq : h.1 = g.1⁻¹ * v * hL := by
        dsimp [v]
        have h1 : g.1⁻¹ * (g.1 * hE * g.1⁻¹) * hL = hE * g.1⁻¹ * hL := by group
        rw [h1]
        have h2 : h.1 = hE * (hL * (h⁻¹ : F.fixingSubgroup).1 * hE)⁻¹ * hL := by
          change h.1 = hE * (hL * h.1⁻¹ * hE)⁻¹ * hL
          group
        rw [h2, ← hrel]
      calc
        g.1⁻¹ (v (y : Qpbar p)) = g.1⁻¹ (v (hL (y : Qpbar p))) := by rw [hyL]
        _ = (g.1⁻¹ * v * hL) • (y : Qpbar p) := by rw [mul_assoc, mul_smul, mul_smul]; rfl
        _ = h.1 (y : Qpbar p) := by rw [← hh_eq]; rfl
    · intro τ _
      dsimp [c_g, res_g]
      rw [map_add, map_add]
      congr 1
      have hcomm : τ (IntermediateField.inclusion (le_sup_left : Eg ≤ Kg)
          (equivMap E g.1.toAlgHom β)) = g.1 (β : Qpbar p) :=
        τ.commutes (equivMap E g.1.toAlgHom β)
      rw [hcomm]
      exact g.1.symm_apply_apply (β : Qpbar p)
  let unitAt (q : DoubleCosetQuot F E L) : Eˣ :=
    let g := Quotient.out q
    let c_g : compositumField E L g :=
      IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom β) +
        IntermediateField.inclusion le_sup_right α
    have hc_ne : c_g ≠ 0 := fun h0 => hne g (congrArg Subtype.val h0)
    Units.map (equivMap E g.1.toAlgHom).symm.toRingHom.toMonoidHom
      (normUnitsHom le_sup_left (Units.mk0 c_g hc_ne))
  have hterm_eq : ∀ q : DoubleCosetQuot F E L,
      (let g := Quotient.out q
       let c_g : compositumField E L g :=
         IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom β) +
           IntermediateField.inclusion le_sup_right α
       have hc_ne : c_g ≠ 0 := fun h0 => hne g (congrArg Subtype.val h0)
       (conjPullbackChar E L χ g).toHom (Units.mk0 c_g hc_ne)) = χ.toHom (unitAt q) :=
    fun _ => rfl
  simp_rw [hterm_eq, ← map_prod]
  congr 1
  apply Units.ext
  apply Subtype.ext
  rw [val_charpolyEvalUnit]
  have hcoe_prod :
      (((∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems, unitAt q : Eˣ) : E) : Qpbar p) =
        ∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems, (((unitAt q : Eˣ) : E) : Qpbar p) := by
    change (E.val.toMonoidHom.comp (Units.coeHom E))
        (∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems, unitAt q) = _
    exact map_prod (E.val.toMonoidHom.comp (Units.coeHom E)) unitAt _
  rw [hcoe_prod, Finset.prod_congr rfl (fun q _ => hfactor q)]
  exact Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)
    (fun σ : L →ₐ[F] Qpbar p => (β : Qpbar p) + σ α)

private theorem compositum_agree_of_base_agree
    {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (_hFE : F ≤ E) {χ₁ χ₂ : SmoothChar E} {nE : ℕ} (hnE : 1 ≤ nE)
    (hagree : ∀ u : Eˣ, (u : E) - 1 ∈ idealPow E ((((nE + 1) / 2 : ℕ) : ℤ)) →
      χ₁.toHom u = χ₂.toHom u)
    (η : SmoothChar L) (g : F.fixingSubgroup) {N_g : ℕ}
    (hle_Ng : ramIdxRel (le_sup_left : conjField E g ≤ compositumField E L g) * nE ≤ N_g) :
    ∀ u : (compositumField E L g)ˣ,
      (u : compositumField E L g) - 1 ∈ idealPow (compositumField E L g) ((((N_g + 1) / 2 : ℕ) : ℤ)) →
      (compositumChar E L χ₁ η g).toHom u = (compositumChar E L χ₂ η g).toHom u := by
  let Eg := conjField E g
  let Kg := compositumField E L g
  let e_g : ℕ := ramIdxRel (le_sup_left : Eg ≤ Kg)
  intro u hu_Ng
  have hdiv_le : ((e_g * nE + 1) / 2 : ℕ) ≤ (N_g + 1) / 2 :=
    Nat.div_le_div_right (Nat.add_le_add_right hle_Ng 1)
  have hu : (u : Kg) - 1 ∈ idealPow Kg ((((e_g * nE + 1) / 2 : ℕ) : ℤ)) :=
    idealPow_antitone Kg (Int.ofNat_le.mpr hdiv_le) hu_Ng
  have he_pos : 0 < e_g := ramIdxRel_pos le_sup_left
  have hu1 : (u : Kg) - 1 ∈ idealPow Kg 1 := by
    refine idealPow_antitone Kg ?_ hu
    have h1 : 1 ≤ (e_g * nE + 1) / 2 := by
      have : 1 ≤ e_g * nE := Nat.mul_pos he_pos (by omega)
      omega
    exact_mod_cast h1
  dsimp [compositumChar]
  change (conjPullbackChar E L χ₁ g).toHom u * (η.normPullback le_sup_right).toHom u =
    (conjPullbackChar E L χ₂ g).toHom u * (η.normPullback le_sup_right).toHom u
  congr 1
  let _ := inclusionAlgebra (le_sup_left : Eg ≤ Kg)
  set w_Eg : Egˣ := normUnitsHom le_sup_left u
  set w_E : Eˣ := Units.map (equivMap E g.1.toAlgHom).symm.toRingHom.toMonoidHom w_Eg
  change χ₁.toHom w_E = χ₂.toHom w_E
  apply hagree
  have hw_sub : (w_E : E) - 1 = (equivMap E g.1.toAlgHom).symm ((w_Eg : Eg) - 1) := by
    rw [map_sub, map_one]; rfl
  rw [hw_sub, mem_idealPow_map_algEquiv]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (nE + 1) / 2 = k + 1 := ⟨(nE + 1) / 2 - 1, by omega⟩
  rw [hk, Nat.cast_add, Nat.cast_one, mem_idealPow_succ_iff_lt Eg]
  have hy_norm : ‖(u : Kg) - 1‖ ≤ unifNorm Kg ^ ((((e_g * nE + 1) / 2 : ℕ) : ℤ)) :=
    (mem_idealPow_iff Kg).mp hu
  have hy_le1 : ‖(u : Kg) - 1‖ ≤ 1 := ((mem_idealPow_one_iff Kg).mp hu1).le
  have h1 := (norm_algebraNorm_one_add_approx (le_sup_left : Eg ≤ Kg) ((u : Kg) - 1) hy_le1).1
  have hy_u : (u : Kg) = 1 + ((u : Kg) - 1) := by ring
  have hw_val : (w_Eg : Eg) = Algebra.norm Eg (u : Kg) := rfl
  rw [hw_val, hy_u]
  have hineq_exp : e_g * k < (e_g * nE + 1) / 2 := by
    have h2k : 2 * k + 2 ≤ nE + 1 := by
      have := Nat.mul_div_le (nE + 1) 2
      omega
    have h2k' : 2 * k + 1 ≤ nE := by omega
    have hmul : 2 * (e_g * k) + e_g ≤ e_g * nE :=
      (by ring : 2 * (e_g * k) + e_g = e_g * (2 * k + 1)).trans_le (Nat.mul_le_mul_left e_g h2k')
    have hpos' : 1 ≤ e_g := he_pos
    omega
  have hlt_pow : unifNorm Kg ^ ((((e_g * nE + 1) / 2 : ℕ) : ℤ)) <
      unifNorm Kg ^ ((e_g * k : ℕ) : ℤ) := by
    have hnot : ¬ (unifNorm Kg ^ ((e_g * k : ℕ) : ℤ) ≤
        unifNorm Kg ^ ((((e_g * nE + 1) / 2 : ℕ) : ℤ))) := by
      rw [zpow_unifNorm_anti_iff Kg]
      exact_mod_cast not_le.mpr hineq_exp
    exact lt_of_not_ge hnot
  have heq_pow : unifNorm Kg ^ ((e_g * k : ℕ) : ℤ) = unifNorm Eg ^ (k : ℤ) := by
    have hc : ((e_g * k : ℕ) : ℤ) = (ramIdxRel (le_sup_left : Eg ≤ Kg) : ℤ) * (k : ℤ) :=
      Nat.cast_mul _ _
    rw [hc, unifNorm_zpow_ramIdxRel_mul le_sup_left]
  exact lt_of_le_of_lt (h1.trans hy_norm) (hlt_pow.trans_eq heq_pow)

private theorem cancel_unit_factor_and_scale
    (a₁ a₂ b : ℂˣ) (lam gam₁ gam₂ : ℂ)
    (h : ((a₁ * b : ℂˣ) : ℂ) * gam₁ = ((a₂ * b : ℂˣ) : ℂ) * gam₂) :
    ((a₁ : ℂˣ) : ℂ) * (lam * gam₁) = ((a₂ : ℂˣ) : ℂ) * (lam * gam₂) := by
  rw [Units.val_mul, Units.val_mul] at h
  have h' : ((a₁ : ℂˣ) : ℂ) * gam₁ = ((a₂ : ℂˣ) : ℂ) * gam₂ := by
    apply mul_left_cancel₀ (Units.ne_zero b)
    calc
      ((b : ℂˣ) : ℂ) * (((a₁ : ℂˣ) : ℂ) * gam₁)
        = (((a₁ : ℂˣ) : ℂ) * ((b : ℂˣ) : ℂ)) * gam₁ := by ring
      _ = (((a₂ : ℂˣ) : ℂ) * ((b : ℂˣ) : ℂ)) * gam₂ := h
      _ = ((b : ℂˣ) : ℂ) * (((a₂ : ℂˣ) : ℂ) * gam₂) := by ring
  calc
    ((a₁ : ℂˣ) : ℂ) * (lam * gam₁) = lam * (((a₁ : ℂˣ) : ℂ) * gam₁) := by ring
    _ = lam * (((a₂ : ℂˣ) : ℂ) * gam₂) := by rw [h']
    _ = ((a₂ : ℂˣ) : ℂ) * (lam * gam₂) := by ring

/-- General twisted `γ`-factor non-vanishing and ratio theorem for depth-`0` twists `η`
(`η` trivial on `U_L^{0+} = 1 + 𝒫_L^1`):
for **any** tamely ramified `E / F` and `L / F` (`e(E | F) < p`, `e(L | F) < p`, `p ≠ 2`),
if `χ₁, χ₂ : SmoothChar E` share a representative `β` at integer depth `n_E ≥ 1` and agree on
`1 + 𝒫_E^{\lceil n_E / 2 \rceil}`, then
`χ₁(β)^{[L:F]} * γ(s, ρ_{χ₁} ⊗ ρ_η, ψ_F) = χ₂(β)^{[L:F]} * γ(s, ρ_{χ₂} ⊗ ρ_η, ψ_F)`
with both twisted `γ`-factors non-zero. -/
theorem twistedGammaFactor_ratio_of_triv_proP
    {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (hp2 : p ≠ 2) (hFE : F ≤ E) (hFL : F ≤ L)
    (heE : ramIdxRel hFE < p) (heL : ramIdxRel hFL < p)
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF)
    {χ₁ χ₂ : SmoothChar E} {nE : ℕ} {β : Eˣ}
    (hrep₁ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₁ nE β)
    (hrep₂ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₂ nE β)
    (hagree : ∀ u : Eˣ, (u : E) - 1 ∈ idealPow E ((((nE + 1) / 2 : ℕ) : ℤ)) →
      χ₁.toHom u = χ₂.toHom u)
    {η : SmoothChar L}
    (htriv_η : ∀ u : Lˣ, (u : L) - 1 ∈ idealPow L 1 → η.toHom u = 1)
    (s : ℂ) :
    twistedGammaFactor hFE χ₁ hFL η ψF s ≠ 0 ∧
      twistedGammaFactor hFE χ₂ hFL η ψF s ≠ 0 ∧
      (((χ₁.toHom β ^ (let _ := inclusionAlgebra hFL; Module.finrank F L) : ℂˣ) : ℂ) *
        twistedGammaFactor hFE χ₁ hFL η ψF s =
      ((χ₂.toHom β ^ (let _ := inclusionAlgebra hFL; Module.finrank F L) : ℂˣ) : ℂ) *
        twistedGammaFactor hFE χ₂ hFL η ψF s) := by
  let _ : Fintype (DoubleCosetQuot F E L) := fintypeDoubleCosetQuot hFE L
  unfold twistedGammaFactor
  have htE : IsTamelyRamified hFE := by
    intro hd; have := Nat.le_of_dvd (ramIdxRel_pos hFE) hd; omega
  have hcoset : ∀ q : DoubleCosetQuot F E L,
      let g := Quotient.out q
      let c_g : compositumField E L g :=
        IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom (β : E)) +
          IntermediateField.inclusion le_sup_right (0 : L)
      ∃ hc_ne : c_g ≠ 0,
        rawCosetGammaFactor hFE χ₁ hFL η ψF s g ≠ 0 ∧
        rawCosetGammaFactor hFE χ₂ hFL η ψF s g ≠ 0 ∧
        (((conjPullbackChar E L χ₁ g).toHom (Units.mk0 c_g hc_ne) : ℂˣ) : ℂ) *
          rawCosetGammaFactor hFE χ₁ hFL η ψF s g =
        (((conjPullbackChar E L χ₂ g).toHom (Units.mk0 c_g hc_ne) : ℂˣ) : ℂ) *
          rawCosetGammaFactor hFE χ₂ hFL η ψF s g := by
    intro q
    set g := Quotient.out q
    let Eg := conjField E g
    let Kg := compositumField E L g
    have heEg : ramIdxRel (le_conjField hFE g) < p := by
      rw [← ramIdxRel_eq_of_algEquiv hFE (le_conjField hFE g) (equivMap E g.1.toAlgHom)]
      exact heE
    obtain ⟨ht_EgKg, _, ht_FKg⟩ :=
      isTamelyRamified_compositum_of_lt (le_conjField hFE g) hFL heEg heL
    have ht_FEg : IsTamelyRamified (le_conjField hFE g) := by
      intro hd; have := Nat.le_of_dvd (ramIdxRel_pos _) hd; omega
    have hψEg : IsLevelOneChar Eg (traceAddChar (le_conjField hFE g) ψF) :=
      isLevelOneChar_traceAddChar _ ht_FEg hψF
    have hψKg : IsLevelOneChar Kg (traceAddChar (le_compositumField (L := L) hFE g) ψF) :=
      isLevelOneChar_traceAddChar _ ht_FKg hψF
    have hψ_tr_Eg : ∀ x : E,
        traceAddChar (le_conjField hFE g) ψF (equivMap E g.1.toAlgHom x) =
          traceAddChar hFE ψF x := by
      intro x
      let _ := inclusionAlgebra hFE
      let _ := inclusionAlgebra (le_conjField hFE g)
      let σF : E ≃ₐ[F] Eg :=
        { (equivMap E g.1.toAlgHom).toRingEquiv with
          commutes' := fun a => by
            ext; exact (F.mem_fixingSubgroup_iff g.1).mp g.2 a.1 a.2 }
      change ψF (Algebra.trace F Eg (σF x)) = ψF (Algebra.trace F E x)
      rw [Algebra.trace_eq_of_algEquiv σF x]
    have hψ_tower : traceAddChar (le_sup_left : Eg ≤ Kg) (traceAddChar (le_conjField hFE g) ψF) =
        traceAddChar (le_compositumField (L := L) hFE g) ψF :=
      traceAddChar_trans (le_conjField hFE g) le_sup_left ψF
    let β_Kg : Kgˣ :=
      Units.map (IntermediateField.inclusion (le_sup_left : Eg ≤ Kg)).toRingHom.toMonoidHom
        (Units.map (equivMap E g.1.toAlgHom).toRingHom.toMonoidHom β)
    have hrep_Kg₁ : RepresentsAtIntDepth Kg (traceAddChar (le_compositumField (L := L) hFE g) ψF)
        (conjPullbackChar E L χ₁ g) (ramIdxRel (le_sup_left : Eg ≤ Kg) * nE) β_Kg := by
      rw [← hψ_tower]
      exact (hrep₁.mapEquiv (equivMap E g.1.toAlgHom) hψ_tr_Eg).normPullback le_sup_left ht_EgKg hψEg
    have hrep_Kg₂ : RepresentsAtIntDepth Kg (traceAddChar (le_compositumField (L := L) hFE g) ψF)
        (conjPullbackChar E L χ₂ g) (ramIdxRel (le_sup_left : Eg ≤ Kg) * nE) β_Kg := by
      rw [← hψ_tower]
      exact (hrep₂.mapEquiv (equivMap E g.1.toAlgHom) hψ_tr_Eg).normPullback le_sup_left ht_EgKg hψEg
    have htriv_ηKg : ∀ u : Kgˣ, (u : Kg) - 1 ∈ idealPow Kg 1 →
        (η.normPullback (le_sup_right : L ≤ Kg)).toHom u = 1 := by
      intro u hu
      apply htriv_η (normUnitsHom le_sup_right u)
      have hu_p : u ∈ proPUnits Kg := (mem_idealPow_one_iff Kg).mp hu
      exact (mem_idealPow_one_iff L).mpr (norm_map_mem_proPUnits le_sup_right hu_p)
    have hrep_θ₁ := representsAtIntDepth_mul_of_triv_proP Kg hrep_Kg₁ htriv_ηKg
    have hrep_θ₂ := representsAtIntDepth_mul_of_triv_proP Kg hrep_Kg₂ htriv_ηKg
    let c_g : Kg :=
      IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom (β : E)) +
        IntermediateField.inclusion le_sup_right (0 : L)
    have hc_eq : c_g = (β_Kg : Kg) := by
      change _ + (0 : Kg) = _
      rw [add_zero]; rfl
    have hc_ne : c_g ≠ 0 := by rw [hc_eq]; exact β_Kg.ne_zero
    have hmk_eq : Units.mk0 c_g hc_ne = β_Kg := by apply Units.ext; exact hc_eq
    refine ⟨hc_ne, ?_, ?_, ?_⟩
    · dsimp [rawCosetGammaFactor, compositumChar]
      rw [tateGamma_of_isRamified Kg _ s (RepresentsAtIntDepth.isRamified Kg hrep_θ₁)]
      exact mul_ne_zero (tameLanglandsLambda_ne_zero hp2 _ ht_FKg hψF)
        (tateGammaRam_ne_zero Kg hψKg _ (RepresentsAtIntDepth.isRamified Kg hrep_θ₁))
    · dsimp [rawCosetGammaFactor, compositumChar]
      rw [tateGamma_of_isRamified Kg _ s (RepresentsAtIntDepth.isRamified Kg hrep_θ₂)]
      exact mul_ne_zero (tameLanglandsLambda_ne_zero hp2 _ ht_FKg hψF)
        (tateGammaRam_ne_zero Kg hψKg _ (RepresentsAtIntDepth.isRamified Kg hrep_θ₂))
    · let e_g : ℕ := ramIdxRel (le_sup_left : Eg ≤ Kg)
      have hagree_θ : ∀ u : Kgˣ,
          (u : Kg) - 1 ∈ idealPow Kg ((((e_g * nE + 1) / 2 : ℕ) : ℤ)) →
          (compositumChar E L χ₁ η g).toHom u = (compositumChar E L χ₂ η g).toHom u := by
        intro u hu
        have he_pos : 0 < e_g := ramIdxRel_pos le_sup_left
        have hnE_pos : 1 ≤ nE := hrep₁.1
        have hu1 : (u : Kg) - 1 ∈ idealPow Kg 1 := by
          refine idealPow_antitone Kg ?_ hu
          have h1 : 1 ≤ (e_g * nE + 1) / 2 := by
            have : 1 ≤ e_g * nE := Nat.mul_pos he_pos (by omega)
            omega
          exact_mod_cast h1
        dsimp [compositumChar]
        change (conjPullbackChar E L χ₁ g).toHom u * (η.normPullback le_sup_right).toHom u =
          (conjPullbackChar E L χ₂ g).toHom u * (η.normPullback le_sup_right).toHom u
        congr 1
        let _ := inclusionAlgebra (le_sup_left : Eg ≤ Kg)
        set w_Eg : Egˣ := normUnitsHom le_sup_left u
        set w_E : Eˣ := Units.map (equivMap E g.1.toAlgHom).symm.toRingHom.toMonoidHom w_Eg
        change χ₁.toHom w_E = χ₂.toHom w_E
        apply hagree
        have hw_sub : (w_E : E) - 1 = (equivMap E g.1.toAlgHom).symm ((w_Eg : Eg) - 1) := by
          rw [map_sub, map_one]; rfl
        rw [hw_sub, mem_idealPow_map_algEquiv]
        obtain ⟨k, hk⟩ : ∃ k : ℕ, (nE + 1) / 2 = k + 1 := ⟨(nE + 1) / 2 - 1, by omega⟩
        rw [hk, Nat.cast_add, Nat.cast_one, mem_idealPow_succ_iff_lt Eg]
        have hy_norm : ‖(u : Kg) - 1‖ ≤ unifNorm Kg ^ ((((e_g * nE + 1) / 2 : ℕ) : ℤ)) :=
          (mem_idealPow_iff Kg).mp hu
        have hy_le1 : ‖(u : Kg) - 1‖ ≤ 1 := ((mem_idealPow_one_iff Kg).mp hu1).le
        have h1 := (norm_algebraNorm_one_add_approx (le_sup_left : Eg ≤ Kg) ((u : Kg) - 1) hy_le1).1
        have hy_u : (u : Kg) = 1 + ((u : Kg) - 1) := by ring
        have hw_val : (w_Eg : Eg) = Algebra.norm Eg (u : Kg) := rfl
        rw [hw_val, hy_u]
        have hineq_exp : e_g * k < (e_g * nE + 1) / 2 := by
          have h2k : 2 * k + 2 ≤ nE + 1 := by
            have := Nat.mul_div_le (nE + 1) 2
            omega
          have h2k' : 2 * k + 1 ≤ nE := by omega
          have hmul : 2 * (e_g * k) + e_g ≤ e_g * nE := (by ring : 2 * (e_g * k) + e_g = e_g * (2 * k + 1)).trans_le (Nat.mul_le_mul_left e_g h2k')
          have hpos' : 1 ≤ e_g := he_pos
          omega
        have hlt_pow : unifNorm Kg ^ ((((e_g * nE + 1) / 2 : ℕ) : ℤ)) <
            unifNorm Kg ^ ((e_g * k : ℕ) : ℤ) := by
          have hnot : ¬ (unifNorm Kg ^ ((e_g * k : ℕ) : ℤ) ≤
              unifNorm Kg ^ ((((e_g * nE + 1) / 2 : ℕ) : ℤ))) := by
            rw [zpow_unifNorm_anti_iff Kg]
            exact_mod_cast not_le.mpr hineq_exp
          exact lt_of_not_ge hnot
        have heq_pow : unifNorm Kg ^ ((e_g * k : ℕ) : ℤ) = unifNorm Eg ^ (k : ℤ) := by
          have hc : ((e_g * k : ℕ) : ℤ) = (ramIdxRel (le_sup_left : Eg ≤ Kg) : ℤ) * (k : ℤ) :=
            Nat.cast_mul _ _
          rw [hc, unifNorm_zpow_ramIdxRel_mul le_sup_left]
        exact lt_of_le_of_lt (h1.trans hy_norm) (hlt_pow.trans_eq heq_pow)
      dsimp [rawCosetGammaFactor, compositumChar]
      rw [hmk_eq, tateGamma_of_isRamified Kg _ s (RepresentsAtIntDepth.isRamified Kg hrep_θ₁),
        tateGamma_of_isRamified Kg _ s (RepresentsAtIntDepth.isRamified Kg hrep_θ₂)]
      have hrat := tateGammaRam_mul_rep_eq_of_agree Kg hψKg (Units.mk0 ((resCard Kg : ℂ) ^ (-s)) (by rw [Complex.cpow_def_of_ne_zero (resCard_ne_zero Kg)]; exact Complex.exp_ne_zero _)) hrep_θ₁ hrep_θ₂ hagree_θ
      exact cancel_unit_factor_and_scale
        ((conjPullbackChar E L χ₁ g).toHom β_Kg)
        ((conjPullbackChar E L χ₂ g).toHom β_Kg)
        ((η.normPullback le_sup_right).toHom β_Kg)
        (tameLanglandsLambda (le_compositumField (L := L) hFE g) ψF)
        _ _ hrat
  refine ⟨Finset.prod_ne_zero_iff.mpr fun q _ => (hcoset q).choose_spec.1,
    Finset.prod_ne_zero_iff.mpr fun q _ => (hcoset q).choose_spec.2.1, ?_⟩
  have hne0 : ∀ g : F.fixingSubgroup, g.1 ((β : E) : Qpbar p) + ((0 : L) : Qpbar p) ≠ 0 := by
    intro g
    rw [ZeroMemClass.coe_zero, add_zero]
    intro h0
    apply β.ne_zero
    apply Subtype.ext
    exact g.1.injective (h0.trans (map_zero g.1).symm)
  have hprod₁ := prod_conjPullbackChar_eq_charpolyEvalUnit hFE hFL χ₁ (β : E) (0 : L) hne0
  have hprod₂ := prod_conjPullbackChar_eq_charpolyEvalUnit hFE hFL χ₂ (β : E) (0 : L) hne0
  have hchar0 : charpolyEvalUnit hFE hFL (β : E) (0 : L) hne0 =
      β ^ (let _ := inclusionAlgebra hFL; Module.finrank F L) := by
    let _ := inclusionAlgebra hFL
    have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
    apply Units.ext
    apply Subtype.ext
    rw [val_charpolyEvalUnit]
    simp only [map_zero, add_zero, Finset.prod_const, Finset.card_univ,
      AlgHom.card F L (Qpbar p)]
    rfl
  rw [hchar0] at hprod₁ hprod₂
  have hv₁ : ((χ₁.toHom β ^ (let _ := inclusionAlgebra hFL; Module.finrank F L) : ℂˣ) : ℂ) =
      ∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems,
        (((conjPullbackChar E L χ₁ (Quotient.out q)).toHom
          (Units.mk0 _ (hcoset q).choose) : ℂˣ) : ℂ) := by
    rw [← map_pow]
    exact (congrArg Units.val hprod₁).symm.trans (map_prod (Units.coeHom ℂ) _ _)
  have hv₂ : ((χ₂.toHom β ^ (let _ := inclusionAlgebra hFL; Module.finrank F L) : ℂˣ) : ℂ) =
      ∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems,
        (((conjPullbackChar E L χ₂ (Quotient.out q)).toHom
          (Units.mk0 _ (hcoset q).choose) : ℂˣ) : ℂ) := by
    rw [← map_pow]
    exact (congrArg Units.val hprod₂).symm.trans (map_prod (Units.coeHom ℂ) _ _)
  rw [hv₁, hv₂, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => (hcoset q).choose_spec.2.2

/-- General twisted `γ`-factor non-vanishing and ratio theorem for positive-depth twists `η`
(covering both distinct normalized depths `e(L|F) * n_E ≠ e(E|F) * n_L` and equal depth `1` with
non-cancelling sum):
if `χ₁, χ₂ : SmoothChar E` share representative `β` at integer depth `n_E ≥ 1` and agree on
`1 + 𝒫_E^{\lceil n_E / 2 \rceil}`, `η : SmoothChar L` is represented at integer depth `n_L ≥ 1`
by `α : Lˣ`, and either `e(L | F) * n_E ≠ e(E | F) * n_L` or (`n_E = n_L = 1`,
`e(E | F) = e(L | F)`, and `ord_{K_g}(g(β) + α) = -e(K_g | E_g)` for all `g`), then
`χ₁((-1)^r f_{L/F, α}(-β)) * γ(s, ρ_{χ₁} ⊗ ρ_η, ψ_F) =
  χ₂((-1)^r f_{L/F, α}(-β)) * γ(s, ρ_{χ₂} ⊗ ρ_η, ψ_F)`
with both twisted `γ`-factors non-zero. -/
theorem twistedGammaFactor_ratio_of_pos_depth
    {F E L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    (hp2 : p ≠ 2) (hFE : F ≤ E) (hFL : F ≤ L)
    (heE : ramIdxRel hFE < p) (heL : ramIdxRel hFL < p)
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF)
    {χ₁ χ₂ : SmoothChar E} {nE : ℕ} {β : Eˣ}
    (hrep₁ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₁ nE β)
    (hrep₂ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₂ nE β)
    (hagree : ∀ u : Eˣ, (u : E) - 1 ∈ idealPow E ((((nE + 1) / 2 : ℕ) : ℤ)) →
      χ₁.toHom u = χ₂.toHom u)
    {η : SmoothChar L} {nL : ℕ} {α : Lˣ}
    (hrep_η : RepresentsAtIntDepth L (traceAddChar hFL ψF) η nL α)
    (hsep : (ramIdxRel hFL * nE ≠ ramIdxRel hFE * nL) ∨
      (nE = 1 ∧ nL = 1 ∧ ramIdxRel hFE = ramIdxRel hFL ∧
        ∀ g : F.fixingSubgroup,
          ∃ hsum : g.1 ((β : E) : Qpbar p) + ((α : L) : Qpbar p) ≠ 0,
            ordInt (compositumField E L g)
              (Units.mk0
                (IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom (β : E)) +
                  IntermediateField.inclusion le_sup_right (α : L))
                (fun h0 => hsum (congrArg Subtype.val h0))) =
              -(ramIdxRel (le_sup_left : conjField E g ≤ compositumField E L g) : ℤ)))
    (s : ℂ) :
    ∃ hne : ∀ g : F.fixingSubgroup, g.1 ((β : E) : Qpbar p) + ((α : L) : Qpbar p) ≠ 0,
      twistedGammaFactor hFE χ₁ hFL η ψF s ≠ 0 ∧
      twistedGammaFactor hFE χ₂ hFL η ψF s ≠ 0 ∧
      (((χ₁.toHom (charpolyEvalUnit hFE hFL (β : E) (α : L) hne) : ℂˣ) : ℂ) *
        twistedGammaFactor hFE χ₁ hFL η ψF s =
      ((χ₂.toHom (charpolyEvalUnit hFE hFL (β : E) (α : L) hne) : ℂˣ) : ℂ) *
        twistedGammaFactor hFE χ₂ hFL η ψF s) := by
  let _ : Fintype (DoubleCosetQuot F E L) := fintypeDoubleCosetQuot hFE L
  have htE : IsTamelyRamified hFE := by
    intro hd; have := Nat.le_of_dvd (ramIdxRel_pos hFE) hd; omega
  have htL : IsTamelyRamified hFL := by
    intro hd; have := Nat.le_of_dvd (ramIdxRel_pos hFL) hd; omega
  have hψL : IsLevelOneChar L (traceAddChar hFL ψF) := isLevelOneChar_traceAddChar hFL htL hψF
  have hg_all : ∀ g : F.fixingSubgroup,
      let c_g : compositumField E L g :=
        IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom (β : E)) +
          IntermediateField.inclusion le_sup_right (α : L)
      ∃ (hc_ne : c_g ≠ 0) (N_g : ℕ),
        ramIdxRel (le_sup_left : conjField E g ≤ compositumField E L g) * nE ≤ N_g ∧
        RepresentsAtIntDepth (compositumField E L g)
          (traceAddChar (le_compositumField (L := L) hFE g) ψF)
          (compositumChar E L χ₁ η g) N_g (Units.mk0 c_g hc_ne) ∧
        RepresentsAtIntDepth (compositumField E L g)
          (traceAddChar (le_compositumField (L := L) hFE g) ψF)
          (compositumChar E L χ₂ η g) N_g (Units.mk0 c_g hc_ne) := by
    intro g
    let Eg := conjField E g
    let Kg := compositumField E L g
    have heEg_eq : ramIdxRel (le_conjField hFE g) = ramIdxRel hFE :=
      (ramIdxRel_eq_of_algEquiv hFE (le_conjField hFE g) (equivMap E g.1.toAlgHom)).symm
    have heEg : ramIdxRel (le_conjField hFE g) < p := heEg_eq ▸ heE
    obtain ⟨ht_EgKg, ht_LKg, ht_FKg⟩ :=
      isTamelyRamified_compositum_of_lt (le_conjField hFE g) hFL heEg heL
    have ht_FEg : IsTamelyRamified (le_conjField hFE g) := by
      intro hd; have := Nat.le_of_dvd (ramIdxRel_pos _) hd; omega
    have hψEg : IsLevelOneChar Eg (traceAddChar (le_conjField hFE g) ψF) :=
      isLevelOneChar_traceAddChar _ ht_FEg hψF
    have hψKg : IsLevelOneChar Kg (traceAddChar (le_compositumField (L := L) hFE g) ψF) :=
      isLevelOneChar_traceAddChar _ ht_FKg hψF
    have hψ_tr_Eg : ∀ x : E,
        traceAddChar (le_conjField hFE g) ψF (equivMap E g.1.toAlgHom x) =
          traceAddChar hFE ψF x := by
      intro x
      let _ := inclusionAlgebra hFE
      let _ := inclusionAlgebra (le_conjField hFE g)
      let σF : E ≃ₐ[F] Eg :=
        { (equivMap E g.1.toAlgHom).toRingEquiv with
          commutes' := fun a => by ext; exact (F.mem_fixingSubgroup_iff g.1).mp g.2 a.1 a.2 }
      change ψF (Algebra.trace F Eg (σF x)) = ψF (Algebra.trace F E x)
      rw [Algebra.trace_eq_of_algEquiv σF x]
    have hψ_tower_Eg :
        traceAddChar (le_sup_left : Eg ≤ Kg) (traceAddChar (le_conjField hFE g) ψF) =
          traceAddChar (le_compositumField (L := L) hFE g) ψF :=
      traceAddChar_trans (le_conjField hFE g) le_sup_left ψF
    have hψ_tower_L :
        traceAddChar (le_sup_right : L ≤ Kg) (traceAddChar hFL ψF) =
          traceAddChar (le_compositumField (L := L) hFE g) ψF :=
      traceAddChar_trans hFL le_sup_right ψF
    let β_Kg : Kgˣ :=
      Units.map (IntermediateField.inclusion (le_sup_left : Eg ≤ Kg)).toRingHom.toMonoidHom
        (Units.map (equivMap E g.1.toAlgHom).toRingHom.toMonoidHom β)
    let α_Kg : Kgˣ :=
      Units.map (IntermediateField.inclusion (le_sup_right : L ≤ Kg)).toRingHom.toMonoidHom α
    have hrep_Kg₁ : RepresentsAtIntDepth Kg (traceAddChar (le_compositumField (L := L) hFE g) ψF)
        (conjPullbackChar E L χ₁ g) (ramIdxRel (le_sup_left : Eg ≤ Kg) * nE) β_Kg := by
      rw [← hψ_tower_Eg]
      exact (hrep₁.mapEquiv (equivMap E g.1.toAlgHom) hψ_tr_Eg).normPullback le_sup_left ht_EgKg hψEg
    have hrep_Kg₂ : RepresentsAtIntDepth Kg (traceAddChar (le_compositumField (L := L) hFE g) ψF)
        (conjPullbackChar E L χ₂ g) (ramIdxRel (le_sup_left : Eg ≤ Kg) * nE) β_Kg := by
      rw [← hψ_tower_Eg]
      exact (hrep₂.mapEquiv (equivMap E g.1.toAlgHom) hψ_tr_Eg).normPullback le_sup_left ht_EgKg hψEg
    have hrep_ηKg : RepresentsAtIntDepth Kg (traceAddChar (le_compositumField (L := L) hFE g) ψF)
        (η.normPullback (le_sup_right : L ≤ Kg)) (ramIdxRel (le_sup_right : L ≤ Kg) * nL) α_Kg := by
      rw [← hψ_tower_L]
      exact hrep_η.normPullback le_sup_right ht_LKg hψL
    rcases hsep with hne_depth | ⟨rfl, rfl, he_eq, hord_all⟩
    · have hne_Kg : ramIdxRel (le_sup_left : Eg ≤ Kg) * nE ≠
          ramIdxRel (le_sup_right : L ≤ Kg) * nL := by
        intro heq_Kg
        apply hne_depth
        have htower₁ := ramIdxRel_mul_ramIdxRel (le_conjField hFE g) (le_sup_left : Eg ≤ Kg)
        have htower₂ := ramIdxRel_mul_ramIdxRel hFL (le_sup_right : L ≤ Kg)
        have hFKg_eq : ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel hFE =
            ramIdxRel (le_sup_right : L ≤ Kg) * ramIdxRel hFL := by
          rw [← heEg_eq, htower₁, htower₂]
        have hmul :
            (ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel hFE) * (ramIdxRel hFL * nE) =
              (ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel hFE) * (ramIdxRel hFE * nL) := by
          calc
            (ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel hFE) * (ramIdxRel hFL * nE)
              = (ramIdxRel (le_sup_left : Eg ≤ Kg) * nE) * (ramIdxRel hFE * ramIdxRel hFL) := by ring
            _ = (ramIdxRel (le_sup_right : L ≤ Kg) * nL) * (ramIdxRel hFE * ramIdxRel hFL) := by
                rw [heq_Kg]
            _ = (ramIdxRel (le_sup_right : L ≤ Kg) * ramIdxRel hFL) * (ramIdxRel hFE * nL) := by ring
            _ = (ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel hFE) * (ramIdxRel hFE * nL) := by
                rw [hFKg_eq]
        exact Nat.eq_of_mul_eq_mul_left
          (Nat.mul_pos (ramIdxRel_pos le_sup_left) (ramIdxRel_pos hFE)) hmul
      obtain ⟨hsum, hθ₁⟩ := representsAtIntDepth_mul_of_ne_depth Kg hψKg hrep_Kg₁ hrep_ηKg hne_Kg
      obtain ⟨_, hθ₂⟩ := representsAtIntDepth_mul_of_ne_depth Kg hψKg hrep_Kg₂ hrep_ηKg hne_Kg
      exact ⟨hsum, max _ _, le_max_left _ _, hθ₁, hθ₂⟩
    · obtain ⟨hsum, hord⟩ := hord_all g
      have hc_ne : (β_Kg : Kg) + (α_Kg : Kg) ≠ 0 := fun h0 => hsum (congrArg Subtype.val h0)
      have he_Kg_eq : ramIdxRel (le_sup_left : Eg ≤ Kg) = ramIdxRel (le_sup_right : L ≤ Kg) := by
        have htower₁ := ramIdxRel_mul_ramIdxRel (le_conjField hFE g) (le_sup_left : Eg ≤ Kg)
        have htower₂ := ramIdxRel_mul_ramIdxRel hFL (le_sup_right : L ≤ Kg)
        have h1 : ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel hFE =
            ramIdxRel (le_sup_right : L ≤ Kg) * ramIdxRel hFE := by
          calc
            ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel hFE
              = ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel (le_conjField hFE g) := by rw [heEg_eq]
            _ = ramIdxRel (le_sup_right : L ≤ Kg) * ramIdxRel hFL := htower₁.trans htower₂.symm
            _ = ramIdxRel (le_sup_right : L ≤ Kg) * ramIdxRel hFE := by rw [he_eq]
        exact Nat.eq_of_mul_eq_mul_right (ramIdxRel_pos hFE) h1
      rw [mul_one] at hrep_Kg₁ hrep_Kg₂ hrep_ηKg
      rw [← he_Kg_eq] at hrep_ηKg
      have hθ₁ := representsAtIntDepth_mul_same_depth_of_add_ord Kg hψKg hrep_Kg₁ hrep_ηKg hc_ne hord
      have hθ₂ := representsAtIntDepth_mul_same_depth_of_add_ord Kg hψKg hrep_Kg₂ hrep_ηKg hc_ne hord
      refine ⟨hc_ne, ramIdxRel (le_sup_left : Eg ≤ Kg), by omega, hθ₁, hθ₂⟩
  have hne : ∀ g : F.fixingSubgroup, g.1 ((β : E) : Qpbar p) + ((α : L) : Qpbar p) ≠ 0 := by
    intro g h0
    obtain ⟨hc_ne, _⟩ := hg_all g
    apply hc_ne
    apply Subtype.ext
    exact h0
  refine ⟨hne, ?_, ?_, ?_⟩
  · unfold twistedGammaFactor
    refine Finset.prod_ne_zero_iff.mpr fun q _ => ?_
    set g := Quotient.out q
    obtain ⟨_, N_g, _, hθ₁, _⟩ := hg_all g
    have heEg : ramIdxRel (le_conjField hFE g) < p := by
      rw [← ramIdxRel_eq_of_algEquiv hFE (le_conjField hFE g) (equivMap E g.1.toAlgHom)]
      exact heE
    obtain ⟨_, _, ht_FKg⟩ := isTamelyRamified_compositum_of_lt (le_conjField hFE g) hFL heEg heL
    have hψKg := isLevelOneChar_traceAddChar _ ht_FKg hψF
    dsimp [rawCosetGammaFactor]
    rw [tateGamma_of_isRamified _ _ s (RepresentsAtIntDepth.isRamified _ hθ₁)]
    exact mul_ne_zero (tameLanglandsLambda_ne_zero hp2 _ ht_FKg hψF)
      (tateGammaRam_ne_zero _ hψKg _ (RepresentsAtIntDepth.isRamified _ hθ₁))
  · unfold twistedGammaFactor
    refine Finset.prod_ne_zero_iff.mpr fun q _ => ?_
    set g := Quotient.out q
    obtain ⟨_, N_g, _, _, hθ₂⟩ := hg_all g
    have heEg : ramIdxRel (le_conjField hFE g) < p := by
      rw [← ramIdxRel_eq_of_algEquiv hFE (le_conjField hFE g) (equivMap E g.1.toAlgHom)]
      exact heE
    obtain ⟨_, _, ht_FKg⟩ := isTamelyRamified_compositum_of_lt (le_conjField hFE g) hFL heEg heL
    have hψKg := isLevelOneChar_traceAddChar _ ht_FKg hψF
    dsimp [rawCosetGammaFactor]
    rw [tateGamma_of_isRamified _ _ s (RepresentsAtIntDepth.isRamified _ hθ₂)]
    exact mul_ne_zero (tameLanglandsLambda_ne_zero hp2 _ ht_FKg hψF)
      (tateGammaRam_ne_zero _ hψKg _ (RepresentsAtIntDepth.isRamified _ hθ₂))
  · unfold twistedGammaFactor
    have hprod₁ := prod_conjPullbackChar_eq_charpolyEvalUnit hFE hFL χ₁ (β : E) (α : L) hne
    have hprod₂ := prod_conjPullbackChar_eq_charpolyEvalUnit hFE hFL χ₂ (β : E) (α : L) hne
    have hv₁ : ((χ₁.toHom (charpolyEvalUnit hFE hFL (β : E) (α : L) hne) : ℂˣ) : ℂ) =
        ∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems,
          (((conjPullbackChar E L χ₁ (Quotient.out q)).toHom
            (Units.mk0 _ (hg_all (Quotient.out q)).choose) : ℂˣ) : ℂ) :=
      (congrArg Units.val hprod₁).symm.trans (map_prod (Units.coeHom ℂ) _ _)
    have hv₂ : ((χ₂.toHom (charpolyEvalUnit hFE hFL (β : E) (α : L) hne) : ℂˣ) : ℂ) =
        ∏ q ∈ (fintypeDoubleCosetQuot hFE L).elems,
          (((conjPullbackChar E L χ₂ (Quotient.out q)).toHom
            (Units.mk0 _ (hg_all (Quotient.out q)).choose) : ℂˣ) : ℂ) :=
      (congrArg Units.val hprod₂).symm.trans (map_prod (Units.coeHom ℂ) _ _)
    rw [hv₁, hv₂, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    set g := Quotient.out q
    let Eg := conjField E g
    let Kg := compositumField E L g
    obtain ⟨hc_ne, N_g, hle_Ng, hθ₁, hθ₂⟩ := hg_all g
    have heEg : ramIdxRel (le_conjField hFE g) < p := by
      rw [← ramIdxRel_eq_of_algEquiv hFE (le_conjField hFE g) (equivMap E g.1.toAlgHom)]
      exact heE
    obtain ⟨_, _, ht_FKg⟩ := isTamelyRamified_compositum_of_lt (le_conjField hFE g) hFL heEg heL
    have hψKg := isLevelOneChar_traceAddChar _ ht_FKg hψF
    have hagree_θ := compositum_agree_of_base_agree hFE hrep₁.1 hagree η g hle_Ng
    dsimp [rawCosetGammaFactor]
    rw [tateGamma_of_isRamified Kg _ s (RepresentsAtIntDepth.isRamified Kg hθ₁),
      tateGamma_of_isRamified Kg _ s (RepresentsAtIntDepth.isRamified Kg hθ₂)]
    have hrat := tateGammaRam_mul_rep_eq_of_agree Kg hψKg (Units.mk0 ((resCard Kg : ℂ) ^ (-s)) (by rw [Complex.cpow_def_of_ne_zero (resCard_ne_zero Kg)]; exact Complex.exp_ne_zero _)) hθ₁ hθ₂ hagree_θ
    exact cancel_unit_factor_and_scale
      ((conjPullbackChar E L χ₁ g).toHom (Units.mk0 _ hc_ne))
      ((conjPullbackChar E L χ₂ g).toHom (Units.mk0 _ hc_ne))
      ((η.normPullback le_sup_right).toHom (Units.mk0 _ hc_ne))
      (tameLanglandsLambda (le_compositumField (L := L) hFE g) ψF)
      _ _ hrat

end DoubleCosetRatio

end TruthMines.SelfDualConverseSharpness
