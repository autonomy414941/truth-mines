module

public import TruthMines.Results.SelfDualConverseSharpness.Statement.TateGamma
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Howe Admissible Pairs, Self-Duality Parity, and Mackey–Langlands Twisted Gamma Factors

Defines `AdmissiblePair`, `IsConjugatePair`, `SelfDualParity`, `AdmissiblePair.IsSelfDualOfParity`,
canonical tame Langlands constants `tameLanglandsLambda`, and double-coset twisted gamma factors
`twistedGammaFactor`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SelfDualConverseSharpness

open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Classical Topology

variable {p : ℕ} [Fact p.Prime]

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

theorem unifNorm_zpow_ramIdxRel_mul {E K : IntermediateField ℚ_[p] (Qpbar p)}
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

@[instance_reducible]
def fintypeRes (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M] :
    Fintype (res M) :=
  haveI : Finite (res M) := Module.finite_of_finite (res ℚ_[p])
  Fintype.ofFinite (res M)

/-- Induced additive character on the residue field `res F` of a level-one character `ψ_F`. -/
def resAddChar (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
    (ψF : AddChar F ℂ) (r : res F) : ℂ :=
  ψF (((IsLocalRing.residue_surjective r).choose : integers F) : F)

/-- Residue trace character `x ↦ ψ̄_F(Tr_{res K / res F}(x))` on `res K` (`hFK : F ≤ K`). -/
def resTraceChar {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) (ψF : AddChar F ℂ) (x : res K) : ℂ :=
  letI := inclusionAlgebra hFK
  resAddChar F ψF (Algebra.trace (res F) (res K) x)

/-- Normalized residue quadratic Gauss sum `q_K^{-1/2} ∑_{x ∈ res K} ψ̄_0(x^2)` (`[BF83, §10.1]`,
`[BH06, (23.6.3)]`). -/
def quadGaussSum {F K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K]
    (hFK : F ≤ K) (ψF : AddChar F ℂ) : ℂ :=
  (qHalf K)⁻¹ * ∑ x ∈ (fintypeRes K).elems, resTraceChar hFK ψF (x ^ 2)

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


end TruthMines.Results.SelfDualConverseSharpness
