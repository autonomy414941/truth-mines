/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Range
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TruthMines.Core.NumberTheory.Arith.Artin.Complex
public import TruthMines.Core.NumberTheory.Arith.Relative
public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalAction
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicParameter

/-!
# Global Langlands Functoriality over Number Fields

Conjectural formal specification (in weak unramified-almost-everywhere form) of the **Global
Langlands Functoriality Principle** over number fields using `Mathlib` and `TruthMines.Core`:

1. **Petersson Cuspidal Summands and General Isobaric Automorphic Representations of
   $\mathrm{GL}_n(\mathbb{A}_K)$**:
   `UnitaryCuspidalAutomorphicRep K n` models a topologically irreducible closed invariant subspace
   of Core's Petersson cusp Hilbert space `Global.cuspidalHilbertSubmodule μ ⊆ Global.normOneL2 n μ`
   under the unitary right-regular action `Global.ambientCuspAction μ hn χ` of `AdelicGL n K` with a
   continuous unitary split-central character `χ` (Borel–Jacquet, *Automorphic forms and automorphic
   representations*, Proc. Sympos. Pure Math. **33** (1979), Part 1, §4.6). Its unramified local
   Satake parameters are read off from the native spherical Hecke algebra via
   `Spherical.IsAdelicSatakeParameter`. `IsobaricAutomorphicRep K N` models general isobaric sums
   $\Pi = \pi_1 |\det|_{\mathbb{A}_K}^{\sigma_1} \boxplus \cdots \boxplus \pi_r |\det|_{\mathbb{A}_K}^{\sigma_r}$
   ($\sum_i n_i = N$, $\sigma_i \in \mathbb{R}$) in the classification of Langlands (1979) and
   Jacquet–Shalika (*Amer. J. Math.* **103** (1981), 499–558 & 777–815), decoupling functorial
   transfer statements from the Generalized Ramanujan Conjecture.
2. **Two-Sided Restriction-of-Scalars $\mathrm{GL}$ $L$-Group Functorial Transfer
   (`Claim.general_lgroup_functoriality`)**:
   For any finite Galois extension of number fields $E / F$, any finite source family $F \le F_j \le E$
   ($j < s$) of positive ranks $d_j + 1$, and any finite target family $F \le K_k \le E$ ($k < t$)
   of positive ranks $N_k + 1$ (with neither $F_j / F$, $K_k / F$, nor $E / F$ assumed normal or
   solvable), the reductive groups $H = \prod_{j < s} \operatorname{Res}_{F_j / F} \mathrm{GL}_{d_j + 1}$
   and $G = \prod_{k < t} \operatorname{Res}_{K_k / F} \mathrm{GL}_{N_k + 1}$ have finite-form
   Langlands dual $L$-groups ${}^L H_{E / F} = \widehat{H}(\mathbb{C}) \rtimes \operatorname{Gal}(E / F)$
   and ${}^L G_{E / F} = \widehat{G}(\mathbb{C}) \rtimes \operatorname{Gal}(E / F)$. Admissible
   algebraic $L$-homomorphisms $\Phi : {}^L H_{E / F} \to {}^L G_{E / F}$ (`IsAlgebraicResGLLHom`;
   Borel, Proc. Sympos. Pure Math. **33** (1979), Part 2, §§2.5, 6.4, 8.2, 10; Arthur, *Bull. Amer.
   Math. Soc.* **40** (2003), 39–53) commute with the Galois projection to $\operatorname{Gal}(E / F)$
   and restrict to regular morphisms $\widehat{H}(\mathbb{C}) \to \widehat{G}(\mathbb{C})$ in the
   affine coordinate ring $\mathbb{C}[g_{j, \tau, p, q}, (\det g_{j, \tau})^{-1}]$.
   `Claim.general_lgroup_functoriality` states the conjectural existence of a global isobaric
   functorial transfer $(\Pi_k)_{k < t}$ on $G(\mathbb{A}_F) = \prod_{k < t} \mathrm{GL}_{N_k + 1}(\mathbb{A}_{K_k})$
   matching the $\Phi$-transferred Frobenius-orbit Satake class at all places above cofinitely many
   finite places of $F$ (encompassing split-target transfers $t = 1, K_0 = F$, non-normal base
   change $\mathrm{BC}_{K / F}$ and automorphic induction $\mathrm{AI}_{M / F}$, twisted tensor /
   Asai lifts, and cyclic-decomposition-subfield target envelopes $M_{\mathrm{cyc}}$).
3. **Classical Flagship Specializations**:
   - `Claim.strong_artin_conjecture`: Conjectural general (including non-solvable) **Strong Artin
     Conjecture** over arbitrary number fields $F$ for all irreducible continuous Galois
     representations `A : Artin qbar (GK F)` into unitary cuspidal automorphic representations of
     $\mathrm{GL}_{\dim A}(\mathbb{A}_F)$ (weak form matching unramified Euler factors at cofinitely
     many finite places; Langlands 1970).
   - `Claim.symmetric_power_gl2`: Conjectural **Symmetric Power Functoriality**
     $\mathrm{Sym}^k : \mathrm{GL}_2(\mathbb{A}_K) \to \mathrm{GL}_{k + 1}(\mathbb{A}_K)$ for all
     degrees $k \ge 5$ and all unitary cuspidal automorphic representations of
     $\mathrm{GL}_2(\mathbb{A}_K)$ over arbitrary number fields $K$ (weak form).
   - `Claim.rankin_selberg_tensor_product`: Conjectural all-rank **Rankin–Selberg Tensor Product
     Functoriality** $\mathrm{GL}_{m + 1}(\mathbb{A}_K) \times \mathrm{GL}_{n + 1}(\mathbb{A}_K) \to
     \mathrm{GL}_{(m + 1)(n + 1)}(\mathbb{A}_K)$ over arbitrary number fields $K$ (weak form).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Topology TopologicalSpace MeasureTheory Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Transcendence
open scoped BigOperators Classical

namespace TruthMines.Results.GlobalLanglandsFunctoriality

/-! ### 1. Petersson Cuspidal Summands and General Isobaric Automorphic Representations -/

/-- An irreducible unitary cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb{A}_K)$
($n > 0$), modeled as a nontrivial topologically irreducible unitary Hilbert representation `ρ` of
`AdelicGL n K` equipped with an `AdelicGL n K`-equivariant linear isometry `embed` into Core's
Petersson cusp Hilbert space `Global.cuspidalHilbertSubmodule μ ⊆ Global.normOneL2 n μ` under
`Global.ambientCuspAction μ hn χ` (Borel–Jacquet, Corvallis 1979, §4.6). -/
structure UnitaryCuspidalAutomorphicRep (K : Type*) [Field K] [NumberField K] (n : ℕ) where
  hn : 0 < n
  H : Type
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  [completeSpace : CompleteSpace H]
  [nontrivial : Nontrivial H]
  ρ : AdelicGL n K →* (H →L[ℂ] H)
  stronglyContinuous : ∀ v : H, Continuous fun g : AdelicGL n K => ρ g v
  unitary : ∀ g : AdelicGL n K, (ρ g).adjoint = ρ g⁻¹
  irreducible : ∀ v : H, v ≠ 0 →
    (Submodule.span ℂ (Set.range fun g : AdelicGL n K => ρ g v)).topologicalClosure = ⊤
  μ : Measure (Global.normOneGL n K)
  [instHaar : μ.IsHaarMeasure]
  χ : Multiplicative ℝ →* Circle
  continuous_χ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t)
  embed : H →ₗᵢ[ℂ] Global.normOneL2 n μ
  embed_mem_cusp : ∀ v : H, embed v ∈ Global.cuspidalHilbertSubmodule μ
  intertwines : ∀ (g : AdelicGL n K) (v : H),
    embed (ρ g v) = Global.ambientCuspAction μ hn χ g (embed v)

attribute [instance] UnitaryCuspidalAutomorphicRep.normedAddCommGroup
  UnitaryCuspidalAutomorphicRep.innerProductSpace
  UnitaryCuspidalAutomorphicRep.completeSpace
  UnitaryCuspidalAutomorphicRep.nontrivial
  UnitaryCuspidalAutomorphicRep.instHaar

/-- Intrinsic unramified local Satake parameter of a unitary cuspidal automorphic representation of
$\mathrm{GL}_{n + 1}(\mathbb{A}_K)$ at `v : FinPlace K`, defined directly via Core's native
spherical Hecke action `Spherical.IsAdelicSatakeParameter`. -/
def UnitaryCuspidalAutomorphicRep.HasIntrinsicSatakeParameter
    {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (π : UnitaryCuspidalAutomorphicRep K (n + 1)) (v : FinPlace K)
    (a : SatakeParameter (n + 1)) : Prop :=
  Spherical.IsAdelicSatakeParameter π.ρ v a

/-- Positive real unramified determinant-twist factor $q_v^{-\sigma} \in \mathbb{C}^\times$ at
`v : FinPlace K` associated with $|\det|_{\mathbb{A}_K}^\sigma$ ($\sigma \in \mathbb{R}$). -/
def placeRealShiftUnit {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (σ : ℝ) : ℂˣ :=
  Units.mk0 (((v.asIdeal.absNorm : ℝ) ^ (-σ) : ℝ) : ℂ) <| by
    have hq : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      rw [v.absNorm_eq]
      exact_mod_cast Nat.pow_pos v.resPrime.prop.pos
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq (-σ)).ne'

/-- A general isobaric automorphic representation
$\Pi = \pi_1 |\det|_{\mathbb{A}_K}^{\sigma_1} \boxplus \cdots \boxplus \pi_r |\det|_{\mathbb{A}_K}^{\sigma_r}$
of $\mathrm{GL}_N(\mathbb{A}_K)$ (`Langlands 1979`, `Jacquet–Shalika 1981`), decomposed into
positive-rank unitary cuspidal summands $\pi_i$ of $\mathrm{GL}_{n_i + 1}(\mathbb{A}_K)$ with real
determinant-modulus exponents $\sigma_i \in \mathbb{R}$ (purely imaginary shifts $|\det|^{i t_i}$
being already absorbed in $\pi_i.\chi$) and $\sum_{i < r} (n_i + 1) = N$. -/
structure IsobaricAutomorphicRep (K : Type*) [Field K] [NumberField K] (N : ℕ) where
  numSummands : ℕ
  summandPredRank : Fin numSummands → ℕ
  rank_sum : (∑ i : Fin numSummands, (summandPredRank i + 1)) = N
  summandRealShift : Fin numSummands → ℝ
  cuspidalSummand : ∀ i : Fin numSummands,
    UnitaryCuspidalAutomorphicRep K (summandPredRank i + 1)

/-- Intrinsic unramified local Satake parameter of an isobaric automorphic representation
$\Pi = \boxplus_{i < r} \pi_i |\det|^{\sigma_i}$ at `v : FinPlace K`: each unitary cuspidal summand
$\pi_i$ is hyperspecial-unramified at `v` with intrinsic Satake parameter $a_i$, and $b$ is the
multiset direct sum $\bigoplus_{i < r} q_v^{-\sigma_i} a_i$. -/
def IsobaricAutomorphicRep.HasIntrinsicSatakeParameter
    {K : Type*} [Field K] [NumberField K] {N : ℕ}
    (π_iso : IsobaricAutomorphicRep K N) (v : FinPlace K) (b : SatakeParameter N) : Prop :=
  ∃ a : ∀ i : Fin π_iso.numSummands, SatakeParameter (π_iso.summandPredRank i + 1),
    (∀ i : Fin π_iso.numSummands, (π_iso.cuspidalSummand i).HasIntrinsicSatakeParameter v (a i)) ∧
    b.eigenvalues =
      (Finset.univ : Finset (Fin π_iso.numSummands)).val.bind fun i =>
        ((a i).eigenvalues.map fun α => placeRealShiftUnit v (π_iso.summandRealShift i) * α)

/-! ### 2. Restriction-of-Scalars $\mathrm{GL}$ Dual $L$-Groups and Algebraic $L$-Homomorphisms -/

/-- Set of $F$-algebra embeddings of an intermediate field $M$ ($F \le M$) into $E$ ($F \le E$). -/
abbrev RelFieldEmb {F E : IntermediateField ℚ ℂ} (M : IntermediateField ℚ ℂ)
    (hF : F ≤ M) (e : F ≤ E) : Type :=
  {τ : M →+* E // τ.comp (inc hF) = inc e}

/-- Relative Galois group $\operatorname{Gal}(E / F)$ for an extension $e : F \le E$ of intermediate
fields of $\mathbb{C} / \mathbb{Q}$. -/
abbrev RelGal {F E : IntermediateField ℚ ℂ} (e : F ≤ E) : Type :=
  letI := incAlg e
  Gal(E/F)

instance instGroupRelGal {F E : IntermediateField ℚ ℂ} (e : F ≤ E) : Group (RelGal e) :=
  letI := incAlg e
  inferInstance

/-- Left action of $\sigma \in \operatorname{Gal}(E / F)$ on $\tau \in \operatorname{Hom}_F(M, E)$
by post-composition $\sigma \circ \tau$. -/
def relGalActEmb {F M E : IntermediateField ℚ ℂ} {hF : F ≤ M} {e : F ≤ E}
    (σ : RelGal e) (τ : RelFieldEmb M hF e) : RelFieldEmb M hF e :=
  letI := incAlg e
  ⟨σ.toRingHom.comp τ.1, by
    rw [RingHom.comp_assoc, τ.2]
    apply RingHom.ext
    intro x
    exact σ.commutes' x⟩

/-- Connected complex Langlands dual group
$\widehat{H}(\mathbb{C}) = \prod_{j < s} \mathrm{GL}_{d_j + 1}(\mathbb{C})^{\operatorname{Hom}_F(F_j, E)}$
of the reductive group $H = \prod_{j < s} \operatorname{Res}_{F_j / F} \mathrm{GL}_{d_j + 1}$. -/
abbrev ResGLDualGroup {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ) : Type :=
  ∀ j : Fin s, RelFieldEmb (F_src j) (hF j) e →
    Matrix.GeneralLinearGroup (Fin (d j + 1)) ℂ

/-- Finite-form Langlands dual $L$-group
${}^L H_{E / F} = \widehat{H}(\mathbb{C}) \rtimes \operatorname{Gal}(E / F)$
of $H = \prod_{j < s} \operatorname{Res}_{F_j / F} \mathrm{GL}_{d_j + 1}$ relative to a finite
Galois extension $E / F$ containing every $F_j$ (Borel, Corvallis 1979, §2 & §6.4). -/
structure ResGLDualLGroup {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ) where
  dual : ResGLDualGroup e hF d
  gal : RelGal e

instance instGroupResGLDualLGroup {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ) :
    Group (ResGLDualLGroup e hF d) where
  one := ⟨1, 1⟩
  mul x y :=
    ⟨fun j τ => x.dual j τ * y.dual j (relGalActEmb x.gal⁻¹ τ), x.gal * y.gal⟩
  inv x :=
    ⟨fun j τ => (x.dual j (relGalActEmb x.gal τ))⁻¹, x.gal⁻¹⟩
  mul_assoc x y z := by
    cases x with | mk xd xg =>
    cases y with | mk yd yg =>
    cases z with | mk zd zg =>
    have hd :
        (fun j τ => (xd j τ * yd j (relGalActEmb xg⁻¹ τ)) * zd j (relGalActEmb (xg * yg)⁻¹ τ)) =
        (fun j τ => xd j τ * (yd j (relGalActEmb xg⁻¹ τ) *
          zd j (relGalActEmb yg⁻¹ (relGalActEmb xg⁻¹ τ)))) := by
      funext j τ
      have hact : relGalActEmb (xg * yg)⁻¹ τ = relGalActEmb yg⁻¹ (relGalActEmb xg⁻¹ τ) := by
        rw [_root_.mul_inv_rev]
        exact Subtype.ext (RingHom.ext fun _ => rfl)
      rw [hact, mul_assoc]
    have hg : (xg * yg) * zg = xg * (yg * zg) := mul_assoc xg yg zg
    exact congrArg₂ ResGLDualLGroup.mk hd hg
  one_mul x := by
    cases x with | mk xd xg =>
    have hd : (fun j τ => 1 * xd j (relGalActEmb (1 : RelGal e)⁻¹ τ)) = xd := by
      funext j τ
      have h1 : relGalActEmb (1 : RelGal e)⁻¹ τ = τ := by
        rw [inv_one]
        exact Subtype.ext (RingHom.ext fun _ => rfl)
      rw [h1]
      exact one_mul (xd j τ)
    have hg : (1 : RelGal e) * xg = xg := one_mul xg
    exact congrArg₂ ResGLDualLGroup.mk hd hg
  mul_one x := by
    cases x with | mk xd xg =>
    have hd : (fun j τ => xd j τ * 1) = xd := by
      funext j τ
      exact mul_one (xd j τ)
    have hg : xg * (1 : RelGal e) = xg := mul_one xg
    exact congrArg₂ ResGLDualLGroup.mk hd hg
  inv_mul_cancel x := by
    cases x with | mk xd xg =>
    have hd :
        (fun j τ => (xd j (relGalActEmb xg τ))⁻¹ * xd j (relGalActEmb xg⁻¹⁻¹ τ)) = 1 := by
      funext j τ
      have hinv : relGalActEmb xg⁻¹⁻¹ τ = relGalActEmb xg τ := by
        rw [inv_inv]
      rw [hinv]
      exact inv_mul_cancel (xd j (relGalActEmb xg τ))
    have hg : xg⁻¹ * xg = (1 : RelGal e) := inv_mul_cancel xg
    exact congrArg₂ ResGLDualLGroup.mk hd hg

/-- Canonical inclusion $\widehat{H}(\mathbb{C}) \hookrightarrow {}^L H_{E / F}$, $g \mapsto (g, 1)$. -/
def resGLDualInl {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ)
    (g : ResGLDualGroup e hF d) : ResGLDualLGroup e hF d :=
  ⟨g, 1⟩

/-- Affine coordinate-ring generators of $\widehat{H}(\mathbb{C})$:
left summands index matrix entries $(g_{j, \tau})_{p, q}$ and right summands index inverse
determinants $(\det g_{j, \tau})^{-1}$. -/
abbrev ResGLDualCoordVar {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ) : Type :=
  (Σ j : Fin s, RelFieldEmb (F_src j) (hF j) e × Fin (d j + 1) × Fin (d j + 1)) ⊕
    (Σ j : Fin s, RelFieldEmb (F_src j) (hF j) e)

/-- Evaluation of affine coordinate-ring generators at $g \in \widehat{H}(\mathbb{C})$. -/
def resGLDualCoordEval {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    {e : F ≤ E} {hF : ∀ j, F ≤ F_src j} {d : Fin s → ℕ}
    (g : ResGLDualGroup e hF d) : ResGLDualCoordVar e hF d → ℂ
  | Sum.inl ⟨j, τ, p, q⟩ => (g j τ).val p q
  | Sum.inr ⟨j, τ⟩ => ((g j τ).val.det)⁻¹

/-- Predicate asserting that $\Phi : {}^L H_{E / F} \to {}^L G_{E / F}$ is an **algebraic
$L$-homomorphism** between the finite-form $L$-groups of
$H = \prod_{j < s} \operatorname{Res}_{F_j / F} \mathrm{GL}_{d_j + 1}$ and
$G = \prod_{k < t} \operatorname{Res}_{K_k / F} \mathrm{GL}_{N_k + 1}$ (Borel, Corvallis 1979,
§§2.5, 8.2): $\Phi$ commutes with the Galois projection to $\operatorname{Gal}(E / F)$, and its
restriction to the connected dual group $\widehat{H}(\mathbb{C})$ has regular polynomial matrix
entries in $\mathbb{C}[\widehat{H}] = \mathbb{C}[g_{j, \tau, p, q}, (\det g_{j, \tau})^{-1}]$ on
every target block $(k, \tau')$. -/
def IsAlgebraicResGLLHom {F E : IntermediateField ℚ ℂ} {s t : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    {F_tgt : Fin t → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF_src : ∀ j, F ≤ F_src j) (hF_tgt : ∀ k, F ≤ F_tgt k)
    (d : Fin s → ℕ) (N : Fin t → ℕ)
    (Φ : ResGLDualLGroup e hF_src d →* ResGLDualLGroup e hF_tgt N) : Prop :=
  (∀ x : ResGLDualLGroup e hF_src d, (Φ x).gal = x.gal) ∧
  ∀ (k : Fin t) (τ' : RelFieldEmb (F_tgt k) (hF_tgt k) e) (a b : Fin (N k + 1)),
    ∃ P : MvPolynomial (ResGLDualCoordVar e hF_src d) ℂ,
      ∀ g : ResGLDualGroup e hF_src d,
        ((Φ (resGLDualInl e hF_src d g)).dual k τ').val a b =
          MvPolynomial.eval (resGLDualCoordEval g) P

/-- Inverse characteristic polynomial $\det(I_m - X \cdot M) \in \mathbb{C}[X]$ of an $m \times m$
complex matrix $M$, matching Core's `SatakeParameter.eulerPolynomial` on diagonal matrices. -/
def matrixInvCharPoly {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : Polynomial ℂ :=
  ((1 : Matrix (Fin m) (Fin m) (Polynomial ℂ)) -
    Matrix.of fun i j => Polynomial.C (M i j) * Polynomial.X).det

/-- Arithmetic Frobenius automorphism in $\operatorname{Gal}(E / F)$ attached to `pointAt v` above
`v : FinPlace F`. -/
def frobGal {F E : IntermediateField ℚ ℂ} [NumberField F] [NumberField E]
    (e : F ≤ E) (hgal : letI := incAlg e; IsGalois F E) (v : FinPlace F) : RelGal e :=
  letI := incAlg e
  letI : (GKrel F E).Normal := (normal_GKrel_iff e).mpr hgal
  restrictRel e (arithFrob v)

/-- Semisimple diagonal element of ${}^L H_{E / F}$ built from diagonal torus entries `d_val` and
Galois component $\sigma \in \operatorname{Gal}(E / F)$. -/
def lgroupOfDiag {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ)
    (d_val : ∀ j : Fin s, RelFieldEmb (F_src j) (hF j) e → Fin (d j + 1) → ℂˣ)
    (σ : RelGal e) : ResGLDualLGroup e hF d :=
  ⟨fun j τ => Gn.diag (d_val j τ), σ⟩

/-- Local unramified Satake lift condition in ${}^L H_{E / F}$ above `v : FinPlace F`
(Borel, Corvallis 1979, §6.4, Eq. (4)): for every factor $j < s$ and every $F$-embedding
$\tau : F_j \hookrightarrow E$, letting $w$ be the finite place of $F_j$ induced by `pointAt v`
along $\tau$ and $f_w = [k(w) : k(v)]$, the ordered Frobenius cycle product
$\prod_{m = 0}^{f_w - 1} \mathrm{diag}(d_{j, \sigma_v^{-m} \circ \tau})$ matches the intrinsic
Satake Euler polynomial of $\pi_j$ at $w$. -/
def IsLocalLGroupSatakeLift {F E : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField E] {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ} [∀ j, NumberField (F_src j)]
    (e : F ≤ E) (hgal : letI := incAlg e; IsGalois F E) (hF : ∀ j, F ≤ F_src j)
    (d : Fin s → ℕ)
    (π : ∀ j : Fin s, UnitaryCuspidalAutomorphicRep (F_src j) (d j + 1))
    (v : FinPlace F)
    (d_val : ∀ j : Fin s, RelFieldEmb (F_src j) (hF j) e → Fin (d j + 1) → ℂˣ) : Prop :=
  letI : Fact (Nat.Prime v.resPrime.val) := ⟨v.resPrime.prop⟩
  let u_v : FinPlace E := Local.finPlace E (pointAt v)
  let σ_v : RelGal e := frobGal e hgal v
  ∀ (j : Fin s) (τ : RelFieldEmb (F_src j) (hF j) e),
    let w : FinPlace (F_src j) := u_v.comap τ.1
    let f_w : ℕ := w.relF (inc (hF j))
    let orbitProd : Matrix.GeneralLinearGroup (Fin (d j + 1)) ℂ :=
      ((List.range f_w).map fun m =>
        Gn.diag (d_val j (relGalActEmb ((σ_v⁻¹) ^ m) τ))).prod
    ∃ a_w : SatakeParameter (d j + 1),
      (π j).HasIntrinsicSatakeParameter w a_w ∧
      matrixInvCharPoly orbitProd.val = a_w.eulerPolynomial

/-- Target local unramified Satake matching condition in ${}^L G_{E / F}$ above `v : FinPlace F`
(Borel, Corvallis 1979, §6.4, Eq. (4) & §10): for every target factor $k < t$ and every
$F$-embedding $\tau' : K_k \hookrightarrow E$, letting $w'$ be the finite place of $K_k$ induced by
`pointAt v` along $\tau'$ and $f_{w'} = [k(w') : k(v)]$, the target representation $\Pi_k$ is
unramified at $w'$ with intrinsic Satake Euler polynomial equal to the inverse characteristic
polynomial of the $(k, \tau')$-block of $y_v^{f_{w'}}$ in ${}^L G_{E / F}$. -/
def IsLocalTargetLGroupSatakeMatch {F E : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField E] {t : ℕ}
    {F_tgt : Fin t → IntermediateField ℚ ℂ} [∀ k, NumberField (F_tgt k)]
    (e : F ≤ E) (hF_tgt : ∀ k, F ≤ F_tgt k)
    (N : Fin t → ℕ)
    (π_out : ∀ k : Fin t, IsobaricAutomorphicRep (F_tgt k) (N k + 1))
    (v : FinPlace F)
    (y_v : ResGLDualLGroup e hF_tgt N) : Prop :=
  letI : Fact (Nat.Prime v.resPrime.val) := ⟨v.resPrime.prop⟩
  let u_v : FinPlace E := Local.finPlace E (pointAt v)
  ∀ (k : Fin t) (τ' : RelFieldEmb (F_tgt k) (hF_tgt k) e),
    let w' : FinPlace (F_tgt k) := u_v.comap τ'.1
    let f_w' : ℕ := w'.relF (inc (hF_tgt k))
    ∃ b_w' : SatakeParameter (N k + 1),
      (π_out k).HasIntrinsicSatakeParameter w' b_w' ∧
      b_w'.eulerPolynomial = matrixInvCharPoly ((y_v ^ f_w').dual k τ').val

/-- Unramified $k$-th symmetric power relation $\mathrm{Sym}^k : \mathrm{GL}_2(\mathbb{C}) \to
\mathrm{GL}_{k + 1}(\mathbb{C})$ on Satake parameters: if $a$ has eigenvalue multiset
$\{\alpha_0, \alpha_1\}$, then $b = \mathrm{Sym}^k(a)$ has eigenvalue multiset
$\{\alpha_0^{k - j} \alpha_1^j : 0 \le j \le k\}$. -/
def IsSymPowerGL2Satake (k : ℕ) (a : SatakeParameter 2) (b : SatakeParameter (k + 1)) : Prop :=
  ∃ α₀ α₁ : ℂˣ,
    a.eigenvalues = {α₀, α₁} ∧
    b.eigenvalues = (Multiset.range (k + 1)).map fun j : ℕ => α₀ ^ (k - j) * α₁ ^ j

/-! ### 3. Main Conjectural Claim Specifications (`Claim.*`) -/

/-- Conjectural specification (weak unramified-almost-everywhere form) of **Two-Sided
Restriction-of-Scalars $\mathrm{GL}$ $L$-Group Langlands Functoriality over Number Fields**
(Langlands 1970; Borel, Corvallis 1979, §§2.5, 6.4, 8.2, 10; Arthur 2003):
for every finite Galois extension of number fields $E / F$, every finite source family of
intermediate fields $F \le F_j \le E$ ($j < s$, positive ranks $d_j + 1$), every finite target
family of intermediate fields $F \le K_k \le E$ ($k < t$, positive ranks $N_k + 1$, without
normality or solvability restrictions on $F_j / F$, $K_k / F$, or $E / F$), every algebraic
$L$-homomorphism $\Phi : {}^L(\prod_{j < s} \operatorname{Res}_{F_j / F} \mathrm{GL}_{d_j + 1})_{E / F}
\to {}^L(\prod_{k < t} \operatorname{Res}_{K_k / F} \mathrm{GL}_{N_k + 1})_{E / F}$, and every
tuple of unitary cuspidal automorphic representations $\pi_j$ of $\mathrm{GL}_{d_j + 1}(\mathbb{A}_{F_j})$,
there exists a tuple of isobaric automorphic representations $\Pi_k$ of
$\mathrm{GL}_{N_k + 1}(\mathbb{A}_{K_k})$ matching the $\Phi$-transferred local Satake Frobenius
class above cofinitely many finite places $v$ of $F$. -/
def Claim.general_lgroup_functoriality : Prop :=
  ∀ (F E : IntermediateField ℚ ℂ) [NumberField F] [NumberField E]
    (e : F ≤ E) (s t : ℕ)
    (F_src : Fin s → IntermediateField ℚ ℂ) [∀ j, NumberField (F_src j)]
    (F_tgt : Fin t → IntermediateField ℚ ℂ) [∀ k, NumberField (F_tgt k)]
    (hF_src : ∀ j, F ≤ F_src j) (_hE_src : ∀ j, F_src j ≤ E)
    (hF_tgt : ∀ k, F ≤ F_tgt k) (_hE_tgt : ∀ k, F_tgt k ≤ E)
    (d : Fin s → ℕ) (N : Fin t → ℕ),
    (hgal : letI := incAlg e; IsGalois F E) →
    ∀ (Φ : ResGLDualLGroup e hF_src d →* ResGLDualLGroup e hF_tgt N),
      IsAlgebraicResGLLHom e hF_src hF_tgt d N Φ →
      ∀ (π : ∀ j : Fin s, UnitaryCuspidalAutomorphicRep (F_src j) (d j + 1)),
        ∃ π_out : ∀ k : Fin t, IsobaricAutomorphicRep (F_tgt k) (N k + 1),
          ∀ᶠ v : FinPlace F in Filter.cofinite,
            (letI := incAlg e
             ∑ u ∈ Artin.above e v, u.relF (inc e) = Module.finrank F E) ∧
            (∃ d_val, IsLocalLGroupSatakeLift e hgal hF_src d π v d_val) ∧
            ∀ d_val, IsLocalLGroupSatakeLift e hgal hF_src d π v d_val →
              IsLocalTargetLGroupSatakeMatch e hF_tgt N π_out v
                (Φ (lgroupOfDiag e hF_src d d_val (frobGal e hgal v)))

/-- Conjectural specification (weak unramified-almost-everywhere form) of the **Strong Artin
Conjecture over Number Fields** (Langlands 1970): for every number field $F$ and every irreducible
continuous Artin representation `A : Artin qbar (GK F)` (including non-solvable Galois images),
there exists a unitary **cuspidal** automorphic representation $\Pi$ of
$\mathrm{GL}_{\dim A}(\mathbb{A}_F)$ whose unramified local Satake Euler polynomial matches
`A.localPoly v` at cofinitely many finite places $v$ of $F$. -/
def Claim.strong_artin_conjecture : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (A : Artin qbar (GK F)),
    A.Irred →
    ∃ (n : ℕ) (_ : A.dim = n + 1) (π_out : UnitaryCuspidalAutomorphicRep F (n + 1)),
      ∀ᶠ v : FinPlace F in Filter.cofinite,
        ∃ a_v : SatakeParameter (n + 1),
          π_out.HasIntrinsicSatakeParameter v a_v ∧
          a_v.eulerPolynomial = (A.localPoly v).map (algebraMap qbar ℂ)

/-- Conjectural specification (weak unramified-almost-everywhere form) of **Higher Symmetric Power
Functoriality $\mathrm{Sym}^k : \mathrm{GL}_2 \to \mathrm{GL}_{k + 1}$ ($k \ge 5$) over Number
Fields** (Langlands 1970): for every number field $K$, every degree $k \ge 5$, and every unitary
cuspidal automorphic representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_K)$, there exists an isobaric
automorphic representation $\Pi$ of $\mathrm{GL}_{k + 1}(\mathbb{A}_K)$ realizing the $k$-th
symmetric power transfer at cofinitely many finite places of $K$. -/
def Claim.symmetric_power_gl2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k : ℕ),
    5 ≤ k →
    ∀ (π : UnitaryCuspidalAutomorphicRep K 2),
      ∃ π_out : IsobaricAutomorphicRep K (k + 1),
        ∀ᶠ v : FinPlace K in Filter.cofinite,
          ∃ (a_v : SatakeParameter 2) (b_v : SatakeParameter (k + 1)),
            π.HasIntrinsicSatakeParameter v a_v ∧
            π_out.HasIntrinsicSatakeParameter v b_v ∧
            IsSymPowerGL2Satake k a_v b_v

/-- Conjectural specification (weak unramified-almost-everywhere form) of **All-Rank
Rankin–Selberg Tensor Product Functoriality $\mathrm{GL}_{m + 1} \times \mathrm{GL}_{n + 1} \to
\mathrm{GL}_{(m + 1)(n + 1)}$ over Number Fields** (Langlands 1970):
for every number field $K$, all positive ranks $m + 1, n + 1 \ge 1$, and all unitary cuspidal
automorphic representations $\pi_1$ of $\mathrm{GL}_{m + 1}(\mathbb{A}_K)$ and $\pi_2$ of
$\mathrm{GL}_{n + 1}(\mathbb{A}_K)$, there exists an isobaric automorphic representation $\Pi$ of
$\mathrm{GL}_{(m + 1)(n + 1)}(\mathbb{A}_K)$ whose unramified local Satake parameter equals
`a₁.tensor a₂` at cofinitely many finite places of $K$. -/
def Claim.rankin_selberg_tensor_product : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m n : ℕ)
    (π₁ : UnitaryCuspidalAutomorphicRep K (m + 1))
    (π₂ : UnitaryCuspidalAutomorphicRep K (n + 1)),
    ∃ π_out : IsobaricAutomorphicRep K ((m + 1) * (n + 1)),
      ∀ᶠ v : FinPlace K in Filter.cofinite,
        ∃ (a₁ : SatakeParameter (m + 1)) (a₂ : SatakeParameter (n + 1)),
          π₁.HasIntrinsicSatakeParameter v a₁ ∧
          π₂.HasIntrinsicSatakeParameter v a₂ ∧
          π_out.HasIntrinsicSatakeParameter v (a₁.tensor a₂)

end TruthMines.Results.GlobalLanglandsFunctoriality

end
