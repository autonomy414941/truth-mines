/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.GlobalLanglandsFunctoriality.Statement
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalFixedCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RankOneCharacters
public import TruthMines.Core.NumberTheory.Automorphic.RankOne
public import TruthMines.Core.NumberTheory.Arith.CFT.GalMatch
import TruthMines.Core.NumberTheory.Arith.Artin.EulerMultiplicity
import TruthMines.Core.NumberTheory.Arith.Artin.Line
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Rank-One Non-Vacuity, Class-Field-Theory Satake Calibration, and $L$-Group Orbit Identities

Companion calibration module for `TruthMines.Results.GlobalLanglandsFunctoriality.Statement`:

1. **Unconditional Non-Vacuity of `UnitaryCuspidalAutomorphicRep` and `IsobaricAutomorphicRep`**:
   - `unitaryCuspidalOfHecke K η : UnitaryCuspidalAutomorphicRep K 1` constructs an explicit
     Petersson-embedded irreducible unitary cuspidal automorphic representation of
     $\mathrm{GL}_1(\mathbb{A}_K)$ over every number field $K$ for every finite-order Hecke
     character $\eta \in \widehat{C_K}^{\mathrm{fin}}$, proving `Nonempty (UnitaryCuspidalAutomorphicRep K 1)`.
   - `isobaricOfCuspidal` embeds any unitary cuspidal representation into `IsobaricAutomorphicRep`
     with zero real shift, and `isobaricAutomorphicRep_nonempty K N` proves
     `Nonempty (IsobaricAutomorphicRep K N)` for every number field $K$ and every rank $N \ge 0$.
2. **Intrinsic Spherical Hecke Satake Parameter & Class-Field-Theory Reciprocity Calibration**:
   - `unitaryCuspidalOfHecke_hasIntrinsicSatakeParameter` proves that at every unramified finite
     place `v : FinPlace K`, `unitaryCuspidalOfHecke K η` has intrinsic spherical-Hecke Satake
     parameter `SatakeParameter.ofUnramifiedHecke η v hv`.
   - `strong_artin_conjecture_dim_one` proves unconditionally the complete 1-dimensional case
     ($\dim A = 1$) of `Claim.strong_artin_conjecture` over every number field $F$, confirming
     end-to-end alignment of arithmetic Frobenius, local uniformizers, and inverse Euler polynomials
     $\det(1 - X \cdot \mathrm{Frob}_v \mid V^{I_v})$.
3. **Two-Sided Restriction-of-Scalars $\mathrm{GL}$ $L$-Group Orbit & Identity Calibration**:
   - `lgroupOfDiag_pow_dual` proves that in ${}^L(\prod_j \operatorname{Res}_{F_j / F} \mathrm{GL}_{d_j + 1})_{E / F}$
     (for any Galois extension $E / F$, solvable or non-solvable, and any non-normal subfields
     $F_j / F$), the $(j, \tau)$-block of $(y_v)^m$ for $y_v = \mathrm{lgroupOfDiag}(d, \sigma_v)$
     equals the ordered Frobenius cycle product $\prod_{r = 0}^{m - 1} \mathrm{diag}(d_{j, \sigma_v^{-r} \circ \tau})$.
   - `identity_lgroup_isAlgebraic` and `identity_lgroup_transfer_matches` verify that the identity
     $L$-homomorphism satisfies `IsAlgebraicResGLLHom` and transfers `IsLocalLGroupSatakeLift` to
     `IsLocalTargetLGroupSatakeMatch` identically across arbitrary field towers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Topology TopologicalSpace MeasureTheory Matrix NumberField Polynomial
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.CompactOpenHecke
open TruthMines.Core.NumberTheory.Transcendence
open scoped BigOperators Classical InnerProductSpace

namespace TruthMines.Results.GlobalLanglandsFunctoriality

local instance : CFT.Full :=
  TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory

/-! ### 1. Finite-Order Hecke Characters on the Connected Split Center & Rank-One Petersson Embedding -/

/-- Every finite-order Hecke determinant character is trivial on the connected positive-real
split center $\mathbb{R} \hookrightarrow Z(\mathrm{GL}_n(\mathbb{A}_K))$. -/
theorem heckeDetCharacter_splitCenter {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (η : CFT.Hecke K) (t : ℝ) :
    Global.heckeDetCharacter n η (Global.splitCenter (K := K) n t) = 1 := by
  let f : ℝ → Idele K := fun s =>
    Idele.unitsEquiv.symm (GeneralLinearGroup.det (Global.splitCenter (K := K) n s))
  have hf : Continuous f :=
    Idele.continuous_unitsEquiv_symm.comp
      (GeneralLinearGroup.continuous_det.comp (Global.continuous_splitCenter (K := K) n))
  have hlc : IsLocallyConstant (fun s : ℝ => η (f s)) :=
    η.locallyConstant.comp_continuous hf
  have heq : η (f t) = η (f 0) := hlc.apply_eq_of_preconnectedSpace t 0
  have hf0 : f 0 = 1 := by
    simp [f]
  apply Units.ext
  change (η (f t) : ℂ) = 1
  rw [heq, hf0, map_one]
  rfl

/-- `Global.rankOneHeckeCusp μ η` transforms under `Global.splitCenter 1` by the trivial character
`1 : Multiplicative ℝ →* Circle`. -/
def rankOneFixedCusp {K : Type*} [Field K] [NumberField K]
    (μ : Measure (Global.normOneGL 1 K)) [μ.IsHaarMeasure] (η : CFT.Hecke K) :
    Global.squareCuspWithCharacter (1 : Multiplicative ℝ →* Circle) μ :=
  ⟨Global.rankOneHeckeCusp μ η, fun g t => by
    change (Global.heckeDetCharacter 1 η (g * Global.splitCenter 1 t) : ℂ) * 1 =
      (((1 : Multiplicative ℝ →* Circle) (Multiplicative.ofAdd t) : Circle) : ℂ) *
        ((Global.heckeDetCharacter 1 η g : ℂ) * 1)
    rw [map_mul, Units.val_mul, heckeDetCharacter_splitCenter]
    simp⟩

theorem rankOnePeterssonVector_ne_zero {K : Type*} [Field K] [NumberField K]
    (μ : Measure (Global.normOneGL 1 K)) [μ.IsHaarMeasure] (η : CFT.Hecke K) :
    Global.centralCuspToL2 (1 : Multiplicative ℝ →* Circle) μ (rankOneFixedCusp μ η) ≠ 0 := by
  intro hzero
  have hzero' : Global.cuspToL2 μ (Global.rankOneHeckeCusp μ η) = Global.cuspToL2 μ 0 := by
    simpa [Global.centralCuspToL2, rankOneFixedCusp] using hzero
  have h1 :=
    (Global.cuspToL2_eq_iff μ (Global.rankOneHeckeCusp μ η) 0).mp hzero' (1 : Global.normOneGL 1 K)
  change (Global.rankOneHeckeCusp μ η).val.val (1 : AdelicGL 1 K) = 0 at h1
  simp [Global.rankOneHeckeCusp_apply] at h1

theorem ambientCuspAction_rankOnePeterssonVector {K : Type*} [Field K] [NumberField K]
    (μ : Measure (Global.normOneGL 1 K)) [μ.IsHaarMeasure] (η : CFT.Hecke K)
    (g : AdelicGL 1 K) :
    Global.ambientCuspAction μ Nat.one_pos (1 : Multiplicative ℝ →* Circle) g
        (Global.centralCuspToL2 (1 : Multiplicative ℝ →* Circle) μ (rankOneFixedCusp μ η)) =
      (Global.heckeDetCharacter 1 η g : ℂ) •
        Global.centralCuspToL2 (1 : Multiplicative ℝ →* Circle) μ (rankOneFixedCusp μ η) := by
  obtain ⟨h, hval, hinter⟩ :=
    Global.cuspHilbertAction_intertwines Nat.one_pos (1 : Multiplicative ℝ →* Circle) μ
      (rankOneFixedCusp μ η) g
  have hh : h = (Global.heckeDetCharacter 1 η g : ℂ) • rankOneFixedCusp μ η := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [hval x]
    change (Global.heckeDetCharacter 1 η (x * g) : ℂ) * 1 =
      (Global.heckeDetCharacter 1 η g : ℂ) * ((Global.heckeDetCharacter 1 η x : ℂ) * 1)
    rw [map_mul, Units.val_mul]
    ring
  have hsub := congrArg Subtype.val hinter
  change (Global.centralCuspToL2 (1 : Multiplicative ℝ →* Circle) μ h) =
    Global.ambientCuspAction μ Nat.one_pos (1 : Multiplicative ℝ →* Circle) g
      (Global.centralCuspToL2 (1 : Multiplicative ℝ →* Circle) μ (rankOneFixedCusp μ η)) at hsub
  rw [← hsub, hh, map_smul]

/-- Explicit Petersson-embedded irreducible unitary cuspidal automorphic representation of
$\mathrm{GL}_1(\mathbb{A}_K)$ attached to a finite-order Hecke character $\eta : \mathrm{Hecke}\ K$. -/
def unitaryCuspidalOfHecke (K : Type*) [Field K] [NumberField K] (η : CFT.Hecke K) :
    UnitaryCuspidalAutomorphicRep K 1 :=
  let μ : Measure (Global.normOneGL 1 K) := Measure.haar
  let v₀ : Global.normOneL2 1 μ :=
    Global.centralCuspToL2 (1 : Multiplicative ℝ →* Circle) μ (rankOneFixedCusp μ η)
  let u₀ : Global.normOneL2 1 μ := ((‖v₀‖ : ℂ)⁻¹) • v₀
  have hv₀ : v₀ ≠ 0 := rankOnePeterssonVector_ne_zero μ η
  have hnorm_v₀ : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
  have hu₀ : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, hnorm_v₀]
  { hn := Nat.one_pos
    H := ℂ
    ρ := Spherical.twistHilbertAction (1 : AdelicGL 1 K →* (ℂ →L[ℂ] ℂ))
      (Global.heckeDetCharacter 1 η)
    stronglyContinuous := fun c => by
      change Continuous fun g : AdelicGL 1 K => (Global.heckeDetCharacter 1 η g : ℂ) * c
      exact Continuous.mul (Global.continuous_detChar_val (n := 1) η) continuous_const
    unitary := fun g => by
      symm
      apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      intro x y
      change ⟪(Global.heckeDetCharacter 1 η g⁻¹ : ℂ) * x, y⟫_ℂ =
        ⟪x, (Global.heckeDetCharacter 1 η g : ℂ) * y⟫_ℂ
      simp only [RCLike.inner_apply, map_mul]
      have hnorm : ‖(Global.heckeDetCharacter 1 η g : ℂ)‖ = 1 :=
        η.norm_coe_apply _
      have hconj : (starRingEnd ℂ) (Global.heckeDetCharacter 1 η g⁻¹ : ℂ) =
          (Global.heckeDetCharacter 1 η g : ℂ) := by
        have hmul : (Global.heckeDetCharacter 1 η g⁻¹ : ℂ) * (Global.heckeDetCharacter 1 η g : ℂ) = 1 := by
          rw [← Units.val_mul, map_inv, inv_mul_cancel, Units.val_one]
        have hnorm_inv : ‖(Global.heckeDetCharacter 1 η g⁻¹ : ℂ)‖ = 1 :=
          η.norm_coe_apply _
        have hconj_mul :
            (Global.heckeDetCharacter 1 η g⁻¹ : ℂ) *
              (starRingEnd ℂ) (Global.heckeDetCharacter 1 η g⁻¹ : ℂ) = 1 := by
          rw [Complex.mul_conj', hnorm_inv]
          norm_num
        exact mul_left_cancel₀ (Global.heckeDetCharacter 1 η g⁻¹).ne_zero (hconj_mul.trans hmul.symm)
      rw [hconj]
      ring
    irreducible := fun c hc => by
      apply top_unique
      intro y _
      apply Submodule.le_topologicalClosure
      have hmem : c ∈ Submodule.span ℂ
          (Set.range fun g : AdelicGL 1 K =>
            Spherical.twistHilbertAction (1 : AdelicGL 1 K →* (ℂ →L[ℂ] ℂ))
              (Global.heckeDetCharacter 1 η) g c) := by
        apply Submodule.subset_span
        refine ⟨1, ?_⟩
        simp
      simpa [smul_eq_mul, div_mul_cancel₀ _ hc] using Submodule.smul_mem _ (y / c) hmem
    μ := μ
    χ := 1
    continuous_χ := continuous_const
    embed :=
      { toLinearMap := LinearMap.toSpanSingleton ℂ (Global.normOneL2 1 μ) u₀
        norm_map' := fun c => by
          change ‖c • u₀‖ = ‖c‖
          rw [norm_smul, hu₀, mul_one] }
    embed_mem_cusp := fun c => by
      change c • u₀ ∈ Global.cuspidalHilbertSubmodule μ
      have hv_mem : v₀ ∈ Global.cuspidalHilbertSubmodule μ :=
        (Global.cuspidalPeterssonVector (1 : Multiplicative ℝ →* Circle) μ (rankOneFixedCusp μ η)).property
      exact Submodule.smul_mem _ c (Submodule.smul_mem _ _ hv_mem)
    intertwines := fun g c => by
      change ((Global.heckeDetCharacter 1 η g : ℂ) * c) • u₀ =
        Global.ambientCuspAction μ Nat.one_pos (1 : Multiplicative ℝ →* Circle) g (c • u₀)
      dsimp only [u₀]
      rw [map_smul, map_smul, ambientCuspAction_rankOnePeterssonVector,
        smul_smul, smul_smul, smul_smul]
      congr 1
      ring }

/-- `UnitaryCuspidalAutomorphicRep K 1` is unconditionally inhabited over every number field $K$. -/
theorem unitaryCuspidalAutomorphicRep_rankOne_nonempty (K : Type*) [Field K] [NumberField K] :
    Nonempty (UnitaryCuspidalAutomorphicRep K 1) :=
  ⟨unitaryCuspidalOfHecke K 1⟩

/-- Single-summand isobaric wrapper embedding any `UnitaryCuspidalAutomorphicRep K (n + 1)` into
`IsobaricAutomorphicRep K (n + 1)` with zero real shift $\sigma_0 = 0$. -/
def isobaricOfCuspidal {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (π : UnitaryCuspidalAutomorphicRep K (n + 1)) :
    IsobaricAutomorphicRep K (n + 1) where
  numSummands := 1
  summandPredRank := fun _ => n
  rank_sum := by simp
  summandRealShift := fun _ => 0
  cuspidalSummand := fun _ => π

@[simp] theorem placeRealShiftUnit_zero {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) : placeRealShiftUnit v 0 = 1 := by
  apply Units.ext
  simp [placeRealShiftUnit]

/-- On `isobaricOfCuspidal π`, `IsobaricAutomorphicRep.HasIntrinsicSatakeParameter` agrees
identically with `UnitaryCuspidalAutomorphicRep.HasIntrinsicSatakeParameter`. -/
theorem isobaricOfCuspidal_hasIntrinsicSatakeParameter_iff
    {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (π : UnitaryCuspidalAutomorphicRep K (n + 1)) (v : FinPlace K)
    (b : SatakeParameter (n + 1)) :
    (isobaricOfCuspidal π).HasIntrinsicSatakeParameter v b ↔
      π.HasIntrinsicSatakeParameter v b := by
  let i₀ : Fin (isobaricOfCuspidal π).numSummands := ⟨0, Nat.one_pos⟩
  have huniv : (Finset.univ : Finset (Fin (isobaricOfCuspidal π).numSummands)) = {i₀} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (Nat.lt_one_iff.mp i.2)
  have hbind : ∀ f : Fin (isobaricOfCuspidal π).numSummands → Multiset ℂˣ,
      (Finset.univ : Finset (Fin (isobaricOfCuspidal π).numSummands)).val.bind f = f i₀ := by
    intro f
    rw [huniv]
    exact Multiset.singleton_bind i₀ f
  constructor
  · rintro ⟨a, ha, heig⟩
    have hb : b = a i₀ := by
      apply Subtype.ext
      change b.eigenvalues = (a i₀).eigenvalues
      rw [hbind] at heig
      simpa [isobaricOfCuspidal] using heig
    rw [hb]
    exact ha i₀
  · intro hb
    refine ⟨fun _ => b, fun _ => hb, ?_⟩
    rw [hbind]
    simp [isobaricOfCuspidal]

/-- `IsobaricAutomorphicRep K N` is unconditionally inhabited for every number field $K$ and every
rank $N \ge 0$ (realized as the $N$-fold isobaric sum $\mathbf{1} \boxplus \cdots \boxplus \mathbf{1}$). -/
theorem isobaricAutomorphicRep_nonempty (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    Nonempty (IsobaricAutomorphicRep K N) :=
  ⟨{ numSummands := N
     summandPredRank := fun _ => 0
     rank_sum := by simp
     summandRealShift := fun _ => 0
     cuspidalSummand := fun _ => unitaryCuspidalOfHecke K 1 }⟩

/-! ### 2. Intrinsic Spherical Hecke Satake Parameter & Rank-One Strong Artin Reciprocity -/

/-- At every finite place `v : FinPlace K`, the trivial 1-dimensional adelic representation of
$\mathrm{GL}_1(\mathbb{A}_K)$ has intrinsic Satake parameter `{1}`. -/
theorem trivialAdelicSatakeParameter_rankOne {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) :
    Spherical.IsAdelicSatakeParameter (1 : AdelicGL 1 K →* (ℂ →L[ℂ] ℂ)) v ⟨{1}, rfl⟩ := by
  classical
  obtain ⟨a, ⟨ha, hcard⟩, _⟩ :=
    Spherical.existsUnique_trivialAdelicSatakeParameter (K := K) 0 v
  suffices h : a = ⟨{1}, rfl⟩ by
    rwa [← h]
  obtain ⟨α, hα⟩ := Multiset.card_eq_one.mp a.2
  let g : FinitePlaceGL 1 v :=
    Spherical.uniformizerDiagonal v (Spherical.constantCartanWeight 1 1).val
  have hg_center : g ∈ Submonoid.center (FinitePlaceGL 1 v) :=
    Spherical.constantDiagonal_mem_center (n := 1) v 1
  have hfinset : (sphericalCosetSupport_finite v g).toFinset = {QuotientGroup.mk g} := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
    change c ∈ doubleCosetSupport (Spherical.Hyperspecial 1 v) g ↔ _
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, w, hw, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
      rw [Submonoid.mem_center_iff.mp hg_center u, mul_assoc]
      symm
      apply QuotientGroup.eq.mpr
      change g⁻¹ * (g * (u * w)) ∈ Spherical.Hyperspecial 1 v
      rw [inv_mul_cancel_left]
      exact (Spherical.Hyperspecial 1 v).mul_mem hu hw
    · rintro rfl
      exact ⟨g, DoubleCoset.mem_doubleCoset_self _ _ g, rfl⟩
  have hcard1 : ((sphericalCosetSupport_finite v g).toFinset.card : ℂ) = 1 := by
    rw [hfinset]
    simp
  have hval1 :
      Spherical.parameterCharacter a
        (Spherical.finitePlaceNormalizedSatake 0 v
          (Spherical.cartanOperator v (Spherical.constantCartanWeight 1 1))) = 1 := by
    exact (hcard g).trans hcard1
  let W := Spherical.hilbertFixed
    ((1 : AdelicGL 1 K →* (ℂ →L[ℂ] ℂ)).comp (placeGLEmbed 1 (.fin v)))
    (Spherical.Hyperspecial 1 v)
  let : Nontrivial W := ha.1
  have hcent := ha.central_eulerCoefficient
  have hact := ha.2 (Spherical.cartanOperator v (Spherical.constantCartanWeight 1 1))
  have heq_alg :
      algebraMap ℂ (Module.End ℂ W)
        (Spherical.parameterCharacter a
          (Spherical.finitePlaceNormalizedSatake 0 v
            (Spherical.cartanOperator v (Spherical.constantCartanWeight 1 1)))) =
      algebraMap ℂ (Module.End ℂ W) ((-1 : ℂ) ^ 1 * a.eulerPolynomial.coeff 1) :=
    hact.symm.trans hcent
  have heq_coeff :
      Spherical.parameterCharacter a
        (Spherical.finitePlaceNormalizedSatake 0 v
          (Spherical.cartanOperator v (Spherical.constantCartanWeight 1 1))) =
      (-1 : ℂ) ^ 1 * a.eulerPolynomial.coeff 1 :=
    (algebraMap ℂ (Module.End ℂ W)).injective heq_alg
  have hpoly : a.eulerPolynomial = 1 - C (α : ℂ) * X := by
    unfold SatakeParameter.eulerPolynomial SatakeParameter.eigenvalues
    rw [hα]
    simp
  have hα_val : (α : ℂ) = 1 := by
    rw [hval1, hpoly] at heq_coeff
    have hc1 : (1 - C (α : ℂ) * X : Polynomial ℂ).coeff 1 = -(α : ℂ) := by
      rw [Polynomial.coeff_sub, ← Polynomial.C_1, Polynomial.coeff_C,
        ite_eq_right Nat.one_ne_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, zero_sub]
    rw [hc1] at heq_coeff
    linear_combination -heq_coeff
  have hα1 : α = 1 := Units.ext hα_val
  apply Subtype.ext
  rw [hα, hα1]

/-- At every unramified finite place `v : FinPlace K` of $\eta$, `unitaryCuspidalOfHecke K η`
has intrinsic spherical-Hecke Satake parameter `SatakeParameter.ofUnramifiedHecke η v hv`. -/
theorem unitaryCuspidalOfHecke_hasIntrinsicSatakeParameter
    {K : Type*} [Field K] [NumberField K] (η : CFT.Hecke K)
    (v : FinPlace K) (hv : η.Unramified v) :
    (unitaryCuspidalOfHecke K η).HasIntrinsicSatakeParameter v
      (SatakeParameter.ofUnramifiedHecke η v hv) := by
  have htriv := trivialAdelicSatakeParameter_rankOne (K := K) v
  have htwist := htriv.detTwist η hv
  have hparam :
      SatakeParameter.twistHecke η v hv (⟨{1}, rfl⟩ : SatakeParameter 1) =
        SatakeParameter.ofUnramifiedHecke η v hv := by
    apply Subtype.ext
    change (SatakeParameter.twistHecke η v hv (⟨{1}, rfl⟩ : SatakeParameter 1)).1 =
      (SatakeParameter.ofUnramifiedHecke η v hv).1
    simp [SatakeParameter.twistHecke, SatakeParameter.twist, SatakeParameter.ofUnramifiedHecke,
      SatakeParameter.eigenvalues]
  rwa [hparam] at htwist

/-- Exact all-unramified-places Class-Field-Theory Satake calibration for 1-dimensional Galois
characters $\chi : \mathrm{GalChar}\ F$: at every finite place `v : FinPlace F` where $\chi$ is
unramified, `unitaryCuspidalOfHecke F χ.hecke` is hyperspecial-unramified at `v` and its intrinsic
Satake Euler polynomial equals `(χ.toArtin.localPoly v).map (algebraMap qbar ℂ)`. -/
theorem strong_artin_galChar_all_unramified
    (F : IntermediateField ℚ ℂ) [NumberField F] (χ : CFT.GalChar F)
    (v : FinPlace F) (hv : χ.IsUnramified v) :
    ∃ a_v : SatakeParameter 1,
      (unitaryCuspidalOfHecke F χ.hecke).HasIntrinsicSatakeParameter v a_v ∧
      a_v.eulerPolynomial = (χ.toArtin.localPoly v).map (algebraMap qbar ℂ) := by
  have hm : CFT.Match χ χ.hecke := χ.match_hecke
  have hv_hecke : χ.hecke.Unramified v := (hm.isUnramified_iff v).mp hv
  refine ⟨SatakeParameter.ofUnramifiedHecke χ.hecke v hv_hecke,
    unitaryCuspidalOfHecke_hasIntrinsicSatakeParameter χ.hecke v hv_hecke, ?_⟩
  rw [Artin.localPoly_char, ← hm.euler_eq_atPrime v]
  simp [SatakeParameter.eulerPolynomial, SatakeParameter.ofUnramifiedHecke,
    SatakeParameter.eigenvalues]

/-- **Unconditional Proof of the 1-Dimensional Case of `Claim.strong_artin_conjecture`**:
for every number field $F$ and every 1-dimensional continuous Artin representation
`A : Artin qbar (GK F)` (`A.dim = 1`), there exists an irreducible unitary cuspidal automorphic
representation $\pi_{\mathrm{out}}$ of $\mathrm{GL}_1(\mathbb{A}_F)$ whose intrinsic spherical-Hecke
Satake Euler polynomial matches `(A.localPoly v).map (algebraMap qbar ℂ)` at cofinitely many finite
places $v$ of $F$. -/
theorem strong_artin_conjecture_dim_one
    (F : IntermediateField ℚ ℂ) [NumberField F] (A : Artin qbar (GK F))
    (hdim : A.dim = 1) :
    ∃ (n : ℕ) (_ : A.dim = n + 1) (π_out : UnitaryCuspidalAutomorphicRep F (n + 1)),
      ∀ᶠ v : FinPlace F in Filter.cofinite,
        ∃ a_v : SatakeParameter (n + 1),
          π_out.HasIntrinsicSatakeParameter v a_v ∧
          a_v.eulerPolynomial = (A.localPoly v).map (algebraMap qbar ℂ) := by
  obtain ⟨χ₀, hχ⟩ := A.exists_toArtin hdim
  let χ : CFT.GalChar F := χ₀
  have hm : CFT.Match χ χ.hecke := CFT.GalChar.match_hecke χ
  refine ⟨0, hdim, unitaryCuspidalOfHecke F χ.hecke, ?_⟩
  filter_upwards [(CFT.GalChar.hecke χ).eventually_unramified] with v hv_hecke
  have hv_gal : χ.IsUnramified v := (hm.isUnramified_iff v).mpr hv_hecke
  obtain ⟨a_v, ha_v, hpoly⟩ := strong_artin_galChar_all_unramified F χ v hv_gal
  have hcongr : A.localPoly v = χ.toArtin.localPoly v :=
    (Artin.isMultiplicative_localPoly v).congr hχ
  exact ⟨a_v, ha_v, hpoly.trans (by rw [hcongr])⟩

/-! ### 3. Two-Sided $\operatorname{Res}\text{-}\mathrm{GL}$ $L$-Group Orbit Product & Identity Calibration -/

/-- For any finite extension tower $F \le F_j \le E$ and any semisimple diagonal element
$y = \mathrm{lgroupOfDiag}(d, \sigma) \in {}^L(\prod_{j < s} \operatorname{Res}_{F_j / F} \mathrm{GL}_{d_j + 1})_{E / F}$,
the Galois component of $y^m$ is $\sigma^m$ and the $(j, \tau)$-block of $y^m$ is the ordered
Frobenius cycle product $\prod_{r = 0}^{m - 1} \mathrm{diag}(d_{j, \sigma^{-r} \circ \tau})$. -/
theorem lgroupOfDiag_gal_pow {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ)
    (d_val : ∀ j : Fin s, RelFieldEmb (F_src j) (hF j) e → Fin (d j + 1) → ℂˣ)
    (σ : RelGal e) (m : ℕ) :
    ((lgroupOfDiag e hF d d_val σ) ^ m).gal = σ ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact congrArg (· * σ) ih

theorem lgroupOfDiag_pow_dual {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ)
    (d_val : ∀ j : Fin s, RelFieldEmb (F_src j) (hF j) e → Fin (d j + 1) → ℂˣ)
    (σ : RelGal e) (m : ℕ) (j : Fin s) (τ : RelFieldEmb (F_src j) (hF j) e) :
    ((lgroupOfDiag e hF d d_val σ) ^ m).dual j τ =
      ((List.range m).map fun r =>
        Gn.diag (d_val j (relGalActEmb ((σ⁻¹) ^ r) τ))).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    change ((lgroupOfDiag e hF d d_val σ ^ m).dual j τ) *
      Gn.diag (d_val j (relGalActEmb ((lgroupOfDiag e hF d d_val σ ^ m).gal)⁻¹ τ)) = _
    rw [ih, lgroupOfDiag_gal_pow, inv_pow]

/-- The identity $L$-homomorphism on ${}^L(\prod_{j < s} \operatorname{Res}_{F_j / F} \mathrm{GL}_{d_j + 1})_{E / F}$
is an algebraic $L$-homomorphism (`IsAlgebraicResGLLHom`). -/
theorem identity_lgroup_isAlgebraic {F E : IntermediateField ℚ ℂ} {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ}
    (e : F ≤ E) (hF : ∀ j, F ≤ F_src j) (d : Fin s → ℕ) :
    IsAlgebraicResGLLHom e hF hF d d (MonoidHom.id (ResGLDualLGroup e hF d)) :=
  ⟨fun _ => rfl, fun k τ' a b =>
    ⟨MvPolynomial.X (Sum.inl ⟨k, τ', a, b⟩), fun g => by simp [resGLDualInl, resGLDualCoordEval]⟩⟩

/-- Across arbitrary finite Galois extensions $E / F$ (including non-solvable $E / F$) and arbitrary
intermediate fields $F \le F_j \le E$, the identity $L$-homomorphism sends every
`IsLocalLGroupSatakeLift` witness directly to an `IsLocalTargetLGroupSatakeMatch` witness on
`fun j => isobaricOfCuspidal (π j)`. -/
theorem identity_lgroup_transfer_matches {F E : IntermediateField ℚ ℂ}
    [NumberField F] [NumberField E] {s : ℕ}
    {F_src : Fin s → IntermediateField ℚ ℂ} [∀ j, NumberField (F_src j)]
    (e : F ≤ E) (hgal : letI := incAlg e; IsGalois F E) (hF : ∀ j, F ≤ F_src j)
    (d : Fin s → ℕ)
    (π : ∀ j : Fin s, UnitaryCuspidalAutomorphicRep (F_src j) (d j + 1))
    (v : FinPlace F)
    (d_val : ∀ j : Fin s, RelFieldEmb (F_src j) (hF j) e → Fin (d j + 1) → ℂˣ)
    (hlift : IsLocalLGroupSatakeLift e hgal hF d π v d_val) :
    IsLocalTargetLGroupSatakeMatch e hF d (fun j => isobaricOfCuspidal (π j)) v
      ((MonoidHom.id (ResGLDualLGroup e hF d))
        (lgroupOfDiag e hF d d_val (frobGal e hgal v))) := by
  intro j τ
  obtain ⟨a_w, ha_w, hpoly⟩ := hlift j τ
  refine ⟨a_w, (isobaricOfCuspidal_hasIntrinsicSatakeParameter_iff (π j) _ a_w).mpr ha_w, ?_⟩
  rw [MonoidHom.id_apply, lgroupOfDiag_pow_dual]
  exact hpoly.symm

end TruthMines.Results.GlobalLanglandsFunctoriality

end
