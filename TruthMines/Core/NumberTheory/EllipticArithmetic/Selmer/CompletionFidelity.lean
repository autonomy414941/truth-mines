/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalGroupBanachDivisibility
public import TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwistPoints
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Geometric
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.GeometricTorsion
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.ContinuousExact
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.Representation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Primary
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.Nat.Prime.Defs
import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.StrictCohomologicalDimension
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local completion Kummer isomorphism, local `H¹` completion-closure isomorphism, and `Sel_m` / `Ш` fidelity

For an elliptic curve `W` over a characteristic-`0` field `K` and any complete nontrivially
normed extension `L` of `K` in which `algebraMap K L` has dense range (such as every archimedean
and non-archimedean completion `K_v` of a number field `K`, or `ℝ` and `ℚ_[p]` over `ℚ`), this
module establishes the classical comparison between global algebraic-closure coefficients `W(K̄)`
and local completion-closure coefficients `W(L̄)` in continuous Galois cohomology:

1. **`m`-torsion rigidity** (`isAlgebraic_coords_of_nsmul_eq_zero`, `torsionPointMapEquiv`):
   every affine `m`-torsion point (`m ≠ 0`) of `W` over any extension `L / K` has coordinates
   algebraic over `K`, so `W[m](K̄) ≃+ W[m](L)` whenever `K̄` embeds into `L`.
2. **Local Kummer quotient completion isomorphism** (`localKummerQuotientCompletionEquiv`):
   combining `LocalReduction.exists_formalNsmul_neighborhood` and `LocalReduction.exists_banach_sqrt_near`
   with density of `K` in `L`, every point of `W(L)` is congruent modulo `m • W(L)` to a point
   with `K`-algebraic coordinates, yielding
   `W(K̄)^{G_L} / m W(K̄)^{G_L} ≃+ W(L) / m W(L)`.
3. **Local continuous Galois cohomology completion-closure isomorphism**
   (`localCohomologyCompletionEquiv`): via profinite positive-degree cohomology torsion
   (`Cohomology.nativePositiveCohomology_torsion`) and the Kummer exact sequence comparison,
   `H¹_cont(G_L, W(K̄)) ≃+ H¹_cont(G_L, W(L̄))`.
4. **Exact reconciliation of Mathlib `ContinuousCohomology.tateShafarevich` with classical
   completion-closure `Sel_m` and `Ш`** (`ellipticSelmer_eq_classicalCompletionSelmer`,
   `ellipticTateShafarevich_eq_classicalCompletionTateShafarevich`), instantiated both for every
   number field `K` across all `TruthMines.Core.NumberTheory.Arith.Place K` completions and for
   `ℚ` across `ℝ` and all `ℚ_[p]` (`RatPlace` / `ratCompletion`).

## References

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Remark I.3.10 (equivalence of
  `H¹(G_{K_v}, A(K̄))` and `H¹(G_{K_v}, A(K̄_v))`, also noted in Mathlib's
  `Mathlib.RepresentationTheory.Homological.ContCohomology.Sha`).
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Ch. IV and Ch. X §4.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

/-! ## Section 1: `m`-Torsion Rigidity Over Characteristic-`0` Fields -/

section TorsionRigidity

/-- Any `K`-algebraic element of `L` lies in the image of every `K`-algebra embedding
`AlgebraicClosure K →ₐ[K] L`. -/
theorem mem_range_algHom_of_isAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ι : AlgebraicClosure K →ₐ[K] L) (z : L) (hz : IsAlgebraic K z) :
    ∃ w : AlgebraicClosure K, ι w = z := by
  let p : K[X] := minpoly K z
  have hp_monic : p.Monic := minpoly.monic hz.isIntegral
  let q : (AlgebraicClosure K)[X] := p.map (algebraMap K (AlgebraicClosure K))
  have hq_monic : q.Monic := hp_monic.map _
  have hq_splits : q.Splits := IsAlgClosed.splits q
  have hq_prod : q = (q.roots.map fun r => X - C r).prod := by
    have h := hq_splits.eq_prod_roots
    rw [hq_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hmap_eq : p.map (algebraMap K L) = q.map ι.toRingHom := by
    dsimp [q]
    rw [Polynomial.map_map]
    congr 1
    exact ι.comp_algebraMap.symm
  have hroot_L : (p.map (algebraMap K L)).eval z = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval K z
  rw [hmap_eq, hq_prod, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod] at hroot_L
  rw [Multiset.prod_eq_zero_iff] at hroot_L
  simp only [Multiset.mem_map] at hroot_L
  obtain ⟨_, ⟨_, ⟨r, _, rfl⟩, rfl⟩, hr0⟩ := hroot_L
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr0
  exact ⟨r, (sub_eq_zero.mp hr0).symm⟩

private theorem isAlgebraic_y_of_equation {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) {x y : L} (heq : (W.toAffine.baseChange L).Equation x y)
    (hx : IsAlgebraic K x) : IsAlgebraic K y := by
  let E : IntermediateField K L := IntermediateField.adjoin K {x}
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : Algebra.IsIntegral K E := Algebra.IsIntegral.of_finite K E
  let xE : E := ⟨x, IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)⟩
  let c₁ : E := algebraMap K E W.a₁ * xE + algebraMap K E W.a₃
  let c₀ : E := -(xE ^ 3 + algebraMap K E W.a₂ * xE ^ 2 +
    algebraMap K E W.a₄ * xE + algebraMap K E W.a₆)
  let qE : E[X] := X ^ 2 + C c₁ * X + C c₀
  have hqE_monic : qE.Monic := by
    have hdeg : (C c₁ * X + C c₀).degree < (X ^ 2 : E[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hsplit : qE = X ^ 2 + (C c₁ * X + C c₀) := by dsimp [qE]; ring
    rw [hsplit]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg
  have hyE_int : IsIntegral E y := by
    refine ⟨qE, hqE_monic, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    change y ^ 2 + algebraMap K L W.a₁ * x * y + algebraMap K L W.a₃ * y =
      x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x + algebraMap K L W.a₆ at heq
    rw [← Polynomial.aeval_def]
    dsimp [qE, c₁, c₀, xE]
    simp only [map_add, map_neg, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      IntermediateField.algebraMap_apply]
    change y ^ 2 + (algebraMap K L W.a₁ * x + algebraMap K L W.a₃) * y +
      -(x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x + algebraMap K L W.a₆) = 0
    linear_combination heq
  exact (isIntegral_trans (R := K) (A := E) y hyE_int).isAlgebraic

/-- Over any characteristic-`0` field `K`, every affine `m`-torsion point (`m ≠ 0`) of an
elliptic curve `W / K` over any field extension `L / K` has coordinates algebraic over `K`.

Proved directly via `Kummer.GeometricTorsion.finite_torsion_algebraicallyClosed`: a point with
transcendental `x`-coordinate would produce infinitely many distinct `m`-torsion points over
`AlgebraicClosure (RatFunc K)` under the additive shifts `X ↦ X + c` (`c ∈ K`). -/
theorem isAlgebraic_coords_of_nsmul_eq_zero {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) {x y : L}
    (hns : (W.toAffine.baseChange L).Nonsingular x y)
    (htors : m • (Point.some x y hns : (W.toAffine.baseChange L).Point) = 0) :
    IsAlgebraic K x ∧ IsAlgebraic K y := by
  have hx_alg : IsAlgebraic K x := by
    by_contra hx_not
    have haeval_inj : Function.Injective (Polynomial.aeval (R := K) x) := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      by_contra hp0
      exact hx_not ⟨p, hp0, hp⟩
    let ι_rat : RatFunc K →ₐ[K] L := IsFractionRing.liftAlgHom haeval_inj
    have hι_X : ι_rat RatFunc.X = x := by
      change IsFractionRing.liftAlgHom haeval_inj (algebraMap K[X] (RatFunc K) X) = x
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      exact Polynomial.aeval_X x
    let E : IntermediateField K L := ι_rat.fieldRange
    let eRat : RatFunc K ≃ₐ[K] E := AlgEquiv.ofInjectiveField ι_rat
    have hx_mem_E : x ∈ E := ⟨RatFunc.X, hι_X⟩
    let xE : E := ⟨x, hx_mem_E⟩
    have heRat_symm_x : eRat.symm xE = RatFunc.X := by
      apply eRat.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      exact hι_X.symm
    let F : IntermediateField E L := IntermediateField.adjoin E {y}
    have hy_int_E : IsIntegral E y := by
      let c₁ : E := algebraMap K E W.a₁ * xE + algebraMap K E W.a₃
      let c₀ : E := -(xE ^ 3 + algebraMap K E W.a₂ * xE ^ 2 +
        algebraMap K E W.a₄ * xE + algebraMap K E W.a₆)
      let qE : E[X] := X ^ 2 + C c₁ * X + C c₀
      have hqE_monic : qE.Monic := by
        have hdeg : (C c₁ * X + C c₀).degree < (X ^ 2 : E[X]).degree := by
          rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
          · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
        have hsplit : qE = X ^ 2 + (C c₁ * X + C c₀) := by dsimp [qE]; ring
        rw [hsplit]
        exact (Polynomial.monic_X_pow 2).add_of_left hdeg
      refine ⟨qE, hqE_monic, ?_⟩
      have heq := hns.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      change y ^ 2 + algebraMap K L W.a₁ * x * y + algebraMap K L W.a₃ * y =
        x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x + algebraMap K L W.a₆ at heq
      rw [← Polynomial.aeval_def]
      dsimp [qE, c₁, c₀, xE]
      simp only [map_add, map_neg, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        IntermediateField.algebraMap_apply]
      change y ^ 2 + (algebraMap K L W.a₁ * x + algebraMap K L W.a₃) * y +
        -(x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x + algebraMap K L W.a₆) = 0
      linear_combination heq
    have : FiniteDimensional E F := IntermediateField.adjoin.finiteDimensional hy_int_E
    have hEF_int : Algebra.IsIntegral E F := Algebra.IsIntegral.of_finite E F
    have hEF_alg : Algebra.IsAlgebraic E F := Algebra.IsIntegral.isAlgebraic
    let xF : F := algebraMap E F xE
    let yF : F := ⟨y, IntermediateField.subset_adjoin E {y} (Set.mem_singleton y)⟩
    let jF : F →ₐ[K] L := (F.val).restrictScalars K
    have hjF_x : jF xF = x := rfl
    have hjF_y : jF yF = y := rfl
    have hnsF : (W.toAffine.baseChange F).Nonsingular xF yF := by
      refine (W.toAffine.baseChange_nonsingular jF.injective xF yF).mp ?_
      rw [hjF_x, hjF_y]
      exact hns
    let PF : (W.toAffine.baseChange F).Point := Point.some xF yF hnsF
    have hPF_tors : m • PF = 0 := by
      apply Point.map_injective jF
      rw [map_nsmul, map_zero]
      change m • Point.map (W' := W.toAffine) jF (Point.some xF yF hnsF) = 0
      rw [Point.map_some]
      have hPt_eq : (Point.some (jF xF) (jF yF)
          ((W.toAffine.baseChange_nonsingular jF.injective xF yF).mpr hnsF) :
          (W.toAffine.baseChange L).Point) = Point.some x y hns := by
        rw [Point.some.injEq]
        exact ⟨hjF_x, hjF_y⟩
      rw [hPt_eq]
      exact htors
    let Ω := AlgebraicClosure (RatFunc K)
    have hΩ_char : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    have hWΩ_ell : (W.toAffine.baseChange Ω).IsElliptic :=
      inferInstanceAs (W.map (algebraMap K Ω)).IsElliptic
    have hfin : {Q : (W.toAffine.baseChange Ω).Point | m • Q = 0}.Finite :=
      finite_torsion_algebraicallyClosed (W.toAffine.baseChange Ω) hm
    -- Construct an injection `K ↪ {Q ∈ W(Ω) | m • Q = 0}` via `X ↦ X + c`.
    have hshift_inj (c : K) :
        Function.Injective
          (((IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp
            (Polynomial.aeval (X + C c) : K[X] →ₐ[K] K[X])).toRingHom) := by
      let p_shift : K[X] →ₐ[K] K[X] := Polynomial.aeval (X + C c)
      let p_inv : K[X] →ₐ[K] K[X] := Polynomial.aeval (X - C c)
      have hcomp : p_inv.comp p_shift = AlgHom.id K K[X] := by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, AlgHom.id_apply, p_shift, p_inv,
          Polynomial.aeval_X, map_add, Polynomial.aeval_C, Polynomial.algebraMap_eq,
          sub_add_cancel]
      refine (IsFractionRing.injective K[X] (RatFunc K)).comp ?_
      intro p₁ p₂ hp
      have h1 := congrArg p_inv hp
      simpa [AlgHom.comp_apply] using
        (AlgHom.congr_fun hcomp p₁).symm.trans (h1.trans (AlgHom.congr_fun hcomp p₂))
    let shiftHom (c : K) : RatFunc K →ₐ[K] RatFunc K :=
      IsFractionRing.liftAlgHom (K := RatFunc K)
        (g := (IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp
          (Polynomial.aeval (X + C c) : K[X] →ₐ[K] K[X]))
        (hshift_inj c)
    have hshift_X (c : K) : shiftHom c RatFunc.X = RatFunc.X + algebraMap K (RatFunc K) c := by
      dsimp [shiftHom]
      change IsFractionRing.lift (hshift_inj c) (algebraMap K[X] (RatFunc K) X) = _
      rw [IsFractionRing.lift_algebraMap]
      simp
    let liftHom (c : K) : F →ₐ[K] Ω := by
      let φc : E →ₐ[K] Ω :=
        (IsScalarTower.toAlgHom K (RatFunc K) Ω).comp ((shiftHom c).comp eRat.symm.toAlgHom)
      letI : Algebra E Ω := φc.toRingHom.toAlgebra
      haveI : IsScalarTower K E Ω :=
        IsScalarTower.of_algebraMap_eq fun a => (φc.commutes a).symm
      exact (IsAlgClosed.lift (R := E) (S := F) (M := Ω)).restrictScalars K
    have hliftHom_x (c : K) :
        liftHom c xF = algebraMap (RatFunc K) Ω (RatFunc.X + algebraMap K (RatFunc K) c) := by
      dsimp [liftHom, xF]
      let φc : E →ₐ[K] Ω :=
        (IsScalarTower.toAlgHom K (RatFunc K) Ω).comp ((shiftHom c).comp eRat.symm.toAlgHom)
      let : Algebra E Ω := φc.toRingHom.toAlgebra
      have : IsScalarTower K E Ω :=
        IsScalarTower.of_algebraMap_eq fun a => (φc.commutes a).symm
      change (IsAlgClosed.lift (R := E) (S := F) (M := Ω)) (algebraMap E F xE) = _
      rw [AlgHom.commutes]
      change algebraMap (RatFunc K) Ω (shiftHom c (eRat.symm xE)) = _
      rw [heRat_symm_x, hshift_X, RatFunc.algebraMap_eq_C]
    let liftPt (c : K) : (W.toAffine.baseChange Ω).Point :=
      Point.map (W' := W.toAffine) (liftHom c) PF
    have hlift_tors (c : K) : m • liftPt c = 0 := by
      dsimp [liftPt]
      rw [← map_nsmul, hPF_tors, map_zero]
    have hlift_inj : Function.Injective liftPt := by
      intro c₁ c₂ h12
      dsimp [liftPt, PF] at h12
      rw [Point.map_some, Point.map_some, Point.some.injEq] at h12
      have hx12 := h12.1
      rw [hliftHom_x c₁, hliftHom_x c₂] at hx12
      have hrf := (algebraMap (RatFunc K) Ω).injective hx12
      have hcc := add_left_cancel hrf
      exact (algebraMap K (RatFunc K)).injective hcc
    have hfinK : (Set.univ : Set K).Finite :=
      hfin.preimage (fun a _ b _ hab => hlift_inj hab) |>.subset fun c _ => hlift_tors c
    exact Set.infinite_univ hfinK
  exact ⟨hx_alg, isAlgebraic_y_of_equation W hns.1 hx_alg⟩

/-- **`m`-Torsion Rigidity `W[m](K̄) ≃+ W[m](L)`**:
For every elliptic curve `W / K` over a characteristic-`0` field `K`, every `m ≠ 0`, and every
field extension `L / K` admitting `ι : AlgebraicClosure K →ₐ[K] L`, `Point.map ι` restricts to
an additive isomorphism `W[m](K̄) ≃+ W[m](L)`. -/
def torsionPointMapEquiv {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) [W.IsElliptic] (ι : AlgebraicClosure K →ₐ[K] L)
    {m : ℕ} (hm : m ≠ 0) :
    AddSubgroup.torsionBy (W.toAffine.baseChange (AlgebraicClosure K)).Point (m : ℤ) ≃+
      AddSubgroup.torsionBy (W.toAffine.baseChange L).Point (m : ℤ) := by
  let f : AddSubgroup.torsionBy (W.toAffine.baseChange (AlgebraicClosure K)).Point (m : ℤ) →+
      AddSubgroup.torsionBy (W.toAffine.baseChange L).Point (m : ℤ) :=
    { toFun := fun P =>
        ⟨Point.map (W' := W.toAffine) ι P.1, by
          show (m : ℤ) • Point.map (W' := W.toAffine) ι P.1 = 0
          have hPz : (m : ℤ) • P.1 = 0 := P.2
          rw [← map_zsmul, hPz, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P₁ P₂ => Subtype.ext (map_add _ P₁.1 P₂.1) }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro P₁ P₂ h12
    exact Subtype.ext (Point.map_injective ι (congrArg Subtype.val h12))
  · rintro ⟨Q, hQ⟩
    have hQz : (m : ℤ) • Q = 0 := hQ
    have hQm : m • Q = 0 := (natCast_zsmul Q m).symm.trans hQz
    rcases Q with _ | ⟨x, y, hns⟩
    · exact ⟨0, Subtype.ext (map_zero _)⟩
    · obtain ⟨hx_alg, hy_alg⟩ := isAlgebraic_coords_of_nsmul_eq_zero W hm hns hQm
      obtain ⟨x_bar, hx_bar⟩ := mem_range_algHom_of_isAlgebraic ι x hx_alg
      obtain ⟨y_bar, hy_bar⟩ := mem_range_algHom_of_isAlgebraic ι y hy_alg
      have hns_bar : (W.toAffine.baseChange (AlgebraicClosure K)).Nonsingular x_bar y_bar := by
        refine (W.toAffine.baseChange_nonsingular ι.injective x_bar y_bar).mp ?_
        rw [hx_bar, hy_bar]
        exact hns
      let P_bar : (W.toAffine.baseChange (AlgebraicClosure K)).Point := Point.some x_bar y_bar hns_bar
      have hmap_P : Point.map (W' := W.toAffine) ι P_bar = Point.some x y hns := by
        rw [Point.map_some, Point.some.injEq]
        exact ⟨hx_bar, hy_bar⟩
      have hPbar_tors : (m : ℤ) • P_bar = 0 := by
        apply Point.map_injective ι
        rw [map_zsmul, map_zero, hmap_P]
        exact hQz
      exact ⟨⟨P_bar, hPbar_tors⟩, Subtype.ext hmap_P⟩

end TorsionRigidity

/-! ## Section 2: Algebraic-Closure Comparison and Local Kummer Diagram -/

section AlgebraicClosureComparison

/-- Canonical algebraic-closure ring homomorphism `AlgebraicClosure K →+* AlgebraicClosure L`
attached to `f : K →+* L`, constructed via `f.toAlgebra` to match the exact `IsAlgClosed.lift`
choice inside Mathlib's `Field.absoluteGaloisGroup.map f`.

Unlike `Selmer.Finite.closureEmbedding` (which lifts with respect to an ambient `[Algebra K L]`
instance and pairs with `Selmer.Finite.absRestrict`), constructing the lift through `f.toAlgebra`
gives definitional equivariance with `Field.absoluteGaloisGroup.map (algebraMap K L)`, which is
the restriction homomorphism used in Mathlib's `ContinuousCohomology.tateShafarevich`. -/
def algClosureMapOfRingHom {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  haveI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  (@IsAlgClosed.lift (AlgebraicClosure L) _ _ K _ _ (AlgebraicClosure K) _ _ _ _ _ _ _).toRingHom

theorem algClosureMapOfRingHom_comm_algebraMap {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (a : K) :
    algClosureMapOfRingHom f (algebraMap K (AlgebraicClosure K) a) =
      algebraMap L (AlgebraicClosure L) (f a) := by
  let : Algebra K L := f.toAlgebra
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  let liftHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  exact liftHom.commutes a

theorem algClosureMapOfRingHom_comm_galois {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    algClosureMapOfRingHom f ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) =
      σ.toAlgHom (algClosureMapOfRingHom f x) := by
  let : Algebra K L := f.toAlgebra
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  let liftHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := liftHom.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun a => (liftHom.commutes a).symm
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) (AlgebraicClosure K) x

/-- `algClosureMapOfRingHom (algebraMap K L)` bundled as a `K`-algebra homomorphism
`AlgebraicClosure K →ₐ[K] AlgebraicClosure L`. -/
def algClosureMapAlgHom (K L : Type*) [Field K] [Field L] [Algebra K L] :
    AlgebraicClosure K →ₐ[K] AlgebraicClosure L where
  toRingHom := algClosureMapOfRingHom (algebraMap K L)
  commutes' a := by
    simpa [IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)] using
      algClosureMapOfRingHom_comm_algebraMap (algebraMap K L) a

variable {K : Type} [Field K]

/-- Discrete `TopRep ℤ (Field.absoluteGaloisGroup K)` for `W(AlgebraicClosure K)`. -/
abbrev ellipticTopRep (W : WeierstrassCurve K) :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  discreteTopRep (absPointRep K K W)

/-- Discrete `TopRep ℤ (Field.absoluteGaloisGroup K)` for `W[m](AlgebraicClosure K)`. -/
abbrev ellipticTorsionTopRep (W : WeierstrassCurve K) (m : ℕ) :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  discreteTopRep (repTorsion (absPointRep K K W) m)

/-- Discrete `TopRep ℤ (Field.absoluteGaloisGroup L)` for `W(AlgebraicClosure L)`. -/
abbrev ellipticFieldTopRep (W : WeierstrassCurve K) (L : Type) [Field L] [Algebra K L] :
    TopRep ℤ (Field.absoluteGaloisGroup L) :=
  discreteTopRep (absPointRep K L W)

/-- Discrete `TopRep ℤ (Field.absoluteGaloisGroup L)` for `W[m](AlgebraicClosure L)`. -/
abbrev ellipticFieldTorsionTopRep (W : WeierstrassCurve K) (L : Type) [Field L] [Algebra K L]
    (m : ℕ) :
    TopRep ℤ (Field.absoluteGaloisGroup L) :=
  discreteTopRep (repTorsion (absPointRep K L W) m)

/-- Helper constructing a `Rep` morphism over an arbitrary commutative ring `k` without
triggering `ℤ`-module instance diamonds. -/
def repHomOfFun {k G : Type} [CommRing k] [Group G] {A B : Rep.{0, 0, 0} k G}
    (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : k) x, f (c • x) = c • f x)
    (hint : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) : A ⟶ B :=
  Rep.ofHom
    { toLinearMap := { toFun := f, map_add' := hadd, map_smul' := hsmul }
      isIntertwining' := fun g => LinearMap.ext (fun x => hint g x) }

/-- Canonical isomorphism `TopRep.res φ (discreteTopRep A) ≅ discreteTopRep B` from an
isomorphism `Rep.res φ A ≅ B` of discrete representations over any discrete ring `k`. -/
def resDiscreteTopRepIsoOfIso {k G H : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (φ : H →ₜ* G) {A : Rep.{0, 0, 0} k G} {B : Rep.{0, 0, 0} k H}
    (e : Rep.res φ.toMonoidHom A ≅ B) :
    TopRep.res φ.toMonoidHom (discreteTopRep A) ≅ discreteTopRep B where
  hom := discreteTopHom e.hom
  inv := by
    let ℓ : discreteTopRep B →L[k] TopRep.res φ.toMonoidHom (discreteTopRep A) :=
      ⟨e.inv.hom.toLinearMap, continuous_of_discreteTopology⟩
    let η : _root_.ContIntertwiningMap
        (discreteTopRep B).ρ (TopRep.res φ.toMonoidHom (discreteTopRep A)).ρ :=
      ⟨ℓ, fun g => ContinuousLinearMap.ext (LinearMap.congr_fun (e.inv.hom.isIntertwining' g))⟩
    exact ConcreteCategory.ofHom (C := TopRep.{0, 0, 0} k H)
      (X := discreteTopRep B) (Y := TopRep.res φ.toMonoidHom (discreteTopRep A)) η
  hom_inv_id := by
    ext x
    exact LinearMap.congr_fun (congrArg (fun f => f.hom.toLinearMap) e.hom_inv_id) x
  inv_hom_id := by
    ext x
    exact LinearMap.congr_fun (congrArg (fun f => f.hom.toLinearMap) e.inv_hom_id) x

/-- Canonical isomorphism on `continuousCohomology 1` identifying `TopRep.res φ (discreteTopRep A)`
with `nativeH1 B` given `Rep.res φ A ≅ B`. -/
def resDiscreteH1EquivOfIso {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (φ : H →ₜ* G) {A : Rep.{0, 0, 0} ℤ G} {B : Rep.{0, 0, 0} ℤ H}
    (eRep : Rep.res φ.toMonoidHom A ≅ B) :
    continuousCohomology 1 (TopRep.res φ.toMonoidHom (discreteTopRep A)) ≃+ nativeH1 B := by
  let e := resDiscreteTopRepIsoOfIso φ eRep
  let idH := ContinuousMonoidHom.id H
  let X := TopRep.res φ.toMonoidHom (discreteTopRep A)
  let Y := discreteTopRep B
  let f : TopRep.res idH.toMonoidHom X ⟶ Y := e.hom
  let g : TopRep.res idH.toMonoidHom Y ⟶ X := e.inv
  let fwd := _root_.ContinuousCohomology.map (X := X) (Y := Y) idH f 1
  let bwd := _root_.ContinuousCohomology.map (X := Y) (Y := X) idH g 1
  have hfb : fwd ≫ bwd = 𝟙 _ := by
    have h1 := (_root_.ContinuousCohomology.map_comp idH idH f g 1).symm
    have h2 : _root_.ContinuousCohomology.map (X := X) (Y := X) idH
        (((TopRep.resFunctor idH.toMonoidHom).map f) ≫ g) 1 =
        _root_.ContinuousCohomology.map (X := X) (Y := X) idH (𝟙 X) 1 :=
      congrArg (fun u => _root_.ContinuousCohomology.map (X := X) (Y := X) idH u 1) e.hom_inv_id
    exact h1.trans (h2.trans (_root_.ContinuousCohomology.map_id X 1))
  have hbf : bwd ≫ fwd = 𝟙 _ := by
    have h1 := (_root_.ContinuousCohomology.map_comp idH idH g f 1).symm
    have h2 : _root_.ContinuousCohomology.map (X := Y) (Y := Y) idH
        (((TopRep.resFunctor idH.toMonoidHom).map g) ≫ f) 1 =
        _root_.ContinuousCohomology.map (X := Y) (Y := Y) idH (𝟙 Y) 1 :=
      congrArg (fun u => _root_.ContinuousCohomology.map (X := Y) (Y := Y) idH u 1) e.inv_hom_id
    exact h1.trans (h2.trans (_root_.ContinuousCohomology.map_id Y 1))
  exact
    { toFun := fwd.hom
      invFun := bwd.hom
      left_inv := fun x => congrArg (fun h => h.hom x) hfb
      right_inv := fun x => congrArg (fun h => h.hom x) hbf
      map_add' := map_add fwd.hom }

/-- Canonical isomorphism on `continuousCohomology 1` identifying `TopRep.res φ (discreteTopRep A)`
with `nativeH1 (Rep.res φ A)`. -/
def resDiscreteH1Equiv {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (φ : H →ₜ* G) (A : Rep.{0, 0, 0} ℤ G) :
    continuousCohomology 1 (TopRep.res φ.toMonoidHom (discreteTopRep A)) ≃+
      nativeH1 (Rep.res φ.toMonoidHom A) :=
  resDiscreteH1EquivOfIso φ (Iso.refl _)

/-- Canonical isomorphism `Rep.res φ (repTorsion A m) ≅ repTorsion (Rep.res φ A) m`. -/
def resRepTorsionIso {G H : Type} [Group G] [Group H]
    (φ : H →* G) (A : Rep.{0, 0, 0} ℤ G) (m : ℕ) :
    Rep.res φ (repTorsion A m) ≅ repTorsion (Rep.res φ A) m where
  hom := repHomOfFun (fun x => ⟨x.1, x.2⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  inv := repHomOfFun (fun x => ⟨x.1, x.2⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Canonical isomorphism identifying `H¹_cont(H, TopRep.res φ (discreteTopRep (repTorsion A m)))`
with `nativeH1 (repTorsion (Rep.res φ A) m)`. -/
def resDiscreteTorsionH1Equiv {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (φ : H →ₜ* G) (A : Rep.{0, 0, 0} ℤ G) (m : ℕ) :
    continuousCohomology 1 (TopRep.res φ.toMonoidHom (discreteTopRep (repTorsion A m))) ≃+
      nativeH1 (repTorsion (Rep.res φ.toMonoidHom A) m) :=
  resDiscreteH1EquivOfIso φ (resRepTorsionIso φ.toMonoidHom A m)

variable (L : Type) [Field L] [Algebra K L]

/-- The restricted representation `W(AlgebraicClosure K)` under `G_L` via
`Field.absoluteGaloisGroup.map (algebraMap K L)`. -/
abbrev resAbsPointRep (W : WeierstrassCurve K) : Rep ℤ (Field.absoluteGaloisGroup L) :=
  Rep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom (absPointRep K K W)

theorem resAbsPointRep_locallyConstant (W : WeierstrassCurve K)
    (P : resAbsPointRep L W) :
    IsLocallyConstant (fun g : Field.absoluteGaloisGroup L => (resAbsPointRep L W).ρ g P) :=
  (absPointRep_locallyConstant K K W P).comp_continuous
    (Field.absoluteGaloisGroup.map (algebraMap K L)).continuous_toFun

/-- `G_L`-equivariant morphism `W(AlgebraicClosure K) ⟶ W(AlgebraicClosure L)`. -/
def algClosureToFieldRepHom (W : WeierstrassCurve K) :
    resAbsPointRep L W ⟶ absPointRep K L W :=
  Rep.ofHom
    { toLinearMap := (Point.map (W' := W.toAffine) (algClosureMapAlgHom K L)).toIntLinearMap
      isIntertwining' := fun σ => by
        ext P
        change Point.map (W' := W.toAffine) (algClosureMapAlgHom K L)
            (Point.map (W' := W.toAffine)
              (absAutOver K K (Field.absoluteGaloisGroup.map (algebraMap K L) σ)).toAlgHom P) =
          Point.map (W' := W.toAffine) (absAutOver K L σ).toAlgHom
            (Point.map (W' := W.toAffine) (algClosureMapAlgHom K L) P)
        rcases P with _ | ⟨x, y, hns⟩
        · rfl
        · rw [Point.map_some, Point.map_some, Point.map_some, Point.map_some, Point.some.injEq]
          exact ⟨algClosureMapOfRingHom_comm_galois (algebraMap K L) σ x,
            algClosureMapOfRingHom_comm_galois (algebraMap K L) σ y⟩ }

/-- `G_L`-equivariant morphism on `m`-torsion `W[m](AlgebraicClosure K) ⟶ W[m](AlgebraicClosure L)`. -/
def algClosureToFieldTorsionRepHom (W : WeierstrassCurve K) (m : ℕ) :
    repTorsion (resAbsPointRep L W) m ⟶ repTorsion (absPointRep K L W) m :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun P =>
            ⟨(algClosureToFieldRepHom L W).hom P.1, by
              change m • (algClosureToFieldRepHom L W).hom P.1 = 0
              rw [← map_nsmul]
              have hP : m • P.1 = 0 := P.2
              rw [hP, map_zero]⟩
          map_add' := fun P Q => Subtype.ext (map_add _ P.1 Q.1)
          map_smul' := fun r P => Subtype.ext (map_smul _ r P.1) }
      isIntertwining' := fun σ => by
        ext P
        exact LinearMap.congr_fun ((algClosureToFieldRepHom L W).hom.isIntertwining' σ) P.1 }

/-- `G_L`-equivariant isomorphism `W[m](K̄) ≅ W[m](L̄)` for `m ≠ 0` when `[CharZero K]`. -/
def algClosureToFieldTorsionRepIso [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) :
    repTorsion (resAbsPointRep L W) m ≅ repTorsion (absPointRep K L W) m := by
  let e := torsionPointMapEquiv W (algClosureMapAlgHom K L) hm
  let invLin : repTorsion (absPointRep K L W) m →ₗ[ℤ] repTorsion (resAbsPointRep L W) m :=
    { toFun := fun Q =>
        let P := e.symm ⟨Q.1, (natCast_zsmul Q.1 m).trans Q.2⟩
        ⟨P.1, (natCast_zsmul P.1 m).symm.trans P.2⟩
      map_add' := fun Q₁ Q₂ =>
        Subtype.ext (congrArg Subtype.val
          (map_add e.symm ⟨Q₁.1, (natCast_zsmul Q₁.1 m).trans Q₁.2⟩
            ⟨Q₂.1, (natCast_zsmul Q₂.1 m).trans Q₂.2⟩))
      map_smul' := fun r Q => by
        apply Subtype.ext
        change (e.symm ⟨r • Q.1, _⟩).1 = r • (e.symm ⟨Q.1, _⟩).1
        have h : (⟨r • Q.1, (natCast_zsmul (r • Q.1) m).trans (r • Q).2⟩ :
            AddSubgroup.torsionBy (W.toAffine.baseChange (AlgebraicClosure L)).Point (m : ℤ)) =
            r • ⟨Q.1, (natCast_zsmul Q.1 m).trans Q.2⟩ := rfl
        rw [h, map_zsmul]
        rfl }
  have hleft : ∀ P, invLin ((algClosureToFieldTorsionRepHom L W m).hom P) = P := by
    intro P
    apply Subtype.ext
    exact congrArg Subtype.val (e.left_inv ⟨P.1, (natCast_zsmul P.1 m).trans P.2⟩)
  have hright : ∀ Q, (algClosureToFieldTorsionRepHom L W m).hom (invLin Q) = Q := by
    intro Q
    apply Subtype.ext
    exact congrArg Subtype.val (e.right_inv ⟨Q.1, (natCast_zsmul Q.1 m).trans Q.2⟩)
  refine
    { hom := algClosureToFieldTorsionRepHom L W m
      inv := Rep.ofHom
        { toLinearMap := invLin
          isIntertwining' := fun σ => LinearMap.ext fun Q => by
            have hinj : Function.Injective (algClosureToFieldTorsionRepHom L W m).hom :=
              fun a b hab => by simpa [hleft] using congrArg invLin hab
            apply hinj
            change (algClosureToFieldTorsionRepHom L W m).hom
                (invLin ((repTorsion (absPointRep K L W) m).ρ σ Q)) =
              (algClosureToFieldTorsionRepHom L W m).hom
                ((repTorsion (resAbsPointRep L W) m).ρ σ (invLin Q))
            rw [hright]
            have hint := LinearMap.congr_fun
              ((algClosureToFieldTorsionRepHom L W m).hom.isIntertwining' σ) (invLin Q)
            change (algClosureToFieldTorsionRepHom L W m).hom
                ((repTorsion (resAbsPointRep L W) m).ρ σ (invLin Q)) =
              (repTorsion (absPointRep K L W) m).ρ σ
                ((algClosureToFieldTorsionRepHom L W m).hom (invLin Q)) at hint
            rw [hright] at hint
            exact hint.symm }
      hom_inv_id := by apply Rep.hom_ext; ext P; exact congrArg Subtype.val (hleft P)
      inv_hom_id := by apply Rep.hom_ext; ext Q; exact congrArg Subtype.val (hright Q) }

/-- Induced map on `H¹_cont`: `H¹_cont(G_L, W(K̄)) →+ H¹_cont(G_L, W(L̄))`. -/
def algClosureToFieldEllipticCohomologyHom (W : WeierstrassCurve K) :
    continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
          (ellipticTopRep W)) →+
      continuousCohomology 1 (ellipticFieldTopRep W L) :=
  (nativeCoeffMap (algClosureToFieldRepHom L W)).hom.toAddMonoidHom.comp
    (resDiscreteH1Equiv (Field.absoluteGaloisGroup.map (algebraMap K L))
      (absPointRep K K W)).toAddMonoidHom

/-- Induced isomorphism on torsion `H¹_cont`: `H¹_cont(G_L, W[m](K̄)) ≃+ H¹_cont(G_L, W[m](L̄))`. -/
def algClosureToFieldTorsionCohomologyEquiv [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) :
    continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
          (ellipticTorsionTopRep W m)) ≃+
      continuousCohomology 1 (ellipticFieldTorsionTopRep W L m) := by
  let isoRep := algClosureToFieldTorsionRepIso L W hm
  let eRes := resDiscreteTorsionH1Equiv (Field.absoluteGaloisGroup.map (algebraMap K L))
    (absPointRep K K W) m
  let fwd := nativeCoeffMap isoRep.hom
  let bwd := nativeCoeffMap isoRep.inv
  have hfb : fwd ≫ bwd = 𝟙 _ := by
    rw [nativeCoeffMap_comp_int, isoRep.hom_inv_id, nativeCoeffMap_id_int]
  have hbf : bwd ≫ fwd = 𝟙 _ := by
    rw [nativeCoeffMap_comp_int, isoRep.inv_hom_id, nativeCoeffMap_id_int]
  let eTop : nativeH1 (repTorsion (resAbsPointRep L W) m) ≃+
      nativeH1 (repTorsion (absPointRep K L W) m) :=
    { toFun := fwd.hom
      invFun := bwd.hom
      left_inv := fun x => congrArg (fun f => f.hom x) hfb
      right_inv := fun x => congrArg (fun f => f.hom x) hbf
      map_add' := map_add fwd.hom }
  exact eRes.trans eTop

/-- Induced map `W(K̄)^{G_L} →+ W(L)` via `W(K̄)^{G_L} → W(L̄)^{G_L} ≃+ W(L)`. -/
def algClosureInvariantsToFieldPointsHom [CharZero K] (W : WeierstrassCurve K) :
    (resAbsPointRep L W).ρ.invariants →+ (W.toAffine.baseChange L).Point :=
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  (absBasePointsEquivInvariants K L W).symm.toAddMonoidHom.comp
    ((Rep.invariantsFunctor ℤ (Field.absoluteGaloisGroup L)).map
      (algClosureToFieldRepHom L W)).hom.toAddMonoidHom

theorem mem_range_algClosureInvariantsToFieldPointsHom_iff [CharZero K] (W : WeierstrassCurve K)
    (P : (W.toAffine.baseChange L).Point) :
    P ∈ Set.range (algClosureInvariantsToFieldPointsHom L W) ↔
      match P with
      | 0 => True
      | Point.some x y _ => IsAlgebraic K x ∧ IsAlgebraic K y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let j := algClosureMapAlgHom K L
  let ιL : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  constructor
  · rintro ⟨Qb, rfl⟩
    have hmap : Point.map (W' := W.toAffine) ιL (algClosureInvariantsToFieldPointsHom L W Qb) =
        Point.map (W' := W.toAffine) j Qb.1 :=
      congrArg Subtype.val ((absBasePointsEquivInvariants K L W).apply_symm_apply
        ((Rep.invariantsFunctor ℤ (Field.absoluteGaloisGroup L)).map
          (algClosureToFieldRepHom L W) Qb))
    rcases hQ : algClosureInvariantsToFieldPointsHom L W Qb with _ | ⟨x, y, hns⟩
    · trivial
    · rcases hQb : Qb.1 with _ | ⟨xb, yb, hnsb⟩
      · rw [hQ, hQb, Point.map_some] at hmap
        change Point.some (ιL x) (ιL y) _ = Point.map (W' := W.toAffine) j 0 at hmap
        rw [Point.map_zero] at hmap
        exact nomatch hmap
      · rw [hQ, hQb, Point.map_some, Point.map_some, Point.some.injEq] at hmap
        have hx_alg : IsAlgebraic K (ιL x) := by
          rw [hmap.1]
          exact (isAlgebraic_algHom_iff j j.injective).mpr (Algebra.IsAlgebraic.isAlgebraic xb)
        have hy_alg : IsAlgebraic K (ιL y) := by
          rw [hmap.2]
          exact (isAlgebraic_algHom_iff j j.injective).mpr (Algebra.IsAlgebraic.isAlgebraic yb)
        exact ⟨(isAlgebraic_algHom_iff ιL ιL.injective).mp hx_alg,
          (isAlgebraic_algHom_iff ιL ιL.injective).mp hy_alg⟩
  · intro halg
    rcases P with _ | ⟨x, y, hns⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx_alg, hy_alg⟩ := halg
      obtain ⟨xb, hxb⟩ := mem_range_algHom_of_isAlgebraic j (ιL x)
        ((isAlgebraic_algHom_iff ιL ιL.injective).mpr hx_alg)
      obtain ⟨yb, hyb⟩ := mem_range_algHom_of_isAlgebraic j (ιL y)
        ((isAlgebraic_algHom_iff ιL ιL.injective).mpr hy_alg)
      have hns_Lbar : (W.toAffine.baseChange (AlgebraicClosure L)).Nonsingular (ιL x) (ιL y) :=
        (W.toAffine.baseChange_nonsingular ιL.injective x y).mpr hns
      have hns_bar : (W.toAffine.baseChange (AlgebraicClosure K)).Nonsingular xb yb := by
        refine (W.toAffine.baseChange_nonsingular j.injective xb yb).mp ?_
        rw [hxb, hyb]
        exact hns_Lbar
      let P_bar : (W.toAffine.baseChange (AlgebraicClosure K)).Point := Point.some xb yb hns_bar
      have hPbar_inv : P_bar ∈ (resAbsPointRep L W).ρ.invariants := by
        intro σ
        apply Point.map_injective j
        have hcomm := LinearMap.congr_fun ((algClosureToFieldRepHom L W).hom.isIntertwining' σ) P_bar
        change Point.map (W' := W.toAffine) j ((resAbsPointRep L W).ρ σ P_bar) =
          (absPointRep K L W).ρ σ (Point.map (W' := W.toAffine) j P_bar) at hcomm
        rw [hcomm]
        have hPt : Point.map (W' := W.toAffine) j P_bar =
            Point.map (W' := W.toAffine) ιL (Point.some x y hns) := by
          rw [Point.map_some, Point.map_some, Point.some.injEq]
          exact ⟨hxb, hyb⟩
        rw [hPt]
        change Point.map (W' := W.toAffine) (absAutOver K L σ).toAlgHom
            (Point.map (W' := W.toAffine) ιL (Point.some x y hns)) =
          Point.map (W' := W.toAffine) ιL (Point.some x y hns)
        rw [Point.map_some, Point.map_some, Point.some.injEq]
        exact ⟨σ.commutes x, σ.commutes y⟩
      refine ⟨⟨P_bar, hPbar_inv⟩, ?_⟩
      apply (absBasePointsEquivInvariants K L W).injective
      rw [algClosureInvariantsToFieldPointsHom, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
      apply Subtype.ext
      change Point.map (W' := W.toAffine) j P_bar =
        Point.baseChange L (AlgebraicClosure L) (Point.some x y hns)
      rw [Point.map_some, Point.baseChange, Point.map_some, Point.some.injEq]
      exact ⟨hxb, hyb⟩

/-- Surjectivity of `[m]` on `W(AlgebraicClosure L)` over any characteristic-`0` field `K`. -/
theorem absPointRep_nsmul_surjective [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) :
    Function.Surjective (fun P : absPointRep K L W => m • P) := by
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure L)).injective
  have : (W.toAffine.baseChange (AlgebraicClosure L)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure L))).IsElliptic
  exact nsmul_surjective_algebraicallyClosed (W.toAffine.baseChange (AlgebraicClosure L)) m hm

/-- Classical completion Kummer connecting homomorphism
`W(L) →+ H¹_cont(G_L, W[m](AlgebraicClosure L))`. -/
def fieldKummerHom [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) :
    (W.toAffine.baseChange L).Point →+
      continuousCohomology 1 (ellipticFieldTorsionTopRep W L m) :=
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let U := absPointRep K L W
  let hU := absPointRep_locallyConstant K L W
  let hT := repTorsion_locallyConstant U m hU
  let hs := multiplicationSequence_shortExact U m (absPointRep_nsmul_surjective L W hm)
  (nativeConnecting hs hT hU).toAddMonoidHom.comp
    (absBasePointsEquivInvariants K L W).toAddMonoidHom

/-- Induced map `H¹_cont(G_L, W[m](AlgebraicClosure L)) →+ H¹_cont(G_L, W(AlgebraicClosure L))`. -/
def fieldTorsionInclCohomologyHom (W : WeierstrassCurve K) (m : ℕ) :
    continuousCohomology 1 (ellipticFieldTorsionTopRep W L m) →+
      continuousCohomology 1 (ellipticFieldTopRep W L) :=
  (nativeCoeffMap (repTorsionInclusion (absPointRep K L W) m)).hom.toAddMonoidHom

/-- Local Kummer connecting homomorphism with global `W(K̄)` coefficients:
`W(K̄)^{G_L} →+ H¹_cont(G_L, W[m](K̄))`. -/
def localKummerHom [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) :
    (resAbsPointRep L W).ρ.invariants →+
      continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
          (ellipticTorsionTopRep W m)) :=
  let U := resAbsPointRep L W
  let hU := resAbsPointRep_locallyConstant L W
  let hT := repTorsion_locallyConstant U m hU
  let hs := multiplicationSequence_shortExact U m (absPointRep_nsmul_surjective K W hm)
  (resDiscreteTorsionH1Equiv (Field.absoluteGaloisGroup.map (algebraMap K L))
    (absPointRep K K W) m).symm.toAddMonoidHom.comp
    (nativeConnecting hs hT hU).toAddMonoidHom

/-- Induced map `H¹_cont(G_L, W[m](K̄)) →+ H¹_cont(G_L, W(K̄))`. -/
def localTorsionInclCohomologyHom (W : WeierstrassCurve K) (m : ℕ) :
    continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
          (ellipticTorsionTopRep W m)) →+
      continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
          (ellipticTopRep W)) :=
  (resDiscreteH1Equiv (Field.absoluteGaloisGroup.map (algebraMap K L))
      (absPointRep K K W)).symm.toAddMonoidHom.comp
    ((nativeCoeffMap (repTorsionInclusion (resAbsPointRep L W) m)).hom.toAddMonoidHom.comp
      (resDiscreteTorsionH1Equiv (Field.absoluteGaloisGroup.map (algebraMap K L))
        (absPointRep K K W) m).toAddMonoidHom)

theorem fieldKummerHom_eq_zero_iff [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) (P : (W.toAffine.baseChange L).Point) :
    fieldKummerHom L W hm P = 0 ↔
      P ∈ (nsmulAddMonoidHom (α := (W.toAffine.baseChange L).Point) m).range := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let U := absPointRep K L W
  let hU := absPointRep_locallyConstant K L W
  let hT := repTorsion_locallyConstant U m hU
  let hs := multiplicationSequence_shortExact U m (absPointRep_nsmul_surjective L W hm)
  have hex := (nativeConnecting_exact hs hT hU hU).1
  let β := absBasePointsEquivInvariants K L W
  change nativeConnecting hs hT hU (β P) = 0 ↔ ∃ Q, m • Q = P
  rw [hex (β P)]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨Q, rfl⟩ := β.surjective b
    refine ⟨Q, β.injective ?_⟩
    rw [map_nsmul]
    exact Subtype.ext (congrArg Subtype.val hb)
  · rintro ⟨Q, rfl⟩
    exact ⟨β Q, Subtype.ext (by
      change m • (β Q).1 = (β (m • Q)).1
      exact (congrArg Subtype.val (map_nsmul β m Q)).symm)⟩

theorem localKummerHom_eq_zero_iff [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) (Qb : (resAbsPointRep L W).ρ.invariants) :
    localKummerHom L W hm Qb = 0 ↔
      Qb ∈ (nsmulAddMonoidHom (α := (resAbsPointRep L W).ρ.invariants) m).range := by
  let U := resAbsPointRep L W
  let hU := resAbsPointRep_locallyConstant L W
  let hT := repTorsion_locallyConstant U m hU
  let hs := multiplicationSequence_shortExact U m (absPointRep_nsmul_surjective K W hm)
  have hex := (nativeConnecting_exact hs hT hU hU).1
  dsimp [localKummerHom]
  rw [map_eq_zero_iff _ (AddEquiv.injective _)]
  exact hex Qb

theorem mem_range_fieldKummerHom_iff [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0) (s : continuousCohomology 1 (ellipticFieldTorsionTopRep W L m)) :
    s ∈ Set.range (fieldKummerHom L W hm) ↔ fieldTorsionInclCohomologyHom L W m s = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let U := absPointRep K L W
  let hU := absPointRep_locallyConstant K L W
  let hT := repTorsion_locallyConstant U m hU
  let hs := multiplicationSequence_shortExact U m (absPointRep_nsmul_surjective L W hm)
  have hex := (nativeConnecting_exact hs hT hU hU).2.1
  let β := absBasePointsEquivInvariants K L W
  constructor
  · rintro ⟨P, rfl⟩
    exact (hex _).mpr ⟨β P, rfl⟩
  · intro hs0
    obtain ⟨b, hb⟩ := (hex s).mp hs0
    obtain ⟨P, rfl⟩ := β.surjective b
    exact ⟨P, hb⟩

theorem mem_range_localKummerHom_iff [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : m ≠ 0)
    (s : continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
        (ellipticTorsionTopRep W m))) :
    s ∈ Set.range (localKummerHom L W hm) ↔ localTorsionInclCohomologyHom L W m s = 0 := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap K L)
  let U := resAbsPointRep L W
  let hU := resAbsPointRep_locallyConstant L W
  let hT := repTorsion_locallyConstant U m hU
  let hs := multiplicationSequence_shortExact U m (absPointRep_nsmul_surjective K W hm)
  have hex := (nativeConnecting_exact hs hT hU hU).2.1
  let eT := resDiscreteTorsionH1Equiv φ (absPointRep K K W) m
  let eU := resDiscreteH1Equiv φ (absPointRep K K W)
  dsimp [localTorsionInclCohomologyHom]
  rw [map_eq_zero_iff eU.symm eU.symm.injective, hex (eT s)]
  constructor
  · rintro ⟨Qb, rfl⟩
    exact ⟨Qb, by dsimp [localKummerHom]; rw [AddEquiv.apply_symm_apply]⟩
  · rintro ⟨Qb, hQb⟩
    exact ⟨Qb, eT.injective (by dsimp [localKummerHom]; rw [AddEquiv.apply_symm_apply, hQb])⟩

private theorem nativeCoeffMap_repMultiplication {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : Rep.{0, 0, 0} ℤ G)
    (hU : ∀ a : U, IsLocallyConstant (fun g : G => U.ρ g a)) (m : ℕ) (w : nativeH1 U) :
    nativeCoeffMap (repMultiplication U m) w = m • w := by
  apply (discreteH1Comparison U hU).injective
  rw [discreteH1Comparison_natural (repMultiplication U m) hU hU, map_nsmul]
  apply Subtype.ext
  change groupCohomology.map (MonoidHom.id _) (repMultiplication U m) 1
      (discreteH1Comparison U hU w).val = m • (discreteH1Comparison U hU w).val
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (groupCohomology.H1π U)).1 inferInstance
    (discreteH1Comparison U hU w).val
  rw [← hz, groupCohomology.H1π_comp_map_apply, ← map_nsmul]
  congr 1

theorem mem_range_fieldTorsionInclCohomologyHom_iff [CharZero K] (W : WeierstrassCurve K)
    [W.IsElliptic] {m : ℕ} (hm : m ≠ 0)
    (w : continuousCohomology 1 (ellipticFieldTopRep W L)) :
    w ∈ Set.range (fieldTorsionInclCohomologyHom L W m) ↔ m • w = 0 := by
  let U := absPointRep K L W
  let hU := absPointRep_locallyConstant K L W
  let hT := repTorsion_locallyConstant U m hU
  let hs := multiplicationSequence_shortExact U m (absPointRep_nsmul_surjective L W hm)
  have hex := (nativeConnecting_exact hs hT hU hU).2.2
  rw [← nativeCoeffMap_repMultiplication U hU m w]
  exact (hex w).symm

theorem mem_range_localTorsionInclCohomologyHom_iff [CharZero K] (W : WeierstrassCurve K)
    [W.IsElliptic] {m : ℕ} (hm : m ≠ 0)
    (u : continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
        (ellipticTopRep W))) :
    u ∈ Set.range (localTorsionInclCohomologyHom L W m) ↔ m • u = 0 := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap K L)
  let U := resAbsPointRep L W
  let hU := resAbsPointRep_locallyConstant L W
  let hT := repTorsion_locallyConstant U m hU
  let hs := multiplicationSequence_shortExact U m (absPointRep_nsmul_surjective K W hm)
  have hex := (nativeConnecting_exact hs hT hU hU).2.2
  let eT := resDiscreteTorsionH1Equiv φ (absPointRep K K W) m
  let eU := resDiscreteH1Equiv φ (absPointRep K K W)
  rw [← map_eq_zero_iff eU eU.injective, map_nsmul,
    ← nativeCoeffMap_repMultiplication U hU m (eU u), hex (eU u)]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨eT s, ?_⟩
    dsimp [localTorsionInclCohomologyHom]
    exact (eU.apply_symm_apply _).symm
  · rintro ⟨t, ht⟩
    refine ⟨eT.symm t, eU.injective ?_⟩
    dsimp [localTorsionInclCohomologyHom]
    rw [eU.apply_symm_apply, eT.apply_symm_apply, ht]

/-- Commutativity of the left local Kummer comparison square. -/
theorem algClosureToFieldTorsionCohomologyEquiv_localKummerHom [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] {m : ℕ} (hm : m ≠ 0)
    (Qb : (resAbsPointRep L W).ρ.invariants) :
    algClosureToFieldTorsionCohomologyEquiv L W hm (localKummerHom L W hm Qb) =
      fieldKummerHom L W hm (algClosureInvariantsToFieldPointsHom L W Qb) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let U₁ := resAbsPointRep L W
  let U₂ := absPointRep K L W
  let hU₁ := resAbsPointRep_locallyConstant L W
  let hU₂ := absPointRep_locallyConstant K L W
  let hT₁ := repTorsion_locallyConstant U₁ m hU₁
  let hT₂ := repTorsion_locallyConstant U₂ m hU₂
  let hs₁ := multiplicationSequence_shortExact U₁ m (absPointRep_nsmul_surjective K W hm)
  let hs₂ := multiplicationSequence_shortExact U₂ m (absPointRep_nsmul_surjective L W hm)
  let F : multiplicationSequence U₁ m ⟶ multiplicationSequence U₂ m :=
    { τ₁ := algClosureToFieldTorsionRepHom L W m
      τ₂ := algClosureToFieldRepHom L W
      τ₃ := algClosureToFieldRepHom L W
      comm₁₂ := by apply Rep.hom_ext; ext P; rfl
      comm₂₃ := by
        apply Rep.hom_ext
        ext P
        change m • (algClosureToFieldRepHom L W).hom P = (algClosureToFieldRepHom L W).hom (m • P)
        exact (map_nsmul (algClosureToFieldRepHom L W).hom m P).symm }
  let φ := Field.absoluteGaloisGroup.map (algebraMap K L)
  let eT := resDiscreteTorsionH1Equiv φ (absPointRep K K W) m
  let β := absBasePointsEquivInvariants K L W
  change (nativeCoeffMap (algClosureToFieldTorsionRepHom L W m)).hom
      (eT (eT.symm (nativeConnecting hs₁ hT₁ hU₁ Qb))) =
    nativeConnecting hs₂ hT₂ hU₂
      (β (β.symm ((Rep.invariantsFunctor ℤ (Field.absoluteGaloisGroup L)).map
        (algClosureToFieldRepHom L W) Qb)))
  rw [eT.apply_symm_apply, β.apply_symm_apply]
  exact nativeConnecting_natural_int hs₁ hs₂ F hT₁ hU₁ hT₂ hU₂ Qb

/-- Commutativity of the right local Kummer comparison square. -/
theorem fieldTorsionInclCohomologyHom_comp_algClosureEquiv [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] {m : ℕ} (hm : m ≠ 0)
    (s : continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
        (ellipticTorsionTopRep W m))) :
    fieldTorsionInclCohomologyHom L W m (algClosureToFieldTorsionCohomologyEquiv L W hm s) =
      algClosureToFieldEllipticCohomologyHom L W (localTorsionInclCohomologyHom L W m s) := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap K L)
  let eT := resDiscreteTorsionH1Equiv φ (absPointRep K K W) m
  let eU := resDiscreteH1Equiv φ (absPointRep K K W)
  dsimp [fieldTorsionInclCohomologyHom, algClosureToFieldTorsionCohomologyEquiv,
    algClosureToFieldEllipticCohomologyHom, localTorsionInclCohomologyHom]
  rw [eU.apply_symm_apply]
  have hrep : (algClosureToFieldTorsionRepIso L W hm).hom ≫
      repTorsionInclusion (absPointRep K L W) m =
      repTorsionInclusion (resAbsPointRep L W) m ≫ algClosureToFieldRepHom L W := by
    apply Rep.hom_ext
    exact Representation.IntertwiningMap.ext (LinearMap.ext fun P => rfl)
  have hcohom :
      nativeCoeffMap (algClosureToFieldTorsionRepIso L W hm).hom ≫
        nativeCoeffMap (repTorsionInclusion (absPointRep K L W) m) =
      nativeCoeffMap (repTorsionInclusion (resAbsPointRep L W) m) ≫
        nativeCoeffMap (algClosureToFieldRepHom L W) := by
    rw [nativeCoeffMap_comp_int, nativeCoeffMap_comp_int, hrep]
  exact congrArg (fun g => g.hom (eT s)) hcohom

end AlgebraicClosureComparison

/-! ## Section 3: Local Algebraic-Point Density and Kummer Quotient Isomorphism -/

section LocalKummerQuotientIsomorphism

/-- Punctured density of `algebraMap K L` in any `NontriviallyNormedField L` where `algebraMap K L`
has dense range: every `x₀ ∈ L` and `ε > 0` admits `q : K` with `algebraMap K L q ≠ x₀` and
`‖algebraMap K L q - x₀‖ < ε`. -/
theorem exists_approx_ne_of_denseRange {K L : Type*} [Field K] [NontriviallyNormedField L]
    [Algebra K L] (hdense : DenseRange (algebraMap K L)) (x₀ : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : K, algebraMap K L q ≠ x₀ ∧ ‖algebraMap K L q - x₀‖ < ε := by
  obtain ⟨z₁, hz₁⟩ := NontriviallyNormedField.non_trivial (α := L)
  let z₀ : L := z₁⁻¹
  have hz₀_norm : ‖z₀‖ = ‖z₁‖⁻¹ := norm_inv z₁
  have hz₀_pos : 0 < ‖z₀‖ := by
    have hz₁_pos : 0 < ‖z₁‖ := lt_trans zero_lt_one hz₁
    rw [hz₀_norm]; positivity
  have hz₀_lt_one : ‖z₀‖ < 1 := by
    rw [hz₀_norm, inv_lt_one_iff₀]
    exact Or.inr hz₁
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) hz₀_lt_one
  let w : L := z₀ ^ n
  have hw_norm : ‖w‖ = ‖z₀‖ ^ n := norm_pow z₀ n
  have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact pow_pos hz₀_pos n
  have hw_lt : ‖w‖ < ε / 2 := by rwa [hw_norm]
  have hball_nhds : Metric.ball (x₀ + w) (‖w‖ / 2) ∈ 𝓝 (x₀ + w) :=
    Metric.ball_mem_nhds (x₀ + w) (half_pos hw_pos)
  obtain ⟨q, hq_mem⟩ := hdense.mem_nhds hball_nhds
  rw [Metric.mem_ball, dist_eq_norm] at hq_mem
  refine ⟨q, ?_, ?_⟩
  · intro hqx
    rw [hqx] at hq_mem
    have h1 : x₀ - (x₀ + w) = -w := by ring
    rw [h1, norm_neg] at hq_mem
    linarith
  · have h1 : algebraMap K L q - x₀ = (algebraMap K L q - (x₀ + w)) + w := by ring
    calc ‖algebraMap K L q - x₀‖
        ≤ ‖algebraMap K L q - (x₀ + w)‖ + ‖w‖ := by rw [h1]; exact norm_add_le _ _
      _ < ‖w‖ / 2 + ‖w‖ := by linarith
      _ < ε := by linarith

private theorem affineCurveEqPointEquiv_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂)
    (x y : F) (hns : W₁.Nonsingular x y) :
    affineCurveEqPointEquiv h (Point.some x y hns) = Point.some x y (h ▸ hns) := by
  subst h
  rfl

/-- Every point `P ∈ E(L)` on `shortWeierstrassCurve A B` (`A, B ∈ K`) over a complete normed
characteristic-`0` extension `L / K` admitting punctured `K`-density is congruent modulo `m • E(L)`
(`m > 0`) to a point `Q ∈ E(L)` whose coordinates are algebraic over `K`. -/
theorem exists_alg_point_mod_nsmul_short {K L : Type*} [Field K] [CharZero K]
    [NormedField L] [CompleteSpace L] [Algebra K L]
    (A B : K) {m : ℕ} (hm : 0 < m)
    (hdense : ∀ (x₀ : L) (ε : ℝ), 0 < ε →
      ∃ q : K, algebraMap K L q ≠ x₀ ∧ ‖algebraMap K L q - x₀‖ < ε)
    (P : ((shortWeierstrassCurve A B).toAffine.baseChange L).Point) :
    ∃ Q : ((shortWeierstrassCurve A B).toAffine.baseChange L).Point,
      (match Q with
       | 0 => True
       | Point.some x y _ => IsAlgebraic K x ∧ IsAlgebraic K y) ∧
      Q - P ∈ (nsmulAddMonoidHom
        (α := ((shortWeierstrassCurve A B).toAffine.baseChange L).Point) m).range := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let E_K := shortWeierstrassCurve A B
  let a : L := algebraMap K L A
  let b : L := algebraMap K L B
  have hW_eq : E_K.toAffine.baseChange L = (shortWeierstrassCurve a b).toAffine := by
    ext <;> simp [E_K, a, b, shortWeierstrassCurve]
  let e_aff : (E_K.toAffine.baseChange L).Point ≃+ (shortWeierstrassCurve a b).toAffine.Point :=
    affineCurveEqPointEquiv hW_eq
  rcases P with _ | ⟨x₀, y₀, hns₀⟩
  · refine ⟨0, trivial, ⟨0, ?_⟩⟩
    change m • (0 : (E_K.toAffine.baseChange L).Point) =
      (0 : (E_K.toAffine.baseChange L).Point) - (0 : (E_K.toAffine.baseChange L).Point)
    rw [nsmul_zero, sub_self]
  · have hy₀_eq : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
      have heq := hns₀.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      simp only [shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        WeierstrassCurve.Affine.baseChange, map_zero, zero_mul, add_zero] at heq
      dsimp [a, b]
      linear_combination heq
    by_cases hy₀0 : y₀ = 0
    · have hx₀_alg : IsAlgebraic K x₀ := by
        let p_cub : K[X] := X ^ 3 + C A * X + C B
        have hp_monic : p_cub.Monic := by
          have hdeg : (C A * X + C B).degree < (X ^ 3 : K[X]).degree := by
            rw [Polynomial.degree_X_pow]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
            · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
          have h1 : p_cub = X ^ 3 + (C A * X + C B) := by dsimp [p_cub]; ring
          rw [h1]
          exact (Polynomial.monic_X_pow 3).add_of_left hdeg
        refine ⟨p_cub, hp_monic.ne_zero, ?_⟩
        dsimp [p_cub]
        simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
        rw [hy₀0] at hy₀_eq
        dsimp [a, b] at hy₀_eq
        linear_combination -hy₀_eq
      have hy₀_alg : IsAlgebraic K y₀ := by
        rw [hy₀0]
        exact ⟨X, Polynomial.X_ne_zero, by simp⟩
      refine ⟨Point.some x₀ y₀ hns₀, ⟨hx₀_alg, hy₀_alg⟩, ⟨0, ?_⟩⟩
      change m • (0 : (E_K.toAffine.baseChange L).Point) = _
      rw [nsmul_zero, sub_self]
    · obtain ⟨η, hη_pos, _, hη_div⟩ := exists_formalNsmul_neighborhood a b hm
      have h2y₀_ne : (2 : L) * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy₀0
      let μ₂ := ‖(2 : L) * y₀‖
      have hμ₂_pos : 0 < μ₂ := norm_pos_iff.mpr h2y₀_ne
      have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀0
      let ε_y := min (‖y₀‖ / 2) (μ₂ / 2)
      have hε_y_pos : 0 < ε_y := lt_min (half_pos hy₀_pos) (half_pos hμ₂_pos)
      obtain ⟨δ_sqrt, hδ_sqrt_pos, hsqrt⟩ := exists_banach_sqrt_near hy₀0 hε_y_pos
      let C_x : ℝ := 3 * (‖x₀‖ + 1) + 1
      let C_y : ℝ := ‖y₀‖ + μ₂ + 1
      let C_f : ℝ := 3 * (‖x₀‖ + 1) ^ 2 + ‖a‖ + 1
      have hCx_pos : 0 < C_x := by dsimp [C_x]; positivity
      have hCy_pos : 0 < C_y := by dsimp [C_y]; positivity
      have hCf_pos : 0 < C_f := by dsimp [C_f]; positivity
      let u_max : ℝ := min 1 (min (1 / (4 * C_x)) (min (1 / (4 * C_y)) (η / 4)))
      have hu_max_pos : 0 < u_max :=
        lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      let δ_x : ℝ := min 1 (min (δ_sqrt / C_f) ((μ₂ / 2) * u_max))
      have hδ_x_pos : 0 < δ_x :=
        lt_min zero_lt_one (lt_min (by positivity) (by positivity))
      obtain ⟨q, hq_ne, hq_dist⟩ := hdense x₀ δ_x hδ_x_pos
      let x : L := algebraMap K L q
      have hx_ne : x ≠ x₀ := hq_ne
      have hx_le_1 : ‖x - x₀‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hq_dist (min_le_left _ _))
      have hx_le_cf : ‖x - x₀‖ ≤ δ_sqrt / C_f :=
        le_of_lt (lt_of_lt_of_le hq_dist (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hx_le_umax : ‖x - x₀‖ ≤ (μ₂ / 2) * u_max :=
        le_of_lt (lt_of_lt_of_le hq_dist (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have h1 : x = (x - x₀) + x₀ := by ring
        calc ‖x‖ = ‖(x - x₀) + x₀‖ := congrArg norm h1
          _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith
      have hfx_diff : ‖(x ^ 3 + a * x + b) - y₀ ^ 2‖ ≤ δ_sqrt := by
        have hEq : (x ^ 3 + a * x + b) - y₀ ^ 2 =
            (x - x₀) * (x ^ 2 + x * x₀ + x₀ ^ 2 + a) := by
          rw [hy₀_eq]; ring
        have hfac : ‖x ^ 2 + x * x₀ + x₀ ^ 2 + a‖ ≤ C_f := by
          have hx0_le : ‖x₀‖ ≤ ‖x₀‖ + 1 := by linarith
          calc ‖x ^ 2 + x * x₀ + x₀ ^ 2 + a‖
              ≤ ‖x ^ 2 + x * x₀ + x₀ ^ 2‖ + ‖a‖ := norm_add_le _ _
            _ ≤ (‖x ^ 2 + x * x₀‖ + ‖x₀ ^ 2‖) + ‖a‖ := by gcongr; exact norm_add_le _ _
            _ ≤ (‖x ^ 2‖ + ‖x * x₀‖ + ‖x₀ ^ 2‖) + ‖a‖ := by gcongr; exact norm_add_le _ _
            _ = ‖x‖ ^ 2 + ‖x‖ * ‖x₀‖ + ‖x₀‖ ^ 2 + ‖a‖ := by
                rw [norm_pow, norm_mul, norm_pow]
            _ ≤ (‖x₀‖ + 1) ^ 2 + (‖x₀‖ + 1) * (‖x₀‖ + 1) + (‖x₀‖ + 1) ^ 2 + ‖a‖ := by gcongr
            _ ≤ C_f := by dsimp [C_f]; linarith
        rw [hEq, norm_mul]
        calc ‖x - x₀‖ * ‖x ^ 2 + x * x₀ + x₀ ^ 2 + a‖
            ≤ (δ_sqrt / C_f) * C_f :=
              mul_le_mul hx_le_cf hfac (norm_nonneg _) (by positivity)
          _ = δ_sqrt := div_mul_cancel₀ _ hCf_pos.ne'
      obtain ⟨y, hy_sq, hy_near⟩ := hsqrt (x ^ 3 + a * x + b) hfx_diff
      have hy_near_y0 : ‖y - y₀‖ < ‖y₀‖ / 2 := lt_of_lt_of_le hy_near (min_le_left _ _)
      have hy_near_μ2 : ‖y - y₀‖ < μ₂ / 2 := lt_of_lt_of_le hy_near (min_le_right _ _)
      have hy_ne : y ≠ 0 := by
        intro hy0
        rw [hy0, zero_sub, norm_neg] at hy_near_y0
        linarith
      have hy_sum_ge : μ₂ / 2 ≤ ‖y + y₀‖ := by
        have hEq : (2 : L) * y₀ = (y + y₀) - (y - y₀) := by ring
        have htri : μ₂ ≤ ‖y + y₀‖ + ‖y - y₀‖ := by
          dsimp [μ₂]; rw [hEq]; exact norm_sub_le _ _
        linarith
      have hy_sum_pos : 0 < ‖y + y₀‖ := lt_of_lt_of_le (half_pos hμ₂_pos) hy_sum_ge
      have hy_sum_ne : y + y₀ ≠ 0 := norm_ne_zero_iff.mp hy_sum_pos.ne'
      have hns_short_Q : (shortWeierstrassCurve a b).toAffine.Nonsingular x y :=
        shortWeierstrassCurve_nonsingular_of_y_ne_zero a b x y hy_sq hy_ne
      have hns_Q : (E_K.toAffine.baseChange L).Nonsingular x y := hW_eq ▸ hns_short_Q
      have hx_alg : IsAlgebraic K x :=
        ⟨X - C q, Polynomial.X_sub_C_ne_zero q, by simp [x]⟩
      have hy_alg : IsAlgebraic K y := by
        let rq : K := q ^ 3 + A * q + B
        refine ⟨X ^ 2 - C rq, (Polynomial.monic_X_pow_sub_C rq (by norm_num)).ne_zero, ?_⟩
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        have hrq : algebraMap K L rq = x ^ 3 + a * x + b := by
          dsimp [rq, x, a, b]
          simp only [map_add, map_mul, map_pow]
        rw [hrq, hy_sq, sub_self]
      have hns_short_P : (shortWeierstrassCurve a b).toAffine.Nonsingular x₀ y₀ :=
        hW_eq ▸ hns₀
      have hns_short_negP : (shortWeierstrassCurve a b).toAffine.Nonsingular x₀ (-y₀) :=
        shortWeierstrassCurve_nonsingular_of_y_ne_zero a b x₀ (-y₀)
          (by rw [neg_sq]; exact hy₀_eq) (neg_ne_zero.mpr hy₀0)
      have hneg_P :
          -(Point.some x₀ y₀ hns_short_P : (shortWeierstrassCurve a b).toAffine.Point) =
            Point.some x₀ (-y₀) hns_short_negP := by
        apply neg_eq_of_add_eq_zero_right
        refine Point.add_of_Y_eq rfl ?_
        unfold WeierstrassCurve.Affine.negY
        simp [shortWeierstrassCurve]
      let u : L := (x - x₀) / (y + y₀)
      have hu_le : ‖u‖ ≤ u_max := by
        dsimp [u]
        rw [norm_div, div_le_iff₀ hy_sum_pos]
        have hm' : u_max * (μ₂ / 2) ≤ u_max * ‖y + y₀‖ :=
          mul_le_mul_of_nonneg_left hy_sum_ge hu_max_pos.le
        linarith
      have hu_le_1 : ‖u‖ ≤ 1 := le_trans hu_le (min_le_left _ _)
      have hu_le_cx : ‖u‖ ≤ 1 / (4 * C_x) :=
        le_trans hu_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hu_le_cy : ‖u‖ ≤ 1 / (4 * C_y) :=
        le_trans hu_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hu_le_η : ‖u‖ ≤ η / 4 :=
        le_trans hu_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      let m_d : L := (y + y₀) / (x - x₀)
      let x₃ : L := m_d ^ 2 - x - x₀
      let y₃ : L := -m_d * (x₃ - x) - y
      have hdiff_pt : ∃ hns₃,
          (Point.some x y hns_short_Q - Point.some x₀ y₀ hns_short_P :
            (shortWeierstrassCurve a b).toAffine.Point) =
          Point.some x₃ y₃ hns₃ := by
        rw [sub_eq_add_neg, hneg_P]
        have hsl : (shortWeierstrassCurve a b).toAffine.slope x x₀ y (-y₀) = m_d := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
          dsimp [m_d]; ring
        have haX : (shortWeierstrassCurve a b).toAffine.addX x x₀ m_d = x₃ := by
          unfold WeierstrassCurve.Affine.addX
          simp only [shortWeierstrassCurve, zero_mul]
          dsimp [x₃]; ring
        have haY : (shortWeierstrassCurve a b).toAffine.addY x x₀ y m_d = y₃ := by
          unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY
            WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.addX
          simp only [shortWeierstrassCurve, zero_mul]
          dsimp [y₃, x₃]; ring
        have hadd_pt :=
          Point.add_of_X_ne (W := (shortWeierstrassCurve a b).toAffine)
            (h₁ := hns_short_Q) (h₂ := hns_short_negP) hx_ne
        rcases hsum :
            (Point.some x y hns_short_Q + Point.some x₀ (-y₀) hns_short_negP :
              (shortWeierstrassCurve a b).toAffine.Point) with _ | ⟨xs, ys, hns_s⟩
        · rw [hsum] at hadd_pt
          exact nomatch hadd_pt
        · rw [hsum, Point.some.injEq] at hadd_pt
          have hx_eq3 : xs = x₃ := by rw [hadd_pt.1, hsl, haX]
          have hy_eq3 : ys = y₃ := by rw [hadd_pt.2, hsl, haY]
          have hns₃ : (shortWeierstrassCurve a b).toAffine.Nonsingular x₃ y₃ := by
            rwa [← hx_eq3, ← hy_eq3]
          refine ⟨hns₃, ?_⟩
          rw [Point.some.injEq]
          exact ⟨hx_eq3, hy_eq3⟩
      obtain ⟨hns₃, hdiff_eq⟩ := hdiff_pt
      let den_y : L := 1 - (2 * x + x₀) * u ^ 2 + y * u ^ 3
      let num_x : L := 1 - (x + x₀) * u ^ 2
      have hmd_u : m_d * u = 1 := by
        dsimp [m_d, u]
        field_simp [sub_ne_zero.mpr hx_ne, hy_sum_ne]
      have hx₃_u : x₃ * u ^ 2 = num_x := by
        dsimp [x₃, num_x]
        calc (m_d ^ 2 - x - x₀) * u ^ 2 = (m_d * u) ^ 2 - (x + x₀) * u ^ 2 := by ring
          _ = 1 - (x + x₀) * u ^ 2 := by rw [hmd_u]; ring
      have hy₃_u : y₃ * u ^ 3 = -den_y := by
        dsimp [y₃, den_y]
        calc (-m_d * (x₃ - x) - y) * u ^ 3
            = -(m_d * u) * (x₃ * u ^ 2 - x * u ^ 2) - y * u ^ 3 := by ring
          _ = -1 * (num_x - x * u ^ 2) - y * u ^ 3 := by rw [hmd_u, hx₃_u]
          _ = -(1 - (2 * x + x₀) * u ^ 2 + y * u ^ 3) := by dsimp [num_x]; ring
      have h2x_le : ‖2 * x + x₀‖ ≤ C_x := by
        have h2norm : ‖(2 : L)‖ ≤ 2 := by
          simpa [one_add_one_eq_two] using norm_add_le (1 : L) 1
        calc ‖2 * x + x₀‖ ≤ ‖(2 : L) * x‖ + ‖x₀‖ := norm_add_le _ _
          _ = ‖(2 : L)‖ * ‖x‖ + ‖x₀‖ := by rw [norm_mul]
          _ ≤ 2 * (‖x₀‖ + 1) + ‖x₀‖ := by
              have hm' := mul_le_mul h2norm hx_norm (norm_nonneg x) (by norm_num)
              linarith
          _ ≤ C_x := by dsimp [C_x]; linarith
      have hxx_le : ‖x + x₀‖ ≤ C_x := by
        calc ‖x + x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ C_x := by dsimp [C_x]; linarith [norm_nonneg x₀]
      have hy_le : ‖y‖ ≤ C_y := by
        have h1 : y = (y - y₀) + y₀ := by ring
        calc ‖y‖ = ‖(y - y₀) + y₀‖ := congrArg norm h1
          _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
          _ ≤ C_y := by dsimp [C_y]; linarith [hμ₂_pos]
      have hu2_le_u : ‖u‖ ^ 2 ≤ ‖u‖ := by
        rw [sq]
        exact le_trans (mul_le_mul_of_nonneg_left hu_le_1 (norm_nonneg u)) (mul_one ‖u‖).le
      have hu3_le_u : ‖u‖ ^ 3 ≤ ‖u‖ := by
        calc ‖u‖ ^ 3 = ‖u‖ ^ 2 * ‖u‖ := by ring
          _ ≤ ‖u‖ * 1 := mul_le_mul hu2_le_u hu_le_1 (norm_nonneg u) (norm_nonneg u)
          _ = ‖u‖ := mul_one _
      have hden_y_ge : (1 / 2 : ℝ) ≤ ‖den_y‖ := by
        have hsub : ‖1 - den_y‖ ≤ 1 / 2 := by
          have hEq : 1 - den_y = (2 * x + x₀) * u ^ 2 - y * u ^ 3 := by dsimp [den_y]; ring
          have ht1 : ‖(2 * x + x₀) * u ^ 2‖ ≤ 1 / 4 := by
            rw [norm_mul, norm_pow]
            calc ‖2 * x + x₀‖ * ‖u‖ ^ 2 ≤ C_x * ‖u‖ :=
                  mul_le_mul h2x_le hu2_le_u (sq_nonneg _) hCx_pos.le
              _ ≤ C_x * (1 / (4 * C_x)) := mul_le_mul_of_nonneg_left hu_le_cx hCx_pos.le
              _ = 1 / 4 := by field_simp [hCx_pos.ne']
          have ht2 : ‖y * u ^ 3‖ ≤ 1 / 4 := by
            rw [norm_mul, norm_pow]
            calc ‖y‖ * ‖u‖ ^ 3 ≤ C_y * ‖u‖ :=
                  mul_le_mul hy_le hu3_le_u (by positivity) hCy_pos.le
              _ ≤ C_y * (1 / (4 * C_y)) := mul_le_mul_of_nonneg_left hu_le_cy hCy_pos.le
              _ = 1 / 4 := by field_simp [hCy_pos.ne']
          rw [hEq]
          calc ‖(2 * x + x₀) * u ^ 2 - y * u ^ 3‖
              ≤ ‖(2 * x + x₀) * u ^ 2‖ + ‖y * u ^ 3‖ := norm_sub_le _ _
            _ ≤ 1 / 2 := by linarith
        have htri : ‖(1 : L)‖ ≤ ‖1 - den_y‖ + ‖den_y‖ := by
          simpa using norm_add_le (1 - den_y) den_y
        rw [norm_one] at htri
        linarith
      have hden_y_pos : 0 < ‖den_y‖ := lt_of_lt_of_le (by norm_num) hden_y_ge
      have hden_y_ne : den_y ≠ 0 := norm_ne_zero_iff.mp hden_y_pos.ne'
      have hy₃_ne : y₃ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hy₃_u
        exact hden_y_ne (neg_eq_zero.mp hy₃_u.symm)
      have hnum_x_le : ‖num_x‖ ≤ 2 := by
        have ht : ‖(x + x₀) * u ^ 2‖ ≤ 1 := by
          rw [norm_mul, norm_pow]
          calc ‖x + x₀‖ * ‖u‖ ^ 2 ≤ C_x * ‖u‖ :=
                mul_le_mul hxx_le hu2_le_u (sq_nonneg _) hCx_pos.le
            _ ≤ C_x * (1 / (4 * C_x)) := mul_le_mul_of_nonneg_left hu_le_cx hCx_pos.le
            _ = 1 / 4 := by field_simp [hCx_pos.ne']
            _ ≤ 1 := by norm_num
        calc ‖num_x‖ = ‖(1 : L) - (x + x₀) * u ^ 2‖ := rfl
          _ ≤ ‖(1 : L)‖ + ‖(x + x₀) * u ^ 2‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
      have hw₃_le_η : ‖1 / y₃‖ ≤ η := by
        have hEq : 1 / y₃ = -u ^ 3 / den_y := by
          rw [div_eq_div_iff hy₃_ne hden_y_ne]
          calc 1 * den_y = -(-den_y) := by ring
            _ = -(y₃ * u ^ 3) := by rw [← hy₃_u]
            _ = -u ^ 3 * y₃ := by ring
        rw [hEq, norm_div, norm_neg, norm_pow, div_le_iff₀ hden_y_pos]
        have hm' : η * (1 / 2 : ℝ) ≤ η * ‖den_y‖ :=
          mul_le_mul_of_nonneg_left hden_y_ge hη_pos.le
        linarith
      have hz₃_le_η : ‖x₃ / y₃‖ ≤ η := by
        have hEq : x₃ / y₃ = -(u * num_x) / den_y := by
          rw [div_eq_div_iff hy₃_ne hden_y_ne]
          calc x₃ * den_y = -(x₃ * -den_y) := by ring
            _ = -(x₃ * (y₃ * u ^ 3)) := by rw [← hy₃_u]
            _ = -(y₃ * u * (x₃ * u ^ 2)) := by ring
            _ = -(u * num_x) * y₃ := by rw [hx₃_u]; ring
        rw [hEq, norm_div, norm_neg, norm_mul, div_le_iff₀ hden_y_pos]
        have hm1 : ‖u‖ * ‖num_x‖ ≤ (η / 4) * 2 :=
          mul_le_mul hu_le_η hnum_x_le (norm_nonneg _) (by positivity)
        have hm2 : η * (1 / 2 : ℝ) ≤ η * ‖den_y‖ :=
          mul_le_mul_of_nonneg_left hden_y_ge hη_pos.le
        linarith
      obtain ⟨S_short, hS_short⟩ := hη_div x₃ y₃ hns₃ hy₃_ne hw₃_le_η hz₃_le_η
      refine ⟨Point.some x y hns_Q, ⟨hx_alg, hy_alg⟩, ⟨e_aff.symm S_short, ?_⟩⟩
      change m • e_aff.symm S_short = Point.some x y hns_Q - Point.some x₀ y₀ hns₀
      apply e_aff.injective
      rw [map_nsmul, e_aff.apply_symm_apply, hS_short, map_sub]
      have heQ : e_aff (Point.some x y hns_Q) = Point.some x y hns_short_Q :=
        affineCurveEqPointEquiv_some hW_eq x y hns_Q
      have heP : e_aff (Point.some x₀ y₀ hns₀) = Point.some x₀ y₀ hns_short_P :=
        affineCurveEqPointEquiv_some hW_eq x₀ y₀ hns₀
      rw [heQ, heP, hdiff_eq]

/-- Base-changed `VariableChange K` point equivalence `(C • W)(F) ≃+ W(F)`. -/
private def baseChangeVariableChangePointEquiv {K : Type*} [Field K]
    (F : Type*) [Field F] [Algebra K F]
    (C : VariableChange K) (W : WeierstrassCurve K) :
    ((C • W).toAffine.baseChange F).Point ≃+ (W.toAffine.baseChange F).Point :=
  (affineCurveEqPointEquiv
      (show (C • W).toAffine.baseChange F = (C.baseChange F • W.baseChange F).toAffine by
        change (C • W).toAffine.baseChange F =
          (C.map (algebraMap K F) • W.map (algebraMap K F)).toAffine
        rw [WeierstrassCurve.map_variableChange]; rfl)).trans
    ((variableChangePointEquiv (C.baseChange F) (W.baseChange F)).trans
      (affineCurveEqPointEquiv (rfl : (W.baseChange F).toAffine = W.toAffine.baseChange F)))

private theorem map_baseChangeVariableChangePointEquiv {K F₁ F₂ : Type*}
    [Field K] [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
    (C : VariableChange K) (W : WeierstrassCurve K) (φ : F₁ →ₐ[K] F₂)
    (P : ((C • W).toAffine.baseChange F₁).Point) :
    Point.map (W' := W.toAffine) φ (baseChangeVariableChangePointEquiv F₁ C W P) =
      baseChangeVariableChangePointEquiv F₂ C W (Point.map (W' := (C • W).toAffine) φ P) := by
  rcases P with _ | ⟨x, y, hns⟩
  · rfl
  · change Point.map (W' := W.toAffine) φ
        (Point.some (variableChangeX (C.baseChange F₁) x)
          (variableChangeY (C.baseChange F₁) x y) _) =
      Point.some (variableChangeX (C.baseChange F₂) (φ x))
        (variableChangeY (C.baseChange F₂) (φ x) (φ y)) _
    rw [Point.map_some, Point.some.injEq]
    constructor
    · simp only [variableChangeX, VariableChange.baseChange, VariableChange.map,
        Units.coe_map, MonoidHom.coe_ofClass, map_add, map_mul, map_pow, AlgHom.commutes]
    · simp only [variableChangeY, VariableChange.baseChange, VariableChange.map,
        Units.coe_map, MonoidHom.coe_ofClass, map_add, map_mul, map_pow, AlgHom.commutes]

/-- Local `K̄`-point surjectivity modulo `m • W(L)` for any elliptic curve `W / K` and any
complete nontrivially normed extension `L / K` with `DenseRange (algebraMap K L)`. -/
theorem exists_algClosureInvariants_mod_nsmul_of_dense {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [Algebra K L]
    (hdense : DenseRange (algebraMap K L))
    {m : ℕ} (hm : 0 < m)
    (P : (W.toAffine.baseChange L).Point) :
    ∃ Qb : (resAbsPointRep L W).ρ.invariants,
      algClosureInvariantsToFieldPointsHom L W Qb - P ∈
        (nsmulAddMonoidHom (α := (W.toAffine.baseChange L).Point) m).range := by
  obtain ⟨C, A, B, hEq⟩ := QuadraticTwist.exists_short_model W
  let e_L : ((C • W).toAffine.baseChange L).Point ≃+ (W.toAffine.baseChange L).Point :=
    baseChangeVariableChangePointEquiv L C W
  have hPunct : ∀ (x₀ : L) (ε : ℝ), 0 < ε →
      ∃ q : K, algebraMap K L q ≠ x₀ ∧ ‖algebraMap K L q - x₀‖ < ε :=
    fun x₀ ε hε => exists_approx_ne_of_denseRange hdense x₀ hε
  have hshort : ∀ (P_E : ((shortWeierstrassCurve A B).toAffine.baseChange L).Point),
      ∃ Qb_E : (resAbsPointRep L (shortWeierstrassCurve A B)).ρ.invariants,
        algClosureInvariantsToFieldPointsHom L (shortWeierstrassCurve A B) Qb_E - P_E ∈
          (nsmulAddMonoidHom (α := ((shortWeierstrassCurve A B).toAffine.baseChange L).Point) m).range := by
    intro P_E
    obtain ⟨Q_E, hQE_alg, hQE_mod⟩ := exists_alg_point_mod_nsmul_short A B hm hPunct P_E
    have hQE_range :
        Q_E ∈ Set.range (algClosureInvariantsToFieldPointsHom L (shortWeierstrassCurve A B)) := by
      rw [mem_range_algClosureInvariantsToFieldPointsHom_iff L (shortWeierstrassCurve A B) Q_E]
      rcases Q_E with _ | ⟨x, y, h⟩
      · trivial
      · exact hQE_alg
    obtain ⟨Qb_E, hQb_E⟩ := hQE_range
    exact ⟨Qb_E, by rwa [hQb_E]⟩
  have hCW :
      ∃ Qb_CW : (resAbsPointRep L (C • W)).ρ.invariants,
        algClosureInvariantsToFieldPointsHom L (C • W) Qb_CW - e_L.symm P ∈
          (nsmulAddMonoidHom (α := ((C • W).toAffine.baseChange L).Point) m).range := by
    have hEq' :
        ∀ (W₁ W₂ : WeierstrassCurve K), W₁ = W₂ →
          (∀ P₂ : (W₂.toAffine.baseChange L).Point,
            ∃ Qb₂ : (resAbsPointRep L W₂).ρ.invariants,
              algClosureInvariantsToFieldPointsHom L W₂ Qb₂ - P₂ ∈
                (nsmulAddMonoidHom (α := (W₂.toAffine.baseChange L).Point) m).range) →
          ∀ P₁ : (W₁.toAffine.baseChange L).Point,
            ∃ Qb₁ : (resAbsPointRep L W₁).ρ.invariants,
              algClosureInvariantsToFieldPointsHom L W₁ Qb₁ - P₁ ∈
                (nsmulAddMonoidHom (α := (W₁.toAffine.baseChange L).Point) m).range := by
      rintro W₁ _ rfl h P₁; exact h P₁
    exact hEq' (C • W) (shortWeierstrassCurve A B) hEq hshort (e_L.symm P)
  obtain ⟨Qb_CW, S_CW, hS_CW⟩ := hCW
  dsimp only at hS_CW
  let e_Kbar := baseChangeVariableChangePointEquiv (AlgebraicClosure K) C W
  let Qb_W : (resAbsPointRep L W).ρ.invariants :=
    ⟨e_Kbar Qb_CW.1, fun σ => by
      have hcomm := map_baseChangeVariableChangePointEquiv C W
        (absAutOver K K (Field.absoluteGaloisGroup.map (algebraMap K L) σ)).toAlgHom Qb_CW.1
      have hinv : Point.map (W' := (C • W).toAffine)
          (absAutOver K K (Field.absoluteGaloisGroup.map (algebraMap K L) σ)).toAlgHom Qb_CW.1 =
          Qb_CW.1 := Qb_CW.2 σ
      exact hcomm.trans (congrArg e_Kbar hinv)⟩
  have hmap_Qb :
      e_L (algClosureInvariantsToFieldPointsHom L (C • W) Qb_CW) =
        algClosureInvariantsToFieldPointsHom L W Qb_W := by
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    let ιL : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
    let j := algClosureMapAlgHom K L
    apply Point.map_injective ιL
    have hlhs := map_baseChangeVariableChangePointEquiv C W ιL
      (algClosureInvariantsToFieldPointsHom L (C • W) Qb_CW)
    have h1 :
        Point.map (W' := (C • W).toAffine) ιL
          (algClosureInvariantsToFieldPointsHom L (C • W) Qb_CW) =
        Point.map (W' := (C • W).toAffine) j Qb_CW.1 :=
      congrArg Subtype.val ((absBasePointsEquivInvariants K L (C • W)).apply_symm_apply
        ((Rep.invariantsFunctor ℤ (Field.absoluteGaloisGroup L)).map
          (algClosureToFieldRepHom L (C • W)) Qb_CW))
    have h2 :
        Point.map (W' := W.toAffine) ιL
          (algClosureInvariantsToFieldPointsHom L W Qb_W) =
        Point.map (W' := W.toAffine) j Qb_W.1 :=
      congrArg Subtype.val ((absBasePointsEquivInvariants K L W).apply_symm_apply
        ((Rep.invariantsFunctor ℤ (Field.absoluteGaloisGroup L)).map
          (algClosureToFieldRepHom L W) Qb_W))
    rw [hlhs, h1, h2]
    exact (map_baseChangeVariableChangePointEquiv C W j Qb_CW.1).symm
  refine ⟨Qb_W, ⟨e_L S_CW, ?_⟩⟩
  dsimp only
  calc m • e_L S_CW = e_L (m • S_CW) := (map_nsmul e_L m S_CW).symm
    _ = e_L (algClosureInvariantsToFieldPointsHom L (C • W) Qb_CW - e_L.symm P) :=
        congrArg e_L hS_CW
    _ = algClosureInvariantsToFieldPointsHom L W Qb_W - P := by
        rw [map_sub, hmap_Qb, e_L.apply_symm_apply]

/-- Injectivity modulo `m`: `Qb ∈ W(K̄)^{G_L}` maps into `m • W(L)` iff `Qb ∈ m • W(K̄)^{G_L}`. -/
theorem algClosureInvariantsToFieldPointsHom_mem_nsmul_iff {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (L : Type) [Field L] [Algebra K L]
    {m : ℕ} (hm : m ≠ 0) (Qb : (resAbsPointRep L W).ρ.invariants) :
    algClosureInvariantsToFieldPointsHom L W Qb ∈
      (nsmulAddMonoidHom (α := (W.toAffine.baseChange L).Point) m).range ↔
    Qb ∈ (nsmulAddMonoidHom (α := (resAbsPointRep L W).ρ.invariants) m).range := by
  rw [← fieldKummerHom_eq_zero_iff L W hm,
    ← algClosureToFieldTorsionCohomologyEquiv_localKummerHom L W hm Qb,
    map_eq_zero_iff _ (algClosureToFieldTorsionCohomologyEquiv L W hm).injective,
    localKummerHom_eq_zero_iff L W hm]

/-- **Canonical Local Kummer Quotient Completion Isomorphism**:
For any elliptic curve `W / K` over a characteristic-`0` field `K`, any complete nontrivially
normed extension `L / K` with `DenseRange (algebraMap K L)`, and any `m > 0`:
`(W(K̄)^{G_L} ⧸ m • W(K̄)^{G_L}) ≃+ (W(L) ⧸ m • W(L))`. -/
def localKummerQuotientCompletionEquiv {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [Algebra K L]
    (hdense : DenseRange (algebraMap K L)) {m : ℕ} (hm : 0 < m) :
    ((resAbsPointRep L W).ρ.invariants ⧸
        (nsmulAddMonoidHom (α := (resAbsPointRep L W).ρ.invariants) m).range) ≃+
      ((W.toAffine.baseChange L).Point ⧸
        (nsmulAddMonoidHom (α := (W.toAffine.baseChange L).Point) m).range) := by
  let A_alg := (resAbsPointRep L W).ρ.invariants
  let A_comp := (W.toAffine.baseChange L).Point
  let f := (QuotientAddGroup.mk' ((nsmulAddMonoidHom (α := A_comp) m).range)).comp
    (algClosureInvariantsToFieldPointsHom L W)
  have hker : ∀ x : A_alg, x ∈ (nsmulAddMonoidHom (α := A_alg) m).range → f x = 0 := by
    intro x hx
    change QuotientAddGroup.mk (algClosureInvariantsToFieldPointsHom L W x) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact (algClosureInvariantsToFieldPointsHom_mem_nsmul_iff W L hm.ne' x).mpr hx
  let qHom : (A_alg ⧸ (nsmulAddMonoidHom (α := A_alg) m).range) →+ (A_comp ⧸ (nsmulAddMonoidHom (α := A_comp) m).range) :=
    QuotientAddGroup.lift ((nsmulAddMonoidHom (α := A_alg) m).range) f hker
  refine AddEquiv.ofBijective qHom ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (algClosureInvariantsToFieldPointsHom L W x) = 0 at hq
    rw [QuotientAddGroup.eq_zero_iff,
      algClosureInvariantsToFieldPointsHom_mem_nsmul_iff W L hm.ne' x] at hq
    change QuotientAddGroup.mk x = 0
    rwa [QuotientAddGroup.eq_zero_iff]
  · intro q_comp
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q_comp
    obtain ⟨Qb, hQb⟩ := exists_algClosureInvariants_mod_nsmul_of_dense W L hdense hm P
    refine ⟨QuotientAddGroup.mk Qb, ?_⟩
    change QuotientAddGroup.mk (algClosureInvariantsToFieldPointsHom L W Qb) =
      QuotientAddGroup.mk P
    rw [QuotientAddGroup.eq]
    have hneg : -(algClosureInvariantsToFieldPointsHom L W Qb) + P =
        -(algClosureInvariantsToFieldPointsHom L W Qb - P) := by abel
    rw [hneg]
    exact neg_mem hQb

/-- Exact matching of local Kummer images under `algClosureToFieldTorsionCohomologyEquiv`. -/
theorem algClosureToFieldTorsionCohomologyEquiv_mem_range_fieldKummerHom_iff
    {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [Algebra K L]
    (hdense : DenseRange (algebraMap K L)) {m : ℕ} (hm : 0 < m)
    (s : continuousCohomology 1
      (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
        (ellipticTorsionTopRep W m))) :
    algClosureToFieldTorsionCohomologyEquiv L W hm.ne' s ∈
      Set.range (fieldKummerHom L W hm.ne') ↔
    s ∈ Set.range (localKummerHom L W hm.ne') := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨Qb, ⟨S, hS⟩⟩ := exists_algClosureInvariants_mod_nsmul_of_dense W L hdense hm P
    dsimp only at hS
    have hP_eq : P = algClosureInvariantsToFieldPointsHom L W Qb - m • S :=
      eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hS.symm).symm)
    have hS_ker : fieldKummerHom L W hm.ne' (m • S) = 0 :=
      (fieldKummerHom_eq_zero_iff L W hm.ne' (m • S)).mpr ⟨S, rfl⟩
    have hfk :
        fieldKummerHom L W hm.ne' P =
          algClosureToFieldTorsionCohomologyEquiv L W hm.ne' (localKummerHom L W hm.ne' Qb) := by
      rw [hP_eq, map_sub, hS_ker, sub_zero,
        algClosureToFieldTorsionCohomologyEquiv_localKummerHom L W hm.ne' Qb]
    rw [hfk] at hP
    exact ⟨Qb, (algClosureToFieldTorsionCohomologyEquiv L W hm.ne').injective hP⟩
  · rintro ⟨Qb, rfl⟩
    exact ⟨algClosureInvariantsToFieldPointsHom L W Qb,
      (algClosureToFieldTorsionCohomologyEquiv_localKummerHom L W hm.ne' Qb).symm⟩

end LocalKummerQuotientIsomorphism

/-! ## Section 4: Local `H¹` Isomorphism and Classical Completion-Closure `Sel_m` & `Ш` Fidelity -/

section CompletionClosureSelmerAndShaFidelity

/-- Bijectivity of `H¹_cont(G_L, W(K̄)) →+ H¹_cont(G_L, W(L̄))` for any complete nontrivially
normed extension `L / K` in which `algebraMap K L` has dense range (Milne, *Arithmetic Duality
Theorems*, Remark I.3.10). -/
theorem algClosureToFieldEllipticCohomologyHom_bijective {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [Algebra K L]
    (hdense : DenseRange (algebraMap K L)) :
    Function.Bijective (algClosureToFieldEllipticCohomologyHom L W) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let : CompactSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
  let : T2Space (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (T2Space (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
  let : TotallyDisconnectedSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
  let φ := Field.absoluteGaloisGroup.map (algebraMap K L)
  let eU := resDiscreteH1Equiv φ (absPointRep K K W)
  refine ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro u hu
    change algClosureToFieldEllipticCohomologyHom L W u = 0 at hu
    have hu_fin : IsOfFinAddOrder u := by
      obtain ⟨m, hm_pos, hmu⟩ :=
        Cohomology.nativePositiveCohomology_torsion (resAbsPointRep L W) 0 (eU u)
      rw [← map_nsmul, map_eq_zero_iff eU eU.injective] at hmu
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_pos, hmu⟩
    obtain ⟨m, hm_pos, hmu0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hu_fin
    obtain ⟨s, rfl⟩ := (mem_range_localTorsionInclCohomologyHom_iff L W hm_pos.ne' u).mpr hmu0
    have hcomm := fieldTorsionInclCohomologyHom_comp_algClosureEquiv L W hm_pos.ne' s
    rw [hu] at hcomm
    have hmem_fk :
        algClosureToFieldTorsionCohomologyEquiv L W hm_pos.ne' s ∈
          Set.range (fieldKummerHom L W hm_pos.ne') :=
      (mem_range_fieldKummerHom_iff L W hm_pos.ne' _).mpr hcomm
    have hmem_lk : s ∈ Set.range (localKummerHom L W hm_pos.ne') :=
      (algClosureToFieldTorsionCohomologyEquiv_mem_range_fieldKummerHom_iff W L hdense hm_pos s).mp
        hmem_fk
    exact (mem_range_localKummerHom_iff L W hm_pos.ne' s).mp hmem_lk
  · intro w
    have hw_fin : IsOfFinAddOrder w :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        (Cohomology.nativePositiveCohomology_torsion (absPointRep K L W) 0 w)
    obtain ⟨m, hm_pos, hmw0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hw_fin
    obtain ⟨t, rfl⟩ := (mem_range_fieldTorsionInclCohomologyHom_iff L W hm_pos.ne' w).mpr hmw0
    let s := (algClosureToFieldTorsionCohomologyEquiv L W hm_pos.ne').symm t
    refine ⟨localTorsionInclCohomologyHom L W m s, ?_⟩
    rw [← fieldTorsionInclCohomologyHom_comp_algClosureEquiv L W hm_pos.ne' s]
    dsimp [s]
    rw [AddEquiv.apply_symm_apply]

/-- **Canonical Local Continuous Galois Cohomology Completion-Closure Isomorphism**:
`H¹_cont(G_L, W(K̄)) ≃+ H¹_cont(G_L, W(AlgebraicClosure L))` for every elliptic curve `W / K`
and every complete nontrivially normed extension `L / K` with `DenseRange (algebraMap K L)`. -/
def localCohomologyCompletionEquiv {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [Algebra K L]
    (hdense : DenseRange (algebraMap K L)) :
    continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
          (ellipticTopRep W)) ≃+
      continuousCohomology 1 (ellipticFieldTopRep W L) :=
  AddEquiv.ofBijective
    (algClosureToFieldEllipticCohomologyHom L W)
    (algClosureToFieldEllipticCohomologyHom_bijective W L hdense)

/-- Restriction `H¹_cont(G_K, W[m](K̄)) →+ H¹_cont(G_L, W[m](K̄))`. -/
def resTorsionCohomologyHom {K : Type} [Field K] (W : WeierstrassCurve K) (m : ℕ)
    (L : Type) [Field L] [Algebra K L] :
    continuousCohomology 1 (ellipticTorsionTopRep W m) →+
      continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
          (ellipticTorsionTopRep W m)) :=
  (_root_.ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 _) 1).hom.toAddMonoidHom

/-- Restriction `H¹_cont(G_K, W(K̄)) →+ H¹_cont(G_L, W(K̄))`. -/
def resEllipticCohomologyHom {K : Type} [Field K] (W : WeierstrassCurve K)
    (L : Type) [Field L] [Algebra K L] :
    continuousCohomology 1 (ellipticTopRep W) →+
      continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom
          (ellipticTopRep W)) :=
  (_root_.ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 _) 1).hom.toAddMonoidHom

/-- The `m`-Selmer group defined via local `W(K̄)`-coefficient Kummer images across a family `f` of
extensions of `K`. -/
def ellipticSelmer {K : Type} {V : Type*} [Field K] [CharZero K]
    (f : V → Type) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (W : WeierstrassCurve K) [W.IsElliptic] {m : ℕ} (hm : m ≠ 0) :
    AddSubgroup (continuousCohomology 1 (ellipticTorsionTopRep W m)) where
  carrier := {s | ∀ v : V, resTorsionCohomologyHom W m (f v) s ∈ Set.range (localKummerHom (f v) W hm)}
  zero_mem' v := ⟨0, by rw [map_zero, map_zero]⟩
  add_mem' {s₁ s₂} hs₁ hs₂ v := by
    obtain ⟨P₁, hP₁⟩ := hs₁ v
    obtain ⟨P₂, hP₂⟩ := hs₂ v
    exact ⟨P₁ + P₂, by rw [map_add, map_add, hP₁, hP₂]⟩
  neg_mem' {s} hs v := by
    obtain ⟨P, hP⟩ := hs v
    exact ⟨-P, by rw [map_neg, map_neg, hP]⟩

/-- The classical completion-closure `m`-Selmer group across a family `f` of extensions of `K`:
classes `s ∈ H¹_cont(G_K, W[m](K̄))` whose restriction at every `v` maps under
`W[m](K̄) ≃+ W[m](AlgebraicClosure (f v))` into the image of the classical local Kummer map
`W(f v) →+ H¹_cont(G_{f v}, W[m](AlgebraicClosure (f v)))`. -/
def classicalCompletionSelmer {K : Type} {V : Type*} [Field K] [CharZero K]
    (f : V → Type) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (W : WeierstrassCurve K) [W.IsElliptic] {m : ℕ} (hm : m ≠ 0) :
    AddSubgroup (continuousCohomology 1 (ellipticTorsionTopRep W m)) where
  carrier :=
    {s | ∀ v : V,
      algClosureToFieldTorsionCohomologyEquiv (f v) W hm
        (resTorsionCohomologyHom W m (f v) s) ∈
      Set.range (fieldKummerHom (f v) W hm)}
  zero_mem' v := ⟨0, by rw [map_zero, map_zero, map_zero]⟩
  add_mem' {s₁ s₂} hs₁ hs₂ v := by
    obtain ⟨P₁, hP₁⟩ := hs₁ v
    obtain ⟨P₂, hP₂⟩ := hs₂ v
    exact ⟨P₁ + P₂, by rw [map_add, map_add, map_add, hP₁, hP₂]⟩
  neg_mem' {s} hs v := by
    obtain ⟨P, hP⟩ := hs v
    exact ⟨-P, by rw [map_neg, map_neg, map_neg, hP]⟩

/-- **Exact Identity of `ellipticSelmer` and `classicalCompletionSelmer`**:
Across any family `f : V → Type` of complete nontrivially normed extensions of `K` with
`DenseRange (algebraMap K (f v))`, `ellipticSelmer f W hm.ne' = classicalCompletionSelmer f W hm.ne'`
as subgroups of `H¹_cont(G_K, W[m](K̄))`. -/
theorem ellipticSelmer_eq_classicalCompletionSelmer {K : Type} {V : Type*} [Field K] [CharZero K]
    (f : V → Type) [∀ v, NontriviallyNormedField (f v)] [∀ v, CompleteSpace (f v)]
    [∀ v, Algebra K (f v)] (hdense : ∀ v, DenseRange (algebraMap K (f v)))
    (W : WeierstrassCurve K) [W.IsElliptic] {m : ℕ} (hm : 0 < m) :
    ellipticSelmer f W hm.ne' = classicalCompletionSelmer f W hm.ne' := by
  ext s
  exact forall_congr' fun v =>
    (algClosureToFieldTorsionCohomologyEquiv_mem_range_fieldKummerHom_iff W (f v) (hdense v) hm
      (resTorsionCohomologyHom W m (f v) s)).symm

/-- Classical completion-closure restriction map
`H¹_cont(G_K, W(K̄)) →+ H¹_cont(G_L, W(AlgebraicClosure L))`. -/
def resToCompletionCohomologyHom {K : Type} [Field K] (W : WeierstrassCurve K)
    (L : Type) [Field L] [Algebra K L] :
    continuousCohomology 1 (ellipticTopRep W) →+
      continuousCohomology 1 (ellipticFieldTopRep W L) :=
  (algClosureToFieldEllipticCohomologyHom L W).comp (resEllipticCohomologyHom W L)

/-- Classical completion-closure Tate–Shafarevich group
`ker(H¹_cont(G_K, W(K̄)) → ∏_v H¹_cont(G_{f v}, W(AlgebraicClosure (f v))))`. -/
def classicalCompletionTateShafarevich {K : Type} {V : Type*} [Field K]
    (f : V → Type) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (W : WeierstrassCurve K) :
    AddSubgroup (continuousCohomology 1 (ellipticTopRep W)) where
  carrier := {x | ∀ v : V, resToCompletionCohomologyHom W (f v) x = 0}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy v := by rw [map_add, hx v, hy v, add_zero]
  neg_mem' {x} hx v := by rw [map_neg, hx v, neg_zero]

/-- **Exact Reconciliation of Mathlib `ContinuousCohomology.tateShafarevich` with Classical
Completion-Closure `Ш`**:
For every elliptic curve `W / K` over a characteristic-`0` field `K` and every family
`f : V → Type` of complete nontrivially normed extensions of `K` with
`DenseRange (algebraMap K (f v))`,
`_root_.ContinuousCohomology.tateShafarevich f (ellipticTopRep W) 1 = classicalCompletionTateShafarevich f W`
as subgroups of `H¹_cont(G_K, W(K̄))`. -/
theorem ellipticTateShafarevich_eq_classicalCompletionTateShafarevich
    {K : Type} {V : Type*} [Field K] [CharZero K]
    (f : V → Type) [∀ v, NontriviallyNormedField (f v)] [∀ v, CompleteSpace (f v)]
    [∀ v, Algebra K (f v)] (hdense : ∀ v, DenseRange (algebraMap K (f v)))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    _root_.ContinuousCohomology.tateShafarevich f (ellipticTopRep W) 1 =
      classicalCompletionTateShafarevich f W := by
  ext x
  rw [_root_.ContinuousCohomology.mem_tateShafarevich]
  refine forall_congr' fun v => ?_
  have hinj := (algClosureToFieldEllipticCohomologyHom_bijective W (f v) (hdense v)).1
  exact (map_eq_zero_iff (algClosureToFieldEllipticCohomologyHom (f v) W) hinj).symm

end CompletionClosureSelmerAndShaFidelity

/-! ## Section 5: Instantiations for Arbitrary Number Fields and for `ℚ` (`ℝ` and `ℚ_[p]`) -/

section NumberFieldAndRatInstantiations

/-- Local Kummer quotient completion isomorphism at every place `v : Place K` of any number field. -/
def numberField_localKummerQuotientCompletionEquiv
    {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (v : Place K) {m : ℕ} (hm : 0 < m) :
    ((resAbsPointRep v.Completion W).ρ.invariants ⧸
        (nsmulAddMonoidHom (α := (resAbsPointRep v.Completion W).ρ.invariants) m).range) ≃+
      ((W.toAffine.baseChange v.Completion).Point ⧸
        (nsmulAddMonoidHom (α := (W.toAffine.baseChange v.Completion).Point) m).range) :=
  localKummerQuotientCompletionEquiv W v.Completion v.denseRange_algebraMap hm

/-- Local continuous Galois cohomology completion-closure isomorphism at every place `v : Place K`
of any number field. -/
def numberField_localCohomologyCompletionEquiv
    {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (v : Place K) :
    continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)).toMonoidHom
          (ellipticTopRep W)) ≃+
      continuousCohomology 1 (ellipticFieldTopRep W v.Completion) :=
  localCohomologyCompletionEquiv W v.Completion v.denseRange_algebraMap

/-- Exact `Sel_m` reconciliation across all places `v : Place K` of any number field `K`. -/
theorem numberField_ellipticSelmer_eq_classicalCompletionSelmer
    {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    ellipticSelmer (fun v : Place K => v.Completion) W hm.ne' =
      classicalCompletionSelmer (fun v : Place K => v.Completion) W hm.ne' :=
  ellipticSelmer_eq_classicalCompletionSelmer (fun v : Place K => v.Completion)
    (fun v => v.denseRange_algebraMap) W hm

/-- Exact reconciliation of Mathlib `ContinuousCohomology.tateShafarevich` with classical
completion-closure `Ш(W/K)` across all places `v : Place K` of any number field `K`. -/
theorem numberField_ellipticTateShafarevich_eq_classicalCompletionTateShafarevich
    {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    _root_.ContinuousCohomology.tateShafarevich (fun v : Place K => v.Completion)
        (ellipticTopRep W) 1 =
      classicalCompletionTateShafarevich (fun v : Place K => v.Completion) W :=
  ellipticTateShafarevich_eq_classicalCompletionTateShafarevich
    (fun v : Place K => v.Completion) (fun v => v.denseRange_algebraMap) W

/-- All places of `ℚ`: `Sum.inl ()` is `∞` (`ℝ`) and `Sum.inr p` is the `p`-adic place (`ℚ_[p]`). -/
abbrev RatPlace : Type := Unit ⊕ Nat.Primes

/-- Native completion of `ℚ` at `v : RatPlace` (`ℝ` at `∞` and `ℚ_[p]` at a prime `p`). -/
def ratCompletion : RatPlace → Type
  | .inl _ => ℝ
  | .inr p => @Padic p.1 ⟨p.2⟩

instance instNontriviallyNormedFieldRatCompletion (v : RatPlace) :
    NontriviallyNormedField (ratCompletion v) := by
  cases v with
  | inl _ => dsimp [ratCompletion]; infer_instance
  | inr p =>
    have : Fact p.1.Prime := ⟨p.2⟩
    dsimp [ratCompletion]
    infer_instance

instance instCompleteSpaceRatCompletion (v : RatPlace) :
    CompleteSpace (ratCompletion v) := by
  cases v with
  | inl _ => dsimp [ratCompletion]; infer_instance
  | inr p =>
    have : Fact p.1.Prime := ⟨p.2⟩
    dsimp [ratCompletion]
    infer_instance

instance instAlgebraRatCompletion (v : RatPlace) :
    Algebra ℚ (ratCompletion v) := by
  cases v with
  | inl _ => dsimp [ratCompletion]; infer_instance
  | inr p =>
    have : Fact p.1.Prime := ⟨p.2⟩
    dsimp [ratCompletion]
    infer_instance

theorem denseRange_ratCompletion (v : RatPlace) :
    DenseRange (algebraMap ℚ (ratCompletion v)) := by
  cases v with
  | inl _ =>
    change DenseRange (algebraMap ℚ ℝ)
    have hfun : (algebraMap ℚ ℝ : ℚ → ℝ) = Rat.cast := funext fun q =>
      RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ ℝ) (Rat.castHom ℝ)) q
    rw [hfun]
    exact Rat.denseRange_cast (𝕜 := ℝ)
  | inr p =>
    have : Fact p.1.Prime := ⟨p.2⟩
    change DenseRange (algebraMap ℚ ℚ_[p.1])
    have hfun : (algebraMap ℚ ℚ_[p.1] : ℚ → ℚ_[p.1]) = Rat.cast := funext fun q =>
      RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ ℚ_[p.1]) (Rat.castHom ℚ_[p.1])) q
    rw [hfun]
    exact Padic.denseRange_ratCast p.1

/-- Local Kummer quotient completion isomorphism over `ℚ` at every `v : RatPlace` (`ℝ` and `ℚ_[p]`). -/
def rat_localKummerQuotientCompletionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (v : RatPlace) {m : ℕ} (hm : 0 < m) :
    ((resAbsPointRep (ratCompletion v) W).ρ.invariants ⧸
        (nsmulAddMonoidHom (α := (resAbsPointRep (ratCompletion v) W).ρ.invariants) m).range) ≃+
      ((W.toAffine.baseChange (ratCompletion v)).Point ⧸
        (nsmulAddMonoidHom (α := (W.toAffine.baseChange (ratCompletion v)).Point) m).range) :=
  localKummerQuotientCompletionEquiv W (ratCompletion v) (denseRange_ratCompletion v) hm

/-- Local continuous Galois cohomology completion-closure isomorphism over `ℚ` at every
`v : RatPlace` (`ℝ` and `ℚ_[p]`):
`H¹_cont(G_{ℚ_v}, W(ℚ̄)) ≃+ H¹_cont(G_{ℚ_v}, W(AlgebraicClosure (ratCompletion v)))`. -/
def rat_localCohomologyCompletionEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : RatPlace) :
    continuousCohomology 1
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
          (ellipticTopRep W)) ≃+
      continuousCohomology 1 (ellipticFieldTopRep W (ratCompletion v)) :=
  localCohomologyCompletionEquiv W (ratCompletion v) (denseRange_ratCompletion v)

/-- Exact `Sel_m` reconciliation over `ℚ` across `ℝ` and all `ℚ_[p]`. -/
theorem rat_ellipticSelmer_eq_classicalCompletionSelmer (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 0 < m) :
    ellipticSelmer ratCompletion W hm.ne' =
      classicalCompletionSelmer ratCompletion W hm.ne' :=
  ellipticSelmer_eq_classicalCompletionSelmer ratCompletion denseRange_ratCompletion W hm

/-- Exact reconciliation of Mathlib `ContinuousCohomology.tateShafarevich` with classical
completion-closure `Ш(W/ℚ)` across `ℝ` and all `ℚ_[p]`. -/
theorem rat_ellipticTateShafarevich_eq_classicalCompletionTateShafarevich
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    _root_.ContinuousCohomology.tateShafarevich ratCompletion (ellipticTopRep W) 1 =
      classicalCompletionTateShafarevich ratCompletion W :=
  ellipticTateShafarevich_eq_classicalCompletionTateShafarevich
    ratCompletion denseRange_ratCompletion W

end NumberFieldAndRatInstantiations

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

end
