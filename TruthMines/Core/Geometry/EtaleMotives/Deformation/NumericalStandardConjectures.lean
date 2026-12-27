/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalChowRing
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.IntersectionNormalization

/-! # Numerical Standard Conjectures `A_num` and `I_num` on genuine smooth proper schemes

Formulates Grothendieck's cycle-theoretic Hard Lefschetz conjecture `A_num` and
Hodge-type positivity conjecture `I_num` directly on the Fulton diagonal
numerical Chow algebra `NumericalChowRing s d` of an actual smooth proper
Mathlib `Scheme` `s : X ⟶ Spec k` over an arbitrary field `k` (with zero proxy
ring abstractions). Proves:
1. Symmetry of the Hodge-Riemann Lefschetz bilinear form `⟨z, L^{d - 2r} w⟩_num`;
2. `⟨-, L^{d - 2r} -⟩_num`-orthogonality between `L(N^{r - 1}(X)_ℚ)` and the
   primitive subspace `P^r_num(X, L) = ker(L^{d - 2r + 1})`;
3. Anisotropy / injectivity of `L^{d - 2r}` on `P^r_num(X, L)` from Hodge-Riemann
   positivity; and
4. Unconditional non-proxy geometric verification of `N^0(Spec K)_ℚ ≃ₗ[ℚ] ℚ` and
   `SatisfiesStandardConjectureI_num` on the actual scheme `Spec K` over any field `K`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

section GeneralScheme
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]

/-- Iterated Fulton diagonal intersection with `L^m` (`L ∈ N^1(X)_ℚ`), transporting
codimension `i` to codimension `i + m`. -/
def lefschetzPow (L : NumericalCodimGroup s d 1) (m : ℕ) (i : ℤ) :
    NumericalCodimGroup s d i →ₗ[ℚ] NumericalCodimGroup s d (i + m) :=
  (DirectSum.component ℚ ℤ (NumericalCodimGroup s d) (i + m)).comp
    ((LinearMap.mulLeft ℚ ((DirectSum.of (NumericalCodimGroup s d) 1 L) ^ m)).comp
      (DirectSum.lof ℚ ℤ (NumericalCodimGroup s d) i))

/-- Ring representation of `lefschetzPow`: multiplying `of i x` by `(of 1 L)^m` in
`NumericalChowRing s d` lands purely in homogeneous codimension `i + m`. -/
theorem of_lefschetzPow (L : NumericalCodimGroup s d 1) (m : ℕ) :
    ∀ (i : ℤ) (x : NumericalCodimGroup s d i),
      (DirectSum.of (NumericalCodimGroup s d) 1 L) ^ m *
          DirectSum.of (NumericalCodimGroup s d) i x =
        DirectSum.of (NumericalCodimGroup s d) (i + m) (lefschetzPow s d L m i x) := by
  induction m with
  | zero =>
    intro i x
    have h1 : (DirectSum.of (NumericalCodimGroup s d) 1 L) ^ 0 *
        DirectSum.of (NumericalCodimGroup s d) i x =
        DirectSum.of (NumericalCodimGroup s d) (i + (0 : ℕ)) x := by
      simp
    simp only [lefschetzPow, LinearMap.comp_apply, LinearMap.mulLeft_apply, DirectSum.lof_eq_of]
    rw [h1, DirectSum.component.of_self]
  | succ m ih =>
    intro i x
    have hstep : (DirectSum.of (NumericalCodimGroup s d) 1 L) ^ (m + 1) *
        DirectSum.of (NumericalCodimGroup s d) i x =
        DirectSum.of (NumericalCodimGroup s d) (i + ((m + 1 : ℕ) : ℤ))
          (numericalCodimMul s d 1 (i + m) (i + ((m + 1 : ℕ) : ℤ)) (by omega) L
            (lefschetzPow s d L m i x)) := by
      rw [pow_succ', mul_assoc, ih i x, DirectSum.of_mul_of]
      exact of_numericalCodimMul_eq s d 1 (i + m) (i + ((m + 1 : ℕ) : ℤ)) (by omega) L
        (lefschetzPow s d L m i x)
    simp only [lefschetzPow, LinearMap.comp_apply, LinearMap.mulLeft_apply, DirectSum.lof_eq_of]
    rw [hstep, DirectSum.component.of_self]

theorem of_lefschetzPow_eq_zero_iff (L : NumericalCodimGroup s d 1) (m : ℕ) (i : ℤ)
    (x : NumericalCodimGroup s d i) :
    lefschetzPow s d L m i x = 0 ↔
      (DirectSum.of (NumericalCodimGroup s d) 1 L) ^ m *
        DirectSum.of (NumericalCodimGroup s d) i x = 0 := by
  rw [of_lefschetzPow]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    have hc := congrArg (DirectSum.component ℚ ℤ (NumericalCodimGroup s d) (i + m)) h
    simpa using hc

/-- The primitive numerical Chow subspace `P^r_num(X, L) := ker(L^{d - 2r + 1})` in
codimension `r` (`2r ≤ d`). -/
def NumericalPrimitiveSubmodule (L : NumericalCodimGroup s d 1) (r : ℕ) (_hr : 2 * r ≤ d) :
    Submodule ℚ (NumericalCodimGroup s d r) :=
  LinearMap.ker (lefschetzPow s d L (d - 2 * r + 1) r)

theorem mem_numericalPrimitiveSubmodule_iff (L : NumericalCodimGroup s d 1) (r : ℕ) (hr : 2 * r ≤ d)
    (z : NumericalCodimGroup s d r) :
    z ∈ NumericalPrimitiveSubmodule s d L r hr ↔
      (DirectSum.of (NumericalCodimGroup s d) 1 L) ^ (d - 2 * r + 1) *
        DirectSum.of (NumericalCodimGroup s d) r z = 0 :=
  (LinearMap.mem_ker).trans (of_lefschetzPow_eq_zero_iff s d L (d - 2 * r + 1) r z)

/-- The Lefschetz bilinear form `(z, w) ↦ deg(L^{d - 2r} · z · w)` on `N^r(X)_ℚ`. -/
def numericalLefschetzForm (L : NumericalCodimGroup s d 1) (r : ℕ) (hr : 2 * r ≤ d) :
    NumericalCodimGroup s d r →ₗ[ℚ] NumericalCodimGroup s d r →ₗ[ℚ] ℚ :=
  (numericalCodimPairing s d r ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)) (by omega)).compl₂
    (lefschetzPow s d L (d - 2 * r) r)

theorem numericalLefschetzForm_eq_ringDeg (L : NumericalCodimGroup s d 1) (r : ℕ) (hr : 2 * r ≤ d)
    (z w : NumericalCodimGroup s d r) :
    numericalLefschetzForm s d L r hr z w =
      numericalRingDeg s d
        ((DirectSum.of (NumericalCodimGroup s d) 1 L) ^ (d - 2 * r) *
          DirectSum.of (NumericalCodimGroup s d) r z *
          DirectSum.of (NumericalCodimGroup s d) r w) := by
  have hmul :
      (DirectSum.of (NumericalCodimGroup s d) 1 L) ^ (d - 2 * r) *
          DirectSum.of (NumericalCodimGroup s d) r z *
          DirectSum.of (NumericalCodimGroup s d) r w =
        DirectSum.of (NumericalCodimGroup s d) r z *
          ((DirectSum.of (NumericalCodimGroup s d) 1 L) ^ (d - 2 * r) *
            DirectSum.of (NumericalCodimGroup s d) r w) := by
    ring
  rw [hmul, of_lefschetzPow, numericalRingDeg_of_mul s d r ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)) (by omega)]
  rfl

theorem numericalLefschetzForm_symm (L : NumericalCodimGroup s d 1) (r : ℕ) (hr : 2 * r ≤ d)
    (z w : NumericalCodimGroup s d r) :
    numericalLefschetzForm s d L r hr z w = numericalLefschetzForm s d L r hr w z := by
  rw [numericalLefschetzForm_eq_ringDeg, numericalLefschetzForm_eq_ringDeg]
  congr 1
  ring

/-- Every `L`-multiple from codimension `r - 1` is `⟨-, L^{d - 2r} -⟩_num`-orthogonal to
every primitive class `z ∈ P^r_num(X, L)`. -/
theorem primitive_orthogonal_lefschetzImage (L : NumericalCodimGroup s d 1) (r : ℕ)
    (hr : 2 * r ≤ d) (y : NumericalCodimGroup s d ((r : ℤ) - 1))
    (z : NumericalCodimGroup s d r) (hz : z ∈ NumericalPrimitiveSubmodule s d L r hr) :
    numericalLefschetzForm s d L r hr
        (numericalCodimMul s d 1 ((r : ℤ) - 1) r (by omega) L y) z = 0 := by
  rw [mem_numericalPrimitiveSubmodule_iff] at hz
  rw [numericalLefschetzForm_eq_ringDeg]
  have hy : DirectSum.of (NumericalCodimGroup s d) r
      (numericalCodimMul s d 1 ((r : ℤ) - 1) r (by omega) L y) =
      DirectSum.of (NumericalCodimGroup s d) 1 L *
        DirectSum.of (NumericalCodimGroup s d) ((r : ℤ) - 1) y := by
    rw [DirectSum.of_mul_of]
    exact (of_numericalCodimMul_eq s d 1 ((r : ℤ) - 1) r (by omega) L y).symm
  rw [hy]
  have hzero :
      (DirectSum.of (NumericalCodimGroup s d) 1 L) ^ (d - 2 * r) *
          (DirectSum.of (NumericalCodimGroup s d) 1 L *
            DirectSum.of (NumericalCodimGroup s d) ((r : ℤ) - 1) y) *
          DirectSum.of (NumericalCodimGroup s d) r z =
        DirectSum.of (NumericalCodimGroup s d) ((r : ℤ) - 1) y *
          ((DirectSum.of (NumericalCodimGroup s d) 1 L) ^ (d - 2 * r + 1) *
            DirectSum.of (NumericalCodimGroup s d) r z) := by
    rw [pow_succ']
    ring
  rw [hzero, hz, mul_zero, map_zero]

/-- Grothendieck's numerical Hard Lefschetz conjecture `A_num^r(X, L)` on the genuine
smooth proper scheme `s : X ⟶ Spec k`. -/
def SatisfiesStandardConjectureA_numAt (L : NumericalCodimGroup s d 1) (r : ℕ) (_hr : 2 * r ≤ d) :
    Prop :=
  Function.Bijective (lefschetzPow s d L (d - 2 * r) r)

/-- Grothendieck's Hodge-type numerical positivity conjecture `HR^r_num(X, L)` on the
genuine smooth proper scheme `s : X ⟶ Spec k`. -/
def SatisfiesNumericalHodgeRiemannAt (L : NumericalCodimGroup s d 1) (r : ℕ) (hr : 2 * r ≤ d) :
    Prop :=
  ∀ z : NumericalCodimGroup s d r,
    z ∈ NumericalPrimitiveSubmodule s d L r hr →
      z ≠ 0 → 0 < (-1 : ℚ) ^ r * numericalLefschetzForm s d L r hr z z

/-- Grothendieck's full Hodge-type numerical Standard Conjecture `I_num(X, L)` across
all codimensions `0 ≤ r ≤ ⌊d / 2⌋` on the genuine smooth proper scheme `s : X ⟶ Spec k`. -/
def SatisfiesStandardConjectureI_num (L : NumericalCodimGroup s d 1) : Prop :=
  ∀ (r : ℕ) (hr : 2 * r ≤ d),
    SatisfiesStandardConjectureA_numAt s d L r hr ∧
      SatisfiesNumericalHodgeRiemannAt s d L r hr

/-- Hodge-Riemann positivity in codimension `r` makes `L^{d - 2r}` injective on the
primitive numerical Chow subspace `P^r_num(X, L)`. -/
theorem primitive_anisotropic_of_hodgeRiemann (L : NumericalCodimGroup s d 1) (r : ℕ)
    (hr : 2 * r ≤ d) (hHR : SatisfiesNumericalHodgeRiemannAt s d L r hr)
    (z : NumericalCodimGroup s d r) (hz : z ∈ NumericalPrimitiveSubmodule s d L r hr)
    (hform : numericalLefschetzForm s d L r hr z z = 0) : z = 0 := by
  by_contra hne
  have hpos := hHR z hz hne
  rw [hform, mul_zero] at hpos
  exact lt_irrefl 0 hpos

theorem lefschetzPow_zero_on_primitive_imp_zero (L : NumericalCodimGroup s d 1) (r : ℕ)
    (hr : 2 * r ≤ d) (hHR : SatisfiesNumericalHodgeRiemannAt s d L r hr)
    (z : NumericalCodimGroup s d r) (hz : z ∈ NumericalPrimitiveSubmodule s d L r hr)
    (hLz : lefschetzPow s d L (d - 2 * r) r z = 0) : z = 0 := by
  apply primitive_anisotropic_of_hodgeRiemann s d L r hr hHR z hz
  change numericalCodimPairing s d r ((r : ℤ) + ((d - 2 * r : ℕ) : ℤ)) _ z
    (lefschetzPow s d L (d - 2 * r) r z) = 0
  rw [hLz, map_zero]

end GeneralScheme

section FieldPointWitness
variable (K : Type u) [Field K]
local notation "P" => Spec (CommRingCat.of K)
local notation "u₀" => (𝟙 (P))

theorem point_chowDegree (a : ChowGroup (.ofField (u₀)) 0) :
    chowDegree (u₀) a = chowPointEquivInt K a := by
  have h1 := DFunLike.congr_fun (chowDegree_eq_structural (u₀)) a
  have h2 := DFunLike.congr_fun (properChowPush_id (u₀) 0) a
  rw [h1, AddMonoidHom.comp_apply]
  exact congrArg (chowPointEquivInt K) h2

theorem point_intersectionDegree (a b : ChowGroup (.ofField (u₀)) 0) :
    intersectionDegree (u₀) 0 0 0 rfl a b = chowPointEquivInt K a * chowPointEquivInt K b := by
  rw [intersectionDegree_common (u₀) 0 0 0 0 rfl rfl rfl a b,
      intersectionAt_default (u₀) 0 0 0 a b,
      point_chowDegree K,
      point_intersection_value K a b]

/-- Canonical `ℚ`-linear evaluation `CH_0(Spec K)_ℚ →ₗ[ℚ] ℚ`. -/
def pointRatEval : RationalChowGroup (.ofField (u₀)) 0 →ₗ[ℚ] ℚ :=
  (((Int.castAddHom ℚ).comp (chowPointEquivInt K).toAddMonoidHom).toIntLinearMap).liftBaseChange ℚ

@[simp] theorem pointRatEval_tmul (c : ℚ) (a : ChowGroup (.ofField (u₀)) 0) :
    pointRatEval K (c ⊗ₜ[ℤ] a) = c * (chowPointEquivInt K a : ℚ) := by
  simp [pointRatEval]

/-- Canonical `ℚ`-linear inverse `ℚ →ₗ[ℚ] CH_0(Spec K)_ℚ` sending `1` to `[Spec K]_ℚ`. -/
def pointRatInv : ℚ →ₗ[ℚ] RationalChowGroup (.ofField (u₀)) 0 :=
  LinearMap.toSpanSingleton ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] pointFund K)

theorem pointRatEval_comp_inv (c : ℚ) : pointRatEval K (pointRatInv K c) = c := by
  simp [pointRatInv]

theorem pointRatInv_comp_eval :
    (pointRatInv K).comp (pointRatEval K) = LinearMap.id := by
  apply ratMap_ext_one
  intro a
  have ha : (chowPointEquivInt K a) • pointFund K = a :=
    (chowPointEquivInt K).injective (by simp)
  change ((chowPointEquivInt K a : ℤ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] pointFund K) = (1 : ℚ) ⊗ₜ[ℤ] a
  rw [Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul, ha]

theorem point_rationalIntersectionDegree (x y : RationalChowGroup (.ofField (u₀)) 0) :
    rationalIntersectionDegree (u₀) 0 0 0 rfl x y = pointRatEval K x * pointRatEval K y := by
  have eq : rationalIntersectionDegree (u₀) 0 0 0 rfl =
      LinearMap.compl₂ (LinearMap.mul ℚ ℚ) (pointRatEval K) ∘ₗ pointRatEval K := by
    apply ratMap_ext_one
    intro a
    apply ratMap_ext_one
    intro b
    simp [point_intersectionDegree K a b]
  exact DFunLike.congr_fun (DFunLike.congr_fun eq x) y

theorem point_ker_rationalIntersectionDegree :
    LinearMap.ker (rationalIntersectionDegree (u₀) 0 0 ((0 : ℕ) - 0) rfl) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have h1 := DFunLike.congr_fun hx ((1 : ℚ) ⊗ₜ[ℤ] pointFund K)
  change rationalIntersectionDegree (u₀) 0 0 0 rfl x ((1 : ℚ) ⊗ₜ[ℤ] pointFund K) = 0 at h1
  rw [point_rationalIntersectionDegree, pointRatEval_tmul, pointFund_value, Int.cast_one,
      mul_one, mul_one] at h1
  have hxid := DFunLike.congr_fun (pointRatInv_comp_eval K) x
  simpa [h1] using hxid.symm

/-- Canonical `ℚ`-linear equivalence `N^0(Spec K)_ℚ ≃ₗ[ℚ] ℚ` on the actual field point `Spec K`. -/
def pointNumericalCodimZeroEquivRat : NumericalCodimGroup (u₀) 0 0 ≃ₗ[ℚ] ℚ :=
  (Submodule.quotEquivOfEqBot _ (point_ker_rationalIntersectionDegree K)).trans
    (LinearEquiv.ofLinear (pointRatEval K) (pointRatInv K)
      (LinearMap.ext (pointRatEval_comp_inv K))
      (pointRatInv_comp_eval K))

theorem point_numericalCodimOne_ne_zero : numericalCodimOne (u₀) 0 ≠ 0 := by
  intro h0
  have hv : pointNumericalCodimZeroEquivRat K (numericalCodimOne (u₀) 0) = 1 := by
    change pointRatEval K ((1 : ℚ) ⊗ₜ[ℤ] fundamentalAt (u₀) 0 ((0 : ℕ) - 0) (sub_zero _)) = 1
    simp [fundamentalAt, smoothFundamentalClass, pointFund_value, ← pointFund]
  rw [h0, map_zero] at hv
  exact zero_ne_one hv

/-- Unconditional verification of `SatisfiesStandardConjectureI_num` on the genuine
0-dimensional smooth proper scheme `Spec K` over any field `K` of arbitrary characteristic. -/
theorem point_satisfiesStandardConjectureI_num (L : NumericalCodimGroup (u₀) 0 1) :
    SatisfiesStandardConjectureI_num (u₀) 0 L := by
  intro r hr
  obtain rfl : r = 0 := by omega
  have hid : lefschetzPow (u₀) 0 L 0 0 = LinearMap.id := by
    ext x
    have h := of_lefschetzPow (u₀) 0 L 0 0 x
    simp only [pow_zero, one_mul] at h
    have hc := congrArg (DirectSum.component ℚ ℤ (NumericalCodimGroup (u₀) 0) 0) h
    simpa using hc.symm
  refine ⟨?_, ?_⟩
  · change Function.Bijective (lefschetzPow (u₀) 0 L 0 0)
    rw [hid]
    exact Function.bijective_id
  · intro z _ hne
    change 0 < (-1 : ℚ) ^ 0 *
      numericalCodimPairing (u₀) 0 0 ((0 : ℤ) + (0 : ℤ)) rfl z (lefschetzPow (u₀) 0 L 0 0 z)
    rw [hid, LinearMap.id_apply, pow_zero, one_mul]
    induction z using Submodule.Quotient.induction_on with
    | _ x =>
      change 0 < rationalIntersectionDegree (u₀) 0 0 0 rfl x x
      rw [point_rationalIntersectionDegree]
      have hx0 : pointRatEval K x ≠ 0 := by
        intro hev
        apply hne
        have hxid := DFunLike.congr_fun (pointRatInv_comp_eval K) x
        have hxz : x = 0 := by simpa [hev] using hxid.symm
        simp [hxz]
      exact mul_self_pos.mpr hx0

end FieldPointWitness

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
