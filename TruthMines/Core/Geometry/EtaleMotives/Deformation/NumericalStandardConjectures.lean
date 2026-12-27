/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalPairing
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.IntersectionNormalization
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalChowRing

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
   positivity;
4. Unconditional verification of `SatisfiesStandardConjectureI_num` on any
   0-dimensional smooth proper scheme with rank-one numerical pairing, together
   with the explicit degree-factorization witness on `Spec K` over any field `K`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

section AbstractRankOnePairing

theorem ratDegree_rankOne_factor {A : Type*} [AddCommGroup A]
    (P : ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ)
    (e : A →+ ℤ) (u : A) (hu : e u = 1)
    (hP : ∀ a b : A, P ((1 : ℚ) ⊗ₜ[ℤ] a) ((1 : ℚ) ⊗ₜ[ℤ] b) = (e a : ℚ) * (e b : ℚ))
    (x y : ℚ ⊗[ℤ] A) :
    P x y = P x ((1 : ℚ) ⊗ₜ[ℤ] u) * P ((1 : ℚ) ⊗ₜ[ℤ] u) y := by
  let U := (1 : ℚ) ⊗ₜ[ℤ] u
  have hrow : ∀ a : A, P ((1 : ℚ) ⊗ₜ[ℤ] a) = (e a : ℚ) • P U := by
    intro a
    apply ratMap_ext_one
    intro b
    rw [LinearMap.smul_apply, smul_eq_mul, hP a b, hP u b, hu, Int.cast_one, one_mul]
  have hu1 : P U U = 1 := by
    dsimp only [U]
    rw [hP u u, hu, Int.cast_one, one_mul]
  have hcol : P.flip y = (P U y) • P.flip U := by
    apply ratMap_ext_one
    intro a
    rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply, LinearMap.flip_apply]
    have hy := DFunLike.congr_fun (hrow a) y
    have hu0 := DFunLike.congr_fun (hrow a) U
    rw [LinearMap.smul_apply, smul_eq_mul] at hy hu0
    rw [hy, hu0, hu1, mul_one, mul_comm]
  have hx := DFunLike.congr_fun hcol x
  rw [LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul] at hx
  exact hx.trans (mul_comm _ _)

def rankOneEquivRat {M : Type*} [AddCommGroup M] [Module ℚ M]
    (B : M →ₗ[ℚ] M →ₗ[ℚ] ℚ)
    (hnondeg : ∀ x : M, (∀ y : M, B x y = 0) → x = 0)
    (u : M) (hu : B u u = 1)
    (hfac : ∀ z w : M, B z w = B z u * B u w) :
    M ≃ₗ[ℚ] ℚ where
  toFun z := B z u
  map_add' z₁ z₂ := by rw [map_add, LinearMap.add_apply]
  map_smul' c z := by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply]
  invFun c := c • u
  left_inv z := by
    rw [← sub_eq_zero]
    apply hnondeg
    intro w
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        ← hfac z w, sub_self]
  right_inv c := by
    dsimp only
    rw [map_smul, LinearMap.smul_apply, hu, smul_eq_mul, mul_one]

theorem rankOneUnit_ne_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    (B : M →ₗ[ℚ] M →ₗ[ℚ] ℚ) (u : M) (hu : B u u = 1) : u ≠ 0 := by
  intro h0
  rw [h0, map_zero] at hu
  exact zero_ne_one hu

end AbstractRankOnePairing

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

private theorem of_component_eq_of_index_eq (i j : ℤ) (h : j = i)
    (x : NumericalCodimGroup s d i) :
    DirectSum.of (NumericalCodimGroup s d) i x =
      DirectSum.of (NumericalCodimGroup s d) j
        (DirectSum.component ℚ ℤ (NumericalCodimGroup s d) j
          (DirectSum.of (NumericalCodimGroup s d) i x)) := by
  subst h
  rw [numericalCodim_component_of]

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
    simp only [lefschetzPow, LinearMap.comp_apply, LinearMap.mulLeft_apply, DirectSum.lof_eq_of,
      pow_zero, one_mul]
    exact of_component_eq_of_index_eq s d i (i + ((0 : ℕ) : ℤ)) (by omega) x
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
    rw [hstep, numericalCodim_component_of]

theorem lefschetzPow_zero_id (L : NumericalCodimGroup s d 1) :
    lefschetzPow s d L 0 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  have h := of_lefschetzPow s d L 0 0 x
  rw [pow_zero, one_mul] at h
  have hc := congrArg (DirectSum.component ℚ ℤ (NumericalCodimGroup s d) 0) h
  rw [numericalCodim_component_of] at hc
  exact hc.symm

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
    rw [numericalCodim_component_of, map_zero] at hc
    exact hc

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
  unfold numericalLefschetzForm
  rw [LinearMap.compl₂_apply, hLz, map_zero]

end GeneralScheme

section ZeroDimRankOneNumerical
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable [SmoothOfRelativeDimension 0 s] [AlgebraicGeometry.IsNoetherian X]

/-- Unconditional verification of `SatisfiesStandardConjectureI_num` on any 0-dimensional
smooth proper scheme whose codimension-0 numerical degree pairing factors through a unit class. -/
theorem zeroDim_satisfiesStandardConjectureI_num_of_unit
    (u : NumericalCodimGroup s 0 ((0 : ℕ) : ℤ))
    (hu : numericalCodimPairing s 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl u u = 1)
    (hfac : ∀ z w : NumericalCodimGroup s 0 ((0 : ℕ) : ℤ),
      numericalCodimPairing s 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl z w =
        numericalCodimPairing s 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl z u *
          numericalCodimPairing s 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl u w)
    (L : NumericalCodimGroup s 0 1) :
    SatisfiesStandardConjectureI_num s 0 L := by
  let φ : NumericalCodimGroup s 0 ((0 : ℕ) : ℤ) ≃ₗ[ℚ] ℚ :=
    rankOneEquivRat (numericalCodimPairing s 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl)
      (numericalCodimPairing_nondegenerate s 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl).1 u hu hfac
  intro r hr
  obtain rfl : r = 0 := by omega
  refine ⟨?_, ?_⟩
  · change Function.Bijective (lefschetzPow s 0 L 0 0)
    rw [lefschetzPow_zero_id s 0 L]
    exact Function.bijective_id
  · intro z _ hne
    have hsub : 0 - 2 * 0 = 0 := rfl
    have hform : numericalLefschetzForm s 0 L 0 hr z z = (φ z) * (φ z) := by
      rw [numericalLefschetzForm_eq_ringDeg, hsub, pow_zero, one_mul,
          numericalRingDeg_of_mul s 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl z z,
          hfac z z,
          numericalCodimPairing_comm s 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl rfl u z]
      rfl
    rw [pow_zero, one_mul, hform]
    have hz0 : φ z ≠ 0 := by
      intro hev
      exact hne (φ.injective (by rw [hev, map_zero]))
    exact mul_self_pos.mpr hz0

end ZeroDimRankOneNumerical

private theorem intBilinear_of_unit {V : Type*} [AddCommGroup V]
    (e : V ≃+ ℤ) (l : V →+ V →+ ℤ) (u : V)
    (hu : e u = 1) (hlu : l u u = 1) (a b : V) :
    l a b = e a * e b := by
  have ha : a = (e a) • u := e.injective (by simp [hu])
  have hb : b = (e b) • u := e.injective (by simp [hu])
  conv_lhs => rw [ha, hb]
  simp [hlu, mul_comm]

section FieldPointWitness
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type u) [Field K]
local notation "P" => Spec (CommRingCat.of K)
local notation "u₀" => (𝟙 (P))
local instance fieldPointPairNoetherian : AlgebraicGeometry.IsNoetherian (pullback (u₀) (u₀)) :=
  noetherianOverField (pullback.fst (u₀) (u₀) ≫ (u₀))

theorem point_chowDegree (a : ChowGroup (.ofField (u₀)) 0) :
    chowDegree (u₀) a = chowPointEquivInt K a := by
  have h1 := DFunLike.congr_fun (chowDegree_eq_structural (u₀)) a
  have h2 := DFunLike.congr_fun (properChowPush_id (u₀) 0) a
  rw [h1, AddMonoidHom.comp_apply]
  exact congrArg (chowPointEquivInt K) h2

theorem pointFund_intersectionDegree :
    intersectionDegree (u₀) 0 0 0 rfl (pointFund K) (pointFund K) = 1 :=
  (((intersectionDegree_common (u₀) 0 0 0 ((0 : ℤ) + 0) rfl rfl rfl
      (pointFund K) (pointFund K)).trans
    (congrArg (chowDegree (u₀)) (intersectionAt_default (u₀) 0 0 0 (pointFund K) (pointFund K)))).trans
    (congrArg (chowDegree (u₀)) (pointFund_intersection K))).trans
    ((point_chowDegree K (pointFund K)).trans (pointFund_value K))

theorem point_intersectionDegree (a b : ChowGroup (.ofField (u₀)) 0) :
    intersectionDegree (u₀) 0 0 0 rfl a b = chowPointEquivInt K a * chowPointEquivInt K b :=
  intBilinear_of_unit (chowPointEquivInt K) (intersectionDegree (u₀) 0 0 0 rfl)
    (pointFund K) (pointFund_value K) (pointFund_intersectionDegree K) a b

theorem point_rationalIntersectionDegree_factor
    (x y : RationalChowGroup (.ofField (u₀)) 0) :
    rationalIntersectionDegree (u₀) 0 0 0 rfl x y =
      rationalIntersectionDegree (u₀) 0 0 0 rfl x ((1 : ℚ) ⊗ₜ[ℤ] pointFund K) *
        rationalIntersectionDegree (u₀) 0 0 0 rfl ((1 : ℚ) ⊗ₜ[ℤ] pointFund K) y :=
  ratDegree_rankOne_factor (rationalIntersectionDegree (u₀) 0 0 0 rfl)
    (chowPointEquivInt K).toAddMonoidHom (pointFund K) (pointFund_value K)
    (fun a b ↦
      (rationalIntersectionDegree_tmul (u₀) 0 0 0 rfl 1 1 a b).trans
        (by
          rw [one_mul, one_mul, point_intersectionDegree K a b]
          exact Int.cast_mul _ _))
    x y

/-- Explicit non-triviality witness on the genuine scheme `Spec K`: `[Spec K]_ℚ` has
unit rational self-intersection degree `1 ≠ 0` over any field `K`. -/
theorem point_rationalIntersectionDegree_unit :
    rationalIntersectionDegree (u₀) 0 0 0 rfl
      ((1 : ℚ) ⊗ₜ[ℤ] pointFund K) ((1 : ℚ) ⊗ₜ[ℤ] pointFund K) = 1 :=
  (rationalIntersectionDegree_tmul (u₀) 0 0 0 rfl 1 1 (pointFund K) (pointFund K)).trans
    (by
      rw [pointFund_intersectionDegree K]
      norm_num)

end FieldPointWitness

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
