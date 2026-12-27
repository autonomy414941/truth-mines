/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FourfoldBiprojectivePositivity
public import TruthMines.Core.Geometry.EtaleMotives.AdicCohomologyFunctor
public import TruthMines.Core.Geometry.EtaleMotives.FiniteFlatChowTrace

/-! # Cohomological Standard Conjectures `B`, `D`, and finite-cover trace transfer on genuine schemes

Bridges the Fulton diagonal rational and numerical Chow packages
(`RationalChowRing`, `NumericalChowRing`, `NumericalStandardConjectures`,
`FourfoldBiprojectivePositivity`) with genuine pro-étale adic sheaf cohomology
(`CoeffCohomology R X`, `RationalEllAdicCohomology`, `cohomPullback`) and
finite-flat Chow traces (`finiteFlat_chow_trace`) on actual Mathlib `Scheme`s
over an arbitrary field `k` of any characteristic `p ≥ 0`:
1. Proves multiplicativity of the canonical quotient `mkNumericalCodim` from
   `RationalCodimGroup` to `NumericalCodimGroup` and constructs the compatible
   iterated Lefschetz operator `rationalLefschetzPow` on `CH^*(X)_ℚ`;
2. Rationalizes `finiteFlat_chow_trace` to `RationalChowGroup`, proving
   `ℚ`-linear left-invertibility and injectivity of finite flat pullback of
   positive rank `m > 0` across all characteristics (including inseparable
   finite flat covers), together with projection-formula descent of numerical
   equivalence;
3. Formulates cohomological Hard Lefschetz on `CoeffCohomology R X i` (covering
   both `R = ℚ_[l]`, i.e. `RationalEllAdicCohomology X l i`, and integral
   `R = ℤ_[l]` when the cover degree is prime to `l`) and proves the
   **Finite-Cover Cohomological Lefschetz Transfer Theorem** along any `Scheme`
   morphism `g : W ⟶ W₁` via `cohomPullback R g`;
4. Formulates Grothendieck's Standard Conjecture `D^r(X)` on genuine `Scheme`s
   for adic cycle-class maps, proves the non-proxy Lieberman–Kleiman reduction
   of `D^r(X)` to `D^{d - r + 1}(X)` plus primitive cohomological anisotropy,
   and proves unconditional `num ≡ 0 ⟹ rat ≡ 0 ⟹ hom ≡ 0` on
   `Sym²(span{H̃₁, H̃₂}) ⊆ CH^2(X)_ℚ` for every 4-dimensional smooth proper
   biprojective `Scheme` with `β² ≠ 2 α γ`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u

section AbstractCohomologyHelpers

private theorem prop_irrel_congr {α : Sort*} {P : Prop} (F : P → α) (p₁ p₂ : P) :
    F p₁ = F p₂ := rfl

theorem linear_transfer_left_inv {R : Type*} [CommRing R]
    {M₁ N₁ M N : Type*}
    [AddCommGroup M₁] [AddCommGroup N₁] [AddCommGroup M] [AddCommGroup N]
    [Module R M₁] [Module R N₁] [Module R M] [Module R N]
    (pull_low : M₁ →ₗ[R] M) (L₁ : M₁ →ₗ[R] N₁) (Φ₁ : N₁ →ₗ[R] M₁)
    (hL₁ : Φ₁.comp L₁ = LinearMap.id)
    (L_W : M →ₗ[R] N) (c : Rˣ)
    (sec_low : M →ₗ[R] M₁) (sec_high : N →ₗ[R] N₁)
    (hlow : pull_low.comp sec_low = LinearMap.id)
    (hsec : sec_high.comp L_W = (↑c⁻¹ : R) • (L₁.comp sec_low)) :
    ((c : R) • (pull_low.comp (Φ₁.comp sec_high))).comp L_W = LinearMap.id := by
  apply LinearMap.ext
  intro x
  have hs := DFunLike.congr_fun hsec x
  have hi1 := DFunLike.congr_fun hL₁ (sec_low x)
  have hl := DFunLike.congr_fun hlow x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hs hi1 hl ⊢
  rw [hs, map_smul, map_smul, hi1, hl, smul_smul, Units.mul_inv, one_smul]

theorem linear_transfer_right_inv {R : Type*} [CommRing R]
    {M₁ N₁ M N : Type*}
    [AddCommGroup M₁] [AddCommGroup N₁] [AddCommGroup M] [AddCommGroup N]
    [Module R M₁] [Module R N₁] [Module R M] [Module R N]
    (pull_low : M₁ →ₗ[R] M) (pull_high : N₁ →ₗ[R] N)
    (L₁ : M₁ →ₗ[R] N₁) (Φ₁ : N₁ →ₗ[R] M₁)
    (hR₁ : L₁.comp Φ₁ = LinearMap.id)
    (L_W : M →ₗ[R] N) (c : Rˣ)
    (sec_high : N →ₗ[R] N₁)
    (hhigh : pull_high.comp sec_high = LinearMap.id)
    (hpull : L_W.comp pull_low = (↑c⁻¹ : R) • (pull_high.comp L₁)) :
    L_W.comp ((c : R) • (pull_low.comp (Φ₁.comp sec_high))) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  have hp := DFunLike.congr_fun hpull (Φ₁ (sec_high y))
  have hi2 := DFunLike.congr_fun hR₁ (sec_high y)
  have hh := DFunLike.congr_fun hhigh y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hp hi2 hh ⊢
  rw [map_smul, hp, hi2, hh, smul_smul, Units.mul_inv, one_smul]

private theorem pairing_zero_of_hom_zero {A B H₁ H₂ R : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup H₁] [AddCommGroup H₂]
    [Field R] [CharZero R]
    (cl₁ : A →+ H₁) (cl₂ : B →+ H₂) (P : H₁ →+ H₂ →+ R)
    (deg : A → B → ℚ)
    (hcompat : ∀ a b, P (cl₁ a) (cl₂ b) = (deg a b : R))
    (a : A) (ha : cl₁ a = 0) (b : B) :
    deg a b = 0 := by
  have hc := hcompat a b
  rw [ha, map_zero, AddMonoidHom.zero_apply] at hc
  exact Rat.cast_eq_zero.mp hc.symm

end AbstractCohomologyHelpers

section RationalToNumericalRingBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]

/-- Multiplicativity of the canonical projection `CH^*(X)_ℚ → N^*(X)_ℚ` with
respect to the genuine Fulton diagonal Gysin products `rationalCodimMul` and
`numericalCodimMul`. -/
theorem mkNumericalCodim_mul (i j l : ℤ) (hl : l = i + j)
    (h : ((d : ℤ) - i) + ((d : ℤ) - j) = ((d : ℤ) - l) + d)
    (x : RationalCodimGroup s d i) (y : RationalCodimGroup s d j) :
    mkNumericalCodim s d l (rationalCodimMul s d i j l hl h x y) =
      numericalCodimMul s d i j l hl
        (mkNumericalCodim s d i x) (mkNumericalCodim s d j y) :=
  prop_irrel_congr
    (fun h' ↦ (Submodule.Quotient.mk
      (rationalIntersectionHom s d ((d : ℤ) - i) ((d : ℤ) - j) ((d : ℤ) - l) h' x y) :
      NumericalCodimGroup s d l))
    h _

/-- Index transport along an equality of codimensions on `RationalCodimGroup`. -/
def rationalCodimTransport (i j : ℤ) (h : j = i) :
    RationalCodimGroup s d i →ₗ[ℚ] RationalCodimGroup s d j :=
  by subst h; exact LinearMap.id

private theorem mkNumericalCodim_transport (i j : ℤ) (h : j = i)
    (x : RationalCodimGroup s d i) :
    DirectSum.of (NumericalCodimGroup s d) j
        (mkNumericalCodim s d j (rationalCodimTransport s d i j h x)) =
      DirectSum.of (NumericalCodimGroup s d) i (mkNumericalCodim s d i x) := by
  subst h
  rfl

/-- Iterated Fulton diagonal intersection with `L̃^m` (`L̃ ∈ CH^1(X)_ℚ`) on the
genuine rational Chow groups `RationalCodimGroup s d`. -/
def rationalLefschetzPow (L_rat : RationalCodimGroup s d 1) :
    (m : ℕ) → (i : ℤ) → RationalCodimGroup s d i →ₗ[ℚ] RationalCodimGroup s d (i + m)
  | 0, i => rationalCodimTransport s d i (i + ((0 : ℕ) : ℤ)) (add_zero i)
  | m + 1, i =>
      (rationalIntersectionHom s d ((d : ℤ) - 1) ((d : ℤ) - (i + m))
        ((d : ℤ) - (i + ((m + 1 : ℕ) : ℤ))) (by omega) L_rat).comp
        (rationalLefschetzPow L_rat m i)

/-- `mkNumericalCodim` intertwines `rationalLefschetzPow` on `CH^*(X)_ℚ` with
`lefschetzPow` on `N^*(X)_ℚ`. -/
theorem mkNumericalCodim_rationalLefschetzPow (L_rat : RationalCodimGroup s d 1)
    (m : ℕ) (i : ℤ) (x : RationalCodimGroup s d i) :
    mkNumericalCodim s d (i + m) (rationalLefschetzPow s d L_rat m i x) =
      lefschetzPow s d (mkNumericalCodim s d 1 L_rat) m i (mkNumericalCodim s d i x) := by
  induction m with
  | zero =>
    unfold rationalLefschetzPow
    have hof := of_lefschetzPow s d (mkNumericalCodim s d 1 L_rat) 0 i (mkNumericalCodim s d i x)
    rw [pow_zero, one_mul] at hof
    have hcast := (mkNumericalCodim_transport s d i (i + ((0 : ℕ) : ℤ)) (add_zero i) x).trans hof
    have hc := congrArg (DirectSum.component ℚ ℤ (NumericalCodimGroup s d) (i + ((0 : ℕ) : ℤ))) hcast
    rw [numericalCodim_component_of, numericalCodim_component_of] at hc
    exact hc
  | succ m ih =>
    change mkNumericalCodim s d (i + ((m + 1 : ℕ) : ℤ))
      (rationalCodimMul s d 1 (i + m) (i + ((m + 1 : ℕ) : ℤ)) (by omega) _ L_rat
        (rationalLefschetzPow s d L_rat m i x)) =
      lefschetzPow s d (mkNumericalCodim s d 1 L_rat) (m + 1) i (mkNumericalCodim s d i x)
    rw [mkNumericalCodim_mul, ih]
    let L := mkNumericalCodim s d 1 L_rat
    let y := lefschetzPow s d L m i (mkNumericalCodim s d i x)
    have hof := of_lefschetzPow s d L (m + 1) i (mkNumericalCodim s d i x)
    rw [pow_succ', mul_assoc, of_lefschetzPow s d L m i, DirectSum.of_mul_of] at hof
    have hmul : DirectSum.of (NumericalCodimGroup s d) (i + ((m + 1 : ℕ) : ℤ))
        (numericalCodimMul s d 1 (i + m) (i + ((m + 1 : ℕ) : ℤ)) (by omega) L y) =
        DirectSum.of (NumericalCodimGroup s d) (i + ((m + 1 : ℕ) : ℤ))
          (lefschetzPow s d L (m + 1) i (mkNumericalCodim s d i x)) :=
      (of_numericalCodimMul_eq s d 1 (i + m) (i + ((m + 1 : ℕ) : ℤ)) (by omega) L y).symm.trans hof
    have hc := congrArg (DirectSum.component ℚ ℤ (NumericalCodimGroup s d) (i + ((m + 1 : ℕ) : ℤ))) hmul
    rw [numericalCodim_component_of, numericalCodim_component_of] at hc
    exact hc

theorem mkNumericalCodim_rationalLefschetzPow_eq_zero_of_zero
    (L_rat : RationalCodimGroup s d 1) (m : ℕ) (i : ℤ)
    (x : RationalCodimGroup s d i) (hx : mkNumericalCodim s d i x = 0) :
    mkNumericalCodim s d (i + m) (rationalLefschetzPow s d L_rat m i x) = 0 := by
  rw [mkNumericalCodim_rationalLefschetzPow, hx, map_zero]

end RationalToNumericalRingBridge

section FiniteFlatRationalSplitting

private theorem ratMap_comp_addMonoidHom {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) :
    (ratMap g).comp (ratMap f) = ratMap (g.comp f) := by
  apply ratMap_ext_one
  intro a
  simp [ratMap]

private theorem ratMap_nsmul_id {A : Type*} [AddCommGroup A] (m : ℕ) :
    ratMap (m • AddMonoidHom.id A) = (m : ℚ) • (LinearMap.id : ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] A) := by
  apply ratMap_ext_one
  intro a
  simp [ratMap, TensorProduct.smul_tmul']

/-- Rationalized finite-flat Chow pullback `CH_p(Y)_ℚ →ₗ[ℚ] CH_p(X)_ℚ` for any
finite flat `Scheme` morphism `f : X ⟶ Y` over `Spec k`. -/
def rationalFiniteFlatPull {k : Type u} [Field k] {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (p : ℤ) :
    RationalChowGroup (.ofField s) p →ₗ[ℚ] RationalChowGroup (.ofField (f ≫ s)) p :=
  have : LocallyOfFiniteType (f ≫ s) := inferInstance
  ratMap (fieldFlatChowPull f s (f ≫ s) rfl (quasiFinite_pureDimension_zero f) p p (by simp))

/-- Normalized `ℚ`-linear trace `(1 / m) • f_* : CH_p(X)_ℚ →ₗ[ℚ] CH_p(Y)_ℚ`. -/
def rationalFiniteFlatNormalizedTrace {k : Type u} [Field k] {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (m : ℕ) (p : ℤ) :
    RationalChowGroup (.ofField (f ≫ s)) p →ₗ[ℚ] RationalChowGroup (.ofField s) p :=
  have : LocallyOfFiniteType (f ≫ s) := inferInstance
  ((m : ℚ)⁻¹) • ratMap (properChowPush f s p)

/-- Across all characteristics `p ≥ 0` (including non-étale / inseparable finite
flat covers), normalized proper pushforward splits finite flat Chow pullback on
`RationalChowGroup` whenever `f` has constant positive rank `m ≠ 0`. -/
theorem rationalFiniteFlatTrace_comp_pull {k : Type u} [Field k] {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (m : ℕ) (hm : m ≠ 0) (hd : ∀ y, f.finrank y = m) (p : ℤ) :
    (rationalFiniteFlatNormalizedTrace f s m p).comp (rationalFiniteFlatPull f s p) =
      LinearMap.id := by
  unfold rationalFiniteFlatNormalizedTrace rationalFiniteFlatPull
  rw [LinearMap.smul_comp, ratMap_comp_addMonoidHom,
      finiteFlat_chow_trace f s m hd p, ratMap_nsmul_id, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul]

theorem rationalFiniteFlatPull_injective {k : Type u} [Field k] {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (m : ℕ) (hm : m ≠ 0) (hd : ∀ y, f.finrank y = m) (p : ℤ) :
    Function.Injective (rationalFiniteFlatPull f s p) := by
  intro x₁ x₂ h
  have h1 := DFunLike.congr_fun (rationalFiniteFlatTrace_comp_pull f s m hm hd p) x₁
  have h2 := DFunLike.congr_fun (rationalFiniteFlatTrace_comp_pull f s m hm hd p) x₂
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, h]

/-- Numerical equivalence descent under a degree-scaling cover pullback: if
pullbacks `(pull_p, pull_q)` between `d`-dimensional smooth proper schemes scale
the complementary degree pairing by a nonzero rational factor `c ≠ 0`, then
`pull_p` reflects numerical equivalence (`pull_p z ≡_num 0 ⟹ z ≡_num 0`). -/
theorem numericalZero_descent_of_degreeScaling {k : Type u} [Field k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsProper sX] [IsProper sY] (d : ℕ)
    [SmoothOfRelativeDimension d sX] [SmoothOfRelativeDimension d sY]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (p : ℤ) (hpq : p + ((d : ℤ) - p) = d)
    (pull_p : RationalChowGroup (.ofField sY) p →ₗ[ℚ] RationalChowGroup (.ofField sX) p)
    (pull_q : RationalChowGroup (.ofField sY) ((d : ℤ) - p) →ₗ[ℚ]
      RationalChowGroup (.ofField sX) ((d : ℤ) - p))
    (c : ℚ) (hc : c ≠ 0)
    (hscale : ∀ (z : RationalChowGroup (.ofField sY) p)
        (w : RationalChowGroup (.ofField sY) ((d : ℤ) - p)),
      rationalIntersectionDegree sX d p ((d : ℤ) - p) hpq (pull_p z) (pull_q w) =
        c * rationalIntersectionDegree sY d p ((d : ℤ) - p) hpq z w)
    (z : RationalChowGroup (.ofField sY) p)
    (hpull0 : (Submodule.Quotient.mk (pull_p z) : NumericalChowGroup sX d p) = 0) :
    (Submodule.Quotient.mk z : NumericalChowGroup sY d p) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at hpull0 ⊢
  apply LinearMap.ext
  intro w
  have hw := DFunLike.congr_fun hpull0 (pull_q w)
  rw [LinearMap.zero_apply] at hw ⊢
  have hsc := hscale z w
  have hw' : rationalIntersectionDegree sX d p ((d : ℤ) - p) hpq (pull_p z) (pull_q w) = 0 :=
    prop_irrel_congr
      (fun h ↦ rationalIntersectionDegree sX d p ((d : ℤ) - p) h (pull_p z) (pull_q w))
      _ hpq ▸ hw
  rw [hw'] at hsc
  have hz0 : rationalIntersectionDegree sY d p ((d : ℤ) - p) hpq z w = 0 :=
    (mul_eq_zero.mp hsc.symm).resolve_left hc
  exact prop_irrel_congr
    (fun h ↦ rationalIntersectionDegree sY d p ((d : ℤ) - p) h z w)
    hpq _ ▸ hz0

end FiniteFlatRationalSplitting

section AdicCohomologicalLefschetz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Cohomological Hard Lefschetz property at degree `i ≤ d` on the genuine pro-étale
topological coefficient cohomology `CoeffCohomology R X i` (in particular
`RationalEllAdicCohomology X l i` when `R = ℚ_[l]`). -/
def SatisfiesAdicHardLefschetzAt (X : Scheme.{u}) (d i : ℕ) (_hi : i ≤ d)
    (L_op : CoeffCohomology R X i →ₗ[R] CoeffCohomology R X (2 * d - i)) : Prop :=
  Function.Bijective L_op

/-- Explicit `R`-linear two-sided inverse operator witness (`Λ^{d - i}` / `Φ_i`)
on `CoeffCohomology R X`. -/
structure AdicLefschetzInverseWitness (X : Scheme.{u}) (d i : ℕ)
    (L_op : CoeffCohomology R X i →ₗ[R] CoeffCohomology R X (2 * d - i)) where
  inv : CoeffCohomology R X (2 * d - i) →ₗ[R] CoeffCohomology R X i
  left_inv : inv.comp L_op = LinearMap.id
  right_inv : L_op.comp inv = LinearMap.id

theorem adicHardLefschetz_of_inverseWitness {X : Scheme.{u}} {d i : ℕ} (hi : i ≤ d)
    {L_op : CoeffCohomology R X i →ₗ[R] CoeffCohomology R X (2 * d - i)}
    (W : AdicLefschetzInverseWitness R X d i L_op) :
    SatisfiesAdicHardLefschetzAt R X d i hi L_op :=
  ⟨Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun W.left_inv x),
   Function.RightInverse.surjective (fun y ↦ DFunLike.congr_fun W.right_inv y)⟩

/-- **Finite-Cover Cohomological Lefschetz Transfer on Genuine `Scheme`s**:
Given a morphism `g : W ⟶ W₁` of `Scheme`s (modeling finite branched covers such
as `W_4^{(d_1, d_2)} ⟶ W_4^{(1, d_2)}` with `g^* A₁ = c • L_W`), if
`L_W ∘ g^* = c⁻¹ • (g^* ∘ L₁)` (`c ∈ Rˣ`, e.g. any `c ≠ 0` in `R = ℚ_[l]`, or
any `c` coprime to `l` in `R = ℤ_[l]`) and `g^*` admits compatible sections
`(sec_low, sec_high)` (`g^* ∘ sec = id`, `sec_high ∘ L_W = c⁻¹ • (L₁ ∘ sec_low)`),
then `c • (g^* ∘ Φ₁ ∘ sec_high)` is a genuine two-sided `R`-linear inverse to `L_W`
on `CoeffCohomology R W`. -/
def transferAdicLefschetzInverse {W W₁ : Scheme.{u}} (g : W ⟶ W₁) (d i : ℕ)
    (L₁ : CoeffCohomology R W₁ i →ₗ[R] CoeffCohomology R W₁ (2 * d - i))
    (L_W : CoeffCohomology R W i →ₗ[R] CoeffCohomology R W (2 * d - i))
    (W₁_inv : AdicLefschetzInverseWitness R W₁ d i L₁)
    (c : Rˣ)
    (sec_low : CoeffCohomology R W i →ₗ[R] CoeffCohomology R W₁ i)
    (sec_high : CoeffCohomology R W (2 * d - i) →ₗ[R] CoeffCohomology R W₁ (2 * d - i))
    (hlow : (cohomPullback R g i).comp sec_low = LinearMap.id)
    (hhigh : (cohomPullback R g (2 * d - i)).comp sec_high = LinearMap.id)
    (hintertwine_sec : sec_high.comp L_W = (↑c⁻¹ : R) • (L₁.comp sec_low))
    (hintertwine_pull : L_W.comp (cohomPullback R g i) =
      (↑c⁻¹ : R) • ((cohomPullback R g (2 * d - i)).comp L₁)) :
    AdicLefschetzInverseWitness R W d i L_W where
  inv := (c : R) • ((cohomPullback R g i).comp (W₁_inv.inv.comp sec_high))
  left_inv := linear_transfer_left_inv (cohomPullback R g i) L₁ W₁_inv.inv
    W₁_inv.left_inv L_W c sec_low sec_high hlow hintertwine_sec
  right_inv := linear_transfer_right_inv (cohomPullback R g i)
    (cohomPullback R g (2 * d - i)) L₁ W₁_inv.inv W₁_inv.right_inv
    L_W c sec_high hhigh hintertwine_pull

theorem adicHardLefschetz_of_finiteCoverTransfer {W W₁ : Scheme.{u}} (g : W ⟶ W₁)
    {d i : ℕ} (hi : i ≤ d)
    (L₁ : CoeffCohomology R W₁ i →ₗ[R] CoeffCohomology R W₁ (2 * d - i))
    (L_W : CoeffCohomology R W i →ₗ[R] CoeffCohomology R W (2 * d - i))
    (W₁_inv : AdicLefschetzInverseWitness R W₁ d i L₁)
    (c : Rˣ)
    (sec_low : CoeffCohomology R W i →ₗ[R] CoeffCohomology R W₁ i)
    (sec_high : CoeffCohomology R W (2 * d - i) →ₗ[R] CoeffCohomology R W₁ (2 * d - i))
    (hlow : (cohomPullback R g i).comp sec_low = LinearMap.id)
    (hhigh : (cohomPullback R g (2 * d - i)).comp sec_high = LinearMap.id)
    (hintertwine_sec : sec_high.comp L_W = (↑c⁻¹ : R) • (L₁.comp sec_low))
    (hintertwine_pull : L_W.comp (cohomPullback R g i) =
      (↑c⁻¹ : R) • ((cohomPullback R g (2 * d - i)).comp L₁)) :
    SatisfiesAdicHardLefschetzAt R W d i hi L_W :=
  adicHardLefschetz_of_inverseWitness R hi
    (transferAdicLefschetzInverse R g d i L₁ L_W W₁_inv c sec_low sec_high
      hlow hhigh hintertwine_sec hintertwine_pull)

end AdicCohomologicalLefschetz

section StandardConjectureDAndFourfoldBridge
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]

/-- Grothendieck's Standard Conjecture `D^r(X)` at codimension `r` on an actual
smooth proper `Scheme` `s : X ⟶ Spec k` with respect to a pro-étale adic
cycle-class homomorphism `cl : CH^r(X)_ℚ →+ CoeffCohomology R X (2 * r)` (in
particular `RationalEllAdicCohomology X l (2 * r)` at `R = ℚ_[l]`): homological
equivalence coincides with Fulton diagonal numerical equivalence. -/
def SatisfiesStandardConjectureDAt (d : ℕ) [SmoothOfRelativeDimension d s]
    [AlgebraicGeometry.IsNoetherian X] (r : ℕ)
    (cl : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r)) : Prop :=
  ∀ z : RationalCodimGroup s d r, cl z = 0 ↔ mkNumericalCodim s d r z = 0

/-- Unconditional half of `D^r(X)` (`hom ≡ 0 ⟹ num ≡ 0`): whenever `R` has
characteristic zero (such as `R = ℚ_[l]`) and the complementary intersection
degree pairing factors through `cl` and a cohomological Poincaré pairing into `R`,
every homologically trivial cycle is numerically trivial. -/
theorem hom_zero_imp_num_zero_of_poincareCompat {R' : Type} [Field R'] [CharZero R']
    [TopologicalSpace R'] [IsTopologicalRing R']
    (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X] (r : ℕ)
    (cl : RationalCodimGroup s d r →+ CoeffCohomology R' X (2 * r))
    (cl_comp : RationalChowGroup (.ofField s) ((d : ℤ) - ((d : ℤ) - r)) →+
      CoeffCohomology R' X (2 * (d - r)))
    (P_coh : CoeffCohomology R' X (2 * r) →+ CoeffCohomology R' X (2 * (d - r)) →+ R')
    (hcompat : ∀ (z : RationalCodimGroup s d r)
        (w : RationalChowGroup (.ofField s) ((d : ℤ) - ((d : ℤ) - r))),
      P_coh (cl z) (cl_comp w) =
        (rationalIntersectionDegree s d ((d : ℤ) - r) ((d : ℤ) - ((d : ℤ) - r))
          (by omega) z w : R'))
    (z : RationalCodimGroup s d r) (hcl : cl z = 0) :
    mkNumericalCodim s d r z = 0 := by
  change Submodule.Quotient.mk z = (0 : NumericalChowGroup s d ((d : ℤ) - r))
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  apply LinearMap.ext
  intro w
  have h0 : rationalIntersectionDegree s d ((d : ℤ) - r) ((d : ℤ) - ((d : ℤ) - r))
      (by omega) z w = 0 :=
    pairing_zero_of_hom_zero cl cl_comp P_coh
      (fun a b ↦ rationalIntersectionDegree s d ((d : ℤ) - r) ((d : ℤ) - ((d : ℤ) - r))
        (by omega) a b)
      hcompat z hcl w
  exact prop_irrel_congr
    (fun h ↦ rationalIntersectionDegree s d ((d : ℤ) - r) ((d : ℤ) - ((d : ℤ) - r)) h z w)
    _ _ ▸ h0

/-- **Non-Proxy Lieberman–Kleiman Reduction of `D^r(X)` on Genuine `Scheme`s**:
For `2r ≤ d` (in particular `r = 2` for any dimension `d ≥ 4`, where
`r + (d - 2r + 1) = d - 1` is the 1-cycle codimension), if `num ≡ 0 ⟹ hom ≡ 0`
holds in codimension `r + (d - 2r + 1)`, `cl` intertwines `L̃^{d - 2r + 1}` with
a cohomological Lefschetz operator `L_coh`, and primitive algebraic classes in
`ker(L_coh)` are anisotropic for `numericalLefschetzForm`, then `D^r(X)` holds. -/
theorem standardConjectureD_of_highCodimD_and_primitiveAnisotropy
    (d : ℕ) [SmoothOfRelativeDimension d s] [AlgebraicGeometry.IsNoetherian X]
    (r : ℕ) (hr : 2 * r ≤ d)
    (L_rat : RationalCodimGroup s d 1)
    (cl_r : RationalCodimGroup s d r →+ CoeffCohomology R X (2 * r))
    (cl_high : RationalCodimGroup s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ)) →+
      CoeffCohomology R X (2 * (d - r + 1)))
    (L_coh : CoeffCohomology R X (2 * r) →+ CoeffCohomology R X (2 * (d - r + 1)))
    (hhom_le_num : ∀ z : RationalCodimGroup s d r, cl_r z = 0 → mkNumericalCodim s d r z = 0)
    (hintertwine : ∀ z : RationalCodimGroup s d r,
      cl_high (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z) = L_coh (cl_r z))
    (hD_high : ∀ w : RationalCodimGroup s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ)),
      mkNumericalCodim s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ)) w = 0 → cl_high w = 0)
    (haniso : ∀ z : RationalCodimGroup s d r,
      L_coh (cl_r z) = 0 →
        numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
          (mkNumericalCodim s d r z) (mkNumericalCodim s d r z) = 0 →
        cl_r z = 0) :
    SatisfiesStandardConjectureDAt R s d r cl_r := by
  intro z
  refine ⟨hhom_le_num z, fun hnum ↦ ?_⟩
  have hhigh_num : mkNumericalCodim s d ((r : ℤ) + ((d - 2 * r + 1 : ℕ) : ℤ))
      (rationalLefschetzPow s d L_rat (d - 2 * r + 1) r z) = 0 :=
    mkNumericalCodim_rationalLefschetzPow_eq_zero_of_zero s d L_rat (d - 2 * r + 1) r z hnum
  have hprim : L_coh (cl_r z) = 0 :=
    (hintertwine z).symm.trans (hD_high _ hhigh_num)
  have hform : numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr
      (mkNumericalCodim s d r z) (mkNumericalCodim s d r z) = 0 :=
    (congrArg
      (fun v ↦ numericalLefschetzForm s d (mkNumericalCodim s d 1 L_rat) r hr v
        (mkNumericalCodim s d r z))
      hnum).trans (by rw [map_zero, LinearMap.zero_apply])
  exact haniso z hprim hform

/-- **Unconditional Non-Proxy `Sym² NS` Theorem for `CH^2(X)_ℚ` and `D^2(X)` on
4-Dimensional Biprojective `Scheme`s (`β² ≠ 2 α γ`)**:
For any divisor lifts `H̃₁, H̃₂ ∈ CH^1(X)_ℚ` of `D.h₁, D.h₂` on a 4-dimensional
smooth proper `Scheme` `s : X ⟶ Spec k` with `D.β ^ 2 ≠ 2 * D.α * D.γ`, every
divisor-product surface cycle `z = a₁ H̃₁² + a₂ H̃₁ H̃₂ + a₃ H̃₂² ∈ CH^2(X)_ℚ` that
is numerically trivial vanishes **already in `CH^2(X)_ℚ`** (hence in
`CoeffCohomology R X 4` — including `RationalEllAdicCohomology X l 4` — under any
adic cycle-class map `cl`). -/
theorem BiprojectiveFourfoldData.sym2_chow_zero_of_numerical_zero
    [SmoothOfRelativeDimension 4 s] [AlgebraicGeometry.IsNoetherian X]
    (D : BiprojectiveFourfoldData s)
    (hdisc : D.β ^ 2 ≠ 2 * D.α * D.γ)
    (H₁_rat H₂_rat : RationalCodimGroup s 4 1)
    (hH₁ : mkNumericalCodim s 4 1 H₁_rat = D.h₁)
    (hH₂ : mkNumericalCodim s 4 1 H₂_rat = D.h₂)
    (a₁ a₂ a₃ : ℚ)
    (hnum : mkNumericalCodim s 4 ((2 : ℕ) : ℤ)
      (a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
        a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
        a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat) = 0) :
    a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
      a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
      a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat = 0 := by
  rw [map_add, map_add, map_smul, map_smul, map_smul,
      mkNumericalCodim_mul, mkNumericalCodim_mul, mkNumericalCodim_mul,
      hH₁, hH₂] at hnum
  obtain ⟨rfl, rfl, rfl⟩ := D.sym2_divisors_independent_of_discriminant_ne hdisc a₁ a₂ a₃ hnum
  simp

theorem BiprojectiveFourfoldData.sym2_adicCycleClass_zero_of_numerical_zero
    [SmoothOfRelativeDimension 4 s] [AlgebraicGeometry.IsNoetherian X]
    (D : BiprojectiveFourfoldData s)
    (hdisc : D.β ^ 2 ≠ 2 * D.α * D.γ)
    (cl : RationalCodimGroup s 4 ((2 : ℕ) : ℤ) →+ CoeffCohomology R X 4)
    (H₁_rat H₂_rat : RationalCodimGroup s 4 1)
    (hH₁ : mkNumericalCodim s 4 1 H₁_rat = D.h₁)
    (hH₂ : mkNumericalCodim s 4 1 H₂_rat = D.h₂)
    (a₁ a₂ a₃ : ℚ)
    (hnum : mkNumericalCodim s 4 ((2 : ℕ) : ℤ)
      (a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
        a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
        a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat) = 0) :
    cl (a₁ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₁_rat +
      a₂ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₁_rat H₂_rat +
      a₃ • rationalCodimMul s 4 1 1 ((2 : ℕ) : ℤ) rfl rfl H₂_rat H₂_rat) = 0 := by
  have hz0 := BiprojectiveFourfoldData.sym2_chow_zero_of_numerical_zero s D hdisc
    H₁_rat H₂_rat hH₁ hH₂ a₁ a₂ a₃ hnum
  exact (congrArg cl hz0).trans (map_zero cl)

end StandardConjectureDAndFourfoldBridge

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
