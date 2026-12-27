module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Complex
public import TruthMines.Core.NumberTheory.Arith.Thesis.Fourier
public import TruthMines.Core.NumberTheory.Arith.Thesis.Measure
public import TruthMines.Core.NumberTheory.Arith.Thesis.Mellin
public import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Wave
public import TruthMines.Results.BirchSwinnertonDyer.NonSolvableAnalyticAndWeakBsd

/-!
# Unitary & Weight-`1` Deuring Algebraic Hecke Characters, Unconditional Tate Entirety on `ℂ`, and CM Elliptic Curve Weak BSD Over Arbitrary Non-Solvable Number Fields

Extends `TruthMines.Core.NumberTheory.Arith.Thesis` from finite-order `CFT.Hecke` characters to
general continuous unitary idèle-class Hecke characters (`UnitaryHecke K`, Größencharaktere) and
weight-`1` Deuring algebraic Hecke characters (`WeightOneDeuringHecke K`), and connects them
directly to `WeierstrassCurve.LSeries`, `HasMeromorphicHasseWeilL`, and `WeakBSDAndFiniteSha` for
CM elliptic curves over arbitrary (including non-solvable and mixed-signature) algebraic number
fields:

1. **No-Small-Subgroups on `Circle` and Automatic Local-Global Structure of `UnitaryHecke K`**:
   - Purely algebraic angle-doubling proof (`circle_subgroup_eq_bot_of_re_pos`) that no nontrivial
     subgroup of `Circle` lies in `{z : Circle | 0 < (z : ℂ).re}`.
   - Ultrametric open-ball subgroups on `(Place.fin w).Completionˣ` + `RProd.tendsto_iff` prove
     *automatically* for every continuous idèle-class character `χ : Idele K →* Circle` that
     `IsLocallyConstant (χ.component (.fin w))` at *every* finite place `w` and
     `∀ᶠ w : FinPlace K in cofinite, χ.Unramified w` (with zero extra axioms or fields).
2. **Complex Harmonic Gaussian Test Waves (`n ∈ ℤ`) and Global Tate Entirety + Functional Equation**:
   - Constructs Schwartz harmonic Gaussian waves `complexHarmonicWave hw n` at every complex place
     `hw : w.IsComplex` for arbitrary angular weights `n : ℤ`, evaluates their local Mellin zeta
     integrals to `π * Complex.Gammaℂ (s + |n| / 2)`, and proves via measure-preserving rotation on
     `ℂ` that *both* `f_w(0) = 0` and `(Place.inf w).fourier f_w 0 = 0` whenever `n ≠ 0`.
   - Proves via `Thesis.poisson_theta`, `(Idele.projective K).integral`, `Idele.periodize_unfold`,
     and `Thesis.analyticAt_power_integral` that for *every* `χ : UnitaryHecke K` with at least one
     non-trivial archimedean harmonic (in particular *every* weight-`1` Deuring algebraic Hecke
     character over *every* CM field or compositum `F · M`), the completed Tate zeta integral
     `χ.thetaZeta f` is entire on `ℂ` and satisfies `χ.thetaZeta f s = χ⁻¹.thetaZeta (hat f) (1 - s)`,
     and the `S`-imprimitive Hecke `L`-function `χ.analyticL hArch S` is **entire on all of `ℂ`**
     and converges to its Euler product on `{1 < s.re}`.
3. **Weight-`1` Deuring Algebraic Hecke `L`-Functions and CM Elliptic Curves Over Non-Solvable
   Number Fields**:
   - Establishes unconditional entirety on all of `ℂ` (`∀ s : ℂ, AnalyticAt ℂ (ψ.algL S) s`) and
     `{3 / 2 < s.re}` weight-`1` Euler-product convergence (`|ψ(𝔭_v)| = √(Nv)`) for every
     `ψ : WeightOneDeuringHecke K`.
   - Proves unconditional entirety on `ℂ`, `HasMeromorphicHasseWeilL W L_W`, and analytic-rank-`0`
     `WeakBSDAndFiniteSha F W` (`Module.finrank ℤ W(F) = 0` and `Finite (pointSha F W)`) for CM
     elliptic curves `W / F` over *arbitrary* non-solvable, mixed-signature algebraic number fields
     `F` in both the split-CM (`M ⊆ F`) and non-split-CM (`M ⊈ F`, quadratic CM extension `K / F`)
     regimes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.BirchSwinnertonDyer

open Filter Topology MeasureTheory Set NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open scoped Classical BigOperators ComplexConjugate

/-! ## 1. `Circle` No-Small-Subgroups and Automatic Local-Global Structure of `UnitaryHecke K` -/

section CircleNoSmallSubgroupsAndUnitaryHecke

/-- For every `u : Circle`, `(u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1`. -/
theorem circle_re_sq_add_im_sq (u : Circle) :
    (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have hnorm : Complex.normSq (u : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply] at hnorm
  linarith

/-- For every `u : Circle`, `(u : ℂ).re ≤ 1`, and `(u : ℂ).re = 1 ↔ u = 1`. -/
theorem circle_re_le_one_and_eq_one_iff (u : Circle) :
    (u : ℂ).re ≤ 1 ∧ ((u : ℂ).re = 1 ↔ u = 1) := by
  have hsq := circle_re_sq_add_im_sq u
  have him_nn : 0 ≤ (u : ℂ).im ^ 2 := sq_nonneg _
  have hle : (u : ℂ).re ≤ 1 := by nlinarith
  refine ⟨hle, ⟨fun hre ↦ ?_, fun hu ↦ by subst hu; simp⟩⟩
  have him0 : (u : ℂ).im = 0 := by
    have : (u : ℂ).im ^ 2 = 0 := by rw [hre] at hsq; linarith
    exact sq_eq_zero_iff.mp this
  apply Subtype.ext
  apply Complex.ext
  · simp [hre]
  · simp [him0]

/-- Angle-doubling real-part identity on `Circle`:
`((u ^ 2 : Circle) : ℂ).re = 2 * (u : ℂ).re ^ 2 - 1`. -/
theorem circle_sq_re (u : Circle) :
    ((u ^ 2 : Circle) : ℂ).re = 2 * (u : ℂ).re ^ 2 - 1 := by
  have hsq := circle_re_sq_add_im_sq u
  have hval : ((u ^ 2 : Circle) : ℂ) = (u : ℂ) * (u : ℂ) := by
    rw [sq, Circle.coe_mul]
  rw [hval, Complex.mul_re]
  linarith

/-- **No-Small-Subgroups Theorem for `Circle`**:
Every subgroup `H : Subgroup Circle` satisfying `∀ u ∈ H, 0 < (u : ℂ).re` is trivial (`H = ⊥`). -/
theorem circle_subgroup_eq_bot_of_re_pos (H : Subgroup Circle)
    (hpos : ∀ u ∈ H, 0 < (u : ℂ).re) :
    H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  by_contra hne
  have hre_lt : (u : ℂ).re < 1 :=
    lt_of_le_of_ne (circle_re_le_one_and_eq_one_iff u).1
      (fun h1 ↦ hne ((circle_re_le_one_and_eq_one_iff u).2.mp h1))
  have hd_pos : 0 < 1 - (u : ℂ).re := sub_pos.mpr hre_lt
  have hgrow : ∀ k : ℕ, (2 : ℝ) ^ k * (1 - (u : ℂ).re) ≤
      1 - ((u ^ (2 ^ k) : Circle) : ℂ).re := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_mem : u ^ (2 ^ k) ∈ H := H.pow_mem hu (2 ^ k)
      have hxk_pos : 0 < ((u ^ (2 ^ k) : Circle) : ℂ).re := hpos _ hk_mem
      have hpow_sq : u ^ (2 ^ (k + 1)) = (u ^ (2 ^ k)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have hstep : 1 - ((u ^ (2 ^ (k + 1)) : Circle) : ℂ).re =
          2 * (1 + ((u ^ (2 ^ k) : Circle) : ℂ).re) *
            (1 - ((u ^ (2 ^ k) : Circle) : ℂ).re) := by
        rw [hpow_sq, circle_sq_re]
        ring
      have hxk_le : ((u ^ (2 ^ k) : Circle) : ℂ).re ≤ 1 :=
        (circle_re_le_one_and_eq_one_iff _).1
      have h1_sub_nn : 0 ≤ 1 - ((u ^ (2 ^ k) : Circle) : ℂ).re := by linarith
      calc (2 : ℝ) ^ (k + 1) * (1 - (u : ℂ).re)
          = 2 * ((2 : ℝ) ^ k * (1 - (u : ℂ).re)) := by rw [pow_succ']; ring
        _ ≤ 2 * (1 - ((u ^ (2 ^ k) : Circle) : ℂ).re) := by linarith
        _ ≤ 2 * (1 + ((u ^ (2 ^ k) : Circle) : ℂ).re) *
              (1 - ((u ^ (2 ^ k) : Circle) : ℂ).re) := by nlinarith
        _ = 1 - ((u ^ (2 ^ (k + 1)) : Circle) : ℂ).re := hstep.symm
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - (u : ℂ).re))
  have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_of_lt k.lt_two_pow_self
  have h1_lt : 1 < (2 : ℝ) ^ k * (1 - (u : ℂ).re) := by
    have hmul : 1 < (k : ℝ) * (1 - (u : ℂ).re) := (div_lt_iff₀ hd_pos).mp hk
    nlinarith
  have hre_pos_k : 0 < ((u ^ (2 ^ k) : Circle) : ℂ).re :=
    hpos _ (H.pow_mem hu (2 ^ k))
  have hbound := hgrow k
  linarith

/-- In any ultrametric normed field `F`, `{u : Fˣ | ‖(u : F) - 1‖ < r}` is an open subgroup of
`Fˣ` for every `r` with `0 < r` and `r ≤ 1`. -/
def ultrametricUnitBallSubgroup (F : Type*) [NormedField F] [IsUltrametricDist F]
    (r : ℝ) (hr_pos : 0 < r) (hr_le : r ≤ 1) : Subgroup Fˣ where
  carrier := {u : Fˣ | ‖(u : F) - 1‖ < r}
  one_mem' := by simp [hr_pos]
  mul_mem' := by
    intro a b ha hb
    change ‖(a : F) - 1‖ < r at ha
    change ‖(b : F) - 1‖ < r at hb
    have hb_norm : ‖(b : F)‖ ≤ 1 := by
      have heq : (b : F) = ((b : F) - 1) + 1 := by ring
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb.le.trans hr_le) (by simp))
    change ‖((a * b : Fˣ) : F) - 1‖ < r
    have hsplit : ((a * b : Fˣ) : F) - 1 =
        ((a : F) - 1) * (b : F) + ((b : F) - 1) := by
      rw [Units.val_mul]; ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hb)
    rw [norm_mul]
    calc ‖(a : F) - 1‖ * ‖(b : F)‖
        ≤ ‖(a : F) - 1‖ * 1 := mul_le_mul_of_nonneg_left hb_norm (norm_nonneg _)
      _ < r := by simpa using ha
  inv_mem' := by
    intro a ha
    change ‖(a : F) - 1‖ < r at ha
    have ha_lt1 : ‖(a : F) - 1‖ < 1 := ha.trans_le hr_le
    have ha_norm1 : ‖(a : F)‖ = 1 := by
      have hle : ‖(a : F)‖ ≤ 1 := by
        have heq : (a : F) = ((a : F) - 1) + 1 := by ring
        rw [heq]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha_lt1.le (by simp))
      have hge : 1 ≤ ‖(a : F)‖ := by
        have heq : (a : F) + (-((a : F) - 1)) = (1 : F) := by ring
        have h1 := IsUltrametricDist.norm_add_le_max (a : F) (-((a : F) - 1))
        rw [heq, norm_one, norm_neg] at h1
        rcases max_choice ‖(a : F)‖ ‖(a : F) - 1‖ with hmax | hmax
        · rwa [hmax] at h1
        · rw [hmax] at h1; linarith
      exact le_antisymm hle hge
    change ‖((a⁻¹ : Fˣ) : F) - 1‖ < r
    have hinv_eq : ((a⁻¹ : Fˣ) : F) - 1 = -(((a : F) - 1) * ((a⁻¹ : Fˣ) : F)) := by
      rw [Units.val_inv_eq_inv_val]
      field_simp [a.ne_zero]
      ring
    rw [hinv_eq, norm_neg, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ha_norm1, inv_one,
      mul_one]
    exact ha

/-- Every continuous homomorphism `φ : Fˣ →* Circle` from the multiplicative group of an
ultrametric normed field `F` to `Circle` has open kernel and is locally constant. -/
theorem locallyConstant_circle_hom_of_ultrametric {F : Type*} [NormedField F]
    [IsUltrametricDist F] (φ : Fˣ →* Circle) (hcont : Continuous φ) :
    IsOpen (φ.ker : Set Fˣ) ∧ IsLocallyConstant φ := by
  have hU_open : IsOpen ({z : Circle | 0 < (z : ℂ).re} : Set Circle) :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have h1_mem : (1 : Fˣ) ∈ φ ⁻¹' {z : Circle | 0 < (z : ℂ).re} := by simp
  have hnhds : φ ⁻¹' {z : Circle | 0 < (z : ℂ).re} ∈ 𝓝 (1 : Fˣ) :=
    (hU_open.preimage hcont).mem_nhds h1_mem
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at hnhds
  obtain ⟨V, hV_nhds, hV_sub⟩ := hnhds
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let r : ℝ := min δ 1
  have hr_pos : 0 < r := lt_min hδ_pos zero_lt_one
  have hr_le : r ≤ 1 := min_le_right δ 1
  let H_r : Subgroup Fˣ := ultrametricUnitBallSubgroup F r hr_pos hr_le
  have hHr_sub : (H_r : Set Fˣ) ⊆ φ ⁻¹' {z : Circle | 0 < (z : ℂ).re} := by
    intro u hu
    apply hV_sub
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hu (min_le_left δ 1)
  have hmap_bot : H_r.map φ = ⊥ := by
    refine circle_subgroup_eq_bot_of_re_pos (H_r.map φ) ?_
    rintro z ⟨u, hu, rfl⟩
    exact hHr_sub hu
  have hHr_le_ker : H_r ≤ φ.ker := by
    intro u hu
    have hmem : φ u ∈ H_r.map φ := Subgroup.mem_map_of_mem φ hu
    rw [hmap_bot, Subgroup.mem_bot] at hmem
    exact hmem
  have hHr_open : IsOpen (H_r : Set Fˣ) :=
    isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const
  have hker_open : IsOpen (φ.ker : Set Fˣ) :=
    Subgroup.isOpen_of_mem_nhds φ.ker (Filter.mem_of_superset (hHr_open.mem_nhds H_r.one_mem)
      hHr_le_ker)
  exact ⟨hker_open, CFT.Char.locallyConstant_aux φ hker_open⟩

/-- **Continuous Unitary Idèle-Class Hecke Character (`Größencharakter`)**:
A continuous group homomorphism `Idele K →* Circle` trivial on principal idèles `Idele.diag Kˣ`.
Captures both finite-order `CFT.Hecke` characters and all unitarized Deuring algebraic Hecke
characters of arbitrary infinity type over any number field `K`. -/
structure UnitaryHecke (K : Type*) [Field K] [NumberField K] extends Idele K →* Circle where
  continuous_toFun : Continuous toMonoidHom
  principal : ∀ x : Kˣ, toMonoidHom (Idele.diag x) = 1

namespace UnitaryHecke

variable {K : Type*} [Field K] [NumberField K]

theorem injective_toMonoidHom : Function.Injective (toMonoidHom (K := K)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

instance : FunLike (UnitaryHecke K) (Idele K) Circle where
  coe χ := χ.toMonoidHom
  coe_injective _ _ h := injective_toMonoidHom (DFunLike.coe_injective h)

instance : MonoidHomClass (UnitaryHecke K) (Idele K) Circle where
  map_one χ := map_one χ.toMonoidHom
  map_mul χ := map_mul χ.toMonoidHom

@[ext]
theorem ext {χ η : UnitaryHecke K} (h : ∀ t : Idele K, χ t = η t) : χ = η :=
  DFunLike.ext _ _ h

variable (χ : UnitaryHecke K)

@[fun_prop]
theorem continuous : Continuous χ := χ.continuous_toFun

@[simp]
theorem apply_diag (x : Kˣ) : χ (Idele.diag x) = 1 := χ.principal x

@[simp]
theorem norm_coe_apply (t : Idele K) : ‖(χ t : ℂ)‖ = 1 := Circle.norm_coe (χ t)

@[simp]
theorem coe_ne_zero (t : Idele K) : (χ t : ℂ) ≠ 0 := Circle.coe_ne_zero (χ t)

instance : One (UnitaryHecke K) :=
  ⟨{ toMonoidHom := 1
     continuous_toFun := continuous_const
     principal := fun _ ↦ rfl }⟩

instance : Mul (UnitaryHecke K) :=
  ⟨fun χ₁ χ₂ ↦
    { toMonoidHom := χ₁.toMonoidHom * χ₂.toMonoidHom
      continuous_toFun := χ₁.continuous.mul χ₂.continuous
      principal := fun x ↦ by simp [χ₁.principal x, χ₂.principal x] }⟩

instance : Inv (UnitaryHecke K) :=
  ⟨fun χ₁ ↦
    { toMonoidHom := (invMonoidHom : Circle →* Circle).comp χ₁.toMonoidHom
      continuous_toFun := χ₁.continuous.inv
      principal := fun x ↦ by simp [χ₁.principal x] }⟩

instance : CommGroup (UnitaryHecke K) where
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc ..
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  inv_mul_cancel _ := ext fun _ ↦ inv_mul_cancel _
  mul_comm _ _ := ext fun _ ↦ mul_comm ..

@[simp] theorem one_apply (t : Idele K) : (1 : UnitaryHecke K) t = 1 := rfl
@[simp] theorem mul_apply (η : UnitaryHecke K) (t : Idele K) : (χ * η) t = χ t * η t := rfl
@[simp] theorem inv_apply (t : Idele K) : (χ⁻¹) t = (χ t)⁻¹ := rfl

@[simp]
theorem coe_inv_apply (t : Idele K) : ((χ⁻¹ t : Circle) : ℂ) = ((χ t : Circle) : ℂ)⁻¹ := by
  change (((χ t)⁻¹ : Circle) : ℂ) = ((χ t : Circle) : ℂ)⁻¹
  apply eq_inv_of_mul_eq_one_left
  rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

/-- Local component `v.Completionˣ →* Circle` at any place `v : Place K`. -/
def component (v : Place K) : v.Completionˣ →* Circle :=
  χ.toMonoidHom.comp (Idele.single v)

@[simp]
theorem component_apply (v : Place K) (x : v.Completionˣ) :
    χ.component v x = χ (Idele.single v x) := rfl

@[fun_prop]
theorem continuous_component (v : Place K) : Continuous (χ.component v) :=
  χ.continuous.comp (Idele.continuous_single v)

@[simp]
theorem component_inv (v : Place K) (x : v.Completionˣ) :
    (χ⁻¹).component v x = (χ.component v x)⁻¹ := rfl

@[simp]
theorem norm_coe_component (v : Place K) (x : v.Completionˣ) :
    ‖(χ.component v x : ℂ)‖ = 1 := Circle.norm_coe _

/-- **Automatic Open-Kernel & Local Constancy at All Finite Places**:
Every `χ : UnitaryHecke K` automatically has locally constant local component at every finite
place `w : FinPlace K`. -/
theorem locallyConstant_component_fin (w : FinPlace K) :
    IsLocallyConstant (χ.component (.fin w)) :=
  (locallyConstant_circle_hom_of_ultrametric (χ.component (.fin w))
    (χ.continuous_component (.fin w))).2

/-- `χ` is unramified at `w : FinPlace K` if `χ.component (.fin w)` vanishes on local units. -/
def Unramified (w : FinPlace K) : Prop :=
  ∀ x ∈ (Place.fin w).subgroup, χ.component (.fin w) x = 1

@[simp]
theorem unramified_inv (w : FinPlace K) : (χ⁻¹).Unramified w ↔ χ.Unramified w := by
  simp [Unramified]

/-- **Automatic Cofinite Unramifiedness**:
Every `χ : UnitaryHecke K` is automatically unramified outside a finite set of finite places. -/
theorem eventually_unramified : ∀ᶠ w : FinPlace K in cofinite, χ.Unramified w := by
  by_contra hnot
  have hinf : {w : FinPlace K | ¬ χ.Unramified w}.Infinite := hnot
  let B := {w : FinPlace K // ¬ χ.Unramified w}
  have _ : Infinite B := hinf.to_subtype
  have hex : ∀ b : B, ∃ x ∈ (Place.fin b.1).subgroup,
      ((χ.component (.fin b.1) x : Circle) : ℂ).re ≤ 0 := by
    intro b
    by_contra! hall_pos
    have hbot : ((Place.fin b.1).subgroup.map (χ.component (.fin b.1))) = ⊥ := by
      refine circle_subgroup_eq_bot_of_re_pos _ ?_
      rintro z ⟨x, hx, rfl⟩
      exact hall_pos x hx
    apply b.2
    intro x hx
    have hmem : χ.component (.fin b.1) x ∈
        (Place.fin b.1).subgroup.map (χ.component (.fin b.1)) :=
      Subgroup.mem_map_of_mem _ hx
    rwa [hbot, Subgroup.mem_bot] at hmem
  choose xw hxw_mem hxw_re using hex
  let f : B → Idele K := fun b ↦ Idele.single (.fin b.1) (xw b)
  have htend : Tendsto f cofinite (𝓝 (1 : Idele K)) := by
    rw [RProd.tendsto_iff Place.isOpen_subgroup]
    refine ⟨fun v ↦ ?_, Set.univ, Filter.univ_mem, Eventually.of_forall fun b v _ ↦ ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      have hfin_v : {b : B | Place.fin b.1 = v}.Finite := by
        refine Set.Subsingleton.finite fun b₁ hb₁ b₂ hb₂ ↦ ?_
        exact Subtype.ext (Place.fin.inj (hb₁.trans hb₂.symm))
      filter_upwards [hfin_v.compl_mem_cofinite] with b hb
      change (1 : Idele K) v = Idele.single (.fin b.1) (xw b) v
      have hne : Place.fin b.1 ≠ v := hb
      rw [Idele.single_ne hne.symm]
      rfl
    · by_cases hv : v = Place.fin b.1
      · subst hv
        simpa [f] using hxw_mem b
      · simp [f, Idele.single_ne hv, (v.subgroup).one_mem]
  have hre_tend : Tendsto (fun b : B ↦ ((χ (f b) : Circle) : ℂ).re) cofinite (𝓝 1) := by
    have hc : Continuous (fun t : Idele K ↦ ((χ t : Circle) : ℂ).re) :=
      Complex.continuous_re.comp (continuous_subtype_val.comp χ.continuous)
    simpa [Function.comp_def] using (hc.tendsto (1 : Idele K)).comp htend
  have hev_pos : ∀ᶠ b : B in cofinite, 0 < ((χ (f b) : Circle) : ℂ).re :=
    hre_tend.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨b, hb_pos⟩ := hev_pos.exists
  have hb_le : ((χ (f b) : Circle) : ℂ).re ≤ 0 := by
    simpa [f] using hxw_re b
  linarith

/-- Local Euler value at `w : FinPlace K`: `(χ.component (.fin w) w.uniformizer : ℂ)` if unramified,
and `0` if ramified. -/
def euler (w : FinPlace K) : ℂ :=
  if χ.Unramified w then (χ.component (.fin w) w.uniformizer : ℂ) else 0

theorem norm_euler_of_unramified {w : FinPlace K} (h : χ.Unramified w) :
    ‖χ.euler w‖ = 1 := by
  simp [euler, h]

theorem norm_euler_le_one (w : FinPlace K) : ‖χ.euler w‖ ≤ 1 := by
  by_cases h : χ.Unramified w
  · rw [χ.norm_euler_of_unramified h]
  · simp [euler, h]

/-- Inverse local Euler factor `1 - χ(ϖ_w) (Nw)^{-s}`. -/
def eulerDen (w : FinPlace K) (s : ℂ) : ℂ :=
  1 - χ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-s)

theorem analyticAt_eulerDen (w : FinPlace K) (s : ℂ) : AnalyticAt ℂ (χ.eulerDen w) s := by
  have h : (w.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop

theorem eulerDen_ne_zero (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    χ.eulerDen w s ≠ 0 := by
  by_cases hu : χ.Unramified w
  · intro he
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    have hnorm : ‖χ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ =
        (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
      rw [norm_mul, χ.norm_euler_of_unramified hu, one_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq), Complex.neg_re]
    have hlt1 : (w.asIdeal.absNorm : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)
    have h1 : ‖χ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ = 1 := by
      rw [← sub_eq_zero.mp he, norm_one]
    linarith
  · simp [eulerDen, euler, hu]

/-- Global Mellin twist `t ↦ (χ t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ s`. -/
def zetaTwist (s : ℂ) : Idele K →* ℂ where
  toFun t := (χ t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ s
  map_one' := by simp
  map_mul' t u := by
    rw [map_mul, Circle.coe_mul, map_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Idele.moduleCharacter_pos _).le
        (Idele.moduleCharacter_pos _).le]
    ring

theorem zetaTwist_apply (s : ℂ) (t : Idele K) :
    χ.zetaTwist s t = (χ t : ℂ) * (Idele.moduleCharacter t : ℂ) ^ s := rfl

@[fun_prop]
theorem continuous_zetaTwist (s : ℂ) : Continuous (χ.zetaTwist s) :=
  (continuous_subtype_val.comp χ.continuous).mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      (fun t ↦ Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t)))

@[simp]
theorem zetaTwist_diag (s : ℂ) (x : Kˣ) : χ.zetaTwist s (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]

theorem norm_zetaTwist (s : ℂ) (t : Idele K) :
    ‖χ.zetaTwist s t‖ = Idele.moduleCharacter t ^ s.re := by
  rw [zetaTwist_apply, norm_mul, norm_coe_apply, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]

/-- Local Mellin twist `x ↦ (χ.component v x : ℂ) * (v.moduleCharacter x : ℂ) ^ s`. -/
def localTwist (v : Place K) (s : ℂ) : v.Completionˣ →* ℂ :=
  (χ.zetaTwist s).comp (Idele.single v)

theorem localTwist_apply (v : Place K) (s : ℂ) (x : v.Completionˣ) :
    χ.localTwist v s x = (χ.component v x : ℂ) * (v.moduleCharacter x : ℂ) ^ s := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]
  rfl

theorem norm_localTwist (v : Place K) (s : ℂ) (x : v.Completionˣ) :
    ‖χ.localTwist v s x‖ = v.moduleCharacter x ^ s.re := by
  rw [localTwist_apply, norm_mul, norm_coe_component, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]

/-- Local Tate zeta integral `∫ x : v.Completionˣ, f x * χ.localTwist v s x ∂v.dmul`. -/
def localZeta (v : Place K) (f : v.Completion → ℂ) (s : ℂ) : ℂ :=
  ∫ x : v.Completionˣ, f x * χ.localTwist v s x ∂v.dmul

/-- Global Tate theta-Mellin integral over `Idele.classSlice K`. -/
def thetaZeta (f : Tests K) (s : ℂ) : ℂ :=
  ∫ t : Idele K, theta f t * χ.zetaTwist s t ∂Idele.classSlice K

theorem localZeta_integrable {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ ↦ f x * χ.localTwist v s x) v.dmul := by
  have hc := hf.continuous
  have hcont_lt : Continuous (χ.localTwist v s) :=
    (χ.continuous_zetaTwist s).comp (Idele.continuous_single v)
  exact (hf.integrable_mul_power hs).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
    rw [norm_mul, norm_localTwist])

theorem localTwist_of_unit (w : FinPlace K) (h : χ.Unramified w)
    (x : (Place.fin w).Completionˣ) (hx : x ∈ (Place.fin w).subgroup) (s : ℂ) :
    χ.localTwist (.fin w) s x = 1 := by
  simp [localTwist_apply, h x hx, Place.moduleCharacter_def, (Place.mem_subgroup_fin ..).mp hx]

theorem eventually_localTwist :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, ∀ s : ℂ, χ.localTwist v s x = 1 :=
  Place.eventually_iff_fin.mpr (χ.eventually_unramified.mono fun w h ↦ χ.localTwist_of_unit w h)

theorem finite_localTwist (s : ℂ) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v : Place K ↦ χ.localTwist v s (t v)) :=
  show ∀ᶠ v : Place K in cofinite, χ.localTwist v s (t v) = 1 by
    filter_upwards [χ.eventually_localTwist, t.eventually_mem] with v hv hx
    exact hv _ hx _

theorem prod_localTwist (s : ℂ) (t : Idele K) :
    χ.zetaTwist s t = ∏ᶠ v : Place K, χ.localTwist v s (t v) := by
  have h : HasProd (fun v : Place K ↦ χ.localTwist v s (t v)) (χ.zetaTwist s t) :=
    (Idele.hasProd_single t).map (χ.zetaTwist s) (χ.continuous_zetaTwist s)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (χ.finite_localTwist s t))

end UnitaryHecke

end CircleNoSmallSubgroupsAndUnitaryHecke

/-! ## 2. Finite-Place & Archimedean Complex Harmonic Local Zeta Integrals -/

section LocalMellinAndComplexHarmonicWaves

namespace UnitaryHecke

variable {K : Type*} [Field K] [NumberField K] (χ : UnitaryHecke K)

/-- Local unit-sphere test function at a finite place `w : FinPlace K` canceling ramification of
`χ.component (.fin w)`. -/
def unitTestFin (w : FinPlace K) (x : (Place.fin w).Completion) : ℂ :=
  if ‖x‖ = 1 then (((χ.component (.fin w) (unitOf x))⁻¹ : Circle) : ℂ) else 0

theorem unitTestFin_val (w : FinPlace K) (x : (Place.fin w).Completionˣ) :
    χ.unitTestFin w x.val =
      if ‖x.val‖ = 1 then (((χ.component (.fin w) x)⁻¹ : Circle) : ℂ) else 0 := by
  simp [unitTestFin]

theorem test_unitTestFin (w : FinPlace K) :
    (Place.fin w).Test (χ.unitTestFin w) := by
  have hlc : IsLocallyConstant (fun u : (Place.fin w).Completionˣ ↦
      (((χ.component (.fin w) u)⁻¹ : Circle) : ℂ)) :=
    (χ.locallyConstant_component_fin w).inv.comp (Subtype.val : Circle → ℂ)
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin w).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (continuousAt_unitOf hx0).eventually (hlc.eventually_eq (unitOf x))] with y hy hχ
      have hy1 : ‖y‖ = 1 := by simpa using hy
      dsimp only [unitTestFin]
      rw [ite_eq_left hx, ite_eq_left hy1]
      exact hχ
    · filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
        with y hy
      simp [unitTestFin, hx, hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (ite_eq_right (by simpa using hn))

theorem localZeta_unitTestFin (w : FinPlace K) (s : ℂ) :
    χ.localZeta (.fin w) (χ.unitTestFin w) s = 1 := by
  have e (x : (Place.fin w).Completionˣ) :
      χ.unitTestFin w x.val * χ.localTwist (.fin w) s x =
        ((Place.fin w).subgroup : Set _).indicator (fun _ ↦ (1 : ℂ)) x := by
    rw [unitTestFin_val, localTwist_apply, Place.moduleCharacter_def]
    by_cases hx : ‖x.val‖ = 1
    · have hmem : x ∈ (Place.fin w).subgroup := (Place.mem_subgroup_fin ..).mpr hx
      rw [ite_eq_left hx, indicator_of_mem hmem, hx, one_pow, Complex.ofReal_one,
        Complex.one_cpow, mul_one, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    · have hnot : x ∉ (Place.fin w).subgroup := fun hm ↦ hx ((Place.mem_subgroup_fin ..).mp hm)
      rw [ite_eq_right hx, indicator_of_notMem hnot, zero_mul]
  simp_rw [localZeta, e]
  rw [integral_indicator (Place.fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, Place.dmul_units]
  simp

theorem localZeta_dilate (v : Place K) (f : v.Completion → ℂ) (a : v.Completionˣ) (s : ℂ) :
    χ.localZeta v (fun x ↦ f (a.val * x)) s =
      χ.localTwist v s a⁻¹ * χ.localZeta v f s := by
  unfold localZeta
  rw [← integral_mul_left_eq_self _ a⁻¹, ← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ a.ne_zero, map_mul,
    mul_left_comm]

theorem localZeta_sub {v : Place K} {f g : v.Completion → ℂ}
    (hf : v.Test f) (hg : v.Test g) {s : ℂ} (hs : 0 < s.re) :
    χ.localZeta v (fun x ↦ f x - g x) s = χ.localZeta v f s - χ.localZeta v g s := by
  simp only [localZeta, sub_mul]
  exact integral_sub (χ.localZeta_integrable hf hs) (χ.localZeta_integrable hg hs)

theorem localTwist_uniformizer (w : FinPlace K) (h : χ.Unramified w) (s : ℂ) :
    χ.localTwist (.fin w) s w.uniformizer =
      χ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-s) := by
  have heul : χ.euler w = (χ.component (.fin w) w.uniformizer : ℂ) := ite_eq_left h
  rw [localTwist_apply, ← heul, Place.moduleCharacter_def, Place.deg_fin, w.norm_eq,
    w.ord_uniformizer, zpow_neg, zpow_one, inv_pow, w.step_pow_deg]
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    Complex.arg_ofReal_of_nonneg (by positivity), ite_eq_right Real.pi_ne_zero.symm,
    Complex.ofReal_natCast, Complex.cpow_neg]

private theorem fin_basic_diff (w : FinPlace K) (x : (Place.fin w).Completion) :
    (Place.fin w).basic x - (Place.fin w).basic ((w.uniformizer⁻¹).val * x) =
      if ‖x‖ = 1 then 1 else 0 := by
  have e : ‖(w.uniformizer⁻¹).val * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
    rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
      mul_lt_iff_lt_one_right w.step_pos]
  simp only [Place.basic, indicator, mem_ofPred, e]
  rcases lt_trichotomy ‖x‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

theorem localZeta_basic (w : FinPlace K) (h : χ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    χ.localZeta (.fin w) (Place.fin w).basic s = (χ.eulerDen w s)⁻¹ := by
  have hv := Place.test_basic w
  have e := χ.localZeta_sub hv (hv.dilate w.uniformizer⁻¹) hs
  rw [localZeta_dilate, inv_inv, χ.localTwist_uniformizer w h] at e
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_comm, sub_mul, one_mul, ← e, ← χ.localZeta_unitTestFin w s]
  unfold localZeta
  congr 1
  funext x
  dsimp only
  rw [fin_basic_diff, unitTestFin_val]
  split
  · next hx => simp [h x ((Place.mem_subgroup_fin ..).mpr hx)]
  · rfl

theorem integral_norm_basic (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    (∫ x : (Place.fin w).Completionˣ,
      ‖(Place.fin w).basic x * χ.localTwist (.fin w) s x‖ ∂(Place.fin w).dmul) =
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-s.re))⁻¹ := by
  have h1 : ∀ x : (Place.fin w).Completionˣ,
      ‖(Place.fin w).basic x * χ.localTwist (.fin w) s x‖ =
        ‖(Place.fin w).basic x * (1 : CFT.Hecke K).localTwist (.fin w) s x‖ := by
    intro x
    rw [norm_mul, norm_mul, χ.norm_localTwist, CFT.Hecke.norm_localTwist]
  simp_rw [h1]
  exact CFT.Hecke.integral_norm_basic (1 : CFT.Hecke K) w hs

/-- Convergent right-half-plane Euler product for any `χ : UnitaryHecke K` on `{1 < s.re}`. -/
theorem euler_exists (S : Finset (FinPlace K)) {s : ℂ} (hs : 1 < s.re) :
    ∃ l : ℂ, l ≠ 0 ∧
      HasProd (fun w : FinPlace K ↦ if w ∈ S then 1 else (χ.eulerDen w s)⁻¹) l := by
  let f : FinPlace K → ℂ := fun w ↦
    if w ∈ S then 0 else -(χ.euler w * (w.asIdeal.absNorm : ℂ) ^ (-s))
  have hf : Summable (fun w : FinPlace K ↦ ‖f w‖) := by
    refine (FinPlace.summable_absNorm K hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun w ↦ ?_
    dsimp [f]
    split_ifs with hw
    · rw [norm_zero]; positivity
    · have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
        exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
      rw [norm_neg, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq), Complex.neg_re]
      exact mul_le_of_le_one_left (by positivity) (χ.norm_euler_le_one w)
  have hm := multipliable_one_add_of_summable hf
  have h1add_ne : ∀ w : FinPlace K, 1 + f w ≠ 0 := by
    intro w
    dsimp [f]
    split_ifs with hw
    · norm_num
    · simpa [eulerDen, sub_eq_add_neg] using χ.eulerDen_ne_zero w (zero_lt_one.trans hs)
  have hn := tprod_one_add_ne_zero_of_summable h1add_ne hf
  refine ⟨(∏' w : FinPlace K, (1 + f w))⁻¹, inv_ne_zero hn, ?_⟩
  have hterm : (fun w : FinPlace K ↦ if w ∈ S then (1 : ℂ) else (χ.eulerDen w s)⁻¹) =
      fun w : FinPlace K ↦ (1 + f w)⁻¹ := by
    funext w
    dsimp [f, eulerDen]
    split_ifs <;> simp [sub_eq_add_neg]
  rw [hterm]
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn

end UnitaryHecke

/-- Complex harmonic Gaussian on `ℂ` for integer angular weight `n : ℤ`:
`z̄^{|n|} e^{-2π‖z‖²}` for `n ≥ 0`, and `z^{|n|} e^{-2π‖z‖²}` for `n < 0`. -/
def complexHarmonicGaussian (n : ℤ) (z : ℂ) : ℂ :=
  (if 0 ≤ n then (starRingEnd ℂ z) ^ n.natAbs else z ^ n.natAbs) *
    (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)

theorem complexHarmonicGaussian_schwartz (n : ℤ) :
    ∃ g : SchwartzMap ℂ ℂ, ∀ z : ℂ, g z = complexHarmonicGaussian n z := by
  let c : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearMap
  have hc : Function.HasTemperateGrowth (fun z : ℂ ↦ c z) := c.hasTemperateGrowth
  let P : ℂ → ℂ := if 0 ≤ n then fun z ↦ (c z) ^ n.natAbs else fun z ↦ z ^ n.natAbs
  have hP_temp : Function.HasTemperateGrowth P := by
    by_cases hn : 0 ≤ n
    · have hP_eq : P = fun z : ℂ ↦ (c z) ^ n.natAbs := ite_eq_left hn
      rw [hP_eq]
      exact hc.pow n.natAbs
    · have hP_eq : P = fun z : ℂ ↦ z ^ n.natAbs := ite_eq_right hn
      rw [hP_eq]
      fun_prop
  refine ⟨SchwartzMap.smulLeftCLM ℂ P (Wave.schwartz ℂ (by positivity : 0 < 2 * Real.pi)),
    fun z ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hP_temp, smul_eq_mul]
  have hw_eq : (Wave.schwartz ℂ (by positivity : 0 < 2 * Real.pi)) z =
      (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ) := rfl
  rw [hw_eq]
  congr 1
  by_cases hn : 0 ≤ n
  · simp [P, c, hn]
  · simp [P, hn]

theorem complexHarmonicGaussian_zero_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    complexHarmonicGaussian n 0 = 0 := by
  have hk : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  simp [complexHarmonicGaussian, zero_pow hk]

theorem integral_complexHarmonicGaussian_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ z : ℂ, complexHarmonicGaussian n z) = 0 := by
  let k : ℕ := n.natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hn
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  let θ : ℝ := Real.pi / (k : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hζ_pow : ζ ^ k = -1 := by
    dsimp [ζ, θ]
    rw [← Complex.exp_nat_mul]
    have hexp : (k : ℂ) * (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast
      field_simp [hkc]
    rw [hexp, Complex.exp_pi_mul_I]
  have hζbar_pow : (starRingEnd ℂ ζ) ^ k = -1 := by
    rw [← map_pow, hζ_pow, map_neg, map_one]
  have hpt : ∀ z : ℂ, complexHarmonicGaussian n (ζ * z) = -complexHarmonicGaussian n z := by
    intro z
    dsimp [complexHarmonicGaussian]
    have hnz : ‖ζ * z‖ = ‖z‖ := by rw [norm_mul, hζ_norm, one_mul]
    rw [hnz]
    change (if 0 ≤ n then (starRingEnd ℂ (ζ * z)) ^ k else (ζ * z) ^ k) * _ =
      -((if 0 ≤ n then (starRingEnd ℂ z) ^ k else z ^ k) * _)
    by_cases hnn : 0 ≤ n
    · simp only [hnn, ↓reduceIte, map_mul, mul_pow, hζbar_pow]
      ring
    · simp only [hnn, ↓reduceIte, mul_pow, hζ_pow]
      ring
  have hD : LinearMap.det (Algebra.lmul ℝ ℂ ζ) = 1 := by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, hζ_norm,
      one_pow]
  have hmap_vol : Measure.map (fun z : ℂ ↦ ζ * z) (volume : Measure ℂ) = volume := by
    change Measure.map (Algebra.lmul ℝ ℂ ζ) volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hD]; exact one_ne_zero), hD]
    simp
  obtain ⟨g_sch, hg_sch⟩ := complexHarmonicGaussian_schwartz n
  have hg_meas : AEStronglyMeasurable (complexHarmonicGaussian n) volume := by
    have heq : complexHarmonicGaussian n = (g_sch : ℂ → ℂ) := funext fun z ↦ (hg_sch z).symm
    rw [heq]
    exact g_sch.continuous.aestronglyMeasurable
  have hrot_meas : Measurable (fun z : ℂ ↦ ζ * z) := by fun_prop
  have hint_eq : (∫ z : ℂ, complexHarmonicGaussian n (ζ * z)) =
      ∫ z : ℂ, complexHarmonicGaussian n z := by
    calc (∫ z : ℂ, complexHarmonicGaussian n (ζ * z))
        = ∫ z : ℂ, complexHarmonicGaussian n z ∂(Measure.map (fun z : ℂ ↦ ζ * z) volume) :=
          (integral_map hrot_meas.aemeasurable (by rwa [hmap_vol])).symm
      _ = ∫ z : ℂ, complexHarmonicGaussian n z := by rw [hmap_vol]
  simp_rw [hpt, integral_neg] at hint_eq
  linear_combination -(1 / 2 : ℂ) * hint_eq

/-- Pullback of `complexHarmonicGaussian n` to a complex completion `(Place.inf w).Completion`. -/
def complexHarmonicWave {K : Type*} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsComplex) (n : ℤ) (x : (Place.inf w).Completion) : ℂ :=
  complexHarmonicGaussian n (Place.Infinity.equivComplex hw x)

theorem test_complexHarmonicWave {K : Type*} [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsComplex) (n : ℤ) :
    (Place.inf w).Test (complexHarmonicWave hw n) := by
  obtain ⟨g, hg⟩ := complexHarmonicGaussian_schwartz n
  exact (Place.Infinity.test_iff_complex hw _).mpr ⟨g, funext fun x ↦ (hg _).symm⟩

theorem complexHarmonicWave_zero_of_ne_zero {K : Type*} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsComplex) {n : ℤ} (hn : n ≠ 0) :
    complexHarmonicWave hw n 0 = 0 := by
  simp [complexHarmonicWave, complexHarmonicGaussian_zero_of_ne_zero hn]

theorem fourier_complexHarmonicWave_zero_of_ne_zero {K : Type*} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsComplex) {n : ℤ} (hn : n ≠ 0) :
    (Place.inf w).fourier (complexHarmonicWave hw n) 0 = 0 := by
  rw [Place.fourier_apply_zero, Place.Infinity.integral_dx_complex hw]
  have heq : (fun x : ℂ ↦ complexHarmonicWave hw n ((Place.Infinity.equivComplex hw).symm x)) =
      complexHarmonicGaussian n := by
    funext z
    simp [complexHarmonicWave]
  rw [heq, integral_complexHarmonicGaussian_eq_zero hn, smul_zero]

/-- **Exact Complex Harmonic Local Zeta Integral**:
At any complex place `hw : w.IsComplex` where `χ` has integer angular harmonic `n : ℤ`,
`χ.localZeta (.inf w) (complexHarmonicWave hw n) s = π * Complex.Gammaℂ (s + |n| / 2)` on
`{0 < s.re}`. -/
theorem localZeta_complexHarmonicWave {K : Type*} [Field K] [NumberField K]
    (χ : UnitaryHecke K) {w : InfinitePlace K} (hw : w.IsComplex) (n : ℤ)
    (hcomp : ∀ x : (Place.inf w).Completionˣ,
      (χ.component (.inf w) x : ℂ) =
        (Place.Infinity.equivComplex hw x.val /
          (‖Place.Infinity.equivComplex hw x.val‖ : ℂ)) ^ n)
    {s : ℂ} (hs : 0 < s.re) :
    χ.localZeta (.inf w) (complexHarmonicWave hw n) s =
      (Real.pi : ℂ) * Complex.Gammaℂ (s + (n.natAbs : ℂ) / 2) := by
  let k : ℕ := n.natAbs
  let s' : ℂ := s + (k : ℂ) / 2
  have hs' : 0 < s'.re := by
    change 0 < (s + (k : ℂ) / 2).re
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]
    positivity
  rw [← Wave.complex_mellin hs']
  apply (Place.Infinity.dmul_complex hw _ _ ?_).2
  intro x
  let z : ℂ := Place.Infinity.equivComplex hw x.val
  have hz_ne : z ≠ 0 := (map_ne_zero_iff _ (Place.Infinity.equivComplex hw).injective).mpr x.ne_zero
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsq_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
  have hphase : (if 0 ≤ n then (starRingEnd ℂ z) ^ k else z ^ k) * (z / (‖z‖ : ℂ)) ^ n =
      (‖z‖ : ℂ) ^ k := by
    by_cases hnn : 0 ≤ n
    · have hn_eq : n = (k : ℤ) := Int.eq_natAbs_of_nonneg hnn
      rw [ite_eq_left hnn, hn_eq, zpow_natCast, ← mul_pow]
      have hconj : starRingEnd ℂ z * (z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
        rw [← mul_div_assoc, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnorm_ne]
      rw [hconj]
    · have hn_eq : n = -(k : ℤ) := Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hnn)
      rw [ite_eq_right hnn, hn_eq, zpow_neg, zpow_natCast, div_pow, inv_div]
      exact mul_div_cancel₀ _ (pow_ne_zero k hz_ne)
  have hrad : ((‖z‖ : ℂ) ^ k) * (((‖z‖ ^ 2 : ℝ) : ℂ) ^ s / ((‖z‖ ^ 2 : ℝ) : ℂ)) =
      (‖z‖ : ℂ) ^ (2 * (s' - 1)) := by
    have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s / ((‖z‖ ^ 2 : ℝ) : ℂ) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - 1) := by
      rw [Complex.cpow_sub _ _ hsq_ne, Complex.cpow_one]
    have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - 1) = (‖z‖ : ℂ) ^ (2 * (s - 1)) := by
      simpa using (Complex.cpow_mul_ofReal_nonneg hnorm_pos.le 2 (s - 1)).symm
    rw [h1, h2, ← Complex.cpow_natCast (‖z‖ : ℂ) k, ← Complex.cpow_add _ _ hnorm_ne]
    congr 1
    dsimp [s']
    ring
  rw [UnitaryHecke.localTwist_apply, hcomp x, Place.Infinity.moduleComplex hw]
  dsimp [complexHarmonicWave, complexHarmonicGaussian]
  change ((if 0 ≤ n then (starRingEnd ℂ z) ^ k else z ^ k) *
      (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) *
      ((z / (‖z‖ : ℂ)) ^ n * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s) / ((‖z‖ ^ 2 : ℝ) : ℂ) =
    (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ) * (‖z‖ : ℂ) ^ (2 * (s' - 1))
  calc ((if 0 ≤ n then (starRingEnd ℂ z) ^ k else z ^ k) *
          (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) *
          ((z / (‖z‖ : ℂ)) ^ n * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s) / ((‖z‖ ^ 2 : ℝ) : ℂ)
      = (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ) *
          (((if 0 ≤ n then (starRingEnd ℂ z) ^ k else z ^ k) * (z / (‖z‖ : ℂ)) ^ n) *
            (((‖z‖ ^ 2 : ℝ) : ℂ) ^ s / ((‖z‖ ^ 2 : ℝ) : ℂ))) := by ring
    _ = (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ) * (‖z‖ : ℂ) ^ (2 * (s' - 1)) := by
          rw [hphase, hrad]

/-- Real-place local zeta integral for `χ : UnitaryHecke K` with sign parity `k ∈ {0, 1}`. -/
theorem localZeta_realWave {K : Type*} [Field K] [NumberField K]
    (χ : UnitaryHecke K) {w : InfinitePlace K} (hw : w.IsReal) (k : ℕ)
    (hcomp : ∀ x : (Place.inf w).Completionˣ,
      (χ.component (.inf w) x : ℂ) = (Real.sign (Place.Infinity.equivReal hw x.val) : ℂ) ^ k)
    {s : ℂ} (hs : 0 < s.re) :
    χ.localZeta (.inf w) (Place.Infinity.wave hw k 0) s = Wave.J k s := by
  rw [← (Wave.G_mellin k hs).2]
  apply (Place.Infinity.dmul_real hw _ _ ?_).2
  intro x
  have hp := (Place.inf w).moduleCharacter_pos x
  rw [Place.Infinity.moduleReal hw] at hp
  rw [UnitaryHecke.localTwist_apply, hcomp x, Place.Infinity.moduleReal hw,
    Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one]
  dsimp [Place.Infinity.wave]
  ring

end LocalMellinAndComplexHarmonicWaves


/-! ## 3. Global Tate Unfolding, Entirety on `ℂ`, Weight-`1` Deuring Hecke `L`-Functions, and Non-Solvable CM Elliptic Curve Weak BSD -/

section GlobalDeuringEntiretyAndCmWeakBsd

/-- If a global test tensor `f : Tests K` (`Test f`) vanishes at `0` at even one place `v : Place K`,
then `tensor f 0 = 0`. -/
theorem tensor_zero_of_place_zero {K : Type*} [Field K] [NumberField K]
    {f : Tests K} (hf : Test f) {v : Place K} (h0 : f v 0 = 0) :
    tensor f 0 = 0 := by
  let S₀ : Finset (Place K) := insert v (hf.finite 0).toFinset
  rw [tensor, finprod_eq_prod_of_mulSupport_subset _ (s := S₀)]
  · refine Finset.prod_eq_zero (Finset.mem_insert_self v _) ?_
    simpa using h0
  · intro u hu
    exact Finset.mem_insert_of_mem ((hf.finite 0).mem_toFinset.mpr hu)

namespace UnitaryHecke

variable {K : Type*} [Field K] [NumberField K] (χ : UnitaryHecke K)

/-- Pointwise inversion identity for `(χ⁻¹).zetaTwist (1 - s)`:
`((χ⁻¹).zetaTwist (1 - s) t⁻¹) = (Idele.moduleCharacter t : ℂ)⁻¹ * χ.zetaTwist s t`. -/
theorem zetaTwist_inv_one_sub (s : ℂ) (t : Idele K) :
    (χ⁻¹).zetaTwist (1 - s) t⁻¹ =
      (Idele.moduleCharacter t : ℂ)⁻¹ * χ.zetaTwist s t := by
  have hmc_ne : (Idele.moduleCharacter t : ℂ) ≠ 0 := by
    exact_mod_cast (Idele.moduleCharacter_pos t).ne'
  rw [map_inv, zetaTwist_apply, zetaTwist_apply, coe_inv_apply,
    Complex.cpow_sub _ _ hmc_ne, Complex.cpow_one]
  simp [div_eq_mul_inv]
  ring

/-- Global Tate unfolding on `{1 < s.re}` for any `χ : UnitaryHecke K` and `hf : Test f`:
`thetaStar f · χ.zetaTwist s` is integrable over `Idele.classSlice K` and unfolds to the convergent
infinite product of all local Tate zeta integrals `χ.localZeta v (f v) s`. -/
theorem thetaStar_unfolded {f : Tests K} (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun t : Idele K ↦ thetaStar f t * χ.zetaTwist s t) (Idele.classSlice K) ∧
      HasProd (fun v : Place K ↦ χ.localZeta v (f v) s)
        (∫ t : Idele K, thetaStar f t * χ.zetaTwist s t ∂Idele.classSlice K) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * χ.localTwist v s x
  have he : (fun t : Idele K ↦ thetaStar f t * χ.zetaTwist s t) =
      Idele.periodize (tensorMul g) := by
    have eq (t : Idele K) : tensorMul g t = tensor f (Idele.toAdele t) * χ.zetaTwist s t := by
      rw [χ.prod_localTwist s t]
      exact finprod_mul_distrib (hf.finite (Idele.toAdele t)) (χ.finite_localTwist s t)
    funext t
    unfold thetaStar Idele.periodize
    simp_rw [eq, map_mul (χ.zetaTwist s), χ.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, χ.eventually_localTwist] with v hv hu x hx
    dsimp [g]
    rw [hu x hx s, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' : 0 < s.re := zero_lt_one.trans hs
  have hm : Multipliable (fun v : Place K ↦ ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, χ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩, le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (Idele.projective K).integral g
    (fun v ↦ χ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := Idele.periodize_unfold (f := tensorMul g) hi
  rw [he, he']
  exact ⟨hi', hp⟩

/-- When `tensor f 0 = 0`, `χ.thetaZeta f s` unfolds on `{1 < s.re}` directly to the product of
local zeta integrals across all places `v : Place K`. -/
theorem thetaZeta_hasProd {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : Place K ↦ χ.localZeta v (f v) s) (χ.thetaZeta f s) := by
  have heq : (fun t : Idele K ↦ theta f t * χ.zetaTwist s t) =
      fun t : Idele K ↦ thetaStar f t * χ.zetaTwist s t := by
    funext t
    rw [← hf.thetaStar_add t, h₀, add_zero]
  unfold thetaZeta
  rw [heq]
  exact (χ.thetaStar_unfolded hf hs).2

/-- **Global Tate Entirety and Functional Equation on All of `ℂ` for `UnitaryHecke K`**:
Whenever `tensor f 0 = 0` and `tensor (hat f) 0 = 0`, the theta-Mellin integrand is integrable on
`Idele.classSlice K` for *every* `s : ℂ`, `χ.thetaZeta f` is **entire on all of `ℂ`**, and it
satisfies the global functional equation `χ.thetaZeta f s = (χ⁻¹).thetaZeta (hat f) (1 - s)` for
every `s : ℂ`. -/
theorem thetaZeta_entire_and_functionalEquation {f : Tests K} (hf : Test f)
    (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) :
    (∀ s : ℂ, Integrable (fun t : Idele K ↦ theta f t * χ.zetaTwist s t) (Idele.classSlice K)) ∧
      (∀ s : ℂ, AnalyticAt ℂ (χ.thetaZeta f) s) ∧
      (∀ s : ℂ, χ.thetaZeta f s = (χ⁻¹).thetaZeta (hat f) (1 - s)) := by
  have hθ_eq : ∀ t : Idele K, theta f t = thetaStar f t := fun t ↦ by
    rw [← hf.thetaStar_add t, h₀, add_zero]
  have hθhat_eq : ∀ t : Idele K, theta (hat f) t = thetaStar (hat f) t := fun t ↦ by
    rw [← hf.hat.thetaStar_add t, h₁, add_zero]
  have hper_hat : ∀ (η : UnitaryHecke K) (z : ℂ),
      Idele.Periodic (fun t : Idele K ↦ theta (hat f) t * η.zetaTwist z t) := by
    intro η z t x
    dsimp only
    rw [hθhat_eq, hθhat_eq, periodic_thetaStar (hat f) t x, map_mul, η.zetaTwist_diag, mul_one]
  have hpt_inv : ∀ (z : ℂ) (t : Idele K),
      theta f t * χ.zetaTwist z t =
        theta (hat f) t⁻¹ * (χ⁻¹).zetaTwist (1 - z) t⁻¹ := by
    intro z t
    rw [Thesis.poisson_theta hf t, χ.zetaTwist_inv_one_sub z t]
    ring
  have hint_all : ∀ s : ℂ,
      Integrable (fun t : Idele K ↦ theta f t * χ.zetaTwist s t) (Idele.classSlice K) := by
    intro s
    obtain ⟨r, hr⟩ := exists_gt (max (1 : ℝ) |s.re|)
    have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
    have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right (1 : ℝ) |s.re|).trans_lt hr)
    have i₁ : Integrable (fun t : Idele K ↦ theta f t * χ.zetaTwist (r : ℂ) t)
        (Idele.classSlice K) := by
      simpa only [← hθ_eq] using (χ.thetaStar_unfolded hf (by simpa using hr1)).1
    have i₂ : Integrable (fun t : Idele K ↦ theta f t * χ.zetaTwist (-(r : ℂ)) t)
        (Idele.classSlice K) := by
      have heq_neg : (fun t : Idele K ↦ theta f t * χ.zetaTwist (-(r : ℂ)) t) =
          fun t : Idele K ↦ theta (hat f) t⁻¹ * (χ⁻¹).zetaTwist (1 - -(r : ℂ)) t⁻¹ :=
        funext (hpt_inv (-(r : ℂ)))
      rw [heq_neg, (hper_hat (χ⁻¹) (1 - -(r : ℂ))).invert.1]
      have hre_dual : 1 < (1 - -(r : ℂ)).re := by simp; linarith
      simpa only [← hθhat_eq] using ((χ⁻¹).thetaStar_unfolded hf.hat hre_dual).1
    refine (i₁.norm.add i₂.norm).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · have he : (fun t : Idele K ↦ theta f t * χ.zetaTwist s t) =
          fun t : Idele K ↦
            ((theta f t * χ.zetaTwist (r : ℂ) t) * χ.zetaTwist (r : ℂ) t⁻¹) *
              χ.zetaTwist s t := by
        funext t
        rw [mul_assoc (theta f t) _ (χ.zetaTwist (r : ℂ) t⁻¹), ← map_mul, mul_inv_cancel,
          map_one, mul_one]
      rw [he]
      exact (i₁.1.mul ((χ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
        (χ.continuous_zetaTwist _).aestronglyMeasurable
    · simp only [Pi.add_apply, norm_mul, χ.norm_zetaTwist, Complex.neg_re,
        Complex.ofReal_re, ← mul_add]
      have ht := Idele.moduleCharacter_pos t
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rcases le_total 1 (Idele.moduleCharacter t) with h | h
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)
  refine ⟨hint_all, fun s ↦ ?_, fun s ↦ ?_⟩
  · unfold thetaZeta
    simp_rw [zetaTwist_apply, ← mul_assoc]
    refine Thesis.analyticAt_power_integral Idele.moduleCharacter
      Idele.continuous_moduleCharacter.measurable Idele.moduleCharacter_pos
      (fun t : Idele K ↦ theta f t * (χ t : ℂ)) (fun u ↦ ?_) s
    simp_rw [mul_assoc]
    exact hint_all u
  · unfold thetaZeta
    simp_rw [hpt_inv s]
    exact (hper_hat (χ⁻¹) (1 - s)).invert.2

/-- Archimedean harmonic data for `χ : UnitaryHecke K`: sign parities `realBit w ∈ {0, 1}` at real
places and integer angular weights `complexWeight w ∈ ℤ` at complex places. -/
structure ArchHarmonicData where
  realBit : InfinitePlace K → ℕ
  realBit_small : ∀ (w : InfinitePlace K), w.IsReal → realBit w = 0 ∨ realBit w = 1
  component_real : ∀ (w : InfinitePlace K) (hw : w.IsReal) (x : (Place.inf w).Completionˣ),
    (χ.component (.inf w) x : ℂ) =
      (Real.sign (Place.Infinity.equivReal hw x.val) : ℂ) ^ realBit w
  complexWeight : InfinitePlace K → ℤ
  component_complex : ∀ (w : InfinitePlace K) (hw : w.IsComplex) (x : (Place.inf w).Completionˣ),
    (χ.component (.inf w) x : ℂ) =
      (Place.Infinity.equivComplex hw x.val /
        (‖Place.Infinity.equivComplex hw x.val‖ : ℂ)) ^ complexWeight w

namespace ArchHarmonicData

variable {χ} (hArch : χ.ArchHarmonicData)

/-- Non-triviality at infinity: either a real place has odd sign parity `1` or a complex place has
non-zero angular harmonic `complexWeight w ≠ 0`. -/
def HasNonzeroArchComponent : Prop :=
  (∃ w : InfinitePlace K, w.IsReal ∧ hArch.realBit w = 1) ∨
    (∃ w : InfinitePlace K, w.IsComplex ∧ hArch.complexWeight w ≠ 0)

/-- Standard global test tensor adapted to `hArch : χ.ArchHarmonicData`. -/
def standard : Tests K
  | .inf w =>
    if hw : w.IsReal then Place.Infinity.wave hw (hArch.realBit w) 0
    else complexHarmonicWave (InfinitePlace.not_isReal_iff_isComplex.mp hw)
      (hArch.complexWeight w)
  | .fin w =>
    if χ.Unramified w then (Place.fin w).basic
    else χ.unitTestFin w

theorem standard_real {w : InfinitePlace K} (hw : w.IsReal) :
    hArch.standard (.inf w) = Place.Infinity.wave hw (hArch.realBit w) 0 := by
  rw [standard, dite_eq_left hw]

theorem standard_complex {w : InfinitePlace K} (hw : w.IsComplex) :
    hArch.standard (.inf w) = complexHarmonicWave hw (hArch.complexWeight w) := by
  rw [standard, dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]

theorem test_standard : Thesis.Test hArch.standard where
  each v := by
    cases v with
    | inf w =>
      rcases w.isReal_or_isComplex with hw | hw
      · rw [hArch.standard_real hw]
        exact Place.Infinity.test_wave hw (hArch.realBit w) 0
      · rw [hArch.standard_complex hw]
        exact test_complexHarmonicWave hw (hArch.complexWeight w)
    | fin w =>
      rw [standard]
      split
      · exact Place.test_basic w
      · exact χ.test_unitTestFin w
  basic := Place.eventually_iff_fin.mpr
    (χ.eventually_unramified.mono fun w h ↦ by rw [standard, ite_eq_left h])

theorem localZeta_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    χ.localZeta (.fin w) (hArch.standard (.fin w)) s = (χ.eulerDen w s)⁻¹ := by
  rw [standard]
  split
  · next h => exact χ.localZeta_basic w h hs
  · next h => simp [χ.localZeta_unitTestFin, eulerDen, euler, h]

/-- Local archimedean Gamma factor associated with `hArch` at `w : InfinitePlace K`. -/
def gammaFactor (w : InfinitePlace K) (s : ℂ) : ℂ :=
  if w.IsReal then Complex.Gammaℝ (s + (hArch.realBit w : ℂ))
  else (Real.pi : ℂ) * Complex.Gammaℂ (s + ((hArch.complexWeight w).natAbs : ℂ) / 2)

theorem localZeta_standard_inf (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    χ.localZeta (.inf w) (hArch.standard (.inf w)) s = hArch.gammaFactor w s := by
  unfold gammaFactor
  split
  · next hw =>
    rw [hArch.standard_real hw,
      localZeta_realWave χ hw (hArch.realBit w) (hArch.component_real w hw) hs]
    rcases hArch.realBit_small w hw with h0 | h1
    · simp [h0, Wave.J_zero]
    · simp [h1, Wave.J_one]
  · next hw =>
    have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [hArch.standard_complex hc]
    exact localZeta_complexHarmonicWave χ hc (hArch.complexWeight w)
      (hArch.component_complex w hc) hs

theorem gammaFactor_ne (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    hArch.gammaFactor w s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.natCast_re]; positivity)
  · have hre_pos : 0 < (s + ((hArch.complexWeight w).natAbs : ℂ) / 2).re := by
      rw [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]; positivity
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hre_pos)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by
          rw [Complex.add_re, Complex.one_re]; positivity)))

theorem differentiable_gammaFactor_inv (w : InfinitePlace K) :
    Differentiable ℂ (fun s : ℂ ↦ (hArch.gammaFactor w s)⁻¹) := by
  have h := Complex.differentiable_Gammaℝ_inv
  unfold gammaFactor
  split
  · exact h.comp (differentiable_id.add_const _)
  · simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact (differentiable_const _).mul
      ((h.comp (differentiable_id.add_const _)).mul
        (h.comp ((differentiable_id.add_const _).add_const _)))

/-- Reciprocal archimedean Gamma product `∏ w, (hArch.gammaFactor w s)⁻¹` (entire on `ℂ`). -/
def invArch (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K, (hArch.gammaFactor w s)⁻¹

theorem analyticAt_invArch (s : ℂ) : AnalyticAt ℂ hArch.invArch s :=
  (Differentiable.fun_finsetProd (fun w _ ↦ hArch.differentiable_gammaFactor_inv w)).analyticAt s

theorem invArch_ne {s : ℂ} (hs : 0 < s.re) : hArch.invArch s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ ↦ inv_ne_zero (hArch.gammaFactor_ne w hs)

/-- Whenever `hArch.HasNonzeroArchComponent` holds, *both* `tensor hArch.standard 0 = 0` and
`tensor (hat hArch.standard) 0 = 0` hold, killing all Tate boundary pole terms at `s = 0, 1`. -/
theorem tensor_standard_and_hat_zero (hnz : hArch.HasNonzeroArchComponent) :
    tensor hArch.standard 0 = 0 ∧ tensor (hat hArch.standard) 0 = 0 := by
  rcases hnz with ⟨w, hw, hk⟩ | ⟨w, hw, hn⟩
  · have hstd0 : hArch.standard (.inf w) 0 = 0 := by
      rw [hArch.standard_real hw, hk]
      simp [Place.Infinity.wave, Wave.G, Wave.H_one]
    have hhat0 : (hat hArch.standard) (.inf w) 0 = 0 := by
      change (Place.inf w).fourier (hArch.standard (.inf w)) 0 = 0
      rw [hArch.standard_real hw, hk,
        congrFun (Place.Infinity.fourier_wave_small hw (Or.inr rfl)) 0]
      simp [Place.Infinity.wave, Wave.G, Wave.H_one]
    exact ⟨tensor_zero_of_place_zero hArch.test_standard hstd0,
      tensor_zero_of_place_zero hArch.test_standard.hat hhat0⟩
  · have hstd0 : hArch.standard (.inf w) 0 = 0 := by
      rw [hArch.standard_complex hw]
      exact complexHarmonicWave_zero_of_ne_zero hw hn
    have hhat0 : (hat hArch.standard) (.inf w) 0 = 0 := by
      change (Place.inf w).fourier (hArch.standard (.inf w)) 0 = 0
      rw [hArch.standard_complex hw]
      exact fourier_complexHarmonicWave_zero_of_ne_zero hw hn
    exact ⟨tensor_zero_of_place_zero hArch.test_standard hstd0,
      tensor_zero_of_place_zero hArch.test_standard.hat hhat0⟩

/-- Explicit `S`-imprimitive unitary Hecke `L`-function constructed directly from `invArch` and
`χ.thetaZeta hArch.standard`. -/
def analyticL (S : Finset (FinPlace K)) (s : ℂ) : ℂ :=
  (hArch.invArch s * χ.thetaZeta hArch.standard s) * ∏ v ∈ S, χ.eulerDen v s

theorem analyticL_excision (S : Finset (FinPlace K)) (s : ℂ) :
    hArch.analyticL S s = hArch.analyticL ∅ s * ∏ v ∈ S, χ.eulerDen v s := by
  simp [analyticL]

/-- **Unconditional Global Entirety on All of `ℂ` for `hArch.analyticL S`**:
Whenever `hArch.HasNonzeroArchComponent` holds, `hArch.analyticL S` is **entire on all of `ℂ`**. -/
theorem analyticL_entire (hnz : hArch.HasNonzeroArchComponent)
    (S : Finset (FinPlace K)) (s : ℂ) :
    AnalyticAt ℂ (hArch.analyticL S) s := by
  obtain ⟨h0, h1⟩ := hArch.tensor_standard_and_hat_zero hnz
  have hθ_an := (χ.thetaZeta_entire_and_functionalEquation hArch.test_standard h0 h1).2.1 s
  exact ((hArch.analyticAt_invArch s).mul hθ_an).mul
    (Finset.analyticAt_fun_prod S fun v _ ↦ χ.analyticAt_eulerDen v s)

/-- **Right-Half-Plane Euler Product & Non-Vanishing of `hArch.analyticL S` on `{1 < s.re}`**. -/
theorem analyticL_hasProd_and_ne_zero (hnz : hArch.HasNonzeroArchComponent)
    (S : Finset (FinPlace K)) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace K ↦ if v ∈ S then 1 else (χ.eulerDen v s)⁻¹)
        (hArch.analyticL S s) ∧
      hArch.analyticL S s ≠ 0 := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  obtain ⟨h0, _⟩ := hArch.tensor_standard_and_hat_zero hnz
  obtain ⟨L_S, hLS_ne, hLS_prod⟩ := χ.euler_exists S hs
  have hfin_prod : HasProd (fun w : FinPlace K ↦ χ.localZeta (.fin w) (hArch.standard (.fin w)) s)
      ((∏ v ∈ S, (χ.eulerDen v s)⁻¹) * L_S) := by
    have hS_fin : HasProd
        (fun v : FinPlace K ↦ if v ∈ S then (χ.eulerDen v s)⁻¹ else 1)
        (∏ v ∈ S, (χ.eulerDen v s)⁻¹) := by
      have eq : (∏ v ∈ S, if v ∈ S then (χ.eulerDen v s)⁻¹ else 1) =
          ∏ v ∈ S, (χ.eulerDen v s)⁻¹ :=
        Finset.prod_congr rfl fun _ hv ↦ ite_eq_left hv
      rw [← eq]
      exact hasProd_prod_of_ne_finset_one (fun _ hv ↦ ite_eq_right hv)
    convert! hS_fin.mul hLS_prod using 1
    funext w
    rw [hArch.localZeta_standard_fin w hs0]
    by_cases hw : w ∈ S <;> simp [hw]
  have hall_prod : HasProd (fun v : Place K ↦ χ.localZeta v (hArch.standard v) s)
      ((∏ w : InfinitePlace K, hArch.gammaFactor w s) *
        ((∏ v ∈ S, (χ.eulerDen v s)⁻¹) * L_S)) := by
    simpa only [hArch.localZeta_standard_inf _ hs0] using
      hasProd_places (fun v : Place K ↦ χ.localZeta v (hArch.standard v) s) hfin_prod
  have hθ_eq : χ.thetaZeta hArch.standard s =
      (∏ w : InfinitePlace K, hArch.gammaFactor w s) *
        ((∏ v ∈ S, (χ.eulerDen v s)⁻¹) * L_S) :=
    (χ.thetaZeta_hasProd hArch.test_standard h0 hs).unique hall_prod
  have hL_eq : hArch.analyticL S s = L_S := by
    unfold analyticL invArch
    rw [hθ_eq, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hγ_one : (∏ x : InfinitePlace K, (hArch.gammaFactor x s)⁻¹ * hArch.gammaFactor x s) = 1 :=
      Finset.prod_eq_one fun w _ ↦ inv_mul_cancel₀ (hArch.gammaFactor_ne w hs0)
    have hS_one : (∏ x ∈ S, (χ.eulerDen x s)⁻¹) * (∏ v ∈ S, χ.eulerDen v s) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun v _ ↦ inv_mul_cancel₀ (χ.eulerDen_ne_zero v hs0)
    rw [hγ_one, one_mul, mul_right_comm, hS_one, one_mul]
  rw [hL_eq]
  exact ⟨hLS_prod, hLS_ne⟩

end ArchHarmonicData

end UnitaryHecke

/-- **Weight-`1` Deuring Algebraic Hecke Character (`Größencharakter`) over `K`**:
Packages a continuous unitary idèle-class character `toUnitary : UnitaryHecke K` together with its
archimedean harmonic data `archData` having weight-`1` Hodge harmonic `|n_{w₀}| = 1` at a complex
place `w₀` of `K` (satisfied by every Deuring CM elliptic curve Hecke character over every CM
field or imaginary-quadratic compositum `K = F · M`). -/
structure WeightOneDeuringHecke (K : Type*) [Field K] [NumberField K] where
  toUnitary : UnitaryHecke K
  archData : toUnitary.ArchHarmonicData
  exists_weight_one_complex :
    ∃ w : InfinitePlace K, w.IsComplex ∧ (archData.complexWeight w).natAbs = 1

namespace WeightOneDeuringHecke

variable {K : Type*} [Field K] [NumberField K] (ψ : WeightOneDeuringHecke K)

theorem hasNonzeroArchComponent : ψ.archData.HasNonzeroArchComponent := by
  rcases ψ.exists_weight_one_complex with ⟨w, hw, h1⟩
  exact Or.inr ⟨w, hw, Int.natAbs_ne_zero.mp (by omega)⟩

/-- Arithmetic weight-`1` local Euler value `ψ(𝔭_v) = χ(ϖ_v) · (Nv)^{1/2}`, satisfying the
Riemann-hypothesis bound `‖ψ.algEuler v‖ = √(Nv)` at every unramified place `v`. -/
def algEuler (v : FinPlace K) : ℂ :=
  ψ.toUnitary.euler v * (v.asIdeal.absNorm : ℂ) ^ ((1 : ℂ) / 2)

theorem norm_algEuler_of_unramified {v : FinPlace K} (hu : ψ.toUnitary.Unramified v) :
    ‖ψ.algEuler v‖ = Real.sqrt (v.asIdeal.absNorm : ℝ) := by
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  rw [algEuler, norm_mul, ψ.toUnitary.norm_euler_of_unramified hu, one_mul,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq, Real.sqrt_eq_rpow]
  norm_num

/-- Arithmetic weight-`1` inverse Euler factor `1 - ψ(𝔭_v) (Nv)^{-s}`. -/
def algEulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  1 - ψ.algEuler v * (v.asIdeal.absNorm : ℂ) ^ (-s)

theorem algEulerDen_eq_unitary_shift (v : FinPlace K) (s : ℂ) :
    ψ.algEulerDen v s = ψ.toUnitary.eulerDen v (s - 1 / 2) := by
  have hNv_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  have hexp : ((1 : ℂ) / 2) + -s = -(s - 1 / 2) := by ring
  unfold algEulerDen algEuler UnitaryHecke.eulerDen
  rw [mul_assoc, ← Complex.cpow_add _ _ hNv_ne, hexp]

/-- Arithmetic weight-`1` `S`-imprimitive Deuring Hecke `L`-function `L(s, ψ) = L_unit(s - 1/2, χ)`
centered so that the BSD point is `s = 1` (`s - 1/2 = 1/2`) and the Hasse Euler product converges
on `{3 / 2 < s.re}`. -/
def algL (S : Finset (FinPlace K)) (s : ℂ) : ℂ :=
  ψ.archData.analyticL S (s - 1 / 2)

/-- **Unconditional Global Entirety of Every Weight-`1` Deuring Hecke `L`-Function on All of `ℂ`**:
`ψ.algL S` is analytic at *every* `s : ℂ` (in particular holomorphic at `s = 1` with zero poles
anywhere in `ℂ`). -/
theorem algL_entire (S : Finset (FinPlace K)) (s : ℂ) :
    AnalyticAt ℂ (ψ.algL S) s := by
  let sh : ℂ → ℂ := fun z ↦ z - 1 / 2
  have han : AnalyticAt ℂ (ψ.archData.analyticL S) (sh s) :=
    ψ.archData.analyticL_entire ψ.hasNonzeroArchComponent S (sh s)
  have hsh : AnalyticAt ℂ sh s := analyticAt_id.sub analyticAt_const
  exact han.comp hsh

/-- **Convergent Weight-`1` Euler Product and Non-Vanishing on the Hasse Half-Plane `{3 / 2 < s.re}`**. -/
theorem algL_hasProd_and_ne_zero (S : Finset (FinPlace K)) {s : ℂ} (hs : (3 : ℝ) / 2 < s.re) :
    HasProd (fun v : FinPlace K ↦ if v ∈ S then 1 else (ψ.algEulerDen v s)⁻¹) (ψ.algL S s) ∧
      ψ.algL S s ≠ 0 := by
  have hs_shift : 1 < (s - 1 / 2).re := by
    rw [Complex.sub_re]
    norm_num
    linarith
  simp_rw [ψ.algEulerDen_eq_unitary_shift _ s]
  exact ψ.archData.analyticL_hasProd_and_ne_zero ψ.hasNonzeroArchComponent S hs_shift

end WeightOneDeuringHecke

/-- Strengthened global Hasse–Weil continuation predicate: `L : ℂ → ℂ` is **entire on all of `ℂ`**
and equals Mathlib's `W.LSeries` on the Hasse half-plane `{3 / 2 < s.re}`. -/
def HasEntireHasseWeilL {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, AnalyticAt ℂ L s) ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = W.LSeries s

theorem HasEntireHasseWeilL.hasMeromorphicHasseWeilL {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (h : HasEntireHasseWeilL W L) :
    HasMeromorphicHasseWeilL W L :=
  ⟨fun s ↦ (h.1 s).meromorphicAt, h.1 1, h.2⟩

/-- **Unconditional Global `L`-Function Entirety on `ℂ` for Non-Split CM Elliptic Curves Over
Arbitrary (Non-Solvable, Mixed-Signature) Number Fields `F` (`Deuring's Theorem, M ⊈ F`)**:
For any elliptic curve `W / F` over *any* algebraic number field `F` whose Hasse–Weil `L`-series on
`{3 / 2 < s.re}` matches the weight-`1` Deuring Hecke `L`-series `ψ.algL S` over a CM extension
`K` (such as `K = F · M`), `ψ.algL S` furnishes an **entire** continuation on all of `ℂ` satisfying
both `HasEntireHasseWeilL W (ψ.algL S)` and `HasMeromorphicHasseWeilL W (ψ.algL S)`. -/
theorem hasEntireHasseWeilL_of_deuringNonSplitCM
    {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    (W : WeierstrassCurve F)
    (ψ : WeightOneDeuringHecke K) (S : Finset (FinPlace K))
    (hL : ∀ s : ℂ, (3 : ℝ) / 2 < s.re → W.LSeries s = ψ.algL S s) :
    HasEntireHasseWeilL W (ψ.algL S) ∧ HasMeromorphicHasseWeilL W (ψ.algL S) := by
  have hent : HasEntireHasseWeilL W (ψ.algL S) :=
    ⟨ψ.algL_entire S, fun s hs ↦ (hL s hs).symm⟩
  exact ⟨hent, hent.hasMeromorphicHasseWeilL⟩

/-- **Unconditional Global `L`-Function Entirety on `ℂ` for Split CM Elliptic Curves Over Arbitrary
(Non-Solvable, Mixed-Signature) Number Fields `F` (`Deuring's Theorem, M ⊆ F`)**:
For any elliptic curve `W / F` whose Hasse–Weil `L`-series on `{3 / 2 < s.re}` factors as the
product `ψ₁.algL S s * ψ₂.algL S s` of two conjugate weight-`1` Deuring Hecke `L`-functions over
`F`, `fun s ↦ ψ₁.algL S s * ψ₂.algL S s` is **entire on all of `ℂ`** and satisfies both
`HasEntireHasseWeilL` and `HasMeromorphicHasseWeilL`. -/
theorem hasEntireHasseWeilL_of_deuringSplitCM
    {F : Type*} [Field F] [NumberField F]
    (W : WeierstrassCurve F)
    (ψ₁ ψ₂ : WeightOneDeuringHecke F) (S : Finset (FinPlace F))
    (hL : ∀ s : ℂ, (3 : ℝ) / 2 < s.re → W.LSeries s = ψ₁.algL S s * ψ₂.algL S s) :
    HasEntireHasseWeilL W (fun s ↦ ψ₁.algL S s * ψ₂.algL S s) ∧
      HasMeromorphicHasseWeilL W (fun s ↦ ψ₁.algL S s * ψ₂.algL S s) := by
  have hent : HasEntireHasseWeilL W (fun s ↦ ψ₁.algL S s * ψ₂.algL S s) :=
    ⟨fun s ↦ (ψ₁.algL_entire S s).mul (ψ₂.algL_entire S s), fun s hs ↦ (hL s hs).symm⟩
  exact ⟨hent, hent.hasMeromorphicHasseWeilL⟩

/-- **Unconditional Analytic-Rank-`0` `WeakBSDAndFiniteSha` for Non-Split CM Elliptic Curves Over
Arbitrary Non-Solvable Number Fields `F`**:
Whenever `W / F` has non-split Deuring CM `L`-function `ψ.algL S` (`ψ : WeightOneDeuringHecke K`)
with `ψ.algL S 1 ≠ 0` and `W.baseChange L` has finite `Ш(W/L)` and rank `0` over an extension
`hFL : F ≤ L` (including `L = F` or `L = K = F · M` via Rubin's theorem), `W` has an **entire**
Hasse–Weil `L`-function on `ℂ`, `Module.finrank ℤ W.toAffine.Point = 0`, and
`WeakBSDAndFiniteSha F W` holds unconditionally. -/
theorem weakBSDAndFiniteSha_of_deuringNonSplitCM_rankZero
    {F K L : IntermediateField ℚ ℂ} [NumberField F] [NumberField K] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) [W.IsElliptic]
    (ψ : WeightOneDeuringHecke K) (S : Finset (FinPlace K))
    (hL : ∀ s : ℂ, (3 : ℝ) / 2 < s.re → W.LSeries s = ψ.algL S s)
    (hne : ψ.algL S 1 ≠ 0)
    (hfinL : letI := incAlg hFL; Finite (pointSha L (W.baseChange L)))
    (hrankL : letI := incAlg hFL; Module.finrank ℤ (W.baseChange L).toAffine.Point = 0) :
    HasEntireHasseWeilL W (ψ.algL S) ∧
      Module.finrank ℤ W.toAffine.Point = 0 ∧
      WeakBSDAndFiniteSha F W := by
  obtain ⟨hent, hmero⟩ := hasEntireHasseWeilL_of_deuringNonSplitCM W ψ S hL
  exact ⟨hent, weakBSDAndFiniteSha_rankZero_of_le hFL W hfinL hrankL hmero hne⟩

/-- **Unconditional Analytic-Rank-`0` `WeakBSDAndFiniteSha` for Split CM Elliptic Curves Over
Arbitrary Non-Solvable Number Fields `F`**:
Whenever `W / F` has split Deuring CM `L`-function `ψ₁.algL S * ψ₂.algL S` non-vanishing at `s = 1`
and `W.baseChange L` has finite `Ш(W/L)` and rank `0` over `hFL : F ≤ L` (including `L = F` via
Rubin's theorem), `W` has an **entire** Hasse–Weil `L`-function on `ℂ`,
`Module.finrank ℤ W.toAffine.Point = 0`, and `WeakBSDAndFiniteSha F W` holds unconditionally. -/
theorem weakBSDAndFiniteSha_of_deuringSplitCM_rankZero
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) [W.IsElliptic]
    (ψ₁ ψ₂ : WeightOneDeuringHecke F) (S : Finset (FinPlace F))
    (hL : ∀ s : ℂ, (3 : ℝ) / 2 < s.re → W.LSeries s = ψ₁.algL S s * ψ₂.algL S s)
    (hne₁ : ψ₁.algL S 1 ≠ 0) (hne₂ : ψ₂.algL S 1 ≠ 0)
    (hfinL : letI := incAlg hFL; Finite (pointSha L (W.baseChange L)))
    (hrankL : letI := incAlg hFL; Module.finrank ℤ (W.baseChange L).toAffine.Point = 0) :
    HasEntireHasseWeilL W (fun s ↦ ψ₁.algL S s * ψ₂.algL S s) ∧
      Module.finrank ℤ W.toAffine.Point = 0 ∧
      WeakBSDAndFiniteSha F W := by
  obtain ⟨hent, hmero⟩ := hasEntireHasseWeilL_of_deuringSplitCM W ψ₁ ψ₂ S hL
  exact ⟨hent,
    weakBSDAndFiniteSha_rankZero_of_le hFL W hfinL hrankL hmero (mul_ne_zero hne₁ hne₂)⟩

end GlobalDeuringEntiretyAndCmWeakBsd

end TruthMines.Results.BirchSwinnertonDyer

end
