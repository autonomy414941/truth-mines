module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.Infinity
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
public import TruthMines.Core.NumberTheory.Arith.SUnitDirichlet
public import TruthMines.Core.NumberTheory.Arith.Thesis.FourierSeries
public import TruthMines.Core.NumberTheory.Arith.Thesis.Growth
public import TruthMines.Core.NumberTheory.Arith.Thesis.Measure
public import TruthMines.AnisotropicToricMPoints.Defs

/-!
# Adelic Toric Structure, Northcott Finiteness, Cocompact Spherical Quotient, and Poisson Summation

For a smooth complete `Gal(E/K)`-equivariant toric compactification `X_Σ` of a positive-dimensional
`K`-anisotropic algebraic torus `T` (`IsAnisotropicTorus ρ`, `M^G = {0}`), this module establishes:

1. **Character lattice basis, log-anticanonical coercivity, and Northcott finiteness**:
   Every maximal cone `τ₀ ∈ Σ(d)` gives an explicit `ℤ`-linear equivalence `M ≃ₗ[ℤ] (τ₀ → ℤ)`.
   The log-anticanonical support function `fanLogAnticanonical Σ m` dominates every character
   evaluation `|x(μ)|`, bounding `Adele.height` on every coordinate of `T(K)` and proving
   polynomial inverse-height summability (`summable_logAnticanonicalHeight_inv_pow`) and Northcott
   finiteness (`finite_logAnticanonicalHeight_le`).
2. **Spherical locally compact abelian quotient `SphericalToricGroup = V_∞ × D_fin`**:
   Both `logAnticanonicalHeight Σ m` and `IsToricMPoint Σ M_mult S` depend only on the
   `Gal(E/K)`-equivariant archimedean logarithmic coordinates `V_∞` and finite valuation
   cocharacters `D_fin`. On `T(K)`, the spherical projection has finite torsion kernel
   (`finite_ker_torusToSpherical`) and discrete cocompact lattice image (`CompactSpace` of the
   quotient, proved from `IsAnisotropicTorus ρ` via the norm-`1` idèle class group of `E`).
3. **Adelic toric Poisson summation (`anisotropic_toric_poisson_zeta`)**:
   Applies `Thesis.quotient_series` on `SphericalToricGroup` to express the quasi-Campana height
   zeta series `∑'_{t ∈ T(K) ∩ 𝓜} H_{Σ, m}(t)^{-s}` as an absolutely convergent sum of global
   Fourier transforms over the discrete Pontryagin dual of `SphericalToricGroup ⧸ sphericalLattice`.
-/

open Filter Finset Function MeasureTheory NumberField
open scoped Classical BigOperators Topology ENNReal
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.AnisotropicToricMPoints

/-! ## 1. Group Structure on `T(K)`, Character Cone Basis, Coercivity, and Northcott Finiteness -/

section LatticeAndNorthcott

instance instZeroTorusPoint {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} : Zero (TorusPoint K E M ρ) where
  zero :=
    { toHom := 0
      galois_equivariant := fun σ _ => by
        change (1 : E) = σ (1 : E)
        exact (map_one σ).symm }

instance instAddTorusPoint {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} : Add (TorusPoint K E M ρ) where
  add t₁ t₂ :=
    { toHom := t₁.toHom + t₂.toHom
      galois_equivariant := fun σ μ => by
        simp only [AddMonoidHom.add_apply, toMul_add, Units.val_mul,
          t₁.galois_equivariant, t₂.galois_equivariant, map_mul] }

instance instNegTorusPoint {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} : Neg (TorusPoint K E M ρ) where
  neg t :=
    { toHom := -t.toHom
      galois_equivariant := fun σ μ => by
        simp only [AddMonoidHom.neg_apply, toMul_neg, Units.val_inv_eq_inv_val,
          t.galois_equivariant, map_inv₀] }

instance instSubTorusPoint {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} : Sub (TorusPoint K E M ρ) where
  sub t₁ t₂ := t₁ + -t₂

instance instNSMulTorusPoint {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} : SMul ℕ (TorusPoint K E M ρ) where
  smul n t :=
    { toHom := n • t.toHom
      galois_equivariant := fun σ μ => by
        simp only [AddMonoidHom.nsmul_apply, toMul_nsmul, Units.val_pow_eq_pow_val,
          t.galois_equivariant, map_pow] }

instance instZSMulTorusPoint {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} : SMul ℤ (TorusPoint K E M ρ) where
  smul n t :=
    { toHom := n • t.toHom
      galois_equivariant := fun σ μ => by
        simp only [AddMonoidHom.zsmul_apply, toMul_zsmul, Units.val_zpow_eq_zpow_val,
          t.galois_equivariant, map_zpow₀] }

instance instAddCommGroupTorusPoint {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} : AddCommGroup (TorusPoint K E M ρ) :=
  Function.Injective.addCommGroup TorusPoint.toHom
    (fun _ _ h => TorusPoint.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun a b => (sub_eq_add_neg a.toHom b.toHom).symm) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp]
lemma torusPoint_add_toHom {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (t₁ t₂ : TorusPoint K E M ρ) :
    (t₁ + t₂).toHom = t₁.toHom + t₂.toHom := rfl

/-- Chosen reference maximal cone `τ₀ ∈ Σ.maxCones`. -/
def baseCone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Finset R :=
  fan.nonempty_maxCones.choose

lemma baseCone_mem {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    baseCone fan ∈ fan.maxCones :=
  fan.nonempty_maxCones.choose_spec

lemma sum_galois_char_eq_zero {K E M : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) (μ : M) :
    ∑ σ : Gal(E/K), ρ σ μ = 0 := by
  apply h_aniso
  intro τ
  rw [map_sum]
  have hmul : ∀ σ : Gal(E/K), ρ τ (ρ σ μ) = ρ (τ * σ) μ := fun σ => by
    change ((ρ τ * ρ σ) μ) = ρ (τ * σ) μ
    rw [← map_mul]
  simp_rw [hmul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ)
    (fun σ => ρ (τ * σ) μ) (fun σ => ρ σ μ) (fun _ => rfl)

@[simp]
lemma fanLogAnticanonical_zero {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) :
    fanLogAnticanonical fan m 0 = 0 := by
  rw [fanLogAnticanonical_eq_of_mem_cone fan m 0 (baseCone_mem fan) (fun _ _ => le_rfl)]
  simp

lemma fanLogAnticanonical_nonneg {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (x : M →+ ℝ) :
    0 ≤ fanLogAnticanonical fan m x := by
  unfold fanLogAnticanonical
  refine Finset.sum_nonneg fun i hi => ?_
  have hmi : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hm_pos i))
  exact mul_nonneg (one_div_nonneg.mpr hmi.le)
    ((fan.fan_complete x).choose_spec.choose_spec i hi)

/-- Explicit positive integer constant `C(Σ, m, μ)` such that `|x(μ)| ≤ C(Σ, m, μ) · ϕ_{Σ, m}(x)`
for all `x ∈ N_ℝ`. -/
def charBoundConst {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (μ : M) : ℕ :=
  (univ.sup m) * (∑ i : R, (fan.rayGen i μ).natAbs) + 1

private lemma abs_eval_le_fanLogAnticanonical {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (μ : M) (x : M →+ ℝ) :
    |x μ| ≤ (charBoundConst fan m μ : ℝ) * fanLogAnticanonical fan m x := by
  let τ := (fan.fan_complete x).choose
  let hτ := (fan.fan_complete x).choose_spec.choose
  have hx : ∀ i ∈ τ, 0 ≤ x (fan.dualChar τ hτ i) :=
    (fan.fan_complete x).choose_spec.choose_spec
  have hphi : fanLogAnticanonical fan m x =
      ∑ i ∈ τ, (1 / (m i : ℝ)) * x (fan.dualChar τ hτ i) := rfl
  have hphi_nn : 0 ≤ fanLogAnticanonical fan m x := fanLogAnticanonical_nonneg fan hm_pos x
  conv_lhs => rw [fan.smooth_span hτ μ, map_sum]
  have hM_ge : ∀ i : R, m i ≤ univ.sup m := fun i => Finset.le_sup (mem_univ i)
  have hterm_le : ∀ i ∈ τ,
      |x ((fan.rayGen i μ) • fan.dualChar τ hτ i)| ≤
        ((fan.rayGen i μ).natAbs : ℝ) *
          (((univ.sup m : ℕ) : ℝ) * ((1 / (m i : ℝ)) * x (fan.dualChar τ hτ i))) := by
    intro i hi
    rw [map_zsmul, zsmul_eq_mul, abs_mul, abs_of_nonneg (hx i hi)]
    have habs : |(fan.rayGen i μ : ℝ)| = ((fan.rayGen i μ).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    have hmi_pos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hm_pos i))
    have hsup_ge : (1 : ℝ) ≤ ((univ.sup m : ℕ) : ℝ) * (1 / (m i : ℝ)) := by
      rw [mul_one_div, one_le_div hmi_pos]
      exact_mod_cast hM_ge i
    have hcoord : x (fan.dualChar τ hτ i) ≤
        ((univ.sup m : ℕ) : ℝ) * ((1 / (m i : ℝ)) * x (fan.dualChar τ hτ i)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (hx i hi) hsup_ge
    exact mul_le_mul_of_nonneg_left hcoord (Nat.cast_nonneg _)
  have hA_le : ∀ i ∈ τ,
      ((fan.rayGen i μ).natAbs : ℝ) ≤ ((∑ j : R, (fan.rayGen j μ).natAbs : ℕ) : ℝ) := by
    intro i _
    have hnat : (fan.rayGen i μ).natAbs ≤ ∑ j : R, (fan.rayGen j μ).natAbs :=
      Finset.single_le_sum (f := fun j => (fan.rayGen j μ).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact_mod_cast hnat
  calc
    |∑ i ∈ τ, x ((fan.rayGen i μ) • fan.dualChar τ hτ i)|
      ≤ ∑ i ∈ τ, |x ((fan.rayGen i μ) • fan.dualChar τ hτ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ τ, ((fan.rayGen i μ).natAbs : ℝ) *
          (((univ.sup m : ℕ) : ℝ) * ((1 / (m i : ℝ)) * x (fan.dualChar τ hτ i))) :=
        Finset.sum_le_sum hterm_le
    _ ≤ ∑ i ∈ τ, ((∑ j : R, (fan.rayGen j μ).natAbs : ℕ) : ℝ) *
          (((univ.sup m : ℕ) : ℝ) * ((1 / (m i : ℝ)) * x (fan.dualChar τ hτ i))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hmi_pos : (0 : ℝ) < (m i : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hm_pos i))
        have hnn : 0 ≤ ((univ.sup m : ℕ) : ℝ) * ((1 / (m i : ℝ)) * x (fan.dualChar τ hτ i)) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (one_div_nonneg.mpr hmi_pos.le) (hx i hi))
        exact mul_le_mul_of_nonneg_right (hA_le i hi) hnn
    _ = ((∑ j : R, (fan.rayGen j μ).natAbs : ℕ) : ℝ) * ((univ.sup m : ℕ) : ℝ) *
          fanLogAnticanonical fan m x := by
        rw [hphi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (charBoundConst fan m μ : ℝ) * fanLogAnticanonical fan m x := by
        refine mul_le_mul_of_nonneg_right ?_ hphi_nn
        unfold charBoundConst
        push_cast
        linarith

private lemma eventually_torusPlaceLog_eq_zero {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (t : TorusPoint K E M ρ) :
    ∀ᶠ w : Place E in cofinite, torusPlaceLog t w = 0 := by
  have hev_elem : ∀ i : ↥(baseCone fan),
      ∀ᶠ w : Place E in cofinite,
        w.abv ((Additive.toMul
          (t.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) : Eˣ) : E) = 1 := by
    intro i
    let u : Eˣ := Additive.toMul (t.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1))
    filter_upwards [(Idele.diag u).eventually_norm_eq] with w hw
    rw [Idele.diag_apply_val, Place.norm_algebraMap] at hw
    exact hw
  have hall : ∀ᶠ w : Place E in cofinite, ∀ i : ↥(baseCone fan),
      w.abv ((Additive.toMul
        (t.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) : Eˣ) : E) = 1 :=
    eventually_all.mpr hev_elem
  filter_upwards [hall] with w hw
  ext μ
  change torusPlaceLog t w μ = 0
  rw [fan.smooth_span (baseCone_mem fan) μ, map_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zsmul]
  have h0 : torusPlaceLog t w (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) = 0 := by
    change -(w.deg : ℝ) * Real.log (w.abv _) = 0
    rw [hw i, Real.log_one, mul_zero]
  rw [h0, smul_zero]

private lemma hasFiniteSupport_fanLogAnticanonical_torusPlaceLog {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (t : TorusPoint K E M ρ) :
    Function.HasFiniteSupport
      (fun w : Place E => fanLogAnticanonical fan m (torusPlaceLog t w)) := by
  change ∀ᶠ w : Place E in cofinite, fanLogAnticanonical fan m (torusPlaceLog t w) = 0
  filter_upwards [eventually_torusPlaceLog_eq_zero fan t] with w hw
  rw [hw, fanLogAnticanonical_zero]

lemma one_le_logAnticanonicalHeight {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (t : TorusPoint K E M ρ) :
    1 ≤ logAnticanonicalHeight fan m t := by
  unfold logAnticanonicalHeight
  rw [Real.one_le_exp_iff]
  have hfin := hasFiniteSupport_fanLogAnticanonical_torusPlaceLog fan m t
  rw [finsum_eq_sum _ hfin]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
  exact fanLogAnticanonical_nonneg fan hm_pos (torusPlaceLog t w)

lemma logAnticanonicalHeight_pos {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (t : TorusPoint K E M ρ) :
    0 < logAnticanonicalHeight fan m t :=
  zero_lt_one.trans_le (one_le_logAnticanonicalHeight fan hm_pos t)

private lemma adeleHeight_eval_le_pow_logAnticanonicalHeight {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (t : TorusPoint K E M ρ) (μ : M) :
    Adele.height (algebraMap E (Adele E) ((Additive.toMul (t.toHom μ) : Eˣ) : E)) ≤
      (logAnticanonicalHeight fan m t) ^
        (Module.finrank K E * charBoundConst fan m μ) := by
  let z : E := ((Additive.toMul (t.toHom μ) : Eˣ) : E)
  have hz_ne : z ≠ 0 := Units.ne_zero _
  let aE : Adele E := algebraMap E (Adele E) z
  have hfin_a := Adele.finite_height aE
  have hfin_t := hasFiniteSupport_fanLogAnticanonical_torusPlaceLog fan m t
  let S_places : Finset (Place E) := hfin_a.toFinset ∪ hfin_t.toFinset
  have ha_prod : Adele.height aE =
      ∏ w ∈ S_places, max (1 : ℝ) (Place.moduleCharacter w (aE w)) := by
    unfold Adele.height
    exact finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
      Finset.mem_union_left _ (hfin_a.mem_toFinset.mpr hw)
  have ht_sum : (∑ᶠ w : Place E, fanLogAnticanonical fan m (torusPlaceLog t w)) =
      ∑ w ∈ S_places, fanLogAnticanonical fan m (torusPlaceLog t w) :=
    finsum_eq_sum_of_support_subset _ fun w hw =>
      Finset.mem_union_right _ (hfin_t.mem_toFinset.mpr hw)
  have hd_pos : (0 : ℝ) < (Module.finrank K E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hrhs :
      (logAnticanonicalHeight fan m t) ^
          (Module.finrank K E * charBoundConst fan m μ) =
        ∏ w ∈ S_places,
          Real.exp ((charBoundConst fan m μ : ℝ) *
            fanLogAnticanonical fan m (torusPlaceLog t w)) := by
    unfold logAnticanonicalHeight
    rw [ht_sum, ← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hd_ne : (Module.finrank K E : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]
  rw [ha_prod, hrhs]
  gcongr with w _
  have haw : Place.moduleCharacter w (aE w) = (w.abv z) ^ w.deg := by
    change ‖(algebraMap E w.Completion z)‖ ^ w.deg = (w.abv z) ^ w.deg
    rw [Place.norm_algebraMap]
  rw [haw]
  have hphi_nn := fanLogAnticanonical_nonneg fan hm_pos (torusPlaceLog t w)
  have h1_le : (1 : ℝ) ≤
      Real.exp ((charBoundConst fan m μ : ℝ) *
        fanLogAnticanonical fan m (torusPlaceLog t w)) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hphi_nn)
  refine max_le h1_le ?_
  have habv_pos : 0 < w.abv z := w.abv.pos hz_ne
  have hpow_exp : (w.abv z) ^ w.deg = Real.exp ((w.deg : ℝ) * Real.log (w.abv z)) := by
    rw [← Real.exp_log (pow_pos habv_pos w.deg), Real.log_pow]
  rw [hpow_exp, Real.exp_le_exp]
  have hneg : (w.deg : ℝ) * Real.log (w.abv z) = -torusPlaceLog t w μ := by
    change (w.deg : ℝ) * Real.log (w.abv z) = -(-(w.deg : ℝ) * Real.log (w.abv z))
    ring
  rw [hneg]
  exact (neg_le_abs _).trans (abs_eval_le_fanLogAnticanonical fan hm_pos μ (torusPlaceLog t w))

private lemma summable_pi_prod_toric {α β : Type*} [Fintype α] {f : β → ℝ}
    (hf0 : ∀ b, 0 ≤ f b) (hf : Summable f) :
    Summable (fun x : α → β => ∏ a : α, f (x a)) := by
  refine summable_of_sum_le (c := (∑' b : β, f b) ^ Fintype.card α)
    (fun x => prod_nonneg fun a _ => hf0 (x a)) fun s => ?_
  let T : Finset β := s.biUnion fun x => univ.image x
  have hsT : s ⊆ Fintype.piFinset (fun _ : α => T) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro a
    exact mem_biUnion.mpr ⟨x, hx, mem_image_of_mem x (mem_univ a)⟩
  calc
    ∑ x ∈ s, ∏ a : α, f (x a) ≤
        ∑ x ∈ Fintype.piFinset (fun _ : α => T), ∏ a : α, f (x a) :=
      sum_le_sum_of_subset_of_nonneg hsT fun x _ _ => prod_nonneg fun a _ => hf0 (x a)
    _ = ∏ _ : α, ∑ b ∈ T, f b := (prod_univ_sum (fun _ : α => T) (fun _ b => f b)).symm
    _ ≤ ∏ _ : α, ∑' b : β, f b := by
      gcongr
      · exact fun _ _ => sum_nonneg fun b _ => hf0 b
      · exact hf.sum_le_tsum T fun b _ => hf0 b
    _ = (∑' b : β, f b) ^ Fintype.card α := by
      rw [prod_const, card_univ]

/-- Exponent `A_N ≥ 1` for polynomial inverse-height summability on `T(K)`. -/
def northcottSummableExp {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) : ℕ :=
  3 * Module.finrank K E *
    (∑ i : ↥(baseCone fan),
      charBoundConst fan m (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) + 1

/-- Polynomial inverse-height summability on `T(K)` for `logAnticanonicalHeight Σ m`. -/
theorem summable_logAnticanonicalHeight_inv_pow {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) :
    Summable (fun t : TorusPoint K E M ρ =>
      (logAnticanonicalHeight fan m t ^ northcottSummableExp fan m)⁻¹) := by
  let coordMap : TorusPoint K E M ρ → (↥(baseCone fan) → E) :=
    fun t i => ((Additive.toMul
      (t.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) : Eˣ) : E)
  have hcoord_inj : Function.Injective coordMap := by
    intro t₁ t₂ heq
    apply TorusPoint.ext
    apply AddMonoidHom.ext
    intro μ
    rw [fan.smooth_span (baseCone_mem fan) μ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, map_zsmul]
    have hi_eq : t₁.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i) =
        t₂.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i) :=
      _root_.Equiv.injective Additive.toMul (Units.ext (congrFun heq ⟨i, hi⟩))
    rw [hi_eq]
  let gfn : E → ℝ := fun x => Adele.decay (algebraMap E (Adele E) x)
  have hpi : Summable (fun φ : ↥(baseCone fan) → E => ∏ i : ↥(baseCone fan), gfn (φ i)) :=
    summable_pi_prod_toric (fun _ => Adele.decay_nonneg _) (Adele.summable_decay E)
  have hcomp := hpi.comp_injective hcoord_inj
  refine .of_nonneg_of_le
    (fun t => inv_nonneg.mpr (pow_nonneg (logAnticanonicalHeight_pos fan hm_pos t).le _))
    (fun t => ?_) hcomp
  dsimp only [Function.comp_apply, gfn, coordMap]
  have h1_le := one_le_logAnticanonicalHeight fan hm_pos t
  have hpos := logAnticanonicalHeight_pos fan hm_pos t
  have hprod_ge :
      (∏ i : ↥(baseCone fan),
        (logAnticanonicalHeight fan m t ^
          (3 * (Module.finrank K E *
            charBoundConst fan m (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1))))⁻¹) ≤
        ∏ i : ↥(baseCone fan),
          Adele.decay (algebraMap E (Adele E)
            ((Additive.toMul
              (t.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) : Eˣ) : E)) := by
    gcongr with i _
    unfold Adele.decay
    rw [pow_mul']
    have had := adeleHeight_eval_le_pow_logAnticanonicalHeight fan hm_pos t
      (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)
    have hha_pos := (algebraMap E (Adele E)
      ((Additive.toMul
        (t.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) : Eˣ) : E)).height_pos
    exact inv_anti₀ (pow_pos hha_pos 3) (pow_le_pow_left₀ hha_pos.le had 3)
  refine le_trans ?_ hprod_ge
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  refine inv_anti₀ (pow_pos hpos _) (pow_le_pow_right₀ h1_le ?_)
  unfold northcottSummableExp
  have hsum_eq :
      ∑ i : ↥(baseCone fan),
          3 * (Module.finrank K E *
            charBoundConst fan m (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) =
        3 * Module.finrank K E *
          ∑ i : ↥(baseCone fan),
            charBoundConst fan m (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  omega

/-- **Northcott Finiteness for `logAnticanonicalHeight Σ m` on `T(K)`**:
for every height bound `B : ℝ`, there are only finitely many `K`-rational torus points
`t ∈ T(K)` of Batyrev–Tschinkel log-anticanonical height at most `B`. -/
theorem finite_logAnticanonicalHeight_le {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (B : ℝ) :
    {t : TorusPoint K E M ρ | logAnticanonicalHeight fan m t ≤ B}.Finite := by
  by_cases hB : B < 1
  · refine Set.finite_empty.subset fun t ht => ?_
    exact (not_lt_of_ge (one_le_logAnticanonicalHeight fan hm_pos t) (ht.trans_lt hB)).elim
  · have hB1 : 1 ≤ B := not_lt.mp hB
    have hB_pos : 0 < B := zero_lt_one.trans_le hB1
    let N := northcottSummableExp fan m
    have hc_pos : 0 < (B ^ N)⁻¹ := inv_pos.mpr (pow_pos hB_pos N)
    have hev := (summable_logAnticanonicalHeight_inv_pow fan hm_pos).tendsto_cofinite_zero.eventually
      (gt_mem_nhds hc_pos)
    refine (show {t : TorusPoint K E M ρ |
        ¬ (logAnticanonicalHeight fan m t ^ N)⁻¹ < (B ^ N)⁻¹}.Finite from
      eventually_cofinite.mp hev).subset ?_
    intro t ht
    change ¬ (logAnticanonicalHeight fan m t ^ N)⁻¹ < (B ^ N)⁻¹
    rw [not_lt]
    have hpos := logAnticanonicalHeight_pos fan hm_pos t
    exact inv_anti₀ (pow_pos hpos N) (pow_le_pow_left₀ hpos.le ht N)

end LatticeAndNorthcott

/-! ## 2A. Compactness of the Norm-`1` Idèle Class Group `IdeleNormOne E ⧸ Eˣ` -/

section NormOneIdeleCompactness

/-- Subgroup `𝕀_E^1 = ker(Idele.moduleCharacter) ≤ Idele E` of norm-`1` idèles of `E`. -/
def IdeleNormOne (E : Type*) [Field E] [NumberField E] : Subgroup (Idele E) :=
  (Idele.moduleCharacter (K := E)).ker

private lemma isClosed_ideleNormOne (E : Type*) [Field E] [NumberField E] :
    IsClosed (IdeleNormOne E : Set (Idele E)) :=
  isClosed_eq Idele.continuous_moduleCharacter continuous_const

/-- Principal norm-`1` idèle embedding `Eˣ →* IdeleNormOne E`. -/
def diagNormOne (E : Type*) [Field E] [NumberField E] : Eˣ →* IdeleNormOne E where
  toFun α := ⟨Idele.diag α, Idele.moduleCharacter_diag α⟩
  map_one' := Subtype.ext (map_one (Idele.diag (K := E)))
  map_mul' α β := Subtype.ext (map_mul (Idele.diag (K := E)) α β)

lemma diagNormOne_injective (E : Type*) [Field E] [NumberField E] :
    Function.Injective (diagNormOne E) := by
  intro α β h
  exact Idele.diag_injective (congrArg Subtype.val h)

/-- Principal subgroup `Eˣ ≤ IdeleNormOne E`. -/
def principalNormOne (E : Type*) [Field E] [NumberField E] : Subgroup (IdeleNormOne E) :=
  (diagNormOne E).range

instance discreteTopology_principalNormOne (E : Type*) [Field E] [NumberField E] :
    DiscreteTopology (principalNormOne E) := by
  let emb : principalNormOne E → (Idele.diag (K := E)).range :=
    fun x => ⟨x.1.1, by rcases x.2 with ⟨α, hα⟩; exact ⟨α, congrArg Subtype.val hα⟩⟩
  have hemb_cont : Continuous emb :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (Idele.diag (K := E)).range => z.1) h))
  apply discreteTopology_of_isOpen_singleton_one
  rw [← Set.preimage_image_eq ({1} : Set (principalNormOne E)) hemb_inj]
  exact (isOpen_discrete _).preimage hemb_cont

private lemma idele_moduleCharacter_smul {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] (σ : Gal(E/K)) (x : Idele E) :
    Idele.moduleCharacter (σ • x) = Idele.moduleCharacter x := by
  rw [Idele.moduleCharacter_def, Idele.moduleCharacter_def]
  let e : Place E ≃ Place E := MulAction.toPerm σ
  have hfin1 := Idele.finite_moduleCharacter x
  have hfin2 := Idele.finite_moduleCharacter (σ • x)
  let S₁ : Finset (Place E) := hfin1.toFinset ∪ hfin2.toFinset.map e.symm.toEmbedding
  let S₂ : Finset (Place E) := S₁.map e.toEmbedding
  have hp1 : (∏ᶠ w : Place E, w.moduleCharacter (x w)) =
      ∏ w ∈ S₁, w.moduleCharacter (x w) :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
      Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hw)
  have hp2 : (∏ᶠ w : Place E, w.moduleCharacter ((σ • x) w)) =
      ∏ w ∈ S₂, w.moduleCharacter ((σ • x) w) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
    refine Finset.mem_map.mpr ⟨e.symm w, ?_, by simp⟩
    exact Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨w, hfin2.mem_toFinset.mpr hw, rfl⟩)
  rw [hp2, hp1, Finset.prod_map]
  refine Finset.prod_congr rfl fun w _ => ?_
  change (σ • w).moduleCharacter ((σ • x) (σ • w)) = w.moduleCharacter (x w)
  rw [Idele.smul_apply]
  simp [Place.moduleCharacter_def]

lemma smul_mem_ideleNormOne {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] (σ : Gal(E/K)) {x : Idele E} (hx : x ∈ IdeleNormOne E) :
    σ • x ∈ IdeleNormOne E := by
  change Idele.moduleCharacter (σ • x) = 1
  rw [idele_moduleCharacter_smul]
  exact hx

/-- Compact shell inside `IdeleNormOne E` translating every norm-`1` level-`∅` idèle modulo `Eˣ`
via Dirichlet's unit theorem (`SUnits.span_logMap`). -/
private lemma exists_ideleNormOne_unitShell (E : Type*) [Field E] [NumberField E] :
    ∃ K_norm1 : Set (IdeleNormOne E), IsCompact K_norm1 ∧
      ∀ u : Idele E, u ∈ Idele.level (K := E) ∅ → Idele.moduleCharacter u = 1 →
        ∃ (γ : Eˣ) (hu' : u * (Idele.diag γ)⁻¹ ∈ IdeleNormOne E),
          (⟨u * (Idele.diag γ)⁻¹, hu'⟩ : IdeleNormOne E) ∈ K_norm1 := by
  let eqvPl : InfinitePlace E ≃ places E (∅ : Set Nat.Primes) :=
    { toFun := fun w => ⟨.inf w, inf_mem_places w⟩
      invFun := fun p => match p with
        | ⟨.inf w, _⟩ => w
        | ⟨.fin _, hw⟩ => False.elim hw
      left_inv := fun _ => rfl
      right_inv := fun p => by
        rcases p with ⟨w_inf | w_fin, hw⟩
        · rfl
        · exact False.elim hw }
  let _ : Fintype (places E (∅ : Set Nat.Primes)) := Fintype.ofEquiv (InfinitePlace E) eqvPl
  let V₀ := SUnits.zeroSum (places E (∅ : Set Nat.Primes)) ℝ
  have hspan_V₀ :
      Submodule.span ℝ (Set.range (fun u : Additive (SUnits E (∅ : Set Nat.Primes)) =>
        (⟨SUnits.logMap u, SUnits.sum_logMap u⟩ : V₀))) = ⊤ := by
    apply Submodule.map_injective_of_injective V₀.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact SUnits.span_logMap (K := E) (S := ∅)
  obtain ⟨I_set, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent ℝ
    (Set.range (fun u : Additive (SUnits E (∅ : Set Nat.Primes)) =>
      (⟨SUnits.logMap u, SUnits.sum_logMap u⟩ : V₀)))
  rw [hspan_V₀] at hI_span
  have hrange_I : Submodule.span ℝ (Set.range ((↑) : I_set → V₀)) = ⊤ := by
    rwa [Subtype.range_coe]
  let b : Module.Basis I_set ℝ V₀ := Module.Basis.mk hI_ind hrange_I.ge
  have _ : Finite I_set := Module.Finite.finite_basis b
  let _ : Fintype I_set := Fintype.ofFinite I_set
  choose unitOfIdx hunitOfIdx using fun i : I_set => hI_sub i.2
  let R_max : ℝ := (∑ i : I_set, ∑ w : InfinitePlace E,
    |(SUnits.logMap (unitOfIdx i) (eqvPl w))|) + 1
  let shellSet (v : Place E) : Set v.Completionˣ :=
    match v with
    | .fin _ => {y | ‖y.val‖ ∈ Set.Icc (1 : ℝ) 1}
    | .inf _ => {y | ‖y.val‖ ∈ Set.Icc (Real.exp (-R_max)) (Real.exp R_max)}
  have hshell_cpt : IsCompact (Idele.pi shellSet) := by
    refine Idele.isCompact_pi (fun v => ?_) ?_
    · cases v with
      | fin w => exact (Place.fin w).isCompact_units_shell zero_lt_one 1
      | inf w => exact (Place.inf w).isCompact_units_shell (Real.exp_pos _) (Real.exp R_max)
    · filter_upwards [Place.eventually_not_isInf] with v hv y hy
      cases v with
      | inf w => exact (hv rfl).elim
      | fin w =>
        dsimp only [shellSet] at hy
        have h1 : ‖(y : (Place.fin w).Completion)‖ = 1 := le_antisymm hy.2 hy.1
        exact ((Place.fin w).mem_subgroup y).mpr fun _ => h1
  let K_norm1 : Set (IdeleNormOne E) :=
    Subtype.val ⁻¹' (Idele.pi shellSet)
  have hK1_cpt : IsCompact K_norm1 := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hshell_cpt.inter_right (isClosed_ideleNormOne E) using 1
    ext y
    simp only [K_norm1, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨⟨z, hz⟩, hzs, hzy⟩ => ⟨hzy ▸ hzs, hzy ▸ hz⟩,
      fun ⟨hys, hy1⟩ => ⟨⟨y, hy1⟩, hys, rfl⟩⟩
  refine ⟨K_norm1, hK1_cpt, fun u hu_lvl hu_mc => ?_⟩
  have hu_fin (w : FinPlace E) : ‖(u (.fin w) : (Place.fin w).Completion)‖ = 1 := by
    have hm := Idele.mem_level.mp hu_lvl (.fin w) (Set.notMem_empty _)
    exact ((Place.fin w).mem_subgroup _).mp hm (by simp)
  let log_u : places E (∅ : Set Nat.Primes) → ℝ :=
    fun p => (p.1.deg : ℝ) * Real.log ‖(u p.1 : p.1.Completion)‖
  have hlog_u_sum : ∑ p : places E (∅ : Set Nat.Primes), log_u p = 0 := by
    have hprod_inf :
        ∏ w : InfinitePlace E, (Place.inf w).moduleCharacter (u (.inf w)) =
          Idele.moduleCharacter u := by
      rw [Idele.moduleCharacter_def]
      symm
      refine finprod_eq_prod_of_mulSupport_subset _ (s := Finset.univ.map
        ⟨Place.inf, fun _ _ h => Place.inf.inj h⟩) ?_ |>.trans (Finset.prod_map _ _ _)
      intro v hv
      cases v with
      | inf w => exact Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩
      | fin w =>
        exfalso; apply hv
        simp [Place.moduleCharacter_def, hu_fin w]
    rw [hu_mc] at hprod_inf
    have hlog1 := congrArg Real.log hprod_inf
    rw [Real.log_one, Real.log_prod fun w _ =>
      ((Place.inf w).moduleCharacter_pos (u (.inf w))).ne'] at hlog1
    rw [← Equiv.sum_comp eqvPl]
    refine (Finset.sum_congr rfl fun w _ => ?_).trans hlog1
    change ((Place.inf w).deg : ℝ) * Real.log ‖(u (.inf w) : (Place.inf w).Completion)‖ =
      Real.log ((Place.inf w).moduleCharacter (u (.inf w)))
    rw [Place.moduleCharacter_def, Real.log_pow]
  let v_u : V₀ := ⟨log_u, hlog_u_sum⟩
  let coeff := b.repr v_u
  let γ_unit : Eˣ := ∏ i : I_set, (unitOfIdx i).toMul.1 ^ (⌊coeff i⌋)
  let u' : Idele E := u * (Idele.diag γ_unit)⁻¹
  have hu'_mc : u' ∈ IdeleNormOne E := by
    change Idele.moduleCharacter (u * (Idele.diag γ_unit)⁻¹) = 1
    rw [map_mul, map_inv, hu_mc, Idele.moduleCharacter_diag, inv_one, mul_one]
  refine ⟨γ_unit, hu'_mc, fun v => ?_⟩
  cases v with
  | fin w =>
    have hγ_fin : ‖(Idele.diag γ_unit (.fin w) : (Place.fin w).Completion)‖ = 1 := by
      dsimp only [γ_unit]
      rw [map_prod]
      have hval : ∀ i : I_set,
          ‖((Idele.diag ((unitOfIdx i).toMul.1 ^ ⌊coeff i⌋)) (.fin w) :
            (Place.fin w).Completion)‖ = 1 := by
        intro i
        rw [map_zpow, Idele.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow,
          Idele.diag_apply_val, Place.norm_algebraMap]
        change (w.abv (((unitOfIdx i).toMul.1 : E))) ^ ⌊coeff i⌋ = 1
        rw [(unitOfIdx i).toMul.2 w (Set.notMem_empty _), one_zpow]
      have hprod_val :
          ((∏ i : I_set, Idele.diag ((unitOfIdx i).toMul.1 ^ ⌊coeff i⌋)) (.fin w) :
            (Place.fin w).Completion) =
          ∏ i : I_set, ((Idele.diag ((unitOfIdx i).toMul.1 ^ ⌊coeff i⌋) (.fin w)) :
            (Place.fin w).Completion) := by
        rw [Idele.prod_apply, Units.coe_prod]
      rw [hprod_val, norm_prod]
      exact Finset.prod_eq_one fun i _ => hval i
    change ‖((u (.fin w)) * (Idele.diag γ_unit (.fin w))⁻¹ :
      (Place.fin w).Completion)‖ ∈ Set.Icc 1 1
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, hu_fin w, hγ_fin, inv_one, mul_one]
    exact ⟨le_rfl, le_rfl⟩
  | inf w =>
    change ‖(u' (.inf w) : (Place.inf w).Completion)‖ ∈
      Set.Icc (Real.exp (-R_max)) (Real.exp R_max)
    have hpos_u' : 0 < ‖(u' (.inf w) : (Place.inf w).Completion)‖ :=
      norm_pos_iff.mpr (u' (.inf w)).ne_zero
    rw [Set.mem_Icc, ← Real.exp_log hpos_u', Real.exp_le_exp, Real.exp_le_exp]
    have hlog_u' :
        ((Place.inf w).deg : ℝ) * Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖ =
          ∑ i : I_set, Int.fract (coeff i) *
            SUnits.logMap (unitOfIdx i) (eqvPl w) := by
      have hv_repr := congrFun (congrArg Subtype.val (b.sum_repr v_u)) (eqvPl w)
      have hb_eval : ∀ i : I_set, (b i).1 (eqvPl w) =
          SUnits.logMap (unitOfIdx i) (eqvPl w) := by
        intro i
        have hbi : b i = (i : V₀) := by simp [b, Module.Basis.mk_apply]
        rw [hbi, ← hunitOfIdx i]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hb_eval] at hv_repr
      have hγ_log :
          ((Place.inf w).deg : ℝ) *
            Real.log ‖(Idele.diag γ_unit (.inf w) : (Place.inf w).Completion)‖ =
          ∑ i : I_set, (⌊coeff i⌋ : ℝ) * SUnits.logMap (unitOfIdx i) (eqvPl w) := by
        dsimp only [γ_unit]
        rw [map_prod, Idele.prod_apply, Units.coe_prod, norm_prod,
          Real.log_prod fun i _ => norm_ne_zero_iff.mpr ((Idele.diag _) (.inf w)).ne_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zpow, Idele.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow,
          Real.log_zpow, Idele.diag_apply_val, Place.norm_algebraMap]
        change ((Place.inf w).deg : ℝ) *
          ((⌊coeff i⌋ : ℝ) * Real.log ((Place.inf w).abv ((unitOfIdx i).toMul.1 : E))) =
          (⌊coeff i⌋ : ℝ) *
            (((Place.inf w).deg : ℝ) * Real.log ((Place.inf w).abv ((unitOfIdx i).toMul.1 : E)))
        ring
      change ((Place.inf w).deg : ℝ) *
        Real.log ‖((u (.inf w)) * (Idele.diag γ_unit (.inf w))⁻¹ :
          (Place.inf w).Completion)‖ = _
      rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv,
        Real.log_mul (norm_ne_zero_iff.mpr (u (.inf w)).ne_zero)
          (inv_ne_zero (norm_ne_zero_iff.mpr ((Idele.diag γ_unit) (.inf w)).ne_zero)),
        Real.log_inv, mul_add, mul_neg]
      change v_u.1 (eqvPl w) - _ = _
      rw [← hv_repr, hγ_log, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfr : coeff i - (⌊coeff i⌋ : ℝ) = Int.fract (coeff i) := by
        linarith [Int.fract_add_floor (coeff i)]
      rw [← sub_mul, hfr]
    have habs_le :
        |Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖| ≤ R_max := by
      have hd_ge1 : (1 : ℝ) ≤ ((Place.inf w).deg : ℝ) := by
        exact_mod_cast (Place.inf w).deg_pos
      calc
        |Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖|
          ≤ ((Place.inf w).deg : ℝ) *
              |Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖| :=
            le_mul_of_one_le_left (abs_nonneg _) hd_ge1
        _ = |((Place.inf w).deg : ℝ) *
              Real.log ‖(u' (.inf w) : (Place.inf w).Completion)‖| := by
            rw [abs_mul, abs_of_nonneg (zero_le_one.trans hd_ge1)]
        _ = |∑ i : I_set, Int.fract (coeff i) *
              SUnits.logMap (unitOfIdx i) (eqvPl w)| := by rw [hlog_u']
        _ ≤ ∑ i : I_set, |Int.fract (coeff i) *
              SUnits.logMap (unitOfIdx i) (eqvPl w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : I_set, |SUnits.logMap (unitOfIdx i) (eqvPl w)| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
            exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
        _ ≤ ∑ i : I_set, ∑ w' : InfinitePlace E,
              |SUnits.logMap (unitOfIdx i) (eqvPl w')| := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.single_le_sum (f := fun w' : InfinitePlace E => |SUnits.logMap (unitOfIdx i) (eqvPl w')|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
        _ ≤ R_max := by dsimp only [R_max]; linarith
    exact ⟨neg_le_of_abs_le habs_le, le_of_abs_le habs_le⟩

private lemma exists_compact_cov_ideleNormOne (E : Type*) [Field E] [NumberField E] :
    ∃ C : Set (IdeleNormOne E), IsCompact C ∧
      ∀ x : IdeleNormOne E, ∃ c ∈ C, c⁻¹ * x ∈ principalNormOne E := by
  let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
  have hd₀_pos : (0 : ℝ) < ((Place.inf w₀).deg : ℝ) := Nat.cast_pos.mpr (Place.inf w₀).deg_pos
  choose g₀ hg₀ using (Idele.classMap_surjective (K := E))
  let scaleInf (c : ℝ) (hc : 0 < c) : Idele E :=
    Idele.single (.inf w₀)
      (Units.map (algebraMap ℝ (Place.inf w₀).Completion).toMonoidHom
        (Units.mk0 (c ^ (-(1 / ((Place.inf w₀).deg : ℝ)))) (Real.rpow_pos_of_pos hc _).ne'))
  have hscale_mc (c : ℝ) (hc : 0 < c) : Idele.moduleCharacter (scaleInf c hc) = c⁻¹ := by
    dsimp only [scaleInf]
    rw [Idele.moduleCharacter_single, Place.moduleCharacter_def]
    change ‖algebraMap ℝ (Place.inf w₀).Completion (c ^ (-(1 / ((Place.inf w₀).deg : ℝ))))‖ ^
      (Place.inf w₀).deg = c⁻¹
    rw [norm_algebraMap', Real.norm_of_nonneg (Real.rpow_pos_of_pos hc _).le,
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    have hexp : -(1 / ((Place.inf w₀).deg : ℝ)) * ((Place.inf w₀).deg : ℝ) = -1 := by
      have hne : ((Place.inf w₀).deg : ℝ) ≠ 0 := hd₀_pos.ne'
      field_simp [hne]
    rw [hexp, Real.rpow_neg_one]
  have hscale_lvl (c : ℝ) (hc : 0 < c) : scaleInf c hc ∈ Idele.level (K := E) ∅ := by
    dsimp only [scaleInf]
    rw [Idele.single_mem_level]
    simp
  let repClass (cl : ClassGroup (𝓞 E)) : IdeleNormOne E :=
    ⟨g₀ cl * scaleInf (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl)), by
      change Idele.moduleCharacter _ = 1
      rw [map_mul, hscale_mc _ (Idele.moduleCharacter_pos (g₀ cl)),
        mul_inv_cancel₀ (Idele.moduleCharacter_pos (g₀ cl)).ne']⟩
  have hrep_cl (cl : ClassGroup (𝓞 E)) : Idele.classMap (repClass cl).1 = cl := by
    change Idele.classMap (g₀ cl * _) = cl
    rw [map_mul, hg₀ cl]
    have hker : scaleInf (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl)) ∈
        (Idele.classMap (K := E)).ker := by
      rw [Idele.ker_classMap]
      exact Subgroup.mem_sup_left
        (hscale_lvl (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl)))
    have h1 : Idele.classMap
        (scaleInf (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl))) = 1 := hker
    change cl * Idele.classMap
      (scaleInf (Idele.moduleCharacter (g₀ cl)) (Idele.moduleCharacter_pos (g₀ cl))) = cl
    rw [h1, mul_one]
  obtain ⟨K_norm1, hK1_cpt, hK1_cov⟩ := exists_ideleNormOne_unitShell E
  let C_tot : Set (IdeleNormOne E) :=
    ⋃ cl : ClassGroup (𝓞 E), (fun u : IdeleNormOne E => repClass cl * u) '' K_norm1
  have hC_cpt : IsCompact C_tot :=
    isCompact_iUnion fun cl => hK1_cpt.image (continuous_const.mul continuous_id)
  refine ⟨C_tot, hC_cpt, fun x => ?_⟩
  let cl := Idele.classMap x.1
  have hker : ((repClass cl).1)⁻¹ * x.1 ∈ (Idele.classMap (K := E)).ker := by
    change Idele.classMap (((repClass cl).1)⁻¹ * x.1) = 1
    rw [map_mul, map_inv, hrep_cl cl, inv_mul_cancel]
  rw [Idele.ker_classMap, Subgroup.mem_sup] at hker
  obtain ⟨u, hu_lvl, _, ⟨α, rfl⟩, huα⟩ := hker
  have hx_split : x.1 = (repClass cl).1 * u * Idele.diag α := by
    calc
      x.1 = (repClass cl).1 * (((repClass cl).1)⁻¹ * x.1) :=
        (mul_inv_cancel_left (repClass cl).1 x.1).symm
      _ = (repClass cl).1 * (u * Idele.diag α) := by rw [huα]
      _ = (repClass cl).1 * u * Idele.diag α := (mul_assoc _ _ _).symm
  have hu_mc : Idele.moduleCharacter u = 1 := by
    have hx_mc : Idele.moduleCharacter x.1 = 1 := x.2
    rw [hx_split, map_mul, map_mul, (repClass cl).2, Idele.moduleCharacter_diag,
      one_mul, mul_one] at hx_mc
    exact hx_mc
  obtain ⟨γ_unit, hu'_mc, hu'_shell⟩ := hK1_cov u hu_lvl hu_mc
  refine ⟨repClass cl * ⟨u * (Idele.diag γ_unit)⁻¹, hu'_mc⟩,
    Set.mem_iUnion.mpr ⟨cl, ⟨u * (Idele.diag γ_unit)⁻¹, hu'_mc⟩, hu'_shell, rfl⟩,
    γ_unit * α, ?_⟩
  apply Subtype.ext
  change Idele.diag (γ_unit * α) = ((repClass cl).1 * (u * (Idele.diag γ_unit)⁻¹))⁻¹ * x.1
  rw [hx_split, map_mul]
  group

instance compactSpace_ideleNormOne_quot (E : Type*) [Field E] [NumberField E] :
    CompactSpace (IdeleNormOne E ⧸ principalNormOne E) := by
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_cov_ideleNormOne E
  have hsurj : (QuotientGroup.mk : IdeleNormOne E → IdeleNormOne E ⧸ principalNormOne E) '' C =
      Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨c, hcC, hcx⟩ := hC_cov x
    exact ⟨c, hcC, QuotientGroup.eq.mpr hcx⟩
  exact ⟨hsurj ▸ hC_cpt.image QuotientGroup.continuous_mk⟩

end NormOneIdeleCompactness

/-! ## 2B. Norm-`1` Adelic Torus `AdelicTorusNormOne` and Cocompactness of `T(𝔸_K)^1 / T(K)` -/

section AbstractFixedSubgroupCocompactness

private lemma t2Space_quot_of_discrete {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] (Γ : Subgroup A) [DiscreteTopology Γ] :
    T2Space (A ⧸ Γ) := by
  have hcl : IsClosed (Γ : Set A) := Subgroup.isClosed_of_discreteTopology
  refine ⟨fun q₁ q₂ hne => ?_⟩
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  have hnot : x₁⁻¹ * x₂ ∉ Γ := fun h => hne (QuotientGroup.eq.mpr h)
  have hcont_div : Continuous (fun p : A × A => p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  have hnhds : ((fun p : A × A => p.1⁻¹ * p.2) ⁻¹' (Γ : Set A)ᶜ) ∈ 𝓝 (x₁, x₂) :=
    (hcl.isOpen_compl.preimage hcont_div).mem_nhds hnot
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hnhds
  let qMap : A → A ⧸ Γ := QuotientGroup.mk
  have hq_open : IsOpenMap qMap := QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  refine ⟨qMap '' interior U₁, qMap '' interior U₂,
    hq_open _ isOpen_interior, hq_open _ isOpen_interior,
    ⟨x₁, mem_interior_iff_mem_nhds.mpr hU₁, rfl⟩,
    ⟨x₂, mem_interior_iff_mem_nhds.mpr hU₂, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  dsimp only [qMap] at hab
  exact hsub (Set.mk_mem_prod (interior_subset ha) (interior_subset hb))
    (QuotientGroup.eq.mp hab.symm)

/-- General cocompactness theorem for the `Δ`-fixed subgroup `H = A^Δ` of a locally compact
Hausdorff commutative group `A` modulo a `Δ`-stable discrete cocompact lattice `Γ ≤ A` for a
finite group `Δ`. -/
private lemma compactSpace_fixedSubgroup_quot {A Δ : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A]
    [Group Δ] [Fintype Δ]
    (Γ : Subgroup A) [DiscreteTopology Γ] [CompactSpace (A ⧸ Γ)]
    (act : Δ → (A →* A))
    (hact_one : ∀ a : A, act 1 a = a)
    (hact_mul : ∀ (g₁ g₂ : Δ) (a : A), act (g₁ * g₂) a = act g₁ (act g₂ a))
    (hact_cont : ∀ g : Δ, Continuous (act g))
    (hact_Γ : ∀ (g : Δ) {a : A}, a ∈ Γ → act g a ∈ Γ)
    (H : Subgroup A) (hH_mem : ∀ a : A, a ∈ H ↔ ∀ g : Δ, act g a = a)
    (Γ_H : Subgroup H) (hΓH_mem : ∀ h : H, h ∈ Γ_H ↔ h.1 ∈ Γ) :
    CompactSpace (H ⧸ Γ_H) := by
  let _ : T2Space (A ⧸ Γ) := t2Space_quot_of_discrete Γ
  have hH_closed : IsClosed (H : Set A) := by
    have heq : (H : Set A) = ⋂ g : Δ, {a : A | act g a = a} := by
      ext a; simp [hH_mem]
    rw [heq]
    exact isClosed_iInter fun g => isClosed_eq (hact_cont g) continuous_id
  obtain ⟨W, hW_open, hW_sub⟩ :=
    isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1W : (1 : A) ∈ W := by
    have hmem : (1 : Γ) ∈ Subtype.val ⁻¹' W := by rw [hW_sub]; exact Set.mem_singleton 1
    exact hmem
  have hW_triv : ∀ z ∈ W, z ∈ Γ → z = 1 := by
    intro z hzW hzP
    have hmem : (⟨z, hzP⟩ : Γ) ∈ ({1} : Set Γ) := by rw [← hW_sub]; exact hzW
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
  have hnhds_11 :
      ((fun p : A × A => p.1⁻¹ * p.2) ⁻¹' W) ∈ 𝓝 ((1 : A), (1 : A)) :=
    (hW_open.preimage (continuous_fst.inv.mul continuous_snd)).mem_nhds (by simp [h1W])
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_11
  obtain ⟨A₁, hA₁, A₂, hA₂, hA_sub⟩ := hnhds_11
  let B₀ : Set A := interior A₁ ∩ interior A₂
  have hB₀_open : IsOpen B₀ := isOpen_interior.inter isOpen_interior
  have h1B₀ : (1 : A) ∈ B₀ :=
    ⟨mem_interior_iff_mem_nhds.mpr hA₁, mem_interior_iff_mem_nhds.mpr hA₂⟩
  let V₀ : Set A := B₀ ∩ (fun x : A => x⁻¹) ⁻¹' B₀
  have hV₀_open : IsOpen V₀ := hB₀_open.inter (hB₀_open.preimage continuous_inv)
  have h1V₀ : (1 : A) ∈ V₀ := ⟨h1B₀, by simpa using h1B₀⟩
  let V : Set A := ⋂ g : Δ, (act g) ⁻¹' V₀
  have hV_open : IsOpen V :=
    isOpen_iInter_of_finite fun g => hV₀_open.preimage (hact_cont g)
  have h1V : (1 : A) ∈ V :=
    Set.mem_iInter.mpr fun g => by change act g 1 ∈ V₀; rw [map_one]; exact h1V₀
  have hV_symm : ∀ {u : A}, u ∈ V → u⁻¹ ∈ V := fun {u} hu =>
    Set.mem_iInter.mpr fun g => by
      have hg : act g u ∈ V₀ := Set.mem_iInter.mp hu g
      change act g u⁻¹ ∈ V₀; rw [map_inv]; exact ⟨hg.2, by simpa using hg.1⟩
  have hV_act : ∀ (g : Δ) {u : A}, u ∈ V → act g u ∈ V := fun g {u} hu =>
    Set.mem_iInter.mpr fun h => by
      change act h (act g u) ∈ V₀; rw [← hact_mul]; exact Set.mem_iInter.mp hu (h * g)
  have hV_sep : ∀ {x y : A}, x ∈ V → y ∈ V → x⁻¹ * y ∈ Γ → x = y := by
    intro x y hx hy hxy
    have hx₀ : x ∈ V₀ := by simpa [hact_one] using Set.mem_iInter.mp hx 1
    have hy₀ : y ∈ V₀ := by simpa [hact_one] using Set.mem_iInter.mp hy 1
    have hxyW : x⁻¹ * y ∈ W :=
      hA_sub (Set.mk_mem_prod (interior_subset hx₀.1.1) (interior_subset hy₀.1.2))
    exact inv_mul_eq_one.mp (hW_triv (x⁻¹ * y) hxyW hxy)
  let Q := A ⧸ Γ
  let qMap : A →* Q := QuotientGroup.mk' Γ
  have hq_open : IsOpenMap qMap := QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  have _ : Γ.Normal := Subgroup.normal_of_isMulCommutative Γ
  let quotAct (g : Δ) : Q →* Q :=
    QuotientGroup.map Γ Γ (act g) (fun _ hu => hact_Γ g hu)
  have hquotAct_cont (g : Δ) : Continuous (quotAct g) :=
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp (hact_cont g))
  let Q_fixed : Set Q := ⋂ g : Δ, {q : Q | quotAct g q = q}
  have hQfixed_closed : IsClosed Q_fixed :=
    isClosed_iInter fun g => isClosed_eq (hquotAct_cont g) continuous_id
  have hH_sub_Qfixed : qMap '' (H : Set A) ⊆ Q_fixed := by
    rintro _ ⟨h, hh, rfl⟩
    refine Set.mem_iInter.mpr fun g => ?_
    change qMap (act g h) = qMap h
    rw [(hH_mem h).mp hh g]
  have hmem_H_of_V : ∀ {u : A}, u ∈ V → qMap u ∈ Q_fixed → u ∈ H := fun {u} hu hqu =>
    (hH_mem u).mpr fun g =>
      (hV_sep hu (hV_act g hu) (QuotientGroup.eq.mp (Set.mem_iInter.mp hqu g).symm)).symm
  have himgH_closed : IsClosed (qMap '' (H : Set A)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q₀ hq₀
    by_cases hqf : q₀ ∈ Q_fixed
    · let U_q : Set Q := (fun q : Q => q₀ * q) '' (qMap '' V)
      refine ⟨U_q, ?_, (Homeomorph.mulLeft q₀).isOpenMap _ (hq_open V hV_open),
        ⟨1, ⟨1, h1V, map_one qMap⟩, mul_one q₀⟩⟩
      intro q hqU hqH
      rcases hqU with ⟨_, ⟨u, huV, rfl⟩, rfl⟩
      rcases hqH with ⟨h, hhH, hh_eq⟩
      have hu_inv_qf : qMap u⁻¹ ∈ Q_fixed := by
        have hrel : qMap u⁻¹ = (qMap h)⁻¹ * q₀ := by
          rw [map_inv, hh_eq, mul_inv_rev, inv_mul_cancel_right]
        rw [hrel]
        refine Set.mem_iInter.mpr fun g => ?_
        change quotAct g ((qMap h)⁻¹ * q₀) = (qMap h)⁻¹ * q₀
        rw [map_mul, map_inv, Set.mem_iInter.mp (hH_sub_Qfixed ⟨h, hhH, rfl⟩) g,
          Set.mem_iInter.mp hqf g]
      apply hq₀
      refine ⟨h * u⁻¹, H.mul_mem hhH (hmem_H_of_V (hV_symm huV) hu_inv_qf), ?_⟩
      rw [map_mul, hh_eq, map_inv, mul_inv_cancel_right]
    · exact ⟨Q_fixedᶜ, Set.compl_subset_compl.mpr hH_sub_Qfixed, hQfixed_closed.isOpen_compl, hqf⟩
  obtain ⟨U₀, ⟨hU₀_nhds, hU₀_cpt⟩, hU₀_sub⟩ :=
    (compact_basis_nhds (1 : A)).mem_iff.mp (hV_open.mem_nhds h1V)
  let O₀ : Set Q := qMap '' interior U₀
  have hO₀_open : IsOpen O₀ := hq_open _ isOpen_interior
  have h1O₀ : (1 : Q) ∈ O₀ := ⟨1, mem_interior_iff_mem_nhds.mpr hU₀_nhds, map_one qMap⟩
  obtain ⟨F, hF_cov⟩ := himgH_closed.isCompact.elim_finite_subcover
    (fun h : H => (fun q : Q => qMap h.1 * q) '' O₀)
    (fun h => (Homeomorph.mulLeft (qMap h.1)).isOpenMap _ hO₀_open)
    (by rintro _ ⟨h, hh, rfl⟩; exact Set.mem_iUnion.mpr ⟨⟨h, hh⟩, 1, h1O₀, mul_one (qMap h)⟩)
  let K_H : Set H := Subtype.val ⁻¹' U₀
  have hKH_cpt : IsCompact K_H := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hU₀_cpt.inter_right hH_closed using 1
    ext y
    simp only [K_H, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨⟨z, hz⟩, hzs, hzy⟩ => ⟨hzy ▸ hzs, hzy ▸ hz⟩,
      fun ⟨hys, hyH⟩ => ⟨⟨y, hyH⟩, hys, rfl⟩⟩
  let C_H : Set H := ⋃ h ∈ F, (fun z : H => h * z) '' K_H
  have hCH_cpt : IsCompact C_H :=
    F.isCompact_biUnion fun h _ => hKH_cpt.image (continuous_const.mul continuous_id)
  have hsurj_H : (QuotientGroup.mk : H → H ⧸ Γ_H) '' C_H = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hqx : qMap x.1 ∈ ⋃ h ∈ F, (fun q' : Q => qMap h.1 * q') '' O₀ :=
      hF_cov ⟨x.1, x.2, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image] at hqx
    obtain ⟨h, hhF, _, ⟨u, hu_int, rfl⟩, hq_eq⟩ := hqx
    have hqu_eq : qMap u = qMap (h⁻¹ * x).1 := by
      change qMap u = qMap (h.1⁻¹ * x.1)
      rw [map_mul, map_inv, ← hq_eq, inv_mul_cancel_left]
    have hu_H : u ∈ H :=
      hmem_H_of_V (hU₀_sub (interior_subset hu_int))
        (hqu_eq ▸ hH_sub_Qfixed ⟨(h⁻¹ * x).1, (h⁻¹ * x).2, rfl⟩)
    refine ⟨h * ⟨u, hu_H⟩,
      Set.mem_biUnion hhF ⟨⟨u, hu_H⟩, show u ∈ U₀ from interior_subset hu_int, rfl⟩,
      ?_⟩
    rw [QuotientGroup.eq, hΓH_mem]
    have hdiff : ((h * ⟨u, hu_H⟩)⁻¹ * x).1 = u⁻¹ * (h.1⁻¹ * x.1) := by
      change (h.1 * u)⁻¹ * x.1 = u⁻¹ * (h.1⁻¹ * x.1)
      group
    rw [hdiff]
    exact QuotientGroup.eq.mp hqu_eq
  exact ⟨hsurj_H ▸ hCH_cpt.image QuotientGroup.continuous_mk⟩

end AbstractFixedSubgroupCocompactness

section AdelicTorusCompactness

instance locallyCompactSpace_ideleNormOne (E : Type*) [Field E] [NumberField E] :
    LocallyCompactSpace (IdeleNormOne E) :=
  (isClosed_ideleNormOne E).locallyCompactSpace

/-- Ambient compact-quotient product `(baseCone Σ → IdeleNormOne E)` for `T(𝔸_E)^1`. -/
abbrev AmbNormOne {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Type _ :=
  ↥(baseCone fan) → IdeleNormOne E

/-- Principal ambient subgroup `(baseCone Σ → Eˣ) ≤ AmbNormOne Σ`. -/
def ambPrincipal {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Subgroup (AmbNormOne fan) :=
  Subgroup.pi Set.univ fun _ => principalNormOne E

instance discreteTopology_ambPrincipal {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    DiscreteTopology (ambPrincipal fan) := by
  let emb : ambPrincipal fan → (↥(baseCone fan) → principalNormOne E) :=
    fun u i => ⟨u.1 i, u.2 i trivial⟩
  have hemb_cont : Continuous emb :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  apply discreteTopology_of_isOpen_singleton_one
  rw [← Set.preimage_image_eq ({1} : Set (ambPrincipal fan)) hemb_inj]
  exact (isOpen_discrete _).preimage hemb_cont

instance compactSpace_ambQuot {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    CompactSpace (AmbNormOne fan ⧸ ambPrincipal fan) := by
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_cov_ideleNormOne E
  let C_amb : Set (AmbNormOne fan) := Set.univ.pi fun _ => C
  have hCamb_cpt : IsCompact C_amb := isCompact_univ_pi fun _ => hC_cpt
  have hsurj :
      (QuotientGroup.mk : AmbNormOne fan → AmbNormOne fan ⧸ ambPrincipal fan) '' C_amb =
        Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    choose c hcC hcu using fun i : ↥(baseCone fan) => hC_cov (u i)
    refine ⟨c, fun i _ => hcC i, QuotientGroup.eq.mpr ?_⟩
    intro i _
    exact hcu i
  exact ⟨hsurj ▸ hCamb_cpt.image QuotientGroup.continuous_mk⟩

/-- Character evaluation `(baseCone Σ → Idele E) → M → Idele E` via the cone basis `baseCone Σ`. -/
def adelicCharEval {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : ↥(baseCone fan) → Idele E) (μ : M) : Idele E :=
  ∏ i : ↥(baseCone fan), (u i) ^ (fan.rayGen i.1 μ)

private lemma adelicCharEval_one {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (μ : M) :
    adelicCharEval fan (1 : ↥(baseCone fan) → Idele E) μ = 1 := by
  simp [adelicCharEval]

private lemma adelicCharEval_mul {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u₁ u₂ : ↥(baseCone fan) → Idele E) (μ : M) :
    adelicCharEval fan (u₁ * u₂) μ = adelicCharEval fan u₁ μ * adelicCharEval fan u₂ μ := by
  unfold adelicCharEval
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => mul_zpow (u₁ i) (u₂ i) (fan.rayGen i.1 μ)

private lemma adelicCharEval_zero {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : ↥(baseCone fan) → Idele E) :
    adelicCharEval fan u 0 = 1 := by
  simp [adelicCharEval]

private lemma adelicCharEval_add {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : ↥(baseCone fan) → Idele E) (μ₁ μ₂ : M) :
    adelicCharEval fan u (μ₁ + μ₂) = adelicCharEval fan u μ₁ * adelicCharEval fan u μ₂ := by
  unfold adelicCharEval
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_add, zpow_add]

private lemma adelicCharEval_zsmul {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : ↥(baseCone fan) → Idele E) (n : ℤ) (μ : M) :
    adelicCharEval fan u (n • μ) = (adelicCharEval fan u μ) ^ n := by
  unfold adelicCharEval
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, smul_eq_mul, mul_comm, zpow_mul]

private lemma adelicCharEval_sum {K E M R ι : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : ↥(baseCone fan) → Idele E)
    (s : Finset ι) (f : ι → M) :
    adelicCharEval fan u (∑ a ∈ s, f a) = ∏ a ∈ s, adelicCharEval fan u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adelicCharEval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, adelicCharEval_add, Finset.prod_insert ha, ih]

lemma adelicCharEval_dualChar {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : ↥(baseCone fan) → Idele E)
    (i : ↥(baseCone fan)) :
    adelicCharEval fan u (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) = u i := by
  unfold adelicCharEval
  rw [Finset.prod_eq_single i]
  · rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 i.2,
      ite_eq_left_iff.mpr (fun h => (h rfl).elim), zpow_one]
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
    rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 j.2,
      ite_eq_right_iff.mpr (fun h => (hne h).elim), zpow_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma continuous_adelicCharEval {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (μ : M) :
    Continuous (fun u : ↥(baseCone fan) → Idele E => adelicCharEval fan u μ) :=
  continuous_finsetProd Finset.univ fun i _ => (continuous_apply i).zpow (fan.rayGen i.1 μ)

/-- Every `Gal(E/K)`-equivariant adelic point of a `K`-anisotropic torus automatically has
norm-`1` idèle coordinates (`Idele.moduleCharacter = 1`). -/
lemma mem_ideleNormOne_of_adelicEquivariant {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : ↥(baseCone fan) → Idele E)
    (hu : ∀ (σ : Gal(E/K)) (μ : M), adelicCharEval fan u (ρ σ μ) = σ • adelicCharEval fan u μ)
    (μ : M) :
    adelicCharEval fan u μ ∈ IdeleNormOne E := by
  change Idele.moduleCharacter (adelicCharEval fan u μ) = 1
  have hpow :
      (Idele.moduleCharacter (adelicCharEval fan u μ)) ^ Fintype.card Gal(E/K) = 1 := by
    calc
      (Idele.moduleCharacter (adelicCharEval fan u μ)) ^ Fintype.card Gal(E/K)
        = ∏ σ : Gal(E/K), Idele.moduleCharacter (σ • adelicCharEval fan u μ) := by
            simp_rw [idele_moduleCharacter_smul]
            rw [Finset.prod_const, Finset.card_univ]
      _ = ∏ σ : Gal(E/K), Idele.moduleCharacter (adelicCharEval fan u (ρ σ μ)) := by
            refine Finset.prod_congr rfl fun σ _ => by rw [hu σ μ]
      _ = Idele.moduleCharacter (∏ σ : Gal(E/K), adelicCharEval fan u (ρ σ μ)) :=
            (map_prod Idele.moduleCharacter _ _).symm
      _ = Idele.moduleCharacter (adelicCharEval fan u (∑ σ : Gal(E/K), ρ σ μ)) := by
            rw [adelicCharEval_sum]
      _ = 1 := by
            rw [sum_galois_char_eq_zero h_aniso μ, adelicCharEval_zero, map_one]
  have hpos : 0 ≤ Idele.moduleCharacter (adelicCharEval fan u μ) :=
    (Idele.moduleCharacter_pos _).le
  have hcard_ne : Fintype.card Gal(E/K) ≠ 0 := Fintype.card_ne_zero
  exact (pow_left_inj₀ hpos zero_le_one hcard_ne).mp (hpow.trans (one_pow _).symm)

lemma adelicCharEval_mem_ideleNormOne {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : AmbNormOne fan) (μ : M) :
    adelicCharEval fan (fun j => (u j).1) μ ∈ IdeleNormOne E :=
  Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (u i).2 _

/-- Twisted `Gal(E/K)`-action `(g ⋆ u)(μ) = g • (u(ρ g⁻¹ μ))` on `AmbNormOne Σ` whose fixed
points are `T(𝔸_K)^1`. -/
def ambGaloisAct {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (g : Gal(E/K)) :
    AmbNormOne fan →* AmbNormOne fan where
  toFun u i :=
    ⟨g • adelicCharEval fan (fun j => (u j).1)
        (ρ g⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)),
      smul_mem_ideleNormOne g (adelicCharEval_mem_ideleNormOne fan u _)⟩
  map_one' := by
    funext i
    apply Subtype.ext
    change g • adelicCharEval fan (1 : ↥(baseCone fan) → Idele E) _ = 1
    rw [adelicCharEval_one, smul_one]
  map_mul' u₁ u₂ := by
    funext i
    apply Subtype.ext
    change g • adelicCharEval fan ((fun j => (u₁ j).1) * (fun j => (u₂ j).1)) _ = _
    rw [adelicCharEval_mul, smul_mul']
    rfl

private lemma adelicCharEval_ambGaloisAct {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (g : Gal(E/K)) (u : AmbNormOne fan) (μ : M) :
    adelicCharEval fan (fun j => (ambGaloisAct fan g u j).1) μ =
      g • adelicCharEval fan (fun j => (u j).1) (ρ g⁻¹ μ) := by
  conv_rhs => rw [fan.smooth_span (baseCone_mem fan) μ]
  rw [map_sum (ρ g⁻¹), adelicCharEval_sum]
  change _ = (MulDistribMulAction.toMonoidHom (Idele E) g)
    (∏ i ∈ baseCone fan, adelicCharEval fan (fun j => (u j).1)
      ((ρ g⁻¹) ((fan.rayGen i μ) • fan.dualChar (baseCone fan) (baseCone_mem fan) i)))
  rw [map_prod]
  conv_lhs => unfold adelicCharEval
  rw [← Finset.prod_coe_sort (baseCone fan)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hz : (ρ g⁻¹) ((fan.rayGen i.1 μ) • fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) =
      (fan.rayGen i.1 μ) • (ρ g⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) :=
    map_zsmul (ρ g⁻¹) _ _
  rw [hz, adelicCharEval_zsmul]
  exact (map_zpow (MulDistribMulAction.toMonoidHom (Idele E) g) _ (fan.rayGen i.1 μ)).symm

private lemma ambGaloisAct_one {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : AmbNormOne fan) :
    ambGaloisAct fan (1 : Gal(E/K)) u = u := by
  funext i
  apply Subtype.ext
  change (1 : Gal(E/K)) • adelicCharEval fan (fun j => (u j).1)
    (ρ (1 : Gal(E/K))⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) = (u i).1
  rw [inv_one, map_one]
  change (1 : Gal(E/K)) • adelicCharEval fan (fun j => (u j).1)
    (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) = (u i).1
  rw [one_smul, adelicCharEval_dualChar]

private lemma ambGaloisAct_mul {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (g₁ g₂ : Gal(E/K)) (u : AmbNormOne fan) :
    ambGaloisAct fan (g₁ * g₂) u = ambGaloisAct fan g₁ (ambGaloisAct fan g₂ u) := by
  funext i
  apply Subtype.ext
  change (g₁ * g₂) • adelicCharEval fan (fun j => (u j).1)
    (ρ (g₁ * g₂)⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) =
    g₁ • adelicCharEval fan (fun j => (ambGaloisAct fan g₂ u j).1)
      (ρ g₁⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1))
  rw [adelicCharEval_ambGaloisAct, ← mul_smul, mul_inv_rev, map_mul]
  rfl

private lemma continuous_ambGaloisAct {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (g : Gal(E/K)) :
    Continuous (ambGaloisAct fan g) := by
  refine continuous_pi fun i => Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun u : AmbNormOne fan => fun j : ↥(baseCone fan) => (u j).1) :=
    continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  exact (continuous_const_smul g).comp
    ((continuous_adelicCharEval fan _).comp h1)

private lemma ambGaloisAct_mem_ambPrincipal {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (g : Gal(E/K))
    {u : AmbNormOne fan} (hu : u ∈ ambPrincipal fan) :
    ambGaloisAct fan g u ∈ ambPrincipal fan := by
  intro i _
  choose α hα using fun j : ↥(baseCone fan) => hu j trivial
  let μ_i := ρ g⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)
  refine ⟨g • ∏ j : ↥(baseCone fan), (α j) ^ (fan.rayGen j.1 μ_i), ?_⟩
  apply Subtype.ext
  change Idele.diag (g • ∏ j : ↥(baseCone fan), (α j) ^ (fan.rayGen j.1 μ_i)) =
    g • adelicCharEval fan (fun j => (u j).1) μ_i
  rw [← Idele.smul_diag, map_prod]
  congr 1
  unfold adelicCharEval
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_zpow]
  dsimp only
  have hj : (u j).1 = Idele.diag (α j) := congrArg Subtype.val (hα j).symm
  rw [hj]

/-- Norm-`1` adelic torus `T(𝔸_K)^1 = (AmbNormOne Σ)^{Gal(E/K)}`. -/
def AdelicTorusNormOne {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Subgroup (AmbNormOne fan) where
  carrier := {u : AmbNormOne fan | ∀ g : Gal(E/K), ambGaloisAct fan g u = u}
  one_mem' g := map_one (ambGaloisAct fan g)
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  inv_mem' {a} ha g := by rw [map_inv, ha g]

lemma mem_adelicTorusNormOne_iff {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : AmbNormOne fan) :
    u ∈ AdelicTorusNormOne fan ↔
      ∀ (σ : Gal(E/K)) (μ : M),
        adelicCharEval fan (fun j => (u j).1) (ρ σ μ) =
          σ • adelicCharEval fan (fun j => (u j).1) μ := by
  constructor
  · intro hu σ μ
    have hact := congrArg (fun v : AmbNormOne fan =>
      adelicCharEval fan (fun j => (v j).1) (ρ σ μ)) (hu σ)
    rw [adelicCharEval_ambGaloisAct] at hact
    have hinv : ρ σ⁻¹ (ρ σ μ) = μ := by
      change ((ρ σ⁻¹ * ρ σ) μ) = μ
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hinv] at hact
    exact hact.symm
  · intro heq g
    funext i
    apply Subtype.ext
    change g • adelicCharEval fan (fun j => (u j).1)
      (ρ g⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) = (u i).1
    rw [← heq g (ρ g⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1))]
    have hinv : ρ g (ρ g⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) =
        fan.dualChar (baseCone fan) (baseCone_mem fan) i.1 := by
      change ((ρ g * ρ g⁻¹) _) = _
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hinv, adelicCharEval_dualChar]

/-- Principal adelic embedding `T(K) →* AdelicTorusNormOne Σ`. -/
def torusToAdelic {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    Multiplicative (TorusPoint K E M ρ) →* AdelicTorusNormOne fan where
  toFun t :=
    ⟨fun i => diagNormOne E
        (Additive.toMul (t.toAdd.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1))),
      (mem_adelicTorusNormOne_iff fan _).mpr fun σ μ => by
        have hval : ∀ ν : M,
            adelicCharEval fan
              (fun j => (diagNormOne E (Additive.toMul
                (t.toAdd.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) j.1)))).1) ν =
            Idele.diag (Additive.toMul (t.toAdd.toHom ν)) := by
          intro ν
          conv_rhs => rw [fan.smooth_span (baseCone_mem fan) ν]
          rw [map_sum, toMul_sum, map_prod, ← Finset.prod_coe_sort (baseCone fan)]
          unfold adelicCharEval
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_zsmul, toMul_zsmul, map_zpow]
          rfl
        rw [hval (ρ σ μ), hval μ, Idele.smul_diag]
        congr 1
        apply Units.ext
        exact t.toAdd.galois_equivariant σ μ⟩
  map_one' := by
    apply Subtype.ext
    funext i
    change diagNormOne E (Additive.toMul ((0 : M →+ Additive Eˣ) _)) = 1
    simp [toMul_zero]
  map_mul' t₁ t₂ := by
    apply Subtype.ext
    funext i
    change diagNormOne E (Additive.toMul ((t₁.toAdd + t₂.toAdd).toHom _)) = _
    rw [torusPoint_add_toHom, AddMonoidHom.add_apply, toMul_add, map_mul]
    rfl

/-- Principal subgroup `T(K) ≤ AdelicTorusNormOne Σ`. -/
def principalAdelicTorus {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Subgroup (AdelicTorusNormOne fan) :=
  (torusToAdelic fan).range

private lemma mem_principalAdelicTorus_iff {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (h : AdelicTorusNormOne fan) :
    h ∈ principalAdelicTorus fan ↔ h.1 ∈ ambPrincipal fan := by
  constructor
  · rintro ⟨t, rfl⟩ i _
    exact ⟨Additive.toMul (t.toAdd.toHom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)), rfl⟩
  · intro hprin
    choose α hα using fun i : ↥(baseCone fan) => hprin i trivial
    let hom : M →+ Additive Eˣ :=
      { toFun := fun μ =>
          Additive.ofMul (∏ i : ↥(baseCone fan), (α i) ^ (fan.rayGen i.1 μ))
        map_zero' := by simp
        map_add' := fun μ₁ μ₂ => by
          rw [← ofMul_mul, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => by rw [map_add, zpow_add] }
    have hdiag : ∀ μ : M,
        Idele.diag (Additive.toMul (hom μ)) =
          adelicCharEval fan (fun j => (h.1 j).1) μ := by
      intro μ
      dsimp only [hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
      rw [map_prod]
      unfold adelicCharEval
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow]
      dsimp only
      have hi : (h.1 i).1 = Idele.diag (α i) := congrArg Subtype.val (hα i).symm
      rw [hi]
    have hgal : ∀ (σ : Gal(E/K)) (μ : M),
        ((Additive.toMul (hom (ρ σ μ)) : Eˣ) : E) =
          σ ((Additive.toMul (hom μ) : Eˣ) : E) := by
      intro σ μ
      have heq := (mem_adelicTorusNormOne_iff fan h.1).mp h.2 σ μ
      rw [← hdiag (ρ σ μ), ← hdiag μ, Idele.smul_diag] at heq
      exact congrArg Units.val (Idele.diag_injective heq)
    let t : TorusPoint K E M ρ := ⟨hom, hgal⟩
    refine ⟨Multiplicative.ofAdd t, ?_⟩
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change Idele.diag (Additive.toMul (hom (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1))) =
      (h.1 i).1
    rw [hdiag, adelicCharEval_dualChar]

/-- **Cocompactness of `T(𝔸_K)^1 / T(K)`** (`AdelicTorusNormOne Σ ⧸ principalAdelicTorus Σ`),
deduced from `CompactSpace (IdeleNormOne E ⧸ principalNormOne E)` and discreteness of `Eˣ`. -/
instance compactSpace_adelicTorusNormOne_quot {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    CompactSpace (AdelicTorusNormOne fan ⧸ principalAdelicTorus fan) :=
  compactSpace_fixedSubgroup_quot (ambPrincipal fan) (ambGaloisAct fan)
    (ambGaloisAct_one fan) (ambGaloisAct_mul fan) (continuous_ambGaloisAct fan)
    (fun g {_} hu => ambGaloisAct_mem_ambPrincipal fan g hu)
    (AdelicTorusNormOne fan) (fun _ => Iff.rfl)
    (principalAdelicTorus fan) (mem_principalAdelicTorus_iff fan)

end AdelicTorusCompactness

/-! ## 3A. Spherical Toric Quotient `SphericalToricGroup`, Height Factorization, and Discreteness -/

section SphericalToricQuotient

/-- Real cocharacter `M →+ ℝ` associated to a cone-coordinate vector `x : baseCone Σ → ℝ`. -/
def cocharRealOfCone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (x : ↥(baseCone fan) → ℝ) : M →+ ℝ where
  toFun μ := ∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ : ℝ) * x i
  map_zero' := by simp
  map_add' μ₁ μ₂ := by
    simp only [map_add, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- Cone-coordinate vector `baseCone Σ → ℝ` of a real cocharacter `φ : M →+ ℝ`. -/
def coneOfCocharReal {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (φ : M →+ ℝ) : ↥(baseCone fan) → ℝ :=
  fun i => φ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)

lemma cocharRealOfCone_coneOfCocharReal {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (φ : M →+ ℝ) :
    cocharRealOfCone fan (coneOfCocharReal fan φ) = φ := by
  ext μ
  change ∑ i : ↥(baseCone fan),
    (fan.rayGen i.1 μ : ℝ) * φ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) = φ μ
  conv_rhs => rw [fan.smooth_span (baseCone_mem fan) μ]
  rw [map_sum, ← Finset.sum_coe_sort (baseCone fan)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul]

lemma coneOfCocharReal_cocharRealOfCone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (x : ↥(baseCone fan) → ℝ) :
    coneOfCocharReal fan (cocharRealOfCone fan x) = x := by
  funext i
  change ∑ j : ↥(baseCone fan),
    (fan.rayGen j.1 (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) : ℝ) * x j = x i
  rw [Finset.sum_eq_single i]
  · rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 i.2,
      ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    simp
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
    rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 j.2,
      ite_eq_right_iff.mpr (fun h => (hne h).elim)]
    simp
  · intro h; exact (h (Finset.mem_univ i)).elim

@[simp]
lemma cocharRealOfCone_zero {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    cocharRealOfCone fan (0 : ↥(baseCone fan) → ℝ) = 0 := by
  ext μ; simp [cocharRealOfCone]

lemma cocharRealOfCone_add {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (x y : ↥(baseCone fan) → ℝ) :
    cocharRealOfCone fan (x + y) = cocharRealOfCone fan x + cocharRealOfCone fan y := by
  ext μ
  change ∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ : ℝ) * (x i + y i) = _
  simp only [mul_add, Finset.sum_add_distrib, AddMonoidHom.add_apply]
  rfl

lemma cocharRealOfCone_smul {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (c : ℝ) (x : ↥(baseCone fan) → ℝ) (μ : M) :
    cocharRealOfCone fan (c • x) μ = c * cocharRealOfCone fan x μ := by
  change ∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ : ℝ) * (c * x i) =
    c * ∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ : ℝ) * x i
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Integer cocharacter `M →+ ℤ` associated to an integer cone-coordinate vector
`c : baseCone Σ → ℤ`. -/
def cocharIntOfCone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (c : ↥(baseCone fan) → ℤ) : M →+ ℤ where
  toFun μ := ∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ) * c i
  map_zero' := by simp
  map_add' μ₁ μ₂ := by simp only [map_add, add_mul, Finset.sum_add_distrib]

/-- Integer cone-coordinate vector `baseCone Σ → ℤ` of an integer cocharacter `ψ : M →+ ℤ`. -/
def coneOfCocharInt {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (ψ : M →+ ℤ) : ↥(baseCone fan) → ℤ :=
  fun i => ψ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)

lemma cocharIntOfCone_coneOfCocharInt {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (ψ : M →+ ℤ) :
    cocharIntOfCone fan (coneOfCocharInt fan ψ) = ψ := by
  ext μ
  change ∑ i : ↥(baseCone fan),
    (fan.rayGen i.1 μ) * ψ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) = ψ μ
  conv_rhs => rw [fan.smooth_span (baseCone_mem fan) μ]
  rw [map_sum, ← Finset.sum_coe_sort (baseCone fan)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, smul_eq_mul]

lemma coneOfCocharInt_cocharIntOfCone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (c : ↥(baseCone fan) → ℤ) :
    coneOfCocharInt fan (cocharIntOfCone fan c) = c := by
  funext i
  change ∑ j : ↥(baseCone fan),
    (fan.rayGen j.1 (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)) * c j = c i
  rw [Finset.sum_eq_single i]
  · rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 i.2,
      ite_eq_left_iff.mpr (fun h => (h rfl).elim), one_mul]
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
    rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 j.2,
      ite_eq_right_iff.mpr (fun h => (hne h).elim), zero_mul]
  · intro h; exact (h (Finset.mem_univ i)).elim

@[simp]
lemma cocharIntOfCone_zero {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    cocharIntOfCone fan (0 : ↥(baseCone fan) → ℤ) = 0 := by
  ext μ; simp [cocharIntOfCone]

private lemma cocharIntOfCone_add {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (a b : ↥(baseCone fan) → ℤ) :
    cocharIntOfCone fan (a + b) = cocharIntOfCone fan a + cocharIntOfCone fan b := by
  ext μ
  change ∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ) * (a i + b i) = _
  simp only [mul_add, Finset.sum_add_distrib, AddMonoidHom.add_apply]
  rfl

lemma cast_cocharIntOfCone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (c : ↥(baseCone fan) → ℤ) :
    (Int.castAddHom ℝ).comp (cocharIntOfCone fan c) =
      cocharRealOfCone fan (fun i => (c i : ℝ)) := by
  ext μ
  change ((∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ) * c i : ℤ) : ℝ) =
    ∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ : ℝ) * (c i : ℝ)
  push_cast
  rfl

/-- Continuity of `x ↦ fanLogAnticanonical Σ m (cocharRealOfCone Σ x)` on `baseCone Σ → ℝ`. -/
lemma continuous_fanLogAnticanonical_cone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) :
    Continuous (fun x : ↥(baseCone fan) → ℝ =>
      fanLogAnticanonical fan m (cocharRealOfCone fan x)) := by
  let S_cone (τ : Finset R) (hτ : τ ∈ fan.maxCones) : Set (↥(baseCone fan) → ℝ) :=
    {x | ∀ i ∈ τ, 0 ≤ cocharRealOfCone fan x (fan.dualChar τ hτ i)}
  let f_cone (τ : Finset R) (hτ : τ ∈ fan.maxCones) (x : ↥(baseCone fan) → ℝ) : ℝ :=
    ∑ i ∈ τ, (1 / (m i : ℝ)) * cocharRealOfCone fan x (fan.dualChar τ hτ i)
  have heval_cont (μ : M) : Continuous (fun x : ↥(baseCone fan) → ℝ => cocharRealOfCone fan x μ) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
  have hS_closed (τ : Finset R) (hτ : τ ∈ fan.maxCones) : IsClosed (S_cone τ hτ) := by
    have heq : S_cone τ hτ =
        ⋂ i : ↥τ, {x : ↥(baseCone fan) → ℝ |
          0 ≤ cocharRealOfCone fan x (fan.dualChar τ hτ i.1)} := by
      ext x
      simp only [S_cone, Set.mem_iInter, Set.mem_ofPred, Subtype.forall]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (heval_cont _)
  have hf_cont (τ : Finset R) (hτ : τ ∈ fan.maxCones) : Continuous (f_cone τ hτ) :=
    continuous_finsetSum τ fun i _ => continuous_const.mul (heval_cont _)
  rw [continuous_iff_continuousAt]
  intro x₀
  let bad : Finset (↥fan.maxCones) :=
    Finset.univ.filter fun c => x₀ ∉ S_cone c.1 c.2
  let U : Set (↥(baseCone fan) → ℝ) := ⋂ c ∈ bad, (S_cone c.1 c.2)ᶜ
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun c _ => (hS_closed c.1 c.2).isOpen_compl
  have hx₀U : x₀ ∈ U :=
    Set.mem_iInter₂.mpr fun c hc => (Finset.mem_filter.mp hc).2
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hgood_delta : ∀ c : ↥fan.maxCones, c ∉ bad →
      ∃ δ > 0, ∀ x, dist x x₀ < δ → |f_cone c.1 c.2 x - f_cone c.1 c.2 x₀| < ε := by
    intro c _
    exact Metric.continuousAt_iff.mp (hf_cont c.1 c.2).continuousAt ε hε
  obtain ⟨δ_U, hδU_pos, hδU_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  let good : Finset (↥fan.maxCones) := Finset.univ.filter fun c => c ∉ bad
  have hgood_ne : good.attach.Nonempty := by
    obtain ⟨τ₀, hτ₀, hx₀_τ₀⟩ := fan.fan_complete (cocharRealOfCone fan x₀)
    have hnot : (⟨τ₀, hτ₀⟩ : ↥fan.maxCones) ∉ bad := fun hb =>
      (Finset.mem_filter.mp hb).2 hx₀_τ₀
    exact ⟨⟨⟨τ₀, hτ₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩,
      Finset.mem_attach _ _⟩
  choose δ_fn hδ_pos hδ_bd using fun c : ↥good => hgood_delta c.1 (Finset.mem_filter.mp c.2).2
  let δ_all : ℝ := good.attach.inf' hgood_ne (fun c => min δ_U (δ_fn c))
  have hδ_all_pos : 0 < δ_all := by
    rw [Finset.lt_inf'_iff]
    intro c _
    exact lt_min hδU_pos (hδ_pos c)
  refine ⟨δ_all, hδ_all_pos, fun x hx => ?_⟩
  have hx_lt_U : dist x x₀ < δ_U := by
    obtain ⟨c₀, hc₀⟩ := hgood_ne
    have hle : δ_all ≤ min δ_U (δ_fn c₀) := Finset.inf'_le _ hc₀
    exact hx.trans_le (hle.trans (min_le_left _ _))
  have hxU : x ∈ U := hδU_sub hx_lt_U
  obtain ⟨τ, hτ, hx_τ⟩ := fan.fan_complete (cocharRealOfCone fan x)
  have hc_not_bad : (⟨τ, hτ⟩ : ↥fan.maxCones) ∉ bad := by
    intro hbad
    exact Set.mem_iInter₂.mp hxU ⟨τ, hτ⟩ hbad hx_τ
  have hx₀_τ : x₀ ∈ S_cone τ hτ := by
    by_contra hnot
    exact hc_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  have heq_x : fanLogAnticanonical fan m (cocharRealOfCone fan x) = f_cone τ hτ x :=
    fanLogAnticanonical_eq_of_mem_cone fan m _ hτ hx_τ
  have heq_x₀ : fanLogAnticanonical fan m (cocharRealOfCone fan x₀) = f_cone τ hτ x₀ :=
    fanLogAnticanonical_eq_of_mem_cone fan m _ hτ hx₀_τ
  rw [Real.dist_eq, heq_x, heq_x₀]
  let cg : ↥good := ⟨⟨τ, hτ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_not_bad⟩⟩
  have hle : δ_all ≤ min δ_U (δ_fn cg) := Finset.inf'_le _ (Finset.mem_attach _ cg)
  exact hδ_bd cg x (hx.trans_le (hle.trans (min_le_right _ _)))

/-- Positive homogeneity of `fanLogAnticanonical Σ m`. -/
lemma fanLogAnticanonical_realSmul {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) {c : ℝ} (hc : 0 ≤ c) (φ : M →+ ℝ) :
    fanLogAnticanonical fan m
      ({ toFun := fun μ => c * φ μ
         map_zero' := by simp
         map_add' := fun a b => by simp [mul_add] } : M →+ ℝ) =
      c * fanLogAnticanonical fan m φ := by
  let τ := (fan.fan_complete φ).choose
  let hτ := (fan.fan_complete φ).choose_spec.choose
  have hφ_τ : ∀ i ∈ τ, 0 ≤ φ (fan.dualChar τ hτ i) :=
    (fan.fan_complete φ).choose_spec.choose_spec
  have hcφ_τ : ∀ i ∈ τ, 0 ≤ c * φ (fan.dualChar τ hτ i) :=
    fun i hi => mul_nonneg hc (hφ_τ i hi)
  rw [fanLogAnticanonical_eq_of_mem_cone fan m _ hτ hcφ_τ,
    fanLogAnticanonical_eq_of_mem_cone fan m φ hτ hφ_τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (1 / (m i : ℝ)) * (c * φ (fan.dualChar τ hτ i)) =
    c * ((1 / (m i : ℝ)) * φ (fan.dualChar τ hτ i))
  ring

/-- `Gal(E/K)`-equivariance of the dual cone basis `{m_{τ, i} : i ∈ τ}`. -/
lemma dualChar_galois_eq {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (σ : Gal(E/K))
    {τ : Finset R} (hτ : τ ∈ fan.maxCones) {i : R} (hi : i ∈ τ) :
    ρ σ⁻¹ (fan.dualChar (τ.map (fan.rayAct σ).toEmbedding)
      (fan.maxCones_equivariant σ hτ) (fan.rayAct σ i)) =
      fan.dualChar τ hτ i := by
  let τ' := τ.map (fan.rayAct σ).toEmbedding
  have hτ' : τ' ∈ fan.maxCones := fan.maxCones_equivariant σ hτ
  let lhs := ρ σ⁻¹ (fan.dualChar τ' hτ' (fan.rayAct σ i))
  have hpair : ∀ j ∈ τ, fan.rayGen j lhs = fan.rayGen j (fan.dualChar τ hτ i) := by
    intro j hj
    have heq := fan.rayGen_equivariant σ j lhs
    have hσ_lhs : ρ σ lhs = fan.dualChar τ' hτ' (fan.rayAct σ i) := by
      dsimp only [lhs]
      change ((ρ σ * ρ σ⁻¹) _) = _
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [← heq, hσ_lhs,
      fan.smooth_dual_pairing hτ'
        (show fan.rayAct σ i ∈ τ' from Finset.mem_map_of_mem _ hi)
        (show fan.rayAct σ j ∈ τ' from Finset.mem_map_of_mem _ hj),
      fan.smooth_dual_pairing hτ hi hj]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : fan.rayAct σ i ≠ fan.rayAct σ j :=
        fun h => hij ((fan.rayAct σ).injective h)
      simp [hij, hne]
  exact (fan.smooth_span hτ lhs).trans
    ((Finset.sum_congr rfl fun j hj => by rw [hpair j hj]).trans
      (fan.smooth_span hτ (fan.dualChar τ hτ i)).symm)

/-- `Gal(E/K)`-invariance of `fanLogAnticanonical Σ m` for `G`-invariant weights `m`. -/
private lemma fanLogAnticanonical_galois_invariant {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (σ : Gal(E/K)) (φ : M →+ ℝ) :
    fanLogAnticanonical fan m
      ({ toFun := fun μ => φ (ρ σ⁻¹ μ)
         map_zero' := by simp
         map_add' := fun a b => by simp } : M →+ ℝ) =
      fanLogAnticanonical fan m φ := by
  let τ := (fan.fan_complete φ).choose
  let hτ := (fan.fan_complete φ).choose_spec.choose
  have hφ_τ : ∀ i ∈ τ, 0 ≤ φ (fan.dualChar τ hτ i) :=
    (fan.fan_complete φ).choose_spec.choose_spec
  let τ' := τ.map (fan.rayAct σ).toEmbedding
  have hτ' : τ' ∈ fan.maxCones := fan.maxCones_equivariant σ hτ
  let φ' : M →+ ℝ :=
    { toFun := fun μ => φ (ρ σ⁻¹ μ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hφ'_τ' : ∀ i' ∈ τ', 0 ≤ φ' (fan.dualChar τ' hτ' i') := by
    intro i' hi'
    rcases Finset.mem_map.mp hi' with ⟨i, hi, rfl⟩
    change 0 ≤ φ (ρ σ⁻¹ (fan.dualChar τ' hτ' (fan.rayAct σ i)))
    rw [dualChar_galois_eq fan σ hτ hi]
    exact hφ_τ i hi
  rw [fanLogAnticanonical_eq_of_mem_cone fan m φ' hτ' hφ'_τ',
    fanLogAnticanonical_eq_of_mem_cone fan m φ hτ hφ_τ, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  change (1 / (m (fan.rayAct σ i) : ℝ)) * φ (ρ σ⁻¹ (fan.dualChar τ' hτ' (fan.rayAct σ i))) =
    (1 / (m i : ℝ)) * φ (fan.dualChar τ hτ i)
  rw [hm_gal σ i, dualChar_galois_eq fan σ hτ hi]

/-- Abstract ray-multiplicity vector `ℕ^R` of any integer cocharacter `ψ : M →+ ℤ`. -/
def cocharRayMult {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (ψ : M →+ ℤ) : R → ℕ :=
  let xℝ : M →+ ℝ := (Int.castAddHom ℝ).comp ψ
  let τ := (fan.fan_complete xℝ).choose
  let hτ := (fan.fan_complete xℝ).choose_spec.choose
  fun i => if i ∈ τ then (ψ (fan.dualChar τ hτ i)).toNat else 0

lemma cocharRayMult_eq_of_mem_cone {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (ψ : M →+ ℤ)
    {τ : Finset R} (hτ : τ ∈ fan.maxCones)
    (hψ : ∀ i ∈ τ, 0 ≤ ψ (fan.dualChar τ hτ i)) :
    cocharRayMult fan ψ = fun i => if i ∈ τ then (ψ (fan.dualChar τ hτ i)).toNat else 0 := by
  funext i
  let xℝ : M →+ ℝ := (Int.castAddHom ℝ).comp ψ
  have hxℝ (μ : M) : xℝ μ = (ψ μ : ℝ) := rfl
  let τ₀ := (fan.fan_complete xℝ).choose
  let hτ₀ := (fan.fan_complete xℝ).choose_spec.choose
  have hx₀ : ∀ j ∈ τ₀, 0 ≤ xℝ (fan.dualChar τ₀ hτ₀ j) :=
    (fan.fan_complete xℝ).choose_spec.choose_spec
  have hx : ∀ j ∈ τ, 0 ≤ xℝ (fan.dualChar τ hτ j) := fun j hj => by
    rw [hxℝ]
    exact_mod_cast hψ j hj
  change (if i ∈ τ₀ then (ψ (fan.dualChar τ₀ hτ₀ i)).toNat else 0) =
    if i ∈ τ then (ψ (fan.dualChar τ hτ i)).toNat else 0
  by_cases hi₀ : i ∈ τ₀
  · by_cases hpos₀ : 0 < ψ (fan.dualChar τ₀ hτ₀ i)
    · have hposℝ : 0 < xℝ (fan.dualChar τ₀ hτ₀ i) := by rw [hxℝ]; exact_mod_cast hpos₀
      obtain ⟨hi_τ, heqℝ⟩ := fan.fan_cone_inter xℝ hτ₀ hτ hx₀ hx i hi₀ hposℝ
      have heqℤ : ψ (fan.dualChar τ₀ hτ₀ i) = ψ (fan.dualChar τ hτ i) :=
        Int.cast_injective (α := ℝ) heqℝ
      simp [hi₀, hi_τ, heqℤ]
    · have h0₀ : ψ (fan.dualChar τ₀ hτ₀ i) = 0 := by
        have hnnℝ := hx₀ i hi₀
        rw [hxℝ] at hnnℝ
        have hnn : 0 ≤ ψ (fan.dualChar τ₀ hτ₀ i) := by exact_mod_cast hnnℝ
        omega
      by_cases hi_τ : i ∈ τ
      · have h0 : ψ (fan.dualChar τ hτ i) = 0 := by
          by_contra hne
          have hpos : 0 < ψ (fan.dualChar τ hτ i) := lt_of_le_of_ne (hψ i hi_τ) (Ne.symm hne)
          have hposℝ : 0 < xℝ (fan.dualChar τ hτ i) := by rw [hxℝ]; exact_mod_cast hpos
          obtain ⟨_, heqℝ⟩ := fan.fan_cone_inter xℝ hτ hτ₀ hx hx₀ i hi_τ hposℝ
          have heqℤ : ψ (fan.dualChar τ hτ i) = ψ (fan.dualChar τ₀ hτ₀ i) :=
            Int.cast_injective (α := ℝ) heqℝ
          omega
        simp [hi₀, hi_τ, h0₀, h0]
      · simp [hi₀, hi_τ, h0₀]
  · by_cases hi_τ : i ∈ τ
    · have h0 : ψ (fan.dualChar τ hτ i) = 0 := by
        by_contra hne
        have hpos : 0 < ψ (fan.dualChar τ hτ i) := lt_of_le_of_ne (hψ i hi_τ) (Ne.symm hne)
        have hposℝ : 0 < xℝ (fan.dualChar τ hτ i) := by rw [hxℝ]; exact_mod_cast hpos
        exact hi₀ (fan.fan_cone_inter xℝ hτ hτ₀ hx hx₀ i hi_τ hposℝ).1
      simp [hi₀, hi_τ, h0]
    · simp [hi₀, hi_τ]

lemma cocharRayMult_galois {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (σ : Gal(E/K)) (ψ : M →+ ℤ) :
    cocharRayMult fan
      ({ toFun := fun μ => ψ (ρ σ⁻¹ μ)
         map_zero' := by simp
         map_add' := fun a b => by simp } : M →+ ℤ) =
      fun j => cocharRayMult fan ψ (fan.rayAct σ⁻¹ j) := by
  let xℝ : M →+ ℝ := (Int.castAddHom ℝ).comp ψ
  let τ := (fan.fan_complete xℝ).choose
  let hτ := (fan.fan_complete xℝ).choose_spec.choose
  have hψ_τ : ∀ i ∈ τ, 0 ≤ ψ (fan.dualChar τ hτ i) := fun i hi => by
    have h : (0 : ℝ) ≤ (ψ (fan.dualChar τ hτ i) : ℝ) :=
      (fan.fan_complete xℝ).choose_spec.choose_spec i hi
    exact_mod_cast h
  let τ' := τ.map (fan.rayAct σ).toEmbedding
  have hτ' : τ' ∈ fan.maxCones := fan.maxCones_equivariant σ hτ
  let ψ' : M →+ ℤ :=
    { toFun := fun μ => ψ (ρ σ⁻¹ μ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hψ'_τ' : ∀ j ∈ τ', 0 ≤ ψ' (fan.dualChar τ' hτ' j) := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    change 0 ≤ ψ (ρ σ⁻¹ (fan.dualChar τ' hτ' (fan.rayAct σ i)))
    rw [dualChar_galois_eq fan σ hτ hi]
    exact hψ_τ i hi
  rw [cocharRayMult_eq_of_mem_cone fan ψ' hτ' hψ'_τ',
    cocharRayMult_eq_of_mem_cone fan ψ hτ hψ_τ]
  funext j
  have hmem : j ∈ τ' ↔ fan.rayAct σ⁻¹ j ∈ τ := by
    constructor
    · intro hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      have hinv : fan.rayAct σ⁻¹ (fan.rayAct σ i) = i := by
        change ((fan.rayAct σ⁻¹ * fan.rayAct σ) i) = i
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      change fan.rayAct σ⁻¹ (fan.rayAct σ i) ∈ τ
      rwa [hinv]
    · intro hi
      have hact : fan.rayAct σ (fan.rayAct σ⁻¹ j) = j := by
        change ((fan.rayAct σ * fan.rayAct σ⁻¹) j) = j
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [← hact]
      exact Finset.mem_map_of_mem _ hi
  by_cases hj : j ∈ τ'
  · have hi : fan.rayAct σ⁻¹ j ∈ τ := hmem.mp hj
    have hact : fan.rayAct σ (fan.rayAct σ⁻¹ j) = j := by
      change ((fan.rayAct σ * fan.rayAct σ⁻¹) j) = j
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    dsimp only
    rw [ite_eq_left hj, ite_eq_left hi]
    change (ψ (ρ σ⁻¹ (fan.dualChar τ' hτ' j))).toNat = _
    conv_lhs => rw [← hact]
    rw [dualChar_galois_eq fan σ hτ hi]
  · have hi : fan.rayAct σ⁻¹ j ∉ τ := fun h => hj (hmem.mpr h)
    dsimp only
    rw [ite_eq_right hj, ite_eq_right hi]

/-- Chosen infinite place of `E` above `v : InfinitePlace K`. -/
def chosenInfAbove (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : InfinitePlace K) : InfinitePlace E :=
  match (Classical.arbitrary (Place.Above (algebraMap K E) (.inf v))) with
  | ⟨.inf w, _⟩ => w
  | ⟨.fin _, hw⟩ => False.elim (by cases hw)

lemma chosenInfAbove_comap (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : InfinitePlace K) :
    (chosenInfAbove K E v).comap (algebraMap K E) = v := by
  unfold chosenInfAbove
  rcases Classical.arbitrary (Place.Above (algebraMap K E) (.inf v)) with ⟨w_inf | w_fin, hw⟩
  · exact Place.inf.inj hw
  · cases hw

/-- Chosen finite place of `E` above `v : FinPlace K`. -/
def chosenFinAbove (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinPlace K) : FinPlace E :=
  (Classical.arbitrary (FinPlace.Above (algebraMap K E) v)).1

lemma chosenFinAbove_comap (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinPlace K) :
    (chosenFinAbove K E v).comap (algebraMap K E) = v :=
  (Classical.arbitrary (FinPlace.Above (algebraMap K E) v)).2

/-- `H_v`-invariant real cocharacter subspace `(N_ℝ)^{H_v} ≤ (baseCone Σ → ℝ)` at an archimedean
place `v : InfinitePlace K`. -/
def ArchToricFiber {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) :
    Submodule ℝ (↥(baseCone fan) → ℝ) where
  carrier :=
    {x : ↥(baseCone fan) → ℝ |
      ∀ σ : Gal(E/K),
        σ • Place.inf (chosenInfAbove K E v) = Place.inf (chosenInfAbove K E v) →
        ∀ μ : M, cocharRealOfCone fan x (ρ σ μ) = cocharRealOfCone fan x μ}
  add_mem' {x y} hx hy σ hσ μ := by
    rw [cocharRealOfCone_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      hx σ hσ μ, hy σ hσ μ]
  zero_mem' _ _ _ := by simp
  smul_mem' c {x} hx σ hσ μ := by
    rw [cocharRealOfCone_smul, cocharRealOfCone_smul, hx σ hσ μ]

/-- Global archimedean toric vector space `V_∞ = ∏_{v ∣ ∞_K} (N_ℝ)^{H_v}`. -/
abbrev ArchToricSpace {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Type _ :=
  ∀ v : InfinitePlace K, ↥(ArchToricFiber fan v)

/-- `D_v`-invariant integer cocharacter subgroup `N^{D_v} ≤ (baseCone Σ → ℤ)` at a finite place
`v : FinPlace K`. -/
def DiscToricFiber {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : FinPlace K) :
    AddSubgroup (↥(baseCone fan) → ℤ) where
  carrier :=
    {c : ↥(baseCone fan) → ℤ |
      ∀ σ : Gal(E/K),
        σ • (chosenFinAbove K E v) = chosenFinAbove K E v →
        ∀ μ : M, cocharIntOfCone fan c (ρ σ μ) = cocharIntOfCone fan c μ}
  add_mem' {a b} ha hb σ hσ μ := by
    rw [cocharIntOfCone_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      ha σ hσ μ, hb σ hσ μ]
  zero_mem' _ _ _ := by simp
  neg_mem' {a} ha σ hσ μ := by
    change ∑ i : ↥(baseCone fan), (fan.rayGen i.1 (ρ σ μ)) * (-a i) =
      ∑ i : ↥(baseCone fan), (fan.rayGen i.1 μ) * (-a i)
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    exact neg_inj.mpr (ha σ hσ μ)

/-- Countable discrete direct-sum finite-place valuation group `D_fin = ⨁_{v ∤ ∞_K} N^{D_v}`. -/
abbrev DiscToricSpace {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Type _ :=
  Π₀ v : FinPlace K, ↥(DiscToricFiber fan v)

instance instTopologicalSpaceDiscToricSpace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : TopologicalSpace (DiscToricSpace fan) :=
  ⊥

instance instDiscreteTopologyDiscToricSpace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : DiscreteTopology (DiscToricSpace fan) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroupDiscToricSpace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : IsTopologicalAddGroup (DiscToricSpace fan) := by
  have : DiscreteTopology (DiscToricSpace fan × DiscToricSpace fan) := inferInstance
  exact { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }

instance instCountableFinPlace (K : Type*) [Field K] [NumberField K] : Countable (FinPlace K) :=
  Function.Injective.countable (f := Place.fin (K := K)) fun _ _ h => Place.fin.inj h

instance instCountableDiscToricSpace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Countable (DiscToricSpace fan) := by
  classical
  have _ : ∀ v : FinPlace K, Countable ↥(DiscToricFiber fan v) := fun _ =>
    Subtype.val_injective.countable
  let Pair := Σ v : FinPlace K, ↥(DiscToricFiber fan v)
  let graph (d : DiscToricSpace fan) : Finset Pair :=
    d.support.image fun v => (⟨v, d v⟩ : Pair)
  have hgraph_inj : Function.Injective graph := by
    intro d₁ d₂ h
    refine DFinsupp.ext fun v => ?_
    by_cases hv₁ : d₁ v = 0
    · by_cases hv₂ : d₂ v = 0
      · rw [hv₁, hv₂]
      · exfalso
        have hmem : (⟨v, d₂ v⟩ : Pair) ∈ graph d₂ :=
          Finset.mem_image_of_mem _ (DFinsupp.mem_support_iff.mpr hv₂)
        rw [← h] at hmem
        obtain ⟨u, hu_supp, hu_eq⟩ := Finset.mem_image.mp hmem
        cases (Sigma.mk.inj hu_eq).1
        exact (DFinsupp.mem_support_iff.mp hu_supp) hv₁
    · have hmem : (⟨v, d₁ v⟩ : Pair) ∈ graph d₁ :=
        Finset.mem_image_of_mem _ (DFinsupp.mem_support_iff.mpr hv₁)
      rw [h] at hmem
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hmem
      obtain ⟨rfl, hval⟩ := Sigma.mk.inj hu_eq
      exact (eq_of_heq hval).symm
  exact hgraph_inj.countable

instance instSecondCountableDiscToricSpace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : SecondCountableTopology (DiscToricSpace fan) :=
  DiscreteTopology.secondCountableTopology_of_countable

instance instMeasurableSpaceDiscToricSpace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : MeasurableSpace (DiscToricSpace fan) :=
  borel _

instance instBorelSpaceDiscToricSpace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : BorelSpace (DiscToricSpace fan) :=
  ⟨rfl⟩

/-- Spherical locally compact abelian quotient `SphericalToricGroup Σ = V_∞ × D_fin`. -/
abbrev SphericalToricGroup {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Type _ :=
  ArchToricSpace fan × DiscToricSpace fan

private lemma finPlace_ord_congr {E : Type*} [Field E] [NumberField E]
    {w₁ w₂ : FinPlace E} (hw : w₁ = w₂) (y : Idele E) :
    w₁.ord (y (.fin w₁)) = w₂.ord (y (.fin w₂)) := by
  cases hw; rfl

private lemma idele_smul_norm {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] (σ : Gal(E/K)) (y : Idele E) (p : Place E) :
    ‖(((σ • y) (σ • p) : (σ • p).Completionˣ) : (σ • p).Completion)‖ =
      ‖((y p : p.Completionˣ) : p.Completion)‖ := by
  change ‖((Idele.map (σ : E →+* E) y (σ • p) : (σ • p).Completionˣ) : (σ • p).Completion)‖ = _
  rw [Idele.map_apply_of (Place.comap_smul_self σ p) y]
  exact Place.norm_mapUnits (Place.comap_smul_self σ p) (y p)

private lemma finPlace_smul_ord {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] (σ : Gal(E/K)) (y : Idele E) (w : FinPlace E) :
    (σ • w).ord ((σ • y) (.fin (σ • w))) = w.ord (y (.fin w)) := by
  have hfin : (Place.fin (σ • w)).comap (σ : E →+* E) = Place.fin w := by
    rw [← Place.smul_fin]
    exact Place.comap_smul_self σ (.fin w)
  change (σ • w).ord (Idele.map (σ : E →+* E) y (.fin (σ • w))) = _
  have hrel : (σ • w).relE (σ : E →+* E) = 1 :=
    FinPlace.relE_equiv σ.toRingEquiv (σ • w)
  rw [Idele.map_apply_of hfin y, FinPlace.ord_mapUnits hfin, hrel, Nat.cast_one, one_mul]

/-- Archimedean logarithmic projection `AdelicTorusNormOne Σ → ArchToricSpace Σ`. -/
def adelicToArch {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : AdelicTorusNormOne fan) :
    ArchToricSpace fan :=
  fun v =>
    ⟨fun i => -((Place.inf v).deg : ℝ) *
        Real.log ‖((u.1 i).1 (.inf (chosenInfAbove K E v)) :
          (Place.inf (chosenInfAbove K E v)).Completion)‖,
      fun σ hσ μ => by
        let w_v := chosenInfAbove K E v
        have hval : ∀ ν : M,
            cocharRealOfCone fan
              (fun i => -((Place.inf v).deg : ℝ) *
                Real.log ‖((u.1 i).1 (.inf w_v) : (Place.inf w_v).Completion)‖) ν =
            -((Place.inf v).deg : ℝ) *
              Real.log ‖(adelicCharEval fan (fun j => (u.1 j).1) ν (.inf w_v) :
                (Place.inf w_v).Completion)‖ := by
          intro ν
          unfold cocharRealOfCone adelicCharEval
          dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [Idele.prod_apply, Units.coe_prod, norm_prod,
            Real.log_prod fun i _ =>
              norm_ne_zero_iff.mpr (((u.1 i).1 ^ (fan.rayGen i.1 ν)) (.inf w_v)).ne_zero,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Idele.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow]
          ring
        rw [hval (ρ σ μ), hval μ]
        have heq := (mem_adelicTorusNormOne_iff fan u.1).mp u.2 σ μ
        let y := adelicCharEval fan (fun j => (u.1 j).1) μ
        have hnorm : ‖((adelicCharEval fan (fun j => (u.1 j).1) (ρ σ μ) (.inf w_v) :
              (Place.inf w_v).Completionˣ) : (Place.inf w_v).Completion)‖ =
            ‖((y (.inf w_v) : (Place.inf w_v).Completionˣ) : (Place.inf w_v).Completion)‖ := by
          rw [heq]
          exact (congrArg (fun p : Place E =>
            ‖(((σ • y) p : p.Completionˣ) : p.Completion)‖) hσ).symm.trans
            (idele_smul_norm σ y (.inf w_v))
        rw [hnorm]⟩

lemma adelicToArch_one {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    adelicToArch fan 1 = 0 := by
  funext v
  apply Subtype.ext
  funext i
  let w_v := chosenInfAbove K E v
  change -((Place.inf v).deg : ℝ) *
      Real.log ‖(((1 : Idele E) (.inf w_v) : (Place.inf w_v).Completionˣ) :
        (Place.inf w_v).Completion)‖ = 0
  simp

lemma adelicToArch_mul {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u₁ u₂ : AdelicTorusNormOne fan) :
    adelicToArch fan (u₁ * u₂) = adelicToArch fan u₁ + adelicToArch fan u₂ := by
  funext v
  apply Subtype.ext
  funext i
  let w_v := chosenInfAbove K E v
  change -((Place.inf v).deg : ℝ) *
      Real.log ‖(((u₁.1 i).1 * (u₂.1 i).1) (.inf w_v) : (Place.inf w_v).Completion)‖ =
    (-((Place.inf v).deg : ℝ) *
      Real.log ‖((u₁.1 i).1 (.inf w_v) : (Place.inf w_v).Completion)‖) +
    (-((Place.inf v).deg : ℝ) *
      Real.log ‖((u₂.1 i).1 (.inf w_v) : (Place.inf w_v).Completion)‖)
  have hmul_val : (((u₁.1 i).1 * (u₂.1 i).1) (.inf w_v) : (Place.inf w_v).Completion) =
      ((u₁.1 i).1 (.inf w_v) : (Place.inf w_v).Completion) *
        ((u₂.1 i).1 (.inf w_v) : (Place.inf w_v).Completion) := rfl
  rw [hmul_val, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ((u₁.1 i).1 (.inf w_v)).ne_zero)
      (norm_ne_zero_iff.mpr ((u₂.1 i).1 (.inf w_v)).ne_zero)]
  ring

private lemma continuous_adelicToArch {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    Continuous (adelicToArch fan) := by
  refine continuous_pi fun v => Continuous.subtype_mk (continuous_pi fun i => ?_) _
  let w_v := chosenInfAbove K E v
  have h1 : Continuous (fun u : AdelicTorusNormOne fan =>
      (((u.1 i).1 (.inf w_v) : (Place.inf w_v).Completion))) :=
    Units.continuous_val.comp
      ((Idele.continuous_eval (.inf w_v)).comp
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)))
  refine continuous_const.mul ?_
  exact Real.continuousOn_log.comp_continuous h1.norm fun u =>
    norm_ne_zero_iff.mpr ((u.1 i).1 (.inf w_v)).ne_zero

/-- Local finite-place valuation projection `AdelicTorusNormOne Σ → DiscToricFiber Σ v`. -/
def adelicToDiscAt {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : AdelicTorusNormOne fan) (v : FinPlace K) :
    ↥(DiscToricFiber fan v) :=
  ⟨fun i => (chosenFinAbove K E v).ord ((u.1 i).1 (.fin (chosenFinAbove K E v))),
    fun σ hσ μ => by
      let w_v := chosenFinAbove K E v
      have hval : ∀ ν : M,
          cocharIntOfCone fan (fun i => w_v.ord ((u.1 i).1 (.fin w_v))) ν =
            w_v.ord (adelicCharEval fan (fun j => (u.1 j).1) ν (.fin w_v)) := by
        intro ν
        unfold cocharIntOfCone adelicCharEval
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hord_prod : ∀ (s : Finset (↥(baseCone fan)))
            (f : ↥(baseCone fan) → (Place.fin w_v).Completionˣ),
            w_v.ord (∏ i ∈ s, f i) = ∑ i ∈ s, w_v.ord (f i) := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.prod_insert ha, w_v.ord_mul, Finset.sum_insert ha, ih]
        rw [Idele.prod_apply, hord_prod]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hord_zpow : ∀ (z : (Place.fin w_v).Completionˣ) (n : ℤ),
            w_v.ord (z ^ n) = n * w_v.ord z := by
          intro z n
          rw [w_v.ord_eq_iff, Units.val_zpow_eq_zpow_val, norm_zpow, w_v.norm_eq,
            ← zpow_mul]
          congr 1
          ring
        rw [Idele.zpow_apply, hord_zpow]
      rw [hval (ρ σ μ), hval μ]
      have heq := (mem_adelicTorusNormOne_iff fan u.1).mp u.2 σ μ
      let y := adelicCharEval fan (fun j => (u.1 j).1) μ
      rw [heq, ← finPlace_ord_congr hσ (σ • y)]
      exact finPlace_smul_ord σ y w_v⟩

lemma finite_support_adelicToDiscAt {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : AdelicTorusNormOne fan) :
    {v : FinPlace K | adelicToDiscAt fan u v ≠ 0}.Finite := by
  have hev_i : ∀ i : ↥(baseCone fan),
      ∀ᶠ v : FinPlace K in cofinite,
        (chosenFinAbove K E v).ord ((u.1 i).1 (.fin (chosenFinAbove K E v))) = 0 := by
    intro i
    have hfinE : ∀ᶠ w : FinPlace E in cofinite, (u.1 i).1 (.fin w) ∈ (Place.fin w).subgroup :=
      Place.eventually_iff_fin.mp (u.1 i).1.2
    have hfinK : ∀ᶠ v : FinPlace K in cofinite,
        ∀ w : FinPlace.Above (algebraMap K E) v,
          (u.1 i).1 (.fin w.1) ∈ (Place.fin w.1).subgroup :=
      FinPlace.eventually_above (algebraMap K E) hfinE
    filter_upwards [hfinK] with v hv
    exact Idele.mem_subgroup_ord.mpr (hv ⟨chosenFinAbove K E v, chosenFinAbove_comap K E v⟩)
  have hall : ∀ᶠ v : FinPlace K in cofinite,
      ∀ i : ↥(baseCone fan),
        (chosenFinAbove K E v).ord ((u.1 i).1 (.fin (chosenFinAbove K E v))) = 0 :=
    eventually_all.mpr hev_i
  refine (show {v : FinPlace K | ¬ ∀ i : ↥(baseCone fan),
      (chosenFinAbove K E v).ord ((u.1 i).1 (.fin (chosenFinAbove K E v))) = 0}.Finite from
    hall).subset ?_
  intro v hv hall_v
  apply hv
  apply Subtype.ext
  funext i
  change (chosenFinAbove K E v).ord ((u.1 i).1 (.fin (chosenFinAbove K E v))) = 0
  exact hall_v i

/-- Global finite-place valuation projection `AdelicTorusNormOne Σ → DiscToricSpace Σ`. -/
def adelicToDisc {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : AdelicTorusNormOne fan) :
    DiscToricSpace fan :=
  DFinsupp.mk (finite_support_adelicToDiscAt fan u).toFinset fun v =>
    adelicToDiscAt fan u v.1

lemma adelicToDisc_apply {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u : AdelicTorusNormOne fan) (v : FinPlace K) :
    (adelicToDisc fan u) v = adelicToDiscAt fan u v := by
  unfold adelicToDisc
  rw [DFinsupp.mk_apply]
  split_ifs with h
  · rfl
  · rw [Set.Finite.mem_toFinset] at h
    exact (not_not.mp h).symm

private lemma adelicToDisc_one {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    adelicToDisc fan 1 = 0 := by
  refine DFinsupp.ext fun v => ?_
  rw [adelicToDisc_apply, DFinsupp.zero_apply]
  apply Subtype.ext
  funext i
  change (chosenFinAbove K E v).ord 1 = 0
  simp

private lemma adelicToDisc_mul {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u₁ u₂ : AdelicTorusNormOne fan) :
    adelicToDisc fan (u₁ * u₂) = adelicToDisc fan u₁ + adelicToDisc fan u₂ := by
  refine DFinsupp.ext fun v => ?_
  rw [adelicToDisc_apply, DFinsupp.add_apply, adelicToDisc_apply, adelicToDisc_apply]
  apply Subtype.ext
  funext i
  change (chosenFinAbove K E v).ord
      (((u₁.1 i).1 * (u₂.1 i).1) (.fin (chosenFinAbove K E v))) = _
  have hmul_u : ((u₁.1 i).1 * (u₂.1 i).1) (.fin (chosenFinAbove K E v)) =
      (u₁.1 i).1 (.fin (chosenFinAbove K E v)) *
        (u₂.1 i).1 (.fin (chosenFinAbove K E v)) := rfl
  rw [hmul_u, FinPlace.ord_mul]
  rfl

lemma continuous_adelicToDisc {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    Continuous (adelicToDisc fan) := by
  let U_lvl : Set (AdelicTorusNormOne fan) :=
    ⋂ i : ↥(baseCone fan),
      ((fun u : AdelicTorusNormOne fan => (u.1 i).1) ⁻¹'
        (Idele.level (K := E) (∅ : Set (Place E)) : Set (Idele E)))
  have hU_open : IsOpen U_lvl :=
    isOpen_iInter_of_finite fun i =>
      (Idele.isOpen_level (∅ : Set (Place E))).preimage
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))
  have hU_ker : ∀ u ∈ U_lvl, adelicToDisc fan u = 0 := by
    intro u hu
    refine DFinsupp.ext fun v => ?_
    rw [adelicToDisc_apply, DFinsupp.zero_apply]
    apply Subtype.ext
    funext i
    have hi : (u.1 i).1 ∈ Idele.level (K := E) (∅ : Set (Place E)) :=
      Set.mem_iInter.mp hu i
    have hsub : (u.1 i).1 (.fin (chosenFinAbove K E v)) ∈
        (Place.fin (chosenFinAbove K E v)).subgroup :=
      Idele.mem_level.mp hi (.fin (chosenFinAbove K E v)) (Set.notMem_empty _)
    exact Idele.mem_subgroup_ord.mpr hsub
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [continuousAt_def]
  intro V hV
  have h1U : (1 : AdelicTorusNormOne fan) ∈ U_lvl :=
    Set.mem_iInter.mpr fun _ => (Idele.level (K := E) ∅).one_mem
  have hnhds : ((fun u : AdelicTorusNormOne fan => u₀ * u) '' U_lvl) ∈ 𝓝 u₀ := by
    have hop : IsOpen ((fun u : AdelicTorusNormOne fan => u₀ * u) '' U_lvl) :=
      (Homeomorph.mulLeft u₀).isOpenMap _ hU_open
    exact hop.mem_nhds ⟨1, h1U, mul_one u₀⟩
  refine Filter.mem_of_superset hnhds ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [Set.mem_preimage, adelicToDisc_mul, hU_ker u hu, add_zero]
  exact mem_of_mem_nhds hV

/-- Spherical projection homomorphism `AdelicTorusNormOne Σ →* Multiplicative (SphericalToricGroup Σ)`. -/
def adelicToSpherical {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    AdelicTorusNormOne fan →* Multiplicative (SphericalToricGroup fan) where
  toFun u := Multiplicative.ofAdd (adelicToArch fan u, adelicToDisc fan u)
  map_one' := by
    change Multiplicative.ofAdd (adelicToArch fan 1, adelicToDisc fan 1) = 1
    rw [adelicToArch_one, adelicToDisc_one]
    rfl
  map_mul' u₁ u₂ := by
    change Multiplicative.ofAdd (adelicToArch fan (u₁ * u₂), adelicToDisc fan (u₁ * u₂)) = _
    rw [adelicToArch_mul, adelicToDisc_mul]
    rfl

lemma continuous_adelicToSpherical {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    Continuous (fun u : AdelicTorusNormOne fan =>
      Multiplicative.toAdd (adelicToSpherical fan u)) :=
  (continuous_adelicToArch fan).prodMk (continuous_adelicToDisc fan)

/-- Spherical projection `T(K) →+ SphericalToricGroup Σ` on `K`-rational torus points. -/
def torusToSpherical {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    TorusPoint K E M ρ →+ SphericalToricGroup fan where
  toFun t := Multiplicative.toAdd (adelicToSpherical fan (torusToAdelic fan (Multiplicative.ofAdd t)))
  map_zero' := by
    change Multiplicative.toAdd (adelicToSpherical fan (torusToAdelic fan 1)) = 0
    rw [map_one, map_one]
    rfl
  map_add' t₁ t₂ := by
    change Multiplicative.toAdd (adelicToSpherical fan (torusToAdelic fan
      (Multiplicative.ofAdd t₁ * Multiplicative.ofAdd t₂))) = _
    rw [map_mul, map_mul, toAdd_mul]

/-- Discrete lattice image `Γ_Σ = image(T(K) → SphericalToricGroup Σ)`. -/
def sphericalLattice {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : AddSubgroup (SphericalToricGroup fan) :=
  (torusToSpherical fan).range

/-- Local archimedean log-height `ϕ_{Σ, m}(x_v)` at `v : InfinitePlace K`. -/
def archLocalLogHeight {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) {v : InfinitePlace K}
    (x : ↥(ArchToricFiber fan v)) : ℝ :=
  fanLogAnticanonical fan m (cocharRealOfCone fan x.1)

/-- Local finite-place log-height `(1 / e_v) log(N𝔭_v) ϕ_{Σ, m}(y_v)` at `v : FinPlace K`. -/
def finLocalLogHeight {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (v : FinPlace K)
    (y : ↥(DiscToricFiber fan v)) : ℝ :=
  (1 / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
    Real.log (v.asIdeal.absNorm : ℝ) *
    fanLogAnticanonical fan m (cocharRealOfCone fan (fun i => (y.1 i : ℝ)))

@[simp]
lemma finLocalLogHeight_zero {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (v : FinPlace K) :
    finLocalLogHeight fan m v 0 = 0 := by
  unfold finLocalLogHeight
  have h0 : (fun i : ↥(baseCone fan) => (((0 : ↥(DiscToricFiber fan v)).1 i : ℤ) : ℝ)) = 0 := by
    funext i; exact Int.cast_zero
  rw [h0, cocharRealOfCone_zero, fanLogAnticanonical_zero, mul_zero]

/-- Factored global log-anticanonical height `H_{Σ, m} : SphericalToricGroup Σ → ℝ`. -/
def sphericalHeight {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (p : SphericalToricGroup fan) : ℝ :=
  Real.exp
    ((∑ v : InfinitePlace K, archLocalLogHeight fan m (p.1 v)) +
      p.2.sum (fun v y => finLocalLogHeight fan m v y))

/-- Factored global `𝓜`-point indicator `𝟏_{𝓜, S} : SphericalToricGroup Σ → ℝ`. -/
def sphericalMIndicator {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (M_mult : Set (R → ℕ)) (S : Set (Place K))
    (p : SphericalToricGroup fan) : ℝ :=
  if ∀ v : FinPlace K, Place.fin v ∉ S →
      cocharRayMult fan (cocharIntOfCone fan (p.2 v).1) ∈ M_mult
    then 1 else 0

private lemma one_le_sphericalHeight {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (p : SphericalToricGroup fan) :
    1 ≤ sphericalHeight fan m p := by
  unfold sphericalHeight
  rw [Real.one_le_exp_iff]
  refine add_nonneg
    (Finset.sum_nonneg fun v _ => fanLogAnticanonical_nonneg fan hm_pos _)
    (Finset.sum_nonneg fun v _ => ?_)
  unfold finLocalLogHeight
  have he_pos : (0 : ℝ) < ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ) :=
    Nat.cast_pos.mpr ((chosenFinAbove K E v).relE_pos (algebraMap K E))
  have hnorm_ge1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    have h1 : 1 < v.asIdeal.absNorm := by
      rw [v.absNorm_eq]
      exact one_lt_pow₀ v.resPrime.property.one_lt v.f_pos.ne'
    exact_mod_cast h1.le
  exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr he_pos.le) (Real.log_nonneg hnorm_ge1))
    (fanLogAnticanonical_nonneg fan hm_pos _)

private lemma continuous_sphericalHeight {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) :
    Continuous (sphericalHeight fan m) := by
  unfold sphericalHeight
  refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
  · refine continuous_finsetSum Finset.univ fun v _ => ?_
    exact (continuous_fanLogAnticanonical_cone fan m).comp
      (continuous_subtype_val.comp ((continuous_apply v).comp continuous_fst))
  · have h2 : (fun p : SphericalToricGroup fan =>
        p.2.sum (fun v y => finLocalLogHeight fan m v y)) =
      (fun d : DiscToricSpace fan => d.sum (fun v y => finLocalLogHeight fan m v y)) ∘ Prod.snd :=
      rfl
    rw [h2]
    exact continuous_of_discreteTopology.comp continuous_snd

private lemma continuous_sphericalMIndicator {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (M_mult : Set (R → ℕ)) (S : Set (Place K)) :
    Continuous (sphericalMIndicator fan M_mult S) := by
  have heq : sphericalMIndicator fan M_mult S =
      (fun d : DiscToricSpace fan =>
        if ∀ v : FinPlace K, Place.fin v ∉ S →
            cocharRayMult fan (cocharIntOfCone fan (d v).1) ∈ M_mult
          then (1 : ℝ) else 0) ∘ Prod.snd := rfl
  rw [heq]
  exact continuous_of_discreteTopology.comp continuous_snd

private lemma sphericalHeight_add_le {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (h_nef : IsLogAnticanonicalNef fan m)
    (p q : SphericalToricGroup fan) :
    sphericalHeight fan m (p + q) ≤ sphericalHeight fan m p * sphericalHeight fan m q := by
  unfold sphericalHeight
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have harch :
      ∑ v : InfinitePlace K, archLocalLogHeight fan m ((p.1 + q.1) v) ≤
        (∑ v : InfinitePlace K, archLocalLogHeight fan m (p.1 v)) +
        (∑ v : InfinitePlace K, archLocalLogHeight fan m (q.1 v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold archLocalLogHeight
    have hadd : cocharRealOfCone fan (((p.1 + q.1) v).1) =
        cocharRealOfCone fan (p.1 v).1 + cocharRealOfCone fan (q.1 v).1 :=
      cocharRealOfCone_add fan (p.1 v).1 (q.1 v).1
    rw [hadd]
    exact h_nef _ _
  have hfin :
      (p.2 + q.2).sum (fun v y => finLocalLogHeight fan m v y) ≤
        p.2.sum (fun v y => finLocalLogHeight fan m v y) +
        q.2.sum (fun v y => finLocalLogHeight fan m v y) := by
    let F : Finset (FinPlace K) := (p.2 + q.2).support ∪ (p.2.support ∪ q.2.support)
    have hsum_eq : ∀ d : DiscToricSpace fan, d.support ⊆ F →
        d.sum (fun v y => finLocalLogHeight fan m v y) =
          ∑ v ∈ F, finLocalLogHeight fan m v (d v) := by
      intro d hd
      exact Finset.sum_subset hd fun v _ hv_not => by
        dsimp only
        rw [DFinsupp.notMem_support_iff.mp hv_not, finLocalLogHeight_zero]
    rw [hsum_eq (p.2 + q.2) Finset.subset_union_left,
      hsum_eq p.2 (Finset.subset_union_left.trans Finset.subset_union_right),
      hsum_eq q.2 (Finset.subset_union_right.trans Finset.subset_union_right),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold finLocalLogHeight
    have he_pos : (0 : ℝ) < ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ) :=
      Nat.cast_pos.mpr ((chosenFinAbove K E v).relE_pos (algebraMap K E))
    have hnorm_ge1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      have h1 : 1 < v.asIdeal.absNorm := by
        rw [v.absNorm_eq]
        exact one_lt_pow₀ v.resPrime.property.one_lt v.f_pos.ne'
      exact_mod_cast h1.le
    have hc_nn : 0 ≤ (1 / ((chosenFinAbove K E v).relE (algebraMap K E) : ℝ)) *
        Real.log (v.asIdeal.absNorm : ℝ) :=
      mul_nonneg (one_div_nonneg.mpr he_pos.le) (Real.log_nonneg hnorm_ge1)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc_nn
    have hadd : cocharRealOfCone fan (fun i => ((((p.2 + q.2) v).1 i : ℤ) : ℝ)) =
        cocharRealOfCone fan (fun i => (((p.2 v).1 i : ℤ) : ℝ)) +
        cocharRealOfCone fan (fun i => (((q.2 v).1 i : ℤ) : ℝ)) := by
      rw [← cocharRealOfCone_add]
      congr 1
      funext i
      change (((p.2 v).1 i + (q.2 v).1 i : ℤ) : ℝ) = _
      push_cast; rfl
    rw [hadd]
    exact h_nef _ _
  change (∑ v : InfinitePlace K, archLocalLogHeight fan m ((p.1 + q.1) v)) +
      (p.2 + q.2).sum (fun v y => finLocalLogHeight fan m v y) ≤ _
  linarith

/-- Exact agreement of `torusFinValuation t w` with `cocharIntOfCone` on `torusToAdelic`. -/
private lemma torusFinValuation_eq_ord {K E M : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (t : TorusPoint K E M ρ) (w : FinPlace E) (μ : M) :
    torusFinValuation t w μ =
      w.ord (Idele.diag (Additive.toMul (t.toHom μ)) (.fin w)) := by
  symm
  rw [w.ord_eq_iff, Idele.diag_apply_val, Place.norm_algebraMap]
  change w.abv ((Additive.toMul (t.toHom μ) : Eˣ) : E) =
    w.step ^ (-(-WithZero.log (w.valuation E ((Additive.toMul (t.toHom μ) : Eˣ) : E))))
  rw [neg_neg]
  exact w.abv_eq_step (Units.ne_zero _)

private lemma cocharIntOfCone_torusToSpherical {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (t : TorusPoint K E M ρ) (v : FinPlace K) :
    cocharIntOfCone fan (((torusToSpherical fan t).2 v).1) =
      torusFinValuation t (chosenFinAbove K E v) := by
  have heq : ((torusToSpherical fan t).2 v).1 =
      coneOfCocharInt fan (torusFinValuation t (chosenFinAbove K E v)) := by
    change ((adelicToDisc fan (torusToAdelic fan (Multiplicative.ofAdd t))) v).1 = _
    rw [adelicToDisc_apply]
    funext i
    exact (torusFinValuation_eq_ord t (chosenFinAbove K E v)
      (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)).symm
  rw [heq, cocharIntOfCone_coneOfCocharInt]

/-- Exact factorization of `logAnticanonicalHeight Σ m` through `torusToSpherical Σ`. -/
private lemma archFiber_sum_torusPlaceLog {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (t : TorusPoint K E M ρ) (v₀ : InfinitePlace K) :
    archLocalLogHeight fan m ((torusToSpherical fan t).1 v₀) =
      (1 / (Module.finrank K E : ℝ)) *
        ∑ w : Place.Above (algebraMap K E) (.inf v₀),
          fanLogAnticanonical fan m (torusPlaceLog t w.1) := by
  let w₀ := chosenInfAbove K E v₀
  have hw₀ : (Place.inf w₀).comap (algebraMap K E) = Place.inf v₀ :=
    (Place.comap_inf _ _).trans (congrArg Place.inf (chosenInfAbove_comap K E v₀))
  have hconst_w : ∀ w : Place.Above (algebraMap K E) (.inf v₀),
      fanLogAnticanonical fan m (torusPlaceLog t w.1) =
        fanLogAnticanonical fan m (torusPlaceLog t (.inf w₀)) := by
    intro w
    obtain ⟨g, hg⟩ := Place.exists_smul (hw₀.trans w.2.symm)
    rw [← hg]
    have hlog_eq : torusPlaceLog t (g • Place.inf w₀) =
        ({ toFun := fun μ => torusPlaceLog t (.inf w₀) (ρ g⁻¹ μ)
           map_zero' := by simp
           map_add' := fun a b => by simp } : M →+ ℝ) := by
      ext μ
      change -((g • Place.inf w₀).deg : ℝ) *
          Real.log ((g • Place.inf w₀).abv ((Additive.toMul (t.toHom μ) : Eˣ) : E)) =
        -((Place.inf w₀).deg : ℝ) *
          Real.log ((Place.inf w₀).abv ((Additive.toMul (t.toHom (ρ g⁻¹ μ)) : Eˣ) : E))
      rw [Place.deg_smul, Place.abv_smul]
      have hts : g.symm ((Additive.toMul (t.toHom μ) : Eˣ) : E) =
          ((Additive.toMul (t.toHom (ρ g⁻¹ μ)) : Eˣ) : E) :=
        (t.galois_equivariant g⁻¹ μ).symm
      rw [hts]
    rw [hlog_eq]
    exact fanLogAnticanonical_galois_invariant fan hm_gal g (torusPlaceLog t (.inf w₀))
  simp_rw [hconst_w]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrank_ne : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hrel_ne : ((Place.inf w₀).relDeg (algebraMap K E) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.relDeg_pos _ _).ne'
  have hfrac :
      (1 / (Module.finrank K E : ℝ)) *
        ((Fintype.card (Place.Above (algebraMap K E) (.inf v₀)) : ℝ) *
          fanLogAnticanonical fan m (torusPlaceLog t (.inf w₀))) =
      (1 / ((Place.inf w₀).relDeg (algebraMap K E) : ℝ)) *
        fanLogAnticanonical fan m (torusPlaceLog t (.inf w₀)) := by
    have hcast : (Fintype.card (Place.Above (algebraMap K E) (.inf v₀)) : ℝ) *
        ((Place.inf w₀).relDeg (algebraMap K E) : ℝ) = (Module.finrank K E : ℝ) := by
      exact_mod_cast Place.card_above_mul_relDeg hw₀
    rw [← hcast]
    field_simp [hrank_ne, hrel_ne]
  rw [hfrac, ← fanLogAnticanonical_realSmul fan m (one_div_nonneg.mpr (Nat.cast_nonneg _))]
  unfold archLocalLogHeight
  congr 1
  ext μ
  have hco : cocharRealOfCone fan (((torusToSpherical fan t).1 v₀).1) μ =
      -((Place.inf v₀).deg : ℝ) *
        Real.log ((Place.inf w₀).abv ((Additive.toMul (t.toHom μ) : Eˣ) : E)) := by
    have heq_c : ((torusToSpherical fan t).1 v₀).1 =
        coneOfCocharReal fan
          ({ toFun := fun ν => -((Place.inf v₀).deg : ℝ) *
               Real.log ((Place.inf w₀).abv ((Additive.toMul (t.toHom ν) : Eˣ) : E))
             map_zero' := by simp
             map_add' := fun a b => by
               rw [map_add, toMul_add, Units.val_mul, map_mul,
                 Real.log_mul ((Place.inf w₀).abv.pos (Units.ne_zero _)).ne'
                   ((Place.inf w₀).abv.pos (Units.ne_zero _)).ne']
               ring } : M →+ ℝ) := by
      funext i
      dsimp only [coneOfCocharReal, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      change -((Place.inf v₀).deg : ℝ) *
          Real.log ‖(Idele.diag (Additive.toMul (t.toHom _)) (.inf w₀) :
            (Place.inf w₀).Completion)‖ = _
      rw [Idele.diag_apply_val, Place.norm_algebraMap]
    rw [heq_c, cocharRealOfCone_coneOfCocharReal]
    rfl
  rw [hco]
  change -((Place.inf v₀).deg : ℝ) *
      Real.log ((Place.inf w₀).abv ((Additive.toMul (t.toHom μ) : Eˣ) : E)) =
    (1 / ((Place.inf w₀).relDeg (algebraMap K E) : ℝ)) *
      (-((Place.inf w₀).deg : ℝ) *
        Real.log ((Place.inf w₀).abv ((Additive.toMul (t.toHom μ) : Eˣ) : E)))
  have hdeg : ((Place.inf w₀).deg : ℝ) =
      ((Place.inf v₀).deg : ℝ) * ((Place.inf w₀).relDeg (algebraMap K E) : ℝ) := by
    exact_mod_cast Place.deg_eq hw₀
  rw [hdeg]
  field_simp [hrel_ne]

private lemma finFiber_sum_torusPlaceLog {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (t : TorusPoint K E M ρ) (v₀ : FinPlace K) :
    finLocalLogHeight fan m v₀ ((torusToSpherical fan t).2 v₀) =
      (1 / (Module.finrank K E : ℝ)) *
        ∑ w : Place.Above (algebraMap K E) (.fin v₀),
          fanLogAnticanonical fan m (torusPlaceLog t w.1) := by
  let w₀ := chosenFinAbove K E v₀
  have hw₀ : (Place.fin w₀).comap (algebraMap K E) = Place.fin v₀ :=
    FinPlace.over (chosenFinAbove_comap K E v₀)
  have hconst_w : ∀ w : Place.Above (algebraMap K E) (.fin v₀),
      fanLogAnticanonical fan m (torusPlaceLog t w.1) =
        fanLogAnticanonical fan m (torusPlaceLog t (.fin w₀)) := by
    intro w
    obtain ⟨g, hg⟩ := Place.exists_smul (hw₀.trans w.2.symm)
    rw [← hg]
    have hlog_eq : torusPlaceLog t (g • Place.fin w₀) =
        ({ toFun := fun μ => torusPlaceLog t (.fin w₀) (ρ g⁻¹ μ)
           map_zero' := by simp
           map_add' := fun a b => by simp } : M →+ ℝ) := by
      ext μ
      change -((g • Place.fin w₀).deg : ℝ) *
          Real.log ((g • Place.fin w₀).abv ((Additive.toMul (t.toHom μ) : Eˣ) : E)) =
        -((Place.fin w₀).deg : ℝ) *
          Real.log ((Place.fin w₀).abv ((Additive.toMul (t.toHom (ρ g⁻¹ μ)) : Eˣ) : E))
      rw [Place.deg_smul, Place.abv_smul]
      have hts : g.symm ((Additive.toMul (t.toHom μ) : Eˣ) : E) =
          ((Additive.toMul (t.toHom (ρ g⁻¹ μ)) : Eˣ) : E) :=
        (t.galois_equivariant g⁻¹ μ).symm
      rw [hts]
    rw [hlog_eq]
    exact fanLogAnticanonical_galois_invariant fan hm_gal g (torusPlaceLog t (.fin w₀))
  simp_rw [hconst_w]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrank_ne : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hrel_ne : ((Place.fin w₀).relDeg (algebraMap K E) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.relDeg_pos _ _).ne'
  have hfrac :
      (1 / (Module.finrank K E : ℝ)) *
        ((Fintype.card (Place.Above (algebraMap K E) (.fin v₀)) : ℝ) *
          fanLogAnticanonical fan m (torusPlaceLog t (.fin w₀))) =
      (1 / ((Place.fin w₀).relDeg (algebraMap K E) : ℝ)) *
        fanLogAnticanonical fan m (torusPlaceLog t (.fin w₀)) := by
    have hcast : (Fintype.card (Place.Above (algebraMap K E) (.fin v₀)) : ℝ) *
        ((Place.fin w₀).relDeg (algebraMap K E) : ℝ) = (Module.finrank K E : ℝ) := by
      exact_mod_cast Place.card_above_mul_relDeg hw₀
    rw [← hcast]
    field_simp [hrank_ne, hrel_ne]
  rw [hfrac]
  have hlog_eq : torusPlaceLog t (.fin w₀) =
      ({ toFun := fun μ => Real.log (w₀.asIdeal.absNorm : ℝ) *
           ((Int.castAddHom ℝ).comp (torusFinValuation t w₀) μ)
         map_zero' := by simp
         map_add' := fun a b => by simp [mul_add] } : M →+ ℝ) := by
    ext μ
    change -((Place.fin w₀).deg : ℝ) *
        Real.log ((Place.fin w₀).abv ((Additive.toMul (t.toHom μ) : Eˣ) : E)) =
      Real.log (w₀.asIdeal.absNorm : ℝ) * (torusFinValuation t w₀ μ : ℝ)
    have habv : (Place.fin w₀).abv ((Additive.toMul (t.toHom μ) : Eˣ) : E) =
        w₀.step ^ WithZero.log (w₀.valuation E ((Additive.toMul (t.toHom μ) : Eˣ) : E)) :=
      w₀.abv_eq_step (Units.ne_zero _)
    have hnorm_step : Real.log (w₀.asIdeal.absNorm : ℝ) =
        (w₀.deg : ℝ) * Real.log w₀.step := by
      rw [← w₀.step_pow_deg, Real.log_pow]
    rw [habv, Real.log_zpow, hnorm_step]
    change -(w₀.deg : ℝ) *
        (((WithZero.log (w₀.valuation E ((Additive.toMul (t.toHom μ) : Eˣ) : E)) : ℤ) : ℝ) *
          Real.log w₀.step) =
      ((w₀.deg : ℝ) * Real.log w₀.step) *
        ((-WithZero.log (w₀.valuation E ((Additive.toMul (t.toHom μ) : Eˣ) : E)) : ℤ) : ℝ)
    push_cast
    ring
  have hnorm_ge1 : (1 : ℝ) ≤ (w₀.asIdeal.absNorm : ℝ) := by
    have h1 : 1 < w₀.asIdeal.absNorm := by
      rw [w₀.absNorm_eq]
      exact one_lt_pow₀ w₀.resPrime.property.one_lt w₀.f_pos.ne'
    exact_mod_cast h1.le
  rw [hlog_eq, fanLogAnticanonical_realSmul fan m (Real.log_nonneg hnorm_ge1),
    ← cocharIntOfCone_torusToSpherical fan t v₀, cast_cocharIntOfCone]
  unfold finLocalLogHeight
  have hrel_ef : ((Place.fin w₀).relDeg (algebraMap K E) : ℝ) =
      (w₀.relE (algebraMap K E) : ℝ) * (w₀.relF (algebraMap K E) : ℝ) := by
    exact_mod_cast FinPlace.relDeg_fin (algebraMap K E) w₀
  have habs_f : Real.log (w₀.asIdeal.absNorm : ℝ) =
      (w₀.relF (algebraMap K E) : ℝ) * Real.log (v₀.asIdeal.absNorm : ℝ) := by
    have hn : (w₀.asIdeal.absNorm : ℝ) = (v₀.asIdeal.absNorm : ℝ) ^ w₀.relF (algebraMap K E) := by
      exact_mod_cast FinPlace.absNorm_relF (chosenFinAbove_comap K E v₀)
    rw [hn, Real.log_pow]
  have hf_ne : (w₀.relF (algebraMap K E) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (w₀.relF_pos (algebraMap K E)).ne'
  have he_ne : (w₀.relE (algebraMap K E) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (w₀.relE_pos (algebraMap K E)).ne'
  dsimp only [w₀] at hrel_ef habs_f hf_ne he_ne ⊢
  rw [hrel_ef, habs_f]
  field_simp [he_ne, hf_ne]

/-- Exact factorization of `logAnticanonicalHeight Σ m` through `torusToSpherical Σ`. -/
private theorem sphericalHeight_torusToSpherical {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (t : TorusPoint K E M ρ) :
    sphericalHeight fan m (torusToSpherical fan t) = logAnticanonicalHeight fan m t := by
  unfold sphericalHeight logAnticanonicalHeight
  congr 1
  have hfin_suppE : (Function.support fun w : Place E =>
      fanLogAnticanonical fan m (torusPlaceLog t w)).Finite := by
    refine (show {w : Place E | ¬ torusPlaceLog t w = 0}.Finite from
      eventually_torusPlaceLog_eq_zero fan t).subset ?_
    intro w hw h0
    apply hw
    dsimp only
    rw [h0, fanLogAnticanonical_zero]
  let S_fin : Finset (FinPlace K) :=
    (torusToSpherical fan t).2.support ∪
      (hfin_suppE.toFinset.biUnion fun w =>
        match w.comap (algebraMap K E) with
        | Place.inf _ => ∅
        | Place.fin v₀ => {v₀})
  let infEmb : InfinitePlace K ↪ Place K := ⟨Place.inf, fun _ _ h => Place.inf.inj h⟩
  let finEmb : FinPlace K ↪ Place K := ⟨Place.fin, fun _ _ h => Place.fin.inj h⟩
  let F_K : Finset (Place K) := Finset.univ.map infEmb ∪ S_fin.map finEmb
  have hdisj_FK : Disjoint (Finset.univ.map infEmb) (S_fin.map finEmb) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨v₂, _, heq⟩
    cases heq
  let F_E : Finset (Place E) :=
    F_K.biUnion fun v =>
      (Finset.univ : Finset (Place.Above (algebraMap K E) v)).map
        ⟨Subtype.val, Subtype.val_injective⟩
  have hsupp_sub : Function.support (fun w : Place E =>
      fanLogAnticanonical fan m (torusPlaceLog t w)) ⊆ (F_E : Set (Place E)) := by
    intro w hw
    have hwF : w ∈ hfin_suppE.toFinset := hfin_suppE.mem_toFinset.mpr hw
    have hvF : w.comap (algebraMap K E) ∈ F_K := by
      rcases hvc : w.comap (algebraMap K E) with v₀ | v₀
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v₀, Finset.mem_univ v₀, rfl⟩)
      · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v₀, ?_, rfl⟩)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwF, ?_⟩)
        rw [hvc]
        exact Finset.mem_singleton_self v₀
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨w.comap (algebraMap K E), hvF,
        Finset.mem_map.mpr ⟨⟨w, rfl⟩, Finset.mem_univ _, rfl⟩⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp_sub]
  have hbi :
      ∑ w ∈ F_E, fanLogAnticanonical fan m (torusPlaceLog t w) =
        ∑ v ∈ F_K, ∑ w : Place.Above (algebraMap K E) v,
          fanLogAnticanonical fan m (torusPlaceLog t w.1) := by
    dsimp only [F_E]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_map]; rfl
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
      rcases Finset.mem_map.mp hw₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_map.mp hw₂ with ⟨a₂, _, heq⟩
      have hval : a₂.1 = a₁.1 := heq
      exact hne (a₁.2.symm.trans (hval ▸ a₂.2))
  rw [hbi, Finset.sum_union hdisj_FK, mul_add, Finset.sum_map, Finset.sum_map,
    Finset.mul_sum, Finset.mul_sum]
  have hdfin :
      (torusToSpherical fan t).2.sum (fun v y => finLocalLogHeight fan m v y) =
        ∑ v₀ ∈ S_fin, finLocalLogHeight fan m v₀ ((torusToSpherical fan t).2 v₀) :=
    Finset.sum_subset Finset.subset_union_left fun v₀ _ hnot => by
      dsimp only
      rw [DFinsupp.notMem_support_iff.mp hnot, finLocalLogHeight_zero]
  rw [hdfin]
  congr 1
  · exact Finset.sum_congr rfl fun v₀ _ => archFiber_sum_torusPlaceLog fan hm_gal t v₀
  · exact Finset.sum_congr rfl fun v₀ _ => finFiber_sum_torusPlaceLog fan hm_gal t v₀

/-- Exact factorization of `IsToricMPoint Σ M_mult S` through `torusToSpherical Σ`. -/
private theorem sphericalMIndicator_torusToSpherical {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} {M_mult : Set (R → ℕ)}
    (hM_mult : QuasiCampanaMultiplicitySet fan m M_mult) (S : Set (Place K))
    (t : TorusPoint K E M ρ) :
    sphericalMIndicator fan M_mult S (torusToSpherical fan t) =
      if IsToricMPoint fan M_mult S t then 1 else 0 := by
  unfold sphericalMIndicator IsToricMPoint
  congr 1
  apply propext
  constructor
  · intro h_sph w hwS
    let v₀ : FinPlace K := w.comap (algebraMap K E)
    have hv₀S : Place.fin v₀ ∉ S := by
      rwa [show Place.fin v₀ = Place.comap (algebraMap K E) (.fin w) from
        (FinPlace.over rfl).symm]
    have hbase := h_sph v₀ hv₀S
    rw [cocharIntOfCone_torusToSpherical] at hbase
    obtain ⟨g, hg⟩ := FinPlace.exists_smul
      (show (chosenFinAbove K E v₀).comap (algebraMap K E) = w.comap (algebraMap K E) from
        chosenFinAbove_comap K E v₀)
    rw [← hg]
    have hval_gal : torusFinValuation t (g • chosenFinAbove K E v₀) =
        ({ toFun := fun μ => torusFinValuation t (chosenFinAbove K E v₀) (ρ g⁻¹ μ)
           map_zero' := by simp
           map_add' := fun a b => by simp } : M →+ ℤ) := by
      ext μ
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      let α : Eˣ := Additive.toMul (t.toHom (ρ g⁻¹ μ))
      have hα : Additive.toMul (t.toHom μ) = g • α := by
        apply Units.ext
        change ((Additive.toMul (t.toHom μ) : Eˣ) : E) = g (α : E)
        rw [show (α : E) = g.symm ((Additive.toMul (t.toHom μ) : Eˣ) : E) from
          t.galois_equivariant g⁻¹ μ]
        exact (g.apply_symm_apply _).symm
      rw [torusFinValuation_eq_ord, torusFinValuation_eq_ord, hα, ← Idele.smul_diag]
      exact finPlace_smul_ord g (Idele.diag α) (chosenFinAbove K E v₀)
    change cocharRayMult fan (torusFinValuation t (g • chosenFinAbove K E v₀)) ∈ M_mult
    rw [hval_gal, cocharRayMult_galois]
    exact hM_mult.galois_invariant g hbase
  · intro hall v₀ hv₀S
    rw [cocharIntOfCone_torusToSpherical]
    refine hall (chosenFinAbove K E v₀) ?_
    rwa [FinPlace.over (chosenFinAbove_comap K E v₀)]

/-- Finiteness of the torsion kernel `ker(torusToSpherical Σ) ≤ T(K)` via Northcott finiteness. -/
theorem finite_ker_torusToSpherical {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    ((torusToSpherical fan).ker : Set (TorusPoint K E M ρ)).Finite := by
  let m₁ : R → ℕ := fun _ => 1
  have hm₁_pos : ∀ i : R, 1 ≤ m₁ i := fun _ => le_rfl
  have hm₁_gal : ∀ (σ : Gal(E/K)) (i : R), m₁ (fan.rayAct σ i) = m₁ i := fun _ _ => rfl
  refine (finite_logAnticanonicalHeight_le fan hm₁_pos 1).subset ?_
  intro t ht
  change logAnticanonicalHeight fan m₁ t ≤ 1
  rw [← sphericalHeight_torusToSpherical fan hm₁_gal t]
  have ht0 : torusToSpherical fan t = 0 := ht
  rw [ht0]
  unfold sphericalHeight archLocalLogHeight
  simp [DFinsupp.sum_zero_index]

/-- Discreteness of `sphericalLattice Σ` inside `SphericalToricGroup Σ` via Northcott finiteness. -/
instance discreteTopology_sphericalLattice {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    DiscreteTopology (sphericalLattice fan) := by
  let m₁ : R → ℕ := fun _ => 1
  have hm₁_pos : ∀ i : R, 1 ≤ m₁ i := fun _ => le_rfl
  have hm₁_gal : ∀ (σ : Gal(E/K)) (i : R), m₁ (fan.rayAct σ i) = m₁ i := fun _ _ => rfl
  let U_h : Set (SphericalToricGroup fan) :=
    (sphericalHeight fan m₁) ⁻¹' Set.Iio (2 : ℝ)
  have hUh_open : IsOpen U_h := isOpen_Iio.preimage (continuous_sphericalHeight fan m₁)
  have h0_Uh : (0 : SphericalToricGroup fan) ∈ U_h := by
    change sphericalHeight fan m₁ 0 < 2
    have h0 : sphericalHeight fan m₁ 0 = 1 := by
      unfold sphericalHeight archLocalLogHeight
      simp [DFinsupp.sum_zero_index]
    linarith
  have hlat_fin : (U_h ∩ (sphericalLattice fan : Set (SphericalToricGroup fan))).Finite := by
    refine ((finite_logAnticanonicalHeight_le fan hm₁_pos 2).image
      (torusToSpherical fan)).subset ?_
    rintro p ⟨hpU, ⟨t, rfl⟩⟩
    refine ⟨t, ?_, rfl⟩
    change logAnticanonicalHeight fan m₁ t ≤ 2
    rw [← sphericalHeight_torusToSpherical fan hm₁_gal t]
    exact le_of_lt hpU
  let badSet : Set (SphericalToricGroup fan) :=
    (U_h ∩ (sphericalLattice fan : Set (SphericalToricGroup fan))) \ {0}
  have hbad_closed : IsClosed badSet := (hlat_fin.sdiff).isClosed
  let U₀ : Set (SphericalToricGroup fan) := U_h ∩ badSetᶜ
  have hU₀_open : IsOpen U₀ := hUh_open.inter hbad_closed.isOpen_compl
  have h0_U₀ : (0 : SphericalToricGroup fan) ∈ U₀ :=
    ⟨h0_Uh, fun h => h.2 (Set.mem_singleton 0)⟩
  apply discreteTopology_of_isOpen_singleton_zero
  have heq : ({(0 : sphericalLattice fan)} : Set (sphericalLattice fan)) =
      Subtype.val ⁻¹' U₀ := by
    ext ⟨p, hp⟩
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, U₀,
      Set.mem_inter_iff, Set.mem_compl_iff, badSet, Set.mem_sdiff]
    exact ⟨fun h => by subst h; exact h0_U₀,
      fun ⟨hpU, hnot⟩ => by
        by_contra hne
        exact hnot ⟨⟨hpU, hp⟩, hne⟩⟩
  rw [heq]
  exact hU₀_open.preimage continuous_subtype_val

end SphericalToricQuotient

/-! ## 3B. Galois Transfers, Cocompactness of `SphericalToricGroup ⧸ sphericalLattice`, and Haar Measure -/

section MeasureAndCocompactness

private lemma cocharRealOfCone_dualChar {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (x : ↥(baseCone fan) → ℝ) (i : ↥(baseCone fan)) :
    cocharRealOfCone fan x (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) = x i := by
  unfold cocharRealOfCone
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 i.2, ite_eq_left rfl, Int.cast_one, one_mul]
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
    rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 j.2, ite_eq_right hne, Int.cast_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma cocharIntOfCone_dualChar {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (c : ↥(baseCone fan) → ℤ) (i : ↥(baseCone fan)) :
    cocharIntOfCone fan c (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1) = c i := by
  unfold cocharIntOfCone
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 i.2, ite_eq_left rfl, one_mul]
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
    rw [fan.smooth_dual_pairing (baseCone_mem fan) i.2 j.2, ite_eq_right hne, zero_mul]
  · intro h; exact (h (Finset.mem_univ i)).elim

private def galoisTransferRaw {K E M R : Type*} [Field K] [Field E] [NumberField E]
    [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u₀ : ↥(baseCone fan) → Idele E)
    (i : ↥(baseCone fan)) : Idele E :=
  ∏ g : Gal(E/K),
    g • adelicCharEval fan u₀
      (ρ g⁻¹ (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1))

private lemma adelicCharEval_galoisTransferRaw {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u₀ : ↥(baseCone fan) → Idele E) (μ : M) :
    adelicCharEval fan (galoisTransferRaw fan u₀) μ =
      ∏ g : Gal(E/K), g • adelicCharEval fan u₀ (ρ g⁻¹ μ) := by
  conv_lhs => unfold adelicCharEval galoisTransferRaw
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun g _ => ?_
  conv_rhs => rw [fan.smooth_span (baseCone_mem fan) μ]
  rw [map_sum (ρ g⁻¹), adelicCharEval_sum]
  change _ = (MulDistribMulAction.toMonoidHom (Idele E) g)
    (∏ i ∈ baseCone fan, adelicCharEval fan u₀
      ((ρ g⁻¹) ((fan.rayGen i μ) • fan.dualChar (baseCone fan) (baseCone_mem fan) i)))
  rw [map_prod, ← Finset.prod_coe_sort (baseCone fan)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul (ρ g⁻¹), adelicCharEval_zsmul]
  exact (map_zpow (MulDistribMulAction.toMonoidHom (Idele E) g) _ (fan.rayGen i.1 μ)).symm

private lemma galoisTransferRaw_equivariant {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u₀ : ↥(baseCone fan) → Idele E)
    (σ : Gal(E/K)) (μ : M) :
    adelicCharEval fan (galoisTransferRaw fan u₀) (ρ σ μ) =
      σ • adelicCharEval fan (galoisTransferRaw fan u₀) μ := by
  rw [adelicCharEval_galoisTransferRaw, adelicCharEval_galoisTransferRaw]
  change _ = (MulDistribMulAction.toMonoidHom (Idele E) σ)
    (∏ h : Gal(E/K), h • adelicCharEval fan u₀ (ρ h⁻¹ μ))
  rw [map_prod]
  symm
  refine Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun h => ?_
  symm
  change ((σ * h) • adelicCharEval fan u₀ (ρ (σ * h)⁻¹ (ρ σ μ))) =
    σ • (h • adelicCharEval fan u₀ (ρ h⁻¹ μ))
  have hρ : ρ (σ * h)⁻¹ (ρ σ μ) = ρ h⁻¹ μ := by
    rw [mul_inv_rev, map_mul]
    change (ρ h⁻¹) (((ρ σ⁻¹ * ρ σ) μ)) = (ρ h⁻¹) μ
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hρ, mul_smul]

private def galoisTransferNormOne {K E M R : Type*}
    [Field K] [Field E] [NumberField E]
    [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (u₀ : ↥(baseCone fan) → Idele E) :
    AdelicTorusNormOne fan :=
  ⟨fun i =>
    ⟨galoisTransferRaw fan u₀ i, by
      have hm := mem_ideleNormOne_of_adelicEquivariant h_aniso fan (galoisTransferRaw fan u₀)
        (galoisTransferRaw_equivariant fan u₀)
        (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)
      rwa [adelicCharEval_dualChar] at hm⟩,
    (mem_adelicTorusNormOne_iff fan _).mpr (galoisTransferRaw_equivariant fan u₀)⟩

private def infRealExpUnit {E : Type*} [Field E] [NumberField E] (w : InfinitePlace E) :
    Multiplicative ℝ →* (Place.inf w).Completionˣ where
  toFun r :=
    Units.map (algebraMap ℝ (Place.inf w).Completion).toMonoidHom
      (Units.mk0 (Real.exp (Multiplicative.toAdd r)) (Real.exp_ne_zero _))
  map_one' := by
    apply Units.ext
    change algebraMap ℝ (Place.inf w).Completion (Real.exp 0) = 1
    rw [Real.exp_zero, map_one]
  map_mul' r₁ r₂ := by
    apply Units.ext
    change algebraMap ℝ (Place.inf w).Completion
        (Real.exp (Multiplicative.toAdd r₁ + Multiplicative.toAdd r₂)) = _
    rw [Real.exp_add, map_mul]
    rfl

private lemma norm_infRealExpUnit {E : Type*} [Field E] [NumberField E]
    (w : InfinitePlace E) (r : ℝ) :
    ‖((infRealExpUnit w (Multiplicative.ofAdd r) : (Place.inf w).Completionˣ) :
      (Place.inf w).Completion)‖ = Real.exp r := by
  change ‖algebraMap ℝ (Place.inf w).Completion (Real.exp r)‖ = Real.exp r
  rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos (Real.exp_pos r)]

private def archTransferLift {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : InfinitePlace K)
    (x : ↥(ArchToricFiber fan v₀)) : AdelicTorusNormOne fan :=
  let w₀ := chosenInfAbove K E v₀
  let H_v : Finset Gal(E/K) :=
    Finset.univ.filter fun g : Gal(E/K) => g • Place.inf w₀ = Place.inf w₀
  let c_v : ℝ := 1 / ((H_v.card : ℝ) * ((Place.inf v₀).deg : ℝ))
  galoisTransferNormOne h_aniso fan fun i =>
    Idele.single (.inf w₀) (infRealExpUnit w₀ (Multiplicative.ofAdd (-c_v * x.1 i)))

private lemma adelicToSpherical_archTransferLift {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [Fintype Gal(E/K)] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : InfinitePlace K)
    (x : ↥(ArchToricFiber fan v₀)) :
    Multiplicative.toAdd (adelicToSpherical fan (archTransferLift h_aniso fan v₀ x)) =
      (Pi.single v₀ x, 0) := by
  let w₀ := chosenInfAbove K E v₀
  let H_v : Finset Gal(E/K) :=
    Finset.univ.filter fun g : Gal(E/K) => g • Place.inf w₀ = Place.inf w₀
  let c_v : ℝ := 1 / ((H_v.card : ℝ) * ((Place.inf v₀).deg : ℝ))
  let u₀ : ↥(baseCone fan) → Idele E := fun i =>
    Idele.single (.inf w₀) (infRealExpUnit w₀ (Multiplicative.ofAdd (-c_v * x.1 i)))
  have heval_u₀ : ∀ ν : M,
      adelicCharEval fan u₀ ν =
        Idele.single (.inf w₀)
          (infRealExpUnit w₀ (Multiplicative.ofAdd (-c_v * cocharRealOfCone fan x.1 ν))) := by
    intro ν
    unfold adelicCharEval u₀ cocharRealOfCone
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.mul_sum, ofAdd_sum, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_zpow, ← map_zpow]
    congr 2
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, zsmul_eq_mul]
    ring
  refine Prod.ext ?_ ?_
  · funext v₁
    apply Subtype.ext
    funext i
    let w₁ := chosenInfAbove K E v₁
    let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
    change -((Place.inf v₁).deg : ℝ) *
        Real.log ‖((∏ g : Gal(E/K), g • adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) (.inf w₁) :
          (Place.inf w₁).Completion)‖ = ((Pi.single v₀ x : ArchToricSpace fan) v₁).1 i
    rw [Idele.prod_apply, Units.coe_prod, norm_prod,
      Real.log_prod fun g _ =>
        norm_ne_zero_iff.mpr (((g • adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) (.inf w₁))).ne_zero]
    by_cases hv : v₁ = v₀
    · subst hv
      rw [Pi.single_eq_same]
      have hterm : ∀ g : Gal(E/K),
          Real.log ‖((g • adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) (.inf w₀) :
            (Place.inf w₀).Completion)‖ =
          if g ∈ H_v then -c_v * x.1 i else 0 := by
        intro g
        by_cases hg : g ∈ H_v
        · have h_eq : g • Place.inf w₀ = Place.inf w₀ := (Finset.mem_filter.mp hg).2
          have hg_inv : g⁻¹ • Place.inf w₀ = Place.inf w₀ := by
            calc
              g⁻¹ • Place.inf w₀ = g⁻¹ • (g • Place.inf w₀) := by rw [h_eq]
              _ = Place.inf w₀ := inv_smul_smul g (Place.inf w₀)
          have hco_eq : cocharRealOfCone fan x.1 (ρ g⁻¹ μ_i) = x.1 i :=
            (x.2 g⁻¹ hg_inv μ_i).trans (cocharRealOfCone_dualChar fan x.1 i)
          have hnorm_g :
              ‖(((g • adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) (.inf w₀) :
                (Place.inf w₀).Completionˣ) : (Place.inf w₀).Completion)‖ =
              ‖((adelicCharEval fan u₀ (ρ g⁻¹ μ_i) (.inf w₀) :
                (Place.inf w₀).Completionˣ) : (Place.inf w₀).Completion)‖ :=
            (congrArg (fun p : Place E =>
              ‖(((g • adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) p : p.Completionˣ) :
                p.Completion)‖) h_eq).symm.trans
              (idele_smul_norm g (adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) (.inf w₀))
          rw [ite_eq_left hg, hnorm_g, heval_u₀, hco_eq, Idele.single_same,
            norm_infRealExpUnit, Real.log_exp]
        · have hne : Place.inf w₀ ≠ g • Place.inf w₀ :=
            fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h.symm⟩)
          rw [ite_eq_right hg, heval_u₀, Idele.smul_single, Idele.single_ne hne,
            Units.val_one, norm_one, Real.log_one]
      rw [Finset.sum_congr rfl fun g _ => hterm g,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have h1_in : (1 : Gal(E/K)) ∈ H_v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, one_smul _ _⟩
      have hH_ne : (H_v.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, h1_in⟩).ne'
      have hd_ne : ((Place.inf v₁).deg : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Place.inf v₁).deg_pos.ne'
      dsimp only [c_v, w₀] at hH_ne ⊢
      field_simp [hH_ne, hd_ne]
    · rw [Pi.single_eq_of_ne hv]
      have h0 : ∀ g : Gal(E/K),
          Real.log ‖((g • adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) (.inf w₁) :
            (Place.inf w₁).Completion)‖ = 0 := by
        intro g
        have hne : Place.inf w₁ ≠ g • Place.inf w₀ := by
          intro h
          have hc := congrArg (Place.comap (algebraMap K E)) h
          rw [Place.comap_smul, Place.comap_inf, Place.comap_inf,
            chosenInfAbove_comap K E v₁, chosenInfAbove_comap K E v₀] at hc
          exact hv (Place.inf.inj hc)
        rw [heval_u₀, Idele.smul_single, Idele.single_ne hne,
          Units.val_one, norm_one, Real.log_one]
      simp_rw [h0]
      change -((Place.inf v₁).deg : ℝ) * ∑ _g : Gal(E/K), (0 : ℝ) = 0
      simp
  · refine DFinsupp.ext fun v₁ => ?_
    change (adelicToDisc fan (archTransferLift h_aniso fan v₀ x)) v₁ = 0
    rw [adelicToDisc_apply]
    apply Subtype.ext
    funext i
    let w₁ := chosenFinAbove K E v₁
    let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
    change w₁.ord ((∏ g : Gal(E/K), g • adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) (.fin w₁)) = 0
    rw [Idele.prod_apply]
    have h1 : (∏ g : Gal(E/K), (g • adelicCharEval fan u₀ (ρ g⁻¹ μ_i)) (.fin w₁)) = 1 := by
      refine Finset.prod_eq_one fun g _ => ?_
      have hne : Place.fin w₁ ≠ g • Place.inf w₀ := by
        rw [Place.smul_inf]
        intro h; cases h
      rw [heval_u₀, Idele.smul_single, Idele.single_ne hne]
    rw [h1]
    simp

private def finCosetExp {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : FinPlace K)
    (y : ↥(DiscToricFiber fan v₀))
    (w : Place.Above (algebraMap K E) (.fin v₀)) (μ : M) : ℤ :=
  let hw₀ : (Place.fin (chosenFinAbove K E v₀)).comap (algebraMap K E) = Place.fin v₀ :=
    FinPlace.over (chosenFinAbove_comap K E v₀)
  cocharIntOfCone fan y.1 (ρ (Place.exists_smul (hw₀.trans w.2.symm)).choose⁻¹ μ)

private lemma finCosetExp_eq_of_smul {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : FinPlace K)
    (y : ↥(DiscToricFiber fan v₀))
    (w : Place.Above (algebraMap K E) (.fin v₀)) (g : Gal(E/K))
    (hg : g • Place.fin (chosenFinAbove K E v₀) = w.1) (μ : M) :
    finCosetExp fan v₀ y w μ = cocharIntOfCone fan y.1 (ρ g⁻¹ μ) := by
  unfold finCosetExp
  dsimp only
  let w₀ := chosenFinAbove K E v₀
  let hw₀ : (Place.fin w₀).comap (algebraMap K E) = Place.fin v₀ :=
    FinPlace.over (chosenFinAbove_comap K E v₀)
  let g₀ := (Place.exists_smul (hw₀.trans w.2.symm)).choose
  have hg₀ : g₀ • Place.fin w₀ = w.1 :=
    (Place.exists_smul (hw₀.trans w.2.symm)).choose_spec
  let τ : Gal(E/K) := g₀⁻¹ * g
  have hτ_pl : τ • Place.fin w₀ = Place.fin w₀ := by
    dsimp only [τ]
    rw [mul_smul, hg, ← hg₀, inv_smul_smul]
  have hτ : τ • w₀ = w₀ :=
    Place.fin.inj ((Place.smul_fin τ w₀).symm.trans hτ_pl)
  have hρ : ρ g₀⁻¹ μ = ρ τ (ρ g⁻¹ μ) := by
    dsimp only [τ]
    rw [map_mul]
    change (ρ g₀⁻¹) μ = (ρ g₀⁻¹) (((ρ g * ρ g⁻¹) μ))
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change cocharIntOfCone fan y.1 (ρ g₀⁻¹ μ) = _
  rw [hρ]
  exact y.2 τ hτ (ρ g⁻¹ μ)

private def finCosetTransferRaw {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : FinPlace K)
    (y : ↥(DiscToricFiber fan v₀)) (i : ↥(baseCone fan)) : Idele E :=
  ∏ w : Place.Above (algebraMap K E) (.fin v₀),
    Idele.single w.1
      ((Place.mapUnits w.2 v₀.uniformizer) ^
        (finCosetExp fan v₀ y w (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)))

private lemma adelicCharEval_finCosetTransferRaw {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : FinPlace K)
    (y : ↥(DiscToricFiber fan v₀)) (μ : M) :
    adelicCharEval fan (finCosetTransferRaw fan v₀ y) μ =
      ∏ w : Place.Above (algebraMap K E) (.fin v₀),
        Idele.single w.1 ((Place.mapUnits w.2 v₀.uniformizer) ^ (finCosetExp fan v₀ y w μ)) := by
  unfold adelicCharEval finCosetTransferRaw
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp_rw [← map_zpow (Idele.single w.1), ← zpow_mul]
  rw [← map_prod (Idele.single w.1)]
  congr 1
  have hzpow_sum : ∀ (s : Finset ↥(baseCone fan)) (a : w.1.Completionˣ)
      (f : ↥(baseCone fan) → ℤ),
      ∏ i ∈ s, a ^ (f i) = a ^ (∑ i ∈ s, f i) := by
    intro s a f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, ih, Finset.sum_insert hx, zpow_add]
  rw [hzpow_sum]
  congr 1
  conv_rhs => rw [fan.smooth_span (baseCone_mem fan) μ]
  unfold finCosetExp
  dsimp only
  rw [map_sum, map_sum, ← Finset.sum_coe_sort (baseCone fan)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  simp only [zsmul_eq_mul, Int.cast_id, mul_comm]

private lemma finCosetTransferRaw_equivariant {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : FinPlace K)
    (y : ↥(DiscToricFiber fan v₀)) (σ : Gal(E/K)) (μ : M) :
    adelicCharEval fan (finCosetTransferRaw fan v₀ y) (ρ σ μ) =
      σ • adelicCharEval fan (finCosetTransferRaw fan v₀ y) μ := by
  rw [adelicCharEval_finCosetTransferRaw, adelicCharEval_finCosetTransferRaw]
  change _ = (MulDistribMulAction.toMonoidHom (Idele E) σ)
    (∏ w : Place.Above (algebraMap K E) (.fin v₀),
      Idele.single w.1 ((Place.mapUnits w.2 v₀.uniformizer) ^ (finCosetExp fan v₀ y w μ)))
  rw [map_prod]
  symm
  refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
  symm
  change Idele.single (σ • w).1
      ((Place.mapUnits (σ • w).2 v₀.uniformizer) ^ (finCosetExp fan v₀ y (σ • w) (ρ σ μ))) =
    σ • Idele.single w.1 ((Place.mapUnits w.2 v₀.uniformizer) ^ (finCosetExp fan v₀ y w μ))
  rw [Idele.smul_single, map_zpow (Place.mapUnits (Place.comap_smul_self σ w.1)),
    Place.mapUnits_gal σ w.2 (σ • w).2 (Place.comap_smul_self σ w.1) v₀.uniformizer]
  have hexp : finCosetExp fan v₀ y (σ • w) (ρ σ μ) = finCosetExp fan v₀ y w μ := by
    let hw₀ : (Place.fin (chosenFinAbove K E v₀)).comap (algebraMap K E) = Place.fin v₀ :=
      FinPlace.over (chosenFinAbove_comap K E v₀)
    let g₀ := (Place.exists_smul (hw₀.trans w.2.symm)).choose
    have hg₀ : g₀ • Place.fin (chosenFinAbove K E v₀) = w.1 :=
      (Place.exists_smul (hw₀.trans w.2.symm)).choose_spec
    have hσg₀ : (σ * g₀) • Place.fin (chosenFinAbove K E v₀) = (σ • w).1 := by
      rw [mul_smul, hg₀]; rfl
    rw [finCosetExp_eq_of_smul fan v₀ y (σ • w) (σ * g₀) hσg₀ (ρ σ μ),
      finCosetExp_eq_of_smul fan v₀ y w g₀ hg₀ μ, mul_inv_rev, map_mul]
    change (cocharIntOfCone fan y.1) ((ρ g₀⁻¹) (((ρ σ⁻¹ * ρ σ) μ))) = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hexp]
  rfl

private def finCosetTransferLift {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : FinPlace K)
    (y : ↥(DiscToricFiber fan v₀)) : AdelicTorusNormOne fan :=
  ⟨fun i =>
    ⟨finCosetTransferRaw fan v₀ y i, by
      have hm := mem_ideleNormOne_of_adelicEquivariant h_aniso fan (finCosetTransferRaw fan v₀ y)
        (finCosetTransferRaw_equivariant fan v₀ y)
        (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1)
      rwa [adelicCharEval_dualChar] at hm⟩,
    (mem_adelicTorusNormOne_iff fan _).mpr (finCosetTransferRaw_equivariant fan v₀ y)⟩

private lemma adelicToSpherical_finCosetTransferLift {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v₀ : FinPlace K)
    (y : ↥(DiscToricFiber fan v₀)) :
    Multiplicative.toAdd (adelicToSpherical fan (finCosetTransferLift h_aniso fan v₀ y)) =
      (0, DFinsupp.single v₀ (((chosenFinAbove K E v₀).relE (algebraMap K E)) • y)) := by
  refine Prod.ext ?_ ?_
  · funext v₁
    apply Subtype.ext
    funext i
    let w₁ := chosenInfAbove K E v₁
    change -((Place.inf v₁).deg : ℝ) *
        Real.log ‖((finCosetTransferRaw fan v₀ y i) (.inf w₁) :
          (Place.inf w₁).Completion)‖ = 0
    unfold finCosetTransferRaw
    rw [Idele.prod_apply]
    have h1 : (∏ w : Place.Above (algebraMap K E) (.fin v₀),
        (Idele.single w.1 ((Place.mapUnits w.2 v₀.uniformizer) ^
          (finCosetExp fan v₀ y w (fan.dualChar (baseCone fan) (baseCone_mem fan) i.1))))
            (.inf w₁)) = 1 := by
      refine Finset.prod_eq_one fun w _ => ?_
      have hne : Place.inf w₁ ≠ w.1 := by
        intro h
        have hc := congrArg (Place.comap (algebraMap K E)) h
        rw [w.2, Place.comap_inf] at hc
        cases hc
      exact Idele.single_ne hne _
    rw [h1, Units.val_one, norm_one, Real.log_one, mul_zero]
  · refine DFinsupp.ext fun v₁ => ?_
    change (adelicToDisc fan (finCosetTransferLift h_aniso fan v₀ y)) v₁ =
      (DFinsupp.single (β := fun v : FinPlace K => ↥(DiscToricFiber fan v))
        v₀ (((chosenFinAbove K E v₀).relE (algebraMap K E)) • y)) v₁
    rw [adelicToDisc_apply]
    apply Subtype.ext
    funext i
    let w₁ := chosenFinAbove K E v₁
    let μ_i := fan.dualChar (baseCone fan) (baseCone_mem fan) i.1
    change w₁.ord ((finCosetTransferRaw fan v₀ y i) (.fin w₁)) =
      ((DFinsupp.single (β := fun v : FinPlace K => ↥(DiscToricFiber fan v))
        v₀ (((chosenFinAbove K E v₀).relE (algebraMap K E)) • y)) v₁).1 i
    unfold finCosetTransferRaw
    rw [Idele.prod_apply]
    by_cases hv : v₁ = v₀
    · subst hv
      rw [DFinsupp.single_eq_same]
      let hw₁ : (Place.fin w₁).comap (algebraMap K E) = Place.fin v₁ :=
        FinPlace.over (chosenFinAbove_comap K E v₁)
      let w_base : Place.Above (algebraMap K E) (.fin v₁) := ⟨.fin w₁, hw₁⟩
      have hprod : (∏ w : Place.Above (algebraMap K E) (.fin v₁),
          (Idele.single w.1 ((Place.mapUnits w.2 v₁.uniformizer) ^
            (finCosetExp fan v₁ y w μ_i))) (.fin w₁)) =
          (Place.mapUnits hw₁ v₁.uniformizer) ^ (finCosetExp fan v₁ y w_base μ_i) := by
        rw [Finset.prod_eq_single w_base]
        · exact Idele.single_same (.fin w₁) _
        · intro w _ hne
          have hval_ne : Place.fin w₁ ≠ w.1 := fun h => hne (Subtype.ext h.symm)
          exact Idele.single_ne hval_ne _
        · intro h; exact (h (Finset.mem_univ w_base)).elim
      rw [hprod, FinPlace.ord_zpow, FinPlace.ord_mapUnits hw₁, v₁.ord_uniformizer, mul_one,
        finCosetExp_eq_of_smul fan v₁ y w_base 1 (one_smul _ _) μ_i]
      have h1_inv : ρ (1 : Gal(E/K))⁻¹ μ_i = μ_i := by
        rw [inv_one, map_one]; rfl
      rw [h1_inv, cocharIntOfCone_dualChar]
      change (y.1 i) * (w₁.relE (algebraMap K E) : ℤ) =
        ((w₁.relE (algebraMap K E) • y).1 i)
      change (y.1 i) * (w₁.relE (algebraMap K E) : ℤ) =
        (w₁.relE (algebraMap K E) : ℤ) * (y.1 i)
      ring
    · rw [DFinsupp.single_eq_of_ne hv]
      have h1 : (∏ w : Place.Above (algebraMap K E) (.fin v₀),
          (Idele.single w.1 ((Place.mapUnits w.2 v₀.uniformizer) ^
            (finCosetExp fan v₀ y w μ_i))) (.fin w₁)) = 1 := by
        refine Finset.prod_eq_one fun w _ => ?_
        have hne : Place.fin w₁ ≠ w.1 := by
          intro h
          have hc := congrArg (Place.comap (algebraMap K E)) h
          rw [w.2, FinPlace.over (chosenFinAbove_comap K E v₁)] at hc
          exact hv (Place.fin.inj hc)
        exact Idele.single_ne hne _
      rw [h1]
      simp

private lemma isCompact_range_quotientLift_of_compactSpace
    {A B : Type*} [CommGroup A] [TopologicalSpace A]
    (P : Subgroup A) [CompactSpace (A ⧸ P)]
    [AddCommGroup B] [TopologicalSpace B] (Γ : AddSubgroup B)
    (f : A →* Multiplicative B)
    (hf_cont : Continuous fun a : A => Multiplicative.toAdd (f a))
    (hf_lat : ∀ p ∈ P, Multiplicative.toAdd (f p) ∈ Γ) :
    IsCompact (Set.range fun a : A =>
      QuotientAddGroup.mk (s := Γ) (Multiplicative.toAdd (f a))) := by
  let desc : A ⧸ P → B ⧸ Γ :=
    Quotient.lift (fun a : A => QuotientAddGroup.mk (s := Γ) (Multiplicative.toAdd (f a)))
      fun a₁ a₂ h12 => by
        apply QuotientAddGroup.eq.mpr
        have hp : a₁⁻¹ * a₂ ∈ P := QuotientGroup.leftRel_apply.mp h12
        have hmap : Multiplicative.toAdd (f (a₁⁻¹ * a₂)) =
            -Multiplicative.toAdd (f a₁) + Multiplicative.toAdd (f a₂) := by
          rw [map_mul, map_inv, toAdd_mul, toAdd_inv]
        rw [← hmap]
        exact hf_lat _ hp
  have hdesc_cont : Continuous desc :=
    (QuotientAddGroup.continuous_mk.comp hf_cont).quotient_lift _
  have hrange : Set.range desc =
      Set.range (fun a : A => QuotientAddGroup.mk (s := Γ) (Multiplicative.toAdd (f a))) := by
    ext q
    simp only [Set.mem_range]
    exact ⟨fun ⟨c, hc⟩ => by obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c; exact ⟨a, hc⟩,
      fun ⟨a, ha⟩ => ⟨QuotientGroup.mk a, ha⟩⟩
  rw [← hrange]
  exact isCompact_range hdesc_cont

/-- **Cocompactness of `SphericalToricGroup Σ ⧸ sphericalLattice Σ`** for a `K`-anisotropic torus,
combining `CompactSpace (AdelicTorusNormOne Σ ⧸ principalAdelicTorus Σ)` with finite index of
`image(adelicToSpherical Σ)` proved via archimedean and unramified-uniformizer coset transfers. -/
private theorem compactSpace_sphericalQuotient {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    CompactSpace (SphericalToricGroup fan ⧸ sphericalLattice fan) := by
  have : CompactSpace (AdelicTorusNormOne fan ⧸ principalAdelicTorus fan) :=
    @compactSpace_adelicTorusNormOne_quot K E M R _ _ _ _ _ _ ρ _ _ fan
  have hK₀_cpt : IsCompact (Set.range fun u : AdelicTorusNormOne fan =>
      QuotientAddGroup.mk (s := sphericalLattice fan)
        (Multiplicative.toAdd (adelicToSpherical fan u))) :=
    isCompact_range_quotientLift_of_compactSpace (principalAdelicTorus fan)
      (sphericalLattice fan) (adelicToSpherical fan) (continuous_adelicToSpherical fan)
      (by
        rintro _ ⟨t, rfl⟩
        exact ⟨t.toAdd, rfl⟩)
  let Img : AddSubgroup (SphericalToricGroup fan) :=
    { carrier := Set.range fun u : AdelicTorusNormOne fan =>
        Multiplicative.toAdd (adelicToSpherical fan u)
      zero_mem' := ⟨1, by dsimp only; rw [map_one]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
        exact ⟨u₁ * u₂, by dsimp only; rw [map_mul, toAdd_mul]⟩
      neg_mem' := by
        rintro _ ⟨u, rfl⟩
        exact ⟨u⁻¹, by dsimp only; rw [map_inv, toAdd_inv]⟩ }
  let e_v (v : FinPlace K) : ℕ := (chosenFinAbove K E v).relE (algebraMap K E)
  have he_pos : ∀ v : FinPlace K, 0 < e_v v := fun v =>
    (chosenFinAbove K E v).relE_pos (algebraMap K E)
  have hram_fin : {v : FinPlace K | e_v v ≠ 1}.Finite := by
    have hK := FinPlace.eventually_above (algebraMap K E)
      (FinPlace.eventually_relE (algebraMap K E))
    refine (show {v : FinPlace K |
        ¬ ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1}.Finite from
      hK).subset ?_
    intro v hv hall
    exact hv (hall ⟨chosenFinAbove K E v, chosenFinAbove_comap K E v⟩)
  let F_ram : Finset (FinPlace K) := hram_fin.toFinset
  have : ∀ v : ↥F_ram, NeZero (e_v v.1) := fun v => ⟨(he_pos v.1).ne'⟩
  let encMod : SphericalToricGroup fan →+
      (∀ v : ↥F_ram, ↥(baseCone fan) → ZMod (e_v v.1)) :=
    { toFun := fun p v i => ((p.2 v.1).1 i : ZMod (e_v v.1))
      map_zero' := by ext v i; simp
      map_add' := fun p q => by
        ext v i
        change (((p.2 v.1).1 i + (q.2 v.1).1 i : ℤ) : ZMod (e_v v.1)) = _
        push_cast; rfl }
  have hker_le_Img : encMod.ker ≤ Img := by
    intro p hp
    have harch_mem : (p.1, (0 : DiscToricSpace fan)) ∈ Img := by
      have hsum : (p.1, (0 : DiscToricSpace fan)) =
          ∑ v : InfinitePlace K, (Pi.single v (p.1 v), (0 : DiscToricSpace fan)) := by
        refine Prod.ext ?_ (by change 0 = (∑ _v : InfinitePlace K, (_ : SphericalToricGroup fan)).2; rw [Prod.snd_sum]; simp)
        funext v
        change p.1 v = (∑ v' : InfinitePlace K,
          (Pi.single v' (p.1 v'), (0 : DiscToricSpace fan))).1 v
        rw [Prod.fst_sum]
        simp
      rw [hsum]
      exact Img.sum_mem fun v _ =>
        ⟨archTransferLift h_aniso fan v (p.1 v),
          adelicToSpherical_archTransferLift h_aniso fan v (p.1 v)⟩
    have hdisc_mem : ((0 : ArchToricSpace fan), p.2) ∈ Img := by
      have hd_sum : ((0 : ArchToricSpace fan), p.2) =
          ∑ v ∈ p.2.support, ((0 : ArchToricSpace fan), DFinsupp.single v (p.2 v)) := by
        refine Prod.ext (by change 0 = (∑ _v ∈ p.2.support, (_ : SphericalToricGroup fan)).1; rw [Prod.fst_sum]; simp) ?_
        change p.2 = (∑ v ∈ p.2.support,
          ((0 : ArchToricSpace fan), DFinsupp.single v (p.2 v))).2
        rw [Prod.snd_sum]
        exact p.2.sum_single.symm
      rw [hd_sum]
      refine Img.sum_mem fun v _ => ?_
      by_cases hv : v ∈ F_ram
      · have hdvd_i : ∀ i : ↥(baseCone fan), (e_v v : ℤ) ∣ (p.2 v).1 i := by
          intro i
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact congrFun (congrFun hp ⟨v, hv⟩) i
        choose q_fn hq_fn using hdvd_i
        have hq_mem : q_fn ∈ DiscToricFiber fan v := by
          intro σ hσ μ
          have he_ne : (e_v v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (he_pos v).ne'
          apply mul_left_cancel₀ he_ne
          have hmul : ∀ ν : M,
              (e_v v : ℤ) * cocharIntOfCone fan q_fn ν =
                cocharIntOfCone fan (p.2 v).1 ν := by
            intro ν
            unfold cocharIntOfCone
            dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hq_fn i]
            ring
          rw [hmul (ρ σ μ), hmul μ]
          exact (p.2 v).2 σ hσ μ
        let y_v : ↥(DiscToricFiber fan v) := ⟨q_fn, hq_mem⟩
        have hy_eq : p.2 v = (e_v v) • y_v := by
          apply Subtype.ext
          funext i
          rw [hq_fn i]
          rfl
        rw [hy_eq]
        exact ⟨finCosetTransferLift h_aniso fan v y_v,
          adelicToSpherical_finCosetTransferLift h_aniso fan v y_v⟩
      · have he1 : e_v v = 1 := by
          by_contra hne
          exact hv (hram_fin.mem_toFinset.mpr hne)
        have hy_eq : p.2 v = (e_v v) • (p.2 v) := by rw [he1, one_nsmul]
        rw [hy_eq]
        exact ⟨finCosetTransferLift h_aniso fan v (p.2 v),
          adelicToSpherical_finCosetTransferLift h_aniso fan v (p.2 v)⟩
    have hp_split : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    rw [hp_split]
    exact Img.add_mem harch_mem hdisc_mem
  have : Finite (SphericalToricGroup fan ⧸ encMod.ker) :=
    Finite.of_injective (QuotientAddGroup.kerLift encMod)
      (QuotientAddGroup.kerLift_injective encMod)
  let _ : Fintype (SphericalToricGroup fan ⧸ encMod.ker) := Fintype.ofFinite _
  choose rep hrep using fun c : SphericalToricGroup fan ⧸ encMod.ker =>
    QuotientAddGroup.mk_surjective c
  let K₀ : Set (SphericalToricGroup fan ⧸ sphericalLattice fan) :=
    Set.range fun u : AdelicTorusNormOne fan =>
      QuotientAddGroup.mk (s := sphericalLattice fan)
        (Multiplicative.toAdd (adelicToSpherical fan u))
  let C_all : Set (SphericalToricGroup fan ⧸ sphericalLattice fan) :=
    ⋃ c : SphericalToricGroup fan ⧸ encMod.ker,
      (fun q : SphericalToricGroup fan ⧸ sphericalLattice fan =>
        QuotientAddGroup.mk (s := sphericalLattice fan) (rep c) + q) '' K₀
  have hC_cpt : IsCompact C_all :=
    isCompact_iUnion fun c => hK₀_cpt.image (by fun_prop)
  have huniv : C_all = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    let c : SphericalToricGroup fan ⧸ encMod.ker := QuotientAddGroup.mk p
    have hdiff : -rep c + p ∈ encMod.ker := QuotientAddGroup.eq.mp (hrep c)
    obtain ⟨u, hu⟩ := hker_le_Img hdiff
    refine Set.mem_iUnion.mpr ⟨c, QuotientAddGroup.mk (Multiplicative.toAdd (adelicToSpherical fan u)),
      ⟨u, rfl⟩, ?_⟩
    dsimp only at hu ⊢
    rw [← QuotientAddGroup.mk_add, hu]
    congr 1
    abel
  exact ⟨huniv ▸ hC_cpt⟩

/-- Chosen `ℝ`-basis of each local archimedean fiber `ArchToricFiber Σ v`. -/
def archFiberBasis {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) :
    Module.Basis (Fin (Module.finrank ℝ ↥(ArchToricFiber fan v))) ℝ ↥(ArchToricFiber fan v) :=
  Module.finBasis ℝ ↥(ArchToricFiber fan v)

/-- Local Haar measure on `ArchToricFiber Σ v` normalized by `archFiberBasis Σ v`. -/
def archFiberHaar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) :
    Measure ↥(ArchToricFiber fan v) :=
  (archFiberBasis fan v).addHaar

/-- Product Haar measure on `ArchToricSpace Σ = ∏_{v ∣ ∞_K} ArchToricFiber Σ v`. -/
def archHaar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Measure (ArchToricSpace fan) :=
  Measure.pi fun v => archFiberHaar fan v

instance isAddLeftInvariant_archHaar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : (archHaar fan).IsAddLeftInvariant := by
  unfold archHaar archFiberHaar
  infer_instance

instance isAddHaarMeasure_archHaar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : (archHaar fan).IsAddHaarMeasure := by
  let B : Set (ArchToricSpace fan) :=
    Set.univ.pi fun v => ((archFiberBasis fan v).parallelepiped : Set ↥(ArchToricFiber fan v))
  have hB_cpt : IsCompact B :=
    isCompact_univ_pi fun v => (archFiberBasis fan v).parallelepiped.isCompact
  choose x_int hx_int using fun v : InfinitePlace K =>
    (archFiberBasis fan v).parallelepiped.interior_nonempty
  have hB_int : (interior B).Nonempty := by
    let U : Set (ArchToricSpace fan) :=
      Set.univ.pi fun v =>
        interior ((archFiberBasis fan v).parallelepiped : Set ↥(ArchToricFiber fan v))
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun v _ => isOpen_interior
    have hU_sub : U ⊆ interior B :=
      hU_open.subset_interior_iff.mpr (Set.pi_mono fun v _ => interior_subset)
    exact ⟨x_int, hU_sub fun v _ => hx_int v⟩
  have hB_vol : archHaar fan B = 1 := by
    unfold archHaar archFiberHaar B
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun v _ => ?_
    exact (archFiberBasis fan v).addHaar_self
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (archHaar fan) B hB_cpt hB_int
    (by rw [hB_vol]; exact one_ne_zero)
    (by rw [hB_vol]; exact ENNReal.one_ne_top)

/-- Global product Haar measure `(archHaar Σ).prod Measure.count` on `SphericalToricGroup Σ`. -/
def sphericalHaar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Measure (SphericalToricGroup fan) :=
  (archHaar fan).prod Measure.count

instance isAddHaarMeasure_sphericalHaar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : (sphericalHaar fan).IsAddHaarMeasure := by
  have : (sphericalHaar fan).IsAddLeftInvariant := by
    unfold sphericalHaar; infer_instance
  let B_arch : Set (ArchToricSpace fan) :=
    Set.univ.pi fun v => ((archFiberBasis fan v).parallelepiped : Set ↥(ArchToricFiber fan v))
  let B : Set (SphericalToricGroup fan) := B_arch ×ˢ ({0} : Set (DiscToricSpace fan))
  have hBa_cpt : IsCompact B_arch :=
    isCompact_univ_pi fun v => (archFiberBasis fan v).parallelepiped.isCompact
  have hB_cpt : IsCompact B := hBa_cpt.prod isCompact_singleton
  choose x_int hx_int using fun v : InfinitePlace K =>
    (archFiberBasis fan v).parallelepiped.interior_nonempty
  have hB_int : (interior B).Nonempty := by
    let U_a : Set (ArchToricSpace fan) :=
      Set.univ.pi fun v =>
        interior ((archFiberBasis fan v).parallelepiped : Set ↥(ArchToricFiber fan v))
    let U : Set (SphericalToricGroup fan) := U_a ×ˢ ({0} : Set (DiscToricSpace fan))
    have hU_open : IsOpen U :=
      (isOpen_set_pi Set.finite_univ fun v _ => isOpen_interior).prod (isOpen_discrete _)
    have hU_sub : U ⊆ interior B :=
      hU_open.subset_interior_iff.mpr
        (Set.prod_mono (Set.pi_mono fun v _ => interior_subset) Set.Subset.rfl)
    exact ⟨(x_int, 0), hU_sub ⟨fun v _ => hx_int v, rfl⟩⟩
  have hB_vol : sphericalHaar fan B = 1 := by
    unfold sphericalHaar B archHaar archFiberHaar B_arch
    rw [Measure.prod_prod, Measure.count_singleton, mul_one, Measure.pi_pi]
    exact Finset.prod_eq_one fun v _ => (archFiberBasis fan v).addHaar_self
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (sphericalHaar fan) B hB_cpt hB_int
    (by rw [hB_vol]; exact one_ne_zero)
    (by rw [hB_vol]; exact ENNReal.one_ne_top)

lemma exists_sphericalFundDomain {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    ∃ s : Set (SphericalToricGroup fan),
      IsAddFundamentalDomain (sphericalLattice fan) s (sphericalHaar fan) ∧
      sphericalHaar fan s ≠ 0 ∧
      sphericalHaar fan s ≠ ⊤ := by
  have : CompactSpace (SphericalToricGroup fan ⧸ sphericalLattice fan) :=
    compactSpace_sphericalQuotient h_aniso fan
  let qMap : SphericalToricGroup fan → SphericalToricGroup fan ⧸ sphericalLattice fan :=
    QuotientAddGroup.mk
  have hq_open : IsOpenMap qMap := QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap
  choose U_x hU_cpt hU_nhds using fun x : SphericalToricGroup fan => exists_compact_mem_nhds x
  have hcov : (Set.univ : Set (SphericalToricGroup fan ⧸ sphericalLattice fan)) ⊆
      ⋃ x : SphericalToricGroup fan, qMap '' interior (U_x x) := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact Set.mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hU_nhds x), rfl⟩
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x => qMap '' interior (U_x x))
    (fun x => hq_open _ isOpen_interior) hcov
  let K_big : Set (SphericalToricGroup fan) := ⋃ x ∈ F, U_x x
  have hK_cpt : IsCompact K_big := F.isCompact_biUnion fun x _ => hU_cpt x
  obtain ⟨s, hs_sub, hs_meas, hs_uniq⟩ :=
    Thesis.tile_add (sphericalLattice fan) K_big hK_cpt.measurableSet fun y => by
      have hqy : qMap y ∈ ⋃ x ∈ F, qMap '' interior (U_x x) := hF_cov (Set.mem_univ _)
      simp only [Set.mem_iUnion, Set.mem_image] at hqy
      obtain ⟨x₀, hx₀F, z, hz_int, hqz⟩ := hqy
      have hdiff : -y + z ∈ sphericalLattice fan := QuotientAddGroup.eq.mp hqz.symm
      refine ⟨⟨-y + z, hdiff⟩, ?_⟩
      change (-y + z) + y ∈ K_big
      have hzy : (-y + z) + y = z := by abel
      rw [hzy]
      exact Set.mem_biUnion hx₀F (interior_subset hz_int)
  have hfd : IsAddFundamentalDomain (sphericalLattice fan) s (sphericalHaar fan) :=
    .mk' hs_meas.nullMeasurableSet hs_uniq
  have hlt_top : sphericalHaar fan s < ⊤ :=
    (measure_mono hs_sub).trans_lt hK_cpt.measure_lt_top
  have hne_zero : sphericalHaar fan s ≠ 0 := by
    intro h0
    have : Countable (sphericalLattice fan) := countable_of_Lindelof_of_discrete
    have huniv0 : sphericalHaar fan Set.univ = 0 :=
      hfd.measure_zero_of_invariant Set.univ (fun _ => by ext; simp) (by simpa using h0)
    exact ((sphericalHaar fan).measure_pos_of_mem_nhds
      (x := (0 : SphericalToricGroup fan)) Filter.univ_mem).ne' huniv0
  exact ⟨s, hfd, hne_zero, hlt_top.ne⟩

/-- Chosen measurable finite-volume fundamental domain for `sphericalLattice Σ` in
`SphericalToricGroup Σ`. -/
def sphericalFundDomain {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Set (SphericalToricGroup fan) :=
  (exists_sphericalFundDomain h_aniso fan).choose

private lemma isAddFundamentalDomain_sphericalFundDomain {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    IsAddFundamentalDomain (sphericalLattice fan)
      (sphericalFundDomain h_aniso fan) (sphericalHaar fan) :=
  (exists_sphericalFundDomain h_aniso fan).choose_spec.1

lemma sphericalFundDomain_vol_pos {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    0 < (sphericalHaar fan).real (sphericalFundDomain h_aniso fan) :=
  ENNReal.toReal_pos
    (exists_sphericalFundDomain h_aniso fan).choose_spec.2.1
    (exists_sphericalFundDomain h_aniso fan).choose_spec.2.2

private lemma sphericalFundDomain_measure_ne_top {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    sphericalHaar fan (sphericalFundDomain h_aniso fan) ≠ ⊤ :=
  (exists_sphericalFundDomain h_aniso fan).choose_spec.2.2

/-- Purely archimedean sublattice `Γ_∞ = {x ∈ V_∞ | (x, 0) ∈ sphericalLattice Σ}`. -/
def archSphericalLattice {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : AddSubgroup (ArchToricSpace fan) where
  carrier := {x | (x, (0 : DiscToricSpace fan)) ∈ sphericalLattice fan}
  zero_mem' := (sphericalLattice fan).zero_mem
  add_mem' {a b} ha hb := by
    have h := (sphericalLattice fan).add_mem ha hb
    simpa using h
  neg_mem' {a} ha := by
    have h := (sphericalLattice fan).neg_mem ha
    simpa using h

instance discreteTopology_archSphericalLattice {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    DiscreteTopology (archSphericalLattice fan) := by
  let emb (x : archSphericalLattice fan) : sphericalLattice fan := ⟨(x.1, 0), x.2⟩
  have hemb_cont : Continuous emb :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
  apply discreteTopology_of_isOpen_singleton_zero
  rw [← Set.preimage_image_eq ({0} : Set (archSphericalLattice fan)) hemb_inj]
  exact (isOpen_discrete _).preimage hemb_cont

private lemma compactSpace_archSphericalQuotient {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    CompactSpace (ArchToricSpace fan ⧸ archSphericalLattice fan) := by
  have : CompactSpace (SphericalToricGroup fan ⧸ sphericalLattice fan) :=
    compactSpace_sphericalQuotient h_aniso fan
  let Γ_D : AddSubgroup (DiscToricSpace fan) :=
    (sphericalLattice fan).map (AddMonoidHom.snd (ArchToricSpace fan) (DiscToricSpace fan))
  let Q_D := DiscToricSpace fan ⧸ Γ_D
  have : DiscreteTopology Q_D :=
    discreteTopology_iff_forall_isOpen.mpr fun U =>
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.mp (isOpen_discrete _)
  let descD : SphericalToricGroup fan ⧸ sphericalLattice fan → Q_D :=
    Quotient.lift (fun p : SphericalToricGroup fan => QuotientAddGroup.mk (s := Γ_D) p.2)
      fun a b hab => by
        apply QuotientAddGroup.eq.mpr
        exact AddSubgroup.mem_map.mpr ⟨-a + b, QuotientAddGroup.leftRel_apply.mp hab, rfl⟩
  have hdescD_cont : Continuous descD :=
    (QuotientAddGroup.continuous_mk.comp continuous_snd).quotient_lift _
  let kerD : Set (SphericalToricGroup fan ⧸ sphericalLattice fan) := descD ⁻¹' {0}
  have hkerD_cpt : IsCompact kerD :=
    ((isClosed_discrete ({0} : Set Q_D)).preimage hdescD_cont).isCompact
  let embA : ArchToricSpace fan ⧸ archSphericalLattice fan →
      SphericalToricGroup fan ⧸ sphericalLattice fan :=
    Quotient.lift (fun x : ArchToricSpace fan =>
      QuotientAddGroup.mk (s := sphericalLattice fan) (x, 0))
      fun x₁ x₂ h12 => by
        apply QuotientAddGroup.eq.mpr
        have hm : -x₁ + x₂ ∈ archSphericalLattice fan :=
          QuotientAddGroup.leftRel_apply.mp h12
        have heq : -(x₁, (0 : DiscToricSpace fan)) + (x₂, 0) = (-x₁ + x₂, 0) := by
          ext <;> simp
        rw [heq]
        exact hm
  have hembA_cont : Continuous embA :=
    (QuotientAddGroup.continuous_mk.comp
      (continuous_id.prodMk continuous_const)).quotient_lift _
  have hembA_inj : Function.Injective embA := by
    intro q₁ q₂ h
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    apply QuotientAddGroup.eq.mpr
    have hm : -(x₁, (0 : DiscToricSpace fan)) + (x₂, 0) ∈ sphericalLattice fan :=
      QuotientAddGroup.eq.mp h
    have heq : -(x₁, (0 : DiscToricSpace fan)) + (x₂, 0) = (-x₁ + x₂, 0) := by
      ext <;> simp
    rw [heq] at hm
    exact hm
  have hembA_open : IsOpenMap embA := by
    intro U hU
    let V : Set (ArchToricSpace fan) :=
      (QuotientAddGroup.mk : ArchToricSpace fan →
        ArchToricSpace fan ⧸ archSphericalLattice fan) ⁻¹' U
    have hV_open : IsOpen V := hU.preimage QuotientAddGroup.continuous_mk
    have hprod_open : IsOpen (V ×ˢ ({0} : Set (DiscToricSpace fan))) :=
      hV_open.prod (isOpen_discrete _)
    have himg_eq : embA '' U =
        (QuotientAddGroup.mk : SphericalToricGroup fan →
          SphericalToricGroup fan ⧸ sphericalLattice fan) ''
          (V ×ˢ ({0} : Set (DiscToricSpace fan))) := by
      ext q
      simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨qa, hqaU, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective qa
        exact ⟨(x, 0), ⟨hqaU, rfl⟩, rfl⟩
      · rintro ⟨⟨x, d⟩, ⟨hxV, rfl⟩, rfl⟩
        exact ⟨QuotientAddGroup.mk x, hxV, rfl⟩
    rw [himg_eq]
    exact QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ hprod_open
  have hrange_eq : Set.range embA = kerD := by
    ext q
    simp only [Set.mem_range, kerD, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨qa, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective qa
      exact QuotientAddGroup.mk_zero Γ_D
    · intro hq0
      obtain ⟨⟨x, d⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      change QuotientAddGroup.mk (s := Γ_D) d = 0 at hq0
      rw [QuotientAddGroup.eq_zero_iff] at hq0
      obtain ⟨γ, hγ_in, hγ_snd⟩ := AddSubgroup.mem_map.mp hq0
      change γ.2 = d at hγ_snd
      refine ⟨QuotientAddGroup.mk (x - γ.1), ?_⟩
      change QuotientAddGroup.mk (s := sphericalLattice fan) (x - γ.1, 0) =
        QuotientAddGroup.mk (s := sphericalLattice fan) (x, d)
      apply QuotientAddGroup.eq.mpr
      have hdiff : -(x - γ.1, (0 : DiscToricSpace fan)) + (x, d) = γ :=
        Prod.ext (by change -(x - γ.1) + x = γ.1; abel)
          (by change -(0 : DiscToricSpace fan) + d = γ.2; simp [hγ_snd])
      rw [hdiff]
      exact hγ_in
  have hemb : Topology.IsOpenEmbedding embA :=
    .of_continuous_injective_isOpenMap hembA_cont hembA_inj hembA_open
  refine ⟨(hemb.isEmbedding.isCompact_iff (s := Set.univ)).mpr ?_⟩
  rw [Set.image_univ, hrange_eq]
  exact hkerD_cpt

/-- Full `ℝ`-span of `archSphericalLattice Σ` inside `ArchToricSpace Σ`. -/
private lemma span_archSphericalLattice {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    Submodule.span ℝ (archSphericalLattice fan : Set (ArchToricSpace fan)) = ⊤ := by
  have : CompactSpace (ArchToricSpace fan ⧸ archSphericalLattice fan) :=
    compactSpace_archSphericalQuotient h_aniso fan
  let W : Submodule ℝ (ArchToricSpace fan) :=
    Submodule.span ℝ (archSphericalLattice fan : Set (ArchToricSpace fan))
  by_contra hW_ne
  have hex_not : ∃ x₀ : ArchToricSpace fan, x₀ ∉ W := by
    by_contra! hall
    apply hW_ne
    rw [eq_top_iff]
    intro x _
    exact hall x
  obtain ⟨x₀, hx₀⟩ := hex_not
  let q₀ : ArchToricSpace fan ⧸ W := W.mkQ x₀
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    exact hx₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let bQ := Module.finBasis ℝ (ArchToricSpace fan ⧸ W)
  have hex_k : ∃ k, bQ.repr q₀ k ≠ 0 := by
    by_contra! hall0
    apply hq₀_ne
    apply bQ.repr.injective
    ext k
    simp [hall0 k]
  obtain ⟨k₀, hk₀⟩ := hex_k
  let L : ArchToricSpace fan →ₗ[ℝ] ℝ := (bQ.coord k₀).comp W.mkQ
  have hL_ne : L x₀ ≠ 0 := hk₀
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  let descL : ArchToricSpace fan ⧸ archSphericalLattice fan → ℝ :=
    Quotient.lift L fun x₁ x₂ h12 => by
      have hm : -x₁ + x₂ ∈ archSphericalLattice fan :=
        QuotientAddGroup.leftRel_apply.mp h12
      have hW_mem : -x₁ + x₂ ∈ W := Submodule.subset_span hm
      have h0 : L (-x₁ + x₂) = 0 := by
        change bQ.coord k₀ (W.mkQ (-x₁ + x₂)) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hW_mem, map_zero]
      rw [map_add, map_neg] at h0
      linarith
  have hdescL_cont : Continuous descL := hL_cont.quotient_lift _
  have hdescL_surj : Set.range descL = Set.univ := by
    refine Set.eq_univ_of_forall fun r => ?_
    refine ⟨QuotientAddGroup.mk ((r / L x₀) • x₀), ?_⟩
    change L ((r / L x₀) • x₀) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hL_ne]
  have huniv_cpt : IsCompact (Set.univ : Set ℝ) :=
    hdescL_surj ▸ isCompact_range hdescL_cont
  have hcov : (Set.univ : Set ℝ) ⊆ ⋃ n : ℕ, Set.Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    intro r _
    refine Set.mem_iUnion.mpr ⟨⌈|r|⌉₊, ?_⟩
    have hle : |r| ≤ (⌈|r|⌉₊ : ℝ) := Nat.le_ceil |r|
    have h1 := (abs_le.mp hle).1
    have h2 := (abs_le.mp hle).2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨F, hF⟩ := huniv_cpt.elim_finite_subcover
    (fun n : ℕ => Set.Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))
    (fun _ => isOpen_Ioo) hcov
  let N : ℕ := F.sup id + 1
  have hmem := hF (Set.mem_univ (N : ℝ))
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨n, hnF, _, hlt⟩ := hmem
  have hle_sup : n ≤ F.sup id := Finset.le_sup (f := id) hnF
  have hlt_nat : N < n + 1 := by exact_mod_cast hlt
  omega

end MeasureAndCocompactness

/-! ## 3C. Pontryagin Dual `SphericalToricChar` and Adelic Toric Poisson Summation -/

section CharactersAndPoisson

private lemma baer_int_addCircle : Module.Baer ℤ (AddCircle (1 : ℝ)) := by
  intro I g
  obtain ⟨d, rfl⟩ := Submodule.IsPrincipal.principal I
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by simpa using Ideal.mem_span_singleton.mp hx
    subst hx0
    have h0 : (⟨0, hx⟩ : Ideal.span ({0} : Set ℤ)) = 0 := Subtype.ext rfl
    simp only [h0, map_zero]
  · let q : AddCircle (1 : ℝ) :=
      DivisibleBy.div (g ⟨d, Ideal.subset_span (Set.mem_singleton d)⟩) d
    have hq : d • q = g ⟨d, Ideal.subset_span (Set.mem_singleton d)⟩ :=
      DivisibleBy.div_cancel _ hd
    refine ⟨(LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight q, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change (d * k) • q = g ⟨d * k, hx⟩
    have heq : (⟨d * k, hx⟩ : Ideal.span ({d} : Set ℤ)) =
        k • ⟨d, Ideal.subset_span (Set.mem_singleton d)⟩ :=
      Subtype.ext (mul_comm d k)
    rw [heq, map_smul, ← hq, ← mul_smul, mul_comm k d]

private lemma exists_archSphericalLattice_basis {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    ∃ (I : Set (ArchToricSpace fan)),
      I ⊆ (archSphericalLattice fan : Set (ArchToricSpace fan)) ∧
      ∃ b : Module.Basis I ℝ (ArchToricSpace fan), ∀ i : I, b i = (i : ArchToricSpace fan) := by
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ :=
    exists_linearIndependent ℝ (archSphericalLattice fan : Set (ArchToricSpace fan))
  rw [span_archSphericalLattice h_aniso fan] at hI_span
  have hrange : Submodule.span ℝ (Set.range ((↑) : I → ArchToricSpace fan)) = ⊤ := by
    rwa [Subtype.range_coe]
  refine ⟨I, hI_sub, Module.Basis.mk hI_ind hrange.ge, fun i => ?_⟩
  simp [Module.Basis.mk_apply]

lemma exists_archSphericalLattice_intBasis {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    ∃ (n : ℕ) (bℤ : Module.Basis (Fin n) ℤ (archSphericalLattice fan))
      (bℝ : Module.Basis (Fin n) ℝ (ArchToricSpace fan)),
      ∀ i : Fin n, bℝ i = (bℤ i : ArchToricSpace fan) := by
  obtain ⟨I, hI_sub, b, hb⟩ := exists_archSphericalLattice_basis h_aniso fan
  have : Finite I := Module.Finite.finite_basis b
  cases nonempty_fintype I
  let bLat (i : I) : archSphericalLattice fan := ⟨b i, hb i ▸ hI_sub i.2⟩
  let L₀ : AddSubgroup (archSphericalLattice fan) :=
    AddSubgroup.closure (Set.range bLat)
  let P_box : Set (I → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hP_cpt : IsCompact P_box := isCompact_univ_pi fun _ => isCompact_Icc
  let linMap (r : I → ℝ) : ArchToricSpace fan := ∑ i : I, r i • b i
  have hlin_cont : Continuous linMap :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  let P_arch : Set (ArchToricSpace fan) := linMap '' P_box
  have hPa_cpt : IsCompact P_arch := hP_cpt.image hlin_cont
  let R₀ : Set (archSphericalLattice fan) := Subtype.val ⁻¹' P_arch
  have hR₀_fin : R₀.Finite := by
    have hclosed : IsClosed (archSphericalLattice fan : Set (ArchToricSpace fan)) :=
      AddSubgroup.isClosed_of_discreteTopology
    have hinter_cpt : IsCompact (P_arch ∩ (archSphericalLattice fan : Set _)) :=
      hPa_cpt.inter_right hclosed
    have hemb : Topology.IsClosedEmbedding
        (Subtype.val : archSphericalLattice fan → ArchToricSpace fan) :=
      hclosed.isClosedEmbedding_subtypeVal
    have himg_eq : Subtype.val '' R₀ = P_arch ∩ (archSphericalLattice fan : Set _) := by
      ext x
      simp only [R₀, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
      exact ⟨fun ⟨γ, hγ, hval⟩ => ⟨hval ▸ hγ, hval ▸ γ.2⟩,
        fun ⟨hxP, hxL⟩ => ⟨⟨x, hxL⟩, hxP, rfl⟩⟩
    have hR_cpt : IsCompact R₀ := by
      rw [hemb.isEmbedding.isCompact_iff, himg_eq]
      exact hinter_cpt
    exact hR_cpt.finite_of_discrete
  have hquot_fin : Finite (archSphericalLattice fan ⧸ L₀) := by
    have : Finite R₀ := hR₀_fin.to_subtype
    let qL : R₀ → archSphericalLattice fan ⧸ L₀ :=
      fun r => QuotientAddGroup.mk (s := L₀) r.1
    refine Finite.of_surjective qL fun q => ?_
    obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk_surjective q
    let c := b.repr γ.1
    let γ_fl : archSphericalLattice fan := ∑ i : I, ⌊c i⌋ • bLat i
    have hfl_mem : γ_fl ∈ L₀ :=
      AddSubgroup.sum_mem _ fun i _ =>
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    let γ_fr : archSphericalLattice fan := γ - γ_fl
    have hfr_val : γ_fr.1 = ∑ i : I, Int.fract (c i) • b i := by
      change γ.1 - (∑ i : I, ⌊c i⌋ • bLat i).1 = _
      have hcoe : (∑ i : I, ⌊c i⌋ • bLat i).1 = ∑ i : I, ⌊c i⌋ • b i := by
        simp [bLat]
      rw [hcoe]
      conv_lhs => rw [← b.sum_repr γ.1]
      change (∑ i : I, c i • b i) - (∑ i : I, ⌊c i⌋ • b i) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      funext v
      apply Subtype.ext
      funext j
      change c i * (b i v).1 j - (⌊c i⌋ : ℤ) • (b i v).1 j = Int.fract (c i) * (b i v).1 j
      rw [zsmul_eq_mul, Int.fract]
      ring
    have hfr_mem : γ_fr ∈ R₀ := by
      change γ_fr.1 ∈ P_arch
      rw [hfr_val]
      exact ⟨fun i => Int.fract (c i),
        fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    refine ⟨⟨γ_fr, hfr_mem⟩, ?_⟩
    dsimp only [qL]
    rw [QuotientAddGroup.eq]
    have hdiff : -γ_fr + γ = γ_fl := by simp [γ_fr]
    rwa [hdiff]
  let N₀ : ℕ := Nat.card (archSphericalLattice fan ⧸ L₀)
  have hN₀_pos : 0 < N₀ := Nat.card_pos
  have hN₀_ne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀_pos.ne'
  let bScale (i : I) : ArchToricSpace fan := (N₀ : ℝ)⁻¹ • b i
  have hbScale_real : LinearIndependent ℝ bScale := by
    refine Fintype.linearIndependent_iff.mpr fun r hr i => ?_
    have hsum : ∑ j : I, (r j * (N₀ : ℝ)⁻¹) • b j = 0 := by
      simpa [bScale, smul_smul] using hr
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum i
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hN₀_ne)
  have hbScale_int : LinearIndependent ℤ bScale :=
    hbScale_real.restrict_scalars' ℤ
  let N_sub : Submodule ℤ (ArchToricSpace fan) :=
    (archSphericalLattice fan).toIntSubmodule
  have hN_le : N_sub ≤ Submodule.span ℤ (Set.range bScale) := by
    intro x hx
    let γ : archSphericalLattice fan := ⟨x, hx⟩
    have hN₀γ : N₀ • γ ∈ L₀ := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      have : Finite (Multiplicative (archSphericalLattice fan ⧸ L₀)) :=
        inferInstanceAs (Finite (archSphericalLattice fan ⧸ L₀))
      cases nonempty_fintype (Multiplicative (archSphericalLattice fan ⧸ L₀))
      have hcard : Fintype.card (Multiplicative (archSphericalLattice fan ⧸ L₀)) = N₀ := by
        rw [← Nat.card_eq_fintype_card]; rfl
      have hpow : (Multiplicative.ofAdd (QuotientAddGroup.mk (s := L₀) γ)) ^ N₀ = 1 := by
        rw [← hcard]; exact pow_card_eq_one
      exact Multiplicative.ofAdd.injective hpow
    have hL₀_le : ∀ z ∈ L₀, (z : ArchToricSpace fan) ∈ Submodule.span ℤ (Set.range b) := by
      intro z hz
      refine AddSubgroup.closure_induction
        (fun _ h => by obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun _ _ ha => Submodule.neg_mem _ ha) hz
    have hN₀x : ((N₀ : ℝ) • x) ∈ Submodule.span ℤ (Set.range b) := by
      have hcoe : ((N₀ • γ : archSphericalLattice fan) : ArchToricSpace fan) =
          (N₀ : ℝ) • x := by
        change N₀ • x = (N₀ : ℝ) • x
        exact (Nat.cast_smul_eq_nsmul ℝ N₀ x).symm
      rw [← hcoe]
      exact hL₀_le _ hN₀γ
    have hmap : x ∈ Submodule.map
        ((N₀ : ℝ)⁻¹ • (LinearMap.id : ArchToricSpace fan →ₗ[ℝ] ArchToricSpace fan)
          |>.restrictScalars ℤ)
        (Submodule.span ℤ (Set.range b)) := by
      refine ⟨(N₀ : ℝ) • x, hN₀x, ?_⟩
      change (N₀ : ℝ)⁻¹ • ((N₀ : ℝ) • x) = x
      rw [smul_smul, inv_mul_cancel₀ hN₀_ne, one_smul]
    refine (Submodule.map_span_le _ _ _ |>.mpr ?_) hmap
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨n, bN⟩ := Submodule.basisOfPidOfLESpan hbScale_int hN_le
  let eqvN : N_sub ≃ₗ[ℤ] archSphericalLattice fan := LinearEquiv.refl ℤ _
  let bℤ : Module.Basis (Fin n) ℤ (archSphericalLattice fan) := bN.map eqvN
  let vℝ (k : Fin n) : ArchToricSpace fan := (bℤ k : ArchToricSpace fan)
  have hspan_vℝ : ⊤ ≤ Submodule.span ℝ (Set.range vℝ) := by
    rw [← span_archSphericalLattice h_aniso fan]
    refine Submodule.span_le.mpr fun x hx => ?_
    let γ : archSphericalLattice fan := ⟨x, hx⟩
    have hrepr := bℤ.sum_repr γ
    have hx_eq : x = ∑ k : Fin n, ((bℤ.repr γ k : ℤ) : ℝ) • vℝ k := by
      have h1 := congrArg (Subtype.val : archSphericalLattice fan → ArchToricSpace fan) hrepr
      dsimp only [γ] at h1
      rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Int.cast_smul_eq_zsmul ℝ (bℤ.repr ⟨x, hx⟩ k) (vℝ k)).symm
    rw [hx_eq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hn_le : n ≤ Fintype.card I := by
    have : Module.Finite ℤ N_sub := Module.Finite.of_basis bN
    have : Module.Finite ℤ (Submodule.span ℤ (Set.range bScale)) :=
      Module.Finite.of_basis (Module.Basis.span hbScale_int)
    let incl : N_sub →ₗ[ℤ] Submodule.span ℤ (Set.range bScale) :=
      Submodule.inclusion hN_le
    have hrank1 := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hN_le)
    have hrankN : Module.finrank ℤ N_sub = n := by
      rw [Module.finrank_eq_card_basis bN, Fintype.card_fin]
    have hrankSpan : Module.finrank ℤ (Submodule.span ℤ (Set.range bScale)) = Fintype.card I := by
      rw [Module.finrank_eq_card_basis (Module.Basis.span hbScale_int)]
    omega
  have hn_ge : Fintype.card I ≤ n := by
    have h1 : Module.finrank ℝ (ArchToricSpace fan) ≤ Fintype.card (Fin n) := by
      have htop : Module.finrank ℝ (⊤ : Submodule ℝ (ArchToricSpace fan)) ≤
          Module.finrank ℝ (Submodule.span ℝ (Set.range vℝ)) :=
        Submodule.finrank_mono hspan_vℝ
      rw [finrank_top] at htop
      refine htop.trans ((finrank_span_le_card (Set.range vℝ)).trans ?_)
      rw [Set.toFinset_card]
      exact Fintype.card_range_le vℝ
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at h1
    exact h1
  have hcard_eq : Fintype.card (Fin n) = Module.finrank ℝ (ArchToricSpace fan) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    omega
  let bℝ : Module.Basis (Fin n) ℝ (ArchToricSpace fan) :=
    basisOfTopLeSpanOfCardEqFinrank vℝ hspan_vℝ hcard_eq
  refine ⟨n, bℤ, bℝ, fun k => ?_⟩
  rw [show bℝ = basisOfTopLeSpanOfCardEqFinrank vℝ hspan_vℝ hcard_eq from rfl,
    coe_basisOfTopLeSpanOfCardEqFinrank]

/-- Continuous unitary character of `SphericalToricGroup Σ ⧸ sphericalLattice Σ`, represented
canonically by its `ℝ`-linear archimedean functional `lin` and discrete finite-place homomorphism
`discHom`. -/
@[ext]
structure SphericalToricChar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) where
  lin : ArchToricSpace fan →ₗ[ℝ] ℝ
  discHom : DiscToricSpace fan →+ AddCircle (1 : ℝ)
  map_lattice : ∀ γ ∈ sphericalLattice fan,
    (lin γ.1 : AddCircle (1 : ℝ)) + discHom γ.2 = 0

namespace SphericalToricChar

instance {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Zero (SphericalToricChar fan) :=
  ⟨⟨0, 0, fun _ _ => by simp⟩⟩

instance {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Add (SphericalToricChar fan) :=
  ⟨fun χ₁ χ₂ =>
    ⟨χ₁.lin + χ₂.lin, χ₁.discHom + χ₂.discHom, fun γ hγ => by
      simp only [LinearMap.add_apply, AddMonoidHom.add_apply, AddCircle.coe_add]
      calc
        ((χ₁.lin γ.1 : AddCircle (1 : ℝ)) + (χ₂.lin γ.1 : AddCircle (1 : ℝ))) +
            (χ₁.discHom γ.2 + χ₂.discHom γ.2) =
          ((χ₁.lin γ.1 : AddCircle (1 : ℝ)) + χ₁.discHom γ.2) +
            ((χ₂.lin γ.1 : AddCircle (1 : ℝ)) + χ₂.discHom γ.2) := by abel
        _ = 0 := by rw [χ₁.map_lattice γ hγ, χ₂.map_lattice γ hγ, add_zero]⟩⟩

instance {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : Neg (SphericalToricChar fan) :=
  ⟨fun χ =>
    ⟨-χ.lin, -χ.discHom, fun γ hγ => by
      simp only [LinearMap.neg_apply, AddMonoidHom.neg_apply, AddCircle.coe_neg]
      rw [← neg_add, χ.map_lattice γ hγ, neg_zero]⟩⟩

@[simp] lemma zero_lin {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : (0 : SphericalToricChar fan).lin = 0 := rfl

@[simp] lemma zero_discHom {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : (0 : SphericalToricChar fan).discHom = 0 := rfl

@[simp] lemma add_lin {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ₁ χ₂ : SphericalToricChar fan) :
    (χ₁ + χ₂).lin = χ₁.lin + χ₂.lin := rfl

@[simp] lemma add_discHom {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ₁ χ₂ : SphericalToricChar fan) :
    (χ₁ + χ₂).discHom = χ₁.discHom + χ₂.discHom := rfl

@[simp] lemma neg_lin {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan) :
    (-χ).lin = -χ.lin := rfl

@[simp] lemma neg_discHom {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan) :
    (-χ).discHom = -χ.discHom := rfl

instance {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : AddCommGroup (SphericalToricChar fan) where
  add_assoc a b c := SphericalToricChar.ext
    (add_assoc a.lin b.lin c.lin) (add_assoc a.discHom b.discHom c.discHom)
  zero_add a := SphericalToricChar.ext (zero_add a.lin) (zero_add a.discHom)
  add_zero a := SphericalToricChar.ext (add_zero a.lin) (add_zero a.discHom)
  neg_add_cancel a := SphericalToricChar.ext (neg_add_cancel a.lin) (neg_add_cancel a.discHom)
  add_comm a b := SphericalToricChar.ext
    (add_comm a.lin b.lin) (add_comm a.discHom b.discHom)
  nsmul := nsmulRec
  zsmul := zsmulRec

end SphericalToricChar

/-- Underlying `AddCircle (1 : ℝ)`-valued homomorphism of a `SphericalToricChar`. -/
def sphericalCircleHom {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan) :
    SphericalToricGroup fan →+ AddCircle (1 : ℝ) where
  toFun p := (χ.lin p.1 : AddCircle (1 : ℝ)) + χ.discHom p.2
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, AddCircle.coe_add]
    abel

/-- Realization of `χ : SphericalToricChar Σ` as an `AddChar (SphericalToricGroup Σ) ℂ`. -/
def sphericalAddChar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan) :
    AddChar (SphericalToricGroup fan) ℂ where
  toFun p := (AddCircle.toCircle (sphericalCircleHom χ p) : ℂ)
  map_zero_eq_one' := by simp [sphericalCircleHom]
  map_add_eq_mul' p q := by
    change (AddCircle.toCircle (sphericalCircleHom χ (p + q)) : ℂ) = _
    rw [map_add, AddCircle.toCircle_add, Circle.coe_mul]

lemma continuous_sphericalAddChar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan) :
    Continuous (sphericalAddChar χ) := by
  change Continuous fun p : SphericalToricGroup fan =>
    (AddCircle.toCircle ((χ.lin p.1 : AddCircle (1 : ℝ)) + χ.discHom p.2) : ℂ)
  have h1 : Continuous fun p : SphericalToricGroup fan => (χ.lin p.1 : AddCircle (1 : ℝ)) :=
    QuotientAddGroup.continuous_mk.comp (χ.lin.continuous_of_finiteDimensional.comp continuous_fst)
  have h2 : Continuous fun p : SphericalToricGroup fan => χ.discHom p.2 :=
    (continuous_of_discreteTopology (f := χ.discHom)).comp continuous_snd
  exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (h1.add h2))

lemma norm_sphericalAddChar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan)
    (p : SphericalToricGroup fan) :
    ‖sphericalAddChar χ p‖ = 1 :=
  Circle.norm_coe _

lemma sphericalAddChar_zero {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (p : SphericalToricGroup fan) :
    sphericalAddChar (0 : SphericalToricChar fan) p = 1 := by
  change (AddCircle.toCircle (sphericalCircleHom (0 : SphericalToricChar fan) p) : ℂ) = 1
  simp [sphericalCircleHom]

lemma sphericalAddChar_add {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ₁ χ₂ : SphericalToricChar fan)
    (p : SphericalToricGroup fan) :
    sphericalAddChar (χ₁ + χ₂) p = sphericalAddChar χ₁ p * sphericalAddChar χ₂ p := by
  change (AddCircle.toCircle (sphericalCircleHom (χ₁ + χ₂) p) : ℂ) =
    (AddCircle.toCircle (sphericalCircleHom χ₁ p) : ℂ) *
      (AddCircle.toCircle (sphericalCircleHom χ₂ p) : ℂ)
  have hsum : sphericalCircleHom (χ₁ + χ₂) p =
      sphericalCircleHom χ₁ p + sphericalCircleHom χ₂ p := by
    dsimp only [sphericalCircleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      SphericalToricChar.add_lin, SphericalToricChar.add_discHom,
      LinearMap.add_apply, AddMonoidHom.add_apply]
    rw [AddCircle.coe_add]
    abel
  rw [hsum, AddCircle.toCircle_add, Circle.coe_mul]

lemma sphericalAddChar_lattice {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan)
    (γ : sphericalLattice fan) :
    sphericalAddChar χ γ.1 = 1 := by
  change (AddCircle.toCircle ((χ.lin γ.1.1 : AddCircle (1 : ℝ)) + χ.discHom γ.1.2) : ℂ) = 1
  rw [χ.map_lattice γ.1 γ.2, AddCircle.toCircle_zero, Circle.coe_one]

private lemma sphericalAddChar_eq_one_iff {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan)
    (p : SphericalToricGroup fan) :
    sphericalAddChar χ p = 1 ↔ sphericalCircleHom χ p = 0 := by
  constructor
  · intro h
    have hc : AddCircle.toCircle (sphericalCircleHom χ p) = 1 := Circle.ext h
    rw [← AddCircle.toCircle_zero] at hc
    exact AddCircle.injective_toCircle one_ne_zero hc
  · intro h
    change (AddCircle.toCircle (sphericalCircleHom χ p) : ℂ) = 1
    rw [h, AddCircle.toCircle_zero, Circle.coe_one]

private lemma sphericalAddChar_ne_one_of_ne_zero {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {χ : SphericalToricChar fan} (hχ : χ ≠ 0) :
    ∃ p : SphericalToricGroup fan, sphericalAddChar χ p ≠ 1 := by
  by_contra! hall
  apply hχ
  have h0 : ∀ p : SphericalToricGroup fan, sphericalCircleHom χ p = 0 :=
    fun p => (sphericalAddChar_eq_one_iff χ p).mp (hall p)
  have hdisc : χ.discHom = 0 := by
    refine AddMonoidHom.ext fun d => ?_
    simpa [sphericalCircleHom] using h0 (0, d)
  have hlin : χ.lin = 0 := by
    refine LinearMap.ext fun x => ?_
    change χ.lin x = 0
    by_contra hx
    let t : ℝ := (2 * |χ.lin x|)⁻¹
    have ht_eval : χ.lin (t • x) = t * χ.lin x := by
      rw [map_smul, smul_eq_mul]
    have hcir := h0 (t • x, 0)
    dsimp only [sphericalCircleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hcir
    rw [map_zero, add_zero, ht_eval, AddCircle.coe_eq_zero_iff] at hcir
    obtain ⟨n, hn⟩ := hcir
    rw [zsmul_eq_mul, mul_one] at hn
    have habs : |t * χ.lin x| = 1 / 2 := by
      dsimp only [t]
      rw [abs_mul, abs_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
      have hne : |χ.lin x| ≠ 0 := abs_ne_zero.mpr hx
      field_simp [hne]
    rw [← hn] at habs
    have habs_int : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_int] at habs
    have h2 : (2 * n.natAbs : ℕ) = 1 := by
      have hmul : (2 : ℝ) * (n.natAbs : ℝ) = 1 := by linarith
      exact_mod_cast hmul
    omega
  exact SphericalToricChar.ext hlin hdisc

private lemma exists_addCircleHom_ne_zero {A : Type*} [AddCommGroup A]
    {a₀ : A} (ha₀ : a₀ ≠ 0) :
    ∃ φ : A →+ AddCircle (1 : ℝ), φ a₀ ≠ 0 := by
  let Z₀ := AddSubgroup.zmultiples a₀
  by_cases htor : ∃ m : ℕ, 0 < m ∧ m • a₀ = 0
  · classical
    let m : ℕ := Nat.find htor
    have hm_spec := Nat.find_spec htor
    have hm_pos : 0 < m := hm_spec.1
    have hm_zero : m • a₀ = 0 := hm_spec.2
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 1 := by omega
      rw [hm1, one_nsmul] at hm_zero
      exact ha₀ hm_zero
    have hdvd : ∀ k : ℤ, k • a₀ = 0 → (m : ℤ) ∣ k := by
      intro k hk
      have hmod_pos : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by omega)
      have hmod_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k (by omega)
      let r : ℕ := (k % (m : ℤ)).toNat
      have hr_eq : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod_pos
      have hr_lt : r < m := by omega
      have hr_zero : r • a₀ = 0 := by
        have hdiv := Int.emod_add_mul_ediv k (m : ℤ)
        have h1 : (r : ℤ) • a₀ + ((m : ℤ) * (k / (m : ℤ))) • a₀ = k • a₀ := by
          rw [← add_zsmul, hr_eq, hdiv]
        have h2 : ((m : ℤ) * (k / (m : ℤ))) • a₀ = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, hm_zero, zsmul_zero]
        rw [h2, add_zero, hk, natCast_zsmul] at h1
        exact h1
      by_cases hr0 : r = 0
      · refine Int.dvd_of_emod_eq_zero ?_
        rw [← hr_eq, hr0, Nat.cast_zero]
      · exact (Nat.find_min htor hr_lt ⟨Nat.pos_of_ne_zero hr0, hr_zero⟩).elim
    have hex_k (z : Z₀) : ∃ k : ℤ, k • a₀ = z.1 :=
      AddSubgroup.mem_zmultiples_iff.mp z.2
    choose kfn hkfn using hex_k
    have hwd : ∀ (k₁ k₂ : ℤ), k₁ • a₀ = k₂ • a₀ →
        (((k₁ : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
          (((k₂ : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      intro k₁ k₂ h12
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      have hsub : (k₁ - k₂) • a₀ = 0 := by rw [sub_zsmul, h12]; abel
      obtain ⟨q, hq⟩ := hdvd (k₁ - k₂) hsub
      refine ⟨q, ?_⟩
      rw [zsmul_eq_mul, mul_one]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hcast : ((k₁ : ℝ) - (k₂ : ℝ)) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
      rw [← sub_div, hcast, mul_div_cancel_left₀ _ hm_ne]
    let g : Z₀ →+ AddCircle (1 : ℝ) :=
      { toFun := fun z => (((kfn z : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))
        map_zero' := by
          have h0 : kfn 0 • a₀ = (0 : ℤ) • a₀ := by rw [hkfn 0, zero_zsmul]; rfl
          simpa using hwd (kfn 0) 0 h0
        map_add' := fun z₁ z₂ => by
          have hadd : kfn (z₁ + z₂) • a₀ = (kfn z₁ + kfn z₂) • a₀ := by
            rw [hkfn (z₁ + z₂), add_zsmul, hkfn z₁, hkfn z₂]; rfl
          rw [hwd (kfn (z₁ + z₂)) (kfn z₁ + kfn z₂) hadd]
          push_cast
          rw [add_div, AddCircle.coe_add] }
    obtain ⟨φ, hφ⟩ := Module.Baer.extension_property_addMonoidHom baer_int_addCircle
      Z₀.subtype Subtype.val_injective g
    refine ⟨φ, ?_⟩
    have happ : φ a₀ = g ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ :=
      congrArg (fun f : Z₀ →+ AddCircle (1 : ℝ) => f ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩) hφ
    rw [happ]
    have hg1 : g ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ =
        (((1 : ℤ) : ℝ) / (m : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 : kfn ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ • a₀ = (1 : ℤ) • a₀ := by
        rw [hkfn, one_zsmul]
      exact hwd _ 1 h1
    rw [hg1, Int.cast_one]
    intro h0
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    rw [zsmul_eq_mul, mul_one] at hn
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hmul : (n : ℝ) * (m : ℝ) = 1 := by rw [hn, one_div_mul_cancel hm_ne]
    have hint : n * (m : ℤ) = 1 := by exact_mod_cast hmul
    have hdvd1 : (m : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have hle1 : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
    omega
  · push Not at htor
    have hinj : ∀ (k₁ k₂ : ℤ), k₁ • a₀ = k₂ • a₀ → k₁ = k₂ := by
      intro k₁ k₂ h12
      by_contra hne
      have hsub : (k₁ - k₂) • a₀ = 0 := by rw [sub_zsmul, h12]; abel
      let r : ℕ := (k₁ - k₂).natAbs
      have hr_pos : 0 < r := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      have hr_zero : r • a₀ = 0 := by
        rcases Int.natAbs_eq (k₁ - k₂) with hpos | hneg
        · rw [hpos, natCast_zsmul] at hsub; exact hsub
        · rw [hneg, neg_zsmul, neg_eq_zero, natCast_zsmul] at hsub; exact hsub
      exact htor r hr_pos hr_zero
    have hex_k (z : Z₀) : ∃ k : ℤ, k • a₀ = z.1 :=
      AddSubgroup.mem_zmultiples_iff.mp z.2
    choose kfn hkfn using hex_k
    let g : Z₀ →+ AddCircle (1 : ℝ) :=
      { toFun := fun z => (((kfn z : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
        map_zero' := by
          have h0 : kfn 0 = 0 := hinj _ 0 (by rw [hkfn 0, zero_zsmul]; rfl)
          simp [h0]
        map_add' := fun z₁ z₂ => by
          have hadd : kfn (z₁ + z₂) = kfn z₁ + kfn z₂ :=
            hinj _ _ (by rw [hkfn (z₁ + z₂), add_zsmul, hkfn z₁, hkfn z₂]; rfl)
          rw [hadd]
          push_cast
          rw [add_div, AddCircle.coe_add] }
    obtain ⟨φ, hφ⟩ := Module.Baer.extension_property_addMonoidHom baer_int_addCircle
      Z₀.subtype Subtype.val_injective g
    refine ⟨φ, ?_⟩
    have happ : φ a₀ = g ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ :=
      congrArg (fun f : Z₀ →+ AddCircle (1 : ℝ) => f ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩) hφ
    rw [happ]
    have hk1 : kfn ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ = 1 :=
      hinj _ 1 (by rw [hkfn, one_zsmul])
    dsimp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hk1, Int.cast_one]
    intro h0
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : (2 * n : ℤ) = 1 := by
      have hmul : (2 : ℝ) * (n : ℝ) = 1 := by linarith
      exact_mod_cast hmul
    omega

private lemma sphericalChar_separates {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (p : SphericalToricGroup fan)
    (hall : ∀ χ : SphericalToricChar fan, sphericalAddChar χ p = 1) :
    p ∈ sphericalLattice fan := by
  by_contra hp_not
  let Γ_D : AddSubgroup (DiscToricSpace fan) :=
    (sphericalLattice fan).map (AddMonoidHom.snd (ArchToricSpace fan) (DiscToricSpace fan))
  by_cases hd_mem : p.2 ∈ Γ_D
  · obtain ⟨γ₀, hγ₀_mem, hγ₀_snd⟩ := AddSubgroup.mem_map.mp hd_mem
    change γ₀.2 = p.2 at hγ₀_snd
    let y_V : ArchToricSpace fan := p.1 - γ₀.1
    have hp_eq : p = γ₀ + (y_V, 0) :=
      Prod.ext (by change p.1 = γ₀.1 + (p.1 - γ₀.1); abel)
        (by change p.2 = γ₀.2 + 0; rw [add_zero]; exact hγ₀_snd.symm)
    have hy_not : y_V ∉ archSphericalLattice fan := by
      intro hy_in
      apply hp_not
      rw [hp_eq]
      exact (sphericalLattice fan).add_mem hγ₀_mem hy_in
    obtain ⟨n, bℤ, bℝ, hb_eq⟩ := exists_archSphericalLattice_intBasis h_aniso fan
    have hex_nonint : ∃ k : Fin n, ∀ m : ℤ, (m : ℝ) ≠ bℝ.repr y_V k := by
      by_contra! hall_int
      choose mfn hmfn using hall_int
      apply hy_not
      let γ_y : archSphericalLattice fan := ∑ k : Fin n, mfn k • bℤ k
      have hval : γ_y.1 = y_V := by
        conv_rhs => rw [← bℝ.sum_repr y_V]
        change (∑ k : Fin n, mfn k • bℤ k : archSphericalLattice fan).1 =
          ∑ k : Fin n, bℝ.repr y_V k • bℝ k
        have hcoe : (∑ k : Fin n, mfn k • bℤ k : archSphericalLattice fan).1 =
            ∑ k : Fin n, mfn k • (bℤ k : ArchToricSpace fan) := by simp
        rw [hcoe]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hmfn k, hb_eq k]
        funext v
        apply Subtype.ext
        funext j
        exact zsmul_eq_mul ((bℤ k : ArchToricSpace fan) v |>.1 j) (mfn k)
      rw [← hval]
      exact γ_y.2
    obtain ⟨k₀, hk₀⟩ := hex_nonint
    let ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ := bℝ.coord k₀
    have hℓ_lat : ∀ x ∈ archSphericalLattice fan, (ℓ x : AddCircle (1 : ℝ)) = 0 := by
      intro x hx
      let γ_x : archSphericalLattice fan := ⟨x, hx⟩
      have hx_sum : x = ∑ k : Fin n, ((bℤ.repr γ_x k : ℤ) : ℝ) • bℝ k := by
        have h1 := congrArg (Subtype.val : archSphericalLattice fan → ArchToricSpace fan)
          (bℤ.sum_repr γ_x)
        dsimp only [γ_x] at h1
        rw [← h1]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb_eq k]
        funext v
        apply Subtype.ext
        funext j
        exact zsmul_eq_mul ((bℤ k : ArchToricSpace fan) v |>.1 j) (bℤ.repr γ_x k)
      have hℓx : ℓ x = (bℤ.repr γ_x k₀ : ℝ) := by
        dsimp only [ℓ]
        rw [Module.Basis.coord_apply, hx_sum, map_sum]
        simp [Finsupp.single_apply]
      rw [hℓx, AddCircle.coe_eq_zero_iff]
      exact ⟨bℤ.repr γ_x k₀, by rw [zsmul_eq_mul, mul_one]⟩
    have hex_v (d : Γ_D) : ∃ v : ArchToricSpace fan, (v, d.1) ∈ sphericalLattice fan := by
      obtain ⟨γ, hγ_in, hγ_d⟩ := AddSubgroup.mem_map.mp d.2
      change γ.2 = d.1 at hγ_d
      exact ⟨γ.1, by rw [← hγ_d, Prod.eta]; exact hγ_in⟩
    choose vfn hvfn using hex_v
    have hvfn_wd : ∀ (d : DiscToricSpace fan) (v₁ v₂ : ArchToricSpace fan),
        (v₁, d) ∈ sphericalLattice fan →
        (v₂, d) ∈ sphericalLattice fan →
        (ℓ v₁ : AddCircle (1 : ℝ)) = (ℓ v₂ : AddCircle (1 : ℝ)) := by
      intro d v₁ v₂ h1 h2
      have hsub : (v₁ - v₂, (0 : DiscToricSpace fan)) ∈ sphericalLattice fan := by
        have hd := (sphericalLattice fan).sub_mem h1 h2
        simpa using hd
      have h0 := hℓ_lat (v₁ - v₂) hsub
      rwa [map_sub, AddCircle.coe_sub, sub_eq_zero] at h0
    let α₀ : Γ_D →+ AddCircle (1 : ℝ) :=
      { toFun := fun d => -(ℓ (vfn d) : AddCircle (1 : ℝ))
        map_zero' := by
          have h0 := hvfn_wd 0 (vfn 0) 0 (hvfn 0) (sphericalLattice fan).zero_mem
          simp [h0]
        map_add' := fun d₁ d₂ => by
          have hadd := hvfn_wd (d₁.1 + d₂.1) (vfn (d₁ + d₂)) (vfn d₁ + vfn d₂)
            (hvfn (d₁ + d₂))
            (by simpa using (sphericalLattice fan).add_mem (hvfn d₁) (hvfn d₂))
          rw [hadd, map_add, AddCircle.coe_add, neg_add] }
    obtain ⟨discHom, hdiscHom⟩ := Module.Baer.extension_property_addMonoidHom baer_int_addCircle
      Γ_D.subtype Subtype.val_injective α₀
    let χ : SphericalToricChar fan :=
      { lin := ℓ
        discHom := discHom
        map_lattice := fun γ hγ => by
          have hd_in : γ.2 ∈ Γ_D := AddSubgroup.mem_map.mpr ⟨γ, hγ, rfl⟩
          have happ : discHom γ.2 = α₀ ⟨γ.2, hd_in⟩ :=
            congrArg (fun f : Γ_D →+ AddCircle (1 : ℝ) => f ⟨γ.2, hd_in⟩) hdiscHom
          rw [happ]
          dsimp only [α₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [hvfn_wd γ.2 (vfn ⟨γ.2, hd_in⟩) γ.1 (hvfn ⟨γ.2, hd_in⟩) hγ, add_neg_cancel] }
    have hχp := hall χ
    rw [hp_eq, AddChar.map_add_eq_mul, sphericalAddChar_lattice χ ⟨γ₀, hγ₀_mem⟩, one_mul,
      sphericalAddChar_eq_one_iff] at hχp
    dsimp only [sphericalCircleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, χ] at hχp
    rw [map_zero, add_zero, AddCircle.coe_eq_zero_iff] at hχp
    obtain ⟨m, hm⟩ := hχp
    rw [zsmul_eq_mul, mul_one] at hm
    exact hk₀ m hm
  · let q₀ : DiscToricSpace fan ⧸ Γ_D := QuotientAddGroup.mk p.2
    have hq₀_ne : q₀ ≠ 0 := fun h0 => hd_mem ((QuotientAddGroup.eq_zero_iff p.2).mp h0)
    obtain ⟨φ, hφ⟩ := exists_addCircleHom_ne_zero hq₀_ne
    let χ : SphericalToricChar fan :=
      { lin := 0
        discHom := φ.comp (QuotientAddGroup.mk' Γ_D)
        map_lattice := fun γ hγ => by
          simp only [LinearMap.zero_apply, AddCircle.coe_zero, zero_add, AddMonoidHom.comp_apply,
            QuotientAddGroup.mk'_apply]
          have h0 : (QuotientAddGroup.mk (s := Γ_D) γ.2) = 0 :=
            (QuotientAddGroup.eq_zero_iff γ.2).mpr (AddSubgroup.mem_map.mpr ⟨γ, hγ, rfl⟩)
          rw [h0, map_zero] }
    have hχp := (sphericalAddChar_eq_one_iff χ p).mp (hall χ)
    dsimp only [sphericalCircleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, χ] at hχp
    simp only [LinearMap.zero_apply, AddCircle.coe_zero, zero_add, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply] at hχp
    exact hφ hχp

/-- Chosen integer-lattice rank `dim_ℝ V_∞` for `SphericalToricChar` coordinates. -/
def sphericalArchRank {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : ℕ :=
  (exists_archSphericalLattice_intBasis h_aniso fan).choose

/-- Chosen `ℝ`-basis of `ArchToricSpace Σ` lying in `archSphericalLattice Σ`. -/
def sphericalArchBasis {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    Module.Basis (Fin (sphericalArchRank h_aniso fan)) ℝ (ArchToricSpace fan) :=
  (exists_archSphericalLattice_intBasis h_aniso fan).choose_spec.choose_spec.choose

private lemma sphericalArchBasis_mem_lattice {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (k : Fin (sphericalArchRank h_aniso fan)) :
    (sphericalArchBasis h_aniso fan k, (0 : DiscToricSpace fan)) ∈ sphericalLattice fan := by
  have heq : sphericalArchBasis h_aniso fan k =
      (((exists_archSphericalLattice_intBasis h_aniso fan).choose_spec.choose k :
        archSphericalLattice fan) : ArchToricSpace fan) :=
    (exists_archSphericalLattice_intBasis h_aniso fan).choose_spec.choose_spec.choose_spec k
  change sphericalArchBasis h_aniso fan k ∈ archSphericalLattice fan
  rw [heq]
  exact ((exists_archSphericalLattice_intBasis h_aniso fan).choose_spec.choose k).2

lemma exists_int_lin_sphericalArchBasis {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan)
    (k : Fin (sphericalArchRank h_aniso fan)) :
    ∃ n : ℤ, (n : ℝ) = χ.lin (sphericalArchBasis h_aniso fan k) := by
  have hlat := χ.map_lattice _ (sphericalArchBasis_mem_lattice h_aniso fan k)
  rw [map_zero, add_zero, AddCircle.coe_eq_zero_iff] at hlat
  obtain ⟨n, hn⟩ := hlat
  rw [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, hn⟩

/-- Integer-lattice coordinate homomorphism `SphericalToricChar Σ →+ (Fin r_∞ → ℤ)` evaluating
`χ.lin` on `sphericalArchBasis`. -/
def sphericalCharCoord {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    SphericalToricChar fan →+ (Fin (sphericalArchRank h_aniso fan) → ℤ) where
  toFun χ k := (exists_int_lin_sphericalArchBasis h_aniso χ k).choose
  map_zero' := by
    funext k
    change (exists_int_lin_sphericalArchBasis h_aniso
      (0 : SphericalToricChar fan) k).choose = (0 : ℤ)
    have h := (exists_int_lin_sphericalArchBasis h_aniso
      (0 : SphericalToricChar fan) k).choose_spec
    simp only [SphericalToricChar.zero_lin, LinearMap.zero_apply] at h
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero]
    exact h
  map_add' χ₁ χ₂ := by
    funext k
    change (exists_int_lin_sphericalArchBasis h_aniso (χ₁ + χ₂) k).choose =
      (exists_int_lin_sphericalArchBasis h_aniso χ₁ k).choose +
        (exists_int_lin_sphericalArchBasis h_aniso χ₂ k).choose
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [(exists_int_lin_sphericalArchBasis h_aniso (χ₁ + χ₂) k).choose_spec,
      (exists_int_lin_sphericalArchBasis h_aniso χ₁ k).choose_spec,
      (exists_int_lin_sphericalArchBasis h_aniso χ₂ k).choose_spec]
    rfl

lemma sphericalCharCoord_cast {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan)
    (k : Fin (sphericalArchRank h_aniso fan)) :
    ((sphericalCharCoord h_aniso fan χ k : ℤ) : ℝ) =
      χ.lin (sphericalArchBasis h_aniso fan k) :=
  (exists_int_lin_sphericalArchBasis h_aniso χ k).choose_spec

lemma lin_eq_sum_sphericalCharCoord {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan)
    (x : ArchToricSpace fan) :
    χ.lin x = ∑ k : Fin (sphericalArchRank h_aniso fan),
      (sphericalCharCoord h_aniso fan χ k : ℝ) *
        (sphericalArchBasis h_aniso fan).repr x k := by
  conv_lhs => rw [← (sphericalArchBasis h_aniso fan).sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, ← sphericalCharCoord_cast h_aniso χ k, mul_comm]

/-- Finiteness of `ker(sphericalCharCoord)` (characters trivial on `ArchToricSpace Σ`). -/
theorem finite_ker_sphericalCharCoord {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    ((sphericalCharCoord h_aniso fan).ker : Set (SphericalToricChar fan)).Finite := by
  have : CompactSpace (SphericalToricGroup fan ⧸ sphericalLattice fan) :=
    compactSpace_sphericalQuotient h_aniso fan
  let Γ_D : AddSubgroup (DiscToricSpace fan) :=
    (sphericalLattice fan).map (AddMonoidHom.snd (ArchToricSpace fan) (DiscToricSpace fan))
  let Q_D := DiscToricSpace fan ⧸ Γ_D
  have : DiscreteTopology Q_D :=
    discreteTopology_iff_forall_isOpen.mpr fun U =>
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.mp (isOpen_discrete _)
  let desc : SphericalToricGroup fan ⧸ sphericalLattice fan → Q_D :=
    Quotient.lift (fun p : SphericalToricGroup fan => QuotientAddGroup.mk (s := Γ_D) p.2)
      fun a b hab => by
        apply QuotientAddGroup.eq.mpr
        exact AddSubgroup.mem_map.mpr ⟨-a + b, QuotientAddGroup.leftRel_apply.mp hab, rfl⟩
  have hdesc_cont : Continuous desc :=
    (QuotientAddGroup.continuous_mk.comp continuous_snd).quotient_lift _
  have hdesc_surj : Function.Surjective desc := by
    intro q
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk (0, d), rfl⟩
  have : CompactSpace Q_D :=
    ⟨Set.range_eq_univ.mpr hdesc_surj ▸ isCompact_range hdesc_cont⟩
  have : Finite Q_D := finite_of_compact_of_discrete
  cases nonempty_fintype Q_D
  let M_ord : ℕ := Fintype.card Q_D
  have hM_pos : 0 < M_ord := Fintype.card_pos_iff.mpr ⟨0⟩
  let TorM : Set (AddCircle (1 : ℝ)) := {z | M_ord • z = 0}
  have hTorM_fin : TorM.Finite := by
    refine ((Finset.range M_ord).image
      (fun j : ℕ => (((j : ℝ) / (M_ord : ℝ) : ℝ) : AddCircle (1 : ℝ)))).finite_toSet.subset ?_
    intro z hz
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = z := QuotientAddGroup.mk_surjective z
    have hfr : ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
      rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨⌊r⌋, ?_⟩
      rw [zsmul_eq_mul, mul_one, Int.fract]
      ring
    rw [← hfr] at hz ⊢
    change M_ord • ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = 0 at hz
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
    have hk_nonneg : 0 ≤ (k : ℝ) := by
      rw [hk]; exact mul_nonneg (Nat.cast_nonneg M_ord) (Int.fract_nonneg r)
    have hk_lt : (k : ℝ) < (M_ord : ℝ) := by
      rw [hk]
      exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM_pos) (Int.fract_lt_one r)
    have hk_int_nonneg : 0 ≤ k := by exact_mod_cast hk_nonneg
    let j : ℕ := k.toNat
    have hj_cast : (j : ℝ) = (k : ℝ) := by
      have h1 : (j : ℤ) = k := Int.toNat_of_nonneg hk_int_nonneg
      exact_mod_cast h1
    have hj_lt : j < M_ord := by
      have h1 : (j : ℝ) < (M_ord : ℝ) := by rwa [hj_cast]
      exact_mod_cast h1
    have hM_ne : (M_ord : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hfr_eq : Int.fract r = (j : ℝ) / (M_ord : ℝ) := by
      rw [hj_cast, hk, mul_div_cancel_left₀ _ hM_ne]
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨j, hj_lt, by rw [hfr_eq]⟩
  have : Finite TorM := hTorM_fin.to_subtype
  have hker_lin : ∀ χ ∈ (sphericalCharCoord h_aniso fan).ker, χ.lin = 0 := by
    intro χ hχ
    refine LinearMap.ext fun x => ?_
    change χ.lin x = 0
    rw [lin_eq_sum_sphericalCharCoord h_aniso χ x]
    have h0 : sphericalCharCoord h_aniso fan χ = 0 := hχ
    simp [h0]
  let enc (χ : (sphericalCharCoord h_aniso fan).ker) : Q_D → TorM := fun q =>
    ⟨Quotient.liftOn' q χ.1.discHom (fun d₁ d₂ hd => by
      have hmem : -d₁ + d₂ ∈ Γ_D := QuotientAddGroup.leftRel_apply.mp hd
      obtain ⟨γ, hγ_in, hγ_snd⟩ := AddSubgroup.mem_map.mp hmem
      change γ.2 = -d₁ + d₂ at hγ_snd
      have hlat := χ.1.map_lattice γ hγ_in
      rw [hker_lin χ.1 χ.2, LinearMap.zero_apply, AddCircle.coe_zero, zero_add, hγ_snd] at hlat
      rw [map_add, map_neg] at hlat
      exact neg_add_eq_zero.mp hlat),
    by
      obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective q
      change M_ord • χ.1.discHom d = 0
      have hMq : M_ord • (QuotientAddGroup.mk (s := Γ_D) d) = 0 := by
        have : Finite (Multiplicative Q_D) := inferInstanceAs (Finite Q_D)
        cases nonempty_fintype (Multiplicative Q_D)
        have hcard : Fintype.card (Multiplicative Q_D) = M_ord :=
          Fintype.card_congr (Multiplicative.ofAdd (α := Q_D)).symm
        let xQ : Multiplicative Q_D := Multiplicative.ofAdd (QuotientAddGroup.mk (s := Γ_D) d)
        have hpow : xQ ^ M_ord = 1 := by
          rw [← hcard]; exact @pow_card_eq_one (Multiplicative Q_D) _ _ xQ
        exact Multiplicative.ofAdd.injective hpow
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hMq
      obtain ⟨γ, hγ_in, hγ_snd⟩ := AddSubgroup.mem_map.mp hMq
      change γ.2 = M_ord • d at hγ_snd
      have hlat := χ.1.map_lattice γ hγ_in
      rw [hker_lin χ.1 χ.2, LinearMap.zero_apply, AddCircle.coe_zero, zero_add, hγ_snd,
        map_nsmul] at hlat
      exact hlat⟩
  have henc_inj : Function.Injective enc := by
    intro χ₁ χ₂ h
    apply Subtype.ext
    refine SphericalToricChar.ext
      ((hker_lin χ₁.1 χ₁.2).trans (hker_lin χ₂.1 χ₂.2).symm) ?_
    refine AddMonoidHom.ext fun d => ?_
    exact congrArg Subtype.val (congrFun h (QuotientAddGroup.mk (s := Γ_D) d))
  have : Finite (sphericalCharCoord h_aniso fan).ker := Finite.of_injective enc henc_inj
  exact Set.toFinite _

private lemma abstract_lca_poisson_zeta
    {T G Dual : Type*}
    [AddCommGroup T]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup Dual]
    (φ : T →+ G) (Γ : AddSubgroup G) (hΓ : Γ = φ.range)
    [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]
    (hker_fin : (φ.ker : Set T).Finite)
    (μ : Measure G) [μ.IsAddHaarMeasure]
    (s_fd : Set G) (hs_fd : IsAddFundamentalDomain Γ s_fd μ)
    (hvol_pos : 0 < μ.real s_fd) (hvol_ne_top : μ s_fd ≠ ⊤)
    (χAdd : Dual → AddChar G ℂ)
    (hχ_cont : ∀ χ, Continuous (χAdd χ))
    (hχ_zero : ∀ x, χAdd 0 x = 1)
    (hχ_add : ∀ χ₁ χ₂ x, χAdd (χ₁ + χ₂) x = χAdd χ₁ x * χAdd χ₂ x)
    (hχ_norm : ∀ χ x, ‖χAdd χ x‖ = 1)
    (hχ_lat : ∀ χ (γ : Γ), χAdd χ γ.1 = 1)
    (hχ_sep : ∀ x, (∀ χ, χAdd χ x = 1) → x ∈ Γ)
    (hχ_ne : ∀ χ, χ ≠ 0 → ∃ x, χAdd χ x ≠ 1)
    (H_G : G → ℝ) (hH_cont : Continuous H_G) (hH_one : ∀ p, 1 ≤ H_G p)
    (hH_subm : ∀ p q, H_G (p + q) ≤ H_G p * H_G q)
    (ind_G : G → ℝ) (hind_cont : Continuous ind_G) (hind_bd : ∀ p, |ind_G p| ≤ 1)
    (H_T : T → ℝ) (hHT_eq : ∀ t, H_G (φ t) = H_T t)
    (P_T : T → Prop) [DecidablePred P_T]
    (hind_eq : ∀ t, ind_G (φ t) = if P_T t then 1 else 0)
    {s : ℂ} (hs_pos : 0 < s.re)
    (hsum_T_real : Summable (fun t : T => H_T t ^ (-s.re)))
    (hint : Integrable (fun p : G => (ind_G p : ℂ) * (H_G p : ℂ) ^ (-s)) μ)
    (hsum_spec : Summable (fun χ : Dual =>
      ∫ p : G, (ind_G p : ℂ) * (H_G p : ℂ) ^ (-s) * χAdd (-χ) p ∂μ)) :
    Summable (fun t : T => if P_T t then (H_T t : ℂ) ^ (-s) else 0) ∧
    (∑' t : T, if P_T t then (H_T t : ℂ) ^ (-s) else 0) =
      ((Nat.card φ.ker : ℂ) / (μ.real s_fd : ℂ)) *
        ∑' χ : Dual,
          ∫ p : G, (ind_G p : ℂ) * (H_G p : ℂ) ^ (-s) * χAdd (-χ) p ∂μ := by
  let g (p : G) : ℂ := (ind_G p : ℂ) * (H_G p : ℂ) ^ (-s)
  have hg_norm_le : ∀ p : G, ‖g p‖ ≤ H_G p ^ (-s.re) := by
    intro p
    dsimp only [g]
    have hpos : 0 < H_G p := zero_lt_one.trans_le (hH_one p)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    calc
      |ind_G p| * H_G p ^ (-s.re) ≤ 1 * H_G p ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (hind_bd p) (Real.rpow_nonneg hpos.le _)
      _ = _ := one_mul _
  let P_fun (t : T) : ℂ := if P_T t then (H_T t : ℂ) ^ (-s) else 0
  have hP_eq_g (t : T) : P_fun t = g (φ t) := by
    dsimp only [P_fun, g]
    rw [hind_eq t, hHT_eq t]
    split_ifs <;> simp
  have hsum_P : Summable P_fun := by
    refine Summable.of_norm_bounded hsum_T_real fun t => ?_
    rw [hP_eq_g, ← hHT_eq t]
    exact hg_norm_le _
  have hmem_range : ∀ γ : Γ, ∃ t : T, φ t = γ.1 := fun γ => by
    have hm : γ.1 ∈ φ.range := hΓ ▸ γ.2
    exact hm
  choose secP hsecP using hmem_range
  have hsecP_inj : Function.Injective secP := by
    intro γ₁ γ₂ h
    apply Subtype.ext
    rw [← hsecP γ₁, ← hsecP γ₂, h]
  have hsum_lat_real : Summable (fun γ : Γ => H_G γ.1 ^ (-s.re)) := by
    refine (hsum_T_real.comp_injective hsecP_inj).congr fun γ => ?_
    dsimp only [Function.comp_apply]
    rw [← hHT_eq (secP γ), hsecP γ]
  have hg_cont : Continuous g := by
    refine (Complex.continuous_ofReal.comp hind_cont).mul ?_
    refine (Complex.continuous_ofReal.comp hH_cont).cpow continuous_const fun p => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_mem_slitPlane]
    exact zero_lt_one.trans_le (hH_one p)
  let f (x : G) : ℂ := ∑' γ : Γ, g (γ +ᵥ x)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨U, hU_cpt, hU_nhds⟩ := exists_compact_mem_nhds x₀
    have hneg_cpt : IsCompact ((fun x => -x) '' U) := hU_cpt.image continuous_neg
    have hbdd_cpt : IsCompact (H_G '' ((fun x => -x) '' U)) := hneg_cpt.image hH_cont
    obtain ⟨M_U, hMU_ub⟩ := hbdd_cpt.bddAbove
    have h1_le_MU : 1 ≤ M_U :=
      (hH_one (-x₀)).trans (hMU_ub ⟨-x₀, ⟨x₀, mem_of_mem_nhds hU_nhds, rfl⟩, rfl⟩)
    have hMU_pos : 0 < M_U := zero_lt_one.trans_le h1_le_MU
    have hcontOn : ContinuousOn f U := by
      refine continuousOn_tsum
        (u := fun γ : Γ => (M_U ^ s.re) * H_G γ.1 ^ (-s.re))
        (fun γ => (hg_cont.comp (by fun_prop : Continuous fun x : G => γ.1 + x)).continuousOn)
        (hsum_lat_real.mul_left (M_U ^ s.re))
        (fun γ x hxU => ?_)
      change ‖g (γ.1 + x)‖ ≤ (M_U ^ s.re) * H_G γ.1 ^ (-s.re)
      refine (hg_norm_le (γ.1 + x)).trans ?_
      have hsubm : H_G γ.1 ≤ H_G (γ.1 + x) * H_G (-x) := by
        have h1 := hH_subm (γ.1 + x) (-x)
        simpa [add_neg_cancel_right] using h1
      have hneg_le : H_G (-x) ≤ M_U := hMU_ub ⟨-x, ⟨x, hxU, rfl⟩, rfl⟩
      have hγ_le : H_G γ.1 ≤ H_G (γ.1 + x) * M_U :=
        hsubm.trans (mul_le_mul_of_nonneg_left hneg_le (zero_le_one.trans (hH_one (γ.1 + x))))
      have hdiv_le : H_G γ.1 / M_U ≤ H_G (γ.1 + x) := (div_le_iff₀ hMU_pos).mpr hγ_le
      have hdiv_pos : 0 < H_G γ.1 / M_U :=
        div_pos (zero_lt_one.trans_le (hH_one γ.1)) hMU_pos
      have hg1_pos : 0 < H_G γ.1 := zero_lt_one.trans_le (hH_one γ.1)
      have hg2_pos : 0 < H_G (γ.1 + x) := zero_lt_one.trans_le (hH_one (γ.1 + x))
      have hrpow_pos : (H_G γ.1 / M_U) ^ s.re ≤ H_G (γ.1 + x) ^ s.re :=
        Real.rpow_le_rpow hdiv_pos.le hdiv_le hs_pos.le
      have hrpow : H_G (γ.1 + x) ^ (-s.re) ≤ (H_G γ.1 / M_U) ^ (-s.re) := by
        rw [Real.rpow_neg hg2_pos.le, Real.rpow_neg hdiv_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hdiv_pos _) hrpow_pos
      calc
        H_G (γ.1 + x) ^ (-s.re) ≤ (H_G γ.1 / M_U) ^ (-s.re) := hrpow
        _ = M_U ^ s.re * H_G γ.1 ^ (-s.re) := by
          rw [Real.div_rpow hg1_pos.le hMU_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hMU_pos.le, neg_neg, mul_comm]
    exact hcontOn.continuousAt hU_nhds
  have hf_per : ∀ (γ : Γ) (x : G), f (γ +ᵥ x) = f x := by
    intro γ x
    dsimp only [f]
    let eqv : Γ ≃ Γ := Equiv.addRight (-γ)
    rw [← eqv.tsum_eq]
    refine tsum_congr fun γ' => ?_
    change g ((γ' + -γ).1 + (γ.1 + x)) = g (γ'.1 + x)
    have hadd : (γ' + -γ).1 + (γ.1 + x) = γ'.1 + x := by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    rw [hadd]
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have hcoeff : ∀ χ : Dual,
      (∫ x in s_fd, f x * χAdd (-χ) x ∂μ) =
        ∫ p : G, g p * χAdd (-χ) p ∂μ := by
    intro χ
    have hint_χ : Integrable (fun p => g p * χAdd (-χ) p) μ := by
      refine ⟨hint.1.mul (hχ_cont (-χ)).aestronglyMeasurable, ?_⟩
      have hnorm_eq : (fun p => ‖g p * χAdd (-χ) p‖ₑ) = fun p => ‖g p‖ₑ := by
        funext p
        rw [← enorm_norm, norm_mul, hχ_norm, mul_one, enorm_norm]
      rw [HasFiniteIntegral, hnorm_eq]
      exact hint.2
    have hunf := Thesis.unfold_periodize_add hs_fd (Equiv.refl Γ) hint_χ
    rw [← hunf.2.1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [f, Equiv.refl_apply]
    rw [← tsum_mul_right]
    refine tsum_congr fun γ => ?_
    change g (γ.1 + x) * χAdd (-χ) x = g (γ.1 + x) * χAdd (-χ) (γ.1 + x)
    rw [AddChar.map_add_eq_mul, hχ_lat (-χ) γ, one_mul]
  have hqs := Thesis.quotient_series hs_fd hvol_ne_top
    χAdd hχ_cont hχ_zero hχ_add hχ_norm hχ_lat hχ_sep hχ_ne
    f hf_cont hf_per _ hsum_spec hcoeff
  have hf0 : f 0 = ∑' γ : Γ, g γ.1 := by
    dsimp only [f]
    refine tsum_congr fun γ => ?_
    change g (γ.1 + 0) = g γ.1
    rw [add_zero]
  let kerT := φ.ker
  have : Finite kerT := hker_fin.to_subtype
  cases nonempty_fintype kerT
  let fibEquiv : kerT × Γ ≃ T :=
    { toFun := fun ⟨k, γ⟩ => k.1 + secP γ
      invFun := fun t =>
        let γ : Γ := ⟨φ t, hΓ.symm ▸ ⟨t, rfl⟩⟩
        ⟨⟨t - secP γ, by
          rw [AddMonoidHom.mem_ker, map_sub, hsecP γ]
          exact sub_self _⟩, γ⟩
      left_inv := fun ⟨k, γ⟩ => by
        have hγ_eq : (⟨φ (k.1 + secP γ), hΓ.symm ▸ ⟨k.1 + secP γ, rfl⟩⟩ : Γ) = γ := by
          apply Subtype.ext
          change φ (k.1 + secP γ) = γ.1
          rw [map_add, show φ k.1 = 0 from k.2, zero_add, hsecP γ]
        refine Prod.ext ?_ hγ_eq
        apply Subtype.ext
        change (k.1 + secP γ) - secP _ = k.1
        rw [hγ_eq, add_sub_cancel_right]
      right_inv := fun t => by
        dsimp only
        exact sub_add_cancel _ _ }
  have hsum_fib : (∑' t : T, P_fun t) =
      (Nat.card kerT : ℂ) * ∑' γ : Γ, g γ.1 := by
    rw [← fibEquiv.tsum_eq]
    have hcomp_eq : (fun x : kerT × Γ => P_fun (fibEquiv x)) = fun x => g x.2.1 := by
      funext ⟨k, γ⟩
      dsimp only [fibEquiv, Equiv.coe_fn_mk]
      rw [hP_eq_g, map_add, show φ k.1 = 0 from k.2, zero_add, hsecP γ]
    rw [hcomp_eq]
    have hsum_prod : Summable (fun x : kerT × Γ => g x.2.1) :=
      (hsum_P.comp_injective fibEquiv.injective).congr fun x => congrFun hcomp_eq x
    rw [hsum_prod.tsum_prod, tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  refine ⟨hsum_P, ?_⟩
  have hvol_ne : ((μ.real s_fd : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hvol_pos.ne'
  rw [hsum_fib, ← hf0]
  calc
    (Nat.card kerT : ℂ) * f 0 =
        ((Nat.card kerT : ℂ) / (μ.real s_fd : ℂ)) * ((μ.real s_fd : ℂ) * f 0) := by
      field_simp [hvol_ne]
    _ = _ := by rw [← hqs]

/-- **Adelic Toric Poisson Summation Formula (`anisotropic_toric_poisson_zeta`)**:
in the half-plane `northcottSummableExp Σ m ≤ Re(s)`, the quasi-Campana height zeta series on
`T(K)` converges absolutely and equals `(#ker(torusToSpherical Σ) / vol(sphericalFundDomain))`
times the sum over `SphericalToricChar Σ` of the global Fourier transforms on
`SphericalToricGroup Σ`. -/
theorem anisotropic_toric_poisson_zeta {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i)
    (hm_gal : ∀ (σ : Gal(E/K)) (i : R), m (fan.rayAct σ i) = m i)
    (h_nef : IsLogAnticanonicalNef fan m)
    {M_mult : Set (R → ℕ)} (hM_mult : QuasiCampanaMultiplicitySet fan m M_mult)
    (S : Set (Place K))
    {s : ℂ} (hs_re : (northcottSummableExp fan m : ℝ) ≤ s.re)
    (hint : Integrable
      (fun p : SphericalToricGroup fan =>
        (sphericalMIndicator fan M_mult S p : ℂ) * (sphericalHeight fan m p : ℂ) ^ (-s))
      (sphericalHaar fan))
    (hsum_spec : Summable (fun χ : SphericalToricChar fan =>
      ∫ p : SphericalToricGroup fan,
        (sphericalMIndicator fan M_mult S p : ℂ) *
          (sphericalHeight fan m p : ℂ) ^ (-s) * sphericalAddChar (-χ) p ∂(sphericalHaar fan))) :
    Summable (fun t : TorusPoint K E M ρ =>
      if IsToricMPoint fan M_mult S t then (logAnticanonicalHeight fan m t : ℂ) ^ (-s) else 0) ∧
    (∑' t : TorusPoint K E M ρ,
      if IsToricMPoint fan M_mult S t then (logAnticanonicalHeight fan m t : ℂ) ^ (-s) else 0) =
      ((Nat.card (torusToSpherical fan).ker : ℂ) /
        ((sphericalHaar fan).real (sphericalFundDomain h_aniso fan) : ℂ)) *
        ∑' χ : SphericalToricChar fan,
          ∫ p : SphericalToricGroup fan,
            (sphericalMIndicator fan M_mult S p : ℂ) *
              (sphericalHeight fan m p : ℂ) ^ (-s) *
              sphericalAddChar (-χ) p ∂(sphericalHaar fan) := by
  have : CompactSpace (SphericalToricGroup fan ⧸ sphericalLattice fan) :=
    compactSpace_sphericalQuotient h_aniso fan
  have hs_pos : 0 < s.re := by
    have hN_pos : (0 : ℝ) < (northcottSummableExp fan m : ℝ) := by
      unfold northcottSummableExp
      exact_mod_cast Nat.succ_pos _
    linarith
  have hsum_P_real : Summable (fun t : TorusPoint K E M ρ =>
      logAnticanonicalHeight fan m t ^ (-s.re)) := by
    refine .of_nonneg_of_le
      (fun t => Real.rpow_nonneg (logAnticanonicalHeight_pos fan hm_pos t).le _)
      (fun t => ?_) (summable_logAnticanonicalHeight_inv_pow fan hm_pos)
    rw [← Real.rpow_natCast, ← Real.rpow_neg (logAnticanonicalHeight_pos fan hm_pos t).le]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_logAnticanonicalHeight fan hm_pos t)
      (by linarith)
  exact abstract_lca_poisson_zeta
    (torusToSpherical fan) (sphericalLattice fan) rfl
    (finite_ker_torusToSpherical fan)
    (sphericalHaar fan) (sphericalFundDomain h_aniso fan)
    (isAddFundamentalDomain_sphericalFundDomain h_aniso fan)
    (sphericalFundDomain_vol_pos h_aniso fan)
    (sphericalFundDomain_measure_ne_top h_aniso fan)
    sphericalAddChar continuous_sphericalAddChar sphericalAddChar_zero sphericalAddChar_add
    norm_sphericalAddChar sphericalAddChar_lattice (sphericalChar_separates h_aniso fan)
    (fun _ hχ => sphericalAddChar_ne_one_of_ne_zero hχ)
    (sphericalHeight fan m) (continuous_sphericalHeight fan m)
    (one_le_sphericalHeight fan hm_pos) (sphericalHeight_add_le fan h_nef)
    (sphericalMIndicator fan M_mult S) (continuous_sphericalMIndicator fan M_mult S)
    (fun p => by unfold sphericalMIndicator; split_ifs <;> norm_num)
    (logAnticanonicalHeight fan m) (sphericalHeight_torusToSpherical fan hm_gal)
    (IsToricMPoint fan M_mult S) (sphericalMIndicator_torusToSpherical fan hM_mult S)
    hs_pos hsum_P_real hint hsum_spec

end CharactersAndPoisson

end TruthMines.AnisotropicToricMPoints
