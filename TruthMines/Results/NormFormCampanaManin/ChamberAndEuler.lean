module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.Results.NormFormCampanaManin.ToricPoisson
public import TruthMines.Results.NormFormCampanaManin.OrbitGrossencharTransfer
public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Convexity

/-!
# Weyl-Chamber Archimedean Transforms, Mackey Euler Regularization, and Leading-Term Positivity

This module evaluates the archimedean and non-archimedean Fourier transforms on the toric quotient
`ToricGroup ω S hS = ArchToricSpace K E × DiscToricSpace ω S hS`:

1. **Closed-Form Archimedean Weyl-Chamber Integral & Weighted Lattice Decay**:
   Partitioning each fiber hyperplane `ArchToricFiber K E v ≅ ℝ^{n_v - 1}` (`v : InfinitePlace K`)
   into its `n_v` open Weyl chambers and exploiting the measure-preserving zero-sum transposition
   involutions `σ_r` (`(det σ_r)^2 = 1`), we prove the exact rational formula
   `∫_{V_{T, v}} H_{∞, v}(y)^{-s} χ_{∞, v}(y) dy = c_{∞, v} · s / ∏_{w ∣ v} (s + i κ_w)`
   for all `Re(s) > 0`, and establish uniform `(1 + |Im(s)|)^{1/4}` vertical-strip summability
   weighted by `(2 + |m · Im(s)| + ‖ψ_χ‖_∞)^Θ` via iterated 1D power-tail convolution and unit-cube
   comparison on `ToricChar`.
2. **Mackey Orbit-Transfer Finite-Place Euler Factorization & Regularization**:
   Factoring the discrete Haar transform over `FinPlace K`, bounding bad places by convergent
   geometric series on `Re(s) ≥ 1 / (2 m)`, and applying `mackey_fixed_orbit_sum` and
   `ideleTransfer_single_degreeOnePlace` at all good unramified places yields the meromorphic
   continuation of `(m s - 1)^{b(G, m)} Z(s)` across `Re(s) ≥ (1 - η) / m` with strict positivity
   at `s = 1 / m`.
-/

open Filter Finset Function MeasureTheory NumberField Set
open scoped Classical Topology Pointwise ENNReal
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.NormFormCampanaManin

section ArchimedeanWeylChamber

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E]

/-- Fiber Lebesgue Haar measure on `ArchToricFiber K E v = (RemInfFiber K E v → ℝ)`. -/
def archFiberHaar (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : InfinitePlace K) : Measure (ArchToricFiber K E v) :=
  Measure.pi fun _ : RemInfFiber K E v => (volume : Measure ℝ)

omit [IsGalois K E] in
instance isAddLeftInvariant_archFiberHaar (v : InfinitePlace K) :
    (archFiberHaar K E v).IsAddLeftInvariant := by
  unfold archFiberHaar; infer_instance

omit [IsGalois K E] in
instance isAddHaarMeasure_archFiberHaar (v : InfinitePlace K) :
    (archFiberHaar K E v).IsAddHaarMeasure := by
  let B : Set (ArchToricFiber K E v) :=
    Set.univ.pi fun _ : RemInfFiber K E v => Set.Icc (-1 : ℝ) 1
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hB_nhds : B ∈ 𝓝 (0 : ArchToricFiber K E v) := by
    rw [nhds_pi]
    exact Filter.pi_mem_pi Set.finite_univ fun _ _ => Icc_mem_nhds (by norm_num) (by norm_num)
  have hB_int : (interior B).Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr hB_nhds⟩
  have hB_vol : archFiberHaar K E v B = ∏ _u : RemInfFiber K E v, (2 : ℝ≥0∞) := by
    unfold archFiberHaar B
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun _ _ => ?_
    rw [Real.volume_Icc]; norm_num
  have h0 : archFiberHaar K E v B ≠ 0 := by
    rw [hB_vol]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num
  have htop : archFiberHaar K E v B ≠ ⊤ := by
    rw [hB_vol]; exact ENNReal.prod_ne_top fun _ _ => by norm_num
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ B hB_cpt hB_int h0 htop

/-- Exact complex exponential integral `∫_{t > 0} exp(-z t) dt = z⁻¹` for `0 < Re(z)`. -/
lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) volume ∧
      (∫ t : ℝ in Set.Ioi 0, Complex.exp (-z * (t : ℂ))) = z⁻¹ := by
  have hz_ne : z ≠ 0 := fun h => by simp [h] at hz
  have hreal_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(z.re)⁻¹ * Real.exp (-z.re * x)) (Real.exp (-z.re * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -z.re * x) (-z.re) t := by
      simpa using (hasDerivAt_id t).const_mul (-z.re)
    have h2 := h1.exp.const_mul (-(z.re)⁻¹)
    convert h2 using 1
    field_simp [hz.ne']
  have hreal_tend : Tendsto (fun x : ℝ => -(z.re)⁻¹ * Real.exp (-z.re * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -z.re * x) atTop atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hz)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(z.re)⁻¹)
  have hreal_int : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg
      (hreal_deriv 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).continuousAt.continuousWithinAt
      (fun t ht => hreal_deriv t (Set.mem_Ici_of_Ioi ht))
      (fun t _ => (Real.exp_pos _).le) hreal_tend
  have hcplx_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) volume := by
    refine ⟨(Continuous.aestronglyMeasurable (by fun_prop)), ?_⟩
    refine hreal_int.2.mono' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
  refine ⟨hcplx_int, ?_⟩
  let F (t : ℝ) : ℂ := -z⁻¹ * Complex.exp (-z * (t : ℂ))
  have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
      simpa using h1.const_mul (-z)
    have h3 := (h2.cexp).const_mul (-z⁻¹)
    convert h3 using 1
    field_simp [hz_ne]
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun x : ℝ => -z.re * x) atTop atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hz)
    have h2 : Tendsto (fun t : ℝ => ‖-z⁻¹‖ * Real.exp (-z.re * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ‖-z⁻¹‖
    refine h2.congr fun t => ?_
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hcplx_int hF_tend
  rw [heval]
  dsimp only [F]
  simp

omit [IsGalois K E] in
lemma card_remInfFiber_add_one (v : InfinitePlace K) :
    Fintype.card (RemInfFiber K E v) + 1 = Fintype.card (InfFiber K E v) := by
  rw [← Fintype.card_option, Fintype.card_congr (Equiv.optionSubtypeNe (archBasepoint K E v))]

/-- Basepoint Weyl-chamber coordinate isomorphism `T_{w₀} : V_{T, v} ≃ₗ[ℝ] V_{T, v}` sending
`y` to `u ↦ extendZeroSum y w₀ - y u`. -/
def baseChamberEquiv (v : InfinitePlace K) :
    ArchToricFiber K E v ≃ₗ[ℝ] ArchToricFiber K E v where
  toFun y u := extendZeroSum y (archBasepoint K E v) - y u
  map_add' x y := by
    ext u
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' c x := by
    ext u
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul]
    ring
  invFun z u := -z u + (1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u' : RemInfFiber K E v, z u'
  left_inv y := by
    ext u
    dsimp only
    rw [extendZeroSum_basepoint]
    have hsum : (∑ u' : RemInfFiber K E v, ((-∑ v' : RemInfFiber K E v, y v') - y u')) =
        -(Fintype.card (InfFiber K E v) : ℝ) * ∑ v' : RemInfFiber K E v, y v' := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (RemInfFiber K E v) : ℝ) + 1 =
          (Fintype.card (InfFiber K E v) : ℝ) := by
        exact_mod_cast card_remInfFiber_add_one v
      have hrem : (Fintype.card (RemInfFiber K E v) : ℝ) =
          (Fintype.card (InfFiber K E v) : ℝ) - 1 := by linarith
      rw [hrem]; ring
    rw [hsum]
    set N : ℝ := (Fintype.card (InfFiber K E v) : ℝ)
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcancel : (1 / N) * (-N * ∑ v' : RemInfFiber K E v, y v') =
        -∑ v' : RemInfFiber K E v, y v' := by
      field_simp [hN]
    rw [hcancel]
    ring
  right_inv z := by
    ext u
    dsimp only
    rw [extendZeroSum_basepoint]
    have hsum : (∑ u' : RemInfFiber K E v,
        (-z u' + (1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ v' : RemInfFiber K E v, z v')) =
        -(1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ v' : RemInfFiber K E v, z v' := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hcard : (Fintype.card (RemInfFiber K E v) : ℝ) + 1 =
          (Fintype.card (InfFiber K E v) : ℝ) := by
        exact_mod_cast card_remInfFiber_add_one v
      set N : ℝ := (Fintype.card (InfFiber K E v) : ℝ)
      have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hrem : (Fintype.card (RemInfFiber K E v) : ℝ) = N - 1 := by linarith
      rw [hrem]
      field_simp [hN]
      ring
    rw [hsum]
    ring

/-- Positive Jacobian factor `|det(T_{w₀})⁻¹| > 0` on `ArchToricFiber K E v`. -/
def archChamberJacobian (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : InfinitePlace K) : ℝ :=
  |(LinearMap.det (baseChamberEquiv (K := K) (E := E) v :
    ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v))⁻¹|

omit [IsGalois K E] in
lemma archChamberJacobian_pos (v : InfinitePlace K) :
    0 < archChamberJacobian K E v := by
  unfold archChamberJacobian
  have hdet : LinearMap.det (baseChamberEquiv (K := K) (E := E) v :
      ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v) ≠ 0 :=
    (LinearEquiv.isUnit_det' (baseChamberEquiv (K := K) (E := E) v)).ne_zero
  exact abs_pos.mpr (inv_ne_zero hdet)

/-- Zero-sum transposition involution `σ_r : V_{T, v} ≃ₗ[ℝ] V_{T, v}` swapping `r` and `w₀`. -/
def chamberSwapEquiv (v : InfinitePlace K) (r : InfFiber K E v) :
    ArchToricFiber K E v ≃ₗ[ℝ] ArchToricFiber K E v := by
  let f : ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v :=
    { toFun := fun y u => extendZeroSum y (Equiv.swap r (archBasepoint K E v) u.1)
      map_add' := fun x y => by ext u; simp [map_add]
      map_smul' := fun c x => by ext u; simp [map_smul] }
  have hext : ∀ (y : ArchToricFiber K E v) (w : InfFiber K E v),
      extendZeroSum (f y) w = extendZeroSum y (Equiv.swap r (archBasepoint K E v) w) := by
    intro y w
    let w₀ := archBasepoint K E v
    by_cases hw : w = w₀
    · subst hw
      have hsum_f := sum_extendZeroSum (f y)
      have hsum_y : ∑ w' : InfFiber K E v,
          extendZeroSum y (Equiv.swap r w₀ w') = 0 := by
        rw [Equiv.sum_comp (Equiv.swap r w₀)]
        exact sum_extendZeroSum y
      have hdiff : ∑ w' : InfFiber K E v,
          (extendZeroSum (f y) w' - extendZeroSum y (Equiv.swap r w₀ w')) =
          extendZeroSum (f y) w₀ - extendZeroSum y (Equiv.swap r w₀ w₀) := by
        refine Finset.sum_eq_single w₀ (fun w' _ hw' => ?_) (fun h => (h (mem_univ w₀)).elim)
        rw [extendZeroSum_ne (f y) hw']
        exact sub_self _
      rw [Finset.sum_sub_distrib, hsum_f, hsum_y, sub_zero] at hdiff
      exact sub_eq_zero.mp hdiff.symm
    · exact extendZeroSum_ne (f y) hw
  exact
    { f with
      invFun := f
      left_inv := fun y => by
        ext u
        change extendZeroSum (f y) (Equiv.swap r (archBasepoint K E v) u.1) = y u
        rw [hext, Equiv.swap_apply_self, extendZeroSum_ne y u.2]
      right_inv := fun y => by
        ext u
        change extendZeroSum (f y) (Equiv.swap r (archBasepoint K E v) u.1) = y u
        rw [hext, Equiv.swap_apply_self, extendZeroSum_ne y u.2] }

omit [IsGalois K E] in
lemma extendZeroSum_chamberSwapEquiv (v : InfinitePlace K) (r : InfFiber K E v)
    (y : ArchToricFiber K E v) (w : InfFiber K E v) :
    extendZeroSum (chamberSwapEquiv v r y) w =
      extendZeroSum y (Equiv.swap r (archBasepoint K E v) w) := by
  let w₀ := archBasepoint K E v
  by_cases hw : w = w₀
  · subst hw
    have hsum_f := sum_extendZeroSum (chamberSwapEquiv v r y)
    have hsum_y : ∑ w' : InfFiber K E v,
        extendZeroSum y (Equiv.swap r w₀ w') = 0 := by
      rw [Equiv.sum_comp (Equiv.swap r w₀)]
      exact sum_extendZeroSum y
    have hdiff : ∑ w' : InfFiber K E v,
        (extendZeroSum (chamberSwapEquiv v r y) w' - extendZeroSum y (Equiv.swap r w₀ w')) =
        extendZeroSum (chamberSwapEquiv v r y) w₀ - extendZeroSum y (Equiv.swap r w₀ w₀) := by
      refine Finset.sum_eq_single w₀ (fun w' _ hw' => ?_) (fun h => (h (mem_univ w₀)).elim)
      rw [extendZeroSum_ne (chamberSwapEquiv v r y) hw']
      exact sub_self _
    rw [Finset.sum_sub_distrib, hsum_f, hsum_y, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  · exact extendZeroSum_ne (chamberSwapEquiv v r y) hw

omit [IsGalois K E] in
lemma abs_det_chamberSwapEquiv (v : InfinitePlace K) (r : InfFiber K E v) :
    |LinearMap.det (chamberSwapEquiv (K := K) (E := E) v r :
      ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v)| = 1 := by
  let f : ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v := chamberSwapEquiv v r
  have hsq : f.comp f = LinearMap.id :=
    LinearMap.ext fun y => (chamberSwapEquiv v r).left_inv y
  have hdet_sq : LinearMap.det f * LinearMap.det f = 1 := by
    rw [← LinearMap.det_comp, hsq, LinearMap.det_id]
  have habs_sq : |LinearMap.det f| ^ 2 = 1 := by
    rw [sq, ← abs_mul, hdet_sq, abs_one]
  nlinarith [abs_nonneg (LinearMap.det f)]

/-- Open Weyl chamber `C_r = {y | ∀ w ≠ r, extendZeroSum y w < extendZeroSum y r}`. -/
def weylChamber (v : InfinitePlace K) (r : InfFiber K E v) : Set (ArchToricFiber K E v) :=
  {y | ∀ w : InfFiber K E v, w ≠ r → extendZeroSum y w < extendZeroSum y r}

omit [IsGalois K E] in
lemma isOpen_weylChamber (v : InfinitePlace K) (r : InfFiber K E v) :
    IsOpen (weylChamber (K := K) (E := E) v r) := by
  classical
  have heq : weylChamber (K := K) (E := E) v r =
      ⋂ w ∈ (univ.erase r : Finset (InfFiber K E v)),
        {y : ArchToricFiber K E v | extendZeroSum y w < extendZeroSum y r} := by
    ext y
    simp [weylChamber, Finset.mem_erase]
  rw [heq]
  refine isOpen_biInter_finset fun w _ => isOpen_lt ?_ ?_
  · exact (continuous_apply w).comp continuous_extendZeroSum
  · exact (continuous_apply r).comp continuous_extendZeroSum

omit [IsGalois K E] in
lemma disjoint_weylChamber (v : InfinitePlace K) {r₁ r₂ : InfFiber K E v} (hne : r₁ ≠ r₂) :
    Disjoint (weylChamber (K := K) (E := E) v r₁) (weylChamber (K := K) (E := E) v r₂) := by
  refine Set.disjoint_left.mpr fun y h1 h2 => ?_
  exact lt_asymm (h1 r₂ hne.symm) (h2 r₁ hne)

omit [IsGalois K E] in
lemma ae_iUnion_weylChamber (v : InfinitePlace K) :
    (⋃ r : InfFiber K E v, weylChamber (K := K) (E := E) v r) =ᵐ[archFiberHaar K E v]
      (Set.univ : Set (ArchToricFiber K E v)) := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨by simp, ?_⟩
  let P := {p : InfFiber K E v × InfFiber K E v // p.1 ≠ p.2}
  let H (p : P) : Submodule ℝ (ArchToricFiber K E v) :=
    LinearMap.ker ((LinearMap.proj p.1.1).comp extendZeroSum -
      (LinearMap.proj p.1.2).comp extendZeroSum)
  have hsub : (Set.univ \ ⋃ r : InfFiber K E v, weylChamber (K := K) (E := E) v r) ⊆
      ⋃ p : P, (H p : Set (ArchToricFiber K E v)) := by
    intro y hy
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, not_exists, true_and] at hy
    obtain ⟨r₀, _, hr₀_max⟩ :=
      univ.exists_mem_eq_sup' univ_nonempty (fun w : InfFiber K E v => extendZeroSum y w)
    have hnot : ¬ (∀ w : InfFiber K E v, w ≠ r₀ → extendZeroSum y w < extendZeroSum y r₀) :=
      hy r₀
    push Not at hnot
    obtain ⟨w₁, hw₁_ne, hw₁_ge⟩ := hnot
    have hw₁_le : extendZeroSum y w₁ ≤ extendZeroSum y r₀ := by
      rw [← hr₀_max]
      exact le_sup' (fun w : InfFiber K E v => extendZeroSum y w) (mem_univ w₁)
    refine Set.mem_iUnion.mpr ⟨⟨(w₁, r₀), hw₁_ne⟩, ?_⟩
    change extendZeroSum y w₁ - extendZeroSum y r₀ = 0
    linarith
  have hnull_each (p : P) : archFiberHaar K E v (H p : Set (ArchToricFiber K E v)) = 0 := by
    refine Measure.addHaar_submodule (archFiberHaar K E v) (H p) fun htop => ?_
    let w₀ := archBasepoint K E v
    by_cases hp1 : p.1.1 = w₀
    · have hp2 : p.1.2 ≠ w₀ := fun h => p.2 (hp1.trans h.symm)
      let y : ArchToricFiber K E v := Pi.single ⟨p.1.2, hp2⟩ 1
      have hyH : y ∈ H p := by rw [htop]; trivial
      change extendZeroSum y p.1.1 - extendZeroSum y p.1.2 = 0 at hyH
      rw [hp1, extendZeroSum_basepoint, extendZeroSum_ne y hp2] at hyH
      have hsum1 : ∑ u : RemInfFiber K E v, y u = 1 := by
        dsimp only [y]
        rw [Finset.sum_eq_single ⟨p.1.2, hp2⟩
          (fun b _ hb => Pi.single_eq_of_ne hb _)
          (fun h => (h (mem_univ _)).elim), Pi.single_eq_same]
      rw [hsum1] at hyH
      dsimp only [y] at hyH
      rw [Pi.single_eq_same] at hyH
      linarith
    · let y : ArchToricFiber K E v := Pi.single ⟨p.1.1, hp1⟩ 1
      have hyH : y ∈ H p := by rw [htop]; trivial
      change extendZeroSum y p.1.1 - extendZeroSum y p.1.2 = 0 at hyH
      rw [extendZeroSum_ne y hp1] at hyH
      have hy1 : y ⟨p.1.1, hp1⟩ = 1 := by
        dsimp only [y]
        exact Pi.single_eq_same _ _
      rw [hy1] at hyH
      by_cases hp2 : p.1.2 = w₀
      · rw [hp2, extendZeroSum_basepoint] at hyH
        have hsum1 : ∑ u : RemInfFiber K E v, y u = 1 := by
          dsimp only [y]
          rw [Finset.sum_eq_single ⟨p.1.1, hp1⟩
            (fun b _ hb => Pi.single_eq_of_ne hb _)
            (fun h => (h (mem_univ _)).elim), Pi.single_eq_same]
        rw [hsum1] at hyH
        linarith
      · rw [extendZeroSum_ne y hp2] at hyH
        have hne_sub : (⟨p.1.2, hp2⟩ : RemInfFiber K E v) ≠ ⟨p.1.1, hp1⟩ :=
          fun h => p.2 (congrArg Subtype.val h).symm
        have hy2 : y ⟨p.1.2, hp2⟩ = 0 := by
          dsimp only [y]
          exact Pi.single_eq_of_ne hne_sub 1
        rw [hy2] at hyH
        linarith
  exact measure_mono_null hsub (measure_iUnion_null hnull_each)

/-- Closed-form Weyl-chamber evaluation on `ArchToricFiber K E v`: for `0 < Re(s)` and any
fiber-zero-sum real frequency `κ : InfFiber K E v → ℝ` (`∑ w, κ w = 0`),
`∫_{V_{T, v}} H_{∞, v}(y)^{-s} exp(i ∑_w d_v κ_w y_w) dy` equals
`(J_v · n_v / d_v^{n_v - 1}) · s / ∏_{w ∣ v} (s + i κ_w)`. -/
theorem archFiber_weylChamber_integral (v : InfinitePlace K)
    {s : ℂ} (hs : 0 < s.re)
    (κ : InfFiber K E v → ℝ) (hκ_sum : ∑ w : InfFiber K E v, κ w = 0) :
    let d_v : ℝ := ((Place.inf (archBasepoint K E v).1).deg : ℝ)
    let n_v : ℕ := Fintype.card (InfFiber K E v)
    let f (y : ArchToricFiber K E v) : ℂ :=
      (archToricHeightFiber v y : ℂ) ^ (-s) *
        Complex.exp (Complex.I *
          (∑ w : InfFiber K E v, ((Place.inf w.1).deg : ℝ) * κ w * extendZeroSum y w : ℝ))
    Integrable f (archFiberHaar K E v) ∧
      (∫ y : ArchToricFiber K E v, f y ∂(archFiberHaar K E v)) =
        ((archChamberJacobian K E v * (n_v : ℝ) / (d_v ^ (n_v - 1)) : ℝ) : ℂ) * s /
          ∏ w : InfFiber K E v, (s + Complex.I * (κ w : ℂ)) := by
  intro d_v n_v f
  have hd_pos : 0 < d_v := Nat.cast_pos.mpr (Place.inf (archBasepoint K E v).1).deg_pos
  have hn_pos : 0 < n_v := Fintype.card_pos
  have hc_eq : (Module.finrank K E : ℝ) * ((Place.inf v).deg : ℝ) = (n_v : ℝ) * d_v := by
    dsimp only [n_v, d_v]
    exact_mod_cast (card_infFiber_mul_deg (K := K) (E := E) v).symm
  let w₀ := archBasepoint K E v
  let posOrth : Set (ArchToricFiber K E v) :=
    Set.univ.pi fun _ : RemInfFiber K E v => Set.Ioi (0 : ℝ)
  have hposOrth_meas : MeasurableSet posOrth :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  -- Key algebraic identity on chamber C_r via chamberSwapEquiv and baseChamberEquiv:
  have hchamber_map (r : InfFiber K E v) :
      weylChamber (K := K) (E := E) v r =
        (chamberSwapEquiv v r) '' ((baseChamberEquiv (K := K) (E := E) v).symm '' posOrth) := by
    ext y
    simp only [weylChamber, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      let y' := (chamberSwapEquiv v r).symm y
      let z := baseChamberEquiv (K := K) (E := E) v y'
      refine ⟨y', ⟨z, fun u _ => ?_, LinearEquiv.symm_apply_apply _ _⟩,
        LinearEquiv.apply_symm_apply _ _⟩
      change 0 < extendZeroSum y' w₀ - y' u
      rw [← extendZeroSum_ne y' u.2]
      have hswap_y : chamberSwapEquiv v r y' = y := LinearEquiv.apply_symm_apply _ _
      have h1 := extendZeroSum_chamberSwapEquiv v r y' r
      have h2 := extendZeroSum_chamberSwapEquiv v r y' (Equiv.swap r w₀ u.1)
      rw [hswap_y, Equiv.swap_apply_left] at h1
      rw [hswap_y, Equiv.swap_apply_self] at h2
      rw [← h1, ← h2]
      have hne_r : Equiv.swap r w₀ u.1 ≠ r := by
        intro heq
        have := (Equiv.swap r w₀).injective (heq.trans (Equiv.swap_apply_right r w₀).symm)
        exact u.2 this
      exact sub_pos.mpr (hy _ hne_r)
    · rintro ⟨y', ⟨z, hz, rfl⟩, rfl⟩ w hwr
      rw [extendZeroSum_chamberSwapEquiv, extendZeroSum_chamberSwapEquiv, Equiv.swap_apply_left]
      have hw_ne : Equiv.swap r w₀ w ≠ w₀ := by
        intro heq
        have := (Equiv.swap r w₀).injective (heq.trans (Equiv.swap_apply_left r w₀).symm)
        exact hwr this
      let u : RemInfFiber K E v := ⟨Equiv.swap r w₀ w, hw_ne⟩
      have hzu : 0 < z u := hz u (Set.mem_univ _)
      have heval : extendZeroSum ((baseChamberEquiv v).symm z) w₀ -
          extendZeroSum ((baseChamberEquiv v).symm z) u.1 = z u := by
        rw [extendZeroSum_ne _ u.2]
        exact congrFun (LinearEquiv.apply_symm_apply (baseChamberEquiv v) z) u
      exact sub_pos.mp (heval.symm ▸ hzu)
  -- Pointwise integrand factorization on posOrth for chamber r:
  have hpointwise (r : InfFiber K E v) (z : ArchToricFiber K E v) (hz : z ∈ posOrth) :
      f (chamberSwapEquiv v r ((baseChamberEquiv v).symm z)) =
        ∏ u : RemInfFiber K E v,
          Complex.exp (-(d_v * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ))) * (z u : ℂ)) := by
    let y' := (baseChamberEquiv v).symm z
    let y := chamberSwapEquiv v r y'
    have hy_mem : y ∈ weylChamber (K := K) (E := E) v r := by
      rw [hchamber_map r]
      exact ⟨y', ⟨z, hz, rfl⟩, rfl⟩
    have hsup_eq : univ.sup' univ_nonempty (fun w : InfFiber K E v => extendZeroSum y w) =
        extendZeroSum y r := by
      apply le_antisymm
      · refine sup'_le univ_nonempty _ fun w _ => ?_
        by_cases hwr : w = r
        · subst hwr; exact le_rfl
        · exact (hy_mem w hwr).le
      · exact le_sup' (fun w : InfFiber K E v => extendZeroSum y w) (mem_univ r)
    have hH : (archToricHeightFiber v y : ℂ) ^ (-s) =
        Complex.exp (-s * (((n_v : ℝ) * d_v * extendZeroSum y r : ℝ) : ℂ)) := by
      have hpos := zero_lt_one.trans_le (one_le_archToricHeightFiber v y)
      have hne : (archToricHeightFiber v y : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hpos.le]
      unfold archToricHeightFiber
      rw [Real.log_exp, hsup_eq, hc_eq]
      congr 1; push_cast; ring
    dsimp only [f]
    change (archToricHeightFiber v y : ℂ) ^ (-s) * _ = _
    rw [hH, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    -- Relate extendZeroSum y w to z:
    have hdiff_z (u : RemInfFiber K E v) :
        extendZeroSum y r - extendZeroSum y (Equiv.swap r w₀ u.1) = z u := by
      dsimp only [y]
      rw [extendZeroSum_chamberSwapEquiv, extendZeroSum_chamberSwapEquiv,
        Equiv.swap_apply_left, Equiv.swap_apply_self, extendZeroSum_ne y' u.2]
      exact congrFun (LinearEquiv.apply_symm_apply (baseChamberEquiv v) z) u
    have hyr : (n_v : ℝ) * extendZeroSum y r = ∑ u : RemInfFiber K E v, z u := by
      have hsum_diff : (∑ w : InfFiber K E v, (extendZeroSum y r - extendZeroSum y w)) =
          (n_v : ℝ) * extendZeroSum y r := by
        rw [Finset.sum_sub_distrib, sum_extendZeroSum, sub_zero, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      have hswap_sum1 : (∑ w : InfFiber K E v,
          (extendZeroSum y r - extendZeroSum y (Equiv.swap r w₀ w))) =
          ∑ w : InfFiber K E v, (extendZeroSum y r - extendZeroSum y w) :=
        Fintype.sum_equiv (Equiv.swap r w₀) _ _ fun _ => rfl
      rw [← hsum_diff, ← hswap_sum1]
      rw [← sum_extendZeroBase z]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw0 : w = w₀
      · subst hw0
        rw [Equiv.swap_apply_right, sub_self, extendZeroBase_basepoint]
      · rw [extendZeroBase_ne z hw0, hdiff_z ⟨w, hw0⟩]
    have hκ_phase : (∑ w : InfFiber K E v, ((Place.inf w.1).deg : ℝ) * κ w * extendZeroSum y w) =
        -d_v * ∑ u : RemInfFiber K E v, κ (Equiv.swap r w₀ u.1) * z u := by
      have hdeg_c : (∑ w : InfFiber K E v, ((Place.inf w.1).deg : ℝ) * κ w * extendZeroSum y w) =
          d_v * ∑ w : InfFiber K E v, κ w * extendZeroSum y w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [deg_eq_of_infFiber w w₀]
        dsimp only [d_v, w₀]; ring
      rw [hdeg_c]
      have hshift : (∑ w : InfFiber K E v, κ w * extendZeroSum y w) =
          -∑ w : InfFiber K E v, κ w * (extendZeroSum y r - extendZeroSum y w) := by
        have h1 : (∑ w : InfFiber K E v, κ w * (extendZeroSum y r - extendZeroSum y w)) =
            (∑ w : InfFiber K E v, κ w) * extendZeroSum y r -
              ∑ w : InfFiber K E v, κ w * extendZeroSum y w := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [h1, hκ_sum, zero_mul, zero_sub, neg_neg]
      have hswap_sum2 : (∑ w : InfFiber K E v,
          κ (Equiv.swap r w₀ w) * (extendZeroSum y r - extendZeroSum y (Equiv.swap r w₀ w))) =
          ∑ w : InfFiber K E v, κ w * (extendZeroSum y r - extendZeroSum y w) :=
        Fintype.sum_equiv (Equiv.swap r w₀) _ _ fun _ => rfl
      rw [hshift, ← hswap_sum2]
      have hrem_sum : (∑ w : InfFiber K E v,
          κ (Equiv.swap r w₀ w) * (extendZeroSum y r - extendZeroSum y (Equiv.swap r w₀ w))) =
          ∑ u : RemInfFiber K E v, κ (Equiv.swap r w₀ u.1) * z u := by
        rw [← sum_extendZeroBase (fun u => κ (Equiv.swap r w₀ u.1) * z u)]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw0 : w = w₀
        · subst hw0
          rw [Equiv.swap_apply_right, sub_self, mul_zero, extendZeroBase_basepoint]
        · rw [extendZeroBase_ne _ hw0, hdiff_z ⟨w, hw0⟩]
      rw [hrem_sum]; ring
    have hd_mul : (n_v : ℝ) * d_v * extendZeroSum y r = d_v * ∑ u : RemInfFiber K E v, z u := by
      calc
        (n_v : ℝ) * d_v * extendZeroSum y r = d_v * ((n_v : ℝ) * extendZeroSum y r) := by ring
        _ = d_v * ∑ u : RemInfFiber K E v, z u := by rw [hyr]
    rw [hd_mul, hκ_phase]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  -- Evaluate the integral on each Weyl chamber C_r:
  have hchamber_int (r : InfFiber K E v) :
      IntegrableOn f (weylChamber (K := K) (E := E) v r) (archFiberHaar K E v) ∧
      (∫ y in weylChamber (K := K) (E := E) v r, f y ∂(archFiberHaar K E v)) =
        (archChamberJacobian K E v : ℂ) *
          ∏ u : RemInfFiber K E v,
            ((d_v : ℂ) * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ)))⁻¹ := by
    let g_u (u : RemInfFiber K E v) (t : ℝ) : ℂ :=
      if 0 < t then Complex.exp (-((d_v : ℂ) * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ))) * (t : ℂ))
      else 0
    have hre_pos (u : RemInfFiber K E v) :
        0 < ((d_v : ℂ) * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ))).re := by
      have hre : ((d_v : ℂ) * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ))).re = d_v * s.re := by
        simp [Complex.mul_re]
      rw [hre]
      exact mul_pos hd_pos hs
    have hgu_int (u : RemInfFiber K E v) : Integrable (g_u u) volume ∧
        (∫ t : ℝ, g_u u t) = ((d_v : ℂ) * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ)))⁻¹ := by
      have hioi := integral_Ioi_cexp_neg_mul (hre_pos u)
      have heq_ind : g_u u = (Set.Ioi (0 : ℝ)).indicator
          (fun t : ℝ => Complex.exp (-((d_v : ℂ) * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ))) * (t : ℂ))) := by
        funext t
        simp only [g_u, Set.indicator_apply, Set.mem_Ioi]
      rw [heq_ind, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi]
      exact hioi
    let G_prod (z : ArchToricFiber K E v) : ℂ := ∏ u : RemInfFiber K E v, g_u u (z u)
    have hG_int : Integrable G_prod (archFiberHaar K E v) :=
      Integrable.fintype_prod_dep (f := g_u) (μ := fun _ => volume) fun u => (hgu_int u).1
    have hG_val : (∫ z, G_prod z ∂(archFiberHaar K E v)) =
        ∏ u : RemInfFiber K E v,
          ((d_v : ℂ) * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ)))⁻¹ := by
      unfold archFiberHaar G_prod
      rw [integral_fintype_prod_eq_prod]
      exact Finset.prod_congr rfl fun u _ => (hgu_int u).2
    -- Note G_prod is supported on posOrth and agrees with f ∘ σ_r ∘ T_{w₀}⁻¹ on posOrth!
    have hG_ind : G_prod = posOrth.indicator
        (fun z => f (chamberSwapEquiv v r ((baseChamberEquiv v).symm z))) := by
      funext z
      by_cases hz : z ∈ posOrth
      · rw [Set.indicator_of_mem hz, hpointwise r z hz]
        dsimp only [G_prod, g_u]
        refine Finset.prod_congr rfl fun u _ => ?_
        have hzu : 0 < z u := hz u (Set.mem_univ _)
        simp only [hzu, ↓reduceIte]
      · rw [Set.indicator_of_notMem hz]
        have hnot : ∃ u₀ : RemInfFiber K E v, z u₀ ≤ 0 := by
          by_contra hall
          push Not at hall
          exact hz fun u _ => hall u
        obtain ⟨u₀, hu₀⟩ := hnot
        refine Finset.prod_eq_zero (mem_univ u₀) ?_
        have hnot_lt : ¬ 0 < z u₀ := not_lt.mpr hu₀
        simp only [g_u, hnot_lt, ↓reduceIte]
    -- Push forward through (baseChamberEquiv v).symm (Jacobian = archChamberJacobian) and chamberSwapEquiv v r (MeasurePreserving)!
    let L_lin : ArchToricFiber K E v ≃ₗ[ℝ] ArchToricFiber K E v :=
      (baseChamberEquiv (K := K) (E := E) v).symm.trans (chamberSwapEquiv v r)
    let L_symm_homeo : ArchToricFiber K E v ≃ₜ ArchToricFiber K E v :=
      { toFun := L_lin.symm
        invFun := L_lin
        left_inv := L_lin.right_inv
        right_inv := L_lin.left_inv
        continuous_toFun :=
          (L_lin.symm : ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v).continuous_of_finiteDimensional
        continuous_invFun :=
          (L_lin : ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v).continuous_of_finiteDimensional }
    have hdet_inv : |(LinearMap.det (L_lin.symm : ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v))⁻¹| =
        archChamberJacobian K E v := by
      have hsymm_eq : (L_lin.symm : ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v) =
          (baseChamberEquiv (K := K) (E := E) v : ArchToricFiber K E v →ₗ[ℝ] _).comp
            (chamberSwapEquiv v r : ArchToricFiber K E v →ₗ[ℝ] _) :=
        LinearMap.ext fun _ => rfl
      rw [hsymm_eq, LinearMap.det_comp, mul_inv, abs_mul,
        abs_inv (LinearMap.det (chamberSwapEquiv v r : ArchToricFiber K E v →ₗ[ℝ] _)),
        abs_det_chamberSwapEquiv, inv_one, mul_one]
      rfl
    have hdet_ne : LinearMap.det (L_lin.symm : ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v) ≠ 0 :=
      (LinearEquiv.isUnit_det' L_lin.symm).ne_zero
    have hmap_haar : Measure.map L_symm_homeo (archFiberHaar K E v) =
        ENNReal.ofReal (archChamberJacobian K E v) • (archFiberHaar K E v) := by
      change Measure.map (L_lin.symm : ArchToricFiber K E v →ₗ[ℝ] ArchToricFiber K E v)
        (archFiberHaar K E v) = _
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (archFiberHaar K E v) hdet_ne, hdet_inv]
    have hcomp_ind : G_prod ∘ L_symm_homeo =
        (weylChamber (K := K) (E := E) v r).indicator f := by
      funext y
      dsimp only [Function.comp_apply]
      have hmem_iff : L_symm_homeo y ∈ posOrth ↔ y ∈ weylChamber (K := K) (E := E) v r := by
        change L_lin.symm y ∈ posOrth ↔ y ∈ weylChamber (K := K) (E := E) v r
        rw [hchamber_map r]
        constructor
        · intro hz
          exact ⟨(baseChamberEquiv v).symm (L_lin.symm y), ⟨L_lin.symm y, hz, rfl⟩,
            L_lin.apply_symm_apply y⟩
        · rintro ⟨y', ⟨z, hz, rfl⟩, rfl⟩
          have heq : L_lin z = chamberSwapEquiv v r ((baseChamberEquiv v).symm z) := rfl
          rw [← heq, L_lin.symm_apply_apply]
          exact hz
      by_cases hy : y ∈ weylChamber (K := K) (E := E) v r
      · rw [Set.indicator_of_mem hy, hG_ind, Set.indicator_of_mem (hmem_iff.mpr hy)]
        change f (L_lin (L_lin.symm y)) = f y
        rw [L_lin.apply_symm_apply]
      · rw [Set.indicator_of_notMem hy, hG_ind,
          Set.indicator_of_notMem (fun hz => hy (hmem_iff.mp hz))]
    have hemb_L : MeasurableEmbedding L_symm_homeo := L_symm_homeo.measurableEmbedding
    have hint_ind : Integrable ((weylChamber (K := K) (E := E) v r).indicator f)
        (archFiberHaar K E v) := by
      rw [← hcomp_ind, ← hemb_L.integrable_map_iff, hmap_haar]
      exact hG_int.smul_measure ENNReal.ofReal_ne_top
    have hmeas_ch : MeasurableSet (weylChamber (K := K) (E := E) v r) :=
      (isOpen_weylChamber v r).measurableSet
    refine ⟨(integrable_indicator_iff hmeas_ch).mp hint_ind, ?_⟩
    rw [← integral_indicator hmeas_ch, ← hcomp_ind]
    change (∫ y, G_prod (L_symm_homeo y) ∂(archFiberHaar K E v)) = _
    rw [← hemb_L.integral_map G_prod, hmap_haar, integral_smul_measure,
      ENNReal.toReal_ofReal (archChamberJacobian_pos v).le, hG_val, Complex.real_smul]
  have hint_union : IntegrableOn f (⋃ r : InfFiber K E v, weylChamber (K := K) (E := E) v r)
      (archFiberHaar K E v) :=
    integrableOn_finite_iUnion.mpr fun r => (hchamber_int r).1
  have hint_univ : IntegrableOn f Set.univ (archFiberHaar K E v) :=
    (integrableOn_congr_set_ae (ae_iUnion_weylChamber v)).mp hint_union
  refine ⟨integrableOn_univ.mp hint_univ, ?_⟩
  rw [← setIntegral_univ, ← setIntegral_congr_set (ae_iUnion_weylChamber v),
    integral_iUnion_fintype (fun r => (isOpen_weylChamber v r).measurableSet)
      (fun r₁ r₂ hne => disjoint_weylChamber v hne) (fun r => (hchamber_int r).1)]
  simp_rw [(hchamber_int _).2]
  -- Simplify each chamber product using Equiv.optionSubtypeNe w₀ and sum over r:
  let P_all : ℂ := ∏ w : InfFiber K E v, (s + Complex.I * (κ w : ℂ))
  have hfactor_ne (w : InfFiber K E v) : s + Complex.I * (κ w : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re] at hre
    linarith
  have hPall_ne : P_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => hfactor_ne w
  have hd_ne : (d_v : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hcard_rem : Fintype.card (RemInfFiber K E v) = n_v - 1 :=
    Nat.eq_sub_of_add_eq (card_remInfFiber_add_one v)
  have hprod_rem (r : InfFiber K E v) :
      (∏ u : RemInfFiber K E v,
        ((d_v : ℂ) * (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ)))⁻¹) =
        ((d_v : ℂ) ^ (n_v - 1))⁻¹ * (s + Complex.I * (κ r : ℂ)) / P_all := by
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, hcard_rem, mul_inv]
    have hopt : (s + Complex.I * (κ r : ℂ)) *
        (∏ u : RemInfFiber K E v, (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ))) = P_all := by
      let g (w : InfFiber K E v) : ℂ := s + Complex.I * (κ (Equiv.swap r w₀ w) : ℂ)
      have hg_all : ∏ w : InfFiber K E v, g w = P_all :=
        Fintype.prod_equiv (Equiv.swap r w₀) _ _ fun _ => rfl
      rw [← hg_all, ← Fintype.prod_equiv (Equiv.optionSubtypeNe w₀) _ g (fun _ => rfl),
        Fintype.prod_option]
      dsimp only [g]
      rw [Equiv.optionSubtypeNe_none, Equiv.swap_apply_right]
      congr 1
    have hrem_ne : (∏ u : RemInfFiber K E v,
        (s + Complex.I * (κ (Equiv.swap r w₀ u.1) : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => hfactor_ne _
    rw [← hopt]
    field_simp [hfactor_ne r, hrem_ne]
  simp_rw [hprod_rem]
  rw [← Finset.mul_sum]
  have hsum_r : (∑ r : InfFiber K E v,
      ((d_v : ℂ) ^ (n_v - 1))⁻¹ * (s + Complex.I * (κ r : ℂ)) / P_all) =
      ((d_v : ℂ) ^ (n_v - 1))⁻¹ * ((n_v : ℂ) * s) / P_all := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hκ_c : (∑ r : InfFiber K E v, (κ r : ℂ)) = 0 := by exact_mod_cast hκ_sum
    rw [hκ_c, mul_zero, add_zero]
  rw [hsum_r]
  dsimp only [P_all] at hPall_ne ⊢
  push_cast
  field_simp [hd_ne, hPall_ne]

/-- Closed-form rational formula for the global archimedean Fourier transform on
`ArchToricSpace K E`. -/
def archTransformFormula {ι : Type*} [Fintype ι]
    {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (s : ℂ) (χ : ToricChar ω S hS hS_fin) : ℂ :=
  ∏ v : InfinitePlace K,
    ((archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
        (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
          (Fintype.card (InfFiber K E v) - 1)) : ℝ) : ℂ) * s /
      ∏ w : InfFiber K E v, (s + Complex.I * (toricArchFreq χ w.1 : ℂ))

/-- Exact evaluation of the global archimedean Fourier integral on `ArchToricSpace K E` for
`0 < Re(s)`. -/
theorem archHaar_fourier_transform {ι : Type*} [Fintype ι]
    {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    {s : ℂ} (hs : 0 < s.re) (χ : ToricChar ω S hS hS_fin) :
    let F_arch (x : ArchToricSpace K E) : ℂ :=
      ((∏ v : InfinitePlace K, archToricHeightFiber v (x v) : ℝ) : ℂ) ^ (-s) *
        toricAddChar χ (x, 0)
    Integrable F_arch (archHaar K E) ∧
      (∫ x : ArchToricSpace K E, F_arch x ∂(archHaar K E)) = archTransformFormula s χ := by
  intro F_arch
  let f_v (v : InfinitePlace K) (y : ArchToricFiber K E v) : ℂ :=
    (archToricHeightFiber v y : ℂ) ^ (-s) *
      Complex.exp (Complex.I *
        (∑ w : InfFiber K E v, ((Place.inf w.1).deg : ℝ) * toricArchFreq χ w.1 *
          extendZeroSum y w : ℝ))
  have hfib (v : InfinitePlace K) :=
    archFiber_weylChamber_integral v hs (fun w => toricArchFreq χ w.1)
      (sum_toricArchFreq_fiber χ v)
  have hF_eq : F_arch = fun x : ArchToricSpace K E => ∏ v : InfinitePlace K, f_v v (x v) := by
    funext x
    dsimp only [F_arch, f_v]
    rw [Finset.prod_mul_distrib, toricAddChar_arch_eq_prod]
    congr 1
    have hprod_cpow : ∀ (T : Finset (InfinitePlace K)),
        ((∏ v ∈ T, archToricHeightFiber v (x v) : ℝ) : ℂ) ^ (-s) =
          ∏ v ∈ T, (archToricHeightFiber v (x v) : ℂ) ^ (-s) := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert v₀ T₀ hv₀ ih =>
        rw [Finset.prod_insert hv₀, Finset.prod_insert hv₀]
        have h1 : 0 ≤ archToricHeightFiber v₀ (x v₀) :=
          zero_le_one.trans (one_le_archToricHeightFiber v₀ (x v₀))
        have h2 : 0 ≤ ∏ v ∈ T₀, archToricHeightFiber v (x v) :=
          Finset.prod_nonneg fun v _ => zero_le_one.trans (one_le_archToricHeightFiber v (x v))
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1 h2, ih]
    exact hprod_cpow univ
  rw [hF_eq]
  have haar_eq : archHaar K E = Measure.pi (fun v : InfinitePlace K => archFiberHaar K E v) := rfl
  rw [haar_eq]
  refine ⟨Integrable.fintype_prod_dep (f := f_v)
    (μ := fun v => archFiberHaar K E v) (fun v => (hfib v).1), ?_⟩
  rw [integral_fintype_prod_eq_prod]
  unfold archTransformFormula
  exact Finset.prod_congr rfl fun v _ => (hfib v).2

private lemma differentiableAt_finset_prod_complex {α : Type*} (T : Finset α)
    (g : α → ℂ → ℂ) (s : ℂ) (hg : ∀ a ∈ T, DifferentiableAt ℂ (g a) s) :
    DifferentiableAt ℂ (fun z => ∏ a ∈ T, g a z) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T₀ ha ih =>
    have hfn : (fun z => ∏ b ∈ insert a T₀, g b z) =
        fun z => g a z * ∏ b ∈ T₀, g b z := by
      funext z; exact Finset.prod_insert ha
    rw [hfn]
    exact (hg a (Finset.mem_insert_self a T₀)).mul
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

lemma differentiableOn_archTransformFormula {ι : Type*} [Fintype ι]
    {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) :
    DifferentiableOn ℂ (fun s => archTransformFormula s χ) {s : ℂ | 0 < s.re} := by
  intro s hs
  rw [Set.mem_ofPred_eq] at hs
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold archTransformFormula
  refine differentiableAt_finset_prod_complex (univ : Finset (InfinitePlace K)) _ s fun v _ => ?_
  refine DifferentiableAt.div
    ((differentiableAt_const _).mul differentiableAt_id)
    (differentiableAt_finset_prod_complex (univ : Finset (InfFiber K E v)) _ s
      fun w _ => differentiableAt_id.add (differentiableAt_const _)) ?_
  refine Finset.prod_ne_zero_iff.mpr fun w _ h0 => ?_
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re] at hre
  linarith

lemma archTransformFormula_eq_zero_char_of_lin_eq_zero {ι : Type*} [Fintype ι]
    {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    {χ : ToricChar ω S hS hS_fin} (hlin : χ.lin = 0) (s : ℂ) :
    archTransformFormula s χ = archTransformFormula s (0 : ToricChar ω S hS hS_fin) := by
  have hfreq : ∀ w : InfinitePlace E,
      toricArchFreq χ w = toricArchFreq (0 : ToricChar ω S hS hS_fin) w := by
    intro w
    unfold toricArchFreq
    simp [hlin]
  unfold archTransformFormula
  simp_rw [hfreq]

lemma archTransformFormula_real_zero_pos {ι : Type*} [Fintype ι]
    {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    {σ : ℝ} (hσ : 0 < σ) :
    (archTransformFormula (σ : ℂ) (0 : ToricChar ω S hS hS_fin)).im = 0 ∧
      0 < (archTransformFormula (σ : ℂ) (0 : ToricChar ω S hS hS_fin)).re := by
  have hfreq0 : ∀ w : InfinitePlace E,
      toricArchFreq (0 : ToricChar ω S hS hS_fin) w = 0 := by
    intro w
    unfold toricArchFreq
    simp [ToricChar.zero_lin, extendZeroBase]
  let val_real : ℝ := ∏ v : InfinitePlace K,
    (archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
        (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
          (Fintype.card (InfFiber K E v) - 1))) *
      σ / (σ ^ Fintype.card (InfFiber K E v))
  have heq_real : archTransformFormula (σ : ℂ) (0 : ToricChar ω S hS hS_fin) = (val_real : ℂ) := by
    unfold archTransformFormula
    dsimp only [val_real]
    push_cast
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    simp_rw [hfreq0, Complex.ofReal_zero, mul_zero, add_zero]
    rw [Finset.prod_const, Finset.card_univ]
  have hval_pos : 0 < val_real := by
    refine Finset.prod_pos fun v _ => ?_
    have hJ := archChamberJacobian_pos (K := K) (E := E) v
    have hn : (0 : ℝ) < (Fintype.card (InfFiber K E v) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hd : (0 : ℝ) < ((Place.inf (archBasepoint K E v).1).deg : ℝ) :=
      Nat.cast_pos.mpr (Place.inf (archBasepoint K E v).1).deg_pos
    positivity
  rw [heq_real, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hval_pos⟩

/-! ### Iterated 1D power-tail convolution and discrete weighted character lattice bound -/

/-- Bounded-interval power-tail integral `∫_{|x| ≤ R} (1 + |x|)^{-p} dx ≤ (2 / (1 - p)) R^{1 - p}`
for `0 < p < 1` and `0 < R`. -/
lemma integral_Icc_one_add_abs_rpow_le {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) :
    IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-p)) (Set.Icc (-R) R) volume ∧
      (∫ x : ℝ in Set.Icc (-R) R, (1 + |x|) ^ (-p)) ≤ (2 / (1 - p)) * R ^ (1 - p) := by
  have hint : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-p)) (Set.Icc (-R) R) volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    intro x _
    have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
    exact ((continuousAt_const.add continuous_abs.continuousAt).rpow_const
      (Or.inl hpos.ne')).continuousWithinAt
  refine ⟨hint, ?_⟩
  have hhalf_pos : IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Ioc 0 R) volume ∧
      (∫ x : ℝ in Set.Ioc 0 R, x ^ (-p)) = R ^ (1 - p) / (1 - p) := by
    have hiv : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hval := integral_rpow (a := (0 : ℝ)) (b := R) (r := -p) (Or.inl (by linarith))
    rw [intervalIntegral.integral_of_le hR.le] at hval
    have h1mp : -p + 1 = 1 - p := by ring
    rw [h1mp, Real.zero_rpow (by linarith : 1 - p ≠ 0), sub_zero] at hval
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hiv, hval⟩
  have hpos_le : (∫ x : ℝ in Set.Ioc 0 R, (1 + |x|) ^ (-p)) ≤ R ^ (1 - p) / (1 - p) := by
    rw [← hhalf_pos.2]
    have hsub_ioc : Set.Ioc 0 R ⊆ Set.Icc (-R) R :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) le_rfl)
    refine setIntegral_mono_on (hint.mono_set hsub_ioc) hhalf_pos.1
      measurableSet_Ioc fun x hx => ?_
    rw [abs_of_pos hx.1, Real.rpow_neg (by linarith [hx.1]), Real.rpow_neg hx.1.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx.1 p)
      (Real.rpow_le_rpow hx.1.le (by linarith [hx.1]) hp0.le)
  have hneg_eq : (∫ x : ℝ in Set.Ico (-R) 0, (1 + |x|) ^ (-p)) =
      ∫ x : ℝ in Set.Ioc 0 R, (1 + |x|) ^ (-p) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ico (-R) 0 = Set.Ioc 0 R := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    simp only [abs_neg]
  have hae_split : (Set.Ico (-R) 0 ∪ Set.Ioc 0 R : Set ℝ) =ᵐ[volume] Set.Icc (-R) R := by
    rw [MeasureTheory.ae_eq_set]
    have hsub : Set.Ico (-R) 0 ∪ Set.Ioc 0 R ⊆ Set.Icc (-R) R := by
      rintro x (hx | hx) <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiff1 : (Set.Ico (-R) 0 ∪ Set.Ioc 0 R) \ Set.Icc (-R) R = ∅ :=
      Set.sdiff_eq_empty.mpr hsub
    have hdiff : Set.Icc (-R) R \ (Set.Ico (-R) 0 ∪ Set.Ioc 0 R) ⊆ ({0} : Set ℝ) := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, not_or,
        not_and] at hx
      rw [Set.mem_singleton_iff]
      by_contra hne
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact (hx.2.1 hx.1.1) hlt
      · exact hne rfl
      · exact not_lt.mpr hx.1.2 (not_le.mp (hx.2.2 hgt))
    exact ⟨by rw [hdiff1, measure_empty], measure_mono_null hdiff (Real.volume_singleton)⟩
  have hdisj : Disjoint (Set.Ico (-R) 0) (Set.Ioc 0 R) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => lt_irrefl (0 : ℝ) (hx2.1.trans hx1.2)
  rw [← setIntegral_congr_set hae_split,
    setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
      (hint.mono_set fun x hx => ⟨by linarith [hx.1], hx.2⟩),
    hneg_eq]
  calc
    (∫ x : ℝ in Set.Ioc 0 R, (1 + |x|) ^ (-p)) + ∫ x : ℝ in Set.Ioc 0 R, (1 + |x|) ^ (-p)
      ≤ R ^ (1 - p) / (1 - p) + R ^ (1 - p) / (1 - p) := add_le_add hpos_le hpos_le
    _ = (2 / (1 - p)) * R ^ (1 - p) := by ring

/-- Outer power-tail integral `∫_{|x| > R} (1 + |x|)^{-r} dx ≤ (2 / (r - 1)) R^{1 - r}` for
`1 < r` and `0 < R`. -/
lemma integral_compl_Icc_one_add_abs_rpow_le {r R : ℝ} (hr : 1 < r) (hR : 0 < R) :
    IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-r)) ((Set.Icc (-R) R)ᶜ) volume ∧
      (∫ x : ℝ in (Set.Icc (-R) R)ᶜ, (1 + |x|) ^ (-r)) ≤ (2 / (r - 1)) * R ^ (1 - r) := by
  have hr_lt : -r < -1 := by linarith
  have hioi_dom : IntegrableOn (fun x : ℝ => x ^ (-r)) (Set.Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt hr_lt hR
  have hioi_val : (∫ x : ℝ in Set.Ioi R, x ^ (-r)) = R ^ (1 - r) / (r - 1) := by
    rw [integral_Ioi_rpow_of_lt hr_lt hR]
    have h1 : -r + 1 = -(r - 1) := by ring
    have h2 : 1 - r = -(r - 1) := by ring
    rw [h1, h2]
    have hne : r - 1 ≠ 0 := by linarith
    field_simp [hne]
  have hpos_int : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-r)) (Set.Ioi R) volume := by
    have hcont_r : Continuous fun x : ℝ => (1 + |x|) ^ (-r) :=
      ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add continuous_abs).rpow_const fun x =>
        Or.inl (by change (1 : ℝ) + |x| ≠ 0; linarith [abs_nonneg x])
    refine hioi_dom.mono' hcont_r.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hR.trans hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg x]) _),
      abs_of_pos hx_pos, Real.rpow_neg (by linarith), Real.rpow_neg hx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos r)
      (Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith))
  have hpos_le : (∫ x : ℝ in Set.Ioi R, (1 + |x|) ^ (-r)) ≤ R ^ (1 - r) / (r - 1) := by
    rw [← hioi_val]
    refine setIntegral_mono_on hpos_int hioi_dom measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := hR.trans hx
    rw [abs_of_pos hx_pos, Real.rpow_neg (by linarith), Real.rpow_neg hx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos r)
      (Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith))
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi R = Set.Iio (-R) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
  have hneg_int : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-r)) (Set.Iio (-R)) volume := by
    rw [← hpre]
    have hcomp : (fun x : ℝ => (1 + |x|) ^ (-r)) =
        (fun x : ℝ => (1 + |x|) ^ (-r)) ∘ (fun x : ℝ => -x) := by
      funext x; simp [abs_neg]
    rw [hcomp]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos_int
  have hneg_eq : (∫ x : ℝ in Set.Iio (-R), (1 + |x|) ^ (-r)) =
      ∫ x : ℝ in Set.Ioi R, (1 + |x|) ^ (-r) := by
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ => (1 + |x|) ^ (-r)) (Set.Ioi R)
    simpa [abs_neg] using h1
  have hcompl_eq : (Set.Icc (-R) R)ᶜ = Set.Iio (-R) ∪ Set.Ioi R := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or,
      not_le]
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2]
  rw [hcompl_eq]
  refine ⟨hneg_int.union hpos_int, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hneg_int hpos_int, hneg_eq]
  calc
    (∫ x : ℝ in Set.Ioi R, (1 + |x|) ^ (-r)) + ∫ x : ℝ in Set.Ioi R, (1 + |x|) ^ (-r)
      ≤ R ^ (1 - r) / (r - 1) + R ^ (1 - r) / (r - 1) := add_le_add hpos_le hpos_le
    _ = (2 / (r - 1)) * R ^ (1 - r) := by ring

/-- 1D power-tail convolution inequality: for `p, q ∈ (0, 1)` with `1 < p + q`, there exists a
constant `C > 0` such that `∫_{ℝ} (1 + |x|)^{-p} (1 + |y - x|)^{-q} dx ≤ C (1 + |y|)^{1 - (p + q)}`
for all `y ∈ ℝ`. -/
lemma integral_rpow_one_add_abs_conv {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hpq : 1 < p + q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ y : ℝ,
        Integrable (fun x : ℝ => (1 + |x|) ^ (-p) * (1 + |y - x|) ^ (-q)) volume ∧
        (∫ x : ℝ, (1 + |x|) ^ (-p) * (1 + |y - x|) ^ (-q)) ≤
          C * (1 + |y|) ^ (1 - (p + q)) := by
  let C₁ : ℝ := 2 ^ q * (2 / (1 - p)) * ((2 : ℝ)⁻¹ ^ (1 - p))
  let C₂ : ℝ := 2 ^ p * (2 / (1 - q)) * ((2 : ℝ)⁻¹ ^ (1 - q))
  let C₃ : ℝ := 4 * 2 ^ (p + q)
  let C₄ : ℝ := 2 ^ q * (2 / (p + q - 1)) * ((2 : ℝ) ^ (1 - (p + q)))
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hC₃ : 0 < C₃ := by positivity
  have hC₄ : 0 < C₄ := by
    have hsub : 0 < p + q - 1 := by linarith
    positivity
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun y => ?_⟩
  let Y : ℝ := 1 + |y|
  have hY_pos : 0 < Y := by dsimp only [Y]; linarith [abs_nonneg y]
  let g (x : ℝ) : ℝ := (1 + |x|) ^ (-p) * (1 + |y - x|) ^ (-q)
  have hg_cont : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add continuous_abs).rpow_const
        fun x => Or.inl (by change (1 : ℝ) + |x| ≠ 0; linarith [abs_nonneg x])
    · exact ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add
        (((continuous_const : Continuous fun _ : ℝ => y).sub continuous_id).abs)).rpow_const
        fun x => Or.inl (by change (1 : ℝ) + |y - x| ≠ 0; linarith [abs_nonneg (y - x)])
  have hg_nonneg (x : ℝ) : 0 ≤ g x :=
    mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg x]) _)
      (Real.rpow_nonneg (by linarith [abs_nonneg (y - x)]) _)
  -- Split ℝ into Icc (-2 Y) (2 Y) (compact) and its complement (|x| > 2 Y):
  let K_in : Set ℝ := Set.Icc (-(2 * Y)) (2 * Y)
  have hR_pos : 0 < 2 * Y := by linarith
  have hin_int : IntegrableOn g K_in volume :=
    hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  -- On K_inᶜ (|x| > 2 Y), 1 + |y - x| ≥ (1 + |x|) / 2:
  have hout_dom := (integral_compl_Icc_one_add_abs_rpow_le hpq hR_pos)
  have hout_pw : ∀ x ∈ K_inᶜ, g x ≤ 2 ^ q * (1 + |x|) ^ (-(p + q)) := by
    intro x hx
    simp only [K_in, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    have hx_gt : 2 * Y < |x| := by
      rcases hx with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hyx_ge : (1 + |x|) / 2 ≤ 1 + |y - x| := by
      have htri : |x| - |y| ≤ |y - x| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub x y
      dsimp only [Y] at hx_gt
      linarith
    have hhalf_pos : 0 < (1 + |x|) / 2 := by linarith [abs_nonneg x]
    have hq_le : (1 + |y - x|) ^ (-q) ≤ ((1 + |x|) / 2) ^ (-q) := by
      rw [Real.rpow_neg (by linarith [abs_nonneg (y - x)]), Real.rpow_neg hhalf_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hhalf_pos q)
        (Real.rpow_le_rpow hhalf_pos.le hyx_ge hq0.le)
    have hdiv_q : ((1 + |x|) / 2) ^ (-q) = 2 ^ q * (1 + |x|) ^ (-q) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith [abs_nonneg x]) (by norm_num),
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        neg_one_mul, neg_neg, mul_comm]
    calc
      g x ≤ (1 + |x|) ^ (-p) * (2 ^ q * (1 + |x|) ^ (-q)) :=
        mul_le_mul_of_nonneg_left (hq_le.trans_eq hdiv_q)
          (Real.rpow_nonneg (by linarith [abs_nonneg x]) _)
      _ = 2 ^ q * ((1 + |x|) ^ (-p) * (1 + |x|) ^ (-q)) := by ring
      _ = 2 ^ q * (1 + |x|) ^ (-(p + q)) := by
        rw [← Real.rpow_add (by linarith [abs_nonneg x])]
        ring_nf
  have hout_int : IntegrableOn g K_inᶜ volume := by
    refine (hout_dom.1.const_mul (2 ^ q)).mono' hg_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet.compl] with x hx
    rw [Real.norm_of_nonneg (hg_nonneg x)]
    exact hout_pw x hx
  have htot_int : Integrable g volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self K_in]
    exact hin_int.union hout_int
  refine ⟨htot_int, ?_⟩
  have hout_bound : (∫ x in K_inᶜ, g x) ≤ C₄ * Y ^ (1 - (p + q)) := by
    calc
      (∫ x in K_inᶜ, g x) ≤ ∫ x in K_inᶜ, 2 ^ q * (1 + |x|) ^ (-(p + q)) :=
        setIntegral_mono_on hout_int (hout_dom.1.const_mul (2 ^ q))
          isClosed_Icc.measurableSet.compl hout_pw
      _ = 2 ^ q * ∫ x in K_inᶜ, (1 + |x|) ^ (-(p + q)) := integral_const_mul _ _
      _ ≤ 2 ^ q * ((2 / (p + q - 1)) * (2 * Y) ^ (1 - (p + q))) :=
        mul_le_mul_of_nonneg_left hout_dom.2 (by positivity)
      _ = C₄ * Y ^ (1 - (p + q)) := by
        rw [Real.mul_rpow (by norm_num) hY_pos.le]
        dsimp only [C₄]; ring
  -- Bound ∫_{K_in} g by covering K_in with S₁ = {|x| ≤ Y/2}, S₂ = {|y - x| ≤ Y/2}, S₃ = K_in \ (S₁ ∪ S₂):
  let S₁ : Set ℝ := Set.Icc (-(Y / 2)) (Y / 2)
  let S₂ : Set ℝ := Set.Icc (y - Y / 2) (y + Y / 2)
  let S₃ : Set ℝ := K_in \ (S₁ ∪ S₂)
  have hS₁_meas : MeasurableSet S₁ := measurableSet_Icc
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Icc
  have hS₃_meas : MeasurableSet S₃ :=
    measurableSet_Icc.diff (hS₁_meas.union hS₂_meas)
  have hcov : K_in ⊆ S₁ ∪ S₂ ∪ S₃ := fun x hx => by
    by_cases h12 : x ∈ S₁ ∪ S₂
    · exact Or.inl h12
    · exact Or.inr ⟨hx, h12⟩
  -- Bound on S₁:
  have hS₁_bound : (∫ x in S₁, g x) ≤ C₁ * Y ^ (1 - (p + q)) := by
    have hdom₁ := integral_Icc_one_add_abs_rpow_le hp0 hp1 (half_pos hY_pos)
    have hpw₁ : ∀ x ∈ S₁, g x ≤ 2 ^ q * (Y ^ (-q)) * (1 + |x|) ^ (-p) := by
      intro x hx
      have habs_x : |x| ≤ Y / 2 := abs_le.mpr hx
      have hyx_ge : Y / 2 ≤ 1 + |y - x| := by
        have htri : |y| - |x| ≤ |y - x| := abs_sub_abs_le_abs_sub y x
        dsimp only [Y] at habs_x ⊢
        linarith
      have hq_le : (1 + |y - x|) ^ (-q) ≤ (Y / 2) ^ (-q) := by
        rw [Real.rpow_neg (by linarith [abs_nonneg (y - x)]), Real.rpow_neg (half_pos hY_pos).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hY_pos) q)
          (Real.rpow_le_rpow (half_pos hY_pos).le hyx_ge hq0.le)
      have hdiv_q : (Y / 2) ^ (-q) = 2 ^ q * Y ^ (-q) := by
        rw [div_eq_mul_inv, Real.mul_rpow hY_pos.le (by norm_num),
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          neg_one_mul, neg_neg, mul_comm]
      calc
        g x ≤ (1 + |x|) ^ (-p) * (2 ^ q * Y ^ (-q)) :=
          mul_le_mul_of_nonneg_left (hq_le.trans_eq hdiv_q)
            (Real.rpow_nonneg (by linarith [abs_nonneg x]) _)
        _ = 2 ^ q * (Y ^ (-q)) * (1 + |x|) ^ (-p) := by ring
    have hint_S₁ : IntegrableOn g S₁ volume :=
      hg_cont.continuousOn.integrableOn_compact isCompact_Icc
    calc
      (∫ x in S₁, g x) ≤ ∫ x in S₁, (2 ^ q * Y ^ (-q)) * (1 + |x|) ^ (-p) :=
        setIntegral_mono_on hint_S₁ (hdom₁.1.const_mul _) hS₁_meas hpw₁
      _ = (2 ^ q * Y ^ (-q)) * ∫ x in S₁, (1 + |x|) ^ (-p) := integral_const_mul _ _
      _ ≤ (2 ^ q * Y ^ (-q)) * ((2 / (1 - p)) * (Y / 2) ^ (1 - p)) :=
        mul_le_mul_of_nonneg_left hdom₁.2 (by positivity)
      _ = C₁ * Y ^ (1 - (p + q)) := by
        rw [div_eq_mul_inv Y 2, Real.mul_rpow hY_pos.le (by norm_num)]
        have hY_exp : Y ^ (-q) * Y ^ (1 - p) = Y ^ (1 - (p + q)) := by
          rw [← Real.rpow_add hY_pos]; ring_nf
        dsimp only [C₁]
        calc
          (2 ^ q * Y ^ (-q)) * (2 / (1 - p) * (Y ^ (1 - p) * 2⁻¹ ^ (1 - p))) =
              2 ^ q * (2 / (1 - p)) * 2⁻¹ ^ (1 - p) * (Y ^ (-q) * Y ^ (1 - p)) := by ring
          _ = 2 ^ q * (2 / (1 - p)) * 2⁻¹ ^ (1 - p) * Y ^ (1 - (p + q)) := by rw [hY_exp]
  -- Bound on S₂ via change of variables u = y - x:
  have hS₂_bound : (∫ x in S₂, g x) ≤ C₂ * Y ^ (1 - (p + q)) := by
    have hdom₂ := integral_Icc_one_add_abs_rpow_le hq0 hq1 (half_pos hY_pos)
    have hpw₂ : ∀ x ∈ S₂, g x ≤ 2 ^ p * (Y ^ (-p)) * (1 + |y - x|) ^ (-q) := by
      intro x hx
      have habs_yx : |y - x| ≤ Y / 2 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have hx_ge : Y / 2 ≤ 1 + |x| := by
        have htri : |y| - |y - x| ≤ |x| := by
          have := abs_sub_abs_le_abs_sub y (y - x)
          simpa using this
        dsimp only [Y] at habs_yx ⊢
        linarith
      have hp_le : (1 + |x|) ^ (-p) ≤ (Y / 2) ^ (-p) := by
        rw [Real.rpow_neg (by linarith [abs_nonneg x]), Real.rpow_neg (half_pos hY_pos).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hY_pos) p)
          (Real.rpow_le_rpow (half_pos hY_pos).le hx_ge hp0.le)
      have hdiv_p : (Y / 2) ^ (-p) = 2 ^ p * Y ^ (-p) := by
        rw [div_eq_mul_inv, Real.mul_rpow hY_pos.le (by norm_num),
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          neg_one_mul, neg_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hp_le.trans_eq hdiv_p)
        (Real.rpow_nonneg (by linarith [abs_nonneg (y - x)]) _)
    have hint_S₂ : IntegrableOn g S₂ volume :=
      hg_cont.continuousOn.integrableOn_compact isCompact_Icc
    let subY : ℝ ≃ᵐ ℝ := (MeasurableEquiv.addLeft (-y)).trans (MeasurableEquiv.neg ℝ)
    have hsubY_apply (x : ℝ) : subY x = y - x := by
      change -((-y) + x) = y - x
      ring
    have hmp_subY : MeasurePreserving subY volume volume :=
      (Measure.measurePreserving_neg volume).comp (measurePreserving_add_left volume (-y))
    have hpre_S₂ : subY ⁻¹' S₁ = S₂ := by
      ext x
      simp only [Set.mem_preimage, hsubY_apply, S₁, S₂, Set.mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hint_shift : IntegrableOn (fun x => (1 + |y - x|) ^ (-q)) S₂ volume := by
      have hcont_sh : Continuous fun x : ℝ => (1 + |y - x|) ^ (-q) :=
        ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add
          (((continuous_const : Continuous fun _ : ℝ => y).sub continuous_id).abs)).rpow_const
          fun z => Or.inl (by change (1 : ℝ) + |y - z| ≠ 0; linarith [abs_nonneg (y - z)])
      exact hcont_sh.continuousOn.integrableOn_compact isCompact_Icc
    have hint_shift_eq : (∫ x in S₂, (1 + |y - x|) ^ (-q)) = ∫ u in S₁, (1 + |u|) ^ (-q) := by
      rw [← hpre_S₂]
      have h1 := hmp_subY.setIntegral_preimage_emb subY.measurableEmbedding
        (fun u : ℝ => (1 + |u|) ^ (-q)) S₁
      simpa only [hsubY_apply] using h1
    calc
      (∫ x in S₂, g x) ≤ ∫ x in S₂, (2 ^ p * Y ^ (-p)) * (1 + |y - x|) ^ (-q) :=
        setIntegral_mono_on hint_S₂ (hint_shift.const_mul _) hS₂_meas hpw₂
      _ = (2 ^ p * Y ^ (-p)) * ∫ u in S₁, (1 + |u|) ^ (-q) := by
        rw [integral_const_mul, hint_shift_eq]
      _ ≤ (2 ^ p * Y ^ (-p)) * ((2 / (1 - q)) * (Y / 2) ^ (1 - q)) :=
        mul_le_mul_of_nonneg_left hdom₂.2 (by positivity)
      _ = C₂ * Y ^ (1 - (p + q)) := by
        rw [div_eq_mul_inv Y 2, Real.mul_rpow hY_pos.le (by norm_num)]
        have hY_exp : Y ^ (-p) * Y ^ (1 - q) = Y ^ (1 - (p + q)) := by
          rw [← Real.rpow_add hY_pos]; ring_nf
        dsimp only [C₂]
        calc
          (2 ^ p * Y ^ (-p)) * (2 / (1 - q) * (Y ^ (1 - q) * 2⁻¹ ^ (1 - q))) =
              2 ^ p * (2 / (1 - q)) * 2⁻¹ ^ (1 - q) * (Y ^ (-p) * Y ^ (1 - q)) := by ring
          _ = 2 ^ p * (2 / (1 - q)) * 2⁻¹ ^ (1 - q) * Y ^ (1 - (p + q)) := by rw [hY_exp]
  -- Bound on S₃ = K_in \ (S₁ ∪ S₂): here |x| > Y/2 and |y - x| > Y/2 and volume(S₃) ≤ volume(K_in) = 4 Y:
  have hS₃_bound : (∫ x in S₃, g x) ≤ C₃ * Y ^ (1 - (p + q)) := by
    have hpw₃ : ∀ x ∈ S₃, g x ≤ 2 ^ (p + q) * Y ^ (-(p + q)) := by
      intro x hx
      have hx1 : x ∉ S₁ := fun h => hx.2 (Or.inl h)
      have hx2 : x ∉ S₂ := fun h => hx.2 (Or.inr h)
      have habs1 : Y / 2 < |x| := by
        by_contra hle; push Not at hle; exact hx1 (abs_le.mp hle)
      have habs2 : Y / 2 < |y - x| := by
        by_contra hle; push Not at hle
        rw [abs_le] at hle
        exact hx2 ⟨by linarith [hle.2], by linarith [hle.1]⟩
      have hp_le : (1 + |x|) ^ (-p) ≤ (Y / 2) ^ (-p) := by
        rw [Real.rpow_neg (by linarith [abs_nonneg x]), Real.rpow_neg (half_pos hY_pos).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hY_pos) p)
          (Real.rpow_le_rpow (half_pos hY_pos).le (by linarith) hp0.le)
      have hq_le : (1 + |y - x|) ^ (-q) ≤ (Y / 2) ^ (-q) := by
        rw [Real.rpow_neg (by linarith [abs_nonneg (y - x)]), Real.rpow_neg (half_pos hY_pos).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hY_pos) q)
          (Real.rpow_le_rpow (half_pos hY_pos).le (by linarith) hq0.le)
      calc
        g x ≤ (Y / 2) ^ (-p) * (Y / 2) ^ (-q) :=
          mul_le_mul hp_le hq_le (Real.rpow_nonneg (by linarith [abs_nonneg (y - x)]) _)
            (Real.rpow_nonneg (half_pos hY_pos).le _)
        _ = (Y / 2) ^ (-(p + q)) := by
          rw [← Real.rpow_add (half_pos hY_pos)]; ring_nf
        _ = 2 ^ (p + q) * Y ^ (-(p + q)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hY_pos.le (by norm_num),
            ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            neg_one_mul, neg_neg, mul_comm]
    have hS₃_sub : S₃ ⊆ K_in := Set.sdiff_subset
    have hint_S₃ : IntegrableOn g S₃ volume := hin_int.mono_set hS₃_sub
    have hconst_int : IntegrableOn (fun _ : ℝ => 2 ^ (p + q) * Y ^ (-(p + q))) K_in volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    calc
      (∫ x in S₃, g x) ≤ ∫ x in S₃, (2 ^ (p + q) * Y ^ (-(p + q))) :=
        setIntegral_mono_on hint_S₃ (hconst_int.mono_set hS₃_sub) hS₃_meas hpw₃
      _ ≤ ∫ x in K_in, (2 ^ (p + q) * Y ^ (-(p + q))) :=
        setIntegral_mono_set hconst_int (.of_forall fun _ => by positivity) hS₃_sub.eventuallyLE
      _ = (volume.real K_in) * (2 ^ (p + q) * Y ^ (-(p + q))) := by
        rw [setIntegral_const, smul_eq_mul]
      _ = (4 * Y) * (2 ^ (p + q) * Y ^ (-(p + q))) := by
        dsimp only [Measure.real, K_in]
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
      _ = C₃ * Y ^ (1 - (p + q)) := by
        have hY_mul : Y * Y ^ (-(p + q)) = Y ^ (1 - (p + q)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one Y]
          rw [← Real.rpow_add hY_pos]; ring_nf
        dsimp only [C₃]
        calc
          (4 * Y) * (2 ^ (p + q) * Y ^ (-(p + q))) = 4 * 2 ^ (p + q) * (Y * Y ^ (-(p + q))) := by
            ring
          _ = 4 * 2 ^ (p + q) * Y ^ (1 - (p + q)) := by rw [hY_mul]
  -- Combine K_in and K_inᶜ:
  have hsplit_all : (∫ x : ℝ, g x) = (∫ x in K_in, g x) + (∫ x in K_inᶜ, g x) := by
    rw [← setIntegral_univ, ← Set.union_compl_self K_in,
      setIntegral_union disjoint_compl_right isClosed_Icc.measurableSet.compl hin_int hout_int]
  have hin_bound : (∫ x in K_in, g x) ≤ (C₁ + C₂ + C₃) * Y ^ (1 - (p + q)) := by
    let S₂' : Set ℝ := S₂ \ S₁
    have hS₂'_meas : MeasurableSet S₂' := hS₂_meas.diff hS₁_meas
    have hunion12 : S₁ ∪ S₂' = S₁ ∪ S₂ := Set.union_sdiff_self
    have hint_S₁ : IntegrableOn g S₁ volume :=
      hg_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hint_S₂ : IntegrableOn g S₂ volume :=
      hg_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hint_S₂' : IntegrableOn g S₂' volume := hint_S₂.mono_set Set.sdiff_subset
    have hint_S₃ : IntegrableOn g S₃ volume := hin_int.mono_set Set.sdiff_subset
    have h12_int : IntegrableOn g (S₁ ∪ S₂') volume := hint_S₁.union hint_S₂'
    have h123_int : IntegrableOn g ((S₁ ∪ S₂') ∪ S₃) volume := h12_int.union hint_S₃
    have hcov' : K_in ⊆ (S₁ ∪ S₂') ∪ S₃ := by rwa [hunion12]
    have hdisj_12_3 : Disjoint (S₁ ∪ S₂') S₃ := by
      rw [hunion12]; exact Set.disjoint_sdiff_right
    have hdisj_1_2' : Disjoint S₁ S₂' := Set.disjoint_sdiff_right
    have hS₂'_le : (∫ x in S₂', g x) ≤ ∫ x in S₂, g x :=
      setIntegral_mono_set hint_S₂ (.of_forall hg_nonneg) Set.sdiff_subset.eventuallyLE
    calc
      (∫ x in K_in, g x) ≤ ∫ x in ((S₁ ∪ S₂') ∪ S₃), g x :=
        setIntegral_mono_set h123_int (.of_forall hg_nonneg) hcov'.eventuallyLE
      _ = (∫ x in (S₁ ∪ S₂'), g x) + (∫ x in S₃, g x) :=
        setIntegral_union hdisj_12_3 hS₃_meas h12_int hint_S₃
      _ = ((∫ x in S₁, g x) + (∫ x in S₂', g x)) + (∫ x in S₃, g x) := by
        rw [setIntegral_union hdisj_1_2' hS₂'_meas hint_S₁ hint_S₂']
      _ ≤ ((∫ x in S₁, g x) + (∫ x in S₂, g x)) + (∫ x in S₃, g x) := by
        linarith [hS₂'_le]
      _ ≤ (C₁ * Y ^ (1 - (p + q)) + C₂ * Y ^ (1 - (p + q))) + C₃ * Y ^ (1 - (p + q)) := by
        linarith [hS₁_bound, hS₂_bound, hS₃_bound]
      _ = (C₁ + C₂ + C₃) * Y ^ (1 - (p + q)) := by ring
  rw [hsplit_all]
  linarith [hin_bound, hout_bound]

/-- Iterated `n`-dimensional power-tail convolution on `Fin n → ℝ`: for `0 < θ` with
`(n + 1 : ℝ) * θ ≤ 1 / 4`, there exists `C > 0` such that for all `S : ℝ`,
`∫_{y : Fin n → ℝ} (∏ i, (1 + |y i|)^{-(1 - θ)}) (1 + |S - ∑ i, y i|)^{-(1 - θ)} dy`
is bounded by `C (1 + |S|)^{-(1 - (n + 1) θ)}`. -/
lemma integral_fin_rpow_conv (n : ℕ) {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ_le : ((n : ℝ) + 1) * θ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ S : ℝ,
        let G (y : Fin n → ℝ) : ℝ :=
          (∏ i : Fin n, (1 + |y i|) ^ (-(1 - θ))) *
            (1 + |S - ∑ i : Fin n, y i|) ^ (-(1 - θ))
        Integrable G (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) ∧
        (∫ y : Fin n → ℝ, G y ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) ≤
          C * (1 + |S|) ^ (-(1 - ((n : ℝ) + 1) * θ)) := by
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, fun S => ?_⟩
    intro G
    have hG_const : G = fun _ : Fin 0 → ℝ => (1 + |S|) ^ (-(1 - θ)) := by
      funext y
      dsimp only [G]
      simp
    rw [hG_const]
    have huniv : (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1 := by
      rw [Measure.pi_univ]
      simp
    have hfin : IsFiniteMeasure (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) := by
      rw [isFiniteMeasure_iff, huniv]
      exact ENNReal.one_lt_top
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, Measure.real, huniv, ENNReal.toReal_one, one_smul]
    push_cast
    rw [zero_add, one_mul, one_mul]
  | succ n ih =>
    have hθ_prev : ((n : ℝ) + 1) * θ ≤ 1 / 4 := by
      push_cast at hθ_le ⊢
      linarith
    obtain ⟨C_n, hCn_pos, hCn⟩ := ih hθ_prev
    let p : ℝ := 1 - θ
    let q : ℝ := 1 - ((n : ℝ) + 1) * θ
    have hp0 : 0 < p := by dsimp only [p]; nlinarith
    have hp1 : p < 1 := by dsimp only [p]; linarith
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by
      dsimp only [q]
      have : 0 < ((n : ℝ) + 1) * θ := mul_pos (by positivity) hθ_pos
      linarith
    have hpq : 1 < p + q := by
      dsimp only [p, q]
      push_cast at hθ_le
      linarith
    obtain ⟨C_conv, hCc_pos, hCc⟩ := integral_rpow_one_add_abs_conv hp0 hp1 hq0 hq1 hpq
    refine ⟨C_n * C_conv, mul_pos hCn_pos hCc_pos, fun S => ?_⟩
    intro G
    let μ_n : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => (volume : Measure ℝ)
    let μ_succ : Measure (Fin (n + 1) → ℝ) :=
      Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
    let e_succ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    let H (p_xy : ℝ × (Fin n → ℝ)) : ℝ :=
      (1 + |p_xy.1|) ^ (-(1 - θ)) *
        ((∏ j : Fin n, (1 + |p_xy.2 j|) ^ (-(1 - θ))) *
          (1 + |(S - p_xy.1) - ∑ j : Fin n, p_xy.2 j|) ^ (-(1 - θ)))
    have hG_comp : G ∘ e_succ = H := by
      funext ⟨x, y⟩
      have h0 : e_succ (x, y) 0 = x := rfl
      have hs (i : Fin n) : e_succ (x, y) i.succ = y i := rfl
      dsimp only [Function.comp_apply, G, H]
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp_rw [h0, hs]
      ring_nf
    -- Dominate H on ℝ × (Fin n → ℝ) to prove Integrable H (volume.prod μ_n) via Tonelli / lintegral:
    have hH_meas : AEStronglyMeasurable H (volume.prod μ_n) := by
      have hH_cont : Continuous H := by
        dsimp only [H]
        refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
        · exact ((continuous_const : Continuous fun _ : ℝ × (Fin n → ℝ) => (1 : ℝ)).add
            continuous_fst.abs).rpow_const fun z =>
            Or.inl (by change (1 : ℝ) + |z.1| ≠ 0; linarith [abs_nonneg z.1])
        · refine continuous_finsetProd univ fun j _ => ?_
          exact ((continuous_const : Continuous fun _ : ℝ × (Fin n → ℝ) => (1 : ℝ)).add
            ((continuous_apply j).comp continuous_snd).abs).rpow_const
            fun z => Or.inl (by change (1 : ℝ) + |z.2 j| ≠ 0; linarith [abs_nonneg (z.2 j)])
        · have hlin : Continuous fun p_xy : ℝ × (Fin n → ℝ) =>
              (S - p_xy.1) - ∑ j : Fin n, p_xy.2 j :=
            ((continuous_const : Continuous fun _ : ℝ × (Fin n → ℝ) => S).sub continuous_fst).sub
              (continuous_finsetSum univ fun j _ => (continuous_apply j).comp continuous_snd)
          exact ((continuous_const : Continuous fun _ : ℝ × (Fin n → ℝ) => (1 : ℝ)).add
            hlin.abs).rpow_const fun z =>
            Or.inl (by
              change (1 : ℝ) + |(S - z.1) - ∑ j : Fin n, z.2 j| ≠ 0
              linarith [abs_nonneg ((S - z.1) - ∑ j : Fin n, z.2 j)])
      exact hH_cont.aestronglyMeasurable
    have hH_nonneg (z : ℝ × (Fin n → ℝ)) : 0 ≤ H z := by
      dsimp only [H]
      refine mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg z.1]) _)
        (mul_nonneg (Finset.prod_nonneg fun j _ =>
          Real.rpow_nonneg (by linarith [abs_nonneg (z.2 j)]) _)
          (Real.rpow_nonneg (by linarith [abs_nonneg ((S - z.1) - ∑ j : Fin n, z.2 j)]) _))
    have hH_int : Integrable H (volume.prod μ_n) := by
      rw [integrable_prod_iff hH_meas]
      refine ⟨.of_forall fun x => ?_, ?_⟩
      · change Integrable (fun y : Fin n → ℝ =>
          (1 + |x|) ^ (-(1 - θ)) * ((∏ j : Fin n, (1 + |y j|) ^ (-(1 - θ))) *
            (1 + |(S - x) - ∑ j : Fin n, y j|) ^ (-(1 - θ)))) μ_n
        exact (hCn (S - x)).1.const_mul _
      · have hslice_le : ∀ x : ℝ,
            (∫ y : Fin n → ℝ, ‖H (x, y)‖ ∂μ_n) ≤
              C_n * ((1 + |x|) ^ (-p) * (1 + |S - x|) ^ (-q)) := by
          intro x
          have hnorm_eq : (fun y : Fin n → ℝ => ‖H (x, y)‖) = fun y => H (x, y) := by
            funext y; exact Real.norm_of_nonneg (hH_nonneg (x, y))
          rw [hnorm_eq]
          dsimp only [H]
          rw [integral_const_mul]
          calc
            (1 + |x|) ^ (-(1 - θ)) * ∫ y : Fin n → ℝ,
                (∏ j : Fin n, (1 + |y j|) ^ (-(1 - θ))) *
                  (1 + |(S - x) - ∑ j : Fin n, y j|) ^ (-(1 - θ)) ∂μ_n
              ≤ (1 + |x|) ^ (-(1 - θ)) * (C_n * (1 + |S - x|) ^ (-(1 - ((n : ℝ) + 1) * θ))) :=
                mul_le_mul_of_nonneg_left (hCn (S - x)).2
                  (Real.rpow_nonneg (by linarith [abs_nonneg x]) _)
            _ = C_n * ((1 + |x|) ^ (-p) * (1 + |S - x|) ^ (-q)) := by
                dsimp only [p, q]; ring
        refine ((hCc S).1.const_mul C_n).mono' ?_ (.of_forall fun x => ?_)
        · exact hH_meas.norm.integral_prod_right'
        · rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
          exact hslice_le x
    have hG_int : Integrable G μ_succ := by
      have h1 : Integrable (G ∘ e_succ) (volume.prod μ_n) := hG_comp.symm ▸ hH_int
      exact (hmp.integrable_comp_emb e_succ.measurableEmbedding).mp h1
    refine ⟨hG_int, ?_⟩
    have hint_eq : (∫ y : Fin (n + 1) → ℝ, G y ∂μ_succ) = ∫ z, H z ∂(volume.prod μ_n) := by
      rw [← hmp.integral_comp']
      change (∫ z, (G ∘ e_succ) z ∂(volume.prod μ_n)) = ∫ z, H z ∂(volume.prod μ_n)
      rw [hG_comp]
    rw [hint_eq, integral_prod _ hH_int]
    have hexp_eq : 1 - (p + q) = -(1 - (((n + 1 : ℕ) : ℝ) + 1) * θ) := by
      dsimp only [p, q]; push_cast; ring
    calc
      (∫ x : ℝ, ∫ y : Fin n → ℝ, H (x, y) ∂μ_n)
        ≤ ∫ x : ℝ, C_n * ((1 + |x|) ^ (-p) * (1 + |S - x|) ^ (-q)) := by
          refine integral_mono (Integrable.integral_prod_left hH_int)
            ((hCc S).1.const_mul C_n) fun x => ?_
          dsimp only [H]
          rw [integral_const_mul]
          calc
            (1 + |x|) ^ (-(1 - θ)) * ∫ y : Fin n → ℝ,
                (∏ j : Fin n, (1 + |y j|) ^ (-(1 - θ))) *
                  (1 + |(S - x) - ∑ j : Fin n, y j|) ^ (-(1 - θ)) ∂μ_n
              ≤ (1 + |x|) ^ (-(1 - θ)) * (C_n * (1 + |S - x|) ^ (-(1 - ((n : ℝ) + 1) * θ))) :=
                mul_le_mul_of_nonneg_left (hCn (S - x)).2
                  (Real.rpow_nonneg (by linarith [abs_nonneg x]) _)
            _ = C_n * ((1 + |x|) ^ (-p) * (1 + |S - x|) ^ (-q)) := by
                dsimp only [p, q]; ring
      _ = C_n * ∫ x : ℝ, (1 + |x|) ^ (-p) * (1 + |S - x|) ^ (-q) := integral_const_mul _ _
      _ ≤ C_n * (C_conv * (1 + |S|) ^ (1 - (p + q))) :=
          mul_le_mul_of_nonneg_left (hCc S).2 hCn_pos.le
      _ = (C_n * C_conv) * (1 + |S|) ^ (-(1 - (((n + 1 : ℕ) : ℝ) + 1) * θ)) := by
          rw [hexp_eq]; ring

omit [IsGalois K E] in
/-- Fiber integral bound on `ArchToricFiber K E v`: for `0 < θ` with
`(Fintype.card (InfFiber K E v) : ℝ) * θ ≤ 1 / 4`, there exists `C_v > 0` such that for all
`τ : ℝ`, `∫_{y : V_{T, v}} ∏_{w ∣ v} (1 + |τ - extendZeroSum y w|)^{-(1 - θ)} dy` is bounded by
`C_v (1 + |τ|)^{-(1 - n_v θ)}`. -/
lemma integral_archFiber_rpow_prod (v : InfinitePlace K) {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ_le : (Fintype.card (InfFiber K E v) : ℝ) * θ ≤ 1 / 4) :
    ∃ C_v : ℝ, 0 < C_v ∧
      ∀ τ : ℝ,
        let F_v (y : ArchToricFiber K E v) : ℝ :=
          ∏ w : InfFiber K E v, (1 + |τ - extendZeroSum y w|) ^ (-(1 - θ))
        Integrable F_v (archFiberHaar K E v) ∧
        (∫ y : ArchToricFiber K E v, F_v y ∂(archFiberHaar K E v)) ≤
          C_v * (1 + |τ|) ^ (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ)) := by
  let n : ℕ := Fintype.card (RemInfFiber K E v)
  let n_v : ℕ := Fintype.card (InfFiber K E v)
  have hcard : n + 1 = n_v := card_remInfFiber_add_one v
  have hcard_r : ((n : ℝ) + 1) = (n_v : ℝ) := by exact_mod_cast hcard
  have hθ_n : ((n : ℝ) + 1) * θ ≤ 1 / 4 := by rwa [hcard_r]
  obtain ⟨C_n, hCn_pos, hCn⟩ := integral_fin_rpow_conv n hθ_pos hθ_n
  refine ⟨C_n, hCn_pos, fun τ => ?_⟩
  intro F_v
  let w₀ := archBasepoint K E v
  -- Shift each coordinate u : RemInfFiber K E v by τ - y u, then reindex via Fintype.equivFin:
  let e_fin : Fin n ≃ RemInfFiber K E v := (Fintype.equivFin (RemInfFiber K E v)).symm
  let shiftEquiv : (Fin n → ℝ) ≃ᵐ ArchToricFiber K E v :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e_fin.symm).symm).trans
      ((Homeomorph.piCongrRight fun _ : RemInfFiber K E v =>
        (Homeomorph.neg ℝ).trans (Homeomorph.addLeft τ)).toMeasurableEquiv)
  have hmp_shift : MeasurePreserving shiftEquiv
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (archFiberHaar K E v) := by
    have hmp1 := (measurePreserving_piCongrLeft
      (α := fun _ : Fin n => ℝ) (fun _ => (volume : Measure ℝ)) e_fin.symm).symm
    have hmp2 : MeasurePreserving
        ((Homeomorph.piCongrRight fun _ : RemInfFiber K E v =>
          (Homeomorph.neg ℝ).trans (Homeomorph.addLeft τ)).toMeasurableEquiv)
        (archFiberHaar K E v) (archFiberHaar K E v) :=
      MeasureTheory.measurePreserving_pi _ _ fun _ =>
        (measurePreserving_add_left volume τ).comp (Measure.measurePreserving_neg volume)
    exact hmp2.comp hmp1
  let G_S (z : Fin n → ℝ) : ℝ :=
    (∏ i : Fin n, (1 + |z i|) ^ (-(1 - θ))) *
      (1 + |(n_v : ℝ) * τ - ∑ i : Fin n, z i|) ^ (-(1 - θ))
  have hcomp_eq : F_v ∘ shiftEquiv = G_S := by
    funext z
    dsimp only [Function.comp_apply, F_v, G_S]
    let y : ArchToricFiber K E v := shiftEquiv z
    change (∏ w : InfFiber K E v, (1 + |τ - extendZeroSum y w|) ^ (-(1 - θ))) = _
    rw [← Fintype.prod_equiv (Equiv.optionSubtypeNe w₀) _
      (fun w => (1 + |τ - extendZeroSum y w|) ^ (-(1 - θ))) (fun _ => rfl),
      Fintype.prod_option, mul_comm]
    have hy_apply (u : RemInfFiber K E v) : y u = τ - z (e_fin.symm u) := by
      change τ + -(z (e_fin.symm u)) = τ - z (e_fin.symm u)
      ring
    congr 1
    · rw [← Fintype.prod_equiv e_fin _ (fun u : RemInfFiber K E v =>
        (1 + |τ - extendZeroSum y (Equiv.optionSubtypeNe w₀ (some u))|) ^ (-(1 - θ)))
        (fun _ => rfl)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Equiv.optionSubtypeNe_some, extendZeroSum_ne y (e_fin i).2, hy_apply (e_fin i),
        e_fin.symm_apply_apply]
      ring_nf
    · rw [Equiv.optionSubtypeNe_none, extendZeroSum_basepoint]
      have hsum_y : ∑ u : RemInfFiber K E v, y u = ((n : ℝ) * τ) - ∑ i : Fin n, z i := by
        rw [← Fintype.sum_equiv e_fin _ y (fun _ => rfl)]
        have h1 : (∑ i : Fin n, y (e_fin i)) = ∑ i : Fin n, (τ - z i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hy_apply, e_fin.symm_apply_apply]
        rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have harg : τ - (-∑ u : RemInfFiber K E v, y u) = (n_v : ℝ) * τ - ∑ i : Fin n, z i := by
        rw [hsum_y, ← hcard_r]; ring
      rw [harg]
  have hGS := hCn ((n_v : ℝ) * τ)
  have hGS_int : Integrable G_S (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := hGS.1
  have hGS_le : (∫ z : Fin n → ℝ, G_S z ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) ≤
      C_n * (1 + |(n_v : ℝ) * τ|) ^ (-(1 - ((n : ℝ) + 1) * θ)) := hGS.2
  have hFv_int : Integrable F_v (archFiberHaar K E v) :=
    (hmp_shift.integrable_comp_emb shiftEquiv.measurableEmbedding).mp (hcomp_eq.symm ▸ hGS_int)
  refine ⟨hFv_int, ?_⟩
  have hint_shift_eq : (∫ y : ArchToricFiber K E v, F_v y ∂(archFiberHaar K E v)) =
      ∫ z : Fin n → ℝ, G_S z ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
    rw [← hmp_shift.integral_comp']
    change (∫ z, (F_v ∘ shiftEquiv) z ∂_) = _
    rw [hcomp_eq]
  rw [hint_shift_eq]
  rw [hcard_r] at hGS_le
  refine hGS_le.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hCn_pos.le
  have hexp_pos : 0 < 1 - (n_v : ℝ) * θ := by linarith
  have hnv_ge1 : (1 : ℝ) ≤ (n_v : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := InfFiber K E v)))
  have hnv_nn : (0 : ℝ) ≤ (n_v : ℝ) := Nat.cast_nonneg n_v
  have hle_abs : 1 + |τ| ≤ 1 + |(n_v : ℝ) * τ| := by
    rw [abs_mul, abs_of_nonneg hnv_nn]
    nlinarith [abs_nonneg τ]
  rw [Real.rpow_neg (by linarith [abs_nonneg ((n_v : ℝ) * τ)]),
    Real.rpow_neg (by linarith [abs_nonneg τ])]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [abs_nonneg τ]) _)
    (Real.rpow_le_rpow (by linarith [abs_nonneg τ]) hle_abs hexp_pos.le)
/-- Linear functional on `ArchToricSpace K E` attached to real dual coordinates
`ξ : Fin (toricArchRank ω S hS hS_fin) → ℝ`. -/
def coordDualLin {ι : Type*} [Fintype ι]
    (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    (Fin (toricArchRank ω S hS hS_fin) → ℝ) →ₗ[ℝ] (ArchToricSpace K E →ₗ[ℝ] ℝ) where
  toFun ξ :=
    { toFun := fun x => ∑ k : Fin (toricArchRank ω S hS hS_fin),
        ξ k * (toricArchBasis ω S hS hS_fin).repr x k
      map_add' := fun x y => by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  map_add' ξ₁ ξ₂ := by
    apply LinearMap.ext
    intro x
    change (∑ k, (ξ₁ k + ξ₂ k) * (toricArchBasis ω S hS hS_fin).repr x k) =
      (∑ k, ξ₁ k * (toricArchBasis ω S hS hS_fin).repr x k) +
        (∑ k, ξ₂ k * (toricArchBasis ω S hS hS_fin).repr x k)
    simp_rw [add_mul]
    exact Finset.sum_add_distrib
  map_smul' c ξ := by
    apply LinearMap.ext
    intro x
    change (∑ k, (c * ξ k) * (toricArchBasis ω S hS hS_fin).repr x k) =
      c * (∑ k, ξ k * (toricArchBasis ω S hS hS_fin).repr x k)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- Real interpolation of `toricArchFreq` across `ξ : Fin (toricArchRank ω S hS hS_fin) → ℝ`. -/
def coordFreqMap {ι : Type*} [Fintype ι]
    (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    (Fin (toricArchRank ω S hS hS_fin) → ℝ) →ₗ[ℝ] (InfinitePlace E → ℝ) where
  toFun ξ w :=
    let v := w.comap (algebraMap K E)
    let lam (u : RemInfFiber K E v) : ℝ :=
      2 * Real.pi * coordDualLin ω S hS hS_fin ξ (Pi.single v (Pi.single u 1))
    (((Place.inf w).deg : ℝ))⁻¹ *
      (extendZeroBase lam ⟨w, rfl⟩ -
        (1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u : RemInfFiber K E v, lam u)
  map_add' ξ₁ ξ₂ := by
    funext w
    dsimp only [Pi.add_apply]
    simp only [map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
    unfold extendZeroBase
    split_ifs <;> ring
  map_smul' c ξ := by
    funext w
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hlam_smul : (fun u : RemInfFiber K E (w.comap (algebraMap K E)) =>
        2 * Real.pi * (c * (coordDualLin ω S hS hS_fin ξ)
          (Pi.single (w.comap (algebraMap K E)) (Pi.single u 1)))) =
        fun u => c * (2 * Real.pi * (coordDualLin ω S hS hS_fin ξ)
          (Pi.single (w.comap (algebraMap K E)) (Pi.single u 1))) := by
      funext u; ring
    rw [hlam_smul, ← Finset.mul_sum]
    unfold extendZeroBase
    split_ifs <;> ring

lemma coordFreqMap_toricCharCoord {ι : Type*} [Fintype ι]
    {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (w : InfinitePlace E) :
    coordFreqMap ω S hS hS_fin (fun k => (toricCharCoord ω S hS hS_fin χ k : ℝ)) w =
      toricArchFreq χ w := by
  have hlin : coordDualLin ω S hS hS_fin (fun k => (toricCharCoord ω S hS hS_fin χ k : ℝ)) =
      χ.lin := by
    apply LinearMap.ext
    intro x
    exact (lin_eq_sum_toricCharCoord χ x).symm
  unfold coordFreqMap toricArchFreq
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hlin]

lemma sum_coordFreqMap_fiber {ι : Type*} [Fintype ι]
    (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (ξ : Fin (toricArchRank ω S hS hS_fin) → ℝ) (v : InfinitePlace K) :
    ∑ w : InfFiber K E v, coordFreqMap ω S hS hS_fin ξ w.1 = 0 := by
  let lam (u : RemInfFiber K E v) : ℝ :=
    2 * Real.pi * coordDualLin ω S hS hS_fin ξ (Pi.single v (Pi.single u 1))
  have hdeg_sum : (∑ w : InfFiber K E v,
      ((Place.inf w.1).deg : ℝ) * coordFreqMap ω S hS hS_fin ξ w.1) = 0 := by
    have hterm (w : InfFiber K E v) :
        ((Place.inf w.1).deg : ℝ) * coordFreqMap ω S hS hS_fin ξ w.1 =
          extendZeroBase lam w -
            (1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u : RemInfFiber K E v, lam u := by
      rcases w with ⟨w₀, rfl⟩
      unfold coordFreqMap
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hd : ((Place.inf w₀).deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Place.inf w₀).deg_pos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, sum_extendZeroBase lam, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    set N : ℝ := (Fintype.card (InfFiber K E v) : ℝ)
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, one_div, mul_inv_cancel₀ hN, one_mul, sub_self]
  have hconst : (∑ w : InfFiber K E v, ((Place.inf w.1).deg : ℝ) * coordFreqMap ω S hS hS_fin ξ w.1) =
      ((Place.inf (archBasepoint K E v).1).deg : ℝ) *
        ∑ w : InfFiber K E v, coordFreqMap ω S hS hS_fin ξ w.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [deg_eq_of_infFiber w (archBasepoint K E v)]
  rw [hconst] at hdeg_sum
  have hd : ((Place.inf (archBasepoint K E v).1).deg : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.inf (archBasepoint K E v).1).deg_pos.ne'
  exact (mul_eq_zero.mp hdeg_sum).resolve_left hd

/-- Linear isomorphism `(Fin r_T → ℝ) ≃ₗ[ℝ] ArchToricSpace K E` projecting `coordFreqMap ξ` onto
`RemInfFiber K E v` across `v : InfinitePlace K`. -/
def coordFreqRemEquiv {ι : Type*} [Fintype ι]
    (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    (Fin (toricArchRank ω S hS hS_fin) → ℝ) ≃ₗ[ℝ] ArchToricSpace K E := by
  let f : (Fin (toricArchRank ω S hS hS_fin) → ℝ) →ₗ[ℝ] ArchToricSpace K E :=
    { toFun := fun ξ v u => coordFreqMap ω S hS hS_fin ξ u.1
      map_add' := fun _ _ => by ext v u; simp [map_add]
      map_smul' := fun _ _ => by ext v u; simp [map_smul] }
  have hinv_pairing : ∀ (ξ : Fin (toricArchRank ω S hS hS_fin) → ℝ) (x : ArchToricSpace K E),
      2 * Real.pi * coordDualLin ω S hS hS_fin ξ x =
        ∑ v : InfinitePlace K, ∑ w : InfFiber K E v,
          ((Place.inf w.1).deg : ℝ) * coordFreqMap ω S hS hS_fin ξ w.1 *
            extendZeroSum (x v) w := by
    intro ξ x
    classical
    let L := coordDualLin ω S hS hS_fin ξ
    have hx_decomp : x = ∑ v : InfinitePlace K, ∑ u : RemInfFiber K E v,
        (x v u) • Pi.single v (Pi.single u (1 : ℝ)) := by
      funext v u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single v
        (fun v' _ hv' => by
          refine Finset.sum_eq_zero fun u' _ => ?_
          rw [Pi.single_eq_of_ne (Ne.symm hv'), Pi.zero_apply, mul_zero])
        (fun h => (h (mem_univ v)).elim)]
      rw [Finset.sum_eq_single u
        (fun u' _ hu' => by
          rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hu'), mul_zero])
        (fun h => (h (mem_univ u)).elim)]
      rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
    conv_lhs => rw [hx_decomp]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_sum, Finset.mul_sum]
    let lam (u : RemInfFiber K E v) : ℝ :=
      2 * Real.pi * L (Pi.single v (Pi.single u 1))
    have hlhs : (∑ u : RemInfFiber K E v, 2 * Real.pi * L ((x v u) • Pi.single v (Pi.single u 1))) =
        ∑ u : RemInfFiber K E v, lam u * x v u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [lam]; ring
    rw [hlhs, ← sum_extendZeroBase (fun u => lam u * x v u)]
    have hrhs : (∑ w : InfFiber K E v,
        ((Place.inf w.1).deg : ℝ) * coordFreqMap ω S hS hS_fin ξ w.1 * extendZeroSum (x v) w) =
        ∑ w : InfFiber K E v, extendZeroBase (fun u => lam u * x v u) w -
          ((1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u : RemInfFiber K E v, lam u) *
            ∑ w : InfFiber K E v, extendZeroSum (x v) w := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hterm : ((Place.inf w.1).deg : ℝ) * coordFreqMap ω S hS hS_fin ξ w.1 =
          extendZeroBase lam w -
            (1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u : RemInfFiber K E v, lam u := by
        rcases w with ⟨w₀, rfl⟩
        unfold coordFreqMap
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, lam, L]
        have hd : ((Place.inf w₀).deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Place.inf w₀).deg_pos.ne'
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      rw [hterm, sub_mul]
      congr 1
      by_cases hw : w = archBasepoint K E v
      · subst hw
        rw [extendZeroBase_basepoint, zero_mul, extendZeroBase_basepoint]
      · rw [extendZeroBase_ne _ hw, extendZeroSum_ne (x v) hw, extendZeroBase_ne _ hw]
    rw [hrhs, sum_extendZeroSum, mul_zero, sub_zero]
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ξ hξ
    have hfreq_all : ∀ (v : InfinitePlace K) (w : InfFiber K E v),
        coordFreqMap ω S hS hS_fin ξ w.1 = 0 := by
      intro v w
      by_cases hw : w = archBasepoint K E v
      · subst hw
        have hsum := sum_coordFreqMap_fiber ω S hS hS_fin ξ v
        rw [← (Equiv.optionSubtypeNe (archBasepoint K E v)).sum_comp
          (fun w : InfFiber K E v => coordFreqMap ω S hS hS_fin ξ w.1),
          Fintype.sum_option, Equiv.optionSubtypeNe_none] at hsum
        have hrem0 : (∑ u : RemInfFiber K E v,
            coordFreqMap ω S hS hS_fin ξ ((Equiv.optionSubtypeNe (archBasepoint K E v)) (some u)).1) =
            0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [Equiv.optionSubtypeNe_some]
          exact congrFun (congrFun hξ v) u
        linarith
      · exact congrFun (congrFun hξ v) ⟨w, hw⟩
    funext k
    have hpair := hinv_pairing ξ (toricArchBasis ω S hS hS_fin k)
    have hrhs0 : (∑ v : InfinitePlace K, ∑ w : InfFiber K E v,
        ((Place.inf w.1).deg : ℝ) * coordFreqMap ω S hS hS_fin ξ w.1 *
          extendZeroSum (toricArchBasis ω S hS hS_fin k v) w) = 0 := by
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
      rw [hfreq_all v w, mul_zero, zero_mul]
    rw [hrhs0] at hpair
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hL0 : coordDualLin ω S hS hS_fin ξ (toricArchBasis ω S hS hS_fin k) = 0 :=
      (mul_eq_zero.mp hpair).resolve_left h2pi
    dsimp only [coordDualLin, LinearMap.coe_mk, AddHom.coe_mk] at hL0
    rw [Module.Basis.repr_self, Finset.sum_eq_single k
      (fun j _ hj => by simp [hj])
      (fun h => (h (mem_univ k)).elim), Finsupp.single_eq_same, mul_one] at hL0
    exact hL0
  have hdim : Module.finrank ℝ (Fin (toricArchRank ω S hS hS_fin) → ℝ) =
      Module.finrank ℝ (ArchToricSpace K E) :=
    (toricArchBasis ω S hS hS_fin).equivFun.symm.finrank_eq
  exact LinearEquiv.ofBijective f
    ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf_inj⟩

lemma extendZeroSum_coordFreqRemEquiv {ι : Type*} [Fintype ι]
    (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (ξ : Fin (toricArchRank ω S hS hS_fin) → ℝ)
    (v : InfinitePlace K) (w : InfFiber K E v) :
    extendZeroSum (coordFreqRemEquiv ω S hS hS_fin ξ v) w =
      coordFreqMap ω S hS hS_fin ξ w.1 := by
  by_cases hw : w = archBasepoint K E v
  · subst hw
    rw [extendZeroSum_basepoint]
    have hsum := sum_coordFreqMap_fiber ω S hS hS_fin ξ v
    rw [← (Equiv.optionSubtypeNe (archBasepoint K E v)).sum_comp
      (fun w' : InfFiber K E v => coordFreqMap ω S hS hS_fin ξ w'.1),
      Fintype.sum_option, Equiv.optionSubtypeNe_none] at hsum
    have hrem : (∑ u : RemInfFiber K E v,
        coordFreqMap ω S hS hS_fin ξ ((Equiv.optionSubtypeNe (archBasepoint K E v)) (some u)).1) =
        ∑ u : RemInfFiber K E v, coordFreqRemEquiv ω S hS hS_fin ξ v u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Equiv.optionSubtypeNe_some]
      rfl
    linarith
  · rw [extendZeroSum_ne _ hw]
    rfl

private lemma finset_prod_le_prod_real {α : Type*} (T : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ T, 0 ≤ f a) (hfg : ∀ a ∈ T, f a ≤ g a) :
    ∏ a ∈ T, f a ≤ ∏ a ∈ T, g a := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T₀ ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a T₀))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (fun b hb => hfg b (Finset.mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
      ((hf a (Finset.mem_insert_self a T₀)).trans (hfg a (Finset.mem_insert_self a T₀)))

private lemma one_le_finset_prod_real {α : Type*} (T : Finset α) (g : α → ℝ)
    (hg : ∀ a ∈ T, 1 ≤ g a) : 1 ≤ ∏ a ∈ T, g a := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T₀ ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hg a (Finset.mem_insert_self a T₀)
    have h2 := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    nlinarith

private lemma single_le_finset_prod_real {α : Type*} (T : Finset α) (g : α → ℝ) {a : α}
    (hg : ∀ b ∈ T, 1 ≤ g b) (ha : a ∈ T) : g a ≤ ∏ b ∈ T, g b := by
  classical
  rw [← Finset.mul_prod_erase T g ha]
  have hrest : 1 ≤ ∏ b ∈ T.erase a, g b :=
    one_le_finset_prod_real (T.erase a) g fun b hb => hg b (Finset.mem_of_mem_erase hb)
  have ha1 : 0 ≤ g a := zero_le_one.trans (hg a ha)
  exact le_mul_of_one_le_right ha1 hrest

/-- Uniform vertical-strip weighted lattice summability for `archTransformFormula`:
for `0 < θ ≤ 1 / (8 ([E : ℚ] + 1))`, `m ≥ 1`, and any vertical strip `0 < σ_lo ≤ σ_hi`, there
exists `C_arch > 0` such that for all `s : ℂ` with `σ_lo ≤ s.re ≤ σ_hi`,
`∑' χ : ToricChar, ‖archTransformFormula s χ‖ * (2 + |m * s.im| + (toSphericalGrossenchar χ).archNorm)^θ`
converges and is bounded by `C_arch * (1 + |s.im|)^{1/4}`. -/
theorem summable_weighted_archTransformFormula {ι : Type*} [Fintype ι]
    (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (m : ℕ) {θ σ_lo σ_hi : ℝ}
    (hθ_pos : 0 < θ)
    (hθ_le : ((Module.finrank ℚ E : ℝ) + 1) * θ ≤ 1 / 8)
    (hσ_lo : 0 < σ_lo) (hσ_le : σ_lo ≤ σ_hi) :
    ∃ C_arch : ℝ, 0 < C_arch ∧
      ∀ {s : ℂ}, σ_lo ≤ s.re → s.re ≤ σ_hi →
        Summable (fun χ : ToricChar ω S hS hS_fin =>
          ‖archTransformFormula s χ‖ *
            (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ) ∧
        (∑' χ : ToricChar ω S hS hS_fin,
          ‖archTransformFormula s χ‖ *
            (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ) ≤
          C_arch * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  classical
  let r_T := toricArchRank ω S hS hS_fin
  let coord := toricCharCoord ω S hS hS_fin
  have hker_fin : (coord.ker : Set (ToricChar ω S hS hS_fin)).Finite :=
    finite_ker_toricCharCoord ω S hS hS_fin
  have : Finite coord.ker := hker_fin.to_subtype
  cases nonempty_fintype coord.ker
  let K_card : ℝ := (Fintype.card coord.ker : ℝ)
  have hK_pos : 0 < K_card := Nat.cast_pos.mpr Fintype.card_pos
  -- Bound card(InfinitePlace E) ≤ [E : ℚ]:
  have hcard_infE : Fintype.card (InfinitePlace E) ≤ Module.finrank ℚ E := by
    have hsum_mult := NumberField.InfinitePlace.sum_mult_eq (K := E)
    have hle : ∑ _w : InfinitePlace E, 1 ≤ ∑ w : InfinitePlace E, w.mult :=
      Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum_mult] at hle
    exact hle
  have hsum_nv : ∑ v : InfinitePlace K, Fintype.card (InfFiber K E v) =
      Fintype.card (InfinitePlace E) := by
    let e_fib : (Σ v : InfinitePlace K, InfFiber K E v) ≃ InfinitePlace E :=
      { toFun := fun ⟨_, w⟩ => w.1
        invFun := fun w => ⟨w.comap (algebraMap K E), ⟨w, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, hw⟩⟩ => by subst hw; rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_congr e_fib, Fintype.card_sigma]
  have hθ_fiber (v : InfinitePlace K) :
      (Fintype.card (InfFiber K E v) : ℝ) * θ ≤ 1 / 4 := by
    have hnv_le : Fintype.card (InfFiber K E v) ≤ Module.finrank ℚ E :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
        (hsum_nv.le.trans hcard_infE)
    have h1 : (Fintype.card (InfFiber K E v) : ℝ) ≤ (Module.finrank ℚ E : ℝ) + 1 := by
      have : (Fintype.card (InfFiber K E v) : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by
        exact_mod_cast hnv_le
      linarith
    calc
      (Fintype.card (InfFiber K E v) : ℝ) * θ ≤ ((Module.finrank ℚ E : ℝ) + 1) * θ :=
        mul_le_mul_of_nonneg_right h1 hθ_pos.le
      _ ≤ 1 / 8 := hθ_le
      _ ≤ 1 / 4 := by norm_num
  choose C_fib hCfib_pos hCfib using fun v : InfinitePlace K =>
    integral_archFiber_rpow_prod (K := K) (E := E) v hθ_pos (hθ_fiber v)
  -- Unit-cube Lipschitz bound on coordFreqMap:
  let M_freq : ℝ := 1 + ∑ k : Fin r_T, ∑ w : InfinitePlace E,
    |coordFreqMap ω S hS hS_fin (Pi.single k 1) w|
  have hMfreq_pos : 1 ≤ M_freq := by
    dsimp only [M_freq]
    have hnn : (0 : ℝ) ≤ ∑ k : Fin r_T, ∑ w : InfinitePlace E,
        |coordFreqMap ω S hS hS_fin (Pi.single k 1) w| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hfreq_diff : ∀ (z : Fin r_T → ℤ) (ξ : Fin r_T → ℝ),
      (∀ k : Fin r_T, ξ k ∈ Set.Ico (z k : ℝ) ((z k : ℝ) + 1)) →
      ∀ w : InfinitePlace E,
        |coordFreqMap ω S hS hS_fin ξ w -
            coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w| ≤ M_freq := by
    intro z ξ hξ w
    have hdiff_decomp : ξ - (fun k => (z k : ℝ)) =
        ∑ k : Fin r_T, (ξ k - (z k : ℝ)) • Pi.single k (1 : ℝ) := by
      funext k
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj.symm, mul_zero])
        (fun h => (h (mem_univ k)).elim), Pi.single_eq_same, mul_one]
    have hmap_sub : coordFreqMap ω S hS hS_fin ξ w -
        coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w =
        coordFreqMap ω S hS hS_fin (ξ - fun k => (z k : ℝ)) w := by
      rw [map_sub]; rfl
    rw [hmap_sub, hdiff_decomp, map_sum]
    simp only [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ k : Fin r_T, |coordFreqMap ω S hS hS_fin ((ξ k - (z k : ℝ)) • Pi.single k 1) w|)
        = ∑ k : Fin r_T, |ξ k - (z k : ℝ)| *
            |coordFreqMap ω S hS hS_fin (Pi.single k 1) w| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      _ ≤ ∑ k : Fin r_T, 1 * |coordFreqMap ω S hS hS_fin (Pi.single k 1) w| := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hk := hξ k
          rw [Set.mem_Ico] at hk
          rw [abs_of_nonneg (by linarith [hk.1])]
          linarith [hk.2]
      _ ≤ M_freq := by
          dsimp only [M_freq]
          have hle_sum : (∑ k : Fin r_T, 1 * |coordFreqMap ω S hS hS_fin (Pi.single k 1) w|) ≤
              ∑ k : Fin r_T, ∑ w' : InfinitePlace E,
                |coordFreqMap ω S hS hS_fin (Pi.single k 1) w'| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [one_mul]
            exact Finset.single_le_sum
              (f := fun w' : InfinitePlace E => |coordFreqMap ω S hS hS_fin (Pi.single k 1) w'|)
              (fun _ _ => abs_nonneg _) (mem_univ w)
          linarith
  -- Constants assembling the upper bound:
  let c₀ : ℝ := min σ_lo 1 / 2
  have hc₀_pos : 0 < c₀ := half_pos (lt_min hσ_lo zero_lt_one)
  let C_num_v (v : InfinitePlace K) : ℝ :=
    (archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
      (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
        (Fintype.card (InfFiber K E v) - 1))) *
      (σ_hi + 1) / (c₀ ^ Fintype.card (InfFiber K E v))
  have hCnum_pos (v : InfinitePlace K) : 0 < C_num_v v := by
    dsimp only [C_num_v]
    have hJ := archChamberJacobian_pos (K := K) (E := E) v
    have hn : (0 : ℝ) < (Fintype.card (InfFiber K E v) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hd : (0 : ℝ) < ((Place.inf (archBasepoint K E v).1).deg : ℝ) :=
      Nat.cast_pos.mpr (Place.inf (archBasepoint K E v).1).deg_pos
    have hσh : 0 < σ_hi + 1 := by linarith
    positivity
  let C_shift : ℝ := ((1 + M_freq) ^ (1 - θ)) ^ Fintype.card (InfinitePlace E)
  have hCshift_pos : 0 < C_shift := by positivity
  let μ_coord : Measure (Fin r_T → ℝ) := Measure.pi fun _ : Fin r_T => (volume : Measure ℝ)
  have : μ_coord.IsAddLeftInvariant := by unfold μ_coord; infer_instance
  have : μ_coord.IsAddHaarMeasure := by
    let B₀ : Set (Fin r_T → ℝ) := Set.univ.pi fun _ : Fin r_T => Set.Icc (-1 : ℝ) 1
    have hcpt : IsCompact B₀ := isCompact_univ_pi fun _ => isCompact_Icc
    have hnhds : B₀ ∈ 𝓝 (0 : Fin r_T → ℝ) := by
      rw [nhds_pi]
      exact Filter.pi_mem_pi Set.finite_univ fun _ _ => Icc_mem_nhds (by norm_num) (by norm_num)
    have hint : (interior B₀).Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr hnhds⟩
    have hvol : μ_coord B₀ = ∏ _k : Fin r_T, (2 : ℝ≥0∞) := by
      unfold μ_coord B₀
      rw [Measure.pi_pi]
      refine Finset.prod_congr rfl fun _ _ => ?_
      rw [Real.volume_Icc]; norm_num
    exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ_coord B₀ hcpt hint
      (by rw [hvol]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num)
      (by rw [hvol]; exact ENNReal.prod_ne_top fun _ _ => by norm_num)
  let e_freq := coordFreqRemEquiv ω S hS hS_fin
  let e_homeo : (Fin r_T → ℝ) ≃ₜ ArchToricSpace K E :=
    { toFun := e_freq
      invFun := e_freq.symm
      left_inv := e_freq.left_inv
      right_inv := e_freq.right_inv
      continuous_toFun :=
        (e_freq : (Fin r_T → ℝ) →ₗ[ℝ] ArchToricSpace K E).continuous_of_finiteDimensional
      continuous_invFun :=
        (e_freq.symm : ArchToricSpace K E →ₗ[ℝ] (Fin r_T → ℝ)).continuous_of_finiteDimensional }
  let e_add_homeo : (Fin r_T → ℝ) ≃ₜ+ ArchToricSpace K E :=
    { e_freq.toAddEquiv, e_homeo with }
  have hemb_coord : MeasurableEmbedding e_homeo := e_homeo.measurableEmbedding
  have : (Measure.map e_homeo μ_coord).IsAddHaarMeasure :=
    e_add_homeo.isAddHaarMeasure_map μ_coord
  let c_haar_nn : NNReal := Measure.addHaarScalarFactor (Measure.map e_homeo μ_coord) (archHaar K E)
  have hc_haar_pos : 0 < (c_haar_nn : ℝ) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Measure.map e_homeo μ_coord) (archHaar K E)
  let C_arch : ℝ :=
    K_card * ((m : ℝ) + 2) ^ θ * C_shift * (c_haar_nn : ℝ) *
      ∏ v : InfinitePlace K, (C_num_v v * C_fib v)
  have hCarch_pos : 0 < C_arch := by
    dsimp only [C_arch]
    have hprod : 0 < ∏ v : InfinitePlace K, (C_num_v v * C_fib v) :=
      Finset.prod_pos fun v _ => mul_pos (hCnum_pos v) (hCfib_pos v)
    positivity
  refine ⟨C_arch, hCarch_pos, fun {s} hs_lo hs_hi => ?_⟩
  let τ : ℝ := -s.im
  have habs_τ : |τ| = |s.im| := abs_neg s.im
  have h1τ_ge1 : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  have h1τ_pos : 0 < 1 + |τ| := zero_lt_one.trans_le h1τ_ge1
  -- Pointwise bound on ‖archTransformFormula s χ‖ * weight(χ)^θ in terms of z = coord χ:
  let latticeTerm (z : Fin r_T → ℤ) : ℝ :=
    ((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
      ∏ v : InfinitePlace K,
        (C_num_v v * (1 + |τ|) *
          ∏ w : InfFiber K E v,
            (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w.1|) ^ (-(1 - θ)))
  have hterm_le (χ : ToricChar ω S hS hS_fin) :
      ‖archTransformFormula s χ‖ *
        (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ ≤
        latticeTerm (coord χ) := by
    -- First bound (2 + |m * s.im| + archNorm)^θ:
    have hweight_base : 2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm ≤
        ((m : ℝ) + 2) * (1 + |τ|) *
          ∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
            (1 + |τ - toricArchFreq χ w.1|) := by
      have hone_le_prod : ∀ (w₀ : InfinitePlace E),
          1 + |τ - toricArchFreq χ w₀| ≤
            ∏ v : InfinitePlace K, ∏ w : InfFiber K E v, (1 + |τ - toricArchFreq χ w.1|) := by
        intro w₀
        let v₀ := w₀.comap (algebraMap K E)
        let wf₀ : InfFiber K E v₀ := ⟨w₀, rfl⟩
        have h1 : 1 + |τ - toricArchFreq χ wf₀.1| ≤
            ∏ w : InfFiber K E v₀, (1 + |τ - toricArchFreq χ w.1|) :=
          single_le_finset_prod_real univ (fun w : InfFiber K E v₀ => 1 + |τ - toricArchFreq χ w.1|)
            (fun w _ => by linarith [abs_nonneg (τ - toricArchFreq χ w.1)]) (mem_univ wf₀)
        have h2 : (∏ w : InfFiber K E v₀, (1 + |τ - toricArchFreq χ w.1|)) ≤
            ∏ v : InfinitePlace K, ∏ w : InfFiber K E v, (1 + |τ - toricArchFreq χ w.1|) :=
          single_le_finset_prod_real univ
            (fun v : InfinitePlace K => ∏ w : InfFiber K E v, (1 + |τ - toricArchFreq χ w.1|))
            (fun v _ => one_le_finset_prod_real univ _
              fun w _ => by linarith [abs_nonneg (τ - toricArchFreq χ w.1)])
            (mem_univ v₀)
        exact h1.trans h2
      obtain ⟨w_max, -, hw_max⟩ := univ.exists_mem_eq_sup' univ_nonempty
        (fun w : InfinitePlace E => |toricArchFreq χ w|)
      have harch_eq : (toSphericalGrossenchar χ).archNorm = |toricArchFreq χ w_max| := hw_max
      have htri : |toricArchFreq χ w_max| ≤ |τ| + |τ - toricArchFreq χ w_max| := by
        have hsum_eq : toricArchFreq χ w_max = τ - (τ - toricArchFreq χ w_max) := by ring
        calc
          |toricArchFreq χ w_max| = |τ - (τ - toricArchFreq χ w_max)| := by rw [← hsum_eq]
          _ ≤ |τ| + |τ - toricArchFreq χ w_max| := abs_sub _ _
      have hm_abs : |(m : ℝ) * s.im| = (m : ℝ) * |τ| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), habs_τ]
      rw [harch_eq, hm_abs]
      have hstep1 : 2 + (m : ℝ) * |τ| + |toricArchFreq χ w_max| ≤
          ((m : ℝ) + 2) * (1 + |τ|) * (1 + |τ - toricArchFreq χ w_max|) := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hτ_nn : 0 ≤ |τ| := abs_nonneg τ
        have hd_nn : 0 ≤ |τ - toricArchFreq χ w_max| := abs_nonneg _
        have hprod1 : 0 ≤ (m : ℝ) * |τ - toricArchFreq χ w_max| := mul_nonneg hm_nn hd_nn
        have hprod2 : 0 ≤ |τ| * |τ - toricArchFreq χ w_max| := mul_nonneg hτ_nn hd_nn
        have hprod3 : 0 ≤ (m : ℝ) * (|τ| * |τ - toricArchFreq χ w_max|) := mul_nonneg hm_nn hprod2
        linarith
      exact hstep1.trans (mul_le_mul_of_nonneg_left (hone_le_prod w_max) (by positivity))
    have hweight_pow : (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ ≤
        ((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
          ∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
            (1 + |τ - toricArchFreq χ w.1|) ^ θ := by
      refine (Real.rpow_le_rpow (by linarith [abs_nonneg ((m : ℝ) * s.im),
        (toSphericalGrossenchar χ).archNorm_nonneg]) hweight_base hθ_pos.le).trans_eq ?_
      have hprod_rpow_inf : ∀ (T : Finset (InfinitePlace K)) (g : InfinitePlace K → ℝ),
          (∀ v ∈ T, 0 ≤ g v) → (∏ v ∈ T, g v) ^ θ = ∏ v ∈ T, (g v) ^ θ := by
        intro T g hg
        induction T using Finset.induction_on with
        | empty => simp [Real.one_rpow]
        | insert a T₀ ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (hg a (Finset.mem_insert_self a T₀))
              (Finset.prod_nonneg fun b hb => hg b (Finset.mem_insert_of_mem hb)),
            ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
      have hprod_rpow_fib : ∀ (v : InfinitePlace K) (T : Finset (InfFiber K E v))
          (g : InfFiber K E v → ℝ),
          (∀ w ∈ T, 0 ≤ g w) → (∏ w ∈ T, g w) ^ θ = ∏ w ∈ T, (g w) ^ θ := by
        intro v T g hg
        induction T using Finset.induction_on with
        | empty => simp [Real.one_rpow]
        | insert a T₀ ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (hg a (Finset.mem_insert_self a T₀))
              (Finset.prod_nonneg fun b hb => hg b (Finset.mem_insert_of_mem hb)),
            ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
      rw [Real.mul_rpow (by positivity)
        (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun w _ =>
          by linarith [abs_nonneg (τ - toricArchFreq χ w.1)]),
        Real.mul_rpow (by positivity) h1τ_pos.le,
        hprod_rpow_inf univ _ (fun v _ => Finset.prod_nonneg fun w _ =>
          by linarith [abs_nonneg (τ - toricArchFreq χ w.1)])]
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      exact hprod_rpow_fib v univ _ fun w _ =>
        by linarith [abs_nonneg (τ - toricArchFreq χ w.1)]
    -- Next bound ‖archTransformFormula s χ‖:
    have hnorm_s : ‖s‖ ≤ (σ_hi + 1) * (1 + |τ|) := by
      have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have hre_pos : 0 < s.re := hσ_lo.trans_le hs_lo
      rw [abs_of_pos hre_pos, ← habs_τ] at h1
      have hσ_nn : 0 < σ_hi := hσ_lo.trans_le hσ_le
      nlinarith [abs_nonneg τ]
    have hden_lb (w : InfinitePlace E) :
        c₀ * (1 + |τ - toricArchFreq χ w|) ≤ ‖s + Complex.I * (toricArchFreq χ w : ℂ)‖ := by
      let z : ℂ := s + Complex.I * (toricArchFreq χ w : ℂ)
      have hz_re : z.re = s.re := by simp [z]
      have hz_im : z.im = -(τ - toricArchFreq χ w) := by simp [z, τ]; ring
      have hre_le : σ_lo ≤ ‖z‖ := by
        have := Complex.abs_re_le_norm z
        rw [hz_re, abs_of_pos (hσ_lo.trans_le hs_lo)] at this
        exact hs_lo.trans this
      have him_le : |τ - toricArchFreq χ w| ≤ ‖z‖ := by
        have := Complex.abs_im_le_norm z
        rwa [hz_im, abs_neg] at this
      have hmin1 : min σ_lo 1 ≤ ‖z‖ := (min_le_left σ_lo 1).trans hre_le
      have hmin2 : (min σ_lo 1) * |τ - toricArchFreq χ w| ≤ ‖z‖ := by
        calc
          (min σ_lo 1) * |τ - toricArchFreq χ w| ≤ 1 * |τ - toricArchFreq χ w| :=
            mul_le_mul_of_nonneg_right (min_le_right σ_lo 1) (abs_nonneg _)
          _ = |τ - toricArchFreq χ w| := one_mul _
          _ ≤ ‖z‖ := him_le
      dsimp only [c₀, z] at hmin1 hmin2 ⊢
      linarith
    have harch_norm : ‖archTransformFormula s χ‖ ≤
        ∏ v : InfinitePlace K,
          (C_num_v v * (1 + |τ|) *
            ∏ w : InfFiber K E v, (1 + |τ - toricArchFreq χ w.1|) ^ (-1 : ℝ)) := by
      unfold archTransformFormula
      rw [norm_prod]
      gcongr with v _
      rw [norm_div, norm_mul, norm_prod, Complex.norm_real]
      have hJ_nn : 0 ≤ archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
          (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
            (Fintype.card (InfFiber K E v) - 1)) := by
        have hJ := (archChamberJacobian_pos (K := K) (E := E) v).le
        positivity
      rw [Real.norm_of_nonneg hJ_nn]
      have hden_prod : c₀ ^ Fintype.card (InfFiber K E v) *
          (∏ w : InfFiber K E v, (1 + |τ - toricArchFreq χ w.1|)) ≤
          ∏ w : InfFiber K E v, ‖s + Complex.I * (toricArchFreq χ w.1 : ℂ)‖ := by
        rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        gcongr with w _
        exact hden_lb w.1
      have hden_pos : 0 < c₀ ^ Fintype.card (InfFiber K E v) *
          (∏ w : InfFiber K E v, (1 + |τ - toricArchFreq χ w.1|)) :=
        mul_pos (pow_pos hc₀_pos _)
          (Finset.prod_pos fun w _ => by linarith [abs_nonneg (τ - toricArchFreq χ w.1)])
      have hdiv1 :
          (archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
            (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
              (Fintype.card (InfFiber K E v) - 1))) * ‖s‖ /
            (∏ w : InfFiber K E v, ‖s + Complex.I * (toricArchFreq χ w.1 : ℂ)‖) ≤
          (archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
            (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
              (Fintype.card (InfFiber K E v) - 1))) * ((σ_hi + 1) * (1 + |τ|)) /
            (c₀ ^ Fintype.card (InfFiber K E v) *
              ∏ w : InfFiber K E v, (1 + |τ - toricArchFreq χ w.1|)) := by
        have hσ_hi_pos : 0 < σ_hi + 1 := by linarith
        refine div_le_div₀ (mul_nonneg hJ_nn (mul_nonneg hσ_hi_pos.le h1τ_pos.le))
          (mul_le_mul_of_nonneg_left hnorm_s hJ_nn) hden_pos hden_prod
      refine hdiv1.trans_eq ?_
      dsimp only [C_num_v]
      simp_rw [Real.rpow_neg_one]
      rw [Finset.prod_inv_distrib]
      ring
    calc
      ‖archTransformFormula s χ‖ *
          (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ
        ≤ (∏ v : InfinitePlace K,
            (C_num_v v * (1 + |τ|) *
              ∏ w : InfFiber K E v, (1 + |τ - toricArchFreq χ w.1|) ^ (-1 : ℝ))) *
          (((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
            ∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
              (1 + |τ - toricArchFreq χ w.1|) ^ θ) :=
          mul_le_mul harch_norm hweight_pow
            (Real.rpow_nonneg (by linarith [abs_nonneg ((m : ℝ) * s.im),
              (toSphericalGrossenchar χ).archNorm_nonneg]) _)
            (Finset.prod_nonneg fun v _ => by
              refine mul_nonneg (mul_nonneg (hCnum_pos v).le h1τ_pos.le)
                (Finset.prod_nonneg fun w _ => Real.rpow_nonneg
                  (by linarith [abs_nonneg (τ - toricArchFreq χ w.1)]) _))
      _ = latticeTerm (coord χ) := by
          dsimp only [latticeTerm]
          have hcoord_freq (w : InfinitePlace E) :
              toricArchFreq χ w = coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w :=
            (coordFreqMap_toricCharCoord χ w).symm
          simp_rw [hcoord_freq]
          have hmerge :
              (∏ v : InfinitePlace K,
                (C_num_v v * (1 + |τ|) *
                  ∏ w : InfFiber K E v,
                    (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1|) ^ (-1 : ℝ))) *
              (∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
                (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1|) ^ θ) =
              ∏ v : InfinitePlace K,
                (C_num_v v * (1 + |τ|) *
                  ∏ w : InfFiber K E v,
                    (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1|) ^ (-(1 - θ))) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [mul_assoc]
            congr 1
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun w _ => ?_
            have hbase_pos : 0 < 1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1| := by
              linarith [abs_nonneg (τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1)]
            rw [← Real.rpow_add hbase_pos]
            congr 1; ring
          calc
            (∏ v : InfinitePlace K,
              (C_num_v v * (1 + |τ|) *
                ∏ w : InfFiber K E v,
                  (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1|) ^ (-1 : ℝ))) *
              (((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
                ∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
                  (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1|) ^ θ) =
              ((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
                ((∏ v : InfinitePlace K,
                  (C_num_v v * (1 + |τ|) *
                    ∏ w : InfFiber K E v,
                      (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1|) ^ (-1 : ℝ))) *
                (∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
                  (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (coord χ k : ℝ)) w.1|) ^ θ)) := by
              ring
            _ = _ := by rw [hmerge]
  -- Unit-cube integral comparison on ℝ^{r_T}:
  let contFunc (ξ : Fin r_T → ℝ) : ℝ :=
    ∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
      (1 + |τ - coordFreqMap ω S hS hS_fin ξ w.1|) ^ (-(1 - θ))
  let archFunc (y : ArchToricSpace K E) : ℝ :=
    ∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
      (1 + |τ - extendZeroSum (y v) w|) ^ (-(1 - θ))
  have hcont_eq_arch : contFunc = archFunc ∘ e_homeo := by
    funext ξ
    dsimp only [contFunc, archFunc, Function.comp_apply]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w _ => ?_
    change (1 + |τ - coordFreqMap ω S hS hS_fin ξ w.1|) ^ (-(1 - θ)) =
      (1 + |τ - extendZeroSum (e_freq ξ v) w|) ^ (-(1 - θ))
    rw [extendZeroSum_coordFreqRemEquiv]
  have harch_int : Integrable archFunc (archHaar K E) ∧
      (∫ y : ArchToricSpace K E, archFunc y ∂(archHaar K E)) ≤
        ∏ v : InfinitePlace K,
          (C_fib v * (1 + |τ|) ^ (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ))) := by
    let fibF (v : InfinitePlace K) (y : ArchToricFiber K E v) : ℝ :=
      ∏ w : InfFiber K E v, (1 + |τ - extendZeroSum y w|) ^ (-(1 - θ))
    have harch_eq : archFunc = fun y : ArchToricSpace K E => ∏ v : InfinitePlace K, fibF v (y v) :=
      rfl
    have haar_eq : archHaar K E = Measure.pi (fun v : InfinitePlace K => archFiberHaar K E v) := rfl
    rw [harch_eq, haar_eq]
    refine ⟨Integrable.fintype_prod_dep (f := fibF)
      (μ := fun v => archFiberHaar K E v) (fun v => (hCfib v τ).1), ?_⟩
    rw [integral_fintype_prod_eq_prod]
    exact finset_prod_le_prod_real univ _ _
      (fun v _ => integral_nonneg fun y => Finset.prod_nonneg fun w _ =>
        Real.rpow_nonneg (by linarith [abs_nonneg (τ - extendZeroSum y w)]) _)
      (fun v _ => (hCfib v τ).2)
  have hmap_coord : Measure.map e_homeo μ_coord = (c_haar_nn : ℝ≥0∞) • (archHaar K E) :=
    Measure.isAddLeftInvariant_eq_smul (Measure.map e_homeo μ_coord) (archHaar K E)
  have hcont_int : Integrable contFunc μ_coord := by
    rw [hcont_eq_arch, ← hemb_coord.integrable_map_iff, hmap_coord]
    exact harch_int.1.smul_measure ENNReal.coe_ne_top
  have hcont_nonneg (ξ : Fin r_T → ℝ) : 0 ≤ contFunc ξ :=
    Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun w _ =>
      Real.rpow_nonneg (by linarith [abs_nonneg (τ - coordFreqMap ω S hS hS_fin ξ w.1)]) _
  have hcont_val_le : (∫ ξ : Fin r_T → ℝ, contFunc ξ ∂μ_coord) ≤
      (c_haar_nn : ℝ) *
        ∏ v : InfinitePlace K,
          (C_fib v * (1 + |τ|) ^ (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ))) := by
    have heq : (∫ ξ : Fin r_T → ℝ, contFunc ξ ∂μ_coord) =
        (c_haar_nn : ℝ) * ∫ y : ArchToricSpace K E, archFunc y ∂(archHaar K E) := by
      rw [hcont_eq_arch]
      change (∫ ξ, archFunc (e_homeo ξ) ∂μ_coord) = _
      rw [← hemb_coord.integral_map archFunc, hmap_coord, integral_smul_measure,
        ENNReal.coe_toReal, smul_eq_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_left harch_int.2 hc_haar_pos.le
  -- Bound each discrete point z : Fin r_T → ℤ by C_shift * ∫_{cube z} contFunc:
  let cube (z : Fin r_T → ℤ) : Set (Fin r_T → ℝ) :=
    Set.univ.pi fun k : Fin r_T => Set.Ico (z k : ℝ) ((z k : ℝ) + 1)
  have hcube_meas (z : Fin r_T → ℤ) : MeasurableSet (cube z) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcube_vol (z : Fin r_T → ℤ) : μ_coord.real (cube z) = 1 := by
    dsimp only [Measure.real, μ_coord, cube]
    rw [Measure.pi_pi]
    have h1 : (∏ k : Fin r_T, volume (Set.Ico (z k : ℝ) ((z k : ℝ) + 1))) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]
    rw [h1, ENNReal.toReal_one]
  have hcube_disj : Pairwise (Disjoint on cube) := by
    intro z₁ z₂ hne
    refine Set.disjoint_left.mpr fun ξ h1 h2 => hne ?_
    funext k
    have hk1 := h1 k (Set.mem_univ _)
    have hk2 := h2 k (Set.mem_univ _)
    have hfloor1 : ⌊ξ k⌋ = z₁ k := Int.floor_eq_iff.mpr hk1
    have hfloor2 : ⌊ξ k⌋ = z₂ k := Int.floor_eq_iff.mpr hk2
    exact hfloor1.symm.trans hfloor2
  let basePointVal (z : Fin r_T → ℤ) : ℝ :=
    ∏ v : InfinitePlace K, ∏ w : InfFiber K E v,
      (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w.1|) ^ (-(1 - θ))
  have hbase_le_cube (z : Fin r_T → ℤ) :
      basePointVal z ≤ C_shift * ∫ ξ in cube z, contFunc ξ ∂μ_coord := by
    have hpw : ∀ ξ ∈ cube z, basePointVal z ≤ C_shift * contFunc ξ := by
      intro ξ hξ
      have hdiff := hfreq_diff z ξ (fun k => hξ k (Set.mem_univ _))
      have hfactor_le (w : InfinitePlace E) :
          (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w|) ^ (-(1 - θ)) ≤
            ((1 + M_freq) ^ (1 - θ)) *
              (1 + |τ - coordFreqMap ω S hS hS_fin ξ w|) ^ (-(1 - θ)) := by
        have htri : 1 + |τ - coordFreqMap ω S hS hS_fin ξ w| ≤
            (1 + M_freq) * (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w|) := by
          have hsub : |τ - coordFreqMap ω S hS hS_fin ξ w| ≤
              |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w| + M_freq := by
            have h1 := abs_sub_le (τ - coordFreqMap ω S hS hS_fin ξ w)
              (τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w) 0
            simp only [sub_zero] at h1
            have h2 : |(τ - coordFreqMap ω S hS hS_fin ξ w) -
                (τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w)| =
                |coordFreqMap ω S hS hS_fin ξ w -
                  coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w| := by
              rw [show (τ - coordFreqMap ω S hS hS_fin ξ w) -
                  (τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w) =
                -(coordFreqMap ω S hS hS_fin ξ w -
                  coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w) by ring, abs_neg]
            rw [h2] at h1
            linarith [hdiff w]
          have hM_nn : 0 ≤ M_freq := by linarith
          have hA_nn : 0 ≤ |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w| := abs_nonneg _
          nlinarith
        have h1mθ : 0 < 1 - θ := by
          have : θ ≤ 1 / 8 := by
            have hfin_nn : (0 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := Nat.cast_nonneg _
            have h1 : 1 * θ ≤ ((Module.finrank ℚ E : ℝ) + 1) * θ :=
              mul_le_mul_of_nonneg_right (by linarith) hθ_pos.le
            linarith
          linarith
        have hpos_ξ : 0 < 1 + |τ - coordFreqMap ω S hS hS_fin ξ w| :=
          by linarith [abs_nonneg (τ - coordFreqMap ω S hS hS_fin ξ w)]
        have hpos_z : 0 < 1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w| :=
          by linarith [abs_nonneg (τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w)]
        have hrpow_le : (1 + |τ - coordFreqMap ω S hS hS_fin ξ w|) ^ (1 - θ) ≤
            ((1 + M_freq) ^ (1 - θ)) *
              (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w|) ^ (1 - θ) := by
          refine (Real.rpow_le_rpow hpos_ξ.le htri h1mθ.le).trans_eq ?_
          exact Real.mul_rpow (by linarith) hpos_z.le
        rw [Real.rpow_neg hpos_z.le, Real.rpow_neg hpos_ξ.le]
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos hpos_ξ _) hrpow_le
        rw [mul_inv, mul_comm ((1 + M_freq) ^ (1 - θ))⁻¹ _] at hinv
        have hM_pos : 0 < (1 + M_freq) ^ (1 - θ) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hinv2 := (mul_inv_le_iff₀ hM_pos).mp hinv
        rwa [mul_comm] at hinv2
      have hprod_le :
          basePointVal z ≤
            (∏ v : InfinitePlace K, ∏ _w : InfFiber K E v, ((1 + M_freq) ^ (1 - θ))) *
              contFunc ξ := by
        have hbase_nn (w : InfinitePlace E) :
            0 ≤ (1 + |τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w|) ^ (-(1 - θ)) := by
          have ha := abs_nonneg (τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w)
          exact Real.rpow_nonneg (by linarith) _
        dsimp only [basePointVal, contFunc]
        rw [← Finset.prod_mul_distrib]
        refine finset_prod_le_prod_real univ _ _
          (fun _ _ => Finset.prod_nonneg fun w _ => hbase_nn w.1)
          fun v _ => ?_
        rw [← Finset.prod_mul_distrib]
        exact finset_prod_le_prod_real univ _ _
          (fun w _ => hbase_nn w.1)
          fun w _ => hfactor_le w.1
      refine hprod_le.trans_eq ?_
      congr 1
      dsimp only [C_shift]
      simp only [Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum, hsum_nv]
    have hcube_fin : μ_coord (cube z) < ⊤ := by
      dsimp only [μ_coord, cube]
      rw [Measure.pi_pi]
      have h1 : (∏ k : Fin r_T, volume (Set.Ico (z k : ℝ) ((z k : ℝ) + 1))) = 1 := by
        refine Finset.prod_eq_one fun k _ => ?_
        rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]
      rw [h1]; exact ENNReal.one_lt_top
    have hint_c : IntegrableOn (fun _ : Fin r_T → ℝ => basePointVal z) (cube z) μ_coord := by
      have : IsFiniteMeasure (μ_coord.restrict (cube z)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hcube_fin⟩
      exact integrable_const (basePointVal z)
    calc
      basePointVal z = 1 * basePointVal z := (one_mul _).symm
      _ = (μ_coord.real (cube z)) * basePointVal z := by rw [hcube_vol z]
      _ = ∫ _ξ in cube z, basePointVal z ∂μ_coord := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ξ in cube z, C_shift * contFunc ξ ∂μ_coord :=
        setIntegral_mono_on hint_c ((hcont_int.const_mul C_shift).integrableOn) (hcube_meas z) hpw
      _ = C_shift * ∫ ξ in cube z, contFunc ξ ∂μ_coord := integral_const_mul _ _
  -- Finite partial sums of basePointVal over Finset (Fin r_T → ℤ):
  have hfinset_base (A : Finset (Fin r_T → ℤ)) :
      ∑ z ∈ A, basePointVal z ≤
        C_shift * (c_haar_nn : ℝ) *
          ∏ v : InfinitePlace K,
            (C_fib v * (1 + |τ|) ^ (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ))) := by
    calc
      ∑ z ∈ A, basePointVal z ≤ ∑ z ∈ A, C_shift * ∫ ξ in cube z, contFunc ξ ∂μ_coord :=
        Finset.sum_le_sum fun z _ => hbase_le_cube z
      _ = C_shift * ∑ z ∈ A, ∫ ξ in cube z, contFunc ξ ∂μ_coord := (Finset.mul_sum _ _ _).symm
      _ = C_shift * ∫ ξ in (⋃ z ∈ A, cube z), contFunc ξ ∂μ_coord := by
        congr 1
        symm
        exact integral_biUnion_finset A (fun z _ => hcube_meas z)
          (fun z₁ _ z₂ _ hne => hcube_disj hne) (fun z _ => hcont_int.integrableOn)
      _ ≤ C_shift * ∫ ξ : Fin r_T → ℝ, contFunc ξ ∂μ_coord := by
        refine mul_le_mul_of_nonneg_left ?_ hCshift_pos.le
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set hcont_int.integrableOn (.of_forall hcont_nonneg)
          (Set.subset_univ _).eventuallyLE
      _ ≤ C_shift * ((c_haar_nn : ℝ) *
          ∏ v : InfinitePlace K,
            (C_fib v * (1 + |τ|) ^ (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ)))) :=
        mul_le_mul_of_nonneg_left hcont_val_le hCshift_pos.le
      _ = _ := by ring
  -- Now bound any finite partial sum over B : Finset (ToricChar ω S hS hS_fin):
  let charTerm (χ : ToricChar ω S hS hS_fin) : ℝ :=
    ‖archTransformFormula s χ‖ *
      (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ
  have hcharTerm_nn (χ : ToricChar ω S hS hS_fin) : 0 ≤ charTerm χ :=
    mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by linarith [abs_nonneg ((m : ℝ) * s.im),
        (toSphericalGrossenchar χ).archNorm_nonneg]) _)
  have hfiber_card_le (B : Finset (ToricChar ω S hS hS_fin)) (z : Fin r_T → ℤ) :
      ((B.filter (fun χ => coord χ = z)).card : ℝ) ≤ K_card := by
    by_cases hne : (B.filter (fun χ => coord χ = z)).Nonempty
    · obtain ⟨χ₀, hχ₀⟩ := hne
      have hχ₀_eq : coord χ₀ = z := (Finset.mem_filter.mp hχ₀).2
      let toKer (χ : {χ // χ ∈ B.filter (fun χ => coord χ = z)}) : coord.ker :=
        ⟨χ.1 - χ₀, by
          rw [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp χ.2).2, hχ₀_eq, sub_self]⟩
      have htoKer_inj : Function.Injective toKer := by
        intro a b h
        apply Subtype.ext
        have : a.1 - χ₀ = b.1 - χ₀ := congrArg Subtype.val h
        exact sub_left_inj.mp this
      have hle_nat : (B.filter (fun χ => coord χ = z)).card ≤ Fintype.card coord.ker := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective toKer htoKer_inj
      dsimp only [K_card]
      exact_mod_cast hle_nat
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact hK_pos.le
  have hfinset_char (B : Finset (ToricChar ω S hS hS_fin)) :
      ∑ χ ∈ B, charTerm χ ≤ C_arch * (1 + |τ|) ^ (1 / 4 : ℝ) := by
    have hCnum_prod_pos : 0 < ∏ v : InfinitePlace K, C_num_v v :=
      Finset.prod_pos fun v _ => hCnum_pos v
    have hlat_c_pos :
        0 < ((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
          (∏ v : InfinitePlace K, C_num_v v) *
          ((1 + |τ|) ^ Fintype.card (InfinitePlace K)) :=
      mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) hCnum_prod_pos) (by positivity)
    have hlat_eq (z : Fin r_T → ℤ) :
        latticeTerm z =
          (((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
            (∏ v : InfinitePlace K, C_num_v v) *
            ((1 + |τ|) ^ Fintype.card (InfinitePlace K))) * basePointVal z := by
      dsimp only [latticeTerm, basePointVal]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      ring
    have hlat_nn (z : Fin r_T → ℤ) : 0 ≤ latticeTerm z := by
      rw [hlat_eq]
      refine mul_nonneg hlat_c_pos.le
        (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun w _ => ?_)
      have ha := abs_nonneg (τ - coordFreqMap ω S hS hS_fin (fun k => (z k : ℝ)) w.1)
      exact Real.rpow_nonneg (by linarith) _
    let A : Finset (Fin r_T → ℤ) := B.image coord
    have hsum_B : ∑ χ ∈ B, charTerm χ ≤ K_card * ∑ z ∈ A, latticeTerm z := by
      calc
        ∑ χ ∈ B, charTerm χ ≤ ∑ χ ∈ B, latticeTerm (coord χ) :=
          Finset.sum_le_sum fun χ _ => hterm_le χ
        _ = ∑ z ∈ A, ∑ χ ∈ B.filter (fun χ => coord χ = z), latticeTerm (coord χ) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun χ hχ => Finset.mem_image_of_mem coord hχ)]
        _ = ∑ z ∈ A, ((B.filter (fun χ => coord χ = z)).card : ℝ) * latticeTerm z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have h1 : (∑ χ ∈ B.filter (fun χ => coord χ = z), latticeTerm (coord χ)) =
              ∑ _χ ∈ B.filter (fun χ => coord χ = z), latticeTerm z :=
            Finset.sum_congr rfl fun χ hχ => by rw [(Finset.mem_filter.mp hχ).2]
          rw [h1, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ A, K_card * latticeTerm z :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hfiber_card_le B z) (hlat_nn z)
        _ = K_card * ∑ z ∈ A, latticeTerm z := (Finset.mul_sum _ _ _).symm
    simp_rw [hlat_eq] at hsum_B
    rw [← Finset.mul_sum] at hsum_B
    have hstep2 : K_card * ((((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
        (∏ v : InfinitePlace K, C_num_v v) *
        ((1 + |τ|) ^ Fintype.card (InfinitePlace K))) * ∑ z ∈ A, basePointVal z) ≤
        K_card * ((((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
        (∏ v : InfinitePlace K, C_num_v v) *
        ((1 + |τ|) ^ Fintype.card (InfinitePlace K))) *
          (C_shift * (c_haar_nn : ℝ) *
            ∏ v : InfinitePlace K,
              (C_fib v * (1 + |τ|) ^ (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ))))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hfinset_base A) hlat_c_pos.le) hK_pos.le
    -- Combine the powers of (1 + |τ|):
    have hpow_prod :
        (∏ v : InfinitePlace K,
          (C_fib v * (1 + |τ|) ^ (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ)))) =
        (∏ v : InfinitePlace K, C_fib v) *
          (1 + |τ|) ^ (∑ v : InfinitePlace K,
            (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ))) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      have hrpow_finset : ∀ (T : Finset (InfinitePlace K)) (g : InfinitePlace K → ℝ),
          (∏ v ∈ T, (1 + |τ|) ^ (g v)) = (1 + |τ|) ^ (∑ v ∈ T, g v) := by
        intro T g
        induction T using Finset.induction_on with
        | empty => simp
        | insert v₀ T₀ hv₀ ih =>
          rw [Finset.prod_insert hv₀, Finset.sum_insert hv₀, ih, Real.rpow_add h1τ_pos]
      exact hrpow_finset univ _
    rw [hpow_prod] at hstep2
    have hsum_exp :
        θ + (Fintype.card (InfinitePlace K) : ℝ) +
          (∑ v : InfinitePlace K, (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ))) =
        ((Fintype.card (InfinitePlace E) : ℝ) + 1) * θ := by
      simp_rw [neg_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have hnv_cast : (∑ v : InfinitePlace K, (Fintype.card (InfFiber K E v) : ℝ)) =
          (Fintype.card (InfinitePlace E) : ℝ) := by exact_mod_cast hsum_nv
      rw [hnv_cast]
      ring
    have htot_pow :
        (1 + |τ|) ^ θ * ((1 + |τ|) ^ Fintype.card (InfinitePlace K)) *
          (1 + |τ|) ^ (∑ v : InfinitePlace K,
            (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ))) =
        (1 + |τ|) ^ (((Fintype.card (InfinitePlace E) : ℝ) + 1) * θ) := by
      rw [← Real.rpow_natCast (1 + |τ|) (Fintype.card (InfinitePlace K)),
        ← Real.rpow_add h1τ_pos, ← Real.rpow_add h1τ_pos, hsum_exp]
    have hexp_le_quarter : ((Fintype.card (InfinitePlace E) : ℝ) + 1) * θ ≤ 1 / 4 := by
      have h1 : (Fintype.card (InfinitePlace E) : ℝ) + 1 ≤ (Module.finrank ℚ E : ℝ) + 1 := by
        have : (Fintype.card (InfinitePlace E) : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by
          exact_mod_cast hcard_infE
        linarith
      calc
        ((Fintype.card (InfinitePlace E) : ℝ) + 1) * θ ≤ ((Module.finrank ℚ E : ℝ) + 1) * θ :=
          mul_le_mul_of_nonneg_right h1 hθ_pos.le
        _ ≤ 1 / 8 := hθ_le
        _ ≤ 1 / 4 := by norm_num
    have hrpow_quarter :
        (1 + |τ|) ^ (((Fintype.card (InfinitePlace E) : ℝ) + 1) * θ) ≤
          (1 + |τ|) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1τ_ge1 hexp_le_quarter
    have hCarch_eq :
        K_card * ((m : ℝ) + 2) ^ θ * C_shift * (c_haar_nn : ℝ) *
          (∏ v : InfinitePlace K, C_num_v v) * (∏ v : InfinitePlace K, C_fib v) = C_arch := by
      dsimp only [C_arch]
      rw [Finset.prod_mul_distrib]
      ring
    refine (hsum_B.trans hstep2).trans ?_
    calc
      K_card * ((((m : ℝ) + 2) ^ θ * (1 + |τ|) ^ θ *
        (∏ v : InfinitePlace K, C_num_v v) *
        ((1 + |τ|) ^ Fintype.card (InfinitePlace K))) *
          (C_shift * (c_haar_nn : ℝ) *
            ((∏ v : InfinitePlace K, C_fib v) *
              (1 + |τ|) ^ (∑ v : InfinitePlace K,
                (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ)))))) =
        (K_card * ((m : ℝ) + 2) ^ θ * C_shift * (c_haar_nn : ℝ) *
          (∏ v : InfinitePlace K, C_num_v v) * (∏ v : InfinitePlace K, C_fib v)) *
        ((1 + |τ|) ^ θ * ((1 + |τ|) ^ Fintype.card (InfinitePlace K)) *
          (1 + |τ|) ^ (∑ v : InfinitePlace K,
            (-(1 - (Fintype.card (InfFiber K E v) : ℝ) * θ)))) := by ring
      _ = C_arch * (1 + |τ|) ^ (((Fintype.card (InfinitePlace E) : ℝ) + 1) * θ) := by
        rw [hCarch_eq, htot_pow]
      _ ≤ C_arch * (1 + |τ|) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hrpow_quarter hCarch_pos.le
  have hsum : Summable charTerm := summable_of_sum_le hcharTerm_nn hfinset_char
  have htsum_le : ∑' χ, charTerm χ ≤ C_arch * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    rw [← habs_τ]
    exact hsum.tsum_le_of_sum_le hfinset_char
  exact ⟨hsum, htsum_le⟩

end ArchimedeanWeylChamber

section FinitePlaceMackeyEuler

/-! ### Global-to-local `DFinsupp` Euler factorization -/

private lemma dfinsupp_prod_support_eq_of_subset {α : Type*} [DecidableEq α] {A : α → Type*}
    [∀ v, AddGroup (A v)] [∀ (v : α) (x : A v), Decidable (x ≠ 0)]
    {M : Type*} [CommMonoid M]
    (φ : ∀ v, A v → M) (h0 : ∀ v, φ v 0 = 1)
    {T : Finset α} {d : Π₀ v, A v} (hd : d.support ⊆ T) :
    ∏ v ∈ d.support, φ v (d v) = ∏ v ∈ T, φ v (d v) := by
  refine Finset.prod_subset hd fun v _ hv => ?_
  have hdv : d v = 0 := by
    by_contra hne
    exact hv (DFinsupp.mem_support_iff.mpr hne)
  rw [hdv, h0]

private def dfinsuppInsertSupportEquiv {α : Type*} [DecidableEq α] {A : α → Type*}
    [∀ v, AddGroup (A v)] [∀ (v : α) (x : A v), Decidable (x ≠ 0)]
    {v₀ : α} {T₀ : Finset α} (hv₀ : v₀ ∉ T₀) :
    (A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀}) ≃
      {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀} where
  toFun p :=
    ⟨p.2.1 + DFinsupp.single v₀ p.1, fun v hv => by
      rw [DFinsupp.mem_support_iff, DFinsupp.add_apply] at hv
      by_cases h : v = v₀
      · rw [h]; exact Finset.mem_insert_self v₀ T₀
      · have h0_single : DFinsupp.single v₀ p.1 v = 0 :=
          DFinsupp.single_eq_of_ne h
        rw [h0_single, add_zero] at hv
        exact Finset.mem_insert_of_mem (p.2.2 (DFinsupp.mem_support_iff.mpr hv))⟩
  invFun d :=
    (d.1 v₀,
     ⟨d.1 - DFinsupp.single v₀ (d.1 v₀), fun v hv => by
        rw [DFinsupp.mem_support_iff, DFinsupp.sub_apply] at hv
        by_cases h : v = v₀
        · rw [h] at hv; simp at hv
        · have h0_single : DFinsupp.single v₀ (d.1 v₀) v = 0 :=
            DFinsupp.single_eq_of_ne h
          rw [h0_single, sub_zero] at hv
          have hmem := d.2 (DFinsupp.mem_support_iff.mpr hv)
          exact Finset.mem_of_mem_insert_of_ne hmem h⟩)
  left_inv := fun ⟨q₀, d₀⟩ => by
    have hd₀_v₀ : d₀.1 v₀ = 0 := by
      by_contra hne
      exact hv₀ (d₀.2 (DFinsupp.mem_support_iff.mpr hne))
    have hfst : (d₀.1 + DFinsupp.single v₀ q₀) v₀ = q₀ := by
      rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hd₀_v₀, zero_add]
    ext
    · exact hfst
    · rename_i v
      dsimp only
      rw [hfst, add_sub_cancel_right]
  right_inv d := by
    apply Subtype.ext
    dsimp only
    exact sub_add_cancel _ _

private lemma summable_and_tsum_dfinsupp_finset {α : Type*} [DecidableEq α] {A : α → Type*}
    [∀ v, AddGroup (A v)] [∀ (v : α) (x : A v), Decidable (x ≠ 0)]
    (φ : ∀ v, A v → ℂ) (h_loc : ∀ v, Summable (fun q : A v => ‖φ v q‖))
    (T : Finset α) :
    Summable (fun d : {d : Π₀ v, A v // d.support ⊆ T} => ∏ v ∈ T, ‖φ v (d.1 v)‖) ∧
      (∑' d : {d : Π₀ v, A v // d.support ⊆ T}, ∏ v ∈ T, ‖φ v (d.1 v)‖) =
        ∏ v ∈ T, (∑' q : A v, ‖φ v q‖) ∧
      Summable (fun d : {d : Π₀ v, A v // d.support ⊆ T} => ∏ v ∈ T, φ v (d.1 v)) ∧
      (∑' d : {d : Π₀ v, A v // d.support ⊆ T}, ∏ v ∈ T, φ v (d.1 v)) =
        ∏ v ∈ T, (∑' q : A v, φ v q) := by
  induction T using Finset.induction_on with
  | empty =>
    have huniq : Unique {d : Π₀ v, A v // d.support ⊆ (∅ : Finset α)} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨d, hd⟩ => Subtype.ext <| by
          ext v
          by_contra hne
          exact Finset.notMem_empty v (hd (DFinsupp.mem_support_iff.mpr hne)) }
    refine ⟨hasSum_fintype _ |>.summable, ?_, hasSum_fintype _ |>.summable, ?_⟩
    · rw [tsum_fintype]; simp
    · rw [tsum_fintype]; simp
  | insert v₀ T₀ hv₀ ih =>
    obtain ⟨hsum_norm, htsum_norm, hsum_c, htsum_c⟩ := ih
    let e := dfinsuppInsertSupportEquiv (A := A) hv₀
    have hprod_split_c : ∀ p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀},
        (∏ v ∈ insert v₀ T₀, φ v ((e p).1 v)) =
          φ v₀ p.1 * ∏ v ∈ T₀, φ v (p.2.1 v) := by
      rintro ⟨q₀, d₀⟩
      rw [Finset.prod_insert hv₀]
      have hd₀_v₀ : d₀.1 v₀ = 0 := by
        by_contra hne
        exact hv₀ (d₀.2 (DFinsupp.mem_support_iff.mpr hne))
      congr 1
      · change φ v₀ ((d₀.1 + DFinsupp.single v₀ q₀) v₀) = φ v₀ q₀
        rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hd₀_v₀, zero_add]
      · refine Finset.prod_congr rfl fun v hv => ?_
        have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hv)
        have h0_s : DFinsupp.single v₀ q₀ v = 0 := DFinsupp.single_eq_of_ne hne
        change φ v (d₀.1 v + DFinsupp.single v₀ q₀ v) = φ v (d₀.1 v)
        rw [h0_s, add_zero]
    have hprod_split_n : ∀ p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀},
        (∏ v ∈ insert v₀ T₀, ‖φ v ((e p).1 v)‖) =
          ‖φ v₀ p.1‖ * ∏ v ∈ T₀, ‖φ v (p.2.1 v)‖ := by
      intro p
      rw [← Complex.norm_prod, hprod_split_c p, norm_mul, Complex.norm_prod]
    let fn0 (q : A v₀) : ℝ := ‖φ v₀ q‖
    let gn (d : {d : Π₀ v, A v // d.support ⊆ T₀}) : ℝ := ∏ v ∈ T₀, ‖φ v (d.1 v)‖
    have hfn0_norm : Summable (fun q : A v₀ => ‖fn0 q‖) := by
      refine (h_loc v₀).congr fun q => ?_
      exact (Real.norm_of_nonneg (norm_nonneg _)).symm
    have hgn_norm : Summable (fun d : {d : Π₀ v, A v // d.support ⊆ T₀} => ‖gn d‖) := by
      refine hsum_norm.congr fun d => ?_
      exact (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)).symm
    have hmul_norm_prod : Summable (fun p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀} =>
        fn0 p.1 * gn p.2) :=
      summable_mul_of_summable_norm (R := ℝ) hfn0_norm hgn_norm
    have hsum_norm' : Summable (fun d : {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀} =>
        ∏ v ∈ insert v₀ T₀, ‖φ v (d.1 v)‖) := by
      rw [← e.summable_iff]
      exact hmul_norm_prod.congr fun p => (hprod_split_n p).symm
    have htsum_norm' : (∑' d : {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀},
        ∏ v ∈ insert v₀ T₀, ‖φ v (d.1 v)‖) =
        ∏ v ∈ insert v₀ T₀, (∑' q : A v, ‖φ v q‖) := by
      rw [← e.tsum_eq]
      change (∑' p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀},
        ∏ v ∈ insert v₀ T₀, ‖φ v ((e p).1 v)‖) = _
      simp_rw [hprod_split_n]
      have hmul_eq := tsum_mul_tsum_of_summable_norm (R := ℝ) hfn0_norm hgn_norm
      dsimp only [fn0, gn] at hmul_eq
      rw [← hmul_eq, htsum_norm, Finset.prod_insert hv₀]
    let fc0 (q : A v₀) : ℂ := φ v₀ q
    let gc (d : {d : Π₀ v, A v // d.support ⊆ T₀}) : ℂ := ∏ v ∈ T₀, φ v (d.1 v)
    have hfc0_norm : Summable (fun q : A v₀ => ‖fc0 q‖) := h_loc v₀
    have hgc_norm : Summable (fun d : {d : Π₀ v, A v // d.support ⊆ T₀} => ‖gc d‖) := by
      refine hsum_norm.congr fun d => ?_
      exact (Complex.norm_prod T₀ (fun v => φ v (d.1 v))).symm
    have hmul_c_prod : Summable (fun p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀} =>
        fc0 p.1 * gc p.2) :=
      summable_mul_of_summable_norm (R := ℂ) hfc0_norm hgc_norm
    have hsum_c' : Summable (fun d : {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀} =>
        ∏ v ∈ insert v₀ T₀, φ v (d.1 v)) := by
      rw [← e.summable_iff]
      exact hmul_c_prod.congr fun p => (hprod_split_c p).symm
    have htsum_c' : (∑' d : {d : Π₀ v, A v // d.support ⊆ insert v₀ T₀},
        ∏ v ∈ insert v₀ T₀, φ v (d.1 v)) =
        ∏ v ∈ insert v₀ T₀, (∑' q : A v, φ v q) := by
      rw [← e.tsum_eq]
      change (∑' p : A v₀ × {d : Π₀ v, A v // d.support ⊆ T₀},
        ∏ v ∈ insert v₀ T₀, φ v ((e p).1 v)) = _
      simp_rw [hprod_split_c]
      have hmul_eq := tsum_mul_tsum_of_summable_norm (R := ℂ) hfc0_norm hgc_norm
      dsimp only [fc0, gc] at hmul_eq
      rw [← hmul_eq, htsum_c, Finset.prod_insert hv₀]
    exact ⟨hsum_norm', htsum_norm', hsum_c', htsum_c'⟩

/-- Global-to-local Euler product factorization over a direct sum `Π₀ v : α, A v` of discrete
groups under local norm-summability and summable nonzero tails. -/
lemma hasProd_dfinsupp_prod {α : Type*} [DecidableEq α] {A : α → Type*} [∀ v, AddGroup (A v)]
    [∀ (v : α) (x : A v), Decidable (x ≠ 0)]
    (φ : ∀ v, A v → ℂ) (h0 : ∀ v, φ v 0 = 1)
    (h_loc : ∀ v, Summable (fun q : A v => ‖φ v q‖))
    (h_tail : Summable (fun v : α => ∑' q : {q : A v // q ≠ 0}, ‖φ v q.1‖)) :
    let Φ : (Π₀ v, A v) → ℂ := fun d => ∏ v ∈ d.support, φ v (d v)
    Summable (fun d => ‖Φ d‖) ∧
      Summable Φ ∧
      HasProd (fun v : α => ∑' q : A v, φ v q) (∑' d : Π₀ v, A v, Φ d) := by
  intro Φ
  let R (v : α) : ℝ := ∑' q : {q : A v // q ≠ 0}, ‖φ v q.1‖
  have hR_nn : ∀ v, 0 ≤ R v := fun v => tsum_nonneg fun _ => norm_nonneg _
  have hloc_split : ∀ v : α, (∑' q : A v, ‖φ v q‖) = 1 + R v := by
    intro v
    have hsplit := Summable.tsum_subtype_add_tsum_subtype_compl (h_loc v) ({0} : Set (A v))
    have h0_sub : (∑' q : ({0} : Set (A v)), ‖φ v q.1‖) = 1 := by
      let e0 : Unit ≃ ({0} : Set (A v)) :=
        { toFun := fun _ => ⟨0, rfl⟩
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun ⟨x, hx⟩ => Subtype.ext hx.symm }
      rw [← e0.tsum_eq, tsum_fintype]
      simp [e0, h0 v]
    rw [h0_sub] at hsplit
    exact hsplit.symm
  have hfin_bound : ∀ F : Finset (Π₀ v, A v),
      ∑ d ∈ F, ‖Φ d‖ ≤ Real.exp (∑' v : α, R v) := by
    intro F
    let T : Finset α := F.biUnion DFinsupp.support
    have hsubT : ∀ d ∈ F, d.support ⊆ T :=
      fun d hd => Finset.subset_biUnion_of_mem DFinsupp.support hd
    let embF : F → {d : Π₀ v, A v // d.support ⊆ T} := fun d =>
      ⟨d.1, hsubT d.1 d.2⟩
    have hembF_inj : Function.Injective embF := by
      intro a b h
      have hval : a.1 = b.1 := congrArg (fun z : {d : Π₀ v, A v // d.support ⊆ T} => z.1) h
      exact Subtype.ext hval
    obtain ⟨hpi_sum, hpi_tsum, -, -⟩ := summable_and_tsum_dfinsupp_finset φ h_loc T
    have hsum_F_eq : ∑ d ∈ F, ‖Φ d‖ =
        ∑ d : F, ∏ v ∈ T, ‖φ v ((embF d).1 v)‖ := by
      rw [← Finset.sum_coe_sort F (fun d => ‖Φ d‖)]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [Φ, embF]
      rw [dfinsupp_prod_support_eq_of_subset φ h0 (hsubT d.1 d.2), Complex.norm_prod]
    rw [hsum_F_eq]
    have hle_pi : (∑ d : F, ∏ v ∈ T, ‖φ v ((embF d).1 v)‖) ≤
        ∑' d : {d : Π₀ v, A v // d.support ⊆ T}, ∏ v ∈ T, ‖φ v (d.1 v)‖ := by
      rw [← Finset.sum_image
        (f := fun d : {d : Π₀ v, A v // d.support ⊆ T} => ∏ v ∈ T, ‖φ v (d.1 v)‖)
        (fun a _ b _ h => hembF_inj h)]
      exact hpi_sum.sum_le_tsum (univ.image embF) (fun _ _ =>
        Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine hle_pi.trans ?_
    rw [hpi_tsum]
    have hprod_le : ∏ v ∈ T, (1 + R v) ≤ ∏ v ∈ T, Real.exp (R v) := by
      gcongr with v _
      linarith [Real.add_one_le_exp (R v)]
    calc
      ∏ v ∈ T, (∑' q : A v, ‖φ v q‖) = ∏ v ∈ T, (1 + R v) :=
        Finset.prod_congr rfl fun v _ => hloc_split v
      _ ≤ ∏ v ∈ T, Real.exp (R v) := hprod_le
      _ = Real.exp (∑ v ∈ T, R v) := (Real.exp_sum T R).symm
      _ ≤ Real.exp (∑' v : α, R v) :=
        Real.exp_le_exp.mpr (h_tail.sum_le_tsum T (fun v _ => hR_nn v))
  have hsum_norm : Summable (fun d => ‖Φ d‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound
  have hsum_Φ : Summable Φ := hsum_norm.of_norm
  refine ⟨hsum_norm, hsum_Φ, ?_⟩
  change Tendsto (fun T : Finset α => ∏ v ∈ T, ∑' q : A v, φ v q) atTop (𝓝 (∑' d, Φ d))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas_norm : Tendsto (fun F : Finset (Π₀ v, A v) => ∑ d ∈ F, ‖Φ d‖)
      atTop (𝓝 (∑' d, ‖Φ d‖)) := hsum_norm.hasSum
  rw [Metric.tendsto_atTop] at hhas_norm
  obtain ⟨F₀, hF₀⟩ := hhas_norm ε hε
  let T₀ : Finset α := F₀.biUnion DFinsupp.support
  refine ⟨T₀, fun T hT => ?_⟩
  let s_T : Set (Π₀ v, A v) := {d | d.support ⊆ T}
  obtain ⟨-, -, hpi_c_sum, hpi_c_tsum⟩ := summable_and_tsum_dfinsupp_finset φ h_loc T
  have hsub_tsum : (∑' d : s_T, Φ d.1) = ∏ v ∈ T, (∑' q : A v, φ v q) := by
    have hcongr : (∑' d : s_T, Φ d.1) =
        ∑' d : {d : Π₀ v, A v // d.support ⊆ T}, ∏ v ∈ T, φ v (d.1 v) :=
      tsum_congr fun d => dfinsupp_prod_support_eq_of_subset φ h0 d.2
    rw [hcongr, hpi_c_tsum]
  have hsplit_Φ := Summable.tsum_subtype_add_tsum_subtype_compl hsum_Φ s_T
  rw [dist_eq_norm]
  have hdiff_eq : (∏ v ∈ T, ∑' q : A v, φ v q) - (∑' d, Φ d) =
      -(∑' d : (s_Tᶜ : Set (Π₀ v, A v)), Φ d.1) := by
    rw [← hsub_tsum, ← hsplit_Φ]
    ring
  rw [hdiff_eq, norm_neg]
  have hcompl_norm : ‖∑' d : (s_Tᶜ : Set (Π₀ v, A v)), Φ d.1‖ ≤
      ∑' d : (s_Tᶜ : Set (Π₀ v, A v)), ‖Φ d.1‖ :=
    norm_tsum_le_tsum_norm (hsum_norm.subtype _)
  have hF₀_sub_sT : (F₀ : Set (Π₀ v, A v)) ⊆ s_T := by
    intro d hd
    change d.support ⊆ T
    exact (Finset.subset_biUnion_of_mem DFinsupp.support hd).trans hT
  have hsplit_n_sT := Summable.tsum_subtype_add_tsum_subtype_compl hsum_norm s_T
  have hsT_ge_F0 : ∑ d ∈ F₀, ‖Φ d‖ ≤ ∑' d : s_T, ‖Φ d.1‖ := by
    let embS : {x // x ∈ F₀} ↪ s_T :=
      ⟨fun x => ⟨x.1, hF₀_sub_sT x.2⟩,
       fun a b h => Subtype.ext (congrArg (fun z : s_T => z.1) h)⟩
    have hsum_eq : ∑ d ∈ F₀, ‖Φ d‖ = ∑ x ∈ F₀.attach.map embS, ‖Φ x.1‖ := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach F₀ (fun d => ‖Φ d‖)).symm
    rw [hsum_eq]
    exact (hsum_norm.subtype s_T).sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have hF₀_dist := hF₀ F₀ le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (hsum_norm.sum_le_tsum F₀ fun _ _ => norm_nonneg _)), neg_sub] at hF₀_dist
  linarith

/-! ### Exact Galois valuation formula and local quotient structure at all `v : FinPlace K` -/

section LocalValuationStructure

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E] [Fintype ι]

/-- Syntactic lift of `w : FinPlace.Above (algebraMap K E) v` to
`Place.Above (algebraMap K E) (.fin v)` with `.1` literally `Place.fin w.1`. -/
abbrev finAboveToPlace {v : FinPlace K} (w : FinPlace.Above (algebraMap K E) v) :
    Place.Above (algebraMap K E) (.fin v) :=
  ⟨Place.fin w.1, FinPlace.over w.2⟩

lemma finAbove_step_eq {v : FinPlace K} (w₁ w₂ : FinPlace.Above (algebraMap K E) v) :
    w₁.1.step = w₂.1.step := by
  obtain ⟨g, hg⟩ := FinPlace.exists_smul (w₁.2.trans w₂.2.symm)
  rw [← hg]
  unfold FinPlace.step
  simp

lemma finAbove_deg_eq {v : FinPlace K} (w₁ w₂ : FinPlace.Above (algebraMap K E) v) :
    (Place.fin w₁.1).deg = (Place.fin w₂.1).deg := by
  obtain ⟨g, hg⟩ := FinPlace.exists_smul (w₁.2.trans w₂.2.symm)
  rw [← hg, ← Place.smul_fin, Place.deg_smul]

lemma finAbove_relE_eq {v : FinPlace K} (w₁ w₂ : FinPlace.Above (algebraMap K E) v) :
    w₁.1.relE (algebraMap K E) = w₂.1.relE (algebraMap K E) := by
  obtain ⟨g, hg⟩ := FinPlace.exists_smul (w₁.2.trans w₂.2.symm)
  rw [← hg, FinPlace.relE_smul]

/-- Exact valuation formula for `localToricHeightLocal K E (.fin v)` at EVERY finite place
`v : FinPlace K` (ramified or unramified). -/
lemma localToricHeightLocal_fin_eq_pow (v : FinPlace K)
    (w₀ : FinPlace.Above (algebraMap K E) v) (tv : LocalFinProd K E v) :
    let n : FinPlace.Above (algebraMap K E) v → ℤ :=
      fun w => w.1.ord (tv (finAboveToPlace w))
    let n_min : ℤ := univ.inf' univ_nonempty n
    localToricHeightLocal K E (.fin v) tv =
      (v.asIdeal.absNorm : ℝ) ^
        (w₀.1.relF (algebraMap K E) *
          ∑ w : FinPlace.Above (algebraMap K E) v, (n w - n_min).toNat) := by
  intro n n_min
  let e_abv := FinPlace.aboveEquiv (algebraMap K E) v
  let η : ℝ := w₀.1.step
  have hη_gt1 : 1 < η := w₀.1.one_lt_step
  have hη_pos : 0 < η := w₀.1.step_pos
  have hnorm_w : ∀ w : FinPlace.Above (algebraMap K E) v,
      ‖(tv (finAboveToPlace w) : (Place.fin w.1).Completion)‖ = η ^ (-n w) := by
    intro w
    rw [w.1.norm_eq, finAbove_step_eq w w₀]
  have hsup : (univ.sup' univ_nonempty fun u : Place.Above (algebraMap K E) (.fin v) =>
      ‖(tv u : u.1.Completion)‖) = η ^ (-n_min) := by
    apply le_antisymm
    · refine Finset.sup'_le univ_nonempty _ fun u _ => ?_
      let w := e_abv.symm u
      have hu : u = finAboveToPlace w := (e_abv.apply_symm_apply u).symm
      rw [hu, hnorm_w w]
      have hmin_le : n_min ≤ n w := Finset.inf'_le n (mem_univ w)
      exact zpow_le_zpow_right₀ hη_gt1.le (neg_le_neg hmin_le)
    · obtain ⟨w_m, _, hw_m_eq⟩ := Finset.exists_mem_eq_inf' univ_nonempty n
      have hmin_eq : n_min = n w_m := hw_m_eq
      rw [hmin_eq, ← hnorm_w w_m]
      exact Finset.le_sup' (fun u : Place.Above (algebraMap K E) (.fin v) =>
        ‖(tv u : u.1.Completion)‖) (mem_univ (finAboveToPlace w_m))
  unfold localToricHeightLocal
  rw [hsup]
  let f_v := w₀.1.relF (algebraMap K E)
  let deg_w := (Place.fin w₀.1).deg
  have hdeg_mul : Module.finrank K E * (Place.fin v).deg =
      Fintype.card (FinPlace.Above (algebraMap K E) v) * deg_w := by
    have h1 := FinPlace.card_above_mul_relDeg w₀.2
    have h2 := Place.deg_eq (FinPlace.over w₀.2)
    dsimp only [deg_w]
    linarith [
      show Fintype.card (FinPlace.Above (algebraMap K E) v) *
          ((Place.fin v).deg * (Place.fin w₀.1).relDeg (algebraMap K E)) =
        (Fintype.card (FinPlace.Above (algebraMap K E) v) *
          (Place.fin w₀.1).relDeg (algebraMap K E)) * (Place.fin v).deg by ring,
      congrArg (fun k => k * (Place.fin v).deg) h1,
      congrArg (fun k => Fintype.card (FinPlace.Above (algebraMap K E) v) * k) h2]
  let Q : ℝ := (v.asIdeal.absNorm : ℝ) ^ f_v
  have hQ_pos : 0 < Q := pow_pos (zero_lt_one.trans (one_lt_absNorm_real v)) _
  have hη_deg : η ^ deg_w = Q := by
    dsimp only [η, deg_w, Q, f_v]
    have h1 : w₀.1.step ^ (Place.fin w₀.1).deg = (w₀.1.asIdeal.absNorm : ℝ) :=
      w₀.1.step_pow_deg
    rw [h1, FinPlace.absNorm_relF w₀.2, Nat.cast_pow]
  have hnum : (η ^ (-n_min)) ^ (Module.finrank K E * (Place.fin v).deg) =
      Q ^ (-(Fintype.card (FinPlace.Above (algebraMap K E) v) : ℤ) * n_min) := by
    rw [hdeg_mul, ← zpow_natCast (η ^ (-n_min)), ← zpow_mul,
      show (-n_min) * ((Fintype.card (FinPlace.Above (algebraMap K E) v) * deg_w : ℕ) : ℤ) =
        (deg_w : ℤ) * (-(Fintype.card (FinPlace.Above (algebraMap K E) v) : ℤ) * n_min) by
        push_cast; ring,
      zpow_mul, zpow_natCast, hη_deg]
  have hden : (∏ u : Place.Above (algebraMap K E) (.fin v), u.1.moduleCharacter (tv u)) =
      Q ^ (∑ w : FinPlace.Above (algebraMap K E) v, (-n w)) := by
    rw [← e_abv.prod_comp]
    have hterm : ∀ w : FinPlace.Above (algebraMap K E) v,
        (e_abv w).1.moduleCharacter (tv (e_abv w)) = Q ^ (-n w) := by
      intro w
      change (Place.fin w.1).moduleCharacter (tv (finAboveToPlace w)) = Q ^ (-n w)
      rw [Place.moduleCharacter_def, hnorm_w w]
      have hd : (Place.fin w.1).deg = deg_w := finAbove_deg_eq w w₀
      rw [hd, ← zpow_natCast (η ^ (-n w)), ← zpow_mul, mul_comm (-n w), zpow_mul,
        zpow_natCast, hη_deg]
    simp_rw [hterm]
    have hzpow_prod : ∀ (T : Finset (FinPlace.Above (algebraMap K E) v)),
        (∏ w ∈ T, Q ^ (-n w)) = Q ^ (∑ w ∈ T, (-n w)) := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T₀ ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hQ_pos.ne']
    exact hzpow_prod univ
  rw [hnum, hden, ← zpow_sub₀ hQ_pos.ne']
  have hexp_eq :
      -(Fintype.card (FinPlace.Above (algebraMap K E) v) : ℤ) * n_min -
          (∑ w : FinPlace.Above (algebraMap K E) v, (-n w)) =
        ((∑ w : FinPlace.Above (algebraMap K E) v, (n w - n_min).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have htoNat : ∀ w : FinPlace.Above (algebraMap K E) v,
        ((n w - n_min).toNat : ℤ) = n w - n_min := fun w =>
      Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le n (mem_univ w)))
    simp_rw [htoNat]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [hexp_eq, zpow_natCast]
  dsimp only [Q, f_v]
  rw [← pow_mul]

/-- Maximal compact unit subgroup `∏_{w ∣ v} 𝒪_{E_w}ˣ ≤ LocalFinProd K E v`. -/
def localMaxCompact (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinPlace K) : Subgroup (LocalFinProd K E v) where
  carrier := {tv | ∀ w : Place.Above (algebraMap K E) (.fin v), tv w ∈ w.1.subgroup}
  one_mem' w := w.1.subgroup.one_mem
  mul_mem' ha hb w := w.1.subgroup.mul_mem (ha w) (hb w)
  inv_mem' ha w := w.1.subgroup.inv_mem (ha w)

omit [IsGalois K E] in
lemma isCompact_localMaxCompact (v : FinPlace K) :
    IsCompact (localMaxCompact K E v : Set (LocalFinProd K E v)) := by
  have heq : (localMaxCompact K E v : Set (LocalFinProd K E v)) =
      Set.univ.pi fun w : Place.Above (algebraMap K E) (.fin v) =>
        (w.1.subgroup : Set w.1.Completionˣ) := by
    ext tv; simp [localMaxCompact]
  rw [heq]
  refine isCompact_univ_pi fun w => w.1.isCompact_subgroup fun hinf => ?_
  exact Place.not_isInf_fin v (w.2 ▸ (Place.isInf_comap (algebraMap K E) w.1).mpr hinf)

/-- Maximal scaling-times-compact subgroup `K_vˣ · ∏_{w ∣ v} 𝒪_{E_w}ˣ ≤ LocalFinProd K E v`. -/
def localMaxKer (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinPlace K) : Subgroup (LocalFinProd K E v) :=
  localScaleSubgroup K E v ⊔ localMaxCompact K E v

instance normal_localMaxKer (v : FinPlace K) : (localMaxKer K E v).Normal :=
  Subgroup.normal_of_isMulCommutative _

lemma localToricKer_le_localMaxKer (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    localToricKer ω S hS v ≤ localMaxKer K E v :=
  sup_le_sup_left (fun _ h => h.1) _

/-- Natural quotient homomorphism from `LocalFinProd ⧸ localToricKer` onto
`LocalFinProd ⧸ localMaxKer`. -/
def localMaxQuotHom (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    (LocalFinProd K E v ⧸ localToricKer ω S hS v) →*
      (LocalFinProd K E v ⧸ localMaxKer K E v) :=
  QuotientGroup.map (localToricKer ω S hS v) (localMaxKer K E v)
    (MonoidHom.id _) (Subgroup.comap_id (localMaxKer K E v) ▸
      localToricKer_le_localMaxKer ω S hS v)

lemma finite_ker_localMaxQuotHom (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    (((localMaxQuotHom ω S hS v).ker : Subgroup _) :
      Set (LocalFinProd K E v ⧸ localToricKer ω S hS v)).Finite := by
  let U := localToricKer ω S hS v
  let K_max := localMaxCompact K E v
  have hU_open : IsOpen (U : Set (LocalFinProd K E v)) := isOpen_localToricKer ω S hS v
  have hK_cpt : IsCompact (K_max : Set (LocalFinProd K E v)) := isCompact_localMaxCompact v
  have hcov : (K_max : Set (LocalFinProd K E v)) ⊆
      ⋃ k : K_max, (fun x : LocalFinProd K E v => k.1 * x) '' (U : Set _) := by
    intro k hk
    exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, 1, U.one_mem, mul_one k⟩
  obtain ⟨F, hF⟩ := hK_cpt.elim_finite_subcover
    (fun k : K_max => (fun x : LocalFinProd K E v => k.1 * x) '' (U : Set _))
    (fun k => (Homeomorph.mulLeft k.1).isOpenMap _ hU_open) hcov
  refine ((F.finite_toSet.image (fun k : K_max => QuotientGroup.mk (s := U) k.1))).subset ?_
  intro q hq
  obtain ⟨tv, rfl⟩ := QuotientGroup.mk_surjective q
  change QuotientGroup.mk (s := localMaxKer K E v) tv = 1 at hq
  have htv_max : tv ∈ localMaxKer K E v := (QuotientGroup.eq_one_iff tv).mp hq
  rw [localMaxKer, Subgroup.mem_sup] at htv_max
  obtain ⟨s, hs, k, hk, rfl⟩ := htv_max
  have hs_U : s ∈ U := (le_sup_left : localScaleSubgroup K E v ≤ U) hs
  have hk_cov := hF hk
  simp only [Set.mem_iUnion, Set.mem_image] at hk_cov
  obtain ⟨k₀, hk₀F, u, huU, hk_eq⟩ := hk_cov
  refine ⟨k₀, hk₀F, ?_⟩
  dsimp only
  rw [QuotientGroup.eq]
  change k₀.1⁻¹ * (s * k) ∈ U
  rw [← hk_eq]
  have hcomm : k₀.1⁻¹ * (s * (k₀.1 * u)) = s * u := by
    funext w
    simp only [Pi.mul_apply, Pi.inv_apply]
    calc
      (k₀.1 w)⁻¹ * (s w * (k₀.1 w * u w)) = s w * ((k₀.1 w)⁻¹ * k₀.1 w * u w) := by
        rw [← mul_assoc, mul_comm (k₀.1 w)⁻¹ (s w), mul_assoc, mul_assoc, ← mul_assoc (k₀.1 w)⁻¹]
      _ = s w * u w := by simp
  rw [hcomm]
  exact U.mul_mem hs_U huU

/-- Raw valuation invariant `(n_min mod e_v, (n_w - n_min)_w)` on `LocalFinProd K E v`. -/
def localValInvRaw (v : FinPlace K) (w₀ : FinPlace.Above (algebraMap K E) v)
    (tv : LocalFinProd K E v) :
    Fin (w₀.1.relE (algebraMap K E)) × (FinPlace.Above (algebraMap K E) v → ℕ) :=
  let n : FinPlace.Above (algebraMap K E) v → ℤ :=
    fun w => w.1.ord (tv (finAboveToPlace w))
  let n_min : ℤ := univ.inf' univ_nonempty n
  let e_v : ℕ := w₀.1.relE (algebraMap K E)
  (⟨(n_min % (e_v : ℤ)).toNat, by
      have he_pos : (0 : ℤ) < (e_v : ℤ) :=
        Nat.cast_pos.mpr (w₀.1.relE_pos (algebraMap K E))
      have hnn : 0 ≤ n_min % (e_v : ℤ) := Int.emod_nonneg _ he_pos.ne'
      have hlt : n_min % (e_v : ℤ) < (e_v : ℤ) := Int.emod_lt_of_pos _ he_pos
      omega⟩,
   fun w => (n w - n_min).toNat)

/-- Valuation invariant `(n_min mod e_v, (n_w - n_min)_w)` injecting
`LocalFinProd K E v ⧸ localMaxKer K E v` into `Fin e_v × (W_v → ℕ)`. -/
def localValInv (v : FinPlace K) (w₀ : FinPlace.Above (algebraMap K E) v)
    (q : LocalFinProd K E v ⧸ localMaxKer K E v) :
    Fin (w₀.1.relE (algebraMap K E)) × (FinPlace.Above (algebraMap K E) v → ℕ) :=
  Quotient.liftOn' q (localValInvRaw v w₀) fun a b hab => by
    have hmem : a⁻¹ * b ∈ localMaxKer K E v := QuotientGroup.leftRel_apply.mp hab
    rw [localMaxKer, Subgroup.mem_sup] at hmem
    obtain ⟨s, hs, k, hk, hsk⟩ := hmem
    obtain ⟨c, rfl⟩ := hs
    let e_v : ℕ := w₀.1.relE (algebraMap K E)
    let na (w : FinPlace.Above (algebraMap K E) v) : ℤ := w.1.ord (a (finAboveToPlace w))
    let nb (w : FinPlace.Above (algebraMap K E) v) : ℤ := w.1.ord (b (finAboveToPlace w))
    have hnb_eq : ∀ w : FinPlace.Above (algebraMap K E) v,
        nb w = na w + (e_v : ℤ) * v.ord c := by
      intro w
      have hbw : b (finAboveToPlace w) =
          a (finAboveToPlace w) * Place.mapUnits (finAboveToPlace w).2 c *
            k (finAboveToPlace w) := by
        have h1 := congrFun hsk (finAboveToPlace w)
        simp only [Pi.mul_apply, Pi.inv_apply, localScaleHom, MonoidHom.coe_mk,
          OneHom.coe_mk] at h1
        calc
          b (finAboveToPlace w) =
              a (finAboveToPlace w) * ((a (finAboveToPlace w))⁻¹ * b (finAboveToPlace w)) := by
            simp
          _ = a (finAboveToPlace w) *
              (Place.mapUnits (finAboveToPlace w).2 c * k (finAboveToPlace w)) := by rw [← h1]
          _ = a (finAboveToPlace w) * Place.mapUnits (finAboveToPlace w).2 c *
              k (finAboveToPlace w) := (mul_assoc _ _ _).symm
      have hkw : w.1.ord (k (finAboveToPlace w)) = 0 := by
        rw [FinPlace.ord_eq_zero_iff]
        exact ((Place.fin w.1).mem_subgroup _).mp (hk (finAboveToPlace w))
          (Place.not_isInf_fin w.1)
      change w.1.ord (b (finAboveToPlace w)) = _
      rw [hbw, FinPlace.ord_mul, FinPlace.ord_mul,
        FinPlace.ord_mapUnits (FinPlace.over w.2), finAbove_relE_eq w w₀, hkw, add_zero]
    have hmin_b : univ.inf' univ_nonempty nb =
        univ.inf' univ_nonempty na + (e_v : ℤ) * v.ord c := by
      apply le_antisymm
      · obtain ⟨wm, _, hwm⟩ := Finset.exists_mem_eq_inf' univ_nonempty na
        rw [hwm, ← hnb_eq wm]
        exact Finset.inf'_le nb (mem_univ wm)
      · obtain ⟨wm, _, hwm⟩ := Finset.exists_mem_eq_inf' univ_nonempty nb
        rw [hwm, hnb_eq wm]
        exact add_le_add_left (Finset.inf'_le na (mem_univ wm)) _
    have hmod : (univ.inf' univ_nonempty nb) % (e_v : ℤ) =
        (univ.inf' univ_nonempty na) % (e_v : ℤ) := by
      rw [hmin_b, mul_comm (e_v : ℤ), Int.add_mul_emod_self_right]
    have hdiff : ∀ w, nb w - univ.inf' univ_nonempty nb =
        na w - univ.inf' univ_nonempty na := by
      intro w; rw [hnb_eq w, hmin_b]; ring
    unfold localValInvRaw
    ext
    · change ((univ.inf' univ_nonempty na % (e_v : ℤ)).toNat) =
        ((univ.inf' univ_nonempty nb % (e_v : ℤ)).toNat)
      rw [hmod]
    · rename_i w
      change (na w - univ.inf' univ_nonempty na).toNat =
        (nb w - univ.inf' univ_nonempty nb).toNat
      rw [hdiff w]

lemma localValInv_injective (v : FinPlace K) (w₀ : FinPlace.Above (algebraMap K E) v) :
    Function.Injective (localValInv v w₀) := by
  intro q₁ q₂ h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
  let e_abv := FinPlace.aboveEquiv (algebraMap K E) v
  let e_v : ℕ := w₀.1.relE (algebraMap K E)
  have he_pos : (0 : ℤ) < (e_v : ℤ) :=
    Nat.cast_pos.mpr (w₀.1.relE_pos (algebraMap K E))
  let na (w : FinPlace.Above (algebraMap K E) v) : ℤ := w.1.ord (a (finAboveToPlace w))
  let nb (w : FinPlace.Above (algebraMap K E) v) : ℤ := w.1.ord (b (finAboveToPlace w))
  let ma : ℤ := univ.inf' univ_nonempty na
  let mb : ℤ := univ.inf' univ_nonempty nb
  have h1 : (ma % (e_v : ℤ)).toNat = (mb % (e_v : ℤ)).toNat :=
    congrArg (fun p => (p.1 : ℕ)) h
  have hmod_eq : ma % (e_v : ℤ) = mb % (e_v : ℤ) := by
    have ha_nn : 0 ≤ ma % (e_v : ℤ) := Int.emod_nonneg _ he_pos.ne'
    have hb_nn : 0 ≤ mb % (e_v : ℤ) := Int.emod_nonneg _ he_pos.ne'
    have hcast := congrArg (Nat.cast (R := ℤ)) h1
    rwa [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn] at hcast
  have hdvd : (e_v : ℤ) ∣ (mb - ma) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
  obtain ⟨m, hm⟩ := hdvd
  have h2 : ∀ w, (na w - ma).toNat = (nb w - mb).toNat :=
    fun w => congrFun (congrArg Prod.snd h) w
  have hdiff_eq : ∀ w, nb w - na w = (e_v : ℤ) * m := by
    intro w
    have hwa : 0 ≤ na w - ma := sub_nonneg.mpr (Finset.inf'_le na (mem_univ w))
    have hwb : 0 ≤ nb w - mb := sub_nonneg.mpr (Finset.inf'_le nb (mem_univ w))
    have hc := congrArg (Nat.cast (R := ℤ)) (h2 w)
    rw [Int.toNat_of_nonneg hwa, Int.toNat_of_nonneg hwb] at hc
    linarith
  rw [QuotientGroup.eq]
  change a⁻¹ * b ∈ localMaxKer K E v
  rw [localMaxKer, Subgroup.mem_sup]
  let c : (Place.fin v).Completionˣ := v.uniformizer ^ m
  have hord_c : v.ord c = m := by
    dsimp only [c]
    rw [FinPlace.ord_zpow, v.ord_uniformizer, mul_one]
  let s := localScaleHom K E v c
  let k := s⁻¹ * (a⁻¹ * b)
  refine ⟨s, ⟨c, rfl⟩, k, ?_, ?_⟩
  · intro u
    let w := e_abv.symm u
    have hu : u = finAboveToPlace w := (e_abv.apply_symm_apply u).symm
    rw [hu]
    refine ((Place.fin w.1).mem_subgroup (k (finAboveToPlace w))).mpr fun _ => ?_
    rw [← FinPlace.ord_eq_zero_iff]
    change w.1.ord ((Place.mapUnits (finAboveToPlace w).2 c)⁻¹ *
      ((a (finAboveToPlace w))⁻¹ * b (finAboveToPlace w))) = 0
    rw [FinPlace.ord_mul, FinPlace.ord_mul, FinPlace.ord_inv, FinPlace.ord_inv,
      FinPlace.ord_mapUnits (FinPlace.over w.2), finAbove_relE_eq w w₀, hord_c]
    have hw_diff := hdiff_eq w
    dsimp only [e_v, na, nb] at hw_diff ⊢
    linarith
  · dsimp only [k]
    funext u
    simp

lemma localDiscToricHeight_eq_pow_localValInv (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K)
    (w₀ : FinPlace.Above (algebraMap K E) v) (q : LocalDiscQuot ω S hS v) :
    localDiscToricHeight ω S hS v q =
      (v.asIdeal.absNorm : ℝ) ^
        (w₀.1.relF (algebraMap K E) *
          ∑ w : FinPlace.Above (algebraMap K E) v,
            (localValInv v w₀ (localMaxQuotHom ω S hS v (Additive.toMul q))).2 w) := by
  obtain ⟨tv, htv⟩ := Quotient.exists_rep (Additive.toMul q)
  change Quotient.liftOn' (Additive.toMul q) _ _ = _
  rw [← htv]
  exact localToricHeightLocal_fin_eq_pow v w₀ tv

/-- At EVERY finite place `v : FinPlace K` and for EVERY `0 < σ_0`,
`q ↦ localDiscToricHeight ω S hS v q ^ (-σ_0)` is summable over `LocalDiscQuot ω S hS v`. -/
lemma summable_localDiscToricHeight_rpow (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) {σ_0 : ℝ} (hσ_0 : 0 < σ_0) :
    Summable (fun q : LocalDiscQuot ω S hS v =>
      localDiscToricHeight ω S hS v q ^ (-σ_0)) := by
  classical
  let w₀ : FinPlace.Above (algebraMap K E) v := Classical.arbitrary _
  let W_v := FinPlace.Above (algebraMap K E) v
  let e_v := w₀.1.relE (algebraMap K E)
  let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
  have hqv_gt1 : 1 < q_v := one_lt_absNorm_real v
  have hqv_pos : 0 < q_v := zero_lt_one.trans hqv_gt1
  let r : ℝ := q_v ^ (-σ_0)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hqv_pos.le _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1 (neg_neg_of_pos hσ_0)
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr_nn hr_lt1
  have hpi : Summable (fun a : W_v → ℕ => ∏ w : W_v, r ^ (a w)) :=
    summable_pi_prod (fun _ => pow_nonneg hr_nn _) hgeom
  have hprod_fin : Summable (fun p : Fin e_v × (W_v → ℕ) => ∏ w : W_v, r ^ (p.2 w)) := by
    have h1 : Summable (fun _ : Fin e_v => ‖(1 : ℝ)‖) := hasSum_fintype _ |>.summable
    have h2 : Summable (fun a : W_v → ℕ => ‖∏ w : W_v, r ^ (a w)‖) := by
      refine hpi.congr fun a => ?_
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg hr_nn _)]
    simpa using summable_mul_of_summable_norm (R := ℝ) h1 h2
  have hmax_quot : Summable (fun x : LocalFinProd K E v ⧸ localMaxKer K E v =>
      ∏ w : W_v, r ^ ((localValInv v w₀ x).2 w)) :=
    hprod_fin.comp_injective (localValInv_injective v w₀)
  let π := localMaxQuotHom ω S hS v
  have hker_fin := finite_ker_localMaxQuotHom ω S hS v
  have : Finite π.ker := hker_fin.to_subtype
  cases nonempty_fintype π.ker
  let κ : ℝ := (Fintype.card π.ker : ℝ)
  have hpow_prod : ∀ (T : Finset W_v) (g : W_v → ℕ),
      (∏ w ∈ T, r ^ (g w)) = r ^ (∑ w ∈ T, g w) := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T₀ ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
  have hfib_le : ∀ (B : Finset (LocalDiscQuot ω S hS v)),
      ∑ q ∈ B, localDiscToricHeight ω S hS v q ^ (-σ_0) ≤
        κ * ∑' x : LocalFinProd K E v ⧸ localMaxKer K E v,
          ∏ w : W_v, r ^ ((localValInv v w₀ x).2 w) := by
    intro B
    let g_x (x : LocalFinProd K E v ⧸ localMaxKer K E v) : ℝ :=
      ∏ w : W_v, r ^ ((localValInv v w₀ x).2 w)
    have hgx_nn : ∀ x, 0 ≤ g_x x := fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg hr_nn _
    have hterm_le : ∀ q : LocalDiscQuot ω S hS v,
        localDiscToricHeight ω S hS v q ^ (-σ_0) ≤ g_x (π (Additive.toMul q)) := by
      intro q
      rw [localDiscToricHeight_eq_pow_localValInv ω S hS v w₀ q]
      set N := ∑ w : W_v, (localValInv v w₀ (π (Additive.toMul q))).2 w
      have hf_ge1 : 1 ≤ w₀.1.relF (algebraMap K E) := w₀.1.relF_pos (algebraMap K E)
      have hN_le : N ≤ w₀.1.relF (algebraMap K E) * N := Nat.le_mul_of_pos_left N hf_ge1
      have hpow_ge : q_v ^ N ≤ q_v ^ (w₀.1.relF (algebraMap K E) * N) :=
        pow_le_pow_right₀ hqv_gt1.le hN_le
      have hrpow_le : (q_v ^ (w₀.1.relF (algebraMap K E) * N)) ^ (-σ_0) ≤ (q_v ^ N) ^ (-σ_0) := by
        rw [Real.rpow_neg (pow_nonneg hqv_pos.le _), Real.rpow_neg (pow_nonneg hqv_pos.le _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hqv_pos _) _)
          (Real.rpow_le_rpow (pow_nonneg hqv_pos.le _) hpow_ge hσ_0.le)
      refine hrpow_le.trans (le_of_eq ?_)
      dsimp only [g_x, r, N]
      rw [hpow_prod univ _, ← Real.rpow_natCast q_v, ← Real.rpow_mul hqv_pos.le,
        ← Real.rpow_natCast (q_v ^ (-σ_0)), ← Real.rpow_mul hqv_pos.le]
      congr 1; ring
    let A := B.image (fun q => π (Additive.toMul q))
    have hcard_fib : ∀ x : LocalFinProd K E v ⧸ localMaxKer K E v,
        ((B.filter (fun q => π (Additive.toMul q) = x)).card : ℝ) ≤ κ := by
      intro x
      dsimp only [κ]
      by_cases hne : (B.filter (fun q => π (Additive.toMul q) = x)).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        have hq₀x : π (Additive.toMul q₀) = x := (Finset.mem_filter.mp hq₀).2
        let f_ker : {q // q ∈ B.filter (fun q => π (Additive.toMul q) = x)} → π.ker :=
          fun q => ⟨(Additive.toMul q₀)⁻¹ * Additive.toMul q.1, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hq₀x,
              (Finset.mem_filter.mp q.2).2, inv_mul_cancel]⟩
        have hf_inj : Function.Injective f_ker := by
          intro a b hab
          apply Subtype.ext; apply Additive.toMul.injective
          have h1 := congrArg Subtype.val hab
          dsimp only [f_ker] at h1
          exact mul_left_cancel h1
        have hle := Fintype.card_le_of_injective f_ker hf_inj
        rw [Fintype.card_coe] at hle
        exact_mod_cast hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        exact Nat.cast_nonneg _
    calc
      ∑ q ∈ B, localDiscToricHeight ω S hS v q ^ (-σ_0) ≤
          ∑ q ∈ B, g_x (π (Additive.toMul q)) :=
        Finset.sum_le_sum fun q _ => hterm_le q
      _ = ∑ x ∈ A, ∑ q ∈ B.filter (fun q => π (Additive.toMul q) = x),
            g_x (π (Additive.toMul q)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := A) (g := fun q => π (Additive.toMul q))
          (fun q hq => Finset.mem_image_of_mem _ hq)]
      _ = ∑ x ∈ A, ((B.filter (fun q => π (Additive.toMul q) = x)).card : ℝ) * g_x x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : (∑ q ∈ B.filter (fun q => π (Additive.toMul q) = x),
            g_x (π (Additive.toMul q))) =
            ∑ _q ∈ B.filter (fun q => π (Additive.toMul q) = x), g_x x :=
          Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ A, κ * g_x x :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hcard_fib x) (hgx_nn x)
      _ = κ * ∑ x ∈ A, g_x x := (Finset.mul_sum _ _ _).symm
      _ ≤ κ * ∑' x, g_x x :=
        mul_le_mul_of_nonneg_left (hmax_quot.sum_le_tsum A (fun x _ => hgx_nn x))
          (Nat.cast_nonneg _)
  exact summable_of_sum_le
    (fun q => Real.rpow_nonneg (zero_le_one.trans (one_le_localDiscToricHeight ω S hS v q)) _)
    hfib_le

/-- Individual `q`-term in the local discrete Fourier series at `v : FinPlace K`. -/
def localDiscFourierTerm (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) (s : ℂ) (χ : ToricChar ω S hS hS_fin)
    (q : LocalDiscQuot ω S hS v) : ℂ :=
  (localDiscCampanaFactor ω m S hS v q : ℂ) *
    (localDiscToricHeight ω S hS v q : ℂ) ^ (-s) *
    toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v q)

@[simp] lemma localDiscFourierTerm_zero (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) (s : ℂ) (χ : ToricChar ω S hS hS_fin) :
    localDiscFourierTerm ω m S hS hS_fin v s χ 0 = 1 := by
  unfold localDiscFourierTerm
  rw [localDiscCampanaFactor_zero, localDiscToricHeight_zero, DFinsupp.single_zero]
  have h0_pair : ((0 : ArchToricSpace K E), (0 : DiscToricSpace ω S hS)) =
      (0 : ToricGroup ω S hS) := rfl
  rw [h0_pair, AddChar.map_zero_eq_one]
  simp

/-- Global discrete Fourier term `∏_{v ∈ d.support} localDiscFourierTerm v s χ (d v)` on
`DiscToricSpace ω S hS`. -/
def globalDiscFourierTerm (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (s : ℂ) (χ : ToricChar ω S hS hS_fin) (d : DiscToricSpace ω S hS) : ℂ :=
  ∏ v ∈ d.support, localDiscFourierTerm ω m S hS hS_fin v s χ (d v)

/-- Local discrete Fourier transform at a finite place `v : FinPlace K`. -/
def localDiscFourier (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) (s : ℂ) (χ : ToricChar ω S hS hS_fin) : ℂ :=
  ∑' q : LocalDiscQuot ω S hS v, localDiscFourierTerm ω m S hS hS_fin v s χ q

lemma localDiscCampanaFactor_bounds (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) (q : LocalDiscQuot ω S hS v) :
    0 ≤ localDiscCampanaFactor ω m S hS v q ∧ localDiscCampanaFactor ω m S hS v q ≤ 1 := by
  obtain ⟨tv, htv⟩ := Quotient.exists_rep (Additive.toMul q)
  change 0 ≤ Quotient.liftOn' (Additive.toMul q) _ _ ∧
    Quotient.liftOn' (Additive.toMul q) _ _ ≤ 1
  rw [← htv]
  change 0 ≤ localCampanaFactorLocal ω m S v tv ∧ localCampanaFactorLocal ω m S v tv ≤ 1
  unfold localCampanaFactorLocal
  by_cases hv : Place.fin v ∈ S
  · simp [hv]
  · rw [ite_eq_right hv]
    dsimp only
    split_ifs <;> norm_num

lemma norm_localDiscFourier_term_le (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) {s : ℂ} {σ_0 : ℝ} (hs : σ_0 ≤ s.re)
    (χ : ToricChar ω S hS hS_fin) (q : LocalDiscQuot ω S hS v) :
    ‖localDiscFourierTerm ω m S hS hS_fin v s χ q‖ ≤
      localDiscToricHeight ω S hS v q ^ (-σ_0) := by
  unfold localDiscFourierTerm
  have h1_le := one_le_localDiscToricHeight ω S hS v q
  have hpos : 0 < localDiscToricHeight ω S hS v q := zero_lt_one.trans_le h1_le
  have hcf := localDiscCampanaFactor_bounds ω m S hS v q
  rw [norm_mul, norm_mul, norm_toricAddChar, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hcf.1, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  calc
    localDiscCampanaFactor ω m S hS v q * localDiscToricHeight ω S hS v q ^ (-s.re) ≤
        1 * localDiscToricHeight ω S hS v q ^ (-σ_0) :=
      mul_le_mul hcf.2 (Real.rpow_le_rpow_of_exponent_le h1_le (neg_le_neg hs))
        (Real.rpow_nonneg hpos.le _) zero_le_one
    _ = localDiscToricHeight ω S hS v q ^ (-σ_0) := one_mul _

lemma norm_localDiscFourier_le (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) {σ_0 : ℝ} (hσ_0 : 0 < σ_0) {s : ℂ} (hs : σ_0 ≤ s.re)
    (χ : ToricChar ω S hS hS_fin) :
    ‖localDiscFourier ω m S hS hS_fin v s χ‖ ≤
      ∑' q : LocalDiscQuot ω S hS v, localDiscToricHeight ω S hS v q ^ (-σ_0) := by
  have hsum := summable_localDiscToricHeight_rpow ω S hS v hσ_0
  unfold localDiscFourier
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_localDiscFourier_term_le ω m S hS hS_fin v hs χ) hsum)).trans ?_
  exact Summable.tsum_le_tsum (norm_localDiscFourier_term_le ω m S hS hS_fin v hs χ)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_localDiscFourier_term_le ω m S hS hS_fin v hs χ) hsum) hsum

lemma differentiableOn_localDiscFourier (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) (χ : ToricChar ω S hS hS_fin) :
    DifferentiableOn ℂ (fun s => localDiscFourier ω m S hS hS_fin v s χ)
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  rw [Set.mem_ofPred_eq] at hs₀
  let σ_0 : ℝ := s₀.re / 2
  have hσ_0 : 0 < σ_0 := half_pos hs₀
  let U : Set ℂ := {s : ℂ | σ_0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_mem : s₀ ∈ U := by
    change s₀.re / 2 < s₀.re
    linarith
  have hdiff_U : DifferentiableOn ℂ (fun s => localDiscFourier ω m S hS hS_fin v s χ) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_localDiscToricHeight_rpow ω S hS v hσ_0)
      (fun q => ?_) hU_open
      (fun q z hz => norm_localDiscFourier_term_le ω m S hS hS_fin v (le_of_lt hz) χ q)
    have hpos : 0 < localDiscToricHeight ω S hS v q :=
      zero_lt_one.trans_le (one_le_localDiscToricHeight ω S hS v q)
    have hcpow_eq : ∀ z : ℂ, (localDiscToricHeight ω S hS v q : ℂ) ^ (-z) =
        Complex.exp (-z * (Real.log (localDiscToricHeight ω S hS v q) : ℂ)) := by
      intro z
      have hne : (localDiscToricHeight ω S hS v q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hpos.le, mul_comm]
    unfold localDiscFourierTerm
    simp_rw [hcpow_eq]
    exact (((differentiable_id.neg.mul_const _).cexp).const_mul _).mul_const _ |>.differentiableOn
  exact (hdiff_U.differentiableAt (hU_open.mem_nhds hs₀_mem)).differentiableWithinAt

end LocalValuationStructure

/-! ### Good-place Mackey Euler identification, uniform orbit conductor, and `G(s, χ)` -/

section GoodPlaceMackeyAndEulerProduct

private lemma norm_prod_one_sub_approx {α : Type*} (J : Finset α) (z : α → ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : ∀ j ∈ J, ‖z j‖ ≤ r) :
    (∀ j ∈ J, ‖1 - z j‖ ≤ 2) ∧
      ‖(∏ j ∈ J, (1 - z j)) - (1 - ∑ j ∈ J, z j)‖ ≤ (3 : ℝ) ^ J.card * r ^ 2 := by
  classical
  refine ⟨fun j hj => by
    have := norm_sub_le (1 : ℂ) (z j)
    rw [norm_one] at this
    linarith [hz j hj], ?_⟩
  induction J using Finset.induction_on with
  | empty =>
    simp
    positivity
  | insert a J₀ ha ih =>
    have hz₀ : ∀ j ∈ J₀, ‖z j‖ ≤ r := fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hza : ‖z a‖ ≤ r := hz a (Finset.mem_insert_self a J₀)
    have hih := ih hz₀
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set P₀ := ∏ j ∈ J₀, (1 - z j)
    set S₀ := ∑ j ∈ J₀, z j
    have halg : (1 - z a) * P₀ - (1 - (z a + S₀)) =
        (1 - z a) * (P₀ - (1 - S₀)) + z a * S₀ := by ring
    rw [halg]
    have h1a : ‖1 - z a‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) (z a)
      rw [norm_one] at this
      linarith [hza]
    have hS₀_le : ‖S₀‖ ≤ (J₀.card : ℝ) * r := by
      refine (norm_sum_le J₀ z).trans ?_
      calc
        ∑ j ∈ J₀, ‖z j‖ ≤ ∑ _j ∈ J₀, r := Finset.sum_le_sum hz₀
        _ = (J₀.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le_pow : (J₀.card : ℝ) ≤ (3 : ℝ) ^ J₀.card := by
      have hnat : J₀.card ≤ 3 ^ J₀.card := by
        induction J₀.card with
        | zero => simp
        | succ k ihk =>
          have h1_pow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
          calc
            k + 1 ≤ 3 ^ k + 1 := Nat.add_le_add_right ihk 1
            _ ≤ 3 ^ k + 2 * 3 ^ k := by omega
            _ = 3 ^ (k + 1) := by ring
      exact_mod_cast hnat
    calc
      ‖(1 - z a) * (P₀ - (1 - S₀)) + z a * S₀‖ ≤
          ‖1 - z a‖ * ‖P₀ - (1 - S₀)‖ + ‖z a‖ * ‖S₀‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
      _ ≤ 2 * ((3 : ℝ) ^ J₀.card * r ^ 2) + r * ((J₀.card : ℝ) * r) := by
        gcongr
      _ ≤ 2 * ((3 : ℝ) ^ J₀.card * r ^ 2) + r * ((3 : ℝ) ^ J₀.card * r) := by
        gcongr
      _ = (3 : ℝ) ^ (J₀.card + 1) * r ^ 2 := by ring

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E] [Fintype ι]

/-- Finite set of finite places of `K` where `Place.fin v ∈ S`, or `H'_v ≠ H_v`, or `v` ramifies
in `E / K`. Outside `badEulerPlaces`, `v` is unramified and the local quotient and Campana
indicator coincide with the canonical valuation model. -/
def badEulerPlaces (ω : Module.Basis ι K E) (S : Set (Place K)) (hS_fin : S.Finite) :
    Finset (FinPlace K) :=
  let hfin_inj : Function.Injective (Place.fin (K := K)) := fun _ _ h => Place.fin.inj h
  let s1 : Set (FinPlace K) := Place.fin ⁻¹' S
  have hs1 : s1.Finite := hS_fin.preimage hfin_inj.injOn
  have hs2 : {v : FinPlace K | ¬ ∀ tv : LocalFinProd K E v,
      localWeilHeightLocal ω v tv = localToricHeightLocal K E (.fin v) tv}.Finite :=
    eventually_cofinite.mp (eventually_localWeilHeightLocal_eq_toric ω)
  have hs3 : {v : FinPlace K | ¬ ∀ w : FinPlace.Above (algebraMap K E) v,
      w.1.relE (algebraMap K E) = 1}.Finite :=
    eventually_cofinite.mp
      (FinPlace.eventually_above (algebraMap K E) (FinPlace.eventually_relE (algebraMap K E)))
  (hs1.union (hs2.union hs3)).toFinset

lemma not_mem_badEulerPlaces_iff (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS_fin : S.Finite) (v : FinPlace K) :
    v ∉ badEulerPlaces ω S hS_fin ↔
      Place.fin v ∉ S ∧
      (∀ tv : LocalFinProd K E v,
        localWeilHeightLocal ω v tv = localToricHeightLocal K E (.fin v) tv) ∧
      (∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1) := by
  unfold badEulerPlaces
  rw [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_union]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not]

lemma localToricKer_eq_localMaxKer_of_good (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin) :
    localToricKer ω S hS v = localMaxKer K E v := by
  obtain ⟨_, hwt, _⟩ := (not_mem_badEulerPlaces_iff ω S hS_fin v).mp hv
  apply le_antisymm (localToricKer_le_localMaxKer ω S hS v)
  refine sup_le_sup_left ?_ _
  intro tv htv
  refine ⟨htv, fun _ => ?_⟩
  rw [hwt tv]
  refine localToricHeightLocal_eq_one_of_norm_eq_one (.fin v) fun w => ?_
  exact (w.1.mem_subgroup (tv w)).mp (htv w) fun hinf =>
    Place.not_isInf_fin v (w.2 ▸ (Place.isInf_comap (algebraMap K E) w.1).mpr hinf)

lemma localMaxQuotHom_bijective_of_good (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin) :
    Function.Bijective (localMaxQuotHom ω S hS v) := by
  have hker_eq := localToricKer_eq_localMaxKer_of_good ω S hS hS_fin hv
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
    change QuotientGroup.mk (s := localMaxKer K E v) a =
      QuotientGroup.mk (s := localMaxKer K E v) b at h
    rw [QuotientGroup.eq] at h ⊢
    rwa [hker_eq]
  · intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk a, rfl⟩

/-! ### Exact componentwise support of `ideleTransfer` and uniform orbit conductor -/

lemma ideleTransfer_single_fin_inf_eq_one {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (u : FinPlace (orbitField K E o)) (x : (Place.fin u).Completionˣ)
    (u_inf : InfinitePlace E) :
    ideleTransfer o (Idele.single (.fin u) x) (.inf u_inf) = 1 := by
  let F_o := orbitField K E o
  let i := algebraMap F_o E
  rw [ideleTransfer_apply, Idele.prod_apply]
  refine Finset.prod_eq_one fun q _ => ?_
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  rw [ideleCosetTerm_mk, Idele.pow_apply]
  have h1 : (r • Idele.map i (Idele.single (.fin u) x)) (.inf u_inf) = 1 := by
    rw [Idele.map_single,
      show r • (∏ p : Place.Above i (.fin u), Idele.single p.1 (Place.mapUnits p.2 x)) =
        ∏ p : Place.Above i (.fin u), r • Idele.single p.1 (Place.mapUnits p.2 x) from
        map_prod (MulDistribMulAction.toMonoidHom (Idele E) r) _ _,
      Idele.prod_apply]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [Idele.smul_single]
    have hne : Place.inf u_inf ≠ r • p.1 := by
      intro heq
      rcases p with ⟨u_inf' | w_p, hp⟩
      · cases hp
      · rw [Place.smul_fin] at heq
        cases heq
    exact Idele.single_ne hne _
  rw [h1, one_pow]

lemma ideleTransfer_single_fin_eq_one_of_comap_ne {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (u : FinPlace (orbitField K E o)) (x : (Place.fin u).Completionˣ)
    {w : FinPlace E}
    (hw : w.comap (algebraMap K E) ≠ u.comap (algebraMap K (orbitField K E o))) :
    ideleTransfer o (Idele.single (.fin u) x) (.fin w) = 1 := by
  let F_o := orbitField K E o
  let i := algebraMap F_o E
  rw [ideleTransfer_apply, Idele.prod_apply]
  refine Finset.prod_eq_one fun q _ => ?_
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  rw [ideleCosetTerm_mk, Idele.pow_apply]
  have h1 : (r • Idele.map i (Idele.single (.fin u) x)) (.fin w) = 1 := by
    rw [Idele.map_single,
      show r • (∏ p : Place.Above i (.fin u), Idele.single p.1 (Place.mapUnits p.2 x)) =
        ∏ p : Place.Above i (.fin u), r • Idele.single p.1 (Place.mapUnits p.2 x) from
        map_prod (MulDistribMulAction.toMonoidHom (Idele E) r) _ _,
      Idele.prod_apply]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [Idele.smul_single]
    have hne : Place.fin w ≠ r • p.1 := by
      intro heq
      rcases p with ⟨u_inf | w_p, hp⟩
      · cases hp
      · rw [Place.smul_fin] at heq
        have hwp : r • w_p = w := (Place.fin.inj heq).symm
        have hpu : w_p.comap i = u := Place.fin.inj hp
        apply hw
        rw [← hwp, FinPlace.comap_smul]
        have hcomp : algebraMap K E = i.comp (algebraMap K F_o) :=
          IsScalarTower.algebraMap_eq K F_o E
        rw [hcomp, FinPlace.comap_comp, hpu]
    exact Idele.single_ne hne _
  rw [h1, one_pow]

/-- Uniform open conductor subgroup `H_{0, o} ≤ Idele (orbitField K E o)` independent of
`χ : ToricChar ω S hS hS_fin`. -/
def orbitUniformConductor (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {m : ℕ} (o : WeightOrbit Gal(E/K) m) : Subgroup (Idele (orbitField K E o)) where
  carrier := {α | ideleToToric ω S hS hS_fin (ideleTransfer o α) = 0}
  one_mem' := by simp [ideleToToric_one]
  mul_mem' {a b} ha hb := by
    change ideleToToric ω S hS hS_fin (ideleTransfer o (a * b)) = 0
    rw [map_mul, ideleToToric_mul, ha, hb, add_zero]
  inv_mem' {a} ha := by
    have h : ideleToToric ω S hS hS_fin (ideleTransfer o (a⁻¹ * a)) = 0 := by
      rw [inv_mul_cancel, map_one, ideleToToric_one]
    rw [map_mul, ideleToToric_mul, ha, add_zero] at h
    exact h

lemma orbitUniformConductor_le_ker (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {m : ℕ} (o : WeightOrbit Gal(E/K) m) (χ : ToricChar ω S hS hS_fin) :
    orbitUniformConductor ω S hS hS_fin o ≤
      (pullbackOrbitChar o (toSphericalGrossenchar χ)).toHom.ker := by
  intro α hα
  rw [MonoidHom.mem_ker]
  change toricAddChar χ (ideleToToric ω S hS hS_fin (ideleTransfer o α)) = 1
  rw [hα, AddChar.map_zero_eq_one]

lemma archToricLog_ideleTransfer_single_fin {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    (u : FinPlace (orbitField K E o)) (x : (Place.fin u).Completionˣ) :
    archToricLog (K := K) (E := E) (ideleTransfer o (Idele.single (.fin u) x)) = 0 := by
  ext v w
  dsimp only [archToricLog, Pi.zero_apply]
  have h1 : ∀ w' : InfFiber K E v,
      Real.log ‖(ideleTransfer o (Idele.single (.fin u) x) (.inf w'.1) :
        (Place.inf w'.1).Completion)‖ = 0 := by
    intro w'
    rw [ideleTransfer_single_fin_inf_eq_one o u x w'.1, Units.val_one, norm_one, Real.log_one]
  simp_rw [h1]
  simp

lemma isOpen_comap_orbitUniformConductor (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {m : ℕ} (o : WeightOrbit Gal(E/K) m) (u : FinPlace (orbitField K E o)) :
    IsOpen (((orbitUniformConductor ω S hS hS_fin o).comap (Idele.single (.fin u))) :
      Set (Place.fin u).Completionˣ) := by
  have heq : (((orbitUniformConductor ω S hS hS_fin o).comap (Idele.single (.fin u))) :
      Set (Place.fin u).Completionˣ) =
      (fun x : (Place.fin u).Completionˣ =>
        discToricProj ω S hS hS_fin (ideleTransfer o (Idele.single (.fin u) x))) ⁻¹'
      ({0} : Set (DiscToricSpace ω S hS)) := by
    ext x
    change ideleToToric ω S hS hS_fin (ideleTransfer o (Idele.single (.fin u) x)) = 0 ↔
      discToricProj ω S hS hS_fin (ideleTransfer o (Idele.single (.fin u) x)) = 0
    unfold ideleToToric
    rw [archToricLog_ideleTransfer_single_fin, Prod.mk_eq_zero]
    simp
  rw [heq]
  exact (isOpen_discrete ({0} : Set (DiscToricSpace ω S hS))).preimage
    ((continuous_discToricProj ω S hS hS_fin).comp
      ((continuous_ideleTransfer o).comp (Idele.continuous_single (.fin u))))

lemma subgroup_le_comap_orbitUniformConductor_of_good (ω : Module.Basis ι K E)
    (S : Set (Place K)) (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {m : ℕ} (o : WeightOrbit Gal(E/K) m)
    {u : FinPlace (orbitField K E o)}
    (hu_good : u.comap (algebraMap K (orbitField K E o)) ∉ badEulerPlaces ω S hS_fin) :
    (Place.fin u).subgroup ≤
      (orbitUniformConductor ω S hS hS_fin o).comap (Idele.single (.fin u)) := by
  intro x hx
  let v := u.comap (algebraMap K (orbitField K E o))
  let β := ideleTransfer o (Idele.single (.fin u) x)
  change ideleToToric ω S hS hS_fin β = 0
  unfold ideleToToric
  rw [archToricLog_ideleTransfer_single_fin, Prod.mk_eq_zero]
  refine ⟨rfl, ?_⟩
  have hsingle_ub : Idele.single (.fin u) x ∈ Idele.unitBall (orbitField K E o) := by
    intro p
    change ‖((Idele.single (.fin u) x) p : p.Completion)‖ = 1
    by_cases hp : p = Place.fin u
    · subst hp
      rw [Idele.single_same]
      exact ((Place.fin u).mem_subgroup x).mp hx (Place.not_isInf_fin u)
    · rw [Idele.single_ne hp, Units.val_one, norm_one]
  have hβ_ub : β ∈ Idele.unitBall E := ideleTransfer_mem_unitBall o hsingle_ub
  ext v'
  rw [discToricProj_apply, DFinsupp.zero_apply]
  apply Additive.toMul.injective
  change QuotientGroup.mk (s := localToricKer ω S hS v') (fun w => β w.1) = 1
  rw [QuotientGroup.eq_one_iff]
  by_cases hv' : v' = v
  · subst hv'
    rw [localToricKer_eq_localMaxKer_of_good ω S hS hS_fin hu_good]
    refine (le_sup_right : localMaxCompact K E v ≤ localMaxKer K E v) ?_
    intro p
    exact (p.1.mem_subgroup (β p.1)).mpr fun _ => hβ_ub p.1
  · have hone : (fun w : Place.Above (algebraMap K E) (.fin v') => β w.1) = 1 := by
      funext p
      rcases p with ⟨u_inf | w, hp⟩
      · cases hp
      · have hw_v' : w.comap (algebraMap K E) = v' := Place.fin.inj hp
        exact ideleTransfer_single_fin_eq_one_of_comap_ne o u x (hw_v' ▸ hv')
    rw [hone]
    exact (localToricKer ω S hS v').one_mem

lemma eventually_subgroup_le_comap_orbitUniformConductor (ω : Module.Basis ι K E)
    (S : Set (Place K)) (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {m : ℕ} (o : WeightOrbit Gal(E/K) m) :
    ∀ᶠ u : FinPlace (orbitField K E o) in cofinite,
      (Place.fin u).subgroup ≤
        (orbitUniformConductor ω S hS hS_fin o).comap (Idele.single (.fin u)) := by
  have hcof : ∀ᶠ v : FinPlace K in cofinite, v ∉ badEulerPlaces ω S hS_fin := by
    rw [eventually_cofinite]
    refine (badEulerPlaces ω S hS_fin).finite_toSet.subset fun v hv => ?_
    change ¬ v ∉ badEulerPlaces ω S hS_fin at hv
    exact not_not.mp hv
  have hpull := (FinPlace.tendsto_comap (algebraMap K (orbitField K E o))).eventually hcof
  filter_upwards [hpull] with u hu
  exact subgroup_le_comap_orbitUniformConductor_of_good ω S hS hS_fin o hu

lemma unramified_pullbackOrbitChar_of_good (ω : Module.Basis ι K E)
    (S : Set (Place K)) (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {m : ℕ} (o : WeightOrbit Gal(E/K) m) (χ : ToricChar ω S hS hS_fin)
    {u : FinPlace (orbitField K E o)}
    (hu_good : u.comap (algebraMap K (orbitField K E o)) ∉ badEulerPlaces ω S hS_fin) :
    (pullbackOrbitChar o (toSphericalGrossenchar χ)).Unramified u :=
  SphericalGrossenchar.unramified_of_subgroup_le_ker
    (orbitUniformConductor_le_ker ω S hS hS_fin o χ)
    (subgroup_le_comap_orbitUniformConductor_of_good ω S hS hS_fin o hu_good)

/-! ### Good-place valuation parametrization and Mackey weight-`m` identity -/

/-- Lift of a valuation tuple `a : W_v → ℕ` to `LocalFinProd K E v` via local uniformizers. -/
def goodValLift (v : FinPlace K) (a : FinPlace.Above (algebraMap K E) v → ℕ) :
    LocalFinProd K E v :=
  fun u =>
    let w := (FinPlace.aboveEquiv (algebraMap K E) v).symm u
    Place.mapUnits (show u.1.comap (RingHom.id E) = Place.fin w.1 by
      rw [Place.comap_id]
      exact (congrArg Subtype.val ((FinPlace.aboveEquiv (algebraMap K E) v).apply_symm_apply u)).symm)
      (w.1.uniformizer ^ (a w))

omit [IsGalois K E] in
lemma ord_goodValLift (v : FinPlace K) (a : FinPlace.Above (algebraMap K E) v → ℕ)
    (w : FinPlace.Above (algebraMap K E) v) :
    w.1.ord (goodValLift v a (finAboveToPlace w)) = (a w : ℤ) := by
  let e_abv := FinPlace.aboveEquiv (algebraMap K E) v
  have hsymm : e_abv.symm (finAboveToPlace w) = w :=
    e_abv.symm_apply_apply w
  unfold goodValLift
  rw [FinPlace.ord_eq_iff, Place.norm_mapUnits, hsymm, w.1.norm_eq,
    FinPlace.ord_pow, w.1.ord_uniformizer, mul_one]

lemma localValInv_goodValLift (v : FinPlace K) (w₀ : FinPlace.Above (algebraMap K E) v)
    (a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0}) :
    (localValInv v w₀ (QuotientGroup.mk (goodValLift v a.1))).2 = a.1 := by
  change (localValInvRaw v w₀ (goodValLift v a.1)).2 = a.1
  unfold localValInvRaw
  dsimp only
  let n (w : FinPlace.Above (algebraMap K E) v) : ℤ :=
    w.1.ord (goodValLift v a.1 (finAboveToPlace w))
  have hn : ∀ w, n w = (a.1 w : ℤ) := ord_goodValLift v a.1
  have hmin0 : univ.inf' univ_nonempty n = 0 := by
    apply le_antisymm
    · obtain ⟨w₁, hw₁⟩ := a.2
      calc
        univ.inf' univ_nonempty n ≤ n w₁ := Finset.inf'_le n (mem_univ w₁)
        _ = 0 := by rw [hn w₁, hw₁, Nat.cast_zero]
    · refine Finset.le_inf' univ_nonempty n fun w _ => ?_
      rw [hn w]
      exact Nat.cast_nonneg _
  funext w
  change (n w - univ.inf' univ_nonempty n).toNat = a.1 w
  rw [hmin0, sub_zero, hn w, Int.toNat_natCast]

/-- Canonical equivalence `{a : W_v → ℕ // ∃ w, a w = 0} ≃ LocalDiscQuot ω S hS v` at every
good unramified finite place `v ∉ badEulerPlaces ω S hS_fin`. -/
def goodLocalQuotEquiv (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin) :
    {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0} ≃
      LocalDiscQuot ω S hS v := by
  let w₀ : FinPlace.Above (algebraMap K E) v := Classical.arbitrary _
  obtain ⟨_, _, hunr⟩ := (not_mem_badEulerPlaces_iff ω S hS_fin v).mp hv
  have he1 : w₀.1.relE (algebraMap K E) = 1 := hunr w₀
  have hbij := localMaxQuotHom_bijective_of_good ω S hS hS_fin hv
  let toQuot (a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0}) :
      LocalDiscQuot ω S hS v :=
    Additive.ofMul (QuotientGroup.mk (s := localToricKer ω S hS v) (goodValLift v a.1))
  refine Equiv.ofBijective toQuot ⟨?_, ?_⟩
  · intro a₁ a₂ h
    apply Subtype.ext
    have hmul : QuotientGroup.mk (s := localToricKer ω S hS v) (goodValLift v a₁.1) =
        QuotientGroup.mk (s := localToricKer ω S hS v) (goodValLift v a₂.1) :=
      Additive.ofMul.injective h
    have hmax : QuotientGroup.mk (s := localMaxKer K E v) (goodValLift v a₁.1) =
        QuotientGroup.mk (s := localMaxKer K E v) (goodValLift v a₂.1) :=
      congrArg (localMaxQuotHom ω S hS v) hmul
    have hinv := congrArg Prod.snd (congrArg (localValInv v w₀) hmax)
    rwa [localValInv_goodValLift, localValInv_goodValLift] at hinv
  · intro q
    let q_max := localMaxQuotHom ω S hS v (Additive.toMul q)
    obtain ⟨tv, htv⟩ := QuotientGroup.mk_surjective q_max
    let n (w : FinPlace.Above (algebraMap K E) v) : ℤ :=
      w.1.ord (tv (finAboveToPlace w))
    let n_min : ℤ := univ.inf' univ_nonempty n
    obtain ⟨wm, _, hwm⟩ := Finset.exists_mem_eq_inf' univ_nonempty n
    let a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0} :=
      ⟨fun w => (n w - n_min).toNat, ⟨wm, by dsimp only [n_min]; rw [hwm, sub_self]; rfl⟩⟩
    refine ⟨a, ?_⟩
    apply Additive.toMul.injective
    apply hbij.1
    change QuotientGroup.mk (s := localMaxKer K E v) (goodValLift v a.1) = q_max
    rw [← htv]
    apply localValInv_injective v w₀
    apply Prod.ext
    · apply Fin.ext
      have hlt1 := (localValInv v w₀ (QuotientGroup.mk (goodValLift v a.1))).1.2
      have hlt2 := (localValInv v w₀ (QuotientGroup.mk tv)).1.2
      omega
    · rw [localValInv_goodValLift]
      rfl

lemma goodLocalQuotEquiv_zero (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin)
    (hz : ∃ w : FinPlace.Above (algebraMap K E) v, (0 : FinPlace.Above (algebraMap K E) v → ℕ) w = 0) :
    goodLocalQuotEquiv ω S hS hS_fin hv ⟨0, hz⟩ = 0 := by
  let w₀ : FinPlace.Above (algebraMap K E) v := Classical.arbitrary _
  obtain ⟨_, _, hunr⟩ := (not_mem_badEulerPlaces_iff ω S hS_fin v).mp hv
  have he1 : w₀.1.relE (algebraMap K E) = 1 := hunr w₀
  have hbij := localMaxQuotHom_bijective_of_good ω S hS hS_fin hv
  apply Additive.toMul.injective
  apply hbij.1
  change localMaxQuotHom ω S hS v (Additive.toMul (goodLocalQuotEquiv ω S hS hS_fin hv ⟨0, hz⟩)) =
    localMaxQuotHom ω S hS v 1
  rw [map_one]
  apply localValInv_injective v w₀
  have h1 : (localValInv v w₀ (localMaxQuotHom ω S hS v
      (Additive.toMul (goodLocalQuotEquiv ω S hS hS_fin hv ⟨0, hz⟩)))).2 = 0 :=
    localValInv_goodValLift v w₀ ⟨0, hz⟩
  have h2 : (localValInv v w₀ 1).2 = 0 := by
    change (localValInvRaw v w₀ 1).2 = 0
    unfold localValInvRaw
    dsimp only
    have hord1 : ∀ w : FinPlace.Above (algebraMap K E) v,
        w.1.ord ((1 : LocalFinProd K E v) (finAboveToPlace w)) = 0 := by
      intro w
      change w.1.ord 1 = 0
      simp
    simp_rw [hord1]
    have hinf0 : univ.inf' univ_nonempty (fun _ : FinPlace.Above (algebraMap K E) v => (0 : ℤ)) = 0 :=
      Finset.inf'_const univ_nonempty (0 : ℤ)
    rw [hinf0]
    rfl
  apply Prod.ext
  · apply Fin.ext
    have hlt1 := (localValInv v w₀ (localMaxQuotHom ω S hS v
      (Additive.toMul (goodLocalQuotEquiv ω S hS hS_fin hv ⟨0, hz⟩)))).1.2
    have hlt2 := (localValInv v w₀ 1).1.2
    omega
  · rw [h1, h2]

lemma localDiscToricHeight_goodLocalQuotEquiv (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin)
    (w₀ : FinPlace.Above (algebraMap K E) v)
    (a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0}) :
    localDiscToricHeight ω S hS v (goodLocalQuotEquiv ω S hS hS_fin hv a) =
      (v.asIdeal.absNorm : ℝ) ^
        (w₀.1.relF (algebraMap K E) * ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w) := by
  rw [localDiscToricHeight_eq_pow_localValInv ω S hS v w₀]
  have hmax : localMaxQuotHom ω S hS v
      (Additive.toMul (goodLocalQuotEquiv ω S hS hS_fin hv a)) =
      QuotientGroup.mk (s := localMaxKer K E v) (goodValLift v a.1) := rfl
  rw [hmax, localValInv_goodValLift]

lemma localDiscCampanaFactor_goodLocalQuotEquiv (ω : Module.Basis ι K E) (m : ℕ)
    (S : Set (Place K)) (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin)
    (w₀ : FinPlace.Above (algebraMap K E) v)
    (a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0}) :
    localDiscCampanaFactor ω m S hS v (goodLocalQuotEquiv ω S hS hS_fin hv a) =
      if (∑ w : FinPlace.Above (algebraMap K E) v, a.1 w) = 0 ∨
          m ≤ w₀.1.relF (algebraMap K E) * ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w
      then 1 else 0 := by
  obtain ⟨hvS, hwt, _⟩ := (not_mem_badEulerPlaces_iff ω S hS_fin v).mp hv
  have hH : localToricHeightLocal K E (.fin v) (goodValLift v a.1) =
      (v.asIdeal.absNorm : ℝ) ^
        (w₀.1.relF (algebraMap K E) * ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w) :=
    localDiscToricHeight_goodLocalQuotEquiv ω S hS hS_fin hv w₀ a
  change localCampanaFactorLocal ω m S v (goodValLift v a.1) = _
  unfold localCampanaFactorLocal
  rw [ite_eq_right hvS]
  dsimp only
  rw [hwt (goodValLift v a.1), hH]
  have hqv_gt1 : 1 < (v.asIdeal.absNorm : ℝ) := one_lt_absNorm_real v
  have hf_pos : 0 < w₀.1.relF (algebraMap K E) := w₀.1.relF_pos (algebraMap K E)
  have heq1 : ((v.asIdeal.absNorm : ℝ) ^
      (w₀.1.relF (algebraMap K E) * ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w) = 1) ↔
      (∑ w : FinPlace.Above (algebraMap K E) v, a.1 w) = 0 := by
    constructor
    · intro h1
      by_contra hne
      have hpos : 0 < w₀.1.relF (algebraMap K E) *
          ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w :=
        Nat.mul_pos hf_pos (Nat.pos_of_ne_zero hne)
      exact (one_lt_pow₀ hqv_gt1 hpos.ne').ne' h1
    · intro h0
      rw [h0, mul_zero, pow_zero]
  have hlem : ((v.asIdeal.absNorm : ℝ) ^ m ≤
      (v.asIdeal.absNorm : ℝ) ^
        (w₀.1.relF (algebraMap K E) * ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w)) ↔
      m ≤ w₀.1.relF (algebraMap K E) * ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w :=
    pow_le_pow_iff_right₀ hqv_gt1
  simp only [heq1, hlem]

/-- Explicit finite-place idele realizing `goodValLift v a`. -/
def goodValIdele (v : FinPlace K) (a : FinPlace.Above (algebraMap K E) v → ℕ) : Idele E :=
  ∏ w : FinPlace.Above (algebraMap K E) v,
    Idele.single (.fin w.1) (w.1.uniformizer ^ (a w))

lemma ideleToToric_goodValIdele (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin)
    (a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0}) :
    ideleToToric ω S hS hS_fin (goodValIdele v a.1) =
      (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS)
        v (goodLocalQuotEquiv ω S hS hS_fin hv a)) := by
  let t := goodValIdele v a.1
  have hinf : ∀ u_inf : InfinitePlace E, t (.inf u_inf) = 1 := by
    intro u_inf
    dsimp only [t, goodValIdele]
    rw [Idele.prod_apply]
    refine Finset.prod_eq_one fun w _ => ?_
    exact Idele.single_ne (by simp) _
  have harch0 : archToricLog (K := K) (E := E) t = 0 := by
    ext v_inf u
    dsimp only [archToricLog, Pi.zero_apply]
    have h1 : ∀ w' : InfFiber K E v_inf,
        Real.log ‖(t (.inf w'.1) : (Place.inf w'.1).Completion)‖ = 0 := by
      intro w'
      rw [hinf w'.1, Units.val_one, norm_one, Real.log_one]
    simp_rw [h1]
    simp
  unfold ideleToToric
  refine Prod.ext harch0 ?_
  ext v'
  rw [discToricProj_apply]
  by_cases hv' : v' = v
  · subst v'
    rw [DFinsupp.single_eq_same]
    apply Additive.toMul.injective
    change QuotientGroup.mk (s := localToricKer ω S hS v) (fun u => t u.1) =
      QuotientGroup.mk (s := localToricKer ω S hS v) (goodValLift v a.1)
    rw [QuotientGroup.eq, localToricKer_eq_localMaxKer_of_good ω S hS hS_fin hv]
    refine (le_sup_right : localMaxCompact K E v ≤ localMaxKer K E v) ?_
    intro u
    let e_abv := FinPlace.aboveEquiv (algebraMap K E) v
    let w := e_abv.symm u
    have hu : u = finAboveToPlace w := (e_abv.apply_symm_apply u).symm
    rw [hu]
    refine ((Place.fin w.1).mem_subgroup _).mpr fun _ => ?_
    rw [← FinPlace.ord_eq_zero_iff]
    change w.1.ord ((t (.fin w.1))⁻¹ * goodValLift v a.1 (finAboveToPlace w)) = 0
    rw [FinPlace.ord_mul, FinPlace.ord_inv, ord_goodValLift]
    have ht_w : t (.fin w.1) = w.1.uniformizer ^ (a.1 w) := by
      dsimp only [t, goodValIdele]
      rw [Idele.prod_apply, Finset.prod_eq_single w]
      · exact Idele.single_same (.fin w.1) _
      · intro w' _ hw'
        have hne : Place.fin w.1 ≠ Place.fin w'.1 := fun h =>
          hw' (Subtype.ext (Place.fin.inj h).symm)
        exact Idele.single_ne hne _
      · intro h; exact (h (mem_univ w)).elim
    rw [ht_w, FinPlace.ord_pow, w.1.ord_uniformizer, mul_one, neg_add_cancel]
  · rw [DFinsupp.single_eq_of_ne hv']
    apply Additive.toMul.injective
    change QuotientGroup.mk (s := localToricKer ω S hS v') (fun u => t u.1) = 1
    rw [QuotientGroup.eq_one_iff]
    have hone : (fun u : Place.Above (algebraMap K E) (.fin v') => t u.1) = 1 := by
      funext p_u
      rcases p_u with ⟨u_inf | w', hu'⟩
      · cases hu'
      · dsimp only [t, goodValIdele]
        rw [Idele.prod_apply]
        refine Finset.prod_eq_one fun w _ => ?_
        have hne : Place.fin w' ≠ Place.fin w.1 := by
          intro h
          have hw_eq : w.1 = w' := (Place.fin.inj h).symm
          exact hv' ((Place.fin.inj hu').symm.trans (hw_eq ▸ w.2))
        exact Idele.single_ne hne _
    rw [hone]
    exact (localToricKer ω S hS v').one_mem

lemma toricAddChar_goodLocalQuotEquiv (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin)
    (χ : ToricChar ω S hS hS_fin)
    (a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0}) :
    toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS)
      v (goodLocalQuotEquiv ω S hS hS_fin hv a)) =
      toSphericalGrossenchar χ (goodValIdele v a.1) := by
  change toricAddChar χ _ = toricAddChar χ (ideleToToric ω S hS hS_fin (goodValIdele v a.1))
  rw [ideleToToric_goodValIdele ω S hS hS_fin hv a]

/-- Bijection between good-place weight-`m` valuation tuples and `D_v`-fixed boundary weight
vectors `w ∈ (Γ_{M°}(Gal(E/K), m))^{D_v}` at an unramified place `v`. -/
def goodWeightVecEquiv {v : FinPlace K}
    (hunr : ∀ w : FinPlace.Above (algebraMap K E) v, w.1.relE (algebraMap K E) = 1)
    (vTilde : FinPlace.Above (algebraMap K E) v) (m : ℕ) :
    {a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0} //
      vTilde.1.relF (algebraMap K E) *
        ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w = m} ≃
    {wt : WeightVec Gal(E/K) m //
      ∀ d : MulAction.stabilizer Gal(E/K) (Place.fin vTilde.1),
        (d : Gal(E/K)) • wt = wt} := by
  classical
  let W_v := FinPlace.Above (algebraMap K E) v
  let D_v := MulAction.stabilizer Gal(E/K) (Place.fin vTilde.1)
  let f_v := vTilde.1.relF (algebraMap K E)
  let orbMap (g : Gal(E/K)) : W_v :=
    ⟨g • vTilde.1, (FinPlace.comap_smul g vTilde.1).trans vTilde.2⟩
  have hcard_fib : ∀ w : W_v, (univ.filter (fun g : Gal(E/K) => orbMap g = w)).card = f_v := by
    intro w
    have hcard1 := Place.card_smul (finAboveToPlace w) (finAboveToPlace vTilde)
    rw [FinPlace.relDeg_fin, hunr vTilde, one_mul] at hcard1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard1
    have hfilt : univ.filter (fun g : Gal(E/K) => orbMap g = w) =
        univ.filter (fun g : Gal(E/K) => g • Place.fin vTilde.1 = Place.fin w.1) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbMap,
        Place.smul_fin, Place.fin.injEq]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [hfilt]
    exact hcard1
  have hsum_orb : ∀ b : W_v → ℕ,
      (∑ g : Gal(E/K), b (orbMap g)) = f_v * ∑ w : W_v, b w := by
    intro b
    rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := orbMap)
      (fun g _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : (∑ g ∈ univ.filter (fun g : Gal(E/K) => orbMap g = w), b (orbMap g)) =
        ∑ _g ∈ univ.filter (fun g : Gal(E/K) => orbMap g = w), b w :=
      Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
    rw [h1, Finset.sum_const, smul_eq_mul, hcard_fib w]
  let toWt :
      {a : {a : W_v → ℕ // ∃ w, a w = 0} // f_v * ∑ w : W_v, a.1 w = m} →
      {wt : WeightVec Gal(E/K) m // ∀ d : D_v, (d : Gal(E/K)) • wt = wt} :=
    fun a =>
      ⟨{ toFun := fun g => a.1.1 (orbMap g)
         exists_zero := by
           obtain ⟨w₀, hw₀⟩ := a.1.2
           obtain ⟨g₀, hg₀⟩ := FinPlace.exists_smul (vTilde.2.trans w₀.2.symm)
           refine ⟨g₀, ?_⟩
           have horb : orbMap g₀ = w₀ := Subtype.ext hg₀
           rw [horb, hw₀]
         sum_eq := (hsum_orb a.1.1).trans a.2 },
       fun d => WeightVec.ext fun g => by
         change a.1.1 (orbMap (g * d.1)) = a.1.1 (orbMap g)
         have hd_fix : d.1 • vTilde.1 = vTilde.1 := by
           have h1 : d.1 • Place.fin vTilde.1 = Place.fin vTilde.1 := d.2
           exact Place.fin.inj h1
         have horb : orbMap (g * d.1) = orbMap g := by
           apply Subtype.ext
           change (g * d.1) • vTilde.1 = g • vTilde.1
           rw [mul_smul, hd_fix]
         rw [horb]⟩
  refine Equiv.ofBijective toWt ⟨?_, ?_⟩
  · intro a₁ a₂ h
    apply Subtype.ext; apply Subtype.ext
    funext w
    obtain ⟨g, hg⟩ := FinPlace.exists_smul (vTilde.2.trans w.2.symm)
    have horb : orbMap g = w := Subtype.ext hg
    have hval := congrArg (fun x => (x.1 : WeightVec Gal(E/K) m) g) h
    change a₁.1.1 (orbMap g) = a₂.1.1 (orbMap g) at hval
    rwa [horb] at hval
  · intro wt
    choose g_sec hg_sec using fun w : W_v => FinPlace.exists_smul (vTilde.2.trans w.2.symm)
    let b (w : W_v) : ℕ := wt.1 (g_sec w)
    have hb_orb : ∀ g : Gal(E/K), b (orbMap g) = wt.1 g := by
      intro g
      dsimp only [b]
      have heq_smul : (g_sec (orbMap g)) • vTilde.1 = g • vTilde.1 := hg_sec (orbMap g)
      have hmem : g⁻¹ * g_sec (orbMap g) ∈ D_v := by
        rw [MulAction.mem_stabilizer_iff, Place.smul_fin]
        apply congrArg Place.fin
        rw [mul_smul, heq_smul, inv_smul_smul]
      have hfix := congrArg (fun v : WeightVec Gal(E/K) m => v g) (wt.2 ⟨_, hmem⟩)
      change wt.1 (g * (g⁻¹ * g_sec (orbMap g))) = wt.1 g at hfix
      rwa [mul_inv_cancel_left] at hfix
    have hb_zero : ∃ w : W_v, b w = 0 := by
      obtain ⟨g₀, hg₀⟩ := wt.1.exists_coe_zero
      exact ⟨orbMap g₀, (hb_orb g₀).trans hg₀⟩
    have hb_sum : f_v * ∑ w : W_v, b w = m := by
      rw [← hsum_orb b]
      have h1 : (∑ g : Gal(E/K), b (orbMap g)) = ∑ g : Gal(E/K), wt.1 g :=
        Finset.sum_congr rfl fun g _ => hb_orb g
      rw [h1, wt.1.sum_coe]
    refine ⟨⟨⟨b, hb_zero⟩, hb_sum⟩, ?_⟩
    apply Subtype.ext
    ext g
    exact hb_orb g

omit [IsGalois K E] in
instance fintypeGoodWeightTuple {v : FinPlace K}
    (vTilde : FinPlace.Above (algebraMap K E) v) (m : ℕ) :
    Fintype {a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0} //
      vTilde.1.relF (algebraMap K E) *
        ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w = m} := by
  let W_v := FinPlace.Above (algebraMap K E) v
  have hf_pos : 0 < vTilde.1.relF (algebraMap K E) := vTilde.1.relF_pos (algebraMap K E)
  let B_box : Set (W_v → ℕ) := Set.univ.pi fun _ => Set.Iic m
  have hB_fin : B_box.Finite := Set.Finite.pi fun _ => Set.finite_Iic m
  have hsub_fin : {a : {a : W_v → ℕ // ∃ w, a w = 0} |
      vTilde.1.relF (algebraMap K E) * ∑ w : W_v, a.1 w = m}.Finite := by
    refine (hB_fin.preimage Subtype.val_injective.injOn).subset fun a ha w _ => ?_
    change a.1 w ≤ m
    calc
      a.1 w ≤ ∑ w' : W_v, a.1 w' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
      _ ≤ vTilde.1.relF (algebraMap K E) * ∑ w' : W_v, a.1 w' :=
        Nat.le_mul_of_pos_left _ hf_pos
      _ = m := ha
  exact hsub_fin.fintype

/-- Exact Mackey identification of the weight-`m` Fourier coefficient at a good unramified place
`v ∉ badEulerPlaces ω S hS_fin` with the sum of degree-`1` Frobenius Euler coefficients across all
Galois orbits `o : WeightOrbit Gal(E/K) m`. -/
lemma goodPlace_weight_m_sum_eq_mackey [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin)
    (vTilde : FinPlace.Above (algebraMap K E) v)
    (χ : ToricChar ω S hS hS_fin) :
    (∑ a : {a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0} //
        vTilde.1.relF (algebraMap K E) *
          ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w = m},
      toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS)
        v (goodLocalQuotEquiv ω S hS hS_fin hv a.1))) =
      ∑ o : WeightOrbit Gal(E/K) m,
        ∑ u : {u : FinPlace.Above (algebraMap K (orbitField K E o)) v //
            u.1.relF (algebraMap K (orbitField K E o)) = 1},
          (pullbackOrbitChar o (toSphericalGrossenchar χ)).euler u.1.1 := by
  classical
  obtain ⟨_, _, hunr⟩ := (not_mem_badEulerPlaces_iff ω S hS_fin v).mp hv
  let D_v := MulAction.stabilizer Gal(E/K) (Place.fin vTilde.1)
  let ψ := toSphericalGrossenchar χ
  let eqvW := goodWeightVecEquiv hunr vTilde m
  simp_rw [toricAddChar_goodLocalQuotEquiv ω S hS hS_fin hv χ]
  rw [← eqvW.symm.sum_comp]
  let f_wt (wt : WeightVec Gal(E/K) m) : ℂ :=
    if hfix : ∀ d : D_v, (d : Gal(E/K)) • wt = wt then
      ψ (goodValIdele v (eqvW.symm ⟨wt, hfix⟩).1.1)
    else 0
  have hlhs_filt :
      (∑ wt : {wt : WeightVec Gal(E/K) m // ∀ d : D_v, (d : Gal(E/K)) • wt = wt},
        ψ (goodValIdele v (eqvW.symm wt).1.1)) =
      ∑ wt ∈ univ.filter (fun wt : WeightVec Gal(E/K) m => ∀ d : D_v, (d : Gal(E/K)) • wt = wt),
        f_wt wt := by
    refine Finset.sum_bij (fun wt _ => wt.1)
      (fun wt _ => Finset.mem_filter.mpr ⟨mem_univ _, wt.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun wt hwt => ⟨⟨wt, (Finset.mem_filter.mp hwt).2⟩, mem_univ _, rfl⟩)
      (fun wt _ => ?_)
    dsimp only [f_wt]
    rw [dite_eq_left wt.2]
  rw [hlhs_filt, mackey_fixed_orbit_sum D_v f_wt]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hcoset_sub :
      (∑ q ∈ univ.filter (fun q : Gal(E/K) ⧸ orbitStab o => ∀ d : D_v, (d : Gal(E/K)) • q = q),
        f_wt (orbitCosetEval o q)) =
      ∑ q : {q : Gal(E/K) ⧸ orbitStab o // ∀ d : D_v, (d : Gal(E/K)) • q = q},
        f_wt (orbitCosetEval o q.1) := by
    symm
    exact Finset.sum_bij (fun q _ => q.1)
      (fun q _ => Finset.mem_filter.mpr ⟨mem_univ _, q.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hcoset_sub]
  let eqvDeg1 := fixedCosetEquivDegreeOnePlace o hunr vTilde
  rw [← eqvDeg1.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hwt_fix : ∀ d : D_v, (d : Gal(E/K)) • orbitCosetEval o q.1 = orbitCosetEval o q.1 :=
    (orbitCosetEval_fixed_iff o D_v q.1).mpr q.2
  dsimp only [f_wt]
  rw [dite_eq_left hwt_fix]
  set a_q := eqvW.symm ⟨orbitCosetEval o q.1, hwt_fix⟩
  set u_q := (eqvDeg1 q).1.1
  have hu_over : u_q.comap (algebraMap K (orbitField K E o)) = v := (eqvDeg1 q).1.2
  have hu_good : u_q.comap (algebraMap K (orbitField K E o)) ∉ badEulerPlaces ω S hS_fin :=
    hu_over.symm ▸ hv
  have hunr_u : (pullbackOrbitChar o ψ).Unramified u_q :=
    unramified_pullbackOrbitChar_of_good ω S hS hS_fin o χ hu_good
  have heul_eq : (pullbackOrbitChar o ψ).euler u_q =
      ψ (ideleTransfer o (Idele.single (.fin u_q) u_q.uniformizer)) := by
    unfold SphericalGrossenchar.euler
    rw [ite_eq_left hunr_u]
    rfl
  rw [heul_eq]
  let β_q := ideleTransfer o (Idele.single (.fin u_q) u_q.uniformizer)
  obtain ⟨_, _, hβ_ord⟩ := ideleTransfer_single_degreeOnePlace o hunr vTilde q
  suffices htoric_eq :
      ideleToToric ω S hS hS_fin (goodValIdele v a_q.1.1) =
        ideleToToric ω S hS hS_fin β_q by
    change toricAddChar χ (ideleToToric ω S hS hS_fin (goodValIdele v a_q.1.1)) =
      toricAddChar χ (ideleToToric ω S hS hS_fin β_q)
    rw [htoric_eq]
  rw [ideleToToric_goodValIdele ω S hS hS_fin hv a_q.1]
  unfold ideleToToric
  rw [archToricLog_ideleTransfer_single_fin]
  refine Prod.ext rfl ?_
  ext v'
  rw [discToricProj_apply]
  by_cases hv' : v' = v
  · subst v'
    rw [DFinsupp.single_eq_same]
    apply Additive.toMul.injective
    change QuotientGroup.mk (s := localToricKer ω S hS v) (goodValLift v a_q.1.1) =
      QuotientGroup.mk (s := localToricKer ω S hS v) (fun p => β_q p.1)
    rw [QuotientGroup.eq, localToricKer_eq_localMaxKer_of_good ω S hS hS_fin hv]
    refine (le_sup_right : localMaxCompact K E v ≤ localMaxKer K E v) ?_
    intro p
    let e_abv := FinPlace.aboveEquiv (algebraMap K E) v
    let w := e_abv.symm p
    have hp : p = finAboveToPlace w := (e_abv.apply_symm_apply p).symm
    rw [hp]
    refine ((Place.fin w.1).mem_subgroup _).mpr fun _ => ?_
    rw [← FinPlace.ord_eq_zero_iff]
    change w.1.ord ((goodValLift v a_q.1.1 (finAboveToPlace w))⁻¹ * β_q (.fin w.1)) = 0
    rw [FinPlace.ord_mul, FinPlace.ord_inv, ord_goodValLift]
    obtain ⟨g, hg⟩ := FinPlace.exists_smul (vTilde.2.trans w.2.symm)
    have hw_g : w = ⟨g • vTilde.1, (FinPlace.comap_smul g vTilde.1).trans vTilde.2⟩ :=
      Subtype.ext hg.symm
    have ha_w : a_q.1.1 w = orbitCosetEval o q.1 g := by
      have happ : (eqvW a_q).1 g = orbitCosetEval o q.1 g := by
        dsimp only [a_q]
        rw [Equiv.apply_symm_apply]
      rw [hw_g]
      exact happ
    have hβ_w : w.1.ord (β_q (.fin w.1)) = ((orbitCosetEval o q.1 g : ℕ) : ℤ) := by
      have h1 := hβ_ord g
      rwa [hg] at h1
    rw [ha_w, hβ_w, neg_add_cancel]
  · rw [DFinsupp.single_eq_of_ne hv']
    apply Additive.toMul.injective
    change 1 = QuotientGroup.mk (s := localToricKer ω S hS v') (fun p => β_q p.1)
    symm
    rw [QuotientGroup.eq_one_iff]
    have hone : (fun p : Place.Above (algebraMap K E) (.fin v') => β_q p.1) = 1 := by
      funext p_u
      rcases p_u with ⟨u_inf | w', hp⟩
      · cases hp
      · have hw_v' : w'.comap (algebraMap K E) = v' := Place.fin.inj hp
        exact ideleTransfer_single_fin_eq_one_of_comap_ne o u_q u_q.uniformizer
          (hu_over ▸ hw_v' ▸ hv')
    rw [hone]
    exact (localToricKer ω S hS v').one_mem

/-! ### Local and global regularized Euler factors -/

/-- Inverse orbit-product Euler factor at `v : FinPlace K`:
`∏_{o ∈ WeightOrbit Gal(E/K) m} ∏_{u ∣ v in F_o} (1 - (χ ∘ Φ_o)(π_u) N(u)^{-m s})`. -/
def localOrbitEulerDen [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) (s : ℂ) (χ : ToricChar ω S hS hS_fin) : ℂ :=
  ∏ o : WeightOrbit Gal(E/K) m,
    ∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
      (pullbackOrbitChar o (toSphericalGrossenchar χ)).eulerDen u.1 ((m : ℂ) * s)

/-- Multiplication-only local regularized Euler factor at `v : FinPlace K`. -/
def localRegFactor [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) (s : ℂ) (χ : ToricChar ω S hS hS_fin) : ℂ :=
  localDiscFourier ω m S hS hS_fin v s χ *
    localOrbitEulerDen ω m S hS hS_fin v s χ

/-- Global regularized finite-place Euler product `G(s, χ) = ∏'_v localRegFactor v s χ`. -/
def globalRegEuler [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (s : ℂ) (χ : ToricChar ω S hS hS_fin) : ℂ :=
  ∏' v : FinPlace K, localRegFactor ω m S hS hS_fin v s χ

lemma differentiable_localOrbitEulerDen [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) (χ : ToricChar ω S hS hS_fin) :
    Differentiable ℂ (fun s => localOrbitEulerDen ω m S hS hS_fin v s χ) := by
  intro s
  unfold localOrbitEulerDen
  refine differentiableAt_finset_prod_complex univ _ s fun o _ => ?_
  refine differentiableAt_finset_prod_complex univ _ s fun u _ => ?_
  exact (((pullbackOrbitChar o (toSphericalGrossenchar χ)).analyticAt_eulerDen
    u.1 ((m : ℂ) * s)).differentiableAt).comp s ((differentiableAt_const _).mul differentiableAt_id)

lemma differentiableOn_localRegFactor [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) (χ : ToricChar ω S hS hS_fin) :
    DifferentiableOn ℂ (fun s => localRegFactor ω m S hS hS_fin v s χ)
      {s : ℂ | 0 < s.re} :=
  (differentiableOn_localDiscFourier ω m S hS hS_fin v χ).mul
    (differentiable_localOrbitEulerDen ω m S hS hS_fin v χ).differentiableOn

lemma card_above_orbitField_le {m : ℕ} (o : WeightOrbit Gal(E/K) m) (v : FinPlace K) :
    Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) ≤
      Module.finrank K E := by
  let F_o := orbitField K E o
  let i := algebraMap K F_o
  have h1 : Fintype.card (FinPlace.Above i v) ≤
      ∑ u : Place.Above i (.fin v), u.1.relDeg i := by
    rw [Fintype.card_congr (FinPlace.aboveEquiv i v)]
    calc
      Fintype.card (Place.Above i (.fin v)) = ∑ _u : Place.Above i (.fin v), 1 := by simp
      _ ≤ ∑ u : Place.Above i (.fin v), u.1.relDeg i :=
        Finset.sum_le_sum fun u _ => Place.relDeg_pos i u.1
  rw [Place.sum_relDeg K F_o (.fin v)] at h1
  have hdvd : Module.finrank K F_o ≤ Module.finrank K E := by
    rw [← Module.finrank_mul_finrank K F_o E]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  exact h1.trans hdvd

lemma norm_localOrbitEulerDen_le_of_re_nonneg [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (v : FinPlace K) {s : ℂ} (hs : 0 ≤ s.re) (χ : ToricChar ω S hS hS_fin) :
    ‖localOrbitEulerDen ω m S hS hS_fin v s χ‖ ≤
      (2 : ℝ) ^ (orbitExponent Gal(E/K) m * Module.finrank K E) := by
  unfold localOrbitEulerDen
  rw [Complex.norm_prod]
  calc
    ∏ o : WeightOrbit Gal(E/K) m,
        ‖∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
          (pullbackOrbitChar o (toSphericalGrossenchar χ)).eulerDen u.1 ((m : ℂ) * s)‖ ≤
      ∏ _o : WeightOrbit Gal(E/K) m, (2 : ℝ) ^ Module.finrank K E := by
      gcongr with o _
      rw [Complex.norm_prod]
      calc
        ∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
            ‖(pullbackOrbitChar o (toSphericalGrossenchar χ)).eulerDen u.1 ((m : ℂ) * s)‖ ≤
          ∏ _u : FinPlace.Above (algebraMap K (orbitField K E o)) v, (2 : ℝ) := by
          gcongr with u _
          unfold SphericalGrossenchar.eulerDen
          have h1 := norm_sub_le (1 : ℂ)
            ((pullbackOrbitChar o (toSphericalGrossenchar χ)).euler u.1 *
              (u.1.asIdeal.absNorm : ℂ) ^ (-((m : ℂ) * s)))
          rw [norm_one] at h1
          have hterm := (pullbackOrbitChar o (toSphericalGrossenchar χ)).norm_euler_term_le
            u.1 ((m : ℂ) * s)
          have hre_nn : 0 ≤ ((m : ℂ) * s).re := by
            simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
            exact mul_nonneg (Nat.cast_nonneg m) hs
          have hq1 : (1 : ℝ) ≤ (u.1.asIdeal.absNorm : ℝ) :=
            (one_lt_absNorm_real v).le.trans
              (by
                rw [FinPlace.absNorm_relF u.2, Nat.cast_pow]
                exact le_self_pow₀ (one_lt_absNorm_real v).le
                  (u.1.relF_pos (algebraMap K (orbitField K E o))).ne')
          have hrpow1 : (u.1.asIdeal.absNorm : ℝ) ^ (-((m : ℂ) * s).re) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hq1 (neg_nonpos.mpr hre_nn)
          linarith
        _ = (2 : ℝ) ^ Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) := by
          rw [Finset.prod_const, Finset.card_univ]
        _ ≤ (2 : ℝ) ^ Module.finrank K E :=
          pow_le_pow_right₀ (by norm_num) (card_above_orbitField_le o v)
    _ = (2 : ℝ) ^ (orbitExponent Gal(E/K) m * Module.finrank K E) := by
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
      rfl

/-- Uniform character-independent `O(q_v^{-(1 + 1/(4m))})` bound on
`‖localRegFactor v s χ - 1‖` across all good places `v ∉ badEulerPlaces` and all
`s.re ≥ (1 - 1 / (2 * (m + 1))) / m`. -/
theorem exists_good_localRegFactor_bound [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ∃ C_good : ℝ, 0 < C_good ∧
      ∀ {v : FinPlace K}, v ∉ badEulerPlaces ω S hS_fin →
        ∀ {s : ℂ}, (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ) ≤ s.re →
          ∀ (χ : ToricChar ω S hS hS_fin),
            ‖localRegFactor ω m S hS hS_fin v s χ - 1‖ ≤
              C_good * (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (m : ℝ)))) := by
  classical
  let d : ℕ := Module.finrank K E
  let b : ℕ := orbitExponent Gal(E/K) m
  let M_J : ℕ := b * d
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let β_t : ℝ := 1 / (4 * (m : ℝ) * ((m : ℝ) + 1))
  have hβ_pos : 0 < β_t := by positivity
  let r₂ : ℝ := (2 : ℝ) ^ (-β_t)
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos two_pos _
  have hr₂_lt1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hβ_pos)
  let C_tail : ℝ := (1 - r₂) ^ (-(d : ℤ))
  have hCtail_pos : 0 < C_tail := zpow_pos (by linarith) _
  let C_R : ℝ := (3 : ℝ) ^ M_J + (M_J : ℝ)
  let C_good : ℝ := C_R + (2 : ℝ) ^ M_J * C_tail + (M_J : ℝ) * (C_R + (M_J : ℝ)) + 1
  have hCgood_pos : 0 < C_good := by positivity
  refine ⟨C_good, hCgood_pos, fun {v} hv {s} hs χ => ?_⟩
  let w₀ : FinPlace.Above (algebraMap K E) v := Classical.arbitrary _
  let W_v := FinPlace.Above (algebraMap K E) v
  let f_v := w₀.1.relF (algebraMap K E)
  have hf_pos : 0 < f_v := w₀.1.relF_pos (algebraMap K E)
  let q_v : ℝ := (v.asIdeal.absNorm : ℝ)
  have hqv_gt1 : 1 < q_v := one_lt_absNorm_real v
  have hqv_pos : 0 < q_v := zero_lt_one.trans hqv_gt1
  have hqv_ge2 : (2 : ℝ) ≤ q_v := by
    have h1_real : ((1 : ℕ) : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      simpa using one_lt_absNorm_real v
    have hnat : 1 < v.asIdeal.absNorm := Nat.cast_lt.mp h1_real
    have h2 : 2 ≤ v.asIdeal.absNorm := hnat
    dsimp only [q_v]
    exact_mod_cast h2
  have hs_pos : 0 < s.re := by
    have hnum : (0 : ℝ) < 1 - 1 / (2 * ((m : ℝ) + 1)) := by
      have : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / 6 := by
        gcongr; linarith
      linarith
    exact lt_of_lt_of_le (div_pos hnum hm_pos) hs
  have hms_ge : 1 - 1 / (2 * ((m : ℝ) + 1)) ≤ (m : ℝ) * s.re :=
    (div_le_iff₀' hm_pos).mp hs
  have h2ms_ge : 1 + 1 / (4 * (m : ℝ)) ≤ 2 * ((m : ℝ) * s.re) := by
    have h1 : (5 : ℝ) / 6 ≤ 1 - 1 / (2 * ((m : ℝ) + 1)) := by
      have : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / 6 := by gcongr; linarith
      linarith
    have h2 : 1 + 1 / (4 * (m : ℝ)) ≤ 9 / 8 := by
      have : 1 / (4 * (m : ℝ)) ≤ 1 / 8 := by gcongr; linarith
      linarith
    linarith
  let eqvQ := goodLocalQuotEquiv ω S hS hS_fin hv
  let termA (a : {a : W_v → ℕ // ∃ w, a w = 0}) : ℂ :=
    (localDiscCampanaFactor ω m S hS v (eqvQ a) : ℂ) *
      (localDiscToricHeight ω S hS v (eqvQ a) : ℂ) ^ (-s) *
      toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v (eqvQ a))
  have hsum_termA : Summable (fun a => ‖termA a‖) := by
    have h1 := (summable_localDiscToricHeight_rpow ω S hS v hs_pos).comp_injective eqvQ.injective
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun a => norm_localDiscFourier_term_le ω m S hS hS_fin v le_rfl χ (eqvQ a)) h1
  have hdisc_eq : localDiscFourier ω m S hS hS_fin v s χ = ∑' a, termA a := by
    unfold localDiscFourier
    exact (eqvQ.tsum_eq _).symm
  let S_le_m : Set {a : W_v → ℕ // ∃ w, a w = 0} :=
    {a | f_v * ∑ w : W_v, a.1 w ≤ m}
  have hS_le_m_fin : S_le_m.Finite := by
    let B_box : Set (W_v → ℕ) := Set.univ.pi fun _ => Set.Iic m
    have hB_fin : B_box.Finite := Set.Finite.pi fun _ => Set.finite_Iic m
    refine (hB_fin.preimage (Subtype.val_injective.injOn)).subset fun a ha => ?_
    intro w _
    change a.1 w ≤ m
    calc
      a.1 w ≤ ∑ w' : W_v, a.1 w' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
      _ ≤ f_v * ∑ w' : W_v, a.1 w' := Nat.le_mul_of_pos_left _ hf_pos
      _ ≤ m := ha
  let F_le_m : Finset {a : W_v → ℕ // ∃ w, a w = 0} := hS_le_m_fin.toFinset
  let T_v : ℂ := ∑' a : (S_le_mᶜ : Set {a : W_v → ℕ // ∃ w, a w = 0}), termA a.1
  have hsplit_disc : (∑' a, termA a) = (∑ a ∈ F_le_m, termA a) + T_v := by
    rw [← Summable.tsum_subtype_add_tsum_subtype_compl hsum_termA.of_norm S_le_m]
    congr 1
    have : Fintype S_le_m := hS_le_m_fin.fintype
    rw [tsum_fintype]
    symm
    refine Finset.sum_bij (fun a ha => ⟨a, (Set.Finite.mem_toFinset hS_le_m_fin).mp ha⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨a, ha⟩ _ => ⟨a, (Set.Finite.mem_toFinset hS_le_m_fin).mpr ha, rfl⟩)
      (fun _ _ => rfl)
  let A_v : ℂ := ((v.asIdeal.absNorm : ℂ) ^ (-((m : ℂ) * s))) *
    ∑ o : WeightOrbit Gal(E/K) m,
      ∑ u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
          u.1.relF (algebraMap K (orbitField K E o)) = 1),
        (pullbackOrbitChar o (toSphericalGrossenchar χ)).euler u.1
  have hF_le_m_eq : ∑ a ∈ F_le_m, termA a = 1 + A_v := by
    let a0 : {a : W_v → ℕ // ∃ w, a w = 0} := ⟨0, ⟨w₀, rfl⟩⟩
    have ha0_mem : a0 ∈ F_le_m := by
      rw [Set.Finite.mem_toFinset]
      change f_v * ∑ _w : W_v, 0 ≤ m
      simp
    rw [← Finset.add_sum_erase F_le_m termA ha0_mem]
    have hterm_a0 : termA a0 = 1 := by
      dsimp only [termA, eqvQ]
      rw [goodLocalQuotEquiv_zero ω S hS hS_fin hv ⟨w₀, rfl⟩,
        localDiscCampanaFactor_zero, localDiscToricHeight_zero, DFinsupp.single_zero]
      have h0_pair : ((0 : ArchToricSpace K E), (0 : DiscToricSpace ω S hS)) =
          (0 : ToricGroup ω S hS) := rfl
      rw [h0_pair, AddChar.map_zero_eq_one]
      simp
    rw [hterm_a0]
    congr 1
    let F_eq_m := F_le_m.filter (fun a => f_v * ∑ w : W_v, a.1 w = m)
    have herase_eq : ∑ a ∈ F_le_m.erase a0, termA a = ∑ a ∈ F_eq_m, termA a := by
      have hsub : F_eq_m ⊆ F_le_m.erase a0 := by
        intro a ha
        obtain ⟨haF, ham⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_erase.mpr ⟨?_, haF⟩
        rintro rfl
        have : f_v * ∑ _w : W_v, 0 = m := ham
        simp at this
        omega
      refine (Finset.sum_subset hsub fun a ha hnot => ?_).symm
      obtain ⟨ha_ne0, haF⟩ := Finset.mem_erase.mp ha
      have ha_le_m : f_v * ∑ w : W_v, a.1 w ≤ m :=
        (Set.Finite.mem_toFinset hS_le_m_fin).mp haF
      have ha_ne_m : f_v * ∑ w : W_v, a.1 w ≠ m := fun hm_eq =>
        hnot (Finset.mem_filter.mpr ⟨haF, hm_eq⟩)
      have hsum_ne0 : ∑ w : W_v, a.1 w ≠ 0 := by
        intro h0
        apply ha_ne0
        apply Subtype.ext; funext w
        exact (Finset.sum_eq_zero_iff.mp h0) w (mem_univ w)
      have hlt_m : f_v * ∑ w : W_v, a.1 w < m := lt_of_le_of_ne ha_le_m ha_ne_m
      dsimp only [termA, eqvQ]
      rw [localDiscCampanaFactor_goodLocalQuotEquiv ω m S hS hS_fin hv w₀ a,
        ite_eq_right (not_or.mpr ⟨hsum_ne0, not_le.mpr hlt_m⟩)]
      simp
    rw [herase_eq]
    have hsub_sum :
        ∑ a ∈ F_eq_m, termA a =
          ((v.asIdeal.absNorm : ℂ) ^ (-((m : ℂ) * s))) *
            ∑ a : {a : {a : W_v → ℕ // ∃ w, a w = 0} // f_v * ∑ w : W_v, a.1 w = m},
              toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS)
                v (eqvQ a.1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨a, ha⟩ _ => ⟨a, Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset hS_le_m_fin).mpr ha.le, ha⟩, rfl⟩)
        (fun a ha => ?_)
      have ham : f_v * ∑ w : W_v, a.1 w = m := (Finset.mem_filter.mp ha).2
      dsimp only [termA, eqvQ]
      rw [localDiscCampanaFactor_goodLocalQuotEquiv ω m S hS hS_fin hv w₀ a,
        ite_eq_left (Or.inr ham.ge),
        localDiscToricHeight_goodLocalQuotEquiv ω S hS hS_fin hv w₀ a, ham]
      have hcpow : (((v.asIdeal.absNorm : ℝ) ^ m : ℝ) : ℂ) ^ (-s) =
          (v.asIdeal.absNorm : ℂ) ^ (-((m : ℂ) * s)) := by
        have hqv_pos' : 0 < (v.asIdeal.absNorm : ℝ) := hqv_pos
        have hq_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast hqv_pos'.ne'
        have hqm_pos : 0 < (v.asIdeal.absNorm : ℝ) ^ m := pow_pos hqv_pos' m
        have hqm_ne : (((v.asIdeal.absNorm : ℝ) ^ m : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast hqm_pos.ne'
        rw [Complex.cpow_def_of_ne_zero hqm_ne, Complex.cpow_def_of_ne_zero hq_ne,
          ← Complex.ofReal_log hqm_pos.le, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hqv_pos'.le, Real.log_pow]
        congr 1; push_cast; ring
      rw [Complex.ofReal_one, one_mul, hcpow]
    rw [hsub_sum, goodPlace_weight_m_sum_eq_mackey ω m S hS hS_fin hv w₀ χ]
    dsimp only [A_v]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    refine Finset.sum_bij (fun u _ => u.1)
      (fun u _ => Finset.mem_filter.mpr ⟨mem_univ _, u.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  -- Bound the `N ≥ m + 1` tail `‖T_v‖ ≤ C_tail * q_v^{-(1 + 1/(4m))}`:
  have hTv_le : ‖T_v‖ ≤ C_tail * q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) := by
    have hgeom₂ : Summable (fun n : ℕ => r₂ ^ n) :=
      summable_geometric_of_lt_one hr₂_pos.le hr₂_lt1
    have htsum_geom₂ : (∑' n : ℕ, r₂ ^ n) = (1 - r₂)⁻¹ :=
      tsum_geometric_of_lt_one hr₂_pos.le hr₂_lt1
    have hpi₂ : Summable (fun b : W_v → ℕ => ∏ w : W_v, r₂ ^ (b w)) :=
      summable_pi_prod (fun _ => pow_nonneg hr₂_pos.le _) hgeom₂
    have htsum_pi₂ : (∑' b : W_v → ℕ, ∏ w : W_v, r₂ ^ (b w)) ≤ C_tail := by
      have hind : ∀ (T : Finset W_v),
          (∑' g : {g : W_v → ℕ // ∀ w ∉ T, g w = 0}, ∏ w ∈ T, r₂ ^ (g.1 w)) =
            ((1 - r₂)⁻¹) ^ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          have huniq : Unique {g : W_v → ℕ // ∀ w ∉ (∅ : Finset W_v), g w = 0} :=
            { default := ⟨0, fun _ _ => rfl⟩
              uniq := fun ⟨g, hg⟩ => Subtype.ext (funext fun w => hg w (Finset.notMem_empty w)) }
          rw [tsum_fintype]; simp
        | insert w₁ T₀ hw₁ ih =>
          let eqvT : (ℕ × {g : W_v → ℕ // ∀ w ∉ T₀, g w = 0}) ≃
              {g : W_v → ℕ // ∀ w ∉ insert w₁ T₀, g w = 0} :=
            { toFun := fun ⟨k, g⟩ =>
                ⟨Function.update g.1 w₁ k, fun w hw => by
                  have hne : w ≠ w₁ := fun h => hw (h ▸ Finset.mem_insert_self w₁ T₀)
                  rw [Function.update_of_ne hne]
                  exact g.2 w fun hmem => hw (Finset.mem_insert_of_mem hmem)⟩
              invFun := fun g =>
                (g.1 w₁, ⟨Function.update g.1 w₁ 0, fun w hw => by
                  by_cases h : w = w₁
                  · subst h; simp
                  · rw [Function.update_of_ne h]
                    exact g.2 w fun hmem =>
                      hw (Finset.mem_of_mem_insert_of_ne hmem h)⟩)
              left_inv := fun ⟨k, g⟩ => by
                have hg_w₁ : g.1 w₁ = 0 := g.2 w₁ hw₁
                ext
                · simp
                · rename_i w
                  dsimp only
                  by_cases h : w = w₁
                  · subst h; simp [hg_w₁]
                  · simp [h]
              right_inv := fun g => by
                apply Subtype.ext; funext w
                dsimp only
                by_cases h : w = w₁
                · subst h; simp
                · simp [h] }
          rw [← eqvT.tsum_eq, Finset.card_insert_of_notMem hw₁, pow_succ']
          have hsplit : ∀ p : ℕ × {g : W_v → ℕ // ∀ w ∉ T₀, g w = 0},
              (∏ w ∈ insert w₁ T₀, r₂ ^ ((eqvT p).1 w)) =
                r₂ ^ p.1 * ∏ w ∈ T₀, r₂ ^ (p.2.1 w) := by
            rintro ⟨k, g⟩
            rw [Finset.prod_insert hw₁]
            congr 1
            · change r₂ ^ (Function.update g.1 w₁ k w₁) = r₂ ^ k; simp
            · refine Finset.prod_congr rfl fun w hw => ?_
              have hne : w ≠ w₁ := fun h => hw₁ (h ▸ hw)
              change r₂ ^ (Function.update g.1 w₁ k w) = r₂ ^ (g.1 w)
              rw [Function.update_of_ne hne]
          change (∑' p : ℕ × {g : W_v → ℕ // ∀ w ∉ T₀, g w = 0},
            ∏ w ∈ insert w₁ T₀, r₂ ^ ((eqvT p).1 w)) = _
          simp_rw [hsplit]
          have hn1 : Summable (fun k : ℕ => ‖r₂ ^ k‖) :=
            hgeom₂.congr fun k => (Real.norm_of_nonneg (pow_nonneg hr₂_pos.le _)).symm
          have hsub_sum : Summable (fun g : {g : W_v → ℕ // ∀ w ∉ T₀, g w = 0} =>
              ∏ w ∈ T₀, r₂ ^ (g.1 w)) := by
            refine (hpi₂.comp_injective Subtype.val_injective).congr fun g => ?_
            dsimp only [Function.comp_apply]
            refine (Finset.prod_subset (Finset.subset_univ T₀) fun w _ hw => ?_).symm
            rw [g.2 w hw, pow_zero]
          have hn2 : Summable (fun g : {g : W_v → ℕ // ∀ w ∉ T₀, g w = 0} =>
              ‖∏ w ∈ T₀, r₂ ^ (g.1 w)‖) :=
            hsub_sum.congr fun g =>
              (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg hr₂_pos.le _)).symm
          rw [← tsum_mul_tsum_of_summable_norm (R := ℝ) hn1 hn2, htsum_geom₂, ih]
      let eqvAll : (W_v → ℕ) ≃ {g : W_v → ℕ // ∀ w ∉ (univ : Finset W_v), g w = 0} :=
        ⟨fun g => ⟨g, fun w hw => (hw (mem_univ w)).elim⟩,
         fun g => g.1, fun _ => rfl, fun _ => rfl⟩
      have hall_eq : (∑' b : W_v → ℕ, ∏ w : W_v, r₂ ^ (b w)) =
          ((1 - r₂)⁻¹) ^ Fintype.card W_v := by
        rw [← eqvAll.symm.tsum_eq]
        have hcongr : (∑' c : {g : W_v → ℕ // ∀ w ∉ (univ : Finset W_v), g w = 0},
            ∏ w : W_v, r₂ ^ (eqvAll.symm c w)) =
            ∑' g : {g : W_v → ℕ // ∀ w ∉ (univ : Finset W_v), g w = 0},
              ∏ w ∈ (univ : Finset W_v), r₂ ^ (g.1 w) :=
          tsum_congr fun _ => rfl
        rw [hcongr, hind univ, Finset.card_univ]
      rw [hall_eq]
      have hcard_W : Fintype.card W_v ≤ d := by
        have h1 := FinPlace.card_above_mul_relDeg w₀.2
        have hrel_pos : 0 < (Place.fin w₀.1).relDeg (algebraMap K E) :=
          Place.relDeg_pos (algebraMap K E) (Place.fin w₀.1)
        exact (Nat.le_mul_of_pos_right _ hrel_pos).trans h1.le
      have hinv_ge1 : 1 ≤ (1 - r₂)⁻¹ := by rw [one_le_inv₀ (by linarith)]; linarith
      calc
        ((1 - r₂)⁻¹) ^ Fintype.card W_v ≤ ((1 - r₂)⁻¹) ^ d :=
          pow_le_pow_right₀ hinv_ge1 hcard_W
        _ = C_tail := by dsimp only [C_tail]; rw [zpow_neg, zpow_natCast, inv_pow]
    have hpow_prod₂ : ∀ b : W_v → ℕ, (∏ w : W_v, r₂ ^ (b w)) = r₂ ^ (∑ w : W_v, b w) := by
      intro b
      have hp : ∀ (T : Finset W_v), (∏ w ∈ T, r₂ ^ (b w)) = r₂ ^ (∑ w ∈ T, b w) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert w₁ T₀ hw₁ ih => rw [Finset.prod_insert hw₁, Finset.sum_insert hw₁, ih, pow_add]
      exact hp univ
    have hterm_tail : ∀ a : (S_le_mᶜ : Set {a : W_v → ℕ // ∃ w, a w = 0}),
        ‖termA a.1‖ ≤ q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) * ∏ w : W_v, r₂ ^ (a.1.1 w) := by
      intro a
      have ha_gt : m + 1 ≤ f_v * ∑ w : W_v, a.1.1 w := by
        have hnot : ¬ (f_v * ∑ w : W_v, a.1.1 w ≤ m) := a.2
        omega
      set N := f_v * ∑ w : W_v, a.1.1 w
      have h1 : ‖termA a.1‖ ≤ localDiscToricHeight ω S hS v (eqvQ a.1) ^ (-s.re) :=
        norm_localDiscFourier_term_le ω m S hS hS_fin v (s := s) (σ_0 := s.re) le_rfl χ (eqvQ a.1)
      rw [localDiscToricHeight_goodLocalQuotEquiv ω S hS hS_fin hv w₀ a.1] at h1
      have hσ_sub_pos : 0 < s.re - β_t := by
        have hlo : (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ) - β_t =
            (1 - 3 / (4 * ((m : ℝ) + 1))) / (m : ℝ) := by
          dsimp only [β_t]
          field_simp [hm_pos.ne']
          ring
        have hnum_pos : (0 : ℝ) < 1 - 3 / (4 * ((m : ℝ) + 1)) := by
          have : 3 / (4 * ((m : ℝ) + 1)) ≤ 3 / 12 := by gcongr; linarith
          linarith
        linarith [div_pos hnum_pos hm_pos]
      have hexp_ge : 1 + 1 / (4 * (m : ℝ)) ≤ (s.re - β_t) * (N : ℝ) := by
        have hN_ge : ((m : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast ha_gt
        have hmp1_ge : 1 + 1 / (4 * (m : ℝ)) ≤ (s.re - β_t) * ((m : ℝ) + 1) := by
          have h1' : (1 - 3 / (4 * ((m : ℝ) + 1))) / (m : ℝ) ≤ s.re - β_t := by
            have hlo : (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ) - β_t =
                (1 - 3 / (4 * ((m : ℝ) + 1))) / (m : ℝ) := by
              dsimp only [β_t]; field_simp [hm_pos.ne']; ring
            linarith
          calc
            1 + 1 / (4 * (m : ℝ)) =
                ((1 - 3 / (4 * ((m : ℝ) + 1))) / (m : ℝ)) * ((m : ℝ) + 1) := by
              field_simp [hm_pos.ne']; ring
            _ ≤ (s.re - β_t) * ((m : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right h1' (by positivity)
        exact hmp1_ge.trans (mul_le_mul_of_nonneg_left hN_ge hσ_sub_pos.le)
      have hrpow_split : (q_v ^ N) ^ (-s.re) =
          q_v ^ (-(s.re - β_t) * (N : ℝ)) * (q_v ^ (-β_t)) ^ N := by
        rw [← Real.rpow_natCast q_v, ← Real.rpow_mul hqv_pos.le,
          ← Real.rpow_natCast (q_v ^ (-β_t)), ← Real.rpow_mul hqv_pos.le,
          ← Real.rpow_add hqv_pos]
        congr 1; ring
      have hqv_r₂ : q_v ^ (-β_t) ≤ r₂ := by
        dsimp only [r₂]
        rw [Real.rpow_neg hqv_pos.le, Real.rpow_neg two_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
          (Real.rpow_le_rpow two_pos.le hqv_ge2 hβ_pos.le)
      have hsum_le_N : ∑ w : W_v, a.1.1 w ≤ N := Nat.le_mul_of_pos_left _ hf_pos
      have hβ_pow_le : (q_v ^ (-β_t)) ^ N ≤ ∏ w : W_v, r₂ ^ (a.1.1 w) := by
        rw [hpow_prod₂]
        calc
          (q_v ^ (-β_t)) ^ N ≤ r₂ ^ N :=
            pow_le_pow_left₀ (Real.rpow_nonneg hqv_pos.le _) hqv_r₂ N
          _ ≤ r₂ ^ (∑ w : W_v, a.1.1 w) :=
            pow_le_pow_of_le_one hr₂_pos.le hr₂_lt1.le hsum_le_N
      have hmain_pow_le : q_v ^ (-(s.re - β_t) * (N : ℝ)) ≤
          q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) := by
        refine Real.rpow_le_rpow_of_exponent_le hqv_gt1.le ?_
        linarith
      refine h1.trans ?_
      rw [hrpow_split]
      exact mul_le_mul hmain_pow_le hβ_pow_le
        (pow_nonneg (Real.rpow_nonneg hqv_pos.le _) _)
        (Real.rpow_nonneg hqv_pos.le _)
    have hinj_tail : Function.Injective
        (fun a : (S_le_mᶜ : Set {a : W_v → ℕ // ∃ w, a w = 0}) => a.1.1) :=
      fun x y h => Subtype.ext (Subtype.ext h)
    have hsum_bound_tail : Summable
        (fun a : (S_le_mᶜ : Set {a : W_v → ℕ // ∃ w, a w = 0}) =>
          q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) * ∏ w : W_v, r₂ ^ (a.1.1 w)) :=
      (hpi₂.comp_injective hinj_tail).mul_left _
    refine (norm_tsum_le_tsum_norm (hsum_termA.subtype _)).trans ?_
    refine (Summable.tsum_le_tsum hterm_tail (hsum_termA.subtype _) hsum_bound_tail).trans ?_
    rw [tsum_mul_left, mul_comm C_tail]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hqv_pos.le _)
    let s_compl : Set {a : W_v → ℕ // ∃ w, a w = 0} := S_le_mᶜ
    have htsum_sub_le : (∑' a : s_compl, ∏ w : W_v, r₂ ^ (a.1.1 w)) ≤
        ∑' b : W_v → ℕ, ∏ w : W_v, r₂ ^ (b w) := by
      refine (hpi₂.comp_injective hinj_tail).tsum_le_of_sum_le fun F => ?_
      let embT : s_compl ↪ (W_v → ℕ) := ⟨fun a => a.1.1, hinj_tail⟩
      change ∑ i ∈ F, ∏ w : W_v, r₂ ^ (embT i w) ≤ _
      rw [← Finset.sum_map F embT (fun b : W_v → ℕ => ∏ w : W_v, r₂ ^ (b w))]
      exact hpi₂.sum_le_tsum (F.map embT) fun _ _ =>
        Finset.prod_nonneg fun _ _ => pow_nonneg hr₂_pos.le _
    exact htsum_sub_le.trans htsum_pi₂
  -- Expand `localOrbitEulerDen v s χ = 1 - A_v + R_v`:
  let Idx := Σ o : WeightOrbit Gal(E/K) m,
    FinPlace.Above (algebraMap K (orbitField K E o)) v
  have hcard_Idx : Fintype.card Idx ≤ M_J := by
    rw [Fintype.card_sigma]
    calc
      ∑ o : WeightOrbit Gal(E/K) m,
          Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) ≤
        ∑ _o : WeightOrbit Gal(E/K) m, d :=
        Finset.sum_le_sum fun o _ => card_above_orbitField_le o v
      _ = M_J := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
  let z_j (j : Idx) : ℂ :=
    (pullbackOrbitChar j.1 (toSphericalGrossenchar χ)).euler j.2.1 *
      (j.2.1.asIdeal.absNorm : ℂ) ^ (-((m : ℂ) * s))
  have hden_prod : localOrbitEulerDen ω m S hS hS_fin v s χ =
      ∏ j : Idx, (1 - z_j j) := by
    unfold localOrbitEulerDen
    rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
    rfl
  let r_v : ℝ := q_v ^ (-((m : ℝ) * s.re))
  have hrv_nn : 0 ≤ r_v := Real.rpow_nonneg hqv_pos.le _
  have hrv_le1 : r_v ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos hqv_gt1.le ?_
    have : (0 : ℝ) < (m : ℝ) * s.re := mul_pos hm_pos hs_pos
    linarith
  have hzj_le : ∀ j ∈ (univ : Finset Idx), ‖z_j j‖ ≤ r_v := by
    intro j _
    dsimp only [z_j]
    have h1 := (pullbackOrbitChar j.1 (toSphericalGrossenchar χ)).norm_euler_term_le
      j.2.1 ((m : ℂ) * s)
    have hre_ms : ((m : ℂ) * s).re = (m : ℝ) * s.re := by
      simp [Complex.mul_re]
    rw [hre_ms] at h1
    refine h1.trans ?_
    rw [FinPlace.absNorm_relF j.2.2, Nat.cast_pow]
    change (q_v ^ j.2.1.relF (algebraMap K (orbitField K E j.1))) ^ (-((m : ℝ) * s.re)) ≤ r_v
    dsimp only [r_v]
    have hpow_ge : q_v ≤ q_v ^ j.2.1.relF (algebraMap K (orbitField K E j.1)) :=
      le_self_pow₀ hqv_gt1.le (j.2.1.relF_pos (algebraMap K (orbitField K E j.1))).ne'
    have hms_nn : 0 ≤ (m : ℝ) * s.re := mul_nonneg (Nat.cast_nonneg _) hs_pos.le
    rw [Real.rpow_neg (pow_nonneg hqv_pos.le _), Real.rpow_neg hqv_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hqv_pos _)
      (Real.rpow_le_rpow hqv_pos.le hpow_ge hms_nn)
  obtain ⟨_, hprod_approx⟩ := norm_prod_one_sub_approx (univ : Finset Idx) z_j hrv_nn hrv_le1 hzj_le
  have hsum_zj_split :
      (∑ j : Idx, z_j j) = A_v +
        ∑ o : WeightOrbit Gal(E/K) m,
          ∑ u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
              u.1.relF (algebraMap K (orbitField K E o)) ≠ 1),
            z_j ⟨o, u⟩ := by
    have hsig : (∑ j : Idx, z_j j) =
        ∑ o : WeightOrbit Gal(E/K) m,
          ∑ u : FinPlace.Above (algebraMap K (orbitField K E o)) v, z_j ⟨o, u⟩ := by
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [hsig]
    have hpart : ∀ o : WeightOrbit Gal(E/K) m,
        (∑ u : FinPlace.Above (algebraMap K (orbitField K E o)) v, z_j ⟨o, u⟩) =
          (∑ u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
              u.1.relF (algebraMap K (orbitField K E o)) = 1), z_j ⟨o, u⟩) +
          (∑ u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
              u.1.relF (algebraMap K (orbitField K E o)) ≠ 1), z_j ⟨o, u⟩) :=
      fun o => (Finset.sum_filter_add_sum_filter_not univ _ _).symm
    simp_rw [hpart]
    rw [Finset.sum_add_distrib]
    congr 1
    dsimp only [A_v]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hrel1 : u.1.relF (algebraMap K (orbitField K E o)) = 1 := (Finset.mem_filter.mp hu).2
    dsimp only [z_j]
    rw [FinPlace.absNorm_relF u.2, hrel1, pow_one, mul_comm]
  set S_hi : ℂ := ∑ o : WeightOrbit Gal(E/K) m,
    ∑ u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
        u.1.relF (algebraMap K (orbitField K E o)) ≠ 1),
      z_j ⟨o, u⟩
  have hShi_le : ‖S_hi‖ ≤ (M_J : ℝ) * r_v ^ 2 := by
    dsimp only [S_hi]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ o : WeightOrbit Gal(E/K) m,
          ‖∑ u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
              u.1.relF (algebraMap K (orbitField K E o)) ≠ 1), z_j ⟨o, u⟩‖ ≤
        ∑ o : WeightOrbit Gal(E/K) m,
          (Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) : ℝ) * r_v ^ 2 := by
        gcongr with o _
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
              u.1.relF (algebraMap K (orbitField K E o)) ≠ 1), ‖z_j ⟨o, u⟩‖ ≤
            ∑ _u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
                u.1.relF (algebraMap K (orbitField K E o)) ≠ 1), r_v ^ 2 := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hne1 : u.1.relF (algebraMap K (orbitField K E o)) ≠ 1 :=
              (Finset.mem_filter.mp hu).2
            have hpos_f : 0 < u.1.relF (algebraMap K (orbitField K E o)) :=
              u.1.relF_pos (algebraMap K (orbitField K E o))
            have hge2_f : 2 ≤ u.1.relF (algebraMap K (orbitField K E o)) := by omega
            have h1 : ‖z_j ⟨o, u⟩‖ ≤ (u.1.asIdeal.absNorm : ℝ) ^ (-(((m : ℂ) * s).re)) :=
              (pullbackOrbitChar o (toSphericalGrossenchar χ)).norm_euler_term_le
                u.1 ((m : ℂ) * s)
            have hre_ms : ((m : ℂ) * s).re = (m : ℝ) * s.re := by simp [Complex.mul_re]
            rw [hre_ms, FinPlace.absNorm_relF u.2, Nat.cast_pow (α := ℝ),
              ← Real.rpow_natCast (v.asIdeal.absNorm : ℝ), ← Real.rpow_mul hqv_pos.le] at h1
            refine h1.trans ?_
            dsimp only [r_v]
            rw [← Real.rpow_natCast (q_v ^ (-((m : ℝ) * s.re))), ← Real.rpow_mul hqv_pos.le]
            refine Real.rpow_le_rpow_of_exponent_le hqv_gt1.le ?_
            have h2_le : (2 : ℝ) ≤ (u.1.relF (algebraMap K (orbitField K E o)) : ℝ) := by
              exact_mod_cast hge2_f
            have hms_nn : 0 ≤ (m : ℝ) * s.re := mul_nonneg (Nat.cast_nonneg _) hs_pos.le
            push_cast
            nlinarith
          _ = ((univ.filter _).card : ℝ) * r_v ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) : ℝ) * r_v ^ 2 := by
            gcongr
            exact_mod_cast Finset.card_le_univ _
      _ ≤ ∑ _o : WeightOrbit Gal(E/K) m, (d : ℝ) * r_v ^ 2 := by
        gcongr with o _
        exact_mod_cast card_above_orbitField_le o v
      _ = (M_J : ℝ) * r_v ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [M_J, b, orbitExponent]
        push_cast; ring
  set R_v : ℂ := localOrbitEulerDen ω m S hS hS_fin v s χ - (1 - A_v)
  have hrv_sq_le : r_v ^ 2 ≤ q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) := by
    dsimp only [r_v]
    rw [← Real.rpow_natCast (q_v ^ (-((m : ℝ) * s.re))), ← Real.rpow_mul hqv_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hqv_gt1.le ?_
    push_cast
    linarith
  have hRv_le : ‖R_v‖ ≤ C_R * q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) := by
    have hRv_eq : R_v = ((∏ j : Idx, (1 - z_j j)) - (1 - ∑ j : Idx, z_j j)) - S_hi := by
      dsimp only [R_v]
      rw [hden_prod, hsum_zj_split]
      ring
    rw [hRv_eq]
    have hpow3 : (3 : ℝ) ^ (univ : Finset Idx).card ≤ (3 : ℝ) ^ M_J := by
      rw [Finset.card_univ]
      exact pow_le_pow_right₀ (by norm_num) hcard_Idx
    calc
      ‖((∏ j : Idx, (1 - z_j j)) - (1 - ∑ j : Idx, z_j j)) - S_hi‖ ≤
          ‖(∏ j : Idx, (1 - z_j j)) - (1 - ∑ j : Idx, z_j j)‖ + ‖S_hi‖ := norm_sub_le _ _
      _ ≤ (3 : ℝ) ^ (univ : Finset Idx).card * r_v ^ 2 + (M_J : ℝ) * r_v ^ 2 :=
        add_le_add hprod_approx hShi_le
      _ ≤ (3 : ℝ) ^ M_J * r_v ^ 2 + (M_J : ℝ) * r_v ^ 2 := by gcongr
      _ = C_R * r_v ^ 2 := by dsimp only [C_R]; ring
      _ ≤ C_R * q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hrv_sq_le (by positivity)
  have hAv_le : ‖A_v‖ ≤ (M_J : ℝ) * r_v := by
    dsimp only [A_v]
    rw [norm_mul]
    have hcpow_norm : ‖(v.asIdeal.absNorm : ℂ) ^ (-((m : ℂ) * s))‖ = r_v := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqv_pos]
      simp [r_v, q_v, Complex.mul_re]
    rw [hcpow_norm, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hrv_nn
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ o : WeightOrbit Gal(E/K) m,
          ‖∑ u ∈ univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
              u.1.relF (algebraMap K (orbitField K E o)) = 1),
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).euler u.1‖ ≤
        ∑ _o : WeightOrbit Gal(E/K) m, (d : ℝ) := by
        gcongr with o _
        let filt_o := univ.filter (fun u : FinPlace.Above (algebraMap K (orbitField K E o)) v =>
          u.1.relF (algebraMap K (orbitField K E o)) = 1)
        refine (norm_sum_le filt_o _).trans ?_
        calc
          ∑ u ∈ filt_o, ‖(pullbackOrbitChar o (toSphericalGrossenchar χ)).euler u.1‖ ≤
            ∑ _u ∈ filt_o, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ =>
              (pullbackOrbitChar o (toSphericalGrossenchar χ)).norm_euler_le u.1
          _ = (filt_o.card : ℝ) := by simp
          _ ≤ (Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) : ℝ) := by
            exact_mod_cast Finset.card_le_univ filt_o
          _ ≤ (d : ℝ) := by exact_mod_cast card_above_orbitField_le o v
      _ = (M_J : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [M_J, b, orbitExponent]
        push_cast; ring
  have hreg_alg : localRegFactor ω m S hS hS_fin v s χ - 1 =
      R_v + T_v * localOrbitEulerDen ω m S hS hS_fin v s χ + A_v * R_v - A_v ^ 2 := by
    unfold localRegFactor
    rw [hdisc_eq, hsplit_disc, hF_le_m_eq]
    have hden_R : localOrbitEulerDen ω m S hS hS_fin v s χ = 1 - A_v + R_v := by
      dsimp only [R_v]; ring
    rw [hden_R]; ring
  rw [hreg_alg]
  have hden_le : ‖localOrbitEulerDen ω m S hS hS_fin v s χ‖ ≤ (2 : ℝ) ^ M_J :=
    norm_localOrbitEulerDen_le_of_re_nonneg ω m S hS hS_fin v hs_pos.le χ
  have hAv_le_MJ : ‖A_v‖ ≤ (M_J : ℝ) :=
    hAv_le.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hrv_le1)
  have hAv_sq_le : ‖A_v ^ 2‖ ≤ (M_J : ℝ) ^ 2 * q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) := by
    rw [norm_pow]
    calc
      ‖A_v‖ ^ 2 ≤ ((M_J : ℝ) * r_v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAv_le 2
      _ = (M_J : ℝ) ^ 2 * r_v ^ 2 := by ring
      _ ≤ (M_J : ℝ) ^ 2 * q_v ^ (-(1 + 1 / (4 * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hrv_sq_le (sq_nonneg _)
  set E_q := q_v ^ (-(1 + 1 / (4 * (m : ℝ))))
  have hEq_nn : 0 ≤ E_q := Real.rpow_nonneg hqv_pos.le _
  calc
    ‖R_v + T_v * localOrbitEulerDen ω m S hS hS_fin v s χ + A_v * R_v - A_v ^ 2‖ ≤
        ‖R_v‖ + ‖T_v‖ * ‖localOrbitEulerDen ω m S hS hS_fin v s χ‖ +
          ‖A_v‖ * ‖R_v‖ + ‖A_v ^ 2‖ := by
      have h1 := norm_sub_le (R_v + T_v * localOrbitEulerDen ω m S hS hS_fin v s χ + A_v * R_v) (A_v ^ 2)
      have h2 := norm_add_le (R_v + T_v * localOrbitEulerDen ω m S hS hS_fin v s χ) (A_v * R_v)
      have h3 := norm_add_le R_v (T_v * localOrbitEulerDen ω m S hS hS_fin v s χ)
      rw [norm_mul] at h2
      rw [norm_mul] at h3
      linarith
    _ ≤ C_R * E_q + (C_tail * E_q) * (2 : ℝ) ^ M_J +
          (M_J : ℝ) * (C_R * E_q) + (M_J : ℝ) ^ 2 * E_q := by
      gcongr
    _ ≤ C_good * E_q := by
      dsimp only [C_good]
      nlinarith

/-- Holomorphicity of `globalRegEuler` on the open half-plane
`Re(s) > (1 - 1 / (2 * (m + 1))) / m`, together with uniform character-independent boundedness
on each strictly smaller closed half-plane `Re(s) ≥ σ_lo` (`σ_lo > σ_reg`). -/
theorem differentiableOn_and_bounded_globalRegEuler [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    let σ_reg : ℝ := (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ)
    (∀ χ : ToricChar ω S hS hS_fin,
      DifferentiableOn ℂ (fun s => globalRegEuler ω m S hS hS_fin s χ)
        {s : ℂ | σ_reg < s.re}) ∧
    (∀ {σ_lo : ℝ}, σ_reg < σ_lo →
      ∃ M_reg : ℝ, 0 < M_reg ∧
        ∀ {s : ℂ}, σ_lo ≤ s.re → ∀ χ : ToricChar ω S hS hS_fin,
          HasProd (fun v : FinPlace K => localRegFactor ω m S hS hS_fin v s χ)
            (globalRegEuler ω m S hS hS_fin s χ) ∧
          ‖globalRegEuler ω m S hS hS_fin s χ‖ ≤ M_reg) := by
  intro σ_reg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have hσ_reg_pos : 0 < σ_reg := by
    dsimp only [σ_reg]
    have : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / 6 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      gcongr; linarith
    exact div_pos (by linarith) hm_pos
  obtain ⟨C_good, hCgood_pos, hgood⟩ :=
    exists_good_localRegFactor_bound ω hm S hS hS_fin
  let u_maj (v : FinPlace K) : ℝ :=
    C_good * (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (m : ℝ))))
  have hu_nn : ∀ v, 0 ≤ u_maj v := fun v =>
    mul_nonneg hCgood_pos.le (Real.rpow_nonneg (zero_le_one.trans (one_lt_absNorm_real v).le) _)
  have hgt1_exp : (1 : ℝ) < 1 + 1 / (4 * (m : ℝ)) := by
    have : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
    linarith
  have hu_sum : Summable u_maj :=
    (FinPlace.summable_absNorm K hgt1_exp).mul_left C_good
  let U_reg : Set ℂ := {s : ℂ | σ_reg < s.re}
  have hU_open : IsOpen U_reg := isOpen_lt continuous_const Complex.continuous_re
  have hU_sub : U_reg ⊆ {s : ℂ | 0 < s.re} := fun s hs => lt_trans hσ_reg_pos hs
  have hcof_good : ∀ᶠ v : FinPlace K in cofinite, v ∉ badEulerPlaces ω S hS_fin := by
    rw [eventually_cofinite]
    refine (badEulerPlaces ω S hS_fin).finite_toSet.subset fun v hv => ?_
    change ¬ v ∉ badEulerPlaces ω S hS_fin at hv
    exact not_not.mp hv
  have hhasProd_loc : ∀ χ : ToricChar ω S hS hS_fin,
      HasProdLocallyUniformlyOn
        (fun v s => localRegFactor ω m S hS hS_fin v s χ)
        (fun s => globalRegEuler ω m S hS hS_fin s χ) U_reg := by
    intro χ
    let f_v (v : FinPlace K) (s : ℂ) : ℂ := localRegFactor ω m S hS hS_fin v s χ - 1
    have h1 := Summable.hasProdLocallyUniformlyOn_one_add (K := U_reg) (f := f_v)
      hU_open hu_sum
      (by
        filter_upwards [hcof_good] with v hv s hs
        exact hgood hv (le_of_lt hs) χ)
      (fun v => (((differentiableOn_localRegFactor ω m S hS hS_fin v χ).mono hU_sub).sub
        (differentiableOn_const 1)).continuousOn)
    have hadd : (fun v s => 1 + f_v v s) = fun v s => localRegFactor ω m S hS hS_fin v s χ := by
      funext v s; dsimp only [f_v]; ring
    have htprod : (fun s => ∏' v, (1 + f_v v s)) =
        fun s => globalRegEuler ω m S hS hS_fin s χ := by
      funext s
      unfold globalRegEuler
      congr 1
      funext v
      exact congrFun (congrFun hadd v) s
    rwa [hadd, htprod] at h1
  refine ⟨fun χ => ?_, fun {σ_lo} hσ_lo => ?_⟩
  · have htend := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (hhasProd_loc χ)
    refine htend.differentiableOn (Eventually.of_forall fun T => ?_) hU_open
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_finset_prod_complex T _ s fun v _ => ?_
    exact ((differentiableOn_localRegFactor ω m S hS hS_fin v χ).mono hU_sub).differentiableAt
      (hU_open.mem_nhds hs)
  · have hσ_lo_pos : 0 < σ_lo := lt_trans hσ_reg_pos hσ_lo
    let B_bad := badEulerPlaces ω S hS_fin
    let M_bad (v : FinPlace K) : ℝ :=
      max 1 ((∑' q : LocalDiscQuot ω S hS v, localDiscToricHeight ω S hS v q ^ (-σ_lo)) *
        (2 : ℝ) ^ (orbitExponent Gal(E/K) m * Module.finrank K E))
    let M_reg : ℝ := (∏ v ∈ B_bad, M_bad v) * Real.exp (∑' v : FinPlace K, u_maj v)
    have hMreg_pos : 0 < M_reg :=
      mul_pos (Finset.prod_pos fun v _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (Real.exp_pos _)
    refine ⟨M_reg, hMreg_pos, fun {s} hs χ => ?_⟩
    have hsU : s ∈ U_reg := lt_of_lt_of_le hσ_lo hs
    have hhp : HasProd (fun v : FinPlace K => localRegFactor ω m S hS hS_fin v s χ)
        (globalRegEuler ω m S hS hS_fin s χ) :=
      (hhasProd_loc χ).hasProd hsU
    refine ⟨hhp, ?_⟩
    have hfin_prod_le : ∀ T : Finset (FinPlace K),
        ‖∏ v ∈ T, localRegFactor ω m S hS hS_fin v s χ‖ ≤ M_reg := by
      intro T
      classical
      rw [Complex.norm_prod, ← Finset.prod_filter_mul_prod_filter_not T (· ∈ B_bad)]
      have hbad_part : ∏ v ∈ T.filter (· ∈ B_bad),
          ‖localRegFactor ω m S hS hS_fin v s χ‖ ≤ ∏ v ∈ B_bad, M_bad v := by
        have hsub : T.filter (· ∈ B_bad) ⊆ B_bad := fun v hv => (Finset.mem_filter.mp hv).2
        calc
          ∏ v ∈ T.filter (· ∈ B_bad), ‖localRegFactor ω m S hS hS_fin v s χ‖ ≤
              ∏ v ∈ T.filter (· ∈ B_bad), M_bad v := by
            gcongr with v _
            refine le_trans ?_ (le_max_right 1 _)
            unfold localRegFactor
            rw [norm_mul]
            exact mul_le_mul
              (norm_localDiscFourier_le ω m S hS hS_fin v hσ_lo_pos hs χ)
              (norm_localOrbitEulerDen_le_of_re_nonneg ω m S hS hS_fin v (hσ_lo_pos.le.trans hs) χ)
              (norm_nonneg _)
              (tsum_nonneg fun q => Real.rpow_nonneg
                (zero_le_one.trans (one_le_localDiscToricHeight ω S hS v q)) _)
          _ ≤ ∏ v ∈ B_bad, M_bad v :=
            by
            rw [← Finset.prod_sdiff hsub]
            have h1 : 1 ≤ ∏ v ∈ B_bad \ T.filter (· ∈ B_bad), M_bad v := by
              have honel : ∀ (U : Finset (FinPlace K)),
                  (∀ x ∈ U, 1 ≤ M_bad x) → 1 ≤ ∏ x ∈ U, M_bad x := by
                intro U hU
                induction U using Finset.induction_on with
                | empty => simp
                | insert a U₀ ha ih =>
                  rw [Finset.prod_insert ha]
                  exact one_le_mul_of_one_le_of_one_le (hU a (Finset.mem_insert_self a U₀))
                    (ih fun b hb => hU b (Finset.mem_insert_of_mem hb))
              exact honel _ fun v _ => le_max_left 1 _
            exact le_mul_of_one_le_left
              (Finset.prod_nonneg fun v _ => zero_le_one.trans (le_max_left 1 _)) h1
      have hgood_part : ∏ v ∈ T.filter (· ∉ B_bad),
          ‖localRegFactor ω m S hS hS_fin v s χ‖ ≤
          Real.exp (∑' v : FinPlace K, u_maj v) := by
        calc
          ∏ v ∈ T.filter (· ∉ B_bad), ‖localRegFactor ω m S hS hS_fin v s χ‖ ≤
              ∏ v ∈ T.filter (· ∉ B_bad), (1 + u_maj v) := by
            gcongr with v hv
            have hv_good : v ∉ B_bad := (Finset.mem_filter.mp hv).2
            have h1 := norm_add_le (1 : ℂ) (localRegFactor ω m S hS hS_fin v s χ - 1)
            rw [add_sub_cancel, norm_one] at h1
            exact h1.trans (add_le_add_right (hgood hv_good (le_of_lt hsU) χ) 1)
          _ ≤ ∏ v ∈ T.filter (· ∉ B_bad), Real.exp (u_maj v) := by
            gcongr with v _
            linarith [Real.add_one_le_exp (u_maj v)]
          _ = Real.exp (∑ v ∈ T.filter (· ∉ B_bad), u_maj v) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (∑' v : FinPlace K, u_maj v) :=
            Real.exp_le_exp.mpr (hu_sum.sum_le_tsum _ fun v _ => hu_nn v)
      exact mul_le_mul hbad_part hgood_part
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun v _ => by dsimp only [M_bad]; exact zero_le_one.trans (le_max_left 1 _))
    have htend_norm : Tendsto
        (fun T : Finset (FinPlace K) => ‖∏ v ∈ T, localRegFactor ω m S hS hS_fin v s χ‖)
        atTop (𝓝 ‖globalRegEuler ω m S hS hS_fin s χ‖) :=
      (continuous_norm.tendsto _).comp hhp
    exact le_of_tendsto' htend_norm hfin_prod_le

/-- Summability of the nonzero local discrete Fourier tails across `v : FinPlace K` on
`Re(s) > 1 / m`. -/
private lemma summable_discFourier_nonzero_tail [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {s : ℂ} (hs : 1 / (m : ℝ) < s.re) (χ : ToricChar ω S hS hS_fin) :
    Summable (fun v : FinPlace K =>
      ∑' q : {q : LocalDiscQuot ω S hS v // q ≠ 0},
        ‖localDiscFourierTerm ω m S hS hS_fin v s χ q.1‖) := by
  classical
  let φ := fun v q => localDiscFourierTerm ω m S hS hS_fin v s χ q
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have hs_pos : 0 < s.re := lt_trans (div_pos one_pos hm_pos) hs
  have hms_re_gt1 : 1 < (m : ℝ) * s.re := (div_lt_iff₀' hm_pos).mp hs
  have hφ0 : ∀ v, φ v 0 = 1 := fun v =>
    localDiscFourierTerm_zero ω m S hS hS_fin v s χ
  have hφ_loc : ∀ v, Summable (fun q : LocalDiscQuot ω S hS v => ‖φ v q‖) := by
    intro v
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_localDiscFourier_term_le ω m S hS hS_fin v le_rfl χ)
      (summable_localDiscToricHeight_rpow ω S hS v hs_pos)
  have hnorm_eq_zero_char : ∀ (v : FinPlace K) (q : LocalDiscQuot ω S hS v),
      (‖φ v q‖ : ℂ) =
        localDiscFourierTerm ω m S hS hS_fin v (s.re : ℂ) (0 : ToricChar ω S hS hS_fin) q := by
    intro v q
    have hpos : 0 < localDiscToricHeight ω S hS v q :=
      zero_lt_one.trans_le (one_le_localDiscToricHeight ω S hS v q)
    have hcf := localDiscCampanaFactor_bounds ω m S hS v q
    dsimp only [φ]
    unfold localDiscFourierTerm
    rw [toricAddChar_zero, mul_one, norm_mul, norm_mul, norm_toricAddChar, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hcf.1,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re, Complex.ofReal_mul]
    congr 1
    have hne : (localDiscToricHeight ω S hS v q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [Real.rpow_def_of_pos hpos, Complex.cpow_def_of_ne_zero hne,
      ← Complex.ofReal_log hpos.le, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have htail_eq : ∀ v : FinPlace K,
      (∑' q : {q : LocalDiscQuot ω S hS v // q ≠ 0}, ‖φ v q.1‖) =
        (localDiscFourier ω m S hS hS_fin v (s.re : ℂ) (0 : ToricChar ω S hS hS_fin)).re - 1 := by
    intro v
    have hsplit := Summable.tsum_subtype_add_tsum_subtype_compl (hφ_loc v)
      ({0} : Set (LocalDiscQuot ω S hS v))
    have h0_sub : (∑' q : ({0} : Set (LocalDiscQuot ω S hS v)), ‖φ v q.1‖) = 1 := by
      let e0 : Unit ≃ ({0} : Set (LocalDiscQuot ω S hS v)) :=
        ⟨fun _ => ⟨0, rfl⟩, fun _ => (), fun _ => rfl, fun ⟨x, hx⟩ => Subtype.ext hx.symm⟩
      rw [← e0.tsum_eq, tsum_fintype]
      simp [e0, hφ0 v]
    have htsum_re : (∑' q : LocalDiscQuot ω S hS v, ‖φ v q‖) =
        (localDiscFourier ω m S hS hS_fin v (s.re : ℂ) (0 : ToricChar ω S hS hS_fin)).re := by
      have hc : ((∑' q : LocalDiscQuot ω S hS v, ‖φ v q‖ : ℝ) : ℂ) =
          localDiscFourier ω m S hS hS_fin v (s.re : ℂ) (0 : ToricChar ω S hS hS_fin) := by
        rw [Complex.ofReal_tsum]
        unfold localDiscFourier
        exact tsum_congr (hnorm_eq_zero_char v)
      have hre := congrArg Complex.re hc
      rw [Complex.ofReal_re] at hre
      exact hre
    have hcompl_eq : (∑' q : {q : LocalDiscQuot ω S hS v // q ≠ 0}, ‖φ v q.1‖) =
        ∑' q : ({0}ᶜ : Set (LocalDiscQuot ω S hS v)), ‖φ v q.1‖ := rfl
    rw [hcompl_eq]
    linarith
  obtain ⟨C_good, hCgood_pos, hgood⟩ := exists_good_localRegFactor_bound ω hm S hS hS_fin
  let d_K : ℕ := Module.finrank K E
  let b_K : ℕ := orbitExponent Gal(E/K) m
  let K_den : ℝ := (3 : ℝ) ^ (b_K * d_K) + (b_K * d_K : ℝ)
  have hKden_pos : 0 < K_den := by positivity
  have hgt1_exp : (1 : ℝ) < 1 + 1 / (4 * (m : ℝ)) := by
    have : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
    linarith
  let u_tail (v : FinPlace K) : ℝ :=
    2 * (C_good * (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (m : ℝ)))) +
      K_den * (v.asIdeal.absNorm : ℝ) ^ (-((m : ℝ) * s.re)))
  have hu_tail_sum : Summable u_tail :=
    (((FinPlace.summable_absNorm K hgt1_exp).mul_left C_good).add
      ((FinPlace.summable_absNorm K hms_re_gt1).mul_left K_den)).mul_left 2
  refine hu_tail_sum.of_norm_bounded_eventually ?_
  have hcof_good : ∀ᶠ v : FinPlace K in cofinite, v ∉ badEulerPlaces ω S hS_fin := by
    rw [eventually_cofinite]
    refine (badEulerPlaces ω S hS_fin).finite_toSet.subset fun v hv => ?_
    change ¬ v ∉ badEulerPlaces ω S hS_fin at hv
    exact not_not.mp hv
  have h1_tend : Tendsto (fun v : FinPlace K =>
      (v.asIdeal.absNorm : ℝ) ^ (-((m : ℝ) * s.re))) cofinite (𝓝 0) :=
    (FinPlace.summable_absNorm K hms_re_gt1).tendsto_cofinite_zero
  filter_upwards [hcof_good,
    h1_tend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * K_den) by positivity))] with v hv hv_small
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _), htail_eq v]
  set F_0 := localDiscFourier ω m S hS hS_fin v (s.re : ℂ) (0 : ToricChar ω S hS hS_fin)
  set D_0 := localOrbitEulerDen ω m S hS hS_fin v (s.re : ℂ) (0 : ToricChar ω S hS hS_fin)
  set R_0 := localRegFactor ω m S hS hS_fin v (s.re : ℂ) (0 : ToricChar ω S hS hS_fin)
  let Idx := Σ o : WeightOrbit Gal(E/K) m,
    FinPlace.Above (algebraMap K (orbitField K E o)) v
  have hcard_Idx : Fintype.card Idx ≤ b_K * d_K := by
    rw [Fintype.card_sigma]
    calc
      ∑ o : WeightOrbit Gal(E/K) m,
          Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) ≤
        ∑ _o : WeightOrbit Gal(E/K) m, d_K :=
        Finset.sum_le_sum fun o _ => card_above_orbitField_le o v
      _ = b_K * d_K := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
  let z0 (j : Idx) : ℂ :=
    (pullbackOrbitChar j.1 (toSphericalGrossenchar (0 : ToricChar ω S hS hS_fin))).euler j.2.1 *
      (j.2.1.asIdeal.absNorm : ℂ) ^ (-((m : ℂ) * (s.re : ℂ)))
  let r_v : ℝ := (v.asIdeal.absNorm : ℝ) ^ (-((m : ℝ) * s.re))
  have hqv_gt1 : 1 < (v.asIdeal.absNorm : ℝ) := one_lt_absNorm_real v
  have hqv_pos : 0 < (v.asIdeal.absNorm : ℝ) := zero_lt_one.trans hqv_gt1
  have hrv_nn : 0 ≤ r_v := Real.rpow_nonneg hqv_pos.le _
  have hrv_le1 : r_v ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hqv_gt1.le (by linarith)
  have hz0_le : ∀ j ∈ (univ : Finset Idx), ‖z0 j‖ ≤ r_v := by
    intro j _
    have h1 := (pullbackOrbitChar j.1
      (toSphericalGrossenchar (0 : ToricChar ω S hS hS_fin))).norm_euler_term_le
      j.2.1 ((m : ℂ) * (s.re : ℂ))
    have hre_eq : ((m : ℂ) * (s.re : ℂ)).re = (m : ℝ) * s.re := by simp [Complex.mul_re]
    rw [hre_eq] at h1
    refine h1.trans ?_
    dsimp only [r_v]
    rw [FinPlace.absNorm_relF j.2.2, Nat.cast_pow, Real.rpow_neg (pow_nonneg hqv_pos.le _),
      Real.rpow_neg hqv_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hqv_pos _)
      (Real.rpow_le_rpow hqv_pos.le
        (le_self_pow₀ hqv_gt1.le (j.2.1.relF_pos (algebraMap K (orbitField K E j.1))).ne')
        (by linarith))
  obtain ⟨_, happrox0⟩ := norm_prod_one_sub_approx (univ : Finset Idx) z0 hrv_nn hrv_le1 hz0_le
  have hD0_eq : D_0 = ∏ j : Idx, (1 - z0 j) := by
    dsimp only [D_0]; unfold localOrbitEulerDen
    rw [← Finset.univ_sigma_univ, Finset.prod_sigma]; rfl
  have hD0_diff : ‖D_0 - 1‖ ≤ K_den * r_v := by
    have h1 : D_0 - 1 = ((∏ j : Idx, (1 - z0 j)) - (1 - ∑ j : Idx, z0 j)) - ∑ j : Idx, z0 j := by
      rw [hD0_eq]; ring
    rw [h1]
    have hsum_z0 : ‖∑ j : Idx, z0 j‖ ≤ (b_K * d_K : ℝ) * r_v := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j : Idx, ‖z0 j‖ ≤ ∑ _j : Idx, r_v := Finset.sum_le_sum hz0_le
        _ = (Fintype.card Idx : ℝ) * r_v := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (b_K * d_K : ℝ) * r_v := by
          gcongr; exact_mod_cast hcard_Idx
    have hpow3 : (3 : ℝ) ^ (univ : Finset Idx).card ≤ (3 : ℝ) ^ (b_K * d_K) := by
      rw [Finset.card_univ]; exact pow_le_pow_right₀ (by norm_num) hcard_Idx
    have hr_sq : r_v ^ 2 ≤ r_v := by nlinarith
    calc
      ‖((∏ j : Idx, (1 - z0 j)) - (1 - ∑ j : Idx, z0 j)) - ∑ j : Idx, z0 j‖ ≤
          (3 : ℝ) ^ (univ : Finset Idx).card * r_v ^ 2 + (b_K * d_K : ℝ) * r_v :=
        (norm_sub_le _ _).trans (add_le_add happrox0 hsum_z0)
      _ ≤ (3 : ℝ) ^ (b_K * d_K) * r_v + (b_K * d_K : ℝ) * r_v := by
        have : (3 : ℝ) ^ (univ : Finset Idx).card * r_v ^ 2 ≤
            (3 : ℝ) ^ (b_K * d_K) * r_v :=
          (mul_le_mul_of_nonneg_right hpow3 (sq_nonneg r_v)).trans
            (mul_le_mul_of_nonneg_left hr_sq (by positivity))
        linarith
      _ = K_den * r_v := by dsimp only [K_den]; ring
  have hD0_half : (1 / 2 : ℝ) ≤ ‖D_0‖ := by
    have hsmall : K_den * r_v < 1 / 2 := by
      have hlt : r_v < 1 / (2 * K_den) := hv_small
      calc
        K_den * r_v < K_den * (1 / (2 * K_den)) := mul_lt_mul_of_pos_left hlt hKden_pos
        _ = 1 / 2 := by field_simp [hKden_pos.ne']
    have htri := norm_add_le D_0 (1 - D_0)
    rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
    linarith
  have hD0_ne : D_0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hF0_alg : F_0 - 1 = ((R_0 - 1) - (D_0 - 1)) / D_0 := by
    have hRD : R_0 = F_0 * D_0 := rfl
    rw [hRD]
    field_simp [hD0_ne]
    ring
  have hσ_reg_lt : (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ) < 1 / (m : ℝ) := by
    gcongr
    have : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    linarith
  have hre_sre : (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ) ≤ (s.re : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hσ_reg_lt.le.trans hs.le
  have hR0_le : ‖R_0 - 1‖ ≤ C_good * (v.asIdeal.absNorm : ℝ) ^ (-(1 + 1 / (4 * (m : ℝ)))) :=
    hgood hv hre_sre (0 : ToricChar ω S hS hS_fin)
  have hre_le_norm : F_0.re - 1 ≤ ‖F_0 - 1‖ := by
    have h1 : (F_0 - 1).re = F_0.re - 1 := by simp
    rw [← h1]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm (F_0 - 1))
  refine hre_le_norm.trans ?_
  rw [hF0_alg, norm_div]
  calc
    ‖(R_0 - 1) - (D_0 - 1)‖ / ‖D_0‖ ≤ (‖R_0 - 1‖ + ‖D_0 - 1‖) / (1 / 2 : ℝ) :=
      div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hD0_half
    _ = 2 * (‖R_0 - 1‖ + ‖D_0 - 1‖) := by ring
    _ ≤ u_tail v := by
      dsimp only [u_tail, r_v] at hD0_diff ⊢
      linarith

private lemma hasProd_eulerDen_above {F₀ F₁ : Type*} [Field F₀] [NumberField F₀]
    [Field F₁] [NumberField F₁] (i : F₀ →+* F₁) (ψ : SphericalGrossenchar F₁)
    {u : ℂ} (hu : 1 < u.re) :
    HasProd (fun v : FinPlace F₀ => (∏ w : FinPlace.Above i v, ψ.eulerDen w.1 u)⁻¹) (ψ.L u) := by
  have hhp := ψ.L_hasProd hu
  let eqvSig : (Σ v : FinPlace F₀, FinPlace.Above i v) ≃ FinPlace F₁ :=
    { toFun := fun ⟨_, w⟩ => w.1
      invFun := fun w => ⟨w.comap i, ⟨w, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hw⟩⟩ => by subst hw; rfl
      right_inv := fun _ => rfl }
  have hsig : HasProd (fun p : Σ v : FinPlace F₀, FinPlace.Above i v => (ψ.eulerDen p.2.1 u)⁻¹)
      (ψ.L u) :=
    eqvSig.hasProd_iff.mpr hhp
  refine HasProd.sigma hsig fun v => ?_
  rw [← Finset.prod_inv_distrib]
  exact hasProd_fintype _

/-- Global Euler product for `(localOrbitEulerDen v s χ)⁻¹` across all weight orbits `o`. -/
lemma hasProd_inv_localOrbitEulerDen [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {s : ℂ} (hms_gt1 : 1 < ((m : ℂ) * s).re) (χ : ToricChar ω S hS hS_fin) :
    HasProd (fun v : FinPlace K => (localOrbitEulerDen ω m S hS hS_fin v s χ)⁻¹)
      (∏ o : WeightOrbit Gal(E/K) m,
        (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)) := by
  have hL_o : ∀ o : WeightOrbit Gal(E/K) m,
      HasProd
        (fun v : FinPlace K =>
          (∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).eulerDen u.1 ((m : ℂ) * s))⁻¹)
        ((pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)) :=
    fun o => hasProd_eulerDen_above (algebraMap K (orbitField K E o))
      (pullbackOrbitChar o (toSphericalGrossenchar χ)) hms_gt1
  have hfin_o : ∀ (O : Finset (WeightOrbit Gal(E/K) m)),
      HasProd
        (fun v : FinPlace K =>
          (∏ o ∈ O, ∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).eulerDen u.1 ((m : ℂ) * s))⁻¹)
        (∏ o ∈ O, (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)) := by
    intro O
    induction O using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, inv_one]
      exact hasProd_one
    | insert o₀ O₀ ho₀ ih =>
      have hmul := (hL_o o₀).mul ih
      have hfn : (fun v : FinPlace K =>
          (∏ u : FinPlace.Above (algebraMap K (orbitField K E o₀)) v,
            (pullbackOrbitChar o₀ (toSphericalGrossenchar χ)).eulerDen u.1 ((m : ℂ) * s))⁻¹ *
          (∏ o ∈ O₀, ∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).eulerDen u.1 ((m : ℂ) * s))⁻¹) =
          (fun v : FinPlace K =>
            (∏ o ∈ insert o₀ O₀, ∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
              (pullbackOrbitChar o (toSphericalGrossenchar χ)).eulerDen u.1 ((m : ℂ) * s))⁻¹) := by
        funext v
        rw [Finset.prod_insert ho₀, mul_inv]
      rw [hfn] at hmul
      rw [Finset.prod_insert ho₀]
      exact hmul
  refine (hfin_o univ).congr fun T => ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold localOrbitEulerDen
  rfl

/-- Exact global discrete Fourier factorization on `Re(s) > 1 / m`:
the global discrete Campana transform on `DiscToricSpace ω S hS` is absolutely summable and
equals `globalRegEuler ω m S hS hS_fin s χ * ∏_o (pullbackOrbitChar o χ).L (m * s)`. -/
theorem discFourier_eq_globalRegEuler_mul_L [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {s : ℂ} (hs : 1 / (m : ℝ) < s.re) (χ : ToricChar ω S hS hS_fin) :
    Summable (fun d : DiscToricSpace ω S hS =>
      ‖globalDiscFourierTerm ω m S hS hS_fin s χ d‖) ∧
      Summable (globalDiscFourierTerm ω m S hS hS_fin s χ) ∧
      (∑' d : DiscToricSpace ω S hS, globalDiscFourierTerm ω m S hS hS_fin s χ d) =
        globalRegEuler ω m S hS hS_fin s χ *
          ∏ o : WeightOrbit Gal(E/K) m,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s) := by
  let φ := fun v q => localDiscFourierTerm ω m S hS hS_fin v s χ q
  let Φ := globalDiscFourierTerm ω m S hS hS_fin s χ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have hs_pos : 0 < s.re := lt_trans (div_pos one_pos hm_pos) hs
  have hms_gt1 : 1 < ((m : ℂ) * s).re := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rwa [div_lt_iff₀' hm_pos] at hs
  have hL_prod := hasProd_inv_localOrbitEulerDen ω m S hS hS_fin hms_gt1 χ
  let σ_lo : ℝ := 1 / (m : ℝ)
  have hσ_reg_lt : (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ) < σ_lo := by
    dsimp only [σ_lo]
    gcongr
    have : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    linarith
  obtain ⟨_, hreg_bdd⟩ := differentiableOn_and_bounded_globalRegEuler ω hm S hS hS_fin
  obtain ⟨_, _, hreg_hp_le⟩ := hreg_bdd hσ_reg_lt
  have hreg_hp : HasProd (fun v : FinPlace K => localRegFactor ω m S hS hS_fin v s χ)
      (globalRegEuler ω m S hS hS_fin s χ) :=
    (hreg_hp_le hs.le χ).1
  have hdisc_hp : HasProd (fun v : FinPlace K => localDiscFourier ω m S hS hS_fin v s χ)
      (globalRegEuler ω m S hS hS_fin s χ *
        ∏ o : WeightOrbit Gal(E/K) m,
          (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)) := by
    refine (hreg_hp.mul hL_prod).congr fun T => ?_
    refine Finset.prod_congr rfl fun v _ => ?_
    have hden_ne : localOrbitEulerDen ω m S hS hS_fin v s χ ≠ 0 := by
      unfold localOrbitEulerDen
      refine Finset.prod_ne_zero_iff.mpr fun o _ =>
        Finset.prod_ne_zero_iff.mpr fun u _ => ?_
      exact (pullbackOrbitChar o (toSphericalGrossenchar χ)).eulerDen_ne_zero u.1
        (by linarith : ((m : ℂ) * s).re ≠ 0)
    unfold localRegFactor
    exact mul_inv_cancel_right₀ hden_ne _
  have hφ0 : ∀ v, φ v 0 = 1 := fun v =>
    localDiscFourierTerm_zero ω m S hS hS_fin v s χ
  have hφ_loc : ∀ v, Summable (fun q : LocalDiscQuot ω S hS v => ‖φ v q‖) := by
    intro v
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_localDiscFourier_term_le ω m S hS hS_fin v (s := s) (σ_0 := s.re) le_rfl χ)
      (summable_localDiscToricHeight_rpow ω S hS v hs_pos)
  have hφ_tail := summable_discFourier_nonzero_tail ω hm S hS hS_fin hs χ
  obtain ⟨hΦ_norm, hΦ_sum, hΦ_hp⟩ := hasProd_dfinsupp_prod φ hφ0 hφ_loc hφ_tail
  exact ⟨hΦ_norm, hΦ_sum, hΦ_hp.unique hdisc_hp⟩

end GoodPlaceMackeyAndEulerProduct

end FinitePlaceMackeyEuler

/-! ### Global Poisson–Euler identity, meromorphic continuation, and leading-constant positivity -/

section MeromorphicContinuationAndPositivity

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E] [Fintype ι]

private lemma cpow_ofReal_finset_prod {α : Type*} (T : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ T, 0 ≤ f a) (z : ℂ) :
    ((∏ a ∈ T, f a : ℝ) : ℂ) ^ z = ∏ a ∈ T, (f a : ℂ) ^ z := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a₀ T₀ ha₀ ih =>
    rw [Finset.prod_insert ha₀, Finset.prod_insert ha₀, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf a₀ (Finset.mem_insert_self a₀ T₀))
        (Finset.prod_nonneg fun a ha => hf a (Finset.mem_insert_of_mem ha)),
      ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))]

private lemma addChar_finset_sum {G M : Type*} [AddCommMonoid G] [CommMonoid M]
    (ψ : AddChar G M) {α : Type*} (T : Finset α) (g : α → G) :
    ψ (∑ a ∈ T, g a) = ∏ a ∈ T, ψ (g a) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a₀ T₀ ha₀ ih =>
    rw [Finset.sum_insert ha₀, AddChar.map_add_eq_mul, Finset.prod_insert ha₀, ih]

lemma discToricSpace_eq_sum_single (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (d : DiscToricSpace ω S hS) :
    d = ∑ v ∈ d.support,
      DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v (d v) := by
  have hsum_apply : ∀ (F : Finset (FinPlace K)) (u : FinPlace K),
      ((∑ v ∈ F,
        DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v (d v)) :
        DiscToricSpace ω S hS) u =
        if u ∈ F then d u else 0 := by
    intro F u
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, DFinsupp.zero_apply, ite_eq_right (Finset.notMem_empty u)]
    | insert v₀ F₀ hv₀ ih =>
      rw [Finset.sum_insert hv₀, DFinsupp.add_apply, ih]
      by_cases huv₀ : u = v₀
      · subst huv₀
        rw [DFinsupp.single_eq_same, ite_eq_right hv₀, add_zero,
          ite_eq_left (Finset.mem_insert_self u F₀)]
      · rw [DFinsupp.single_eq_of_ne huv₀, zero_add]
        by_cases huF : u ∈ F₀
        · rw [ite_eq_left huF, ite_eq_left (Finset.mem_insert_of_mem huF)]
        · rw [ite_eq_right huF, ite_eq_right (by simp [Finset.mem_insert, huv₀, huF])]
  refine DFinsupp.ext fun u => ?_
  rw [hsum_apply d.support u]
  by_cases hu : u ∈ d.support
  · rw [ite_eq_left hu]
  · rw [ite_eq_right hu, DFinsupp.notMem_support_iff.mp hu]

lemma toricAddChar_zero_disc_eq_prod (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (χ : ToricChar ω S hS hS_fin) (d : DiscToricSpace ω S hS) :
    toricAddChar χ (0, d) =
      ∏ v ∈ d.support,
        toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v (d v)) := by
  have hd_pair : ((0 : ArchToricSpace K E), d) =
      ∑ v ∈ d.support,
        ((0 : ArchToricSpace K E),
          DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v (d v)) := by
    apply Prod.ext
    · change (0 : ArchToricSpace K E) =
        (∑ v ∈ d.support,
          ((0 : ArchToricSpace K E),
            DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v (d v))).1
      rw [Prod.fst_sum, Finset.sum_const_zero]
    · change d =
        (∑ v ∈ d.support,
          ((0 : ArchToricSpace K E),
            DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v (d v))).2
      rw [Prod.snd_sum]
      exact discToricSpace_eq_sum_single ω S hS d
  conv_lhs => rw [hd_pair]
  exact addChar_finset_sum (toricAddChar χ) d.support _

lemma globalDiscFourierTerm_eq (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (s : ℂ) (χ : ToricChar ω S hS hS_fin) (d : DiscToricSpace ω S hS) :
    globalDiscFourierTerm ω m S hS hS_fin s χ d =
      ((∏ v ∈ d.support, localDiscCampanaFactor ω m S hS v (d v) : ℝ) : ℂ) *
        ((∏ v ∈ d.support, localDiscToricHeight ω S hS v (d v) : ℝ) : ℂ) ^ (-s) *
        toricAddChar χ (0, d) := by
  unfold globalDiscFourierTerm localDiscFourierTerm
  rw [Complex.ofReal_prod,
    cpow_ofReal_finset_prod d.support _
      (fun v _ => zero_le_one.trans (one_le_localDiscToricHeight ω S hS v (d v))) (-s),
    toricAddChar_zero_disc_eq_prod ω S hS hS_fin χ d,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma toricGroup_fourier_integrand_eq (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (s : ℂ) (χ : ToricChar ω S hS hS_fin) (p : ToricGroup ω S hS) :
    (toricGroupCampanaIndicator ω m S hS p : ℂ) *
      (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar χ p =
      (((∏ v : InfinitePlace K, archToricHeightFiber v (p.1 v) : ℝ) : ℂ) ^ (-s) *
        toricAddChar χ (p.1, 0)) *
      globalDiscFourierTerm ω m S hS hS_fin s χ p.2 := by
  have hp_add : p = (p.1, (0 : DiscToricSpace ω S hS)) + ((0 : ArchToricSpace K E), p.2) :=
    Prod.ext (add_zero p.1).symm (zero_add p.2).symm
  have hchar : toricAddChar χ p = toricAddChar χ (p.1, 0) * toricAddChar χ (0, p.2) := by
    conv_lhs => rw [hp_add]
    exact AddChar.map_add_eq_mul (toricAddChar χ) _ _
  have hA_nn : 0 ≤ ∏ v : InfinitePlace K, archToricHeightFiber v (p.1 v) :=
    Finset.prod_nonneg fun v _ => zero_le_one.trans (one_le_archToricHeightFiber v (p.1 v))
  have hD_nn : 0 ≤ ∏ v ∈ p.2.support, localDiscToricHeight ω S hS v (p.2 v) :=
    Finset.prod_nonneg fun v _ => zero_le_one.trans (one_le_localDiscToricHeight ω S hS v (p.2 v))
  have hht : (toricGroupHeight ω S hS p : ℂ) ^ (-s) =
      ((∏ v : InfinitePlace K, archToricHeightFiber v (p.1 v) : ℝ) : ℂ) ^ (-s) *
        ((∏ v ∈ p.2.support, localDiscToricHeight ω S hS v (p.2 v) : ℝ) : ℂ) ^ (-s) := by
    unfold toricGroupHeight
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA_nn hD_nn]
  rw [globalDiscFourierTerm_eq, hchar, hht]
  unfold toricGroupCampanaIndicator
  ring

/-- Product Haar Fubini evaluation of the global toric Campana Fourier transform on `Re(s) > 1 / m`. -/
lemma toricHaar_campana_fourier [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {s : ℂ} (hs : 1 / (m : ℝ) < s.re) (χ : ToricChar ω S hS hS_fin) :
    Integrable
      (fun p : ToricGroup ω S hS =>
        (toricGroupCampanaIndicator ω m S hS p : ℂ) *
          (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar χ p)
      (toricHaar ω S hS) ∧
    (∫ p : ToricGroup ω S hS,
      (toricGroupCampanaIndicator ω m S hS p : ℂ) *
        (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar χ p ∂(toricHaar ω S hS)) =
      archTransformFormula s χ *
        globalRegEuler ω m S hS hS_fin s χ *
        ∏ o : WeightOrbit Gal(E/K) m,
          (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have hs_pos : 0 < s.re := lt_trans (div_pos one_pos hm_pos) hs
  let f_arch (x : ArchToricSpace K E) : ℂ :=
    ((∏ v : InfinitePlace K, archToricHeightFiber v (x v) : ℝ) : ℂ) ^ (-s) *
      toricAddChar χ (x, 0)
  let f_disc (d : DiscToricSpace ω S hS) : ℂ :=
    globalDiscFourierTerm ω m S hS hS_fin s χ d
  obtain ⟨hint_arch, hval_arch⟩ := archHaar_fourier_transform hs_pos χ
  obtain ⟨hnorm_disc, _, hval_disc⟩ := discFourier_eq_globalRegEuler_mul_L ω hm S hS hS_fin hs χ
  have hint_disc : Integrable f_disc (Measure.count : Measure (DiscToricSpace ω S hS)) :=
    integrable_count_iff.mpr hnorm_disc
  have hint_cnt_val :
      (∫ d : DiscToricSpace ω S hS, f_disc d ∂(Measure.count : Measure (DiscToricSpace ω S hS))) =
        ∑' d : DiscToricSpace ω S hS, f_disc d := by
    rw [integral_countable hint_disc]
    refine tsum_congr fun d => ?_
    rw [measureReal_def, Measure.count_singleton' (MeasurableSet.singleton d),
      ENNReal.toReal_one, one_smul]
  have hfn :
      (fun p : ToricGroup ω S hS =>
        (toricGroupCampanaIndicator ω m S hS p : ℂ) *
          (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar χ p) =
      fun p : ArchToricSpace K E × DiscToricSpace ω S hS => f_arch p.1 * f_disc p.2 := by
    funext p
    exact toricGroup_fourier_integrand_eq ω m S hS hS_fin s χ p
  rw [hfn]
  unfold toricHaar
  have hint_prod : Integrable
      (fun p : ArchToricSpace K E × DiscToricSpace ω S hS => f_arch p.1 • f_disc p.2)
      ((archHaar K E).prod (Measure.count : Measure (DiscToricSpace ω S hS))) :=
    hint_arch.smul_prod hint_disc
  refine ⟨hint_prod, ?_⟩
  rw [integral_prod_mul f_arch f_disc, hval_arch, hint_cnt_val, hval_disc, ← mul_assoc]

/-- Local box comparison `‖archTransformFormula s χ‖ ≤ C_box * ‖archTransformFormula (σ_lo : ℂ) χ‖`
uniform in `χ` on `{s : ℂ | σ_lo ≤ s.re ∧ s.re ≤ σ_hi ∧ |s.im| ≤ T}`. -/
lemma norm_archTransformFormula_le_of_box
    (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {σ_lo σ_hi T : ℝ} (hσ_lo : 0 < σ_lo) (hT : 0 ≤ T)
    {s : ℂ} (hlo : σ_lo ≤ s.re) (hhi : s.re ≤ σ_hi) (him : |s.im| ≤ T)
    (χ : ToricChar ω S hS hS_fin) :
    ‖archTransformFormula s χ‖ ≤
      (((σ_hi + T) / σ_lo) ^ Fintype.card (InfinitePlace K) *
        (2 * (1 + T / σ_lo)) ^ (∑ v : InfinitePlace K, Fintype.card (InfFiber K E v))) *
      ‖archTransformFormula (σ_lo : ℂ) χ‖ := by
  have hσ_hi_pos : 0 < σ_hi := hσ_lo.trans_le (hlo.trans hhi)
  have hnorm_σ : ‖(σ_lo : ℂ)‖ = σ_lo := by
    rw [Complex.norm_real, Real.norm_of_nonneg hσ_lo.le]
  have hnorm_s : ‖s‖ ≤ ((σ_hi + T) / σ_lo) * ‖(σ_lo : ℂ)‖ := by
    rw [hnorm_σ, div_mul_cancel₀ _ hσ_lo.ne']
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (hσ_lo.trans_le hlo)] at h1
    linarith
  have hfac_w : ∀ (w : InfinitePlace E),
      (‖s + Complex.I * (toricArchFreq χ w : ℂ)‖)⁻¹ ≤
        (2 * (1 + T / σ_lo)) * (‖(σ_lo : ℂ) + Complex.I * (toricArchFreq χ w : ℂ)‖)⁻¹ := by
    intro w
    set κ := toricArchFreq χ w
    set z_s : ℂ := s + Complex.I * (κ : ℂ)
    set z_0 : ℂ := (σ_lo : ℂ) + Complex.I * (κ : ℂ)
    have hz_s_re : z_s.re = s.re := by simp [z_s]
    have hz_s_im : z_s.im = s.im + κ := by simp [z_s]
    have hz_0_re : z_0.re = σ_lo := by simp [z_0]
    have hz_0_im : z_0.im = κ := by simp [z_0]
    have hz_s_pos : 0 < ‖z_s‖ := by
      have h1 : σ_lo ≤ |z_s.re| := by rw [hz_s_re, abs_of_pos (hσ_lo.trans_le hlo)]; exact hlo
      exact hσ_lo.trans_le (h1.trans (Complex.abs_re_le_norm z_s))
    have hz_0_pos : 0 < ‖z_0‖ := by
      have h1 : σ_lo ≤ |z_0.re| := by rw [hz_0_re, abs_of_pos hσ_lo]
      exact hσ_lo.trans_le (h1.trans (Complex.abs_re_le_norm z_0))
    have hsum_le : σ_lo + |s.im + κ| ≤ 2 * ‖z_s‖ := by
      have h1 : σ_lo ≤ ‖z_s‖ := by
        calc
          σ_lo ≤ |z_s.re| := by rw [hz_s_re, abs_of_pos (hσ_lo.trans_le hlo)]; exact hlo
          _ ≤ ‖z_s‖ := Complex.abs_re_le_norm z_s
      have h2 : |s.im + κ| ≤ ‖z_s‖ := by
        rw [← hz_s_im]
        exact Complex.abs_im_le_norm z_s
      linarith
    have hz_0_le : ‖z_0‖ ≤ (2 * (1 + T / σ_lo)) * ‖z_s‖ := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z_0
      rw [hz_0_re, abs_of_pos hσ_lo, hz_0_im] at h1
      have htri : |κ| ≤ |s.im + κ| + |s.im| := by
        have h := abs_add_le (s.im + κ) (-s.im)
        simpa using h
      have hT_le : T ≤ (T / σ_lo) * (σ_lo + |s.im + κ|) := by
        have hmul : (T / σ_lo) * σ_lo = T := div_mul_cancel₀ T hσ_lo.ne'
        have hnn : 0 ≤ (T / σ_lo) * |s.im + κ| :=
          mul_nonneg (div_nonneg hT hσ_lo.le) (abs_nonneg _)
        linarith
      calc
        ‖z_0‖ ≤ σ_lo + |s.im + κ| + T := by linarith
        _ ≤ (1 + T / σ_lo) * (σ_lo + |s.im + κ|) := by linarith
        _ ≤ (1 + T / σ_lo) * (2 * ‖z_s‖) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 * (1 + T / σ_lo)) * ‖z_s‖ := by ring
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hz_s_pos hz_0_pos,
      one_mul]
    exact hz_0_le
  let A_c : ℝ := (σ_hi + T) / σ_lo
  let B_c : ℝ := 2 * (1 + T / σ_lo)
  have hAc_nn : 0 ≤ A_c := by positivity
  have hBc_nn : 0 ≤ B_c := by positivity
  have hprod_norm_s :
      ‖archTransformFormula s χ‖ =
        ∏ v : InfinitePlace K,
          ‖((archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
              (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
                (Fintype.card (InfFiber K E v) - 1)) : ℝ) : ℂ) * s /
            ∏ w : InfFiber K E v, (s + Complex.I * (toricArchFreq χ w.1 : ℂ))‖ := by
    unfold archTransformFormula
    exact Complex.norm_prod _ _
  have hprod_norm_0 :
      ‖archTransformFormula (σ_lo : ℂ) χ‖ =
        ∏ v : InfinitePlace K,
          ‖((archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
              (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
                (Fintype.card (InfFiber K E v) - 1)) : ℝ) : ℂ) * (σ_lo : ℂ) /
            ∏ w : InfFiber K E v, ((σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ))‖ := by
    unfold archTransformFormula
    exact Complex.norm_prod _ _
  rw [hprod_norm_s]
  calc
    (∏ v : InfinitePlace K,
      ‖((archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
          (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
            (Fintype.card (InfFiber K E v) - 1)) : ℝ) : ℂ) * s /
        ∏ w : InfFiber K E v, (s + Complex.I * (toricArchFreq χ w.1 : ℂ))‖) ≤
    ∏ v : InfinitePlace K,
      ((A_c * B_c ^ Fintype.card (InfFiber K E v)) *
        ‖((archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
            (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
              (Fintype.card (InfFiber K E v) - 1)) : ℝ) : ℂ) * (σ_lo : ℂ) /
          ∏ w : InfFiber K E v, ((σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ))‖) := by
      refine finset_prod_le_prod_real univ _ _ (fun _ _ => norm_nonneg _) fun v _ => ?_
      let c_v : ℂ := ((archChamberJacobian K E v * (Fintype.card (InfFiber K E v) : ℝ) /
        (((Place.inf (archBasepoint K E v).1).deg : ℝ) ^
          (Fintype.card (InfFiber K E v) - 1)) : ℝ) : ℂ)
      have hnorm_fac : ∀ z : ℂ,
          ‖c_v * z / ∏ w : InfFiber K E v, (z + Complex.I * (toricArchFreq χ w.1 : ℂ))‖ =
            ‖c_v‖ * ‖z‖ *
              ∏ w : InfFiber K E v, ‖z + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹ := by
        intro z
        rw [norm_div, norm_mul, Complex.norm_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      change ‖c_v * s / ∏ w : InfFiber K E v, (s + Complex.I * (toricArchFreq χ w.1 : ℂ))‖ ≤
        (A_c * B_c ^ Fintype.card (InfFiber K E v)) *
          ‖c_v * (σ_lo : ℂ) /
            ∏ w : InfFiber K E v, ((σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ))‖
      rw [hnorm_fac s, hnorm_fac (σ_lo : ℂ)]
      have hprod_w :
          (∏ w : InfFiber K E v, ‖s + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹) ≤
            (B_c ^ Fintype.card (InfFiber K E v)) *
              ∏ w : InfFiber K E v, ‖(σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹ := by
        calc
          (∏ w : InfFiber K E v, ‖s + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹) ≤
              ∏ w : InfFiber K E v,
                (B_c * ‖(σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹) :=
            finset_prod_le_prod_real univ _ _
              (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) fun w _ => hfac_w w.1
          _ = (B_c ^ Fintype.card (InfFiber K E v)) *
                ∏ w : InfFiber K E v, ‖(σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      have h1 : ‖c_v‖ * ‖s‖ *
            (∏ w : InfFiber K E v, ‖s + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹) ≤
          (‖c_v‖ * (A_c * ‖(σ_lo : ℂ)‖)) *
            ((B_c ^ Fintype.card (InfFiber K E v)) *
              ∏ w : InfFiber K E v, ‖(σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnorm_s (norm_nonneg _)) hprod_w
          (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (mul_nonneg hAc_nn (norm_nonneg _)))
      linarith [show (‖c_v‖ * (A_c * ‖(σ_lo : ℂ)‖)) *
        ((B_c ^ Fintype.card (InfFiber K E v)) *
          ∏ w : InfFiber K E v, ‖(σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹) =
        (A_c * B_c ^ Fintype.card (InfFiber K E v)) *
          (‖c_v‖ * ‖(σ_lo : ℂ)‖ *
            ∏ w : InfFiber K E v, ‖(σ_lo : ℂ) + Complex.I * (toricArchFreq χ w.1 : ℂ)‖⁻¹) by ring]
    _ = (A_c ^ Fintype.card (InfinitePlace K) *
          B_c ^ (∑ v : InfinitePlace K, Fintype.card (InfFiber K E v))) *
        ‖archTransformFormula (σ_lo : ℂ) χ‖ := by
      rw [hprod_norm_0, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ]
      congr 2
      have hpow_sum : ∀ (U : Finset (InfinitePlace K)),
          ∏ v ∈ U, B_c ^ Fintype.card (InfFiber K E v) =
            B_c ^ (∑ v ∈ U, Fintype.card (InfFiber K E v)) := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp
        | insert v₀ U₀ hv₀ ih =>
          rw [Finset.prod_insert hv₀, Finset.sum_insert hv₀, ih, pow_add]
      exact hpow_sum univ

/-- Entire orbit-level regularized `L`-factor:
`poleRemovedL1 (orbitField K E o) u` when `pullbackOrbitChar o χ = 1`, and
`(u - 1) * (pullbackOrbitChar o χ).L u` otherwise. -/
def regOrbitL (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (o : WeightOrbit Gal(E/K) m) (χ : ToricChar ω S hS hS_fin) (u : ℂ) : ℂ :=
  if pullbackOrbitChar o (toSphericalGrossenchar χ) = 1 then
    SphericalGrossenchar.poleRemovedL1 (orbitField K E o) u
  else
    (u - 1) * (pullbackOrbitChar o (toSphericalGrossenchar χ)).L u

lemma differentiable_regOrbitL (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (o : WeightOrbit Gal(E/K) m) (χ : ToricChar ω S hS hS_fin) :
    Differentiable ℂ (regOrbitL ω m S hS hS_fin o χ) := by
  by_cases h : pullbackOrbitChar o (toSphericalGrossenchar χ) = 1
  · have hfn : regOrbitL ω m S hS hS_fin o χ =
        SphericalGrossenchar.poleRemovedL1 (orbitField K E o) := by
      funext u; unfold regOrbitL; exact ite_eq_left h
    rw [hfn]
    exact SphericalGrossenchar.differentiable_poleRemovedL1
  · have hfn : regOrbitL ω m S hS hS_fin o χ =
        fun u => (u - 1) * (pullbackOrbitChar o (toSphericalGrossenchar χ)).L u := by
      funext u; unfold regOrbitL; exact ite_eq_right h
    rw [hfn]
    exact (differentiable_id.sub_const 1).mul
      (SphericalGrossenchar.differentiable_L_of_ne_one h)

lemma regOrbitL_eq_of_ne_one (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (o : WeightOrbit Gal(E/K) m) (χ : ToricChar ω S hS hS_fin) {u : ℂ} (hu : u ≠ 1) :
    regOrbitL ω m S hS hS_fin o χ u =
      (u - 1) * (pullbackOrbitChar o (toSphericalGrossenchar χ)).L u := by
  unfold regOrbitL
  by_cases h : pullbackOrbitChar o (toSphericalGrossenchar χ) = 1
  · rw [ite_eq_left h, h, SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hu]
  · rw [ite_eq_right h]

lemma regOrbitL_one (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (o : WeightOrbit Gal(E/K) m) (χ : ToricChar ω S hS hS_fin) :
    regOrbitL ω m S hS hS_fin o χ 1 =
      if pullbackOrbitChar o (toSphericalGrossenchar χ) = 1 then
        (SphericalGrossenchar.residueL1 (orbitField K E o) : ℂ)
      else 0 := by
  unfold regOrbitL
  by_cases h : pullbackOrbitChar o (toSphericalGrossenchar χ) = 1
  · rw [ite_eq_left h, ite_eq_left h, SphericalGrossenchar.poleRemovedL1_one]
  · rw [ite_eq_right h, ite_eq_right h, sub_self, zero_mul]

/-- Uniform right-half-plane bound `‖regOrbitL o χ u‖ ≤ C_o * (2 + ‖u - 1‖) * M^{2 [E : ℚ] η}`
for `1 - 2 η ≤ Re(u)` (`0 < η ≤ 1 / 4`), valid simultaneously for trivial and nontrivial
pullback characters and across both `Re(u) ≤ 1 + η` and `Re(u) > 1 + η`. -/
lemma exists_norm_regOrbitL_le (ω : Module.Basis ι K E) {m : ℕ} (hm : 1 ≤ m)
    (S : Set (Place K)) (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (o : WeightOrbit Gal(E/K) m) :
    ∃ C_o : ℝ, 0 < C_o ∧
      ∀ (χ : ToricChar ω S hS hS_fin) {u : ℂ}, 1 - 2 * η ≤ u.re →
        ‖regOrbitL ω m S hS hS_fin o χ u‖ ≤
          C_o * (2 + ‖u - 1‖) *
            (2 + |u.im| + (toSphericalGrossenchar χ).archNorm) ^
              (2 * (Module.finrank ℚ E : ℝ) * η) := by
  let F_o := orbitField K E o
  have hη1 : η ≤ 1 := hη4.trans (by norm_num)
  obtain ⟨C_nt, hCnt_pos, hCnt⟩ :=
    SphericalGrossenchar.uniform_vertical_strip_convexity
      (F := F_o) (H₀ := orbitUniformConductor ω S hS hS_fin o)
      (isOpen_comap_orbitUniformConductor ω S hS hS_fin o)
      (eventually_subgroup_le_comap_orbitUniformConductor ω S hS hS_fin o)
      hη0 hη1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    SphericalGrossenchar.poleRemovedL1_vertical_strip_convexity (F := F_o) hη0 hη1
  let C_rt : ℝ := ((1 : SphericalGrossenchar F_o).L ((1 + η : ℝ) : ℂ)).re
  have hCrt_pos : 0 < C_rt :=
    (SphericalGrossenchar.L_one_real_pos (F := F_o) (by linarith : 1 < 1 + η)).2
  let θ_1 : ℝ := 2 * (Module.finrank ℚ E : ℝ) * η
  have hθ1_nn : 0 ≤ θ_1 := by positivity
  let K_arch : ℝ := ((m : ℝ) * (Module.finrank K E : ℝ)) + 1
  have hKarch_ge1 : 1 ≤ K_arch := by
    have : (0 : ℝ) ≤ (m : ℝ) * (Module.finrank K E : ℝ) := by positivity
    dsimp only [K_arch]; linarith
  let C_base : ℝ := max (max C_nt C₁) C_rt
  have hCbase_pos : 0 < C_base := lt_max_of_lt_left (lt_max_of_lt_left hCnt_pos)
  let C_o : ℝ := C_base * (K_arch ^ θ_1)
  have hCo_pos : 0 < C_o := mul_pos hCbase_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hfinrank_le : (Module.finrank ℚ F_o : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by
    have hdvd : Module.finrank ℚ F_o ≤ Module.finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F_o E]
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    exact_mod_cast hdvd
  refine ⟨C_o, hCo_pos, fun χ {u} hu_lo => ?_⟩
  let ψ := toSphericalGrossenchar χ
  let ψ_o := pullbackOrbitChar o ψ
  let M_E : ℝ := 2 + |u.im| + ψ.archNorm
  let M_o : ℝ := 2 + |u.im| + ψ_o.archNorm
  have hME_ge1 : 1 ≤ M_E := by
    dsimp only [M_E]; linarith [abs_nonneg u.im, ψ.archNorm_nonneg]
  have hMo_ge1 : 1 ≤ M_o := by
    dsimp only [M_o]; linarith [abs_nonneg u.im, ψ_o.archNorm_nonneg]
  have hMo_le : M_o ≤ K_arch * M_E := by
    have harch := archNorm_pullbackOrbitChar_le o ψ
    have h1 : (m * Module.finrank K E : ℝ) ≤ K_arch := by
      dsimp only [K_arch]; linarith
    dsimp only [M_o, M_E]
    nlinarith [abs_nonneg u.im, ψ.archNorm_nonneg]
  have hMo_pow_le : M_o ^ θ_1 ≤ (K_arch ^ θ_1) * (M_E ^ θ_1) := by
    calc
      M_o ^ θ_1 ≤ (K_arch * M_E) ^ θ_1 :=
        Real.rpow_le_rpow (by linarith) hMo_le hθ1_nn
      _ = (K_arch ^ θ_1) * (M_E ^ θ_1) :=
        Real.mul_rpow (by linarith) (by linarith)
  have him_le_norm : 2 + |u.im| ≤ 2 + ‖u - 1‖ := by
    have h1 : |u.im| = |(u - 1).im| := by simp
    linarith [Complex.abs_im_le_norm (u - 1)]
  suffices hraw : ‖regOrbitL ω m S hS hS_fin o χ u‖ ≤ C_base * (2 + ‖u - 1‖) * M_o ^ θ_1 by
    calc
      ‖regOrbitL ω m S hS hS_fin o χ u‖ ≤ C_base * (2 + ‖u - 1‖) * ((K_arch ^ θ_1) * M_E ^ θ_1) :=
        hraw.trans (mul_le_mul_of_nonneg_left hMo_pow_le (by positivity))
      _ = C_o * (2 + ‖u - 1‖) * M_E ^ θ_1 := by dsimp only [C_o]; ring
  by_cases hu_hi : u.re ≤ 1 + η
  · have hu_neg_half : (-1 / 2 : ℝ) ≤ u.re := by linarith
    have hexp_le : (Module.finrank ℚ F_o : ℝ) * (1 + η - u.re) / (3 / 2 + η) ≤ θ_1 := by
      have hnum_nn : 0 ≤ 1 + η - u.re := by linarith
      have hnum_le : 1 + η - u.re ≤ 3 * η := by linarith
      have hden_ge : (3 / 2 : ℝ) ≤ 3 / 2 + η := by linarith
      calc
        (Module.finrank ℚ F_o : ℝ) * (1 + η - u.re) / (3 / 2 + η) ≤
            (Module.finrank ℚ E : ℝ) * (3 * η) / (3 / 2) := by
          have h1 : (Module.finrank ℚ F_o : ℝ) * (1 + η - u.re) ≤
              (Module.finrank ℚ E : ℝ) * (3 * η) :=
            mul_le_mul hfinrank_le hnum_le hnum_nn (Nat.cast_nonneg _)
          exact div_le_div₀ (by positivity) h1 (by norm_num) hden_ge
        _ = θ_1 := by dsimp only [θ_1]; ring
    unfold regOrbitL
    by_cases h1 : ψ_o = 1
    · rw [ite_eq_left h1]
      have hp := hC₁ hu_neg_half hu_hi
      have hbase_le : 2 + |u.im| ≤ M_o := by
        dsimp only [M_o]; linarith [ψ_o.archNorm_nonneg]
      have hpow1 : (2 + |u.im|) ^ ((Module.finrank ℚ F_o : ℝ) * (1 + η - u.re) / (3 / 2 + η)) ≤
          M_o ^ θ_1 := by
        have hnn_exp : 0 ≤ (Module.finrank ℚ F_o : ℝ) * (1 + η - u.re) / (3 / 2 + η) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
        exact (Real.rpow_le_rpow (by linarith [abs_nonneg u.im]) hbase_le hnn_exp).trans
          (Real.rpow_le_rpow_of_exponent_le hMo_ge1 hexp_le)
      have hC₁_le : C₁ ≤ C_base := le_trans (le_max_right _ _) (le_max_left _ _)
      calc
        ‖SphericalGrossenchar.poleRemovedL1 F_o u‖ ≤
            C₁ * (2 + |u.im|) *
              (2 + |u.im|) ^ ((Module.finrank ℚ F_o : ℝ) * (1 + η - u.re) / (3 / 2 + η)) := hp
        _ ≤ C_base * (2 + ‖u - 1‖) * M_o ^ θ_1 := by
          refine mul_le_mul (mul_le_mul hC₁_le him_le_norm (by positivity) hCbase_pos.le)
            hpow1 (Real.rpow_nonneg (by positivity) _) (by positivity)
    · rw [ite_eq_right h1, norm_mul]
      have hp := hCnt ψ_o h1 (orbitUniformConductor_le_ker ω S hS hS_fin o χ) hu_neg_half hu_hi
      have hpow1 : M_o ^ ((Module.finrank ℚ F_o : ℝ) * (1 + η - u.re) / (3 / 2 + η)) ≤ M_o ^ θ_1 :=
        Real.rpow_le_rpow_of_exponent_le hMo_ge1 hexp_le
      have hCnt_le : C_nt ≤ C_base := le_trans (le_max_left _ _) (le_max_left _ _)
      have hu_le : ‖u - 1‖ ≤ 2 + ‖u - 1‖ := by linarith
      calc
        ‖u - 1‖ * ‖ψ_o.L u‖ ≤ (2 + ‖u - 1‖) * (C_nt * M_o ^ θ_1) :=
          mul_le_mul hu_le (hp.trans (mul_le_mul_of_nonneg_left hpow1 hCnt_pos.le))
            (norm_nonneg _) (by positivity)
        _ ≤ C_base * (2 + ‖u - 1‖) * M_o ^ θ_1 := by
          have h1' : (2 + ‖u - 1‖) * (C_nt * M_o ^ θ_1) = C_nt * (2 + ‖u - 1‖) * M_o ^ θ_1 := by
            ring
          rw [h1']
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCnt_le (by positivity))
            (Real.rpow_nonneg (by linarith) _)
  · push Not at hu_hi
    have hu_ne1 : u ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at hu_hi
      linarith
    rw [regOrbitL_eq_of_ne_one ω m S hS hS_fin o χ hu_ne1, norm_mul]
    have hL := ψ_o.norm_L_le_of_re_ge (by linarith : 1 < 1 + η) hu_hi.le
    have h1_pow : (1 : ℝ) ≤ M_o ^ θ_1 := Real.one_le_rpow hMo_ge1 hθ1_nn
    have hCrt_le : C_rt ≤ C_base := le_max_right _ _
    calc
      ‖u - 1‖ * ‖ψ_o.L u‖ ≤ (2 + ‖u - 1‖) * C_rt :=
        mul_le_mul (by linarith) hL (norm_nonneg _) (by positivity)
      _ ≤ C_base * (2 + ‖u - 1‖) * 1 := by
        have : (2 + ‖u - 1‖) * C_rt = C_rt * (2 + ‖u - 1‖) * 1 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCrt_le (by positivity)) zero_le_one
      _ ≤ C_base * (2 + ‖u - 1‖) * M_o ^ θ_1 :=
        mul_le_mul_of_nonneg_left h1_pow (by positivity)

/-- Global pole-removed regularized Campana zeta function
`F_reg(s) = c_vol * ∑'_χ archTransformFormula s χ * globalRegEuler s χ * ∏_o regOrbitL o χ (m s)`. -/
def campanaRegZeta [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (s : ℂ) : ℂ :=
  ((Nat.card (torusToToricHom ω S hS hS_fin).ker : ℂ) /
      ((toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin) : ℂ)) *
    ∑' χ : ToricChar ω S hS hS_fin,
      archTransformFormula s χ *
        globalRegEuler ω m S hS hS_fin s χ *
        ∏ o : WeightOrbit Gal(E/K) m,
          regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s)

private lemma rpow_finset_card_mul {α : Type*} (T : Finset α) {x a : ℝ} (hx : 0 < x) :
    (∏ _i ∈ T, x ^ a) = x ^ ((T.card : ℝ) * a) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i₀ T₀ hi₀ ih =>
    rw [Finset.prod_insert hi₀, ih, Finset.card_insert_of_notMem hi₀,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.rpow_add hx, mul_comm]

/-- Holomorphicity on `{s : ℂ | σ_dom < s.re}`, Poisson–Euler identity on `s.re ≥ 3 |Gal(E/K)| + 1`,
and `(1 + |Im(s)|)^{1/4}` vertical-strip bound on `campanaRegZeta s / (m s - 1)^b`. -/
theorem holomorphic_and_poisson_and_bound_campanaRegZeta [DecidableEq Gal(E/K)]
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    let b : ℕ := orbitExponent Gal(E/K) m
    let σ_1 : ℝ := 3 * (Fintype.card Gal(E/K) : ℝ) + 1
    ∃ (η σ_dom C_Z : ℝ),
      0 < η ∧ η < 1 / 2 ∧
      0 < σ_dom ∧ σ_dom < (1 - η) / (m : ℝ) ∧
      (1 - η) / (m : ℝ) < 1 / (m : ℝ) ∧ 1 / (m : ℝ) < σ_1 ∧
      0 < C_Z ∧
      DifferentiableOn ℂ (campanaRegZeta ω m S hS hS_fin) {s : ℂ | σ_dom < s.re} ∧
      (∀ {s : ℂ}, σ_1 ≤ s.re →
        Summable (fun P : TorusPoint K E =>
          if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0) ∧
        campanaRegZeta ω m S hS hS_fin s =
          ((m : ℂ) * s - 1) ^ b *
            ∑' P : TorusPoint K E,
              if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0) ∧
      (∀ {s : ℂ}, (1 - η) / (m : ℝ) ≤ s.re → s.re ≤ σ_1 → η ≤ ‖(m : ℂ) * s - 1‖ →
        ‖campanaRegZeta ω m S hS hS_fin s / ((m : ℂ) * s - 1) ^ b‖ ≤
          C_Z * (1 + |s.im|) ^ (1 / 4 : ℝ)) := by
  intro b σ_1
  have hcardG : Fintype.card Gal(E/K) = Module.finrank K E :=
    Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K E)
  have hdG : 2 ≤ Fintype.card Gal(E/K) := hcardG.symm ▸ hd
  have hb_pos : 0 < b := orbitExponent_pos hdG m
  have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdQ_pos : 0 < Module.finrank ℚ E := Module.finrank_pos
  have hdQ_rpos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr hdQ_pos
  let η : ℝ := min (1 / (6 * ((m : ℝ) + 1)))
    (1 / (32 * (b : ℝ) * ((Module.finrank ℚ E : ℝ) + 1) ^ 2))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_m : η ≤ 1 / (6 * ((m : ℝ) + 1)) := min_le_left _ _
  have hη_le_b : η ≤ 1 / (32 * (b : ℝ) * ((Module.finrank ℚ E : ℝ) + 1) ^ 2) := min_le_right _ _
  have hη_le4 : η ≤ 1 / 4 := by
    have h1 : 1 / (6 * ((m : ℝ) + 1)) ≤ 1 / 18 := by gcongr; linarith
    linarith
  have hη_lt_half : η < 1 / 2 := lt_of_le_of_lt hη_le4 (by norm_num)
  let σ_dom : ℝ := (1 - 3 * η / 2) / (m : ℝ)
  let σ_reg : ℝ := (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ)
  have h3η2_lt : 3 * η / 2 < 1 / (2 * ((m : ℝ) + 1)) := by
    have hmp1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : 3 * η / 2 ≤ 3 * (1 / (6 * ((m : ℝ) + 1))) / 2 := by gcongr
    have h2 : 3 * (1 / (6 * ((m : ℝ) + 1))) / 2 = 1 / (4 * ((m : ℝ) + 1)) := by
      field_simp [hmp1.ne']; ring
    have h3 : 1 / (4 * ((m : ℝ) + 1)) < 1 / (2 * ((m : ℝ) + 1)) := by
      gcongr; linarith
    linarith
  have hσ_reg_lt_dom : σ_reg < σ_dom := by
    dsimp only [σ_reg, σ_dom]
    exact div_lt_div_of_pos_right (by linarith) hm_pos
  have hσ_dom_pos : 0 < σ_dom := by
    have h1 : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / 6 := by gcongr; linarith
    dsimp only [σ_dom]
    exact div_pos (by linarith) hm_pos
  have hσ_dom_lt_0 : σ_dom < (1 - η) / (m : ℝ) := by
    dsimp only [σ_dom]
    exact div_lt_div_of_pos_right (by linarith) hm_pos
  have hσ_0_lt_invm : (1 - η) / (m : ℝ) < 1 / (m : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hm_pos
  have hinvm_lt_σ1 : 1 / (m : ℝ) < σ_1 := by
    have h1 : 1 / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos two_pos]; linarith
    have h2 : (2 : ℝ) ≤ (Fintype.card Gal(E/K) : ℝ) := by exact_mod_cast hdG
    dsimp only [σ_1]; linarith
  let θ_1 : ℝ := 2 * (Module.finrank ℚ E : ℝ) * η
  let θ : ℝ := (b : ℝ) * θ_1
  have hθ_pos : 0 < θ := by dsimp only [θ, θ_1]; positivity
  have hθ_le : ((Module.finrank ℚ E : ℝ) + 1) * θ ≤ 1 / 8 := by
    dsimp only [θ, θ_1]
    have h1 : (Module.finrank ℚ E : ℝ) ≤ (Module.finrank ℚ E : ℝ) + 1 := by linarith
    calc
      ((Module.finrank ℚ E : ℝ) + 1) * ((b : ℝ) * (2 * (Module.finrank ℚ E : ℝ) * η))
        ≤ ((Module.finrank ℚ E : ℝ) + 1) * ((b : ℝ) * (2 * ((Module.finrank ℚ E : ℝ) + 1) * η)) := by
          gcongr
      _ = (2 * (b : ℝ) * ((Module.finrank ℚ E : ℝ) + 1) ^ 2) * η := by ring
      _ ≤ (2 * (b : ℝ) * ((Module.finrank ℚ E : ℝ) + 1) ^ 2) *
            (1 / (32 * (b : ℝ) * ((Module.finrank ℚ E : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hη_le_b (by positivity)
      _ = 1 / 16 := by
          have hne : (b : ℝ) * ((Module.finrank ℚ E : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hne]; ring
      _ ≤ 1 / 8 := by norm_num
  obtain ⟨hreg_diff, hreg_bdd⟩ := differentiableOn_and_bounded_globalRegEuler ω hm S hS hS_fin
  obtain ⟨M_reg, hMreg_pos, hMreg⟩ := hreg_bdd hσ_reg_lt_dom
  choose C_orb hCorb_pos hCorb using fun o : WeightOrbit Gal(E/K) m =>
    exists_norm_regOrbitL_le ω (by omega : 1 ≤ m) S hS hS_fin hη_pos hη_le4 o
  -- Product bound over all orbits `o : WeightOrbit Gal(E/K) m`:
  have hprod_regOrbitL_le :
      ∀ (χ : ToricChar ω S hS hS_fin) {s : ℂ}, σ_dom ≤ s.re →
        ‖∏ o : WeightOrbit Gal(E/K) m, regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s)‖ ≤
          (∏ o : WeightOrbit Gal(E/K) m, C_orb o) *
            (2 + ‖(m : ℂ) * s - 1‖) ^ b *
            (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ := by
    intro χ s hs
    have hu_re : 1 - 2 * η ≤ ((m : ℂ) * s).re := by
      have h1 : ((m : ℂ) * s).re = (m : ℝ) * s.re := by
        simp [Complex.mul_re]
      have h2 : (m : ℝ) * σ_dom = 1 - 3 * η / 2 := by
        dsimp only [σ_dom]; exact mul_div_cancel₀ _ hm_pos.ne'
      have h3 : (m : ℝ) * σ_dom ≤ (m : ℝ) * s.re :=
        mul_le_mul_of_nonneg_left hs hm_pos.le
      linarith
    have hu_im : ((m : ℂ) * s).im = (m : ℝ) * s.im := by
      simp [Complex.mul_im]
    set M_s : ℝ := 2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm
    have hMs_pos : 0 < M_s := by
      dsimp only [M_s]; linarith [abs_nonneg ((m : ℝ) * s.im), (toSphericalGrossenchar χ).archNorm_nonneg]
    rw [Complex.norm_prod]
    calc
      (∏ o : WeightOrbit Gal(E/K) m, ‖regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s)‖) ≤
          ∏ o : WeightOrbit Gal(E/K) m,
            (C_orb o * (2 + ‖(m : ℂ) * s - 1‖) * M_s ^ θ_1) := by
        refine finset_prod_le_prod_real univ _ _ (fun _ _ => norm_nonneg _) fun o _ => ?_
        have h := hCorb o χ hu_re
        rwa [hu_im] at h
      _ = (∏ o : WeightOrbit Gal(E/K) m, C_orb o) *
            (2 + ‖(m : ℂ) * s - 1‖) ^ b * M_s ^ θ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, rpow_finset_card_mul univ hMs_pos, Finset.card_univ]
        rfl
  -- Volume prefactor:
  let kerT := (torusToToricHom ω S hS hS_fin).ker
  have hker_fin : (kerT : Set (TorusPoint K E)).Finite :=
    finite_ker_torusToToricHom ω S hS hS_fin
  have : Finite kerT := hker_fin.to_subtype
  have hker_pos : 0 < Nat.card kerT := Nat.card_pos
  let c_vol : ℝ :=
    (Nat.card kerT : ℝ) / (toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin)
  have hcvol_pos : 0 < c_vol :=
    div_pos (Nat.cast_pos.mpr hker_pos) (toricFundDomain_vol_pos ω S hS hS_fin)
  -- 1. Differentiability of `campanaRegZeta` on `{s : ℂ | σ_dom < s.re}`:
  have hdiff_F : DifferentiableOn ℂ (campanaRegZeta ω m S hS hS_fin) {s : ℂ | σ_dom < s.re} := by
    intro s₀ hs₀
    rw [Set.mem_ofPred_eq] at hs₀
    let σ_lo : ℝ := (σ_dom + s₀.re) / 2
    have hσ_dom_lt_lo : σ_dom < σ_lo := by dsimp only [σ_lo]; linarith
    have hσ_lo_lt_s0 : σ_lo < s₀.re := by dsimp only [σ_lo]; linarith
    have hσ_lo_pos : 0 < σ_lo := hσ_dom_pos.trans hσ_dom_lt_lo
    let σ_hi : ℝ := s₀.re + 1
    let T_box : ℝ := |s₀.im| + 1
    have hT_pos : 0 < T_box := by dsimp only [T_box]; linarith [abs_nonneg s₀.im]
    let U_box : Set ℂ := {z : ℂ | σ_lo < z.re ∧ z.re < σ_hi ∧ |z.im| < T_box}
    have hU_open : IsOpen U_box :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hs₀_in : s₀ ∈ U_box :=
      ⟨hσ_lo_lt_s0, by dsimp only [σ_hi]; linarith, by dsimp only [T_box]; linarith⟩
    obtain ⟨_, _, hsum_ref⟩ :=
      summable_weighted_archTransformFormula ω S hS hS_fin m hθ_pos hθ_le hσ_lo_pos le_rfl
    have hsum_lo : Summable (fun χ : ToricChar ω S hS hS_fin =>
        ‖archTransformFormula (σ_lo : ℂ) χ‖ *
          (2 + |(m : ℝ) * (σ_lo : ℂ).im| + (toSphericalGrossenchar χ).archNorm) ^ θ) :=
      (hsum_ref (s := (σ_lo : ℂ)) (by simp) (by simp)).1
    let K_arch_box : ℝ :=
      (((σ_hi + T_box) / σ_lo) ^ Fintype.card (InfinitePlace K) *
        (2 * (1 + T_box / σ_lo)) ^ (∑ v : InfinitePlace K, Fintype.card (InfFiber K E v)))
    let K_u_box : ℝ := 3 + (m : ℝ) * (σ_hi + T_box)
    let K_tot : ℝ := K_arch_box * M_reg * (∏ o : WeightOrbit Gal(E/K) m, C_orb o) *
      (K_u_box ^ b) * ((1 + (m : ℝ) * T_box) ^ θ)
    let u_dom (χ : ToricChar ω S hS hS_fin) : ℝ :=
      K_tot * (‖archTransformFormula (σ_lo : ℂ) χ‖ *
        (2 + |(m : ℝ) * (σ_lo : ℂ).im| + (toSphericalGrossenchar χ).archNorm) ^ θ)
    have hu_sum : Summable u_dom := hsum_lo.mul_left K_tot
    let term_χ (χ : ToricChar ω S hS hS_fin) (z : ℂ) : ℂ :=
      archTransformFormula z χ *
        globalRegEuler ω m S hS hS_fin z χ *
        ∏ o : WeightOrbit Gal(E/K) m,
          regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * z)
    have hterm_diff : ∀ χ, DifferentiableOn ℂ (term_χ χ) U_box := by
      intro χ z hz
      have hz_pos : 0 < z.re := hσ_lo_pos.trans hz.1
      have hz_reg : σ_reg < z.re := hσ_reg_lt_dom.trans (hσ_dom_lt_lo.trans hz.1)
      have hd1 : DifferentiableAt ℂ (fun w => archTransformFormula w χ) z :=
        (differentiableOn_archTransformFormula χ).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_pos)
      have hd2 : DifferentiableAt ℂ (fun w => globalRegEuler ω m S hS hS_fin w χ) z :=
        (hreg_diff χ).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_reg)
      have hd3 : DifferentiableAt ℂ
          (fun w => ∏ o : WeightOrbit Gal(E/K) m, regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * w)) z :=
        differentiableAt_finset_prod_complex univ _ z fun o _ =>
          ((differentiable_regOrbitL ω m S hS hS_fin o χ).differentiableAt).comp z
            ((differentiableAt_const _).mul differentiableAt_id)
      exact ((hd1.mul hd2).mul hd3).differentiableWithinAt
    have hterm_le : ∀ χ, ∀ z ∈ U_box, ‖term_χ χ z‖ ≤ u_dom χ := by
      intro χ z ⟨hz1, hz2, hz3⟩
      dsimp only [term_χ, u_dom]
      rw [norm_mul, norm_mul]
      have ha1 := norm_archTransformFormula_le_of_box ω S hS hS_fin hσ_lo_pos hT_pos.le
        hz1.le hz2.le hz3.le χ
      have ha2 : ‖globalRegEuler ω m S hS hS_fin z χ‖ ≤ M_reg :=
        (hMreg (hσ_dom_lt_lo.le.trans hz1.le) χ).2
      have ha3 := hprod_regOrbitL_le χ (hσ_dom_lt_lo.le.trans hz1.le)
      have hu_norm_le : 2 + ‖(m : ℂ) * z - 1‖ ≤ K_u_box := by
        have h1 : ‖(m : ℂ) * z - 1‖ ≤ ‖(m : ℂ) * z‖ + 1 := by
          simpa using norm_sub_le ((m : ℂ) * z) (1 : ℂ)
        have h2 : ‖(m : ℂ) * z‖ ≤ (m : ℝ) * (σ_hi + T_box) := by
          rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
          have h3 := Complex.norm_le_abs_re_add_abs_im z
          rw [abs_of_pos (hσ_lo_pos.trans hz1)] at h3
          linarith
        dsimp only [K_u_box]
        linarith
      have hM_ratio :
          (2 + |(m : ℝ) * z.im| + (toSphericalGrossenchar χ).archNorm) ^ θ ≤
            ((1 + (m : ℝ) * T_box) ^ θ) *
              (2 + |(m : ℝ) * (σ_lo : ℂ).im| + (toSphericalGrossenchar χ).archNorm) ^ θ := by
        rw [← Real.mul_rpow (by positivity)
          (by linarith [abs_nonneg ((m : ℝ) * (σ_lo : ℂ).im),
            (toSphericalGrossenchar χ).archNorm_nonneg])]
        refine Real.rpow_le_rpow
          (by linarith [abs_nonneg ((m : ℝ) * z.im), (toSphericalGrossenchar χ).archNorm_nonneg])
          ?_ hθ_pos.le
        have him0 : (σ_lo : ℂ).im = 0 := Complex.ofReal_im σ_lo
        rw [him0, mul_zero, abs_zero, add_zero, abs_mul, abs_of_nonneg hm_pos.le]
        have hmT : (m : ℝ) * |z.im| ≤ 2 * ((m : ℝ) * T_box) := by
          have h1 : (m : ℝ) * |z.im| ≤ (m : ℝ) * T_box :=
            mul_le_mul_of_nonneg_left hz3.le hm_pos.le
          have h2 : 0 ≤ (m : ℝ) * T_box := by positivity
          linarith
        have harch_mT : 0 ≤ ((m : ℝ) * T_box) * (toSphericalGrossenchar χ).archNorm :=
          mul_nonneg (by positivity) (toSphericalGrossenchar χ).archNorm_nonneg
        linarith
      have hKarch_box_nn : 0 ≤ K_arch_box := by
        dsimp only [K_arch_box]
        have hσ_hi_pos : 0 < σ_hi := (hσ_lo_pos.trans hz1).trans hz2
        positivity
      have hKu_box_nn : 0 ≤ K_u_box := by
        have hσ_hi_pos : 0 < σ_hi := (hσ_lo_pos.trans hz1).trans hz2
        dsimp only [K_u_box]
        positivity
      have hprod_pos : 0 < ∏ o : WeightOrbit Gal(E/K) m, C_orb o :=
        Finset.prod_pos fun o _ => hCorb_pos o
      have ha3' : ‖∏ o : WeightOrbit Gal(E/K) m, regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * z)‖ ≤
          (∏ o : WeightOrbit Gal(E/K) m, C_orb o) * (K_u_box ^ b) *
            (((1 + (m : ℝ) * T_box) ^ θ) *
              (2 + |(m : ℝ) * (σ_lo : ℂ).im| + (toSphericalGrossenchar χ).archNorm) ^ θ) := by
        refine ha3.trans ?_
        have hpow_b : (2 + ‖(m : ℂ) * z - 1‖) ^ b ≤ K_u_box ^ b :=
          pow_le_pow_left₀ (by positivity) hu_norm_le b
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hpow_b hprod_pos.le)
          hM_ratio
          (Real.rpow_nonneg (by linarith [abs_nonneg ((m : ℝ) * z.im),
            (toSphericalGrossenchar χ).archNorm_nonneg]) _)
          (mul_nonneg hprod_pos.le (pow_nonneg hKu_box_nn b))
      calc
        ‖archTransformFormula z χ‖ * ‖globalRegEuler ω m S hS hS_fin z χ‖ *
            ‖∏ o : WeightOrbit Gal(E/K) m, regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * z)‖ ≤
          (K_arch_box * ‖archTransformFormula (σ_lo : ℂ) χ‖) * M_reg *
            ((∏ o : WeightOrbit Gal(E/K) m, C_orb o) * (K_u_box ^ b) *
              (((1 + (m : ℝ) * T_box) ^ θ) *
                (2 + |(m : ℝ) * (σ_lo : ℂ).im| + (toSphericalGrossenchar χ).archNorm) ^ θ)) := by
          refine mul_le_mul
            (mul_le_mul ha1 ha2 (norm_nonneg _)
              (mul_nonneg hKarch_box_nn (norm_nonneg _)))
            ha3' (norm_nonneg _)
            (mul_nonneg (mul_nonneg hKarch_box_nn (norm_nonneg _)) hMreg_pos.le)
        _ = u_dom χ := by dsimp only [u_dom, K_tot]; ring
    have htsum_diff : DifferentiableOn ℂ (fun z => ∑' χ, term_χ χ z) U_box :=
      Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff hU_open hterm_le
    have hconst_diff : DifferentiableOn ℂ (campanaRegZeta ω m S hS hS_fin) U_box :=
      htsum_diff.const_mul _
    exact (hconst_diff.differentiableAt (hU_open.mem_nhds hs₀_in)).differentiableWithinAt
  -- 2. Factoring `((m : ℂ) * s - 1) ^ b` out of `campanaRegZeta s` whenever `(m : ℂ) * s ≠ 1`:
  obtain ⟨C_arch_strip, hCarch_pos, harch_strip⟩ :=
    summable_weighted_archTransformFormula ω S hS hS_fin m hθ_pos hθ_le
      (hσ_dom_pos.trans hσ_dom_lt_0)
      ((hσ_0_lt_invm.trans hinvm_lt_σ1).le)
  let C_L_prod : ℝ := (∏ o : WeightOrbit Gal(E/K) m, C_orb o) * ((2 / η + 1) ^ b)
  have hCL_pos : 0 < C_L_prod :=
    mul_pos (Finset.prod_pos fun o _ => hCorb_pos o) (by positivity)
  have hL_prod_bound : ∀ {s : ℂ}, (1 - η) / (m : ℝ) ≤ s.re → η ≤ ‖(m : ℂ) * s - 1‖ →
      ∀ χ : ToricChar ω S hS hS_fin,
        ‖∏ o : WeightOrbit Gal(E/K) m,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)‖ ≤
          C_L_prod * (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ := by
    intro s hs_lo hdist χ
    have hdom_le : σ_dom ≤ s.re := hσ_dom_lt_0.le.trans hs_lo
    have hsub_pos : 0 < ‖(m : ℂ) * s - 1‖ := lt_of_lt_of_le hη_pos hdist
    have hne1 : (m : ℂ) * s ≠ 1 :=
      sub_ne_zero.mp (norm_ne_zero_iff.mp hsub_pos.ne')
    have hreg_eq : (∏ o : WeightOrbit Gal(E/K) m,
        regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s)) =
        ((m : ℂ) * s - 1) ^ b *
          ∏ o : WeightOrbit Gal(E/K) m,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s) := by
      simp_rw [regOrbitL_eq_of_ne_one ω m S hS hS_fin _ χ hne1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rfl
    have hreg_b := hprod_regOrbitL_le χ hdom_le
    rw [hreg_eq, norm_mul, norm_pow] at hreg_b
    have h2_le : 2 + ‖(m : ℂ) * s - 1‖ ≤ (2 / η + 1) * ‖(m : ℂ) * s - 1‖ := by
      have h1 : 2 ≤ (2 / η) * ‖(m : ℂ) * s - 1‖ := by
        calc
          (2 : ℝ) = (2 / η) * η := (div_mul_cancel₀ 2 hη_pos.ne').symm
          _ ≤ (2 / η) * ‖(m : ℂ) * s - 1‖ :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
      linarith
    have hpow_le : (2 + ‖(m : ℂ) * s - 1‖) ^ b ≤ ((2 / η + 1) ^ b) * ‖(m : ℂ) * s - 1‖ ^ b := by
      calc
        (2 + ‖(m : ℂ) * s - 1‖) ^ b ≤ ((2 / η + 1) * ‖(m : ℂ) * s - 1‖) ^ b :=
          pow_le_pow_left₀ (by positivity) h2_le b
        _ = ((2 / η + 1) ^ b) * ‖(m : ℂ) * s - 1‖ ^ b := mul_pow _ _ b
    have hrhs : (∏ o : WeightOrbit Gal(E/K) m, C_orb o) * (2 + ‖(m : ℂ) * s - 1‖) ^ b *
        (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ ≤
        ‖(m : ℂ) * s - 1‖ ^ b *
          (C_L_prod * (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ) := by
      have hM_nn : 0 ≤ (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ :=
        Real.rpow_nonneg (by linarith [abs_nonneg ((m : ℝ) * s.im),
          (toSphericalGrossenchar χ).archNorm_nonneg]) θ
      have hprod_C_nn : 0 ≤ ∏ o : WeightOrbit Gal(E/K) m, C_orb o :=
        Finset.prod_nonneg fun o _ => (hCorb_pos o).le
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le hprod_C_nn)
        hM_nn
      refine h1.trans_eq ?_
      dsimp only [C_L_prod]
      ring
    exact le_of_mul_le_mul_left (hreg_b.trans hrhs) (pow_pos hsub_pos b)
  -- 3. Poisson–Euler identity on `s.re ≥ σ_1`:
  have hpoisson : ∀ {s : ℂ}, σ_1 ≤ s.re →
      Summable (fun P : TorusPoint K E =>
        if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0) ∧
      campanaRegZeta ω m S hS hS_fin s =
        ((m : ℂ) * s - 1) ^ b *
          ∑' P : TorusPoint K E,
            if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0 := by
    intro s hs1
    have hs_gt : 1 / (m : ℝ) < s.re := hinvm_lt_σ1.trans_le hs1
    have hs_3G : 3 * (Fintype.card Gal(E/K) : ℝ) ≤ s.re := by
      dsimp only [σ_1] at hs1; linarith
    have hint0 : Integrable
        (fun p : ToricGroup ω S hS =>
          (toricGroupCampanaIndicator ω m S hS p : ℂ) * (toricGroupHeight ω S hS p : ℂ) ^ (-s))
        (toricHaar ω S hS) := by
      have h0 := (toricHaar_campana_fourier ω hm S hS hS_fin hs_gt
        (0 : ToricChar ω S hS hS_fin)).1
      refine h0.congr (.of_forall fun p => ?_)
      dsimp only
      rw [toricAddChar_zero, mul_one]
    -- Absolute summability over `χ` at `s.re ≥ σ_1`:
    obtain ⟨_, _, hsum_at_s⟩ :=
      summable_weighted_archTransformFormula ω S hS hS_fin m hθ_pos hθ_le
        ((div_pos one_pos hm_pos).trans hs_gt) le_rfl
    have harch_at_s := (hsum_at_s (s := s) le_rfl le_rfl).1
    have hdist_s1 : η ≤ ‖(m : ℂ) * s - 1‖ := by
      have hre_ge : 1 ≤ ((m : ℂ) * s - 1).re := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          zero_mul, sub_zero, Complex.one_re]
        have : (2 : ℝ) ≤ (m : ℝ) * s.re := by
          have : (1 : ℝ) ≤ s.re := by
            have : (2 : ℝ) ≤ (Fintype.card Gal(E/K) : ℝ) := by exact_mod_cast hdG
            dsimp only [σ_1] at hs1; linarith
          nlinarith
        linarith
      calc
        η ≤ 1 / 4 := hη_le4
        _ ≤ 1 := by norm_num
        _ ≤ |((m : ℂ) * s - 1).re| := by rw [abs_of_pos (by linarith)]; exact hre_ge
        _ ≤ ‖(m : ℂ) * s - 1‖ := Complex.abs_re_le_norm _
    have hsum_L_series : Summable (fun χ : ToricChar ω S hS hS_fin =>
        archTransformFormula s χ *
          globalRegEuler ω m S hS hS_fin s χ *
          ∏ o : WeightOrbit Gal(E/K) m,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)) := by
      refine Summable.of_norm_bounded (harch_at_s.mul_left (M_reg * C_L_prod)) fun χ => ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖globalRegEuler ω m S hS hS_fin s χ‖ ≤ M_reg :=
        (hMreg ((hσ_dom_lt_0.trans (hσ_0_lt_invm.trans hs_gt)).le) χ).2
      have h2 := hL_prod_bound ((hσ_0_lt_invm.trans hs_gt).le) hdist_s1 χ
      calc
        ‖archTransformFormula s χ‖ * ‖globalRegEuler ω m S hS hS_fin s χ‖ *
            ‖∏ o : WeightOrbit Gal(E/K) m,
              (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)‖ ≤
          ‖archTransformFormula s χ‖ * M_reg *
            (C_L_prod * (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) hMreg_pos.le)
        _ = (M_reg * C_L_prod) * (‖archTransformFormula s χ‖ *
              (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ) := by ring
    have hsum_spec : Summable (fun χ : ToricChar ω S hS hS_fin =>
        ∫ p : ToricGroup ω S hS,
          (toricGroupCampanaIndicator ω m S hS p : ℂ) *
            (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar (-χ) p ∂(toricHaar ω S hS)) := by
      have hcomp := hsum_L_series.comp_injective (Equiv.neg (ToricChar ω S hS hS_fin)).injective
      refine hcomp.congr fun χ => ?_
      exact ((toricHaar_campana_fourier ω hm S hS hS_fin hs_gt (-χ)).2).symm
    obtain ⟨hsum_P, hpoiss_eq⟩ :=
      toric_poisson_zeta ω m S hS hS_fin hs_3G hint0 hsum_spec
    refine ⟨hsum_P, ?_⟩
    have hreindex :
        (∑' χ : ToricChar ω S hS hS_fin,
          ∫ p : ToricGroup ω S hS,
            (toricGroupCampanaIndicator ω m S hS p : ℂ) *
              (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar (-χ) p ∂(toricHaar ω S hS)) =
        ∑' χ : ToricChar ω S hS hS_fin,
          archTransformFormula s χ *
            globalRegEuler ω m S hS hS_fin s χ *
            ∏ o : WeightOrbit Gal(E/K) m,
              (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s) := by
      have hcongr :
          (∑' χ : ToricChar ω S hS hS_fin,
            ∫ p : ToricGroup ω S hS,
              (toricGroupCampanaIndicator ω m S hS p : ℂ) *
                (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar (-χ) p ∂(toricHaar ω S hS)) =
          ∑' χ : ToricChar ω S hS hS_fin,
            archTransformFormula s (-χ) *
              globalRegEuler ω m S hS hS_fin s (-χ) *
              ∏ o : WeightOrbit Gal(E/K) m,
                (pullbackOrbitChar o (toSphericalGrossenchar (-χ))).L ((m : ℂ) * s) :=
        tsum_congr fun χ => (toricHaar_campana_fourier ω hm S hS hS_fin hs_gt (-χ)).2
      rw [hcongr]
      exact (Equiv.neg (ToricChar ω S hS hS_fin)).tsum_eq
        (fun χ => archTransformFormula s χ *
          globalRegEuler ω m S hS hS_fin s χ *
          ∏ o : WeightOrbit Gal(E/K) m,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s))
    have hne1 : (m : ℂ) * s ≠ 1 :=
      sub_ne_zero.mp (norm_ne_zero_iff.mp (lt_of_lt_of_le hη_pos hdist_s1).ne')
    have hcard_b : Fintype.card (WeightOrbit Gal(E/K) m) = b := rfl
    have htsum_fac :
        (∑' χ : ToricChar ω S hS hS_fin,
          archTransformFormula s χ *
            globalRegEuler ω m S hS hS_fin s χ *
            ∏ o : WeightOrbit Gal(E/K) m,
              regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s)) =
        ((m : ℂ) * s - 1) ^ b *
          ∑' χ : ToricChar ω S hS hS_fin,
            archTransformFormula s χ *
              globalRegEuler ω m S hS hS_fin s χ *
              ∏ o : WeightOrbit Gal(E/K) m,
                (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun χ => ?_
      simp_rw [regOrbitL_eq_of_ne_one ω m S hS hS_fin _ χ hne1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_b]
      ring
    unfold campanaRegZeta
    rw [hpoiss_eq, hreindex, htsum_fac]
    ring
  -- 4. Shifted-strip `(1 + |s.im|)^{1/4}` bound:
  let C_Z : ℝ := c_vol * M_reg * C_L_prod * C_arch_strip
  have hCZ_pos : 0 < C_Z := by positivity
  refine ⟨η, σ_dom, C_Z, hη_pos, hη_lt_half, hσ_dom_pos, hσ_dom_lt_0, hσ_0_lt_invm,
    hinvm_lt_σ1, hCZ_pos, hdiff_F, hpoisson, fun {s} hs_lo hs_hi hdist => ?_⟩
  have hne1 : (m : ℂ) * s ≠ 1 :=
    sub_ne_zero.mp (norm_ne_zero_iff.mp (lt_of_lt_of_le hη_pos hdist).ne')
  have hpow_ne : ((m : ℂ) * s - 1) ^ b ≠ 0 := pow_ne_zero b (sub_ne_zero.mpr hne1)
  have hcard_b : Fintype.card (WeightOrbit Gal(E/K) m) = b := rfl
  have hfac_F : campanaRegZeta ω m S hS hS_fin s =
      ((m : ℂ) * s - 1) ^ b *
        (((Nat.card kerT : ℂ) /
          ((toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin) : ℂ)) *
          ∑' χ : ToricChar ω S hS hS_fin,
            archTransformFormula s χ *
              globalRegEuler ω m S hS hS_fin s χ *
              ∏ o : WeightOrbit Gal(E/K) m,
                (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)) := by
    have htsum_fac :
        (∑' χ : ToricChar ω S hS hS_fin,
          archTransformFormula s χ *
            globalRegEuler ω m S hS hS_fin s χ *
            ∏ o : WeightOrbit Gal(E/K) m,
              regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s)) =
        ((m : ℂ) * s - 1) ^ b *
          ∑' χ : ToricChar ω S hS hS_fin,
            archTransformFormula s χ *
              globalRegEuler ω m S hS hS_fin s χ *
              ∏ o : WeightOrbit Gal(E/K) m,
                (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun χ => ?_
      simp_rw [regOrbitL_eq_of_ne_one ω m S hS hS_fin _ χ hne1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_b]
      ring
    unfold campanaRegZeta
    rw [htsum_fac]
    ring
  rw [hfac_F, mul_div_cancel_left₀ _ hpow_ne, norm_mul]
  have hcvol_norm :
      ‖((Nat.card kerT : ℂ) /
        ((toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin) : ℂ))‖ = c_vol := by
    have h1 : ((Nat.card kerT : ℂ) /
        ((toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin) : ℂ)) = (c_vol : ℂ) := by
      dsimp only [c_vol]; push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hcvol_pos.le]
  rw [hcvol_norm]
  obtain ⟨harch_sum_s, harch_le_s⟩ := harch_strip hs_lo hs_hi
  have hterm_norm : ∀ χ : ToricChar ω S hS hS_fin,
      ‖archTransformFormula s χ *
        globalRegEuler ω m S hS hS_fin s χ *
        ∏ o : WeightOrbit Gal(E/K) m,
          (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)‖ ≤
        (M_reg * C_L_prod) * (‖archTransformFormula s χ‖ *
          (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ) := by
    intro χ
    rw [norm_mul, norm_mul]
    have h1 : ‖globalRegEuler ω m S hS hS_fin s χ‖ ≤ M_reg :=
      (hMreg (hσ_dom_lt_0.le.trans hs_lo) χ).2
    have h2 := hL_prod_bound hs_lo hdist χ
    calc
      ‖archTransformFormula s χ‖ * ‖globalRegEuler ω m S hS hS_fin s χ‖ *
          ‖∏ o : WeightOrbit Gal(E/K) m,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)‖ ≤
        ‖archTransformFormula s χ‖ * M_reg *
          (C_L_prod * (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) hMreg_pos.le)
      _ = (M_reg * C_L_prod) * (‖archTransformFormula s χ‖ *
            (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ) := by ring
  have hsum_dom : Summable (fun χ =>
      (M_reg * C_L_prod) * (‖archTransformFormula s χ‖ *
        (2 + |(m : ℝ) * s.im| + (toSphericalGrossenchar χ).archNorm) ^ θ)) :=
    harch_sum_s.mul_left (M_reg * C_L_prod)
  have hsum_norm : Summable (fun χ =>
      ‖archTransformFormula s χ *
        globalRegEuler ω m S hS hS_fin s χ *
        ∏ o : WeightOrbit Gal(E/K) m,
          (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm hsum_dom
  have htsum_bound :
      ‖∑' χ : ToricChar ω S hS hS_fin,
        archTransformFormula s χ *
          globalRegEuler ω m S hS hS_fin s χ *
          ∏ o : WeightOrbit Gal(E/K) m,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)‖ ≤
      (M_reg * C_L_prod) * (C_arch_strip * (1 + |s.im|) ^ (1 / 4 : ℝ)) := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    refine (hsum_norm.tsum_le_tsum hterm_norm hsum_dom).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left harch_le_s (by positivity)
  calc
    c_vol * ‖∑' χ : ToricChar ω S hS hS_fin,
        archTransformFormula s χ *
          globalRegEuler ω m S hS hS_fin s χ *
          ∏ o : WeightOrbit Gal(E/K) m,
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * s)‖ ≤
      c_vol * ((M_reg * C_L_prod) * (C_arch_strip * (1 + |s.im|) ^ (1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left htsum_bound hcvol_pos.le
    _ = C_Z * (1 + |s.im|) ^ (1 / 4 : ℝ) := by dsimp only [C_Z]; ring

/-! ### Finite maximal-pole character subgroup `U_max` and strict positivity at `s = 1 / m` -/

/-- Subgroup `U_max ≤ ToricChar ω S hS hS_fin` of characters whose pullback along every orbit
transfer `ideleTransfer o` is trivial. -/
def maxPoleSubgroup (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    AddSubgroup (ToricChar ω S hS hS_fin) where
  carrier := {χ | ∀ o : WeightOrbit Gal(E/K) m,
    pullbackOrbitChar o (toSphericalGrossenchar χ) = 1}
  zero_mem' o := by
    ext α
    change toricAddChar (0 : ToricChar ω S hS hS_fin)
      (ideleToToric ω S hS hS_fin (ideleTransfer o α)) = 1
    exact toricAddChar_zero _
  add_mem' {χ₁ χ₂} h₁ h₂ o := by
    ext α
    change toricAddChar (χ₁ + χ₂) (ideleToToric ω S hS hS_fin (ideleTransfer o α)) = 1
    rw [toricAddChar_add]
    have e₁ : toricAddChar χ₁ (ideleToToric ω S hS hS_fin (ideleTransfer o α)) = 1 :=
      DFunLike.congr_fun (h₁ o) α
    have e₂ : toricAddChar χ₂ (ideleToToric ω S hS hS_fin (ideleTransfer o α)) = 1 :=
      DFunLike.congr_fun (h₂ o) α
    rw [e₁, e₂, mul_one]
  neg_mem' {χ} hχ o := by
    ext α
    change toricAddChar (-χ) (ideleToToric ω S hS hS_fin (ideleTransfer o α)) = 1
    have hmul := toricAddChar_add (-χ) χ (ideleToToric ω S hS hS_fin (ideleTransfer o α))
    have e₁ : toricAddChar χ (ideleToToric ω S hS hS_fin (ideleTransfer o α)) = 1 :=
      DFunLike.congr_fun (hχ o) α
    rw [neg_add_cancel, toricAddChar_zero, e₁, mul_one] at hmul
    exact hmul.symm

lemma lin_eq_zero_of_mem_maxPoleSubgroup
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {χ : ToricChar ω S hS hS_fin} (hχ : χ ∈ maxPoleSubgroup ω m S hS hS_fin) :
    χ.lin = 0 := by
  have hcardG : Fintype.card Gal(E/K) = Module.finrank K E :=
    Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K E)
  have hdG : 2 ≤ Fintype.card Gal(E/K) := hcardG.symm ▸ hd
  obtain ⟨o₀, ho₀⟩ := exists_orbit_ideleTransfer_eq_pow (K := K) (E := E) hdG (by omega : 1 ≤ m)
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm).ne'
  refine LinearMap.ext fun x => ?_
  change χ.lin x = 0
  by_contra hx
  let c : ℝ := (2 * (m : ℝ) * χ.lin x)⁻¹
  let y : ArchToricSpace K E := c • x
  obtain ⟨α, hα⟩ := ho₀ (archSingleLift y)
  have h1 : toricAddChar χ (ideleToToric ω S hS hS_fin ((archSingleLift y) ^ m)) = 1 := by
    rw [← hα]
    exact DFunLike.congr_fun (hχ o₀) α
  have hidele_pow : ∀ n : ℕ,
      ideleToToric ω S hS hS_fin ((archSingleLift y) ^ n) = ((n : ℝ) • y, 0) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, ideleToToric_one, Nat.cast_zero, zero_smul]
      rfl
    | succ k ih =>
      rw [pow_succ, ideleToToric_mul, ih]
      have hy1 : ideleToToric ω S hS hS_fin (archSingleLift y) = (y, 0) :=
        Prod.ext (archToricLog_archSingleLift y) (discToricProj_archSingleLift ω S hS hS_fin y)
      rw [hy1]
      apply Prod.ext
      · change (k : ℝ) • y + y = ((k + 1 : ℕ) : ℝ) • y
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      · change (0 : DiscToricSpace ω S hS) + 0 = 0
        exact add_zero 0
  rw [hidele_pow m] at h1
  have hcir := (toricAddChar_eq_one_iff χ ((m : ℝ) • y, 0)).mp h1
  change ((χ.lin ((m : ℝ) • y) : ℝ) : AddCircle (1 : ℝ)) + χ.discHom 0 = 0 at hcir
  rw [map_zero, add_zero, AddCircle.coe_eq_zero_iff] at hcir
  obtain ⟨n, hn⟩ := hcir
  rw [zsmul_eq_mul, mul_one] at hn
  have hval : χ.lin ((m : ℝ) • y) = 1 / 2 := by
    dsimp only [y, c]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp [hm_ne, hx]
  rw [hval] at hn
  have h2n : (2 * n : ℤ) = 1 := by
    have hmul : (2 : ℝ) * (n : ℝ) = 1 := by linarith
    exact_mod_cast hmul
  omega

lemma finite_maxPoleSubgroup
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ((maxPoleSubgroup ω m S hS hS_fin : Set (ToricChar ω S hS hS_fin))).Finite := by
  refine (finite_ker_toricCharCoord ω S hS hS_fin).subset fun χ hχ => ?_
  have hlin0 := lin_eq_zero_of_mem_maxPoleSubgroup hd ω hm S hS hS_fin hχ
  change toricCharCoord ω S hS hS_fin χ = 0
  funext k
  apply Int.cast_injective (α := ℝ)
  rw [Pi.zero_apply, Int.cast_zero, toricCharCoord_cast, hlin0, LinearMap.zero_apply]

/-- At every good place `v ∉ badEulerPlaces ω S hS_fin`, every weight-`m` local valuation tuple
is annihilated by every character `χ ∈ maxPoleSubgroup`. -/
lemma goodPlace_toricAddChar_eq_one_of_maxPole [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {v : FinPlace K} (hv : v ∉ badEulerPlaces ω S hS_fin)
    (vTilde : FinPlace.Above (algebraMap K E) v)
    (a : {a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0} //
      vTilde.1.relF (algebraMap K E) *
        ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w = m})
    {χ : ToricChar ω S hS hS_fin} (hχ : χ ∈ maxPoleSubgroup ω m S hS hS_fin) :
    toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS)
      v (goodLocalQuotEquiv ω S hS hS_fin hv a.1)) = 1 := by
  let A_type := {a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0} //
    vTilde.1.relF (algebraMap K E) *
      ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w = m}
  let z (b : A_type) : ℂ :=
    toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS)
      v (goodLocalQuotEquiv ω S hS hS_fin hv b.1))
  have hz_norm : ∀ b : A_type, ‖z b‖ = 1 := fun b => norm_toricAddChar χ _
  have hz_re_le : ∀ b : A_type, (z b).re ≤ 1 := fun b =>
    (Complex.re_le_norm (z b)).trans_eq (hz_norm b)
  have hsum_eq_card : (∑ b : A_type, z b) = (Fintype.card A_type : ℂ) := by
    have hm1 := goodPlace_weight_m_sum_eq_mackey ω m S hS hS_fin hv vTilde χ
    have hm0 := goodPlace_weight_m_sum_eq_mackey ω m S hS hS_fin hv vTilde
      (0 : ToricChar ω S hS hS_fin)
    have h0_mem : (0 : ToricChar ω S hS hS_fin) ∈ maxPoleSubgroup ω m S hS hS_fin :=
      (maxPoleSubgroup ω m S hS hS_fin).zero_mem
    have hrhs_eq :
        (∑ o : WeightOrbit Gal(E/K) m,
          ∑ u : {u : FinPlace.Above (algebraMap K (orbitField K E o)) v //
              u.1.relF (algebraMap K (orbitField K E o)) = 1},
            (pullbackOrbitChar o (toSphericalGrossenchar χ)).euler u.1.1) =
        ∑ o : WeightOrbit Gal(E/K) m,
          ∑ u : {u : FinPlace.Above (algebraMap K (orbitField K E o)) v //
              u.1.relF (algebraMap K (orbitField K E o)) = 1},
            (pullbackOrbitChar o (toSphericalGrossenchar (0 : ToricChar ω S hS hS_fin))).euler u.1.1 := by
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun u _ => ?_
      rw [hχ o, h0_mem o]
    have hlhs0 :
        (∑ b : A_type,
          toricAddChar (0 : ToricChar ω S hS hS_fin)
            (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS)
              v (goodLocalQuotEquiv ω S hS hS_fin hv b.1))) =
        (Fintype.card A_type : ℂ) := by
      simp_rw [toricAddChar_zero]
      simp
    exact hm1.trans (hrhs_eq.trans (hm0.symm.trans hlhs0))
  have hsum_re : (∑ b : A_type, (z b).re) = (Fintype.card A_type : ℝ) := by
    have h1 := congrArg Complex.re hsum_eq_card
    rw [Complex.re_sum, Complex.natCast_re] at h1
    exact h1
  have hre_eq1 : (z a).re = 1 := by
    by_contra hne
    have hlt : (z a).re < 1 := lt_of_le_of_ne (hz_re_le a) hne
    have hsum_lt : (∑ b : A_type, (z b).re) < ∑ _b : A_type, (1 : ℝ) :=
      Finset.sum_lt_sum (fun b _ => hz_re_le b) ⟨a, mem_univ a, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_lt
    linarith
  have him_eq0 : (z a).im = 0 := by
    have hnsq : Complex.normSq (z a) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz_norm a, one_pow]
    rw [Complex.normSq_apply, hre_eq1] at hnsq
    have him2 : (z a).im * (z a).im = 0 := by linarith
    exact mul_self_eq_zero.mp him2
  exact Complex.ext hre_eq1 him_eq0

private lemma one_add_mul_one_sub_pow_ge (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (k : ℝ) ^ 2 * x ^ 2 ≤ (1 + (k : ℝ) * x) * (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1mx_nn : 0 ≤ 1 - x := by linarith
    have h1mx_le1 : 1 - x ≤ 1 := by linarith
    have hpow_le1 : (1 - x) ^ n ≤ 1 := pow_le_one₀ h1mx_nn h1mx_le1
    have hid : (1 + ((n + 1 : ℕ) : ℝ) * x) * (1 - x) ^ (n + 1) =
        (1 + (n : ℝ) * x) * (1 - x) ^ n - ((n : ℝ) + 1) * x ^ 2 * (1 - x) ^ n := by
      push_cast; rw [pow_succ']; ring
    rw [hid]
    have hsub_le : ((n : ℝ) + 1) * x ^ 2 * (1 - x) ^ n ≤ ((n : ℝ) + 1) * x ^ 2 := by
      calc
        ((n : ℝ) + 1) * x ^ 2 * (1 - x) ^ n ≤ ((n : ℝ) + 1) * x ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
        _ = ((n : ℝ) + 1) * x ^ 2 := mul_one _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq_nn : 0 ≤ x ^ 2 := sq_nonneg x
    push_cast
    nlinarith

private lemma prod_one_sub_ge_one_sub_sum {α : Type*} (A : Finset α) (r : α → ℝ)
    (hr0 : ∀ a ∈ A, 0 ≤ r a) (hr1 : ∀ a ∈ A, r a ≤ 1) :
    1 - ∑ a ∈ A, r a ≤ ∏ a ∈ A, (1 - r a) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a₀ A₀ ha₀ ih =>
    rw [Finset.sum_insert ha₀, Finset.prod_insert ha₀]
    have h0_a : 0 ≤ r a₀ := hr0 a₀ (Finset.mem_insert_self a₀ A₀)
    have h1_a : r a₀ ≤ 1 := hr1 a₀ (Finset.mem_insert_self a₀ A₀)
    have hih := ih (fun a ha => hr0 a (Finset.mem_insert_of_mem ha))
      (fun a ha => hr1 a (Finset.mem_insert_of_mem ha))
    have hsum_nn : 0 ≤ ∑ a ∈ A₀, r a :=
      Finset.sum_nonneg fun a ha => hr0 a (Finset.mem_insert_of_mem ha)
    have hmul : (1 - r a₀) * (1 - ∑ a ∈ A₀, r a) ≤ (1 - r a₀) * ∏ a ∈ A₀, (1 - r a) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma one_sub_pow_ge_one_sub_mul (M : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - (M : ℝ) * y ≤ (1 - y) ^ M := by
  have h := prod_one_sub_ge_one_sub_sum (Finset.range M) (fun _ => y)
    (fun _ _ => hy0) (fun _ _ => hy1)
  simpa using h

private def goodWeightCount (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS_fin : S.Finite) (v : FinPlace K) : ℕ :=
  if _hv : v ∉ badEulerPlaces ω S hS_fin then
    let w₀ : FinPlace.Above (algebraMap K E) v := Classical.arbitrary _
    Fintype.card {a : {a : FinPlace.Above (algebraMap K E) v → ℕ // ∃ w, a w = 0} //
      w₀.1.relF (algebraMap K E) * ∑ w : FinPlace.Above (algebraMap K E) v, a.1 w = m}
  else 0

private def maxPoleDiscTerm (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (σ : ℝ)
    (d : DiscToricSpace ω S hS) : ℝ :=
  if ∀ χ ∈ maxPoleSubgroup ω m S hS hS_fin, toricAddChar χ (0, d) = 1 then
    (∏ v ∈ d.support, localDiscCampanaFactor ω m S hS v (d v)) *
      (∏ v ∈ d.support, localDiscToricHeight ω S hS v (d v)) ^ (-σ)
  else 0

private lemma exists_finset_minorize_maxPoleDiscTerm [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (σ : ℝ)
    (A : Finset (FinPlace K)) (hgood : ∀ v ∈ A, v ∉ badEulerPlaces ω S hS_fin) :
    ∃ F_A : Finset (DiscToricSpace ω S hS),
      (∀ d ∈ F_A, d.support ⊆ A) ∧
      (∏ v ∈ A,
        (1 + (goodWeightCount ω m S hS_fin v : ℝ) *
          (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ))) ≤
        ∑ d ∈ F_A, maxPoleDiscTerm ω m S hS hS_fin σ d := by
  let U_sub := maxPoleSubgroup ω m S hS hS_fin
  revert hgood
  induction A using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨{0}, fun d hd => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hd]; simp
    · rw [Finset.prod_empty, Finset.sum_singleton]
      unfold maxPoleDiscTerm
      have hall0 : ∀ χ ∈ U_sub,
          toricAddChar χ ((0 : ArchToricSpace K E), (0 : DiscToricSpace ω S hS)) = 1 :=
        fun χ _ => AddChar.map_zero_eq_one (toricAddChar χ)
      rw [ite_eq_left hall0, DFinsupp.support_zero, Finset.prod_empty, Finset.prod_empty,
        Real.one_rpow, mul_one]
  | insert v₀ A₀ hv₀ ih =>
    intro hgood_ins
    have hv₀_good : v₀ ∉ badEulerPlaces ω S hS_fin :=
      hgood_ins v₀ (Finset.mem_insert_self v₀ A₀)
    obtain ⟨F₀_d, hF₀_supp, hF₀_le⟩ :=
      ih (fun v hv => hgood_ins v (Finset.mem_insert_of_mem hv))
    let w₀ : FinPlace.Above (algebraMap K E) v₀ := Classical.arbitrary _
    let A_v₀ := {a : {a : FinPlace.Above (algebraMap K E) v₀ → ℕ // ∃ w, a w = 0} //
      w₀.1.relF (algebraMap K E) *
        ∑ w : FinPlace.Above (algebraMap K E) v₀, a.1 w = m}
    let eqvQ := goodLocalQuotEquiv ω S hS hS_fin hv₀_good
    let emb_q : A_v₀ → LocalDiscQuot ω S hS v₀ := fun a => eqvQ a.1
    have hemb_inj : Function.Injective emb_q :=
      eqvQ.injective.comp Subtype.val_injective
    let Im_v₀ : Finset (LocalDiscQuot ω S hS v₀) := univ.image emb_q
    have h0_not_im : (0 : LocalDiscQuot ω S hS v₀) ∉ Im_v₀ := by
      intro hmem
      obtain ⟨a, _, ha0⟩ := Finset.mem_image.mp hmem
      have hht := localDiscToricHeight_goodLocalQuotEquiv ω S hS hS_fin hv₀_good w₀ a.1
      rw [a.2] at hht
      have h1 : localDiscToricHeight ω S hS v₀ (goodLocalQuotEquiv ω S hS hS_fin hv₀_good a.1) = 1 := by
        change localDiscToricHeight ω S hS v₀ (emb_q a) = 1
        rw [ha0, localDiscToricHeight_zero]
      have hgt1 : (1 : ℝ) < (v₀.asIdeal.absNorm : ℝ) ^ m :=
        one_lt_pow₀ (one_lt_absNorm_real v₀) (by omega : m ≠ 0)
      linarith
    let Q_v₀ : Finset (LocalDiscQuot ω S hS v₀) := insert 0 Im_v₀
    let g_loc (q : LocalDiscQuot ω S hS v₀) : ℝ :=
      if q = 0 then 1
      else localDiscCampanaFactor ω m S hS v₀ q *
        localDiscToricHeight ω S hS v₀ q ^ (-σ)
    have hq_char : ∀ q ∈ Q_v₀, ∀ χ ∈ U_sub,
        toricAddChar χ (0, DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS)
          v₀ q) = 1 := by
      intro q hq χ hχ
      rcases Finset.mem_insert.mp hq with rfl | hq_im
      · rw [DFinsupp.single_zero]
        exact AddChar.map_zero_eq_one (toricAddChar χ)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq_im
        exact goodPlace_toricAddChar_eq_one_of_maxPole ω m S hS hS_fin hv₀_good w₀ a hχ
    have hsum_gloc : ∑ q ∈ Q_v₀, g_loc q =
        1 + (goodWeightCount ω m S hS_fin v₀ : ℝ) *
          (v₀.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ) := by
      rw [Finset.sum_insert h0_not_im]
      have hg0 : g_loc 0 = 1 := by simp [g_loc]
      rw [hg0]
      congr 1
      rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      have hterm_a : ∀ a : A_v₀, g_loc (emb_q a) =
          (v₀.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ) := by
        intro a
        have hne0 : emb_q a ≠ 0 := fun h0 =>
          h0_not_im (h0 ▸ Finset.mem_image_of_mem emb_q (mem_univ a))
        dsimp only [g_loc]
        rw [ite_eq_right hne0]
        dsimp only [emb_q, eqvQ]
        rw [localDiscCampanaFactor_goodLocalQuotEquiv ω m S hS hS_fin hv₀_good w₀ a.1,
          ite_eq_left (Or.inr a.2.ge), one_mul,
          localDiscToricHeight_goodLocalQuotEquiv ω S hS hS_fin hv₀_good w₀ a.1, a.2,
          ← Real.rpow_natCast (v₀.asIdeal.absNorm : ℝ) m,
          ← Real.rpow_mul (zero_lt_one.trans (one_lt_absNorm_real v₀)).le]
        congr 1; ring
      simp_rw [hterm_a]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold goodWeightCount
      rw [dite_eq_left hv₀_good]
    let combine (p : LocalDiscQuot ω S hS v₀ × DiscToricSpace ω S hS) :
        DiscToricSpace ω S hS :=
      p.2 + DFinsupp.single (ι := FinPlace K) (β := LocalDiscQuot ω S hS) v₀ p.1
    have hcomb_inj : Set.InjOn combine (Q_v₀ ×ˢ F₀_d : Finset _) := by
      rintro ⟨q₁, d₁⟩ hp₁ ⟨q₂, d₂⟩ hp₂ hEq
      have hd₁_supp := hF₀_supp d₁ (Finset.mem_product.mp hp₁).2
      have hd₂_supp := hF₀_supp d₂ (Finset.mem_product.mp hp₂).2
      have hd₁_v₀ : d₁ v₀ = 0 := by
        by_contra hne
        exact hv₀ (hd₁_supp (DFinsupp.mem_support_iff.mpr hne))
      have hd₂_v₀ : d₂ v₀ = 0 := by
        by_contra hne
        exact hv₀ (hd₂_supp (DFinsupp.mem_support_iff.mpr hne))
      have hq_eq : q₁ = q₂ := by
        have hval := congrArg (fun d : DiscToricSpace ω S hS => d v₀) hEq
        dsimp only [combine] at hval
        rw [DFinsupp.add_apply, DFinsupp.add_apply, DFinsupp.single_eq_same,
          DFinsupp.single_eq_same, hd₁_v₀, hd₂_v₀, zero_add, zero_add] at hval
        exact hval
      subst hq_eq
      exact Prod.ext rfl (add_right_cancel hEq)
    let F_ins : Finset (DiscToricSpace ω S hS) := (Q_v₀ ×ˢ F₀_d).image combine
    refine ⟨F_ins, fun d' hd' => ?_, ?_⟩
    · obtain ⟨⟨q, d⟩, hp, rfl⟩ := Finset.mem_image.mp hd'
      have hd_supp := hF₀_supp d (Finset.mem_product.mp hp).2
      intro v hv
      rw [DFinsupp.mem_support_iff] at hv
      dsimp only [combine] at hv
      rw [DFinsupp.add_apply] at hv
      by_cases hvv₀ : v = v₀
      · rw [hvv₀]; exact Finset.mem_insert_self v₀ A₀
      · rw [DFinsupp.single_eq_of_ne hvv₀, add_zero] at hv
        exact Finset.mem_insert_of_mem (hd_supp (DFinsupp.mem_support_iff.mpr hv))
    · rw [Finset.sum_image hcomb_inj, Finset.sum_product]
      have hg₀_comb : ∀ q ∈ Q_v₀, ∀ d ∈ F₀_d,
          maxPoleDiscTerm ω m S hS hS_fin σ (combine (q, d)) =
            g_loc q * maxPoleDiscTerm ω m S hS hS_fin σ d := by
        intro q hq d hd
        have hd_supp := hF₀_supp d hd
        have hv₀_not : v₀ ∉ d.support := fun h => hv₀ (hd_supp h)
        have hd_v₀ : d v₀ = 0 := DFinsupp.notMem_support_iff.mp hv₀_not
        by_cases hq0 : q = 0
        · subst hq0
          have hc0 : combine (0, d) = d := by
            dsimp only [combine]; rw [DFinsupp.single_zero, add_zero]
          rw [hc0]
          have hgl0 : g_loc 0 = 1 := by simp [g_loc]
          rw [hgl0, one_mul]
        · have hsupp_eq : (combine (q, d)).support = insert v₀ d.support := by
            ext v
            rw [DFinsupp.mem_support_iff, Finset.mem_insert]
            dsimp only [combine]
            rw [DFinsupp.add_apply]
            by_cases hvv₀ : v = v₀
            · subst hvv₀
              rw [DFinsupp.single_eq_same, hd_v₀, zero_add]
              exact ⟨fun _ => Or.inl rfl, fun _ => hq0⟩
            · rw [DFinsupp.single_eq_of_ne hvv₀, add_zero, DFinsupp.mem_support_iff]
              exact ⟨fun h => Or.inr h, fun h => h.resolve_left hvv₀⟩
          have hchar_iff :
              (∀ χ ∈ U_sub, toricAddChar χ (0, combine (q, d)) = 1) ↔
                (∀ χ ∈ U_sub, toricAddChar χ (0, d) = 1) := by
            constructor <;> intro hh χ hχ
            · have h1 := hh χ hχ
              have hpair : ((0 : ArchToricSpace K E), combine (q, d)) =
                  (0, d) + (0, DFinsupp.single v₀ q) :=
                Prod.ext (add_zero 0).symm rfl
              rw [hpair, AddChar.map_add_eq_mul, hq_char q hq χ hχ, mul_one] at h1
              exact h1
            · have hpair : ((0 : ArchToricSpace K E), combine (q, d)) =
                  (0, d) + (0, DFinsupp.single v₀ q) :=
                Prod.ext (add_zero 0).symm rfl
              rw [hpair, AddChar.map_add_eq_mul, hh χ hχ, hq_char q hq χ hχ, mul_one]
          unfold maxPoleDiscTerm
          dsimp only [g_loc]
          rw [ite_eq_right hq0]
          by_cases hall_d : ∀ χ ∈ U_sub, toricAddChar χ (0, d) = 1
          · rw [ite_eq_left (hchar_iff.mpr hall_d), ite_eq_left hall_d, hsupp_eq,
              Finset.prod_insert hv₀_not, Finset.prod_insert hv₀_not]
            have hval_v₀ : combine (q, d) v₀ = q := by
              dsimp only [combine]
              rw [DFinsupp.add_apply, hd_v₀, DFinsupp.single_eq_same, zero_add]
            have hval_ne : ∀ v ∈ d.support, combine (q, d) v = d v := by
              intro v hv
              have hne : v ≠ v₀ := fun h => hv₀_not (h ▸ hv)
              dsimp only [combine]
              rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne hne, add_zero]
            have hprod1 :
                (∏ v ∈ d.support, localDiscCampanaFactor ω m S hS v (combine (q, d) v)) =
                  ∏ v ∈ d.support, localDiscCampanaFactor ω m S hS v (d v) :=
              Finset.prod_congr rfl fun v hv => by rw [hval_ne v hv]
            have hprod2 :
                (∏ v ∈ d.support, localDiscToricHeight ω S hS v (combine (q, d) v)) =
                  ∏ v ∈ d.support, localDiscToricHeight ω S hS v (d v) :=
              Finset.prod_congr rfl fun v hv => by rw [hval_ne v hv]
            rw [hval_v₀, hprod1, hprod2]
            have h1_pos : 0 < localDiscToricHeight ω S hS v₀ q :=
              zero_lt_one.trans_le (one_le_localDiscToricHeight ω S hS v₀ q)
            have h2_pos : 0 < ∏ v ∈ d.support, localDiscToricHeight ω S hS v (d v) :=
              Finset.prod_pos fun v _ =>
                zero_lt_one.trans_le (one_le_localDiscToricHeight ω S hS v (d v))
            rw [Real.mul_rpow h1_pos.le h2_pos.le]
            ring
          · rw [ite_eq_right (mt hchar_iff.mp hall_d), ite_eq_right hall_d, mul_zero]
      have hsum_prod_eq :
          (∑ q ∈ Q_v₀, ∑ d ∈ F₀_d, maxPoleDiscTerm ω m S hS hS_fin σ (combine (q, d))) =
            (∑ q ∈ Q_v₀, g_loc q) *
              (∑ d ∈ F₀_d, maxPoleDiscTerm ω m S hS hS_fin σ d) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d hd => hg₀_comb q hq d hd
      rw [hsum_prod_eq, hsum_gloc, Finset.prod_insert hv₀]
      exact mul_le_mul_of_nonneg_left hF₀_le (by positivity)

private def orbitEulerDenReal (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [DecidableEq Gal(E/K)] (m : ℕ) (σ : ℝ) (v : FinPlace K) : ℝ :=
  ∏ o : WeightOrbit Gal(E/K) m,
    ∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
      (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ))

private lemma orbitEulerDenReal_good_ge [DecidableEq Gal(E/K)]
    (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {σ : ℝ} (hmσ : 1 < (m : ℝ) * σ) {v : FinPlace K}
    (hv : v ∉ badEulerPlaces ω S hS_fin) :
    1 - (((orbitExponent Gal(E/K) m * Module.finrank K E + 1 : ℕ) : ℝ) ^ 2) *
          (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) ≤
      (1 + (goodWeightCount ω m S hS_fin v : ℝ) *
        (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) *
        orbitEulerDenReal K E m σ v := by
  let b : ℕ := orbitExponent Gal(E/K) m
  let d_deg : ℕ := Module.finrank K E
  let r_v : ℝ := (((b * d_deg + 1 : ℕ) : ℝ) ^ 2) * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))
  set x : ℝ := (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)
  have hqv_gt1 : 1 < (v.asIdeal.absNorm : ℝ) := one_lt_absNorm_real v
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (zero_lt_one.trans hqv_gt1) _
  have hx_lt1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hqv_gt1 (by linarith)
  let w₀ : FinPlace.Above (algebraMap K E) v := Classical.arbitrary _
  have hcwt_eq : goodWeightCount ω m S hS_fin v =
      ∑ o : WeightOrbit Gal(E/K) m,
        ((univ : Finset (FinPlace.Above (algebraMap K (orbitField K E o)) v)).filter
          (fun u => u.1.relF (algebraMap K (orbitField K E o)) = 1)).card := by
    have hm0 := goodPlace_weight_m_sum_eq_mackey ω m S hS hS_fin hv w₀
      (0 : ToricChar ω S hS hS_fin)
    have h0_mem := (maxPoleSubgroup ω m S hS hS_fin).zero_mem
    simp_rw [toricAddChar_zero, (h0_mem _), SphericalGrossenchar.euler_one] at hm0
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hm0
    have hcast : (goodWeightCount ω m S hS_fin v : ℂ) =
        ((∑ o : WeightOrbit Gal(E/K) m,
          ((univ : Finset (FinPlace.Above (algebraMap K (orbitField K E o)) v)).filter
            (fun u => u.1.relF (algebraMap K (orbitField K E o)) = 1)).card : ℕ) : ℂ) := by
      unfold goodWeightCount
      rw [dite_eq_left hv]
      refine hm0.trans ?_
      push_cast
      refine Finset.sum_congr rfl fun o _ => ?_
      congr 1
      rw [Fintype.card_subtype]
    exact Nat.cast_injective hcast
  have hcwt_le : goodWeightCount ω m S hS_fin v ≤ b * d_deg := by
    rw [hcwt_eq]
    calc
      (∑ o : WeightOrbit Gal(E/K) m,
        ((univ : Finset (FinPlace.Above (algebraMap K (orbitField K E o)) v)).filter
          (fun u => u.1.relF (algebraMap K (orbitField K E o)) = 1)).card) ≤
        ∑ _o : WeightOrbit Gal(E/K) m, d_deg := by
        refine Finset.sum_le_sum fun o _ => ?_
        exact (Finset.card_filter_le _ _).trans (card_above_orbitField_le o v)
      _ = b * d_deg := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rfl
  have hD_split :
      (1 - x) ^ (goodWeightCount ω m S hS_fin v) * (1 - x ^ 2) ^ (b * d_deg) ≤
        orbitEulerDenReal K E m σ v := by
    unfold orbitEulerDenReal
    rw [hcwt_eq]
    have hpow_sum : ∀ (O : Finset (WeightOrbit Gal(E/K) m)) (f : WeightOrbit Gal(E/K) m → ℕ),
        (1 - x) ^ (∑ o ∈ O, f o) = ∏ o ∈ O, (1 - x) ^ (f o) := by
      intro O f
      induction O using Finset.induction_on with
      | empty => simp
      | insert o₀ O₀ ho₀ ih =>
        rw [Finset.sum_insert ho₀, pow_add, Finset.prod_insert ho₀, ih]
    have hpow_bd : (1 - x ^ 2) ^ (b * d_deg) =
        ∏ _o : WeightOrbit Gal(E/K) m, (1 - x ^ 2) ^ d_deg := by
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
      rfl
    rw [hpow_sum, hpow_bd, ← Finset.prod_mul_distrib]
    refine finset_prod_le_prod_real univ _ _
      (fun o _ => mul_nonneg (pow_nonneg (by linarith) _)
        (pow_nonneg (by nlinarith) _)) fun o _ => ?_
    let i_o := algebraMap K (orbitField K E o)
    let P₁ := (univ : Finset (FinPlace.Above i_o v)).filter (fun u => u.1.relF i_o = 1)
    let P₂ := (univ : Finset (FinPlace.Above i_o v)).filter (fun u => ¬ u.1.relF i_o = 1)
    have hsplit_u : (univ : Finset (FinPlace.Above i_o v)) = P₁ ∪ P₂ := by
      ext u; simp [P₁, P₂]; tauto
    have hdisj_u : Disjoint P₁ P₂ :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    conv_rhs => rw [hsplit_u, Finset.prod_union hdisj_u]
    have hP₁ : (1 - x) ^ P₁.card ≤
        ∏ u ∈ P₁, (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) := by
      have heq : ∏ u ∈ P₁, (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) =
          ∏ _u ∈ P₁, (1 - x) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hf1 : u.1.relF i_o = 1 := (Finset.mem_filter.mp hu).2
        have hnorm_u : u.1.asIdeal.absNorm = v.asIdeal.absNorm := by
          rw [FinPlace.absNorm_relF u.2, hf1, pow_one]
        dsimp only [x]
        rw [hnorm_u]
      rw [heq, Finset.prod_const]
    have hP₂ : (1 - x ^ 2) ^ d_deg ≤
        ∏ u ∈ P₂, (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) := by
      have hcard2 : P₂.card ≤ d_deg :=
        (Finset.card_filter_le _ _).trans (card_above_orbitField_le o v)
      calc
        (1 - x ^ 2) ^ d_deg ≤ (1 - x ^ 2) ^ P₂.card :=
          pow_le_pow_of_le_one (by nlinarith) (by nlinarith) hcard2
        _ = ∏ _u ∈ P₂, (1 - x ^ 2) := (Finset.prod_const _).symm
        _ ≤ ∏ u ∈ P₂, (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) := by
          refine finset_prod_le_prod_real P₂ _ _ (fun _ _ => by nlinarith) fun u hu => ?_
          have hf_ne1 : u.1.relF i_o ≠ 1 := (Finset.mem_filter.mp hu).2
          have hf_pos : 0 < u.1.relF i_o := u.1.relF_pos i_o
          have hf_ge2 : 2 ≤ u.1.relF i_o := by omega
          have hnorm_ge : (v.asIdeal.absNorm : ℝ) ^ 2 ≤ (u.1.asIdeal.absNorm : ℝ) := by
            rw [FinPlace.absNorm_relF u.2, Nat.cast_pow]
            exact pow_le_pow_right₀ hqv_gt1.le hf_ge2
          have hqu_pos : 0 < (u.1.asIdeal.absNorm : ℝ) := zero_lt_one.trans (one_lt_absNorm_real u.1)
          have hqv_pos : 0 < (v.asIdeal.absNorm : ℝ) := zero_lt_one.trans hqv_gt1
          have hrpow_le : (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ) ≤ x ^ 2 := by
            have h1 : (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ) ≤
                ((v.asIdeal.absNorm : ℝ) ^ 2) ^ (-(m : ℝ) * σ) := by
              rw [neg_mul, Real.rpow_neg hqu_pos.le, Real.rpow_neg (pow_pos hqv_pos 2).le]
              exact inv_anti₀ (Real.rpow_pos_of_pos (pow_pos hqv_pos 2) _)
                (Real.rpow_le_rpow (pow_pos hqv_pos 2).le hnorm_ge (by linarith))
            have h2 : ((v.asIdeal.absNorm : ℝ) ^ 2) ^ (-(m : ℝ) * σ) = x ^ 2 := by
              dsimp only [x]
              rw [← Real.rpow_natCast (v.asIdeal.absNorm : ℝ) 2,
                ← Real.rpow_natCast ((v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) 2,
                ← Real.rpow_mul hqv_pos.le, ← Real.rpow_mul hqv_pos.le]
              congr 1; ring
            exact h1.trans_eq h2
          linarith
    exact mul_le_mul hP₁ hP₂ (pow_nonneg (by nlinarith) d_deg)
      ((pow_nonneg (by linarith) P₁.card).trans hP₁)
  set c_v := goodWeightCount ω m S hS_fin v
  have h1 := one_add_mul_one_sub_pow_ge c_v hx_pos.le hx_lt1.le
  have h2 := one_sub_pow_ge_one_sub_mul (b * d_deg) (sq_nonneg x) (by nlinarith : x ^ 2 ≤ 1)
  have hx2_le : x ^ 2 ≤ (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_natCast ((v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) 2,
      ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hqv_gt1.le (by push_cast; linarith)
  have hcwt_r : (c_v : ℝ) ≤ ((b * d_deg : ℕ) : ℝ) := by exact_mod_cast hcwt_le
  have hcoef : (c_v : ℝ) ^ 2 + ((b * d_deg : ℕ) : ℝ) ≤
      ((b * d_deg + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast at hcwt_r ⊢
    nlinarith
  have hAB_le_r : ((c_v : ℝ) ^ 2 + ((b * d_deg : ℕ) : ℝ)) * x ^ 2 ≤ r_v :=
    mul_le_mul hcoef hx2_le (sq_nonneg x) (by positivity)
  have h1_nn : 0 ≤ (1 + (c_v : ℝ) * x) * (1 - x) ^ c_v :=
    mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have h2_nn : 0 ≤ (1 - x ^ 2) ^ (b * d_deg) := pow_nonneg (by nlinarith) _
  have hprod_lower :
      1 - r_v ≤ ((1 + (c_v : ℝ) * x) * (1 - x) ^ c_v) * (1 - x ^ 2) ^ (b * d_deg) := by
    by_cases hr1 : 1 ≤ r_v
    · exact (by linarith : 1 - r_v ≤ 0).trans (mul_nonneg h1_nn h2_nn)
    · have hA_nn : 0 ≤ 1 - (c_v : ℝ) ^ 2 * x ^ 2 := by
        have : (c_v : ℝ) ^ 2 * x ^ 2 ≤ r_v := by
          nlinarith [sq_nonneg x, (Nat.cast_nonneg (b * d_deg) : (0 : ℝ) ≤ (b * d_deg : ℕ))]
        linarith
      have hB_nn : 0 ≤ 1 - ((b * d_deg : ℕ) : ℝ) * x ^ 2 := by
        have : ((b * d_deg : ℕ) : ℝ) * x ^ 2 ≤ r_v := by
          nlinarith [sq_nonneg (c_v : ℝ), sq_nonneg x]
        linarith
      have hquartic_nn :
          0 ≤ ((c_v : ℝ) ^ 2 * ((b * d_deg : ℕ) : ℝ)) * (x ^ 2) ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
      calc
        1 - r_v ≤ 1 - ((c_v : ℝ) ^ 2 + ((b * d_deg : ℕ) : ℝ)) * x ^ 2 := by linarith
        _ ≤ (1 - (c_v : ℝ) ^ 2 * x ^ 2) * (1 - ((b * d_deg : ℕ) : ℝ) * x ^ 2) := by
          linarith [show (1 - (c_v : ℝ) ^ 2 * x ^ 2) * (1 - ((b * d_deg : ℕ) : ℝ) * x ^ 2) =
            1 - ((c_v : ℝ) ^ 2 + ((b * d_deg : ℕ) : ℝ)) * x ^ 2 +
              ((c_v : ℝ) ^ 2 * ((b * d_deg : ℕ) : ℝ)) * (x ^ 2) ^ 2 by ring]
        _ ≤ ((1 + (c_v : ℝ) * x) * (1 - x) ^ c_v) * (1 - x ^ 2) ^ (b * d_deg) :=
          mul_le_mul h1 h2 hB_nn h1_nn
  calc
    1 - r_v ≤ ((1 + (c_v : ℝ) * x) * (1 - x) ^ c_v) * (1 - x ^ 2) ^ (b * d_deg) := hprod_lower
    _ = (1 + (c_v : ℝ) * x) * ((1 - x) ^ c_v * (1 - x ^ 2) ^ (b * d_deg)) := by ring
    _ ≤ (1 + (c_v : ℝ) * x) * orbitEulerDenReal K E m σ v :=
      mul_le_mul_of_nonneg_left hD_split (by positivity)

/-- Strict positivity and real-valuedness of `campanaRegZeta` at the critical point `s = 1 / m`. -/
theorem campanaRegZeta_real_pos_at_inv_m [DecidableEq Gal(E/K)]
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    (campanaRegZeta ω m S hS hS_fin ((1 / (m : ℝ) : ℝ) : ℂ)).im = 0 ∧
      0 < (campanaRegZeta ω m S hS hS_fin ((1 / (m : ℝ) : ℝ) : ℂ)).re := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  let s_0 : ℂ := ((1 / (m : ℝ) : ℝ) : ℂ)
  have hms0 : (m : ℂ) * s_0 = 1 := by
    dsimp only [s_0]
    push_cast
    exact mul_one_div_cancel (by exact_mod_cast hm_pos.ne')
  let U_sub := maxPoleSubgroup ω m S hS hS_fin
  have hU_fin : (U_sub : Set (ToricChar ω S hS hS_fin)).Finite :=
    finite_maxPoleSubgroup hd ω hm S hS hS_fin
  let U_finset : Finset (ToricChar ω S hS hS_fin) := hU_fin.toFinset
  have hmem_U : ∀ χ, χ ∈ U_finset ↔ χ ∈ U_sub := fun χ => Set.Finite.mem_toFinset hU_fin
  have h0_in_U : (0 : ToricChar ω S hS hS_fin) ∈ U_finset := (hmem_U 0).mpr U_sub.zero_mem
  have hU_card_pos : 0 < U_finset.card := Finset.card_pos.mpr ⟨0, h0_in_U⟩
  -- Evaluate `campanaRegZeta` at `s_0`:
  let kerT := (torusToToricHom ω S hS hS_fin).ker
  have hker_fin : (kerT : Set (TorusPoint K E)).Finite :=
    finite_ker_torusToToricHom ω S hS hS_fin
  have : Finite kerT := hker_fin.to_subtype
  let c_vol : ℝ :=
    (Nat.card kerT : ℝ) / (toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin)
  have hcvol_pos : 0 < c_vol :=
    div_pos (Nat.cast_pos.mpr Nat.card_pos) (toricFundDomain_vol_pos ω S hS hS_fin)
  let a_0 : ℝ := (archTransformFormula s_0 (0 : ToricChar ω S hS hS_fin)).re
  have ha0_spec := archTransformFormula_real_zero_pos (ω := ω) (S := S) (hS := hS)
    (hS_fin := hS_fin) (div_pos one_pos hm_pos)
  have ha0_pos : 0 < a_0 := ha0_spec.2
  have ha0_eq : archTransformFormula s_0 (0 : ToricChar ω S hS hS_fin) = (a_0 : ℂ) :=
    Complex.ext rfl ha0_spec.1
  let R_res : ℝ := ∏ o : WeightOrbit Gal(E/K) m,
    SphericalGrossenchar.residueL1 (orbitField K E o)
  have hRres_pos : 0 < R_res :=
    Finset.prod_pos fun o _ => SphericalGrossenchar.residueL1_pos
  have hF_at_s0 :
      campanaRegZeta ω m S hS hS_fin s_0 =
        ((c_vol * a_0 * R_res : ℝ) : ℂ) *
          ∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin s_0 χ := by
    unfold campanaRegZeta
    have hcvol_c : ((Nat.card kerT : ℂ) /
        ((toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin) : ℂ)) = (c_vol : ℂ) := by
      dsimp only [c_vol]; push_cast; rfl
    have htsum_U :
        (∑' χ : ToricChar ω S hS hS_fin,
          archTransformFormula s_0 χ *
            globalRegEuler ω m S hS hS_fin s_0 χ *
            ∏ o : WeightOrbit Gal(E/K) m,
              regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s_0)) =
        ∑ χ ∈ U_finset,
          archTransformFormula s_0 χ *
            globalRegEuler ω m S hS hS_fin s_0 χ *
            ∏ o : WeightOrbit Gal(E/K) m,
              regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s_0) := by
      refine tsum_eq_sum fun χ hχ_not => ?_
      have hnotU : ¬ ∀ o : WeightOrbit Gal(E/K) m,
          pullbackOrbitChar o (toSphericalGrossenchar χ) = 1 :=
        fun hall => hχ_not ((hmem_U χ).mpr hall)
      push Not at hnotU
      obtain ⟨o₀, ho₀⟩ := hnotU
      rw [hms0]
      have h0 : regOrbitL ω m S hS hS_fin o₀ χ 1 = 0 := by
        rw [regOrbitL_one, ite_eq_right ho₀]
      have hp0 : (∏ o : WeightOrbit Gal(E/K) m, regOrbitL ω m S hS hS_fin o χ 1) = 0 :=
        Finset.prod_eq_zero (mem_univ o₀) h0
      rw [hp0, mul_zero]
    rw [hcvol_c, htsum_U]
    have hterm_U : ∀ χ ∈ U_finset,
        archTransformFormula s_0 χ *
          globalRegEuler ω m S hS hS_fin s_0 χ *
          (∏ o : WeightOrbit Gal(E/K) m, regOrbitL ω m S hS hS_fin o χ ((m : ℂ) * s_0)) =
        ((a_0 * R_res : ℝ) : ℂ) * globalRegEuler ω m S hS hS_fin s_0 χ := by
      intro χ hχ
      have hχU : χ ∈ U_sub := (hmem_U χ).mp hχ
      have hlin0 := lin_eq_zero_of_mem_maxPoleSubgroup hd ω hm S hS hS_fin hχU
      rw [archTransformFormula_eq_zero_char_of_lin_eq_zero hlin0 s_0, ha0_eq, hms0]
      have hprod_res :
          (∏ o : WeightOrbit Gal(E/K) m, regOrbitL ω m S hS hS_fin o χ 1) =
            (R_res : ℂ) := by
        dsimp only [R_res]
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun o _ => ?_
        rw [regOrbitL_one, ite_eq_left (hχU o)]
      rw [hprod_res]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm_U, ← Finset.mul_sum, ← mul_assoc]
    push_cast; ring
  -- Thus it suffices to show `(∑ χ ∈ U_finset, globalRegEuler s_0 χ).im = 0` and `0 < .re`:
  suffices hG_pos :
      (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin s_0 χ).im = 0 ∧
        0 < (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin s_0 χ).re by
    rw [hF_at_s0]
    have hpre_pos : 0 < c_vol * a_0 * R_res := by positivity
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hG_pos.1,
        mul_zero, zero_mul, add_zero]
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hpre_pos hG_pos.2
  -- Character orthogonality on the finite subgroup `U_sub`:
  have horth : ∀ d : DiscToricSpace ω S hS,
      (∑ χ ∈ U_finset, toricAddChar χ (0, d)) =
        if ∀ χ ∈ U_sub, toricAddChar χ (0, d) = 1 then (U_finset.card : ℂ) else 0 := by
    intro d
    by_cases hall : ∀ χ ∈ U_sub, toricAddChar χ (0, d) = 1
    · rw [ite_eq_left hall]
      have h1 : ∀ χ ∈ U_finset, toricAddChar χ (0, d) = 1 :=
        fun χ hχ => hall χ ((hmem_U χ).mp hχ)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨χ₀, hχ₀, hne1⟩ := hall
      let _ : Fintype U_sub := hU_fin.fintype
      have hsum_sub : (∑ χ ∈ U_finset, toricAddChar χ (0, d)) =
          ∑ χ : U_sub, toricAddChar χ.1 (0, d) := by
        refine Finset.sum_bij (fun χ hχ => (⟨χ, (hmem_U χ).mp hχ⟩ : U_sub))
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun χ _ => ⟨χ.1, (hmem_U χ.1).mpr χ.2, rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_sub]
      have hshift : (∑ χ : U_sub, toricAddChar χ.1 (0, d)) =
          (∑ χ : U_sub, toricAddChar χ.1 (0, d)) * toricAddChar χ₀ (0, d) := by
        have heqv : (∑ χ : U_sub, toricAddChar (χ + ⟨χ₀, hχ₀⟩).1 (0, d)) =
            ∑ χ : U_sub, toricAddChar χ.1 (0, d) :=
          Fintype.sum_equiv (Equiv.addRight (⟨χ₀, hχ₀⟩ : U_sub))
            (fun χ : U_sub => toricAddChar (χ + ⟨χ₀, hχ₀⟩).1 (0, d))
            (fun χ : U_sub => toricAddChar χ.1 (0, d))
            (fun _ => rfl)
        conv_lhs => rw [← heqv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        change toricAddChar (χ.1 + χ₀) (0, d) = toricAddChar χ.1 (0, d) * toricAddChar χ₀ (0, d)
        exact toricAddChar_add χ.1 χ₀ (0, d)
      have hzero : (∑ χ : U_sub, toricAddChar χ.1 (0, d)) * (1 - toricAddChar χ₀ (0, d)) = 0 := by
        rw [mul_sub, mul_one, ← hshift, sub_self]
      exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne1.symm)
  -- Choose `S_pos = badEulerPlaces ∪ F_0` where the `q_v^{-2}` tail is `≤ 1 / 2`:
  let b : ℕ := orbitExponent Gal(E/K) m
  let d_deg : ℕ := Module.finrank K E
  let C_sq : ℝ := ((b * d_deg + 1 : ℕ) : ℝ) ^ 2
  let r_tail (v : FinPlace K) : ℝ := C_sq * (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))
  have hr_nn : ∀ v, 0 ≤ r_tail v := fun v => by
    dsimp only [r_tail, C_sq]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hr_sum : Summable r_tail :=
    (FinPlace.summable_absNorm K (by norm_num : (1 : ℝ) < 2)).mul_left C_sq
  have hhas_r : Tendsto (fun F : Finset (FinPlace K) => ∑ v ∈ F, r_tail v)
      atTop (𝓝 (∑' v, r_tail v)) := hr_sum.hasSum
  rw [Metric.tendsto_atTop] at hhas_r
  obtain ⟨F_0, hF_0⟩ := hhas_r (1 / 2) (by norm_num)
  have hdisj_tail : ∀ A : Finset (FinPlace K), Disjoint A F_0 →
      ∑ v ∈ A, r_tail v ≤ 1 / 2 := by
    intro A hA
    have hdist := hF_0 F_0 le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hr_sum.sum_le_tsum F_0 fun v _ => hr_nn v)),
      neg_sub] at hdist
    have hle_tsum : ∑ v ∈ A ∪ F_0, r_tail v ≤ ∑' v, r_tail v :=
      hr_sum.sum_le_tsum (A ∪ F_0) fun v _ => hr_nn v
    rw [Finset.sum_union hA] at hle_tsum
    linarith
  let S_pos : Finset (FinPlace K) := badEulerPlaces ω S hS_fin ∪ F_0
  let c_pos : ℝ := ((1 / 2 : ℝ) ^ (S_pos.card * (b * d_deg))) * (1 / 2)
  have hc_pos : 0 < c_pos := by positivity
  -- Evaluate `(∑ χ ∈ U_finset, globalRegEuler (σ : ℂ) χ)` for every real `σ > 1 / m`:
  have hreal_ge : ∀ {σ : ℝ}, 1 / (m : ℝ) < σ →
      (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin (σ : ℂ) χ).im = 0 ∧
        c_pos ≤ (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin (σ : ℂ) χ).re := by
    intro σ hσ
    have hσ_pos : 0 < σ := lt_trans (div_pos one_pos hm_pos) hσ
    have hmσ_gt1 : 1 < (m : ℝ) * σ := (div_lt_iff₀' hm_pos).mp hσ
    have hs_re : 1 / (m : ℝ) < (σ : ℂ).re := by simpa using hσ
    let L_real : ℝ := ∏ o : WeightOrbit Gal(E/K) m,
      ((1 : SphericalGrossenchar (orbitField K E o)).L (((m : ℝ) * σ : ℝ) : ℂ)).re
    have hL_real_pos : 0 < L_real :=
      Finset.prod_pos fun o _ =>
        (SphericalGrossenchar.L_one_real_pos (F := orbitField K E o) hmσ_gt1).2
    have hL_eq_real : ∀ {χ : ToricChar ω S hS hS_fin}, χ ∈ U_sub →
        (∏ o : WeightOrbit Gal(E/K) m,
          (pullbackOrbitChar o (toSphericalGrossenchar χ)).L ((m : ℂ) * (σ : ℂ))) =
        (L_real : ℂ) := by
      intro χ hχ
      dsimp only [L_real]
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun o _ => ?_
      rw [hχ o]
      have hmσ_c : (m : ℂ) * (σ : ℂ) = (((m : ℝ) * σ : ℝ) : ℂ) := by push_cast; rfl
      rw [hmσ_c]
      have hspec := SphericalGrossenchar.L_one_real_pos (F := orbitField K E o) hmσ_gt1
      exact Complex.ext rfl hspec.1
    -- Sum `discFourier_eq_globalRegEuler_mul_L` over `χ ∈ U_finset`:
    let g₀ : DiscToricSpace ω S hS → ℝ := maxPoleDiscTerm ω m S hS hS_fin σ
    have hg₀_nn : ∀ d, 0 ≤ g₀ d := by
      intro d
      dsimp only [g₀, maxPoleDiscTerm]
      split_ifs
      · exact mul_nonneg
          (Finset.prod_nonneg fun v _ => (localDiscCampanaFactor_bounds ω m S hS v (d v)).1)
          (Real.rpow_nonneg
            (Finset.prod_nonneg fun v _ =>
              zero_le_one.trans (one_le_localDiscToricHeight ω S hS v (d v))) _)
      · exact le_rfl
    have hterm_sum_eq : ∀ d : DiscToricSpace ω S hS,
        (∑ χ ∈ U_finset, globalDiscFourierTerm ω m S hS hS_fin (σ : ℂ) χ d) =
          ((U_finset.card : ℝ) * g₀ d : ℝ) := by
      intro d
      simp_rw [globalDiscFourierTerm_eq]
      rw [← Finset.mul_sum, horth d]
      have hD_pos : 0 < ∏ v ∈ d.support, localDiscToricHeight ω S hS v (d v) :=
        Finset.prod_pos fun v _ =>
          zero_lt_one.trans_le (one_le_localDiscToricHeight ω S hS v (d v))
      have hcpow : (((∏ v ∈ d.support, localDiscToricHeight ω S hS v (d v) : ℝ) : ℂ) ^
          (-(σ : ℂ))) =
          (((∏ v ∈ d.support, localDiscToricHeight ω S hS v (d v)) ^ (-σ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hD_pos.le, Complex.ofReal_neg]
      rw [hcpow]
      dsimp only [g₀, maxPoleDiscTerm]
      split_ifs <;> push_cast <;> ring
    have hsum_disc_χ : ∀ χ ∈ U_finset,
        Summable (globalDiscFourierTerm ω m S hS hS_fin (σ : ℂ) χ) :=
      fun χ _ => (discFourier_eq_globalRegEuler_mul_L ω hm S hS hS_fin hs_re χ).2.1
    have hsum_g₀_c : Summable (fun d : DiscToricSpace ω S hS =>
        (((U_finset.card : ℝ) * g₀ d : ℝ) : ℂ)) :=
      (summable_sum hsum_disc_χ).congr hterm_sum_eq
    have hsum_ug₀ : Summable (fun d : DiscToricSpace ω S hS => (U_finset.card : ℝ) * g₀ d) :=
      Complex.summable_ofReal.mp hsum_g₀_c
    have hcard_ne : (U_finset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU_card_pos.ne'
    have hsum_g₀ : Summable g₀ := by
      have h1 := hsum_ug₀.mul_left ((U_finset.card : ℝ)⁻¹)
      refine h1.congr fun d => ?_
      rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    have hmaster_eq :
        (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin (σ : ℂ) χ) * (L_real : ℂ) =
          (((U_finset.card : ℝ) * ∑' d : DiscToricSpace ω S hS, g₀ d : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
      have hlhs :
          (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin (σ : ℂ) χ * (L_real : ℂ)) =
            ∑ χ ∈ U_finset, ∑' d : DiscToricSpace ω S hS,
              globalDiscFourierTerm ω m S hS hS_fin (σ : ℂ) χ d := by
        refine Finset.sum_congr rfl fun χ hχ => ?_
        rw [← hL_eq_real ((hmem_U χ).mp hχ)]
        exact ((discFourier_eq_globalRegEuler_mul_L ω hm S hS hS_fin hs_re χ).2.2).symm
      rw [hlhs, ← Summable.tsum_finsetSum hsum_disc_χ,
        tsum_congr hterm_sum_eq, ← Complex.ofReal_tsum, tsum_mul_left]
    have hG_val :
        (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin (σ : ℂ) χ) =
          ((((U_finset.card : ℝ) * ∑' d : DiscToricSpace ω S hS, g₀ d) / L_real : ℝ) : ℂ) := by
      have hL_ne_c : (L_real : ℂ) ≠ 0 := by exact_mod_cast hL_real_pos.ne'
      apply mul_right_cancel₀ hL_ne_c
      rw [hmaster_eq]
      push_cast
      exact (div_mul_cancel₀ _ hL_ne_c).symm
    refine ⟨by rw [hG_val, Complex.ofReal_im], ?_⟩
    rw [hG_val, Complex.ofReal_re]
    let c_wt (v : FinPlace K) : ℕ := goodWeightCount ω m S hS_fin v
    have hfin_minor : ∀ A : Finset (FinPlace K),
        (∀ v ∈ A, v ∉ badEulerPlaces ω S hS_fin) →
        ∃ F_A : Finset (DiscToricSpace ω S hS),
          (∀ d ∈ F_A, d.support ⊆ A) ∧
          (∏ v ∈ A, (1 + (c_wt v : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ))) ≤
            ∑ d ∈ F_A, g₀ d :=
      fun A hA => exists_finset_minorize_maxPoleDiscTerm ω hm S hS hS_fin σ A hA
    -- Relate `(L_real)⁻¹` to the Euler product of `D_v(σ) = (localOrbitEulerDen v (σ : ℂ) 0).re`:
    let D_real (v : FinPlace K) : ℝ := orbitEulerDenReal K E m σ v
    have hD_eq_c : ∀ v : FinPlace K,
        localOrbitEulerDen ω m S hS hS_fin v (σ : ℂ) (0 : ToricChar ω S hS hS_fin) =
          (D_real v : ℂ) := by
      intro v
      unfold localOrbitEulerDen
      dsimp only [D_real, orbitEulerDenReal]
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun o _ => ?_
      rw [Complex.ofReal_prod, (U_sub.zero_mem o)]
      refine Finset.prod_congr rfl fun u _ => ?_
      have hqu_pos : 0 < (u.1.asIdeal.absNorm : ℝ) :=
        zero_lt_one.trans (one_lt_absNorm_real u.1)
      unfold SphericalGrossenchar.eulerDen
      rw [SphericalGrossenchar.euler_one, one_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_cpow hqu_pos.le, Complex.ofReal_natCast]
      congr 2; push_cast; ring
    have hD_pos : ∀ v : FinPlace K, 0 < D_real v := by
      intro v
      dsimp only [D_real, orbitEulerDenReal]
      refine Finset.prod_pos fun o _ => Finset.prod_pos fun u _ => ?_
      have hqu : 1 < (u.1.asIdeal.absNorm : ℝ) := one_lt_absNorm_real u.1
      exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hqu (by linarith))
    have hD_bad_ge : ∀ v : FinPlace K, ((1 / 2 : ℝ) ^ (b * d_deg)) ≤ D_real v := by
      intro v
      dsimp only [D_real, orbitEulerDenReal]
      calc
        ((1 / 2 : ℝ) ^ (b * d_deg)) = ∏ _o : WeightOrbit Gal(E/K) m, ((1 / 2 : ℝ) ^ d_deg) := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
          rfl
        _ ≤ ∏ o : WeightOrbit Gal(E/K) m,
            ∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
              (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) := by
          refine finset_prod_le_prod_real univ _ _ (fun _ _ => by positivity) fun o _ => ?_
          have hcard_le :
              Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) ≤ d_deg :=
            card_above_orbitField_le o v
          calc
            ((1 / 2 : ℝ) ^ d_deg) ≤
                (1 / 2 : ℝ) ^ Fintype.card (FinPlace.Above (algebraMap K (orbitField K E o)) v) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_le
            _ = ∏ _u : FinPlace.Above (algebraMap K (orbitField K E o)) v, (1 / 2 : ℝ) := by
              rw [Finset.prod_const, Finset.card_univ]
            _ ≤ ∏ u : FinPlace.Above (algebraMap K (orbitField K E o)) v,
                (1 - (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) := by
              refine finset_prod_le_prod_real univ _ _ (fun _ _ => by norm_num) fun u _ => ?_
              have hqu_ge2 : (2 : ℝ) ≤ (u.1.asIdeal.absNorm : ℝ) := by
                have h1 : 1 < u.1.asIdeal.absNorm := by exact_mod_cast one_lt_absNorm_real u.1
                exact_mod_cast h1
              have hpow_le : (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ) ≤ 1 / 2 := by
                calc
                  (u.1.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ) ≤
                      (u.1.asIdeal.absNorm : ℝ) ^ (-(1 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
                  _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
                    rw [Real.rpow_neg (by linarith), Real.rpow_neg two_pos.le]
                    exact inv_anti₀ (by positivity)
                      (Real.rpow_le_rpow two_pos.le hqu_ge2 zero_le_one)
                  _ = 1 / 2 := by norm_num
              linarith
    have hD_good_ge : ∀ {v : FinPlace K}, v ∉ badEulerPlaces ω S hS_fin →
        1 - r_tail v ≤
          (1 + (c_wt v : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) * D_real v :=
      fun hv => orbitEulerDenReal_good_ge ω m S hS hS_fin hmσ_gt1 hv
    -- Send `T → atTop` using `hasProd_inv_localOrbitEulerDen` at `χ = 0`:
    have hms_re : 1 < ((m : ℂ) * (σ : ℂ)).re := by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.ofReal_re, Complex.natCast_im,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hmσ_gt1
    have hhp_inv := hasProd_inv_localOrbitEulerDen ω m S hS hS_fin hms_re
      (0 : ToricChar ω S hS hS_fin)
    rw [hL_eq_real U_sub.zero_mem] at hhp_inv
    have hL_ne_c : (L_real : ℂ) ≠ 0 := by exact_mod_cast hL_real_pos.ne'
    have hhp_D_c : Tendsto (fun T : Finset (FinPlace K) => ∏ v ∈ T, (D_real v : ℂ))
        atTop (𝓝 ((L_real : ℂ)⁻¹)) := by
      have h1 : Tendsto
          (fun T : Finset (FinPlace K) =>
            (∏ v ∈ T, (localOrbitEulerDen ω m S hS hS_fin v (σ : ℂ)
              (0 : ToricChar ω S hS hS_fin))⁻¹)⁻¹)
          atTop (𝓝 ((L_real : ℂ)⁻¹)) :=
        Filter.Tendsto.inv₀ hhp_inv hL_ne_c
      refine h1.congr fun T => ?_
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [inv_inv, hD_eq_c v]
    have hhp_D : Tendsto (fun T : Finset (FinPlace K) => ∏ v ∈ T, D_real v)
        atTop (𝓝 (L_real⁻¹)) := by
      have hre_t := (Complex.continuous_re.tendsto ((L_real : ℂ)⁻¹)).comp hhp_D_c
      have h1 : ((L_real : ℂ)⁻¹).re = L_real⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.ofReal_re]
      rw [h1] at hre_t
      refine hre_t.congr fun T => ?_
      dsimp only [Function.comp_def]
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    have htend_prod :
        Tendsto (fun T : Finset (FinPlace K) =>
          ((U_finset.card : ℝ) * ∑' d : DiscToricSpace ω S hS, g₀ d) * (∏ v ∈ T, D_real v))
        atTop (𝓝 (((U_finset.card : ℝ) * ∑' d : DiscToricSpace ω S hS, g₀ d) / L_real)) := by
      rw [div_eq_mul_inv]
      exact tendsto_const_nhds.mul hhp_D
    refine ge_of_tendsto htend_prod ?_
    filter_upwards [Filter.Ici_mem_atTop S_pos] with T hT
    change S_pos ≤ T at hT
    let A : Finset (FinPlace K) := T \ S_pos
    have hT_split : T = S_pos ∪ A := (Finset.union_sdiff_of_subset hT).symm
    have hdisj_SA : Disjoint S_pos A := Finset.disjoint_sdiff
    have hA_good : ∀ v ∈ A, v ∉ badEulerPlaces ω S hS_fin := by
      intro v hv hbad
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hbad)
    obtain ⟨F_A, _, hFA_le⟩ := hfin_minor A hA_good
    have htsum_ge : (∏ v ∈ A, (1 + (c_wt v : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ))) ≤
        (U_finset.card : ℝ) * ∑' d : DiscToricSpace ω S hS, g₀ d := by
      have hcard_ge1 : (1 : ℝ) ≤ (U_finset.card : ℝ) := by exact_mod_cast hU_card_pos
      have h1 : ∑ d ∈ F_A, g₀ d ≤ ∑' d : DiscToricSpace ω S hS, g₀ d :=
        hsum_g₀.sum_le_tsum F_A (fun d _ => hg₀_nn d)
      calc
        (∏ v ∈ A, (1 + (c_wt v : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ))) ≤
            1 * ∑' d : DiscToricSpace ω S hS, g₀ d := by
          rw [one_mul]; exact hFA_le.trans h1
        _ ≤ (U_finset.card : ℝ) * ∑' d : DiscToricSpace ω S hS, g₀ d :=
          mul_le_mul_of_nonneg_right hcard_ge1 (tsum_nonneg hg₀_nn)
    have hS_prod_ge : ((1 / 2 : ℝ) ^ (S_pos.card * (b * d_deg))) ≤ ∏ v ∈ S_pos, D_real v := by
      calc
        ((1 / 2 : ℝ) ^ (S_pos.card * (b * d_deg))) =
            ∏ _v ∈ S_pos, ((1 / 2 : ℝ) ^ (b * d_deg)) := by
          rw [Finset.prod_const, ← pow_mul, mul_comm]
        _ ≤ ∏ v ∈ S_pos, D_real v :=
          finset_prod_le_prod_real S_pos _ _ (fun _ _ => by positivity) fun v _ => hD_bad_ge v
    have hA_disj_F0 : Disjoint A F_0 :=
      Finset.disjoint_left.mpr fun v hv hf0 =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hf0)
    have hsum_rA : ∑ v ∈ A, r_tail v ≤ 1 / 2 := hdisj_tail A hA_disj_F0
    have hr_le1 : ∀ v ∈ A, r_tail v ≤ 1 := by
      intro v hv
      have h1 : r_tail v ≤ ∑ u ∈ A, r_tail u :=
        Finset.single_le_sum (fun u _ => hr_nn u) hv
      linarith
    have hA_prod_ge : (1 / 2 : ℝ) ≤
        ∏ v ∈ A, ((1 + (c_wt v : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) * D_real v) := by
      calc
        (1 / 2 : ℝ) ≤ 1 - ∑ v ∈ A, r_tail v := by linarith
        _ ≤ ∏ v ∈ A, (1 - r_tail v) :=
          prod_one_sub_ge_one_sub_sum A r_tail (fun v _ => hr_nn v) hr_le1
        _ ≤ ∏ v ∈ A, ((1 + (c_wt v : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) * D_real v) :=
          finset_prod_le_prod_real A _ _ (fun v hv => by linarith [hr_le1 v hv])
            fun v hv => hD_good_ge (hA_good v hv)
    calc
      c_pos = ((1 / 2 : ℝ) ^ (S_pos.card * (b * d_deg))) * (1 / 2) := rfl
      _ ≤ (∏ v ∈ S_pos, D_real v) *
            (∏ v ∈ A, ((1 + (c_wt v : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ)) * D_real v)) :=
        mul_le_mul hS_prod_ge hA_prod_ge (by norm_num)
          (Finset.prod_nonneg fun v _ => (hD_pos v).le)
      _ = (∏ v ∈ A, (1 + (c_wt v : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-(m : ℝ) * σ))) *
            (∏ v ∈ T, D_real v) := by
        rw [Finset.prod_mul_distrib, hT_split, Finset.prod_union hdisj_SA]
        ring
      _ ≤ ((U_finset.card : ℝ) * ∑' d : DiscToricSpace ω S hS, g₀ d) *
            (∏ v ∈ T, D_real v) :=
        mul_le_mul_of_nonneg_right htsum_ge (Finset.prod_nonneg fun v _ => (hD_pos v).le)
  -- Finally, pass to the limit `σ_n = 1 / m + 1 / (n + 1) → 1 / m`:
  obtain ⟨hreg_diff, _⟩ := differentiableOn_and_bounded_globalRegEuler ω hm S hS hS_fin
  have hs0_in_reg : (1 - 1 / (2 * ((m : ℝ) + 1))) / (m : ℝ) < s_0.re := by
    dsimp only [s_0]
    rw [Complex.ofReal_re]
    refine div_lt_div_of_pos_right ?_ hm_pos
    have : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    linarith
  have hcont_sum : ContinuousAt
      (fun z : ℂ => ∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin z χ) s_0 := by
    refine tendsto_finsetSum U_finset fun χ _ => ?_
    exact ((hreg_diff χ).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0_in_reg)).continuousAt
  let σ_seq (n : ℕ) : ℝ := 1 / (m : ℝ) + ((n : ℝ) + 1)⁻¹
  have hσ_gt : ∀ n : ℕ, 1 / (m : ℝ) < σ_seq n := fun n => by
    dsimp only [σ_seq]
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hseq_tend : Tendsto (fun n : ℕ => (σ_seq n : ℂ)) atTop (𝓝 s_0) := by
    have h1 : Tendsto σ_seq atTop (𝓝 (1 / (m : ℝ))) := by
      simpa [σ_seq] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    exact (Complex.continuous_ofReal.tendsto (1 / (m : ℝ))).comp h1
  have hval_tend := hcont_sum.tendsto.comp hseq_tend
  have him_lim : (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin s_0 χ).im = 0 := by
    have ht := (Complex.continuous_im.tendsto _).comp hval_tend
    have h0n : (fun n : ℕ => (∑ χ ∈ U_finset,
        globalRegEuler ω m S hS hS_fin (σ_seq n : ℂ) χ).im) = fun _ => (0 : ℝ) :=
      funext fun n => (hreal_ge (hσ_gt n)).1
    change Tendsto (fun n : ℕ => (∑ χ ∈ U_finset,
        globalRegEuler ω m S hS hS_fin (σ_seq n : ℂ) χ).im) atTop
      (𝓝 ((∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin s_0 χ).im)) at ht
    rw [h0n] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hre_ge : c_pos ≤ (∑ χ ∈ U_finset, globalRegEuler ω m S hS hS_fin s_0 χ).re := by
    have ht := (Complex.continuous_re.tendsto _).comp hval_tend
    exact ge_of_tendsto ht (Eventually.of_forall fun n => (hreal_ge (hσ_gt n)).2)
  exact ⟨him_lim, lt_of_lt_of_le hc_pos hre_ge⟩

/-- Master analytic regularization theorem for the weak Campana height zeta function on the
Galois norm torus `TorusPoint K E`:
produces the pole-removed holomorphic continuation `F_reg` on `{s : ℂ | σ_dom < s.re}` past
`Re(s) = 1 / m`, its strictly positive real value at `s = 1 / m`, its identity
`F_reg s = ((m : ℂ) * s - 1) ^ b * ∑'_P H(P)^{-s}` (with `b = orbitExponent Gal(E/K) m`) on the
half-plane `Re(s) ≥ 3 |Gal(E/K)| + 1`, and the `(1 + |Im(s)|)^{1/4}` growth bound for the
meromorphic quotient `‖F_reg s / ((m : ℂ) * s - 1) ^ b‖` on the pole-punctured vertical strip
`(1 - η) / m ≤ Re(s) ≤ 3 |Gal(E/K)| + 1` with `η ≤ ‖(m : ℂ) * s - 1‖`. -/
theorem campana_zeta_meromorphic_regularization [DecidableEq Gal(E/K)]
    (hd : 2 ≤ Module.finrank K E)
    (ω : Module.Basis ι K E) {m : ℕ} (hm : 2 ≤ m) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    let b : ℕ := orbitExponent Gal(E/K) m
    let σ_1 : ℝ := 3 * (Fintype.card Gal(E/K) : ℝ) + 1
    ∃ (F_reg : ℂ → ℂ) (η σ_dom C_Z : ℝ),
      0 < η ∧ η < 1 / 2 ∧
      0 < σ_dom ∧ σ_dom < (1 - η) / (m : ℝ) ∧
      (1 - η) / (m : ℝ) < 1 / (m : ℝ) ∧ 1 / (m : ℝ) < σ_1 ∧
      0 < C_Z ∧
      DifferentiableOn ℂ F_reg {s : ℂ | σ_dom < s.re} ∧
      (F_reg ((1 / (m : ℝ) : ℝ) : ℂ)).im = 0 ∧
      0 < (F_reg ((1 / (m : ℝ) : ℝ) : ℂ)).re ∧
      (∀ {s : ℂ}, σ_1 ≤ s.re →
        Summable (fun P : TorusPoint K E =>
          if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0) ∧
        F_reg s =
          ((m : ℂ) * s - 1) ^ b *
            ∑' P : TorusPoint K E,
              if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0) ∧
      (∀ {s : ℂ}, (1 - η) / (m : ℝ) ≤ s.re → s.re ≤ σ_1 → η ≤ ‖(m : ℂ) * s - 1‖ →
        ‖F_reg s / ((m : ℂ) * s - 1) ^ b‖ ≤
          C_Z * (1 + |s.im|) ^ (1 / 4 : ℝ)) := by
  obtain ⟨η, σ_dom, C_Z, hη0, hη2, hdom0, hdom_lt, h0_lt, hinvm_lt, hCZ,
    hdiff, hpoiss, hbound⟩ :=
    holomorphic_and_poisson_and_bound_campanaRegZeta hd ω hm S hS hS_fin
  obtain ⟨him, hpos⟩ :=
    campanaRegZeta_real_pos_at_inv_m hd ω hm S hS hS_fin
  exact ⟨campanaRegZeta ω m S hS hS_fin, η, σ_dom, C_Z,
    hη0, hη2, hdom0, hdom_lt, h0_lt, hinvm_lt, hCZ,
    hdiff, him, hpos, hpoiss, hbound⟩

end MeromorphicContinuationAndPositivity

end TruthMines.Results.NormFormCampanaManin
