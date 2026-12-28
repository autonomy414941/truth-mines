module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.Results.AnisotropicToricMPoints.AnisotropicTorusAdeles

/-!
# Simplicial `H_v`-Cone Decomposition, Hoffmann's Identity, and Archimedean Lattice Decay

For a smooth complete `Gal(E/K)`-equivariant toric compactification `X_Σ` of a `K`-anisotropic
algebraic torus `T` with nef log-anticanonical support function `ϕ_{Σ, m}`, this module evaluates
and bounds the archimedean Laplace-Fourier transforms on `ArchToricSpace Σ = ∏_{v ∣ ∞_K} (N_ℝ)^{H_v}`:

1. **Simplicial `H_v`-cone decomposition (`[BT95, Lemma 2.3.2]`)**:
   At each archimedean place `v : InfinitePlace K` with stabilizer `H_v ≤ Gal(E/K)` of
   `chosenInfAbove K E v`, every `y ∈ (N_ℝ)^{H_v}` expands uniquely on the support face of `Σ` as a
   strictly positive linear combination of `H_v`-orbit cocharacter sums `w_O = ∑_{i ∈ O} u_i`.
   Non-maximal `H_v`-admissible faces span proper `ℝ`-subspaces of Haar measure `0`, whereas maximal
   `H_v`-admissible faces `F ∈ maxArchFaces Σ v` partition `(N_ℝ)^{H_v}` up to measure `0` into
   pairwise-disjoint open simplicial cones isomorphic to `(0, ∞)^{d_v}`, yielding an exact rational
   sum-of-products formula for `archFiberTransform Σ m v s ℓ_v`, holomorphicity on `0 < Re(s)`, and
   strict positivity at `(s, ℓ) = (1, 0)`.
2. **Translation-invariance proof of Hoffmann's identity (`[BT95, Prop. 2.3.3]`)**:
   Differentiating `archFiberTransform` along Haar translations `y ↦ y + h • u` via subadditivity
   (`IsLogAnticanonicalNef Σ m`) and Dominated Convergence expresses `(2π i ℓ_v(u)) Ĥ_v(s, ℓ_v)` as
   `-s` times a linear combination of the same rational cone products, giving an extra overall decay
   factor `(1 + |s.im|) / (1 + |s.im| + ‖ℓ_v‖_1)` across every vertical strip `0 < σ_lo ≤ Re(s) ≤ σ_hi`.
3. **Uniform vertical-strip weighted summability over `SphericalToricChar Σ`**:
   Combining the `(1 + 1 / D_max)`-power coordinate decay on each maximal face tuple with unit-cube
   comparison against `sphericalCharCoord` and `finite_ker_sphericalCharCoord` proves uniform
   `(1 + |s.im|)^{|Ω_K^∞| + 1}` vertical-strip summability weighted by
   `(2 + |s.im| + archLinNorm Σ χ.lin)^θ`.
-/

open Filter Finset Function MeasureTheory NumberField Set
open scoped Classical BigOperators Topology ENNReal
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.AnisotropicToricMPoints

/-! ## 1. Abstract Calculus, Positive-Orthant Laplace Integrals, and Unit-Cube Lattice Comparison -/

section AbstractAnalyticHelpers

private lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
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

private lemma norm_cexp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hzc0 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • z ^ n) (NormedSpace.exp z) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (𝔸 := ℂ) z
  have hzc : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    refine hzc0.congr_fun fun n => ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  have hzr0 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ‖z‖ ^ n) (NormedSpace.exp ‖z‖) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) ‖z‖
  have hzr : HasSum (fun n : ℕ => ‖z‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    refine hzr0.congr_fun fun n => ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  have htail : HasSum (fun s : ℕ => z ^ (s + 1) / ((s + 1).factorial : ℂ))
      (Complex.exp z - ∑ r ∈ Finset.range 1, z ^ r / (r.factorial : ℂ)) :=
    (hasSum_nat_add_iff' 1).mpr hzc
  have hr1 : (∑ r ∈ Finset.range 1, z ^ r / (r.factorial : ℂ)) = 1 := by simp
  rw [hr1] at htail
  have hnorm_sum : Summable (fun s : ℕ => ‖z ^ (s + 1) / ((s + 1).factorial : ℂ)‖) :=
    htail.summable.norm
  rw [← htail.tsum_eq]
  calc
    ‖∑' s : ℕ, z ^ (s + 1) / ((s + 1).factorial : ℂ)‖
      ≤ ∑' s : ℕ, ‖z ^ (s + 1) / ((s + 1).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' s : ℕ, ‖z‖ * (‖z‖ ^ s / (s.factorial : ℝ)) := by
        refine hnorm_sum.tsum_le_tsum (fun s => ?_) (hzr.summable.mul_left _)
        rw [norm_div, norm_pow, Complex.norm_natCast, pow_succ]
        have hfac_le : (s.factorial : ℝ) ≤ ((s + 1).factorial : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left s.factorial (Nat.succ_pos s)
        have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
        calc
          ‖z‖ ^ s * ‖z‖ / ((s + 1).factorial : ℝ)
            ≤ ‖z‖ ^ s * ‖z‖ / (s.factorial : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le
          _ = ‖z‖ * (‖z‖ ^ s / (s.factorial : ℝ)) := by ring
    _ = ‖z‖ * Real.exp ‖z‖ := by
        rw [tsum_mul_left, hzr.tsum_eq]

private lemma integral_real_one_add_abs_rpow {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + η))) volume ∧
      (∫ t : ℝ, (1 + |t|) ^ (-(1 + η))) ≤ 2 / η + 1 := by
  let f (t : ℝ) : ℝ := (1 + |t|) ^ (-(1 + η))
  let F_pos (t : ℝ) : ℝ := -η⁻¹ * (1 + t) ^ (-η)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F_pos ((1 + t) ^ (-(1 + η))) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hd2 := (hd1.rpow_const (p := -η) (Or.inl h1.ne')).const_mul (-η⁻¹)
    convert hd2 using 1
    have hsub : -η - 1 = -(1 + η) := by ring
    rw [hsub]
    field_simp [hη.ne']
  have htend : Tendsto F_pos atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 + x) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h2 : Tendsto (fun x : ℝ => (1 + x) ^ (-η)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hη).comp h1
    simpa [F_pos] using h2.const_mul (-η⁻¹)
  have hint_pos : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(1 + η))) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg
      (hderiv 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).continuousAt.continuousWithinAt
      (fun t ht => hderiv t (Set.mem_Ici_of_Ioi ht))
      (fun t ht => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _)
      htend
  have hval_pos : (∫ t : ℝ in Set.Ioi 0, (1 + t) ^ (-(1 + η))) = η⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_pos htend]
    dsimp only [F_pos]
    simp
  have hint_Ioi : IntegrableOn f (Set.Ioi 0) volume := by
    refine hint_pos.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only [f]
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  have hval_Ioi : (∫ t : ℝ in Set.Ioi 0, f t) = η⁻¹ := by
    rw [← hval_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    dsimp only [f]
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  have hint_Iic : IntegrableOn f (Set.Iic 0) volume := by
    have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by
      ext t; simp [MeasurableEquiv.neg]
    have hint_Ici : IntegrableOn f (Set.Ici 0) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
    have hcomp : f ∘ (MeasurableEquiv.neg ℝ) = f := by
      funext t
      change (1 + |-t|) ^ (-(1 + η)) = (1 + |t|) ^ (-(1 + η))
      rw [abs_neg]
    have h1 : IntegrableOn (f ∘ MeasurableEquiv.neg ℝ) ((MeasurableEquiv.neg ℝ) ⁻¹' Set.Ici 0)
        volume :=
      (hneg_mp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_Ici
    rwa [hcomp, hpre] at h1
  have hval_Iic : (∫ t : ℝ in Set.Iic 0, f t) = η⁻¹ := by
    have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by
      ext t; simp [MeasurableEquiv.neg]
    have hcomp_f : f ∘ (MeasurableEquiv.neg ℝ) = f := by
      funext t
      change (1 + |-t|) ^ (-(1 + η)) = (1 + |t|) ^ (-(1 + η))
      rw [abs_neg]
    have hcomp : (∫ t : ℝ in Set.Iic 0, f t) = ∫ u : ℝ in Set.Ici 0, f u := by
      have h1 := hneg_mp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        f (Set.Ici 0)
      change (∫ x in (MeasurableEquiv.neg ℝ) ⁻¹' Set.Ici 0, (f ∘ MeasurableEquiv.neg ℝ) x) = _ at h1
      rwa [hcomp_f, hpre] at h1
    rw [hcomp, integral_Ici_eq_integral_Ioi, hval_Ioi]
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) := Set.Iic_disjoint_Ioi le_rfl
  have hint_all : Integrable f volume := by
    rw [← integrableOn_univ, ← hunion]
    exact hint_Iic.union hint_Ioi
  refine ⟨hint_all, ?_⟩
  have hval_all : (∫ t : ℝ, f t) = 2 / η := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj measurableSet_Ioi hint_Iic hint_Ioi,
      hval_Iic, hval_Ioi]
    ring
  linarith

private instance instIsAddHaarMeasurePiReal {ι : Type*} [Fintype ι] :
    (Measure.pi fun _ : ι => (volume : Measure ℝ)).IsAddHaarMeasure := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι => (volume : Measure ℝ)
  have : μ.IsAddLeftInvariant := by unfold μ; infer_instance
  let B : Set (ι → ℝ) := Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hB_nhds : B ∈ 𝓝 (0 : ι → ℝ) := by
    rw [nhds_pi]
    exact Filter.pi_mem_pi Set.finite_univ fun _ _ => Icc_mem_nhds (by norm_num) (by norm_num)
  have hB_int : (interior B).Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr hB_nhds⟩
  have hB_vol : μ B = ∏ _i : ι, (2 : ℝ≥0∞) := by
    dsimp only [μ, B]
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun _ _ => ?_
    rw [Real.volume_Icc]; norm_num
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ B hB_cpt hB_int
    (by rw [hB_vol]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num)
    (by rw [hB_vol]; exact ENNReal.prod_ne_top fun _ _ => by norm_num)

private def basisCoordAddHomeo {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) : (ι → ℝ) ≃ₜ+ V :=
  let L : (ι → ℝ) ≃ₗ[ℝ] V := b.equivFun.symm
  let h : (ι → ℝ) ≃ₜ V :=
    { toFun := L
      invFun := L.symm
      left_inv := L.left_inv
      right_inv := L.right_inv
      continuous_toFun := (L : (ι → ℝ) →ₗ[ℝ] V).continuous_of_finiteDimensional
      continuous_invFun := (L.symm : V →ₗ[ℝ] (ι → ℝ)).continuous_of_finiteDimensional }
  { L.toAddEquiv, h with }

private def basisHaarJacobian {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ V) : ℝ :=
  have : (Measure.map (basisCoordAddHomeo b)
      (Measure.pi fun _ : ι => (volume : Measure ℝ))).IsAddHaarMeasure :=
    (basisCoordAddHomeo b).isAddHaarMeasure_map (Measure.pi fun _ : ι => (volume : Measure ℝ))
  (Measure.addHaarScalarFactor μ
    (Measure.map (basisCoordAddHomeo b)
      (Measure.pi fun _ : ι => (volume : Measure ℝ))) : ℝ)

private lemma basisHaarJacobian_pos {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ V) :
    0 < basisHaarJacobian μ b := by
  unfold basisHaarJacobian
  have : (Measure.map (basisCoordAddHomeo b)
      (Measure.pi fun _ : ι => (volume : Measure ℝ))).IsAddHaarMeasure :=
    (basisCoordAddHomeo b).isAddHaarMeasure_map (Measure.pi fun _ : ι => (volume : Measure ℝ))
  exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ
    (Measure.map (basisCoordAddHomeo b) (Measure.pi fun _ : ι => (volume : Measure ℝ)))

private lemma abstract_basis_posOrth_laplace {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ V) :
    let C_open : Set V := {y : V | ∀ i : ι, 0 < b.repr y i}
    IsOpen C_open ∧
    ∀ (z : ι → ℂ), (∀ i : ι, 0 < (z i).re) →
      let g (y : V) : ℂ := Complex.exp (-∑ i : ι, z i * (b.repr y i : ℂ))
      IntegrableOn g C_open μ ∧
        (∫ y in C_open, g y ∂μ) =
          (basisHaarJacobian μ b : ℂ) * ∏ i : ι, (z i)⁻¹ := by
  intro C_open
  let e_add := basisCoordAddHomeo b
  let μ_pi : Measure (ι → ℝ) := Measure.pi fun _ : ι => (volume : Measure ℝ)
  have : (Measure.map e_add μ_pi).IsAddHaarMeasure := e_add.isAddHaarMeasure_map μ_pi
  have hC_pre : C_open = e_add.symm ⁻¹' (Set.univ.pi fun _ : ι => Set.Ioi (0 : ℝ)) := by
    ext y
    simp only [C_open, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi]
    rfl
  have hC_open : IsOpen C_open := by
    rw [hC_pre]
    exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).preimage e_add.symm.continuous
  refine ⟨hC_open, fun z hz => ?_⟩
  intro g
  let g_i (i : ι) (t : ℝ) : ℂ :=
    if 0 < t then Complex.exp (-z i * (t : ℂ)) else 0
  have hgi_int (i : ι) : Integrable (g_i i) volume ∧ (∫ t : ℝ, g_i i t) = (z i)⁻¹ := by
    have hioi := integral_Ioi_cexp_neg_mul (hz i)
    have heq : g_i i = (Set.Ioi (0 : ℝ)).indicator
        (fun t : ℝ => Complex.exp (-z i * (t : ℂ))) := by
      funext t
      simp only [g_i, Set.indicator_apply, Set.mem_Ioi]
    rw [heq, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi]
    exact hioi
  let G_pi (c : ι → ℝ) : ℂ := ∏ i : ι, g_i i (c i)
  have hG_int : Integrable G_pi μ_pi :=
    Integrable.fintype_prod_dep (f := g_i) (μ := fun _ => volume) fun i => (hgi_int i).1
  have hG_val : (∫ c : ι → ℝ, G_pi c ∂μ_pi) = ∏ i : ι, (z i)⁻¹ := by
    dsimp only [μ_pi, G_pi]
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun i _ => (hgi_int i).2
  have hcomp_eq : (C_open.indicator g) ∘ e_add = G_pi := by
    funext c
    dsimp only [Function.comp_apply]
    have hrepr : b.repr (e_add c) = Finsupp.equivFunOnFinite.symm c := by
      change b.repr (b.equivFun.symm c) = _
      ext i
      exact congrFun (b.equivFun.apply_symm_apply c) i
    have hrepr_apply (i : ι) : b.repr (e_add c) i = c i := by
      rw [hrepr]; rfl
    by_cases hc : ∀ i : ι, 0 < c i
    · have hmem : e_add c ∈ C_open := fun i => by rw [hrepr_apply i]; exact hc i
      rw [Set.indicator_of_mem hmem]
      dsimp only [g, G_pi, g_i]
      simp_rw [hrepr_apply]
      have hite : (∏ i : ι, (if 0 < c i then Complex.exp (-z i * (c i : ℂ)) else 0)) =
          ∏ i : ι, Complex.exp (-z i * (c i : ℂ)) :=
        Finset.prod_congr rfl fun i _ => ite_eq_left (hc i)
      rw [hite, ← Complex.exp_sum]
      congr 1
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib]
    · have hnot : e_add c ∉ C_open := fun hm => hc fun i => by
        have := hm i; rwa [hrepr_apply i] at this
      rw [Set.indicator_of_notMem hnot]
      push Not at hc
      obtain ⟨i₀, hi₀⟩ := hc
      dsimp only [G_pi, g_i]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      exact ite_eq_right (not_lt.mpr hi₀)
  have hemb : MeasurableEmbedding e_add := e_add.toHomeomorph.measurableEmbedding
  have hhaar_eq : μ =
      (Measure.addHaarScalarFactor μ (Measure.map e_add μ_pi) : ℝ≥0∞) •
        Measure.map e_add μ_pi :=
    Measure.isAddLeftInvariant_eq_smul μ (Measure.map e_add μ_pi)
  have hint_map : Integrable (C_open.indicator g) (Measure.map e_add μ_pi) := by
    rw [hemb.integrable_map_iff, hcomp_eq]
    exact hG_int
  have hint_μ : Integrable (C_open.indicator g) μ := by
    rw [hhaar_eq]
    exact hint_map.smul_measure ENNReal.coe_ne_top
  refine ⟨(integrable_indicator_iff hC_open.measurableSet).mp hint_μ, ?_⟩
  rw [← integral_indicator hC_open.measurableSet]
  conv_lhs => rw [hhaar_eq]
  rw [integral_smul_measure, hemb.integral_map,
    show (fun x => (C_open.indicator g) (e_add x)) = G_pi from hcomp_eq,
    hG_val, ENNReal.coe_toReal, Complex.real_smul]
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

private lemma abstract_lattice_freq_summable {r : ℕ} {Idx : Type*} [Fintype Idx]
    (freqEquiv : (Fin r → ℝ) ≃ₗ[ℝ] (Idx → ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ shift : Idx → ℝ,
        let F (z : Fin r → ℤ) : ℝ :=
          ∏ idx : Idx,
            (1 + |shift idx + freqEquiv (fun k => (z k : ℝ)) idx|) ^ (-(1 + η))
        Summable F ∧ (∑' z : Fin r → ℤ, F z) ≤ C := by
  classical
  let μ_r : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r => (volume : Measure ℝ)
  let μ_idx : Measure (Idx → ℝ) := Measure.pi fun _ : Idx => (volume : Measure ℝ)
  let e_homeo : (Fin r → ℝ) ≃ₜ (Idx → ℝ) :=
    { toFun := freqEquiv
      invFun := freqEquiv.symm
      left_inv := freqEquiv.left_inv
      right_inv := freqEquiv.right_inv
      continuous_toFun :=
        (freqEquiv : (Fin r → ℝ) →ₗ[ℝ] (Idx → ℝ)).continuous_of_finiteDimensional
      continuous_invFun :=
        (freqEquiv.symm : (Idx → ℝ) →ₗ[ℝ] (Fin r → ℝ)).continuous_of_finiteDimensional }
  let e_add : (Fin r → ℝ) ≃ₜ+ (Idx → ℝ) := { freqEquiv.toAddEquiv, e_homeo with }
  have hemb : MeasurableEmbedding e_add := e_homeo.measurableEmbedding
  have : (Measure.map e_add μ_r).IsAddHaarMeasure := e_add.isAddHaarMeasure_map μ_r
  let c_haar : NNReal := Measure.addHaarScalarFactor (Measure.map e_add μ_r) μ_idx
  have hc_haar_pos : 0 < (c_haar : ℝ) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Measure.map e_add μ_r) μ_idx
  have hmap_eq : Measure.map e_add μ_r = (c_haar : ℝ≥0∞) • μ_idx :=
    Measure.isAddLeftInvariant_eq_smul (Measure.map e_add μ_r) μ_idx
  let M_freq : ℝ := 1 + ∑ k : Fin r, ∑ idx : Idx, |freqEquiv (Pi.single k 1) idx|
  have hM_ge1 : 1 ≤ M_freq := by
    dsimp only [M_freq]
    have hnn : (0 : ℝ) ≤ ∑ k : Fin r, ∑ idx : Idx, |freqEquiv (Pi.single k 1) idx| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let C_shift : ℝ := ((1 + M_freq) ^ (1 + η)) ^ Fintype.card Idx
  have hCshift_pos : 0 < C_shift := by positivity
  let C_tot : ℝ := C_shift * (c_haar : ℝ) * ((2 / η + 1) ^ Fintype.card Idx)
  have hCtot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hCtot_pos, fun shift => ?_⟩
  intro F
  have hF_nn (z : Fin r → ℤ) : 0 ≤ F z :=
    Finset.prod_nonneg fun idx _ =>
      Real.rpow_nonneg (by linarith [abs_nonneg (shift idx + freqEquiv (fun k => (z k : ℝ)) idx)]) _
  -- Product integral on Idx → ℝ:
  have h1d := integral_real_one_add_abs_rpow hη
  let g_idx (idx : Idx) (t : ℝ) : ℝ := (1 + |shift idx + t|) ^ (-(1 + η))
  have hg_idx (idx : Idx) : Integrable (g_idx idx) volume ∧
      (∫ t : ℝ, g_idx idx t) ≤ 2 / η + 1 := by
    have hmp : MeasurePreserving (MeasurableEquiv.addLeft (shift idx)) volume volume :=
      measurePreserving_add_left volume (shift idx)
    have hcomp : g_idx idx = (fun u : ℝ => (1 + |u|) ^ (-(1 + η))) ∘
        MeasurableEquiv.addLeft (shift idx) := rfl
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact (hmp.integrable_comp_emb (MeasurableEquiv.addLeft (shift idx)).measurableEmbedding).mpr
        h1d.1
    · dsimp only [g_idx]
      rw [integral_add_left_eq_self (fun u : ℝ => (1 + |u|) ^ (-(1 + η))) (shift idx)]
      exact h1d.2
  let G_idx (w : Idx → ℝ) : ℝ := ∏ idx : Idx, g_idx idx (w idx)
  have hGidx_int : Integrable G_idx μ_idx :=
    Integrable.fintype_prod_dep (f := g_idx) (μ := fun _ => volume) fun idx => (hg_idx idx).1
  have hGidx_le : (∫ w : Idx → ℝ, G_idx w ∂μ_idx) ≤ (2 / η + 1) ^ Fintype.card Idx := by
    dsimp only [μ_idx, G_idx]
    rw [integral_fintype_prod_eq_prod]
    calc
      (∏ idx : Idx, ∫ t : ℝ, g_idx idx t)
        ≤ ∏ _idx : Idx, (2 / η + 1) :=
          finset_prod_le_prod_real Finset.univ _ _
            (fun idx _ => integral_nonneg fun t =>
              Real.rpow_nonneg (by linarith [abs_nonneg (shift idx + t)]) _)
            (fun idx _ => (hg_idx idx).2)
      _ = (2 / η + 1) ^ Fintype.card Idx := by rw [Finset.prod_const, Finset.card_univ]
  let contFunc (ξ : Fin r → ℝ) : ℝ := G_idx (e_add ξ)
  have hcont_nn (ξ : Fin r → ℝ) : 0 ≤ contFunc ξ :=
    Finset.prod_nonneg fun idx _ =>
      Real.rpow_nonneg (by linarith [abs_nonneg (shift idx + e_add ξ idx)]) _
  have hcont_int : Integrable contFunc μ_r := by
    change Integrable (G_idx ∘ e_add) μ_r
    rw [← hemb.integrable_map_iff, hmap_eq]
    exact hGidx_int.smul_measure ENNReal.coe_ne_top
  have hcont_val_le : (∫ ξ : Fin r → ℝ, contFunc ξ ∂μ_r) ≤
      (c_haar : ℝ) * ((2 / η + 1) ^ Fintype.card Idx) := by
    have heq : (∫ ξ : Fin r → ℝ, contFunc ξ ∂μ_r) =
        (c_haar : ℝ) * ∫ w : Idx → ℝ, G_idx w ∂μ_idx := by
      change (∫ ξ : Fin r → ℝ, G_idx (e_add ξ) ∂μ_r) = _
      rw [← hemb.integral_map G_idx, hmap_eq, integral_smul_measure,
        ENNReal.coe_toReal, smul_eq_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hGidx_le hc_haar_pos.le
  -- Unit cubes in Fin r → ℝ:
  let cube (z : Fin r → ℤ) : Set (Fin r → ℝ) :=
    Set.univ.pi fun k : Fin r => Set.Ico (z k : ℝ) ((z k : ℝ) + 1)
  have hcube_meas (z : Fin r → ℤ) : MeasurableSet (cube z) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcube_fin (z : Fin r → ℤ) : μ_r (cube z) = 1 := by
    dsimp only [μ_r, cube]
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]
  have hcube_disj : Pairwise (Disjoint on cube) := by
    intro z₁ z₂ hne
    refine Set.disjoint_left.mpr fun ξ h1 h2 => hne ?_
    funext k
    exact (Int.floor_eq_iff.mpr (h1 k (Set.mem_univ _))).symm.trans
      (Int.floor_eq_iff.mpr (h2 k (Set.mem_univ _)))
  have hfreq_diff (z : Fin r → ℤ) (ξ : Fin r → ℝ) (hξ : ξ ∈ cube z) (idx : Idx) :
      |freqEquiv ξ idx - freqEquiv (fun k => (z k : ℝ)) idx| ≤ M_freq := by
    have hsub_decomp : ξ - (fun k => (z k : ℝ)) =
        ∑ k : Fin r, (ξ k - (z k : ℝ)) • Pi.single k (1 : ℝ) := by
      funext k
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj.symm, mul_zero])
        (fun h => (h (Finset.mem_univ k)).elim), Pi.single_eq_same, mul_one]
    have hmap : freqEquiv ξ idx - freqEquiv (fun k => (z k : ℝ)) idx =
        freqEquiv (ξ - fun k => (z k : ℝ)) idx := by
      rw [map_sub]; rfl
    rw [hmap, hsub_decomp, map_sum]
    simp only [Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ k : Fin r, |freqEquiv ((ξ k - (z k : ℝ)) • Pi.single k 1) idx|)
        = ∑ k : Fin r, |ξ k - (z k : ℝ)| * |freqEquiv (Pi.single k 1) idx| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      _ ≤ ∑ k : Fin r, 1 * |freqEquiv (Pi.single k 1) idx| := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hk := hξ k (Set.mem_univ _)
          rw [Set.mem_Ico] at hk
          rw [abs_of_nonneg (by linarith [hk.1])]
          linarith [hk.2]
      _ ≤ M_freq := by
          dsimp only [M_freq]
          have hle : (∑ k : Fin r, 1 * |freqEquiv (Pi.single k 1) idx|) ≤
              ∑ k : Fin r, ∑ idx' : Idx, |freqEquiv (Pi.single k 1) idx'| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [one_mul]
            exact Finset.single_le_sum
              (f := fun idx' : Idx => |freqEquiv (Pi.single k 1) idx'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ idx)
          linarith
  have hpoint_cube (z : Fin r → ℤ) :
      F z ≤ C_shift * ∫ ξ in cube z, contFunc ξ ∂μ_r := by
    have hpw : ∀ ξ ∈ cube z, F z ≤ C_shift * contFunc ξ := by
      intro ξ hξ
      have hfac (idx : Idx) :
          (1 + |shift idx + freqEquiv (fun k => (z k : ℝ)) idx|) ^ (-(1 + η)) ≤
            ((1 + M_freq) ^ (1 + η)) *
              (1 + |shift idx + freqEquiv ξ idx|) ^ (-(1 + η)) := by
        have hd := hfreq_diff z ξ hξ idx
        have htri : 1 + |shift idx + freqEquiv ξ idx| ≤
            (1 + M_freq) * (1 + |shift idx + freqEquiv (fun k => (z k : ℝ)) idx|) := by
          have h1 := abs_sub_le (shift idx + freqEquiv ξ idx)
            (shift idx + freqEquiv (fun k => (z k : ℝ)) idx) 0
          simp only [sub_zero] at h1
          have h2 : |(shift idx + freqEquiv ξ idx) -
              (shift idx + freqEquiv (fun k => (z k : ℝ)) idx)| =
              |freqEquiv ξ idx - freqEquiv (fun k => (z k : ℝ)) idx| := by
            congr 1; ring
          rw [h2] at h1
          have hA_nn := abs_nonneg (shift idx + freqEquiv (fun k => (z k : ℝ)) idx)
          nlinarith
        have hpos_ξ : 0 < 1 + |shift idx + freqEquiv ξ idx| :=
          by linarith [abs_nonneg (shift idx + freqEquiv ξ idx)]
        have hpos_z : 0 < 1 + |shift idx + freqEquiv (fun k => (z k : ℝ)) idx| :=
          by linarith [abs_nonneg (shift idx + freqEquiv (fun k => (z k : ℝ)) idx)]
        have hexp_pos : 0 < 1 + η := by linarith
        have hrpow_le : (1 + |shift idx + freqEquiv ξ idx|) ^ (1 + η) ≤
            ((1 + M_freq) ^ (1 + η)) *
              (1 + |shift idx + freqEquiv (fun k => (z k : ℝ)) idx|) ^ (1 + η) :=
          (Real.rpow_le_rpow hpos_ξ.le htri hexp_pos.le).trans_eq
            (Real.mul_rpow (by linarith) hpos_z.le)
        rw [Real.rpow_neg hpos_z.le, Real.rpow_neg hpos_ξ.le]
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos hpos_ξ _) hrpow_le
        rw [mul_inv, mul_comm ((1 + M_freq) ^ (1 + η))⁻¹ _] at hinv
        have hM_pos : 0 < (1 + M_freq) ^ (1 + η) := Real.rpow_pos_of_pos (by linarith) _
        have hinv2 := (mul_inv_le_iff₀ hM_pos).mp hinv
        rwa [mul_comm] at hinv2
      have hprod_le :
          F z ≤ (∏ _idx : Idx, ((1 + M_freq) ^ (1 + η))) * contFunc ξ := by
        dsimp only [F, contFunc, G_idx, g_idx]
        rw [← Finset.prod_mul_distrib]
        exact finset_prod_le_prod_real Finset.univ _ _
          (fun idx _ => Real.rpow_nonneg
            (by linarith [abs_nonneg (shift idx + freqEquiv (fun k => (z k : ℝ)) idx)]) _)
          (fun idx _ => hfac idx)
      refine hprod_le.trans_eq ?_
      dsimp only [C_shift]
      rw [Finset.prod_const, Finset.card_univ]
    have hint_c : IntegrableOn (fun _ : Fin r → ℝ => F z) (cube z) μ_r := by
      have : IsFiniteMeasure (μ_r.restrict (cube z)) :=
        ⟨by rw [Measure.restrict_apply_univ, hcube_fin z]; exact ENNReal.one_lt_top⟩
      exact integrable_const (F z)
    have hvol1 : μ_r.real (cube z) = 1 := by
      simp [Measure.real, hcube_fin z]
    calc
      F z = (μ_r.real (cube z)) * F z := by rw [hvol1, one_mul]
      _ = ∫ _ξ in cube z, F z ∂μ_r := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ξ in cube z, C_shift * contFunc ξ ∂μ_r :=
        setIntegral_mono_on hint_c ((hcont_int.const_mul C_shift).integrableOn) (hcube_meas z) hpw
      _ = C_shift * ∫ ξ in cube z, contFunc ξ ∂μ_r := integral_const_mul _ _
  have hfinset (A : Finset (Fin r → ℤ)) : ∑ z ∈ A, F z ≤ C_tot := by
    calc
      ∑ z ∈ A, F z ≤ ∑ z ∈ A, C_shift * ∫ ξ in cube z, contFunc ξ ∂μ_r :=
        Finset.sum_le_sum fun z _ => hpoint_cube z
      _ = C_shift * ∑ z ∈ A, ∫ ξ in cube z, contFunc ξ ∂μ_r := (Finset.mul_sum _ _ _).symm
      _ = C_shift * ∫ ξ in (⋃ z ∈ A, cube z), contFunc ξ ∂μ_r := by
        congr 1
        symm
        exact integral_biUnion_finset A (fun z _ => hcube_meas z)
          (fun z₁ _ z₂ _ hne => hcube_disj hne) (fun _ _ => hcont_int.integrableOn)
      _ ≤ C_shift * ∫ ξ : Fin r → ℝ, contFunc ξ ∂μ_r := by
        refine mul_le_mul_of_nonneg_left ?_ hCshift_pos.le
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set hcont_int.integrableOn (.of_forall hcont_nn)
          (Set.subset_univ _).eventuallyLE
      _ ≤ C_shift * ((c_haar : ℝ) * ((2 / η + 1) ^ Fintype.card Idx)) :=
        mul_le_mul_of_nonneg_left hcont_val_le hCshift_pos.le
      _ = C_tot := by dsimp only [C_tot]; ring
  have hsum : Summable F := summable_of_sum_le hF_nn hfinset
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfinset⟩

end AbstractAnalyticHelpers

/-! ## 2. Simplicial `H_v`-Cone Decomposition and Closed-Form Rational Cone Formula -/

section SimplicialArchimedeanCones

private instance isAddHaarMeasure_archFiberHaar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) :
    (archFiberHaar fan v).IsAddHaarMeasure := by
  unfold archFiberHaar
  infer_instance

private def IsArchStab (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : InfinitePlace K) (σ : Gal(E/K)) : Prop :=
  σ • Place.inf (chosenInfAbove K E v) = Place.inf (chosenInfAbove K E v)

private lemma isArchStab_one (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : InfinitePlace K) :
    IsArchStab K E v 1 :=
  one_smul Gal(E/K) (Place.inf (chosenInfAbove K E v))

private lemma isArchStab_mul {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {v : InfinitePlace K} {σ₁ σ₂ : Gal(E/K)}
    (h₁ : IsArchStab K E v σ₁) (h₂ : IsArchStab K E v σ₂) :
    IsArchStab K E v (σ₁ * σ₂) := by
  unfold IsArchStab at h₁ h₂ ⊢
  rw [mul_smul, h₂, h₁]

private lemma isArchStab_inv {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {v : InfinitePlace K} {σ : Gal(E/K)}
    (h : IsArchStab K E v σ) :
    IsArchStab K E v σ⁻¹ := by
  unfold IsArchStab at h ⊢
  exact inv_smul_eq_iff.mpr h.symm

private def archRayOrbit {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) (i : R) : Finset R :=
  Finset.univ.filter fun j : R =>
    ∃ σ : Gal(E/K), IsArchStab K E v σ ∧ fan.rayAct σ i = j

private lemma mem_archRayOrbit_self {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) (i : R) :
    i ∈ archRayOrbit fan v i := by
  rw [archRayOrbit, Finset.mem_filter]
  exact ⟨Finset.mem_univ i, 1, isArchStab_one K E v, by rw [map_one]; rfl⟩

private lemma rayAct_mem_archRayOrbit {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {v : InfinitePlace K} {σ : Gal(E/K)}
    (hσ : IsArchStab K E v σ) {i j : R} (hj : j ∈ archRayOrbit fan v i) :
    fan.rayAct σ j ∈ archRayOrbit fan v i := by
  obtain ⟨_, τ, hτ, rfl⟩ := Finset.mem_filter.mp hj
  rw [archRayOrbit, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, σ * τ, isArchStab_mul hσ hτ, ?_⟩
  rw [map_mul]
  rfl

private lemma archRayOrbit_eq_of_mem {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {v : InfinitePlace K} {i j : R}
    (hj : j ∈ archRayOrbit fan v i) :
    archRayOrbit fan v j = archRayOrbit fan v i := by
  obtain ⟨_, σ, hσ, rfl⟩ := Finset.mem_filter.mp hj
  ext k
  constructor
  · intro hk
    obtain ⟨_, τ, hτ, rfl⟩ := Finset.mem_filter.mp hk
    exact rayAct_mem_archRayOrbit fan hτ (rayAct_mem_archRayOrbit fan hσ (mem_archRayOrbit_self fan v i))
  · intro hk
    obtain ⟨_, τ, hτ, rfl⟩ := Finset.mem_filter.mp hk
    rw [archRayOrbit, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, τ * σ⁻¹, isArchStab_mul hτ (isArchStab_inv hσ), ?_⟩
    rw [map_mul]
    change fan.rayAct τ ((fan.rayAct σ⁻¹ * fan.rayAct σ) i) = fan.rayAct τ i
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl

private def archRayOrbits {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) : Finset (Finset R) :=
  Finset.univ.image (archRayOrbit fan v)

private lemma archRayOrbit_mem_archRayOrbits {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) (i : R) :
    archRayOrbit fan v i ∈ archRayOrbits fan v :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma nonempty_of_mem_archRayOrbits {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {O : Finset R}
    (hO : O ∈ archRayOrbits fan v) :
    O.Nonempty := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hO
  exact ⟨i, mem_archRayOrbit_self fan v i⟩

private lemma archRayOrbit_eq_of_mem_orbit {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {O : Finset R}
    (hO : O ∈ archRayOrbits fan v) {j : R} (hj : j ∈ O) :
    archRayOrbit fan v j = O := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hO
  exact archRayOrbit_eq_of_mem fan hj

private lemma disjoint_of_mem_archRayOrbits {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {O₁ O₂ : Finset R}
    (h₁ : O₁ ∈ archRayOrbits fan v) (h₂ : O₂ ∈ archRayOrbits fan v) (hne : O₁ ≠ O₂) :
    Disjoint O₁ O₂ := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  exact hne ((archRayOrbit_eq_of_mem_orbit h₁ hj₁).symm.trans (archRayOrbit_eq_of_mem_orbit h₂ hj₂))

private def rayConeVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (i : R) : ↥(baseCone fan) → ℝ :=
  coneOfCocharReal fan ((Int.castAddHom ℝ).comp (fan.rayGen i))

private lemma cocharRealOfCone_rayConeVec {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (i : R) (μ : M) :
    cocharRealOfCone fan (rayConeVec fan i) μ = (fan.rayGen i μ : ℝ) := by
  unfold rayConeVec
  rw [cocharRealOfCone_coneOfCocharReal]
  rfl

private lemma cocharRealOfCone_finsetSum {K E M R ι : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (s : Finset ι) (f : ι → (↥(baseCone fan) → ℝ))
    (μ : M) :
    cocharRealOfCone fan (∑ a ∈ s, f a) μ = ∑ a ∈ s, cocharRealOfCone fan (f a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s₀ ha ih =>
    rw [Finset.sum_insert ha, cocharRealOfCone_add, AddMonoidHom.add_apply,
      Finset.sum_insert ha, ih]

private def archOrbitVec {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) (O : Finset R) :
    ↥(ArchToricFiber fan v) :=
  if hO : O ∈ archRayOrbits fan v then
    ⟨∑ i ∈ O, rayConeVec fan i, fun σ hσ μ => by
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hO
      rw [cocharRealOfCone_finsetSum, cocharRealOfCone_finsetSum]
      simp_rw [cocharRealOfCone_rayConeVec]
      have hmap : (archRayOrbit fan v i₀).map (fan.rayAct σ).toEmbedding =
          archRayOrbit fan v i₀ := by
        ext j
        constructor
        · intro hj
          rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
          exact rayAct_mem_archRayOrbit fan hσ hk
        · intro hj
          refine Finset.mem_map.mpr ⟨fan.rayAct σ⁻¹ j,
            rayAct_mem_archRayOrbit fan (isArchStab_inv hσ) hj, ?_⟩
          change ((fan.rayAct σ * fan.rayAct σ⁻¹) j) = j
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
      conv_lhs => rw [← hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (fan.rayGen (fan.rayAct σ i) (ρ σ μ) : ℝ) = (fan.rayGen i μ : ℝ)
      exact_mod_cast fan.rayGen_equivariant σ i μ⟩
  else 0

private lemma archOrbitVec_val_of_mem {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {O : Finset R}
    (hO : O ∈ archRayOrbits fan v) :
    (archOrbitVec fan v O).1 = ∑ i ∈ O, rayConeVec fan i := by
  unfold archOrbitVec
  simp only [hO, ↓reduceDIte]

private def orbitWeight {R : Type*} (m : R → ℕ) (O : Finset R) : ℝ :=
  ∑ i ∈ O, (1 / (m i : ℝ))

private lemma orbitWeight_pos {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i) {O : Finset R} (hO : O ∈ archRayOrbits fan v) :
    0 < orbitWeight m O := by
  unfold orbitWeight
  refine Finset.sum_pos (fun i _ => ?_) (nonempty_of_mem_archRayOrbits hO)
  have hmi : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hm_pos i))
  exact one_div_pos.mpr hmi

private def IsArchAdmissibleFace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) (F : Finset R) : Prop :=
  (∃ τ ∈ fan.maxCones, F ⊆ τ) ∧
    (∀ σ : Gal(E/K), IsArchStab K E v σ → ∀ i ∈ F, fan.rayAct σ i ∈ F)

private def faceOrbits {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) (F : Finset R) :
    Finset (Finset R) :=
  (archRayOrbits fan v).filter fun O => O ⊆ F

private lemma archRayOrbit_mem_faceOrbits {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {F : Finset R}
    (hF : IsArchAdmissibleFace fan v F) {i : R} (hi : i ∈ F) :
    archRayOrbit fan v i ∈ faceOrbits fan v F := by
  rw [faceOrbits, Finset.mem_filter]
  refine ⟨archRayOrbit_mem_archRayOrbits fan v i, fun j hj => ?_⟩
  obtain ⟨_, σ, hσ, rfl⟩ := Finset.mem_filter.mp hj
  exact hF.2 σ hσ i hi

private lemma biUnion_faceOrbits {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {F : Finset R}
    (hF : IsArchAdmissibleFace fan v F) :
    (faceOrbits fan v F).biUnion (fun O => O) = F := by
  ext i
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨O, hO, hiO⟩
    exact (Finset.mem_filter.mp hO).2 hiO
  · intro hi
    exact ⟨archRayOrbit fan v i, archRayOrbit_mem_faceOrbits hF hi, mem_archRayOrbit_self fan v i⟩

private lemma cocharRealOfCone_sum_faceOrbits_dualChar {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {F : Finset R}
    (hF : IsArchAdmissibleFace fan v F)
    {τ : Finset R} (hτ : τ ∈ fan.maxCones) (hFτ : F ⊆ τ)
    (c : Finset R → ℝ) {i : R} (hi : i ∈ τ) :
    cocharRealOfCone fan
        ((∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O).1)
        (fan.dualChar τ hτ i) =
      if i ∈ F then c (archRayOrbit fan v i) else 0 := by
  have hval : (∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O).1 =
      ∑ O ∈ faceOrbits fan v F, c O • (archOrbitVec fan v O).1 := by
    simp
  rw [hval, cocharRealOfCone_finsetSum]
  have hterm : ∀ O ∈ faceOrbits fan v F,
      cocharRealOfCone fan (c O • (archOrbitVec fan v O).1) (fan.dualChar τ hτ i) =
        if i ∈ O then c O else 0 := by
    intro O hO
    obtain ⟨hO_orb, hOF⟩ := Finset.mem_filter.mp hO
    rw [cocharRealOfCone_smul, archOrbitVec_val_of_mem hO_orb, cocharRealOfCone_finsetSum]
    simp_rw [cocharRealOfCone_rayConeVec]
    have hinner : (∑ j ∈ O, (fan.rayGen j (fan.dualChar τ hτ i) : ℝ)) =
        if i ∈ O then 1 else 0 := by
      have hj_eq : ∀ j ∈ O, (fan.rayGen j (fan.dualChar τ hτ i) : ℝ) =
          if i = j then 1 else 0 := by
        intro j hj
        have hjτ : j ∈ τ := hFτ (hOF hj)
        rw [fan.smooth_dual_pairing hτ hi hjτ]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hj_eq]
      by_cases hiO : i ∈ O
      · rw [Finset.sum_eq_single i
          (fun j _ hji => ite_eq_right hji.symm)
          (fun h => (h hiO).elim), ite_eq_left rfl, ite_eq_left hiO]
      · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right fun hij : i = j => hiO (hij.symm ▸ hj)),
          ite_eq_right hiO]
    rw [hinner]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hiF : i ∈ F
  · rw [ite_eq_left hiF]
    have hO_mem : archRayOrbit fan v i ∈ faceOrbits fan v F := archRayOrbit_mem_faceOrbits hF hiF
    rw [Finset.sum_eq_single (archRayOrbit fan v i)]
    · exact ite_eq_left (mem_archRayOrbit_self fan v i)
    · intro O hO hne
      have hdisj := disjoint_of_mem_archRayOrbits
        (Finset.mem_filter.mp hO).1 (archRayOrbit_mem_archRayOrbits fan v i) hne
      have hnot : i ∉ O := Finset.disjoint_right.mp hdisj (mem_archRayOrbit_self fan v i)
      exact ite_eq_right hnot
    · intro h; exact (h hO_mem).elim
  · rw [ite_eq_right hiF]
    refine Finset.sum_eq_zero fun O hO => ?_
    have hnot : i ∉ O := fun hiO => hiF ((Finset.mem_filter.mp hO).2 hiO)
    exact ite_eq_right hnot

private lemma linearIndependent_faceOrbits {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {F : Finset R}
    (hF : IsArchAdmissibleFace fan v F) :
    LinearIndependent ℝ (fun O : ↥(faceOrbits fan v F) => archOrbitVec fan v O.1) := by
  obtain ⟨τ, hτ, hFτ⟩ := hF.1
  refine Fintype.linearIndependent_iff.mpr fun r hr O₀ => ?_
  let c (O : Finset R) : ℝ := if h : O ∈ faceOrbits fan v F then r ⟨O, h⟩ else 0
  have hsum_eq : ∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O = 0 := by
    rw [← Finset.sum_coe_sort (faceOrbits fan v F)]
    refine (Finset.sum_congr rfl fun O _ => ?_).trans hr
    dsimp only [c]
    simp only [O.2, ↓reduceDIte]
  obtain ⟨hO₀_orb, hO₀_F⟩ := Finset.mem_filter.mp O₀.2
  obtain ⟨i₀, hi₀⟩ := nonempty_of_mem_archRayOrbits hO₀_orb
  have hi₀F : i₀ ∈ F := hO₀_F hi₀
  have hi₀τ : i₀ ∈ τ := hFτ hi₀F
  have heval := cocharRealOfCone_sum_faceOrbits_dualChar hF hτ hFτ c hi₀τ
  rw [hsum_eq, Submodule.coe_zero, cocharRealOfCone_zero, AddMonoidHom.zero_apply,
    ite_eq_left hi₀F, archRayOrbit_eq_of_mem_orbit hO₀_orb hi₀] at heval
  dsimp only [c] at heval
  simp only [O₀.2, ↓reduceDIte] at heval
  exact heval.symm

private lemma card_faceOrbits_le_finrank {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {F : Finset R}
    (hF : IsArchAdmissibleFace fan v F) :
    (faceOrbits fan v F).card ≤ Module.finrank ℝ ↥(ArchToricFiber fan v) := by
  have h := (linearIndependent_faceOrbits hF).fintype_card_le_finrank
  rwa [Fintype.card_coe] at h

private lemma archLocalLogHeight_sum_faceOrbits {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {m : R → ℕ} {v : InfinitePlace K} {F : Finset R}
    (hF : IsArchAdmissibleFace fan v F)
    (c : Finset R → ℝ) (hc : ∀ O ∈ faceOrbits fan v F, 0 ≤ c O) :
    archLocalLogHeight fan m (∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O) =
      ∑ O ∈ faceOrbits fan v F, orbitWeight m O * c O := by
  obtain ⟨τ, hτ, hFτ⟩ := hF.1
  let y := ∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O
  have hy_cone : ∀ i ∈ τ, 0 ≤ cocharRealOfCone fan y.1 (fan.dualChar τ hτ i) := by
    intro i hi
    rw [cocharRealOfCone_sum_faceOrbits_dualChar hF hτ hFτ c hi]
    by_cases hiF : i ∈ F
    · rw [ite_eq_left hiF]
      exact hc _ (archRayOrbit_mem_faceOrbits hF hiF)
    · rw [ite_eq_right hiF]
  unfold archLocalLogHeight
  rw [fanLogAnticanonical_eq_of_mem_cone fan m _ hτ hy_cone]
  have hterm : ∀ i ∈ τ,
      (1 / (m i : ℝ)) * cocharRealOfCone fan y.1 (fan.dualChar τ hτ i) =
        if i ∈ F then (1 / (m i : ℝ)) * c (archRayOrbit fan v i) else 0 := by
    intro i hi
    rw [cocharRealOfCone_sum_faceOrbits_dualChar hF hτ hFτ c hi]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  have hsub : (∑ i ∈ τ, if i ∈ F then (1 / (m i : ℝ)) * c (archRayOrbit fan v i) else 0) =
      ∑ i ∈ F, (1 / (m i : ℝ)) * c (archRayOrbit fan v i) := by
    rw [← Finset.sum_filter]
    have hfilt : τ.filter (fun i => i ∈ F) = F := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hFτ h, h⟩⟩
    rw [hfilt]
  rw [hsub]
  have hdisj_fo : Set.Pairwise (faceOrbits fan v F : Set (Finset R)) Disjoint := by
    intro O₁ hO₁ O₂ hO₂ hne
    exact disjoint_of_mem_archRayOrbits
      (Finset.mem_filter.mp (show O₁ ∈ (archRayOrbits fan v).filter _ from hO₁)).1
      (Finset.mem_filter.mp (show O₂ ∈ (archRayOrbits fan v).filter _ from hO₂)).1 hne
  conv_lhs => rw [← biUnion_faceOrbits hF]
  rw [Finset.sum_biUnion hdisj_fo]
  refine Finset.sum_congr rfl fun O hO => ?_
  have hO_orb := (Finset.mem_filter.mp hO).1
  have hconst : ∀ i ∈ O, (1 / (m i : ℝ)) * c (archRayOrbit fan v i) =
      (1 / (m i : ℝ)) * c O := by
    intro i hi
    rw [archRayOrbit_eq_of_mem_orbit hO_orb hi]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  rfl

private def openArchFaceCone {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) (F : Finset R) :
    Set ↥(ArchToricFiber fan v) :=
  {y | ∃ c : Finset R → ℝ,
    (∀ O ∈ faceOrbits fan v F, 0 < c O) ∧
      y = ∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O}

private lemma exists_mem_openArchFaceCone {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K)
    (y : ↥(ArchToricFiber fan v)) :
    ∃ F : Finset R, IsArchAdmissibleFace fan v F ∧ y ∈ openArchFaceCone fan v F := by
  let φ : M →+ ℝ := cocharRealOfCone fan y.1
  obtain ⟨τ, hτ, hφ_τ⟩ := fan.fan_complete φ
  let F : Finset R := τ.filter fun i => 0 < φ (fan.dualChar τ hτ i)
  have hFτ : F ⊆ τ := Finset.filter_subset _ τ
  have hstab_eq : ∀ (σ : Gal(E/K)), IsArchStab K E v σ → ∀ i ∈ F,
      fan.rayAct σ i ∈ τ ∧
        φ (fan.dualChar τ hτ (fan.rayAct σ i)) = φ (fan.dualChar τ hτ i) := by
    intro σ hσ i hiF
    obtain ⟨hiτ, hi_pos⟩ := Finset.mem_filter.mp hiF
    let τ' := τ.map (fan.rayAct σ).toEmbedding
    have hτ' : τ' ∈ fan.maxCones := fan.maxCones_equivariant σ hτ
    have hσ_inv : IsArchStab K E v σ⁻¹ := isArchStab_inv hσ
    have hφ_τ' : ∀ j ∈ τ', 0 ≤ φ (fan.dualChar τ' hτ' j) := by
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨k, hk, rfl⟩
      dsimp only [Equiv.coe_toEmbedding]
      have hy_gal := y.2 σ⁻¹ hσ_inv (fan.dualChar τ' hτ' (fan.rayAct σ k))
      change φ (ρ σ⁻¹ (fan.dualChar τ' hτ' (fan.rayAct σ k))) =
        φ (fan.dualChar τ' hτ' (fan.rayAct σ k)) at hy_gal
      rw [← hy_gal, dualChar_galois_eq fan σ hτ hk]
      exact hφ_τ k hk
    have hval_σi : φ (fan.dualChar τ' hτ' (fan.rayAct σ i)) = φ (fan.dualChar τ hτ i) := by
      have hy_gal := y.2 σ⁻¹ hσ_inv (fan.dualChar τ' hτ' (fan.rayAct σ i))
      change φ (ρ σ⁻¹ (fan.dualChar τ' hτ' (fan.rayAct σ i))) =
        φ (fan.dualChar τ' hτ' (fan.rayAct σ i)) at hy_gal
      rw [← hy_gal, dualChar_galois_eq fan σ hτ hiτ]
    have hpos_σi : 0 < φ (fan.dualChar τ' hτ' (fan.rayAct σ i)) := by
      rwa [hval_σi]
    obtain ⟨hmem_τ, heq_τ⟩ := fan.fan_cone_inter φ hτ' hτ hφ_τ' hφ_τ
      (fan.rayAct σ i) (Finset.mem_map_of_mem _ hiτ) hpos_σi
    exact ⟨hmem_τ, heq_τ.symm.trans hval_σi⟩
  have hF_adm : IsArchAdmissibleFace fan v F := by
    refine ⟨⟨τ, hτ, hFτ⟩, fun σ hσ i hiF => ?_⟩
    obtain ⟨hmem_τ, heq_τ⟩ := hstab_eq σ hσ i hiF
    rw [Finset.mem_filter]
    exact ⟨hmem_τ, by rw [heq_τ]; exact (Finset.mem_filter.mp hiF).2⟩
  let c (O : Finset R) : ℝ :=
    if h : O.Nonempty then φ (fan.dualChar τ hτ h.choose) else 0
  have hc_orbit : ∀ O ∈ faceOrbits fan v F, ∀ i ∈ O,
      φ (fan.dualChar τ hτ i) = c O := by
    intro O hO i hiO
    obtain ⟨hO_orb, hOF⟩ := Finset.mem_filter.mp hO
    have hne : O.Nonempty := ⟨i, hiO⟩
    dsimp only [c]
    simp only [hne, ↓reduceDIte]
    let i₀ := hne.choose
    have hi₀O : i₀ ∈ O := hne.choose_spec
    have hi_in_orb : i ∈ archRayOrbit fan v i₀ := by
      rwa [archRayOrbit_eq_of_mem_orbit hO_orb hi₀O]
    obtain ⟨_, σ, hσ, rfl⟩ := Finset.mem_filter.mp hi_in_orb
    exact (hstab_eq σ hσ i₀ (hOF hi₀O)).2
  have hc_pos : ∀ O ∈ faceOrbits fan v F, 0 < c O := by
    intro O hO
    obtain ⟨hO_orb, hOF⟩ := Finset.mem_filter.mp hO
    obtain ⟨i, hiO⟩ := nonempty_of_mem_archRayOrbits hO_orb
    rw [← hc_orbit O hO i hiO]
    exact (Finset.mem_filter.mp (hOF hiO)).2
  refine ⟨F, hF_adm, c, hc_pos, ?_⟩
  apply Subtype.ext
  rw [← coneOfCocharReal_cocharRealOfCone fan y.1,
    ← coneOfCocharReal_cocharRealOfCone fan (∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O).1]
  congr 1
  ext μ
  change φ μ = cocharRealOfCone fan (∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O).1 μ
  have hval : (∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O).1 =
      ∑ O ∈ faceOrbits fan v F, c O • (archOrbitVec fan v O).1 := by simp
  rw [hval, cocharRealOfCone_finsetSum]
  have hrhs : (∑ O ∈ faceOrbits fan v F,
      cocharRealOfCone fan (c O • (archOrbitVec fan v O).1) μ) =
      ∑ i ∈ F, φ (fan.dualChar τ hτ i) * (fan.rayGen i μ : ℝ) := by
    have hdisj_fo : Set.Pairwise (faceOrbits fan v F : Set (Finset R)) Disjoint := by
      intro O₁ hO₁ O₂ hO₂ hne
      exact disjoint_of_mem_archRayOrbits
        (Finset.mem_filter.mp (show O₁ ∈ (archRayOrbits fan v).filter _ from hO₁)).1
        (Finset.mem_filter.mp (show O₂ ∈ (archRayOrbits fan v).filter _ from hO₂)).1 hne
    conv_rhs => rw [← biUnion_faceOrbits hF_adm]
    rw [Finset.sum_biUnion hdisj_fo]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hO_orb := (Finset.mem_filter.mp hO).1
    rw [cocharRealOfCone_smul, archOrbitVec_val_of_mem hO_orb, cocharRealOfCone_finsetSum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hiO => ?_
    rw [cocharRealOfCone_rayConeVec, hc_orbit O hO i hiO]
  rw [hrhs]
  conv_lhs => rw [fan.smooth_span hτ μ]
  rw [map_sum]
  have hlhs_τ : (∑ i ∈ τ, φ ((fan.rayGen i μ) • fan.dualChar τ hτ i)) =
      ∑ i ∈ τ, φ (fan.dualChar τ hτ i) * (fan.rayGen i μ : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  rw [hlhs_τ]
  symm
  refine Finset.sum_subset hFτ fun i hiτ hi_not_F => ?_
  have hnot_pos : ¬ 0 < φ (fan.dualChar τ hτ i) := fun hp =>
    hi_not_F (Finset.mem_filter.mpr ⟨hiτ, hp⟩)
  have h0 : φ (fan.dualChar τ hτ i) = 0 := le_antisymm (not_lt.mp hnot_pos) (hφ_τ i hiτ)
  rw [h0, zero_mul]

private lemma disjoint_openArchFaceCone {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} {v : InfinitePlace K} {F₁ F₂ : Finset R}
    (hF₁ : IsArchAdmissibleFace fan v F₁) (hF₂ : IsArchAdmissibleFace fan v F₂)
    (hne : F₁ ≠ F₂) :
    Disjoint (openArchFaceCone fan v F₁) (openArchFaceCone fan v F₂) := by
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ => hne ?_
  obtain ⟨τ₁, hτ₁, hF₁τ₁⟩ := hF₁.1
  obtain ⟨τ₂, hτ₂, hF₂τ₂⟩ := hF₂.1
  obtain ⟨c₁, hc₁_pos, hy_eq₁⟩ := hy₁
  obtain ⟨c₂, hc₂_pos, hy_eq₂⟩ := hy₂
  let φ := cocharRealOfCone fan y.1
  have hφ₁ : ∀ i ∈ τ₁, 0 ≤ φ (fan.dualChar τ₁ hτ₁ i) := by
    intro i hi
    dsimp only [φ]
    rw [hy_eq₁, cocharRealOfCone_sum_faceOrbits_dualChar hF₁ hτ₁ hF₁τ₁ c₁ hi]
    by_cases hiF : i ∈ F₁
    · rw [ite_eq_left hiF]; exact (hc₁_pos _ (archRayOrbit_mem_faceOrbits hF₁ hiF)).le
    · rw [ite_eq_right hiF]
  have hφ₂ : ∀ j ∈ τ₂, 0 ≤ φ (fan.dualChar τ₂ hτ₂ j) := by
    intro j hj
    dsimp only [φ]
    rw [hy_eq₂, cocharRealOfCone_sum_faceOrbits_dualChar hF₂ hτ₂ hF₂τ₂ c₂ hj]
    by_cases hjF : j ∈ F₂
    · rw [ite_eq_left hjF]; exact (hc₂_pos _ (archRayOrbit_mem_faceOrbits hF₂ hjF)).le
    · rw [ite_eq_right hjF]
  ext i
  constructor
  · intro hi₁
    have hpos₁ : 0 < φ (fan.dualChar τ₁ hτ₁ i) := by
      dsimp only [φ]
      rw [hy_eq₁, cocharRealOfCone_sum_faceOrbits_dualChar hF₁ hτ₁ hF₁τ₁ c₁ (hF₁τ₁ hi₁),
        ite_eq_left hi₁]
      exact hc₁_pos _ (archRayOrbit_mem_faceOrbits hF₁ hi₁)
    obtain ⟨hiτ₂, heq⟩ := fan.fan_cone_inter φ hτ₁ hτ₂ hφ₁ hφ₂ i (hF₁τ₁ hi₁) hpos₁
    have hpos₂ : 0 < φ (fan.dualChar τ₂ hτ₂ i) := heq ▸ hpos₁
    dsimp only [φ] at hpos₂
    rw [hy_eq₂, cocharRealOfCone_sum_faceOrbits_dualChar hF₂ hτ₂ hF₂τ₂ c₂ hiτ₂] at hpos₂
    by_contra hnot
    rw [ite_eq_right hnot] at hpos₂
    exact lt_irrefl 0 hpos₂
  · intro hi₂
    have hpos₂ : 0 < φ (fan.dualChar τ₂ hτ₂ i) := by
      dsimp only [φ]
      rw [hy_eq₂, cocharRealOfCone_sum_faceOrbits_dualChar hF₂ hτ₂ hF₂τ₂ c₂ (hF₂τ₂ hi₂),
        ite_eq_left hi₂]
      exact hc₂_pos _ (archRayOrbit_mem_faceOrbits hF₂ hi₂)
    obtain ⟨hiτ₁, heq⟩ := fan.fan_cone_inter φ hτ₂ hτ₁ hφ₂ hφ₁ i (hF₂τ₂ hi₂) hpos₂
    have hpos₁ : 0 < φ (fan.dualChar τ₁ hτ₁ i) := heq ▸ hpos₂
    dsimp only [φ] at hpos₁
    rw [hy_eq₁, cocharRealOfCone_sum_faceOrbits_dualChar hF₁ hτ₁ hF₁τ₁ c₁ hiτ₁] at hpos₁
    by_contra hnot
    rw [ite_eq_right hnot] at hpos₁
    exact lt_irrefl 0 hpos₁

private def maxArchFaces {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) :
    Finset (Finset R) :=
  Finset.univ.filter fun F : Finset R =>
    IsArchAdmissibleFace fan v F ∧
      (faceOrbits fan v F).card = Module.finrank ℝ ↥(ArchToricFiber fan v)

private def faceBasis {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K)
    (F : Finset R) (hF : F ∈ maxArchFaces fan v) :
    Module.Basis ↥(faceOrbits fan v F) ℝ ↥(ArchToricFiber fan v) := by
  have hli := linearIndependent_faceOrbits (Finset.mem_filter.mp hF).2.1
  have hspan : Submodule.span ℝ
      (Set.range fun O : ↥(faceOrbits fan v F) => archOrbitVec fan v O.1) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_coe]
    exact (Finset.mem_filter.mp hF).2.2
  exact Module.Basis.mk hli hspan.ge

private lemma faceBasis_apply {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K)
    {F : Finset R} (hF : F ∈ maxArchFaces fan v) (O : ↥(faceOrbits fan v F)) :
    faceBasis fan v F hF O = archOrbitVec fan v O.1 := by
  unfold faceBasis
  simp [Module.Basis.mk_apply]

private lemma openArchFaceCone_eq_repr_pos {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K)
    {F : Finset R} (hF : F ∈ maxArchFaces fan v) :
    openArchFaceCone fan v F =
      {y : ↥(ArchToricFiber fan v) |
        ∀ O : ↥(faceOrbits fan v F), 0 < (faceBasis fan v F hF).repr y O} := by
  let b := faceBasis fan v F hF
  ext y
  simp only [openArchFaceCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc_pos, rfl⟩
    intro O
    have hsum : (∑ O' ∈ faceOrbits fan v F, c O' • archOrbitVec fan v O') =
        b.equivFun.symm (fun O' : ↥(faceOrbits fan v F) => c O'.1) := by
      rw [Module.Basis.equivFun_symm_apply, ← Finset.sum_coe_sort (faceOrbits fan v F)]
      refine Finset.sum_congr rfl fun O' _ => ?_
      dsimp only [b]
      rw [faceBasis_apply]
    have hrepr : b.repr (∑ O' ∈ faceOrbits fan v F, c O' • archOrbitVec fan v O') O = c O.1 := by
      rw [hsum]
      exact congrFun (b.equivFun.apply_symm_apply (fun O' : ↥(faceOrbits fan v F) => c O'.1)) O
    change 0 < b.repr (∑ O' ∈ faceOrbits fan v F, c O' • archOrbitVec fan v O') O
    rw [hrepr]
    exact hc_pos O.1 O.2
  · intro hpos
    let c (O : Finset R) : ℝ :=
      if h : O ∈ faceOrbits fan v F then b.repr y ⟨O, h⟩ else 0
    refine ⟨c, fun O hO => by dsimp only [c]; simp only [hO, ↓reduceDIte]; exact hpos ⟨O, hO⟩, ?_⟩
    conv_lhs => rw [← b.sum_repr y]
    rw [← Finset.sum_coe_sort (faceOrbits fan v F)]
    refine Finset.sum_congr rfl fun O _ => ?_
    dsimp only [c, b]
    simp only [O.2, ↓reduceDIte, faceBasis_apply]

private lemma isOpen_openArchFaceCone {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K)
    {F : Finset R} (hF : F ∈ maxArchFaces fan v) :
    IsOpen (openArchFaceCone fan v F) := by
  rw [openArchFaceCone_eq_repr_pos fan v hF]
  exact (abstract_basis_posOrth_laplace (archFiberHaar fan v) (faceBasis fan v F hF)).1

private lemma archLocalLogHeight_on_maxFace {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (v : InfinitePlace K)
    {F : Finset R} (hF : F ∈ maxArchFaces fan v)
    {y : ↥(ArchToricFiber fan v)} (hy : y ∈ openArchFaceCone fan v F) :
    archLocalLogHeight fan m y =
      ∑ O : ↥(faceOrbits fan v F),
        orbitWeight m O.1 * (faceBasis fan v F hF).repr y O := by
  have hy_pos : ∀ O : ↥(faceOrbits fan v F), 0 < (faceBasis fan v F hF).repr y O := by
    rwa [openArchFaceCone_eq_repr_pos fan v hF] at hy
  let b := faceBasis fan v F hF
  let c (O : Finset R) : ℝ :=
    if h : O ∈ faceOrbits fan v F then b.repr y ⟨O, h⟩ else 0
  have hy_eq : y = ∑ O ∈ faceOrbits fan v F, c O • archOrbitVec fan v O := by
    conv_lhs => rw [← b.sum_repr y]
    rw [← Finset.sum_coe_sort (faceOrbits fan v F)]
    refine Finset.sum_congr rfl fun O _ => ?_
    dsimp only [c, b]
    simp only [O.2, ↓reduceDIte, faceBasis_apply]
  have hc_nn : ∀ O ∈ faceOrbits fan v F, 0 ≤ c O := fun O hO => by
    dsimp only [c]; simp only [hO, ↓reduceDIte]; exact (hy_pos ⟨O, hO⟩).le
  conv_lhs => rw [hy_eq]
  rw [archLocalLogHeight_sum_faceOrbits (Finset.mem_filter.mp hF).2.1 c hc_nn,
    ← Finset.sum_coe_sort (faceOrbits fan v F)]
  refine Finset.sum_congr rfl fun O _ => ?_
  dsimp only [c, b]
  simp only [O.2, ↓reduceDIte]

private lemma ae_biUnion_maxArchFaces {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) :
    (⋃ F ∈ maxArchFaces fan v, openArchFaceCone fan v F) =ᵐ[archFiberHaar fan v]
      (Set.univ : Set ↥(ArchToricFiber fan v)) := by
  have : (archFiberHaar fan v).IsAddHaarMeasure := by
    unfold archFiberHaar; infer_instance
  rw [MeasureTheory.ae_eq_set]
  refine ⟨by simp, ?_⟩
  let nonMax : Finset (Finset R) :=
    Finset.univ.filter fun F : Finset R =>
      IsArchAdmissibleFace fan v F ∧
        (faceOrbits fan v F).card ≠ Module.finrank ℝ ↥(ArchToricFiber fan v)
  let W_sub (F : Finset R) : Submodule ℝ ↥(ArchToricFiber fan v) :=
    Submodule.span ℝ (Set.range fun O : ↥(faceOrbits fan v F) => archOrbitVec fan v O.1)
  have hsub : (Set.univ \ ⋃ F ∈ maxArchFaces fan v, openArchFaceCone fan v F) ⊆
      ⋃ F ∈ nonMax, (W_sub F : Set ↥(ArchToricFiber fan v)) := by
    intro y hy
    simp only [Set.mem_sdiff, Set.mem_univ, true_and] at hy
    obtain ⟨F₀, hF₀_adm, hy_F₀⟩ := exists_mem_openArchFaceCone fan v y
    have hcard_ne : (faceOrbits fan v F₀).card ≠ Module.finrank ℝ ↥(ArchToricFiber fan v) := by
      intro heq
      have hmax : F₀ ∈ maxArchFaces fan v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ F₀, hF₀_adm, heq⟩
      exact hy (Set.mem_biUnion hmax hy_F₀)
    have hF₀_nm : F₀ ∈ nonMax :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ F₀, hF₀_adm, hcard_ne⟩
    refine Set.mem_biUnion hF₀_nm ?_
    obtain ⟨c, _, rfl⟩ := hy_F₀
    rw [← Finset.sum_coe_sort (faceOrbits fan v F₀)]
    exact Submodule.sum_mem _ fun O _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨O, rfl⟩)
  have hnull_each : ∀ F ∈ nonMax,
      archFiberHaar fan v (W_sub F : Set ↥(ArchToricFiber fan v)) = 0 := by
    intro F hF
    obtain ⟨_, hF_adm, hcard_ne⟩ := Finset.mem_filter.mp hF
    have hcard_lt : (faceOrbits fan v F).card < Module.finrank ℝ ↥(ArchToricFiber fan v) :=
      lt_of_le_of_ne (card_faceOrbits_le_finrank hF_adm) hcard_ne
    refine Measure.addHaar_submodule (archFiberHaar fan v) (W_sub F) fun htop => ?_
    have hrank_le : Module.finrank ℝ (W_sub F) ≤ (faceOrbits fan v F).card := by
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_card]
      exact (Fintype.card_range_le _).trans (by rw [Fintype.card_coe])
    rw [htop, finrank_top] at hrank_le
    exact not_lt_of_ge hrank_le hcard_lt
  exact measure_mono_null hsub ((measure_biUnion_null_iff nonMax.finite_toSet.countable).mpr hnull_each)

private lemma nonempty_maxArchFaces {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (v : InfinitePlace K) :
    (maxArchFaces fan v).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hae := ae_biUnion_maxArchFaces fan v
  rw [hemp] at hae
  have hemp_set : (⋃ F ∈ (∅ : Finset (Finset R)), openArchFaceCone fan v F) = ∅ := by simp
  rw [hemp_set] at hae
  have huniv_zero : archFiberHaar fan v Set.univ = 0 := by
    rw [← measure_congr hae, measure_empty]
  have hbox_one : archFiberHaar fan v ((archFiberBasis fan v).parallelepiped : Set _) = 1 :=
    (archFiberBasis fan v).addHaar_self
  have hle : archFiberHaar fan v ((archFiberBasis fan v).parallelepiped : Set _) ≤
      archFiberHaar fan v Set.univ :=
    measure_mono (Set.subset_univ _)
  rw [hbox_one, huniv_zero] at hle
  exact not_le_of_gt zero_lt_one hle

/-- Restriction `ArchToricFiber Σ v →ₗ[ℝ] ℝ` of a global linear functional on `ArchToricSpace Σ`. -/
def archFiberLin {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ)
    (v : InfinitePlace K) : ↥(ArchToricFiber fan v) →ₗ[ℝ] ℝ :=
  ℓ.comp (LinearMap.single ℝ (fun v' : InfinitePlace K => ↥(ArchToricFiber fan v')) v)

private lemma apply_eq_sum_archFiberLin {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ)
    (x : ArchToricSpace fan) :
    ℓ x = ∑ v : InfinitePlace K, archFiberLin fan ℓ v (x v) := by
  have hx : x = ∑ v : InfinitePlace K,
      LinearMap.single ℝ (fun v' : InfinitePlace K => ↥(ArchToricFiber fan v')) v (x v) := by
    funext v₀
    simp [Finset.sum_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  rfl

/-- Local archimedean Laplace-Fourier transform on `ArchToricFiber Σ v`. -/
def archFiberTransform {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (v : InfinitePlace K)
    (s : ℂ) (ℓ_v : ↥(ArchToricFiber fan v) →ₗ[ℝ] ℝ) : ℂ :=
  ∫ y : ↥(ArchToricFiber fan v),
    Complex.exp (-s * (archLocalLogHeight fan m y : ℂ) -
      2 * Real.pi * Complex.I * (ℓ_v y : ℂ)) ∂(archFiberHaar fan v)

/-- Global archimedean Laplace-Fourier transform `∏_{v ∣ ∞_K} Ĥ_v(s, ℓ_v)` on `ArchToricSpace Σ`. -/
def archGlobalTransform {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ)
    (s : ℂ) (ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ) : ℂ :=
  ∏ v : InfinitePlace K, archFiberTransform fan m v s (archFiberLin fan ℓ v)

private lemma archFiberTransform_eq_coneSum {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (v : InfinitePlace K) {s : ℂ} (hs : 0 < s.re)
    (ℓ_v : ↥(ArchToricFiber fan v) →ₗ[ℝ] ℝ) :
    Integrable
      (fun y : ↥(ArchToricFiber fan v) =>
        Complex.exp (-s * (archLocalLogHeight fan m y : ℂ) -
          2 * Real.pi * Complex.I * (ℓ_v y : ℂ)))
      (archFiberHaar fan v) ∧
    archFiberTransform fan m v s ℓ_v =
      ∑ F : ↥(maxArchFaces fan v),
        (basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℂ) *
          ∏ O : ↥(faceOrbits fan v F.1),
            (s * (orbitWeight m O.1 : ℂ) +
              2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹ := by
  let f (y : ↥(ArchToricFiber fan v)) : ℂ :=
    Complex.exp (-s * (archLocalLogHeight fan m y : ℂ) -
      2 * Real.pi * Complex.I * (ℓ_v y : ℂ))
  have hface_eval (F : ↥(maxArchFaces fan v)) :
      IntegrableOn f (openArchFaceCone fan v F.1) (archFiberHaar fan v) ∧
      (∫ y in openArchFaceCone fan v F.1, f y ∂(archFiberHaar fan v)) =
        (basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℂ) *
          ∏ O : ↥(faceOrbits fan v F.1),
            (s * (orbitWeight m O.1 : ℂ) +
              2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹ := by
    let b := faceBasis fan v F.1 F.2
    let z (O : ↥(faceOrbits fan v F.1)) : ℂ :=
      s * (orbitWeight m O.1 : ℂ) +
        2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ)
    have hz_re : ∀ O : ↥(faceOrbits fan v F.1), 0 < (z O).re := by
      intro O
      have hO_orb := (Finset.mem_filter.mp O.2).1
      have hw_pos := orbitWeight_pos hm_pos hO_orb
      have hre : (z O).re = s.re * orbitWeight m O.1 := by
        dsimp only [z]
        simp [Complex.add_re, Complex.mul_re]
      rw [hre]
      exact mul_pos hs hw_pos
    have hlap := (abstract_basis_posOrth_laplace (archFiberHaar fan v) b).2 z hz_re
    dsimp only at hlap
    have hC_eq : openArchFaceCone fan v F.1 =
        {y : ↥(ArchToricFiber fan v) | ∀ O : ↥(faceOrbits fan v F.1), 0 < b.repr y O} :=
      openArchFaceCone_eq_repr_pos fan v F.2
    have hC_meas : MeasurableSet (openArchFaceCone fan v F.1) :=
      (isOpen_openArchFaceCone fan v F.2).measurableSet
    have hfg_eq : ∀ y ∈ openArchFaceCone fan v F.1,
        f y = Complex.exp (-∑ O : ↥(faceOrbits fan v F.1), z O * (b.repr y O : ℂ)) := by
      intro y hy
      dsimp only [f]
      rw [archLocalLogHeight_on_maxFace fan m v F.2 hy]
      have hℓ : ℓ_v y = ∑ O : ↥(faceOrbits fan v F.1), b.repr y O * ℓ_v (archOrbitVec fan v O.1) := by
        conv_lhs => rw [← b.sum_repr y]
        rw [map_sum]
        refine Finset.sum_congr rfl fun O _ => ?_
        rw [map_smul, smul_eq_mul]
        dsimp only [b]
        rw [faceBasis_apply]
      rw [hℓ]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun O _ => ?_
      dsimp only [z, b]
      ring
    rw [← hC_eq] at hlap
    refine ⟨hlap.1.congr_fun (fun y hy => (hfg_eq y hy).symm) hC_meas, ?_⟩
    rw [setIntegral_congr_fun hC_meas hfg_eq]
    exact hlap.2
  let U_max : Set ↥(ArchToricFiber fan v) :=
    ⋃ F ∈ maxArchFaces fan v, openArchFaceCone fan v F
  have hae := ae_biUnion_maxArchFaces fan v
  have hint_U : IntegrableOn f U_max (archFiberHaar fan v) :=
    integrableOn_finset_iUnion.mpr fun F hF => (hface_eval ⟨F, hF⟩).1
  have hint_all : Integrable f (archFiberHaar fan v) := by
    rw [← integrableOn_univ]
    exact (integrableOn_congr_set_ae hae).mp hint_U
  refine ⟨hint_all, ?_⟩
  unfold archFiberTransform
  change (∫ y, f y ∂(archFiberHaar fan v)) = _
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    integral_biUnion_finset (maxArchFaces fan v)
      (fun F hF => (isOpen_openArchFaceCone fan v hF).measurableSet)
      (fun F₁ hF₁ F₂ hF₂ hne => disjoint_openArchFaceCone
        (Finset.mem_filter.mp hF₁).2.1 (Finset.mem_filter.mp hF₂).2.1 hne)
      (fun F hF => (hface_eval ⟨F, hF⟩).1),
    ← Finset.sum_coe_sort (maxArchFaces fan v)]
  exact Finset.sum_congr rfl fun F _ => (hface_eval F).2

/-- Global Fubini factorization of the archimedean height Fourier integral on `ArchToricSpace Σ`. -/
theorem archGlobalTransform_eq_integral {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    {s : ℂ} (hs : 0 < s.re) (χ : SphericalToricChar fan) :
    let F_arch (x : ArchToricSpace fan) : ℂ :=
      ((Real.exp (∑ v : InfinitePlace K, archLocalLogHeight fan m (x v)) : ℝ) : ℂ) ^ (-s) *
        sphericalAddChar (-χ) (x, 0)
    Integrable F_arch (archHaar fan) ∧
      (∫ x : ArchToricSpace fan, F_arch x ∂(archHaar fan)) =
        archGlobalTransform fan m s χ.lin := by
  intro F_arch
  let f_v (v : InfinitePlace K) (y : ↥(ArchToricFiber fan v)) : ℂ :=
    Complex.exp (-s * (archLocalLogHeight fan m y : ℂ) -
      2 * Real.pi * Complex.I * (archFiberLin fan χ.lin v y : ℂ))
  have hF_eq : F_arch = fun x : ArchToricSpace fan => ∏ v : InfinitePlace K, f_v v (x v) := by
    funext x
    dsimp only [F_arch, f_v]
    have hexp_pos : 0 < Real.exp (∑ v : InfinitePlace K, archLocalLogHeight fan m (x v)) :=
      Real.exp_pos _
    have hexp_ne :
        ((Real.exp (∑ v : InfinitePlace K, archLocalLogHeight fan m (x v)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hexp_pos.ne'
    have hH :
        ((Real.exp (∑ v : InfinitePlace K, archLocalLogHeight fan m (x v)) : ℝ) : ℂ) ^ (-s) =
          Complex.exp (-s * ((∑ v : InfinitePlace K, archLocalLogHeight fan m (x v) : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log hexp_pos.le,
        Real.log_exp, mul_comm]
    have hχ : sphericalAddChar (-χ) (x, 0) =
        Complex.exp (-2 * Real.pi * Complex.I * (χ.lin x : ℂ)) := by
      change (AddCircle.toCircle (((-χ).lin x : AddCircle (1 : ℝ)) + (-χ).discHom 0) : ℂ) = _
      rw [map_zero, add_zero, SphericalToricChar.neg_lin, LinearMap.neg_apply,
        AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
      congr 1
      push_cast
      ring
    rw [hH, hχ, ← Complex.exp_add, ← Complex.exp_sum, apply_eq_sum_archFiberLin fan χ.lin x]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hF_eq]
  unfold archHaar archGlobalTransform
  refine ⟨Integrable.fintype_prod_dep (f := f_v)
    (μ := fun v => archFiberHaar fan v)
    (fun v => (archFiberTransform_eq_coneSum fan hm_pos v hs (archFiberLin fan χ.lin v)).1), ?_⟩
  rw [integral_fintype_prod_eq_prod]
  rfl

/-- Holomorphicity of `s ↦ archGlobalTransform Σ m s ℓ` on the right half-plane `0 < Re(s)`. -/
theorem differentiableOn_archGlobalTransform {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i)
    (ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ) :
    DifferentiableOn ℂ (fun s : ℂ => archGlobalTransform fan m s ℓ) {s : ℂ | 0 < s.re} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  let ratFormula (s : ℂ) : ℂ :=
    ∏ v : InfinitePlace K,
      ∑ F : ↥(maxArchFaces fan v),
        (basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℂ) *
          ∏ O : ↥(faceOrbits fan v F.1),
            (s * (orbitWeight m O.1 : ℂ) +
              2 * Real.pi * Complex.I *
                (archFiberLin fan ℓ v (archOrbitVec fan v O.1) : ℂ))⁻¹
  have hdiff_rat : DifferentiableOn ℂ ratFormula U := by
    refine DifferentiableOn.fun_finsetProd fun v _ =>
      DifferentiableOn.fun_sum fun F _ =>
        DifferentiableOn.const_mul (DifferentiableOn.fun_finsetProd fun O _ => ?_) _
    refine DifferentiableOn.inv
      ((differentiableOn_id.mul_const _).add_const _) fun s hs => ?_
    have hO_orb := (Finset.mem_filter.mp O.2).1
    have hw_pos := orbitWeight_pos hm_pos hO_orb
    intro hzero
    have hre := congrArg Complex.re hzero
    have hs_re : 0 < s.re := hs
    simp [Complex.add_re, Complex.mul_re] at hre
    rcases hre with h | h <;> linarith
  refine hdiff_rat.congr fun s hs => ?_
  unfold archGlobalTransform
  dsimp only [ratFormula]
  exact Finset.prod_congr rfl fun v _ =>
    (archFiberTransform_eq_coneSum fan hm_pos v hs (archFiberLin fan ℓ v)).2

/-- Strict real positivity of `archGlobalTransform Σ m 1 0` at `(s, ℓ) = (1, 0)`. -/
theorem archGlobalTransform_pos_at_zero {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (hm_pos : ∀ i : R, 1 ≤ m i) :
    ∃ c_inf : ℝ, 0 < c_inf ∧ archGlobalTransform fan m 1 0 = (c_inf : ℂ) := by
  let c_v (v : InfinitePlace K) : ℝ :=
    ∑ F : ↥(maxArchFaces fan v),
      basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) *
        ∏ O : ↥(faceOrbits fan v F.1), (orbitWeight m O.1)⁻¹
  have hcv_pos (v : InfinitePlace K) : 0 < c_v v := by
    obtain ⟨F₀, hF₀⟩ := nonempty_maxArchFaces fan v
    have hne : (Finset.univ : Finset ↥(maxArchFaces fan v)).Nonempty :=
      ⟨⟨F₀, hF₀⟩, Finset.mem_univ _⟩
    refine Finset.sum_pos (fun F _ => ?_) hne
    refine mul_pos (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F.1 F.2))
      (Finset.prod_pos fun O _ => ?_)
    exact inv_pos.mpr (orbitWeight_pos hm_pos (Finset.mem_filter.mp O.2).1)
  refine ⟨∏ v : InfinitePlace K, c_v v, Finset.prod_pos fun v _ => hcv_pos v, ?_⟩
  unfold archGlobalTransform
  push_cast
  refine Finset.prod_congr rfl fun v _ => ?_
  have heq := (archFiberTransform_eq_coneSum fan hm_pos v
    (by simp : (0 : ℝ) < (1 : ℂ).re) (archFiberLin fan 0 v)).2
  rw [heq]
  dsimp only [c_v]
  push_cast
  refine Finset.sum_congr rfl fun F _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun O _ => ?_
  have h0 : archFiberLin fan (0 : ArchToricSpace fan →ₗ[ℝ] ℝ) v (archOrbitVec fan v O.1) = 0 :=
    rfl
  rw [h0]
  simp

end SimplicialArchimedeanCones

/-! ## 3. Hoffmann's Identity and Uniform Vertical-Strip Weighted Lattice Summability -/

section HoffmannAndLatticeDecay

private def faceSlopeLin {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (v : InfinitePlace K)
    (F : Finset R) (hF : F ∈ maxArchFaces fan v) :
    ↥(ArchToricFiber fan v) →ₗ[ℝ] ℝ :=
  ∑ O : ↥(faceOrbits fan v F),
    orbitWeight m O.1 • (faceBasis fan v F hF).coord O

private lemma faceSlopeLin_apply {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (m : R → ℕ) (v : InfinitePlace K)
    {F : Finset R} (hF : F ∈ maxArchFaces fan v) (z : ↥(ArchToricFiber fan v)) :
    faceSlopeLin fan m v F hF z =
      ∑ O : ↥(faceOrbits fan v F),
        orbitWeight m O.1 * (faceBasis fan v F hF).repr z O := by
  unfold faceSlopeLin
  simp [LinearMap.sum_apply, Module.Basis.coord_apply]

private lemma abs_archLocalLogHeight_add_smul_sub_le {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ} (h_nef : IsLogAnticanonicalNef fan m)
    {v : InfinitePlace K} (y u : ↥(ArchToricFiber fan v)) {h : ℝ} (hh : 0 ≤ h) :
    |archLocalLogHeight fan m (y + h • u) - archLocalLogHeight fan m y| ≤
      max (archLocalLogHeight fan m u) (archLocalLogHeight fan m (-u)) * h := by
  have hsmul : ∀ w : ↥(ArchToricFiber fan v),
      archLocalLogHeight fan m (h • w) = h * archLocalLogHeight fan m w := by
    intro w
    unfold archLocalLogHeight
    have hco : cocharRealOfCone fan (h • w).1 =
        ({ toFun := fun μ => h * cocharRealOfCone fan w.1 μ
           map_zero' := by simp
           map_add' := fun a b => by simp [mul_add] } : M →+ ℝ) := by
      ext μ
      exact cocharRealOfCone_smul fan h w.1 μ
    rw [hco, fanLogAnticanonical_realSmul fan m hh]
  have hsubadd : ∀ a b : ↥(ArchToricFiber fan v),
      archLocalLogHeight fan m (a + b) ≤
        archLocalLogHeight fan m a + archLocalLogHeight fan m b := by
    intro a b
    unfold archLocalLogHeight
    have hadd : cocharRealOfCone fan (a + b).1 =
        cocharRealOfCone fan a.1 + cocharRealOfCone fan b.1 :=
      cocharRealOfCone_add fan a.1 b.1
    rw [hadd]
    exact h_nef _ _
  have hub : archLocalLogHeight fan m (y + h • u) - archLocalLogHeight fan m y ≤
      max (archLocalLogHeight fan m u) (archLocalLogHeight fan m (-u)) * h := by
    have h1 := hsubadd y (h • u)
    rw [hsmul u] at h1
    have hle : archLocalLogHeight fan m u ≤
        max (archLocalLogHeight fan m u) (archLocalLogHeight fan m (-u)) := le_max_left _ _
    nlinarith
  have hlb : -(max (archLocalLogHeight fan m u) (archLocalLogHeight fan m (-u)) * h) ≤
      archLocalLogHeight fan m (y + h • u) - archLocalLogHeight fan m y := by
    have h1 := hsubadd (y + h • u) (h • (-u))
    have hcancel : (y + h • u) + h • (-u) = y := by
      rw [smul_neg, add_neg_cancel_right]
    rw [hcancel, hsmul (-u)] at h1
    have hle : archLocalLogHeight fan m (-u) ≤
        max (archLocalLogHeight fan m u) (archLocalLogHeight fan m (-u)) := le_max_right _ _
    nlinarith
  exact abs_le.mpr ⟨hlb, hub⟩

private lemma tendsto_cexp_diff_quot (A : ℂ) :
    Tendsto
      (fun n : ℕ =>
        ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)⁻¹ *
          (Complex.exp (A * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) - 1))
      atTop (𝓝 A) := by
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (A * (t : ℂ))) A 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h2 := (h1.const_mul A).cexp
    simpa using h2
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hseq_nhds : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, .of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      exact h1.inv_tendsto_atTop
    · change ((n : ℝ) + 1)⁻¹ ≠ 0
      positivity
  refine (hd.comp hseq_nhds).congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.real_smul, Complex.ofReal_inv]

/-- Translation-invariance and Dominated Convergence proof of Hoffmann's identity
(`Batyrev–Tschinkel`, *IMRN* 1995, Proposition 2.3.3). -/
private lemma archFiberTransform_hoffmann {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i) (h_nef : IsLogAnticanonicalNef fan m)
    (v : InfinitePlace K) {s : ℂ} (hs : 0 < s.re)
    (ℓ_v : ↥(ArchToricFiber fan v) →ₗ[ℝ] ℝ) (u : ↥(ArchToricFiber fan v)) :
    (2 * Real.pi * Complex.I * (ℓ_v u : ℂ)) * archFiberTransform fan m v s ℓ_v =
      -s * ∑ F : ↥(maxArchFaces fan v),
        (faceSlopeLin fan m v F.1 F.2 u : ℂ) *
          ((basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℂ) *
            ∏ O : ↥(faceOrbits fan v F.1),
              (s * (orbitWeight m O.1 : ℂ) +
                2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹) := by
  let h_seq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hh_pos (n : ℕ) : 0 < h_seq n := by dsimp only [h_seq]; positivity
  have hh_le1 (n : ℕ) : h_seq n ≤ 1 := by
    dsimp only [h_seq]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let f (y : ↥(ArchToricFiber fan v)) : ℂ :=
    Complex.exp (-s * (archLocalLogHeight fan m y : ℂ) -
      2 * Real.pi * Complex.I * (ℓ_v y : ℂ))
  have hf_int : Integrable f (archFiberHaar fan v) :=
    (archFiberTransform_eq_coneSum fan hm_pos v hs ℓ_v).1
  let F_seq (n : ℕ) (y : ↥(ArchToricFiber fan v)) : ℂ :=
    (((h_seq n : ℝ) : ℂ))⁻¹ *
      (Complex.exp (-s * (archLocalLogHeight fan m (y + h_seq n • u) : ℂ)) -
        Complex.exp (-s * (archLocalLogHeight fan m y : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * (ℓ_v y : ℂ))
  have hphi_cont : Continuous (archLocalLogHeight fan m (v := v)) :=
    (continuous_fanLogAnticanonical_cone fan m).comp continuous_subtype_val
  have hℓ_cont : Continuous ℓ_v := ℓ_v.continuous_of_finiteDimensional
  have hF_cont (n : ℕ) : Continuous (F_seq n) := by
    dsimp only [F_seq]
    have hc1 : Continuous (fun y : ↥(ArchToricFiber fan v) =>
        Complex.exp (-s * (archLocalLogHeight fan m (y + h_seq n • u) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (hphi_cont.comp (continuous_id.add continuous_const))))
    have hc2 : Continuous (fun y : ↥(ArchToricFiber fan v) =>
        Complex.exp (-s * (archLocalLogHeight fan m y : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hphi_cont))
    have hc3 : Continuous (fun y : ↥(ArchToricFiber fan v) =>
        Complex.exp (-2 * Real.pi * Complex.I * (ℓ_v y : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hℓ_cont))
    exact (continuous_const.mul (hc1.sub hc2)).mul hc3
  let M_u : ℝ := max (archLocalLogHeight fan m u) (archLocalLogHeight fan m (-u))
  have hMu_nn : 0 ≤ M_u :=
    (fanLogAnticanonical_nonneg fan hm_pos (cocharRealOfCone fan u.1)).trans (le_max_left _ _)
  let bound (y : ↥(ArchToricFiber fan v)) : ℝ :=
    (‖s‖ * M_u * Real.exp (‖s‖ * M_u)) * Real.exp (-s.re * archLocalLogHeight fan m y)
  have hbound_int : Integrable bound (archFiberHaar fan v) := by
    have hs_re : 0 < (s.re : ℂ).re := by simpa using hs
    have hint_real_c :=
      (archFiberTransform_eq_coneSum fan hm_pos v hs_re
        (0 : ↥(ArchToricFiber fan v) →ₗ[ℝ] ℝ)).1.norm
    have hnorm_eq :
        (fun y : ↥(ArchToricFiber fan v) =>
          ‖Complex.exp (-(s.re : ℂ) * (archLocalLogHeight fan m y : ℂ) -
            2 * Real.pi * Complex.I *
              (((0 : ↥(ArchToricFiber fan v) →ₗ[ℝ] ℝ) y : ℝ) : ℂ))‖) =
        fun y => Real.exp (-s.re * archLocalLogHeight fan m y) := by
      funext y
      rw [Complex.norm_exp]
      simp
    rw [hnorm_eq] at hint_real_c
    exact hint_real_c.const_mul (‖s‖ * M_u * Real.exp (‖s‖ * M_u))
  have hF_le_bound (n : ℕ) (y : ↥(ArchToricFiber fan v)) : ‖F_seq n y‖ ≤ bound y := by
    let Δ : ℝ := archLocalLogHeight fan m (y + h_seq n • u) - archLocalLogHeight fan m y
    have hΔ_le : |Δ| ≤ M_u * h_seq n :=
      abs_archLocalLogHeight_add_smul_sub_le fan h_nef y u (hh_pos n).le
    have hF_fact : F_seq n y =
        f y * ((((h_seq n : ℝ) : ℂ))⁻¹ * (Complex.exp (-s * (Δ : ℂ)) - 1)) := by
      dsimp only [F_seq, f, Δ]
      have hexp1 :
          Complex.exp (-s * (archLocalLogHeight fan m (y + h_seq n • u) : ℂ)) =
            Complex.exp (-s * (archLocalLogHeight fan m y : ℂ)) *
              Complex.exp (-s * ((archLocalLogHeight fan m (y + h_seq n • u) -
                archLocalLogHeight fan m y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp2 :
          Complex.exp (-s * (archLocalLogHeight fan m y : ℂ) -
              2 * Real.pi * Complex.I * (ℓ_v y : ℂ)) =
            Complex.exp (-s * (archLocalLogHeight fan m y : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (ℓ_v y : ℂ)) := by
        rw [sub_eq_add_neg, Complex.exp_add]
        congr 2
        ring
      rw [hexp1, hexp2]
      ring
    rw [hF_fact, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hh_pos n).le]
    have hf_norm : ‖f y‖ = Real.exp (-s.re * archLocalLogHeight fan m y) := by
      dsimp only [f]
      rw [Complex.norm_exp]
      simp [Complex.sub_re, Complex.mul_re]
    rw [hf_norm]
    have hw_norm : ‖-s * (Δ : ℂ)‖ ≤ ‖s‖ * M_u * h_seq n := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖s‖ * |Δ| ≤ ‖s‖ * (M_u * h_seq n) :=
          mul_le_mul_of_nonneg_left hΔ_le (norm_nonneg s)
        _ = ‖s‖ * M_u * h_seq n := by ring
    have hw_le_M : ‖-s * (Δ : ℂ)‖ ≤ ‖s‖ * M_u :=
      hw_norm.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg s) hMu_nn) (hh_le1 n))
    have hexp_diff : ‖Complex.exp (-s * (Δ : ℂ)) - 1‖ ≤
        (‖s‖ * M_u * h_seq n) * Real.exp (‖s‖ * M_u) :=
      (norm_cexp_sub_one_le (-s * (Δ : ℂ))).trans
        (mul_le_mul hw_norm (Real.exp_le_exp.mpr hw_le_M)
          (Real.exp_pos _).le (by positivity))
    have hquot_le : (h_seq n)⁻¹ * ‖Complex.exp (-s * (Δ : ℂ)) - 1‖ ≤
        ‖s‖ * M_u * Real.exp (‖s‖ * M_u) := by
      calc
        (h_seq n)⁻¹ * ‖Complex.exp (-s * (Δ : ℂ)) - 1‖
          ≤ (h_seq n)⁻¹ * ((‖s‖ * M_u * h_seq n) * Real.exp (‖s‖ * M_u)) :=
            mul_le_mul_of_nonneg_left hexp_diff (inv_nonneg.mpr (hh_pos n).le)
        _ = ‖s‖ * M_u * Real.exp (‖s‖ * M_u) := by
            have hne : h_seq n ≠ 0 := (hh_pos n).ne'
            field_simp [hne]
    dsimp only [bound]
    calc
      Real.exp (-s.re * archLocalLogHeight fan m y) *
          ((h_seq n)⁻¹ * ‖Complex.exp (-s * (Δ : ℂ)) - 1‖)
        ≤ Real.exp (-s.re * archLocalLogHeight fan m y) *
            (‖s‖ * M_u * Real.exp (‖s‖ * M_u)) :=
          mul_le_mul_of_nonneg_left hquot_le (Real.exp_pos _).le
      _ = (‖s‖ * M_u * Real.exp (‖s‖ * M_u)) *
            Real.exp (-s.re * archLocalLogHeight fan m y) := mul_comm _ _
  -- Exact evaluation of ∫ F_seq n via right-translation invariance of archFiberHaar:
  have hint_F_eq (n : ℕ) :
      (∫ y : ↥(ArchToricFiber fan v), F_seq n y ∂(archFiberHaar fan v)) =
        ((((h_seq n : ℝ) : ℂ))⁻¹ *
          (Complex.exp ((2 * Real.pi * Complex.I * (ℓ_v u : ℂ)) * ((h_seq n : ℝ) : ℂ)) - 1)) *
          archFiberTransform fan m v s ℓ_v := by
    let phase : ℂ :=
      Complex.exp ((2 * Real.pi * Complex.I * (ℓ_v u : ℂ)) * ((h_seq n : ℝ) : ℂ))
    have hshift_int : Integrable (fun y => f (y + h_seq n • u)) (archFiberHaar fan v) := by
      have hmp : MeasurePreserving
          (MeasurableEquiv.addRight (h_seq n • u)) (archFiberHaar fan v) (archFiberHaar fan v) :=
        measurePreserving_add_right (archFiberHaar fan v) (h_seq n • u)
      exact (hmp.integrable_comp_emb
        (MeasurableEquiv.addRight (h_seq n • u)).measurableEmbedding).mpr hf_int
    have hF_split : F_seq n = fun y =>
        (((h_seq n : ℝ) : ℂ))⁻¹ * (phase * f (y + h_seq n • u) - f y) := by
      funext y
      dsimp only [F_seq, f, phase]
      have hℓ_add : (ℓ_v (y + h_seq n • u) : ℂ) = (ℓ_v y : ℂ) + (h_seq n : ℂ) * (ℓ_v u : ℂ) := by
        rw [map_add, map_smul, smul_eq_mul]
        push_cast
        rfl
      have hprod :
          Complex.exp ((2 * Real.pi * Complex.I * (ℓ_v u : ℂ)) * ((h_seq n : ℝ) : ℂ)) *
            Complex.exp (-s * (archLocalLogHeight fan m (y + h_seq n • u) : ℂ) -
              2 * Real.pi * Complex.I * (ℓ_v (y + h_seq n • u) : ℂ)) =
          Complex.exp (-s * (archLocalLogHeight fan m (y + h_seq n • u) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ_v y : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hℓ_add]
        congr 1
        ring
      calc
        (((h_seq n : ℝ) : ℂ))⁻¹ *
            (Complex.exp (-s * (archLocalLogHeight fan m (y + h_seq n • u) : ℂ)) -
              Complex.exp (-s * (archLocalLogHeight fan m y : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ_v y : ℂ))
          = (((h_seq n : ℝ) : ℂ))⁻¹ *
              (Complex.exp (-s * (archLocalLogHeight fan m (y + h_seq n • u) : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (ℓ_v y : ℂ)) -
              Complex.exp (-s * (archLocalLogHeight fan m y : ℂ) -
                2 * Real.pi * Complex.I * (ℓ_v y : ℂ))) := by
            have hneg_e :
                -(2 * Real.pi * Complex.I * (ℓ_v y : ℂ)) =
                  -2 * Real.pi * Complex.I * (ℓ_v y : ℂ) := by ring
            rw [sub_eq_add_neg (-s * _), Complex.exp_add, hneg_e]
            ring
        _ = _ := by rw [← hprod]
    rw [hF_split, integral_const_mul,
      integral_sub (hshift_int.const_mul phase) hf_int,
      integral_const_mul, integral_add_right_eq_self f (h_seq n • u)]
    change (((h_seq n : ℝ) : ℂ))⁻¹ *
        (phase * archFiberTransform fan m v s ℓ_v - archFiberTransform fan m v s ℓ_v) = _
    ring
  have htend_lhs :
      Tendsto (fun n : ℕ => ∫ y : ↥(ArchToricFiber fan v), F_seq n y ∂(archFiberHaar fan v))
        atTop (𝓝 ((2 * Real.pi * Complex.I * (ℓ_v u : ℂ)) * archFiberTransform fan m v s ℓ_v)) := by
    simp_rw [hint_F_eq]
    exact (tendsto_cexp_diff_quot (2 * Real.pi * Complex.I * (ℓ_v u : ℂ))).mul_const _
  -- Pointwise a.e. limit function on the open maximal face cones:
  let F_lim (y : ↥(ArchToricFiber fan v)) : ℂ :=
    ∑ F : ↥(maxArchFaces fan v),
      (openArchFaceCone fan v F.1).indicator
        (fun z => -s * (faceSlopeLin fan m v F.1 F.2 u : ℂ) * f z) y
  have hae_lim : ∀ᵐ y ∂(archFiberHaar fan v),
      Tendsto (fun n : ℕ => F_seq n y) atTop (𝓝 (F_lim y)) := by
    have hae_mem : ∀ᵐ y ∂(archFiberHaar fan v),
        y ∈ ⋃ F ∈ maxArchFaces fan v, openArchFaceCone fan v F := by
      exact (ae_biUnion_maxArchFaces fan v).mono fun y hy => hy.mpr trivial
    refine hae_mem.mono fun y hy => ?_
    obtain ⟨F₀, hF₀, hy_F₀⟩ := Set.mem_iUnion₂.mp hy
    let F_sub : ↥(maxArchFaces fan v) := ⟨F₀, hF₀⟩
    have hF_lim_y : F_lim y = -s * (faceSlopeLin fan m v F₀ hF₀ u : ℂ) * f y := by
      dsimp only [F_lim]
      rw [Finset.sum_eq_single F_sub]
      · exact Set.indicator_of_mem hy_F₀ _
      · intro F' _ hne
        have hne_val : F'.1 ≠ F₀ := fun h => hne (Subtype.ext h)
        have hdisj := disjoint_openArchFaceCone
          (Finset.mem_filter.mp F'.2).2.1 (Finset.mem_filter.mp hF₀).2.1 hne_val
        exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hy_F₀) _
      · intro h; exact (h (Finset.mem_univ F_sub)).elim
    rw [hF_lim_y]
    have hopen := isOpen_openArchFaceCone fan v hF₀
    have ht_cont : Continuous (fun t : ℝ => y + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds0 : (fun t : ℝ => y + t • u) ⁻¹' openArchFaceCone fan v F₀ ∈ 𝓝 (0 : ℝ) := by
      refine (hopen.preimage ht_cont).mem_nhds ?_
      change y + (0 : ℝ) • u ∈ openArchFaceCone fan v F₀
      simpa using hy_F₀
    have hseq0 : Tendsto h_seq atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      exact h1.inv_tendsto_atTop
    have hev_in : ∀ᶠ n : ℕ in atTop, y + h_seq n • u ∈ openArchFaceCone fan v F₀ :=
      hseq0.eventually hnhds0
    have htend_q := (tendsto_cexp_diff_quot (-s * (faceSlopeLin fan m v F₀ hF₀ u : ℂ))).const_mul
      (f y)
    rw [mul_comm (f y) _] at htend_q
    refine htend_q.congr' ?_
    filter_upwards [hev_in] with n hn_in
    have hdiff_slope :
        archLocalLogHeight fan m (y + h_seq n • u) - archLocalLogHeight fan m y =
          faceSlopeLin fan m v F₀ hF₀ u * h_seq n := by
      rw [archLocalLogHeight_on_maxFace fan m v hF₀ hn_in,
        archLocalLogHeight_on_maxFace fan m v hF₀ hy_F₀,
        ← faceSlopeLin_apply fan m v hF₀ (y + h_seq n • u),
        ← faceSlopeLin_apply fan m v hF₀ y,
        map_add, map_smul, smul_eq_mul]
      ring
    dsimp only [F_seq, f]
    have hexp_eq :
        Complex.exp (-s * (archLocalLogHeight fan m (y + h_seq n • u) : ℂ)) =
          Complex.exp (-s * (archLocalLogHeight fan m y : ℂ)) *
            Complex.exp ((-s * (faceSlopeLin fan m v F₀ hF₀ u : ℂ)) * ((h_seq n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have h1 : (archLocalLogHeight fan m (y + h_seq n • u) : ℂ) =
          (archLocalLogHeight fan m y : ℂ) +
            (faceSlopeLin fan m v F₀ hF₀ u : ℂ) * ((h_seq n : ℝ) : ℂ) := by
        have h2 : archLocalLogHeight fan m (y + h_seq n • u) =
            archLocalLogHeight fan m y + faceSlopeLin fan m v F₀ hF₀ u * h_seq n := by
          linarith [hdiff_slope]
        exact_mod_cast h2
      rw [h1]
      ring
    have hneg_e :
        -(2 * Real.pi * Complex.I * (ℓ_v y : ℂ)) =
          -2 * Real.pi * Complex.I * (ℓ_v y : ℂ) := by ring
    rw [hexp_eq, sub_eq_add_neg (-s * (archLocalLogHeight fan m y : ℂ)),
      Complex.exp_add, hneg_e]
    dsimp only [h_seq]
    ring
  have htend_dom :
      Tendsto (fun n : ℕ => ∫ y : ↥(ArchToricFiber fan v), F_seq n y ∂(archFiberHaar fan v))
        atTop (𝓝 (∫ y : ↥(ArchToricFiber fan v), F_lim y ∂(archFiberHaar fan v))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence bound
      (fun n => (hF_cont n).aestronglyMeasurable) hbound_int
      (fun n => .of_forall (hF_le_bound n)) hae_lim
  have heq_lim :
      (2 * Real.pi * Complex.I * (ℓ_v u : ℂ)) * archFiberTransform fan m v s ℓ_v =
        ∫ y : ↥(ArchToricFiber fan v), F_lim y ∂(archFiberHaar fan v) :=
    tendsto_nhds_unique htend_lhs htend_dom
  rw [heq_lim]
  dsimp only [F_lim]
  have hint_ind (F : ↥(maxArchFaces fan v)) :
      Integrable
        ((openArchFaceCone fan v F.1).indicator
          (fun z => -s * (faceSlopeLin fan m v F.1 F.2 u : ℂ) * f z))
        (archFiberHaar fan v) :=
    (hf_int.const_mul (-s * (faceSlopeLin fan m v F.1 F.2 u : ℂ))).indicator
      (isOpen_openArchFaceCone fan v F.2).measurableSet
  rw [integral_finsetSum Finset.univ (fun F _ => hint_ind F)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [integral_indicator (isOpen_openArchFaceCone fan v F.2).measurableSet, integral_const_mul]
  have hcone : (∫ z in openArchFaceCone fan v F.1, f z ∂(archFiberHaar fan v)) =
      (basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℂ) *
        ∏ O : ↥(faceOrbits fan v F.1),
          (s * (orbitWeight m O.1 : ℂ) +
            2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹ := by
    let b := faceBasis fan v F.1 F.2
    let z_O (O : ↥(faceOrbits fan v F.1)) : ℂ :=
      s * (orbitWeight m O.1 : ℂ) +
        2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ)
    have hz_re : ∀ O : ↥(faceOrbits fan v F.1), 0 < (z_O O).re := fun O => by
      have hw_pos := orbitWeight_pos hm_pos (Finset.mem_filter.mp O.2).1
      have hre : (z_O O).re = s.re * orbitWeight m O.1 := by
        dsimp only [z_O]; simp [Complex.add_re, Complex.mul_re]
      rw [hre]; exact mul_pos hs hw_pos
    have hlap := (abstract_basis_posOrth_laplace (archFiberHaar fan v) b).2 z_O hz_re
    dsimp only at hlap
    have hC_eq := openArchFaceCone_eq_repr_pos fan v F.2
    have hC_meas := (isOpen_openArchFaceCone fan v F.2).measurableSet
    have hfg_eq : ∀ y ∈ openArchFaceCone fan v F.1,
        f y = Complex.exp (-∑ O : ↥(faceOrbits fan v F.1), z_O O * (b.repr y O : ℂ)) := by
      intro y hy
      dsimp only [f]
      rw [archLocalLogHeight_on_maxFace fan m v F.2 hy]
      have hℓ : ℓ_v y = ∑ O : ↥(faceOrbits fan v F.1), b.repr y O * ℓ_v (archOrbitVec fan v O.1) := by
        conv_lhs => rw [← b.sum_repr y]
        rw [map_sum]
        refine Finset.sum_congr rfl fun O _ => ?_
        rw [map_smul, smul_eq_mul]; dsimp only [b]; rw [faceBasis_apply]
      rw [hℓ]; congr 1; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun O _ => by dsimp only [z_O, b]; ring
    rw [setIntegral_congr_fun hC_meas hfg_eq, hC_eq]
    exact hlap.2
  rw [hcone]
  ring

/-- Uniform decay exponent parameter `θ_arch(Σ) = 1 / (2 (max_v dim V_v + 1)) > 0`. -/
def archDecayTheta {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) : ℝ :=
  1 / (2 * ((Finset.univ.sup
    (fun v : InfinitePlace K => Module.finrank ℝ ↥(ArchToricFiber fan v)) + 1 : ℕ) : ℝ))

lemma archDecayTheta_pos {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    0 < archDecayTheta fan := by
  unfold archDecayTheta
  positivity

/-- Basis `L¹`-norm of a global linear functional `ℓ : ArchToricSpace Σ →ₗ[ℝ] ℝ`. -/
def archLinNorm {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ) : ℝ :=
  ∑ v : InfinitePlace K,
    ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
      |archFiberLin fan ℓ v (archFiberBasis fan v j)|

lemma archLinNorm_nonneg {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ) :
    0 ≤ archLinNorm fan ℓ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_apply_le_archLinNorm {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) (x : ArchToricSpace fan) :
    ∃ C_x : ℝ, 0 ≤ C_x ∧
      ∀ ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ, |ℓ x| ≤ C_x * archLinNorm fan ℓ := by
  let C_x : ℝ :=
    ∑ v : InfinitePlace K,
      ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
        |(archFiberBasis fan v).repr (x v) j|
  have hCx_nn : 0 ≤ C_x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C_x, hCx_nn, fun ℓ => ?_⟩
  rw [apply_eq_sum_archFiberLin fan ℓ x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ v : InfinitePlace K, |archFiberLin fan ℓ v (x v)|)
      ≤ ∑ v : InfinitePlace K,
          ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
            |(archFiberBasis fan v).repr (x v) j| *
              |archFiberLin fan ℓ v (archFiberBasis fan v j)| := by
        refine Finset.sum_le_sum fun v _ => ?_
        conv_lhs => rw [← (archFiberBasis fan v).sum_repr (x v)]
        rw [map_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [map_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ v : InfinitePlace K,
          ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
            |(archFiberBasis fan v).repr (x v) j| * archLinNorm fan ℓ := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : |archFiberLin fan ℓ v (archFiberBasis fan v j)| ≤
            ∑ j' : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
              |archFiberLin fan ℓ v (archFiberBasis fan v j')| :=
          Finset.single_le_sum
            (f := fun j' : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)) =>
              |archFiberLin fan ℓ v (archFiberBasis fan v j')|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        exact h1.trans
          (Finset.single_le_sum
            (f := fun v' : InfinitePlace K =>
              ∑ j' : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v')),
                |archFiberLin fan ℓ v' (archFiberBasis fan v' j')|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ v))
    _ = C_x * archLinNorm fan ℓ := by
        dsimp only [C_x]
        simp_rw [← Finset.sum_mul]

private lemma norm_archFiberTransform_le {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i) (h_nef : IsLogAnticanonicalNef fan m)
    (v : InfinitePlace K) {σ_lo σ_hi : ℝ} (hσ_lo : 0 < σ_lo) (hσ_le : σ_lo ≤ σ_hi) :
    ∃ C_v : ℝ, 0 < C_v ∧
      ∀ {s : ℂ}, σ_lo ≤ s.re → s.re ≤ σ_hi →
        ∀ ℓ_v : ↥(ArchToricFiber fan v) →ₗ[ℝ] ℝ,
          ‖archFiberTransform fan m v s ℓ_v‖ ≤
            C_v * (1 + |s.im|) *
              ∑ F : ↥(maxArchFaces fan v),
                ∏ O : ↥(faceOrbits fan v F.1),
                  (1 + |orbitWeight m O.1 * s.im +
                    2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                      (-(1 + 2 * archDecayTheta fan)) := by
  let d_v : ℕ := Module.finrank ℝ ↥(ArchToricFiber fan v)
  by_cases hdv : d_v = 0
  · let C_v0 : ℝ := 1 + ∑ F : ↥(maxArchFaces fan v),
      basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2)
    have hCv0_pos : 0 < C_v0 := by
      dsimp only [C_v0]
      have hnn : (0 : ℝ) ≤ ∑ F : ↥(maxArchFaces fan v),
          basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) :=
        Finset.sum_nonneg fun F _ =>
          (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F.1 F.2)).le
      linarith
    refine ⟨C_v0, hCv0_pos, fun {s} hs_lo _ ℓ_v => ?_⟩
    have hs_pos : 0 < s.re := hσ_lo.trans_le hs_lo
    rw [(archFiberTransform_eq_coneSum fan hm_pos v hs_pos ℓ_v).2]
    have hempty_prod : ∀ F : ↥(maxArchFaces fan v),
        (faceOrbits fan v F.1) = ∅ := by
      intro F
      rw [← Finset.card_eq_zero]
      exact (Finset.mem_filter.mp F.2).2.2.trans hdv
    have hlhs_eq :
        (∑ F : ↥(maxArchFaces fan v),
          (basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℂ) *
            ∏ O : ↥(faceOrbits fan v F.1),
              (s * (orbitWeight m O.1 : ℂ) +
                2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹) =
        ((∑ F : ↥(maxArchFaces fan v),
          basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun F _ => ?_
      have hcard0 : Fintype.card ↥(faceOrbits fan v F.1) = 0 := by
        rw [Fintype.card_coe, hempty_prod F, Finset.card_empty]
      have : IsEmpty ↥(faceOrbits fan v F.1) := Fintype.card_eq_zero_iff.mp hcard0
      simp
    have hrhs_sum :
        (∑ F : ↥(maxArchFaces fan v),
          ∏ O : ↥(faceOrbits fan v F.1),
            (1 + |orbitWeight m O.1 * s.im +
              2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                (-(1 + 2 * archDecayTheta fan))) =
        (Fintype.card ↥(maxArchFaces fan v) : ℝ) := by
      have h1 : ∀ F : ↥(maxArchFaces fan v),
          (∏ O : ↥(faceOrbits fan v F.1),
            (1 + |orbitWeight m O.1 * s.im +
              2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                (-(1 + 2 * archDecayTheta fan))) = 1 := by
        intro F
        have hcard0 : Fintype.card ↥(faceOrbits fan v F.1) = 0 := by
          rw [Fintype.card_coe, hempty_prod F, Finset.card_empty]
        have : IsEmpty ↥(faceOrbits fan v F.1) := Fintype.card_eq_zero_iff.mp hcard0
        simp
      simp_rw [h1]
      simp
    rw [hlhs_eq, hrhs_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun F _ =>
        (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F.1 F.2)).le)]
    obtain ⟨F₀, hF₀⟩ := nonempty_maxArchFaces fan v
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card ↥(maxArchFaces fan v) : ℝ) := by
      have : 0 < Fintype.card ↥(maxArchFaces fan v) :=
        Fintype.card_pos_iff.mpr ⟨⟨F₀, hF₀⟩⟩
      exact_mod_cast this
    have h1_im : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc
      (∑ F : ↥(maxArchFaces fan v),
          basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2))
        ≤ C_v0 := by dsimp only [C_v0]; linarith
      _ = C_v0 * 1 * 1 := by ring
      _ ≤ C_v0 * (1 + |s.im|) * (Fintype.card ↥(maxArchFaces fan v) : ℝ) := by
          have h1 : C_v0 * 1 ≤ C_v0 * (1 + |s.im|) :=
            mul_le_mul_of_nonneg_left h1_im hCv0_pos.le
          exact (mul_le_mul_of_nonneg_right h1 zero_le_one).trans
            (mul_le_mul_of_nonneg_left hcard_ge1 (mul_nonneg hCv0_pos.le (by linarith)))
  · have hdv_pos : 0 < d_v := Nat.pos_of_ne_zero hdv
    -- Minimum orbit weight across all orbits in archRayOrbits fan v:
    let α_min : ℝ :=
      if hne : (archRayOrbits fan v).Nonempty then
        (archRayOrbits fan v).inf' hne (orbitWeight m)
      else 1
    have hα_min_pos : 0 < α_min := by
      dsimp only [α_min]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]
        exact fun O hO => orbitWeight_pos hm_pos hO
      · exact zero_lt_one
    have hα_le : ∀ O ∈ archRayOrbits fan v, α_min ≤ orbitWeight m O := by
      intro O hO
      dsimp only [α_min]
      have hne : (archRayOrbits fan v).Nonempty := ⟨O, hO⟩
      simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le (orbitWeight m) hO
    let c₀ : ℝ := min (σ_lo * α_min) 1 / 2
    have hc₀_pos : 0 < c₀ := half_pos (lt_min (mul_pos hσ_lo hα_min_pos) zero_lt_one)
    let C_den : ℝ := (c₀ ^ d_v)⁻¹
    have hCden_pos : 0 < C_den := inv_pos.mpr (pow_pos hc₀_pos d_v)
    let J_max : ℝ := 1 + ∑ F : ↥(maxArchFaces fan v),
      basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2)
    have hJmax_pos : 0 < J_max := by
      dsimp only [J_max]
      have hnn : (0 : ℝ) ≤ ∑ F : ↥(maxArchFaces fan v),
          basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) :=
        Finset.sum_nonneg fun F _ =>
          (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F.1 F.2)).le
      linarith
    let S_slope : ℝ := 1 + ∑ j : Fin d_v, ∑ F : ↥(maxArchFaces fan v),
      |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|
    have hSslope_pos : 0 < S_slope := by
      dsimp only [S_slope]
      have hnn : (0 : ℝ) ≤ ∑ j : Fin d_v, ∑ F : ↥(maxArchFaces fan v),
          |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    let C_direct : ℝ := J_max * C_den
    let C_hoff : ℝ := (2 * Real.pi)⁻¹ * (σ_hi + 1) * S_slope * J_max * C_den
    have hCdir_pos : 0 < C_direct := mul_pos hJmax_pos hCden_pos
    have hChoff_pos : 0 < C_hoff := by
      dsimp only [C_hoff]
      have hσh : 0 < σ_hi + 1 := by linarith
      positivity
    let M_orb : ℝ := 1 +
      (∑ O ∈ archRayOrbits fan v, orbitWeight m O) +
      2 * Real.pi * ∑ O ∈ archRayOrbits fan v, ∑ j : Fin d_v,
        |(archFiberBasis fan v).repr (archOrbitVec fan v O) j|
    have hMorb_ge1 : 1 ≤ M_orb := by
      dsimp only [M_orb]
      have h1 : (0 : ℝ) ≤ ∑ O ∈ archRayOrbits fan v, orbitWeight m O :=
        Finset.sum_nonneg fun O hO => (orbitWeight_pos hm_pos hO).le
      have h2 : (0 : ℝ) ≤ 2 * Real.pi * ∑ O ∈ archRayOrbits fan v, ∑ j : Fin d_v,
          |(archFiberBasis fan v).repr (archOrbitVec fan v O) j| :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
    let C_v : ℝ := (C_direct + C_hoff) * M_orb
    have hCv_pos : 0 < C_v := mul_pos (add_pos hCdir_pos hChoff_pos) (zero_lt_one.trans_le hMorb_ge1)
    refine ⟨C_v, hCv_pos, fun {s} hs_lo hs_hi ℓ_v => ?_⟩
    have hs_pos : 0 < s.re := hσ_lo.trans_le hs_lo
    let P_F (F : ↥(maxArchFaces fan v)) : ℝ :=
      ∏ O : ↥(faceOrbits fan v F.1),
        (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^ (-1 : ℝ)
    have hden_prod_le (F : ↥(maxArchFaces fan v)) :
        ‖∏ O : ↥(faceOrbits fan v F.1),
          (s * (orbitWeight m O.1 : ℂ) +
            2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹‖ ≤
          C_den * P_F F := by
      rw [norm_prod]
      have hfac : ∀ O : ↥(faceOrbits fan v F.1),
          ‖(s * (orbitWeight m O.1 : ℂ) +
              2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹‖ ≤
            c₀⁻¹ *
              (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                (-1 : ℝ) := by
        intro O
        let z : ℂ := s * (orbitWeight m O.1 : ℂ) +
          2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ)
        have hO_orb := (Finset.mem_filter.mp O.2).1
        have hw_pos := orbitWeight_pos hm_pos hO_orb
        have hz_re : σ_lo * α_min ≤ z.re := by
          have hre : z.re = s.re * orbitWeight m O.1 := by
            dsimp only [z]; simp [Complex.add_re, Complex.mul_re]
          rw [hre]
          exact mul_le_mul hs_lo (hα_le O.1 hO_orb) hα_min_pos.le hs_pos.le
        have hz_im : z.im = orbitWeight m O.1 * s.im +
            2 * Real.pi * ℓ_v (archOrbitVec fan v O.1) := by
          dsimp only [z]; simp [Complex.add_im, Complex.mul_im]; ring
        have hre_norm : min (σ_lo * α_min) 1 ≤ ‖z‖ := by
          have h1 := Complex.abs_re_le_norm z
          have h2 : σ_lo * α_min ≤ |z.re| := hz_re.trans (le_abs_self _)
          exact (min_le_left _ _).trans (h2.trans h1)
        have him_norm : min (σ_lo * α_min) 1 * |z.im| ≤ ‖z‖ := by
          calc
            min (σ_lo * α_min) 1 * |z.im| ≤ 1 * |z.im| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
            _ = |z.im| := one_mul _
            _ ≤ ‖z‖ := Complex.abs_im_le_norm z
        have hlb : c₀ * (1 + |z.im|) ≤ ‖z‖ := by
          dsimp only [c₀]; linarith
        have hpos_lb : 0 < c₀ * (1 + |z.im|) :=
          mul_pos hc₀_pos (by linarith [abs_nonneg z.im])
        rw [norm_inv]
        have hinv := inv_anti₀ hpos_lb hlb
        rw [mul_inv, ← Real.rpow_neg_one (1 + |z.im|), hz_im] at hinv
        exact hinv
      have hcard_F : Fintype.card ↥(faceOrbits fan v F.1) = d_v := by
        rw [Fintype.card_coe]; exact (Finset.mem_filter.mp F.2).2.2
      calc
        (∏ O : ↥(faceOrbits fan v F.1),
          ‖(s * (orbitWeight m O.1 : ℂ) +
              2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹‖)
          ≤ ∏ O : ↥(faceOrbits fan v F.1),
              (c₀⁻¹ *
                (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                  (-1 : ℝ)) :=
            finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => norm_nonneg _)
              (fun O _ => hfac O)
        _ = C_den * P_F F := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_F, inv_pow]
    -- Direct bound:
    have hdir_bound : ‖archFiberTransform fan m v s ℓ_v‖ ≤
        C_direct * ∑ F : ↥(maxArchFaces fan v), P_F F := by
      have heq := (archFiberTransform_eq_coneSum fan hm_pos v hs_pos ℓ_v).2
      calc
        ‖archFiberTransform fan m v s ℓ_v‖
          ≤ ∑ F : ↥(maxArchFaces fan v),
              basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) *
                (C_den * P_F F) := by
            rw [heq]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F _ => ?_)
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg
                (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F.1 F.2)).le]
            exact mul_le_mul_of_nonneg_left (hden_prod_le F)
              (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F.1 F.2)).le
        _ ≤ ∑ F : ↥(maxArchFaces fan v), J_max * (C_den * P_F F) := by
            refine Finset.sum_le_sum fun F _ => ?_
            have hJ_le : basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) ≤
                J_max := by
              dsimp only [J_max]
              have h1 := Finset.single_le_sum
                (f := fun F' : ↥(maxArchFaces fan v) =>
                  basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F'.1 F'.2))
                (fun F' _ =>
                  (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F'.1 F'.2)).le)
                (Finset.mem_univ F)
              linarith
            have hPF_nn : 0 ≤ C_den * P_F F :=
              mul_nonneg hCden_pos.le (Finset.prod_nonneg fun O _ =>
                Real.rpow_nonneg (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
                  2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))]) _)
            exact mul_le_mul_of_nonneg_right hJ_le hPF_nn
        _ = C_direct * ∑ F : ↥(maxArchFaces fan v), P_F F := by
            dsimp only [C_direct]
            simp_rw [← mul_assoc, ← Finset.mul_sum]
    -- Hoffmann bound summed over j : Fin d_v:
    let ℓ_norm : ℝ := ∑ j : Fin d_v, |ℓ_v (archFiberBasis fan v j)|
    have hℓ_norm_nn : 0 ≤ ℓ_norm := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnorm_s : ‖s‖ ≤ (σ_hi + 1) * (1 + |s.im|) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos hs_pos] at h1
      have hσ_pos : 0 < σ_hi := hσ_lo.trans_le hσ_le
      nlinarith [abs_nonneg s.im]
    have hhoff_bound : ℓ_norm * ‖archFiberTransform fan m v s ℓ_v‖ ≤
        C_hoff * (1 + |s.im|) * ∑ F : ↥(maxArchFaces fan v), P_F F := by
      have hj_bound (j : Fin d_v) :
          (2 * Real.pi * |ℓ_v (archFiberBasis fan v j)|) *
              ‖archFiberTransform fan m v s ℓ_v‖ ≤
            (σ_hi + 1) * (1 + |s.im|) *
              (∑ F : ↥(maxArchFaces fan v),
                |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|) *
              J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F := by
        have hid := congrArg norm
          (archFiberTransform_hoffmann fan hm_pos h_nef v hs_pos ℓ_v (archFiberBasis fan v j))
        have hlhs_norm :
            ‖(2 * Real.pi * Complex.I * (ℓ_v (archFiberBasis fan v j) : ℂ)) *
                archFiberTransform fan m v s ℓ_v‖ =
              (2 * Real.pi * |ℓ_v (archFiberBasis fan v j)|) *
                ‖archFiberTransform fan m v s ℓ_v‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
        rw [hlhs_norm, norm_mul, norm_neg] at hid
        have hsum_norm :
            ‖∑ F : ↥(maxArchFaces fan v),
              (faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j) : ℂ) *
                ((basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℂ) *
                  ∏ O : ↥(faceOrbits fan v F.1),
                    (s * (orbitWeight m O.1 : ℂ) +
                      2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹)‖ ≤
              (∑ F' : ↥(maxArchFaces fan v),
                |faceSlopeLin fan m v F'.1 F'.2 (archFiberBasis fan v j)|) *
                J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F := by
          refine (norm_sum_le _ _).trans ?_
          calc
            (∑ F : ↥(maxArchFaces fan v),
              ‖(faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j) : ℂ) *
                ((basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) : ℂ) *
                  ∏ O : ↥(faceOrbits fan v F.1),
                    (s * (orbitWeight m O.1 : ℂ) +
                      2 * Real.pi * Complex.I * (ℓ_v (archOrbitVec fan v O.1) : ℂ))⁻¹)‖)
              ≤ ∑ F : ↥(maxArchFaces fan v),
                  ((∑ F' : ↥(maxArchFaces fan v),
                    |faceSlopeLin fan m v F'.1 F'.2 (archFiberBasis fan v j)|) *
                    (J_max * (C_den * P_F F))) := by
                refine Finset.sum_le_sum fun F _ => ?_
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  Complex.norm_real, Real.norm_of_nonneg
                    (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F.1 F.2)).le]
                have hsl_le :
                    |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)| ≤
                      ∑ F' : ↥(maxArchFaces fan v),
                        |faceSlopeLin fan m v F'.1 F'.2 (archFiberBasis fan v j)| :=
                  Finset.single_le_sum
                    (f := fun F' : ↥(maxArchFaces fan v) =>
                      |faceSlopeLin fan m v F'.1 F'.2 (archFiberBasis fan v j)|)
                    (fun _ _ => abs_nonneg _) (Finset.mem_univ F)
                have hJ_le :
                    basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F.1 F.2) ≤ J_max := by
                  dsimp only [J_max]
                  have h1 := Finset.single_le_sum
                    (f := fun F' : ↥(maxArchFaces fan v) =>
                      basisHaarJacobian (archFiberHaar fan v) (faceBasis fan v F'.1 F'.2))
                    (fun F' _ => (basisHaarJacobian_pos (archFiberHaar fan v)
                      (faceBasis fan v F'.1 F'.2)).le)
                    (Finset.mem_univ F)
                  linarith
                exact mul_le_mul hsl_le
                  (mul_le_mul hJ_le (hden_prod_le F) (norm_nonneg _) hJmax_pos.le)
                  (mul_nonneg
                    (basisHaarJacobian_pos (archFiberHaar fan v) (faceBasis fan v F.1 F.2)).le
                    (norm_nonneg _))
                  (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            _ = (∑ F' : ↥(maxArchFaces fan v),
                  |faceSlopeLin fan m v F'.1 F'.2 (archFiberBasis fan v j)|) *
                  J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F := by
                simp_rw [← mul_assoc, ← Finset.mul_sum]
        rw [hid]
        calc
          ‖s‖ * _ ≤ ((σ_hi + 1) * (1 + |s.im|)) *
              ((∑ F' : ↥(maxArchFaces fan v),
                |faceSlopeLin fan m v F'.1 F'.2 (archFiberBasis fan v j)|) *
                J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F) :=
            mul_le_mul hnorm_s hsum_norm (norm_nonneg _)
              (mul_nonneg (by linarith) (by linarith [abs_nonneg s.im]))
          _ = _ := by ring
      have hsum_j := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj_bound j
      have hlhs_j :
          (∑ j : Fin d_v, (2 * Real.pi * |ℓ_v (archFiberBasis fan v j)|) *
              ‖archFiberTransform fan m v s ℓ_v‖) =
            (2 * Real.pi) * (ℓ_norm * ‖archFiberTransform fan m v s ℓ_v‖) := by
        dsimp only [ℓ_norm]
        rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      rw [hlhs_j] at hsum_j
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hrhs_j :
          (∑ j : Fin d_v,
            (σ_hi + 1) * (1 + |s.im|) *
              (∑ F : ↥(maxArchFaces fan v),
                |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|) *
              J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F) ≤
          (2 * Real.pi) * (C_hoff * (1 + |s.im|) * ∑ F : ↥(maxArchFaces fan v), P_F F) := by
        have hPF_sum_nn : 0 ≤ ∑ F : ↥(maxArchFaces fan v), P_F F :=
          Finset.sum_nonneg fun F _ => Finset.prod_nonneg fun O _ =>
            Real.rpow_nonneg (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
              2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))]) _
        have hfact :
            (∑ j : Fin d_v,
              (σ_hi + 1) * (1 + |s.im|) *
                (∑ F : ↥(maxArchFaces fan v),
                  |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|) *
                J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F) =
            (σ_hi + 1) * (1 + |s.im|) *
              (∑ j : Fin d_v, ∑ F : ↥(maxArchFaces fan v),
                |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|) *
              J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F := by
          let K_const : ℝ :=
            (σ_hi + 1) * (1 + |s.im|) * J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F
          have h1 :
              (∑ j : Fin d_v,
                (σ_hi + 1) * (1 + |s.im|) *
                  (∑ F : ↥(maxArchFaces fan v),
                    |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|) *
                  J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F) =
              ∑ j : Fin d_v,
                (∑ F : ↥(maxArchFaces fan v),
                  |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|) * K_const :=
            Finset.sum_congr rfl fun j _ => by dsimp only [K_const]; ring
          rw [h1, ← Finset.sum_mul]
          dsimp only [K_const]
          ring
        rw [hfact]
        have hsl_le :
            (∑ j : Fin d_v, ∑ F : ↥(maxArchFaces fan v),
              |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|) ≤ S_slope := by
          dsimp only [S_slope]; linarith
        have h2pi_cancel : (2 * Real.pi) * C_hoff =
            (σ_hi + 1) * S_slope * J_max * C_den := by
          dsimp only [C_hoff]
          field_simp [h2pi_pos.ne']
        calc
          (σ_hi + 1) * (1 + |s.im|) *
              (∑ j : Fin d_v, ∑ F : ↥(maxArchFaces fan v),
                |faceSlopeLin fan m v F.1 F.2 (archFiberBasis fan v j)|) *
              J_max * C_den * ∑ F : ↥(maxArchFaces fan v), P_F F
            ≤ (σ_hi + 1) * (1 + |s.im|) * S_slope * J_max * C_den *
                ∑ F : ↥(maxArchFaces fan v), P_F F := by
              have hc_nn : 0 ≤ (σ_hi + 1) * (1 + |s.im|) :=
                mul_nonneg (by linarith) (by linarith [abs_nonneg s.im])
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsl_le hc_nn) hJmax_pos.le) hCden_pos.le)
                hPF_sum_nn
          _ = ((2 * Real.pi) * C_hoff) * (1 + |s.im|) *
                ∑ F : ↥(maxArchFaces fan v), P_F F := by
              rw [h2pi_cancel]; ring
          _ = (2 * Real.pi) * (C_hoff * (1 + |s.im|) * ∑ F : ↥(maxArchFaces fan v), P_F F) := by
              ring
      exact le_of_mul_le_mul_left (hsum_j.trans hrhs_j) h2pi_pos
    -- Combine (1 + |s.im|) * direct bound and Hoffmann bound:
    have hcomb :
        (1 + |s.im| + ℓ_norm) * ‖archFiberTransform fan m v s ℓ_v‖ ≤
          (C_direct + C_hoff) * (1 + |s.im|) * ∑ F : ↥(maxArchFaces fan v), P_F F := by
      have h1 : (1 + |s.im|) * ‖archFiberTransform fan m v s ℓ_v‖ ≤
          C_direct * (1 + |s.im|) * ∑ F : ↥(maxArchFaces fan v), P_F F := by
        calc
          (1 + |s.im|) * ‖archFiberTransform fan m v s ℓ_v‖
            ≤ (1 + |s.im|) * (C_direct * ∑ F : ↥(maxArchFaces fan v), P_F F) :=
              mul_le_mul_of_nonneg_left hdir_bound (by linarith [abs_nonneg s.im])
          _ = C_direct * (1 + |s.im|) * ∑ F : ↥(maxArchFaces fan v), P_F F := by ring
      calc
        (1 + |s.im| + ℓ_norm) * ‖archFiberTransform fan m v s ℓ_v‖
          = (1 + |s.im|) * ‖archFiberTransform fan m v s ℓ_v‖ +
              ℓ_norm * ‖archFiberTransform fan m v s ℓ_v‖ := by ring
        _ ≤ C_direct * (1 + |s.im|) * (∑ F : ↥(maxArchFaces fan v), P_F F) +
              C_hoff * (1 + |s.im|) * (∑ F : ↥(maxArchFaces fan v), P_F F) :=
            add_le_add h1 hhoff_bound
        _ = (C_direct + C_hoff) * (1 + |s.im|) * ∑ F : ↥(maxArchFaces fan v), P_F F := by ring
    have hdenom_pos : 0 < 1 + |s.im| + ℓ_norm := by linarith [abs_nonneg s.im]
    -- Distribute (1 + |s.im| + ℓ_norm)⁻¹ across the d_v factors of P_F F:
    have hPF_upgrade (F : ↥(maxArchFaces fan v)) :
        (1 + |s.im| + ℓ_norm)⁻¹ * P_F F ≤
          M_orb *
            ∏ O : ↥(faceOrbits fan v F.1),
              (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                (-(1 + 2 * archDecayTheta fan)) := by
      have hcard_F : Fintype.card ↥(faceOrbits fan v F.1) = d_v := by
        rw [Fintype.card_coe]; exact (Finset.mem_filter.mp F.2).2.2
      have hdv_ne : (d_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdv_pos.ne'
      have hfactor_ub (O : ↥(faceOrbits fan v F.1)) :
          1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)| ≤
            M_orb * (1 + |s.im| + ℓ_norm) := by
        have hO_orb := (Finset.mem_filter.mp O.2).1
        have hw_le : orbitWeight m O.1 ≤ ∑ O' ∈ archRayOrbits fan v, orbitWeight m O' :=
          Finset.single_le_sum (fun O' hO' => (orbitWeight_pos hm_pos hO').le) hO_orb
        have hℓ_wO : |ℓ_v (archOrbitVec fan v O.1)| ≤
            (∑ j : Fin d_v, |(archFiberBasis fan v).repr (archOrbitVec fan v O.1) j|) *
              ℓ_norm := by
          conv_lhs => rw [← (archFiberBasis fan v).sum_repr (archOrbitVec fan v O.1)]
          rw [map_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact Finset.single_le_sum
            (f := fun j' : Fin d_v => |ℓ_v (archFiberBasis fan v j')|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        have hsum_repr_le :
            (∑ j : Fin d_v, |(archFiberBasis fan v).repr (archOrbitVec fan v O.1) j|) ≤
              ∑ O' ∈ archRayOrbits fan v, ∑ j : Fin d_v,
                |(archFiberBasis fan v).repr (archOrbitVec fan v O') j| :=
          Finset.single_le_sum
            (f := fun O' : Finset R =>
              ∑ j : Fin d_v, |(archFiberBasis fan v).repr (archOrbitVec fan v O') j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hO_orb
        have htri :
            1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)| ≤
              1 + orbitWeight m O.1 * |s.im| +
                2 * Real.pi * |ℓ_v (archOrbitVec fan v O.1)| := by
          have h1 := abs_add_le (orbitWeight m O.1 * s.im)
            (2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))
          rw [abs_mul, abs_of_pos (orbitWeight_pos hm_pos hO_orb),
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
          linarith
        have h2 :
            1 + orbitWeight m O.1 * |s.im| +
                2 * Real.pi * |ℓ_v (archOrbitVec fan v O.1)| ≤
              M_orb * (1 + |s.im| + ℓ_norm) := by
          dsimp only [M_orb]
          have h3 : 2 * Real.pi * |ℓ_v (archOrbitVec fan v O.1)| ≤
              (2 * Real.pi * ∑ O' ∈ archRayOrbits fan v, ∑ j : Fin d_v,
                |(archFiberBasis fan v).repr (archOrbitVec fan v O') j|) * ℓ_norm := by
            calc
              2 * Real.pi * |ℓ_v (archOrbitVec fan v O.1)|
                ≤ 2 * Real.pi *
                    ((∑ j : Fin d_v, |(archFiberBasis fan v).repr (archOrbitVec fan v O.1) j|) *
                      ℓ_norm) :=
                  mul_le_mul_of_nonneg_left hℓ_wO (by positivity)
              _ ≤ 2 * Real.pi *
                    ((∑ O' ∈ archRayOrbits fan v, ∑ j : Fin d_v,
                      |(archFiberBasis fan v).repr (archOrbitVec fan v O') j|) * ℓ_norm) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hsum_repr_le hℓ_norm_nn) (by positivity)
              _ = _ := by ring
          have h4 : orbitWeight m O.1 * |s.im| ≤
              (∑ O' ∈ archRayOrbits fan v, orbitWeight m O') * |s.im| :=
            mul_le_mul_of_nonneg_right hw_le (abs_nonneg s.im)
          have hA_nn : (0 : ℝ) ≤ ∑ O' ∈ archRayOrbits fan v, orbitWeight m O' :=
            Finset.sum_nonneg fun O' hO' => (orbitWeight_pos hm_pos hO').le
          have hB_nn : (0 : ℝ) ≤ 2 * Real.pi * ∑ O' ∈ archRayOrbits fan v, ∑ j : Fin d_v,
              |(archFiberBasis fan v).repr (archOrbitVec fan v O') j| :=
            mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          nlinarith [abs_nonneg s.im]
        exact htri.trans h2
      have hprod_rpow :
          (∏ O : ↥(faceOrbits fan v F.1),
            (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
              (1 / (d_v : ℝ))) ≤
            M_orb * (1 + |s.im| + ℓ_norm) := by
        have h1 :
            (∏ O : ↥(faceOrbits fan v F.1),
              (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                (1 / (d_v : ℝ))) ≤
            ∏ _O : ↥(faceOrbits fan v F.1), (M_orb * (1 + |s.im| + ℓ_norm)) ^ (1 / (d_v : ℝ)) := by
          refine finset_prod_le_prod_real Finset.univ _ _
            (fun O _ => Real.rpow_nonneg
              (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
                2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))]) _)
            (fun O _ => Real.rpow_le_rpow
              (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
                2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))])
              (hfactor_ub O) (by positivity))
        refine h1.trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, hcard_F,
          ← Real.rpow_natCast ((M_orb * (1 + |s.im| + ℓ_norm)) ^ (1 / (d_v : ℝ))) d_v,
          ← Real.rpow_mul (mul_nonneg (zero_le_one.trans hMorb_ge1) hdenom_pos.le),
          one_div_mul_cancel hdv_ne, Real.rpow_one]
      have hpos_prod :
          0 < ∏ O : ↥(faceOrbits fan v F.1),
            (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
              (1 / (d_v : ℝ)) :=
        Finset.prod_pos fun O _ => Real.rpow_pos_of_pos
          (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
            2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))]) _
      have hinv_le :
          (1 + |s.im| + ℓ_norm)⁻¹ ≤
            M_orb *
              ∏ O : ↥(faceOrbits fan v F.1),
                (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                  (-(1 / (d_v : ℝ))) := by
        have h1 := inv_anti₀ hpos_prod hprod_rpow
        rw [mul_inv, mul_comm M_orb⁻¹ _] at h1
        have h2 := (mul_inv_le_iff₀ (zero_lt_one.trans_le hMorb_ge1)).mp h1
        rw [mul_comm] at h2
        refine h2.trans_eq ?_
        congr 1
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun O _ => ?_
        rw [← Real.rpow_neg
          (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
            2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))])]
      have hPF_nn : 0 ≤ P_F F :=
        Finset.prod_nonneg fun O _ => Real.rpow_nonneg
          (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
            2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))]) _
      have hexp_cmp : -(1 + 1 / (d_v : ℝ)) ≤ -(1 + 2 * archDecayTheta fan) := by
        have h2θ : 2 * archDecayTheta fan =
            1 / ((Finset.univ.sup
              (fun v' : InfinitePlace K => Module.finrank ℝ ↥(ArchToricFiber fan v')) + 1 : ℕ) :
                ℝ) := by
          unfold archDecayTheta
          ring
        rw [h2θ]
        have hdv_le : (d_v : ℝ) ≤
            ((Finset.univ.sup
              (fun v' : InfinitePlace K => Module.finrank ℝ ↥(ArchToricFiber fan v')) + 1 : ℕ) :
                ℝ) := by
          have hn : d_v ≤ Finset.univ.sup
              (fun v' : InfinitePlace K => Module.finrank ℝ ↥(ArchToricFiber fan v')) + 1 :=
            (Finset.le_sup (f := fun v' : InfinitePlace K =>
              Module.finrank ℝ ↥(ArchToricFiber fan v')) (Finset.mem_univ v)).trans
              (Nat.le_succ _)
          exact_mod_cast hn
        have hdiv :
            1 / ((Finset.univ.sup
              (fun v' : InfinitePlace K => Module.finrank ℝ ↥(ArchToricFiber fan v')) + 1 : ℕ) :
                ℝ) ≤ 1 / (d_v : ℝ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr hdv_pos) hdv_le
        linarith
      calc
        (1 + |s.im| + ℓ_norm)⁻¹ * P_F F
          ≤ (M_orb *
              ∏ O : ↥(faceOrbits fan v F.1),
                (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                  (-(1 / (d_v : ℝ)))) * P_F F :=
            mul_le_mul_of_nonneg_right hinv_le hPF_nn
        _ = M_orb *
              ∏ O : ↥(faceOrbits fan v F.1),
                (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                  (-(1 + 1 / (d_v : ℝ))) := by
            rw [mul_assoc]
            congr 1
            dsimp only [P_F]
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun O _ => ?_
            rw [← Real.rpow_add
              (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
                2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))])]
            congr 1
            ring
        _ ≤ M_orb *
              ∏ O : ↥(faceOrbits fan v F.1),
                (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                  (-(1 + 2 * archDecayTheta fan)) := by
            refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hMorb_ge1)
            refine finset_prod_le_prod_real Finset.univ _ _
              (fun O _ => Real.rpow_nonneg
                (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
                  2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))]) _)
              (fun O _ => Real.rpow_le_rpow_of_exponent_le
                (by linarith [abs_nonneg (orbitWeight m O.1 * s.im +
                  2 * Real.pi * ℓ_v (archOrbitVec fan v O.1))]) hexp_cmp)
    have hdiv_comb :
        ‖archFiberTransform fan m v s ℓ_v‖ ≤
          (C_direct + C_hoff) * (1 + |s.im|) *
            ∑ F : ↥(maxArchFaces fan v), ((1 + |s.im| + ℓ_norm)⁻¹ * P_F F) := by
      have h1 := (le_div_iff₀' hdenom_pos).mpr hcomb
      refine h1.trans_eq ?_
      rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun F _ => mul_comm (P_F F) _
    calc
      ‖archFiberTransform fan m v s ℓ_v‖
        ≤ (C_direct + C_hoff) * (1 + |s.im|) *
            ∑ F : ↥(maxArchFaces fan v), ((1 + |s.im| + ℓ_norm)⁻¹ * P_F F) := hdiv_comb
      _ ≤ (C_direct + C_hoff) * (1 + |s.im|) *
            ∑ F : ↥(maxArchFaces fan v),
              (M_orb *
                ∏ O : ↥(faceOrbits fan v F.1),
                  (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                    (-(1 + 2 * archDecayTheta fan))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun F _ => hPF_upgrade F)
            (mul_nonneg (add_pos hCdir_pos hChoff_pos).le (by linarith [abs_nonneg s.im]))
      _ = C_v * (1 + |s.im|) *
            ∑ F : ↥(maxArchFaces fan v),
              ∏ O : ↥(faceOrbits fan v F.1),
                (1 + |orbitWeight m O.1 * s.im + 2 * Real.pi * ℓ_v (archOrbitVec fan v O.1)|) ^
                  (-(1 + 2 * archDecayTheta fan)) := by
          dsimp only [C_v]
          rw [← Finset.mul_sum]
          ring

private def coordDualLin {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) :
    (Fin (sphericalArchRank h_aniso fan) → ℝ) →ₗ[ℝ] (ArchToricSpace fan →ₗ[ℝ] ℝ) where
  toFun ξ :=
    { toFun := fun x => ∑ k : Fin (sphericalArchRank h_aniso fan),
        ξ k * (sphericalArchBasis h_aniso fan).repr x k
      map_add' := fun x y => by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  map_add' ξ₁ ξ₂ := by
    apply LinearMap.ext; intro x
    change (∑ k, (ξ₁ k + ξ₂ k) * (sphericalArchBasis h_aniso fan).repr x k) =
      (∑ k, ξ₁ k * (sphericalArchBasis h_aniso fan).repr x k) +
        (∑ k, ξ₂ k * (sphericalArchBasis h_aniso fan).repr x k)
    simp_rw [add_mul]; exact Finset.sum_add_distrib
  map_smul' c ξ := by
    apply LinearMap.ext; intro x
    change (∑ k, (c * ξ k) * (sphericalArchBasis h_aniso fan).repr x k) =
      c * (∑ k, ξ k * (sphericalArchBasis h_aniso fan).repr x k)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma coordDualLin_sphericalCharCoord {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    {fan : SmoothCompleteToricFan M ρ R} (χ : SphericalToricChar fan) :
    coordDualLin h_aniso fan (fun k => (sphericalCharCoord h_aniso fan χ k : ℝ)) = χ.lin := by
  apply LinearMap.ext
  intro x
  exact (lin_eq_sum_sphericalCharCoord h_aniso χ x).symm

private def faceTupleFreqEquiv {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R)
    (FT : ∀ v : InfinitePlace K, ↥(maxArchFaces fan v)) :
    (Fin (sphericalArchRank h_aniso fan) → ℝ) ≃ₗ[ℝ]
      ((Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)) → ℝ) := by
  let Idx := Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)
  let f : (Fin (sphericalArchRank h_aniso fan) → ℝ) →ₗ[ℝ] (Idx → ℝ) :=
    { toFun := fun ξ idx =>
        2 * Real.pi *
          archFiberLin fan (coordDualLin h_aniso fan ξ) idx.1
            (archOrbitVec fan idx.1 idx.2.1)
      map_add' := fun ξ₁ ξ₂ => by
        funext idx
        simp [archFiberLin, map_add, mul_add]
      map_smul' := fun c ξ => by
        funext idx
        simp only [archFiberLin, map_smul, LinearMap.comp_apply, LinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
        ring }
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ξ hξ
    have hℓ0 : coordDualLin h_aniso fan ξ = 0 := by
      apply LinearMap.ext
      intro x
      rw [apply_eq_sum_archFiberLin fan (coordDualLin h_aniso fan ξ) x]
      refine Finset.sum_eq_zero fun v _ => ?_
      let b_v := faceBasis fan v (FT v).1 (FT v).2
      conv_lhs => rw [← b_v.sum_repr (x v)]
      rw [map_sum]
      refine Finset.sum_eq_zero fun O _ => ?_
      rw [map_smul, smul_eq_mul]
      have h0 : 2 * Real.pi *
          archFiberLin fan (coordDualLin h_aniso fan ξ) v (archOrbitVec fan v O.1) = 0 :=
        congrFun hξ ⟨v, O⟩
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hev0 : archFiberLin fan (coordDualLin h_aniso fan ξ) v (b_v O) = 0 := by
        dsimp only [b_v]
        rw [faceBasis_apply]
        exact (mul_eq_zero.mp h0).resolve_left h2pi
      rw [hev0, mul_zero]
    funext k
    have hev := congrArg (fun L : ArchToricSpace fan →ₗ[ℝ] ℝ =>
      L (sphericalArchBasis h_aniso fan k)) hℓ0
    dsimp only [coordDualLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hev
    rw [Module.Basis.repr_self, Finset.sum_eq_single k
      (fun j _ hj => by simp [hj])
      (fun h => (h (Finset.mem_univ k)).elim), Finsupp.single_eq_same, mul_one] at hev
    exact hev
  have hcard_idx : Fintype.card Idx = sphericalArchRank h_aniso fan := by
    dsimp only [Idx]
    rw [Fintype.card_sigma]
    have h1 : (∑ v : InfinitePlace K, Fintype.card ↥(faceOrbits fan v (FT v).1)) =
        ∑ v : InfinitePlace K, Module.finrank ℝ ↥(ArchToricFiber fan v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.card_coe]
      exact (Finset.mem_filter.mp (FT v).2).2.2
    have h2 : Module.finrank ℝ (ArchToricSpace fan) =
        ∑ v : InfinitePlace K, Module.finrank ℝ ↥(ArchToricFiber fan v) :=
      Module.finrank_pi_fintype ℝ
    have h3 : Module.finrank ℝ (ArchToricSpace fan) = sphericalArchRank h_aniso fan := by
      rw [Module.finrank_eq_card_basis (sphericalArchBasis h_aniso fan), Fintype.card_fin]
    omega
  have hdim : Module.finrank ℝ (Fin (sphericalArchRank h_aniso fan) → ℝ) =
      Module.finrank ℝ (Idx → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, hcard_idx]
  exact LinearEquiv.ofBijective f
    ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf_inj⟩

private lemma finset_sum_le_prod_one_add {α : Type*} (T : Finset α) (a : α → ℝ)
    (ha : ∀ x ∈ T, 0 ≤ a x) :
    1 + ∑ x ∈ T, a x ≤ ∏ x ∈ T, (1 + a x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T₀ hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx_nn := ha x (Finset.mem_insert_self x T₀)
    have hT_nn : 0 ≤ ∑ y ∈ T₀, a y :=
      Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have hih := ih fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have hmul_nn : 0 ≤ a x * ∑ y ∈ T₀, a y := mul_nonneg hx_nn hT_nn
    calc
      1 + (a x + ∑ y ∈ T₀, a y)
        ≤ (1 + a x) * (1 + ∑ y ∈ T₀, a y) := by nlinarith
      _ ≤ (1 + a x) * ∏ y ∈ T₀, (1 + a y) :=
          mul_le_mul_of_nonneg_left hih (by linarith)

/-- **Uniform Vertical-Strip Weighted Lattice Summability (`summable_weighted_archGlobalTransform`)**:
for every `0 ≤ θ ≤ archDecayTheta Σ` and every vertical strip `0 < σ_lo ≤ Re(s) ≤ σ_hi`, the series
of `‖archGlobalTransform Σ m s χ.lin‖ * (2 + |s.im| + archLinNorm Σ χ.lin)^θ` over
`χ : SphericalToricChar Σ` converges absolutely and is bounded by
`C_arch * (1 + |s.im|)^{|Ω_K^∞| + 1}`. -/
theorem summable_weighted_archGlobalTransform {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i) (h_nef : IsLogAnticanonicalNef fan m)
    {θ σ_lo σ_hi : ℝ} (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ archDecayTheta fan)
    (hσ_lo : 0 < σ_lo) (hσ_le : σ_lo ≤ σ_hi) :
    ∃ C_arch : ℝ, 0 < C_arch ∧
      ∀ {s : ℂ}, σ_lo ≤ s.re → s.re ≤ σ_hi →
        Summable (fun χ : SphericalToricChar fan =>
          ‖archGlobalTransform fan m s χ.lin‖ *
            (2 + |s.im| + archLinNorm fan χ.lin) ^ θ) ∧
        (∑' χ : SphericalToricChar fan,
          ‖archGlobalTransform fan m s χ.lin‖ *
            (2 + |s.im| + archLinNorm fan χ.lin) ^ θ) ≤
          C_arch * (1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1) := by
  classical
  let r_inf := sphericalArchRank h_aniso fan
  let coord := sphericalCharCoord h_aniso fan
  have hker_fin := finite_ker_sphericalCharCoord h_aniso fan
  have : Finite coord.ker := hker_fin.to_subtype
  cases nonempty_fintype coord.ker
  let K_card : ℝ := (Fintype.card coord.ker : ℝ)
  have hK_pos : 0 < K_card := Nat.cast_pos.mpr Fintype.card_pos
  choose C_v hCv_pos hCv_bd using fun v : InfinitePlace K =>
    norm_archFiberTransform_le fan hm_pos h_nef v hσ_lo hσ_le
  let TupleType := ∀ v : InfinitePlace K, ↥(maxArchFaces fan v)
  have hη_pos : 0 < archDecayTheta fan := archDecayTheta_pos fan
  choose C_lat hClat_pos hClat_bd using fun FT : TupleType =>
    abstract_lattice_freq_summable (faceTupleFreqEquiv h_aniso fan FT) hη_pos
  -- Bound archLinNorm on each face tuple FT in terms of its orbit evaluations:
  let B_FT (FT : TupleType) : ℝ :=
    1 + (2 * Real.pi)⁻¹ *
      ∑ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
        ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
          |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
            (archFiberBasis fan idx.1 j) idx.2|
  have hBFT_ge1 (FT : TupleType) : 1 ≤ B_FT FT := by
    dsimp only [B_FT]
    have hnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ *
        ∑ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
          ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
            |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
              (archFiberBasis fan idx.1 j) idx.2| :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  let W_FT (FT : TupleType) : ℝ :=
    2 + B_FT FT * (1 + ∑ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
      orbitWeight m idx.2.1)
  have hWFT_pos (FT : TupleType) : 2 ≤ W_FT FT := by
    dsimp only [W_FT]
    have h1 := hBFT_ge1 FT
    have h2 : (0 : ℝ) ≤ ∑ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
        orbitWeight m idx.2.1 :=
      Finset.sum_nonneg fun idx _ =>
        (orbitWeight_pos hm_pos (Finset.mem_filter.mp idx.2.2).1).le
    nlinarith
  let C_arch : ℝ :=
    1 + K_card * (∏ v : InfinitePlace K, C_v v) *
      ∑ FT : TupleType, ((W_FT FT) ^ θ) * C_lat FT
  have hCarch_pos : 0 < C_arch := by
    dsimp only [C_arch]
    have hprod : 0 < ∏ v : InfinitePlace K, C_v v := Finset.prod_pos fun v _ => hCv_pos v
    have hsum_nn : (0 : ℝ) ≤ ∑ FT : TupleType, ((W_FT FT) ^ θ) * C_lat FT :=
      Finset.sum_nonneg fun FT _ =>
        mul_nonneg (Real.rpow_nonneg (by linarith [hWFT_pos FT]) _) (hClat_pos FT).le
    have hmul_nn : 0 ≤ K_card * (∏ v : InfinitePlace K, C_v v) *
        ∑ FT : TupleType, ((W_FT FT) ^ θ) * C_lat FT :=
      mul_nonneg (mul_nonneg hK_pos.le hprod.le) hsum_nn
    linarith
  refine ⟨C_arch, hCarch_pos, fun {s} hs_lo hs_hi => ?_⟩
  let charTerm (χ : SphericalToricChar fan) : ℝ :=
    ‖archGlobalTransform fan m s χ.lin‖ *
      (2 + |s.im| + archLinNorm fan χ.lin) ^ θ
  have hcharTerm_nn (χ : SphericalToricChar fan) : 0 ≤ charTerm χ :=
    mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by linarith [abs_nonneg s.im, archLinNorm_nonneg fan χ.lin]) _)
  have h1_im_ge1 : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  -- Weight bound on each face tuple FT:
  have hweight_FT (FT : TupleType) (ℓ : ArchToricSpace fan →ₗ[ℝ] ℝ) :
      (2 + |s.im| + archLinNorm fan ℓ) ^ θ ≤
        ((W_FT FT) ^ θ) * (1 + |s.im|) *
          ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
            (1 + |orbitWeight m idx.2.1 * s.im +
              2 * Real.pi * archFiberLin fan ℓ idx.1
                (archOrbitVec fan idx.1 idx.2.1)|) ^ θ := by
    let Idx := Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)
    have hlin_le : archLinNorm fan ℓ ≤
        B_FT FT * ∑ idx : Idx,
          |2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)| := by
      unfold archLinNorm
      have hv_le : ∀ v : InfinitePlace K,
          (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
            |archFiberLin fan ℓ v (archFiberBasis fan v j)|) ≤
          (2 * Real.pi)⁻¹ *
            ∑ O : ↥(faceOrbits fan v (FT v).1),
              (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
                |(faceBasis fan v (FT v).1 (FT v).2).repr (archFiberBasis fan v j) O|) *
                |2 * Real.pi * archFiberLin fan ℓ v (archOrbitVec fan v O.1)| := by
        intro v
        let b_v := faceBasis fan v (FT v).1 (FT v).2
        have hj_le : ∀ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
            |archFiberLin fan ℓ v (archFiberBasis fan v j)| ≤
              (2 * Real.pi)⁻¹ *
                ∑ O : ↥(faceOrbits fan v (FT v).1),
                  |b_v.repr (archFiberBasis fan v j) O| *
                    |2 * Real.pi * archFiberLin fan ℓ v (archOrbitVec fan v O.1)| := by
          intro j
          conv_lhs => rw [← b_v.sum_repr (archFiberBasis fan v j)]
          rw [map_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun O _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul]
          have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
          have heq_O : b_v O = archOrbitVec fan v O.1 := faceBasis_apply fan v (FT v).2 O
          rw [heq_O, abs_mul, abs_of_pos h2pi_pos]
          field_simp [h2pi_pos.ne']
          exact le_rfl
        refine (Finset.sum_le_sum fun j _ => hj_le j).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun O _ => (Finset.sum_mul _ _ _).symm
      refine (Finset.sum_le_sum fun v _ => hv_le v).trans ?_
      have hsig :
          (∑ v : InfinitePlace K,
            ∑ O : ↥(faceOrbits fan v (FT v).1),
              (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
                |(faceBasis fan v (FT v).1 (FT v).2).repr (archFiberBasis fan v j) O|) *
                |2 * Real.pi * archFiberLin fan ℓ v (archOrbitVec fan v O.1)|) =
          ∑ idx : Idx,
            (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
              |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
                (archFiberBasis fan idx.1 j) idx.2|) *
              |2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)| :=
        (Fintype.sum_sigma
          (f := fun idx : Idx =>
            (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
              |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
                (archFiberBasis fan idx.1 j) idx.2|) *
              |2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)|)).symm
      rw [← Finset.mul_sum, hsig]
      have hfactor_le :
          (2 * Real.pi)⁻¹ *
            (∑ idx : Idx,
              (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
                |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
                  (archFiberBasis fan idx.1 j) idx.2|) *
                |2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)|) ≤
          B_FT FT * ∑ idx : Idx,
            |2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)| := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        dsimp only [B_FT]
        have h1 :
            (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
              |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
                (archFiberBasis fan idx.1 j) idx.2|) ≤
            ∑ idx' : Idx,
              ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx'.1)),
                |(faceBasis fan idx'.1 (FT idx'.1).1 (FT idx'.1).2).repr
                  (archFiberBasis fan idx'.1 j) idx'.2| :=
          Finset.single_le_sum
            (f := fun idx' : Idx =>
              ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx'.1)),
                |(faceBasis fan idx'.1 (FT idx'.1).1 (FT idx'.1).2).repr
                  (archFiberBasis fan idx'.1 j) idx'.2|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ idx)
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
        linarith
      exact hfactor_le
    have hsum_tri :
        (∑ idx : Idx, |2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)|) ≤
          (∑ idx : Idx, orbitWeight m idx.2.1) * |s.im| +
            ∑ idx : Idx, |orbitWeight m idx.2.1 * s.im +
              2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)| := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun idx _ => ?_
      have h1 : 2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1) =
          (orbitWeight m idx.2.1 * s.im +
            2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)) -
          orbitWeight m idx.2.1 * s.im := by ring
      have h2 := abs_sub
        (orbitWeight m idx.2.1 * s.im +
          2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1))
        (orbitWeight m idx.2.1 * s.im)
      rw [← h1] at h2
      have hw_pos := orbitWeight_pos hm_pos (Finset.mem_filter.mp idx.2.2).1
      have habs_w : |orbitWeight m idx.2.1 * s.im| = orbitWeight m idx.2.1 * |s.im| := by
        rw [abs_mul, abs_of_pos hw_pos]
      rw [habs_w] at h2
      linarith
    have hbase_le :
        2 + |s.im| + archLinNorm fan ℓ ≤
          W_FT FT * (1 + |s.im|) *
            ∏ idx : Idx,
              (1 + |orbitWeight m idx.2.1 * s.im +
                2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)|) := by
      have hprod_ge := finset_sum_le_prod_one_add (Finset.univ : Finset Idx)
        (fun idx => |orbitWeight m idx.2.1 * s.im +
          2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)|)
        (fun _ _ => abs_nonneg _)
      have hS_nn : (0 : ℝ) ≤ ∑ idx : Idx,
          |orbitWeight m idx.2.1 * s.im +
            2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hO_nn : (0 : ℝ) ≤ ∑ idx : Idx, orbitWeight m idx.2.1 :=
        Finset.sum_nonneg fun idx _ =>
          (orbitWeight_pos hm_pos (Finset.mem_filter.mp idx.2.2).1).le
      have hB_ge1 := hBFT_ge1 FT
      have hstep : 2 + |s.im| + archLinNorm fan ℓ ≤
          W_FT FT * (1 + |s.im|) *
            (1 + ∑ idx : Idx, |orbitWeight m idx.2.1 * s.im +
              2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)|) := by
        dsimp only [W_FT]
        have hlin2 : archLinNorm fan ℓ ≤
            B_FT FT * ((∑ idx : Idx, orbitWeight m idx.2.1) * |s.im| +
              ∑ idx : Idx, |orbitWeight m idx.2.1 * s.im +
                2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)|) :=
          hlin_le.trans (mul_le_mul_of_nonneg_left hsum_tri (zero_le_one.trans hB_ge1))
        set S_val : ℝ := ∑ idx : Idx, |orbitWeight m idx.2.1 * s.im +
          2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1)|
        set O_val : ℝ := ∑ idx : Idx, orbitWeight m idx.2.1
        have hp1 : 0 ≤ B_FT FT * (1 + O_val) := mul_nonneg (zero_le_one.trans hB_ge1) (by linarith)
        have hp2 : 0 ≤ |s.im| * S_val := mul_nonneg (abs_nonneg _) hS_nn
        have hp3 : 0 ≤ B_FT FT * |s.im| := mul_nonneg (zero_le_one.trans hB_ge1) (abs_nonneg _)
        have hp4 : 0 ≤ B_FT FT * (O_val * S_val) :=
          mul_nonneg (zero_le_one.trans hB_ge1) (mul_nonneg hO_nn hS_nn)
        have hp5 : 0 ≤ (B_FT FT * (1 + O_val)) * (|s.im| * S_val) := mul_nonneg hp1 hp2
        nlinarith [abs_nonneg s.im]
      exact hstep.trans
        (mul_le_mul_of_nonneg_left hprod_ge
          (mul_nonneg (by linarith [hWFT_pos FT]) (by linarith [abs_nonneg s.im])))
    have hpow_prod : ∀ (T : Finset Idx) (g : Idx → ℝ),
        (∀ x ∈ T, 0 ≤ g x) → (∏ x ∈ T, g x) ^ θ = ∏ x ∈ T, (g x) ^ θ := by
      intro T g hg
      induction T using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | insert a T₀ ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hg a (Finset.mem_insert_self a T₀))
            (Finset.prod_nonneg fun b hb => hg b (Finset.mem_insert_of_mem hb)),
          ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
    have hrpow1 := Real.rpow_le_rpow
      (by linarith [abs_nonneg s.im, archLinNorm_nonneg fan ℓ]) hbase_le hθ_nn
    rw [Real.mul_rpow
        (mul_nonneg (by linarith [hWFT_pos FT]) (by linarith [abs_nonneg s.im]))
        (Finset.prod_nonneg fun idx _ =>
          by linarith [abs_nonneg (orbitWeight m idx.2.1 * s.im +
            2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1))]),
      Real.mul_rpow (by linarith [hWFT_pos FT]) (by linarith [abs_nonneg s.im]),
      hpow_prod Finset.univ _ (fun idx _ =>
        by linarith [abs_nonneg (orbitWeight m idx.2.1 * s.im +
          2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1))])] at hrpow1
    have hθ_le1 : θ ≤ 1 := by
      refine hθ_le.trans ?_
      unfold archDecayTheta
      have hden_ge2 : (2 : ℝ) ≤ 2 * ((Finset.univ.sup
          (fun v : InfinitePlace K => Module.finrank ℝ ↥(ArchToricFiber fan v)) + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((Finset.univ.sup
            (fun v : InfinitePlace K => Module.finrank ℝ ↥(ArchToricFiber fan v)) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos _
        linarith
      exact (div_le_one (by linarith)).mpr (by linarith)
    have him_pow : (1 + |s.im|) ^ θ ≤ 1 + |s.im| := by
      calc
        (1 + |s.im|) ^ θ ≤ (1 + |s.im|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_im_ge1 hθ_le1
        _ = 1 + |s.im| := Real.rpow_one _
    refine hrpow1.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left him_pow (Real.rpow_nonneg (by linarith [hWFT_pos FT]) _))
      (Finset.prod_nonneg fun idx _ => Real.rpow_nonneg
        (by linarith [abs_nonneg (orbitWeight m idx.2.1 * s.im +
          2 * Real.pi * archFiberLin fan ℓ idx.1 (archOrbitVec fan idx.1 idx.2.1))]) _)
  -- Pointwise bound on charTerm χ as a sum over TupleType:
  let tupleLatticeTerm (FT : TupleType) (z : Fin r_inf → ℤ) : ℝ :=
    ((W_FT FT) ^ θ) *
      ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
        (1 + |orbitWeight m idx.2.1 * s.im +
          faceTupleFreqEquiv h_aniso fan FT (fun k => (z k : ℝ)) idx|) ^
            (-(1 + archDecayTheta fan))
  have hchar_le_sum (χ : SphericalToricChar fan) :
      charTerm χ ≤
        (∏ v : InfinitePlace K, C_v v) *
          ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) *
          ∑ FT : TupleType, tupleLatticeTerm FT (coord χ) := by
    have hglob :
        ‖archGlobalTransform fan m s χ.lin‖ ≤
          (∏ v : InfinitePlace K, C_v v) *
            ((1 + |s.im|) ^ Fintype.card (InfinitePlace K)) *
            ∑ FT : TupleType,
              ∏ v : InfinitePlace K,
                ∏ O : ↥(faceOrbits fan v (FT v).1),
                  (1 + |orbitWeight m O.1 * s.im +
                    2 * Real.pi * archFiberLin fan χ.lin v (archOrbitVec fan v O.1)|) ^
                      (-(1 + 2 * archDecayTheta fan)) := by
      unfold archGlobalTransform
      rw [norm_prod]
      have h1 :
          (∏ v : InfinitePlace K, ‖archFiberTransform fan m v s (archFiberLin fan χ.lin v)‖) ≤
          ∏ v : InfinitePlace K,
            (C_v v * (1 + |s.im|) *
              ∑ F : ↥(maxArchFaces fan v),
                ∏ O : ↥(faceOrbits fan v F.1),
                  (1 + |orbitWeight m O.1 * s.im +
                    2 * Real.pi * archFiberLin fan χ.lin v (archOrbitVec fan v O.1)|) ^
                      (-(1 + 2 * archDecayTheta fan))) :=
        finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => norm_nonneg _)
          (fun v _ => hCv_bd v hs_lo hs_hi (archFiberLin fan χ.lin v))
      refine h1.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    dsimp only [charTerm]
    calc
      ‖archGlobalTransform fan m s χ.lin‖ *
          (2 + |s.im| + archLinNorm fan χ.lin) ^ θ
        ≤ ((∏ v : InfinitePlace K, C_v v) *
            ((1 + |s.im|) ^ Fintype.card (InfinitePlace K)) *
            ∑ FT : TupleType,
              ∏ v : InfinitePlace K,
                ∏ O : ↥(faceOrbits fan v (FT v).1),
                  (1 + |orbitWeight m O.1 * s.im +
                    2 * Real.pi * archFiberLin fan χ.lin v (archOrbitVec fan v O.1)|) ^
                      (-(1 + 2 * archDecayTheta fan))) *
          (2 + |s.im| + archLinNorm fan χ.lin) ^ θ :=
          mul_le_mul_of_nonneg_right hglob
            (Real.rpow_nonneg (by linarith [abs_nonneg s.im, archLinNorm_nonneg fan χ.lin]) _)
      _ = (∏ v : InfinitePlace K, C_v v) *
            ((1 + |s.im|) ^ Fintype.card (InfinitePlace K)) *
            ∑ FT : TupleType,
              ((2 + |s.im| + archLinNorm fan χ.lin) ^ θ *
                ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
                  (1 + |orbitWeight m idx.2.1 * s.im +
                    2 * Real.pi * archFiberLin fan χ.lin idx.1
                      (archOrbitVec fan idx.1 idx.2.1)|) ^
                        (-(1 + 2 * archDecayTheta fan))) := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun FT _ => ?_
          rw [mul_comm]
          congr 1
          exact (Fintype.prod_sigma
            (f := fun idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)) =>
              (1 + |orbitWeight m idx.2.1 * s.im +
                2 * Real.pi * archFiberLin fan χ.lin idx.1
                  (archOrbitVec fan idx.1 idx.2.1)|) ^
                    (-(1 + 2 * archDecayTheta fan)))).symm
      _ ≤ (∏ v : InfinitePlace K, C_v v) *
            ((1 + |s.im|) ^ Fintype.card (InfinitePlace K)) *
            ∑ FT : TupleType,
              ((1 + |s.im|) * tupleLatticeTerm FT (coord χ)) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun FT _ => ?_)
            (mul_nonneg (Finset.prod_nonneg fun v _ => (hCv_pos v).le)
              (pow_nonneg (by linarith [abs_nonneg s.im]) _))
          have hw := hweight_FT FT χ.lin
          let P_neg : ℝ :=
            ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
              (1 + |orbitWeight m idx.2.1 * s.im +
                2 * Real.pi * archFiberLin fan χ.lin idx.1
                  (archOrbitVec fan idx.1 idx.2.1)|) ^
                    (-(1 + 2 * archDecayTheta fan))
          let P_pos : ℝ :=
            ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
              (1 + |orbitWeight m idx.2.1 * s.im +
                2 * Real.pi * archFiberLin fan χ.lin idx.1
                  (archOrbitVec fan idx.1 idx.2.1)|) ^ θ
          have hprod_nn : 0 ≤ P_neg :=
            Finset.prod_nonneg fun idx _ => Real.rpow_nonneg
              (by linarith [abs_nonneg (orbitWeight m idx.2.1 * s.im +
                2 * Real.pi * archFiberLin fan χ.lin idx.1
                  (archOrbitVec fan idx.1 idx.2.1))]) _
          calc
            (2 + |s.im| + archLinNorm fan χ.lin) ^ θ * P_neg
              ≤ (((W_FT FT) ^ θ) * (1 + |s.im|) * P_pos) * P_neg :=
                mul_le_mul_of_nonneg_right hw hprod_nn
            _ = (1 + |s.im|) *
                  (((W_FT FT) ^ θ) *
                    ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
                      (1 + |orbitWeight m idx.2.1 * s.im +
                        2 * Real.pi * archFiberLin fan χ.lin idx.1
                          (archOrbitVec fan idx.1 idx.2.1)|) ^
                            (θ + -(1 + 2 * archDecayTheta fan))) := by
                have hmerge : P_pos * P_neg =
                    ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
                      (1 + |orbitWeight m idx.2.1 * s.im +
                        2 * Real.pi * archFiberLin fan χ.lin idx.1
                          (archOrbitVec fan idx.1 idx.2.1)|) ^
                            (θ + -(1 + 2 * archDecayTheta fan)) := by
                  dsimp only [P_pos, P_neg]
                  rw [← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun idx _ => ?_
                  rw [← Real.rpow_add
                    (by linarith [abs_nonneg (orbitWeight m idx.2.1 * s.im +
                      2 * Real.pi * archFiberLin fan χ.lin idx.1
                        (archOrbitVec fan idx.1 idx.2.1))])]
                calc
                  (((W_FT FT) ^ θ) * (1 + |s.im|) * P_pos) * P_neg =
                      (1 + |s.im|) * (((W_FT FT) ^ θ) * (P_pos * P_neg)) := by ring
                  _ = _ := by rw [hmerge]
            _ ≤ (1 + |s.im|) * tupleLatticeTerm FT (coord χ) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ?_
                    (Real.rpow_nonneg (by linarith [hWFT_pos FT]) _))
                  (by linarith [abs_nonneg s.im])
                refine finset_prod_le_prod_real Finset.univ _ _
                  (fun idx _ => Real.rpow_nonneg
                    (by linarith [abs_nonneg (orbitWeight m idx.2.1 * s.im +
                      2 * Real.pi * archFiberLin fan χ.lin idx.1
                        (archOrbitVec fan idx.1 idx.2.1))]) _)
                  fun idx _ => ?_
                have hfreq_eq :
                    2 * Real.pi * archFiberLin fan χ.lin idx.1
                        (archOrbitVec fan idx.1 idx.2.1) =
                      faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx := by
                  have hlin_eq := coordDualLin_sphericalCharCoord h_aniso χ
                  change 2 * Real.pi * archFiberLin fan χ.lin idx.1
                      (archOrbitVec fan idx.1 idx.2.1) =
                    2 * Real.pi * archFiberLin fan
                      (coordDualLin h_aniso fan (fun k => (coord χ k : ℝ))) idx.1
                      (archOrbitVec fan idx.1 idx.2.1)
                  rw [hlin_eq]
                rw [hfreq_eq]
                exact Real.rpow_le_rpow_of_exponent_le
                  (by linarith [abs_nonneg (orbitWeight m idx.2.1 * s.im +
                    faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx)])
                  (by linarith [hθ_le])
      _ = (∏ v : InfinitePlace K, C_v v) *
            ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) *
            ∑ FT : TupleType, tupleLatticeTerm FT (coord χ) := by
          rw [← Finset.mul_sum, pow_succ]
          ring
  -- Bound any finite partial sum over B : Finset (SphericalToricChar fan):
  have hfiber_card_le (B : Finset (SphericalToricChar fan)) (z : Fin r_inf → ℤ) :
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
        exact sub_left_inj.mp (congrArg Subtype.val h)
      have hle_nat : (B.filter (fun χ => coord χ = z)).card ≤ Fintype.card coord.ker := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective toKer htoKer_inj
      dsimp only [K_card]
      exact_mod_cast hle_nat
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact hK_pos.le
  have hfinset_char (B : Finset (SphericalToricChar fan)) :
      ∑ χ ∈ B, charTerm χ ≤
        C_arch * (1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1) := by
    let A : Finset (Fin r_inf → ℤ) := B.image coord
    let latSum (z : Fin r_inf → ℤ) : ℝ :=
      (∏ v : InfinitePlace K, C_v v) *
        ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) *
        ∑ FT : TupleType, tupleLatticeTerm FT z
    have hlatSum_nn (z : Fin r_inf → ℤ) : 0 ≤ latSum z := by
      refine mul_nonneg
        (mul_nonneg (Finset.prod_nonneg fun v _ => (hCv_pos v).le)
          (pow_nonneg (by linarith [abs_nonneg s.im]) _))
        (Finset.sum_nonneg fun FT _ => mul_nonneg
          (Real.rpow_nonneg (by linarith [hWFT_pos FT]) _)
          (Finset.prod_nonneg fun idx _ => Real.rpow_nonneg
            (by linarith [abs_nonneg (orbitWeight m idx.2.1 * s.im +
              faceTupleFreqEquiv h_aniso fan FT (fun k => (z k : ℝ)) idx)]) _))
    have hsum_B : ∑ χ ∈ B, charTerm χ ≤ K_card * ∑ z ∈ A, latSum z := by
      calc
        ∑ χ ∈ B, charTerm χ ≤ ∑ χ ∈ B, latSum (coord χ) :=
          Finset.sum_le_sum fun χ _ => hchar_le_sum χ
        _ = ∑ z ∈ A, ∑ χ ∈ B with coord χ = z, latSum (coord χ) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun χ hχ => Finset.mem_image_of_mem coord hχ) _).symm
        _ = ∑ z ∈ A, ((B.filter (fun χ => coord χ = z)).card : ℝ) * latSum z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have hconst : ∀ χ ∈ B.filter (fun χ => coord χ = z), latSum (coord χ) = latSum z :=
            fun χ hχ => by rw [(Finset.mem_filter.mp hχ).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ A, K_card * latSum z :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (hfiber_card_le B z) (hlatSum_nn z)
        _ = K_card * ∑ z ∈ A, latSum z := (Finset.mul_sum _ _ _).symm
    have hsum_A :
        ∑ z ∈ A, (∑ FT : TupleType, tupleLatticeTerm FT z) ≤
          ∑ FT : TupleType, ((W_FT FT) ^ θ) * C_lat FT := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun FT _ => ?_
      dsimp only [tupleLatticeTerm]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith [hWFT_pos FT]) _)
      let shift (idx : Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)) : ℝ :=
        orbitWeight m idx.2.1 * s.im
      have hlat := hClat_bd FT shift
      refine (hlat.1.sum_le_tsum A fun z _ => Finset.prod_nonneg fun idx _ =>
        Real.rpow_nonneg (by linarith [abs_nonneg (shift idx +
          faceTupleFreqEquiv h_aniso fan FT (fun k => (z k : ℝ)) idx)]) _).trans hlat.2
    have hA_latSum :
        ∑ z ∈ A, latSum z ≤
          (∏ v : InfinitePlace K, C_v v) *
            ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) *
            ∑ FT : TupleType, ((W_FT FT) ^ θ) * C_lat FT := by
      dsimp only [latSum]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_A
        (mul_nonneg (Finset.prod_nonneg fun v _ => (hCv_pos v).le)
          (pow_nonneg (by linarith [abs_nonneg s.im]) _))
    calc
      ∑ χ ∈ B, charTerm χ
        ≤ K_card * ((∏ v : InfinitePlace K, C_v v) *
            ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) *
            ∑ FT : TupleType, ((W_FT FT) ^ θ) * C_lat FT) :=
          hsum_B.trans (mul_le_mul_of_nonneg_left hA_latSum hK_pos.le)
      _ = (K_card * (∏ v : InfinitePlace K, C_v v) *
            ∑ FT : TupleType, ((W_FT FT) ^ θ) * C_lat FT) *
            ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) := by ring
      _ ≤ C_arch * ((1 + |s.im|) ^ (Fintype.card (InfinitePlace K) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (pow_nonneg (by linarith [abs_nonneg s.im]) _)
          dsimp only [C_arch]
          linarith
  have hsum : Summable charTerm := summable_of_sum_le hcharTerm_nn hfinset_char
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfinset_char⟩

/-- Local bounded-box summable majorant for the weighted archimedean Laplace–Fourier series, used
to establish locally uniform convergence and holomorphicity of the regularized toric zeta series. -/
theorem exists_box_majorant_archGlobalTransform {K E M R : Type*}
    [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ) [Fintype R] [DecidableEq R]
    (fan : SmoothCompleteToricFan M ρ R) {m : R → ℕ}
    (hm_pos : ∀ i : R, 1 ≤ m i) (h_nef : IsLogAnticanonicalNef fan m)
    {θ σ_lo σ_hi T_im : ℝ} (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ archDecayTheta fan)
    (hσ_lo : 0 < σ_lo) (hσ_le : σ_lo ≤ σ_hi) (hT_im : 0 ≤ T_im) :
    ∃ u_arch : SphericalToricChar fan → ℝ,
      (∀ χ, 0 ≤ u_arch χ) ∧
      Summable u_arch ∧
      ∀ {s : ℂ}, σ_lo ≤ s.re → s.re ≤ σ_hi → |s.im| ≤ T_im →
        ∀ χ : SphericalToricChar fan,
          ‖archGlobalTransform fan m s χ.lin‖ *
            (2 + |s.im| + archLinNorm fan χ.lin) ^ θ ≤ u_arch χ := by
  classical
  let r_inf := sphericalArchRank h_aniso fan
  let coord := sphericalCharCoord h_aniso fan
  have hker_fin := finite_ker_sphericalCharCoord h_aniso fan
  have : Finite coord.ker := hker_fin.to_subtype
  cases nonempty_fintype coord.ker
  let K_card : ℝ := (Fintype.card coord.ker : ℝ)
  have hK_pos : 0 < K_card := Nat.cast_pos.mpr Fintype.card_pos
  choose C_v hCv_pos hCv_bd using fun v : InfinitePlace K =>
    norm_archFiberTransform_le fan hm_pos h_nef v hσ_lo hσ_le
  let TupleType := ∀ v : InfinitePlace K, ↥(maxArchFaces fan v)
  have hη_pos : 0 < archDecayTheta fan := archDecayTheta_pos fan
  choose C_lat hClat_pos hClat_bd using fun FT : TupleType =>
    abstract_lattice_freq_summable (faceTupleFreqEquiv h_aniso fan FT) hη_pos
  let B_FT (FT : TupleType) : ℝ :=
    1 + (2 * Real.pi)⁻¹ *
      ∑ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
        ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
          |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
            (archFiberBasis fan idx.1 j) idx.2|
  have hBFT_ge1 (FT : TupleType) : 1 ≤ B_FT FT := by
    dsimp only [B_FT]
    have hnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ *
        ∑ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
          ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
            |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
              (archFiberBasis fan idx.1 j) idx.2| :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  let latTerm0 (FT : TupleType) (z : Fin r_inf → ℤ) : ℝ :=
    ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
      (1 + |faceTupleFreqEquiv h_aniso fan FT (fun k => (z k : ℝ)) idx|) ^
        (-(1 + archDecayTheta fan))
  have hlatTerm0_nn (FT : TupleType) (z : Fin r_inf → ℤ) : 0 ≤ latTerm0 FT z :=
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
  have hfiber_card_le (B : Finset (SphericalToricChar fan)) (z : Fin r_inf → ℤ) :
      ((B.filter (fun χ => coord χ = z)).card : ℝ) ≤ K_card := by
    by_cases hne : (B.filter (fun χ => coord χ = z)).Nonempty
    · obtain ⟨χ₀, hχ₀⟩ := hne
      have hχ₀_eq : coord χ₀ = z := (Finset.mem_filter.mp hχ₀).2
      let toKer (χ : {χ // χ ∈ B.filter (fun χ => coord χ = z)}) : coord.ker :=
        ⟨χ.1 - χ₀, by
          rw [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp χ.2).2, hχ₀_eq, sub_self]⟩
      have htoKer_inj : Function.Injective toKer := fun a b h =>
        Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
      have hle_nat : (B.filter (fun χ => coord χ = z)).card ≤ Fintype.card coord.ker := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective toKer htoKer_inj
      dsimp only [K_card]
      exact_mod_cast hle_nat
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact hK_pos.le
  have hsum_FT (FT : TupleType) :
      Summable (fun χ : SphericalToricChar fan => latTerm0 FT (coord χ)) := by
    refine summable_of_sum_le (c := K_card * C_lat FT) (fun χ => hlatTerm0_nn FT (coord χ)) fun B => ?_
    let A : Finset (Fin r_inf → ℤ) := B.image coord
    have h1 : (∑ χ ∈ B, latTerm0 FT (coord χ)) ≤ K_card * ∑ z ∈ A, latTerm0 FT z := by
      calc
        (∑ χ ∈ B, latTerm0 FT (coord χ))
          = ∑ z ∈ A, ∑ χ ∈ B with coord χ = z, latTerm0 FT (coord χ) :=
            (Finset.sum_fiberwise_of_maps_to
              (fun χ hχ => Finset.mem_image_of_mem coord hχ) _).symm
        _ = ∑ z ∈ A, ((B.filter (fun χ => coord χ = z)).card : ℝ) * latTerm0 FT z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have hconst : ∀ χ ∈ B.filter (fun χ => coord χ = z),
              latTerm0 FT (coord χ) = latTerm0 FT z :=
            fun χ hχ => by rw [(Finset.mem_filter.mp hχ).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ A, K_card * latTerm0 FT z :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (hfiber_card_le B z) (hlatTerm0_nn FT z)
        _ = K_card * ∑ z ∈ A, latTerm0 FT z := (Finset.mul_sum _ _ _).symm
    have hlat0 := hClat_bd FT (fun _ => 0)
    have hlat0_eq : (fun z : Fin r_inf → ℤ =>
        ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
          (1 + |(0 : ℝ) + faceTupleFreqEquiv h_aniso fan FT (fun k => (z k : ℝ)) idx|) ^
            (-(1 + archDecayTheta fan))) = latTerm0 FT := by
      funext z; dsimp only [latTerm0]; simp only [zero_add]
    rw [hlat0_eq] at hlat0
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((hlat0.1.sum_le_tsum A fun z _ => hlatTerm0_nn FT z).trans hlat0.2) hK_pos.le)
  let D_FT (FT : TupleType) : ℝ :=
    ((1 + T_im) ^ θ) * ((2 + B_FT FT) ^ θ) *
      ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
        (1 + orbitWeight m idx.2.1 * T_im) ^ (1 + 2 * archDecayTheta fan)
  have hDFT_nn (FT : TupleType) : 0 ≤ D_FT FT := by
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith [hBFT_ge1 FT]) _))
      (Finset.prod_nonneg fun idx _ => ?_)
    have hw := orbitWeight_pos hm_pos (Finset.mem_filter.mp idx.2.2).1
    exact Real.rpow_nonneg (by nlinarith) _
  let u_arch (χ : SphericalToricChar fan) : ℝ :=
    (∏ v : InfinitePlace K, C_v v) *
      ((1 + T_im) ^ Fintype.card (InfinitePlace K)) *
      ∑ FT : TupleType, D_FT FT * latTerm0 FT (coord χ)
  have hu_nn (χ : SphericalToricChar fan) : 0 ≤ u_arch χ :=
    mul_nonneg
      (mul_nonneg (Finset.prod_nonneg fun v _ => (hCv_pos v).le)
        (pow_nonneg (by linarith) _))
      (Finset.sum_nonneg fun FT _ => mul_nonneg (hDFT_nn FT) (hlatTerm0_nn FT (coord χ)))
  have hu_sum : Summable u_arch :=
    (summable_sum fun FT _ => (hsum_FT FT).mul_left (D_FT FT)).mul_left _
  refine ⟨u_arch, hu_nn, hu_sum, fun {s} hs_lo hs_hi hs_im χ => ?_⟩
  have hglob :
      ‖archGlobalTransform fan m s χ.lin‖ ≤
        (∏ v : InfinitePlace K, C_v v) *
          ((1 + T_im) ^ Fintype.card (InfinitePlace K)) *
          ∑ FT : TupleType,
            ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
              (1 + |orbitWeight m idx.2.1 * s.im +
                faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) ^
                  (-(1 + 2 * archDecayTheta fan)) := by
    unfold archGlobalTransform
    rw [norm_prod]
    have h1 :
        (∏ v : InfinitePlace K, ‖archFiberTransform fan m v s (archFiberLin fan χ.lin v)‖) ≤
        ∏ v : InfinitePlace K,
          (C_v v * (1 + T_im) *
            ∑ F : ↥(maxArchFaces fan v),
              ∏ O : ↥(faceOrbits fan v F.1),
                (1 + |orbitWeight m O.1 * s.im +
                  2 * Real.pi * archFiberLin fan χ.lin v (archOrbitVec fan v O.1)|) ^
                    (-(1 + 2 * archDecayTheta fan))) := by
      refine finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => norm_nonneg _) fun v _ => ?_
      refine (hCv_bd v hs_lo hs_hi (archFiberLin fan χ.lin v)).trans ?_
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (hCv_pos v).le)
        (Finset.sum_nonneg fun F _ => Finset.prod_nonneg fun O _ =>
          Real.rpow_nonneg (by positivity) _)
    refine h1.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_univ_sum, Fintype.piFinset_univ]
    congr 1
    refine Finset.sum_congr rfl fun FT _ => ?_
    have hlin_eq := coordDualLin_sphericalCharCoord h_aniso χ
    refine (Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun O _ => ?_).trans
      (Fintype.prod_sigma
        (f := fun idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)) =>
          (1 + |orbitWeight m idx.2.1 * s.im +
            faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) ^
              (-(1 + 2 * archDecayTheta fan)))).symm
    have hfreq :
        2 * Real.pi * archFiberLin fan χ.lin v (archOrbitVec fan v O.1) =
          faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) ⟨v, O⟩ := by
      change 2 * Real.pi * archFiberLin fan χ.lin v (archOrbitVec fan v O.1) =
        2 * Real.pi * archFiberLin fan
          (coordDualLin h_aniso fan (fun k => (coord χ k : ℝ))) v (archOrbitVec fan v O.1)
      rw [hlin_eq]
    rw [hfreq]
  have hw_im :
      (2 + |s.im| + archLinNorm fan χ.lin) ^ θ ≤
        ((1 + T_im) ^ θ) * (2 + archLinNorm fan χ.lin) ^ θ := by
    have hbase : 2 + |s.im| + archLinNorm fan χ.lin ≤
        (1 + T_im) * (2 + archLinNorm fan χ.lin) := by
      nlinarith [archLinNorm_nonneg fan χ.lin, hs_im, hT_im]
    exact (Real.rpow_le_rpow
      (by linarith [abs_nonneg s.im, archLinNorm_nonneg fan χ.lin]) hbase hθ_nn).trans_eq
      (Real.mul_rpow (by linarith) (by linarith [archLinNorm_nonneg fan χ.lin]))
  have hw_0 (FT : TupleType) :
      (2 + archLinNorm fan χ.lin) ^ θ ≤
        ((2 + B_FT FT) ^ θ) *
          ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
            (1 + |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) ^ θ := by
    let Idx := Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)
    have hlin_le : archLinNorm fan χ.lin ≤
        B_FT FT * ∑ idx : Idx,
          |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx| := by
      unfold archLinNorm
      have hv_le : ∀ v : InfinitePlace K,
          (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
            |archFiberLin fan χ.lin v (archFiberBasis fan v j)|) ≤
          (2 * Real.pi)⁻¹ *
            ∑ O : ↥(faceOrbits fan v (FT v).1),
              (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
                |(faceBasis fan v (FT v).1 (FT v).2).repr (archFiberBasis fan v j) O|) *
                |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) ⟨v, O⟩| := by
        intro v
        let b_v := faceBasis fan v (FT v).1 (FT v).2
        have hj_le : ∀ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan v)),
            |archFiberLin fan χ.lin v (archFiberBasis fan v j)| ≤
              (2 * Real.pi)⁻¹ *
                ∑ O : ↥(faceOrbits fan v (FT v).1),
                  |b_v.repr (archFiberBasis fan v j) O| *
                    |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) ⟨v, O⟩| := by
          intro j
          conv_lhs => rw [← b_v.sum_repr (archFiberBasis fan v j)]
          rw [map_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun O _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul]
          have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
          have heq_O : b_v O = archOrbitVec fan v O.1 := faceBasis_apply fan v (FT v).2 O
          have hfreq :
              2 * Real.pi * archFiberLin fan χ.lin v (archOrbitVec fan v O.1) =
                faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) ⟨v, O⟩ := by
            have hlin_eq := coordDualLin_sphericalCharCoord h_aniso χ
            change 2 * Real.pi * archFiberLin fan χ.lin v (archOrbitVec fan v O.1) =
              2 * Real.pi * archFiberLin fan
                (coordDualLin h_aniso fan (fun k => (coord χ k : ℝ))) v (archOrbitVec fan v O.1)
            rw [hlin_eq]
          rw [heq_O, ← hfreq, abs_mul, abs_of_pos h2pi_pos]
          field_simp [h2pi_pos.ne']
          exact le_rfl
        refine (Finset.sum_le_sum fun j _ => hj_le j).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun O _ => (Finset.sum_mul _ _ _).symm
      refine (Finset.sum_le_sum fun v _ => hv_le v).trans ?_
      rw [← Finset.mul_sum, ← Fintype.sum_sigma
        (f := fun idx : Idx =>
          (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
            |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
              (archFiberBasis fan idx.1 j) idx.2|) *
            |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun idx _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [B_FT]
      have h1 :
          (∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx.1)),
            |(faceBasis fan idx.1 (FT idx.1).1 (FT idx.1).2).repr
              (archFiberBasis fan idx.1 j) idx.2|) ≤
          ∑ idx' : Idx,
            ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx'.1)),
              |(faceBasis fan idx'.1 (FT idx'.1).1 (FT idx'.1).2).repr
                (archFiberBasis fan idx'.1 j) idx'.2| :=
        Finset.single_le_sum
          (f := fun idx' : Idx =>
            ∑ j : Fin (Module.finrank ℝ ↥(ArchToricFiber fan idx'.1)),
              |(faceBasis fan idx'.1 (FT idx'.1).1 (FT idx'.1).2).repr
                (archFiberBasis fan idx'.1 j) idx'.2|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ idx)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
      linarith
    have hprod_ge := finset_sum_le_prod_one_add (Finset.univ : Finset Idx)
      (fun idx => |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|)
      (fun _ _ => abs_nonneg _)
    have hbase : 2 + archLinNorm fan χ.lin ≤
        (2 + B_FT FT) * ∏ idx : Idx,
          (1 + |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) := by
      have hS_nn : (0 : ℝ) ≤ ∑ idx : Idx,
          |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hB_ge1 := hBFT_ge1 FT
      have hstep : 2 + archLinNorm fan χ.lin ≤
          (2 + B_FT FT) *
            (1 + ∑ idx : Idx,
              |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) := by
        nlinarith
      exact hstep.trans (mul_le_mul_of_nonneg_left hprod_ge (by linarith))
    have hpow_prod : ∀ (T : Finset Idx) (g : Idx → ℝ),
        (∀ x ∈ T, 0 ≤ g x) → (∏ x ∈ T, g x) ^ θ = ∏ x ∈ T, (g x) ^ θ := by
      intro T g hg
      induction T using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | insert a T₀ ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hg a (Finset.mem_insert_self a T₀))
            (Finset.prod_nonneg fun b hb => hg b (Finset.mem_insert_of_mem hb)),
          ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
    refine (Real.rpow_le_rpow (by linarith [archLinNorm_nonneg fan χ.lin]) hbase hθ_nn).trans_eq ?_
    rw [Real.mul_rpow (by linarith [hBFT_ge1 FT])
      (Finset.prod_nonneg fun _ _ => by positivity),
      hpow_prod Finset.univ _ (fun _ _ => by positivity)]
  calc
    ‖archGlobalTransform fan m s χ.lin‖ * (2 + |s.im| + archLinNorm fan χ.lin) ^ θ
      ≤ ((∏ v : InfinitePlace K, C_v v) *
          ((1 + T_im) ^ Fintype.card (InfinitePlace K)) *
          ∑ FT : TupleType,
            ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
              (1 + |orbitWeight m idx.2.1 * s.im +
                faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) ^
                  (-(1 + 2 * archDecayTheta fan))) *
        (((1 + T_im) ^ θ) * (2 + archLinNorm fan χ.lin) ^ θ) :=
        mul_le_mul hglob hw_im
          (Real.rpow_nonneg (by linarith [abs_nonneg s.im, archLinNorm_nonneg fan χ.lin]) _)
          (mul_nonneg
            (mul_nonneg (Finset.prod_nonneg fun v _ => (hCv_pos v).le)
              (pow_nonneg (by linarith) _))
            (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
              Real.rpow_nonneg (by positivity) _))
    _ = (∏ v : InfinitePlace K, C_v v) *
          ((1 + T_im) ^ Fintype.card (InfinitePlace K)) *
          ∑ FT : TupleType,
            (((1 + T_im) ^ θ) * (2 + archLinNorm fan χ.lin) ^ θ *
              ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
                (1 + |orbitWeight m idx.2.1 * s.im +
                  faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) ^
                    (-(1 + 2 * archDecayTheta fan))) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun FT _ => by ring
    _ ≤ u_arch χ := by
        dsimp only [u_arch]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun FT _ => ?_)
          (mul_nonneg (Finset.prod_nonneg fun v _ => (hCv_pos v).le)
            (pow_nonneg (by linarith) _))
        have hFT_step :
            ((1 + T_im) ^ θ) * (2 + archLinNorm fan χ.lin) ^ θ *
              (∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
                (1 + |orbitWeight m idx.2.1 * s.im +
                  faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) ^
                    (-(1 + 2 * archDecayTheta fan))) ≤
            ((1 + T_im) ^ θ) * ((2 + B_FT FT) ^ θ) *
              ∏ idx : (Σ v : InfinitePlace K, ↥(faceOrbits fan v (FT v).1)),
                ((1 + |faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) ^ θ *
                  (1 + |orbitWeight m idx.2.1 * s.im +
                    faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx|) ^
                      (-(1 + 2 * archDecayTheta fan))) := by
          refine (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hw_0 FT)
              (Real.rpow_nonneg (by linarith only [hT_im] : 0 ≤ 1 + T_im) θ))
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)).trans_eq ?_
          rw [Finset.prod_mul_distrib]
          ring
        refine hFT_step.trans ?_
        dsimp only [D_FT, latTerm0]
        rw [mul_assoc (((1 + T_im) ^ θ) * ((2 + B_FT FT) ^ θ)), ← Finset.prod_mul_distrib]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (by linarith [hBFT_ge1 FT]) _))
        refine finset_prod_le_prod_real Finset.univ _ _
          (fun _ _ => mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg (by positivity) _))
          fun idx _ => ?_
        set y : ℝ := faceTupleFreqEquiv h_aniso fan FT (fun k => (coord χ k : ℝ)) idx
        set ω : ℝ := orbitWeight m idx.2.1
        have hω_pos : 0 < ω := orbitWeight_pos hm_pos (Finset.mem_filter.mp idx.2.2).1
        have htri : 1 + |y| ≤ (1 + ω * T_im) * (1 + |ω * s.im + y|) := by
          have h1 : y = (ω * s.im + y) - ω * s.im := by ring
          have h2 := abs_sub (ω * s.im + y) (ω * s.im)
          rw [← h1, abs_mul, abs_of_pos hω_pos] at h2
          have h3 : ω * |s.im| ≤ ω * T_im := mul_le_mul_of_nonneg_left hs_im hω_pos.le
          have h4 : 0 ≤ (ω * T_im) * |ω * s.im + y| :=
            mul_nonneg (mul_nonneg hω_pos.le hT_im) (abs_nonneg _)
          linarith
        have hexp_pos : 0 < 1 + 2 * archDecayTheta fan := by linarith
        have hrpow_tri := Real.rpow_le_rpow (by linarith [abs_nonneg y]) htri hexp_pos.le
        rw [Real.mul_rpow (by nlinarith) (by linarith [abs_nonneg (ω * s.im + y)])] at hrpow_tri
        have hdiv :
            (1 + |ω * s.im + y|) ^ (-(1 + 2 * archDecayTheta fan)) ≤
              (1 + ω * T_im) ^ (1 + 2 * archDecayTheta fan) *
                (1 + |y|) ^ (-(1 + 2 * archDecayTheta fan)) := by
          rw [Real.rpow_neg (by linarith [abs_nonneg (ω * s.im + y)]),
            Real.rpow_neg (by linarith [abs_nonneg y])]
          have hp_y : 0 < (1 + |y|) ^ (1 + 2 * archDecayTheta fan) :=
            Real.rpow_pos_of_pos (by linarith [abs_nonneg y]) _
          have hp_wy : 0 < (1 + |ω * s.im + y|) ^ (1 + 2 * archDecayTheta fan) :=
            Real.rpow_pos_of_pos (by linarith [abs_nonneg (ω * s.im + y)]) _
          rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp_wy hp_y, one_mul]
          exact hrpow_tri
        calc
          (1 + |y|) ^ θ * (1 + |ω * s.im + y|) ^ (-(1 + 2 * archDecayTheta fan))
            ≤ (1 + |y|) ^ θ *
                ((1 + ω * T_im) ^ (1 + 2 * archDecayTheta fan) *
                  (1 + |y|) ^ (-(1 + 2 * archDecayTheta fan))) :=
              mul_le_mul_of_nonneg_left hdiv
                (Real.rpow_nonneg (by linarith [abs_nonneg y]) _)
          _ = (1 + ω * T_im) ^ (1 + 2 * archDecayTheta fan) *
                ((1 + |y|) ^ (θ + (-(1 + 2 * archDecayTheta fan)))) := by
              rw [mul_left_comm ((1 + |y|) ^ θ), ← Real.rpow_add (by positivity)]
          _ ≤ (1 + ω * T_im) ^ (1 + 2 * archDecayTheta fan) *
                (1 + |y|) ^ (-(1 + archDecayTheta fan)) := by
              refine mul_le_mul_of_nonneg_left ?_
                (Real.rpow_nonneg (by nlinarith) _)
              exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y])
                (by linarith)

end HoffmannAndLatticeDecay

end TruthMines.Results.AnisotropicToricMPoints
