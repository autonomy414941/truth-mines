import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The inhomogeneous Landau--Coulomb equation: definitions and ellipticity estimates

We use the non-divergence form of the Landau--Coulomb collision operator,
`Q(f) = Tr (A[f] D²f) + f²`, `A[f](v) = ∫ (8π|v-w|)⁻¹ (I - n ⊗ n) f(w) dw`, `n = (v-w)/|v-w|`,
with the normalisation of Golding--Henderson--Silvestre (arXiv:2605.20426), and
`a[f](v) = ∫ (4π|v-w|)⁻¹ f(w) dw = Tr A[f](v)`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- Velocity space and position space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Entries of the projection kernel `(8π|z|)⁻¹ (δᵢⱼ - zᵢ zⱼ / |z|²)`. -/
def kernel (z : V) (i j : Fin 3) : ℝ :=
  (8 * Real.pi * ‖z‖)⁻¹ * ((if i = j then 1 else 0) - z i * z j / ‖z‖ ^ 2)

/-- The diffusion matrix `A[h](v)`. -/
def diffusion (h : V → ℝ) (v : V) (i j : Fin 3) : ℝ := ∫ w, kernel (v - w) i j * h w

/-- The potential `a[h](v) = ∫ h(w) / (4π|v-w|) dw`. -/
def potential (h : V → ℝ) (v : V) : ℝ := ∫ w, (4 * Real.pi * ‖v - w‖)⁻¹ * h w

/-- Second partial derivatives. -/
def hess (h : V → ℝ) (v : V) (i j : Fin 3) : ℝ :=
  fderiv ℝ (fderiv ℝ h) v (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The Landau--Coulomb collision operator in non-divergence form. -/
def collision (h : V → ℝ) (v : V) : ℝ :=
  (∑ i, ∑ j, diffusion h v i j * hess h v i j) + h v ^ 2

/-- Classical nonnegative solutions of `∂ₜf + v·∇ₓf = Q(f)` for times in `I`. The equation is
required at interior times; at all times of `I` the function is continuous. -/
structure IsClassicalSolutionOn (I : Set ℝ) (f : ℝ → V → V → ℝ) : Prop where
  nonneg : ∀ t ∈ I, ∀ x v, 0 ≤ f t x v
  cont : ContinuousOn (fun p : ℝ × V × V => f p.1 p.2.1 p.2.2) (I ×ˢ univ)
  diff_t : ∀ t ∈ interior I, ∀ x v, DifferentiableAt ℝ (fun s => f s x v) t
  diff_x : ∀ t ∈ interior I, ∀ x v, DifferentiableAt ℝ (fun y => f t y v) x
  diff_v : ∀ t ∈ interior I, ∀ x, ContDiff ℝ 2 (f t x)
  integrable : ∀ t ∈ interior I, ∀ x v,
    Integrable (fun w => (4 * Real.pi * ‖v - w‖)⁻¹ * f t x w)
  eqn : ∀ t ∈ interior I, ∀ x v,
    deriv (fun s => f s x v) t + fderiv ℝ (fun y => f t y v) x v = collision (f t x) v

/-- At a local minimum the second derivative is nonnegative. -/
lemma deriv_deriv_nonneg_of_isLocalMin {h : ℝ → ℝ} {a : ℝ} (hm : IsLocalMin h a)
    (hc : ContinuousAt h a) : 0 ≤ deriv (deriv h) a := by
  by_contra hneg
  push Not at hneg
  have hmax : IsLocalMax h a := isLocalMax_of_deriv_deriv_neg hneg hm.deriv_eq_zero hc
  have hconst : h =ᶠ[𝓝 a] fun _ => h a := by
    filter_upwards [hm, hmax] with s h1 h2 using le_antisymm h2 h1
  have h1 : deriv h =ᶠ[𝓝 a] deriv (fun _ : ℝ => h a) := hconst.deriv
  have h2 := h1.deriv_eq
  simp at h2
  linarith

/-- The quadratic form of the Hessian is the second derivative along lines. -/
lemma deriv_deriv_line {h : V → ℝ} (hh : ContDiff ℝ 2 h) (v e : V) :
    deriv (deriv fun s : ℝ => h (v + s • e)) 0 = fderiv ℝ (fderiv ℝ h) v e e := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => v + s • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add v
  have h1 : (deriv fun s : ℝ => h (v + s • e)) = fun s => fderiv ℝ h (v + s • e) e := by
    funext s
    exact ((hh.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hl s)).deriv
  rw [h1]
  have hd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ h (v + s • e))
      (fderiv ℝ (fderiv ℝ h) (v + (0 : ℝ) • e) e) 0 :=
    (hd _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)
  have h3 := (h2.clm_apply (hasDerivAt_const (0 : ℝ) e)).deriv
  simpa using h3

/-- The Hessian form in coordinates. -/
lemma hess_quadratic (h : V → ℝ) (v e : V) :
    fderiv ℝ (fderiv ℝ h) v e e = ∑ i, ∑ j, e i * e j * hess h v i j := by
  have he : e = ∑ i, e i • (EuclideanSpace.single i (1 : ℝ) : V) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, hess, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- If a `3 × 3` form is at least `-κ`, its contraction with the projection orthogonal to `z` is
at least `-2κ`. -/
lemma contraction_lower {H : Fin 3 → Fin 3 → ℝ} {κ : ℝ}
    (hH : ∀ e : V, -κ * ‖e‖ ^ 2 ≤ ∑ i, ∑ j, e i * e j * H i j) {z : V} (hz : z ≠ 0) :
    -(2 * κ) ≤ ∑ i, ∑ j, ((if i = j then 1 else 0) - z i * z j / ‖z‖ ^ 2) * H i j := by
  have hn : 0 < ‖z‖ ^ 2 := by positivity
  have hz2 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  -- the rows of the projection, `pₖ = eₖ - zₖ z / |z|²`, satisfy `∑ₖ pₖ ⊗ pₖ = I - n ⊗ n`
  let p : Fin 3 → V := fun k => EuclideanSpace.single k 1 - (z k / ‖z‖ ^ 2) • z
  have hp : ∀ k i, p k i = (if i = k then 1 else 0) - z k * z i / ‖z‖ ^ 2 := by
    intro k i
    simp [p]
    ring
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hH (p k)
  generalize ‖z‖ ^ 2 = N at hn hz2 hp ⊢
  have hN : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0 := by rw [← hz2]; exact hn.ne'
  have hnorm : ∑ k, -κ * ‖p k‖ ^ 2 = -(2 * κ) := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hp, Fin.sum_univ_three]
    subst hz2
    simp
    field_simp
    ring
  have hform : ∑ k, ∑ i, ∑ j, p k i * p k j * H i j
      = ∑ i, ∑ j, ((if i = j then 1 else 0) - z i * z j / N) * H i j := by
    simp only [hp, Fin.sum_univ_three]
    subst hz2
    simp
    field_simp
    ring
  rw [hnorm, hform] at hsum
  exact hsum

/-- `|kernel z i j| ≤ 2 (8π|z|)⁻¹`. -/
lemma abs_kernel_le (z : V) (i j : Fin 3) : |kernel z i j| ≤ (4 * Real.pi * ‖z‖)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [kernel]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : |(if i = j then (1 : ℝ) else 0) - z i * z j / ‖z‖ ^ 2| ≤ 2 := by
    have hi : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
    have hj : |z j| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z j
    have h2 : |z i * z j / ‖z‖ ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < ‖z‖ ^ 2), div_le_one (by positivity)]
      nlinarith [abs_nonneg (z i), abs_nonneg (z j)]
    have h3 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    calc _ ≤ |(if i = j then (1 : ℝ) else 0)| + |z i * z j / ‖z‖ ^ 2| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hc : 0 < (8 * Real.pi * ‖z‖)⁻¹ := by positivity
  rw [kernel, abs_mul, abs_of_pos hc]
  calc _ ≤ (8 * Real.pi * ‖z‖)⁻¹ * 2 := by gcongr
    _ = (4 * Real.pi * ‖z‖)⁻¹ := by field_simp; norm_num

lemma measurable_kernel (i j : Fin 3) : Measurable fun z : V => kernel z i j := by
  unfold kernel
  fun_prop

/-- Ellipticity from above: if `D²h(v) ≥ -κ` then `Tr (A[h] D²h)(v) ≥ -κ a[h](v)`. -/
lemma diffusion_contraction_lower {h k : V → ℝ} {v : V} {κ : ℝ} (hk : ∀ w, 0 ≤ k w)
    (hkm : AEStronglyMeasurable k volume)
    (hint : Integrable fun w => (4 * Real.pi * ‖v - w‖)⁻¹ * k w)
    (hH : ∀ e : V, -κ * ‖e‖ ^ 2 ≤ ∑ i, ∑ j, e i * e j * hess h v i j) :
    -κ * potential k v ≤ ∑ i, ∑ j, diffusion k v i j * hess h v i j := by
  have hI : ∀ i j, Integrable fun w => kernel (v - w) i j * k w := by
    intro i j
    refine hint.mono (((measurable_kernel i j).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hkm) (ae_of_all _ fun w => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    exact (abs_kernel_le _ i j).trans (le_abs_self _)
  have hrw : ∑ i, ∑ j, diffusion k v i j * hess h v i j
      = ∫ w, ∑ i, ∑ j, kernel (v - w) i j * k w * hess h v i j := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hI i j).mul_const _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hI i j).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, diffusion]
  rw [hrw, potential, ← integral_const_mul]
  refine integral_mono (hint.const_mul _) (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hI i j).mul_const _) fun w => ?_
  rcases eq_or_ne (v - w) 0 with hz | hz
  · simp [hz, kernel]
  have hc := contraction_lower hH hz
  have hn : 0 < ‖v - w‖ := norm_pos_iff.mpr hz
  have hpos : 0 ≤ (8 * Real.pi * ‖v - w‖)⁻¹ * k w := by have := hk w; positivity
  have h1 := mul_le_mul_of_nonneg_left hc hpos
  calc -κ * ((4 * Real.pi * ‖v - w‖)⁻¹ * k w)
      = (8 * Real.pi * ‖v - w‖)⁻¹ * k w * -(2 * κ) := by field_simp; ring
    _ ≤ _ := h1
    _ = ∑ i, ∑ j, kernel (v - w) i j * k w * hess h v i j := by
      simp only [Finset.mul_sum, kernel]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

/-- A function which is minimal from the left has nonpositive derivative. -/
lemma deriv_nonpos_of_left_min {g : ℝ → ℝ} {g' t₀ t : ℝ} (hg : HasDerivAt g g' t) (ht : t₀ < t)
    (hmin : ∀ s ∈ Icc t₀ t, g t ≤ g s) : g' ≤ 0 := by
  have h1 : Tendsto (slope g t) (𝓝[<] t) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono _ fun s (hs : s < t) => hs.ne)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin s ⟨hs.1.le, hs.2.le⟩))
    (sub_nonpos.mpr hs.2.le)

/-- Second-order condition: if `h + κ/2 |·|²` has a local minimum at `v`, then `D²h(v) ≥ -κ`. -/
lemma hess_lower_of_isLocalMin {h : V → ℝ} (hh : ContDiff ℝ 2 h) {v : V} {κ : ℝ}
    (hm : IsLocalMin (fun w => h w + κ / 2 * ‖w‖ ^ 2) v) (e : V) :
    -κ * ‖e‖ ^ 2 ≤ ∑ i, ∑ j, e i * e j * hess h v i j := by
  rw [← hess_quadratic, ← deriv_deriv_line hh]
  set l : ℝ → ℝ := fun s => h (v + s • e) with hl
  have hlc : ContDiff ℝ 2 l := hh.comp (by fun_prop)
  have hq : ∀ s : ℝ, ‖v + s • e‖ ^ 2 = ‖v‖ ^ 2 + 2 * inner ℝ v e * s + ‖e‖ ^ 2 * s ^ 2 := by
    intro s
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  set q : ℝ → ℝ := fun s => l s + κ / 2 * (‖v‖ ^ 2 + 2 * inner ℝ v e * s + ‖e‖ ^ 2 * s ^ 2)
    with hqdef
  have hqm : IsLocalMin q 0 := by
    have hc : ContinuousAt (fun s : ℝ => v + s • e) 0 := by fun_prop
    have h0 : v + (0 : ℝ) • e = v := by simp
    have := (hc.tendsto.eventually (by rw [h0]; exact hm))
    filter_upwards [this] with s hs
    have h1 := hq s
    have h2 := hq 0
    rw [h0] at h2
    simp only [hqdef, hl, h0]
    rw [← h1, ← h2]
    exact hs
  have hd1 : deriv q = fun s => deriv l s + κ / 2 * (2 * inner ℝ v e + ‖e‖ ^ 2 * (2 * s)) := by
    funext s
    have ha := (hlc.differentiable (by norm_num) s).hasDerivAt
    have hb : HasDerivAt (fun s : ℝ => ‖v‖ ^ 2 + 2 * inner ℝ v e * s + ‖e‖ ^ 2 * s ^ 2)
        (2 * inner ℝ v e + ‖e‖ ^ 2 * (2 * s)) s := by
      have h1 := ((hasDerivAt_id s).const_mul (2 * inner ℝ v e)).const_add (‖v‖ ^ 2)
      have h2 := (hasDerivAt_pow 2 s).const_mul (‖e‖ ^ 2)
      simpa using h1.fun_add h2
    exact (ha.fun_add (hb.const_mul (κ / 2))).deriv
  have hdl : Differentiable ℝ (deriv l) := by
    have : ContDiff ℝ 1 (deriv l) := by
      have h2 : ContDiff ℝ (1 + 1) l := by simpa [one_add_one_eq_two] using hlc
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    exact this.differentiable (by norm_num)
  have hd2 : deriv (deriv q) 0 = deriv (deriv l) 0 + κ * ‖e‖ ^ 2 := by
    rw [hd1]
    have ha := (hdl 0).hasDerivAt
    have hb : HasDerivAt (fun s : ℝ => 2 * inner ℝ v e + ‖e‖ ^ 2 * (2 * s)) (‖e‖ ^ 2 * 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul (‖e‖ ^ 2)).const_add
        (2 * inner ℝ v e)
    rw [(ha.fun_add (hb.const_mul (κ / 2))).deriv]
    ring
  have hqc : ContinuousAt q 0 := by
    have : Continuous q := by
      have := hlc.continuous
      fun_prop
    exact this.continuousAt
  have := deriv_deriv_nonneg_of_isLocalMin hqm hqc
  rw [hd2] at this
  linarith

end TruthMines.LandauCoulomb
