module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateRegularity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Covariance of the weighted Weyl Laplacian

The prolate-to-spherical change preserves the Weyl coordinates $\rho,z$.
The focal-distance inverse covers the spherical exterior. The exact
Fréchet chain rule and the diagonal gradient Gram matrix prove covariance
of the two weighted divergence operators, with positive factor
$(r^2-c^2y^2)/(r^2-c^2(1-y^2))$.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian.Ernst

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Height on the Weyl symmetry axis, $z=ry$. -/
def cylindricalZ (p : OrbitPoint) : ℝ := p.1*p.2
def sphericalRadius (c : ℝ) (p : OrbitPoint) : ℝ :=
  Real.sqrt (densitySq c p + (cylindricalZ p)^2)
def sphericalPolar (c : ℝ) (p : OrbitPoint) : ℝ :=
  cylindricalZ p / sphericalRadius c p
/-- Prolate chart to the spherical meridional chart at the same Weyl $(\rho,z)$. -/
def toSpherical (c : ℝ) (p : OrbitPoint) : OrbitPoint :=
  (sphericalRadius c p, sphericalPolar c p)

private theorem radius_radicand (c : ℝ) (p : OrbitPoint) :
    densitySq c p + (cylindricalZ p)^2 = p.1^2 - c^2*(1-p.2^2) := by
  unfold densitySq radialWeight polarWeight cylindricalZ
  ring

private theorem radius_pos {c : ℝ} (hc : 0 ≤ c) {p : OrbitPoint} (hp : p ∈ domain c) :
    0 < sphericalRadius c p :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (mul_pos (radialWeight_pos hc hp) (polarWeight_pos hp)) (sq_nonneg _))

private theorem radius_sq {c : ℝ} (hc : 0 ≤ c) {p : OrbitPoint} (hp : p ∈ domain c) :
    (sphericalRadius c p)^2 = p.1^2 - c^2*(1-p.2^2) := by
  rw [sphericalRadius, Real.sq_sqrt, radius_radicand]
  exact add_nonneg (mul_pos (radialWeight_pos hc hp) (polarWeight_pos hp)).le (sq_nonneg _)

theorem toSpherical_mem {c : ℝ} (hc : 0 ≤ c) {p : OrbitPoint} (hp : p ∈ domain c) :
    toSpherical c p ∈ domain 0 := by
  have hS := radius_pos hc hp
  have hq : 0 < densitySq c p := mul_pos (radialWeight_pos hc hp) (polarWeight_pos hp)
  have hs : (cylindricalZ p)^2 < (sphericalRadius c p)^2 := by
    rw [radius_sq hc hp, ← radius_radicand c p]
    linarith
  have habs : |cylindricalZ p| < sphericalRadius c p :=
    (sq_lt_sq₀ (abs_nonneg _) hS.le).mp (by simpa only [sq_abs] using hs)
  have hY : |sphericalPolar c p| < 1 := by
    rw [sphericalPolar, abs_div, abs_of_pos hS]
    exact (div_lt_iff₀ hS).mpr (by simpa using habs)
  exact ⟨hS, abs_lt.mp hY⟩

/-- The focal-distance inverse covers the entire spherical exterior, also when $c=0$. -/
theorem toSpherical_surjectiveOn_zero {c : ℝ} (hc : 0 ≤ c) {p : OrbitPoint} (hp : p ∈ domain 0) :
    ∃ q ∈ domain c, toSpherical c q = p := by
  let z := p.1*p.2
  let ρsq := radiusSq p * polarWeight p
  have hS : 0 < p.1 := hp.1
  have hρ : 0 < ρsq := mul_pos (pow_pos hS 2) (polarWeight_pos hp)
  let dp := Real.sqrt (ρsq + (z+c)^2)
  let dm := Real.sqrt (ρsq + (z-c)^2)
  have hdp : dp^2 = ρsq + (z+c)^2 := Real.sq_sqrt (by positivity)
  have hdm : dm^2 = ρsq + (z-c)^2 := Real.sq_sqrt (by positivity)
  have hdppos : 0 ≤ dp := Real.sqrt_nonneg _
  have hdmpos : 0 ≤ dm := Real.sqrt_nonneg _
  have hPlus : |z+c| < dp := (sq_lt_sq₀ (abs_nonneg _) hdppos).mp (by rw [sq_abs,hdp]; linarith)
  have hMinus : |z-c| < dm := (sq_lt_sq₀ (abs_nonneg _) hdmpos).mp (by rw [sq_abs,hdm]; linarith)
  let r := (dp+dm)/2
  have hr : c < r := by dsimp [r]; linarith [le_abs_self (z+c), neg_le_abs (z-c)]
  have hrpos : 0 < r := hc.trans_lt hr
  have hzr₁ : -r < z := by dsimp [r]; linarith [neg_le_abs (z+c), neg_le_abs (z-c)]
  have hzr₂ : z < r := by dsimp [r]; linarith [le_abs_self (z+c), le_abs_self (z-c)]
  let y := z/r
  have hy : |y| < 1 := by
    dsimp [y]
    rw [abs_div, abs_of_pos hrpos]
    exact (div_lt_iff₀ hrpos).mpr (by simpa using (abs_lt.mpr ⟨by linarith, hzr₂⟩ : |z| < r))
  have hyR : r*y=z := by dsimp [y]; field_simp
  have hD : (dp-dm)*r = 2*z*c := by
    calc
      _ = (dp^2-dm^2)/2 := by dsimp [r]; ring
      _ = _ := by rw [hdp, hdm]; ring
  have hcy : c*y = (dp-dm)/2 := by
    apply mul_right_cancel₀ (ne_of_gt hrpos)
    calc
      c*y*r = c*z := by rw [mul_comm (c*y), ← mul_assoc, mul_comm r c, mul_assoc, hyR]
      _ = (dp-dm)/2*r := by linarith
  have hdp' : dp = r + c*y := by dsimp [r]; linarith
  have hRod : densitySq c (r,y) = ρsq := by
    have h := hdp
    rw [hdp', ← hyR] at h
    change (r^2-c^2)*(1-y^2)=ρsq
    nlinarith
  have hs' : sphericalRadius c (r,y) = p.1 := by
    rw [sphericalRadius, hRod, show cylindricalZ (r,y)=z from hyR]
    have hsum : ρsq + z^2 = p.1^2 := by dsimp [ρsq, radiusSq, polarWeight, z]; ring
    rw [hsum, Real.sqrt_sq_eq_abs, abs_of_pos hS]
  refine ⟨(r,y), ⟨hr, abs_lt.mp hy⟩, Prod.ext hs' ?_⟩
  change sphericalPolar c (r,y) = p.2
  rw [sphericalPolar, hs', show cylindricalZ (r,y)=z from hyR]
  exact mul_div_cancel_left₀ _ (ne_of_gt hS)


private theorem directional_prod_basis (f : OrbitPoint →L[ℝ] ℝ) (v : OrbitPoint) :
    f v = v.1 * f radial + v.2 * f polar := by
  have h : v = v.1 • radial + v.2 • polar := by ext <;> simp [radial,polar]
  calc
    f v = f (v.1 • radial + v.2 • polar) := congrArg f h
    _ = _ := by simp [smul_eq_mul]

private theorem d_pair_comp (v : OrbitPoint) {f S U : OrbitPoint → ℝ} {x : OrbitPoint}
    (hS : DifferentiableAt ℝ S x) (hU : DifferentiableAt ℝ U x)
    (hf : DifferentiableAt ℝ f (S x,U x)) :
    directional v (fun p => f (S p,U p)) x =
      directional v S x * directional radial f (S x,U x) +
      directional v U x * directional polar f (S x,U x) := by
  have h := hf.hasFDerivAt.comp x (hS.hasFDerivAt.prodMk hU.hasFDerivAt)
  unfold directional
  change (fderiv ℝ (f ∘ fun p => (S p, U p)) x) v = _
  rw [h.fderiv]
  exact directional_prod_basis (fderiv ℝ f (S x,U x)) _

private theorem d_pair_comp_second (v : OrbitPoint) {f S U : OrbitPoint → ℝ} {x : OrbitPoint}
    (hS : ContDiffAt ℝ 2 S x) (hU : ContDiffAt ℝ 2 U x)
    (hf : ContDiffAt ℝ 2 f (S x,U x)) :
    directional v (directional v (fun p => f (S p,U p))) x =
      directional v (directional v S) x * directional radial f (S x,U x) +
      directional v (directional v U) x * directional polar f (S x,U x) +
      (directional v S x)^2 * directional radial (directional radial f) (S x,U x) +
      (directional v U x)^2 * directional polar (directional polar f) (S x,U x) +
      directional v S x * directional v U x *
        (directional polar (directional radial f) (S x,U x) +
          directional radial (directional polar f) (S x,U x)) := by
  have hs := hS.differentiableAt (by simp)
  have hu := hU.differentiableAt (by simp)
  have hpair := hs.prodMk hu
  have hnear : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ 2 f (S p,U p) :=
    hpair.continuousAt (hf.eventually (by simp))
  have h1 :
      directional v (fun p => f (S p,U p)) =ᶠ[𝓝 x]
        (fun p => directional v S p * directional radial f (S p,U p) +
          directional v U p * directional polar f (S p,U p)) := by
    filter_upwards [hS.eventually (by simp),hU.eventually (by simp),hnear] with p hsp hup hfp
    exact d_pair_comp v (hsp.differentiableAt (by simp)) (hup.differentiableAt (by simp)) (hfp.differentiableAt (by simp))
  have hds := (directional_contDiffAt (n := 1) v hS).differentiableAt (by simp)
  have hdu := (directional_contDiffAt (n := 1) v hU).differentiableAt (by simp)
  have hfr := (directional_contDiffAt (n := 1) radial hf).differentiableAt (by simp)
  have hfu := (directional_contDiffAt (n := 1) polar hf).differentiableAt (by simp)
  have hDr : DifferentiableAt ℝ (fun p => directional radial f (S p,U p)) x := by
    change DifferentiableAt ℝ (directional radial f ∘ fun p => (S p,U p)) x
    exact hfr.comp x hpair
  have hDu : DifferentiableAt ℝ (fun p => directional polar f (S p,U p)) x := by
    change DifferentiableAt ℝ (directional polar f ∘ fun p => (S p,U p)) x
    exact hfu.comp x hpair
  rw [directional_congr v h1,
    directional_add_real v (hds.fun_mul hDr) (hdu.fun_mul hDu),
    directional_mul_real v hds hDr, directional_mul_real v hdu hDu,
    d_pair_comp v hs hu hfr, d_pair_comp v hs hu hfu]
  ring

private theorem laplace_expanded (c : ℝ) {f : OrbitPoint → ℝ} {x : OrbitPoint}
    (hf : ContDiffAt ℝ 2 f x) :
    weightedLaplacian directions (weights c) f x =
      radialWeight c x * directional radial (directional radial f) x +
      polarWeight x * directional polar (directional polar f) x +
      2*x.1*directional radial f x - 2*x.2*directional polar f x := by
  have hA : DifferentiableAt ℝ (radialWeight c) x := by unfold radialWeight; fun_prop
  have hB : DifferentiableAt ℝ polarWeight x := by unfold polarWeight; fun_prop
  have hdr := (directional_contDiffAt (n := 1) radial hf).differentiableAt (by simp)
  have hdy := (directional_contDiffAt (n := 1) polar hf).differentiableAt (by simp)
  rw [weightedLaplacian, weightedDivergence, Fin.sum_univ_two]
  change directional radial (fun p => radialWeight c p * directional radial f p) x +
    directional polar (fun p => polarWeight p * directional polar f p) x = _
  rw [directional_mul_real radial hA hdr, directional_mul_real polar hB hdy, directional_radialWeight, directional_polarWeight]
  simp only [radial, polar, mul_one]
  ring

private theorem laplace_pair_comp (c : ℝ) {f S U : OrbitPoint → ℝ} {x : OrbitPoint}
    (hS : ContDiffAt ℝ 2 S x) (hU : ContDiffAt ℝ 2 U x)
    (hf : ContDiffAt ℝ 2 f (S x,U x)) :
    weightedLaplacian directions (weights c) (fun p => f (S p,U p)) x =
      weightedLaplacian directions (weights c) S x * directional radial f (S x,U x) +
      weightedLaplacian directions (weights c) U x * directional polar f (S x,U x) +
      (radialWeight c x * (directional radial S x)^2 + polarWeight x * (directional polar S x)^2) *
        directional radial (directional radial f) (S x,U x) +
      (radialWeight c x * (directional radial U x)^2 + polarWeight x * (directional polar U x)^2) *
        directional polar (directional polar f) (S x,U x) +
      (radialWeight c x * directional radial S x * directional radial U x +
          polarWeight x * directional polar S x * directional polar U x) *
        (directional polar (directional radial f) (S x,U x) +
          directional radial (directional polar f) (S x,U x)) := by
  have he : ContDiffAt ℝ 2 (fun p => f (S p,U p)) x :=
    hf.comp x (hS.prodMk hU)
  rw [laplace_expanded c he, laplace_expanded c hS, laplace_expanded c hU,
    d_pair_comp_second radial hS hU hf, d_pair_comp_second polar hS hU hf,
    d_pair_comp radial (hS.differentiableAt (by simp)) (hU.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    d_pair_comp polar (hS.differentiableAt (by simp)) (hU.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  ring


private theorem dir_constant (v : E) (a : ℝ) (x : E) : directional v (fun _ => a) x = 0 := by
  simp [directional]

private theorem dir_mul_second (v : OrbitPoint) {f g : OrbitPoint → ℝ} {x : OrbitPoint}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    directional v (directional v (fun p => f p * g p)) x =
      directional v (directional v f) x * g x + 2 * directional v f x * directional v g x +
        f x * directional v (directional v g) x := by
  have he : directional v (fun p => f p*g p) =ᶠ[𝓝 x]
      (fun p => directional v f p * g p + f p * directional v g p) := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with p hp hq
    exact directional_mul_real v (hp.differentiableAt (by simp)) (hq.differentiableAt (by simp))
  have hdf := (directional_contDiffAt (n := 1) v hf).differentiableAt (by simp)
  have hdg := (directional_contDiffAt (n := 1) v hg).differentiableAt (by simp)
  have hfd := hf.differentiableAt (by simp)
  have hgd := hg.differentiableAt (by simp)
  rw [directional_congr v he, directional_add_real v (hdf.fun_mul hgd) (hfd.fun_mul hdg),
    directional_mul_real v hdf hgd, directional_mul_real v hfd hdg]
  ring

private theorem laplace_mul (c : ℝ) {f g : OrbitPoint → ℝ} {x : OrbitPoint}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    weightedLaplacian directions (weights c) (fun p => f p*g p) x =
      weightedLaplacian directions (weights c) f x * g x + f x * weightedLaplacian directions (weights c) g x +
      2*(radialWeight c x * directional radial f x * directional radial g x +
          polarWeight x * directional polar f x * directional polar g x) := by
  rw [laplace_expanded c (hf.mul hg), laplace_expanded c hf, laplace_expanded c hg,
    dir_mul_second radial hf hg, dir_mul_second polar hf hg,
    directional_mul_real radial (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    directional_mul_real polar (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  ring

private theorem laplace_local_eq (c : ℝ) {f g : OrbitPoint → ℝ} {x : OrbitPoint} (h : f =ᶠ[𝓝 x] g) :
    weightedLaplacian directions (weights c) f x = weightedLaplacian directions (weights c) g x := by
  unfold weightedLaplacian weightedDivergence
  apply Finset.sum_congr rfl
  intro i _
  apply directional_congr
  filter_upwards [Filter.Eventually.eventually_nhds h] with p hp
  rw [directional_congr (directions i) hp]

private theorem laplace_fst (c : ℝ) (p : OrbitPoint) :
    weightedLaplacian directions (weights c) Prod.fst p = 2*p.1 := by
  have h : ContDiffAt ℝ 2 (Prod.fst : OrbitPoint → ℝ) p := by fun_prop
  have hr : directional radial (Prod.fst : OrbitPoint → ℝ) = fun _ => 1 :=
    funext (fun q => d_fst radial q)
  have hy : directional polar (Prod.fst : OrbitPoint → ℝ) = fun _ => 0 :=
    funext (fun q => d_fst polar q)
  rw [laplace_expanded c h, hr, hy]
  simp [dir_constant]

private theorem laplace_snd (c : ℝ) (p : OrbitPoint) :
    weightedLaplacian directions (weights c) Prod.snd p = -2*p.2 := by
  have h : ContDiffAt ℝ 2 (Prod.snd : OrbitPoint → ℝ) p := by fun_prop
  have hr : directional radial (Prod.snd : OrbitPoint → ℝ) = fun _ => 0 :=
    funext (fun q => d_snd radial q)
  have hy : directional polar (Prod.snd : OrbitPoint → ℝ) = fun _ => 1 :=
    funext (fun q => d_snd polar q)
  rw [laplace_expanded c h, hr, hy]
  simp [dir_constant]

private theorem laplace_polarSq (c : ℝ) (p : OrbitPoint) :
    weightedLaplacian directions (weights c) (fun z => z.2^2) p = 2-6*p.2^2 := by
  have h : ContDiffAt ℝ 2 (Prod.snd : OrbitPoint → ℝ) p := by fun_prop
  simp only [pow_two]
  rw [laplace_mul c h h, laplace_snd, d_snd, d_snd]
  simp [radial,polar,polarWeight]
  ring

private theorem laplace_cylZ (c : ℝ) (p : OrbitPoint) :
    weightedLaplacian directions (weights c) cylindricalZ p = 0 := by
  have hx : ContDiffAt ℝ 2 (Prod.fst : OrbitPoint → ℝ) p := by fun_prop
  have hy : ContDiffAt ℝ 2 (Prod.snd : OrbitPoint → ℝ) p := by fun_prop
  unfold cylindricalZ
  rw [laplace_mul c hx hy, laplace_fst, laplace_snd, d_fst, d_fst, d_snd, d_snd]
  simp [radial,polar]
  ring

private theorem sphericalRadius_smooth {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    ContDiffAt ℝ 2 (sphericalRadius c) x := by
  have hh : 0 < densitySq c x + (cylindricalZ x)^2 :=
    add_pos_of_pos_of_nonneg (mul_pos (radialWeight_pos hc hx) (polarWeight_pos hx)) (sq_nonneg _)
  have h : ContDiffAt ℝ 2 (fun p => densitySq c p + (cylindricalZ p)^2) x := by
    unfold densitySq radialWeight polarWeight cylindricalZ
    fun_prop
  change ContDiffAt ℝ 2 (Real.sqrt ∘ (fun p => densitySq c p + (cylindricalZ p)^2)) x
  exact (Real.contDiffAt_sqrt (ne_of_gt hh)).comp x h

private theorem sphericalPolar_smooth {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    ContDiffAt ℝ 2 (sphericalPolar c) x := by
  have h : ContDiffAt ℝ 2 cylindricalZ x := by unfold cylindricalZ; fun_prop
  exact h.div (sphericalRadius_smooth hc hx) (ne_of_gt (radius_pos hc hx))

private theorem d_sphericalRadius {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint}
    (hx : x ∈ domain c) (v : OrbitPoint) :
    directional v (sphericalRadius c) x = (x.1*v.1+c^2*x.2*v.2)/(sphericalRadius c x) := by
  have hpos := radius_pos hc hx
  have hS := (sphericalRadius_smooth hc hx).differentiableAt (by simp)
  have hR : DifferentiableAt ℝ radiusSq x := by unfold radiusSq; fun_prop
  have hB : DifferentiableAt ℝ polarWeight x := by unfold polarWeight; fun_prop
  have hM : DifferentiableAt ℝ (fun p => c^2*polarWeight p) x := (differentiableAt_const _).fun_mul hB
  have hE : (fun p => sphericalRadius c p * sphericalRadius c p) =ᶠ[𝓝 x]
      (fun p => radiusSq p - c^2*polarWeight p) := by
    filter_upwards [(isOpen_domain c).mem_nhds hx] with p hp
    rw [← pow_two, radius_sq hc hp]
    rfl
  have hh := directional_congr v hE
  rw [directional_mul_real v hS hS, directional_sub_real v hR hM, d_radiusSq,
    directional_mul_real v (differentiableAt_const _) hB, dir_constant, zero_mul, zero_add, directional_polarWeight] at hh
  apply (eq_div_iff (ne_of_gt hpos)).mpr
  nlinarith only [hh]

private theorem d_sphericalProduct {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint}
    (hx : x ∈ domain c) (v : OrbitPoint) :
    directional v (sphericalRadius c) x * sphericalPolar c x +
      sphericalRadius c x * directional v (sphericalPolar c) x = v.1*x.2 + x.1*v.2 := by
  have hS := (sphericalRadius_smooth hc hx).differentiableAt (by simp)
  have hU := (sphericalPolar_smooth hc hx).differentiableAt (by simp)
  have hE : (fun p => sphericalRadius c p * sphericalPolar c p) =ᶠ[𝓝 x] cylindricalZ := by
    filter_upwards [(isOpen_domain c).mem_nhds hx] with p hp
    rw [sphericalPolar]
    field_simp [ne_of_gt (radius_pos hc hp)]
  have hh := directional_congr v hE
  rw [directional_mul_real v hS hU] at hh
  unfold cylindricalZ at hh
  rw [directional_mul_real v differentiableAt_fst differentiableAt_snd, d_fst, d_snd] at hh
  exact hh

private theorem d_radial_sphericalRadius {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    directional radial (sphericalRadius c) x = x.1/sphericalRadius c x := by
  rw [d_sphericalRadius hc hx]
  simp [radial]

private theorem d_polar_sphericalRadius {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    directional polar (sphericalRadius c) x = c^2*x.2/sphericalRadius c x := by
  rw [d_sphericalRadius hc hx]
  simp [polar]

private theorem d_radial_sphericalPolar {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    directional radial (sphericalPolar c) x = -(c^2*polarWeight x*x.2)/(sphericalRadius c x)^3 := by
  have hpos := ne_of_gt (radius_pos hc hx)
  have h := d_sphericalProduct hc hx radial
  rw [d_radial_sphericalRadius hc hx, sphericalPolar, cylindricalZ] at h
  simp only [show radial.1 = 1 from rfl, show radial.2 = 0 from rfl, one_mul, mul_zero, add_zero] at h
  field_simp [hpos] at h
  apply (eq_div_iff (pow_ne_zero 3 hpos)).mpr
  have hs := radius_sq hc hx
  unfold polarWeight
  linear_combination h + x.2 * hs

private theorem d_polar_sphericalPolar {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    directional polar (sphericalPolar c) x = x.1*radialWeight c x/(sphericalRadius c x)^3 := by
  have hpos := ne_of_gt (radius_pos hc hx)
  have h := d_sphericalProduct hc hx polar
  rw [d_polar_sphericalRadius hc hx, sphericalPolar, cylindricalZ] at h
  simp only [show polar.1 = 0 from rfl, show polar.2 = 1 from rfl, zero_mul, mul_one, zero_add] at h
  field_simp [hpos] at h
  apply (eq_div_iff (pow_ne_zero 3 hpos)).mpr
  have hs := radius_sq hc hx
  unfold radialWeight
  linear_combination h + x.1 * hs


def prolateVolume (c : ℝ) (x : OrbitPoint) : ℝ := x.1^2-c^2*x.2^2

theorem prolateVolume_pos {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    0 < prolateVolume c x := by
  have h : prolateVolume c x = radialWeight c x + c^2*polarWeight x := by unfold prolateVolume radialWeight polarWeight; ring
  rw [h]
  exact add_pos_of_pos_of_nonneg (radialWeight_pos hc hx) (mul_nonneg (sq_nonneg _) (polarWeight_pos hx).le)

private theorem gram_numerator {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    radialWeight c x*x.1^2+polarWeight x*(c^2*x.2)^2 = prolateVolume c x*(sphericalRadius c x)^2 := by
  rw [radius_sq hc hx]
  unfold radialWeight polarWeight prolateVolume
  ring

private theorem gram_radius {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    radialWeight c x*(directional radial (sphericalRadius c) x)^2 +
      polarWeight x*(directional polar (sphericalRadius c) x)^2 = prolateVolume c x := by
  rw [d_radial_sphericalRadius hc hx, d_polar_sphericalRadius hc hx]
  field_simp [ne_of_gt (radius_pos hc hx)]
  linear_combination gram_numerator hc hx

private theorem gram_cross {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    radialWeight c x*directional radial (sphericalRadius c) x*directional radial (sphericalPolar c) x +
      polarWeight x*directional polar (sphericalRadius c) x*directional polar (sphericalPolar c) x = 0 := by
  rw [d_radial_sphericalRadius hc hx, d_polar_sphericalRadius hc hx,
    d_radial_sphericalPolar hc hx, d_polar_sphericalPolar hc hx]
  field_simp [ne_of_gt (radius_pos hc hx)]
  ring

private theorem polar_factor {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    (sphericalRadius c x)^2*(1-(sphericalPolar c x)^2) = radialWeight c x*polarWeight x := by
  have hS : (sphericalRadius c x)^2 = densitySq c x+(cylindricalZ x)^2 := by
    rw [radius_sq hc hx, radius_radicand]
  have hZ : sphericalRadius c x*sphericalPolar c x = cylindricalZ x := by
    rw [sphericalPolar]
    field_simp [ne_of_gt (radius_pos hc hx)]
  calc
    _ = (sphericalRadius c x)^2-(sphericalRadius c x*sphericalPolar c x)^2 := by ring
    _ = _ := by rw [hZ, hS]; unfold densitySq; ring

private theorem gram_polar {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    radialWeight c x*(directional radial (sphericalPolar c) x)^2 +
      polarWeight x*(directional polar (sphericalPolar c) x)^2 =
        prolateVolume c x*(1-(sphericalPolar c x)^2)/(sphericalRadius c x)^2 := by
  have hn := ne_of_gt (radius_pos hc hx)
  rw [d_radial_sphericalPolar hc hx, d_polar_sphericalPolar hc hx]
  calc
    _ = (radialWeight c x*polarWeight x*(radialWeight c x*x.1^2+polarWeight x*(c^2*x.2)^2))/(sphericalRadius c x)^6 := by
      field_simp [hn]
      ring
    _ = _ := by
      rw [gram_numerator hc hx, ← polar_factor hc hx]
      field_simp [hn]

private theorem laplace_sphericalRadius {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    weightedLaplacian directions (weights c) (sphericalRadius c) x = 2*prolateVolume c x/(sphericalRadius c x) := by
  have hs := sphericalRadius_smooth hc hx
  have he : (fun p => sphericalRadius c p*sphericalRadius c p) =ᶠ[𝓝 x]
      (fun p => radiusSq p+c^2*(p.2)^2+(-c^2)) := by
    filter_upwards [(isOpen_domain c).mem_nhds hx] with p hp
    rw [← pow_two, radius_sq hc hp]
    unfold radiusSq
    ring
  have h := laplace_local_eq c he
  have hr : ContDiffAt ℝ 2 radiusSq x := by unfold radiusSq; fun_prop
  have hy : ContDiffAt ℝ 2 (fun p : OrbitPoint => p.2^2) x := by fun_prop
  have hGr :
      radialWeight c x*directional radial (sphericalRadius c) x*directional radial (sphericalRadius c) x +
        polarWeight x*directional polar (sphericalRadius c) x*directional polar (sphericalRadius c) x =
        prolateVolume c x := by
    simpa only [pow_two, mul_assoc] using gram_radius hc hx
  rw [laplace_mul c hs hs, weightedLaplacian_affine directions (weights c) hr hy (fun i => differentiableAt_weight c i x),
    weightedLaplacian_radiusSq, laplace_polarSq, hGr] at h
  apply (eq_div_iff (ne_of_gt (radius_pos hc hx))).mpr
  unfold prolateVolume at h ⊢
  linear_combination h/2

private theorem laplace_sphericalPolar {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c) :
    weightedLaplacian directions (weights c) (sphericalPolar c) x =
      -2*prolateVolume c x*sphericalPolar c x/(sphericalRadius c x)^2 := by
  have hn := ne_of_gt (radius_pos hc hx)
  have he : (fun p => sphericalRadius c p*sphericalPolar c p) =ᶠ[𝓝 x] cylindricalZ := by
    filter_upwards [(isOpen_domain c).mem_nhds hx] with p hp
    rw [sphericalPolar]
    field_simp [ne_of_gt (radius_pos hc hp)]
  have h := laplace_local_eq c he
  rw [laplace_mul c (sphericalRadius_smooth hc hx) (sphericalPolar_smooth hc hx),
    laplace_cylZ, gram_cross hc hx, laplace_sphericalRadius hc hx, mul_zero, add_zero] at h
  field_simp [hn] at h
  apply (eq_div_iff (pow_ne_zero 2 hn)).mpr
  linear_combination h

/-- Exact prolate-to-spherical covariance of the weighted vacuum orbit Laplacian. -/
theorem prolate_laplacian_covariance {c : ℝ} (hc : 0 ≤ c) {x : OrbitPoint} (hx : x ∈ domain c)
    {F : OrbitPoint → ℝ} (hF : ContDiffAt ℝ 2 F (toSpherical c x)) :
    weightedLaplacian directions (weights c) (F ∘ toSpherical c) x =
      prolateVolume c x/(sphericalRadius c x)^2 *
        weightedLaplacian directions (weights 0) F (toSpherical c x) := by
  change weightedLaplacian directions (weights c) (fun p => F (sphericalRadius c p,sphericalPolar c p)) x = _
  rw [laplace_pair_comp c (sphericalRadius_smooth hc hx) (sphericalPolar_smooth hc hx) hF,
    laplace_sphericalRadius hc hx, laplace_sphericalPolar hc hx, gram_radius hc hx,
    gram_polar hc hx, gram_cross hc hx, laplace_expanded 0 hF]
  simp only [toSpherical, radialWeight, polarWeight, zero_pow (by norm_num : 2 ≠ 0), sub_zero, zero_mul, add_zero]
  field_simp [ne_of_gt (radius_pos hc hx)]
  ring

/-- Smooth change from prolate coordinates to the spherical meridional chart. -/
theorem toSpherical_contDiffAt {c : ℝ} (hc : 0 ≤ c) {p : OrbitPoint} (hp : p ∈ domain c) :
    ContDiffAt ℝ 2 (toSpherical c) p :=
  (sphericalRadius_smooth hc hp).prodMk (sphericalPolar_smooth hc hp)

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
