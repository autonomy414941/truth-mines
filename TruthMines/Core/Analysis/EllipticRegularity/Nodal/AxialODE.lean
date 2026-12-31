/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.Polynomial.ShiftedLegendre
public import TruthMines.Core.Analysis.EllipticRegularity.Nodal.AngularCalculus
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The smooth meridional Legendre equation

The polar singularity is handled with a Wronskian that carries the
factor sin(theta). Smoothness through the pole forces the Wronskian
to vanish. Ordinary linear ODE uniqueness applies on compact
intervals strictly inside the meridian, so no singular ODE uniqueness
theorem is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Real Set Metric Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Nodal

open TruthMines.Core.Algebra.Polynomial.ShiftedLegendre

/-- The normalized zonal profile, evaluated using the native shifted
Legendre polynomial. -/
def axialLegendreProfile (k : ℕ) (t : ℝ) : ℝ :=
  (shiftedLegendreReal k).eval ((1-Real.cos t)/2)

theorem axialLegendreProfile_smooth (k : ℕ) : ContDiff ℝ ∞ (axialLegendreProfile k) := by
  have hp : ContDiff ℝ ∞ (fun x : ℝ => (shiftedLegendreReal k).eval x) := by
    simpa [Polynomial.aeval_def] using
      (shiftedLegendreReal k).contDiff_aeval (𝕜:=ℝ) ∞
  exact hp.comp ((contDiff_const.sub Real.contDiff_cos).div_const 2)

theorem axialLegendreProfile_zero (k : ℕ) : axialLegendreProfile k 0 = 1 := by
  unfold axialLegendreProfile
  rw [Real.cos_zero,sub_self,zero_div,shiftedLegendre_eval_zero]

/-- The derivative of the exact normalized meridional profile. -/
theorem axialLegendreProfile_hasDerivAt (k : ℕ) (t : ℝ) :
    HasDerivAt (axialLegendreProfile k)
      ((shiftedLegendreReal k).derivative.eval ((1-Real.cos t)/2) * (Real.sin t/2)) t := by
  have hz : HasDerivAt (fun s : ℝ => (1-Real.cos s)/2) (Real.sin t/2) t := by
    simpa using (((Real.hasDerivAt_cos t).const_sub 1).div_const 2)
  exact ((shiftedLegendreReal k).hasDerivAt _).comp t hz

private theorem legendre_second (k : ℕ) (t : ℝ) :
    HasDerivAt (deriv (axialLegendreProfile k))
      ((shiftedLegendreReal k).derivative.derivative.eval ((1-Real.cos t)/2) *
        (Real.sin t/2)^2 +
        (shiftedLegendreReal k).derivative.eval ((1-Real.cos t)/2) * (Real.cos t/2)) t := by
  have he : deriv (axialLegendreProfile k) = fun s =>
      (shiftedLegendreReal k).derivative.eval ((1-Real.cos s)/2)*(Real.sin s/2) :=
    funext fun s => (axialLegendreProfile_hasDerivAt k s).deriv
  rw [he]
  have hz : HasDerivAt (fun s : ℝ => (1-Real.cos s)/2) (Real.sin t/2) t := by
    simpa using (((Real.hasDerivAt_cos t).const_sub 1).div_const 2)
  have h := (((shiftedLegendreReal k).derivative.hasDerivAt _).comp t hz).mul
    ((Real.hasDerivAt_sin t).div_const 2)
  convert h using 1
  · rfl
  · simp [pow_two,mul_assoc]

/-- Actual weighted angular ODE for the normalized Legendre profile. -/
theorem axialLegendreProfile_equation (k : ℕ) (t : ℝ) :
    Real.sin t * deriv (deriv (axialLegendreProfile k)) t +
      Real.cos t * deriv (axialLegendreProfile k) t +
      (k:ℝ)*((k:ℝ)+1)*Real.sin t*axialLegendreProfile k t = 0 := by
  rw [(axialLegendreProfile_hasDerivAt k t).deriv,(legendre_second k t).deriv]
  let z := (1-Real.cos t)/2
  have h := congrArg (fun p : ℝ[X] => p.eval z) (shiftedLegendre_equation k)
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_natCast,eval_zero] at h
  unfold axialLegendreProfile
  have h2 : (2:ℝ[X]).eval z=2 := by simp
  rw [h2] at h
  dsimp only [z] at h
  linear_combination Real.sin t*h +
    (Real.sin t*(shiftedLegendreReal k).derivative.derivative.eval ((1-Real.cos t)/2)/4) *
      Real.sin_sq_add_cos_sq t

private theorem weightedWronskian_zero {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (lam : ℝ)
    (hfO : ∀ t∈Ioo (0:ℝ) Real.pi,
      Real.sin t * deriv (deriv f) t+Real.cos t*deriv f t+lam*Real.sin t*f t=0)
    (hgO : ∀ t∈Ioo (0:ℝ) Real.pi,
      Real.sin t * deriv (deriv g) t+Real.cos t*deriv g t+lam*Real.sin t*g t=0)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    deriv f t*g t - f t*deriv g t=0 := by
  let W (s : ℝ) := Real.sin s*(deriv f s*g s-f s*deriv g s)
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hW : ContDiff ℝ ∞ W := Real.contDiff_sin.mul ((hdf.mul hg).sub (hf.mul hdg))
  have hWt (s : ℝ) (hs : s∈Ioo (0:ℝ) Real.pi) : deriv W s=0 := by
    have h := (Real.hasDerivAt_sin s).mul
      ((((hdf.differentiable (by simp) s).hasDerivAt).mul ((hg.differentiable (by simp) s).hasDerivAt)).sub
        (((hf.differentiable (by simp) s).hasDerivAt).mul ((hdg.differentiable (by simp) s).hasDerivAt)))
    have he := h.deriv
    change deriv W s = _ at he
    rw [he]
    change Real.cos s*(deriv f s*g s-f s*deriv g s) +
      Real.sin s*(deriv (deriv f) s*g s+deriv f s*deriv g s-(deriv f s*deriv g s+f s*deriv (deriv g) s))=0
    linear_combination g s*hfO s hs - f s*hgO s hs
  have hW0 : W 0=0 := by simp [W]
  obtain ⟨s,hs,h⟩ := exists_deriv_eq_slope W ht.1 hW.continuous.continuousOn
    ((hW.differentiable (by simp)).differentiableOn)
  rw [hWt s ⟨hs.1,hs.2.trans ht.2⟩,hW0,sub_zero,sub_zero] at h
  have hzero : W t=0 := by
    have htne : t≠0 := ht.1.ne'
    field_simp [htne] at h
    linarith
  exact (mul_eq_zero.mp hzero).resolve_left (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'

private theorem linear_rhs_lipschitz (lam b M : ℝ) (hM : 0≤M) (hb : |b|≤M) :
    LipschitzWith ⟨1+|lam|+M,by positivity⟩
      (fun x : ℝ×ℝ => (x.2, -lam*x.1+b*x.2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 : |x.1-y.1|≤dist x y := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have h2 : |x.2-y.2|≤dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h3 : |-lam*x.1+b*x.2-(-lam*y.1+b*y.2)| ≤ (|lam|+M)*dist x y := by
    rw [show -lam*x.1+b*x.2-(-lam*y.1+b*y.2) = -lam*(x.1-y.1)+b*(x.2-y.2) by ring]
    calc
      _ ≤ |-lam*(x.1-y.1)| + |b*(x.2-y.2)| := abs_add_le _ _
      _ = |lam| * |x.1-y.1|+|b| * |x.2-y.2| := by rw [abs_mul,abs_mul,abs_neg]
      _ ≤ |lam| * dist x y + M*dist x y := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hb dist_nonneg))
      _ = _ := by ring
  rw [Prod.dist_eq]
  change max (dist x.2 y.2) (dist (-lam*x.1+b*x.2) (-lam*y.1+b*y.2)) ≤ (1+|lam|+M)*dist x y
  rw [Real.dist_eq,Real.dist_eq]
  apply max_le
  · have hN : 0≤dist x y := dist_nonneg
    have hB : 0≤M*dist x y := mul_nonneg hM hN
    have hL : 0≤|lam| * dist x y := mul_nonneg (abs_nonneg lam) hN
    linarith [h2,hB,hL]
  · have hN : 0≤dist x y := dist_nonneg
    linarith [h3]

private theorem meridional_solution_unique {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (lam : ℝ)
    (hfO : ∀ t∈Ioo (0:ℝ) Real.pi,
      Real.sin t * deriv (deriv f) t+Real.cos t*deriv f t+lam*Real.sin t*f t=0)
    (hgO : ∀ t∈Ioo (0:ℝ) Real.pi,
      Real.sin t * deriv (deriv g) t+Real.cos t*deriv g t+lam*Real.sin t*g t=0)
    {t₀ : ℝ} (ht₀ : t₀∈Ioo (0:ℝ) Real.pi) (h₀ : f t₀=g t₀)
    (h₁ : deriv f t₀=deriv g t₀) :
    EqOn f g (Ioo (0:ℝ) Real.pi) := by
  intro t ht
  let a := min t t₀ / 2
  let b := (max t t₀ + Real.pi)/2
  have ha : 0<a := div_pos (lt_min ht.1 ht₀.1) (by norm_num)
  have hb : b<Real.pi := by
    dsimp [b]
    have h := max_lt ht.2 ht₀.2
    linarith
  have hta : t∈Ioo a b := by
    constructor
    · dsimp [a]; have h := min_le_left t t₀; linarith [ht.1]
    · dsimp [b]; have h := le_max_left t t₀; linarith [ht.2]
  have ht₀a : t₀∈Ioo a b := by
    constructor
    · dsimp [a]; have h := min_le_right t t₀; linarith [ht₀.1]
    · dsimp [b]; have h := le_max_right t t₀; linarith [ht₀.2]
  let c (s : ℝ) := -Real.cos s/Real.sin s
  have hc : ContinuousOn c (Icc a b) :=
    (Real.continuous_cos.neg.continuousOn).div Real.continuous_sin.continuousOn
      (fun s hs => (Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hs.1) (hs.2.trans_lt hb)).ne')
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let F (s : ℝ) := (f s,deriv f s)
  let G (s : ℝ) := (g s,deriv g s)
  let rhs (s : ℝ) (x : ℝ×ℝ) : ℝ×ℝ := (x.2,-lam*x.1+c s*x.2)
  have hLip : ∀ s∈Ioo a b, LipschitzOnWith ⟨1+|lam|+max M 0,by positivity⟩ (rhs s) univ := by
    intro s hs
    exact (linear_rhs_lipschitz lam (c s) (max M 0) (le_max_right _ _)
      (by simpa [Real.norm_eq_abs] using (hM s ⟨hs.1.le,hs.2.le⟩).trans (le_max_left M 0))).lipschitzOnWith
  have hsol (u : ℝ→ℝ) (hu : ContDiff ℝ ∞ u)
      (he : ∀ t∈Ioo (0:ℝ) Real.pi, Real.sin t*deriv (deriv u) t+
        Real.cos t*deriv u t+lam*Real.sin t*u t=0) (s : ℝ) (hs : s∈Ioo a b) :
      HasDerivAt (fun x => (u x,deriv u x)) (rhs s (u s,deriv u s)) s := by
    have hsi : s∈Ioo (0:ℝ) Real.pi := ⟨ha.trans hs.1,hs.2.trans hb⟩
    have hsne : Real.sin s≠0 := (Real.sin_pos_of_pos_of_lt_pi hsi.1 hsi.2).ne'
    have hrel : deriv (deriv u) s = -lam*u s+c s*deriv u s := by
      dsimp [c]
      field_simp [hsne]
      linear_combination he s hsi
    have h := ((hu.differentiable (by simp) s).hasDerivAt).prodMk
      (((((contDiff_infty_iff_deriv.mp hu).2).differentiable (by simp) s)).hasDerivAt)
    rwa [hrel] at h
  have heq := ODE_solution_unique_of_mem_Ioo (s:=fun _ => Set.univ) hLip ht₀a
    (fun s hs => ⟨hsol f hf hfO s hs,trivial⟩)
    (fun s hs => ⟨hsol g hg hgO s hs,trivial⟩)
    (show F t₀=G t₀ by simp [F,G,h₀,h₁]) hta
  exact congrArg Prod.fst heq

/-- Every globally smooth meridional solution of the angular equation is a
constant multiple of the normalized Legendre profile on the whole closed
meridian, including the two poles. -/
theorem smooth_meridional_legendre {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (hODE : ∀ t∈Ioo (0:ℝ) Real.pi,
      Real.sin t*deriv (deriv f) t+Real.cos t*deriv f t+
        (k:ℝ)*((k:ℝ)+1)*Real.sin t*f t=0) :
    ∃ C : ℝ, ∀ t∈Icc (0:ℝ) Real.pi, f t=C*axialLegendreProfile k t := by
  let g := axialLegendreProfile k
  have hg := axialLegendreProfile_smooth k
  have hge : ∀ t∈Ioo (0:ℝ) Real.pi,
      Real.sin t*deriv (deriv g) t+Real.cos t*deriv g t+
        (k:ℝ)*((k:ℝ)+1)*Real.sin t*g t=0 := fun t _ => axialLegendreProfile_equation k t
  have hg0 : g 0=1 := axialLegendreProfile_zero k
  have hne : {t | g t≠0}∈𝓝 (0:ℝ) :=
    (isOpen_compl_singleton.preimage hg.continuous).mem_nhds (by change g 0 ≠ 0; rw [hg0]; norm_num)
  obtain ⟨ε,hε,hnear⟩ := Metric.mem_nhds_iff.mp hne
  let t₀ := min ε Real.pi / 2
  have ht₀pos : 0<t₀ := by dsimp [t₀]; positivity
  have ht₀ : t₀∈Ioo (0:ℝ) Real.pi := ⟨ht₀pos,by dsimp [t₀]; linarith [min_le_right ε Real.pi,Real.pi_pos]⟩
  have ht₀ball : t₀∈ball (0:ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht₀pos]
    dsimp [t₀]
    linarith [min_le_left ε Real.pi]
  have hg₀ne : g t₀≠0 := hnear ht₀ball
  let C := f t₀/g t₀
  have hc0 : f t₀=C*g t₀ := by dsimp [C]; field_simp [hg₀ne]
  have hW := weightedWronskian_zero hf hg ((k:ℝ)*((k:ℝ)+1)) hODE hge ht₀
  have hc1 : deriv f t₀=C*deriv g t₀ := by
    dsimp [C]
    field_simp [hg₀ne]
    linarith
  let G (s : ℝ) := C*g s
  have hGs : ContDiff ℝ ∞ G := contDiff_const.mul hg
  have hGd : deriv G = fun s => C*deriv g s := by
    funext s
    exact (((hg.differentiable (by simp) s).hasDerivAt).const_mul C).deriv
  have hGdd : deriv (deriv G) = fun s => C*deriv (deriv g) s := by
    rw [hGd]
    funext s
    exact (((((contDiff_infty_iff_deriv.mp hg).2).differentiable (by simp) s).hasDerivAt).const_mul C).deriv
  have hGO : ∀ t∈Ioo (0:ℝ) Real.pi, Real.sin t*deriv (deriv G) t+
    Real.cos t*deriv G t+(k:ℝ)*((k:ℝ)+1)*Real.sin t*G t=0 := by
    intro t ht
    rw [hGdd,hGd]
    dsimp only [G]
    linear_combination C*hge t ht
  have hi := meridional_solution_unique hf hGs ((k:ℝ)*((k:ℝ)+1)) hODE hGO ht₀ hc0
    (by rw [hGd]; exact hc1)
  have hclosed := hi.closure hf.continuous hGs.continuous
  rw [closure_Ioo Real.pi_pos.ne] at hclosed
  exact ⟨C,hclosed⟩

end TruthMines.Core.Analysis.EllipticRegularity.Nodal
end
