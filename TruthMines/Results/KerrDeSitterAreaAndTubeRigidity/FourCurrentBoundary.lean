module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrentIdentity
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RectangleExhaustion
import Mathlib.Tactic

/-! # Vanishing boundary flux from the decay of the actual four currents

The unweighted frame coefficients may grow as the reciprocal of the distance
to a rod. Each occurrence of such a coefficient in the boundary current is
accompanied by *two* Dirichlet defects. We do not assume zero flux.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate Topology
open Complex Set Filter MeasureTheory
open TruthMines.Core.Geometry.Lorentzian.Ernst
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent

/-- Closed-form boundary rate in terms of the fields themselves. -/
theorem current_decay {d M : ℝ} {w P Q T U A C : ℂ} (hd : 0<d) (hm : 0≤M)
    (hw : ‖w‖≤M) (hp : ‖P‖≤M) (hq : ‖Q‖≤M)
    (ht : ‖T‖≤M*d) (hu : ‖U‖≤M*d) (ha : d*‖A‖≤M) (hc : d*‖C‖≤M) :
    ‖leftCurrent w P T U A C‖+‖rightCurrent w Q U‖ ≤
      (17*M^3+5*M^4)*d := by
  have ac : d*‖4*A+conj C‖ ≤ 5*M := by
    have v := norm_add_le (4*A) (conj C)
    rw [norm_mul,Complex.norm_conj] at v
    norm_num at v
    nlinarith only [mul_le_mul_of_nonneg_left v hd.le,ha,hc]
  have ta : ‖T‖*‖4*A+conj C‖ ≤ 5*M^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg (4*A+conj C)),
      mul_le_mul_of_nonneg_left ac hm]
  have uta : ‖U*conj T*(4*A+conj C)‖ ≤ 5*M^3*d := by
    simp only [norm_mul,Complex.norm_conj]
    nlinarith only [mul_le_mul hu ta (mul_nonneg (norm_nonneg T) (norm_nonneg _)) (mul_nonneg hm hd.le)]
  have pt : ‖12*P*conj T‖≤12*M^2*d := by
    simp only [norm_mul,Complex.norm_conj]; norm_num
    nlinarith only [mul_le_mul hp ht (norm_nonneg T) hm]
  have qu : ‖5*Q*conj U‖≤5*M^2*d := by
    simp only [norm_mul,Complex.norm_conj]; norm_num
    nlinarith only [mul_le_mul hq hu (norm_nonneg U) hm]
  have sum := (norm_sub_le (12*P*conj T) (U*conj T*(4*A+conj C))).trans (add_le_add pt uta)
  unfold leftCurrent rightCurrent
  rw [norm_mul,norm_mul]
  nlinarith only [mul_le_mul hw sum (norm_nonneg _) hm, mul_le_mul hw qu (norm_nonneg _) hm]

theorem flux_bound (F G : ℂ → ℂ) (j : Fin 2) (p : ℝ×ℝ) :
    |flux F G j p| ≤ ‖F (equivRealProdCLM.symm p)‖+‖G (equivRealProdCLM.symm p)‖ := by
  fin_cases j
  · exact (abs_add_le _ _).trans (add_le_add (abs_re_le_norm _) (abs_re_le_norm _))
  · exact (abs_add_le _ _).trans (add_le_add (by simpa using abs_im_le_norm (F (equivRealProdCLM.symm p))) (abs_im_le_norm _))

/-- A uniform linear collar bound controls the flux through *every* rod
including both sides of every corner. No trace differentiability is needed. -/
theorem normal_collar_flux_tendsto {a b c d K : ℝ} (hab : a<b) (hcd : c<d) (hK : 0≤K)
    {F : Fin 2 → (ℝ×ℝ) → ℝ}
    (boundX : ∀ p ∈ Ioo a b ×ˢ Ioo c d, |F 0 p| ≤ K*min (p.1-a) (b-p.1))
    (boundY : ∀ p ∈ Ioo a b ×ˢ Ioo c d, |F 1 p| ≤ K*min (p.2-c) (d-p.2)) :
    Tendsto (shrunkRectBoundaryFlux a b c d (fun _ _ => 1) F) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun δ : ℝ => 2*K*((b-a)+(d-c))*δ)
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show 0<(b-a)/2 by linarith)),
      nhdsWithin_le_nhds (gt_mem_nhds (show 0<(d-c)/2 by linarith))] with δ hd hx hy
    change 0<δ at hd
    have ha' : a+δ≤b-δ := by linarith
    have hc' : c+δ≤d-δ := by linarith
    have bx (x : ℝ) (lx : x=a+δ ∨ x=b-δ) (y : ℝ) (iy : y ∈ Icc (c+δ) (d-δ)) :
        |F 0 (x,y)| ≤ K*δ := by
      rcases lx with rfl|rfl
      · exact (boundX _ ⟨⟨by linarith,by linarith⟩,⟨by linarith [iy.1],by linarith [iy.2]⟩⟩).trans
          (mul_le_mul_of_nonneg_left (by dsimp; exact (min_le_left _ _).trans (by linarith)) hK)
      · exact (boundX _ ⟨⟨by linarith,by linarith⟩,⟨by linarith [iy.1],by linarith [iy.2]⟩⟩).trans
          (mul_le_mul_of_nonneg_left (by dsimp; exact (min_le_right _ _).trans (by linarith)) hK)
    have by' (y : ℝ) (ly : y=c+δ ∨ y=d-δ) (x : ℝ) (ix : x ∈ Icc (a+δ) (b-δ)) :
        |F 1 (x,y)| ≤ K*δ := by
      rcases ly with rfl|rfl
      · exact (boundY _ ⟨⟨by linarith [ix.1],by linarith [ix.2]⟩,⟨by linarith,by linarith⟩⟩).trans
          (mul_le_mul_of_nonneg_left (by dsimp; exact (min_le_left _ _).trans (by linarith)) hK)
      · exact (boundY _ ⟨⟨by linarith [ix.1],by linarith [ix.2]⟩,⟨by linarith,by linarith⟩⟩).trans
          (mul_le_mul_of_nonneg_left (by dsimp; exact (min_le_right _ _).trans (by linarith)) hK)
    have sx := intervalIntegral.norm_integral_le_of_norm_le_const (a:=c+δ) (b:=d-δ)
      (C:=2*K*δ) (f:=fun y => F 0 (b-δ,y)-F 0 (a+δ,y)) (by
        intro y hy'; rw [uIoc_of_le hc'] at hy'
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by
          linarith [bx _ (Or.inr rfl) _ ⟨hy'.1.le,hy'.2⟩,bx _ (Or.inl rfl) _ ⟨hy'.1.le,hy'.2⟩]))
    have sy := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a+δ) (b:=b-δ)
      (C:=2*K*δ) (f:=fun x => F 1 (x,d-δ)-F 1 (x,c+δ)) (by
        intro x hx'; rw [uIoc_of_le ha'] at hx'
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by
          linarith [by' _ (Or.inr rfl) _ ⟨hx'.1.le,hx'.2⟩,by' _ (Or.inl rfl) _ ⟨hx'.1.le,hx'.2⟩]))
    simp only [shrunkRectBoundaryFlux,one_mul]
    apply (norm_add_le _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hc')] at sx
    rw [abs_of_nonneg (sub_nonneg.mpr ha')] at sy
    nlinarith only [sx,sy,mul_nonneg hK (sq_nonneg δ)]
  · have limit : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using limit.const_mul (2*K*((b-a)+(d-c)))

/-- For the chiral currents both Cartesian components obey the
stronger four-sided collar estimate. -/
theorem collar_flux_tendsto {a b c d K : ℝ} (hab : a<b) (hcd : c<d) (hK : 0≤K)
    {F : Fin 2 → (ℝ×ℝ) → ℝ}
    (bound : ∀ p ∈ Ioo a b ×ˢ Ioo c d, ∀ i,
      |F i p| ≤ K*min (min (p.1-a) (b-p.1)) (min (p.2-c) (d-p.2))) :
    Tendsto (shrunkRectBoundaryFlux a b c d (fun _ _ => 1) F) (𝓝[>] 0) (𝓝 0) :=
  normal_collar_flux_tendsto hab hcd hK
    (fun p hp => (bound p hp 0).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK))
    (fun p hp => (bound p hp 1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK))

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
