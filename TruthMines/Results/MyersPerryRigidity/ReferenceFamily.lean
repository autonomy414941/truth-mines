module
public import TruthMines.Results.MyersPerryRigidity.ReferenceRadial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The comparison class contains nearby spin pairs, uniformly on the whole exterior. -/

@[expose] public noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace TruthMines.Results.MyersPerryRigidity
open TruthMines.Core.Geometry.Lorentzian

namespace Comparison

/-- The compact time sections used both here and in the radial comparison. -/
def slice (R : ℝ) : Set E := {x | x 0 = 0} ∩ r ⁻¹' Icc 1 R

theorem compact_slice (R : ℝ) : IsCompact (slice R) := by
  have hc : IsClosed (slice R) :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_Icc.preimage Ref.continuous_r)
  refine (isCompact_closedBall (0:E) R).of_isClosed_subset hc ?_
  intro x hx
  have hr : 1 ≤ r x := hx.2.1
  have ht : x 0 = 0 := hx.1
  rw [Metric.mem_closedBall,dist_zero_right]
  apply le_trans _ (show r x ≤ R from hx.2.2)
  refine (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ r x)).mpr fun i => ?_
  simp only [Real.norm_eq_abs]
  have he := Ref.r_sq x
  fin_cases i <;> simp only [Fin.isValue,Fin.reduceFinMk,ht] <;>
    rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3),
      sq_nonneg (x 4)]

end Comparison

namespace Ref.Family

/-- Inverse radius, unit direction and the two spins. -/
private abbrev Space := (ℝ × E) × (ℝ × ℝ)

private def point (a b : ℝ) (x : E) : Space := (((r x)⁻¹,n x),a,b)

private def angle (y : E) (k i : I) : ℝ := e k i - y k * y i

private def spinAt (p : Space) (i : I) : ℝ :=
  let u := p.1.1
  let y := p.1.2
  let d := fun k => angle y k i * u
  p.2.1 * (y 1 * d 2 - y 2 * d 1) + p.2.2 * (y 3 * d 4 - y 4 * d 3)

private def weight (p : Space) : ℝ :=
  let y := p.1.2
  1 + p.1.1^2 * (p.2.1^2 * (y 3^2 + y 4^2) + p.2.2^2 * (y 1^2 + y 2^2))

/-- The denominator stays positive even at inverse radius zero. -/
private def entry (i j : I) (p : Space) : ℝ :=
  let u := p.1.1
  let y := p.1.2
  let t := e 0 + y
  let d := angle y
  let k := fun l => t l - spinAt p l
  (-t i) * t j + y i * k j + k i * y j +
    (1 + p.2.1^2 * u^2) * (d 1 i * d 1 j + d 2 i * d 2 j) +
    (1 + p.2.2^2 * u^2) * (d 3 i * d 3 j + d 4 i * d 4 j) +
    (mass p.2.1 p.2.2 * u^2 / weight p) * (k i * k j)

private theorem smooth_entry (i j : I) : ContDiff ℝ ∞ (entry i j) := by
  have hw : ∀ p, weight p ≠ 0 := by
    intro p
    unfold weight
    dsimp
    positivity
  have hω : ContDiff ℝ ∞ weight := by unfold weight; fun_prop
  have ht (k : I) : ContDiff ℝ ∞ (fun p : Space => (e 0 + p.1.2) k - spinAt p k) := by
    simp only [spinAt,angle,Pi.add_apply]
    fun_prop
  unfold entry
  dsimp only [angle,mass]
  fun_prop (disch := assumption)

private theorem at_point {x : E} (hx : 0 < r x) (a b : ℝ) (i j : I) :
    entry i j (point a b x) = reference a b x i j := by
  have hspin (k : I) : spinAt (point a b x) k = spin a b x k := by
    simp only [point,spinAt,angle,spin,dn,div_eq_mul_inv]
  have hp (s : ℝ) (k l : I) :
      (1 + s^2 * (r x)⁻¹^2) * (angle (n x) k i * angle (n x) k j +
          angle (n x) l i * angle (n x) l j) =
      (r x^2 + s^2) * (dn x k i * dn x k j + dn x l i * dn x l j) := by
    unfold angle dn
    field_simp
  have hm : mass a b * (r x)⁻¹^2 / weight (point a b x) = mass a b / omega a b x := by
    have hw : weight (point a b x) = omega a b x * (r x)⁻¹^2 := by
      dsimp only [weight,point,omega]
      field_simp
      ring
    rw [hw,mul_div_mul_right _ _ (pow_ne_zero 2 (inv_ne_zero hx.ne'))]
  rw [decomposition]
  simp only [entry,hspin,Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,
    Pi.sub_apply,smul_eq_mul,neg_mul,one_mul]
  dsimp only [point,dv] at hm ⊢
  rw [hp,hp,hm]

/-- Image of a Cartesian coordinate vector in the compactified variables. -/
private def field (i : I) (p : Space) : Space :=
  ((-p.1.2 i * p.1.1^2, fun k => if k = 0 then 0 else angle p.1.2 k i * p.1.1),0)

private def diff (i : I) (f : Space → ℝ) (p : Space) : ℝ :=
  fderiv ℝ f p (field i p)

private theorem smooth_diff (i : I) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (diff i f) := by
  refine (hf.fderiv_right (by simp)).clm_apply (g := field i) ?_
  refine (ContDiff.prodMk (ContDiff.prodMk (by fun_prop) ?_) contDiff_const)
  refine contDiff_pi.mpr fun k => ?_
  by_cases h : k = 0 <;> simp only [h, ite_true, ite_false,angle] <;> fun_prop

private theorem derivative {x : E} (hx : 0 < r x) (a b : ℝ) (i : I)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {g : E → ℝ}
    (he : ∀ y, 0 < r y → f (point a b y) = g y) :
    diff i f (point a b x) = D i g x := by
  have hr := (smooth_r.contDiffAt (open_domain.mem_nhds hx)).differentiableAt (by simp)
  have hu := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x hr.hasFDerivAt
  have hn := ((contDiffOn_pi.mpr smooth_n).contDiffAt
    (open_domain.mem_nhds hx)).differentiableAt (by simp)
  have dp := (hu.prodMk hn.hasFDerivAt).prodMk (hasFDerivAt_const (𝕜 := ℝ) (a,b) x)
  have hr' : fderiv ℝ r x (e i) = n x i := D_r hx i
  have dn (k : I) : fderiv ℝ n x (e i) k = if k = 0 then 0 else
      angle (n x) k i * (r x)⁻¹ := by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L (e i))
      (hasFDerivAt_pi'.mp hn.hasFDerivAt k).fderiv
    change fderiv ℝ (fun w => n w k) x (e i) = fderiv ℝ n x (e i) k at h
    rw [← h]
    by_cases hk : k = 0
    · simp [hk]
    have hd := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : I => ℝ) k x).fun_mul hu
    have eq : (fun w => n w k) = fun w => w k * ((fun y : ℝ => y⁻¹) ∘ r) w := by
      simp [n,hk,div_eq_mul_inv]
    rw [eq,hd.fderiv, ite_eq_right hk]
    have hki : e i k = e k i := by simp [e,Pi.single_apply,eq_comm]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      ContinuousLinearMap.proj_apply, Function.comp_apply, hr',hki,angle]
    rw [show n x k = x k / r x from ite_eq_right hk]
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  have he' : f ∘ point a b =ᶠ[𝓝 x] g := by
    filter_upwards [open_domain.mem_nhds hx] with y hy
    exact he y hy
  have hp : fderiv ℝ (point a b) x (e i) = field i (point a b x) := by
    rw [show fderiv ℝ (point a b) x = _ from dp.fderiv]
    ext k
    all_goals simp [field,point,hr',dn,inv_pow,mul_comm]
  unfold D Coordinate.partialAlong diff
  have hd : DifferentiableAt ℝ (point a b) x := dp.differentiableAt
  rw [← he'.fderiv_eq, fderiv_comp x (hf.differentiable (by simp) _) hd,
    ContinuousLinearMap.comp_apply,hp]

/-- Uniformity includes infinity and does not use a decay rate. -/
private theorem small (a b : ℝ) {ε : ℝ} (he : 0 < ε)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), ∀ x, 1 ≤ r x →
      |f (point q.1 q.2 x) - f (point a b x)| < ε := by
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (Comparison.compact_slice 1)
  have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), ∀ y ∈ Icc (0:ℝ) 1 ×ˢ Comparison.slice 1,
      |f (y,q) - f (y,a,b)| < ε := by
    refine hk.eventually_forall_of_forall_eventually fun y _ => ?_
    have H : Continuous (fun z : (ℝ × ℝ) × (ℝ × E) => |f (z.2,z.1) - f (z.2,a,b)|) :=
      ((hf.continuous.comp (continuous_snd.prodMk continuous_fst)).sub
        (hf.continuous.comp (continuous_snd.prodMk continuous_const))).abs
    exact H.continuousAt.eventually_lt continuousAt_const (by simp [he])
  filter_upwards [h] with q hq x hx
  have hx' : 0 < r x := zero_lt_one.trans_le hx
  have hn : r (n x) = 1 := by
    have hh : r (n x) ^ 2 = 1 := (r_sq _).trans (unit hx')
    have hpos : 0 ≤ r (n x) := Real.sqrt_nonneg _
    nlinarith
  exact hq ((r x)⁻¹,n x)
    ⟨⟨by positivity,inv_le_one_of_one_le₀ hx⟩,n_time x,hn.ge,hn.le⟩

private theorem close_entries (a b : ℝ) {ε : ℝ} (he : 0 < ε) (i j k l : I) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), ∀ x, 1 ≤ r x →
      let g := fun y => reference q.1 q.2 y i j - reference a b y i j
      |g x| < ε ∧ |D k g x| < ε ∧ |D k (D l g) x| < ε := by
  let g (q : ℝ × ℝ) (x : E) := reference q.1 q.2 x i j - reference a b x i j
  let f (p : Space) := entry i j p - entry i j (p.1,a,b)
  have hf : ContDiff ℝ ∞ f :=
    (smooth_entry i j).sub ((smooth_entry i j).comp (contDiff_fst.prodMk contDiff_const))
  have h₀ (q : ℝ × ℝ) (x : E) (hx : 0 < r x) :
      f (point q.1 q.2 x) = g q x := by
    exact congrArg₂ (· - ·) (at_point hx _ _ _ _) (at_point hx _ _ _ _)
  have h₁ (q : ℝ × ℝ) (j : I) (x : E) (hx : 0 < r x) :
      diff j f (point q.1 q.2 x) = D j (g q) x := derivative hx _ _ _ hf (h₀ q)
  have h₂ (q : ℝ × ℝ) (x : E) (hx : 0 < r x) :
      diff k (diff l f) (point q.1 q.2 x) = D k (D l (g q)) x :=
    derivative hx _ _ _ (smooth_diff l hf) (h₁ q l)
  filter_upwards [small a b he hf,small a b he (smooth_diff k hf),
    small a b he (smooth_diff k (smooth_diff l hf))] with q h h' h'' x hx
  have hr := zero_lt_one.trans_le hx
  have hz : g (a,b) = fun _ => 0 := by ext; simp [g]
  have hd (s : I) : D s (fun _ => 0) = fun _ => 0 := by
    ext; simp [D,Coordinate.partialAlong]
  have t := And.intro (h x hx) (And.intro (h' x hx) (h'' x hx))
  rw [h₀ q x hr, h₀ (a,b) x hr, h₁ q k x hr, h₁ (a,b) k x hr,
    h₂ q x hr, h₂ (a,b) x hr,hz,hd,hd,hd] at t
  simpa only [sub_zero] using t

end Ref.Family

/-- All entries and their required derivatives are close for nearby spins. -/
theorem Ref.family_close (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b),
      Close (reference q.1 q.2) (reference a b) (2+(1+a^2)*(1+b^2)) ε := by
  have h := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => eventually_all.mpr fun l => Ref.Family.close_entries a b he i j k l
  filter_upwards [h] with q hq
  intro x hx i j
  exact ⟨(hq i j 0 0 x hx).1,fun _ k => (hq i j k 0 x hx).2.1,
    fun _ k l => (hq i j k l x hx).2.2⟩

end TruthMines.Results.MyersPerryRigidity
