module
public import TruthMines.Results.MyersPerryRigidity.ComparisonNormal
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common strictly negative margin on the moving constrained cones. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open TruthMines.Core.Geometry.Lorentzian Filter Topology Matrix
namespace Comparison

variable {g : MetricField} {U : Set E} {x X : E} {R a b : ℝ}

private abbrev Box := (E × E) × (Jet × ℝ)
private def region := {p : Box | 0 < r p.1.1}

private def perturbed (a b : ℝ) (p : Box) : Matrix I I ℝ :=
  reference a b p.1.1 + of p.2.1.1

private theorem open_region : IsOpen region :=
  Ref.open_domain.preimage continuous_fst.fst

private theorem smooth_x {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f {y | 0 < r y}) :
    ContDiffOn ℝ ∞ (fun p : Box => f p.1.1) region :=
  hf.comp contDiff_fst.fst.contDiffOn (fun _ hp => hp)

private theorem smooth_perturbed (a b : ℝ) (i j : I) :
    ContDiffOn ℝ ∞ (fun p : Box => perturbed a b p i j) region :=
  (smooth_x (Ref.smooth a b i j)).add (by simp only [of_apply]; fun_prop)

private theorem smooth_dn (i : I) :
    ContDiffOn ℝ ∞ (fun p : Box => Ref.dn p.1.1 i ⬝ᵥ p.1.2) region := by
  refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ (by fun_prop)
  exact (contDiffOn_const.sub
    ((smooth_x (Ref.smooth_n i)).mul (smooth_x (Ref.smooth_n j)))).div
      (smooth_x Ref.smooth_r) (fun _ hp => (show 0 < r _ from hp).ne')

private theorem smooth_divided (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun p : Box => Ref.divided a b p.1.1 p.1.2) region := by
  have hr := smooth_x Ref.smooth_r
  have hs := smooth_x (Ref.smooth_omega a b)
  have hp (p : Box) (h : p ∈ region) := Ref.omega_pos (show 0 < r p.1.1 from h) a b
  have hd (p : Box) (h : p ∈ region) : 0 < r p.1.1 := h
  have ht : ContDiffOn ℝ ∞ (fun p : Box => Ref.spin a b p.1.1 ⬝ᵥ p.1.2) region := by
    simp only [Ref.spin_apply]
    have hn := fun i => smooth_x (Ref.smooth_n i)
    have hh := smooth_dn
    fun_prop
  have ha : ContDiffOn ℝ ∞ (fun p : Box => Ref.angular p.1.1 p.1.2) region :=
    ((smooth_dn 1).pow 2).add ((smooth_dn 2).pow 2) |>.add
      (((smooth_dn 3).pow 2).add ((smooth_dn 4).pow 2))
  unfold Ref.divided
  refine ContDiffOn.mul (ContDiffOn.div ?_ (hr.mul hs) ?_) (ha.sub (ContDiffOn.div ?_ (hs.pow 2) ?_))
  · fun_prop
  · exact fun p h => (mul_pos (hd p h) (hp p h)).ne'
  · fun_prop
  · exact fun p h => (pow_pos (hp p h) _).ne'

private def admissible (a b : ℝ) (p : Box) : Prop :=
  ‖p.1.2‖ = 1 → Ref.n p.1.1 ⬝ᵥ p.1.2 = 0 →
  form (perturbed a b p) p.1.2 p.1.2 = 0 → form (perturbed a b p) p.1.2 (e 0) = 0 →
  Ref.divided a b p.1.1 p.1.2 < -p.2.2

private theorem margin_at (hab : a^2*b^2 < 1) (z : E × E) (hz : z ∈ shell R) :
    ∀ᶠ p : Box in 𝓝 (z,0), admissible a b p := by
  let p : Box := (z,0)
  have hr := hz.1.2.1
  have ho : region ∈ 𝓝 p := open_region.mem_nhds (show 0 < r z.1 from zero_lt_one.trans_le hr)
  have hn : ContDiffOn ℝ ∞ (fun q : Box => Ref.n q.1.1 ⬝ᵥ q.1.2) region :=
    ContDiffOn.sum fun i _ => (smooth_x (Ref.smooth_n i)).mul (by fun_prop)
  have hq : ContDiffOn ℝ ∞ (fun q : Box => form (perturbed a b q) q.1.2 q.1.2) region := by
    unfold form
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((smooth_perturbed a b i j).mul (by fun_prop)).mul (by fun_prop)
  have ht : ContDiffOn ℝ ∞ (fun q : Box => form (perturbed a b q) q.1.2 (e 0)) region := by
    unfold form
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((smooth_perturbed a b i j).mul (by fun_prop)).mul contDiffOn_const
  have hm : perturbed a b p = reference a b z.1 := by
    ext i j
    simp [perturbed,p]
  by_cases hu : ‖p.1.2‖ = 1
  · by_cases hv : Ref.n p.1.1 ⬝ᵥ p.1.2 = 0
    · by_cases hw : form (perturbed a b p) p.1.2 p.1.2 = 0
      · by_cases he : form (perturbed a b p) p.1.2 (e 0) = 0
        · rw [hm] at hw he
          have hx : p.1.2 ≠ 0 := by intro h; simp [h] at hu
          have hneg := Ref.divided_neg a b hab hr hx hv hw he
          have hg : Ref.divided a b p.1.1 p.1.2 < -p.2.2 := by simpa [p] using hneg
          have hc : ContinuousAt (fun q : Box => -q.2.2) p := by fun_prop
          filter_upwards [((smooth_divided a b).continuousOn.continuousAt ho).eventually_lt hc hg]
            with q h
          exact fun _ _ _ _ => h
        · filter_upwards [(ht.continuousOn.continuousAt ho).eventually_ne he] with q h
          exact fun _ _ _ h' => (h h').elim
      · filter_upwards [(hq.continuousOn.continuousAt ho).eventually_ne hw] with q h
        exact fun _ _ h' => (h h').elim
    · filter_upwards [(hn.continuousOn.continuousAt ho).eventually_ne hv] with q h
      exact fun _ h' => (h h').elim
  · have hc : ContinuousAt (fun q : Box => ‖q.1.2‖) p := by fun_prop
    filter_upwards [hc.eventually_ne hu] with q h
    exact fun h' => (h h').elim

private theorem common_margin (hab : a^2*b^2 < 1) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g U, StationaryVacuum g U → Close g (reference a b) R δ →
      ∀ x ∈ slice R, ∀ X : E, ‖X‖ = 1 → Ref.n x ⬝ᵥ X = 0 →
      form (g x) X X = 0 → form (g x) X (e 0) = 0 → Ref.divided a b x X < -δ := by
  obtain ⟨d,hd,hD⟩ := uniform (compact_shell R)
    (fun z u => admissible a b (z,u)) (margin_at hab)
  refine ⟨d/2,half_pos hd,fun g U h hc x hx X hX ht hq he => ?_⟩
  let u := jet g x - jet (reference a b) x
  have hu : ‖u‖ < d := (close_jet h (reference_stationaryVacuum a b) (half_pos hd)
    hc hx.2.1 hx.2.2).trans (half_lt_self hd)
  have hh : ‖(u,d/2)‖ < d := by
    rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_of_pos (half_pos hd)]
    exact ⟨hu,half_lt_self hd⟩
  have hm : perturbed a b ((x,X),u,d/2) = g x := by
    ext i j
    simp [u,perturbed,jet]
  have hsign := hD _ (mem_shell hx hX.le) _ hh hX ht
  rw [hm] at hsign
  exact hsign hq he

/-- On the entire shell, the moving cone retains a negative Hessian
margin proportional to r−1. This step only invokes total geodesy for
the radial endpoint of the comparison segment. -/
theorem compact_sign (hab : a^2*b^2 < 1) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∀ g U, StationaryVacuum g U →
      Close g (reference a b) R ε → horizonFlat g → ∀ x ∈ slice R, 1 < r x →
      ∀ X : E, ‖X‖ = 1 → Ref.n x ⬝ᵥ X = 0 → form (g x) X X = 0 →
      form (g x) X (e 0) = 0 → H g x X < -c*(r x-1) := by
  obtain ⟨δ,hδ,hD⟩ := common_margin hab R
  obtain ⟨d,hd,hL⟩ := factored_error (reference_stationaryVacuum a b) cd_hess R (half_pos hδ)
  refine ⟨min δ d,lt_min hδ hd,δ/2,half_pos hδ,fun g U h hc hf x hx hr X hX ht hq he => ?_⟩
  have hp := zero_lt_one.trans hr
  have hy : r (ray x 1) = 1 := ray_r hp zero_lt_one
  have hv : Ref.n (ray x 1) ⬝ᵥ X = 0 := by rw [ray_n hp zero_lt_one]; exact ht
  have hsign := hD g U h (restrict (min_le_left _ _) hc) x hx X hX ht hq he
  have holder := hL g U h (restrict (min_le_right _ _) hc) x hx hr X hX.le
    ((hf _ X hy hv).trans (ref_boundary a b _ X hy hv).symm)
  change |H g x X - (∑ i, ∑ j, X i * X j * Ref.radialSecond a b x i j)| < _ at holder
  rw [Ref.factor_hessian a b hp ht] at holder
  linarith only [(abs_lt.mp holder).2,mul_lt_mul_of_pos_left hsign (sub_pos.mpr hr)]

end Comparison

end TruthMines.Results.MyersPerryRigidity
