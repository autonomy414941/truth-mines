module
public import TruthMines.Results.MyersPerryRigidity.WaveMultiplier
public import TruthMines.Results.MyersPerryRigidity.Convexity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Integer powers and the exact inverse-square potential at the horizon.
Here s is the affine parameter, distinct from the comparison radius. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier
open TruthMines.Core.Geometry.Lorentzian Filter Topology

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {s u f p : Scalar}

theorem pd_congr (ho : IsOpen U) (hx : x ∈ U) (he : EqOn u f U) (i : I) :
    pderiv5 i u x = pderiv5 i f x := by
  apply Coordinate.partialAlong_congr_nhds
  filter_upwards [ho.mem_nhds hx] with y hy
  exact he hy

theorem pair_congr (ho : IsOpen U) (hx : x ∈ U) (he : EqOn u f U) (m : Sym2Field5) (s : Scalar) :
    pair m s u x = pair m s f x := by
  simp only [pair, pd_congr ho hx he]

theorem box_congr (ho : IsOpen U) (hx : x ∈ U) (he : EqOn u f U) (m : Sym2Field5) :
    scalarBox m u x = scalarBox m f x := by
  have hd (i : I) : EqOn (pderiv5 i u) (pderiv5 i f) U := fun _ hy => pd_congr ho hy he i
  simp only [scalarBox, pd_congr ho hx (hd _), pd_congr ho hx he]

theorem box_scale (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) (c : ℝ) :
    scalarBox m (fun y => c * u y) x = c * scalarBox m u x := by
  rw [scalarBox_mul h hx (contDiffOn_const (c := c)) hu]
  have hk (i : I) (t : ℝ) : pderiv5 i (fun _ => t) = fun _ => 0 :=
    funext fun _ => Coordinate.partialAlong_const basisVec5 i t _
  simp [scalarBox, pair, grad, hk]

theorem cd_box (h : Patch m U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (scalarBox m u) U := by
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (Coordinate.smooth_inv h.hg h.hd j i).mul ((cd_deriv h (cd_deriv h hu i) j).sub ?_)
  exact ContDiffOn.sum fun k _ =>
    (Coordinate.smooth_christoffel basisVec5 h.ho h.hg h.hd k j i).mul (cd_deriv h hu k)

def logPower (s : Scalar) (n : ℕ) : Scalar := fun y => 1 / (s y)^n

theorem cd_logPower (hs : ContDiffOn ℝ ∞ s U) (hpos : ∀ y ∈ U, 0 < s y) (n : ℕ) :
    ContDiffOn ℝ ∞ (logPower s n) U :=
  contDiffOn_const.div (hs.pow n) (fun _ hy => pow_ne_zero _ (hpos _ hy).ne')

/-- No nonintegral powers or differentiability at s=0 enter this identity. -/
theorem logPower_law (h : Patch m U) (hs : ContDiffOn ℝ ∞ s U)
    (hpos : ∀ y ∈ U, 0 < s y) (n : ℕ) :
    weightLaw U (logPower s n) (fun y => (n : ℝ)/s y) s := by
  induction n with
  | zero =>
    intro x _ i
    rw [show logPower s 0 = fun _ => 1 by ext; simp [logPower]]
    simp [pderiv5, Coordinate.partialAlong_const]
  | succ n ih =>
    intro x hx i
    have he : EqOn (fun y => s y * logPower s (n+1) y) (logPower s n) U := by
      intro y hy
      have hh := hpos y hy
      dsimp only [logPower]
      rw [pow_succ]
      field_simp
    have hd := pd_congr h.ho hx he i
    rw [pd_prod (diff h hx hs) (diff h hx (cd_logPower hs hpos (n+1))), ih x hx] at hd
    apply mul_left_cancel₀ (hpos x hx).ne'
    have hh' : s x * logPower s (n+1) x = logPower s n x := he hx
    rw [eq_sub_of_add_eq' hd, ← hh', Nat.cast_succ]
    have hh := hpos x hx
    field_simp
    ring

/-- Quotient rule in the form used for σ, ψ and M. -/
theorem first_quotient (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hp : ContDiffOn ℝ ∞ p U) (hu : ContDiffOn ℝ ∞ u U)
    (c : ℝ) (he : EqOn (fun y => s y*u y) (fun y => c*p y) U) (f : Scalar) :
    s x * pair m f u x = c * pair m f p x - pair m f s x * u x := by
  have hh := pair_congr h.ho hx he m f
  rw [pair_mul h hx hs hu, pair_scale h hx hp] at hh
  linarith

theorem second_quotient (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hp : ContDiffOn ℝ ∞ p U) (hu : ContDiffOn ℝ ∞ u U)
    (c : ℝ) (he : EqOn (fun y => s y*u y) (fun y => c*p y) U)
    (f : Scalar) (hF : pair m s s x = s x * f x) :
    s x ^ 2 * scalarBox m u x =
      c*(s x*scalarBox m p x - 2*pair m s p x + (2*f x - scalarBox m s x)*p x) := by
  have hh := box_congr h.ho hx he m
  rw [scalarBox_mul h hx hs hu, box_scale h hx hp] at hh
  have hl := first_quotient h hx hs hp hu c he s
  rw [hF] at hl
  have hp' : s x * u x = c * p x := he hx
  linear_combination s x * hh - 2 * hl + (2*f x - scalarBox m s x) * hp'

namespace Horizon

def sigma (s : Scalar) (l : ℝ) : Scalar := fun y => l/s y
def mu (s f : Scalar) (l : ℝ) : Scalar := fun y => l/s y * (f y/2)
def coeff (m : Sym2Field5) (s f : Scalar) : Scalar :=
  fun y => (3/2 : ℝ)*f y - scalarBox m s y
def psi (m : Sym2Field5) (s f : Scalar) (l : ℝ) : Scalar :=
  fun y => l*coeff m s f y/s y
def massTerm (s f : Scalar) (l : ℝ) : Scalar :=
  fun y => l*(l+1/2)*f y/s y

def remainder (m : Sym2Field5) (s f : Scalar) : Scalar := fun x =>
  s x*scalarBox m (coeff m s f) x - 2*pair m s (coeff m s f) x +
    (2*f x - scalarBox m s x)*coeff m s f x

theorem cd_coeff (h : Patch m U) (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (coeff m s f) U := (contDiffOn_const.mul hf).sub (cd_box h hs)

theorem cd_remainder (h : Patch m U) (hs : ContDiffOn ℝ ∞ s U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (remainder m s f) U := by
  have hp := cd_coeff h hs hf
  exact ((hs.mul (cd_box h hp)).sub (contDiffOn_const.mul (cd_pair h hs hp))).add
    (((contDiffOn_const.mul hf).sub (cd_box h hs)).mul hp)

theorem cd_sigma (hs : ContDiffOn ℝ ∞ s U) (hpos : ∀ y ∈ U, 0 < s y) (l : ℝ) :
    ContDiffOn ℝ ∞ (sigma s l) U :=
  contDiffOn_const.div hs fun _ hy => (hpos _ hy).ne'

theorem cd_psi (h : Patch m U) (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (hpos : ∀ y ∈ U, 0 < s y) (l : ℝ) : ContDiffOn ℝ ∞ (psi m s f l) U :=
  (contDiffOn_const.mul (cd_coeff h hs hf)).div hs fun _ hy => (hpos _ hy).ne'

theorem cd_massTerm (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (hpos : ∀ y ∈ U, 0 < s y) (l : ℝ) : ContDiffOn ℝ ∞ (massTerm s f l) U :=
  (contDiffOn_const.mul hf).div hs fun _ hy => (hpos _ hy).ne'

theorem pair_sigma (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hpos : ∀ y ∈ U, 0 < s y) (l : ℝ) (v : Scalar) :
    s x * pair m v (sigma s l) x = -pair m v s x * sigma s l x := by
  have he : EqOn (fun y => s y * sigma s l y) (fun _ => l) U := by
    intro y hy
    exact mul_div_cancel₀ _ (hpos y hy).ne'
  have hq := pair_congr h.ho hx he m v
  rw [pair_mul h hx hs (cd_sigma hs hpos l)] at hq
  have hz : pair m v (fun _ => l) x = 0 := by simp [pair, pderiv5, Coordinate.partialAlong_const]
  rw [hz] at hq
  linarith

theorem splitting (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hpos : ∀ y ∈ U, 0 < s y) (hF : pair m s s x = s x * f x) (l : ℝ) :
    mu s f l x = psi m s f l x + divY m s (sigma s l) x ∧
    massTerm s f l x = sigma s l x ^ 2 * pair m s s x + mu s f l x := by
  have hp := hpos x hx
  have hd := pair_sigma h hx hs hpos l s
  rw [hF, neg_mul] at hd
  unfold mu psi divY massTerm
  rw [hF, show pair m s (sigma s l) x = -f x * sigma s l x from
    mul_left_cancel₀ hp.ne' (by linarith only [hd])]
  unfold coeff sigma
  constructor <;> field_simp
  ring

theorem principal_eq (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hpos : ∀ y ∈ U, 0 < s y) (l : ℝ) (v : Scalar) (f : Scalar) :
    principal m s (sigma s l) (mu s f l) v x =
      l/s x * (-4*hessPair m s v v x + f x*pair m v v x + 4/s x*pair m s v x ^ 2) := by
  have hp := hpos x hx
  have hd := pair_sigma h hx hs hpos l v
  rw [pair_symm h hx v s] at hd
  unfold principal mu
  have he : pair m v (sigma s l) x = -pair m s v x * sigma s l x / s x :=
    (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hd)
  rw [he]
  unfold sigma
  ring

/-- The product and quotient rules leave just one smooth remainder.
The parameter l is real here. The application uses l = n. -/
theorem potential_eq (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hf : ContDiffOn ℝ ∞ f U) (hpos : ∀ y ∈ U, 0 < s y)
    (hF : pair m s s x = s x * f x) (l : ℝ) :
    s x^2 * potential m s (sigma s l) (mu s f l) (psi m s f l) (massTerm s f l) x =
      l^2*(l+1/2)*(f x^2 - 2*pair m s f x) - l*remainder m s f x := by
  have hp := hpos x hx
  have hbox : s x^2 * scalarBox m (psi m s f l) x = l * remainder m s f x :=
    second_quotient h hx hs (cd_coeff h hs hf) (cd_psi h hs hf hpos l) l
      (fun y hy => mul_div_cancel₀ _ (hpos y hy).ne') f hF
  have hM := first_quotient h hx hs hf (cd_massTerm hs hf hpos l) (l*(l+1/2))
    (fun y hy => mul_div_cancel₀ _ (hpos y hy).ne') s
  rw [hF] at hM
  have hd : s x * pair m s (massTerm s f l) x =
      l*(l+1/2)*(pair m s f x - f x ^ 2) := by
    rw [hM, massTerm]
    field_simp
  unfold potential
  rw [← scaled_potential l (f x) (pair m s f x) (remainder m s f x)]
  have hc : s x * massTerm s f l x = l*(l+1/2)*f x := mul_div_cancel₀ _ hp.ne'
  unfold sigma mu
  have he : s x * (l/s x) = l := mul_div_cancel₀ _ hp.ne'
  linear_combination -hbox - 2*l*hd - l*f x*hc -
    s x*(2*pair m s (massTerm s f l) x + f x*massTerm s f l x)*he

theorem potential_bound (h : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (hf : ContDiffOn ℝ ∞ f U) (hpos : ∀ y ∈ U, 0 < s y)
    (hF : pair m s s x = s x * f x) {l : ℝ} (hl : 0 ≤ l) (h1 : 1 ≤ f x)
    (hd : 4*pair m s f x ≤ f x^2) (hb : 4*|remainder m s f x| ≤ l^2) :
    l^3/4 ≤ s x^2 * potential m s (sigma s l) (mu s f l) (psi m s f l) (massTerm s f l) x := by
  rw [potential_eq h hx hs hf hpos hF]
  exact singular_potential hl h1 hd hb

/-- A single width works on the whole compact section. -/
theorem compact_width (h : Patch m U) {K : Set Vec5} (hk : IsCompact K) (hi : K ⊆ U)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ K, s x = 0 → f x = 2 ∧ pair m s f x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, 0 < s x → s x < δ →
      1 ≤ f x ∧ 4*pair m s f x ≤ f x^2 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hsc : Continuous (fun y : K => s y) :=
    continuousOn_iff_continuous_domRestrict.mp (hs.continuousOn.mono hi)
  have hfc : Continuous (fun y : K => f y) :=
    continuousOn_iff_continuous_domRestrict.mp (hf.continuousOn.mono hi)
  have hpc : Continuous (fun y : K => pair m s f y) :=
    continuousOn_iff_continuous_domRestrict.mp ((cd_pair h hs hf).continuousOn.mono hi)
  let B := {y : K | f y ≤ 1} ∪ {y : K | f y ^ 2 ≤ 4 * pair m s f y}
  have hb : IsClosed B := (isClosed_le hfc continuous_const).union
    (isClosed_le (hfc.pow 2) (continuous_const.mul hpc))
  have hn : (0 : ℝ) ∉ (fun y : K => s y) '' B := by
    rintro ⟨y,hy,he⟩
    obtain ⟨h₁,h₂⟩ := hz y y.property he
    rcases hy with hy|hy
    · exact absurd (show f y ≤ 1 from hy) (by linarith)
    · exact absurd (show f y^2 ≤ 4 * pair m s f y from hy) (by rw [h₁,h₂]; norm_num)
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp
    ((hb.isCompact.image hsc).isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨d,hd,fun x hx hp hlt => ?_⟩
  have he : (⟨x,hx⟩ : K) ∉ B := fun hw => hsub (show s x ∈ Metric.ball (0:ℝ) d by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hp] using hlt) ⟨⟨x,hx⟩,hw,rfl⟩
  exact ⟨le_of_not_ge (fun hh => he (.inl hh)), le_of_not_ge (fun hh => he (.inr hh))⟩

/-- Uniform positive-side coefficient for every sufficiently large integer.
The bounds are obtained on a compact subset of the smooth signed tube. -/
theorem compact_potential (h : Patch m U) {K : Set Vec5} (hk : IsCompact K) (hi : K ⊆ U)
    (hs : ContDiffOn ℝ ∞ s U) (hf : ContDiffOn ℝ ∞ f U)
    (hF : ∀ x ∈ K, pair m s s x = s x*f x)
    (hz : ∀ x ∈ K, s x = 0 → f x = 2 ∧ pair m s f x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ K, 0 < s x → s x < δ →
      (n:ℝ)^3/4 ≤ s x^2 * potential m s (sigma s n) (mu s f n)
        (psi m s f n) (massTerm s f n) x := by
  obtain ⟨δ,hδ,hh⟩ := compact_width h hk hi hs hf hz
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn ((cd_remainder h hs hf).continuousOn.mono hi)
  obtain ⟨n₀,hn⟩ := exists_nat_gt (4*C+1)
  refine ⟨δ,hδ,n₀,fun n hge x hx hpos hlt => ?_⟩
  obtain ⟨h1,hd⟩ := hh x hx hpos hlt
  let V := U ∩ {x | 0 < s x}
  have hi' : V ⊆ U := inter_subset_left
  have hV : Patch m V := by
    refine ⟨?_, fun i j => (h.hg i j).mono hi', fun _ hz => h.hs _ hz.1, fun _ hz => h.hd _ hz.1⟩
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hu := h.ho.mem_nhds hz.1
    exact inter_mem hu ((hs.continuousOn.continuousAt hu).preimage_mem_nhds (Ioi_mem_nhds hz.2))
  refine potential_bound hV ⟨hi hx,hpos⟩ (hs.mono hi') (hf.mono hi') (fun _ hy => hy.2)
    (hF x hx) (by positivity) h1 hd ?_
  have hb : 4*C+1 ≤ (n:ℝ) := hn.le.trans (by exact_mod_cast hge)
  have he := hC x hx
  rw [Real.norm_eq_abs] at he
  nlinarith [sq_nonneg ((n : ℝ) - 1/2)]

end Horizon

end Multiplier

end TruthMines.Results.MyersPerryRigidity
