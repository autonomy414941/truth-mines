module
public import TruthMines.Results.MyersPerryRigidity.HorizonWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Double exponential regular-shell weight for the same multiplier identity. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier

open TruthMines.Core.Geometry.Lorentzian


variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {R u v : Scalar}

theorem pair_add (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) (f : Scalar) :
    pair m f (fun y => u y + v y) x = pair m f u x + pair m f v x := by
  unfold pair pderiv5
  simp only [Coordinate.partialAlong_add basisVec5 (diff h hx hu) (diff h hx hv),
    mul_add, Finset.sum_add_distrib]

theorem pd_exp (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) (i : I) :
    pderiv5 i (fun z => Real.exp (u z)) x = Real.exp (u x) * pderiv5 i u x := by
  unfold pderiv5 Coordinate.partialAlong
  rw [(diff h hx hu).hasFDerivAt.exp.fderiv]
  rfl

theorem pd_scale (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) (c : ℝ) (i : I) :
    pderiv5 i (fun z => c*u z) x = c * pderiv5 i u x := by
  rw [pd_prod (diff h hx (contDiffOn_const (c := c))) (diff h hx hu)]
  simp [pderiv5, Coordinate.partialAlong_const]

namespace Regular

def bump (R : Scalar) (β : ℝ) : Scalar := fun z => Real.exp (-β * R z)
def weight (R : Scalar) (β l : ℝ) : Scalar := fun z => Real.exp (l * bump R β z)
def sigma (R : Scalar) (β l : ℝ) : Scalar := fun z => (l*β) * bump R β z

theorem cd_bump (hr : ContDiffOn ℝ ∞ R U) (β : ℝ) :
    ContDiffOn ℝ ∞ (bump R β) U := (contDiffOn_const.mul hr).exp

theorem cd_weight (hr : ContDiffOn ℝ ∞ R U) (β l : ℝ) :
    ContDiffOn ℝ ∞ (weight R β l) U := (contDiffOn_const.mul (cd_bump hr β)).exp

theorem cd_sigma (hr : ContDiffOn ℝ ∞ R U) (β l : ℝ) :
    ContDiffOn ℝ ∞ (sigma R β l) U := contDiffOn_const.mul (cd_bump hr β)

theorem pd_bump (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U) (β : ℝ) (i : I) :
    pderiv5 i (bump R β) x = bump R β x * (-β * pderiv5 i R x) := by
  unfold bump
  rw [pd_exp h hx (contDiffOn_const.mul hr), pd_scale h hx hr]

theorem weight_law (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U) (β l : ℝ) :
    weightLaw U (weight R β l) (sigma R β l) R := by
  intro x hx i
  unfold weight sigma
  rw [pd_exp h hx (contDiffOn_const.mul (cd_bump hr β)),
    pd_scale h hx (cd_bump hr β), pd_bump h hx hr]
  ring

theorem sigma_law (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U) (β l : ℝ) :
    weightLaw U (sigma R β l) (fun _ => β) R := by
  intro x hx i
  unfold sigma
  rw [pd_scale h hx (cd_bump hr β), pd_bump h hx hr]
  ring

def coeff (m : Sym2Field5) (R γ : Scalar) (β : ℝ) : Scalar :=
  fun x => γ x + β * pair m R R x - scalarBox m R x

def massTerm (m : Sym2Field5) (R γ : Scalar) (β l : ℝ) : Scalar :=
  fun x => sigma R β l x * (sigma R β l x * pair m R R x) + sigma R β l x * γ x

def mu (R γ : Scalar) (β l : ℝ) : Scalar := fun x => sigma R β l x * γ x

def psi (m : Sym2Field5) (R γ : Scalar) (β l : ℝ) : Scalar :=
  fun x => sigma R β l x * coeff m R γ β x

theorem splitting (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (γ : Scalar) (β l : ℝ) :
    mu R γ β l x = psi m R γ β l x + divY m R (sigma R β l) x ∧
    massTerm m R γ β l x = sigma R β l x ^ 2 * pair m R R x + mu R γ β l x := by
  unfold mu psi coeff divY massTerm
  rw [(sigma_law h hr β l).pair_right hx]
  constructor <;> ring

theorem principal_eq (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (γ v : Scalar) (β l : ℝ) :
    principal m R (sigma R β l) (mu R γ β l) v x =
      sigma R β l x * (-4*hessPair m R v v x + 2*γ x*pair m v v x +
        4*β*pair m R v x ^ 2) := by
  unfold principal mu
  rw [(sigma_law h hr β l).pair_right hx, pair_symm h hx v R]
  ring

def cubic (m : Sym2Field5) (R γ : Scalar) (β : ℝ) : Scalar :=
  fun x => 4*β*(pair m R R x)^2 - 2*γ x*pair m R R x - 2*pair m R (pair m R R) x

def quadratic (m : Sym2Field5) (R γ : Scalar) (β : ℝ) : Scalar :=
  fun x => 2*β*γ x*pair m R R x - 2*pair m R γ x - 2*γ x^2

def linearTerm (m : Sym2Field5) (R γ : Scalar) (β : ℝ) : Scalar :=
  let p := coeff m R γ β
  fun x => -scalarBox m p x + 2*β*pair m R p x -
    (β^2*pair m R R x - β * scalarBox m R x)*p x

variable {γ : Scalar}

theorem cd_coeff (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U) (hg : ContDiffOn ℝ ∞ γ U)
    (β : ℝ) : ContDiffOn ℝ ∞ (coeff m R γ β) U :=
  (hg.add (contDiffOn_const.mul (cd_pair h hr hr))).sub (cd_box h hr)

theorem cd_psi (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U) (hg : ContDiffOn ℝ ∞ γ U)
    (β l : ℝ) : ContDiffOn ℝ ∞ (psi m R γ β l) U :=
  (cd_sigma hr β l).mul (cd_coeff h hr hg β)

theorem cd_massTerm (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U) (hg : ContDiffOn ℝ ∞ γ U)
    (β l : ℝ) : ContDiffOn ℝ ∞ (massTerm m R γ β l) U :=
  ((cd_sigma hr β l).mul ((cd_sigma hr β l).mul (cd_pair h hr hr))).add
    ((cd_sigma hr β l).mul hg)

theorem potential_eq (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (hg : ContDiffOn ℝ ∞ γ U) (β l : ℝ) :
    potential m R (sigma R β l) (mu R γ β l) (psi m R γ β l) (massTerm m R γ β l) x =
      sigma R β l x ^ 3 * cubic m R γ β x + sigma R β l x ^ 2 * quadratic m R γ β x +
        sigma R β l x * linearTerm m R γ β x := by
  have hs := cd_sigma hr β l
  have hp := cd_coeff h hr hg β
  have hf := cd_pair h hr hr
  have he := sigma_law h hr β l
  have hz : pair m R (fun _ => β) x = 0 := by simp [pair, pderiv5, Coordinate.partialAlong_const]
  unfold potential psi massTerm mu
  rw [scalarBox_mul h hx hs hp, box_weight h hx hr contDiffOn_const hs he,
    pair_symm h hx (sigma R β l) (coeff m R γ β),
    he.pair_right hx m (coeff m R γ β), pair_symm h hx (coeff m R γ β) R,
    pair_add h hx (hs.mul (hs.mul hf)) (hs.mul hg),
    pair_mul h hx hs (hs.mul hf), pair_mul h hx hs hf, pair_mul h hx hs hg,
    he.pair_right hx m R]
  unfold cubic quadratic linearTerm divY
  rw [hz]
  ring

private theorem lower_cubic {x c B a b d : ℝ} (hx : 1 ≤ x)
    (ha : c ≤ a) (hb : |b|+|d| ≤ B) (ht : 2*B ≤ x*c) :
    c/2*x^3 ≤ x^3*a+x^2*b+x*d := by
  have hp : 0 ≤ x := by linarith
  have hd : -x^2*|d| ≤ x*d := by
    have he := mul_le_mul_of_nonneg_left (neg_le_abs d) hp
    nlinarith [mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith) (abs_nonneg d)]
  linarith only [hd, mul_le_mul_of_nonneg_left ha (pow_nonneg hp 3),
    mul_le_mul_of_nonneg_left hb (sq_nonneg x), mul_le_mul_of_nonneg_left ht (sq_nonneg x),
    mul_le_mul_of_nonneg_left (neg_le_abs b) (sq_nonneg x)]

/-- A fixed choice of β and γ with positive cubic coefficient suffices.
The lower orders are computed with this metric before λ is chosen. -/
theorem compact_potential (h : Patch m U) {K : Set Vec5} (hk : IsCompact K)
    (hne : K.Nonempty) (hi : K ⊆ U)
    (hr : ContDiffOn ℝ ∞ R U) (hg : ContDiffOn ℝ ∞ γ U)
    {β : ℝ} (hb : 0 < β) (hp : ∀ y ∈ K, 0 < cubic m R γ β y) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x ∈ K,
      c*(n:ℝ)^3 ≤ potential m R (sigma R β n) (mu R γ β n)
        (psi m R γ β n) (massTerm m R γ β n) x := by
  let s := sigma R β 1
  let A : Scalar := fun x => s x ^ 3 * cubic m R γ β x
  let B : Scalar := fun x => s x ^ 2 * quadratic m R γ β x
  let C : Scalar := fun x => s x * linearTerm m R γ β x
  have hs : ContDiffOn ℝ ∞ s U := cd_sigma hr β 1
  have hF := cd_pair h hr hr
  have hq := cd_coeff h hr hg β
  have hA : ContDiffOn ℝ ∞ A U :=
    (hs.pow 3).mul (((contDiffOn_const.mul (hF.pow 2)).sub
      ((contDiffOn_const.mul hg).mul hF)).sub (contDiffOn_const.mul (cd_pair h hr hF)))
  have hB : ContDiffOn ℝ ∞ B U :=
    (hs.pow 2).mul ((((contDiffOn_const.mul hg).mul hF).sub
      (contDiffOn_const.mul (cd_pair h hr hg))).sub (contDiffOn_const.mul (hg.pow 2)))
  have hC : ContDiffOn ℝ ∞ C U :=
    hs.mul ((((cd_box h hq).neg).add (contDiffOn_const.mul (cd_pair h hr hq))).sub
      (((contDiffOn_const.mul hF).sub (contDiffOn_const.mul (cd_box h hr))).mul hq))
  obtain ⟨x₀,h₀,hmin⟩ := hk.exists_isMinOn hne (hA.continuousOn.mono hi)
  have hpos : 0 < A x₀ := by
    have hw : 0 < s x₀ := by unfold s sigma bump; positivity
    exact mul_pos (pow_pos hw _) (hp _ h₀)
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn
    ((hB.continuousOn.abs.add hC.continuousOn.abs).mono hi)
  obtain ⟨n₀,hn⟩ := exists_nat_gt (max (1:ℝ) (2*L / A x₀))
  refine ⟨A x₀/2,half_pos hpos,n₀,fun n hne x hx => ?_⟩
  have h₁ : max (1:ℝ) (2*L / A x₀) ≤ n := hn.le.trans (by exact_mod_cast hne)
  have hbnd : |B x|+|C x| ≤ L := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (B x)) (abs_nonneg (C x)))]
      using hL x hx
  have hsub : sigma R β n x = (n:ℝ)*s x := by unfold s sigma; ring
  rw [potential_eq h (hi hx) hr hg, hsub]
  convert lower_cubic ((le_max_left _ _).trans h₁) (hmin hx) hbnd
    ((div_le_iff₀ hpos).mp ((le_max_right _ _).trans h₁)) using 1
  unfold A B C
  ring

end Regular

end Multiplier

end TruthMines.Results.MyersPerryRigidity
