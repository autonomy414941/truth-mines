module
public import TruthMines.Results.MyersPerryRigidity.ScalarCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A single exact multiplier identity for regular and singular shells.
The terms below use the density and the scalar operator of the actual metric. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier

open TruthMines.Core.Geometry.Lorentzian

/-- Y = σ grad R. -/
def divY (m : Sym2Field5) (R σ : Scalar) : Scalar :=
  fun x => pair m R σ x + σ x * scalarBox m R x

def symPart (m : Sym2Field5) (M v : Scalar) : Scalar :=
  fun x => -scalarBox m v x - M x * v x

def skewPart (m : Sym2Field5) (R σ ψ v : Scalar) : Scalar :=
  fun x => -2 * σ x * pair m R v x + ψ x * v x

/-- The coefficient derivative is left in the form X(σ). For σ=σ(R)
it equals σ′ X(R), with X = grad v. -/
def principal (m : Sym2Field5) (R σ μ v : Scalar) : Scalar :=
  fun x => -4*σ x*hessPair m R v v x + 2*μ x*pair m v v x -
    4*pair m v σ x * pair m R v x

def potential (m : Sym2Field5) (R σ μ ψ M : Scalar) : Scalar :=
  fun x => -scalarBox m ψ x - 2*σ x*pair m R M x - 2*μ x*M x

def momentum (m : Sym2Field5) (R σ ψ v : Scalar) : Scalar :=
  fun x => 4*(σ x * pair m R v x) - 2*(ψ x * v x)

def normalCoeff (m : Sym2Field5) (σ M v : Scalar) : Scalar :=
  fun x => 2*(σ x * (M x * (v x * v x) - pair m v v x))

def current (m : Sym2Field5) (R σ ψ M v : Scalar) : Current :=
  fun x i => (weighted m (momentum m R σ ψ v) v x i +
    weighted m (normalCoeff m σ M v) R x i) +
    weighted m (fun y => v y * v y) ψ x i

variable {m : Sym2Field5} {U : Set Vec5} {R σ M ψ v w u : Scalar} {x : Vec5}

theorem cd_momentum (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hs : ContDiffOn ℝ ∞ σ U) (hp : ContDiffOn ℝ ∞ ψ U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (momentum m R σ ψ v) U :=
  (contDiffOn_const.mul (hs.mul (cd_pair h hr hv))).sub (contDiffOn_const.mul (hp.mul hv))

theorem cd_normalCoeff (h : Patch m U) (hs : ContDiffOn ℝ ∞ σ U)
    (hm : ContDiffOn ℝ ∞ M U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (normalCoeff m σ M v) U :=
  contDiffOn_const.mul (hs.mul ((hm.mul (hv.mul hv)).sub (cd_pair h hv hv)))

theorem cd_current (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hs : ContDiffOn ℝ ∞ σ U) (hp : ContDiffOn ℝ ∞ ψ U) (hm : ContDiffOn ℝ ∞ M U)
    (hv : ContDiffOn ℝ ∞ v U) (i : I) :
    ContDiffOn ℝ ∞ (fun y => current m R σ ψ M v y i) U :=
  ((cd_weighted h (cd_momentum h hr hs hp hv) hv i).add
    (cd_weighted h (cd_normalCoeff h hs hm hv) hr i)).add (cd_weighted h (hv.mul hv) hp i)

theorem div_current (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (hs : ContDiffOn ℝ ∞ σ U) (hp : ContDiffOn ℝ ∞ ψ U) (hm : ContDiffOn ℝ ∞ M U)
    (hv : ContDiffOn ℝ ∞ v U) :
    div (current m R σ ψ M v) x =
    nativeMetricDensity5 m x *
      (pair m v (momentum m R σ ψ v) x + momentum m R σ ψ v x * scalarBox m v x +
       (pair m R (normalCoeff m σ M v) x + normalCoeff m σ M v x * scalarBox m R x) +
       (pair m ψ (fun y => v y * v y) x + v x * v x * scalarBox m ψ x)) := by
  have hf := cd_momentum h hr hs hp hv
  have hg := cd_normalCoeff h hs hm hv
  have hd₁ (i : I) := diff h hx (cd_weighted h hf hv i)
  have hd₂ (i : I) := diff h hx (cd_weighted h hg hr i)
  have hd₃ (i : I) := diff h hx (cd_weighted h (hv.mul hv) hp i)
  unfold current
  rw [div_sum (J := fun z i => weighted m (momentum m R σ ψ v) v z i +
      weighted m (normalCoeff m σ M v) R z i)
    (fun i => (hd₁ i).add (hd₂ i)) hd₃, div_sum hd₁ hd₂,
    weighted_div h hx hf hv, weighted_div h hx hg hr, weighted_div h hx (hv.mul hv) hp]
  ring

/-- Local cross term including the exact density-weighted divergence.
The multiplier μ need not be constant. -/
theorem cross (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (hs : ContDiffOn ℝ ∞ σ U) (hp : ContDiffOn ℝ ∞ ψ U) (hm : ContDiffOn ℝ ∞ M U)
    (hv : ContDiffOn ℝ ∞ v U) (μ : Scalar) (hμ : μ x = ψ x + divY m R σ x) :
    div (current m R σ ψ M v) x =
      nativeMetricDensity5 m x * (2 * symPart m M v x * skewPart m R σ ψ v x -
        principal m R σ μ v x - potential m R σ μ ψ M x * v x ^ 2) := by
  rw [div_current h hx hr hs hp hm hv]
  unfold momentum normalCoeff
  rw [pair_sub h hx (contDiffOn_const.mul (hs.mul (cd_pair h hr hv)))
      (contDiffOn_const.mul (hp.mul hv)),
    pair_scale h hx (hs.mul (cd_pair h hr hv)), pair_scale h hx (hp.mul hv),
    pair_mul h hx hs (cd_pair h hr hv), pair_mul h hx hp hv,
    pair_scale h hx (hs.mul ((hm.mul (hv.mul hv)).sub (cd_pair h hv hv))),
    pair_mul h hx hs ((hm.mul (hv.mul hv)).sub (cd_pair h hv hv)),
    pair_sub h hx (hm.mul (hv.mul hv)) (cd_pair h hv hv), pair_mul h hx hm (hv.mul hv),
    pair_mul h hx hv hv, pair_mul h hx hv hv, pair_pair h hx hr hv, pair_pair h hx hv hv,
    hessPair_symm h hx hv v R, pair_symm h hx ψ v]
  unfold symPart skewPart principal potential
  rw [hμ]
  unfold divY
  ring

/-- Differential law for the weight, used on the open positive side. -/
def weightLaw (U : Set Vec5) (w σ R : Scalar) : Prop :=
  ∀ x ∈ U, ∀ i, pderiv5 i w x = -(σ x * w x) * pderiv5 i R x

theorem weightLaw.pair_right (hw : weightLaw U w σ R) (hx : x ∈ U)
    (m : Sym2Field5) (f : Scalar) :
    pair m f w x = -(σ x*w x) * pair m f R x := by
  unfold pair
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hw x hx]; ring

theorem box_weight (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (hs : ContDiffOn ℝ ∞ σ U) (hw : ContDiffOn ℝ ∞ w U) (he : weightLaw U w σ R) :
    scalarBox m w x = ((σ x)^2 * pair m R R x - divY m R σ x) * w x := by
  have eq : EqOn (nativeScalarFlux5 m w) (weighted m (fun z => -1*(σ z*w z)) R) U := by
    intro z hz
    ext i
    simp only [weighted, nativeScalarFlux5, he z hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  apply mul_left_cancel₀ (nativeMetricDensity_pos5 (h.hd x hx)).ne'
  rw [← wave_div h hx hw, div_congr h.ho hx eq,
    weighted_div h hx (contDiffOn_const.mul (hs.mul hw)) hr,
    pair_scale h hx (hs.mul hw), pair_mul h hx hs hw, he.pair_right hx]
  unfold divY
  ring

theorem conjugate (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (hs : ContDiffOn ℝ ∞ σ U) (hw : ContDiffOn ℝ ∞ w U) (hu : ContDiffOn ℝ ∞ u U)
    (he : weightLaw U w σ R) (ψ M : Scalar)
    (hM : M x = (σ x)^2 * pair m R R x + (ψ x + divY m R σ x)) :
    symPart m M (fun y => w y * u y) x + skewPart m R σ ψ (fun y => w y * u y) x =
      -(w x * scalarBox m u x) := by
  unfold symPart skewPart
  rw [scalarBox_mul h hx hw hu, box_weight h hx hr hs hw he, pair_mul h hx hw hu,
    pair_symm h hx w u, he.pair_right hx m u, he.pair_right hx m R, pair_symm h hx u R, hM]
  ring

/-- The defect of the two squares and the coercive terms. Its density
is a divergence, so it integrates to zero on a full stationary shell. -/
def defect (m : Sym2Field5) (R σ μ ψ M w u : Scalar) (x : Vec5) :=
  let v := fun y => w y * u y
  (w x * scalarBox m u x)^2 - ((symPart m M v x)^2 + (skewPart m R σ ψ v x)^2 +
    principal m R σ μ v x + potential m R σ μ ψ M x * (v x)^2)

theorem wave_identity (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (hs : ContDiffOn ℝ ∞ σ U) (hp : ContDiffOn ℝ ∞ ψ U) (hm : ContDiffOn ℝ ∞ M U)
    (hw : ContDiffOn ℝ ∞ w U) (hu : ContDiffOn ℝ ∞ u U) (he : weightLaw U w σ R)
    (μ : Scalar) (hμ : μ x = ψ x + divY m R σ x)
    (hM : M x = (σ x)^2 * pair m R R x + μ x) :
    nativeMetricDensity5 m x * defect m R σ μ ψ M w u x =
      div (current m R σ ψ M (fun y => w y*u y)) x := by
  have hc := conjugate h hx hr hs hw hu he ψ M (hμ ▸ hM)
  rw [cross h hx hr hs hp hm (hw.mul hu) μ hμ]
  unfold defect
  dsimp only
  rw [show w x * scalarBox m u x = -(symPart m M (fun y => w y*u y) x +
    skewPart m R σ ψ (fun y => w y*u y) x) by rw [hc, neg_neg]]
  ring

end Multiplier

end TruthMines.Results.MyersPerryRigidity
