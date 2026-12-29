module
public import TruthMines.Results.MyersPerryRigidity.ReferenceLimit
public import TruthMines.Results.MyersPerryRigidity.ReferenceWitness
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dependence of the radial norm and Hessian on the metric jet.
Use the ordinary product norms on the component arrays. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open TruthMines.Core.Geometry.Lorentzian Filter Topology Matrix
namespace Comparison

abbrev Values := I → I → ℝ
abbrev Jet := Values × (I → Values)
abbrev Data := (E × E) × Jet

def jet (g : MetricField) (x : E) : Jet :=
  (fun i j => g x i j, fun k i j => D k (fun y => g y i j) x)

def state (g : MetricField) (x X : E) : Data := ((x,X),jet g x)
def mat (p : Data) : Matrix I I ℝ := of p.2.1
def good := {p : Data | 0 < r p.1.1 ∧ (mat p).det ≠ 0}

def gamma (p : Data) (a i j : I) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, (mat p)⁻¹ a k * (p.2.2 i j k + p.2.2 j i k - p.2.2 k i j)

def hess (p : Data) : ℝ :=
  ∑ i, ∑ j, p.1.2 i * p.1.2 j *
    (D i (D j r) p.1.1 - ∑ k, gamma p k i j * D k r p.1.1)

def normSq (p : Data) : ℝ := form (mat p)⁻¹ (Ref.n p.1.1) (Ref.n p.1.1)
def time (p : Data) : ℝ := form (mat p)⁻¹ (e 0) (Ref.n p.1.1)

def F (g : MetricField) (x : E) := normSq (state g x 0)
def H (g : MetricField) (x X : E) := hess (state g x X)

/-- Total geodesy in the only form used in the comparison. -/
def horizonFlat (g : MetricField) : Prop :=
  ∀ x X : E, r x = 1 → Ref.n x ⬝ᵥ X = 0 → H g x X = 0

variable {g : MetricField} {U : Set E} {x : E}

theorem open_good : IsOpen good := by
  have hd : Continuous (fun p : Data => (mat p).det) := by
    unfold mat
    fun_prop
  exact (isOpen_lt continuous_const (Ref.continuous_r.comp (continuous_fst.comp continuous_fst))).inter
    (isOpen_ne_fun hd continuous_const)

theorem smooth_D {f : E → ℝ} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : I) :
    ContDiffOn ℝ ∞ (D i f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

theorem cd_jet (h : StationaryVacuum g U) : ContDiffOn ℝ ∞ (jet g) U := by
  refine ContDiffOn.prodMk ?_ ?_
  · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (h.smooth i)
  · exact contDiffOn_pi.mpr fun k => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr
      fun j => smooth_D h.domain (h.smooth i j) k

theorem valid (h : StationaryVacuum g U) (hx : 1 ≤ r x) (X : E) : state g x X ∈ good :=
  ⟨zero_lt_one.trans_le hx,(h.determinant _ (h.covers x hx)).ne⟩

theorem cd_inv (i j : I) : ContDiffOn ℝ ∞ (fun p => (mat p)⁻¹ i j) good := by
  refine Coordinate.smooth_inv (fun a b => ?_) (fun _ hp => hp.2) _ _
  simp only [mat, of_apply]
  fun_prop

theorem cd_gamma (a i j : I) : ContDiffOn ℝ ∞ (fun p => gamma p a i j) good := by
  unfold gamma
  refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => (cd_inv a k).mul ?_)
  fun_prop

theorem cd_x {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f {y | 0 < r y}) :
    ContDiffOn ℝ ∞ (fun p : Data => f p.1.1) good :=
  hf.comp (contDiff_fst.fst.contDiffOn) (fun _ hp => hp.1)

theorem cd_hess : ContDiffOn ℝ ∞ hess good := by
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.mul (by fun_prop) ?_
  exact (cd_x (smooth_D Ref.open_domain (smooth_D Ref.open_domain Ref.smooth_r j) i)).sub
    (ContDiffOn.sum fun k _ => (cd_gamma k i j).mul
      (cd_x (smooth_D Ref.open_domain Ref.smooth_r k)))

theorem cd_normSq : ContDiffOn ℝ ∞ normSq good := by
  unfold normSq form
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((cd_inv i j).mul (cd_x (Ref.smooth_n i))).mul (cd_x (Ref.smooth_n j))

theorem cd_time : ContDiffOn ℝ ∞ time good := by
  unfold time form
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((cd_inv i j).mul contDiffOn_const).mul (cd_x (Ref.smooth_n j))

abbrev Full := Jet × (I → Jet)

def djet (g : MetricField) (x : E) (l : I) : Jet :=
  (fun i j => D l (fun y => g y i j) x, fun k i j => D l (D k (fun y => g y i j)) x)

def full (g : MetricField) (x : E) : Full := (jet g x,djet g x)

theorem cd_full (h : StationaryVacuum g U) : ContDiffOn ℝ ∞ (full g) U := by
  refine (cd_jet h).prodMk (contDiffOn_pi.mpr fun l => ContDiffOn.prodMk ?_ ?_)
  · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => smooth_D h.domain (h.smooth i j) l
  · exact contDiffOn_pi.mpr fun k => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr
      fun j => smooth_D h.domain (smooth_D h.domain (h.smooth i j) k) l

theorem derivative_jet (h : StationaryVacuum g U) (hx : x ∈ U) (Y : E) :
    fderiv ℝ (jet g) x Y = ∑ k, Y k • djet g x k := by
  have hd := ((cd_jet h).contDiffAt (h.domain.mem_nhds hx)).differentiableAt (by simp)
  have hdir (i) : fderiv ℝ (jet g) x (e i) = djet g x i := by
    ext j k l
    · have hf := (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hd.hasFDerivAt.fst j) k).fderiv
      exact (congrArg (fun L => L (e i)) hf).symm
    · have hf := (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp
        (hasFDerivAt_pi'.mp hd.hasFDerivAt.snd j) k) l).fderiv
      exact (congrArg (fun L => L (e i)) hf).symm
  have he : ∑ i, Y i • e i = Y := by
    ext j
    simp [e,Pi.single_apply,Finset.sum_apply]
  conv_lhs => rw [← he]
  simp only [map_sum,map_smul,hdir]

theorem open_value (h : StationaryVacuum g U) {f : Data → ℝ} (hf : ContDiffOn ℝ ∞ f good)
    (hx : 1 ≤ r x) (X : E) :
    DifferentiableAt ℝ (fun y => f (state g y X)) x := by
  have hc : ContDiffOn ℝ ∞ (fun y => state g y X) U :=
    (contDiffOn_id.prodMk contDiffOn_const).prodMk (cd_jet h)
  exact ((hf.contDiffAt (open_good.mem_nhds (valid h hx X))).comp x
    (hc.contDiffAt (h.domain.mem_nhds (h.covers _ hx)))).differentiableAt (by simp)

def rate (f : Data → ℝ) (x X : E) (u : Full) : ℝ :=
  fderiv ℝ f ((x,X),u.1) ((Ref.n x,0),∑ i, Ref.n x i • u.2 i)

theorem rate_eq (h : StationaryVacuum g U) {f : Data → ℝ} (hf : ContDiffOn ℝ ∞ f good)
    (hx : 1 ≤ r x) (X : E) : rate f x X (full g x) =
      fderiv ℝ (fun y => f (state g y X)) x (Ref.n x) := by
  have hd := ((cd_jet h).contDiffAt (h.domain.mem_nhds (h.covers _ hx))).differentiableAt (by simp)
  have hs := ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) X x)).prodMk hd.hasFDerivAt
  have hc := ((hf.contDiffAt (open_good.mem_nhds (valid h hx X))).differentiableAt
    (by simp)).hasFDerivAt.comp x hs
  have he := congrArg (fun L => L (Ref.n x)) hc.fderiv
  unfold rate
  simp only [full,← derivative_jet h (h.covers _ hx)]
  exact he.symm

end Comparison

end TruthMines.Results.MyersPerryRigidity
