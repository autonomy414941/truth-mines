module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement.Layer

/-! # Exclusion of a nonflat vacuum profile through characteristic evolution -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
open MeasureTheory
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-- Ordinary coframe identities, on the characteristic layer and
on any region where the affine coordinates are used. -/
structure NullPair (g : LorentzianMetric I₄ M) (T : Fld) (A : Marking M)
    (side : Set M) : Prop where
  diff_u : ∀ p ∈ side, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.u p
  diff_w : ∀ p ∈ side, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.w p
  scales : ∀ p ∈ side, A.u p ≤ A.w p ∧ A.w p < 0 ∧ -A.u p ≤ 1/16
  null_frame : ∀ p ∈ side, g.form p (A.L p) (A.L p) = 0 ∧ g.form p (A.R p) (A.R p) = 0 ∧
    g.form p (A.L p) (A.R p) = -2 ∧ T p = (1/2 : ℝ) • (A.L p + A.R p)
  du : ∀ p ∈ side, ∀ X, mvfderiv I₄ A.u p X = -g.form p (A.R p) X / 2
  dw : ∀ p ∈ side, ∀ X, mvfderiv I₄ A.w p X =
    -(g.form p (A.L p) X + A.F p * g.form p (A.R p) X) / 2

/-- The rates used directly outside the thin layer. -/
def Rates (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld) (A : Marking M)
    (c : ℝ) (p : M) : Prop :=
    let r := -A.u p
    let q := -A.w p / r
    |A.F p| ≤ c/16 * q ∧
    r * speed g D T (A.L p) ≤ c/16 ∧
    r * Real.sqrt q * speed g D T (A.R p) ≤ c/16 ∧
    ∀ E : TangentSpace I₄ p, g.form p (A.L p) E = 0 → g.form p (A.R p) E = 0 →
      r * Real.sqrt (Real.sqrt q) * speed g D T E ≤ c/16 * Real.sqrt (g.form p E E)

/-- Geometry of the incoming face. The tube S can run a little past
the base of the region to allow complete R segments starting on the cut.
No bounds on either null second fundamental form or on the null lapse
derivative are given between the cut and the face. -/
structure Incoming (g : LorentzianMetric I₄ M) (D : Conn)
    (T : Fld) (h s : M → ℝ) (c : ℝ) (U : Set M) where
  A : Marking M
  side : Set M
  S : Set M
  d : ℝ
  ε : ℝ
  side_open : IsOpen side
  inside : side ⊆ U
  pair : NullPair g T A (side ∪ S)
  height : ∀ p ∈ side, h p = Real.sqrt (-A.u p) + Real.sqrt (-A.w p)
  level : ∀ p ∈ side, s p = A.u p * A.w p
  small : 10^6 * ε ≤ c
  layer : Layer g D T A S d ε
  covers : ∀ p ∈ side, -A.w p / A.r p ≤ d^4 → p ∈ S
  outside : ∀ p ∈ side, d^4 < -A.w p / A.r p → Rates g D T A c p

/-- The cutoff, choice of observer, core tests and compact side
exhaustion are those of VacuumSimilarityRigidity. On the layer the
input is characteristic data in place of pointwise observer rates. -/
structure Collapse (g : LorentzianMetric I₄ M) (D : Conn) where
  domain : Set M
  chart : OpenPartialHomeomorph M V
  observer : Fld
  h : M → ℝ
  s : M → ℝ
  φ : M → ℝ
  c : ℝ
  chart_ok : chart ∈ IsManifold.maximalAtlas I₄ ∞ M
  domain_open : IsOpen domain
  in_chart : domain ⊆ chart.source
  smooth_T : ContMDiff I₄ (I₄).tangent ∞ (T% observer)
  unit : ∀ p ∈ domain, g.form p (observer p) (observer p) = -1
  smooth_h : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ h domain
  smooth_s : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ s domain
  smooth_φ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ φ
  h_range : ∀ p ∈ domain, 0 < h p ∧ h p ≤ 1
  s_pos : ∀ p ∈ domain, 0 < s p
  φ_range : ∀ p, 0 ≤ φ p ∧ φ p ≤ 1
  base_compact : HasCompactSupport (fun p => 1 - φ p)
  base_in_chart : tsupport (fun p => 1 - φ p) ⊆ chart.source
  truncate : ∀ a : ℝ, 0 < a → ∃ K : Set M, IsCompact K ∧ K ⊆ domain ∧
    ∀ p ∈ domain, 0 < φ p → a ≤ s p → p ∈ K
  rate : 0 ≤ c ∧ 12 * c < 1
  collar : Incoming g D observer h s c domain
  core : ∀ p ∈ domain, p ∉ collar.side → ∃ v w : TangentSpace I₄ p,
    (∀ X, mvfderiv I₄ h p X = g.form p v X) ∧
    (∀ X, mvfderiv I₄ s p X = g.form p w X) ∧
    g.FutureCausalAt (observer p) (v - observer p) ∧
    g.FutureCausalAt (observer p) w ∧ SlowVariation g D observer (h p) c v

/-- Disjoint charts, with the same eccentricity condition as in
VacuumSimilarityRigidity. They can intersect the thin layer. -/
structure Samples {g : LorentzianMetric I₄ M} {D : Conn} (r : Collapse g D) where
  e : ℕ → OpenPartialHomeomorph M V
  C : ℝ
  pos : 0 < C
  atlas : ∀ n, e n ∈ IsManifold.maximalAtlas I₄ ∞ M
  covers : ∀ n, patch ⊆ (e n).target
  location : ∀ n, ∀ y ∈ patch, (e n).symm y ∈ r.domain ∧ r.φ ((e n).symm y) = 1
  separated : Pairwise (fun i j => Disjoint ((e i).symm '' patch) ((e j).symm '' patch))
  regular : ∀ n, ∀ y ∈ patch, RegularScale g r.observer (e n) C y

/-- A fixed positive neighborhood of each nonflat connection is
eventually avoided. Its radius is chosen before the solution, the
width of the characteristic layer and the chart eccentricity.
In particular any nondegenerate C² metric reached as a C¹ limit on a
patch is flat. The solution of the Einstein vacuum equations may
have arbitrary transverse shear at the incoming face as far as
the hypotheses on null derivatives are concerned. -/
def Claim.noInteriorProfile.{u} : Prop :=
  ∃ δ : Symbols → ℝ, (∀ B, 0 < δ B) ∧
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace V X] [IsManifold I₄ ∞ X]
    (g : LorentzianMetric I₄ X)
    (D : CovariantDerivative I₄ V (TangentSpace I₄ : X → Type _))
    (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (_ : ∀ p, ricciTensor D hs ht p = 0)
    (r : Collapse g D) (z : Samples r),
    (∀ B : Symbols, (∀ a i b, MemLp (B a i b) 2 (volume.restrict patch)) →
      ¬Flat B → ∀ᶠ n in atTop, ¬Near (coefficients D (z.e n)) B (δ B)) ∧
    (∀ G : MetricArray, Profile G → MetricLimit g z.e G →
      ∀ y ∈ Metric.ball (0 : V) 1, ∀ a b i j, profileRiemann G y a b i j = 0)

end TruthMines.Results.VacuumCharacteristicRigidity
