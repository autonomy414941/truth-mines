module

public import TruthMines.Results.WeakNullPatchEnergy.Statement

/-!
# From one timelike exit to an entire weak null face

Coordinates are local in *both* charts. The source coordinates are
`(v,x,u)`, with `x` in a plane and the missing face at `v = 0`. The
second chart has coordinates `(t,z)` centered at an exit. We ask for a
single smooth timelike crossing, straightened to the t-axis.

Compare the endpoint problem of Sbierski (arXiv:2409.18838, §3),
Li (hexagon:2612.01346v1, Corollary 4.4 and hexagon:2612.02652v1,
Theorem 9.2 and Corollary 9.3), Cameron–Sbierski (arXiv:2511.13422,
p. 2) and Iarochkin–Mamleev–Solganik–Yurov
(doi:10.5281/zenodo.25620798, Theorem 3.1). There is no global
hypothesis on the collar or the development, no requirement on the
rest of the overlap near the endpoint, and no estimate of the boost.
-/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment
attribute [local instance] Chart.formSpace Chart.formGroup

/-- Open optical chart, excluding the null face. -/
def interiorBox : Set Event := {p | -1 < p.1 ∧ p.1 < 0 ∧ ‖p.2.1‖ < 1 ∧ |p.2.2| < 1}

/-- Original and mixed variables use the same boxes. -/
def side (r : ℝ) : Set Event := {p | ‖p‖ ≤ r ∧ p.1 < 0}
def closedSide (r : ℝ) : Set Event := {p | ‖p‖ ≤ r ∧ p.1 ≤ 0}

abbrev Space := Plane × ℝ
def axis (t : ℝ) : Event := (t,0)

/-- Cost in u along a future null curve written using v as parameter. -/
def cost (g : Optical) (p : Event) (w : Plane) : ℝ :=
  g.γ p (w - g.b p) (w - g.b p) / (4 * g.a p)

/-- One-sided Osgood control in the longitudinal variable. A Lipschitz
bound works with a logarithmic primitive. There is no modulus in x or v. -/
def longitudinal (g : Optical) : Prop :=
  ∃ H h : ℝ → ℝ, Tendsto H (𝓝[>] 0) atBot ∧
    (∀ r > 0, HasDerivAt H (h r) r ∧ 0 < h r) ∧
    ∀ (v : ℝ) (x : Plane) (u s : ℝ),
      (v,x,u) ∈ interiorBox → (v,x,s) ∈ interiorBox → s < u →
      ∀ w : Plane, -(1 + ‖w‖ ^ 2) ≤
        h (u - s) * (cost g (v,x,u) w - cost g (v,x,s) w)

/-- Uniform double-null bounds on the original side. -/
structure OpticalBounds (g : Optical) (C : ℝ) : Prop where
  lapse : ∀ p ∈ interiorBox, 1 / C ≤ g.a p ∧ g.a p ≤ C
  shift : ∀ p ∈ interiorBox, ‖g.b p‖ ≤ C
  angular : ∀ p ∈ interiorBox, ∀ w, ‖w‖ ^ 2 ≤ C * g.γ p w w ∧
    g.γ p w w ≤ C * ‖w‖ ^ 2
  symm : ∀ p ∈ interiorBox, ∀ w w', g.γ p w w' = g.γ p w' w

/-- Local chart representation of a Lorentzian extension. The first
inequality says the time levels are uniformly spacelike. The second
makes the t-axis uniformly timelike. Both hold after normalizing the
tangent frame and shrinking a continuous nondegenerate metric chart. -/
structure Target (m : Event → Chart.Form) (C : ℝ) : Prop where
  continuous : ContinuousOn m (ball 0 1)
  symm : ∀ y V W, m y V W = m y W V
  spatial : ∀ y ∈ ball (0 : Event) 1, ∀ Z, ‖Z‖ ^ 2 ≤ C * m y Z Z + C ^ 2 * Z.1 ^ 2
  cone : ∀ y ∈ ball (0 : Event) 1, ∀ Z, C * m y Z Z ≤ C ^ 2 * ‖Z.2‖ ^ 2 - Z.1 ^ 2

/-- The graph of a change of coordinates is relatively closed in
the product of the two chart domains by Hausdorff separation. This
condition is only imposed at strictly interior source points. -/
structure Overlap (g : Optical) (Y : Chart) (m : Event → Chart.Form) : Prop where
  source : Y.source ⊆ interiorBox
  target : Y.target ⊆ ball 0 1
  graph : ∀ p ∈ interiorBox, ∀ y ∈ ball (0 : Event) 1,
    (p,y) ∈ closure {z : Event × Event | z.1 ∈ Y.source ∧ Y z.1 = z.2} →
      p ∈ Y.source ∧ Y p = y
  smooth : ∀ p ∈ Y.source, ContDiffAt ℝ ∞ Y p
  inverse : ∀ y ∈ Y.target, ContDiffAt ℝ ∞ Y.symm y
  metric : ∀ y ∈ Y.target, ContDiffAt ℝ ∞ m y
  isometry : ∀ p ∈ Y.source, ∀ X Z, g.metric p X Z =
    m (Y p) (Chart.J Y p X) (Chart.J Y p Z)
  future : ∀ p ∈ Y.source, 0 < Chart.dt Y p U
  outside : (0 : Event) ∉ Y.target
  exit : (∀ᶠ t in 𝓝[<] (0 : ℝ), axis t ∈ Y.target) ∧
    Tendsto (fun t => Y.symm (axis t)) (𝓝[<] 0) (𝓝 0)

/-- The change of coordinates attaches a full neighborhood of the
label, including the boundary. On the compact closed half-box this
gives a homeomorphism onto its image. -/
def attaches (Y : Chart) : Prop :=
  ∃ r ∈ Ioo (0 : ℝ) 1, side r ⊆ Y.source ∧
    ∃ F : Event → Event, EqOn F Y (side r) ∧ F 0 = 0 ∧
      ContinuousOn F (closedSide r) ∧ InjOn F (closedSide r)

/-- A single smooth timelike exit forces attachment. If, in addition,
the metric derivatives in the exit chart have finite square integral
on the original side, the total optical energy is finite on an open
angular patch whenever the optical estimates of WeakNullPatchEnergy
hold. In particular any angular concentration violating this conclusion
rules out a crossing even if all individual generators have finite energy. -/
def Claim.null_face_attachment : Prop :=
  ∀ (g : Optical) (Y : Chart) (m : Event → Chart.Form) (C : ℝ), 1 ≤ C →
    OpticalBounds g C → longitudinal g → Target m C → Overlap g Y m →
    attaches Y ∧
      (g.admissible → (∃ ε : ℝ, 0 < ε ∧
        IntegrableOn (fun y => ‖fderiv ℝ m y‖ ^ 2) (Y.target ∩ ball 0 ε)) →
        g.finitePatch)

end TruthMines.Results.NullFaceAttachment
