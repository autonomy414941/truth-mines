module

public import TruthMines.Results.BlackHoleUniqueness.ManifoldVacuumBianchi
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDerivativeTensorial

/-!
# Full second Bianchi identity for the true Levi–Civita curvature

Transport the existing native identity on a chart to all four differentiable
tangent arguments using the slotwise tensoriality of the covariant derivative.
No Ricci-flatness or choice of normal frame is needed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldVacuumBianchi
namespace TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]


omit [IsManifold I₄ ∞ M] in
private theorem smul_field (f : M → ℝ) (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : (f • X) p = f p • X p := rfl

theorem covariant_second_bianchi (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source)
    (T X Y Z : PseudoRiemannianMetric.TangentField I₄ M)
    (dt : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (T q)) p) (dx : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p)
    (dy : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p) (dz : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Z q)) p) :
    let Q := fun A B C => covariantCurvatureEndomorphism D (leviCivita_contMDiffOn g D hg ht) ht A B C p
    Q X Y Z (T p) + Q Y T Z (X p) + Q T X Z (Y p) = 0 := by
  classical
  let reg := leviCivita_contMDiffOn g D hg ht
  let Q := fun A B C => covariantCurvatureEndomorphism D reg ht A B C p
  let cyc (t x y z : PseudoRiemannianMetric.TangentField I₄ M) := Q x y z (t p) + Q y t z (x p) + Q t x z (y p)
  let DS (W : PseudoRiemannianMetric.TangentField I₄ M) := MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (W q)) p
  let s := fun i : Fin 4 => AtlasChart.field c (basisVec4 i)
  have d (i : Fin 4) : DS (s i) := AtlasChart.field_mdifferentiable c hc _ hp
  have gr := riemannOnFields_mdifferentiableAt g D hg ht c hc hp
  have a1 (Y Z : PseudoRiemannianMetric.TangentField I₄ M) (dy : DS Y) (dz : DS Z) :
      TensorialAt I₄ Vec4 (fun X => Q X Y Z) p :=
    covariantCurvatureEndomorphism_tensorial_first D reg ht gr Y Z dy dz
  have a2 (X Z : PseudoRiemannianMetric.TangentField I₄ M) (dx : DS X) (dz : DS Z) :
      TensorialAt I₄ Vec4 (fun Y => Q X Y Z) p :=
    covariantCurvatureEndomorphism_tensorial_second D reg ht gr X Z dx dz
  have a3 (X Y : PseudoRiemannianMetric.TangentField I₄ M) (dx : DS X) (dy : DS Y) :
      TensorialAt I₄ Vec4 (fun Z => Q X Y Z) p :=
    covariantCurvatureEndomorphism_tensorial_third D reg ht gr X Y dx dy
  have one (X Y Z : PseudoRiemannianMetric.TangentField I₄ M) (dx : DS X) (dy : DS Y) (dz : DS Z) :
      TensorialAt I₄ Vec4 (fun T => cyc T X Y Z) p := by
    constructor
    · intro f T df dt
      change Q X Y Z ((f • T) p) + Q Y (f • T) Z (X p) + Q (f • T) X Z (Y p) = _
      rw [smul_field,map_smul,(a2 Y Z dy dz).smul df dt,(a1 X Z dx dz).smul df dt]
      simp only [cyc,smul_apply,smul_add]
    · intro T S dt ds
      change Q X Y Z ((T+S) p) + Q Y (T+S) Z (X p) + Q (T+S) X Z (Y p) = _
      rw [Pi.add_apply,map_add,(a2 Y Z dy dz).add dt ds,(a1 X Z dx dz).add dt ds]
      simp only [cyc,add_apply]
      abel
  have four (T X Y : PseudoRiemannianMetric.TangentField I₄ M) (dt : DS T) (dx : DS X) (dy : DS Y) :
      TensorialAt I₄ Vec4 (fun Z => cyc T X Y Z) p := by
    constructor
    · intro f Z df dz
      change Q X Y (f • Z) (T p) + Q Y T (f • Z) (X p) + Q T X (f • Z) (Y p) = _
      rw [(a3 X Y dx dy).smul df dz,(a3 Y T dy dt).smul df dz,(a3 T X dt dx).smul df dz]
      simp only [cyc,smul_apply,smul_add]
    · intro Z S dz ds
      change Q X Y (Z+S) (T p) + Q Y T (Z+S) (X p) + Q T X (Z+S) (Y p) = _
      rw [(a3 X Y dx dy).add dz ds,(a3 Y T dy dt).add dz ds,(a3 T X dt dx).add dz ds]
      simp only [cyc,add_apply]
      abel
  have rot (T X Y Z : PseudoRiemannianMetric.TangentField I₄ M) : cyc T X Y Z = cyc X Y T Z := by unfold cyc; abel
  have native (i j k b : Fin 4) : cyc (s i) (s j) (s k) (s b) = 0 := by
    obtain ⟨J,hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
    apply J.injective
    rw [map_zero]
    ext a
    let L : TangentSpace I₄ p →L[ℝ] ℝ := (EuclideanSpace.proj a).comp (mvfderiv I₄ c p)
    change (J.toContinuousLinearMap (cyc (s i) (s j) (s k) (s b))) a = 0
    rw [hJ]
    change L (Q (s j) (s k) (s b) (s i p) + Q (s k) (s i) (s b) (s j p) + Q (s i) (s j) (s b) (s k p)) = 0
    have coord (i j k : Fin 4) : L (Q (s j) (s k) (s b) (s i p)) =
        DifferentialBianchi4.curvatureDerivative (metricInChart4 g c) (c p) a b i j k :=
      covariantCurvatureEndomorphism_chart g D hg ht c hc hp a b i j k
    rw [map_add,map_add,coord,coord,coord]
    apply DifferentialBianchi4.fullBianchi c.open_target _ _ _ (c.map_source hp)
    · intro t u q hq
      exact (metricInChart4_contDiffAt g c hc t u hq).contDiffWithinAt
    · intro q _
      ext t u
      exact metricInChart4_symm g c q u t
    · intro q hq
      exact isUnit_iff_ne_zero.mp (metricInChart4_isUnit_det g c hc hq)
  change cyc T X Y Z = 0
  refine tensorial_zero_of_chart_frame c hc hp (fun t => cyc t X Y Z) (one X Y Z dx dy dz) ?_ T dt
  intro i
  rw [rot]
  refine tensorial_zero_of_chart_frame c hc hp (fun t => cyc t Y (s i) Z) (one Y (s i) Z dy (d i) dz) ?_ X dx
  intro j
  rw [rot]
  refine tensorial_zero_of_chart_frame c hc hp (fun t => cyc t (s i) (s j) Z) (one (s i) (s j) Z (d i) (d j) dz) ?_ Y dy
  intro k
  exact tensorial_zero_of_chart_frame c hc hp (fun z => cyc (s k) (s i) (s j) z)
    (four (s k) (s i) (s j) (d k) (d i) (d j)) (fun b => native k i j b) Z dz


end TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
