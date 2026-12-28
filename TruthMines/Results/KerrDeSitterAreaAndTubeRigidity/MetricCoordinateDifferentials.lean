module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceDerivatives
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Curvature
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Pulling genuine two-variable metric potentials into the chiral coordinates

The chart has radial speed k and reversed polar speed −q. The two derivatives
below are ordinary one-variable partial derivatives of the same differentiable
function. This keeps the spacetime fields separate from the coefficients
obtained by differentiating them. -/
@[expose] public section
noncomputable section
open Complex
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge

def coord (R U : ℝ→ℝ) (z : ℂ) : ℝ×ℝ := (R z.re,U z.im)
def pulled (F : ℝ×ℝ→ℝ) (R U : ℝ→ℝ) (z : ℂ) : ℂ := F (coord R U z)

theorem chiral_partials (F : ℝ×ℝ→ℝ) (R U : ℝ→ℝ) (s : ℂ) {z : ℂ} {k q : ℝ}
    (D : DifferentiableAt ℝ F (coord R U z))
    (rLine : HasDerivAt R k z.re) (uLine : HasDerivAt U (-q) z.im) :
    DifferentiableAt ℝ (pulled F R U) z ∧
      d s (pulled F R U) z = ((k*deriv (fun x=>F (x,U z.im)) (R z.re):ℝ):ℂ)/2-
        s*((q*deriv (fun y=>F (R z.re,y)) (U z.im):ℝ):ℂ)/2 := by
  let L:=fderiv ℝ F (coord R U z)
  have hR:=rLine.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have hU:=uLine.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hP:=hR.prodMk hU
  have e:=Complex.ofRealCLM.hasFDerivAt.comp z (D.hasFDerivAt.comp z hP)
  change HasFDerivAt (pulled F R U) _ z at e
  have h1:=D.hasFDerivAt.comp_hasDerivAt (R z.re)
    ((hasDerivAt_id (R z.re)).prodMk (hasDerivAt_const (R z.re) (U z.im)))
  have h2:=D.hasFDerivAt.comp_hasDerivAt (U z.im)
    ((hasDerivAt_const (U z.im) (R z.re)).prodMk (hasDerivAt_id (U z.im)))
  change HasDerivAt (fun x=>F (x,U z.im)) (L (1,0)) _ at h1
  change HasDerivAt (fun y=>F (R z.re,y)) (L (0,1)) _ at h2
  have lk : L (k,0)=k*L (1,0):=by
    have v : (k,0) = k • ((1,0):ℝ×ℝ) := by ext <;> simp
    rw [v, map_smul]; rfl
  have lq : L (0,-q)=(-q)*L (0,1):=by
    have v : (0,-q) = (-q) • ((0,1):ℝ×ℝ) := by ext <;> simp
    rw [v,map_smul]; rfl
  refine ⟨e.differentiableAt,?_⟩
  rw [d,e.fderiv,h1.deriv,h2.deriv]
  dsimp only [L] at lk lq
  simp [smul_eq_mul,lk,lq,L] <;> ring

/-- Actual orbit potentials, not freely assigned defect fields. -/
def metricFrame (l M a : ℝ) (R U : ℝ→ℝ) : OrbitFrame where
  U:=fun z=>rho l M a (R z.re) (U z.im)/Real.sqrt (axial l M a (R z.re) (U z.im))
  V:=fun z=>Real.sqrt (axial l M a (R z.re) (U z.im))
  a:=fun z=>Real.log (sig a (R z.re) (U z.im))/2
  Y:=fun z=>twist l M a (R z.re) (U z.im)
  boost:=fun z=>boost l M a (R z.re) (U z.im)
  E:=fun z=>(M:ℂ)/((R z.re:ℂ)+I*((a:ℂ)*U z.im))^3
  Np:=fun z=>-((M:ℂ)/((R z.re:ℂ)+I*((a:ℂ)*U z.im))^3)
  Nm:=fun z=>-((M:ℂ)/((R z.re:ℂ)+I*((a:ℂ)*U z.im))^3)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
