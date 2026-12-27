module

public import TruthMines.Results.RingSpinHolonomy.Statement.Jet
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! Second derivative under a change of length scale, retaining all higher-order arguments. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def hess (f : E → F) (v : E) : F :=
  fderiv ℝ (fderiv ℝ f) 0 v v

/-- The derivative weight of the higher arguments is at least three.
The remainder may vary freely and smoothly with the scale. -/
def arc (v w : E) (r : ℝ → E) (t : ℝ) : E :=
  t • (v + t • (w + t • r t))

lemma arc_smooth (v w : E) {r : ℝ → E} (hr : ContDiff ℝ 2 r) :
    ContDiff ℝ 2 (arc v w r) := by
  unfold arc
  fun_prop

private lemma times_deriv {r : ℝ → E} (hr : Differentiable ℝ r) :
    deriv (fun t : ℝ => t • r t) = fun t => t • deriv r t + r t := by
  funext t
  simpa using! ((hasDerivAt_id' t).smul (hr t).hasDerivAt).deriv

private lemma times_second {q : ℝ → E} (hq : ContDiff ℝ 2 q) :
    deriv (deriv (fun t : ℝ => t • q t)) 0 = (2 : ℝ) • deriv q 0 := by
  have hq' : ContDiff ℝ 1 (deriv q) := ContDiff.deriv' (n := 1) hq
  have hd := hq.differentiable (by decide)
  rw [times_deriv hd]
  have h := ((hasDerivAt_id' (0 : ℝ)).smul
    ((hq'.differentiable (by decide)) 0).hasDerivAt).fun_add (hd 0).hasDerivAt
  simpa [two_smul] using h.deriv

lemma arc_deriv (v w : E) {r : ℝ → E} (hr : ContDiff ℝ 2 r) :
    deriv (arc v w r) 0 = v ∧ deriv (deriv (arc v w r)) 0 = (2 : ℝ) • w := by
  let p := fun t : ℝ => w + t • r t
  let q := fun t : ℝ => v + t • p t
  have hp : ContDiff ℝ 2 p := by unfold p; fun_prop
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have dq : deriv q 0 = w := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul ((hp.differentiable (by decide)) 0).hasDerivAt).const_add v
    simpa [p, q] using h.deriv
  change deriv (fun t : ℝ => t • q t) 0 = v ∧
    deriv (deriv (fun t : ℝ => t • q t)) 0 = (2 : ℝ) • w
  constructor
  · rw [times_deriv (hq.differentiable (by decide))]
    simp [q]
  · rw [times_second hq, dq]

lemma accel {f : E → F} (hf : ContDiff ℝ 2 f) {g : ℝ → E}
    (hg : ContDiff ℝ 2 g) (h0 : g 0 = 0) :
    deriv (deriv (fun t => f (g t))) 0 =
      hess f (deriv g 0) + fderiv ℝ f 0 (deriv (deriv g) 0) := by
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  have hg' : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (n := 1) hg
  have hd := hg.differentiable (by decide)
  have eq : deriv (fun t => f (g t)) =
      fun t => fderiv ℝ f (g t) (deriv g t) := by
    funext t
    exact (((hf.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t
      (hd t).hasDerivAt).deriv
  rw [eq]
  have he := (((hf'.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt 0
    (hd 0).hasDerivAt).clm_apply ((hg'.differentiable (by decide)) 0).hasDerivAt
  simpa [h0, Function.comp_def, hess] using he.deriv

theorem accel_arc {f : E → F} (hf : ContDiff ℝ 2 f) (v w : E)
    {r : ℝ → E} (hr : ContDiff ℝ 2 r) :
    deriv (deriv (fun t => f (arc v w r t))) 0 =
      hess f v + (2 : ℝ) • fderiv ℝ f 0 w := by
  rw [accel hf (arc_smooth v w hr) (by simp [arc]),
    (arc_deriv v w hr).1, (arc_deriv v w hr).2, map_smul]

theorem hess_line {f : E → F} (hf : ContDiff ℝ 2 f) (v : E) :
    deriv (deriv (fun t : ℝ => f (t • v))) 0 = hess f v := by
  simpa [arc] using accel_arc hf v 0 (r := fun _ => 0) contDiff_const

end TruthMines.Results.RingSpinHolonomy
