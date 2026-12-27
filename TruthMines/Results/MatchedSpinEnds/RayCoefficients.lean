module

public import TruthMines.Results.MatchedSpinEnds.RayExpansion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The two relevant coefficients in inverse radius and their independence of lower order arguments. -/
@[expose] public noncomputable section
open Complex Filter Set
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n} {r : Ray m n}

def topResponse (A : Law m n) (w : Top n) : ℂ :=
  fderiv ℝ (correction A 0) 0 (transverse m w)

def mainTerm (A : Law m n) (r : Ray m n) (s : ℝ) : ℂ :=
  fderiv ℝ (correction A 0) (scalar m n (r.u s)) (transverse m (r.w s))

def crossTerm (A : Law m n) (r : Ray m n) (k : Ix) (s : ℝ) : ℂ :=
  fderiv ℝ (correction A k) (scalar m n (r.u s)) (higher (r.o s))

lemma Natural.main_limit (h : Natural A g) (hr : r.Regular) :
    Tendsto (mainTerm A r) (𝓝[>] (0:ℝ)) (𝓝 (topResponse A (r.w 0))) := by
  have hf := ((h.smooth 0).fderiv_right (m := 1) (by decide)).continuous
  have hv : ContinuousAt (fun s => transverse m (r.w s)) 0 := by
    have := hr.top
    unfold transverse
    fun_prop
  have he : ContinuousAt (mainTerm A r) 0 :=
    (hf.continuousAt.comp hr.lapse_path.continuousAt).clm_apply hv
  simpa [mainTerm, topResponse, hr.scalar] using he.continuousWithinAt
    (s := Ioi 0) |>.tendsto

lemma Natural.cross_flat (h : Natural A g) (hr : r.Regular) (k : Ix) :
    HasDerivAt (crossTerm A r k) 0 0 := by
  have hf := ((h.smooth k).fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hd := (hf _).hasFDerivAt.comp_hasDerivAt 0 hr.lapse_path
  simpa [Function.comp_def, crossTerm] using! hd.clm_apply hr.odd_path

lemma Natural.main_eq (h : Natural A g) {s : ℝ} (hs : 0 < s) (r : Ray m n) :
    correction A 0 (r.point s) = (s:ℂ)^6 * (mainTerm A r s + error A r 0 s) := by
  rw [h.expansion r (by decide) hs, Ray.step]
  simp only [map_add, map_smul, h.vector_linear (k := 0) (by decide), h.middle_linear,
    h.higher_linear, smul_zero, zero_add, Complex.real_smul, ofReal_pow, mainTerm]
  ring

lemma Natural.cross_eq (h : Natural A g) {s : ℝ} (hs : 0 < s) (r : Ray m n)
    {k : Ix} (hk : k = 1 ∨ k = 2) :
    correction A k (r.point s) = (s:ℂ)^5 * crossTerm A r k s + (s:ℂ)^6 * error A r k s := by
  have hk' : k ≠ 3 := by rcases hk with rfl | rfl <;> decide
  have he : fderiv ℝ (correction A k) (scalar m n (r.u s)) (middle n (r.e s)) = 0 := by
    simpa [show transverse m (0 : Top n) = 0 from rfl] using h.even_mixed hk (r.u s) (r.e s) 0
  have hw : fderiv ℝ (correction A k) (scalar m n (r.u s)) (transverse m (r.w s)) = 0 := by
    simpa [show middle n (0 : Even m) = 0 from rfl] using h.even_mixed hk (r.u s) 0 (r.w s)
  rw [h.expansion r hk' hs, Ray.step]
  simp only [map_add, map_smul, h.vector_linear hk', he, hw, smul_zero, zero_add, add_zero,
    Complex.real_smul, ofReal_pow, crossTerm]
  ring

end TruthMines.Results.MatchedSpinEnds
