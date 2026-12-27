module

public import TruthMines.Results.MatchedSpinEnds.VectorVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Parity separates the two spin chiralities and the even and odd arguments. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n}

lemma reverse_inputs (u : ℝ) (v : Low) (e : Even m) (o : Odd m n) (w : Top n) :
    (reversal m n).point (u,v,e,o,w) = (u,-v,e,-o,w) := by
  ext <;> simp [Rotation.point, Rotation.low, Rotation.mid, Rotation.next, Rotation.top,
    reversal]

lemma Natural.principal_even (h : Natural A g) (u : ℝ) (v : Low)
    (e : Even m) (o : Odd m n) (w : Top n) :
    correction A 0 (u,-v,e,-o,w) = correction A 0 (u,v,e,o,w) := by
  have hr := h.reversal_eq 0 (u,v,e,o,w)
  rw [reverse_inputs] at hr
  simpa [character, reversal] using hr

lemma Natural.mixed_odd (h : Natural A g) {k : Ix} (hk : k = 1 ∨ k = 2)
    (u : ℝ) (v : Low) (e : Even m) (o : Odd m n) (w : Top n) :
    correction A k (u,-v,e,-o,w) = -correction A k (u,v,e,o,w) := by
  have hr := h.reversal_eq k (u,v,e,o,w)
  rw [reverse_inputs] at hr
  rcases hk with rfl | rfl <;> simpa [character, reversal] using hr

lemma Natural.higher_linear (h : Natural A g) (u : ℝ) (o : Odd m n) :
    fderiv ℝ (correction A 0) (scalar m n u) (higher o) = 0 := by
  apply even_zero ((h.smooth 0).differentiable (by decide))
  intro t
  simpa [higher, scalar] using (h.principal_even u 0 0 (t • o) 0).symm

lemma Natural.zero_mixed (h : Natural A g) {k : Ix} (hk : k = 1 ∨ k = 2)
    (u : ℝ) (e : Even m) (w : Top n) :
    correction A k (u,0,e,0,w) = 0 := by
  apply scalar_cancel (a := -1) (by norm_num)
  simpa using h.mixed_odd hk u 0 e 0 w

lemma Natural.even_mixed (h : Natural A g) {k : Ix} (hk : k = 1 ∨ k = 2)
    (u : ℝ) (e : Even m) (w : Top n) :
    fderiv ℝ (correction A k) (scalar m n u) (middle n e + transverse m w) = 0 := by
  apply first_zero ((h.smooth k).differentiable (by decide))
  intro t
  simpa [middle, transverse, scalar] using h.zero_mixed hk u (t • e) (t • w)

lemma Natural.mixed_quad (h : Natural A g) {k : Ix} (hk : k = 1 ∨ k = 2) (v : Low) :
    quad (correction A k) (vector m n v) = 0 := by
  have he : (fun t : ℝ => correction A k (t • (-vector m n v))) =
      fun t : ℝ => -correction A k (t • vector m n v) := by
    funext t
    simpa [vector] using! h.mixed_odd hk 0 (t • v) 0 0 0
  have hd := congrArg (fun f : ℝ → ℂ => deriv (deriv f) 0) he
  change deriv (deriv _) 0 = deriv (deriv _) 0 at hd
  simp only [deriv.fun_neg', quad_ray (h.smooth k)] at hd
  apply scalar_cancel (a := -1) (by norm_num)
  simpa [quad] using hd

end TruthMines.Results.MatchedSpinEnds
