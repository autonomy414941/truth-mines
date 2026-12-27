module

public import TruthMines.Results.MatchedSpinEnds.MatrixVariation
public import TruthMines.Results.MatchedSpinEnds.Parity
public import TruthMines.Results.MatchedSpinEnds.Sixth
public import TruthMines.Results.MatchedSpinEnds.Statement.Ray
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Taylor expansion of the connection correction on a ray with varying tensors. -/
@[expose] public noncomputable section
open Complex Filter Set
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n}

namespace Ray

def step (r : Ray m n) (s : ℝ) : Point m n :=
  vector m n (r.v s) + s • middle n (r.e s) +
    s^2 • higher (r.o s) + s^3 • transverse m (r.w s)

lemma step_zero (r : Ray m n) : r.step 0 = vector m n (r.v 0) := by simp [step]

lemma step_point (r : Ray m n) (s : ℝ) :
    r.point s = scalar m n (r.u s) + s^3 • r.step s := by
  simp [point, step, scalar, vector, middle, higher, transverse, smul_smul, ← pow_add, ← pow_succ]

variable {r : Ray m n}

lemma Regular.step_cont (h : Regular r) : ContinuousAt r.step 0 := by
  have hv := h.vectors
  have he := h.even
  have ho := h.odd.continuousAt
  have hw := h.top
  unfold step vector middle higher transverse
  fun_prop

lemma Regular.lapse_path (h : Regular r) :
    HasDerivAt (fun s => MatchedSpinEnds.scalar m n (r.u s)) 0 0 := by
  exact h.lapse.prodMk (hasDerivAt_const _ _)

lemma Regular.odd_path (h : Regular r) :
    HasDerivAt (fun s => higher (r.o s)) 0 0 := by
  exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    ((hasDerivAt_const _ _).prodMk (h.odd.prodMk (hasDerivAt_const _ _))))

end Ray

variable {r : Ray m n}

def error (A : Law m n) (r : Ray m n) (k : Ix) (s : ℝ) : ℂ :=
  remainder (correction A k) (scalar m n (r.u s)) (r.step s) s

lemma Natural.err_small (h : Natural A g) (hr : r.Regular) {k : Ix} (hk : k ≠ 3) :
    Tendsto (error A r k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  apply remainder_tendsto (h.smooth k) hr.lapse_path.continuousAt hr.step_cont
  · rw [hr.scalar, MatchedSpinEnds.scalar_zero]
  · rw [Ray.step_zero]
    fin_cases k
    · exact h.vector_quad _
    · exact h.mixed_quad (Or.inl rfl) _
    · exact h.mixed_quad (Or.inr rfl) _
    · contradiction

lemma Natural.expansion (h : Natural A g) (r : Ray m n) {k : Ix} (hk : k ≠ 3)
    {s : ℝ} (hs : 0 < s) :
    correction A k (r.point s) =
    s^3 • fderiv ℝ (correction A k) (scalar m n (r.u s)) (r.step s) +
      s^6 • error A r k s := by
  rw [Ray.step_point, error, remainder, smul_inv_smul₀ (pow_ne_zero 6 hs.ne'),
    h.scalar_zero hk, zero_add, map_smul, add_sub_cancel]

end TruthMines.Results.MatchedSpinEnds
