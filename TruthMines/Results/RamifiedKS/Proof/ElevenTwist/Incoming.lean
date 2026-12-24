module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Signs
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.OldChart

/-!
# The incoming map at the ordinary point from the two signed branches

We keep the local developing coordinate arbitrary. Only its
nonvanishing derivative and its value at the chosen lift enter.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

variable {a b c : ℂ} {Y G : ℂ → ℂ}

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem move_analytic (hY : AnalyticAt ℂ Y 0) (hG : AnalyticAt ℂ G 0) :
    AnalyticAt ℂ (move a b c Y G) 0 := by
  have hx : AnalyticAt ℂ (fun z : ℂ × ℂ => Y z.1) 0 :=
    hY.comp (f:=fun z : ℂ × ℂ => z.1) (x:=0) analyticAt_fst
  have hy : AnalyticAt ℂ (fun z : ℂ × ℂ => G z.2) 0 :=
    hG.comp (f:=fun z : ℂ × ℂ => z.2) (x:=0) analyticAt_snd
  unfold move value
  fun_prop (disch := simp)

theorem move_derivative (a b c : ℂ) (Y : ℂ → ℂ) (hG : RootAtInfinity a b c G) :
    HasDerivAt (fun t : ℂ => move a b c Y G (0,t)) (2*Y 0) 0 := by
  have ht := hasDerivAt_id' (0:ℂ)
  have h₁ := ((ht.pow 2).const_mul (A₂ a b c)).add ((ht.pow 4).const_mul (2*A₃ a b c))
  have h₂ := (ht.const_mul (2*Y 0)).mul hG.analytic.differentiableAt.hasDerivAt
  simpa [move,value,hG.unit,Pi.pow_def,Pi.add_def,Pi.mul_def] using! h₁.add h₂

structure Develop (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  zero : f 0 = 0
  ne : deriv f 0 ≠ 0

def first (a b c : ℂ) (Y G f : ℂ → ℂ) := f ∘ move a b c Y G

theorem first_at_zero (a b c : ℂ) (Y G f : ℂ → ℂ) (z : ℂ) :
    first a b c Y G f (z,0) = f z := by simp [first]

theorem first_analytic (hY : AnalyticAt ℂ Y 0) (hG : RootAtInfinity a b c G)
    {f : ℂ → ℂ} (hf : Develop f) : AnalyticAt ℂ (first a b c Y G f) 0 := by
  have h₀ : move a b c Y G 0 = 0 := move_central _ _ _ _ _ _
  exact AnalyticAt.comp (g:=f) (f:=move a b c Y G) (by rw [h₀];exact hf.analytic)
    (move_analytic hY hG.analytic)

theorem first_transverse (hG : RootAtInfinity a b c G) (Y : ℂ → ℂ)
    {f : ℂ → ℂ} (hf : Develop f) :
    HasDerivAt (fun t : ℂ => first a b c Y G f (0,t)) (deriv f 0 * (2*Y 0)) 0 := by
  have h : HasDerivAt f (deriv f 0) (move a b c Y G (0,0)) := by
    rw [move_central]; exact hf.analytic.differentiableAt.hasDerivAt
  exact h.comp (h:=fun t : ℂ => move a b c Y G (0,t)) 0 (move_derivative a b c Y hG)

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
