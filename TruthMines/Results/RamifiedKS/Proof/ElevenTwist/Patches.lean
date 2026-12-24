module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.BothSides

/-!
# Holomorphic disks in a common two-parameter family
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

variable {ι : Type} [Fintype ι] {h g : Germ ι} {H G : Ends ι} {r : ℂ}
  {N : Loops ι →L[ℂ] Loops ι} {c : ι → ℂ}

abbrev Pieces (ι : Type) := ι → Params → A

def inside (H : Ends ι) (u : Params → Loops ι × Loops ι) : Pieces ι :=
  fun i b => regular (assemble H (u b) i)

def takeReg (i : ι) : Loops ι →L[ℂ] A := regular.comp (ContinuousLinearMap.proj i)

variable {u : Params → Loops ι × Loops ι}

theorem analytic_inside (ha : ∀ i, AnalyticAt ℂ (H i) (ringPoint r,0))
    (hu : AnalyticAt ℂ u 0) (h₀ : u 0 = (vector r,0)) (i : ι) :
    AnalyticAt ℂ (inside H u i) 0 := by
  have hv := assembled ha
  rw [← h₀] at hv
  exact ((takeReg i).analyticAt _).comp (hv.comp hu)

theorem motion_inside (a : Axes h g H G r) (hu : AnalyticAt ℂ u 0)
    (h₀ : u 0 = (vector r,0)) (he : ∀ᶠ b in 𝓝 0, couple H G N (u b) = prescribed c r b)
    (i : ι) : HasFDerivAt (inside G u i) (motion (c i) r) 0 := by
  have hd := (takeReg i).hasFDerivAt.comp 0 (normal_change a hu h₀ he)
  rwa [show (takeReg i).comp (seed c r) = motion (c i) r from
    ContinuousLinearMap.ext (fun v => seed_regular c r v i)] at hd

structure Patches (c : ι → ℂ) (h g : Germ ι) (r : ℂ) (ε : ℝ) (X Y P Q : Pieces ι) : Prop where
  hX : ∀ i, AnalyticAt ℂ (X i) 0
  hY : ∀ i, AnalyticAt ℂ (Y i) 0
  hP : ∀ i, AnalyticAt ℂ (P i) 0
  hQ : ∀ i, AnalyticAt ℂ (Q i) 0
  initX : ∀ i, X i 0 = 0
  initY : ∀ i, Y i 0 = 0
  initP : ∀ i, P i 0 = r • Z
  initQ : ∀ i, Q i 0 = 0
  tangent : ∀ i, HasFDerivAt (Q i) (motion (c i) r) 0
  seam : ∀ᶠ b in 𝓝 0, ∀ i k,
    let t₀ := boundary c r i k
    let t := r*p k + outer c r (fun j => X j b) t₀
    let y := (affine b t₀ + outer c r (fun j => Y j b) t₀) / t
    t ≠ 0 ∧ ‖t‖ < ε ∧ ‖y‖ < ε ∧
    (P i b).val (left k) = h i (t,y) ∧ (Q i b).val (left k) = g i (t,y)

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
