module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Rebase
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.HalfCone
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TenthCone

/-!
# Changing base in the exterior chart

The same exterior coordinate applies after pulling back by each
power map. The perturbed normal coordinate is deck invariant.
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

variable {x : ℂ} {Y : ℂ → A} {T J : ℂ × ℂ → ℂ} {n : ℕ}

def cyc (n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1^n,p.2)

def tilted (n : ℕ) (J : ℂ × ℂ → ℂ) (Y : ℂ → A) (p : ℂ × ℂ) :=
  (p.1,chartOffset J Y (cyc n p))

theorem cyc_zero (hn : n ≠ 0) : cyc n 0 = 0 :=
  Prod.ext (zero_pow hn) rfl

theorem cyc_analytic (n : ℕ) : AnalyticAt ℂ (cyc n) 0 :=
  (analyticAt_fst.pow n).prod analyticAt_snd

theorem tilted_analytic (hn : n ≠ 0) (hj : Rebase T J x) (hy : AnalyticAt ℂ Y 0) :
    AnalyticAt ℂ (tilted n J Y) 0 :=
  analyticAt_fst.prod ((chartOffset_analytic hj hy).comp_of_eq (cyc_analytic n) (cyc_zero hn))

theorem tilted_center (hy : Y 0 = 0) (n : ℕ) (J : ℂ × ℂ → ℂ) (z : ℂ) :
    tilted n J Y (z,0) = (z,0) :=
  Prod.ext rfl (chartOffset_center hy J _)

theorem tilted_lim (hn : n ≠ 0) (hj : Rebase T J x) (hy : AnalyticAt ℂ Y 0)
    (hy' : Y 0 = 0) : Tendsto (tilted n J Y) (𝓝 0) (𝓝 0) := by
  have he : tilted n J Y 0 = 0 := tilted_center hy' n J 0
  simpa only [he] using (tilted_analytic hn hj hy).continuousAt.tendsto

theorem tilted_deck {ζ : ℂ} (h : ζ^n = 1) (J : ℂ × ℂ → ℂ) (Y : ℂ → A)
    (z b : ℂ) : tilted n J Y (ζ*z,b) = (ζ*z,(tilted n J Y (z,b)).2) := by
  simp [tilted,cyc,mul_pow,h]

theorem uniformizes (hn : n ≠ 0) (hj : Rebase T J x) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, J (cyc n p) ∈ U ∧ T (J (cyc n p),p.2) = p.1^n := by
  have h : Tendsto (cyc n) (𝓝 0) (𝓝 0) := by
    simpa only [cyc_zero hn] using (cyc_analytic n).continuousAt.tendsto
  exact h.eventually hj.right

theorem cyc_chart (hn : n ≠ 0) (hj : Rebase T J x) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, J (cyc n p) ∈ U ∧ T (J (cyc n p),p.2) = p.1^n ∧
      (T (J (cyc n p),p.2) = 0 ↔ p.1 = 0) := by
  filter_upwards [uniformizes hn hj] with p hp
  exact ⟨hp.1,hp.2,by rw [hp.2,pow_eq_zero_iff hn]⟩

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
