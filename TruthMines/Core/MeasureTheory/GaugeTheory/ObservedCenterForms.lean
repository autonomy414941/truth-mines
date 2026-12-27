module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedClip
import Mathlib.Tactic

/-!
# Centering and observing in either order

All statements concern a single joint space. A test map that
preserves means and constants commutes with centering. For the
weak kernel identity it suffices that the image tests are fixed
when they are sections of the centered output.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def fluct (f : C(X, ℝ)) := f - dot μ 1 f • (1 : C(X, ℝ))

theorem act_diff (K : Form X) (f g : C(X, ℝ)) :
    act μ K (f-g) = act μ K f - act μ K g := by
  ext x
  simp only [act_apply, ContinuousMap.sub_apply, mul_sub]
  exact integral_sub (finite (by fun_prop)) (finite (by fun_prop))

theorem energy_fluct {K : Form X} (h : Sym K) (f : C(X, ℝ)) :
    energy μ (center μ K) f = energy μ K (fluct μ f) := by
  rw [center_energy, evaluate, evaluate μ K 1, evaluate, fluct, act_diff, act_smul,
    dot_comm μ (_ - _), dot_sub, dot_smul, dot_comm μ _ (_ - _), dot_sub, dot_smul,
    dot_comm μ _ (_ - _), dot_sub, dot_smul, transpose μ h 1,
    dot_comm μ (act μ K 1) f, dot_comm μ 1 f, transpose μ h 1 f, dot_comm μ (act μ K 1) f]
  ring

structure Average (Q : C(X, ℝ) → C(X, ℝ)) (A B : Form X) : Prop where
  weak : Projection μ Q A B
  constants : Q 1 = 1
  commute : ∀ f, Q (fluct μ f) = fluct μ (Q f)
  visible : ∀ x, Q (sectionAt (center μ B) x) = sectionAt (center μ B) x

variable {μ} {Q : C(X, ℝ) → C(X, ℝ)} {A B S T : Form X}

theorem Average.centered (p : Average μ Q A B) (ha : Sym A) (hb : Sym B) :
    Projection μ Q (center μ A) (center μ B) := by
  refine ⟨?_,p.visible⟩
  intro f
  rw [energy_fluct μ hb, p.weak.form, p.commute, energy_fluct μ ha]

theorem Positive.centered (h : Positive μ A) (ha : Sym A) :
    Positive μ (center μ A) := by
  intro f
  rw [energy_fluct μ ha]
  exact h _

theorem center_order (h : Positive μ (A-T)) (ha : Sym A) (ht : Sym T) :
    Positive μ (center μ A - center μ T) := by
  intro f
  rw [energy_sub, energy_fluct μ ha, energy_fluct μ ht, ← energy_sub]
  exact h _

theorem Average.channel (p : Average μ Q A B) (q : Average μ Q T S)
    (ha : Sym A) (ht : Sym T) (hb : Sym B) (hs : Sym S)
    (hp : Positive μ A) (hd : Positive μ (A-T)) :
    Channel μ Q (center μ A) (center μ T) (center μ B) (center μ S) :=
  ⟨hp.centered ha, center_order hd ha ht, center_sym μ ha,
    p.centered ha hb, q.centered ht hs, center_sym μ hb, center_sym μ hs⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
