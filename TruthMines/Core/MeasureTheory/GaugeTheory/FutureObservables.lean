module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# The gauge-invariant future observable space on an infinite hypercubic lattice

This construction works for any topological gauge group. It makes no Wilson-specific
assumption and fixes neither the observation channels nor a spatial box.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

variable {G : Type*}

/-- Dependence on the links with base time between `a` and `b`, endpoints included. -/
def DependsOnWindow (a b : ℤ) (F : LinkField G → ℂ) : Prop :=
  ∀ u v, (∀ e : LinkZ4, a ≤ e.1 0 → e.1 0 ≤ b → u e = v e) → F u = F v

/-- Pointwise gauge invariance under arbitrary infinite-lattice site gauge transformations. -/
def GaugeInvariant [Group G] (F : LinkField G → ℂ) : Prop :=
  ∀ g u, F (gaugeTransformZ4 g u) = F u

theorem DependsOnWindow.enlarge {a b a' b' : ℤ} {F : LinkField G → ℂ}
    (h : DependsOnWindow a b F) (ha : a' ≤ a) (hb : b ≤ b') : DependsOnWindow a' b' F :=
  fun u v huv => h u v fun e he he' => huv e (ha.trans he) (he'.trans hb)

theorem DependsOnWindow.translate {a b : ℤ} {F : LinkField G → ℂ}
    (h : DependsOnWindow a b F) (j : ℤ) :
    DependsOnWindow (a+j) (b+j) (fun ω => F (translate j ω)) := by
  intro u v huv
  apply h
  intro e he he'
  change u (timeSite j e.1, e.2) = v (timeSite j e.1, e.2)
  apply huv
  · change a+j ≤ timeSite j e.1 0
    simp [timeSite, he]
  · change timeSite j e.1 0 ≤ b+j
    simp [timeSite, he']

/-- The actual algebraic state domain: continuous gauge-invariant observables of any
bounded positive temporal window, using ordinary continuous-function addition and scaling. -/
def futureObservables (G : Type*) [Group G] [TopologicalSpace G] : Submodule ℂ C(LinkField G, ℂ) where
  carrier := {F | GaugeInvariant F ∧ ∃ b : ℕ, DependsOnWindow 0 b F}
  zero_mem' := ⟨fun _ _ => rfl, 0, fun _ _ _ => rfl⟩
  add_mem' := by
    intro F G hF hG
    obtain ⟨f, hf⟩ := hF.2
    obtain ⟨g, hg⟩ := hG.2
    refine ⟨fun a u => congrArg₂ (·+·) (hF.1 a u) (hG.1 a u), max f g, ?_⟩
    have h1 := hf.enlarge (le_refl (0:ℤ)) (show (f:ℤ) ≤ (max f g:ℕ) by exact_mod_cast le_max_left f g)
    have h2 := hg.enlarge (le_refl (0:ℤ)) (show (g:ℤ) ≤ (max f g:ℕ) by exact_mod_cast le_max_right f g)
    exact fun u v huv => congrArg₂ (·+·) (h1 u v huv) (h2 u v huv)
  smul_mem' := by
    intro c F hF
    obtain ⟨b, hb⟩ := hF.2
    exact ⟨fun g u => congrArg (c • ·) (hF.1 g u),
      b, fun u v huv => congrArg (c • ·) (hb u v huv)⟩

/-- Translation by any nonnegative number of lattice steps, with no wrap-around. -/
def forwardObservable [Group G] [TopologicalSpace G] (n : ℕ) (F : futureObservables G) : futureObservables G := by
  refine ⟨F.val.comp ⟨translate n, continuous_translate n⟩, ?_, ?_⟩
  · intro g u
    change F.val (translate n (gaugeTransformZ4 g u)) = F.val (translate n u)
    rw [translate_gauge, F.property.1]
  · obtain ⟨b, hb⟩ := F.property.2
    refine ⟨b+n, ?_⟩
    exact (hb.translate n).enlarge (by omega) (by exact_mod_cast (le_refl (b+n)))

theorem forwardObservable_apply [Group G] [TopologicalSpace G] (n : ℕ) (F : futureObservables G) (u : LinkField G) :
    (forwardObservable n F).val u = F.val (translate n u) := rfl

/-- Positive-sector states include the constant observable, independently of the law. -/
def vacuumObservable (G : Type*) [Group G] [TopologicalSpace G] : futureObservables G :=
  ⟨1, fun _ _ => rfl, 0, fun _ _ _ => rfl⟩

end TruthMines.Core.MeasureTheory.GaugeTheory
