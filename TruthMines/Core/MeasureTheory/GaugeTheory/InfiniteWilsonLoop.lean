module

public import Mathlib.Logic.Function.DependsOn
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice

/-!
# Rectangular holonomies on `ℤ⁴`

Infinite-volume versions of `straightHolonomy` and `rectangleHolonomy`, with the same
orientation, for any structure group. The holonomy along a straight segment is a continuous
function of finitely many links, and it does not change when a link off the segment does.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

variable {G : Type*} [Group G]

/-- Ordered product of the `n` links in direction `μ` starting at `x`. -/
def straightHolonomyZ4 (ω : LinkField G) (μ : Fin 4) : ℕ → SiteZ4 → G
  | 0, _ => 1
  | n + 1, x => ω (x, μ) * straightHolonomyZ4 ω μ n (shiftSiteZ4 x μ)

/-- Holonomy of the `a × b` rectangle based at `x`, oriented first along `μ` and then
along `ν`. -/
def rectangleHolonomyZ4 (ω : LinkField G) (x : SiteZ4) (μ ν : Fin 4) (a b : ℕ) : G :=
  straightHolonomyZ4 ω μ a x *
    straightHolonomyZ4 ω ν b (Function.update x μ (x μ + a)) *
    (straightHolonomyZ4 ω μ a (Function.update x ν (x ν + b)))⁻¹ *
    (straightHolonomyZ4 ω ν b x)⁻¹

theorem continuous_straightHolonomyZ4 [TopologicalSpace G] [IsTopologicalGroup G] (μ : Fin 4)
    (n : ℕ) (x : SiteZ4) : Continuous fun ω : LinkField G => straightHolonomyZ4 ω μ n x := by
  induction n generalizing x with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_apply (x, μ)).mul (ih _)

theorem exists_dependsOn_straightHolonomyZ4 (μ : Fin 4) (n : ℕ) (x : SiteZ4) :
    ∃ S : Finset LinkZ4, DependsOn (fun ω : LinkField G => straightHolonomyZ4 ω μ n x) S := by
  classical
  induction n generalizing x with
  | zero => exact ⟨∅, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih (shiftSiteZ4 x μ)
    refine ⟨insert (x, μ) S, fun ω η h => ?_⟩
    change ω (x, μ) * _ = η (x, μ) * _
    rw [h _ (by simp)]
    exact congrArg _ (hS fun l hl => h l (by simp [Finset.mem_coe.mp hl]))

/-- A link which is not on the ray from `x` in direction `μ` does not enter the segment. -/
theorem straightHolonomyZ4_update {l : LinkZ4} {μ : Fin 4} {x : SiteZ4}
    (h : l.2 = μ → (∀ κ ≠ μ, l.1 κ = x κ) → l.1 μ < x μ) (ω : LinkField G) (g : G) (n : ℕ) :
    straightHolonomyZ4 (Function.update ω l g) μ n x = straightHolonomyZ4 ω μ n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hne : (x, μ) ≠ l := by
      rintro rfl
      exact lt_irrefl _ (h rfl fun _ _ => rfl)
    rw [straightHolonomyZ4, straightHolonomyZ4, Function.update_of_ne hne, ih]
    intro hl hκ
    have := h hl fun κ hne => (hκ κ hne).trans (by simp [shiftSiteZ4, hne])
    simp only [shiftSiteZ4, Function.update_self]
    omega

end TruthMines.Core.MeasureTheory.GaugeTheory
