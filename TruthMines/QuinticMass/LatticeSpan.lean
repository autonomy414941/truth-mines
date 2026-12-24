module

public import TruthMines.QuinticMass.Divisors

/-!
# Extending the coefficient identities off the integral lattice
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

theorem vanish_linear (f : V → ℝ) (add : ∀ x y, f (x+y) = f x + f y)
    (scale : ∀ (c : ℝ) x, f (c • x) = c * f x) (h : ∀ x ∈ L, f x = 0) (x : V) :
    f x = 0 := by
  have hx : x ∈ Submodule.span ℝ (L : Set V) := by
    rw [IsZLattice.span_top]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ => f y = 0) h (h 0 L.zero_mem) ?_ ?_ hx
  · intro y z _ _ hy hz
    rw [add,hy,hz,add_zero]
  · intro c y _ hy
    rw [scale,hy,mul_zero]

theorem vanish_skew (f : V → V → ℝ) (add : ∀ x y z, f (x+y) z = f x z + f y z)
    (scale : ∀ (c : ℝ) x y, f (c • x) y = c * f x y)
    (skew : ∀ x y, f y x = -f x y)
    (h : ∀ x ∈ L, ∀ y ∈ L, f x y = 0) (x y : V) : f x y = 0 := by
  refine vanish_linear L (fun z => f z y) (fun u v => add u v y) (fun c u => scale c u y) ?_ x
  intro u hu
  rw [skew]
  have e : f y u = 0 := vanish_linear L (fun z => f z u) (fun p q => add p q u)
    (fun c p => scale c p u) (fun z hz => h z hz u hu) y
  rw [e,neg_zero]

end

end TruthMines.QuinticMass
