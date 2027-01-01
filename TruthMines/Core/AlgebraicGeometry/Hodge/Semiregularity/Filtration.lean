module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.SmoothAlgebra
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.FilteredForms

/-!
# The multiplicative Hodge filtration on the smooth exterior algebra
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms

open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] {k p q : ℕ}

local notation "Ω" => SmoothExteriorRing E M
local notation "ins" => DirectSum.of (SmoothForm E M)
local notation "entry" => DirectSum.component ℝ ℕ (SmoothForm E M)

/-- F^q in every cochain degree, including inhomogeneous inputs. -/
def FilteredSum (q : ℕ) (x : Ω) : Prop := ∀ k, InFiltration q (entry k x)

namespace FilteredSum

theorem zero (q : ℕ) : FilteredSum q (0 : Ω) := by
  intro k
  rw [map_zero]
  exact fun _ => Filtered.zero _

theorem add {x y : Ω} (hx : FilteredSum q x) (hy : FilteredSum q y) :
    FilteredSum q (x+y) := by
  intro k
  rw [map_add]
  exact fun z => (hx k z).add (hy k z)

omit [FiniteDimensional ℝ E] in
theorem of_form {a : SmoothForm E M k} (ha : InFiltration q a) :
    FilteredSum q (ins k a) := by
  intro i
  rw [smoothExteriorComponent_of]
  by_cases h : k = i
  · subst i
    simpa using ha
  · rw [dite_eq_right h]
    exact fun _ => Filtered.zero _

omit [FiniteDimensional ℝ E] in
theorem all (x : Ω) : FilteredSum 0 x :=
  fun _ _ _ h => (Nat.not_lt_zero _ h).elim

theorem induction {x : Ω} (hx : FilteredSum q x) {P : Ω → Prop}
    (hz : P 0) (hs : ∀ x y, P x → P y → P (x+y))
    (hp : ∀ k, ∀ a : SmoothForm E M k, InFiltration q a → P (ins k a)) : P x := by
  classical
  rw [← DirectSum.sum_support_of x]
  exact Finset.sum_induction _ _ hs hz (fun i _ => hp i (entry i x) (hx i))

theorem mul {x y : Ω} (hx : FilteredSum p x) (hy : FilteredSum q y) :
    FilteredSum (p+q) (x * y) := by
  refine hx.induction (P := fun z => FilteredSum (p+q) (z * y)) ?_ ?_ ?_
  · rw [zero_mul]; exact zero _
  · intro x y hx hy
    rw [add_mul]; exact hx.add hy
  · intro i a ha
    refine hy.induction (P := fun z => FilteredSum (p+q) (ins i a * z)) ?_ ?_ ?_
    · rw [mul_zero]; exact zero _
    · intro x y hx hy
      rw [mul_add]; exact hx.add hy
    · intro j b hb
      rw [smoothExterior_of_mul]
      exact of_form (ha.wedge hb)

theorem project {x : Ω} (hx : FilteredSum p x) (i : ℤ) :
    FilteredSum p (GradedAlgebra.proj (degree E M) i x) := by
  refine hx.induction (P := fun z => FilteredSum p (GradedAlgebra.proj (degree E M) i z))
    ?_ ?_ ?_
  · rw [map_zero]; exact zero _
  · intro x y hx hy
    rw [map_add]; exact hx.add hy
  · intro k a ha
    rw [GradedAlgebra.proj_apply]
    by_cases h : (k : ℤ) = i
    · subst i
      rw [DirectSum.decompose_of_mem_same _ (of_mem a)]
      exact of_form ha
    · rw [DirectSum.decompose_of_mem_ne _ (of_mem a) h]
      exact zero _

end FilteredSum

variable (E M) [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The differential ideal of forms of holomorphic degree at least q. -/
def filtration (q : ℕ) : (deRham E M).DifferentialIdeal where
  sub := {
    carrier := {x | FilteredSum q x}
    zero_mem' := FilteredSum.zero _
    add_mem' := fun hx hy => FilteredSum.add hx hy
    smul_mem' := fun c {x} hx => by
      rw [smul_eq]
      change FilteredSum q (smoothExteriorConstants c * x)
      simpa only [zero_add] using
        (FilteredSum.all (smoothExteriorConstants (E := E) (M := M) c)).mul hx }
  homogeneous n x hx := FilteredSum.project hx n
  stable x hx := by
    intro k
    change InFiltration q (entry k (smoothExteriorDifferential x))
    cases k with
    | zero =>
      rw [smoothExteriorDifferential_component_zero]
      exact fun _ => Filtered.zero _
    | succ k =>
      rw [smoothExteriorDifferential_component_succ]
      exact (hx k).derivative
  left x y hy := by
    change FilteredSum q (x*y)
    simpa only [zero_add] using (FilteredSum.all x).mul hy
  right x y hy := (FilteredSum.mul hy (FilteredSum.all x))

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms
