module

public import TruthMines.Core.Geometry.Lorentzian.NormalCausality.Characterization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Actual Lorentzian length of native smooth pieces and their concatenations

A causal path with retained witnesses is exactly a finite concatenation of
the existing smooth causal pieces in the region. Its length is the sum
of the proper-time interval integrals of the true tangent velocities.
No independently specified coordinate length or curve model is introduced.
-/

@[expose] public noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : LorentzianMetric I M}

/-- The native proper time of a smooth causal piece, calculated from its
actual Lorentzian tangent norm. -/
def SmoothCurvePiece.properTime {p q : M} (c : SmoothCurvePiece I p q)
    (G : LorentzianMetric I M) : ℝ :=
  ∫ t in c.start..c.finish, Real.sqrt (-G.form (c.curve t)
    (curveVelocity (I := I) c.curve t) (curveVelocity (I := I) c.curve t))

namespace TimeOrientation

variable (T : TimeOrientation G)

/-- The witness-retaining version of the existing relative causal relation:
the trivial path in the region, or the finite concatenation of genuine
native causal pieces, with all their images contained in the region. -/
inductive CausalChainWithin (U : Set M) : M → M → Type _ where
  | nil (p : M) (hp : p ∈ U) : CausalChainWithin U p p
  | snoc {p q r : M} (prev : CausalChainWithin U p q)
      (c : SmoothCurvePiece I q r) (causal : c.IsFutureCausal T)
      (inside : MapsTo c.curve (Icc c.start c.finish) U) : CausalChainWithin U p r

namespace CausalChainWithin

variable {T} {U : Set M}

/-- Sum of the proper times of all the actual pieces. -/
def length : {p q : M} → T.CausalChainWithin U p q → ℝ
  | _,_,nil _ _ => 0
  | _,_,snoc prev c _ _ => length prev+c.properTime G

/-- The entire image, including endpoints and all genuine intermediate
curve values. -/
def image : {p q : M} → T.CausalChainWithin U p q → Set M
  | p,_,nil _ _ => {p}
  | _,_,snoc prev c _ _ => image prev ∪ c.curve '' Icc c.start c.finish

theorem finish_mem {p q : M} (P : T.CausalChainWithin U p q) : q ∈ P.image := by
  induction P with
  | nil hp => simp [image]
  | snoc prev c hc hi ih =>
    simp only [image]
    exact Or.inr ⟨c.finish,⟨c.ordered.le,le_rfl⟩,c.finish_eq⟩

theorem image_subset {p q : M} (P : T.CausalChainWithin U p q) : P.image ⊆ U := by
  induction P with
  | nil hp => simpa [image] using hp
  | snoc prev c hc hi ih =>
    simp only [image]
    exact union_subset ih hi.image_subset

/-- Forgetting the actual chain witnesses yields precisely the established
relative causal relation. -/
theorem causalWithin {p q : M} (P : T.CausalChainWithin U p q) :
    T.CausalWithin U p q := by
  induction P with
  | nil hp => exact ⟨hp,Relation.ReflTransGen.refl⟩
  | snoc prev c hc hi ih =>
    exact ⟨ih.1,Relation.ReflTransGen.tail ih.2 ⟨c,hc,hi⟩⟩

theorem _root_.TruthMines.Core.Geometry.Lorentzian.TimeOrientation.causalWithin_iff_nonempty_chain
    {p q : M} : T.CausalWithin U p q ↔ Nonempty (T.CausalChainWithin U p q) := by
  constructor
  · rintro ⟨hp,h⟩
    induction h with
    | refl => exact ⟨nil p hp⟩
    | tail _ h ih =>
      obtain ⟨prev⟩ := ih
      obtain ⟨c,hc,hi⟩ := h
      exact ⟨snoc prev c hc hi⟩
  · rintro ⟨P⟩
    exact P.causalWithin

end CausalChainWithin
end TimeOrientation
end TruthMines.Core.Geometry.Lorentzian
