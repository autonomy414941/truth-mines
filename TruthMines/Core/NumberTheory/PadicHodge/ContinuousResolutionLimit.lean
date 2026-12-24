module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCochainSurjectivity
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousH1LimitNative

/-!
# Continuous functions into the actual inverse-limit coefficient

At every term of the native iterated continuous-function resolution,
the coefficient projection maps identify the limit with compatible
stage functions. The construction takes the genuine inverse-limit
topology at the base, and uses continuity of evaluation and currying
at successive terms. It works also for continuous families.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory TopRep ContRepresentation ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (A : ℕ → Rep k G) (q : ∀ m, A (m+1) ⟶ A m)

abbrev stageResolution (n m : ℕ) := resolutionX (discreteStage A m) n
abbrev limitResolution (n : ℕ) := resolutionX (limitTopRep A q) n

abbrev stageResolutionTransition (n m : ℕ) :=
  resolutionMap (ContinuousMonoidHom.id G) (X := discreteStage A (m+1))
    (Y := discreteStage A m) (stageHom A q m) n

abbrev limitResolutionProjection (n m : ℕ) :=
  resolutionMap (ContinuousMonoidHom.id G) (X := limitTopRep A q)
    (Y := discreteStage A m) (limitTopProjection A q m) n

omit [LocallyCompactSpace G] in
/-- Projection to each stage commutes with the downward transition. -/
theorem limitResolutionProjection_compatible (n : ℕ) (x : limitResolution A q n) (m : ℕ) :
    (stageResolutionTransition A q n m).hom ((limitResolutionProjection A q n (m+1)).hom x) =
      (limitResolutionProjection A q n m).hom x := by
  induction n with
  | zero => exact x.prop m
  | succ n ih =>
      apply ContinuousMap.ext
      intro g
      exact ih (x g)

omit [LocallyCompactSpace G] in
/-- All the projections jointly distinguish terms of the resolution. -/
theorem limitResolutionProjection_joint_injective (n : ℕ) (x y : limitResolution A q n)
    (h : ∀ m, (limitResolutionProjection A q n m).hom x =
      (limitResolutionProjection A q n m).hom y) : x = y := by
  induction n with
  | zero =>
      apply Subtype.ext
      funext m
      exact h m
  | succ n ih =>
      apply ContinuousMap.ext
      intro g
      apply ih
      intro m
      exact congrArg (fun f : stageResolution A n.succ m => f g) (h m)

/-- A continuous compatible family of stage functions has a continuous
lift to the native resolution of the limit. -/
theorem limitResolution_lift_family (n : ℕ) (D : Type) [TopologicalSpace D]
    (f : ∀ m, D → stageResolution A n m) (hf : ∀ m, Continuous (f m))
    (hcompat : ∀ m d, (stageResolutionTransition A q n m).hom (f (m+1) d) = f m d) :
    ∃ v : D → limitResolution A q n, Continuous v ∧
      ∀ m d, (limitResolutionProjection A q n m).hom (v d) = f m d := by
  induction n generalizing D with
  | zero =>
      let v : D → limitResolution A q 0 := fun d => ⟨fun m => f m d, fun m => hcompat m d⟩
      refine ⟨v,?_ ,fun m d => rfl⟩
      change Continuous (fun d : D =>
        (⟨fun m => f m d,fun m => hcompat m d⟩ : coefficientLimit A q))
      exact Continuous.subtype_mk (continuous_pi hf) _
  | succ n ih =>
      let F (m : ℕ) : D × G → stageResolution A n m := fun z => f m z.1 z.2
      have hF (m : ℕ) : Continuous (F m) := continuous_eval.comp
        (((hf m).comp continuous_fst).prodMk continuous_snd)
      have hc (m : ℕ) (z : D × G) :
          (stageResolutionTransition A q n m).hom (F (m+1) z) = F m z :=
        congrArg (fun u : stageResolution A (n+1) m => u z.2) (hcompat m z.1)
      obtain ⟨v,hv,he⟩ := ih (D × G) F hF hc
      let cv : C(D,C(G,limitResolution A q n)) := (⟨v,hv⟩ : C(D × G,limitResolution A q n)).curry
      refine ⟨cv,cv.continuous,fun m d => ?_⟩
      apply ContinuousMap.ext
      intro g
      exact he m (d,g)

end TruthMines.Core.NumberTheory.PadicHodge
