module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Pull
public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRhamCup

/-!
# Functoriality on closed forms and their actual de Rham classes
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}

abbrev ClosedForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ) :=
  ↥(closedForms (E := E) (M := M) k)

abbrev DR (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ) :=
  SmoothDeRhamCohomology (E := E) (M := M) k

local instance closedGroup {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ) :
    AddCommGroup ↥(closedForms (E := E) (M := M) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M k) (closedForms (E := E) (M := M) k)

variable [FiniteDimensional ℝ E]

/-- The actual pullback on closed forms. -/
def closedPull (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (k : ℕ) :
    ClosedForm F N k →ₗ[ℝ] ClosedForm E M k where
  toFun a := ⟨pull hf k a.val, by
    have ha : a.val.exteriorDerivative = 0 := LinearMap.mem_ker.mp a.property
    apply LinearMap.mem_ker.mpr
    rw [SmoothForm.exteriorDerivativeLinear_apply, ← pull_d, ha, map_zero]⟩
  map_add' a b := Subtype.ext (map_add (pull hf k) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (pull hf k) r a.val)

theorem exact_pull (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (k : ℕ) :
    exactForms (E := F) (M := N) k ≤
      Submodule.comap (closedPull hf k) (exactForms (E := E) (M := M) k) := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro a ⟨b,rfl⟩
    exact ⟨pull hf k b, Subtype.ext (pull_d hf b).symm⟩

/-- Pullback in the cohomology of the de Rham complex. -/
def drPull (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (k : ℕ) :
    DR F N k →ₗ[ℝ] DR E M k :=
  Submodule.mapQ _ _ (closedPull hf k) (exact_pull hf k)

theorem drPull_class (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) {k : ℕ} (a : ClosedForm F N k) :
    drPull hf k (deRhamClass a) = deRhamClass (closedPull hf k a) := rfl

variable [FiniteDimensional ℝ F]

theorem closedPull_wedge (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k l : ℕ} (a : ClosedForm F N k) (b : ClosedForm F N l) :
    closedPull hf (k+l) (closedWedge a b) = closedWedge (closedPull hf k a) (closedPull hf l b) :=
  by
    apply Subtype.ext
    change pull hf (k+l) (closedWedge a b).val = _
    rw [closedWedge_val, closedWedge_val]
    exact pull_wedge hf a.val b.val

theorem drPull_cup (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k l : ℕ} (a : DR F N k) (b : DR F N l) :
    drPull hf (k+l) (deRhamCup a b) = deRhamCup (drPull hf k a) (drPull hf l b) := by
  induction a using Submodule.Quotient.induction_on with
  | _ a =>
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
      change drPull hf (k+l) (deRhamCup (deRhamClass a) (deRhamClass b)) =
        deRhamCup (drPull hf k (deRhamClass a)) (drPull hf l (deRhamClass b))
      rw [deRhamCup_class, drPull_class, drPull_class, drPull_class,
        deRhamCup_class, closedPull_wedge]

variable {G P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P] {g : N → P}

theorem pull_comp (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g) {k : ℕ} (a : SmoothForm G P k) :
    pull hf k (pull hg k a) = pull (hg.comp hf) k a := by
  apply SmoothForm.ext
  funext x
  have h := mfderiv_comp x ((hg _).mdifferentiableAt (by simp))
    ((hf _).mdifferentiableAt (by simp))
  change _ = (a.field ((g ∘ f) x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (g ∘ f) x)
  rw [h]
  exact ContinuousAlternatingMap.ext (fun _ => rfl)

theorem drPull_comp (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g) {k : ℕ} (a : DR G P k) :
    drPull hf k (drPull hg k a) = drPull (hg.comp hf) k a := by
  induction a using Submodule.Quotient.induction_on with
  | _ a =>
    exact congrArg deRhamClass (show closedPull hf k (closedPull hg k a) =
        closedPull (hg.comp hf) k a from
      Subtype.ext (pull_comp hf hg a.val))

end

end TruthMines.ElevenTwist
