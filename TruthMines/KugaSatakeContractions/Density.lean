module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Descent of conjugations

An invertible real linear combination of the prescribed maps need not be
rational. Its conjugation action nevertheless lies in every real subspace
containing the conjugations by invertible rational linear combinations.
Only the action is descended. There is no rationality hypothesis on the
original isomorphism.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS.Descent

open Filter Topology

variable {E F X : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup X] [Module ℝ X]

/-- Simultaneous conjugation on the entire family of endomorphisms. -/
def conjugates (A : X →ₗ[ℝ] Module.End ℝ F) (g : E ≃ₗ[ℝ] F) :
    X →ₗ[ℝ] Module.End ℝ E :=
  (A.compl₂ g.toLinearMap).compr₂ g.symm.toLinearMap

theorem conjugates_apply (A : X →ₗ[ℝ] Module.End ℝ F) (g : E ≃ₗ[ℝ] F) (x : X) (c : E) :
    conjugates A g x c = g.symm (A x (g c)) := rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ X]

/-- Take an ordinary real limit inside the finite-dimensional subspace of
families. We only need continuity of inversion at the given equivalence. -/
theorem conjugates_mem {ι : Type*} (S : Submodule ℝ (X →ₗ[ℝ] Module.End ℝ E))
    (A : X →ₗ[ℝ] Module.End ℝ F) (g : E ≃ₗ[ℝ] F) (s : Finset ι)
    (u : ι → E →ₗ[ℝ] F) (b : ι → ℝ) (h : ∑ i ∈ s, b i • u i = g.toLinearMap)
    (hr : ∀ (a : ι → ℚ) (e : E ≃ₗ[ℝ] F), ∑ i ∈ s, (a i : ℝ) • u i = e.toLinearMap →
      conjugates A e ∈ S) : conjugates A g ∈ S := by
  let p := (Module.finBasis ℝ E).equivFun
  let q := (Module.finBasis ℝ F).equivFun
  let := NormedAddCommGroup.induced E _ p p.injective
  let := NormedSpace.induced ℝ E _ p
  let := NormedAddCommGroup.induced F _ q q.injective
  let := NormedSpace.induced ℝ F _ q
  let := FiniteDimensional.complete ℝ E
  let ev : (X →ₗ[ℝ] Module.End ℝ E) →ₗ[ℝ] (X → E → E) :=
    ⟨⟨fun f x c => f x c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hev : Function.Injective ev := by
    intro f f' hff
    exact LinearMap.ext fun x => LinearMap.ext fun c => congrFun (congrFun hff x) c
  let := Module.Finite.map S ev
  let B : (ι → ℝ) → E →L[ℝ] F := fun t => ∑ i ∈ s, t i • LinearMap.toContinuousLinearMap (u i)
  have hB (t : ι → ℝ) :
      B t = LinearMap.toContinuousLinearMap (∑ i ∈ s, t i • u i) := by
    simp only [map_sum, map_smul, B]
  have hcont : Continuous B := by unfold B; fun_prop
  let G := g.toContinuousLinearEquiv
  have hb : B b = (G : E →L[ℝ] F) := by rw [hB, h]; rfl
  let C : (E →L[ℝ] F) → X → E → E := fun L x c => L.inverse (A x (L c))
  have hc : ContinuousAt C (G : E →L[ℝ] F) := by
    refine continuousAt_pi.mpr fun x => continuousAt_pi.mpr fun c => ?_
    exact (contDiffAt_map_inverse (n := 0) G).continuousAt.clm_apply
      ((A x).continuous_of_finiteDimensional.continuousAt.comp
        (continuousAt_id.clm_apply continuousAt_const))
  have he (e : E ≃L[ℝ] F) : C (e : E →L[ℝ] F) = ev (conjugates A e.toLinearEquiv) := by
    unfold C
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  let cast : (ι → ℚ) → ι → ℝ := fun a i => a i
  have hd : DenseRange cast := DenseRange.piMap (f := fun _ : ι => (Rat.cast : ℚ → ℝ))
    fun _ => Rat.denseRange_cast
  have close : (G : E →L[ℝ] F) ∈ closure (Set.range (B ∘ cast)) := by
    rw [← hb]
    exact Set.MapsTo.closure (f := B) (s := Set.range cast)
      (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩) hcont (hd b)
  have inv : (G : E →L[ℝ] F).IsInvertible := ⟨G, rfl⟩
  have freq : ∃ᶠ L in 𝓝 (G : E →L[ℝ] F), C L ∈ S.map ev := by
    refine ((mem_closure_iff_frequently.mp close).and_eventually inv.eventually_nhds).mono ?_
    rintro _ ⟨⟨a, rfl⟩, e, heq⟩
    rw [← heq, he]
    refine Submodule.mem_map.mpr ⟨_, hr a e.toLinearEquiv ?_, rfl⟩
    apply LinearMap.toContinuousLinearMap.injective
    exact (hB (cast a)).symm.trans heq.symm
  have hm := (S.map ev).closed_of_finiteDimensional.mem_of_frequently_of_tendsto freq hc
  change C (G : E →L[ℝ] F) ∈ S.map ev at hm
  rw [he] at hm
  obtain ⟨z, hz, hez⟩ := Submodule.mem_map.mp hm
  exact hev hez ▸ hz

end KS.Descent

end TruthMines.KugaSatakeContractions
