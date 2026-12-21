module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickSampling
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeCyclic
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # A single analytic orbit from the existing physical cyclic spectral theorem -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open Set ComplexTime CyclicSpectrum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H

/-- One bounded analytic Hilbert-valued orbit is uniquely determined by its
positive-time samples, including its strongly continuous boundary. -/
theorem vectors_eq_on_closed {f g : ℂ → H} (hf : DifferentiableOn ℂ f openHalf)
    (hg : DifferentiableOn ℂ g openHalf) (hfc : ContinuousOn f closedHalf)
    (hgc : ContinuousOn g closedHalf) {C D : ℝ}
    (hF : ∀ z ∈ openHalf, ‖f z‖ ≤ C) (hG : ∀ z ∈ openHalf, ‖g z‖ ≤ D)
    (hs : ∀ n : ℕ, 0 < n → f n = g n) : EqOn f g closedHalf := by
  have he : EqOn f g openHalf := by
    intro z hz
    apply ext_inner_left ℂ
    intro y
    let L := innerSL ℂ y
    have hd : DifferentiableOn ℂ (fun w => L (f w-g w)) openHalf :=
      L.differentiable.comp_differentiableOn (hf.sub hg)
    have hb (w) (hw : w ∈ openHalf) : ‖L (f w-g w)‖ ≤ ‖L‖*(C+D) :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hF w hw) (hG w hw))) (norm_nonneg _))
    have hs' (n : ℕ) (hn : 0 < n) : L (f n - g n) = 0 := by rw [hs n hn,sub_self,map_zero]
    have h := bounded_holomorphic_zero_of_natural_samples hd hb hs' hz
    change L (f z-g z) = 0 at h
    rw [map_sub,sub_eq_zero] at h
    exact h
  exact he.of_subset_closure hfc hgc (fun z h => show 0 ≤ z.re from le_of_lt (show 0 < z.re from h))
    (by rw [show closure openHalf = closedHalf from Complex.closure_setOfPred_lt_re 0])

/-- The original cyclic construction gives one bounded strongly continuous
trajectory. No compatibility between different cyclic subspaces is assumed. -/
structure IsOrbit (T : Op) (x : H) (F : ℂ → H) : Prop where
  hol : DifferentiableOn ℂ F openHalf
  continuous : ContinuousOn F closedHalf
  bound : ∀ z ∈ closedHalf, ‖F z‖ ≤ ‖x‖
  sample : ∀ n : ℕ, F ((n+1:ℕ):ℂ) = (T^(n+1)) x

variable [CompleteSpace H]

omit [CompleteSpace H] in
private theorem self_mem_cyclic (T : Op) (x : H) : x ∈ timeCyclicSubspace T x := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨0,by simp⟩

theorem exists_orbit (T : Op) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H) :
    ∃ F : ℂ → H, IsOrbit T x F ∧ (F 0 = 0 ↔ T x = 0) := by
  let S := timeCyclicSubspace T x
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : S := ⟨x,self_mem_cyclic T x⟩
  have ex := cyclic_continuation T hT hn x
  refine Exists.elim ex ?_
  intro J hJ
  obtain ⟨B,_,_,hB,hs,hk,_⟩ := hJ
  let E : (S →L[ℂ] S) →L[ℂ] H := S.subtypeL.comp (ContinuousLinearMap.apply ℂ S e)
  let F := fun z => E (B z)
  refine ⟨F,⟨E.differentiable.comp_differentiableOn hB.2.2.2.1,?_,?_,?_⟩,?_⟩
  · exact S.subtypeL.continuous.comp_continuousOn (hB.2.2.2.2.1 e)
  · intro z hz
    calc
      ‖F z‖ = ‖B z e‖ := rfl
      _ ≤ ‖B z‖*‖e‖ := (B z).le_opNorm e
      _ ≤ ‖e‖ := mul_le_of_le_one_left (norm_nonneg _) (hB.1 z hz)
  · intro n
    exact hs n e
  · change ((B 0 e : S) : H) = ((0:S):H) ↔ T x = 0
    rw [Subtype.coe_inj]
    exact hk e

/-- A chosen orbit is used only through its intrinsic bounds and discrete
samples. Carlson uniqueness will force compatibility for non-cyclic insertions. -/
def orbit (T : Op) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H) : ℂ → H :=
  Classical.choose (exists_orbit T hT hn x)

theorem orbit_spec (T : Op) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H) :
    IsOrbit T x (orbit T hT hn x) ∧ (orbit T hT hn x 0 = 0 ↔ T x = 0) :=
  Classical.choose_spec (exists_orbit T hT hn x)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
