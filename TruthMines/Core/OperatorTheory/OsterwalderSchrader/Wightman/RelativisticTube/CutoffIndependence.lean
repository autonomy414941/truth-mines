module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.ComplexMomentum

/-! Exact multiplication and removal of cutoffs equal to one near
individual distributional support constraints, not just near their
intersection. This permits finite products on the full Schwartz space. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function
open scoped Topology BigOperators ContDiff SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem product_temperate {ι : Type*} (s : Finset ι) (g : ι→E→ℂ)
    (hg : ∀ i∈s,HasTemperateGrowth (g i)) :
    HasTemperateGrowth (fun p=>∏ i∈s,g i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasTemperateGrowth.const (E:=E) (1:ℂ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj=>hg j (Finset.mem_insert_of_mem hj))

theorem cutoff_preserves_distribution (D : 𝓢(E,ℂ)→L[ℂ]ℂ) (K : Set E)
    (hD : Distribution.IsVanishingOn D Kᶜ)
    (a : E→ℂ) (ha : HasTemperateGrowth a)
    (hone : ∀ p∈K,a=ᶠ[𝓝 p] fun _=>1) (f : 𝓢(E,ℂ)) :
    D (SchwartzMap.smulLeftCLM ℂ a f)=D f := by
  let g := SchwartzMap.smulLeftCLM ℂ a f-f
  have hg : tsupport (g:E→ℂ)⊆Kᶜ := by
    intro p hp
    by_contra! h
    have hn : p∉tsupport (g:E→ℂ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hone p (not_not.mp h)] with q hq
      simp [g,SchwartzMap.smulLeftCLM_apply_apply ha,hq]
    exact hn hp
  have hz := hD g hg
  simp only [g,map_sub,sub_eq_zero] at hz
  exact hz

theorem product_cutoff_preserves_distribution {ι : Type*}
    (D : 𝓢(E,ℂ)→L[ℂ]ℂ) (s : Finset ι) (K : ι→Set E)
    (g : ι→E→ℂ) (hg : ∀ i∈s,HasTemperateGrowth (g i))
    (hD : ∀ i∈s,Distribution.IsVanishingOn D (K i)ᶜ)
    (hone : ∀ i∈s,∀ p∈K i,g i=ᶠ[𝓝 p] fun _=>1) (f : 𝓢(E,ℂ)) :
    D (SchwartzMap.smulLeftCLM ℂ (fun p=>∏ i∈s,g i p) f)=D f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    congr 1
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply (product_temperate _ _ hg)]
    simp
  | @insert i s hi ih =>
    let a := fun p : E=>∏ j∈s,g j p
    have ha : HasTemperateGrowth a :=
      product_temperate s g fun j hj=>hg j (Finset.mem_insert_of_mem hj)
    have hgi := hg i (Finset.mem_insert_self _ _)
    have he : SchwartzMap.smulLeftCLM ℂ (fun p=>∏ j∈insert i s,g j p) f=
        SchwartzMap.smulLeftCLM ℂ (g i) (SchwartzMap.smulLeftCLM ℂ a f) := by
      ext p
      rw [SchwartzMap.smulLeftCLM_apply_apply (product_temperate _ _ hg),
        SchwartzMap.smulLeftCLM_apply_apply hgi,SchwartzMap.smulLeftCLM_apply_apply ha]
      simp [a,Finset.prod_insert hi,mul_assoc,smul_eq_mul]
    rw [he,cutoff_preserves_distribution D (K i) (hD i (Finset.mem_insert_self _ _))
      (g i) hgi (hone i (Finset.mem_insert_self _ _))]
    exact ih (fun j hj=>hg j (Finset.mem_insert_of_mem hj))
      (fun j hj=>hD j (Finset.mem_insert_of_mem hj)) (fun j hj=>hone j (Finset.mem_insert_of_mem hj))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
