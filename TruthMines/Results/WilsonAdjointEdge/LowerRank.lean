module
public import TruthMines.Results.WilsonAdjointEdge.Disjoint
public import TruthMines.Results.WilsonAdjointEdge.Variational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Each successful window in a fixed separated packing contributes one dimension. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid} {A : Finset (Vertex L)} {U : Config L} {E : ℝ}

theorem Separate.lower_rank (h : Separate (halo s) A)
    (ht : ∀ i ∈ A, ∃ v : Field L, Supported (window i s) v ∧ mass v = 1 ∧ energy U v ≤ E) :
    A.card ≤ count U E := by
  choose v hv hm he using (fun i : ↥A => ht i.val i.property)
  let T : (↥A → ℝ) →ₗ[ℝ] Field L :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by intro c d; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro a c; simp [mul_smul,Finset.smul_sum] }
  have hs (c : ↥A → ℝ) (i : ↥A) : Supported (window i.val s) (c i • v i) :=
    fun x hx => by rw [Pi.smul_apply,hv i x hx,smul_zero]
  have hm' (c : ↥A → ℝ) : mass (T c) = ∑ i, (c i)^2 := by
    change mass (∑ i, c i • v i) = _
    rw [h.mass_add (v := fun i => c i • v i) (hs c)]
    simp only [mass_smul,hm,mul_one]
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    have hh := hm' c
    rw [hc,mass_zero] at hh
    funext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sq_nonneg (c j))).mp hh.symm i (Finset.mem_univ _))
  apply count_lower
  refine ⟨T.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_coe]
  · rintro _ ⟨c,rfl⟩
    rw [hm',Finset.mul_sum]
    change energy U (∑ i, c i • v i) ≤ _
    rw [h.energy_add (v := fun i => c i • v i) (hs c)]
    apply Finset.sum_le_sum
    intro i _
    rw [energy_smul,mul_comm E]
    exact mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
