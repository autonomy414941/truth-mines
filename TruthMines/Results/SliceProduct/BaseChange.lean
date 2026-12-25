module

public import TruthMines.Results.SliceProduct.Projections

/-! Test vanishing on a spanning family.
In the reverse direction, finitely many basis entries define a cover. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module Core.Algebra.SliceRank
open Core.Algebra.TensorStrength (embed entries descend)
noncomputable section

variable {K L E I S : Type} [Field K] [Field L] [Field E] [Algebra K L] [Fintype I]
  [Fintype S] [DecidableEq S]

theorem map_form (T : (S → I) → K) (x : S → I → K) :
    form (change L T) (fun i => embed L (x i)) = algebraMap K L (form T x) := by
  simp [form,change,embed]

theorem span_zero (T : (S → I) → L)
    (V : S → Type) [∀ i, Fintype (V i)] (v : ∀ i, V i → I → L)
    (hv : ∀ f : ∀ i, V i, form T (fun i => v i (f i)) = 0) :
    Vanishes T (fun i => Submodule.span L (Set.range (v i))) := by
  intro x hx
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun L).mp (hx i)
  have he (i) (a : I) : x i a = ∑ j, c i j * v i j a := by
    simpa [Finset.sum_apply] using (congrFun (hc i) a).symm
  unfold form
  simp only [he,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  have hh := hv f
  refine Eq.trans ?_ (show (∏ i, c i (f i)) * form T
      (fun i => v i (f i)) = 0 by rw [hh,mul_zero])
  rw [form,mul_sum]
  exact sum_congr rfl fun j _ => by rw [prod_mul_distrib,mul_left_comm]

variable [Nonempty S] [Algebra K E]

theorem descend_table (T : (S → I) → K) (U : Box S I E) (hu : Vanishes (change E T) U)
    (g : L →ₐ[K] E) (hg : ∀ i, entries (U i) ⊆ Set.range g) :
    sliceRank (change L T) ≤ cost U := by
  let : Algebra L E := g.toRingHom.toAlgebra
  choose V hv he using fun i => descend (K := L) (U i) (hg i)
  refine sliceRank_le ⟨V,fun x hx => ?_,le_of_eq (sum_congr rfl fun i _ => hv i)⟩
  apply (algebraMap L E).injective
  have hh : change E (change L T) = change E T := funext fun j => g.commutes (T j)
  rw [← map_form,hh,map_zero]
  exact hu _ (fun i => he i _ (hx i))

end
end TruthMines.Results.SliceProduct
