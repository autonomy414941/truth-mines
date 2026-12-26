module

public import TruthMines.Results.Cobham.Thresholds
public import TruthMines.Core.LinearAlgebra.GreedyBasis

/-!
# Width of a dependency

If every interval of length d indexes an independent subfamily,
the two extremal basis weights differ by at least d times the
nullity. At each cut, the whole interval lies in the intersection
of two spans. Counting ranks and then summing over cuts gives the bound.
-/

public section
noncomputable section

namespace TruthMines.LowComplexityNumbers

open Module Finset Cobham
open scoped Classical

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [Fintype J]

theorem width_gain (v : I → V) (w : I → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hc : Fintype.card J = finrank K (Submodule.span K (Set.range v)))
    (hw : ∀ r : ℝ, LinearIndependent K
      (fun i : {i // w i - d ≤ r ∧ r < w i} => v i)) :
    ∃ f g : J → I, LinearIndependent K (v ∘ f) ∧ LinearIndependent K (v ∘ g) ∧
      (Fintype.card I - (Fintype.card J : ℝ)) * d ≤ (∑ j, w (f j)) - ∑ j, w (g j) := by
  obtain ⟨f,hf,hf'⟩ := Core.greedy_basis v (fun i => -w i) hc
  obtain ⟨g,hg,hg'⟩ := Core.greedy_basis v w hc
  refine ⟨f,g,hf,hg,?_⟩
  suffices ∀ r, below (w ∘ f) r + #{i | w i - d ≤ r ∧ r < w i} ≤
      below (fun j => w (g j) - d) r by
    have h := total_gain 1 (fun j => w (g j) - d) (w ∘ f) w d 0
      (fun r => by simpa only [one_mul,sub_zero] using this r)
    simp only [one_mul,Nat.cast_one,sub_zero,Function.comp_apply,sum_sub_distrib,
      sum_const,card_univ,nsmul_eq_mul] at h
    linarith
  intro r
  let L := {j // w (g j) - d ≤ r}
  let H := {j // r < w (f j)}
  let M := {i // w i - d ≤ r ∧ r < w i}
  let X := Submodule.span K (Set.range fun j : L => v (g j))
  let Y := Submodule.span K (Set.range fun j : H => v (f j))
  have : Module.Finite K X := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Finite K Y := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hx (i) (hi : w i - d ≤ r) : v i ∈ X := by
    refine Submodule.span_mono ?_ (hg' (r+d) i (sub_le_iff_le_add.mp hi))
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j,sub_le_iff_le_add.mpr j.property⟩,rfl⟩
  have hy (i) (hi : r < w i) : v i ∈ Y := by
    refine Submodule.span_mono ?_ (hf' (-w i) i le_rfl)
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j,hi.trans_le (neg_le_neg_iff.mp j.property)⟩,rfl⟩
  have hsup : Submodule.span K (Set.range v) ≤ X ⊔ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases le_or_gt (w i) r with h|h
    · exact Submodule.mem_sup_left (hx i ((sub_le_self _ hd).trans h))
    · exact Submodule.mem_sup_right (hy i h)
  have hinf : Submodule.span K (Set.range fun i : M => v i) ≤ X ⊓ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨hx i i.property.1,hy i i.property.2⟩
  have h : Fintype.card J + Fintype.card M ≤ Fintype.card L + Fintype.card H := by
    have hh := Nat.add_le_add (Submodule.finrank_mono hsup) (Submodule.finrank_mono hinf)
    rw [← hc,finrank_span_eq_card (hw r),Submodule.finrank_sup_add_finrank_inf_eq] at hh
    exact hh.trans (Nat.add_le_add (finrank_range_le_card _) (finrank_range_le_card _))
  have h' := card_filter_add_card_filter_not (s := univ) (fun j => w (f j) ≤ r)
  simp only [L,H,M,Fintype.card_subtype] at h
  simp only [card_univ,not_le] at h'
  simp only [below,Function.comp_apply]
  omega

end TruthMines.LowComplexityNumbers
