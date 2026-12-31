module

public import TruthMines.Results.PopulationTrace.Model

/-!
# Nonnegative support reduction preserving a finite family of linear statistics
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {I J : Type} [Fintype J]

/-- A signed direction in the kernel with at least one negative component. -/
lemma direction_exists (T : Finset I) (F : J → I → ℝ) (ht : Fintype.card J < T.card) :
    ∃ d : I → ℝ, (∃ x ∈ T, d x < 0) ∧ ∀ j, ∑ x ∈ T, d x * F j x = 0 := by
  classical
  let L : (T → ℝ) →ₗ[ℝ] (J → ℝ) := {
    toFun := fun d j => ∑ x : T, d x * F j x
    map_add' := fun a b => by
      funext j
      simp only [Pi.add_apply,add_mul,sum_add_distrib]
    map_smul' := fun r a => by
      funext j
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum] }
  have hn : ¬ Function.Injective L := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi ℝ,Module.finrank_pi ℝ,Fintype.card_coe] at hh
    exact ht.not_ge hh
  obtain ⟨a,b,he,hne⟩ : ∃ a b, L a = L b ∧ a ≠ b := by
    by_contra! h
    exact hn fun _ _ he => h _ _ he
  obtain ⟨x,hx⟩ : ∃ x, a x ≠ b x := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨v,hv,hv'⟩ : ∃ v : T → ℝ, v x < 0 ∧ L v = 0 := by
    rcases hx.lt_or_gt with h|h
    · exact ⟨a-b,sub_neg.mpr h,by rw [map_sub,he,sub_self]⟩
    exact ⟨b-a,sub_neg.mpr h,by rw [map_sub,he,sub_self]⟩
  let d : I → ℝ := fun u => if h : u ∈ T then v ⟨u,h⟩ else 0
  refine ⟨d,⟨x,x.property,by simpa [d,x.property] using hv⟩,fun j => ?_⟩
  rw [← sum_coe_sort T]
  have h : (∑ u : T, v u * F j u) = 0 := congrFun hv' j
  simpa only [d,dite_eq_left (Subtype.property _)] using h

/-- Eliminate an atom at a time, retaining nonnegativity and all moments. -/
lemma compress (T : Finset I) (F : J → I → ℝ) (w : I → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x) :
    ∃ (V : Finset I) (v : I → ℝ), V ⊆ T ∧ V.card ≤ Fintype.card J ∧
      (∀ x ∈ V, 0 ≤ v x) ∧ ∀ j, ∑ x ∈ V, v x * F j x = ∑ x ∈ T, w x * F j x := by
  classical
  induction T using Finset.strongInductionOn generalizing w with
  | _ T ih =>
    rcases le_or_gt T.card (Fintype.card J) with ht|ht
    · exact ⟨T,w,Subset.rfl,ht,hw,fun _ => rfl⟩
    obtain ⟨d,⟨x,hx,hdx⟩,hd⟩ := direction_exists T F ht
    let N := T.filter fun y => d y < 0
    obtain ⟨a,ha,hm⟩ := exists_min_image N (fun y => w y / (-d y))
      ⟨x,mem_filter.mpr ⟨hx,hdx⟩⟩
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    let t := w a / (-d a)
    have ht' : 0 ≤ t := div_nonneg (hw a ha') (neg_nonneg.mpr ha''.le)
    let u := fun y => w y + t * d y
    have hu : u a = 0 := by
      have hh : t * (-d a) = w a := div_mul_cancel₀ _ (neg_pos.mpr ha'').ne'
      unfold u
      linarith
    have hu' (y : I) (hy : y ∈ T.erase a) : 0 ≤ u y := by
      have hy' := (mem_erase.mp hy).2
      rcases le_or_gt 0 (d y) with hd'|hd'
      · exact add_nonneg (hw y hy') (mul_nonneg ht' hd')
      have h : t * (-d y) ≤ w y :=
        (le_div_iff₀ (neg_pos.mpr hd')).mp (hm y (mem_filter.mpr ⟨hy',hd'⟩))
      unfold u
      linarith
    obtain ⟨V,v,hv,hc,hv',he⟩ := ih _ (erase_ssubset ha') u hu'
    refine ⟨V,v,hv.trans (erase_subset _ _),hc,hv',fun j => ?_⟩
    rw [he,sum_erase_eq_sub ha',hu,zero_mul,sub_zero]
    simp only [u,add_mul,mul_assoc,sum_add_distrib,← mul_sum,hd,mul_zero,add_zero]

end

end TruthMines.Results.PopulationTrace
