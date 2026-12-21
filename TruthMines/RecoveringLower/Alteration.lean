module

public import TruthMines.Core.InformationTheory.DyadicLog
public import Mathlib.Data.Fintype.BigOperators

/-!
# Deleting nonempty edges after independent sampling
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

variable {A : Type} [Fintype A]

def charge (p : ℝ) (E : Finset (Finset A)) : ℝ :=
  ∑ e ∈ E, p^e.card

omit [Fintype A] in
theorem charge_union [DecidableEq A] {p : ℝ} (hp : 0 ≤ p) (E F : Finset (Finset A)) :
    charge p (E ∪ F) ≤ charge p E + charge p F := by
  unfold charge
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ by positivity)

private def coins (p : ℝ) (f : A → Bool) : ℝ :=
  ∏ a, if f a then p else 1-p

private def drawn (f : A → Bool) : Finset A := univ.filter (fun a ↦ f a)

private theorem prob (p : ℝ) (s : Finset A) :
    (∑ f : A → Bool, if s ⊆ drawn f then coins p f else 0) = p^s.card := by
  let g (a : A) (b : Bool) : ℝ := if b then p else if a ∈ s then 0 else 1-p
  have he (f : A → Bool) : (if s ⊆ drawn f then coins p f else 0) = ∏ a, g a (f a) := by
    split
    next h =>
      apply prod_congr rfl
      intro a _
      by_cases ha : a ∈ s
      · simp [g,(mem_filter.mp (h ha)).2]
      simp [g,ha]
    next h =>
      obtain ⟨a,ha,hn⟩ := not_subset.mp h
      simp [drawn] at hn
      exact (prod_eq_zero (mem_univ a) (by simp [g,ha,hn] : g a (f a) = 0)).symm
  have hg (a : A) : (∑ b, g a b) = if a ∈ s then p else 1 := by
    by_cases ha : a ∈ s <;> simp [g,ha]
  simp_rw [he]
  rw [← Fintype.prod_sum g]
  simp_rw [hg]
  rw [← prod_filter]
  simp

omit [Fintype A] in
private theorem remove_edges (E : Finset (Finset A)) (h : ∀ e ∈ E, e.Nonempty)
    (S : Finset A) : ∃ T ⊆ S, (∀ e ∈ E, ¬ e ⊆ T) ∧ S.card ≤ T.card + E.card := by
  induction E using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | @insert e E he ih =>
    obtain ⟨T,ht,hf,hc⟩ := ih (fun u hu ↦ h u (mem_insert_of_mem hu))
    obtain ⟨a,ha⟩ := h e (mem_insert_self ..)
    refine ⟨T.erase a,(erase_subset _ _).trans ht,?_,?_⟩
    · intro u hu hsub
      rcases mem_insert.mp hu with rfl | hu
      · exact notMem_erase a T (hsub ha)
      exact hf u hu (hsub.trans (erase_subset _ _))
    rw [card_insert_of_notMem he]
    by_cases ha' : a ∈ T
    · rw [card_erase_of_mem ha']
      omega
    rw [erase_eq_of_notMem ha']
    omega

private theorem expected {I : Type} (p : ℝ) (s : Finset I) (e : I → Finset A) :
    (∑ f : A → Bool, coins p f * ((s.filter (fun i ↦ e i ⊆ drawn f)).card : ℝ)) =
    ∑ i ∈ s, p^(e i).card := by
  simp_rw [← sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ prob p (e i)

/-- Keep each vertex independently with probability p, then remove a
vertex of every edge contained in the sample. -/
theorem alteration (V : Finset A) (E : Finset (Finset A)) (h : ∀ e ∈ E, e.Nonempty)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ T ⊆ V, (∀ e ∈ E, ¬ e ⊆ T) ∧ (V.card : ℝ)*p ≤ T.card + charge p E := by
  let v (f : A → Bool) := V.filter (fun i ↦ ({i} : Finset A) ⊆ drawn f)
  let e (f : A → Bool) := E.filter (fun s ↦ s ⊆ drawn f)
  have he : (∑ f, coins p f * ((e f).card : ℝ)) = charge p E :=
    expected p E id
  have hv : (∑ f, coins p f * ((v f).card : ℝ)) = (V.card : ℝ)*p := by
    simpa [v] using expected p V (fun i ↦ {i})
  have h1 : (∑ f : A → Bool, coins p f) = 1 := by
    simpa using prob p (∅ : Finset A)
  have hs : (∑ f, coins p f * ((V.card : ℝ)*p + (e f).card)) ≤
      ∑ f, coins p f * ((v f).card + charge p E) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,he,hv,h1,one_mul,le_refl]
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty hs
  have hc : 0 < coins p f := prod_pos fun _ _ ↦ by
    split
    · exact hp
    exact sub_pos.mpr hp'
  have hg := le_of_mul_le_mul_left hf hc
  obtain ⟨T,ht,hf',hc'⟩ := remove_edges (e f) (fun u hu ↦ h u (mem_filter.mp hu).1) (v f)
  refine ⟨T,ht.trans (filter_subset _ _),?_,?_⟩
  · intro u hu hsub
    apply hf' u (mem_filter.mpr ⟨hu,?_⟩) hsub
    intro x hx
    exact (mem_filter.mp (ht (hsub hx))).2 (mem_singleton_self x)
  have hc'' : ((v f).card : ℝ) ≤ T.card + (e f).card := by exact_mod_cast hc'
  linarith

end TruthMines.RecoveringLower
