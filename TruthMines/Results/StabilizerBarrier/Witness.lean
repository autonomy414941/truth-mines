module

public import TruthMines.Results.StabilizerBarrier.Labels
public import TruthMines.Results.StabilizerBarrier.Generators
public import TruthMines.Results.StabilizerBarrier.Completion

/-!
# Local witnesses for the scalar compressions and a global generating set
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Model

variable (M : Model Ω l m) {k g : ℕ} {T : Finset (Label l)} {v : Vec Ω}

structure Outcome (T : Finset (Label l)) (v : Vec Ω) : Prop where
  selected : M.Selection T
  unit : ‖v‖ = 1
  sign : ∀ p ∈ T, M.frame.definite p v

theorem small_selected (hl : M.Local k g) (hv : M.Outcome T v) (i : Fin m) :
    ∃ C ⊆ T, C.card ≤ k ∧ ∀ x ∈ M.frame.fixed v C, ∀ a ∈ T, a ∈ M.block i →
      M.frame.signed v a x = x := by
  let S := T.filter fun a => a ∈ M.block i
  obtain ⟨C,hC,hs,hg⟩ := small_span S (M.block i) fun _ ha => (mem_filter.mp ha).2
  have hsub := hC.trans (filter_subset _ _)
  refine ⟨C,hsub,hs.trans (hl.1 i),?_⟩
  intro x hx a ha hb
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv.unit ▸ one_ne_zero)
  refine M.frame.fixed_of_agree (hv.sign a ha) hn ?_
  apply hg (M.frame.agree v x) _ a (mem_filter.mpr ⟨ha,hb⟩)
  exact fun p hp => M.frame.agree_of_fixed (hv.sign p (hsub hp)) (hx p hp)

theorem generate (hl : M.Local k g) (hv : M.Outcome T v) :
    ∃ C ⊆ T, C.card ≤ k * m ∧ M.frame.fixed v C = M.frame.fixed v T := by
  choose C hc hs hg using M.small_selected hl hv
  refine ⟨univ.biUnion C, ?_, ?_, le_antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact hc i hi
  · refine card_biUnion_le.trans ((sum_le_sum fun i _ => hs i).trans ?_)
    simp [Nat.mul_comm]
  · intro x hx p hp
    obtain ⟨i,hi⟩ := (M.mem_words p).mp (hv.selected.sub hp)
    exact hg i x (fun a ha => hx a (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩)) p hp hi
  · intro x hx p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact hx p (hc i hi)

theorem local_words (hl : M.Local k g) (hv : M.Outcome T v) (i : Fin m) :
    ∃ R ⊆ T, R.card ≤ 2 * k ∧ ∀ x ∈ M.frame.fixed v R, ∀ a ∈ M.block i,
      ⟪x, M.frame.W a x⟫_ℂ = ⟪v, M.frame.W a v⟫_ℂ * (‖x‖ : ℂ)^2 := by
  obtain ⟨C,hc,hs,hg⟩ := M.small_selected hl hv i
  obtain ⟨D,hd,he,hz⟩ := small_tests T M.frame.cent (M.block i)
  refine ⟨C ∪ D,union_subset hc hd,?_,?_⟩
  · rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add hs (he.trans (hl.1 i)))
  intro x hx a ha
  by_cases ht : a ∈ T
  · have he := hg x (fun p hp => hx p (mem_union_left _ hp)) a ht ha
    obtain ⟨c,hv',hx'⟩ := M.frame.agree_of_fixed (hv.sign a ht) he
    rw [hx',hv',inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,hv.unit]
    simp
  · have hn : ¬ ∀ p ∈ D, a ∈ M.frame.cent p := fun h =>
      ht (hv.selected.complete a ((M.mem_words _).mpr ⟨i,ha⟩) (hz a ha h))
    push Not at hn
    obtain ⟨p,hp,hb⟩ := hn
    have hj : ¬ Commute (M.frame.W p) (M.frame.W a) := hb
    have hf := M.frame.fixed_definite (hx p (mem_union_right _ hp))
    rw [M.frame.anti_zero hj hf,M.frame.anti_zero hj (hv.sign p (hd hp)),zero_mul]

theorem witness (hl : M.Local k g) (hv : M.Outcome T v) (i : Fin m) :
    ∃ R ⊆ T, R.card ≤ 2 * k ∧ ∀ x ∈ M.frame.fixed v R,
      energy (diag (M.h i)) x = energy (diag (M.h i)) v * ‖x‖^2 := by
  obtain ⟨R,hr,hs,he⟩ := M.local_words hl hv i
  refine ⟨R,hr,hs,?_⟩
  intro x hx
  have h : ⟪x, diag (M.h i) x⟫_ℂ = ⟪v, diag (M.h i) v⟫_ℂ * (‖x‖ : ℂ)^2 := by
    have h := M.local_term i
    generalize diag (M.h i) = A at h ⊢
    induction h using Submodule.span_induction with
    | mem A ha =>
      obtain ⟨a,ha,rfl⟩ := ha
      exact he x hx a ha
    | zero => simp
    | add A B _ _ hA hB =>
      simp only [LinearMap.add_apply, inner_add_right, hA, hB, add_mul]
    | smul c A _ hA =>
      simp only [LinearMap.smul_apply, inner_smul_right, hA, mul_assoc]
  rw [energy,energy,h,← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

end Model

end TruthMines.Results.StabilizerBarrier
