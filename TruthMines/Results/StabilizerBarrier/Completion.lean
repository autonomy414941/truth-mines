module

public import TruthMines.Results.StabilizerBarrier.Measurement

/-!
# Completing the local restrictions of a stabilizer seed
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

theorem diag_sum {ι : Type} (s : Finset ι) (h : ι → Ω → ℝ) :
    diag (fun x => ∑ i ∈ s, h i x) = ∑ i ∈ s, diag (h i) := by
  induction s using Finset.induction_on with
  | empty =>
    ext v x
    simp
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    rw [diag_add,ih]

namespace Model

variable (M : Model Ω l m)

def words : Finset (Label l) := univ.filter fun p => ∃ i, p ∈ M.block i

theorem mem_words (a : Label l) : a ∈ M.words ↔ ∃ i, a ∈ M.block i := by simp [words]

theorem total_span :
    diag M.total ∈ Submodule.span ℂ (M.frame.W '' (M.words : Set (Label l))) := by
  unfold total
  rw [diag_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.span_mono ?_ (M.local_term i)
  exact Set.image_mono fun a ha => (M.mem_words a).mpr ⟨i,ha⟩

structure Selection (T : Finset (Label l)) : Prop where
  sub : T ⊆ M.words
  compatible : M.frame.Compatible T
  complete : ∀ a ∈ M.words, (∀ q ∈ T, Commute (M.frame.W q) (M.frame.W a)) → a ∈ T

theorem select_words (v : Vec Ω) (hv : Seed M.frame v) :
    ∃ T, M.Selection T ∧ ∀ a ∈ M.words, M.frame.definite a v → a ∈ T := by
  let S := M.words.filter fun p => M.frame.definite p v
  let U := M.words.powerset.filter fun T => S ⊆ T ∧ M.frame.Compatible T
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv.1 ▸ one_ne_zero)
  have hs : S ∈ U := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),Subset.rfl,?_⟩
    intro a ha b hb
    exact M.frame.comm_of_definite hn (mem_filter.mp ha).2 (mem_filter.mp hb).2
  obtain ⟨T,ht,hmax⟩ := exists_max_image U Finset.card ⟨S,hs⟩
  obtain ⟨hle,hst,hc⟩ := mem_filter.mp ht
  have hle' := mem_powerset.mp hle
  refine ⟨T,⟨hle',hc,?_⟩,fun a ha hd => hst (mem_filter.mpr ⟨ha,hd⟩)⟩
  intro a ha h
  by_contra hn
  have hi : insert a T ∈ U := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hle'),
      hst.trans (subset_insert ..),?_⟩
    intro b hb c hc'
    rcases mem_insert.mp hb with hb₀|hb₁ <;> rcases mem_insert.mp hc' with hc₀|hc₁
    · rw [hb₀,hc₀]
    · rw [hb₀]; exact (h _ hc₁).symm
    · rw [hc₀]; exact h _ hb₁
    · exact hc _ hb₁ _ hc₁
  have g := hmax _ hi
  rw [card_insert_of_notMem hn] at g
  omega

theorem truncate {T : Finset (Label l)} (ht : M.Selection T) {v : Vec Ω} (hv : Seed M.frame v)
    (hinc : ∀ a ∈ M.words, M.frame.definite a v → a ∈ T) :
    ∃ A : Op Ω, (∀ p ∈ T, ∀ x, A (M.frame.W p x) = M.frame.W p (A x)) ∧
      ∀ u : Vec Ω, u = v ∨ (∀ a ∈ T, M.frame.definite a u) →
        ⟪u,A u⟫_ℂ = ⟪u,diag M.total u⟫_ℂ := by
  have h := M.total_span
  generalize diag M.total = A at h ⊢
  induction h using Submodule.span_induction with
  | mem W h =>
    obtain ⟨a,ha,rfl⟩ := h
    by_cases h : a ∈ T
    · exact ⟨M.frame.W a, fun p hp => M.frame.comm_apply (ht.compatible a h p hp),
        fun _ _ => rfl⟩
    refine ⟨0, by simp, ?_⟩
    intro u hu
    rw [LinearMap.zero_apply,inner_zero_right,eq_comm]
    rcases hu with rfl|hd
    · exact (hv.2 a).resolve_right fun ha' => h (hinc a ha ha')
    · have he := mt (ht.complete a ha) h
      push Not at he
      obtain ⟨p,hp,hc⟩ := he
      exact M.frame.anti_zero hc (hd p hp)
  | zero => exact ⟨0,by simp,fun _ _ => rfl⟩
  | add A B _ _ ih jh =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := jh
    refine ⟨C+D, fun p hp x => ?_,fun u hu => ?_⟩
    · simp only [LinearMap.add_apply, map_add, hC p hp, hD p hp]
    · simp only [LinearMap.add_apply, inner_add_right, hc u hu, hd u hu]
  | smul c A _ ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨c • C, fun p hp x => ?_,fun u hu => ?_⟩
    · simp only [LinearMap.smul_apply, map_smul, hC p hp]
    · simp only [LinearMap.smul_apply, inner_smul_right, hc u hu]

theorem complete_seed (v : Vec Ω) (hv : Seed M.frame v) :
    ∃ T w, M.Selection T ∧ ‖w‖ = 1 ∧ energy (diag M.total) w ≤ energy (diag M.total) v ∧
      ∀ p ∈ T, M.frame.definite p w := by
  obtain ⟨T,ht,hinc⟩ := M.select_words v hv
  obtain ⟨A,ha,he⟩ := M.truncate ht hv hinc
  obtain ⟨w,hw,hle,hd⟩ := M.frame.measure T A ht.compatible ha v hv.1
  refine ⟨T,w,ht,hw,?_,hd⟩
  simpa only [energy,he v (Or.inl rfl),he w (Or.inr hd)] using hle

end Model

end TruthMines.Results.StabilizerBarrier
