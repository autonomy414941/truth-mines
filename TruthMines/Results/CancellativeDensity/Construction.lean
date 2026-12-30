module

public import TruthMines.Core.Combinatorics.CancellativeFamily
public import TruthMines.Results.CancellativeDensity.Labels

/-!
# A uniform cancellative family of the right exponential size

Use Tolhuizen's linear construction with one extra parity bit.
Keep a largest class of sets having the same column sum among
those on which the labels are independent.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical

variable {I : Type*} [DecidableEq I] {k : ℕ}

private theorem self_add (v : Label k) : v+v=0 := by
  funext i
  change v i + v i = 0
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

theorem decode {f : I → Label k} {a b c : Finset I}
    (hc : Free f c) (hs : ∑ i ∈ a, f i = ∑ i ∈ b, f i) (hd : a \ c = b \ c) :
    a = b := by
  have he : ∑ i ∈ a \ b, f i = ∑ i ∈ b \ a, f i := by
    have hh := sum_inter_add_sum_sdiff a b f
    rw [hs,← sum_inter_add_sum_sdiff b a f,inter_comm a b] at hh
    exact add_left_cancel hh
  have hu : (a \ b) ∪ (b \ a) ⊆ c := by
    intro i hi
    have hh := Finset.ext_iff.mp hd i
    simp only [mem_sdiff,mem_union] at hi hh
    tauto
  have hh : Disjoint (a \ b) (b \ a) :=
    disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hf := hc _ hu (by rw [sum_union hh,he,self_add])
  rw [union_eq_empty,sdiff_eq_empty_iff_subset,sdiff_eq_empty_iff_subset] at hf
  exact Subset.antisymm hf.1 hf.2

omit [DecidableEq I] in
theorem large_fiber (F : Finset (Finset I)) (f : I → Label k) :
    ∃ G ⊆ F, F.card ≤ 2^(k+1)*G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, ∑ i ∈ a, f i = ∑ i ∈ b, f i := by
  let g (a : Finset I) := ∑ i ∈ a, f i
  let L (v : Label k) := F.filter fun a ↦ g a = v
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun z ↦ (L z).card) univ_nonempty
  refine ⟨L v,filter_subset ..,?_,fun a ha b hb ↦
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm⟩
  have he : (∑ z, (L z).card) = F.card := by
    simpa [L] using sum_card_fiberwise_eq_card_filter F univ g
  rw [← he]
  exact (sum_le_sum hv).trans_eq (by simp)

variable [Fintype I]

theorem many_free (S : Finset (Finset I)) (hk : ∀ a ∈ S, a.card = k) :
    ∃ f : I → Label k, S.card ≤ 2*(S.filter (Free f)).card := by
  let L (f : I → Label k) := (S.filter (Free f)).card
  let V := I → Label k
  obtain ⟨f,_,hf⟩ := exists_max_image univ L univ_nonempty
  refine ⟨f,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V))
  calc
    _ = ∑ _a ∈ S, Fintype.card V := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ S, 2 * (univ.filter fun g : I → Label k ↦ Free g a).card :=
      sum_le_sum fun a ha ↦ half (hk a ha)
    _ = 2 * ∑ g, L g := by
      rw [← mul_sum]
      simp only [L,card_filter]
      rw [sum_comm]
    _ ≤ 2 * ∑ _g : V, L f := Nat.mul_le_mul_left _ (sum_le_sum hf)
    _ = _ := by simp [L,V,mul_left_comm]

theorem uniform_lower (s : Finset I) (k : ℕ) :
    ∃ F : Finset (Finset I), F ⊆ s.powerset ∧ (∀ a ∈ F, a.card = k) ∧ Decodes F F ∧
      s.card.choose k ≤ 4 * (2^k * F.card) := by
  obtain ⟨f,hf⟩ := many_free (k := k) (s.powersetCard k)
    (fun a ha ↦ (mem_powersetCard.mp ha).2)
  obtain ⟨F,hF,hg,he⟩ := large_fiber ((s.powersetCard k).filter (Free f)) f
  have hs (a : Finset I) (ha : a ∈ F) := mem_powersetCard.mp (mem_filter.mp (hF ha)).1
  refine ⟨F,fun a ha ↦ mem_powerset.mpr (hs a ha).1,fun a ha ↦ (hs a ha).2,
    fun a ha b hb c hc ↦ decode (mem_filter.mp (hF hc)).2 (he a ha b hb),?_⟩
  rw [card_powersetCard] at hf
  exact hf.trans ((Nat.mul_le_mul_left 2 hg).trans_eq (by rw [pow_succ]; ring))


end TruthMines.Cancellative.Density
