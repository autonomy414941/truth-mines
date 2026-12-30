module

public import TruthMines.Results.LocalCarving.Layers
public import TruthMines.Results.LocalCarving.Coarea
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

variable {V L C : Type} [Fintype L] [Fintype C]

omit [Fintype C] in
private theorem traffic_add (g : V → V) (τ : V → C) {U T : Finset V}
    (h : T ⊆ U) (a b : C) :
    traffic g τ T a b + traffic g τ (U \ T) a b = traffic g τ U a b := by
  unfold traffic
  rw [← card_union_of_disjoint]
  · rw [← filter_union, union_sdiff_of_subset h]
  exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1

theorem lost (s : L → V → V) (τ : V → C) {U T : Finset V} (h : T ⊆ U) :
    imbalance s τ T ≤ imbalance s τ U + Fintype.card L * (#U - #T) := by
  have h1 (i : L) (a b : C) :
      traffic (s i) τ T a b - traffic (s i) τ T b a ≤
        (traffic (s i) τ U a b - traffic (s i) τ U b a) + traffic (s i) τ (U \ T) b a := by
    have hf := traffic_add (s i) τ h a b
    have hb := traffic_add (s i) τ h b a
    omega
  have h2 (i : L) := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => h1 i a b
  have h3 (i : L) : (∑ a, ∑ b, traffic (s i) τ (U \ T) b a) = #U - #T := by
    rw [sum_comm, traffic_sum, card_sdiff_of_subset h]
  have hh := sum_le_sum (s := univ) fun i _ => h2 i
  simp only [sum_add_distrib,h3,sum_const,card_univ,smul_eq_mul] at hh
  exact hh

variable [Fintype V]

private theorem vanish (U : Finset V) (f : V → V) {j : ℕ}
    (hj : j ∉ range #U) : layer U f j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hj (mem_range.mpr ((mem_filter.mp hx).2.trans_le (card_filter_le _ _)))

theorem approximation_bound : Claim.approximation := by
  intro L _ k r m _ hr
  let B := Fin (((Fintype.card L + 1)^(r+1))^2 + 1)
  obtain ⟨C,t,hcard,hC⟩ := records L B r
  refine ⟨C,t,by rw [hcard]; simp only [B,Fintype.card_fin,recordCount,le_refl],?_⟩
  intro V _ s hi
  obtain ⟨χ,hχ⟩ := palette s (r+1) hi
  obtain ⟨τ,hτ⟩ := hC V s χ
  refine ⟨τ, ?_, ?_⟩
  · intro i v he
    have h : χ (s i v) = χ v := agree_le (Nat.zero_le r) (hτ _ _ he)
    exact hχ v _ _ (step s (at_start s r v) i) (at_start s (r+1) v) h
  intro U hu
  obtain ⟨T,hT,ht,f,hf⟩ := partial_representatives hχ hτ hr U hu
  refine ⟨layer T f, ?_⟩
  have he : range #T ⊆ range #U := range_mono (card_le_card hT)
  have hn : (∑ j ∈ range #U, #(layer T f j)) = #T := by
    refine Eq.trans (sum_subset he ?_).symm (total T f)
    exact fun j _ hj => by rw [vanish T f hj,card_empty]
  dsimp only
  rw [hn]
  refine ⟨card_le_card hT, ht, ?_⟩
  refine le_trans ?_ (lost s τ hT)
  have hc : (∑ j ∈ range #U, boundary s (layer T f j)) =
      ∑ j ∈ range #T, boundary s (layer T f j) := by
    symm
    apply sum_subset he
    intro j _ hj
    rw [vanish T f hj]
    simp [boundary]
  rw [hc, coarea, imbalance]
  exact sum_le_sum fun i _ => transport (s i) (hi i) τ T f
    (fun u v h₁ h₂ h₃ h₄ => hf i u v h₁ h₂ ⟨h₃,h₄⟩)

end TruthMines.Results.LocalCarving
