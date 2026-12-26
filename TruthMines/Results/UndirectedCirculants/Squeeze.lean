module

public import TruthMines.Results.UndirectedCirculants.Upper
public import TruthMines.Results.UndirectedCirculants.Lower


/-! # Convergence of all intermediate extrema -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

lemma Almost.size {h d E n : ℕ} (hn : 0 < n) (ha : Almost h d E n) :
    n ≤ E + (d+1)^h := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨S,H,_,hd,_,he,hc⟩ := ha
  let f (z : Fin h → S) := ∑ i, (z i).val
  have hu : univ ⊆ H ∪ univ.image f := by
    intro x _
    by_cases hx : x ∈ H
    · exact mem_union_left _ hx
    obtain ⟨y,hy,h⟩ := hc x hx
    exact mem_union_right _ (mem_image.mpr ⟨fun i => ⟨y i,hy i⟩,mem_univ _,h⟩)
  have := (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add he card_image_le))
  rw [card_univ, ZMod.card, card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin] at this
  exact this.trans (Nat.add_le_add_left (Nat.pow_le_pow_left hd h) _)

theorem converge {k L : ℕ} {E : ℕ → ℕ} (hk : 0 < k) (hL : 0 < L)
    (hE : Tendsto (fun d => (E d : ℝ) / (d : ℝ)^(k+1)) atTop (nhds 0))
    (S : ℕ → Set ℕ)
    (hl : ∀ d n, 0 < n → L ∣ n → Circulant (k+1) 2 d n → n ∈ S d)
    (hu : ∀ d n, n ∈ S d → 0 < n ∧ Almost (k+1) d (E d) n) :
    Tendsto (fun d => (sSup (S d) : ℕ) / (d : ℝ)^(k+1)) atTop (nhds (coefficient (k+1))) := by
  have hb (d) : BddAbove (S d) := by
    refine ⟨E d + (d+1)^(k+1), ?_⟩
    intro n hn
    obtain ⟨hp,ha⟩ := hu d n hn
    exact ha.size hp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventual_graph hk hL ha] with d hd
    obtain ⟨n,hn,hdvd,hg,h⟩ := hd
    have := le_csSup (hb d) (hl d n hn hdvd hg)
    exact h.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity))
  · intro a ha
    obtain ⟨b,hb',hba⟩ := exists_between ha
    filter_upwards [eventual_bound hE hb', eventual_graph hk hL (bounds (Nat.succ_pos k)).1]
      with d hd h
    obtain ⟨n,hn,hdvd,hg,_⟩ := h
    obtain ⟨hp,hs⟩ := hu d _ (Nat.sSup_mem ⟨n,hl d n hn hdvd hg⟩ (hb d))
    exact (hd _ hp hs).trans_lt hba

end TruthMines.Results.UndirectedCirculants
