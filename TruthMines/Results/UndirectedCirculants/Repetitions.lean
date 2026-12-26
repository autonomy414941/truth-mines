module

public import TruthMines.Results.UndirectedCirculants.Pairs
public import TruthMines.Results.UndirectedCirculants.Complete


/-! # Discarding repeated indices in an arbitrary symmetric cover -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {d E n t k r : ℕ}

private theorem repeated (k : ℕ) (a : Fin t → ZMod n) :
    ∃ H : Finset (ZMod n), H.card ≤ 2*k*(2*t)^k ∧
      ∀ (f : Fin (k+1) → Fin t) (s : Fin (k+1) → Fin 2), ¬Function.Injective f →
        (∑ i, (sign (s i) : ZMod n) * a (f i)) ∈ H := by
  let I := Fin 2 × Fin k × (Fin k → Fin 2 × Fin t)
  let g (p : I) := (sign p.1 : ZMod n) * a (p.2.2 p.2.1).2 +
    ∑ i, (sign (p.2.2 i).1 : ZMod n) * a (p.2.2 i).2
  refine ⟨univ.image g, card_image_le.trans ?_, ?_⟩
  · simp [I, mul_assoc]
  intro f s hf
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hf
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne.symm
  refine mem_image.mpr ⟨(s i, l, fun u => (s (i.succAbove u), f (i.succAbove u))),
    mem_univ _, ?_⟩
  rw [Fin.sum_univ_succAbove _ i, he]

/-- Only O_h(d^(h-1)) more holes are needed to ensure distinct indices
after pairing opposite jumps. -/
theorem Almost.reduce [NeZero n] (ha : Almost (k+1) d E n) :
    ∃ (t : ℕ) (a : Fin t → ZMod n) (H : Finset (ZMod n)), 2*t ≤ d+3 ∧
      H.card ≤ E + 2*k*(d+3)^k ∧ ∀ x ∉ H, Hit (k+1) a x := by
  obtain ⟨A, U, _, hd, hs, hu, hc⟩ := ha
  obtain ⟨t, a, ht, he⟩ := representatives A hs
  obtain ⟨V, hv, hrep⟩ := repeated k a
  have hm : 2*t ≤ d+3 := by omega
  refine ⟨t, a, U ∪ V, hm, (card_union_le _ _).trans (Nat.add_le_add hu
    (hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm k)))), ?_⟩
  intro x hx
  obtain ⟨f, hf, heq⟩ := hc x (fun h => hx (mem_union_left _ h))
  choose g s hg using fun i => he _ (hf i)
  simp_rw [hg] at heq
  have hi : Function.Injective g := by
    by_contra hn
    exact hx (mem_union_right _ (heq ▸ hrep g s hn))
  exact ⟨⟨g, hi⟩, s, heq⟩

theorem Almost.bound [NeZero n] (ha : Almost (k+1) d E n) (hr : 0 < r)
    (he : E + 2*k*(d+3)^k ≤ r ^ (k+1)) :
    (n : ℝ) ≤ coefficient (k+1) * ((d+4+2*(k+2)*r : ℕ) : ℝ) ^ (k+1) := by
  obtain ⟨t, a, H, ht, hh, h⟩ := ha.reduce
  apply (approximate_bound a H h hr (hh.trans he)).trans
  apply mul_le_mul_of_nonneg_left _ (bounds (Nat.succ_pos k)).1.le
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show 2*(t+(k+2)*r)+1 ≤ d+4+2*(k+2)*r by nlinarith)

end TruthMines.Results.UndirectedCirculants
