import TruthMines.GraphReconstruction.Resilience

/-!
# Resilience for independent, possibly nonidentical edge probabilities

This is the product model used in Corollary 21 of Asilis, Chen, Hansen
and Teng, *Semi-Random Graphs, Robust Asymmetry, and Reconstruction*
(ITCS 2026). Only off-diagonal unordered pairs enter the products.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace GraphReconstruction

variable {V : Type*} [Fintype V] {q : ℕ} {p : Sym2 V → ℝ}

/-- The probability of a labelled graph under independent edge sampling. -/
def independentMass (p : Sym2 V → ℝ) (G : SimpleGraph V) : ℝ :=
  ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset, if e ∈ G.edgeSet then p e else 1 - p e

theorem independentMass_sum (p : Sym2 V → ℝ) : ∑ G, independentMass p G = 1 := by
  let E := (⊤ : SimpleGraph V).edgeFinset
  have he : (∏ e ∈ E, (p e + (1 - p e))) = 1 := by simp
  rw [← he, prod_add]
  refine sum_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_powerset.mpr (edgeFinset_mono le_top)
  · intro G _ H _ h
    exact le_antisymm (edgeFinset_subset_edgeFinset.mp h.le) (edgeFinset_subset_edgeFinset.mp h.ge)
  · intro S hs
    have hsub : S ⊆ E := mem_powerset.mp hs
    refine ⟨fromEdgeSet S, mem_univ _, ?_⟩
    ext e
    have hmem (G : SimpleGraph V) : e ∈ G.edgeFinset ↔ e ∈ G.edgeSet := mem_edgeFinset
    rw [hmem]
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨And.left, fun h => ⟨h, not_isDiag_of_mem_edgeFinset (hsub h)⟩⟩
  · intro G _
    have h1 : E.filter (fun e => e ∈ G.edgeSet) = G.edgeFinset := by
      ext e
      rw [mem_filter, ← mem_edgeFinset]
      exact ⟨And.right, fun h => ⟨edgeFinset_mono le_top h, h⟩⟩
    have h2 : E.filter (fun e => e ∉ G.edgeSet) = E \ G.edgeFinset := by
      ext e
      simp only [mem_sdiff, mem_filter, mem_edgeFinset]
    unfold independentMass
    rw [prod_ite, h1, h2]

private theorem prob_factor {u : ℝ} (h1 : 1 / ((q : ℝ) + 1) ≤ u)
    (h2 : u ≤ 1 - 1 / ((q : ℝ) + 1)) :
    0 ≤ u ∧ 0 ≤ 1 - u ∧ u ≤ q * (1 - u) ∧ 1 - u ≤ q * u := by
  have h : (0 : ℝ) < q + 1 := by positivity
  have he := (div_le_iff₀ h).mp h1
  have hf := (div_le_iff₀ h).mp (show 1 / ((q : ℝ) + 1) ≤ 1 - u by linarith)
  have hg : (0 : ℝ) ≤ 1 / ((q : ℝ) + 1) := by positivity
  exact ⟨hg.trans h1, by linarith, by linarith, by linarith⟩

theorem independentMass_odds
    (hp : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      1 / ((q : ℝ) + 1) ≤ p e ∧ p e ≤ 1 - 1 / ((q : ℝ) + 1)) :
    BoundedOdds (independentMass p) q := by
  let E := (⊤ : SimpleGraph V).edgeFinset
  let f (G : SimpleGraph V) (e : Sym2 V) := if e ∈ G.edgeSet then p e else 1 - p e
  have hn (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ E) : 0 ≤ f G e := by
    obtain ⟨h1, h2, _⟩ := prob_factor (hp e he).1 (hp e he).2
    unfold f
    split <;> assumption
  refine ⟨fun G => prod_nonneg (hn G), ?_⟩
  intro a b hab G
  let H := toggle a b G
  have he : s(a, b) ∈ E := mem_edgeFinset.mpr ((mem_edgeSet _).mpr ((top_adj a b).mpr hab))
  have heq : (∏ e ∈ E.erase s(a, b), f H e) = ∏ e ∈ E.erase s(a, b), f G e := by
    refine prod_congr rfl fun e he' => ?_
    have hne := (mem_erase.mp he').1
    have hiff : e ∈ H.edgeSet ↔ e ∈ G.edgeSet := by
      revert hne
      refine Sym2.inductionOn e fun u v h => ?_
      rw [mem_edgeSet, mem_edgeSet]
      exact toggle_other G h
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  have hle : f G s(a, b) ≤ q * f H s(a, b) := by
    obtain ⟨_, _, h1, h2⟩ := prob_factor (hp _ he).1 (hp _ he).2
    by_cases h : G.Adj a b
    · simpa [f, H, mem_edgeSet, toggle_self G hab, h] using h1
    · simpa [f, H, mem_edgeSet, toggle_self G hab, h] using h2
  change (∏ e ∈ E, f G e) ≤ q * ∏ e ∈ E, f H e
  rw [← mul_prod_erase E (f G) he, ← mul_prod_erase E (f H) he, heq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (prod_nonneg fun e h => hn G e (mem_erase.mp h).2)

/-- Even after seeing every edge, an adversary with the stated edit budget
can produce a nonreconstructible graph with probability at most 2^(-r). -/
theorem independent_reconstruction_resilience
    (hp : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      1 / ((q : ℝ) + 1) ≤ p e ∧ p e ≤ 1 - 1 / ((q : ℝ) + 1))
    (hq : 1 ≤ q) (hsize : 262144 * q * bits (Fintype.card V) ^ 2 ≤ Fintype.card V) :
    (2 : ℝ) ^ radius (Fintype.card V) q *
      (∑ G with vulnerable G (radius (Fintype.card V) q), independentMass p G) ≤ 1 := by
  exact (reconstruction_resilience (independentMass_odds hp) hq hsize).trans
    (independentMass_sum _).le

end GraphReconstruction
