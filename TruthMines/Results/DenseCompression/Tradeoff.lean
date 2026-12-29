module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import TruthMines.Results.CompressWithAnother.Reachable
public import TruthMines.Results.DenseCompression.Packing

/-!
# Two time bounds at a common rank

Choose a word v at a scale where a further 2P letters afford little extra
rank loss. For R = Qv we count all quickly mergeable pairs appearing
together in some Rw. A single slow pair in R supplies the lower bound.
The upper bound is quadratic in the defect of v up to errors measured
only in the defect of the original set.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TripleRendezvous
  TruthMines.Results.CompressWithAnother
open scoped Classical


namespace TruthMines.Results.DenseCompression

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {S : Finset Q} {m t T P K D h b e : ℕ}

private lemma stable_word [Nonempty Q] (hsync : A.IsSynchronizing)
    (hm : S.card + m = Fintype.card Q) (hs : A.IsMergeIndependent T S)
    (hk : 0 < K) (hp : K*(2*P) ≤ T) :
    ∃ v : List α, v.length ≤ K*(2*P) ∧ ∀ w : List α, w.length ≤ v.length + 2*P →
      #(A.image univ v) ≤ #(A.image univ w) + m/K := by
  let f := fun i => min (A.maxCorankAtLength i) m
  have hmono (i : ℕ) : f i ≤ f (i+1) :=
    min_le_min_right _ (A.maxCorankAtLength_mono (Nat.le_succ i))
  have hcap (i : ℕ) : f i ≤ m := min_le_right _ _
  obtain ⟨i, hi, hstep⟩ := exists_calm_step hmono hcap hk 0 (2*P)
  simp only [zero_add] at hstep
  rw [Nat.succ_mul i] at hstep
  have hi' := (Nat.mul_le_mul_right (2*P) (show i + 1 ≤ K from hi))
  rw [Nat.succ_mul] at hi'
  obtain ⟨v, hv, _, hc⟩ := A.exists_word_maxCorankAtLength hsync (i*(2*P))
  refine ⟨v, by omega, ?_⟩
  intro w hw
  have h₁ := A.card_le_card_image_univ_of_isMergeIndependent hs (show w.length ≤ T by omega)
  have h₂ := A.corank_le_maxCorankAtLength (show w.length ≤ i*(2*P)+2*P by omega)
  unfold f at hstep
  omega

private lemma many_reachable (hsync : A.IsSynchronizing) (hs : A.IsMergeIndependent T S)
    (hcard : 1 < S.card) {v : List α} (hv : v.length+t ≤ T) :
    2*t ≤ #(Rel.interedges (Reachable A (A.image univ v) t) univ univ) := by
  obtain ⟨he, hi⟩ := A.isMergeIndependent_image_shift hs hv
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < #(A.image S v) by omega)
  have hsub := A.image_subset_image (subset_univ S) v
  exact reachable_lower hsync (hsub hx) (hsub hy) hne
    (fun h => hi x hx y hy (A.mem_mergeNeighbors.mpr h))

/-- The sparse-pair estimate for a word of stable rank. -/
private lemma pair_budget (hsc : A.IsStronglyConnected) (hsync : A.IsSynchronizing)
    (hm : S.card + m = Fintype.card Q) (hn : 2*m+2 ≤ Fintype.card Q)
    (hs : A.IsMergeIndependent T S) (hm' : 0 < m)
    (hk : 0 < K) (hnk : 2*K*m < Fintype.card Q) (hpk : 2*K*m ≤ P)
    (hD : 0 < D) (hnd : 2*D*m ≤ Fintype.card Q)
    (hb : 0 < b) (he : e = 2*(m/K))
    (herr : 2*b^2*e ≤ 2*D*m) (hsep : 8*(2*D*m)^2 ≤ b*h^2)
    (hsmall : 4*(2*m*e + m*(m/D)) ≤ h^2) (hP : b^b*(m+1) < P)
    {v : List α} (hv : v.length + 3*P + t + m ≤ T)
    (hrank : ∀ w : List α, w.length ≤ v.length + 2*P →
      #(A.image univ v) ≤ #(A.image univ w) + m/K) :
    2*t ≤ (Fintype.card Q - #(A.image univ v) + (h+3*e+2))^2 + b^b*(2*m*e) := by
  let R := A.image univ v
  have bound (s : ℕ) (ht : s+m ≤ T) :
      #(Rel.interedges (A.AreMergedWithin s) univ univ) ≤ 2*m*m :=
    few_internal hm (A.isMergeIndependent_mono (by omega) hs)
      (fun x _ => degree_bound hsc hm (by omega) hs ht x)
  have hlarge (u : List α) (hu : u.length ≤ P) : Fintype.card Q ≤ #(A.image R u) + m := by
    have hc := A.card_le_card_image_univ_of_isMergeIndependent hs (w := v ++ u) (by rw [List.length_append]; omega)
    rw [A.image_append] at hc
    unfold R
    omega
  have hloss (u : List α) (hu : u.length ≤ 2*P) : R.card ≤ #(A.image R u) + e := by
    have hc := hrank (v ++ u) (by rw [List.length_append]; omega)
    rw [A.image_append] at hc
    unfold R
    omega
  have hd (u : List α) (hu : u.length ≤ P) : ∀ x ∈ A.image R u,
      #(bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R u) x) ≤ e := by
    unfold R
    rw [← A.image_append, he]
    apply stable_degree hsc (bound (T-m) (by omega)) hk hnk hpk
      (by rw [List.length_append]; omega)
    intro a ha
    refine le_trans ?_ (hrank (a ++ (v ++ u)) (by simp only [List.length_append]; omega))
    rw [A.image_append]
    exact A.card_image_le _ _
  have hcost (u : List α) (hu : u.length ≤ P) :
      #(Rel.interedges (A.AreMergedWithin (t+P)) (A.image R u) (A.image R u)) ≤ 2*m*e :=
    few_internal hm (A.isMergeIndependent_mono (by omega) hs) (hd u hu)
  have hR : R.Nonempty :=
    A.image_nonempty ((card_pos.mp (show 0 < S.card by omega)).mono (subset_univ S)) v
  have hu := reachable_count_of_packing (h := h) (q := Fintype.card Q - (m+1))
    (N := b^b) hR (by rw [show Fintype.card Q - (Fintype.card Q - (m+1)) = m+1 by omega]; exact hP)
    (fun w hw => by have := hlarge w hw; omega) hcost
    (fun J hj => dense_packing (fun _ _ => A.areMergedWithin_symm)
      (bound (t+P) (by omega)) hnd hm' hD hb herr hsep hsmall J
      (fun w hw => hlarge w (hj w hw)) (fun w hw => hcost w (hj w hw))
      (fun w hw => hd w (hj w hw))) hloss hd
  refine (many_reachable (v := v) (t := t) hsync hs (by omega) (by omega)).trans
    (hu.trans (Nat.add_le_add_right (Nat.pow_le_pow_left ?_ 2) _))
  unfold R
  omega

/-- Both estimates use the same defect d. All overheads in time are
linear in the defect of S once the precision parameters are fixed. -/
lemma tradeoff (hsc : A.IsStronglyConnected) (hsync : A.IsSynchronizing)
    (hm : S.card + m = Fintype.card Q) (hn : 2*m+2 ≤ Fintype.card Q)
    (hs : A.IsMergeIndependent T S) (hm' : 0 < m)
    (hk : 0 < K) (hnk : 2*K*m < Fintype.card Q) (hpk : 2*K*m ≤ P)
    (hD : 0 < D) (hnd : 2*D*m ≤ Fintype.card Q)
    (hb : 0 < b) (he : e = 2*(m/K))
    (herr : 2*b^2*e ≤ 2*D*m) (hsep : 8*(2*D*m)^2 ≤ b*h^2)
    (hsmall : 4*(2*m*e + m*(m/D)) ≤ h^2) (hP : b^b*(m+1) < P)
    (ht : K*(2*P) + 3*P + t + m ≤ T) :
    ∃ d ≤ m, T + d^2 < K*(2*P) + (m+1)^2 ∧
      2*t ≤ (d + (h+3*e+2))^2 + b^b*(2*m*e) := by
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv, hrank⟩ := stable_word hsync hm hs hk (show K*(2*P) ≤ T by omega)
  let d := Fintype.card Q - #(A.image univ v)
  have hd : #(A.image univ v) + d = Fintype.card Q := by
    have := card_le_univ (A.image univ v)
    unfold d
    omega
  have hdm : d ≤ m := by
    have := A.card_le_card_image_univ_of_isMergeIndependent hs (w := v) (by omega)
    omega
  refine ⟨d, hdm, ?_, pair_budget hsc hsync hm hn hs hm' hk hnk hpk hD hnd hb he
    herr hsep hsmall hP (by omega) hrank⟩
  exact (rank_budget hsync hs hm hn v hd hdm).trans_le (Nat.add_le_add_right hv _)

end TruthMines.Results.DenseCompression
