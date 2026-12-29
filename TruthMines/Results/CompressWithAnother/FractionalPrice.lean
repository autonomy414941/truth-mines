module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import TruthMines.Results.CompressWithAnother.RankPrice

/-!
# Fractional prices and degrees in short images

At a minimizing rank-length price, a path into the joint preimage of
all vertices of a given large degree bounds how many such vertices
can occur. A weighted greedy deletion converts the degree count to a
larger independent set.
-/

@[expose] public section

open TruthMines.Core.Automata Finset


open scoped Classical

namespace TruthMines.Results.CompressWithAnother

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {q : Q} {T t j d : ℕ} {v : List α}

variable (A) in
/-- Cost with four units per state-rank product, allowing quarter-unit
prices for word length. -/
def QuarterPriced (j : ℕ) (v : List α) : Prop :=
  ∀ w : List α, (4 * Fintype.card Q) * #(A.image univ v) + j * v.length ≤
    (4 * Fintype.card Q) * #(A.image univ w) + j * w.length

lemma exists_quarterPriced (A : Automaton Q α) (j : ℕ) : ∃ v, QuarterPriced A j v := by
  classical
  let cost := fun w : List α => (4 * Fintype.card Q) * #(A.image univ w) + j * w.length
  have hex : ∃ t, ∃ w, cost w = t := ⟨_, [], rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hex
  refine ⟨v, fun w => ?_⟩
  change cost v ≤ cost w
  rw [hv]
  exact Nat.find_min' hex ⟨w, rfl⟩

lemma QuarterPriced.length_le {i : ℕ} {w : List α}
    (hv : QuarterPriced A j v) (hw : QuarterPriced A i w) (hij : i < j) :
    v.length ≤ w.length := by
  have h₁ := hv w
  have h₂ := hw v
  have he : j = i + (j-i) := by omega
  rw [he, add_mul, add_mul] at h₁
  have h : (j-i) * v.length ≤ (j-i) * w.length := by omega
  exact Nat.le_of_mul_le_mul_left h (by omega)

private lemma QuarterPriced.degree (hv : QuarterPriced A j v) (hj : 0 < j)
    (hT : Isolated A q T) (hsc : A.IsStronglyConnected)
    (ht : v.length + Fintype.card Q + t ≤ T) (x : Q) (hx : x ∈ A.image univ v) :
    4 * #(bipartiteAbove (A.AreMergedWithin t) (A.image univ v) x) < j := by
  obtain ⟨a, ha, hcut⟩ := hT.omissions hsc v ht x hx
  have hn := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨q⟩)
  have hc := hv (a ++ v)
  rw [List.length_append, mul_add] at hc
  have hd := Nat.mul_le_mul_left (4 * Fintype.card Q) hcut
  rw [mul_add] at hd
  have hprice := Nat.mul_lt_mul_of_pos_left (show a.length < Fintype.card Q by omega) hj
  have h : (4 * Fintype.card Q) * #(bipartiteAbove (A.AreMergedWithin t) (A.image univ v) x) <
      j * Fintype.card Q := by omega
  have h' : (4 * #(bipartiteAbove (A.AreMergedWithin t) (A.image univ v) x)) *
      Fintype.card Q < j * Fintype.card Q := by
    calc
      _ = (4 * Fintype.card Q) * #(bipartiteAbove (A.AreMergedWithin t) (A.image univ v) x) := by ac_rfl
      _ < _ := h
  exact Nat.lt_of_mul_lt_mul_right h'

/-- A path to the joint fiber is charged only for vertices outside that fiber. -/
private lemma reach_set (A : Automaton Q α) (hsc : A.IsStronglyConnected)
    (q : Q) (B : Finset Q) (hB : B.Nonempty) :
    ∃ a : List α, A.eval q a ∈ B ∧ a.length + B.card ≤ Fintype.card Q := by
  by_cases hq : q ∈ B
  · exact ⟨[], hq, by simpa using card_le_univ B⟩
  let S := (univ : Finset Q) \ B
  obtain ⟨z, hz⟩ := hB
  obtain ⟨u, hu⟩ := hsc q z
  have hqS : q ∈ S := mem_sdiff.mpr ⟨mem_univ _, hq⟩
  obtain ⟨a, ha, y, hy, hya⟩ := A.exit_path {q} S
    (singleton_subset_iff.mpr hqS)
    ⟨q, mem_singleton_self _, u, by rw [hu]; exact fun h => (mem_sdiff.mp h).2 hz⟩
  rw [mem_singleton.mp hy] at hya
  have hlen : S.card + B.card = Fintype.card Q := by
    simpa [S] using card_sdiff_add_card_eq_card (subset_univ B)
  refine ⟨a, ?_, by rw [card_singleton] at ha; omega⟩
  by_contra he
  exact hya (mem_sdiff.mpr ⟨mem_univ _, he⟩)

private lemma QuarterPriced.degree_tail (hv : QuarterPriced A j v) (hjd : 4*d ≤ j)
    (hT : Isolated A q T) (hsc : A.IsStronglyConnected)
    (ht : v.length + Fintype.card Q + t ≤ T) :
    j * #((A.image univ v).filter fun x => d ≤ #(bipartiteAbove
      (A.AreMergedWithin t) (A.image univ v) x)) + (4*d)*Fintype.card Q ≤
      j*Fintype.card Q := by
  classical
  let n := Fintype.card Q
  let R := A.image univ v
  let H := R.filter fun x => d ≤ #(bipartiteAbove (A.AreMergedWithin t) R x)
  change j * H.card + (4*d)*n ≤ j*n
  by_cases hH : H.Nonempty
  · let B := A.preimage H v
    have hBR : H ⊆ A.image B v := by
      intro x hx
      obtain ⟨y, _, hy⟩ := A.mem_image.mp (mem_filter.mp hx).1
      exact A.mem_image.mpr ⟨y, A.mem_preimage.mpr (hy ▸ hx), hy⟩
    have hHB : H.card ≤ B.card := (card_le_card hBR).trans (A.card_image_le _ _)
    have hB : B.Nonempty := card_pos.mp (lt_of_lt_of_le (card_pos.mpr hH) hHB)
    obtain ⟨a, ha, hlen⟩ := reach_set A hsc q B hB
    let x := A.eval q (a ++ v)
    have hx : x ∈ H := by
      change A.eval q (a ++ v) ∈ H
      rw [Automaton.eval_append]
      exact A.mem_preimage.mp ha
    have hcut : bipartiteAbove (A.AreMergedWithin t) R x ⊆ R \ A.image univ (a ++ v) := by
      intro y hy
      obtain ⟨hy, he⟩ := (mem_bipartiteAbove _).mp hy
      exact mem_sdiff.mpr ⟨hy, fun hh =>
        hT.image (by rw [List.length_append]; omega) hh he⟩
    have hsub := A.image_univ_append_subset a v
    have hsum := card_sdiff_add_card_eq_card hsub
    change #(R \ A.image univ (a ++ v)) + #(A.image univ (a ++ v)) = R.card at hsum
    have hd : d + #(A.image univ (a ++ v)) ≤ R.card := by
      have := (mem_filter.mp hx).2.trans (card_le_card hcut)
      omega
    have hh := Nat.mul_le_mul_left (4*n) hd
    rw [mul_add] at hh
    have hc := hv (a ++ v)
    rw [List.length_append, mul_add] at hc
    have hp : (4*n)*d ≤ j*a.length := by
      change (4*n)*R.card + j*v.length ≤
        (4*n)*#(A.image univ (a ++ v)) + (j*a.length + j*v.length) at hc
      omega
    have hf := Nat.mul_le_mul_left j (show a.length + H.card ≤ n by omega)
    rw [mul_add] at hf
    have he : (4*n)*d = (4*d)*n := by ac_rfl
    omega
  · rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hH), mul_zero, zero_add]
    exact Nat.mul_le_mul_right n hjd

/-- Greedily choose a low-degree vertex while one survives. The potential
gives an extra unit to each low-degree vertex. -/
private lemma independent_stratified (A : Automaton Q α) (R H : Finset Q)
    (hd : ∀ x ∈ R, #(bipartiteAbove (A.AreMergedWithin t) R x) ≤ d)
    (hl : ∀ x ∈ R, x ∉ H → #(bipartiteAbove (A.AreMergedWithin t) R x) < d) :
    ∃ S : Finset Q, S ⊆ R ∧ A.IsMergeIndependent t S ∧
      d*R.card + (R \ H).card ≤ (d*(d+1))*S.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hR : R.Nonempty
    · obtain ⟨x, hx, hxlo⟩ : ∃ x ∈ R, (R \ H).Nonempty → x ∉ H := by
        by_cases h : (R \ H).Nonempty
        · obtain ⟨x, hx⟩ := h
          exact ⟨x, (mem_sdiff.mp hx).1, fun _ => (mem_sdiff.mp hx).2⟩
        · obtain ⟨x, hx⟩ := hR
          exact ⟨x, hx, fun h' => (h h').elim⟩
      let B := insert x (bipartiteAbove (A.AreMergedWithin t) R x)
      let U := R \ B
      have hxb : x ∈ B := mem_insert_self _ _
      have hbr : B ⊆ R := insert_subset hx (fun y hy => ((mem_bipartiteAbove _).mp hy).1)
      have hsub : U ⊆ R := sdiff_subset
      have hno : x ∉ U := fun h => (mem_sdiff.mp h).2 hxb
      have hnbr (y : Q) : bipartiteAbove (A.AreMergedWithin t) U y ⊆
          bipartiteAbove (A.AreMergedWithin t) R y :=
        fun z hz => (mem_bipartiteAbove _).mpr ⟨hsub ((mem_bipartiteAbove _).mp hz).1, ((mem_bipartiteAbove _).mp hz).2⟩
      obtain ⟨S, hsu, hi, hc⟩ := ih U ⟨hsub, fun h => hno (h hx)⟩
        (fun y hy => (card_le_card (hnbr y)).trans (hd y (hsub hy)))
        (fun y hy hlo => (card_le_card (hnbr y)).trans_lt (hl y (hsub hy) hlo))
      have hxs : x ∉ S := fun hs => hno (hsu hs)
      have hsep (y : Q) (hy : y ∈ S) : ¬ A.AreMergedWithin t x y := by
        intro he
        exact (mem_sdiff.mp (hsu hy)).2
          (mem_insert_of_mem ((mem_bipartiteAbove _).mpr ⟨hsub (hsu hy), he⟩))
      refine ⟨insert x S, insert_subset hx (hsu.trans hsub), ?_, ?_⟩
      · intro y hy z hz he
        have hem := A.mem_mergeNeighbors.mp he
        rcases mem_insert.mp hy with rfl | hyS
        · rcases mem_insert.mp hz with rfl | hz
          · exact hem.1 rfl
          exact hsep z hz hem
        rcases mem_insert.mp hz with rfl | hz
        · exact hsep y hyS (A.areMergedWithin_symm hem)
        exact hi y hyS z hz he
      · rw [card_insert_of_notMem hxs, mul_add, mul_one]
        have hcnt := card_sdiff_add_card_eq_card hbr
        change U.card + B.card = R.card at hcnt
        have hsum : d*U.card + d*B.card = d*R.card := by
          rw [← mul_add, hcnt]
        by_cases hlo : (R \ H).Nonempty
        · have hb : B.card ≤ d := (card_insert_le _ _).trans (hl x hx (hxlo hlo))
          have hcov : R \ H ⊆ (U \ H) ∪ B := by
            intro y hy
            by_cases h : y ∈ B
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_sdiff.mpr
                ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,h⟩,(mem_sdiff.mp hy).2⟩)
          have hwt := (card_le_card hcov).trans (card_union_le _ _)
          have hz := Nat.mul_le_mul_left (d+1) hb
          rw [Nat.mul_comm (d+1) d, add_mul, one_mul] at hz
          omega
        · rw [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hlo), add_zero]
          have hb : B.card ≤ d+1 := (card_insert_le _ _).trans (Nat.succ_le_succ (hd x hx))
          have hz := Nat.mul_le_mul_left d hb
          omega
    · rw [not_nonempty_iff_eq_empty.mp hR]
      exact ⟨∅, Subset.rfl, fun _ hx => (notMem_empty _ hx).elim, by simp⟩

/-- The uniform independent-set bound and the improved bound using the
degree tail are both available for comparing a price minimizer to a word. -/
lemma QuarterPriced.compare (hv : QuarterPriced A j v) (hd : 0 < d)
    (hjd : 4*d ≤ j) (hju : j ≤ 4*(d+1))
    (hT : Isolated A q T) (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 2 ≤ Fintype.card Q) (w : List α) :
    let n := Fintype.card Q
    let r := #(A.image univ v)*n
    let U := T+1
    let L := v.length+w.length
    let M := L + #(A.image univ w)*n + 2*n
    U ≤ L+n ∨
      ((d+1)*U+r ≤ (d+1)*M ∧
        (j*(d+1))*r+(j*(d*(d+1)))*U+4*d*n^2 ≤ (j*(d*(d+1)))*M+j*n^2) := by
  dsimp only
  by_cases ht : v.length + Fintype.card Q + w.length ≤ T
  · right
    let n := Fintype.card Q
    let t := T - (v.length+n)
    let R := A.image univ v
    let H := R.filter fun x => d ≤ #(bipartiteAbove (A.AreMergedWithin t) R x)
    have hlen : v.length+n+t = T := by unfold t n; omega
    have hdeg (x : Q) (hx : x ∈ R) : #(bipartiteAbove (A.AreMergedWithin t) R x) ≤ d := by
      have h : 4 * #(bipartiteAbove (A.AreMergedWithin t) R x) < j :=
        hv.degree (by omega) hT hsc hlen.le x hx
      omega
    have hlo (x : Q) (hx : x ∈ R) (hh : x ∉ H) :
        #(bipartiteAbove (A.AreMergedWithin t) R x) < d :=
      lt_of_not_ge fun h => hh (mem_filter.mpr ⟨hx,h⟩)
    obtain ⟨S, _, hi, hw⟩ := independent_stratified (d := d) (t := t) A R H hdeg hlo
    have hH : H ⊆ R := filter_subset _ _
    have hsum := card_sdiff_add_card_eq_card hH
    have hw' : (d+1)*R.card ≤ (d*(d+1))*S.card + H.card := by
      rw [add_mul, one_mul]
      omega
    have hr : T+1 + S.card*n ≤ v.length+w.length+#(A.image univ w)*n+2*n := by
      have hh := hT.rank_bound_from hsync hn (by omega) hi w (by omega)
      change t+1+S.card*n ≤ w.length+(#(A.image univ w)+1)*n at hh
      rw [add_mul, one_mul] at hh
      omega
    constructor
    · have h₁ : d*R.card ≤ d*((d+1)*S.card) := by
        have hh := card_le_card hH
        rw [add_mul, one_mul] at hw'
        rw [← mul_assoc]
        omega
      have he : R.card ≤ (d+1)*S.card := Nat.le_of_mul_le_mul_left h₁ hd
      have hN := Nat.mul_le_mul_right n he
      rw [mul_assoc] at hN
      have hNR := Nat.mul_le_mul_left (d+1) hr
      rw [mul_add] at hNR
      change (d+1)*(T+1)+R.card*n ≤
        (d+1)*(v.length+w.length+#(A.image univ w)*n+2*n)
      omega
    · have htail := hv.degree_tail hjd hT hsc hlen.le
      change j*H.card+(4*d)*n ≤ j*n at htail
      let f := j*(d*(d+1))
      have hN : (j*(d+1))*(R.card*n) ≤ f*(S.card*n) + j*H.card*n := calc
        _ = (j*((d+1)*R.card))*n := by ring
        _ ≤ (j*((d*(d+1))*S.card+H.card))*n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_left j hw')
        _ = _ := by dsimp [f]; ring
      have hNt : j*H.card*n+4*d*n^2 ≤ j*n^2 := calc
        _ = (j*H.card+(4*d)*n)*n := by ring
        _ ≤ (j*n)*n := Nat.mul_le_mul_right n htail
        _ = _ := by ring
      have hM : f*(T+1)+f*(S.card*n) ≤ f*(v.length+w.length+#(A.image univ w)*n+2*n) := by
        rw [← mul_add]
        exact Nat.mul_le_mul_left f hr
      change (j*(d+1))*(R.card*n)+f*(T+1)+4*d*n^2 ≤
        f*(v.length+w.length+#(A.image univ w)*n+2*n)+j*n^2
      omega
  · left
    omega

end TruthMines.Results.CompressWithAnother
