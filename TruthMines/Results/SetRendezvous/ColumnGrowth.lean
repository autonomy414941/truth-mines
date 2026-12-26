module

public import TruthMines.Core.Automata.Compression
public import TruthMines.Results.SetRendezvous.Transport

/-!
# A fiber must grow below the one-sixth rate

Iterate the transported bounds. At the final horizon, two states of
weight greater than `0.65n` cannot be merged. The total deficit leaves
too few other states for such an independent set to exist.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Results.SetRendezvous.Column

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {s : ℕ} (T : Table A s)

private lemma Table.iterate (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 300 ≤ Fintype.card Q)
    (hD : 1000 * (∑ z, T.deficit z) ≤ 41 * (Fintype.card Q * Fintype.card Q)) :
    T.Limited (early (Fintype.card Q)) 1300 := by
  let n := Fintype.card Q
  let timeAt := fun i : ℕ => early n + i*n
  have step {i p p' : ℕ} (h : T.Limited (timeAt (i+1)) p) (hi : i < 10)
      (hp : Step p p') : T.Limited (timeAt i) p' := by
    have hh : timeAt i + Fintype.card Q = timeAt (i+1) := by
      unfold timeAt
      rw [add_mul, one_mul, add_assoc]
    refine limited_step hsync hsc hn hD ?_ (by rw [hh]; exact h) hp
    rw [hh]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show i+1 ≤ 10 by omega)) _
  have h₉ : T.Limited (timeAt 9) 3000 := by
    intro v hv z
    apply T.initial v _ z
    exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 9 ≤ 10)) _)
  have h₈ := step (i := 8) (p' := 2282) h₉ (by decide) (by decide)
  have h₇ := step (i := 7) (p' := 1995) h₈ (by decide) (by decide)
  have h₆ := step (i := 6) (p' := 1880) h₇ (by decide) (by decide)
  have h₅ := step (i := 5) (p' := 1834) h₆ (by decide) (by decide)
  have h₄ := step (i := 4) (p' := 1816) h₅ (by decide) (by decide)
  have h₃ := step (i := 3) (p' := 1759) h₄ (by decide) (by decide)
  have h₂ := step (i := 2) (p' := 1601) h₃ (by decide) (by decide)
  have h₁ := step (i := 1) (p' := 1399) h₂ (by decide) (by decide)
  simpa only [timeAt, zero_mul, add_zero] using
    step (i := 0) (p' := 1300) h₁ (by decide) (by decide)

include T in
private lemma Table.contradiction (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 300 ≤ Fintype.card Q) (hs : 3*s ≤ 2*Fintype.card Q) : False := by
  let n := Fintype.card Q
  have hn' : 0 < Fintype.card Q := by omega
  let : Nonempty Q := Fintype.card_pos_iff.mp hn'
  let B := univ.filter (fun z => 1000 * T.weight z ≤ 650 * n)
  let G := univ \ B
  have hD := T.total_deficit hsync hn hs
  have hlim := T.iterate hsync hsc hn hD
  have hb : 350*B.card ≤ 41*n := by
    have h : ∑ _z ∈ B, 350*n ≤ ∑ z ∈ B, 1000 * T.deficit z := by
      refine sum_le_sum fun z hz => ?_
      have he := (mem_filter.mp hz).2
      unfold Table.deficit
      change 1000 * T.weight z ≤ 650 * Fintype.card Q at he
      unfold n
      omega
    rw [sum_const, smul_eq_mul, ← mul_sum] at h
    have hu := sum_le_sum_of_subset (f := T.deficit) (subset_univ B)
    have hh := (h.trans (Nat.mul_le_mul_left 1000 hu)).trans hD
    change B.card * (350*n) ≤ 41 * (n*n) at hh
    exact Nat.le_of_mul_le_mul_right (by linarith only [hh] : 350*B.card*n ≤ 41*n*n) hn'
  have hg : G.card = n - B.card := by
    unfold G n
    rw [card_sdiff_of_subset (subset_univ B), card_univ]
  change 300 ≤ n at hn
  have hsmall : 8*(B.card+2) ≤ n := by omega
  obtain ⟨v, hv, hloss⟩ := A.exists_compression_le_choose hsync
    (r := B.card) (by change B.card + 1 < n; omega) G hg
  have hearly : v.length ≤ early n := by
    have hh := Nat.mul_le_mul hsmall hsmall
    have hd := Nat.mul_le_mul_left (B.card+2) (Nat.sub_le (B.card+2) 1)
    have htwo := two_mul_choose_two (B.card+2)
    unfold early
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 125)]
    linarith only [hh, hd, htwo, hv, Nat.zero_le v.length]
  have hw (z : Q) (hz : z ∈ G) : 650*n < 1000*T.weight z :=
    lt_of_not_ge fun hf => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _, hf⟩)
  have hinj : Set.InjOn (fun q => A.eval q v) G := by
    intro x hx y hy he
    by_contra hne
    have hsub : ({x,y} : Finset Q) ⊆ fiber A v (A.eval y v) := by
      rw [insert_subset_iff, singleton_subset_iff, mem_fiber, mem_fiber]
      exact ⟨he, rfl⟩
    have hle := sum_le_sum_of_subset (f := T.weight) hsub
    rw [sum_pair hne] at hle
    have hh := hlim v hearly (A.eval y v)
    change 1000 * (∑ i ∈ fiber A v (A.eval y v), T.weight i) ≤ 1300 * n at hh
    have := hw x hx
    have := hw y hy
    omega
  have he : #(A.image G v) = G.card := card_image_of_injOn hinj
  change #(A.image G v) + (B.card+1) ≤ n at hloss
  omega

/-- Some increase by one to four inputs is affordable at the unit
cost `price n s`. -/
lemma grow_four (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 300 ≤ Fintype.card Q) (hs : 3*s ≤ 2*Fintype.card Q)
    {w : List α} {x : Q} (hx : s ≤ #(fiber A w x)) :
    ∃ (i : ℕ) (u : List α) (p : Q), 1 ≤ i ∧ i ≤ 4 ∧
      u.length ≤ i * price (Fintype.card Q) s ∧ s+i ≤ #(fiber A (w ++ u) p) := by
  by_contra! h
  have hf : Stuck A w s := fun i hi hi' v hv y => h i v y hi hi' hv
  obtain ⟨T⟩ := hf.table hsync hsc hn hx
  exact T.contradiction hsync hsc hn hs

end TruthMines.Results.SetRendezvous.Column
