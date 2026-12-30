module

public import TruthMines.Results.FourRendezvous.Fibers
public import TruthMines.Results.FourRendezvous.PairBounds
public import TruthMines.Core.Automata.ReachablePairs.NoTripleBound
public import TruthMines.Core.Automata.SubsetReset.HallPlateau

/-!
# Balancing the time of the first triple against the remaining time

Let `j` be the shortest length producing a triple and `t` the time
remaining before four states meet, after a linear allowance. Write `c`
for the corank at the chosen short scale. Suppressing errors, we have
`2j ≤ c²` and either `j` is short or `4j + 4c² ≤ n²`.

The global count gives `6t ≤ n²` in the case `3c ≤ n`. The sparse count
gives `2t ≤ c²`, and the absence of a four-element fiber forces `3c ≤ 2n`.
In both cases `18(j+t) ≤ 4n²`, up to the stated errors.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.ReachablePairs

open TruthMines.Core.Automata.SubsetReset TruthMines.Core.Automata.SubsetReset.Hall

namespace TruthMines.Results.FourRendezvous

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
  {q L n e r P b h j t T c E : ℕ}

omit [Nonempty Q] in
private lemma first_triple (hsync : A.IsSynchronizing) (hn : 3 ≤ Fintype.card Q) :
    ∃ (w : List α) (x : Q), 3 ≤ #{q | A.eval q w = x} ∧
      ∀ i, i < w.length → NoTriple A i := by
  classical
  have hex : ∃ i : ℕ, ¬ NoTriple A i := by
    obtain ⟨v,y,he⟩ := hsync
    refine ⟨v.length,fun f => ?_⟩
    have := f v le_rfl y
    simp [he] at this
    omega
  let k := Nat.find hex
  have hs : ¬ NoTriple A k := Nat.find_spec hex
  unfold NoTriple FiberBound at hs
  push Not at hs
  obtain ⟨w,hw,x,hx⟩ := hs
  exact ⟨w,x,hx,fun i hi => not_not.mp (Nat.find_min hex (hi.trans_le hw))⟩

private lemma first_time (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 4 ≤ Fintype.card Q) (hfirst : ∀ i, i < j → NoTriple A i)
    (hL : 2*P + Fintype.card Q ≤ L)
    (hslow : A.maxCorankAtLength (6*L) ≤ A.maxCorankAtLength L + r)
    (hb : 0 < b) (herr : 4*b^2*r ≤ Fintype.card Q) (hsmall : 10*r < h)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P) :
    2*j ≤ A.maxCorankAtLength L ^ 2 +
        (12*r + 4*h + b^b*(6*r))*Fintype.card Q + 10*L ∧
      (j ≤ L ∨ 4*j + 4*A.maxCorankAtLength L ^ 2 ≤ Fintype.card Q^2 + 11*L) := by
  constructor
  · by_cases hj : 5*L < j
    · have h₁ := low_corank_bound (t := j-5*L) hsync hsc (by omega)
        (hfirst (j-1) (by omega)) (by omega : 1 ≤ L) (P := P) (by omega)
        ((A.maxCorankAtLength_mono (by omega)).trans hslow) hb herr hsmall hsep hP
      omega
    · omega
  · by_cases hj : j ≤ L
    · exact .inl hj
    have := high_corank_bound hsync (by omega)
      (hfirst (j-1) (by omega)) (by omega : L ≤ j-1)
    exact .inr (by omega)

private lemma balance (hc : 3*c ≤ 2*n)
    (h₁ : 2*j ≤ c^2 + E + 10*L) (h₂ : j ≤ L ∨ 4*j + 4*c^2 ≤ n^2 + 11*L)
    (h₃ : (3*c ≤ n ∧ 6*t ≤ n^2 + 3*E) ∨ 2*t ≤ c^2 + E) :
    18*(j+t) ≤ 4*n^2 + 18*E + 180*L := by
  rcases h₃ with ⟨hc',ht⟩ | ht
  · linarith only [h₁, ht, Nat.pow_le_pow_left hc' 2, Nat.zero_le L]
  rcases h₂ with hj | hj
  · linarith only [hj,ht,Nat.pow_le_pow_left hc 2,Nat.zero_le L,Nat.zero_le E]
  · linarith only [h₁,hj,ht,Nat.zero_le L,Nat.zero_le (n^2)]

/-- Bound with finite parameters. Precision of the degree estimate is
controlled by `q` and precision of the corank estimate by `e`. -/
lemma noFour_at_scale (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected)
    (hn : 4 ≤ Fintype.card Q) (hT : NoFour A T)
    (hL : 2*P + Fintype.card Q ≤ L)
    (hslow : A.maxCorankAtLength (6*L) ≤ A.maxCorankAtLength L + e)
    (hq : 0 < q) (he : steps q * e ≤ Fintype.card Q)
    (hr : 8*(Fintype.card Q/q+1) + e ≤ r)
    (hb : 0 < b) (herr : 4*b^2*r ≤ Fintype.card Q) (hsmall : 10*r < h)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P) :
    18*T ≤ 4*Fintype.card Q^2 + 18*(12*r+4*h+b^b*(6*r)+6)*Fintype.card Q +
      (300 + 72*steps q)*L := by
  by_cases hTL : T < L
  · have := Nat.mul_le_mul_right L (show 18 ≤ 300 + 72*steps q by omega)
    omega
  let n := Fintype.card Q
  let c := A.maxCorankAtLength L
  let E := (12*r+4*h+b^b*(6*r)+6)*n
  obtain ⟨v,hv,_,hc⟩ := A.exists_word_maxCorankAtLength hsync L
  let R := A.image univ v
  change R.card + c = n at hc
  change 4 ≤ n at hn
  change 2*P+n ≤ L at hL
  have hc' : 3*c ≤ 2*n := by
    have : n ≤ 3*R.card := hT.rank (hv.trans (le_of_not_gt hTL))
    omega
  obtain ⟨w,x,hx,hfirst⟩ := first_triple hsync (by omega)
  obtain ⟨h₁,h₂⟩ := first_time hsync hsc hn hfirst hL
    (hslow.trans (Nat.add_le_add_left (by omega : e ≤ r) _)) hb herr hsmall hsep hP
  let B := 2*L
  let t := T - (w.length+v.length+P+2*B+steps q*(2*B))
  have h₃ : (3*c ≤ n ∧ 6*t ≤ n^2 + 3*E) ∨ 2*t ≤ c^2 + E := by
    by_cases ht : t = 0
    · exact .inr (by omega)
    have htime : w.length+v.length+(t+P+2*B+steps q*(2*B)) ≤ T := by
      unfold t at *
      omega
    obtain ⟨X,Y,f,hsize⟩ := hT.after_triple htime hx
    have hloss (u : List α) (hu : u.length ≤ 2*B) : R.card ≤ #(A.image R u) + e := by
      have hh := (A.corank_le_maxCorankAtLength
        (show (v ++ u).length ≤ 6*L by rw [List.length_append]; unfold B at hu; omega)).trans hslow
      change n - #(A.image univ (v ++ u)) ≤ c + e at hh
      rw [A.image_append] at hh
      change n - #(A.image R u) ≤ c + e at hh
      omega
    have hB : n + 1 + v.length ≤ B := by
      have : 0 < P := Nat.zero_lt_of_lt hP
      unfold B
      omega
    have herr' : 2*b^2*r ≤ n := by change 4*b^2*r ≤ n at herr; linarith
    change 2*n ≤ 3*(X.card+Y.card) at hsize
    have hu := rectangle_time hsync hsc (by omega) rfl hc hB (by unfold B; omega : P ≤ B)
      hq he hr hloss hb herr' hsep hP f (by omega)
    rcases hu with ⟨hxy,hu⟩ | hu
    · change X.card + Y.card < R.card at hxy
      change 2*t+n*(X.card+Y.card) ≤ n^2 + n*r at hu
      refine .inl ⟨by omega,?_⟩
      have hE : r*n ≤ E := Nat.mul_le_mul_right _ (by omega)
      linarith only [hu,hE,Nat.mul_le_mul_left n hsize]
    · refine .inr (hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right n ?_) (c^2)))
      linarith only [Nat.zero_le r, Nat.zero_le h, Nat.zero_le (b^b*r)]
  have h₁' : 2*w.length ≤ c^2 + E + 10*L :=
    h₁.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right n (by omega)) _) _)
  have hh := balance hc' h₁' h₂ h₃
  have hcut : T ≤ w.length + t + 6*L + steps q*(2*B) := by unfold t B; omega
  change 18*T ≤ 4*n^2 + 18*(12*r+4*h+b^b*(6*r)+6)*n + (300 + 72*steps q)*L
  unfold E at hh
  unfold B at hcut
  linarith only [hh,hcut,Nat.zero_le L]

end TruthMines.Results.FourRendezvous
