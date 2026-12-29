module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import TruthMines.Results.CompressWithAnother.PriceBalance
public import TruthMines.Core.Automata.ReachablePairs.Bounds
public import TruthMines.Core.Automata.ReachablePairs.Scales

/-!
# The cost of isolating a prescribed state

At a time scale where the minimum rank is nearly stationary, consider the
image `R` of a word realizing this rank. Steer `q` to a preimage of any given
vertex in a short extension of `R`. The resulting image omits every fast
neighbor of that vertex. The rank estimate bounds these omissions, so we
can apply the sparse reachable-pair count.

For corank `c` the two competing inequalities are `2T ≤ c²` and
`32T ≤ 19(n-c)n`, up to lower-order terms.
-/

@[expose] public section

open TruthMines.Core.Automata TruthMines.Core.Automata.ReachablePairs Finset


open scoped Classical

namespace TruthMines.Results.CompressWithAnother

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {q : Q} {T L t P h b e : ℕ}

variable [Nonempty Q]

private lemma Isolated.low_corank (hT : Isolated A q T)
    (hsync : A.IsSynchronizing) (hsc : A.IsStronglyConnected) (hn : 2 ≤ Fintype.card Q)
    (ht : L + Fintype.card Q + 2*P + t ≤ T)
    (hslow : A.maxCorankAtLength (2*L + Fintype.card Q + 2*P) ≤
      A.maxCorankAtLength L + e)
    (hb : 0 < b) (herr : 2*b^2*e ≤ Fintype.card Q)
    (hsep : 4*Fintype.card Q^2 ≤ b*h^2)
    (hP : b^b * Fintype.card Q < P) :
    2*t ≤ A.maxCorankAtLength L ^ 2 +
      (3*h + 9*e + 6 + b^b*e) * Fintype.card Q := by
  obtain ⟨v, hv, _, hc⟩ := A.exists_word_maxCorankAtLength hsync L
  let R := A.image univ v
  let n := Fintype.card Q
  let c := A.maxCorankAtLength L
  change R.card + c = n at hc
  have hrank (w : List α) (hw : w.length ≤ 2*L + Fintype.card Q + 2*P) :
      R.card ≤ #(A.image univ w) + e := by
    have hh := (A.corank_le_maxCorankAtLength hw).trans hslow
    change n - _ ≤ c + e at hh
    omega
  have hloss (u : List α) (hu : u.length ≤ 2*P) : R.card ≤ #(A.image R u) + e := by
    have hh := hrank (v ++ u) (by rw [List.length_append]; omega)
    rwa [A.image_append] at hh
  have hd (u : List α) (hu : u.length ≤ P) (x : Q) (hx : x ∈ A.image R u) :
      #(bipartiteAbove (A.AreMergedWithin (t+P)) (A.image R u) x) ≤ e := by
    obtain ⟨a, ha, hcut⟩ := hT.omissions (t := t+P) hsc (v ++ u)
      (by rw [List.length_append]; omega) x (by rwa [A.image_append])
    rw [A.image_append univ v u, ← show R = A.image univ v from rfl] at hcut
    have := hrank (a ++ (v ++ u)) (by simp only [List.length_append]; omega)
    have := A.card_image_le R u
    omega
  have hq : A.eval q v ∈ R := A.mem_image.mpr ⟨q,mem_univ _,rfl⟩
  obtain ⟨p, _, hp⟩ := exists_mem_ne (show 1 < #(univ : Finset Q) by simpa) q
  have hpv : A.eval p v ∈ R := A.mem_image.mpr ⟨p,mem_univ _,rfl⟩
  have hne : A.eval q v ≠ A.eval p v := fun he => hT p ⟨hp.symm, v, by omega, he⟩
  have hl := reachable_lower (t := t) hsync hq hpv hne (hT.image (by omega) hpv)
  have hu := hl.trans (sparse_reachable_count (by omega) ⟨_,hq⟩ hb herr hsep hP hloss hd)
  exact square_estimate hn hc hu

/-- A short reachable image witnesses the corank in the reachable-pair bound.
The constants are uniform over the automaton and the alphabet. -/
lemma short_image_pair_tradeoff (k : ℕ) (hk : 0 < k) :
    ∃ D C : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), A.IsSynchronizing → A.IsStronglyConnected →
      2 ≤ Fintype.card Q → ∀ (q : Q) (T : ℕ), Isolated A q T →
      ∃ (v : List α) (c : ℕ), v.length ≤ D*Fintype.card Q ∧
        #(A.image univ v)+c = Fintype.card Q ∧
        2*k*(T+1) ≤ k*c^2 + Fintype.card Q^2 + C*Fintype.card Q := by
  obtain ⟨D, hp⟩ := exists_uniform_scale_parameters k hk
  let C := 24*k + 4*k*D
  refine ⟨D, C, ?_⟩
  intro Q α _ _ _ A hsync hsc hn q T hT
  let n := Fintype.card Q
  obtain ⟨b, h, M, P, hM, hb, herr, _, hsep, hP, hscale, hcost⟩ := hp n (by dsimp [n]; omega)
  obtain ⟨L, hL, hu, hslow⟩ := slow_growth A P hM
  have hD : L ≤ D*n := hu.trans hscale
  let c := A.maxCorankAtLength L
  change 2 ≤ n at hn
  change 2*P+n ≤ L at hL
  obtain ⟨v, hv, _, hcard⟩ := A.exists_word_maxCorankAtLength hsync L
  refine ⟨v, c, hv.trans hD, hcard, ?_⟩
  let t := T - (L+n+2*P)
  let e := n/M
  have hlow : 2*t ≤ c^2 + (3*h + 9*e + 6 + b^b*e)*n := by
    by_cases ht : L+n+2*P ≤ T
    · exact hT.low_corank hsync hsc hn (by unfold t; change L+n+2*P+_ ≤ T; omega)
        hslow hb ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))).trans herr) hsep hP
    · rw [show t = 0 by unfold t; omega, mul_zero]
      exact Nat.zero_le _
  have herror : k * (3*h + 9*e + 6 + b^b*e) ≤ n + 22*k := by
    change 4*k*(12*e + 4*h + b^b*(6*e)) ≤ n + 16*k at hcost
    linarith only [hcost, Nat.zero_le (k*e), Nat.zero_le (k*h), Nat.zero_le (k*b^b*e)]
  have htime : 2*(T+1) ≤ 2*t + 4*D*n + 2*n := by
    unfold t
    rw [mul_assoc 4 D n]
    omega
  change 2*k*(T+1) ≤ k*c^2 + n^2 + C*n
  unfold C
  linarith only [Nat.mul_le_mul_left k htime, Nat.mul_le_mul_left k hlow,
    Nat.mul_le_mul_right n herror]

/-- Two bounds at a common corank, uniform over both the automaton and the
alphabet. The integer `k` sets the desired precision of the quadratic term. -/
lemma priced_tradeoff (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), A.IsSynchronizing → A.IsStronglyConnected →
      2 ≤ Fintype.card Q → ∀ (q : Q) (T : ℕ), Isolated A q T →
      ∃ c : ℕ, c ≤ Fintype.card Q ∧
        32*(T+1) + 19*c*Fintype.card Q ≤ 19*Fintype.card Q^2 + C*Fintype.card Q ∧
        2*k*(T+1) ≤ k*c^2 + Fintype.card Q^2 + C*Fintype.card Q := by
  obtain ⟨D, C, hh⟩ := short_image_pair_tradeoff k hk
  refine ⟨C+76*D+64, ?_⟩
  intro Q α _ _ _ A hsync hsc hn q T hT
  obtain ⟨v,c,hv,hcard,hsmall⟩ := hh A hsync hsc hn q T hT
  let n := Fintype.card Q
  have hc : c ≤ n := by change #(A.image univ v)+c=n at hcard; omega
  have hprice := hT.rank_price_bound hsync hsc hn v
  change 32*(T+1) ≤ 19*(#(A.image univ v)*n+4*v.length)+64*n at hprice
  refine ⟨c,hc,?_, ?_⟩
  · change 32*(T+1) + 19*c*n ≤ 19*n^2 + (C+76*D+64)*n
    linarith only [hprice,hv,congrArg (·*n) hcard,Nat.zero_le (C*n)]
  · change 2*k*(T+1) ≤ k*c^2+n^2+(C+76*D+64)*n
    linarith only [hsmall,Nat.zero_le (D*n),Nat.zero_le n]

/-- The original comparison follows by relaxing the first inequality. -/
lemma tradeoff (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), A.IsSynchronizing → A.IsStronglyConnected →
      2 ≤ Fintype.card Q → ∀ (q : Q) (T : ℕ), Isolated A q T →
      ∃ c : ℕ, c ≤ Fintype.card Q ∧
        T+1+c*Fintype.card Q ≤ Fintype.card Q^2 + C*Fintype.card Q ∧
        2*k*(T+1) ≤ k*c^2 + Fintype.card Q^2 + C*Fintype.card Q := by
  obtain ⟨C, hC⟩ := priced_tradeoff k hk
  refine ⟨C, ?_⟩
  intro Q α _ _ _ A hsync hsc hn q T hT
  obtain ⟨c, hc, hlarge, hsmall⟩ := hC A hsync hsc hn q T hT
  exact ⟨c, hc, by linarith only [hlarge, Nat.zero_le T, Nat.zero_le (C*Fintype.card Q)], hsmall⟩

end TruthMines.Results.CompressWithAnother
