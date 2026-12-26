module

public import TruthMines.Results.TwoCycleReset.Contraction

/-!
# A large preimage on a specified cycle

We count the successive increases of the integer score when the
flow ratio is moderate. Otherwise we count lexicographic improvements
with the second coordinate truncated just above its bound at the
largest first count.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.TwoCycleReset

/-- Block budget for forcing more than s points from the first cycle
when both s and s times the ratio of cycle sizes are bounded by K. -/
def blocks (K D : ℕ) := 8 * (K+1)^2 * D

/-- Parameters for the two bounds on profiles. -/
structure Scale (n D E L : ℕ) : Prop where
  dpos : 0 < D
  epos : 0 < E
  square : n ≤ D*D
  product : 4*n ≤ E*D
  time : E*(3*L+2) ≤ D
  log : n ≤ 2^L

namespace Profiles

variable {n a b N M s K E D L : ℕ} {hit : ℕ → ℕ → ℕ → Prop}
    (P : Profiles n a b N M hit)

private lemma climb (r : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ → Prop)
    (q h : ℕ) (hh : 0 < h) (start : g 0 1 0)
    (step : ∀ t i j, t < q*h → g t i j →
      ∃ x y, g (t+h) x y ∧ r i j < r x y) :
    ∃ i j, g (q*h) i j ∧ q ≤ r i j := by
  suffices ∀ z ≤ q, ∃ i j, g (z*h) i j ∧ z ≤ r i j from this q le_rfl
  intro z
  induction z with
  | zero => exact fun _ => ⟨1,0,by simpa using start,Nat.zero_le _⟩
  | succ z ih =>
    intro hz
    obtain ⟨i,j,hg,hr⟩ := ih (by omega)
    obtain ⟨x,y,hxy,he⟩ := step _ _ _ (Nat.mul_lt_mul_of_pos_right hz (by omega)) hg
    exact ⟨x,y,by rwa [Nat.succ_mul],by omega⟩

private def upto (box : Finset (ℕ × ℕ)) (N M i j : ℕ) :=
  box.filter fun p => score N M p.1 p.2 < score N M i j

private lemma increase (box : Finset (ℕ × ℕ)) {i j x y : ℕ}
    (hij : (i,j) ∈ box) (he : score N M i j < score N M x y) :
    #(upto box N M i j) < #(upto box N M x y) := by
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨hb,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hb,lt_trans hp he⟩
  · intro hh
    exact lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨hij,he⟩))).2

include P

private lemma moderate (H : Scale n D E L) (hs : s ≤ K) (ha : s < a)
    (hK : s*b ≤ K*a) (hm : N ≤ D*M)
    (hc : ∀ x y, hit (blocks K D) x y → x ≤ s) : False := by
  let box := range (s+1) ×ˢ range (4*K*D+1)
  have hD := H.dpos
  have ht : (#box+1)*1 + D ≤ blocks K D := by
    simp only [box,card_product,card_range,mul_one,blocks]
    have h₁ := Nat.mul_le_mul_right (4*K*D+1) (Nat.add_le_add_right hs 1)
    have h₂ : K+1 ≤ (K+1)*D := Nat.le_mul_of_pos_right _ hD
    linarith only [h₁,h₂,Nat.zero_le (K^2*D),Nat.zero_le (K*D),hD]
  let g t i j := hit t i j ∧ 0 < i+j
  obtain ⟨i,j,_,hh⟩ := climb (fun x y => #(upto box N M x y)) g (#box+1) 1
    (by omega) ⟨P.start, by decide⟩ (by
      intro t i j he hij
      have hi := hc _ _ (P.mono (by omega) hij.1)
      have hj := P.second_bound hij.1 hK hs hD (P.le'.trans H.square) hm
        (fun x y hxy => hc _ _ (P.mono (by omega) hxy))
      obtain ⟨x,y,hxy,hu⟩ := P.improve hij.1 hij.2 (by omega)
      have hp : 0 < x+y := by
        by_contra! h
        simp [score,show x=0 by omega,show y=0 by omega] at hu
      exact ⟨x,y,⟨hxy,hp⟩,increase _ (mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_range.mpr (by omega)⟩) hu⟩)
  exact Nat.not_succ_le_self _ (hh.trans (card_filter_le _ _))

private lemma large (H : Scale n D E L) (hs : s ≤ K) (ha : s < a)
    (hK : s*b ≤ K*a) (hD : 2*K ≤ D) (hm : D*M < N)
    (hc : ∀ x y, hit (blocks K D) x y → x ≤ s) : False := by
  let r (i j : ℕ) := i*(K+2)+min j (K+1)
  let q := (s+1)*(K+2)
  have ht : q*(D+1) ≤ blocks K D := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hs 1)
      (by omega : K+2 ≤ 2*(K+1))) (by have := H.dpos; omega : D+1 ≤ 2*D)
    unfold q blocks
    linarith only [hh,Nat.zero_le ((K+1)^2*D)]
  have he : 4*b ≤ E*N := (Nat.mul_le_mul_left _ P.le').trans
    (H.product.trans (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ P.pos).trans hm.le)))
  have hb : 2*K*M ≤ N := (Nat.mul_le_mul_right _ hD).trans hm.le
  let g t i j := hit t i j ∧ 0 < i
  obtain ⟨i,j,hij,hh⟩ := climb r g q (D+1) (by omega) ⟨P.start, by decide⟩ (by
    intro t i j hlt hij
    have hi := hc _ _ (P.mono (by omega) hij.1)
    have hk := (Nat.mul_le_mul_right b hi).trans hK
    by_cases h : ∀ x y, hit (t+1) x y → x ≤ i
    · have hj := P.on_top hij.1 hk h
      obtain ⟨x,y,hxy,hu⟩ := P.lex_step hij.1 hij.2 (hi.trans_lt ha) hk hb H.epos he H.log H.time
      refine ⟨x,y,⟨hxy,by have := hij.2; omega⟩,?_⟩
      unfold r
      rcases hu with hu|⟨rfl,hu⟩
      · have : (i+1)*(K+2) ≤ x*(K+2) := Nat.mul_le_mul_right _ hu
        rw [Nat.succ_mul] at this
        omega
      · omega
    · push Not at h
      obtain ⟨x,y,hxy,hu⟩ := h
      have : (i+1)*(K+2) ≤ x*(K+2) := Nat.mul_le_mul_right _ hu
      rw [Nat.succ_mul] at this
      exact ⟨x,y,⟨P.mono (by omega) hxy,by omega⟩,by unfold r; omega⟩)
  have hi := hc _ _ (P.mono ht hij.1)
  have := Nat.mul_le_mul_right (K+2) hi
  unfold q r at hh
  rw [Nat.succ_mul] at hh
  omega

/-- Force a fiber containing strictly more than s points on the first
cycle. No bound on the size of the fiber on the other cycle is assumed. -/
theorem grow (H : Scale n D E L) (hs : s ≤ K) (ha : s < a)
    (hK : s*b ≤ K*a) (hD : 2*K ≤ D) :
    ∃ i j, hit (blocks K D) i j ∧ s < i := by
  by_contra! hc
  rcases le_or_gt N (D*M) with hm|hm
  · exact P.moderate H hs ha hK hm hc
  · exact P.large H hs ha hK hD hm hc

end Profiles
end TruthMines.Results.TwoCycleReset
