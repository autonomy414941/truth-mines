import TruthMines.CirculantEvenCycles.Defs
import TruthMines.CirculantEvenCycles.PathColoring
import TruthMines.CirculantEvenCycles.Invertible
import TruthMines.CirculantEvenCycles.TwistedTorus
import TruthMines.CirculantEvenCycles.PairPacking
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Main Theorems for Circulant Even Cycle Decompositions

This module exports the public theorems on even cycle decompositions (ecds) and the ecd index
of odd-order circulant graphs, resolving the complete `r = 1` case of Conjecture 5 of Alex Diko
and Ján Mazák, "Even cycle decompositions of small regular graphs" (`arXiv:2611.41240v1`,
November 2026), together with the odd-order parity obstructions (Proposition 18) and
rotation-merging theorems for `4r`-regular invertible and prime-order circulants.
-/

set_option autoImplicit false

namespace TruthMines.CirculantEvenCycles

open SimpleGraph

/-! ### Connectivity characterization of 4-regular circulant graphs -/

private lemma zmod_add_step_adj {n g : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (hg : (g : ZMod n) ∈ S) (hg0 : (g : ZMod n) ≠ 0) (u : ZMod n) :
    (circulantGraph n S).Adj u (u + (g : ZMod n)) := by
  refine ⟨?_, Or.inl ?_⟩
  · intro h
    exact hg0 (by
      calc (g : ZMod n) = (u + (g : ZMod n)) - u := by ring
        _ = u - u := by rw [← h]
        _ = 0 := by ring)
  · rw [show u + (g : ZMod n) - u = (g : ZMod n) by ring]
    exact hg

private lemma circulantGraph_reach_add_mul {n g : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (hg : (g : ZMod n) ∈ S) (hg0 : (g : ZMod n) ≠ 0) (u : ZMod n) (k : ℕ) :
    (circulantGraph n S).Reachable u (u + (k : ZMod n) * (g : ZMod n)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep := (zmod_add_step_adj hg hg0 (u + (k : ZMod n) * (g : ZMod n))).reachable
    have heq :
        u + (k : ZMod n) * (g : ZMod n) + (g : ZMod n) =
        u + ((k + 1 : ℕ) : ZMod n) * (g : ZMod n) := by
      push_cast
      ring
    rw [heq] at hstep
    exact ih.trans hstep

private lemma circulantFour_walk_castHom {n a b g : ℕ} [NeZero n]
    (hgn : g ∣ n) (hga : g ∣ a) (hgb : g ∣ b) :
    ∀ {u v : ZMod n}, (circulantFour n a b).Walk u v →
      ZMod.castHom hgn (ZMod g) u = ZMod.castHom hgn (ZMod g) v
  | _, _, .nil => rfl
  | u, _, .cons (v := w) hadj p' => by
    let red : ZMod n →+* ZMod g := ZMod.castHom hgn (ZMod g)
    have ha0 : (a : ZMod g) = 0 := by
      rcases hga with ⟨k, rfl⟩
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hb0 : (b : ZMod g) = 0 := by
      rcases hgb with ⟨k, rfl⟩
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hstep : red u = red w := by
      have hmem := hadj.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with (h | h) | (h | h)
      · have hr := congrArg red h
        rw [map_sub, map_natCast, ha0] at hr
        exact (sub_eq_zero.mp hr).symm
      · have hr := congrArg red h
        rw [map_sub, map_natCast, hb0] at hr
        exact (sub_eq_zero.mp hr).symm
      · have hr := congrArg red h
        rw [map_sub, map_natCast, ha0] at hr
        exact sub_eq_zero.mp hr
      · have hr := congrArg red h
        rw [map_sub, map_natCast, hb0] at hr
        exact sub_eq_zero.mp hr
    exact hstep.trans (circulantFour_walk_castHom hgn hga hgb p')

/-- A 4-regular simple circulant graph `C_n(a, b)` with `0 < a < b` and `2 * b < n` is connected
if and only if `Nat.gcd n (Nat.gcd a b) = 1`. -/
theorem circulantFour_connected_iff_gcd_eq_one {n a b : ℕ} [NeZero n]
    (ha : 0 < a) (hab : a < b) (hb : 2 * b < n) :
    (circulantFour n a b).Connected ↔ Nat.gcd n (Nat.gcd a b) = 1 := by
  constructor
  · intro hconn
    set g := Nat.gcd n (Nat.gcd a b)
    have hgn : g ∣ n := Nat.gcd_dvd_left n (Nat.gcd a b)
    have hga : g ∣ a := dvd_trans (Nat.gcd_dvd_right n (Nat.gcd a b)) (Nat.gcd_dvd_left a b)
    have hgb : g ∣ b := dvd_trans (Nat.gcd_dvd_right n (Nat.gcd a b)) (Nat.gcd_dvd_right a b)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
    have : NeZero g := ⟨by omega⟩
    rcases hconn (0 : ZMod n) (1 : ZMod n) with ⟨p⟩
    have h01 := circulantFour_walk_castHom hgn hga hgb p
    rw [map_zero, map_one] at h01
    by_contra hne
    have hg1 : 1 < g := by omega
    have hval := congrArg ZMod.val h01
    rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hg1] at hval
    omega
  · intro hconn
    have ha0 : (a : ZMod n) ≠ 0 := by
      intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : a < n), ZMod.val_zero] at hval
      omega
    have hb0 : (b : ZMod n) ≠ 0 := by
      intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : b < n), ZMod.val_zero] at hval
      omega
    have hbez1 : ((Nat.gcd a b : ℕ) : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
      Nat.gcd_eq_gcd_ab a b
    have hbez2 :
        ((Nat.gcd n (Nat.gcd a b) : ℕ) : ℤ) =
        (n : ℤ) * Nat.gcdA n (Nat.gcd a b) +
          ((Nat.gcd a b : ℕ) : ℤ) * Nat.gcdB n (Nat.gcd a b) :=
      Nat.gcd_eq_gcd_ab n (Nat.gcd a b)
    rw [hconn, hbez1] at hbez2
    have hcast := congrArg (Int.cast : ℤ → ZMod n) hbez2
    push_cast at hcast
    rw [ZMod.natCast_self, zero_mul, zero_add] at hcast
    let zA : ZMod n := (Nat.gcdA a b : ZMod n) * (Nat.gcdB n (Nat.gcd a b) : ZMod n)
    let zB : ZMod n := (Nat.gcdB a b : ZMod n) * (Nat.gcdB n (Nat.gcd a b) : ZMod n)
    have hz : zA * (a : ZMod n) + zB * (b : ZMod n) = 1 := by
      dsimp only [zA, zB]
      calc (Nat.gcdA a b : ZMod n) * (Nat.gcdB n (Nat.gcd a b) : ZMod n) * (a : ZMod n) +
           (Nat.gcdB a b : ZMod n) * (Nat.gcdB n (Nat.gcd a b) : ZMod n) * (b : ZMod n)
          = ((a : ZMod n) * (Nat.gcdA a b : ZMod n) + (b : ZMod n) * (Nat.gcdB a b : ZMod n)) *
              (Nat.gcdB n (Nat.gcd a b) : ZMod n) := by ring
        _ = 1 := hcast.symm
    have hreach0 : ∀ v : ZMod n, (circulantFour n a b).Reachable 0 v := by
      intro v
      let kA : ℕ := (v * zA).val
      let kB : ℕ := (v * zB).val
      have h1 : (circulantFour n a b).Reachable 0 (0 + (kA : ZMod n) * (a : ZMod n)) :=
        circulantGraph_reach_add_mul (Finset.mem_insert_self _ _) ha0 0 kA
      have h2 :
          (circulantFour n a b).Reachable
            (0 + (kA : ZMod n) * (a : ZMod n))
            (0 + (kA : ZMod n) * (a : ZMod n) + (kB : ZMod n) * (b : ZMod n)) :=
        circulantGraph_reach_add_mul
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hb0 _ kB
      have hend : 0 + (kA : ZMod n) * (a : ZMod n) + (kB : ZMod n) * (b : ZMod n) = v := by
        dsimp only [kA, kB]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        calc 0 + v * zA * (a : ZMod n) + v * zB * (b : ZMod n)
            = v * (zA * (a : ZMod n) + zB * (b : ZMod n)) := by ring
          _ = v * 1 := by rw [hz]
          _ = v := mul_one v
      rw [hend] at h2
      exact h1.trans h2
    exact SimpleGraph.Connected.mk fun u v => (hreach0 u).symm.trans (hreach0 v)

/-! ### Complete `r = 1` resolution of Conjecture 5 (`arXiv:2611.41240v1`) -/

/-- Every connected simple 4-regular circulant graph `C_n(a, b)` of odd order `n ≥ 7`
admits a 3-ecd. -/
theorem circulantFour_odd_hasThreeEcd {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : Nat.gcd n (Nat.gcd a b) = 1) :
    HasKEcd (circulantFour n a b) 3 := by
  by_cases hinv : Nat.Coprime a n ∧ Nat.Coprime b n
  · exact circulantFour_invertible_hasThreeEcd hodd hn ha hab hb hinv.1 hinv.2
  · exact circulantFour_noninvertible_hasThreeEcd hodd hn ha hab hb hconn hinv

/-- Every connected simple 4-regular circulant graph `C_n(a, b)` of odd order `n ≥ 7`
has ecd index `3`. -/
theorem circulantFour_odd_ecdIndex_eq_three {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : Nat.gcd n (Nat.gcd a b) = 1) :
    ecdIndex (circulantFour n a b) = (3 : ℕ) := by
  have hub : ecdIndex (circulantFour n a b) ≤ (3 : ℕ) :=
    ecdIndex_le_of_hasKEcd (circulantFour_odd_hasThreeEcd hodd hn ha hab hb hconn)
  have hodd_card : Odd (Fintype.card (ZMod n)) := by
    rw [ZMod.card]
    exact hodd
  have hlb : ((3 : ℕ) : ℕ∞) ≤ ecdIndex (circulantFour n a b) :=
    odd_order_two_k_regular_ecdIndex_ge (k := 2) (by omega) hodd_card
      (circulantFour_regular ha hab hb)
  exact le_antisymm hub hlb

/-- Graph-connectivity form of `circulantFour_odd_ecdIndex_eq_three`. -/
theorem circulantFour_odd_connected_ecdIndex_eq_three {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : (circulantFour n a b).Connected) :
    ecdIndex (circulantFour n a b) = (3 : ℕ) :=
  circulantFour_odd_ecdIndex_eq_three hodd hn ha hab hb
    ((circulantFour_connected_iff_gcd_eq_one ha hab hb).mp hconn)

/-- Complete `r = 1` classification for Conjecture 5 of Diko and Mazák (`arXiv:2611.41240v1`):
every connected simple 4-regular circulant graph `C_n(a, b)` of odd order is either `C_5(1, 2)`
(isomorphic to `K_5`, which has no ecd and ecd index `⊤`) or has `n ≥ 7` and ecd index `3`. -/
theorem circulantFour_odd_complete_classification {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : (circulantFour n a b).Connected) :
    (n = 5 ∧ a = 1 ∧ b = 2 ∧ ecdIndex (circulantFour n a b) = ⊤) ∨
    (7 ≤ n ∧ ecdIndex (circulantFour n a b) = (3 : ℕ)) := by
  rcases hodd with ⟨k, hk⟩
  by_cases hn5 : n = 5
  · left
    have ha1 : a = 1 := by omega
    have hb2 : b = 2 := by omega
    subst hn5
    subst ha1
    subst hb2
    exact ⟨rfl, rfl, rfl, circulantFour_five_ecdIndex_eq_top⟩
  · right
    have hn7 : 7 ≤ n := by omega
    exact ⟨hn7, circulantFour_odd_connected_ecdIndex_eq_three ⟨k, hk⟩ hn7 ha hab hb hconn⟩

/-! ### Odd-order parity obstructions (Proposition 18 of `arXiv:2611.41240v1`) -/

private lemma circulantGraph_natImage_regular {n : ℕ} [NeZero n]
    (S : Finset ℕ) (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n) :
    ∀ v : ZMod n,
      ((circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))).neighborFinset v).card =
        2 * S.card := by
  intro v
  let T : Finset (ZMod n) := S.image (fun x : ℕ => (x : ZMod n))
  have h0 : (0 : ZMod n) ∉ T := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hxS, hx0⟩
    have hx := hbounds x hxS
    have hval := congrArg ZMod.val hx0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : x < n), ZMod.val_zero] at hval
    omega
  have hdisj : Disjoint T (T.image (fun z => -z)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨w, hwT, hneg⟩
    rcases Finset.mem_image.mp hwT with ⟨y, hyS, rfl⟩
    have hx := hbounds x hxS
    have hy := hbounds y hyS
    have hsum : ((x + y : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, ← hneg, neg_add_cancel]
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : x + y < n), ZMod.val_zero] at hval
    omega
  have hcardT : T.card = S.card := by
    refine Finset.card_image_of_injOn fun x hx y hy heq => ?_
    have hxb := hbounds x hx
    have hyb := hbounds y hy
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : x < n), Nat.mod_eq_of_lt (by omega : y < n)] at hval
    exact hval
  rw [circulantGraph_regular h0 hdisj v, hcardT]

/-- Every simple `(4r + 2)`-regular circulant graph of odd order has an odd number of edges
and therefore admits no even cycle decomposition (Proposition 18 of `arXiv:2611.41240v1`). -/
theorem circulant_odd_four_r_plus_two_not_hasEcd {n r : ℕ} [NeZero n]
    (hodd : Odd n) (S : Finset ℕ) (hcard : S.card = 2 * r + 1)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n) :
    ¬ HasEcd (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) := by
  have hodd_card : Odd (Fintype.card (ZMod n)) := by
    rw [ZMod.card]
    exact hodd
  have hreg : ∀ v : ZMod n,
      ((circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))).neighborFinset v).card =
        4 * r + 2 := by
    intro v
    rw [circulantGraph_natImage_regular S hbounds v, hcard]
    omega
  exact odd_order_four_r_plus_two_not_hasEcd hodd_card hreg

/-- Every simple `4r`-regular circulant graph of odd order has ecd index at least `2r + 1`
(Proposition 4 and Proposition 18 of `arXiv:2611.41240v1`). -/
theorem circulant_odd_four_r_ecdIndex_ge {n r : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n) :
    ((2 * r + 1 : ℕ) : ℕ∞) ≤
      ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) := by
  have hodd_card : Odd (Fintype.card (ZMod n)) := by
    rw [ZMod.card]
    exact hodd
  have hreg : ∀ v : ZMod n,
      ((circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))).neighborFinset v).card =
        2 * (2 * r) := by
    intro v
    rw [circulantGraph_natImage_regular S hbounds v, hcard]
  exact odd_order_two_k_regular_ecdIndex_ge (k := 2 * r) (by omega) hodd_card hreg

/-! ### `4r`-regular invertible and prime-order rotation-merging theorems -/

/-- Every simple `4r`-regular circulant graph of odd order `n ≥ 7` with `64 * (r - 1) < n`
whose `2r` generators are all invertible modulo `n` has ecd index `2r + 1`. -/
theorem circulant_four_r_invertible_large_ecdIndex {n r : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (hn : 7 ≤ n) (hnr : 64 * (r - 1) < n)
    (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n ∧ Nat.Coprime x n) :
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  refine circulant_four_r_finset_ecdIndex (B := 8) hr hodd (by omega : 8 * 8 * (r - 1) < n)
    S hcard (fun x hx => ⟨(hbounds x hx).1, (hbounds x hx).2.1⟩) ?_
  intro a ha b hb hab
  exact circulantFour_invertible_hasThreeEcd_support_le_eight hodd hn
    (hbounds a ha).1 hab (hbounds b hb).2.1 (hbounds a ha).2.2 (hbounds b hb).2.2

/-- Every simple `4r`-regular circulant graph of prime order `p ≥ 7` with `64 * (r - 1) < p`
has ecd index `2r + 1`. -/
theorem circulant_four_r_prime_large_ecdIndex {p r : ℕ} [NeZero p]
    (hr : 1 ≤ r) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hpr : 64 * (r - 1) < p)
    (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < p) :
    ecdIndex (circulantGraph p (S.image (fun x : ℕ => (x : ZMod p)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  refine circulant_four_r_invertible_large_ecdIndex hr hodd hp7 hpr S hcard ?_
  intro x hx
  have hxb := hbounds x hx
  refine ⟨hxb.1, hxb.2, ?_⟩
  have hndvd : ¬ p ∣ x := fun hdvd => by
    have hle := Nat.le_of_dvd hxb.1 hdvd
    omega
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm

end TruthMines.CirculantEvenCycles
