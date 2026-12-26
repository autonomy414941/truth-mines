module

public import TruthMines.Results.TwoCycleReset.Compression
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

/-!
# A subcubic reset bound for automata with a two-cycle letter

For n states we prove
$\mathrm{rt}^4 \le 1031^4 \cdot 6400\, n^{11}(1+\lfloor\log_2 n\rfloor)$.
The trees, cycle lengths, other letters and alphabet size are unrestricted.

To sum compression costs use a potential proportional to $r/(r+R)$
at rank r. This combines the pair bound and the inverse-square bound
without a separate cut at a rounded rank.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.TwoCycleReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {n m D E L R : ℕ}

private lemma root_bounds (hn : 0 < n) :
    n ≤ (Nat.sqrt n + 1)^2 ∧ (Nat.sqrt n + 1)^2 ≤ 4*n := by
  refine ⟨(Nat.lt_succ_sqrt' _).le,?_⟩
  have hh := Nat.sqrt_le' n
  nlinarith [sq_nonneg ((Nat.sqrt n : ℤ)-1)]

lemma scales (hn : 0 < n) :
    ∃ D E, Scale n D E (Nat.log 2 n + 1) ∧ D^2 ≤ 400*n*(Nat.log 2 n + 1) := by
  let L := Nat.log 2 n + 1
  let D := 10*(Nat.sqrt (n*L)+1)
  let E := 4*n/D + 1
  have hl : 0 < L := Nat.succ_pos _
  have hln : L ≤ n := Nat.log_lt_self 2 hn.ne'
  have hb := root_bounds (Nat.mul_pos hn hl)
  have he : 100*n*L ≤ D*D := by unfold D; linarith only [hb.1]
  have h₀ : 0 < D := by unfold D; positivity
  have hu : 10*L ≤ D := by
    by_contra! h
    have := Nat.mul_lt_mul_of_lt_of_le h h.le (by omega)
    linarith only [this,he,Nat.mul_le_mul_right L hln]
  have hp : E*D ≤ 4*n+D := by
    unfold E
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨D,E,⟨h₀,Nat.succ_pos _,?_,?_,?_,(Nat.lt_pow_succ_log_self (by decide) _).le⟩,?_⟩
  · have := Nat.le_mul_of_pos_right (100*n) hl
    omega
  · rw [mul_comm E]
    exact (Nat.lt_mul_div_succ _ h₀).le
  · change E*(3*L+2) ≤ D
    apply Nat.le_of_mul_le_mul_right _ h₀
    have hh := Nat.mul_le_mul hp (by omega : 3*L+2 ≤ 5*L)
    linarith only [hh,Nat.mul_le_mul_right D hu,he,Nat.zero_le (D*D)]
  · change D^2 ≤ 400*n*L
    unfold D
    linarith only [hb.2]

lemma Scale.mono (hd : Scale n D E L) (hm : m ≤ n) : Scale m D E L :=
  ⟨hd.dpos,hd.epos,hm.trans hd.square,
    (Nat.mul_le_mul_left 4 hm).trans hd.product,hd.time,hm.trans hd.log⟩

private lemma pay {r s u v : ℕ} (hR : 0 < R) (hd : n*D ≤ R^2)
    (hs : s < r) (hu : u ≤ n^2) (hu' : r^2*u ≤ 514*n^3*D)
    (hv : (s+R)*v ≤ 1030*n^2*R*s) :
    (r+R)*(u+v) ≤ 1030*n^2*R*r := by
  have hw : (r+R)*(s+R)*u ≤ 1030*n^2*R^2 := by
    have h₁ : (r+R)*(s+R) ≤ 2*r^2 + 2*R^2 := by
      nlinarith [Nat.mul_le_mul_left (r+R) (Nat.add_le_add_right hs.le R),
        sq_nonneg ((r:ℤ)-R)]
    linarith only [Nat.mul_le_mul_right u h₁,hu',
      Nat.mul_le_mul_left (R^2) hu,Nat.mul_le_mul_left (514*n^2) hd]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < s+R)
  have h₂ : (s+1)*(1030*n^2*R^2) ≤ r*(1030*n^2*R^2) :=
    Nat.mul_le_mul_right _ hs
  linarith only [hw,h₂,Nat.mul_le_mul_left (r+R) hv]

private lemma shrink [Nonempty Q] (H : AtMostTwoCycles A c) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (hd : Scale (Fintype.card Q) D E L)
    (hR : 0 < R) (hD : Fintype.card Q * D ≤ R^2) (S : Finset Q) :
    ∃ w, (#S+R)*w.length ≤ 1030 * Fintype.card Q ^ 2 * R * #S ∧ #(A.image S w) ≤ 1 := by
  by_cases hm : 2 ≤ #S
  · obtain ⟨u,hu,hu',hl⟩ := compress H hc hs hd hm
    obtain ⟨v,hv,hz⟩ := shrink H hc hs hd hR hD (A.image S u)
    exact ⟨u++v,by rw [List.length_append]; exact pay hR hD hl hu hu' hv,
      by rwa [Automaton.image_append]⟩
  exact ⟨[],by simp,by simpa using Nat.le_of_lt_succ (lt_of_not_ge hm)⟩
termination_by #S

lemma strongly_connected [Nonempty Q] (H : AtMostTwoCycles A c) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (hd : Scale (Fintype.card Q) D E L)
    (hR : 0 < R) (hD : Fintype.card Q * D ≤ R^2) :
    A.resetThreshold ≤ 1030 * Fintype.card Q ^ 2 * R := by
  obtain ⟨w,hw,h⟩ := shrink H hc hs hd hR hD univ
  rw [card_univ] at hw
  refine (A.resetThreshold_le_of_card_image_le_one h).trans ?_
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Q))
  rw [mul_comm w.length]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hw

/-- Transfer the estimate to a possibly smaller sink component. -/
lemma at_scale [Nonempty Q] (H : AtMostTwoCycles A c) (hs : A.IsSynchronizing)
    (hd : Scale (Fintype.card Q) D E L)
    (hR : 0 < R) (hD : Fintype.card Q * D ≤ R^2) :
    A.resetThreshold ≤ 1031 * Fintype.card Q ^ 2 * R := by
  have hle : Fintype.card A.SinkState ≤ Fintype.card Q :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  obtain ⟨x,hx⟩ := A.sinkFinset_nonempty_of_isSynchronizing hs
  have : Nonempty A.SinkState := ⟨⟨x,hx⟩⟩
  have h := strongly_connected H.sink A.sinkAutomaton_isStronglyConnected
    (A.sinkAutomaton_isSynchronizing hs) (hd.mono hle) hR ((Nat.mul_le_mul_right _ hle).trans hD)
  have hsink : A.sinkAutomaton.resetThreshold ≤ 1030 * Fintype.card Q ^ 2 * R :=
    h.trans (by gcongr)
  have hl : (Fintype.card Q - #A.sinkFinset)^2 ≤ Fintype.card Q ^ 2 * R :=
    le_trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _) (Nat.le_mul_of_pos_right _ hR)
  linarith only [A.resetThreshold_le_sq_add_sinkAutomaton hs,hsink,hl]

/-- Subcubic reset threshold with at most two cycles of one letter.
Both cycles may have size proportional to the state count. -/
theorem two_cycle_reset_bound_proof [Nonempty Q] (A : Automaton Q α) (c : α)
    (H : AtMostTwoCycles A c) (hs : A.IsSynchronizing) :
    A.resetThreshold ^ 4 ≤
      1031^4 * 6400 * Fintype.card Q ^ 11 * (Nat.log 2 (Fintype.card Q) + 1) := by
  let n := Fintype.card Q
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨D,E,hd,h⟩ := scales hn
  let R := Nat.sqrt (n*D)+1
  obtain ⟨hl,hu⟩ := root_bounds (Nat.mul_pos hn hd.dpos)
  have hr : R^4 ≤ (4*n*D)^2 := by
    rw [show 4=2*2 by decide,pow_mul R]
    exact Nat.pow_le_pow_left (by rw [mul_assoc]; exact hu) _
  have he := at_scale H hs hd (R := R) (Nat.succ_pos _) hl
  refine (Nat.pow_le_pow_left he 4).trans ?_
  change (1031 * n^2 * R)^4 ≤ 1031^4 * 6400 * n^11 * (Nat.log 2 n + 1)
  linarith only [Nat.mul_le_mul_left (1031^4*n^8) hr,
    Nat.mul_le_mul_left (1031^4*16*n^10) h]

end TruthMines.Results.TwoCycleReset
