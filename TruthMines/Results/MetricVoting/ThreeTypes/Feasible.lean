module

public import TruthMines.Results.MetricVoting.ThreeTypes.Columns
public import TruthMines.Results.MetricVoting.ThreeTypes.Near
import Mathlib.Tactic.Linarith

/-! # All three families of ballot tests can be passed simultaneously -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes.Ballots

open Finset Prefix
open scoped Classical

variable {C : Type} [Fintype C] {a : Vec} {L : ℝ}

theorem feasible (B : Ballots C) (hc : Certificate) (hf : TwoLevel.Family 0 (1+2*L))
    (hL : ref ≤ L) (hl : L ≤ 0.557)
    (ha : ∀ v, 0 < a v) (hs : ∑ v, a v = 1)
    (lead : ref * (∑ v, a v / (1-a v)) < 1) :
    ∃ p, B.Pass a L p := by
  by_contra hn
  obtain ⟨w,hw,off,cols⟩ := B.separate hn
  let W : Weights B := ⟨w,hw,off⟩
  have high (j : C) := W.raw_gt (a:=a) (L:=L) j (cols j)
  have hn (i : I) := (ha i).le
  apply exclude hc hf hL hl B.valid B.first ha hs lead W.xn W.hn W.bn
    (group_nn B.σ W.un) (group_allowed B.allowed W.u) W.combined W.support
  · intro i
    rw [total_group]
    exact (high _).trans_le (W.leader_bound hn i)
  · rw [total_group,regroup]
    exact average (P:=B.tailOrder) hn hs W.un (fun j => (high _).le.trans (W.tail_bound hn j))
  intro v t d vt vd td _ c he ac bc
  have ec : 0 ≤ c := by rcases he with rfl|rfl <;> norm_num
  have tr : Three v t d := ⟨vt,vd,td⟩
  have mono := target_mono hL (mass_nn W.un) hn hs W.xn W.hn W.bn
  apply Prefix.check tr (B.wait tr) B.tail_inj hn hs W.un (W.zn d) rfl (W.subweight d)
    (B.front_initial t) (B.slot_initial v d) ec ac bc
  exact fun j => mono.trans ((high _).le.trans (W.exact_term hn v d j))

end TruthMines.MetricVoting.ThreeTypes.Ballots
