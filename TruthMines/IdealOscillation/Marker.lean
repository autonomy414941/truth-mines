module

public import TruthMines.IdealOscillation.Products
public import TruthMines.HerzogComparison.Counterexample
public import TruthMines.StanleyPowers.Powers

/-!
# An auxiliary ideal with room on the quotient side

Take a squarefree ideal with a large reverse Stanley depth gap.
Optimize the ideal decomposition itself. A space of at most the
optimum dimension can always be found meeting a squarefree exponent.
This makes the later count independent of the power index.
-/

@[expose] public section

namespace TruthMines.IdealOscillation

open Finset StanleyDeficit AnalyticSpread StanleyPowers

variable {W : Type} [Fintype W]

def family (D : Set (Finset W)) := {x : W → ℕ | StanleyIdeal.supp x ∈ D}

structure Marker (W : Type) [Fintype W] [DecidableEq W] where
  D : Set (Finset W)
  depth : ℕ
  up : Up D
  room : depth + 3 ≤ Fintype.card W
  inside : Deep (family D) depth
  outside : Deep (family D)ᶜ (depth+3)
  short : ∀ P, Decomposes (family D) P →
    ∃ p ∈ P, p.free.card ≤ depth ∧ ∃ s, p.contains (StanleyIdeal.flag s)

variable [DecidableEq W]

private theorem short_on_cube {D : Set (Finset W)} (hu : Up D) {d : ℕ}
    (h : ¬Deep (family D) (d+1)) (P) (hp : Decomposes (family D) P) :
    ∃ p ∈ P, p.free.card ≤ d ∧ ∃ s, p.contains (StanleyIdeal.flag s) := by
  obtain ⟨Q,hq,hl⟩ := StanleyIdeal.squarefree_partition_hit (D := D) hp
  by_contra! hn
  obtain ⟨R,hr,hd⟩ := StanleyIdeal.lift_partition
    (fun s hs _ _ t h _ => hu s hs t h) hq
  apply h
  refine ⟨R,hr,fun p hmem => ?_⟩
  obtain ⟨q,hm,he⟩ := hd p hmem
  obtain ⟨p',hh,hs,hc⟩ := hl q hm
  rw [he]
  have hlt : d < p'.free.card := by
    by_contra! ht
    exact hn p' hh ht q.1 hc
  exact hlt.trans_le (card_le_card hs)

theorem marker_exists : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W), Nonempty (Marker W) := by
  classical
  obtain ⟨W, _, _, D, t, _, _, hu, ht, ⟨P,hp⟩, hs, ⟨Q,hq,hh⟩⟩ :=
    HerzogComparison.herzog_counterexample 2
  let d := Nat.findGreatest (Deep (family D)) (Fintype.card W)
  have hd : Deep (family D) d :=
    Nat.findGreatest_spec (Nat.zero_le _) (show Deep (family D) 0 from
      ⟨P,hp,fun _ _ => Nat.zero_le _⟩)
  obtain ⟨R,hr,hl⟩ := hd
  obtain ⟨p,hmem,hsmall⟩ := hs R hr
  have hd' := hl p hmem
  have hb : d+3 ≤ t := by omega
  have hn : ¬Deep (family D) (d+1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (by omega)
  exact ⟨W,inferInstance,inferInstance,⟨⟨D,d,hu,hb.trans ht,⟨R,hr,hl⟩,
    ⟨Q,hq,fun q h => hb.trans (hh q h)⟩,short_on_cube hu hn⟩⟩⟩

end TruthMines.IdealOscillation
