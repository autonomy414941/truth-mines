module

public import TruthMines.IdealOscillation.Crossing
public import TruthMines.IdealOscillation.Power

/-!
# Many pairs of opposite marker slices

For an even power k there are k boundary anchor pairs with odd
u coordinate between k and 3k. At each pair, the two opposite
scalar points give exactly the two copies of the marker ideal.
-/

@[expose] public section

namespace TruthMines.IdealOscillation

open Slot StanleyPowers StanleyDeficit AnalyticSpread Finset

variable {W : Type} {k : ℕ}

def edge (i : Fin k) (t : Bool) :=
  coord (k+1+2*i.val) (3*k-1-2*i.val) (if t then 0 else 2*k) (if t then 2*k else 0)

def sample (i : Fin k) (t : Bool) (x : W → ℕ) : Exp W := site t x (edge i t)

variable [Fintype W] [DecidableEq W] (J : Marker W)

theorem sample_iff (hk : k%2 = 0) (i : Fin k) (t : Bool) (x : W → ℕ) :
    sample i t x ∈ ordinary (ideal J) k ↔ x ∈ family J.D := by
  have := i.isLt
  rw [power_iff]
  cases t
  · have hq : quota k (edge i false) := by simp [quota,edge,coord]; omega
    have ha : needA k (edge i false) := by simp [needA,edge,coord]; omega
    have hb : ¬needB k (edge i false) := by simp [needB,edge,coord]; omega
    change (quota k (edge i false) ∧ (needA k (edge i false) → x ∈ family J.D) ∧
      (needB k (edge i false) → _)) ↔ _
    simp [hq,ha,hb]
  have hq : quota k (edge i true) := by simp [quota,edge,coord]; omega
  have ha : ¬needA k (edge i true) := by simp [needA,edge,coord]; omega
  have hb : needB k (edge i true) := by simp [needB,edge,coord]; omega
  change (quota k (edge i true) ∧ (needA k (edge i true) → _) ∧
    (needB k (edge i true) → x ∈ family J.D)) ↔ _
  simp [hq,ha,hb]

variable {J} {P : Finset (Space (Vars W))}

structure Pick (J : Marker W) (P : Finset (Space (Vars W))) (i : Fin k) (t : Bool) where
  space : Space (Vars W)
  mem : space ∈ P
  small : (active t space.free).card ≤ J.depth
  mark : Finset W
  hit : space.contains (sample i t (StanleyIdeal.flag mark))

theorem pick_exists (hp : Decomposes (ordinary (ideal J) k) P) (hk : k%2 = 0)
    (i : Fin k) (t : Bool) : Nonempty (Pick J P i t) := by
  obtain ⟨p,hp',hl,U,hu⟩ :=
    small_slice J hp (t := t) (s := edge i t) (sample_iff J hk i t)
  exact ⟨⟨p,hp',hl,U,hu⟩⟩

end TruthMines.IdealOscillation
