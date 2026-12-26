module

public import TruthMines.Results.SharpBias.Statement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic

/-!
# Statements for Non-Convergence of Analytic Rank Modulo Primes
-/

@[expose] public noncomputable section

namespace TruthMines.Results.PrimeRank

open Filter SharpBias
open scoped Topology

abbrev D := Fin 4

def coeff : D → D → D → ℤ :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,0,0], ![0,0,0,0]],
    ![![0,-1,0,0], ![1,0,0,0], ![0,0,0,0], ![0,0,0,0]],
    ![![0,0,1,0], ![0,0,0,-1], ![1,0,0,0], ![0,-1,0,0]],
    ![![0,0,0,1], ![0,0,1,0], ![0,1,0,0], ![1,0,0,0]]]

abbrev Idx (r : ℕ) := Fin r × D

def blocks (r : ℕ) (o i j : Idx r) : ℤ :=
  if o.1 = i.1 ∧ o.1 = j.1 then coeff o.2 i.2 j.2 else 0

def reduce (F : Type) [Field F] {I : Type} (T : I → I → I → ℤ) (o i j : I) : F :=
  (T o i j : F)

abbrev Prime := {p : ℕ // p.Prime}

def modRank {I : Type} [Fintype I] (T : I → I → I → ℤ) (p : Prime) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  analyticRank (reduce (ZMod p.val) T)

def Claim.lower_limit : Prop :=
  ∀ r : ℕ, liminf (modRank (blocks r)) atTop = 3 * r

def Claim.upper_limit : Prop :=
  ∀ r : ℕ, limsup (modRank (blocks r)) atTop = 4 * r

/-- An additive gap of `r` for the `r`-fold block diagonal tensor. -/
def Claim.gap : Prop :=
  ∀ r : ℕ, limsup (modRank (blocks r)) atTop - liminf (modRank (blocks r)) atTop = r

/-- Already the 4 by 4 by 4 integer array fails to have a limit. -/
def Claim.no_limit : Prop :=
  ∀ a : ℝ, ¬ Tendsto (modRank coeff) atTop (𝓝 a)

end TruthMines.Results.PrimeRank
