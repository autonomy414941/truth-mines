module

public import TruthMines.SevenMonodromy.Eigenspace

/-!
# The five signed half-turns

The first generator has positive sign and the remaining four have
negative sign. Thus the finite cone generators act trivially on their
associated period planes.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

variable {K : Type} [Field K]

/-- Along the distinguished copy of the ternary space the involution is
a half-turn, with an optional central sign ε. The scalar n is half
the norm of the centre v. -/
def Turn (t : K) (a : Sq 6) (ε n : K) (v : Fin 3 → K) : Prop :=
  ternary t v v = 2*n ∧
  ∀ x : Fin 3 → K, n • (scalar K a *ᵥ embed t x) =
    ε • embed t (ternary t v x • v - n • x)

theorem turn0 {t : K} (ht : t^2 = -1 + 5*t) :
    Turn t local0 1 1 ![0,0,1] := by
  constructor
  · simp [ternary]
  intro x
  rw [map_sub, map_smul, map_smul]
  funext i
  fin_cases i <;>
    simp [ternary, embed, scalar_apply, local0, Entries.read, mulVec, dotProduct, Fin.sum_univ_succ]
    <;> grind

theorem turn1 (t : K) :
    Turn t local1 (-1) (t+1) ![1,0,0] := by
  constructor
  · simp [ternary]
  intro x
  rw [map_sub, map_smul, map_smul]
  funext i
  fin_cases i <;>
    simp [ternary, embed, scalar_apply, local1, Entries.read, mulVec, dotProduct, Fin.sum_univ_succ]
    <;> grind

theorem turn2 {t : K} (ht : t^2 = -1 + 5*t) :
    Turn t local2 (-1) (t+1) ![t,t+1,0] := by
  constructor
  · simp [ternary]
    grind
  intro x
  rw [map_sub, map_smul, map_smul]
  funext i
  fin_cases i <;>
    simp [ternary, embed, scalar_apply, local2, Entries.read, mulVec, dotProduct, Fin.sum_univ_succ]
    <;> grind

theorem turn3 {t : K} (ht : t^2 = -1 + 5*t) :
    Turn t local3 (-1) (t*(t+1)) ![2*t,3*t-1,t-1] := by
  constructor
  · simp [ternary]
    grind
  intro x
  rw [map_sub, map_smul, map_smul]
  funext i
  fin_cases i <;>
    simp [ternary, embed, scalar_apply, local3, Entries.read, mulVec, dotProduct, Fin.sum_univ_succ]
    <;> grind

theorem turn4 {t : K} (ht : t^2 = -1 + 5*t) :
    Turn t local4 (-1) (t*(t+1)) ![0,t,3*t-1] := by
  constructor
  · simp [ternary]
    grind
  intro x
  rw [map_sub, map_smul, map_smul]
  funext i
  fin_cases i <;>
    simp [ternary, embed, scalar_apply, local4, Entries.read, mulVec, dotProduct, Fin.sum_univ_succ]
    <;> grind

theorem Turn.orthogonal {t ε n : K} {a : Sq 6} {v : Fin 3 → K} (h : Turn t a ε n v)
    (hn : n ≠ 0) (x : Fin 3 → K) (hx : ternary t v x = 0) :
    scalar K a *ᵥ embed t x = (-ε) • embed t x := by
  have he := h.2 x
  rw [hx, zero_smul, zero_sub, map_neg, map_smul, smul_neg, smul_comm ε n, ← smul_neg,
    ← neg_smul] at he
  exact smul_right_injective _ hn he

end Period

end

end TruthMines.SevenMonodromy
