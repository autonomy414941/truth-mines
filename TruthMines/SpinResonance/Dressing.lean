module

public import TruthMines.SpinResonance.Eigenlabels
public import TruthMines.SpinResonance.LocalPair

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

variable {w : Sites N → ℝ} {U : Frame N}

/-- The operator in energy coordinates. -/
def dress (U : Frame N) (A : Op N) : Op N := pull U.symm A

@[simp] theorem dress_apply (U : Frame N) (A : Op N) (u : Spin N) :
    dress U A (U u) = U (A u) := by
  simp [dress, pull_apply]

/-- A relaxation of support in a ball. Matrix elements cannot change
any more distant bit. Arbitrary dependence on all bit values is allowed. -/
def NoFarChanges (loc : Sites N → ℤ) (p : ℤ) (d : ℕ) (A : Op N) : Prop :=
  ∀ i, (d : ℤ) ≤ 2*|loc i-p| → bracket (occupancy i) A = 0

def Spreads (U : Frame N) (loc : Sites N → ℤ) (p : ℤ) (d : ℕ) : Prop :=
  ∀ A : Op N, NoFarChanges loc p d A →
    1/2 < ‖(dress U (flip N p) - A) (U (vacuum N))‖

theorem pull_bracket {P A : Op N} (h : bracket P A = 0) :
    bracket (pull U P) (pull U A) = 0 := by
  apply LinearMap.ext
  intro u
  apply U.injective
  simp only [bracket, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    apply_pull, LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun h (U u)

theorem spread_of_leakage (hU : Diagonalizes w U) {loc : Sites N → ℤ} {p : ℤ} {d : ℕ}
    (h : Leakage hU.labels loc p d) : Spreads U loc p d := by
  intro A hA
  obtain ⟨s,hs,hgap,_⟩ := h
  have he := hgap (pull U A) (fun i hi => pull_bracket (hA i (hs i hi)))
  rw [← U.norm_map, LinearMap.sub_apply, map_sub, apply_pull] at he
  rwa [LinearMap.sub_apply, dress_apply]

/-- At every extending volume, every unitary diagonalizer and every
assignment of output bit centers fails at one of the chosen two sites. -/
theorem Forced.diagonalizers {ω : ℤ → ℝ} {x : ℤ} {n : ℕ} (hf : Forced ω x n)
    (hN : x + n + 1 + buffer n ≤ N) :
    (∃ U, Diagonalizes (fields N ω) U) ∧
    ∀ U, Diagonalizes (fields N ω) U → ∀ loc : Sites N → ℤ,
      Spreads U loc x (n+1) ∨ Spreads U loc (x+n+1) (n+1) := by
  refine ⟨exists_diagonalizer _, ?_⟩
  intro U hU loc
  exact (hf N hN hU.labels loc).imp (spread_of_leakage hU) (spread_of_leakage hU)

end TruthMines.SpinResonance
