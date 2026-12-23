/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular

/-!
# Standard maximal-parabolic block patterns

The same block pattern specifies the unipotent radical at a finite place
and in adelic constant terms.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open TruthMines.Core.LinearAlgebra.GeneralLinear

/-- A function `f : Fin n → ℕ` defines the unipotent radical of a proper standard
parabolic subgroup of `GL_n` when it is monotone and non-constant (`∃ i j, f i < f j`). -/
def IsProperParabolicBlockFn {n : ℕ} (f : Fin n → ℕ) : Prop :=
  Monotone f ∧ ∃ i j : Fin n, f i < f j

/-- Block step function of the `(p, n - p)` standard maximal parabolic subgroup. -/
def maximalParabolicBlockFn (n p : ℕ) (i : Fin n) : ℕ :=
  if i.val < p then 0 else 1

/-- Unipotent radical pattern of the `(p, n - p)` standard maximal parabolic subgroup. -/
def maximalParabolicPattern (n p : ℕ) : Pattern n :=
  Pattern.ofLT (maximalParabolicBlockFn n p)

@[simp] theorem maximalParabolicPattern_lt {n p : ℕ} (i j : Fin n) :
    (maximalParabolicPattern n p).lt i j ↔ i.val < p ∧ p ≤ j.val := by
  simp only [maximalParabolicPattern, Pattern.ofLT_lt, maximalParabolicBlockFn]
  by_cases hi : i.val < p
  · by_cases hj : j.val < p
    · simp [hi, hj]
    · simp [hi, hj]
      omega
  · by_cases hj : j.val < p
    · simp [hi, hj]
    · simp [hi, hj]

theorem isProperParabolicBlockFn_maximal {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) :
    IsProperParabolicBlockFn (maximalParabolicBlockFn n p) := by
  refine ⟨?_, ⟨⟨0, by omega⟩, ⟨p, hpn⟩, ?_⟩⟩
  · intro i j hij
    dsimp [maximalParabolicBlockFn]
    have hij_val : i.val ≤ j.val := hij
    by_cases hi : i.val < p
    · by_cases hj : j.val < p <;> simp [hi, hj]
    · have hj : ¬ j.val < p := by omega
      simp [hi, hj]
  · dsimp [maximalParabolicBlockFn]
    have h0 : (0 : ℕ) < p := by omega
    simp [h0]

/-- The standard maximal-parabolic unipotent radical is upper unitriangular. -/
theorem maximalParabolicRadical_le_upperUnipotent {n p : ℕ}
    (R : Type*) [CommRing R] :
    (maximalParabolicPattern n p).grp R ≤ Gn.N n R := by
  intro g hg i j hij
  exact hg (fun h => hij (Pattern.full_lt i j |>.2
    (Fin.lt_def.mpr (lt_of_lt_of_le ((maximalParabolicPattern_lt i j).1 h).1
      ((maximalParabolicPattern_lt i j).1 h).2))))

/-- The inclusion of the same root-pattern radical into the full upper
unipotent subgroup. -/
abbrev maximalParabolicRadicalInclusion {n p : ℕ} (R : Type*) [CommRing R] :
    (maximalParabolicPattern n p).grp R →* Gn.N n R :=
  Subgroup.inclusion (maximalParabolicRadical_le_upperUnipotent R)

/-- Diagonal conjugation respects the actual maximal-parabolic radical. -/
theorem diag_conj_mem_maximalParabolicRadical {n p : ℕ}
    {R : Type*} [CommRing R] (a : Fin n → Rˣ)
    (u : (maximalParabolicPattern n p).grp R) :
    Gn.diag a * u.val * (Gn.diag a)⁻¹ ∈ (maximalParabolicPattern n p).grp R := by
  intro i j hij
  rw [Gn.diag_conj, u.property hij]
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.one_apply_ne h]

end TruthMines.Core.NumberTheory.Automorphic
