import EqualRankNativeTestScratch

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open NumberField Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (n : ℕ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL (n + 1) v
local notation "Kv" => finitePlaceIntegralSubgroup (n + 1) v
local notation "Nv" => Gn.N (n + 1) Fv

/-- Equal-rank JPSS test on the actual group, with `t = q ^ (-s)`.
The two coefficient functions will be the opposite-character spherical
Whittaker vectors. There is no half-rank determinant shift. -/
def equalRankGroupTest (A B : Gv → ℂ) (t : ℂ) (g : Gv) : ℂ :=
  A g * B g * sphericalRowTest v n (g (Fin.last n)) *
    t ^ v.ord (Gn.det g)

/-- The actual row cutoff retains left invariance of opposite-character
Whittaker products with the usual determinant test. -/
theorem equalRankGroupTest_left_invariant
    (A B : Gv → ℂ) (t : ℂ) (χ : Nv → ℂˣ)
    (hA : ∀ u : Nv, ∀ g : Gv, A (u.val * g) = (χ u : ℂ) * A g)
    (hB : ∀ u : Nv, ∀ g : Gv, B (u.val * g) = (↑((χ u)⁻¹) : ℂ) * B g)
    (hdet : ∀ u : Nv, v.ord (Gn.det u.val) = 0)
    (u : Nv) (g : Gv) :
    equalRankGroupTest v n A B t (u.val * g) = equalRankGroupTest v n A B t g := by
  have hΦ : sphericalRowTest v n ((u.val * g) (Fin.last n)) =
      sphericalRowTest v n (g (Fin.last n)) := by
    simpa using sphericalRowTest_eval_unipotent_compact v n u g (1 : Kv)
  have hχ : (χ u : ℂ) * (↑((χ u)⁻¹) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [equalRankGroupTest, hΦ, hA, hB, map_mul, FinPlace.ord_mul, hdet, zero_add]
  rw [mul_mul_mul_comm, hχ, one_mul]

theorem equalRankGroupTest_right_invariant
    (A B : Gv → ℂ) (t : ℂ)
    (hA : ∀ g : Gv, ∀ k : Kv, A (g * k.val) = A g)
    (hB : ∀ g : Gv, ∀ k : Kv, B (g * k.val) = B g)
    (hdet : ∀ k : Kv, v.ord (Gn.det k.val) = 0)
    (g : Gv) (k : Kv) :
    equalRankGroupTest v n A B t (g * k.val) = equalRankGroupTest v n A B t g := by
  have hΦ : sphericalRowTest v n ((g * k.val) (Fin.last n)) =
      sphericalRowTest v n (g (Fin.last n)) := by
    simpa using sphericalRowTest_eval_unipotent_compact v n (1 : Nv) g k
  simp only [equalRankGroupTest, hΦ, hA, hB, map_mul, FinPlace.ord_mul, hdet, add_zero]

theorem equalRankGroupTest_diagonal
    (A B : Gv → ℂ) (t : ℂ) (ℓ : Fin (n + 1) → ℤ) :
    let g := (diagonalInBorel (fun i => v.uniformizer ^ ℓ i)).val
    equalRankGroupTest v n A B t g =
      if 0 ≤ ℓ (Fin.last n) then A g * B g * t ^ v.ord (Gn.det g) else 0 := by
  dsimp only
  rw [equalRankGroupTest, sphericalRowTest_eval_uniformizer_diagonal]
  split_ifs <;> simp

/-- The right hyperspecial condition gives local constancy on the actual
matrix group, independently of any formula for the integral. -/
theorem equalRankGroupTest_isLocallyConstant
    (A B : Gv → ℂ) (t : ℂ)
    (hA : ∀ g : Gv, ∀ k : Kv, A (g * k.val) = A g)
    (hB : ∀ g : Gv, ∀ k : Kv, B (g * k.val) = B g)
    (hdet : ∀ k : Kv, v.ord (Gn.det k.val) = 0) :
    IsLocallyConstant (equalRankGroupTest v n A B t) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let e := Homeomorph.mulLeft g
  have hO : IsOpen (e '' (Kv : Set Gv)) :=
    e.isOpenMap _ (finitePlaceIntegralSubgroup_isOpen (n + 1) v)
  have hg : g ∈ e '' (Kv : Set Gv) :=
    ⟨1, (Kv).one_mem, mul_one _⟩
  filter_upwards [hO.mem_nhds hg] with w hw
  obtain ⟨k, hk, rfl⟩ := hw
  exact equalRankGroupTest_right_invariant v n A B t hA hB hdet g ⟨k, hk⟩

#print axioms equalRankGroupTest_left_invariant
#print axioms equalRankGroupTest_diagonal
#print axioms equalRankGroupTest_isLocallyConstant

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
