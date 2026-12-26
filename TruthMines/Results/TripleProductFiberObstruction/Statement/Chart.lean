/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Operators
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The two last simple roots and the open chart

Use compact lifts on GL₄ × GL₂, as in the inner integral of
Getz–Gu–Hsu (arXiv:2608.09446v2), (6.2.1)–(6.2.4). The remaining
mirabolic coordinate is x in diag(x,1), the inverse Mellin variable
is t, and the frame is the identity.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.Operator NNReal

abbrev K := ↥ground
abbrev G (n : ℕ) := GeneralLinearGroup (Fin n) K

scoped instance proper : ProperSpace K := FiniteDimensional.proper ℚ_[19] K
scoped instance measurableK : MeasurableSpace K := borel K
scoped instance borelK : BorelSpace K := ⟨rfl⟩

scoped instance compactUnits : LocallyCompactSpace Kˣ :=
  Units.isOpenEmbedding_val.locallyCompactSpace

scoped instance matrixProper (n : ℕ) : ProperSpace (Matrix (Fin n) (Fin n) K) :=
  FiniteDimensional.proper ℚ_[19] _

scoped instance compactG (n : ℕ) : LocallyCompactSpace (G n) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

scoped instance measurableG (n : ℕ) : MeasurableSpace (G n) := borel (G n)
scoped instance borelG (n : ℕ) : BorelSpace (G n) := ⟨rfl⟩

/-- The compact additive group of elements of norm at most R. -/
def box (R : ℝ≥0) : AddSubgroup K where
  carrier := {w | ‖w‖ ≤ (R : ℝ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq] using ha

scoped instance compactBox (R : ℝ≥0) : CompactSpace ↥(box R) :=
  isCompact_iff_compactSpace.mp (by
    convert isCompact_closedBall (0 : K) (R : ℝ) using 1
    ext a
    simp [box,Metric.mem_closedBall])

/-- The frequency window centered at 1 for the additive box. -/
def window (R : ℝ≥0) : Set Kˣ := {t | ‖(t : K) - 1‖ * (R : ℝ) < 1}

def upper (w : K) : G 2 where
  val := !![1, w; 0, 1]
  inv := !![1, -w; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

def diag (x y : Kˣ) : G 2 where
  val := !![(x : K), 0; 0, (y : K)]
  inv := !![((x⁻¹ : Kˣ) : K), 0; 0, ((y⁻¹ : Kˣ) : K)]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

/-- Embed the two 2 × 2 blocks, with rows and columns in their usual order. -/
def block (y b : G 2) : G 4 :=
  Units.map (Matrix.reindexRingEquiv K (finSumFinEquiv (m := 2) (n := 2))).toMonoidHom
    (GeneralLinearGroup.mkOfDetNeZero (fromBlocks y.val 0 0 b.val)
      (by
        rw [det_fromBlocks_zero₂₁]
        exact mul_ne_zero (GeneralLinearGroup.det y).ne_zero (GeneralLinearGroup.det b).ne_zero))

def root (w : K) : G 4 := block 1 (upper w)

def argument (y : G 2) (t : Kˣ) : G 4 := block y (diag 1 t⁻¹)

scoped instance measurableUnits : MeasurableSpace Kˣ := borel Kˣ
scoped instance borelUnits : BorelSpace Kˣ := ⟨rfl⟩

/-- Probability Haar measure on the averaging box. -/
def boxMass (R : ℝ≥0) : Measure ↥(box R) :=
  Measure.addHaarMeasure ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩

/-- Integrate a frequency-shifted translate. -/
def shifted (D : InducingData) (R : ℝ≥0) (a : K) (φ : K → ℂ) : ℂ :=
  ∫ w, D.ψ (a * w.val) * φ w.val ∂boxMass R

/-- Restrictions on Whittaker families used for the input. Only the last
simple root is needed in either group. Normalization and smoothness at
a common level are imposed on the original vectors, before averaging. -/
structure Probes (D : InducingData) where
  main : Label → G 4 → ℂ
  aux : Label → G 2 → ℂ
  main_root : ∀ p w g, main p (root w * g) = D.ψ w * main p g
  aux_root : ∀ p w y, aux p (upper w * y) = D.ψ (-w) * aux p y
  main_one : ∀ᶠ g in nhds (1 : G 4), ∀ p, main p g = 1
  aux_one : ∀ p, aux p 1 = 1
  aux_level : ∀ᶠ k in nhds (1 : G 2), ∀ p y, aux p (y*k) = aux p y

/-- The two averages have different geometric meanings. A compact
section is translated on the left in the first group. The Whittaker
vector is translated on the right in the auxiliary group. -/
def kernel (D : InducingData) (W : Probes D) (R S : ℝ≥0) (p : Label)
    (g : G 4) (h : G 2) (x t : Kˣ) : ℂ :=
  let y := diag x 1 * h
  shifted D S (-1) (fun w => W.main p (argument y t * (root w * g))) *
    shifted D R 1 (fun w => W.aux p (y * upper w))

end TruthMines.Results.TripleProductFiberObstruction.Chart
