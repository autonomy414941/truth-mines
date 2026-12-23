module

public import TruthMines.OddRamifiedKugaSatake.PeriodMetric
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral decomposition for positive comparison operators

Equip the underlying real vector space with the positive period
metric. A symmetric operator positive for this metric has a basis
of eigenvectors with strictly positive real eigenvalues.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {q r : QuadraticForm ℝ U}

namespace Frame

variable {P : Frame q}

/-- Inner product data on the original real vector space. -/
@[instance_reducible] def positiveCore (P : Frame q) (hn : P.NegativeComplement) :
    InnerProductSpace.Core ℝ U where
  inner := P.metric
  conj_inner_symm x y := P.metric_comm y x
  re_inner_nonneg x := by
    change 0 ≤ P.metric x x
    by_cases hx : x = 0
    · rw [hx, metric]; simp [QuadraticMap.polar]
    exact (metric_pos hn hx).le
  add_left x y z := P.metric_add x y z
  smul_left x y t := P.metric_smul t x y
  definite x hx := by
    by_contra he
    exact (metric_pos hn he).ne' hx

theorem eigenbasis [FiniteDimensional ℝ U] (P : Frame q) (hn : P.NegativeComplement)
    (A : Module.End ℝ U) (hs : ∀ x y, P.metric (A x) y = P.metric x (A y))
    (hp : ∀ z, z ≠ 0 → 0 < P.metric (A z) z) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ U)) ℝ U, ∃ a : Fin (Module.finrank ℝ U) → ℝ,
      (∀ i, A (b i) = a i • b i) ∧ ∀ i, 0 < a i := by
  let : InnerProductSpace.Core ℝ U := P.positiveCore hn
  let : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ U := InnerProductSpace.ofCore (P.positiveCore hn).toCore
  have ha : A.IsSymmetric := hs
  let b := (ha.eigenvectorBasis rfl).toBasis
  let a := ha.eigenvalues rfl
  have he (i) : A (b i) = a i • b i := by
    simpa only [b, a, OrthonormalBasis.coe_toBasis, RCLike.ofReal_real_eq_id, id_eq] using
      ha.apply_eigenvectorBasis rfl i
  refine ⟨b, a, he, fun i => ?_⟩
  have h := hp (b i) (b.ne_zero i)
  rw [he, metric_smul] at h
  exact pos_of_mul_pos_left h (metric_pos hn (b.ne_zero i)).le

end Frame

end KS

end TruthMines.OddRamifiedKugaSatake
