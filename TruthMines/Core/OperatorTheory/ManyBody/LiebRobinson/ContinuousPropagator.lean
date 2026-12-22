module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.Statement
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.Volterra

/-!
# Two-time evolution of a continuous Hermitian matrix family
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

/-- A continuous finite-dimensional Hermitian family has an actual unitary
two-time propagator. The coefficient is not assumed constant or commuting. -/
theorem exists_matrixPropagator (hab : a ≤ b) (H : ℝ → SpinOp d)
    (hHc : ContinuousOn H (Icc a b)) (hH : ∀ t ∈ Icc a b, (H t).IsHermitian) :
    ∃ U : ℝ → ℝ → SpinOp d, IsMatrixPropagator H a b U ∧
      ∀ s, Continuous (fun t => U t s) := by
  let K₀ : C(Icc a b, SpinOp d) :=
    ⟨fun t => (-Complex.I) • H t, by
      have hc : Continuous (fun t : Icc a b => H t) :=
        continuousOn_iff_continuous_domRestrict.mp hHc
      exact (continuous_const : Continuous (fun _ : Icc a b => (-Complex.I))).smul hc⟩
  let K : C(ℝ, SpinOp d) :=
    ⟨fun t => K₀ (projIcc a b hab t),
      K₀.continuous.comp continuous_projIcc⟩
  have hK (t : ℝ) : ‖K t‖ ≤ ‖K₀‖ :=
    ContinuousMap.norm_coe_le_norm K₀ (projIcc a b hab t)
  have hKat (t : ℝ) (ht : t ∈ Icc a b) : K t = (-Complex.I) • H t := by
    change K₀ (projIcc a b hab t) = _
    rw [projIcc_of_mem hab ht]
    rfl
  have hKstar (t : ℝ) (ht : t ∈ Icc a b) : star (K t) = -K t := by
    have hs : star (H t) = H t := hH t ht
    rw [hKat t ht, star_smul, hs]
    simp
  obtain ⟨u, huc, hua, hu⟩ := Volterra.exists_linear_evolution hab K (1 : SpinOp d)
    (norm_nonneg K₀) (fun t _ => hK t)
  have hleft (t : ℝ) (ht : t ∈ Icc a b) : star (u t) * u t = 1 :=
    Volterra.star_mul_self_of_skew K u hua hu hKstar t ht
  have hright (t : ℝ) (ht : t ∈ Icc a b) : u t * star (u t) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr (hleft t ht))
  let U := fun t s : ℝ => u t * star (u s)
  refine ⟨U, ⟨fun t ht => hright t ht, ?_, ?_, ?_⟩, fun s => huc.mul continuous_const⟩
  · intro t ht s hs
    rw [Matrix.mem_unitaryGroup_iff]
    change (u t * star (u s)) * star (u t * star (u s)) = 1
    rw [star_mul, star_star]
    calc
      _ = u t * (star (u s) * u s) * star (u t) := by simp only [mul_assoc]
      _ = 1 := by rw [hleft s hs, mul_one, hright t ht]
  · intro s hs t ht
    apply HasDerivAt.hasDerivWithinAt
    simpa only [U, hKat t ht, smul_mul_assoc, mul_assoc] using
      (hu t ht).mul_const (star (u s))
  · intro t ht r hr s hs
    change (u t * star (u r)) * (u r * star (u s)) = u t * star (u s)
    calc
      _ = u t * (star (u r) * u r) * star (u s) := by simp only [mul_assoc]
      _ = _ := by rw [hleft r hr, mul_one]

theorem Interaction.continuousOn_hamiltonian (Φ : Interaction d a b) :
    ContinuousOn Φ.hamiltonian (Icc a b) :=
  continuousOn_finsetSum _ fun Z _ => Φ.continuousOn_term Z

theorem Interaction.isHermitian_hamiltonian (Φ : Interaction d a b)
    (t : ℝ) (ht : t ∈ Icc a b) : (Φ.hamiltonian t).IsHermitian := by
  change star (Φ.hamiltonian t) = Φ.hamiltonian t
  unfold Interaction.hamiltonian
  rw [star_sum]
  exact Finset.sum_congr rfl fun Z _ => Φ.isHermitian_term Z t ht

/-- The finite spin Hamiltonian induces the propagator in the target statement. -/
theorem Interaction.exists_propagator (Φ : Interaction d a b) (hab : a ≤ b) :
    ∃ U : ℝ → ℝ → SpinOp d, IsPropagator Φ U ∧ ∀ s, Continuous (fun t => U t s) :=
  exists_matrixPropagator hab Φ.hamiltonian Φ.continuousOn_hamiltonian Φ.isHermitian_hamiltonian

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
