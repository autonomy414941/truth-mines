module

public import TruthMines.WilsonWeakCoupling.Chord
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Spectral counting for the adjoint covariant Laplacian

We use the real variational eigenvalue count of the kinetic operator in
Greensite et al., arXiv:hep-lat/0606008, equations (2.2)–(2.4), in an
ordinary four-dimensional Wilson background. The energy is in lattice
units with no bare mass term. This operator is also the metric of
infinitesimal gauge transformations. Its spectrum differs from the
physical transfer spectrum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonAdjoint

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.WilsonWeakCoupling
open scoped Quaternion Classical

abbrev Vertex (L : ℕ) := Site4D (fun _ => L)
abbrev Bonds (L : ℕ) := GaugeConfig 2 (fun _ => L)
abbrev Spin (L : ℕ) := Vertex L → ℍ

variable {L : ℕ} [NeZero L]

def sizeSq (v : Spin L) : ℝ := ∑ x, ‖v x‖ ^ 2

/-- Conjugation by a unit quaternion is the adjoint action on its
three-dimensional imaginary subspace. -/
def carry (U : SUN 2) (v : ℍ) : ℍ := quat U * v * quat U⁻¹

@[simp] theorem carry_norm (U : SUN 2) (v : ℍ) : ‖carry U v‖ = ‖v‖ := by
  rw [carry, norm_mul, norm_mul, quat_norm, quat_norm, one_mul, mul_one]

theorem carry_mul (U V : SUN 2) (v : ℍ) :
    carry (U*V) v = carry U (carry V v) := by
  simp only [carry, mul_inv_rev, quat_mul, mul_assoc]

@[simp] theorem carry_one (v : ℍ) : carry 1 v = v := by simp [carry]

theorem carry_dist (g : SUN 2) (v w : ℍ) : ‖carry g v - carry g w‖ = ‖v-w‖ := by
  rw [← carry_norm g (v-w)]
  simp only [carry, mul_sub, sub_mul]

def error (U : Bonds L) (v : Spin L) (x : Vertex L) (i : Fin 4) : ℝ :=
  ‖v x - carry (U (x,i)) (v (shiftSite x i))‖

/-- Quadratic form of the unshifted adjoint covariant Laplacian.
Every positively oriented bond occurs once. -/
def energy (U : Bonds L) (v : Spin L) : ℝ := ∑ x, ∑ i, error U v x i ^ 2

/-- Strict Rayleigh subspace. The condition on real parts restricts
the domain of the quadratic form to adjoint fields. -/
def Below (U : Bonds L) (E : ℝ) (S : Submodule ℝ (Spin L)) : Prop :=
  (∀ v ∈ S, ∀ x, (v x).re = 0) ∧
  (∀ v ∈ S, v ≠ 0 → energy U v < E * sizeSq v)

/-- Number of eigenvalues strictly below E, counted with multiplicity
using the variational definition. -/
def count (U : Bonds L) (E : ℝ) : ℕ :=
  ⨆ (S : Submodule ℝ (Spin L)) (_ : Below U E S), Module.finrank ℝ S

def density (L : ℕ) [NeZero L] (β E : ℝ) : ℝ :=
  wilsonExpectation 2 (fun _ => L) β (fun U => (count U E : ℝ)) / (L:ℝ)^4

theorem sizeSq_pos {v : Spin L} (hv : v ≠ 0) : 0 < sizeSq v := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _,
    pow_pos (norm_pos_iff.mpr hx) 2⟩

theorem energy_nonneg (U : Bonds L) (v : Spin L) : 0 ≤ energy U v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem count_le {U : Bonds L} {E : ℝ} {n : ℕ}
    (h : ∀ S, Below U E S → Module.finrank ℝ S ≤ n) : count U E ≤ n := by
  unfold count
  exact ciSup_le' fun S => ciSup_le' (h S)

theorem Below.le_count {U : Bonds L} {E : ℝ} {S : Submodule ℝ (Spin L)}
    (h : Below U E S) : Module.finrank ℝ S ≤ count U E := by
  have hb (T : Submodule ℝ (Spin L)) : BddAbove
      (Set.range (fun _ : Below U E T => Module.finrank ℝ T)) :=
    ⟨Module.finrank ℝ T, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hc : BddAbove (Set.range (fun T : Submodule ℝ (Spin L) =>
      ⨆ _ : Below U E T, Module.finrank ℝ T)) := by
    refine ⟨Module.finrank ℝ (Spin L), ?_⟩
    rintro _ ⟨T, rfl⟩
    exact ciSup_le' fun _ => T.finrank_le
  exact (le_ciSup (hb S) h).trans (le_ciSup hc S)

theorem count_mono (U : Bonds L) {E F : ℝ} (h : E ≤ F) :
    count U E ≤ count U F := by
  apply count_le
  intro S hS
  apply Below.le_count
  exact ⟨hS.1, fun v hv hn => (hS.2 v hv hn).trans_le
    (mul_le_mul_of_nonneg_right h (sizeSq_pos hn).le)⟩

end TruthMines.WilsonAdjoint
