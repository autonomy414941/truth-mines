module

public import TruthMines.Results.FiveBody.NewtonDerivative

/-!
# Work on the corrected binding energy

The sum is over the bodies outside the binary. Their displacements and
velocities are measured relative to the binary center. No bound on the
individual velocities inside the binary is required.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

def work (w : ι → ℝ) (y u : ι → Space) : ℝ := ∑ i, w i * (‖u i‖ / ‖y i‖^4)

namespace PairMass
variable (m : PairMass) (w : ι → ℝ)

def externalForce (x : Space) (y : ι → Space) : Space :=
  ∑ i, w i • m.perturbation x (y i)

def bias (x : Space) (y : ι → Space) : ℝ :=
  ∑ i, w i * m.correction x (y i)

def transfer (x : Space) (y u : ι → Space) : ℝ :=
  ∑ i, w i * ⟪m.residual x (y i),u i⟫

lemma corrected_deriv {x v : ℝ → Space} {y : ℝ → ι → Space} {u : ι → Space} {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (m.acceleration (x t) (m.externalForce w (x t) (y t))) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (u i) t)
    (hn : x t ≠ 0) (hn' : ∀ i, y t i ≠ 0) (hxy : ∀ i, ‖x t‖ ≤ ‖y t i‖/2) :
    HasDerivAt (fun s => m.energy (x s) (v s) + m.bias w (x s) (y s))
      (m.transfer w (x t) (y t) u) t := by
  have he := m.energy_deriv hx hv hn
  have hb := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (m.correction_deriv hx (hy i) (hn' i) (hxy i)).const_mul (w i))
  convert he.add hb using 1
  · rfl
  simp only [externalForce, transfer, sum_inner, real_inner_smul_left, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma bias_bound (hw : ∀ i, 0 ≤ w i) {x : Space} {y : ι → Space} {D : ℝ} (hd : 0 < D)
    (hxy : ‖x‖ ≤ D/2) (hy : ∀ i, D ≤ ‖y i‖) :
    |m.bias w x y| ≤ (∑ i, w i) * (m.total * (3 * ‖x‖^2 / D^3)) := by
  unfold bias
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hy i
  have h := m.correction_bound (norm_pos_iff.mp (hd.trans_le hi)) (hxy.trans (by gcongr))
  rw [abs_mul, abs_of_nonneg (hw i)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact h.trans (mul_le_mul_of_nonneg_left (by gcongr) m.total_pos.le)

lemma transfer_bound (hw : ∀ i, 0 ≤ w i) {x : Space} {y : ι → Space} (u : ι → Space)
    {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ∀ i, y i ≠ 0) (hxy : ∀ i, ‖x‖ ≤ ‖y i‖/2) :
    |m.transfer w x y u| ≤ (38*m.total*r^2) * work w y u := by
  unfold work transfer
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hw i)]
  have he : |⟪m.residual x (y i),u i⟫| ≤ ‖m.residual x (y i)‖ * ‖u i‖ := by
    simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (m.residual x (y i)) (u i)
  calc
    _ ≤ w i * ((m.total * (38*‖x‖^2 / ‖y i‖^4)) * ‖u i‖) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
        (m.residual_bound (hy i) (hxy i)) (norm_nonneg _))) (hw i)
    _ ≤ w i * ((m.total * (38*r^2 / ‖y i‖^4)) * ‖u i‖) := by
      have := m.total_pos
      have := hw i
      gcongr
    _ = _ := by ring

lemma radius_of_binding {x v : Space} {E : ℝ} (hE : 0 < E)
    (h : m.energy x v ≤ -E) : ‖x‖ ≤ m.a*m.b/E := by
  have he := (le_add_of_nonneg_left (mul_nonneg (half_pos m.μ_pos).le (sq_nonneg ‖v‖))).trans h
  by_cases hn : x = 0
  · rw [hn,norm_zero]
    exact (div_pos (mul_pos m.ha m.hb) hE).le
  rw [newton, mul_neg,neg_le_neg_iff, ← mul_div_assoc, mul_one] at he
  exact (le_div_iff₀' hE).mpr ((le_div_iff₀ (norm_pos_iff.mpr hn)).mp he)

end PairMass
end TruthMines.FiveBody
