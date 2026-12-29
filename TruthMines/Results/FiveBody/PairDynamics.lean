module

public import TruthMines.Results.FiveBody.Jacobi
public import TruthMines.Results.FiveBody.BindingWork

/-!
# From particle equations to relative motion
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Acceleration at q due to a finite family of sources. -/
def field (w : ι → ℝ) (Q : ι → Space) (q : Space) :=
  ∑ i, w i • grav (Q i - q)

namespace PairMass
variable (m : PairMass) (w : ι → ℝ)

lemma particle_one (q₁ q₂ Q : Space) :
    Q - m.center q₁ q₂ + m.l • (q₂-q₁) = Q-q₁ := by
  rw [center]
  abel

lemma particle_two (q₁ q₂ Q : Space) :
    Q - m.center q₁ q₂ + m.r • (q₂-q₁) = Q-q₂ := by
  rw [right_center]
  abel

lemma field_difference (q₁ q₂ : Space) (Q : ι → Space) :
    field w Q q₂ - field w Q q₁ =
      m.externalForce w (q₂-q₁) (fun i => Q i - m.center q₁ q₂) := by
  simp only [externalForce,perturbation,particle_two,particle_one]
  simp only [smul_sub,Finset.sum_sub_distrib,field]

lemma relative_acceleration (q₁ q₂ : Space) (Q : ι → Space) :
    (m.a • grav (q₁-q₂) + field w Q q₂) - (m.b • grav (q₂-q₁) + field w Q q₁) =
      m.acceleration (q₂-q₁) (m.externalForce w (q₂-q₁) (fun i => Q i - m.center q₁ q₂)) := by
  rw [← m.field_difference, acceleration, total, ← neg_sub q₂ q₁, grav_neg]
  module

lemma center_acceleration (q₁ q₂ : Space) (Q : ι → Space) :
    m.center (m.b • grav (q₂-q₁) + field w Q q₁)
      (m.a • grav (q₁-q₂) + field w Q q₂) =
      m.center (field w Q q₁) (field w Q q₂) := by
  apply smul_right_injective Space m.total_pos.ne'
  dsimp only
  rw [momentum,momentum,← neg_sub q₂ q₁,grav_neg]
  module

/-- Integrated crossing inequality in individual particle coordinates.
There is no hypothesis on accelerations of the external bodies. -/
theorem particle_crossing (hw : ∀ i, 0 ≤ w i) {v A : ℝ} (hv : 0 < v) (ha : 0 < A)
    (h₁ : m.hardRadius ≤ A/2)
    (h₂ : (∑ i, w i) * (m.total * (3 * m.hardRadius^2 / A^3)) ≤ 1/8)
    {a b : ℝ} (hab : a ≤ b) {q₁ q₂ z₁ z₂ : ℝ → Space} {Q U : ℝ → ι → Space}
    (hq₁ : ∀ t ∈ Icc a b, HasDerivAt q₁ (z₁ t) t)
    (hq₂ : ∀ t ∈ Icc a b, HasDerivAt q₂ (z₂ t) t)
    (hz₁ : ∀ t ∈ Icc a b, HasDerivAt z₁
      (m.b • grav (q₂ t-q₁ t) + field w (Q t) (q₁ t)) t)
    (hz₂ : ∀ t ∈ Icc a b, HasDerivAt z₂
      (m.a • grav (q₁ t-q₂ t) + field w (Q t) (q₂ t)) t)
    (hQ : ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => Q s i) (U t i) t)
    (hU : ∀ i, ContinuousOn (fun t => U t i) (Icc a b))
    (hn : ∀ t ∈ Icc a b, q₂ t ≠ q₁ t)
    (hd : ∀ t ∈ Icc a b, ∀ i, A/v^2 ≤ ‖Q t i - m.center (q₁ t) (q₂ t)‖)
    (he : ∀ t ∈ Icc a b, m.energy (q₂ t-q₁ t) (z₂ t-z₁ t) ≤ -(v^2/2))
    (he₁ : m.energy (q₂ a-q₁ a) (z₂ a-z₁ a) = -(v^2/2))
    (he₂ : m.energy (q₂ b-q₁ b) (z₂ b-z₁ b) = -(v^2)) :
    v^6 ≤ (152 * m.total * m.hardRadius^2) * ∫ t in a..b,
      work w (fun i => Q t i - m.center (q₁ t) (q₂ t))
        (fun i => U t i - m.center (z₁ t) (z₂ t)) := by
  refine m.crossing_work w hw hv ha h₁ h₂ hab (x := fun t => q₂ t-q₁ t)
    (z := fun t => z₂ t-z₁ t) (y := fun t i => Q t i - m.center (q₁ t) (q₂ t))
    (u := fun t i => U t i - m.center (z₁ t) (z₂ t)) ?_ ?_ ?_ ?_
    (fun t ht => sub_ne_zero.mpr (hn t ht)) hd he he₁ he₂
  · exact fun t ht => (hq₂ t ht).sub (hq₁ t ht)
  · intro t ht
    rw [← relative_acceleration]
    exact (hz₂ t ht).sub (hz₁ t ht)
  · exact fun t ht i => (hQ t ht i).sub (m.center_deriv (hq₁ t ht) (hq₂ t ht))
  · intro i
    exact (hU i).sub fun t ht =>
      (m.center_deriv (hz₁ t ht) (hz₂ t ht)).continuousAt.continuousWithinAt

end PairMass
end TruthMines.FiveBody
