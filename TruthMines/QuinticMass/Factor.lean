module

public import TruthMines.QuinticMass.LatticeSpan

/-!
# A single real coefficient determines all mixed periods
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

namespace Blocks

variable {s : Blocks V} {θ : V → V → ℝ} {L : Submodule ℤ V} {w : Cov V}

omit [NormedSpace ℂ V] in
theorem val_zero (x y z : V) : val4 w 0 x y z = 0 := by
  simpa only [zero_smul,zero_mul] using val4_smul₁ w x x y z 0

/-- Hypotheses on the four-form used in the calculation. -/
structure Data (s : Blocks V) (L : Submodule ℤ V) (θ : V → V → ℝ) (w : Cov V) : Prop where
  pol : s.Polarized L θ
  rank : PicardLeTwo L
  integral : Integral L w
  fixed : Fixed w s.T
  pure : Pure w

namespace Data
variable (h : s.Data L θ w) (u : s.Units θ)
include h u

theorem rows (x y : V) {z t : V} (hz : z ∈ L) (ht : t ∈ L) :
    val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) =
      θ (s.P x) (s.P y) * val4 w (s.P u.x) (s.P u.y) (s.Q z) (s.Q t) ∧
    val4 w (s.Q x) (s.Q y) (s.P z) (s.P t) =
      θ (s.Q x) (s.Q y) * val4 w (s.Q u.z) (s.Q u.t) (s.P z) (s.P t) := by
  obtain ⟨p,q,e⟩ := h.pol.span u h.rank (s.mixed_form h.pol.stable h.integral h.fixed h.pure hz ht)
  constructor
  · have e1 := e (s.P x) (s.P y)
    have e2 := e (s.P u.x) (s.P u.y)
    simp only [mixed,s.idem,s.QP,h.pol.form.left_zero,val_zero,u.left] at e1 e2
    linear_combination (e1 - θ (s.P x) (s.P y) * e2) / 1000
  · have e1 := e (s.Q x) (s.Q y)
    have e2 := e (s.Q u.z) (s.Q u.t)
    simp only [mixed,s.QQ,s.PQ,h.pol.form.left_zero,val_zero,u.right] at e1 e2
    linear_combination (e1 - θ (s.Q x) (s.Q y) * e2) / 1000

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem factor_P (x y z t : V) :
    val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) =
      θ (s.P x) (s.P y) * val4 w (s.P u.x) (s.P u.y) (s.Q z) (s.Q t) := by
  let f := fun v r => val4 w (s.Q v) (s.Q r) (s.P x) (s.P y) -
    θ (s.P x) (s.P y) * val4 w (s.Q v) (s.Q r) (s.P u.x) (s.P u.y)
  have e : f z t = 0 := by
    apply vanish_skew L
    · intro v r n
      simp only [f,map_add,val4_add₁]
      ring
    · intro c v r
      simp only [f,map_smul,val4_smul₁]
      ring
    · intro v r
      simp only [f,val4_flip w (s.Q v) (s.Q r)]
      ring
    · intro v hv r hr
      unfold f
      rw [val4_pairs w (s.P x) (s.P y),val4_pairs w (s.P u.x) (s.P u.y)]
      exact sub_eq_zero.mpr (h.rows u x y hv hr).1
  unfold f at e
  rw [val4_pairs w (s.P x) (s.P y),val4_pairs w (s.P u.x) (s.P u.y)] at e
  exact sub_eq_zero.mp e

theorem factor_Q (x y z t : V) :
    val4 w (s.Q x) (s.Q y) (s.P z) (s.P t) =
      θ (s.Q x) (s.Q y) * val4 w (s.Q u.z) (s.Q u.t) (s.P z) (s.P t) := by
  let f := fun v r => val4 w (s.P v) (s.P r) (s.Q x) (s.Q y) -
    θ (s.Q x) (s.Q y) * val4 w (s.P v) (s.P r) (s.Q u.z) (s.Q u.t)
  have e : f z t = 0 := by
    apply vanish_skew L
    · intro v r n
      simp only [f,map_add,val4_add₁]
      ring
    · intro c v r
      simp only [f,map_smul,val4_smul₁]
      ring
    · intro v r
      simp only [f,val4_flip w (s.P v) (s.P r)]
      ring
    · intro v hv r hr
      unfold f
      rw [val4_pairs w (s.Q x) (s.Q y),val4_pairs w (s.Q u.z) (s.Q u.t)]
      exact sub_eq_zero.mpr (h.rows u x y hv hr).2
  unfold f at e
  rw [val4_pairs w (s.Q x) (s.Q y),val4_pairs w (s.Q u.z) (s.Q u.t)] at e
  exact sub_eq_zero.mp e

theorem factor (x y z t : V) :
    val4 w (s.P x) (s.P y) (s.Q z) (s.Q t) =
    val4 w (s.P u.x) (s.P u.y) (s.Q u.z) (s.Q u.t) *
      θ (s.P x) (s.P y) * θ (s.Q z) (s.Q t) := by
  rw [h.factor_P u x y z t, val4_pairs w (s.Q z) (s.Q t),
    h.factor_Q u z t u.x u.y, val4_pairs w (s.P u.x) (s.P u.y)]
  ring

end Data
end Blocks

end

end TruthMines.QuinticMass
