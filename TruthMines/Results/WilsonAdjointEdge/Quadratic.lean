module
public import TruthMines.Results.WilsonAdjointEdge.Labelling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Mass and the covariant quadratic form in Euclidean coordinates. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section


variable {L : ℕ+}

def spin (v : Field L) (x : Vertex L) : Spin := WithLp.toLp 2 (v x)

def bondCost (U : Config L) (v : Field L) (e : Bond L) : ℝ :=
  dist (spin v e.1) (rot (U e) (spin v (tip e)))^2

theorem spin_mass (v : Field L) : mass v = ∑ x, ‖spin v x‖^2 := by
  apply Finset.sum_congr rfl
  intro x _
  change hsNormSq (encode (spin v x)) / 2 = _
  rw [encode_norm]
  ring

theorem spin_energy (U : Config L) (v : Field L) :
    energy U v = ∑ e, bondCost U v e := by
  exact Finset.sum_congr rfl fun e _ =>
    encode_dist (U e) (spin v e.1) (spin v (tip e))

theorem energy_by_site (U : Config L) (v : Field L) :
    energy U v = ∑ i : Fin 4, ∑ x : Vertex L, bondCost U v (x,i) := by
  rw [spin_energy, Fintype.sum_prod_type, Finset.sum_comm]

theorem mass_nn (v : Field L) : 0 ≤ mass v := by
  rw [spin_mass]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_pos {v : Field L} (h : v ≠ 0) : 0 < mass v := by
  rw [spin_mass]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  have hs : spin v x ≠ 0 := fun hs => hx (congrArg WithLp.ofLp hs)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x,Finset.mem_univ _,
    pow_pos (norm_pos_iff.mpr hs) _⟩

theorem energy_nn (U : Config L) (v : Field L) : 0 ≤ energy U v := by
  rw [spin_energy]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem spin_zero (x : Vertex L) : spin (0 : Field L) x = 0 := rfl

theorem spin_smul (c : ℝ) (v : Field L) (x : Vertex L) :
    spin (c • v) x = c • spin v x := rfl

@[simp] theorem mass_zero : mass (0 : Field L) = 0 := by simp [spin_mass]

@[simp] theorem energy_zero (U : Config L) : energy U 0 = 0 := by simp [spin_energy,bondCost]

theorem mass_smul (c : ℝ) (v : Field L) : mass (c • v) = c^2 * mass v := by
  simp only [spin_mass,spin_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

theorem energy_smul (U : Config L) (c : ℝ) (v : Field L) :
    energy U (c • v) = c^2 * energy U v := by
  simp only [spin_energy,bondCost,spin_smul,rot_smul,dist_smul₀,Real.norm_eq_abs,
    mul_pow,sq_abs,Finset.mul_sum]

theorem continuous_spin (x : Vertex L) : Continuous fun v : Field L => spin v x :=
  (PiLp.continuous_toLp _ _).comp (continuous_apply x)

theorem continuous_mass (L : ℕ+) : Continuous (mass (L := L)) := by
  simp only [funext spin_mass]
  exact continuous_finsetSum _ fun x _ => (continuous_spin x).norm.pow 2

theorem continuous_bond (e : Bond L) :
    Continuous fun p : Config L × Field L => bondCost p.1 p.2 e := by
  have h1 : Continuous fun p : Config L × Field L => spin p.2 e.1 :=
    (continuous_spin e.1).comp continuous_snd
  have h2 : Continuous fun p : Config L × Field L => spin p.2 (tip e) :=
    (continuous_spin (tip e)).comp continuous_snd
  have he : Continuous fun U : Config L => U e := continuous_apply e
  have h3 : Continuous fun p : Config L × Field L => (p.1 e, spin p.2 (tip e)) :=
    (he.comp continuous_fst).prodMk h2
  exact (h1.dist (continuous_rot.comp h3)).pow 2

theorem continuous_energy (L : ℕ+) :
    Continuous fun p : Config L × Field L => energy p.1 p.2 := by
  simp_rw [spin_energy]
  exact continuous_finsetSum _ fun e _ => continuous_bond e

def Supported (s : Finset (Vertex L)) (v : Field L) := ∀ x, x ∉ s → v x = 0

theorem unit_scale {v : Field L} (h : v ≠ 0) {s : Finset (Vertex L)} (hs : Supported s v)
    {U : Config L} {E : ℝ} (he : energy U v ≤ E * mass v) :
    ∃ w : Field L, Supported s w ∧ mass w = 1 ∧ energy U w ≤ E := by
  have hm := mass_pos h
  let c := (Real.sqrt (mass v))⁻¹
  have hc : c^2 * mass v = 1 := by
    rw [show c = _ from rfl, inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  refine ⟨c • v, fun x hx => by rw [Pi.smul_apply, hs _ hx, smul_zero],
    (mass_smul _ _).trans hc,?_⟩
  rw [energy_smul]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg c)).trans
  rw [mul_left_comm, hc, mul_one]

end
end
end TruthMines.Results.WilsonAdjointEdge
