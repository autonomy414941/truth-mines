module

public import TruthMines.Results.FourierCritical.Schedule

/-!
# Spatial and frequency scales of the example
-/

@[expose] public section

open TruthMines.Core.Analysis.SlicedTransport
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.FourierTransport

namespace Examples

/-- Relative spacing in the i-th ball, before the fixed dimension factor. -/
def meshSize (p m q E : ℝ) (i : ℕ) :=
  (E * radius i ^ (q-p)) ^ (m+p)⁻¹

def physical (p m q E : ℝ) (i : ℕ) := radius i * meshSize p m q E i

structure Grid (p m q E : ℝ) (N : ℕ) : Prop where
  hp : 1 ≤ p
  hm : 0 < m
  hq : p ≤ q
  pos : 0 < E
  top : E * radius N ^ (q-p) ≤ 1

variable {p m q E : ℝ} {N i : ℕ} (G : Grid p m q E N)

namespace Grid

include G

lemma p_pos : 0 < p := zero_lt_one.trans_le G.hp

lemma q_pos : 0 < q := G.p_pos.trans_le G.hq

lemma size_pos (i : ℕ) : 0 < meshSize p m q E i :=
  Real.rpow_pos_of_pos (mul_pos G.pos (Real.rpow_pos_of_pos (radius_pos' _) _)) _

lemma physical_pos (i : ℕ) : 0 < physical p m q E i := mul_pos (radius_pos' i) (G.size_pos i)

lemma size_le (hi : i < N) : meshSize p m q E i ≤ 1 := by
  have hh := add_pos G.hm G.p_pos
  exact Real.rpow_le_one (mul_nonneg G.pos.le (Real.rpow_nonneg (radius_pos' i).le _))
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_pos' i).le (radius_mono hi.le)
      (sub_nonneg.mpr G.hq)) G.pos.le).trans G.top) (by positivity)

lemma grow (i : ℕ) : 2 * physical p m q E i ≤ physical p m q E (i+1) := by
  have hh := add_pos G.hm G.p_pos
  rw [physical,physical,← mul_assoc]
  refine mul_le_mul (radius_sep (by omega)) ?_ (G.size_pos i).le (radius_pos' _).le
  exact Real.rpow_le_rpow (mul_nonneg G.pos.le (Real.rpow_nonneg (radius_pos' i).le _))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_pos' i).le (radius_mono (by omega))
      (sub_nonneg.mpr G.hq)) G.pos.le) (by positivity)

lemma size_pow (i : ℕ) : meshSize p m q E i ^ (m+p) = E * radius i ^ (q-p) :=
  Real.rpow_inv_rpow (mul_nonneg G.pos.le (Real.rpow_nonneg (radius_pos' _).le _))
    (add_pos G.hm G.p_pos).ne'

lemma fourier (i : ℕ) : mass q i * (meshSize p m q E i ^ m * physical p m q E i ^ p) =
    share q * E := by
  have hr := radius_pos' i
  rw [physical,Real.mul_rpow hr.le (G.size_pos i).le,mul_left_comm _ (radius i ^ p),
    ← Real.rpow_add (G.size_pos i),G.size_pow,mass,residue,Real.rpow_neg hr.le,
    Real.rpow_sub hr]
  field_simp

lemma moment (i : ℕ) : mass q i * physical p m q E i ^ Scaling.point p m q =
    share q * E ^ Scaling.weight m q := by
  have hr := radius_pos' i
  have hs : Scaling.point p m q + (q-p)*Scaling.weight m q = q := by
    have := G.q_pos
    have := G.hm
    rw [Scaling.identity,← add_mul,Scaling.weight,show m+p+(q-p) = q+m by ring,
      mul_div_cancel₀ _ (by positivity)]
  have he : meshSize p m q E i ^ Scaling.point p m q =
      E ^ Scaling.weight m q * radius i ^ ((q-p) * Scaling.weight m q) := by
    rw [Scaling.identity,Real.rpow_mul (G.size_pos i).le,G.size_pow,
      Real.mul_rpow G.pos.le (by positivity),← Real.rpow_mul hr.le]
  rw [physical,Real.mul_rpow hr.le (G.size_pos i).le,he,mul_left_comm _ (E ^ _),
    ← Real.rpow_add hr,hs,mass,residue,Real.rpow_neg hr.le]
  field_simp

end Grid

end Examples

end TruthMines.FourierCritical
