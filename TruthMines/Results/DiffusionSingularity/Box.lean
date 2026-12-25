module

public import TruthMines.Results.DiffusionSingularity.Identities
public import TruthMines.Results.DiffusionSingularity.Synthesis

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

/-- Extension of the coordinate range just past the physical boundaries.
The slack is needed for generators which give strict bounds. -/
def u : R := C (65/64) - z
def cut : R := u*u - C (1/1000000000000)
def wedge : R := w + C (1/64) - C (1/4)*v

structure Box (P : Cone Coord) : Prop where
  ha : P.Bound a 0 (1/1000000)
  hz : P.Bound z (-1/64) (65/64)
  hv : P.Bound v (-1/16) (9/4)
  hw : P.Bound w (-1/128) 2
  hcut : P cut
  hwedge : P wedge

namespace Box
variable {P : Cone Coord} (B : Box P)

include B

lemma hu : P.Bound u 0 2 := by
  apply ((P.bound_self _).sub B.hz).weaken <;> norm_num

lemma u_safe : P.Safe u := by
  apply Cone.Safe.mk B.hu.bdd (show (0:ℝ) < 1/2000000000000 by norm_num)
  apply P.of_ring (P.scale (show (0:ℝ) ≤ 1/2 by norm_num)
    (P.add B.hcut (P.mul (B.hu.nonneg le_rfl) B.hu.hi)))
  intro i
  simp only [cut, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, c_apply]
  ring

lemma hgap : P.Bound gap (-1/64) (65/64) := by
  apply ((P.bound_self 1).sub B.hz).weaken <;> norm_num

lemma hh : P.Bound h (-1/8) (5/2) := by
  apply B.hv.mul B.hgap <;> norm_num

lemma hc : P.Bound c (-2) 2 := by
  apply ((P.bound_self 1).sub B.hh).weaken <;> norm_num

lemma hb : P.Bound b (-1) 3 := by
  apply B.hgap.mul ((P.bound_self 2).sub B.hh) <;> norm_num

lemma bdd (p : Form) : P.Bdd p.val := by
  induction p with
  | K k => exact P.bdd_const k
  | A => exact B.ha.bdd
  | Z => exact B.hz.bdd
  | V => exact B.hv.bdd
  | W => exact B.hw.bdd
  | plus _ _ hp hq => exact hp.add hq
  | minus _ _ hp hq => exact hp.sub hq
  | times _ _ hp hq => exact hp.mul hq

lemma bdd_residual (p : Form) (d : ℝ) : P.Bdd (p.residual d) :=
  (P.bdd_zero.sub ((B.bdd p.slope).add (B.bdd _))).sub ((P.bdd_const d).mul
    ((B.hc.bdd.mul (B.bdd _)).add (B.hb.bdd.mul ((B.bdd _).sub (B.bdd _)))))

lemma small_base : P.Bound (base (1/100)) 0 (1/1000) := by
  have he : P.Bound ((1+a)*b) (-2) 4 := by
    apply ((P.bound_self 1).add B.ha).mul B.hb <;> norm_num
  have hf : P.Bound (1 + C (1/100)*c - C (1/100)*(1+a)*b) (9/10) (11/10) := by
    rw [mul_assoc (C _ : R) (1+a)]
    apply (((P.bound_self 1).add (B.hc.scale (show (0:ℝ) ≤ 1/100 by norm_num))).sub
      (he.scale (show (0:ℝ) ≤ 1/100 by norm_num))).weaken <;> norm_num
  apply (B.ha.mul_nn hf le_rfl (by norm_num)).weaken <;> norm_num

lemma small_loss : P.Bound (loss (1/100)) (4/5) (6/5) := by
  have he : P.Bound (a*b) (-1) 1 := by apply B.ha.mul B.hb <;> norm_num
  have hf : P.Bound (1 + C (1/100)*c - C (1/100)*a*b) (9/10) (11/10) := by
    rw [mul_assoc (C _ : R) a]
    apply (((P.bound_self 1).add (B.hc.scale (show (0:ℝ) ≤ 1/100 by norm_num))).sub
      (he.scale (show (0:ℝ) ≤ 1/100 by norm_num))).weaken <;> norm_num
  apply (((P.bound_self 1).sub B.ha).mul_nn hf (by norm_num) (by norm_num)).weaken <;> norm_num

end Box

end TruthMines.Results.DiffusionSingularity
