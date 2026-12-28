module

public import TruthMines.Results.FiveBody.Jacobi
public import TruthMines.Results.FiveBody.Factorization

/-!
# Linear change of variables for a single binary split

Both inputs use positions and velocities. The first output is the
barycenter with its velocity. The second output is a relative Jacobi
vector with conjugate momentum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PairMass
variable (m : PairMass)

def combine (x y : PairPhase) : PairPhase :=
  (m.center x.1 y.1,m.center x.2 y.2)

def relative (x y : PairPhase) : PairPhase :=
  (y.1-x.1,m.μ • (y.2-x.2))

def recover (c z : PairPhase) : PairPhase × PairPhase :=
  ((c.1 - m.l • z.1, c.2 - m.l • (m.μ⁻¹ • z.2)),
   (c.1 - m.r • z.1, c.2 - m.r • (m.μ⁻¹ • z.2)))

lemma recover_first (x y : Space) : m.center x y - m.l • (y-x) = x := by simp [center]

lemma recover_second (x y : Space) : m.center x y - m.r • (y-x) = y := by
  rw [right_center,add_sub_cancel_right]

lemma recover_combine (x y : PairPhase) : m.recover (m.combine x y) (m.relative x y) = (x,y) := by
  simp only [recover,combine,relative,inv_smul_smul₀ m.μ_pos.ne', recover_first,recover_second]

lemma recover_difference (x y : Space) : x - m.r • y - (x - m.l • y) = y := by
  rw [show x - m.r • y - (x - m.l • y) = (m.l-m.r) • y by module,m.diff,one_smul]

lemma recover_center (x y : Space) : m.center (x - m.l • y) (x - m.r • y) = x := by
  rw [center,recover_difference,sub_add_cancel]

lemma combine_recover (x y : PairPhase) :
    m.combine (m.recover x y).1 (m.recover x y).2 = x := by
  simp only [combine,recover,recover_center]

lemma relative_recover (x y : PairPhase) :
    m.relative (m.recover x y).1 (m.recover x y).2 = y := by
  simp only [relative,recover,recover_difference,smul_inv_smul₀ m.μ_pos.ne']

def split : (PairPhase × PairPhase) ≃ₗ[ℝ] (PairPhase × PairPhase) where
  toFun z := (m.combine z.1 z.2,m.relative z.1 z.2)
  invFun z := m.recover z.1 z.2
  left_inv z := m.recover_combine z.1 z.2
  right_inv z := Prod.ext (m.combine_recover z.1 z.2) (m.relative_recover z.1 z.2)
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [combine,relative,center,Prod.fst_add,Prod.snd_add] <;> module
  map_smul' c x := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [combine,relative,center,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply] <;> module

end PairMass
end TruthMines.FiveBody
