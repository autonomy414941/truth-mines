module

public import TruthMines.Results.FiveBody.ConservationLaws

/-!
# External torque about a moving center

Internal interactions cancel identically. Subtract any common exterior
acceleration before estimating the torque.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {t : ℝ}

def clusterSpin (m : ι → ℝ) (x v : Config ι) (c : Space) :=
  totalSpin m x v - spin c (moment m v)

lemma cluster_rotation (m : ι → ℝ) (x v : Config ι) (c : Space) :
    clusterSpin m x v c = ∑ i, m i • spin (x i - c) (v i) := by
  simp only [clusterSpin,totalSpin,moment,spin_sum,spin_smul_right,spin_sub_left,
    smul_sub,Finset.sum_sub_distrib]

lemma cluster_cancel {x a : Config ι} {c : Space} {M : ℝ} (hc : moment m x = M • c)
    (hM : ∑ i, m i = M) (g : Space) :
    clusterSpin m x (force m x + a) c =
      ∑ i, m i • spin (x i-c) (a i-g) := by
  have he : (∑ i, m i • spin (x i-c) g) = 0 := by
    have hu : (∑ i, m i • (x i-c)) = 0 := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hM]
      exact sub_eq_zero.mpr hc
    have ha := congrArg (spin g) hu
    rw [spin_sum,show spin g 0 = 0 from map_zero (spinMap g)] at ha
    simp only [spin_smul_left,spin_swap g,Finset.sum_neg_distrib,neg_eq_zero] at ha
    exact ha
  have hz : (∑ i, m i • spin (x i-c) (force m x i)) = 0 := by
    rw [← cluster_rotation,clusterSpin,internal_torque,internal_force,
      show spin c 0 = 0 from map_zero (spinMap c),sub_zero]
  simp only [cluster_rotation,Pi.add_apply,spin_add_right,spin_sub,smul_add,smul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,hz,he,zero_add,sub_zero]

lemma cluster_deriv {c : ℝ → Space} {v : Space} {a : Config ι} {M : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => q s i) (u t i) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (force m (q t) i+a i) t)
    (hc : HasDerivAt c v t)
    (hq : moment m (q t) = M • c t) (hv : moment m (u t) = M • v)
    (hM : ∑ i, m i = M) (g : Space) :
    HasDerivAt (fun s => clusterSpin m (q s) (u s) (c s))
      (∑ i, m i • spin (q t i-c t) (a i-g)) t := by
  have he : HasDerivAt (fun s => totalSpin m (q s) (u s))
      (totalSpin m (q t) (force m (q t)+a)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have hi := spin_deriv (hx i) (hu i)
    rw [spin_self,add_zero] at hi
    exact hi.const_smul (m i)
  have hm : HasDerivAt (fun s => moment m (u s)) (moment m (force m (q t)+a)) t :=
    HasDerivAt.fun_sum fun i _ => (hu i).const_smul (m i)
  have hg := spin_deriv hc hm
  rw [hv,spin_smul_right,spin_self,smul_zero,add_zero] at hg
  rw [← cluster_cancel (a := a) hq hM]
  exact he.sub hg

end TruthMines.FiveBody
