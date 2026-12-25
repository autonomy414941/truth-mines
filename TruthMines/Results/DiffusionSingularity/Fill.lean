module

public import TruthMines.Results.DiffusionSingularity.Guard
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Form

namespace Aux

lemma cardinal : Fintype.card Aux = 8 := by decide

def aggregate (p : Aux → Form) :=
  p left + (p right + (p guard + (p inner + (p outer + (p near + (p far + p joint))))))

lemma aggregate_map (f : Form → R) (hf : ∀ p q, f (p+q) = f p + f q) (p : Aux → Form) :
    f (aggregate p) = ∑ i, f (p i) := by
  rw [show (Finset.univ : Finset Aux) = {left,right,guard,inner,outer,near,far,joint} by rfl]
  simp [aggregate, hf]

lemma aggregate_bound {P : Cone Coord} {p : Aux → Form}
    (hp : ∀ i, P.Bound (p i).val 0 1) : P.Bound (aggregate p).val 0 8 := by
  rw [aggregate_map val val_add]
  refine ⟨?_,?_,by norm_num⟩
  · rw [c_zero,sub_zero]
    exact P.sum _ _ fun i _ => (hp i).nonneg le_rfl
  · have hh := P.sum Finset.univ (fun i => C 1-(p i).val) fun i _ => (hp i).hi
    rw [Finset.sum_sub_distrib] at hh
    apply P.of_ring hh
    intro x
    simp [Finset.sum_apply, cardinal]

end Aux

/-- Two remaining species reconcile both totals. -/
def balanceMass : Form :=
  K 100000*total - (K 1 + K 1 + up + down + Aux.aggregate Aux.prof)

def balanceFlux : Form :=
  K 100000*weighted -
    (K 1 + K 1 + K 12*up + down + Aux.aggregate fun i => K i.diff*i.prof)

def slow : Form := K (100/9999)*(K 100*balanceMass - balanceFlux)
def fast : Form := K (100/9999)*(balanceFlux - K (1/100)*balanceMass)

lemma resolve_mass (f : Form → R) (hsub : ∀ p q, f (p-q) = f p-f q)
    (hscale : ∀ k p, f (K k*p) = C k*f p) :
    f slow + f fast = f balanceMass := by
  simp only [slow,fast,hsub,hscale]
  ext i
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,c_apply]
  ring

lemma resolve_flux (f : Form → R) (hsub : ∀ p q, f (p-q) = f p-f q)
    (hscale : ∀ k p, f (K k*p) = C k*f p) :
    C (1/100)*f slow + C 100*f fast = f balanceFlux := by
  simp only [slow,fast,hsub,hscale]
  ext i
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,c_apply]
  ring

namespace Box
variable {P : Cone Coord} (B : Box P)

include B

lemma balanceMass_bound : P.Bound balanceMass.val 49000 2500000 := by
  have ha := Aux.aggregate_bound (P := P) (p := Aux.prof) fun i =>
    (Aux.prof_bound B i).weaken le_rfl (by norm_num)
  apply ((B.total_bound.scale (show (0:ℝ) ≤ 100000 by norm_num)).sub
    (((((P.bound_self 1).add (P.bound_self 1)).add B.up_bound).add B.down_bound).add
      ha)).weaken <;> norm_num

lemma balanceFlux_bound : P.Bound balanceFlux.val 49000 2500000 := by
  have ha : P.Bound (Aux.aggregate fun i => K i.diff*i.prof).val 0 8 := by
    apply Aux.aggregate_bound
    intro i
    apply ((Aux.prof_bound B i).scale i.diff_pos.le).weaken
    · simp
    · linarith [i.diff_le]
  apply ((B.weighted_bound.scale (show (0:ℝ) ≤ 100000 by norm_num)).sub
    (((((P.bound_self 1).add (P.bound_self 1)).add
      (B.up_bound.scale (show (0:ℝ) ≤ 12 by norm_num))).add B.down_bound).add
      ha)).weaken <;> norm_num

lemma slow_bound : P.Bound slow.val 1 3000000 := by
  apply ((((B.balanceMass_bound.scale (show (0:ℝ) ≤ 100 by norm_num)).sub
    B.balanceFlux_bound)).scale (show (0:ℝ) ≤ 100/9999 by norm_num)).weaken <;> norm_num

lemma fast_bound : P.Bound fast.val 1 3000000 := by
  apply ((B.balanceFlux_bound.sub (B.balanceMass_bound.scale (show (0:ℝ) ≤ 1/100 by norm_num))).scale
    (show (0:ℝ) ≤ 100/9999 by norm_num)).weaken <;> norm_num

end Box

end TruthMines.Results.DiffusionSingularity
