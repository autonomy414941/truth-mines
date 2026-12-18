module

public import TruthMines.DiffusionSingularity.Box

@[expose] public noncomputable section

namespace TruthMines.DiffusionSingularity

open Form Filter Topology

/-- Auxiliary coordinates generate the positivity constraints used in
the construction. Each must also solve its own equation. -/
inductive Aux where
  | left | right | guard | inner | outer | near | far | joint
  deriving DecidableEq

instance : Fintype Aux :=
  ⟨{.left,.right,.guard,.inner,.outer,.near,.far,.joint}, by intro i; cases i <;> simp⟩

def tiny : ℝ := 1/1000000000000
lemma tiny_pos : 0 < tiny := by norm_num [tiny]

namespace Aux

def raw : Aux → Form
  | left => Z + K (1/64)
  | right => K (65/64) - Z
  | guard => (K (65/64) - Z)*(K (65/64) - Z) - K (1/1000000000000)
  | inner => V + K (1/16)
  | outer => K (9/4) - V
  | near => W + K (1/128)
  | far => K 2 - W
  | joint => W + K (1/64) - K (1/4)*V

def prof (i : Aux) := K tiny*i.raw

def diff : Aux → ℝ
  | left => 512
  | right | guard => 1
  | inner | outer | near | far | joint => 1/100

theorem diff_pos (i : Aux) : 0 < i.diff := by cases i <;> norm_num [diff]
theorem diff_le (i : Aux) : i.diff ≤ 512 := by cases i <;> norm_num [diff]

variable {P : Cone Coord}

theorem generate (ha : P.Bound a 0 (1/1000000)) (hp : ∀ i : Aux, P i.prof.val) :
    Box P := by
  have he (i : Aux) : P i.raw.val := by
    apply P.of_ring (P.scale (inv_pos.mpr tiny_pos).le (hp i))
    intro x
    simp only [prof,val_mul,val_K,Pi.mul_apply,c_apply,inv_mul_cancel_left₀ tiny_pos.ne']
  refine ⟨ha,⟨?_,he right,by norm_num⟩,⟨?_,he outer,by norm_num⟩,
    ⟨?_,he far,by norm_num⟩,he guard,he joint⟩
  · apply P.of_ring (he left)
    intro x
    simp [raw]
    ring
  · apply P.of_ring (he inner)
    intro x
    simp [raw]
    ring
  · apply P.of_ring (he near)
    intro x
    simp [raw]
    ring

theorem raw_bound (B : Box P) (i : Aux) : P.Bound i.raw.val 0 5 := by
  cases i with
  | left => apply (B.hz.add (P.bound_self (1/64))).weaken <;> norm_num
  | right => exact B.hu.weaken le_rfl (by norm_num)
  | guard =>
    have hu := (B.hu.mul_nn B.hu le_rfl le_rfl).sub (P.bound_self (1/1000000000000))
    exact ⟨by rw [c_zero,sub_zero]; exact B.hcut, P.upper hu.hi (by norm_num),by norm_num⟩
  | inner => apply (B.hv.add (P.bound_self (1/16))).weaken <;> norm_num
  | outer => apply ((P.bound_self (9/4)).sub B.hv).weaken <;> norm_num
  | near => apply (B.hw.add (P.bound_self (1/128))).weaken <;> norm_num
  | far => apply ((P.bound_self 2).sub B.hw).weaken <;> norm_num
  | joint =>
    have hu := (B.hw.add (P.bound_self (1/64))).sub
      (B.hv.scale (show (0:ℝ) ≤ 1/4 by norm_num))
    exact ⟨by rw [c_zero,sub_zero]; exact B.hwedge, P.upper hu.hi (by norm_num),by norm_num⟩

theorem prof_bound (B : Box P) (i : Aux) : P.Bound i.prof.val 0 (1/1000) := by
  apply ((raw_bound B i).scale tiny_pos.le).weaken <;> norm_num [tiny]

def Test (P : Cone Coord) (i : Aux) : Prop :=
  SlotTest P (1/100) false i.prof.val (i.prof.residual i.diff)

/-- For a small coordinate, it suffices to find a strictly positive
source and a nonnegative linear removal coefficient. -/
lemma test_of_source (B : Box P) (i : Aux) {A D : R} {l r : ℝ}
    (he : i.raw.residual i.diff = A - i.raw.val*D)
    (ha : P.Bound A l 1000000000) (hl : 0 < l)
    (hd : P.Bound D 0 r) (hr : r ≤ 1000000000) : Test P i := by
  right
  refine ⟨rfl,(prof_bound B i).weaken le_rfl (by norm_num),C tiny*A,D,?_,
    hd.nonneg le_rfl, ?_, ?_⟩
  · rw [prof, residual_scale,he,val_mul,val_K]
    ring
  · exact (((ha.scale tiny_pos.le).safe (mul_pos tiny_pos hl)).small hd.bdd).mono
      fun _ h => h.pos
  · have hb := (raw_bound B i).mul_nn (hd.weaken le_rfl hr) le_rfl le_rfl
    rw [prof,val_mul,val_K,mul_assoc,← mul_add]
    exact P.upper ((ha.add hb).scale tiny_pos.le).hi (by norm_num [tiny])

lemma test_of_inflow (B : Box P) (i : Aux) (ha : P.Bound (i.raw.residual i.diff) 0 1) :
    Test P i := by
  right
  refine ⟨rfl,(prof_bound B i).weaken le_rfl (by norm_num),C tiny*i.raw.residual i.diff,0,
    by rw [prof,residual_scale,mul_zero,sub_zero],P.zero,?_,?_⟩
  · exact Eventually.of_forall fun _ => by
      rw [mul_zero,sub_zero]; exact P.scale tiny_pos.le (ha.nonneg le_rfl)
  · rw [mul_zero,add_zero]
    exact P.upper (ha.scale tiny_pos.le).hi (by norm_num [tiny])

end Aux

end TruthMines.DiffusionSingularity
