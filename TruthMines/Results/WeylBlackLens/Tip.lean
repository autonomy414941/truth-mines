module

public import TruthMines.Results.WeylBlackLens.CornerLapse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant test rows at a regular corner
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

def End.column (d : End) (P : Test) : Vec := fun i => ![P.t,P.f,P.a] (d.labels i)

theorem test_as_product (d : End) (M : Mat) (P Q : Test) :
    test (d.view M) P Q = d.column P ⬝ᵥ M *ᵥ d.column Q := by
  cases d <;> simp [test,End.view,End.column,End.labels,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    ring

theorem column_dot (d : End) (P : Test) (v : Vec) :
    d.column P ⬝ᵥ v = P.t*v 0 + P.f*v d.other.index + P.a*v d.index := by
  cases d <;> simp [End.column,End.labels,dotProduct,Fin.sum_univ_succ,End.other,End.index] <;>
    ring

theorem eval_pair (j : Rod) (w : Weyl) (k : ℝ) (p q : Vec) :
    p ⬝ᵥ j.value w k *ᵥ q =
      p ⬝ᵥ (-w.g (0,k)) *ᵥ q + j.scale k * ((p ⬝ᵥ j.b k)*(q ⬝ᵥ j.b k)) := by
  rw [Rod.value,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,dyad_pair]

variable {w : Weyl} {d : End} {h i r : ℝ}

theorem Corner.pair_limit (hc : Corner w (d.height h i) r) (P Q : Test) :
    Tendsto (fun x => d.column P ⬝ᵥ (-w.g (0,d.height h x)) *ᵥ d.column Q)
      (𝓝[>] i) (𝓝 (r^2*(P.t*Q.t))) := by
  have hh := ((pair_cont (d.column P) (d.column Q)).tendsto _).comp hc.metric_limit
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,dyad_pair,time_dot,time_dot] at hh
  simpa only [End.column,End.time_label,cons_val_zero] using! hh

theorem vanish_pair {a : ℝ → ℝ} {b : ℝ → Vec} {p q u v : Vec}
    (ha : Tendsto (fun x => (x-i)*a x) (𝓝[>] i) (𝓝 r))
    (hb : Tendsto b (𝓝[>] i) (𝓝 u))
    (hv : Tendsto (fun x => (x-i)⁻¹ • (b x-u)) (𝓝[>] i) (𝓝 v))
    (hp : p ⬝ᵥ u = 0) (hq : q ⬝ᵥ u = 0) :
    Tendsto (fun x => a x * ((p ⬝ᵥ b x)*(q ⬝ᵥ b x))) (𝓝[>] i) (𝓝 0) := by
  have dot (w : Vec) : Continuous fun y : Vec => w ⬝ᵥ y :=
    continuous_const.dotProduct continuous_id
  have hl := (ha.mul (((dot p).tendsto _).comp hv)).mul (((dot q).tendsto _).comp hb)
  rw [hq,mul_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn := (sub_pos.mpr (mem_Ioi.mp hx)).ne'
  simp only [Function.comp_apply,dotProduct_smul,smul_eq_mul,dotProduct_sub,hp,sub_zero]
  field_simp

end

/-! ## The two bounded rows of the outer junction -/

theorem End.unit_dot (d : End) (v : Vec) : d.unit ⬝ᵥ v = v d.index := by
  simp [unit]

theorem Rod.axis_component {w : Weyl} {j : Rod} {k : ℝ} {d : End} (hr : j.Regular w k)
    (hn : j.n = d.unit) (i : Fin 3) : w.g (0,k) i d.index = 0 := by
  have he := hr.ker
  rw [hn,End.unit,mulVec_single_one] at he
  exact congrFun he i

theorem Rod.axis_potential {j : Rod} {k : ℝ} {d : End} (hf : j.frame k)
    (hn : j.n = d.unit) : j.b k d.index = 1 := by
  simpa only [hn,End.unit_dot] using hf.2

theorem Rod.axis_entry {w : Weyl} {j : Rod} {k : ℝ} {d : End} (hr : j.Regular w k)
    (hn : j.n = d.unit) : d.view (j.value w k) 2 2 = j.scale k := by
  simp only [End.view,submatrix_apply,End.axis_label,Rod.value,Matrix.add_apply,Matrix.neg_apply,
    Matrix.smul_apply,vecMulVec_apply,Rod.axis_component hr hn,Rod.axis_potential hr.dual hn,
    neg_zero,zero_add,mul_one,smul_eq_mul]

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {d : End}

theorem constant_test (h : Exterior w c e) (d : End) (P Q : Test) (a : ℝ) :
    MeromorphicAt (fun x => test (spectral c e d x) P Q) a := by
  unfold test
  have row (i : Fin 3) : MeromorphicAt (fun x => Q.t*spectral c e d x i 0 +
      Q.f*spectral c e d x i 1 + Q.a*spectral c e d x i 2) a :=
    (((mero_const Q.t).fun_mul (h.mero d a i 0)).fun_add
      ((mero_const Q.f).fun_mul (h.mero d a i 1))).fun_add
        ((mero_const Q.a).fun_mul (h.mero d a i 2))
  exact (((mero_const P.t).fun_mul (row 0)).fun_add ((mero_const P.f).fun_mul
    (row 1))).fun_add ((mero_const P.a).fun_mul (row 2))

theorem last_corner (h : Exterior w c e) (ht : e.h < (d.chain e).tip) :
    Corner w (d.height e.h (d.chain e).tip) ((d.chain e).lapse (d.chain e).tip) :=
  (h.axes d).corner _ (Finset.mem_erase.mpr ⟨ht.ne',(h.axes d).last⟩)

theorem outer_frame (h : Exterior w c e) (d : End) :
    (c.outer d).frame (d.height e.h (d.chain e).tip) := by
  rw [← (h.axes d).outer]
  exact (h.regular.junction _ _ (d.at_site (h.axes d).last)).1

theorem bounded_test (h : Exterior w c e) (ht : e.h < (d.chain e).tip)
    {P Q : Test} (hp : P.t*(d.chain e).p + P.f*(d.chain e).f + P.a = 0)
    (hq : Q.t*(d.chain e).p + Q.f*(d.chain e).f + Q.a = 0) :
    Tendsto (fun x => test (spectral c e d x) P Q) (𝓝[≠] (d.chain e).tip)
      (𝓝 ((d.chain e).lapse (d.chain e).tip ^ 2 * (P.t*Q.t))) := by
  apply from_right (h.constant_test d P Q _)
  let i := (d.chain e).tip
  let j := c.outer d
  have hc := h.last_corner ht
  have ha := h.axes d
  have hl := h.outer_scale ha.last hc zero_lt_one (c.angles d).first_pos (ha.period ht)
  obtain ⟨v,hg⟩ := h.b_slope (h.cut_at d)
  have hb := (h.regular.junction d _ (d.at_site ha.last)).2
  rw [ha.outer] at hl hg hb
  have hu := hb.tendsto.comp ((d.to_out e.h i).mono_right (d.germ_le _))
  have hz (T : Test) : d.column T ⬝ᵥ j.b (d.height e.h i) =
      T.t*(d.chain e).p + T.f*(d.chain e).f + T.a := by
    rw [column_dot,ha.potentials ht |>.1,ha.potentials ht |>.2,
      Rod.axis_potential (h.outer_frame d) (h.regular.endFrame d).1,mul_one]
  have he := vanish_pair (a := fun x => j.scale (d.height e.h x))
    (b := fun x => j.b (d.height e.h x)) hl hu hg ((hz P).trans hp) ((hz Q).trans hq)
  have hm := (hc.pair_limit P Q).add he
  rw [add_zero] at hm
  apply hm.congr'
  filter_upwards [h.tip_outer d] with x hx
  rw [hx.1,test_as_product,eval_pair]

theorem period (h : Exterior w c e) (ht : e.h < (d.chain e).tip) :
    Tendsto (fun x => (x-(d.chain e).tip)*spectral c e d x 2 2)
      (𝓝[≠] (d.chain e).tip) (𝓝 (1/((c.angles d).first*(d.chain e).lapse (d.chain e).tip))) := by
  apply from_right (((mero_id _).fun_sub (mero_const _)).fun_mul (h.mero d _ 2 2))
  have ha := h.axes d
  have hl := h.outer_scale ha.last (h.last_corner ht) zero_lt_one
    (c.angles d).first_pos (ha.period ht)
  rw [ha.outer] at hl
  apply hl.congr'
  filter_upwards [h.tip_outer d] with x hx
  rw [hx.1,Rod.axis_entry hx.2 (h.regular.endFrame d).1]

end Exterior

end

end TruthMines.Results.WeylBlackLens
