module

public import TruthMines.Results.VacuumHarmonicContinuation.Boost
public import TruthMines.Results.VacuumCumulativeContinuation.LocalDiv
public import TruthMines.Results.VacuumCumulativeContinuation.Conormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divergence in a rotating orthonormal frame -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

abbrev Direction := Idx → ℝ
abbrev Current := V → Direction

def joinTime (e a : ℝ) (x : Direction) : Direction := fun i => if i = 0 then e else a * x i

def VecStep (g : Sym2Field4) (p : V) (d : Idx) (F : Current) (X : Direction) :=
  ∀ i, Rate g p d (fun q => F q i) (X i + ∑ j, rotation g p d i j * F p j)

def probe (A : Arr r) (B : Arr (r+1)) : Direction := fun a => ip A (row B a)

theorem SpinStep.probeRate {A : Field r} {B : Field (r+1)} {K : Arr r} {L : Arr (r+1)}
    (ha : SpinStep g p d A K) (hb : SpinStep g p d B L) (h : Region g U) (hp : p ∈ U) :
    VecStep g p d (fun q => probe (A q) (B q)) (probe K (B p) + probe (A p) L) := by
  intro i
  refine (ha.pair (hb.cut i) h hp).congr ?_
  rw [ip_add_right,ip_comm (A p) (rotateHead _ _ _)]
  unfold rotateHead
  rw [ip_fin (row (B p))]
  simp_rw [fun j => ip_comm (row (B p) j) (A p)]
  simp only [probe,Pi.add_apply,add_assoc]

variable {F : Current} {X : Direction} {f : V → ℝ} {x : ℝ}

theorem VecStep.joinRate (hv : VecStep g p d F X) (hf : Rate g p d f x) (a : ℝ) :
    VecStep g p d (fun q => joinTime (f q) a (F q)) (joinTime x a X) := by
  intro i
  obtain rfl|hi := eq_or_ne i 0
  · simpa [joinTime,fun j => (rot_zero g p d j).1] using hf
  have hq : (∑ j, rotation g p d i j * joinTime (f p) a (F p) j) =
      a * ∑ j, rotation g p d i j * F p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain rfl|hj := eq_or_ne j 0
    · simp [(rot_zero g p d i).2]
    simp only [joinTime,ite_eq_right hj,mul_left_comm]
  rw [hq]
  simpa only [joinTime,ite_eq_right hi,mul_add] using (hv i).scale a

theorem VecStep.weight (hv : VecStep g p d F X) (hf : Rate g p d f x) :
    VecStep g p d (fun q i => f q * F q i) (fun i => x * F p i + f p * X i) := by
  intro i
  refine (hf.mul (hv i)).congr ?_
  rw [mul_add,Finset.mul_sum,add_assoc]
  exact congrArg (x*F p i + ·) <| congrArg (f p*X i + ·) <| Finset.sum_congr rfl
    fun _ _ => mul_left_comm _ _ _

def traceDir (D : Idx → Direction) := ∑ a, D a a

def remDiv (g : Sym2Field4) (p : V) (x : Direction) :=
  ∑ a, ∑ b, motion g p a b a * x b

theorem div_step (h : Region g U) (hp : p ∈ U) {D : Idx → Direction}
    (hd : ∀ d, VecStep g p d F (D d)) :
    divergence g (vector g F) p = traceDir D + remDiv g p (F p) := by
  rw [h.div_components hp (fun i => (hd 0 i).diff),traceDir,remDiv,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hd a a).rate,add_assoc,← Finset.sum_add_distrib]
  refine congrArg (D a a + ·) (Finset.sum_congr rfl fun b _ => ?_)
  simp only [motion,Pi.sub_apply,sub_mul]
  linarith only [congrArg (· * F p b) (rot_skew h hp a a b) |>.trans (zero_mul _)]

theorem div_error (h : Region g U) (hp : p ∈ U) {Λ : ℝ}
    (hn : 0 < admLapse4 g p) (hl : admLapse4 g p ≤ Λ) (hx : ∀ i, |X i| ≤ x) :
    |remDiv g p X| ≤ 16 * (Λ * mag g 2 p * x) :=
  (sum_abs4 fun a => sum_abs4 fun b =>
    bound_mul (motion_bound h hp hn hl a b a) (hx b)).trans_eq (by ring)

theorem div_weight (h : Region g U) (hp : p ∈ U) {D : Idx → Direction} {v : Direction}
    (hd : ∀ d, VecStep g p d F (D d)) (hf : ∀ d, Rate g p d f (v d)) :
    divergence g (vector g (fun q i => f q * F q i)) p =
      f p * divergence g (vector g F) p + ∑ a, v a * F p a := by
  rw [div_step h hp (fun d => (hd d).weight (hf d)),div_step h hp hd]
  simp only [traceDir,remDiv,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  simp_rw [mul_left_comm (motion g p _ _ _) (f p)]
  ring

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
