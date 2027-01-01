/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.LocalBounds
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Periodic
public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintExtension
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

/-! # Smooth native reflected profiles in the actual Hölder space

The ordinary global smoothness of a frozen native profile, its four
reflections, and a compact fundamental cell provide bounded jets of
every finite order. They therefore define elements of the actual
periodic big-Hölder spaces used in the bordered equation (not a
different type of smooth test functions). -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped NNReal ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {f:OrbitPlane→ℝ}

theorem reflected_period_x (h:IsReflectedEven2D f)(x y:ℝ):
    f (x+2*Real.pi,y)=f (x,y):=by
  have E:=(h (-x) y).2.1
  rw [show 2*Real.pi- -x=x+2*Real.pi by ring,(h x y).1] at E
  exact E

theorem reflected_period_y (h:IsReflectedEven2D f)(x y:ℝ):
    f (x,y+2*Real.pi)=f (x,y):=by
  have E:=(h x (-y)).2.2.2
  rw [show 2*Real.pi- -y=y+2*Real.pi by ring,(h x y).2.2.1] at E
  exact E

private theorem reflected_jet_period_x (h:IsReflectedEven2D f)(n:ℕ)(y:ℝ):
    Periodic (fun x=>iteratedFDeriv ℝ n f (x,y)) (2*Real.pi):=by
  intro x
  have he:(fun z:OrbitPlane=>f (z+(2*Real.pi,0)))=f:=funext fun z=>by
    rw [show z+(2*Real.pi,0)=(z.1+2*Real.pi,z.2) by apply Prod.ext <;> simp]
    exact reflected_period_x h z.1 z.2
  have hd:=congrFun (congrArg (iteratedFDeriv ℝ n) he) (x,y)
  rw [iteratedFDeriv_comp_add_right] at hd
  simpa using hd

private theorem reflected_jet_period_y (h:IsReflectedEven2D f)(n:ℕ)(x:ℝ):
    Periodic (fun y=>iteratedFDeriv ℝ n f (x,y)) (2*Real.pi):=by
  intro y
  have he:(fun z:OrbitPlane=>f (z+(0,2*Real.pi)))=f:=funext fun z=>by
    rw [show z+(0,2*Real.pi)=(z.1,z.2+2*Real.pi) by apply Prod.ext <;> simp]
    exact reflected_period_y h z.1 z.2
  have hd:=congrFun (congrArg (iteratedFDeriv ℝ n) he) (x,y)
  rw [iteratedFDeriv_comp_add_right] at hd
  simpa using hd

theorem reflected_smooth_hasBoundedHolder (m:ℕ){α:ℝ≥0}(ha:α≤1)
    (fs:ContDiff ℝ ∞ f)(fr:IsReflectedEven2D f):HasBoundedHolder m α f:=by
  let P:=2*Real.pi
  have hp:0<P:=by dsimp [P];positivity
  let K:=Icc 0 P×ˢIcc 0 P
  have Kc:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have Kn:K.Nonempty:=⟨(0,0),⟨⟨le_rfl,hp.le⟩,⟨le_rfl,hp.le⟩⟩⟩
  have B(n:Fin (m+2)):∃C:ℝ,0≤C∧∀p∈K,‖iteratedFDeriv ℝ n.val f p‖≤C:=by
    obtain ⟨q,hq,hmax⟩:=Kc.exists_isMaxOn Kn (fs.continuous_iteratedFDeriv (m:=n.val) (by simp)).norm.continuousOn
    exact ⟨_,norm_nonneg _,fun p hp=>hmax hp⟩
  choose C hC H using B
  let c:ℝ:=∑ n,C n
  have cn:0≤c:=Finset.sum_nonneg (fun i _=>hC i)
  apply hasBoundedHolder_of_derivative_bound ha (fs.of_le (by simp)) c.toNNReal
  rw [Real.coe_toNNReal c cn]
  intro n hn p
  let i:Fin (m+2):=⟨n,by omega⟩
  let a:=⌊p.1/P⌋
  let b:=⌊p.2/P⌋
  let q:OrbitPlane:=(p.1-a*P,p.2-b*P)
  have hq:q∈K:=⟨⟨Int.sub_floor_div_mul_nonneg _ hp,(Int.sub_floor_div_mul_lt _ hp).le⟩,
    ⟨Int.sub_floor_div_mul_nonneg _ hp,(Int.sub_floor_div_mul_lt _ hp).le⟩⟩
  have e:iteratedFDeriv ℝ n f p=iteratedFDeriv ℝ n f q:=by
    calc
      _=iteratedFDeriv ℝ n f (p.1-a*P,p.2):=
        ((reflected_jet_period_x fr n p.2).sub_int_mul_eq a).symm
      _=_:=((reflected_jet_period_y fr n (p.1-a*P)).sub_int_mul_eq b).symm
  rw [e]
  exact (H i q hq).trans (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i))

def reflectedHolder (m:ℕ){α:ℝ≥0}(ha:α≤1)
    (fs:ContDiff ℝ ∞ f)(fr:IsReflectedEven2D f):EvenPeriodic2 m α:=
  EvenPeriodic2.ofFun f (reflected_smooth_hasBoundedHolder m ha fs fr)
    (reflected_period_x fr) (reflected_period_y fr) (fun x y=>(fr x y).1) (fun x y=>(fr x y).2.2.1)

@[simp] theorem reflectedHolder_apply (m:ℕ){α:ℝ≥0}(ha:α≤1)
    (fs:ContDiff ℝ ∞ f)(fr:IsReflectedEven2D f)(p:OrbitPlane):
    reflectedHolder m ha fs fr p=f p:=rfl

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
