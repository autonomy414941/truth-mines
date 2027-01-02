module

public import TruthMines.Results.KerrDeSitterUniqueness.OrbitTransitionBoundary
import Mathlib.Tactic

/-! # Identification of opposite horizon and axis marks
Continuity and surjectivity on the full closed rectangle are enough;
no differentiability of its boundary extension is imposed. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.Transition
variable {S T:Space}{I:Between S T}(E:Extension I)

private theorem endpoint_const (f:ℝ→ℝ)(hc:Continuous f)
    (h:∀ x∈Icc 0 Real.pi,f x=0∨f x=Real.pi):
    ∀ x∈Icc 0 Real.pi,f x=f 0:=by
  intro x hx
  exact isPreconnected_Icc.constant_of_mapsTo
    (((Set.finite_singleton Real.pi).insert (0:ℝ)).isDiscrete) hc.continuousOn
    (fun y hy=>by simpa using h y hy) hx ⟨le_rfl,Real.pi_pos.le⟩

private theorem endpoint_ne_complement (a:ℝ)(ha:a=0∨a=Real.pi):a≠Real.pi-a:=by
  rcases ha with rfl|rfl <;> linarith [Real.pi_pos]

def x0:ℝ:=(E.F (0,0)).1
def y0:ℝ:=(E.F (0,0)).2

theorem x0_mem:x0 E=0∨x0 E=Real.pi:=
  (Extension.horizon_boundary I E _ ⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩).mpr (Or.inl rfl)

theorem y0_mem:y0 E=0∨y0 E=Real.pi:=
  (Extension.axis_boundary I E _ ⟨⟨le_rfl,Real.pi_pos.le⟩,⟨le_rfl,Real.pi_pos.le⟩⟩).mpr (Or.inl rfl)

theorem left_mark(y:ℝ)(hy:y∈Icc 0 Real.pi):(E.F (0,y)).1=x0 E:=by
  apply endpoint_const (fun y=>(E.F (0,y)).1) (E.cont.comp (continuous_const.prodMk continuous_id)).fst _ y hy
  intro y hy
  exact (Extension.horizon_boundary I E _ ⟨⟨le_rfl,Real.pi_pos.le⟩,hy⟩).mpr (Or.inl rfl)

theorem bottom_mark(x:ℝ)(hx:x∈Icc 0 Real.pi):(E.F (x,0)).2=y0 E:=by
  apply endpoint_const (fun x=>(E.F (x,0)).2) (E.cont.comp (continuous_id.prodMk continuous_const)).snd _ x hx
  intro x hx
  exact (Extension.axis_boundary I E _ ⟨hx,⟨le_rfl,Real.pi_pos.le⟩⟩).mpr (Or.inl rfl)

theorem right_mark(y:ℝ)(hy:y∈Icc 0 Real.pi):(E.F (Real.pi,y)).1=Real.pi-x0 E:=by
  have h0:=x0_mem E
  have hx:Real.pi-x0 E=0∨Real.pi-x0 E=Real.pi:=by rcases h0 with h|h <;> simp [h]
  have hq:(Real.pi-x0 E,Real.pi/2)∈closedOrbitRect2:=by
    refine ⟨?_,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩⟩
    rcases hx with e|e <;> simp [e,Real.pi_pos.le]
  obtain ⟨p,hp,hF⟩:=Extension.surj I E hq
  have e:(E.F p).1=Real.pi-x0 E:=congrArg Prod.fst hF
  have ph:p.1=0∨p.1=Real.pi:=(Extension.horizon_boundary I E p hp).mp (e ▸ hx)
  have pp:p.1=Real.pi:=by
    rcases ph with h|h
    · have pe:p=(0,p.2):=Prod.ext h rfl
      have l:=left_mark E p.2 hp.2
      rw [←pe,e] at l
      exact False.elim (endpoint_ne_complement _ h0 l.symm)
    · exact h
  have pe:p=(Real.pi,p.2):=Prod.ext pp rfl
  have con:=endpoint_const (fun t=>(E.F (Real.pi,t)).1) (E.cont.comp (continuous_const.prodMk continuous_id)).fst
    (fun t ht=>(Extension.horizon_boundary I E _ ⟨⟨Real.pi_pos.le,le_rfl⟩,ht⟩).mpr (Or.inr rfl))
  rw [pe] at e
  exact (con y hy).trans ((con p.2 hp.2).symm.trans e)

theorem top_mark(x:ℝ)(hx:x∈Icc 0 Real.pi):(E.F (x,Real.pi)).2=Real.pi-y0 E:=by
  have h0:=y0_mem E
  have hy:Real.pi-y0 E=0∨Real.pi-y0 E=Real.pi:=by rcases h0 with h|h <;> simp [h]
  have hq:(Real.pi/2,Real.pi-y0 E)∈closedOrbitRect2:=by
    refine ⟨⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,?_⟩
    rcases hy with e|e <;> simp [e,Real.pi_pos.le]
  obtain ⟨p,hp,hF⟩:=Extension.surj I E hq
  have e:(E.F p).2=Real.pi-y0 E:=congrArg Prod.snd hF
  have ph:p.2=0∨p.2=Real.pi:=(Extension.axis_boundary I E p hp).mp (e ▸ hy)
  have pp:p.2=Real.pi:=by
    rcases ph with h|h
    · have pe:p=(p.1,0):=Prod.ext rfl h
      have l:=bottom_mark E p.1 hp.1
      rw [←pe,e] at l
      exact False.elim (endpoint_ne_complement _ h0 l.symm)
    · exact h
  have pe:p=(p.1,Real.pi):=Prod.ext rfl pp
  have con:=endpoint_const (fun t=>(E.F (t,Real.pi)).2) (E.cont.comp (continuous_id.prodMk continuous_const)).snd
    (fun t ht=>(Extension.axis_boundary I E _ ⟨ht,⟨Real.pi_pos.le,le_rfl⟩⟩).mpr (Or.inr rfl))
  rw [pe] at e
  exact (con x hx).trans ((con p.1 hp.1).symm.trans e)

def sx:ℝ:=1-2*x0 E/Real.pi
def sy:ℝ:=1-2*y0 E/Real.pi

theorem sx_cases:sx E=1∨sx E= -1:=by
  unfold sx
  rcases x0_mem E with h|h
  · left;rw [h];ring
  · right;rw [h];field_simp [Real.pi_pos.ne'];ring

theorem sy_cases:sy E=1∨sy E= -1:=by
  unfold sy
  rcases y0_mem E with h|h
  · left;rw [h];ring
  · right;rw [h];field_simp [Real.pi_pos.ne'];ring

theorem sx_sq:(sx E)^2=1:=by rcases sx_cases E with h|h <;> rw [h] <;> norm_num
theorem sy_sq:(sy E)^2=1:=by rcases sy_cases E with h|h <;> rw [h] <;> norm_num

theorem sx_width:sx E*(Real.pi-2*x0 E)=Real.pi:=by
  unfold sx
  rcases x0_mem E with h|h <;> rw [h] <;> field_simp [Real.pi_pos.ne'] <;> ring

theorem sy_height:sy E*(Real.pi-2*y0 E)=Real.pi:=by
  unfold sy
  rcases y0_mem E with h|h <;> rw [h] <;> field_simp [Real.pi_pos.ne'] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.Transition
