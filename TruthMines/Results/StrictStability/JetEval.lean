module

public import TruthMines.Results.StrictStability.Jet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! Error calculus for the local jet computation. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter Asymptotics Topology

namespace Jet

def ev (p : Jet) (u : ℂ) : ℂ :=
  p.a0 + p.a1*u + p.a2*u^2 + p.a3*u^3 + p.a4*u^4 + p.a5*u^5 + p.a6*u^6 + p.a7*u^7 + p.a8*u^8

@[simp] theorem ev_zero (p : Jet) : p.ev 0 = p.a0 := by simp [ev]

theorem ev_lim (p : Jet) : Tendsto p.ev (𝓝 0) (𝓝 (p.a0:ℂ)) := by
  rw [←ev_zero]
  show ContinuousAt _ _
  unfold ev
  fun_prop

theorem ev_const (a : ℤ) (u : ℂ) : (const a).ev u = a := by simp [ev,const]

theorem ev_add (p q : Jet) (u : ℂ) : (p.add q).ev u = p.ev u + q.ev u := by
  simp only [ev,add,Int.cast_add]
  ring

theorem ev_scale (a : ℤ) (p : Jet) (u : ℂ) : (scale a p).ev u = a * p.ev u := by
  simp only [ev,scale,Int.cast_mul]
  ring

theorem ev_shift (p : Jet) (u : ℂ) :
    u * p.ev u - p.shift.ev u = (p.a8:ℂ) * u^9 := by
  simp only [ev,shift,Int.cast_zero]
  ring

set_option maxHeartbeats 1500000 in
theorem ev_mul (p q : Jet) :
    (fun u => p.ev u * q.ev u - (p.mul q).ev u) =O[𝓝 0] fun u => u^9 := by
  let f := fun u : ℂ =>
    ((p.a1:ℂ)*q.a8 + (p.a2:ℂ)*q.a7 + (p.a3:ℂ)*q.a6 + (p.a4:ℂ)*q.a5 + (p.a5:ℂ)*q.a4 + (p.a6:ℂ)*q.a3 + (p.a7:ℂ)*q.a2 + (p.a8:ℂ)*q.a1) * u^0 +
    ((p.a2:ℂ)*q.a8 + (p.a3:ℂ)*q.a7 + (p.a4:ℂ)*q.a6 + (p.a5:ℂ)*q.a5 + (p.a6:ℂ)*q.a4 + (p.a7:ℂ)*q.a3 + (p.a8:ℂ)*q.a2) * u^1 +
    ((p.a3:ℂ)*q.a8 + (p.a4:ℂ)*q.a7 + (p.a5:ℂ)*q.a6 + (p.a6:ℂ)*q.a5 + (p.a7:ℂ)*q.a4 + (p.a8:ℂ)*q.a3) * u^2 +
    ((p.a4:ℂ)*q.a8 + (p.a5:ℂ)*q.a7 + (p.a6:ℂ)*q.a6 + (p.a7:ℂ)*q.a5 + (p.a8:ℂ)*q.a4) * u^3 +
    ((p.a5:ℂ)*q.a8 + (p.a6:ℂ)*q.a7 + (p.a7:ℂ)*q.a6 + (p.a8:ℂ)*q.a5) * u^4 +
    ((p.a6:ℂ)*q.a8 + (p.a7:ℂ)*q.a7 + (p.a8:ℂ)*q.a6) * u^5 +
    ((p.a7:ℂ)*q.a8 + (p.a8:ℂ)*q.a7) * u^6 +
    ((p.a8:ℂ)*q.a8) * u^7
  have h : ContinuousAt f 0 := by unfold f; fun_prop
  have hh := (h.tendsto.isBigO_one ℂ).mul (isBigO_refl (fun u : ℂ => u^9) (𝓝 0))
  simp only [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  simp only [f,ev,mul,Int.cast_add,Int.cast_mul]
  ring

theorem mul_quot (p q : Jet) (h : q.a0 = 1) : mul q (quot p q) = p := by
  simp only [quot,mul,h,one_mul]
  cases p
  congr 1 <;> abel

theorem ev_order (p : Jet) :
    (fun u => p.ev u - (p.a0:ℂ)) =O[𝓝 0] fun u => u := by
  let f := fun u : ℂ => p.a1 * u^0 + p.a2 * u^1 + p.a3 * u^2 + p.a4 * u^3 + p.a5 * u^4 + p.a6 * u^5 + p.a7 * u^6 + p.a8 * u^7
  have h : ContinuousAt f 0 := by unfold f; fun_prop
  have hh := (h.tendsto.isBigO_one ℂ).mul (isBigO_refl (fun u : ℂ => u) (𝓝 0))
  simp only [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  unfold ev f
  ring

end Jet

def Fits (f : ℂ → ℂ) (p : Jet) :=
  (fun u => f u - p.ev u) =O[𝓝 0] fun u => u^9

namespace Fits

open Jet
variable {f g : ℂ → ℂ} {p q : Jet}

theorem lim (h : Fits f p) : Tendsto f (𝓝 0) (𝓝 (p.a0:ℂ)) := by
  have h₀ : Tendsto (fun u : ℂ => u^9) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).pow 9
  simpa using (IsBigO.trans_tendsto h h₀).add p.ev_lim

theorem const (a : ℤ) : Fits (fun _ => a) (Jet.const a) := by
  refine IsBigO.of_bound 0 (Eventually.of_forall fun u => ?_)
  simp [ev_const]

theorem add (h : Fits f p) (k : Fits g q) : Fits (fun u => f u + g u) (p.add q) := by
  refine (IsBigO.add h k).congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  simp only [ev_add]
  ring

theorem scale (a : ℤ) (h : Fits f p) : Fits (fun u => a * f u) (Jet.scale a p) := by
  refine (IsBigO.const_mul_left h (a:ℂ)).congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  simp only [ev_scale]
  ring

theorem mul (h : Fits f p) (k : Fits g q) : Fits (fun u => f u * g u) (p.mul q) := by
  have h₁ := IsBigO.mul h (k.lim.isBigO_one ℂ)
  have h₂ := (p.ev_lim.isBigO_one ℂ).mul k
  simp only [mul_one,one_mul] at h₁ h₂
  refine ((h₁.add h₂).add (ev_mul p q)).congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  ring

theorem shift (h : Fits f p) : Fits (fun u => u * f u) p.shift := by
  have h₁ := ((show Tendsto (fun u : ℂ => u) (𝓝 0) (𝓝 0) from tendsto_id).isBigO_one ℂ).mul h
  simp only [one_mul] at h₁
  refine (h₁.add ((isBigO_refl (fun u : ℂ => u^9) (𝓝 0)).const_mul_left (p.a8:ℂ))).congr'
    (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  dsimp only
  rw [←ev_shift]
  ring


theorem cancel {r : ℂ → ℂ} (ht : Tendsto r (𝓝 0) (𝓝 1))
    (h : (fun u => r u * f u) =O[𝓝 0] fun u => u^9) :
    f =O[𝓝 0] fun u => u^9 := by
  have hh := ((ht.inv₀ one_ne_zero).isBigO_one ℂ).mul h
  simp only [one_mul] at hh
  refine hh.congr' ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually_ne one_ne_zero] with u hu
  exact inv_mul_cancel_left₀ hu _

theorem quot (h : Fits f p) (k : Fits g q) (hq : q.a0 = 1) :
    Fits (fun u => f u / g u) (Jet.quot p q) := by
  have ht := k.lim
  rw [hq,Int.cast_one] at ht
  have h₀ : Fits (Jet.quot p q).ev (Jet.quot p q) := by
    refine IsBigO.of_bound 0 (Eventually.of_forall fun u => ?_)
    simp
  have h₁ := k.mul h₀
  rw [mul_quot p q hq] at h₁
  apply cancel ht
  refine (IsBigO.sub h h₁).congr' ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually_ne one_ne_zero] with u hu
  field_simp
  ring

theorem order (h : Fits f p) :
    (fun u => f u - (p.a0:ℂ)) =O[𝓝 0] fun u => u := by
  have ht : ContinuousAt (fun x : ℂ => x^8) 0 := by fun_prop
  have he := (ht.tendsto.isBigO_one ℂ).mul (isBigO_refl (fun u : ℂ => u) (𝓝 0))
  simp only [one_mul,←pow_succ] at he
  refine ((IsBigO.trans h he).add p.ev_order).congr'
    (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  ring

end Fits

end TruthMines.Results.StrictStability
