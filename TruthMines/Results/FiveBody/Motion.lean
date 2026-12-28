module

public import TruthMines.Results.FiveBody.PairDynamics

/-!
# Motions of particles and centers, with time in either orientation

The velocity coordinate is always the derivative with respect to the
chosen time parameter. Reversing time negates velocity and leaves the
second derivative unchanged.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

def spinMap : Space →L[ℝ] Space →L[ℝ] Space :=
  (LinearMap.mk₂ ℝ spin spin_add_left spin_smul_left spin_add_right spin_smul_right).mkContinuous₂
    1 fun x y => by rw [one_mul]; exact norm_spin_le x y

lemma spin_deriv {x y : ℝ → Space} {u v : Space} {t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => spin (x s) (y s)) (spin (x t) v + spin u (y t)) t :=
  ContinuousLinearMap.hasDerivAt_of_bilinear (B := spinMap) (fun _ => hx) (fun _ => hy)

structure Motion where
  q : ℝ → Space
  u : ℝ → Space

namespace Motion

instance : Sub Motion := ⟨fun X Y => ⟨X.q - Y.q,X.u - Y.u⟩⟩

@[simp] lemma sub_q (X Y : Motion) (t : ℝ) : (X-Y).q t = X.q t - Y.q t := rfl
@[simp] lemma sub_u (X Y : Motion) (t : ℝ) : (X-Y).u t = X.u t - Y.u t := rfl

def bary (m : PairMass) (X Y : Motion) : Motion :=
  ⟨fun t => m.center (X.q t) (Y.q t),fun t => m.center (X.u t) (Y.u t)⟩

def reverse (X : Motion) (T : ℝ) : Motion := ⟨fun t => X.q (T-t),fun t => -X.u (T-t)⟩

def Moves (X : Motion) (t : ℝ) := HasDerivAt X.q (X.u t) t
def Accel (X : Motion) (t : ℝ) (a : Space) := HasDerivAt X.u a t

def orbitSpin (X : Motion) (t : ℝ) := spin (X.q t) (X.u t)

variable {X Y : Motion} {t T : ℝ} {a b : Space}

lemma Moves.sub (hx : X.Moves t) (hy : Y.Moves t) : (X-Y).Moves t :=
  HasDerivAt.sub hx hy
lemma Accel.sub (hx : X.Accel t a) (hy : Y.Accel t b) : (X-Y).Accel t (a-b) :=
  HasDerivAt.sub hx hy
lemma Moves.bary (m : PairMass) (hx : X.Moves t) (hy : Y.Moves t) :
    (Motion.bary m X Y).Moves t := m.center_deriv hx hy
lemma Accel.bary (m : PairMass) (hx : X.Accel t a) (hy : Y.Accel t b) :
    (Motion.bary m X Y).Accel t (m.center a b) := m.center_deriv hx hy

lemma Moves.reverse (hx : X.Moves (T-t)) : (X.reverse T).Moves t := by
  unfold Moves at hx ⊢
  have he := hx.scomp t ((hasDerivAt_const t T).sub (hasDerivAt_id' t))
  simp only [zero_sub, neg_smul, one_smul] at he
  exact he

lemma Accel.reverse (hx : X.Accel (T-t) a) : (X.reverse T).Accel t a := by
  unfold Accel at hx ⊢
  have he := (hx.scomp t ((hasDerivAt_const t T).sub (hasDerivAt_id' t))).neg
  simp only [zero_sub, neg_smul, one_smul,neg_neg] at he
  exact he

lemma orbit_deriv (hx : X.Moves t) (ha : X.Accel t a) :
    HasDerivAt X.orbitSpin (spin (X.q t) a) t := by
  have h := spin_deriv hx ha
  rw [spin_self,add_zero] at h
  exact h

lemma torque_deriv {k : ℝ} (hx : X.Moves t)
    (ha : X.Accel t (k • grav (X.q t) + a)) :
    HasDerivAt X.orbitSpin (spin (X.q t) a) t := by
  simpa only [grav, spin_add_right, spin_smul_right,spin_self,smul_zero,zero_add] using
    orbit_deriv hx ha

lemma Moves.continuous (hx : X.Moves t) : ContinuousAt X.q t := HasDerivAt.continuousAt hx
lemma Accel.continuous (hx : X.Accel t a) : ContinuousAt X.u t := HasDerivAt.continuousAt hx

end Motion
end TruthMines.FiveBody
