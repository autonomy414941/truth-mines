module

public import TruthMines.Results.JacobianElliptic.Parity

/-!
# All weights on the field at the point at infinity of the cubic
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {L R : Plane K → ℤ} {c d m n : ℤ}

variable {W V : WeightFn (Plane K)} {k : ℤ}

theorem orders_compatible (hw : OnFiber P W) (hv : OnFiber P V) :
    Compatible P W.val V.val := by
  refine ⟨fun h₁ h₂ => W.mul h₁ h₂,fun h₁ h₂ => V.mul h₁ h₂,fun h hn =>
    ⟨hw h hn,hv h hn⟩,?_⟩
  intro u v hu hv' hl hr
  right
  rw [add_comm]
  exact ⟨(strict_add hv' (AtMost.self W u) hl).2,(strict_add hv' (AtMost.self V u) hr).2⟩

structure AtInfinity (W : WeightFn (Plane K)) (x y : Plane K) (m : ℤ) : Prop where
  pos : 0<m
  first : W.val x=2*m
  second : W.val y=3*m

theorem Model.infinity (f : Model P a b x y t) (hw : OnFiber P W) (hp : 0<W.val x) :
    AtInfinity W x y (W.val y-W.val x) := by
  have h := (cubic_pole hw f.left f.right f.cubic f.xn hp).2
  constructor <;> omega

theorem Model.both (f : Model P a b x y t)
    (hw : OnFiber P W) (hv : OnFiber P V) (h : AtInfinity W x y m) (h' : AtInfinity V x y n)
    (hu : u≠0) : ∃ k : ℤ, W.val u=k*m ∧ V.val u=k*n :=
  (orders_compatible hw hv).field_values f h.pos h'.pos ⟨h.first,h'.first⟩
    ⟨h.second,h'.second⟩ hu

theorem Model.every (f : Model P a b x y t)
    (hw : OnFiber P W) (h : AtInfinity W x y m) (hu : u≠0) : m ∣ W.val u := by
  obtain ⟨k,hk,_⟩ := f.both hw hw h h hu
  exact ⟨k,hk.trans (mul_comm _ _)⟩

theorem Model.same (f : Model P a b x y t)
    (hw : OnFiber P W) (hv : OnFiber P V) (h : AtInfinity W x y m) (h' : AtInfinity V x y n)
    (hu : u≠0) (hp : 0<W.val u) (he : W.val u=V.val u) : m=n := by
  obtain ⟨k,h₁,h₂⟩ := f.both hw hv h h' hu
  have hk : k≠0 := fun e => hp.ne' (by rw [h₁,e,zero_mul])
  exact mul_left_cancel₀ hk (h₁.symm.trans (he.trans h₂))

theorem Model.transfer (f : Model P a b x y t)
    (hw : OnFiber P W) (hv : OnFiber P V) (hx : 0<W.val x) (hy : 0<V.val x)
    (hu : u≠0) (hp : 0<W.val u) : 0<V.val u := by
  have h := f.infinity hw hx
  have h' := f.infinity hv hy
  obtain ⟨k,h₁,h₂⟩ := f.both hw hv h h' hu
  rw [h₂]
  exact mul_pos (pos_of_mul_pos_left (hp.trans_eq h₁) h.pos.le) h'.pos

end
end TruthMines.JacobianElliptic
