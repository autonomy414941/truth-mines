module

public import TruthMines.Results.SymplecticOdd.Statement
public import TruthMines.Results.SymplecticTorus.Affine
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V} {A : Action G V Λ} {g h k : G} {x y z : V}
  {W U : Submodule ℝ V} {H : Subgroup G}

def push (A : Action G V Λ) (g : G) (W : Submodule ℝ V) : Submodule ℝ V :=
  W.map (A.ρ g).toLinearMap

lemma push_mem (A : Action G V Λ) (g : G) (hx : x ∈ W) : A.ρ g x ∈ push A g W :=
  ⟨x,hx,rfl⟩

lemma push_one (A : Action G V Λ) (W : Submodule ℝ V) : push A 1 W = W := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (A.rho_one x).symm ▸ hx
  · exact fun hv => ⟨v,hv,A.rho_one v⟩

lemma push_mul (A : Action G V Λ) (g h : G) (W : Submodule ℝ V) :
    push A (g*h) W = push A g (push A h W) := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨A.ρ h x,push_mem A h hx,(A.rho_mul g h x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,A.rho_mul g h x⟩

lemma push_perp (A : Action G V Λ) (g : G) (he : U ≤ Wᗮ) :
    push A g U ≤ (push A g W)ᗮ := by
  rintro _ ⟨y,hy,rfl⟩
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x,hx,rfl⟩
  exact (A.iso g x y).trans ((Submodule.mem_orthogonal _ _).mp (he hy) _ hx)

lemma push_mono (A : Action G V Λ) (g : G) (he : U ≤ W) : push A g U ≤ push A g W :=
  Submodule.map_mono he

lemma steady_of_eq (he : push A g W = push A h W) : push A (h⁻¹*g) W = W := by
  rw [push_mul,he,← push_mul,inv_mul_cancel,push_one]

/-- The translates of W constitute an orthogonal system of imprimitivity. -/
structure Block (A : Action G V Λ) (W : Submodule ℝ V) : Prop where
  root : ∃ g, A.Mirror g ∧ A.normal g ≤ W
  sep : ∀ g, push A g W = W ∨ push A g W ≤ Wᗮ

lemma Block.cases (hb : Block A W) (g h : G) :
    push A g W = push A h W ∨ push A g W ≤ (push A h W)ᗮ := by
  rcases hb.sep (h⁻¹*g) with e|e
  · left
    simpa only [← push_mul,mul_inv_cancel_left] using congrArg (push A h) e
  · right
    simpa only [← push_mul,mul_inv_cancel_left] using push_perp A h e

lemma Block.translate (hb : Block A W) (g : G) : Block A (push A g W) := by
  obtain ⟨k,hk,he⟩ := hb.root
  refine ⟨⟨_,hk.conj g,by rw [normal_conj]; exact push_mono A g he⟩,?_⟩
  intro h
  rw [← push_mul]
  exact hb.cases _ _

lemma Block.induction (hb : Block A W) {P : V → Prop}
    (hp : ∀ a, ∀ v ∈ W, P (A.ρ a v)) (h0 : P 0)
    (hs : ∀ x y, P x → P y → P (x+y)) (x : V) : P x := by
  obtain ⟨g,hg,he⟩ := hb.root
  apply hg.on_orbit _ h0 hs
  intro a v hv
  rw [normal_conj] at hv
  obtain ⟨z,hz,rfl⟩ := hv
  exact hp _ _ (he hz)

lemma Block.detect (hb : Block A W)
    (he : ∀ a, ∀ v ∈ W, ⟪A.ρ a v,x⟫ = ⟪A.ρ a v,y⟫) : x = y := by
  have e (z : V) : ⟪z,x-y⟫ = 0 := by
    apply hb.induction _ _ _ z
    · intro a v hv
      rw [inner_sub_right,he a v hv,sub_self]
    · exact inner_zero_left _
    · intro s t h₁ h₂
      rw [inner_add_left,h₁,h₂,add_zero]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (e _))

def steady (A : Action G V Λ) (H : Subgroup G) (W : Submodule ℝ V) : Subgroup G where
  carrier := {a | a ∈ H ∧ push A a W = W}
  one_mem' := ⟨H.one_mem,push_one A _⟩
  mul_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨H.mul_mem ha hb,by rw [push_mul,eb,ea]⟩
  inv_mem' := by
    rintro a ⟨ha,ea⟩
    exact ⟨H.inv_mem ha,by simpa using steady_of_eq ((push_one A W).trans ea.symm)⟩

def axis (A : Action G V Λ) (H : Subgroup G) (W : Submodule ℝ V) : Submodule ℝ V :=
  W ⊓ tangent A (steady A H W)

lemma steady_mem (ha : g ∈ steady A H W) (hx : x ∈ W) : A.ρ g x ∈ W :=
  (show push A g W = W from ha.2) ▸ push_mem A g hx

/-- A lift with specified displacement modulo the lattice, based at x. -/
def step (A : Action G V Λ) (x : V) (k : G) (v : V) : Prop := A.act k x - x - v ∈ Λ

lemma step_zero (A : Action G V Λ) (x : V) : step A x 1 0 := by
  have h := A.act_mul_sub 1 1 x
  rw [one_mul,show A.act 1 (A.act 1 x) = A.act 1 x + A.b 1 by rw [act,rho_one],add_sub_cancel_left] at h
  unfold step
  rwa [act,rho_one,add_sub_cancel_left,sub_zero]

lemma step.mul (hs : step A x g y) (ht : step A x h z) :
    step A x (g*h) (y + A.ρ g z) := by
  have e := A.integral g _ ht
  rw [map_sub,← act_sub] at e
  unfold step at *
  convert Λ.sub_mem (Λ.add_mem hs e) (A.act_mul_sub g h x) using 1
  abel

lemma step.conj (hs : step A x g y) (ha : A.act h x - x ∈ Λ) :
    step A x (h*g*h⁻¹) (A.ρ h y) := by
  have e₁ : step A x h 0 := by unfold step; rwa [sub_zero]
  have e₂ : step A x h⁻¹ 0 := by unfold step; rw [sub_zero]; exact fixed_inv ha
  simpa only [map_zero,zero_add,add_zero] using (e₁.mul hs).mul e₂

/-- The local motion fixes the orthogonal complement, centralizes the
block stabilizer and preserves the given component in block directions. -/
structure Local (A : Action G V Λ) (H : Subgroup G) (x : V)
    (W : Submodule ℝ V) (r : G) (d : V) : Prop where
  support : A.normal r ≤ W
  central : ∀ a ∈ steady A H W, Commute r a
  fixed : d ∈ axis A H W
  shift : step A x r d

lemma supported_mem (hr : A.normal g ≤ W) (hx : x ∈ W) : A.ρ g x ∈ W := by
  rw [← sub_sub_cancel x (A.ρ g x)]
  exact W.sub_mem hx (hr (A.move_mem g x))

lemma supported_off (hr : A.normal g ≤ W) (hx : x ∈ Wᗮ) : A.ρ g x = x :=
  mem_perp_iff.mp (Submodule.orthogonal_le hr hx)

end TruthMines.Results.SymplecticOdd
