module

public import TruthMines.Results.SphericalPoints.Change

/-!
# Oriented integral bases and changes of variables
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R]

lemma act_base (x : R × R) : act (1,0) (0,1) x = x := by simp [act]

lemma first_inv {u v : R × R} (h : det u v = 1) :
    act u v (v.2,-u.2) = (1,0) := by
  ext <;> simp only [act]
  · unfold det at h
    linear_combination h
  · ring

lemma second_inv {u v : R × R} (h : det u v = 1) :
    act u v (-v.1,u.1) = (0,1) := by
  ext <;> simp only [act]
  · ring
  · unfold det at h
    linear_combination h

def liftVec (K : Type*) [CommRing K] (x : ℤ × ℤ) : K × K := (x.1,x.2)

lemma det_cast (K : Type*) [CommRing K] (x y : ℤ × ℤ) :
    det (liftVec K x) (liftVec K y) = ((det x y : ℤ) : K) := by simp [liftVec, det]

lemma liftVec_act (K : Type*) [CommRing K] (x y z : ℤ × ℤ) :
    liftVec K (act x y z) = act (liftVec K x) (liftVec K y) (liftVec K z) := by simp [liftVec, act]

structure Frame where
  u : ℤ × ℤ
  v : ℤ × ℤ
  oriented : det u v = 1

namespace Frame

def base : Frame := ⟨(1,0),(0,1), by simp [det]⟩

def mul (M N : Frame) : Frame :=
  ⟨act M.u M.v N.u, act M.u M.v N.v, by rw [act_det, M.oriented, N.oriented, one_mul]⟩

def inv (M : Frame) : Frame :=
  ⟨(M.v.2,-M.u.2), (-M.v.1,M.u.1), by
    have h := M.oriented
    simp only [det] at h ⊢
    linear_combination h⟩

@[ext] lemma ext {M N : Frame} (hu : M.u = N.u) (hv : M.v = N.v) : M = N := by
  cases M; cases N; cases hu; cases hv; rfl

@[simp] lemma mul_assoc (M N P : Frame) : (M.mul N).mul P = M.mul (N.mul P) :=
  ext (act_assoc ..) (act_assoc ..)

@[simp] lemma mul_base (M : Frame) : M.mul base = M :=
  ext (act_left ..) (act_right ..)

@[simp] lemma base_mul (M : Frame) : base.mul M = M :=
  ext (act_base _) (act_base _)

@[simp] lemma mul_inv (M : Frame) : M.mul M.inv = base :=
  ext (first_inv M.oriented) (second_inv M.oriented)

@[simp] lemma inv_inv (M : Frame) : M.inv.inv = M := by
  apply ext <;> simp [inv]

@[simp] lemma inv_mul (M : Frame) : M.inv.mul M = base := by
  simpa only [inv_inv] using mul_inv M.inv

lemma over (M : Frame) (K : Type*) [CommRing K] : det (liftVec K M.u) (liftVec K M.v) = 1 := by
  rw [det_cast, M.oriented, Int.cast_one]

lemma cop (M : Frame) : IsCoprime M.u.1 M.u.2 := by
  refine ⟨M.v.2,-M.v.1, ?_⟩
  have h := M.oriented
  unfold det at h
  linear_combination h

lemma complete {x : ℤ × ℤ} (h : IsCoprime x.1 x.2) : ∃ M : Frame, M.u = x := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨⟨x,(-b,a),?_⟩,rfl⟩
  simp only [det]
  linear_combination h

end Frame

lemma complete_field {K : Type*} [Field K] {x : K × K} (h : x ≠ 0) :
    ∃ y : K × K, det x y = 1 := by
  by_cases hx : x.1 = 0
  · have hy : x.2 ≠ 0 := fun hy => h (Prod.ext hx hy)
    exact ⟨(-x.2⁻¹,0), by simp [det, hy]⟩
  exact ⟨(0,x.1⁻¹), by simp [det, hx]⟩

lemma Identities.change_ne {K : Type*} [Field K] [Infinite K] {s : Signature}
    {A : Slot → K} {F : Slot → K[X]} (h : Identities s A F) (hf : ∀ i, F i ≠ 0)
    {u v : K × K} (hu : det u v = 1) (i : Slot) : change s F u v i ≠ 0 := by
  intro hi
  have hh := congrFun (change_act s F u v (v.2,-u.2) (-v.1,u.1)) i
  rw [first_inv hu, second_inv hu, h.change_base] at hh
  apply hf i
  rw [← hh, change, hi]
  simp [slice]

end SphericalPoints
