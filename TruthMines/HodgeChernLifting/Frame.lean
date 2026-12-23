module

public import TruthMines.HodgeChernLifting.Implicit
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!
# Simultaneous lifting of an object and tangent vectors

The coordinate indexed by none corrects the object. The other
coordinates correct its chosen tangent vectors. Keeping both kinds
of variables lets us use a central calculation at every order,
including when the closed fibre has a nonreduced isolated point.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {A U W ι : Type*} [CommRing A]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]

theorem thick_apply {I : Ideal A} {v : ι → U} (h : v ∈ thick (ι → U) I) (i : ι) :
    v i ∈ thick U I :=
  thick_map (LinearMap.proj i) h

theorem thick_pi [Fintype ι] {I : Ideal A} {v : ι → U} (h : ∀ i, v i ∈ thick U I) :
    v ∈ thick (ι → U) I := by
  classical
  have e : v = ∑ i, LinearMap.single A (fun _ : ι => U) i (v i) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => thick_map (LinearMap.single A (fun _ : ι => U) i) (h i)

theorem precomplete_pi [Fintype ι] (I : Ideal A) [IsPrecomplete I U] :
    IsPrecomplete I (ι → U) where
  prec' f h := by
    have hi (i : ι) := IsPrecomplete.prec' (I := I) (fun n => f n i)
      (fun {_ _} hmn => SModEq.sub_mem.mpr (thick_apply (SModEq.sub_mem.mp (h hmn)) i))
    choose v hv using hi
    exact ⟨v,fun n => SModEq.sub_mem.mpr (thick_pi fun i => SModEq.sub_mem.mp (hv i n))⟩

theorem hausdorff_pi (I : Ideal A) [IsHausdorff I U] : IsHausdorff I (ι → U) where
  haus' x h := by
    funext i
    exact (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n =>
      SModEq.sub_mem.mpr (thick_apply (SModEq.sub_mem.mp (h n)) i)

theorem thick_bilinear (p : U →ₗ[A] U →ₗ[A] W) {I J : Ideal A} {x y : U}
    (hx : x ∈ thick U I) (hy : y ∈ thick U J) : p x y ∈ thick W (I*J) :=
  thick_gain (p.flip y) (fun z => thick_map (p z) hy) hx

/-- Data in degrees one and two. No truncation of the ambient algebra
is used in the compatibility identities. -/
structure Frame (A U W ι : Type*) [CommRing A]
    [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W] where
  prod : U →ₗ[A] U →ₗ[A] W
  d : U →ₗ[A] W
  f : W
  v : ι → U

namespace Frame

variable (C : Frame A U W ι)

/-- Polarization of the degree-one square. -/
def bracket : U →ₗ[A] U →ₗ[A] W := C.prod + C.prod.flip

theorem bracket_apply (x y : U) : C.bracket x y = C.prod x y + C.prod y x := rfl

/-- The simultaneous equations. -/
def error (x : Option ι → U) : Option ι → W
  | none => C.f + C.d (x none) + C.prod (x none) (x none)
  | some i => C.d (C.v i + x (some i)) + C.bracket (x none) (C.v i + x (some i))

/-- Linearization at the reference object and frame. -/
def derivative : (Option ι → U) →ₗ[A] (Option ι → W) :=
  LinearMap.pi (fun i => match i with
    | none => C.d.comp (LinearMap.proj none)
    | some j => C.d.comp (LinearMap.proj (some j)) +
      (C.bracket.flip (C.v j)).comp (LinearMap.proj none))

theorem derivative_none (x : Option ι → U) : C.derivative x none = C.d (x none) := rfl
theorem derivative_some (x : Option ι → U) (i : ι) :
    C.derivative x (some i) = C.d (x (some i)) + C.bracket (x none) (C.v i) := rfl

variable [IsLocalRing A]

/-- Scalar identities for the curvature when both errors vanish to order n. -/
def objectTests : Set (W →ₗ[A] A) :=
  {s | ∀ n : ℕ, ∀ x ∈ thick (Option ι → U) (maximalIdeal A),
    C.error x ∈ thick (Option ι → W) (maximalIdeal A ^ (n+1)) →
    s (C.error x none) ∈ maximalIdeal A ^ (n+2)}

/-- Identities for the tangent equations once the curvature has been
improved by one more order. -/
def frameTests : Set ((ι → W) →ₗ[A] A) :=
  {s | ∀ n : ℕ, ∀ x ∈ thick (Option ι → U) (maximalIdeal A),
    C.error x ∈ thick (Option ι → W) (maximalIdeal A ^ (n+1)) →
    C.error x none ∈ thick W (maximalIdeal A ^ (n+2)) →
    s (fun i => C.error x (some i)) ∈ maximalIdeal A ^ (n+2)}

/-- Changes that preserve the improved order of the object equation. -/
def changes : Submodule A (Option ι → U) :=
  (thick W (maximalIdeal A)).comap (C.d.comp (LinearMap.proj none))

def frameDerivative : C.changes →ₗ[A] (ι → W) :=
  LinearMap.pi fun i =>
    (LinearMap.proj (some i)).comp (C.derivative.comp C.changes.subtype)

theorem frameDerivative_apply (x : C.changes) (i : ι) :
    C.frameDerivative x i = C.d (x.val (some i)) + C.bracket (x.val none) (C.v i) := rfl

variable [Fintype ι]

omit [IsLocalRing A] in
private theorem bilinear_remainder (p : U →ₗ[A] U →ₗ[A] W) {I J : Ideal A} (hle : I ≤ J)
    {x y a b : U} (hx : x ∈ thick U J) (hy : y ∈ thick U J)
    (ha : a ∈ thick U I) (hb : b ∈ thick U I) :
    p (x-a) (y-b) - p x y ∈ thick W (I*J) := by
  rw [map_sub p, LinearMap.sub_apply, map_sub (p x)]
  have e : p x y - p x b - p a (y-b) - p x y = -(p x b) - p a (y-b) := by abel
  rw [e]
  apply Submodule.sub_mem
  · rw [mul_comm I J]
    exact Submodule.neg_mem _ (thick_bilinear p hx hb)
  · exact thick_bilinear p ha ((thick U J).sub_mem hy (thick_mono hle hb))

private theorem linearize (n : ℕ) (x : Option ι → U) (hx : x ∈ thick _ (maximalIdeal A))
    (a : Option ι → U) (ha : a ∈ thick _ (maximalIdeal A ^ (n+1))) :
    C.error (x-a) - (C.error x - C.derivative a) ∈ thick _ (maximalIdeal A ^ (n+2)) := by
  have hle := Ideal.pow_le_self (I := maximalIdeal A) (Nat.succ_ne_zero n)
  rw [pow_succ]
  apply thick_pi
  rintro (_|i)
  · simp only [Pi.sub_apply, error, derivative_none, map_sub C.d]
    convert bilinear_remainder C.prod hle (thick_apply hx none) (thick_apply hx none)
      (thick_apply ha none) (thick_apply ha none) using 1
    abel
  · simp only [Pi.sub_apply, error, derivative_some, map_add C.d, map_sub C.d,
      map_add (C.bracket _), map_sub C.bracket, LinearMap.sub_apply]
    have h := bilinear_remainder C.bracket hle (thick_apply hx none) (thick_apply hx (some i))
      (thick_apply ha none) (thick_apply ha (some i))
    simp only [map_sub C.bracket, LinearMap.sub_apply] at h
    convert h using 1
    abel

private theorem improve (ho : CentralExact C.d C.objectTests)
    (ht : CentralExact C.frameDerivative C.frameTests)
    (n : ℕ) (x : Option ι → U) (hx : x ∈ thick _ (maximalIdeal A))
    (he : C.error x ∈ thick _ (maximalIdeal A ^ (n+1))) :
    ∃ u ∈ thick (Option ι → U) (maximalIdeal A ^ (n+1)),
      C.error x - C.derivative u ∈ thick _ (maximalIdeal A ^ (n+2)) := by
  let m := maximalIdeal A
  have hle : m ^ (n+1) ≤ m := Ideal.pow_le_self (Nat.succ_ne_zero n)
  obtain ⟨u,hu,hu'⟩ := ho.lift _ _ (thick_apply he none) (fun s hs => by
    rw [← pow_succ]
    exact hs n x hx he)
  rw [← pow_succ] at hu'
  let a : Option ι → U := fun i => i.elim u (fun _ => 0)
  have ha : a ∈ thick _ (m ^ (n+1)) := thick_pi (by
    rintro (_|i)
    · exact hu
    · exact Submodule.zero_mem _)
  have hy := (thick _ m).sub_mem hx (thick_mono hle ha)
  have err := C.linearize n x hx a ha
  have h₁ : C.error (x-a) ∈ thick _ (m^(n+1)) := by
    have h := Submodule.add_mem _ (thick_mono (Ideal.pow_le_pow_right (Nat.le_succ _)) err)
      (Submodule.sub_mem _ he (thick_map C.derivative ha))
    rwa [sub_add_cancel] at h
  have h₂ : C.error (x-a) none ∈ thick W (m^(n+2)) := by
    have h : C.error (x-a) none - (C.error x none - C.d u) ∈ thick W (m^(n+2)) :=
      thick_apply err none
    simpa only [sub_add_cancel] using Submodule.add_mem _ h hu'
  have hz : (fun i => C.error (x-a) (some i)) ∈ thick (ι → W) (m^(n+1)) :=
    thick_pi fun i => thick_apply h₁ (some i)
  obtain ⟨b,hb,hb'⟩ := ht.lift _ _ hz (fun s hs => by
    rw [← pow_succ]
    exact hs n (x-a) hy h₁ h₂)
  rw [← pow_succ] at hb'
  have hc : C.error (x-a) - C.derivative b.val ∈ thick _ (m^(n+2)) := by
    apply thick_pi
    rintro (_|i)
    · have h : C.d (b.val none) ∈ thick W (m^(n+1)*m) :=
        thick_gain ((C.d.comp (LinearMap.proj none)).comp C.changes.subtype)
          (fun v => v.property) hb
      rw [← pow_succ] at h
      exact Submodule.sub_mem _ h₂ h
    · exact thick_apply hb' i
  refine ⟨a+b.val, Submodule.add_mem _ ha (thick_map C.changes.subtype hb),?_⟩
  rw [map_add, show C.error x - (C.derivative a + C.derivative b.val) =
    (C.error (x-a) - C.derivative b.val) -
      (C.error (x-a) - (C.error x - C.derivative a)) by abel]
  exact Submodule.sub_mem _ hc err

/-- Both linear calculations take place over the closed point. -/
theorem solve [IsPrecomplete (maximalIdeal A) U] [IsHausdorff (maximalIdeal A) W]
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (ho : CentralExact C.d C.objectTests)
    (ht : CentralExact C.frameDerivative C.frameTests) :
    ∃ x ∈ thick U (maximalIdeal A), C.f + C.d x + C.prod x x = 0 ∧
      ∀ i, ∃ u : U, u - C.v i ∈ thick U (maximalIdeal A) ∧ C.d u + C.bracket x u = 0 := by
  let _ : IsPrecomplete (maximalIdeal A) (Option ι → U) := precomplete_pi _
  let _ : IsHausdorff (maximalIdeal A) (Option ι → W) := hausdorff_pi _
  have h₀ : C.error 0 ∈ thick _ (maximalIdeal A) := by
    apply thick_pi
    rintro (_|i)
    · simpa [error] using hf
    · simpa [error] using hv i
  obtain ⟨x,hx,h⟩ := implicit_of_steps _ C.error h₀ C.linearize
    (C.improve ho ht)
  refine ⟨x none,thick_apply hx none,congrFun h none, fun i =>
    ⟨C.v i + x (some i),?_,congrFun h (some i)⟩⟩
  simpa using thick_apply hx (some i)

end Frame
end TruthMines.HodgeChernLifting
