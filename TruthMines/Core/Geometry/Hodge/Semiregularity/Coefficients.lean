module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.BaseChange
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Coefficients of deformations and of small extensions

For a coefficient ideal J and a vector subspace V we use the actual
image of J ⊗ V in B ⊗ R. In particular the kernel of a small extension
may have any dimension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity

open TensorProduct

section Linear
variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [AddCommGroup R] [Module K R]

/-- The span of tensors with coefficient in J and cochain in V. -/
def coefficients (J : Ideal B) (V : Submodule K R) : Submodule K (B ⊗[K] R) :=
  Submodule.map₂ (TensorProduct.mk K B R) (J.restrictScalars K) V

namespace coefficients

variable {J L : Ideal B} {U V W : Submodule K R}

theorem tmul {b : B} {x : R} (hb : b ∈ J) (hx : x ∈ V) :
    b ⊗ₜ[K] x ∈ coefficients J V :=
  Submodule.apply_mem_map₂ _ hb hx

theorem mono (hj : J ≤ L) (hu : U ≤ V) : coefficients J U ≤ coefficients L V :=
  Submodule.map₂_le_map₂ (show J.restrictScalars K ≤ L.restrictScalars K from hj) hu

theorem induction {p : B ⊗[K] R → Prop} {x : B ⊗[K] R} (hx : x ∈ coefficients J V)
    (pure : ∀ b ∈ J, ∀ r ∈ V, p (b ⊗ₜ[K] r))
    (add : ∀ z w, p z → p w → p (z+w)) : p x := by
  rw [coefficients, Submodule.map₂_eq_span_image2] at hx
  have h : ∀ a : K, p (a • x) := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b,hb,r,hr,rfl⟩ := hz
      intro a
      change p (a • (b ⊗ₜ[K] r))
      rw [← tmul_smul]
      exact pure b hb _ (V.smul_mem a hr)
    | zero =>
      intro a
      rw [smul_zero]
      simpa using pure 0 J.zero_mem 0 V.zero_mem
    | add z w _ _ hz hw =>
      intro a
      rw [smul_add]
      exact add _ _ (hz a) (hw a)
    | smul a z _ hz =>
      intro b
      rw [smul_smul]
      exact hz _
  simpa using h 1

theorem extract_mem (l : B →ₗ[K] K) {x : B ⊗[K] R} (hx : x ∈ coefficients J V) :
    extract B l x ∈ V := by
  apply coefficients.induction hx
  case pure =>
    intro b _ r hr
    rw [extract_tmul]; exact V.smul_mem _ hr
  case add =>
    intro x y hx hy
    rw [map_add]; exact V.add_mem hx hy

theorem map_mem (f : R →ₗ[K] R) (hf : ∀ z ∈ U, f z ∈ V)
    {x : B ⊗[K] R} (hx : x ∈ coefficients J U) : f.lTensor B x ∈ coefficients J V := by
  apply coefficients.induction hx
  case pure =>
    intro b hb r hr
    rw [LinearMap.lTensor_tmul]; exact tmul hb (hf r hr)
  case add =>
    intro x y hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy

/-- The full tensor space has unrestricted coefficients. -/
theorem all (z : B ⊗[K] R) :
    z ∈ coefficients (⊤ : Ideal B) (⊤ : Submodule K R) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact tmul Submodule.mem_top Submodule.mem_top
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

end coefficients
end Linear

namespace coefficients

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
variable {J L : Ideal B} {U V W : Submodule K R}

theorem mul {x y : B ⊗[K] R} (hx : x ∈ coefficients J U) (hy : y ∈ coefficients L V)
    (h : ∀ a ∈ U, ∀ b ∈ V, a*b ∈ W) :
    x*y ∈ coefficients (J*L) W := by
  apply coefficients.induction hx
  case add =>
    intro x z hx hz
    rw [add_mul]
    exact Submodule.add_mem _ hx hz
  case pure =>
    intro a ha b hb
    apply coefficients.induction hy
    case add =>
      intro y z hy hz
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
    case pure =>
      intro c hc e he
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul (Ideal.mul_mem_mul ha hc) (h b hb e he)

theorem kill {x y : B ⊗[K] R} (h : J*L = ⊥) (hx : x ∈ coefficients J U)
    (hy : y ∈ coefficients L V) : x*y = 0 := by
  apply coefficients.induction hx
  case add =>
    intro x z hx hz
    rw [add_mul, hx, hz, add_zero]
  case pure =>
    intro a ha b hb
    apply coefficients.induction hy
    case add =>
      intro y z hy hz
      rw [mul_add, hy, hz, add_zero]
    case pure =>
      intro c hc e he
      have hz := Ideal.mul_mem_mul ha hc
      rw [h, Ideal.mem_bot] at hz
      rw [Algebra.TensorProduct.tmul_mul_tmul, hz, zero_tmul]

theorem trace_zero (τ : R →ₗ[K] K) (hτ : ∀ z ∈ V, τ z = 0)
    {x : B ⊗[K] R} (hx : x ∈ coefficients J V) : extendedTrace B τ x = 0 := by
  apply coefficients.induction hx
  case pure =>
    intro b _ r hr
    rw [extendedTrace_tmul, hτ _ hr, zero_smul]
  case add =>
    intro x y hx hy
    rw [map_add, hx, hy, add_zero]

theorem mul_right {x : B ⊗[K] R} (h : x ∈ coefficients J (⊤ : Submodule K R))
    (y : B ⊗[K] R) : x*y ∈ coefficients J (⊤ : Submodule K R) := by
  have e := mul (W := ⊤) h (all y) (fun _ _ _ _ => Submodule.mem_top)
  rwa [Ideal.mul_top] at e

theorem mul_left (x : B ⊗[K] R) {y : B ⊗[K] R} (h : y ∈ coefficients J (⊤ : Submodule K R)) :
    x*y ∈ coefficients J (⊤ : Submodule K R) := by
  have e := mul (W := ⊤) (all x) h (fun _ _ _ _ => Submodule.mem_top)
  rwa [Ideal.top_mul] at e

theorem pow_difference {x y : B ⊗[K] R} (h : x-y ∈ coefficients J (⊤ : Submodule K R))
    (n : ℕ) : x^n-y^n ∈ coefficients J (⊤ : Submodule K R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Submodule.add_mem _ (mul_left (x^n) h) (mul_right ih y)
    rw [mul_sub, sub_mul, sub_add_sub_cancel, ← pow_succ, ← pow_succ] at e
    exact e

theorem pow {x : B ⊗[K] R} (h : x ∈ coefficients (⊤ : Ideal B) V) (n : ℕ) :
    x^n ∈ coefficients (⊤ : Ideal B) (V^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact tmul (b := 1) (x := 1) Submodule.mem_top (Submodule.one_le.mp le_rfl)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have e := mul (W := V^n * V) ih h (fun _ ha _ hb => Submodule.mul_mem_mul ha hb)
    rwa [Ideal.mul_top] at e

end coefficients

end TruthMines.Core.Geometry.Hodge.Semiregularity
