module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.Trace
import Mathlib.Tactic.Abel

/-!
# Small-extension errors for a moving Lie ideal

The de Rham algebra, connection and underlying graded coordinates
are fixed. A moving subspace plays the role of the positive
holomorphic filtration. It is stable under the differential and
under bracketing with degree-one elements, and its restriction
to the small ideal is exactly the original Lie ideal. The original
curvature need not lie in the moving subspace.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity

open TensorProduct

variable {K R B : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  {m J : Ideal B} {P : Pair K R}

namespace coefficients

/-- Scalar slices test membership in a subspace even when the
coefficient ideal has infinite dimension. -/
theorem of_extract {V : Type*} [AddCommGroup V] [Module K V]
    {z : B ⊗[K] V} {U : Submodule K V}
    (hz : z ∈ coefficients J (⊤ : Submodule K V))
    (h : ∀ l : B →ₗ[K] K, extract B l z ∈ U) : z ∈ coefficients J U := by
  obtain ⟨p,hp⟩ := retraction U
  let f := U.subtype.comp p
  have e : f.lTensor B z = z := by
    apply tensor_ext
    intro l
    rw [extract_lTensor]
    exact congrArg U.subtype (hp ⟨_,h l⟩)
  rw [← e]
  exact map_mem f (fun _ _ => (p _).property) hz

theorem primitive {z : B ⊗[K] R}
    (hz : z ∈ coefficients J (P.I ⊔ (P.degree 1).map P.D)) :
    ∃ y ∈ coefficients J (P.degree 1), z - P.D.lTensor B y ∈ coefficients J P.I := by
  apply coefficients.induction hz
  · intro a ha x hx
    obtain ⟨v,hv,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨a ⊗ₜ[K] w, tmul ha hw, ?_⟩
    rw [LinearMap.lTensor_tmul, ← tmul_sub, add_sub_cancel_right]
    exact tmul ha hv
  · rintro x z ⟨y,hy,ey⟩ ⟨w,hw,ew⟩
    exact ⟨y+w, Submodule.add_mem _ hy hw, by
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ ey ew⟩

end coefficients

namespace Pair

/-- A first filtration step over the larger base, with a specified
identification over its small ideal. No stationarity of F is assumed. -/
structure MovingIdeal (P : Pair K R) (J : Ideal B) where
  sub : Submodule K (B ⊗[K] R)
  stable : ∀ y ∈ sub, P.D.lTensor B y ∈ sub
  bracket : ∀ x ∈ coefficients (⊤ : Ideal B) (P.degree 1), ∀ y ∈ sub,
    P.signB B y * x - x * y ∈ sub
  special : sub ⊓ coefficients J (⊤ : Submodule K R) = coefficients J P.I

namespace MovingIdeal

variable (M : P.MovingIdeal J)

/-- On a fixed differentiable model the new curvature is the old
curvature plus the Maurer–Cartan defect. -/
def curvature (P : Pair K R) (x : B ⊗[K] R) : B ⊗[K] R :=
  P.curvatureB B + P.defect x

/-- A cochain solving the deformed problem modulo J, with an
explicit homogeneous representative of its error in J. -/
structure Error (m : Ideal B) (x z : B ⊗[K] R) : Prop where
  small : Small m J
  point : x ∈ coefficients m (P.degree 1)
  degree : z ∈ coefficients J (P.degree 2)
  residual : curvature P x - z ∈ M.sub

variable {M} {x z : B ⊗[K] R}

theorem mem_special {a : B ⊗[K] R} (ha : a ∈ coefficients J (⊤ : Submodule K R)) :
    a ∈ M.sub ↔ a ∈ coefficients J P.I := by
  rw [← M.special, Submodule.mem_inf]
  exact (and_iff_left ha).symm

namespace Error

theorem closed (h : M.Error m x z) : P.D.lTensor B z ∈ coefficients J P.I := by
  have hz := coefficients.mono le_rfl (le_top : P.degree 2 ≤ ⊤) h.degree
  apply (mem_special (M := M) (coefficients.map_mem P.D (fun _ _ => Submodule.mem_top) hz)).mp
  have hi : P.D.lTensor B (curvature P x) ∈ M.sub := by
    have e := M.bracket x (coefficients.mono le_top le_rfl h.point) _ h.residual
    rw [map_sub, sub_mul, mul_sub, coefficients.kill (show J * m = ⊥ by
      rw [mul_comm,h.small.annihilated]) (P.signB_mem hz) h.point,
      coefficients.kill h.small.annihilated h.point hz, sub_zero, sub_zero] at e
    rw [curvature, map_add, show P.D.lTensor B (P.curvatureB B) = 0 from
      (P.curvedB B).bianchi, zero_add, P.bianchi h.point]
    exact e
  have H := M.sub.sub_mem hi (M.stable _ h.residual)
  rwa [map_sub, sub_sub_cancel] at H

/-- The obstruction takes values in the cohomology of the central fibre. -/
def cycle (h : M.Error m x z) (l : B →ₗ[K] K) : P.lieQuotient.cycles 2 :=
  ⟨extract B l z, coefficients.extract_mem l h.degree, by
    change P.D (extract B l z) ∈ P.I
    rw [← extract_lTensor]
    exact coefficients.extract_mem l h.closed⟩

def obstruction (h : M.Error m x z) (l : B →ₗ[K] K) : P.lieQuotient.H 2 :=
  P.lieQuotient.toH 2 (h.cycle l)

theorem curvature_sub (h : M.Error m x z) {y : B ⊗[K] R}
    (hy : y ∈ coefficients J (P.degree 1)) :
    curvature P (x-y) = curvature P x - P.D.lTensor B y := by
  have h₁ := coefficients.kill h.small.annihilated h.point hy
  have h₂ := coefficients.kill (show J*m = ⊥ by rw [mul_comm,h.small.annihilated]) hy h.point
  have h₃ := coefficients.kill h.small.annihilated (coefficients.mono h.small.le le_rfl hy) hy
  rw [curvature, curvature, defect, defect, map_sub, sub_mul, mul_sub, mul_sub, h₁, h₂, h₃]
  abel

/-- Complete obstruction to lifting the given representative. -/
theorem lift_iff (h : M.Error m x z) :
    (∃ y ∈ coefficients J (P.degree 1), curvature P (x-y) ∈ M.sub) ↔
      ∀ l, h.obstruction l = 0 := by
  constructor
  · rintro ⟨y,hy,he⟩ l
    rw [h.curvature_sub hy] at he
    have hm := M.sub.sub_mem he h.residual
    rw [sub_sub_sub_cancel_left] at hm
    have hz : z - P.D.lTensor B y ∈ coefficients J (⊤ : Submodule K R) :=
      Submodule.sub_mem _ (coefficients.mono le_rfl le_top h.degree)
        (coefficients.map_mem P.D (fun _ _ => Submodule.mem_top) hy)
    refine (P.lieQuotient.toH_eq_zero _ (h.cycle l)).mpr
      ⟨extract B l y, coefficients.extract_mem l hy, ?_⟩
    have e := coefficients.extract_mem l ((mem_special (M := M) hz).mp hm)
    rw [map_sub,extract_lTensor] at e
    exact e
  · intro he
    have hz : z ∈ coefficients J (P.I ⊔ (P.degree 1).map P.D) := by
      apply coefficients.of_extract (coefficients.mono le_rfl le_top h.degree)
      intro l
      obtain ⟨w,hw,hw'⟩ := (P.lieQuotient.toH_eq_zero _ (h.cycle l)).mp (he l)
      exact Submodule.mem_sup.mpr ⟨_,hw',_,⟨w,hw,rfl⟩,sub_add_cancel _ _⟩
    obtain ⟨y,hy,ey⟩ := coefficients.primitive hz
    rw [← M.special] at ey
    refine ⟨y,hy,?_⟩
    rw [h.curvature_sub hy]
    simpa only [sub_add_sub_cancel] using M.sub.add_mem h.residual ey.1

end Error
end MovingIdeal
end Pair
end TruthMines.Core.Geometry.Hodge.Semiregularity
