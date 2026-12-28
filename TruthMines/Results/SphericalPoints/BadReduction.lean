module

public import TruthMines.Results.SphericalPoints.CongruentData
public import TruthMines.Results.SphericalPoints.Orientations

/-!
# Bad primes of a lifted solution

At a prime dividing the two outputs the vector is still primitive.
In at least one of the affine charts we get a common zero over the
residue field. The prime must therefore divide a fixed integer.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation} {f : Chart s e}
variable {u : ℤ × ℤ} {x : Slot → ℤ}

lemma Lift.model (h : Lift f u x) (i : Slot) :
    hom (s.n i) (f.G i) u = (denom s : ℤ)*x i := by
  apply Int.cast_injective (α := ℚ)
  rw [hom_model (f.model i)]
  change (denom s : ℚ) * coords s f.F (liftVec ℚ u) i = _
  rw [h.coordinates]
  push_cast
  rfl

variable {K : Type*} [Field K]

lemma Lift.affine_zero (h : Lift f u x) (i : Slot) (hx : (x i : K) = 0)
    (hu : (u.1 : K) ≠ 0) :
    eval ((u.2 : K) / u.1) ((f.G i).map (Int.castRingHom K)) = 0 := by
  have he := hom_map (Int.castRingHom K) (s.n i) (f.G i) u
  simp only [h.model i, map_mul, Int.coe_castRingHom, hx, mul_zero] at he
  rw [hom_chart (natDegree_map_le.trans (f.degree i)) hu] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hu)

lemma Lift.common_zero (h : Lift f u x) (ha : (x .a : K) = 0) (hb : (x .b : K) = 0)
    (hu : (u.1 : K) ≠ 0) : (f.res : K) = 0 := by
  obtain ⟨p,q,_,_,hp⟩ := exists_mul_add_mul_eq_C_resultant _ _
    (f.degree .a) (f.degree .b) (Or.inl (s.npos _).ne')
  have he := congrArg (fun g : ℤ[X] =>
    eval ((u.2 : K) / u.1) (g.map (Int.castRingHom K))) hp
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add,
    eval_mul, eval_C, h.affine_zero .a ha hu, h.affine_zero .b hb hu, zero_mul,
    zero_add] at he
  exact he.symm

def Chart.bad (f : Chart s e) := e.A .a * e.A .b * f.res * (f.move quarter).res

lemma Chart.bad_ne (f : Chart s e) : f.bad ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (e.nz _) (e.nz _)) f.res_ne) (f.move quarter).res_ne

theorem Lift.bad_zero (h : Lift f u x)
    (ha : (summand s e x .a : K) = 0) (hb : (summand s e x .b : K) = 0) :
    (f.bad : K) = 0 := by
  by_contra ht
  simp only [Chart.bad, Int.cast_mul, mul_eq_zero, not_or] at ht
  simp only [summand, Int.cast_mul, Int.cast_pow] at ha hb
  have h₁ := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ha).resolve_left ht.1.1.1)
  have h₂ := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hb).resolve_left ht.1.1.2)
  have hu : (u.1 : K) = 0 := Classical.byContradiction fun hn => ht.1.2 (h.common_zero h₁ h₂ hn)
  have hv : (u.2 : K) ≠ 0 := by
    intro hz
    have hc := h.primitive.map (Int.castRingHom K)
    simp [hu,hz] at hc
  apply ht.2
  exact (h.move quarter).common_zero h₁ h₂ (by simpa [quarter, Frame.inv, Frame.apply,
    SphericalPoints.act] using hv)

end SphericalPoints
