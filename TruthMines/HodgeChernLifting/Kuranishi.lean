module

public import TruthMines.HodgeChernLifting.Adic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Constructing a Kuranishi slice

We use a contraction of the unperturbed complex in degree two. We
solve the fixed-point equation, then use Bianchi to express the
whole curvature as a sum of corrected representatives. Both steps
use completeness of the cochain algebra as a module. No finite
generation of that module is needed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

/-- Degree-two homotopy decomposition for the unperturbed differential.
In a split cochain complex, H retracts boundaries to primitives and G
inverts D on a complement to the cycles. The Q are representatives and
π are the coordinates of the projection onto cohomology. -/
structure Contraction (A R ι : Type*) [CommRing A] [Ring R] [Algebra A R] [Fintype ι] where
  one : Submodule A R
  two : Submodule A R
  D : R →ₗ[A] R
  H : R →ₗ[A] R
  G : R →ₗ[A] R
  Q : ι → R
  π : ι → R →ₗ[A] A
  one_mul : ∀ x ∈ one, ∀ y ∈ one, x*y ∈ two
  differential : ∀ x ∈ one, D x ∈ two
  square : ∀ x ∈ one, D (D x) = 0
  homotopy : ∀ z, H z ∈ one
  decompose : ∀ z ∈ two, z = D (H z) + G (D z) + ∑ i, π i z • Q i

variable {A R ι : Type*} [CommRing A] [IsLocalRing A] [Ring R] [Algebra A R] [Fintype ι]

namespace Contraction

variable (C : Contraction A R ι) {t : A} {d : R →ₗ[A] R} {f v : R}

private theorem small_change (ht : t ∈ maximalIdeal A)
    (hδ : ∀ x, (d-C.D) x ∈ thick R (Ideal.span {t})) (x : R) :
    (d-C.D) x ∈ thick R (maximalIdeal A) :=
  thick_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)) (hδ x)

/-- Part of the curvature left after subtracting the central differential. -/
def remainder (d : R →ₗ[A] R) (f x : R) : R := f + (d-C.D) x + x*x

theorem quadratic_bound {x : R}
    (hf : f ∈ thick R (Ideal.span {t}))
    (hδ : ∀ y, (d-C.D) y ∈ thick R (Ideal.span {t}))
    (hx : x ∈ thick R (maximalIdeal A)) :
    C.remainder d f x ∈ thick R (Ideal.span {t} ⊔ maximalIdeal A ^ 2) := by
  unfold remainder
  apply Submodule.add_mem
  · exact thick_mono le_sup_left ((thick R _).add_mem hf (hδ x))
  · rw [pow_two]
    exact thick_mono le_sup_right (thick_mul hx hx)

omit [IsLocalRing A] in
private theorem square_difference {x y : R} {J I : Ideal A}
    (hx : x ∈ thick R I) (hy : y ∈ thick R I) (he : x-y ∈ thick R J) :
    x*x-y*y ∈ thick R (J*I) := by
  rw [show x*x - y*y = (x-y)*x + y*(x-y) by noncomm_ring]
  apply Submodule.add_mem _ (thick_mul he hx)
  rw [mul_comm J I]
  exact thick_mul hy he

variable [IsAdicComplete (maximalIdeal A) R]

/-- The gauge-fixed equation is solved over the full local base.
Its linear term on t = 0 is v. -/
theorem solve (ht : t ∈ maximalIdeal A) (hf : f ∈ thick R (Ideal.span {t}))
    (hδ : ∀ y, (d-C.D) y ∈ thick R (Ideal.span {t}))
    (hv : v ∈ C.one) (hm : v ∈ thick R (maximalIdeal A)) :
    ∃ x ∈ C.one, x ∈ thick R (maximalIdeal A) ∧
      x = v - C.H (C.remainder d f x) ∧
      x - v ∈ thick R (Ideal.span {t} ⊔ maximalIdeal A ^ 2) := by
  let m := maximalIdeal A
  let F := fun y => v - C.H (C.remainder d f y)
  have hbound : Ideal.span {t} ⊔ m^2 ≤ m :=
    sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)) (Ideal.pow_le_self (by decide))
  have hs (y : R) (hy : y ∈ thick R m) : F y ∈ thick R m :=
    (thick R m).sub_mem hm (thick_mono hbound (thick_map C.H (C.quadratic_bound hf hδ hy)))
  obtain ⟨x, hx, hxe⟩ := adic_fixed_point (I := m) le_rfl F hs (by
    intro n x hx y hy hxy
    unfold F
    rw [sub_sub_sub_cancel_left, ← map_sub]
    apply thick_map
    rw [remainder, remainder, add_sub_add_comm, add_sub_add_left_eq_sub, ← map_sub,
      pow_succ]
    have h := (thick R (m^n)).neg_mem hxy
    rw [neg_sub] at h
    exact Submodule.add_mem _ (thick_gain _ (C.small_change ht hδ) h)
      (square_difference hy hx h))
  have he : x = v - C.H (C.remainder d f x) := hxe.symm
  refine ⟨x, he.symm ▸ C.one.sub_mem hv (C.homotopy _), hx, he, ?_⟩
  have ee : x - v = -C.H (C.remainder d f x) := by
    calc
      _ = (v - C.H (C.remainder d f x)) - v := congrArg (fun z => z-v) he
      _ = _ := by abel
  rw [ee]
  exact Submodule.neg_mem _ (thick_map C.H (C.quadratic_bound hf hδ hx))

omit [IsAdicComplete (maximalIdeal A) R] in
/-- Compute the quadratic initial equations of the gauge-fixed
curvature, including the indeterminacy from the base parameter. -/
theorem initial_equations {x : R}
    (hf : f ∈ thick R (Ideal.span {t}))
    (hδ : ∀ y, (d-C.D) y ∈ thick R (Ideal.span {t}))
    (hx : x ∈ thick R (maximalIdeal A)) (hv : v ∈ thick R (maximalIdeal A))
    (hxv : x - v ∈ thick R (Ideal.span {t} ⊔ maximalIdeal A ^ 2)) (i : ι) :
    C.π i (C.remainder d f x) - C.π i (v*v) ∈ Ideal.span {t} ⊔ maximalIdeal A ^ 3 := by
  rw [← map_sub]
  apply thick_coeff
  rw [remainder, add_sub_assoc]
  apply Submodule.add_mem
  · exact thick_mono le_sup_left ((thick R _).add_mem hf (hδ x))
  · refine thick_mono ?_ (square_difference hx hv hxv)
    rw [Ideal.sup_mul, show 3 = 2+1 from rfl, pow_succ]
    exact sup_le_sup Ideal.mul_le_left le_rfl

/-- The Bianchi error term acting on an arbitrary cochain. -/
private def feedback (d : R →ₗ[A] R) (x : R) : R →ₗ[A] R :=
  C.G.comp (LinearMap.mulRight A x - LinearMap.mulLeft A x - (d-C.D))

omit [IsAdicComplete (maximalIdeal A) R] in
private theorem feedback_small {x : R} (ht : t ∈ maximalIdeal A)
    (hδ : ∀ y, (d-C.D) y ∈ thick R (Ideal.span {t}))
    (hx : x ∈ thick R (maximalIdeal A)) (z : R) :
    C.feedback d x z ∈ thick R (maximalIdeal A) := by
  refine thick_map C.G (x := z*x - x*z - (d-C.D) z) ?_
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (thick_map (LinearMap.mulLeft A z) hx)
      (thick_map (LinearMap.mulRight A z) hx))
    (C.small_change ht hδ z)

omit [IsLocalRing A] [IsAdicComplete (maximalIdeal A) R] in
private theorem error_identity {x : R} (hx : x ∈ C.one) (hv : C.D v = 0)
    (he : x = v - C.H (C.remainder d f x)) (hw : C.remainder d f x ∈ C.two)
    (hb : d (f + d x + x*x) = (f + d x + x*x)*x - x*(f + d x + x*x)) :
    (LinearMap.id - C.feedback d x : R →ₗ[A] R) (f + d x + x*x) =
      ∑ i, C.π i (C.remainder d f x) • C.Q i := by
  let z := f + d x + x*x
  let w := C.remainder d f x
  have ez : z = w + C.D x := by
    simp only [z, w, remainder, LinearMap.sub_apply]
    abel
  have hd : C.D x = -C.D (C.H w) := by
    have h := congrArg C.D he
    rw [map_sub, hv, zero_sub] at h
    exact h
  have hdz : C.D z = C.D w := by rw [ez, map_add, C.square _ hx, add_zero]
  have hG : C.feedback d x z = C.G (C.D w) := by
    change C.G (z*x - x*z - (d z - C.D z)) = _
    change d z = z*x - x*z at hb
    rw [← hb, sub_sub_cancel, hdz]
  change z - C.feedback d x z = ∑ i, C.π i w • C.Q i
  rw [hG, ez, hd]
  have hsplit : w = C.D (C.H w) + C.G (C.D w) + ∑ i, C.π i w • C.Q i :=
    C.decompose _ hw
  suffices w + -C.D (C.H w) - C.G (C.D w) =
      (C.D (C.H w) + C.G (C.D w) + ∑ i, C.π i w • C.Q i) +
        -C.D (C.H w) - C.G (C.D w) by
    rw [this]
    abel
  exact congrArg (fun u => u + -C.D (C.H w) - C.G (C.D w)) hsplit

/-- The entire error on the fixed-point slice factors through the
obstruction coordinates. The new representatives agree with Q after
specialization. -/
theorem factor {x : R} (ht : t ∈ maximalIdeal A)
    (hδ : ∀ y, (d-C.D) y ∈ thick R (Ideal.span {t}))
    (hx : x ∈ C.one) (hxm : x ∈ thick R (maximalIdeal A)) (hv : C.D v = 0)
    (he : x = v - C.H (C.remainder d f x)) (hw : C.remainder d f x ∈ C.two)
    (hb : d (f + d x + x*x) = (f + d x + x*x)*x - x*(f + d x + x*x)) :
    ∃ q : ι → R, (∀ i, q i - C.Q i ∈ thick R (maximalIdeal A)) ∧
      f + d x + x*x = ∑ i, C.π i (C.remainder d f x) • q i := by
  have hsmall := C.feedback_small ht hδ hxm
  choose q hq hdiff using fun i => adic_linear_solve _ hsmall (C.Q i)
  refine ⟨q, hdiff, adic_linear_injective _ hsmall ?_⟩
  rw [C.error_identity hx hv he hw hb, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, LinearMap.sub_apply, LinearMap.id_apply, hq]

end Contraction

end TruthMines.HodgeChernLifting
