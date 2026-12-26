module

public import TruthMines.Results.MultisectionRigidity.Statement
public import TruthMines.Results.MultisectionRigidity.Contacts
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Ring

namespace TruthMines.Results.MultisectionRigidity

open PowerSeries

variable {k K L ι : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {f g : K →ₐ[k] L} {φ ψ : K⟦X⟧ →ₐ[k] L⟦X⟧} {r : ℕ}

@[expose] public def Agree (r : ℕ) (φ ψ : K⟦X⟧ →ₐ[k] L⟦X⟧) : Prop :=
  ∀ b, X ^ r ∣ φ b - ψ b

@[expose] public noncomputable def leading (r : ℕ) (φ ψ : K⟦X⟧ →ₐ[k] L⟦X⟧)
    (b : K⟦X⟧) : L :=
  coeff r (φ b - ψ b)

public lemma coeffLeading {z : L⟦X⟧} (r : ℕ) :
    coeff r (X ^ r * z) = constantCoeff z := by
  simpa only [zero_add, coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul z r 0

public lemma raiseOrder {z : L⟦X⟧} (h : X ^ r ∣ z) (hz : coeff r z = 0) :
    X ^ (r+1) ∣ z := by
  obtain ⟨t, rfl⟩ := h
  rw [coeffLeading] at hz
  rw [pow_succ]
  exact mul_dvd_mul_left _ (X_dvd_iff.mpr hz)

public lemma leading_sub (b c : K⟦X⟧) :
    leading r φ ψ (b - c) = leading r φ ψ b - leading r φ ψ c := by
  simp only [leading, map_sub]
  ring

private noncomputable def difference (r : ℕ) (φ ψ : K⟦X⟧ →ₐ[k] L⟦X⟧) : K →ₗ[k] L where
  toFun a := leading r φ ψ (C a)
  map_add' a b := by
    simp only [leading, map_add, map_sub]
    ring
  map_smul' c a := by
    have e : C (c • a) = c • (C a : K⟦X⟧) := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, algebraMap_apply]
    rw [e]
    simp only [leading, map_smul, ← smul_sub, coeff_smul, RingHom.id_apply]

private lemma difference_mul (hφ : Lifts f φ) (hψ : Lifts f ψ) (h : Agree r φ ψ)
    (a b : K) : difference r φ ψ (a * b) =
      f a * difference r φ ψ b + f b * difference r φ ψ a := by
  obtain ⟨u, hu⟩ := h (C a)
  obtain ⟨v, hv⟩ := h (C b)
  have e : φ (C (a * b)) - ψ (C (a * b)) = X ^ r * (φ (C a) * v + ψ (C b) * u) := by
    rw [map_mul, map_mul, map_mul, mul_add, mul_left_comm _ (φ _), ← hv,
      mul_left_comm (X ^ r) (ψ _), ← hu]
    ring
  change coeff r (φ (C (a*b)) - ψ (C (a*b))) =
    f a * coeff r (φ (C b) - ψ (C b)) + f b * coeff r (φ (C a) - ψ (C a))
  rw [e, hu, hv, coeffLeading, coeffLeading, coeffLeading]
  simp only [map_add, map_mul, hφ.2, hψ.2, constantCoeff_C]

private lemma difference_apply (hφ : Lifts f φ) (hψ : Lifts f ψ) (h : Agree r φ ψ)
    (b : K⟦X⟧) : difference r φ ψ (constantCoeff b) = leading r φ ψ b := by
  obtain ⟨t, ht⟩ : X ∣ b - C (constantCoeff b) := X_dvd_iff.mpr (by simp)
  obtain ⟨u, hu⟩ := h t
  have ez : leading r φ ψ (b - C (constantCoeff b)) = 0 := by
    rw [ht, leading, map_mul, map_mul, hφ.1, hψ.1, ← mul_sub, hu, mul_left_comm, coeffLeading]
    simp
  rw [leading_sub, sub_eq_zero] at ez
  exact ez.symm

variable {A : ι → Subalgebra k L⟦X⟧} {B : ι → Subalgebra k K⟦X⟧} {d : ι → L}

public lemma Agree.advance {u : K →ₐ[k] L} (h : Agree r φ ψ)
    (hφ : Lifts u φ) (hψ : Lifts u ψ) (hu : NoTwistedFields A B d u)
    (hc : ∀ v, SimpleContact (special (A v)) (special (B v)) f g (d v))
    (hi : ∀ v, ∀ b ∈ B v,
      Separates (special (A v)) (d v) (g (constantCoeff b) - f (constantCoeff b)) →
      IsIntegral (special (A v))
        ((g (constantCoeff b) - f (constantCoeff b)) * leading r φ ψ b)) :
    Agree (r+1) φ ψ := by
  have hz : difference r φ ψ = 0 := by
    apply hu _ (difference_mul hφ hψ h)
    intro v a ha
    obtain ⟨b, hb, rfl⟩ := special_iff.mp ha
    rw [difference_apply hφ hψ h]
    refine (hc v).test (P := fun c => IsIntegral (special (A v)) (d v * leading r φ ψ c))
      ?_ (fun c hc he => he.integral (hi v c hc he)) b hb
    intro a c ha hc
    rw [leading_sub, mul_sub]
    exact ha.sub hc
  intro b
  apply raiseOrder (h b)
  change leading r φ ψ b = 0
  rw [← difference_apply hφ hψ h, hz]
  rfl

public lemma Agree.start (hφ : Lifts f φ) (hψ : Lifts f ψ) : Agree 1 φ ψ := by
  intro b
  rw [pow_one, X_dvd_iff, map_sub, hφ.2, hψ.2, sub_self]

public lemma Agree.limit (h : ∀ r, Agree (r+1) φ ψ) : φ = ψ := by
  apply AlgHom.ext
  intro b
  apply PowerSeries.ext
  intro r
  have e := X_pow_dvd_iff.mp (h r b) r (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at e

variable {m : ℕ} {x : Fin m → K⟦X⟧ →ₐ[k] L⟦X⟧}

/-- All values at a given function have one common regular approximation at
the current order. -/
@[expose] public def Approx (r : ℕ) (R : Subalgebra k L⟦X⟧)
    (x : Fin m → K⟦X⟧ →ₐ[k] L⟦X⟧) (b : K⟦X⟧) : Prop :=
  ∃ c ∈ R, ∀ i, X ^ r ∣ x i b - c

public lemma Approx.start {R : Subalgebra k L⟦X⟧} {b : K⟦X⟧}
    (hx : ∀ i, Lifts f (x i)) (h : f (constantCoeff b) ∈ special R) :
    Approx 1 R x b := by
  obtain ⟨a, ha, e⟩ := special_iff.mp h
  refine ⟨a, ha, fun i => ?_⟩
  rw [pow_one, X_dvd_iff, map_sub, (hx i).2, e, sub_self]

public lemma Approx.sub {R : Subalgebra k L⟦X⟧} {b c : K⟦X⟧}
    (hb : Approx r R x b) (hc : Approx r R x c) : Approx r R x (b - c) := by
  obtain ⟨b', hb', eb⟩ := hb
  obtain ⟨c', hc', ec⟩ := hc
  refine ⟨b' - c', R.sub_mem hb' hc', fun i => ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact dvd_sub (eb i) (ec i)

public lemma Approx.data {R : Subalgebra k L⟦X⟧} {b : K⟦X⟧}
    (h : Approx r R x b) (hr : 0 < r) (hm : 0 < m) (hx : ∀ i, Lifts f (x i)) :
    ∃ a ∈ R, constantCoeff a = f (constantCoeff b) ∧
      ∃ p : Fin m → L⟦X⟧, ∀ i, x i b - a = X ^ r * p i := by
  obtain ⟨a, ha, ha'⟩ := h
  choose p hp using ha'
  refine ⟨a, ha, ?_, p, hp⟩
  have e := congrArg constantCoeff (hp ⟨0, hm⟩)
  simp only [map_sub, (hx _).2, map_mul, map_pow, constantCoeff_X, zero_pow hr.ne',
    zero_mul, sub_eq_zero] at e
  exact e.symm

public lemma leading_eq {b : K⟦X⟧} {a p q : L⟦X⟧}
    (hp : φ b - a = X ^ r * p) (hq : ψ b - a = X ^ r * q) :
    leading r φ ψ b = constantCoeff p - constantCoeff q := by
  rw [leading, ← sub_sub_sub_cancel_right (φ b) (ψ b) a, hp, hq, map_sub,
    coeffLeading, coeffLeading]

public lemma constantDisplacement (hm : 0 < m) (hx : ∀ i j, Agree (r+1) (x i) (x j))
    {b : K⟦X⟧} {a : L⟦X⟧} {p : Fin m → L⟦X⟧} (hp : ∀ i, x i b - a = X ^ r * p i) :
    ∃ P : L, ∀ i, constantCoeff (p i) = P := by
  let j : Fin m := ⟨0, hm⟩
  refine ⟨constantCoeff (p j), fun i => ?_⟩
  have e : leading r (x i) (x j) b = 0 :=
    X_pow_dvd_iff.mp (hx i j b) r (Nat.lt_succ_self _)
  rwa [leading_eq (hp i) (hp j), sub_eq_zero] at e

public lemma Approx.advance {R : Subalgebra k L⟦X⟧} (hR : CompleteChart R)
    {b : K⟦X⟧} {a : L⟦X⟧} (ha : a ∈ R) {p : Fin m → L⟦X⟧}
    (hp : ∀ i, x i b - a = X ^ r * p i) {P : L} (hP : ∀ i, constantCoeff (p i) = P)
    (h : P ∈ special R) : Approx (r+1) R x b := by
  obtain ⟨z, hz, he⟩ := special_iff.mp h
  refine ⟨a + X ^ r * z, R.add_mem ha (R.mul_mem (R.pow_mem hR.1 _) hz), fun i => ?_⟩
  rw [← sub_sub, hp, ← mul_sub, pow_succ]
  apply mul_dvd_mul_left
  rw [X_dvd_iff, map_sub, hP, he, sub_self]

end TruthMines.Results.MultisectionRigidity
