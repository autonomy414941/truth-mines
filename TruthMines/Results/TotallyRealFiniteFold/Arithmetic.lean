module

public import TruthMines.Results.TotallyRealFiniteFold.FiniteFold
public import TruthMines.Results.TotallyRealFiniteFold.PositiveForm

/-!
# Compiling inequalities and equations with fixed field coefficients

A uniform diagonal form handles total nonnegativity. The chord equations
are polynomial over the fraction field, so clear fixed denominators before
testing them over its ring of integers.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField

variable {α : Type*} {K : Type*} [Field K] [NumberField K]

/-- A function of integral inputs given by a polynomial over the fraction field. -/
@[fun_prop] def Clearable (f : (α → 𝓞 K) → K) : Prop :=
  ∃ d : 𝓞 K, d ≠ 0 ∧ ∃ p : (α → 𝓞 K) → 𝓞 K, PolyFn p ∧ ∀ x, algebraMap (𝓞 K) K (p x) = algebraMap (𝓞 K) K d * f x

namespace Clearable

variable {f g : (α → 𝓞 K) → K}

@[fun_prop] theorem const (z : K) : Clearable (fun _ : α → 𝓞 K => z) := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (𝓞 K) z
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hb
  refine ⟨b, hn, fun _ => a, PolyFn.const _, fun _ => ?_⟩
  rw [mul_comm]
  exact (div_eq_iff (mt RingOfIntegers.coe_eq_zero_iff.mp hn)).mp he

omit [NumberField K] in
@[fun_prop] theorem lift {p : (α → 𝓞 K) → 𝓞 K} (hp : PolyFn p) :
    Clearable (fun x => (p x : K)) :=
  ⟨1, one_ne_zero, p, hp, fun _ => by rw [map_one, one_mul]⟩

omit [NumberField K] in
@[fun_prop] theorem mul (hf : Clearable f) (hg : Clearable g) :
    Clearable fun x => f x * g x := by
  obtain ⟨d, hd, p, hp, he⟩ := hf
  obtain ⟨e, he', q, hq, ht⟩ := hg
  refine ⟨d * e, mul_ne_zero hd he', _, hp.mul hq, fun x => ?_⟩
  rw [map_mul, map_mul, he, ht]
  ring

omit [NumberField K] in
@[fun_prop] theorem pow (hf : Clearable f) (n : ℕ) :
    Clearable fun x => f x ^ n := by
  obtain ⟨d, hd, p, hp, he⟩ := hf
  refine ⟨d ^ n, pow_ne_zero _ hd, _, hp.pow n, fun x => ?_⟩
  rw [map_pow, map_pow, he, mul_pow]

omit [NumberField K] in
@[fun_prop] theorem sub (hf : Clearable f) (hg : Clearable g) :
    Clearable fun x => f x - g x := by
  obtain ⟨d, hd, p, hp, he⟩ := hf
  obtain ⟨e, he', q, hq, ht⟩ := hg
  refine ⟨d * e, mul_ne_zero hd he', _,
    ((PolyFn.const e).mul hp).sub ((PolyFn.const d).mul hq), fun x => ?_⟩
  simp only [map_sub, map_mul, he, ht]
  ring

@[fun_prop] theorem add (hf : Clearable f) (hg : Clearable g) :
    Clearable fun x => f x + g x := by
  simpa only [zero_sub, sub_neg_eq_add] using hf.sub ((const (0 : K)).sub hg)

end Clearable

namespace FF

omit [NumberField K] in
theorem eq_field {f g : (α → 𝓞 K) → K} (hf : Clearable f) (hg : Clearable g) :
    FF fun x => f x = g x := by
  obtain ⟨d, hd, p, hp, he⟩ := hf.sub hg
  apply (FF.eq hp (PolyFn.const 0)).congr
  intro x
  have hx : algebraMap (𝓞 K) K (p x) = 0 ↔ p x = 0 := RingOfIntegers.coe_eq_zero_iff
  rw [← hx, he, mul_eq_zero, or_iff_right (mt RingOfIntegers.coe_eq_zero_iff.mp hd), sub_eq_zero]

variable [IsTotallyReal K]

theorem nonneg {f : (α → 𝓞 K) → 𝓞 K} (hf : PolyFn f) : FF fun x => Nonneg (f x) := by
  obtain ⟨ι, _, w, h⟩ := positive_form K
  refine FF.mk (fun x (z : ι → 𝓞 K) => f x - ∑ i, w i * z i ^ 2) ?_ (fun x => ?_)
  · exact (hf.reindex Sum.inl).sub (PolyFn.sum (h := fun i z => w i * z (Sum.inr i) ^ 2)
      (fun i => (PolyFn.const (w i)).mul ((PolyFn.proj (Sum.inr i)).pow 2)))
  · simp only [sub_eq_zero]
    exact h (f x)

theorem below {f g : (α → 𝓞 K) → 𝓞 K} (hf : PolyFn f) (hg : PolyFn g) :
    FF fun x => ∀ v, ev v (f x) ≤ ev v (g x) := by
  apply (nonneg (hg.sub hf)).congr
  intro x
  simp only [Nonneg, map_sub, sub_nonneg]

end FF

end TruthMines.Results.TotallyRealFiniteFold
