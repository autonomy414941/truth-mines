module

public import TruthMines.ExponentialSubspace.Series
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite sums of exponentials with rational Taylor derivatives

We represent ∑ cᵢ exp(λᵢ X) by the linear functional u(h) = ∑ cᵢ h(λᵢ).
This keeps differentiation diagonal and lets us add frequencies without
choosing representatives for coincident sums.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset

/-- The generating values. The nth derivative at zero must be rational
for every n, including n = 0. -/
def exponentialValues : Set ℂ :=
  {x | ∃ (s : Finset ℂ) (c : s → ℂ),
    (∀ n : ℕ, ∃ q : ℚ, (q : ℂ) = ∑ z : s, c z * z.val ^ n) ∧
    x = ∑ z : s, c z * Complex.exp z.val}

/-- The field of rational expressions in the generating values. -/
def exponentialField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ exponentialValues

abbrev Distribution := Dual ℂ (ℂ → ℂ)

/-- The functional only uses values at the specified frequencies. -/
def Supported (s : Finset ℂ) (u : Distribution) : Prop :=
  ∀ a b : ℂ → ℂ, (∀ z ∈ s, a z = b z) → u a = u b

def moment (u : Distribution) (n : ℕ) := u (fun z => z ^ n)

def rationals : Subring ℂ := (Rat.castHom ℂ).range

lemma rational_iff {x : ℂ} : x ∈ rationals ↔ ∃ q : ℚ, (q : ℂ) = x := RingHom.mem_range

lemma rational_cast (q : ℚ) : (q : ℂ) ∈ rationals := rational_iff.mpr ⟨q, rfl⟩

/-- The rational vector space of exponential sums on a fixed set of frequencies. -/
def space (s : Finset ℂ) : Submodule ℚ Distribution where
  carrier := {u | Supported s u ∧ ∀ n : ℕ, moment u n ∈ rationals}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => rationals.zero_mem⟩
  add_mem' := by
    rintro u v ⟨hu, h⟩ ⟨hv, k⟩
    exact ⟨fun a b he => congrArg₂ (· + ·) (hu a b he) (hv a b he),
      fun n => rationals.add_mem (h n) (k n)⟩
  smul_mem' := by
    rintro q u ⟨hu, h⟩
    refine ⟨fun a b he => congrArg (q • ·) (hu a b he), fun n => ?_⟩
    change q • moment u n ∈ rationals
    rw [Rat.smul_def]
    exact rationals.mul_mem (rational_cast q) (h n)

variable {s t : Finset ℂ} {u v : Distribution}

lemma space_mono (h : s ⊆ t) : space s ≤ space t :=
  fun _ hu => ⟨fun a b he => hu.1 a b (fun z hz => he z (h hz)), hu.2⟩

lemma Supported.expand (hu : Supported s u) (f : ℂ → ℂ) :
    u f = ∑ z : s, u (Pi.single z.val 1) * f z.val := by
  classical
  have he : u f = u (∑ z : s, f z.val • Pi.single z.val 1) := by
    apply hu
    intro z hz
    let i : s := ⟨z, hz⟩
    change f i.val = (∑ z : s, f z.val • Pi.single z.val 1 : ℂ → ℂ) i.val
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum]
  exact sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul, mul_comm]

lemma supported_sum (s : Finset ℂ) (c : s → ℂ) :
    ∃ u : Distribution, Supported s u ∧ ∀ f, u f = ∑ z : s, c z * f z.val := by
  let u : Distribution :=
    { toFun f := ∑ z : s, c z * f z.val
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by
        intros
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  exact ⟨u, fun a b he => sum_congr rfl fun z _ => congrArg _ (he _ z.property), fun _ => rfl⟩

/-- Convolution with a fixed coefficient sum. -/
def convolve (u : Distribution) : Distribution →ₗ[ℚ] Distribution where
  toFun v :=
    { toFun h := u (fun x => v (fun y => h (x+y)))
      map_add' f g := by
        change u (fun x => v ((fun y => f (x+y)) + fun y => g (x+y))) = _
        simp only [map_add]
        exact map_add u (fun x => v (fun y => f (x+y))) (fun x => v (fun y => g (x+y)))
      map_smul' a f := by
        change u (fun x => v (a • (fun y => f (x+y)))) = _
        simp only [map_smul]
        exact map_smul u a (fun x => v (fun y => f (x+y))) }
  map_add' v w := by
    ext f
    exact map_add u (fun x => v (fun y => f (x+y))) (fun x => w (fun y => f (x+y)))
  map_smul' a v := by
    ext f
    exact map_rat_smul u a (fun x => v (fun y => f (x+y)))

lemma convolve_apply (u v : Distribution) (f : ℂ → ℂ) :
    convolve u v f = u (fun x => v (fun y => f (x+y))) := rfl

lemma convolve_exp (u v : Distribution) :
    convolve u v Complex.exp = u Complex.exp * v Complex.exp := by
  rw [convolve_apply]
  have he (x : ℂ) : v (fun y => Complex.exp (x+y)) = Complex.exp x * v Complex.exp := by
    simp_rw [Complex.exp_add]
    exact map_smul v (Complex.exp x) Complex.exp
  simp_rw [he, mul_comm _ (v Complex.exp)]
  exact map_smul u (v Complex.exp) Complex.exp

lemma moment_convolve (u v : Distribution) (n : ℕ) :
    moment (convolve u v) n =
      ∑ m ∈ range (n+1), (n.choose m : ℂ) * moment v (n-m) * moment u m := by
  have he (x : ℂ) : v (fun y => (x+y)^n) =
      ∑ m ∈ range (n+1), (n.choose m : ℂ) * moment v (n-m) * x^m := by
    have hh : (fun y : ℂ => (x+y)^n) =
        ∑ m ∈ range (n+1), ((n.choose m : ℂ)*x^m) • (fun y => y^(n-m)) := by
      ext y
      rw [add_pow, Finset.sum_apply]
      exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [hh, map_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, moment]; ring
  have he' : (fun x => v (fun y => (x+y)^n)) =
      ∑ m ∈ range (n+1), ((n.choose m : ℂ) * moment v (n-m)) • (fun x => x^m) := by
    ext x
    simp only [he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [moment, convolve_apply, he', map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul]; rfl

lemma convolve_mem {r : Finset ℂ} (hu : u ∈ space s) (hv : v ∈ space t)
    (h : ∀ x ∈ s, ∀ y ∈ t, x+y ∈ r) : convolve u v ∈ space r := by
  constructor
  · intro a b hab
    rw [convolve_apply, convolve_apply]
    apply hu.1
    intro x hx
    apply hv.1
    exact fun y hy => hab _ (h x hx y hy)
  · intro n
    rw [moment_convolve]
    exact rationals.sum_mem fun m _ => rationals.mul_mem
      (rationals.mul_mem (natCast_mem _ _) (hv.2 _)) (hu.2 _)

def atZero : Distribution := LinearMap.proj 0

lemma atZero_mem (h : (0 : ℂ) ∈ s) : atZero ∈ space s := by
  refine ⟨fun _ _ he => he 0 h, fun n => ?_⟩
  change (0 : ℂ)^n ∈ rationals
  exact rationals.pow_mem rationals.zero_mem n

@[simp] lemma atZero_exp : atZero Complex.exp = 1 := Complex.exp_zero

/-- Scalar values of finite rational distributions are closed under
rational polynomial operations. -/
lemma adjoin_value {x : ℂ} (hx : x ∈ Algebra.adjoin ℚ exponentialValues) :
    ∃ (s : Finset ℂ) (u : Distribution), u ∈ space s ∧ u Complex.exp = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, c, hc, he⟩ := hx
    obtain ⟨u, hu, he'⟩ := supported_sum s c
    refine ⟨s, u, ⟨hu, fun n => ?_⟩, (he' _).trans he.symm⟩
    rw [moment, he', rational_iff]
    exact hc n
  | algebraMap q =>
    refine ⟨{0}, q • atZero, (space _).smul_mem _ (atZero_mem (by simp)), ?_⟩
    simp [Rat.smul_def]
  | add x y _ _ hx hy =>
    obtain ⟨s, u, hu, rfl⟩ := hx
    obtain ⟨t, v, hv, rfl⟩ := hy
    exact ⟨s ∪ t, u+v, (space _).add_mem (space_mono subset_union_left hu)
      (space_mono subset_union_right hv), rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, u, hu, rfl⟩ := hx
    obtain ⟨t, v, hv, rfl⟩ := hy
    refine ⟨(s ×ˢ t).image (fun p => p.1 + p.2), convolve u v, convolve_mem hu hv ?_,
      convolve_exp _ _⟩
    exact fun x hx y hy => mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩

/-- Simultaneous denominator clearing for rational expressions in a set. -/
lemma clear_adjoin {ι : Type} [Fintype ι] {S : Set ℂ} (x : ι → ℂ)
    (hx : ∀ i, x i ∈ IntermediateField.adjoin ℚ S) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ i, a * x i ∈ Algebra.adjoin ℚ S := by
  classical
  let E := Algebra.adjoin ℚ S
  have h (i) : ∃ b : ℂ, b ∈ E ∧ b ≠ 0 ∧ b * x i ∈ E := by
    obtain ⟨r, hr, s, hs, he⟩ := IntermediateField.mem_adjoin_iff_div.mp (hx i)
    by_cases hz : s = 0
    · refine ⟨1, E.one_mem, one_ne_zero, ?_⟩
      rw [he, hz, div_zero, mul_zero]
      exact E.zero_mem
    · refine ⟨s, hs, hz, ?_⟩
      rw [he, mul_div_cancel₀ _ hz]
      exact hr
  choose b hb hn he using h
  let a := ∏ i, b i
  have ha (i) : a * x i ∈ E := by
    unfold a
    rw [← mul_prod_erase _ b (mem_univ i), mul_right_comm]
    exact E.mul_mem (he i) (E.prod_mem (fun j _ => hb j))
  exact ⟨a, prod_ne_zero_iff.mpr (fun i _ => hn i), ha⟩

/-- Clear all denominators at once, retaining a common frequency set. -/
lemma common_denominator {ι : Type} [Fintype ι] (x : ι → ℂ) (hx : ∀ i, x i ∈ exponentialField) :
    ∃ (a : ℂ) (s : Finset ℂ) (u : ι → Distribution), a ≠ 0 ∧
      (∀ i, u i ∈ space s) ∧ ∀ i, u i Complex.exp = a * x i := by
  classical
  obtain ⟨a, hn, ha⟩ := clear_adjoin (S := exponentialValues) x hx
  choose s u hu he' using fun i => adjoin_value (ha i)
  refine ⟨a, univ.biUnion s, u, hn, fun i => ?_, he'⟩
  exact space_mono (subset_biUnion_of_mem s (mem_univ i)) (hu i)

end TruthMines.ExponentialSubspace
