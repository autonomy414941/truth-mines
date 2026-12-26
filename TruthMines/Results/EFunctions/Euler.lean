module

public import TruthMines.Results.EFunctions.Translate
public import TruthMines.Results.EFunctions.Specialize

/-!
# Scalar Euler equations for projected series

The Euler operator acts diagonally on coefficients. Stripping common
powers of the local parameter leaves a nonzero indicial polynomial,
so only finitely many indices can obstruct solving the recurrence.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Module Finset

def euler (x : Series) := X * derivative x

lemma coeff_euler (x : Series) (n k : ℕ) :
    coeff n (euler^[k] x) = (n : ℚ)^k * coeff n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',euler]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, ih, pow_succ]
      push_cast
      ring

def EulerEquation (x : Series) : Prop :=
  ∃ (d : ℕ) (p : Fin d → Poly), (∑ i, p i • euler^[i.val] x = 0) ∧
    ∃ i, (p i).eval 0 ≠ 0

lemma euler_equation {W : Submodule Poly Series} [Module.Finite Poly W]
    (hd : ∀ y ∈ W, derivative y ∈ rationalSpan W) {x : Series} (hx : x ∈ W) :
    EulerEquation x := by
  have he (k : ℕ) : euler^[k] x ∈ rationalSpan W := by
    induction k with
    | zero => exact le_rationalSpan hx
    | succ k ih =>
      rw [Function.iterate_succ_apply', euler, ← Polynomial.coe_X]
      exact (rationalSpan W).smul_mem (Polynomial.X : Poly) (diff_rationalSpan hd ih)
  refine ⟨finrank Poly W + 1, primitive_relation 0 ?_⟩
  intro hi
  have h := card_le_span hi (fun i => he i.val)
  rw [Fintype.card_fin] at h
  omega

variable {I : Type} [Fintype I] {g : Poly} {A : Matrix I I Poly} {F : I → Series}

theorem Solution.euler (hg : g ≠ 0) (hs : Solution g A F) (hf : ∀ i, Arithmetic (F i))
    (φ : ℂ →ₗ[ℚ] ℚ) (i : I) : EulerEquation (translate φ (F i)) := by
  let f := fun j => translate φ (F j)
  let W := Submodule.span Poly (Set.range f)
  let hW : Module.Finite Poly W := Module.Finite.span_of_finite _ (Set.finite_range f)
  have hn : Polynomial.taylor 1 g ≠ 0 := by
    rw [← map_zero (Polynomial.taylor 1)]
    exact (Polynomial.taylor_injective 1).ne hg
  refine euler_equation (W := W) ?_ (Submodule.subset_span (Set.mem_range_self i))
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    refine ⟨Polynomial.taylor 1 g,hn,?_⟩
    change localDiff g (translate φ (F j)) ∈ W
    rw [hs.translated φ hf j]
    exact W.sum_mem fun k _ => shift_mul_mem
      (Submodule.subset_span (Set.mem_range_self (f := f) k)) _
  | zero => simp
  | add x y _ _ ih ih' => rw [map_add]; exact Submodule.add_mem _ ih ih'
  | smul p x hx ih =>
    rw [deriv_smul]
    exact Submodule.add_mem _ (le_rationalSpan (Submodule.smul_mem _ _ hx))
      (Submodule.smul_mem _ _ ih)

variable {d : ℕ}

def recurrence (p : Fin d → Poly) (n m : ℕ) : ℚ :=
  ∑ i, (p i).coeff (n-m) * (m : ℚ)^i.val

theorem EulerEquation.recurs {x : Series} (hx : EulerEquation x) :
    ∃ (d : ℕ) (p : Fin d → Poly) (B : ℕ),
      (∀ n, B < n → recurrence p n n ≠ 0) ∧
      ∀ n : ℕ, ∑ m ∈ range (n+1), recurrence p n m * coeff m x = 0 := by
  obtain ⟨d,p,he,i,hi⟩ := hx
  let Q : Poly := ∑ j, Polynomial.C ((p j).coeff 0) * Polynomial.X^j.val
  have hn : Q ≠ 0 := by
    intro hz
    have hc : Q.coeff i.val = 0 := by rw [hz,Polynomial.coeff_zero]
    simp [Q,Fin.val_inj,
      Polynomial.coeff_zero_eq_eval_zero] at hc
    exact hi hc
  obtain ⟨B,hB⟩ := ((Polynomial.finite_setOfPred_isRoot hn).preimage
    (Nat.cast_injective (R := ℚ)).injOn).exists_le
  refine ⟨d,p,B,fun n h h' => h.not_ge (hB n ?_),fun n => ?_⟩
  · change Q.eval (n : ℚ) = 0
    simpa [Q,recurrence,Polynomial.eval_finsetSum] using h'
  · have hc := congrArg (coeff n) he
    rw [map_sum,map_zero] at hc
    simp only [recurrence,sum_mul]
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) hc
    change _ = coeff n ((p j : Series) * euler^[j.val] x)
    rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun m _ => by rw [coeff_euler,Polynomial.coeff_coe]; ring

end TruthMines.EFunctions
