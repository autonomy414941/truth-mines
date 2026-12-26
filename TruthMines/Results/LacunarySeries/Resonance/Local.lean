module

public import TruthMines.Results.LacunarySeries.Resonance.Directions

/-!
# Gradient constraints with polynomial weights

All calculations take place on one exposed ray. Use the actual
exponents in the normalized powers, with the polynomial selected by
the filter. The transferred identities apply to every Taylor order.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

open MvPolynomial

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {s : Scale}
  {α : ι → K} {β : K} {σ : K →+* ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {y : ι → ℂ} {p : MvPolynomial ι PeriodComplex}
  {q : ι → ℕ → Weight} {D : ι → ℕ} {r : ℝ}

def supportAt (s : Scale) (r : ℝ) (u : ι → ℕ → ℕ) (i : ι) := exponent (u i) s r

def polynomials (s : Scale) (r : ℝ) (u : ι → ℕ → ℕ) (q : ι → ℕ → Weight) (i : ι) :=
  selected s r (u i) (q i)

def direction (s : Scale) (σ : K →+* ℂ) (α : ι → K) (β : K) (u : ι → ℕ → ℕ)
    (q : ι → ℕ → Weight) (r : ℝ) (i : ι) : s.Residue :=
  if α i = β ∧ r ∈ profile (u i) s then
    s.red (multiplier s (σ β) r (supportAt s r u i) (polynomials s r u q i)) else 0

omit [NumberField K] [Field K] in
theorem regular (s : Scale) (r : ℝ) (u : ι → ℕ → ℕ) (α : ι → K) (β : K) :
    Regular s r (supportAt s r u) (active s α β u r) :=
  ⟨fun _ hi => normalized (Finset.mem_filter.mp hi).2.2,
    fun _ hi => slow_exponent (Finset.mem_filter.mp hi).2.2⟩

omit [NumberField K] in
theorem direction_sum (s : Scale) (σ : K →+* ℂ) (α : ι → K) (β : K) (u : ι → ℕ → ℕ)
    (q : ι → ℕ → Weight) (r : ℝ) (a : ι → ℂ) :
    ∑ i, direction s σ α β u q r i * algebraMap ℂ s.Residue (a i) =
      linear s (σ β) r (supportAt s r u) (polynomials s r u q) a (active s α β u r) := by
  simp only [active,linear,Finset.sum_filter,direction,ite_mul,zero_mul]

theorem gradient_test (hu : ∀ i, Hadamard (u i) (ρ i))
    (hq : ∀ i, (Set.range (q i)).Finite)
    (hd : ∀ i k, (q i k).natDegree ≤ D i)
    (hsep : Spacing (fun i => σ (α i)) u D)
    (hp : LeastRelation y p) (hβ : σ β ≠ 0) (h : ‖σ β‖ < 1) (hr : 0 < r)
    (hv : response s.fromPeriods (fun i => algebraMap ℂ s.Residue (y i))
      (direction s σ α β u q) p {r} = 0)
    (m : ι →₀ ℕ) (l : ℕ) (M : ℕ → ℕ → ℂ)
    (hM : ShiftStable s (fun i : {i // α i = β} => u i) M) :
    ∀ᶠ n in s.along, testSum (σ β) (supportAt s r u) (polynomials s r u q)
      (fun i => ((pderiv i p).coeff m : ℂ)) (active s α β u r) l M n = 0 := by
  have hh : eval₂Hom s.fromPeriods (fun i => algebraMap ℂ s.Residue (y i)) =
      (algebraMap ℂ s.Residue).comp
        (aeval y : MvPolynomial ι PeriodComplex →ₐ[PeriodComplex] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [Scale.fromPeriods]
  rw [response_singleton,hh] at hv
  change ∑ i, direction s σ α β u q r i * algebraMap ℂ s.Residue (aeval y (pderiv i p)) = 0 at hv
  rw [direction_sum] at hv
  refine rigidity (D := D) hr hβ h (point_mem σ β) (regular s r u α β) ?_ ?_ hv
    (fun w h => hp.coefficients w h m) l M
    (fun i hi k => (hM ⟨i,(Finset.mem_filter.mp hi).2.1⟩ k).mono fun _ hn => hn _)
  · intro i hi j hj
    obtain ⟨hi',hi''⟩ := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2.1
    have ht := hsep.separated i j hi'' (by rw [hi',hj']) (by
      rw [hi']
      exact logRate_pos hβ h) (hu i)
    rw [hi'] at ht
    exact ht
  · intro i hi
    obtain ⟨k,hk⟩ := (selected_spec s r (u i) (hq i)).1
    rw [polynomials,← hk]
    exact hd i k

end TruthMines.LacunarySeries.Resonance
