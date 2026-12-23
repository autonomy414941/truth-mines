module

public import TruthMines.LatticeSpectralCondition.Coordinates
public import TruthMines.LatticeSpectralCondition.Moments

/-!
# Switching the normal and the tangent on the common sublattice
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- Omit the active spatial component from an arbitrary displacement. -/
def erase (i : Fin 3) (a : Fin 3 → ℤ) : Fin 3 → ℤ := Function.update a i 0

/-- Coordinates of an insertion on the diagonal sublattice. -/
def tilt {d : ℕ} (i : Fin d) (n : ℕ) (a : Fin d → ℤ) : ℤ × (Fin d → ℤ) :=
  (n + a i, Function.update a i ((n : ℤ) - a i))

theorem kernel_mask (i : Fin 3) (n : ℕ) (a : Fin 3 → ℤ) :
    (kernel n a).comp (mask i) = kernel 0 (erase i a) := by
  ext p
  simp only [kernel, ContinuousMap.comp_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    pow_zero, one_mul]
  have hl : lambda (mask i p) = 1 := Complex.ofReal_one
  rw [hl, one_pow, one_mul, character_apply, character_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j; simp [mask, erase]; rfl
  · simp [mask, erase, hj]; rfl

theorem char_nsmul (a : Fin 3 → ℤ) (n : ℕ) : character (n • a) = character a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, character_add, ih, pow_succ]

theorem step_pow (i : Fin 3) (n : ℕ) : (step i)^n = kernel n (n • axis i) := by
  rw [step, phase, mul_pow, kernel, char_nsmul]

theorem steps (i : Fin 3) (n j : ℕ) (a : Fin 3 → ℤ) (l : ℕ) :
    (kernel l a).comp (mask i) * (step i)^n * (star (step i))^j =
      kernel (n+j) (erase i a + n • axis i + -(j • axis i)) := by
  have he : (star (step i))^j = star ((step i)^j) := (star_pow (step i) j).symm
  rw [he, kernel_mask, step_pow, step_pow, star_kernel, kernel_mul, kernel_mul, zero_add]

theorem steps_right (i : Fin 3) (n j : ℕ) (a : Fin 3 → ℤ) (l r : ℕ) :
    (kernel l a).comp (mask i) * (lambda^r)^n * ((phase i)^r)^j =
      kernel (r*n) (erase i a + (r*j) • axis i) := by
  rw [kernel_mask, ← pow_mul, ← pow_mul, phase, ← char_nsmul]
  simp only [kernel, pow_zero, one_mul, character_add]
  ring

theorem tilt_forward (i : Fin 3) (n j : ℕ) (a : Fin 3 → ℤ) :
    tilt i n (erase i a + j • axis i) =
      ((↑(n+j) : ℤ), erase i a + n • axis i + -(j • axis i)) := by
  apply Prod.ext
  · simp [tilt, erase, axis]
  · funext k
    by_cases hk : k = i
    · subst k; simp [tilt, erase, axis, sub_eq_add_neg]
    · simp [tilt, erase, axis, hk, Pi.single_eq_of_ne]

theorem tilt_backward (i : Fin 3) (n j : ℕ) (a : Fin 3 → ℤ) :
    tilt i (n+j) (erase i a + n • axis i + -(j • axis i)) =
      ((↑(2*n) : ℤ), erase i a + (2*j) • axis i) := by
  apply Prod.ext
  · simp [tilt, erase, axis]; ring
  · funext k
    by_cases hk : k = i
    · subst k; simp [tilt, erase, axis]; ring
    · simp [tilt, erase, axis, hk, Pi.single_eq_of_ne]

/-- Positive time on the ordinary slice becomes a pair of nonnegative
displacements along the two tilted basis vectors and conversely. -/
theorem sameMoments_of_steps {i : Fin 3} {μ : Measure SpectralBox} [IsFiniteMeasure μ]
    {L : C(SpectralBox, ℂ) →L[ℂ] ℂ} (r : ℕ)
    (h : ∀ (n j : ℕ) (a : Fin 3 → ℤ),
      integralFunctional μ (kernel (n+j) (erase i a + n • axis i + -(j • axis i))) =
        L (kernel (r*n) (erase i a + (r*j) • axis i))) :
    SameMoments μ L (mask i) (step i) (lambda^r) (phase i ^ r) := by
  intro n j
  let shift (f g : C(SpectralBox, ℂ)) : C(SpectralBox, ℂ) →L[ℂ] C(SpectralBox, ℂ) :=
    { toFun := fun a => a.comp (mask i) * f * g
      map_add' := fun a b => by ext y; simp [add_mul]
      map_smul' := fun c a => by ext y; simp [mul_assoc]
      cont := ((ContinuousMap.continuous_precomp _).mul continuous_const).mul continuous_const }
  have he : (integralFunctional μ).comp (shift ((step i)^n) ((star (step i))^j)) =
      L.comp (shift ((lambda^r)^n) ((phase i ^ r)^j)) := by
    apply ContinuousLinearMap.ext_on dense_span_atoms
    rintro _ ⟨⟨l, a⟩, rfl⟩
    change integralFunctional μ ((kernel l a).comp (mask i) * (step i)^n *
      (star (step i))^j) = L ((kernel l a).comp (mask i) * (lambda^r)^n * (phase i^r)^j)
    rw [steps, steps_right, h]
  exact fun a => DFunLike.congr_fun he a

end TruthMines.LatticeSpectralCondition
