module

public import TruthMines.Core.RingTheory.LocalHomological.ShiftEnvelope

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open Finset

variable {b : ℕ → ℝ} {r : ℝ} (hb : ∀ n, 0 < b n) (hr : 0 < r)
  (hu : SubexpUpper (normalized b r))

include hb hr hu in
/-- A single mean, normalized on the original sequence, which kills the
specified polynomial profile. All its finite forward translates lie in
the controlled envelope domain. -/
theorem exists_bettiMean_polynomial (q : ℕ)
    (h : UnboundedMoment (normalized b r) q) :
    ∃ A : RateMean (envelope b r) r,
      (∀ f : ℕ → ℝ, Controlled (envelope b r) f →
        (∃ C : ℝ, 0 ≤ C ∧
          ∀ n, |f n| ≤ C * (((n+1 : ℕ) : ℝ)^q * r^n)) →
        bettiMean A f = 0) := by
  have hp := envelope_pos hb hr hu
  have hupper := envelope_SubexpUpper (fun n => (hb n).le) hr hu
  have hunbounded := envelope_UnboundedMoment (fun n => (hb n).le) hr hu h
  obtain ⟨A,hA⟩ := exists_rateMean_moment hp hr hupper q hunbounded
  refine ⟨A, fun f hf hdom => ?_⟩
  rw [bettiMean, hA f hf hdom, mul_zero]

variable (A : RateMean (envelope b r) r)

theorem bettiMean_zero : bettiMean A 0 = 0 := by
  have h := A.smul (show Controlled (envelope b r) 0 from Controlled.zero) 0
  rw [zero_smul, zero_mul] at h
  rw [bettiMean, h, mul_zero]

theorem bettiMean_add {f g : ℕ → ℝ}
    (hf : Controlled (envelope b r) f) (hg : Controlled (envelope b r) g) :
    bettiMean A (f+g) = bettiMean A f + bettiMean A g := by
  rw [bettiMean, A.add hf hg, bettiMean, bettiMean]
  ring

theorem bettiMean_smul {f : ℕ → ℝ}
    (hf : Controlled (envelope b r) f) (C : ℝ) :
    bettiMean A (C • f) = C * bettiMean A f := by
  rw [bettiMean, A.smul hf, bettiMean]
  ring

theorem bettiMean_mono {f g : ℕ → ℝ}
    (hf : Controlled (envelope b r) f) (hg : Controlled (envelope b r) g)
    (hle : ∀ n, f n ≤ g n) : bettiMean A f ≤ bettiMean A g :=
  mul_le_mul_of_nonneg_left (A.mono hf hg hle) (by norm_num)

theorem bettiMean_nonneg {f : ℕ → ℝ} (hf : Controlled (envelope b r) f)
    (h : ∀ n, 0 ≤ f n) : 0 ≤ bettiMean A f :=
  mul_nonneg (by norm_num) (A.nonneg hf h)

include hb hr hu

/-- The mean transforms an arbitrary finite translate of a controlled
sequence by multiplication by the corresponding power of r. -/
theorem bettiMean_translate {f : ℕ → ℝ} (hf : Controlled (envelope b r) f) (k : ℕ) :
    Controlled (envelope b r) (fun n => f (n+k)) ∧
    bettiMean A (fun n => f (n+k)) = r^k * bettiMean A f := by
  induction k with
  | zero =>
    simpa using And.intro hf (show bettiMean A f=1*bettiMean A f by rw [one_mul])
  | succ k hk =>
    let g := fun n : ℕ => f (n+k)
    have hg : Controlled (envelope b r) g := hk.1
    have hgs := Controlled.envelope_shift (fun n => (hb n).le) hr hu hg
    have hfun : (fun n : ℕ => f (n+(k+1))) = fun n => g (n+1) := by
      funext n
      dsimp [g]
      congr 1
      omega
    rw [hfun]
    refine ⟨hgs, ?_⟩
    rw [bettiMean, A.shift hg hgs (fun n => (envelope_pos hb hr hu n).le)
      hr.le, ← mul_left_comm, ← bettiMean, hk.2, pow_succ]
    ring

theorem bettiMean_beta_translate (k : ℕ) :
    Controlled (envelope b r) (fun n => b (n+k)) ∧
    bettiMean A (fun n => b (n+k)) = r^k := by
  have h := bettiMean_translate hb hr hu A
    (Controlled.envelope_base (fun n => (hb n).le) hr hu) k
  rw [bettiMean_self hb hr hu A, mul_one] at h
  exact h

/-- Finite convolution by fixed coefficients is controlled and averages
to the exact geometric convolution. -/
theorem bettiMean_finset (s : Finset ℕ) (c : ℕ → ℝ) :
    Controlled (envelope b r) (fun n => ∑ j ∈ s, c j * b (n+j)) ∧
    bettiMean A (fun n => ∑ j ∈ s, c j * b (n+j)) =
      ∑ j ∈ s, c j * r^j := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun n : ℕ => ∑ j ∈ (∅ : Finset ℕ), c j * b (n+j)) = 0 := by funext n; simp
    rw [hz, bettiMean_zero]
    simp [Controlled.zero]
  | @insert k s hk ih =>
    have hb' := bettiMean_beta_translate hb hr hu A k
    have hsmul := hb'.1.smul (c k)
    have hsum : (fun n => ∑ j ∈ insert k s, c j * b (n+j)) =
        (c k • (fun n => b (n+k))) + (fun n => ∑ j ∈ s, c j * b (n+j)) := by
      funext n
      simp [Finset.sum_insert hk]
    rw [hsum, Finset.sum_insert hk]
    refine ⟨hsmul.add ih.1, ?_⟩
    rw [bettiMean_add A hsmul ih.1, bettiMean_smul A hb'.1, hb'.2, ih.2]

include A in
/-- Every nonnegative profile below such a finite convolution is controlled. -/
theorem controlled_of_convolution {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (s : Finset ℕ) (c : ℕ → ℝ) (hle : ∀ n, f n ≤ ∑ j ∈ s, c j * b (n+j)) :
    Controlled (envelope b r) f := by
  obtain ⟨C,hC,hbound⟩ := (bettiMean_finset hb hr hu A s c).1
  refine ⟨C,hC,fun n => ?_⟩
  rw [abs_of_nonneg (hf n)]
  exact (hle n).trans ((le_abs_self _).trans (hbound n))

end TruthMines.Core.RingTheory.LocalHomological
