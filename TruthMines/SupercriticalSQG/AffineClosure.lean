import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The affine closure of SQG at a stagnation point has at most linear deformation growth

Let `θ₀ = ∑ βₙ cos (κₙ · α)` be a label-space datum, and replace the particle map near a
stagnation point by its linearization `F t`, so `θ (t, x) = θ₀ ((F t)⁻¹ x)`. Each plane wave then has
the physical wave vector `kₙ = (F t)⁻ᵀ κₙ`, and up to sign the SQG velocity `R^⊥ θ` has gradient
`∑ βₙ (kₙ^⊥ ⊗ kₙ) / |kₙ|` at the stagnation point. The affine closure is the resulting equation for
`F`, here with a further ambient gradient `A₀` and with amplitudes that may vary in time (for
example decay through dissipation) below a fixed envelope `b`.

`affineClosure_bound` shows that the Frobenius norm of `F` obeys the Gronwall bound with rate only
that of `A₀` and forcing `∑ bₙ |κₙ|`. Superposing plane waves, in any number and at any scales, never
raises the exponential rate of deformation. This rules out scale-separated packet cascades for SQG
at the level of the affine closure. It is a statement about this closure, not about the equation.
-/

namespace TruthMines.SupercriticalSQG.AffineClosure

open Set Filter Topology Matrix

variable {ι : Type*}

/-- Euclidean length of a plane vector. -/
noncomputable def len (v : Fin 2 → ℝ) : ℝ := √(v 0 ^ 2 + v 1 ^ 2)

/-- Squared Frobenius norm of a `2 × 2` matrix. -/
def frobSq (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  F 0 0 ^ 2 + F 0 1 ^ 2 + F 1 0 ^ 2 + F 1 1 ^ 2

/-- Frobenius norm of a `2 × 2` matrix. -/
noncomputable def frob (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := √(frobSq F)

/-- The wave vector `F⁻ᵀ κ` of the plane wave `cos (κ · F⁻¹ x)`. -/
noncomputable def wave (F : Matrix (Fin 2) (Fin 2) ℝ) (κ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (F⁻¹)ᵀ *ᵥ κ

/-- The gradient `(k^⊥ ⊗ k) / |k|` contributed by a unit plane wave with wave vector `k`. -/
noncomputable def waveGradient (k : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (len k)⁻¹ • vecMulVec ![-k 1, k 0] k

/-- The SQG velocity gradient at the stagnation point in the affine closure. -/
noncomputable def sqgGradient (β : ι → ℝ) (κ : ι → Fin 2 → ℝ)
    (F : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∑' n, β n * waveGradient (wave F (κ n)) i j

lemma len_nonneg (v : Fin 2 → ℝ) : 0 ≤ len v := Real.sqrt_nonneg _

lemma len_sq (v : Fin 2 → ℝ) : len v ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma frobSq_nonneg (F : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobSq F := by
  unfold frobSq; positivity

lemma frob_nonneg (F : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frob F := Real.sqrt_nonneg _

lemma frob_sq (F : Matrix (Fin 2) (Fin 2) ℝ) : frob F ^ 2 = frobSq F :=
  Real.sq_sqrt (frobSq_nonneg F)

lemma two_le_frobSq {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : F.det = 1) : 2 ≤ frobSq F := by
  rw [det_fin_two] at hF
  unfold frobSq
  nlinarith [sq_nonneg (F 0 0 - F 1 1), sq_nonneg (F 0 1 + F 1 0)]

lemma wave_apply {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : F.det = 1) (κ : Fin 2 → ℝ) :
    wave F κ = ![F 1 1 * κ 0 - F 1 0 * κ 1, -F 0 1 * κ 0 + F 0 0 * κ 1] := by
  have hinv : F⁻¹ = F.adjugate := by simp [Matrix.inv_def, hF]
  ext i
  fin_cases i
  · simp [wave, hinv, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [wave, hinv, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]

lemma waveGradient_apply (k : Fin 2 → ℝ) (i j : Fin 2) :
    waveGradient k i j = (len k)⁻¹ * ((![-k 1, k 0] : Fin 2 → ℝ) i * k j) := by
  rw [waveGradient, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma abs_waveGradient_le (k : Fin 2 → ℝ) (i j : Fin 2) : |waveGradient k i j| ≤ len k := by
  rcases eq_or_lt_of_le (len_nonneg k) with h | h
  · rw [waveGradient_apply, ← h]; simp
  · have h2 := len_sq k
    have key : |(![-k 1, k 0] : Fin 2 → ℝ) i * k j| ≤ len k ^ 2 := by
      rw [h2, abs_le]
      fin_cases i <;> fin_cases j <;> constructor <;> simp <;>
        nlinarith [sq_nonneg (k 0 - k 1), sq_nonneg (k 0 + k 1), sq_nonneg (k 0), sq_nonneg (k 1)]
    calc |waveGradient k i j| = (len k)⁻¹ * |(![-k 1, k 0] : Fin 2 → ℝ) i * k j| := by
          rw [waveGradient_apply, abs_mul, abs_of_pos (inv_pos.mpr h)]
      _ ≤ (len k)⁻¹ * len k ^ 2 := by gcongr
      _ = len k := by field_simp

lemma len_wave_le {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : F.det = 1) (κ : Fin 2 → ℝ) :
    len (wave F κ) ≤ frob F * len κ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (frob_nonneg F) (len_nonneg κ), ?_⟩
  rw [mul_pow, frob_sq, len_sq, wave_apply hF]
  simp only [frobSq, cons_val_zero, cons_val_one]
  nlinarith [sq_nonneg (F 1 1 * κ 1 + F 1 0 * κ 0), sq_nonneg (F 0 1 * κ 1 + F 0 0 * κ 0)]

/-- The pairing of `F` with `W F`, which is half the derivative of the squared norm. -/
def pairing (W F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ i, ∑ j, F i j * (W * F) i j

/-- One transported wave contributes at most `|κ| ‖F‖`, however large its wave vector is. -/
lemma abs_pairing_waveGradient_le {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : F.det = 1)
    (κ : Fin 2 → ℝ) :
    |pairing (waveGradient (wave F κ)) F| ≤ len κ * frob F := by
  set k := wave F κ with hk
  have h0 : k 0 = F 1 1 * κ 0 - F 1 0 * κ 1 := by rw [hk, wave_apply hF]; rfl
  have h1 : k 1 = -F 0 1 * κ 0 + F 0 0 * κ 1 := by rw [hk, wave_apply hF]; rfl
  rw [det_fin_two] at hF
  have e0 : F 0 0 * k 0 + F 1 0 * k 1 = κ 0 := by rw [h0, h1]; linear_combination κ 0 * hF
  have e1 : F 0 1 * k 0 + F 1 1 * k 1 = κ 1 := by rw [h0, h1]; linear_combination κ 1 * hF
  set P := F 0 0 * κ 0 + F 0 1 * κ 1 with hP
  set R := F 1 0 * κ 0 + F 1 1 * κ 1 with hR
  have hpair : pairing (waveGradient k) F = (len k)⁻¹ * (k 0 * R - k 1 * P) := by
    simp only [pairing, mul_apply, Fin.sum_univ_two, waveGradient_apply, cons_val_zero,
      cons_val_one, hP, hR, ← e0, ← e1]
    ring
  have hnum : |k 0 * R - k 1 * P| ≤ len k * (len κ * frob F) := by
    apply abs_le_of_sq_le_sq _ (by positivity [len_nonneg k, len_nonneg κ, frob_nonneg F])
    rw [mul_pow, mul_pow, len_sq, len_sq, frob_sq, frobSq, hP, hR]
    nlinarith [sq_nonneg (k 0 * P + k 1 * R), sq_nonneg (F 0 0 * κ 1 - F 0 1 * κ 0),
      sq_nonneg (F 1 0 * κ 1 - F 1 1 * κ 0), sq_nonneg (k 0), sq_nonneg (k 1),
      mul_nonneg (add_nonneg (sq_nonneg (k 0)) (sq_nonneg (k 1)))
        (add_nonneg (sq_nonneg (F 0 0 * κ 1 - F 0 1 * κ 0))
          (sq_nonneg (F 1 0 * κ 1 - F 1 1 * κ 0)))]
  rcases eq_or_lt_of_le (len_nonneg k) with h | h
  · rw [hpair, ← h]; simpa using mul_nonneg (len_nonneg κ) (frob_nonneg F)
  · rw [hpair, abs_mul, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h]
    exact hnum

/-- Data of the affine closure: amplitudes below a summable envelope. -/
structure Admissible (b : ι → ℝ) (κ : ι → Fin 2 → ℝ) (β : ι → ℝ) : Prop where
  abs_le : ∀ n, |β n| ≤ b n
  summable : Summable fun n => b n * len (κ n)

lemma Admissible.hasSum_entry {b : ι → ℝ} {κ : ι → Fin 2 → ℝ} {β : ι → ℝ}
    (h : Admissible b κ β) {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : F.det = 1) (i j : Fin 2) :
    HasSum (fun n => β n * waveGradient (wave F (κ n)) i j) (sqgGradient β κ F i j) := by
  have hs : Summable fun n => β n * waveGradient (wave F (κ n)) i j := by
    refine Summable.of_norm_bounded (h.summable.mul_left (frob F)) fun n => ?_
    have hb : 0 ≤ b n := (abs_nonneg _).trans (h.abs_le n)
    calc ‖β n * waveGradient (wave F (κ n)) i j‖
        = |β n| * |waveGradient (wave F (κ n)) i j| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ b n * (frob F * len (κ n)) :=
          mul_le_mul (h.abs_le n) ((abs_waveGradient_le _ i j).trans (len_wave_le hF _))
            (abs_nonneg _) hb
      _ = frob F * (b n * len (κ n)) := by ring
  exact hs.hasSum

/-- All transported waves together contribute at most `(∑ bₙ |κₙ|) ‖F‖`. -/
lemma abs_pairing_sqgGradient_le {b : ι → ℝ} {κ : ι → Fin 2 → ℝ} {β : ι → ℝ}
    (h : Admissible b κ β) {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : F.det = 1) :
    |pairing (sqgGradient β κ F) F| ≤ (∑' n, b n * len (κ n)) * frob F := by
  have hsum : HasSum (fun n => β n * pairing (waveGradient (wave F (κ n))) F)
      (pairing (sqgGradient β κ F) F) := by
    have key := fun i j l => ((h.hasSum_entry hF i l).mul_right (F l j)).mul_left (F i j)
    convert ((key 0 0 0).add (key 0 0 1)).add (((key 0 1 0).add (key 0 1 1)).add
      (((key 1 0 0).add (key 1 0 1)).add ((key 1 1 0).add (key 1 1 1)))) using 1
    · ext n; simp only [pairing, mul_apply, Fin.sum_univ_two]; ring
    · simp only [pairing, mul_apply, Fin.sum_univ_two]; ring
  have hbound : HasSum (fun n => b n * len (κ n) * frob F)
      ((∑' n, b n * len (κ n)) * frob F) := h.summable.hasSum.mul_right _
  have hterm : ∀ n, |β n * pairing (waveGradient (wave F (κ n))) F| ≤
      b n * len (κ n) * frob F := fun n => by
    have hb : 0 ≤ b n := (abs_nonneg _).trans (h.abs_le n)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (h.abs_le n) (abs_pairing_waveGradient_le hF _) (abs_nonneg _) hb
  rw [abs_le]
  constructor
  · exact hasSum_le (fun n => (abs_le.mp (hterm n)).1) hbound.neg hsum
  · exact hasSum_le (fun n => (abs_le.mp (hterm n)).2) hsum hbound

lemma trace_sqgGradient (β : ι → ℝ) (κ : ι → Fin 2 → ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    sqgGradient β κ F 0 0 + sqgGradient β κ F 1 1 = 0 := by
  have : (fun n => β n * waveGradient (wave F (κ n)) 1 1) =
      fun n => -(β n * waveGradient (wave F (κ n)) 0 0) := by
    ext n; simp only [waveGradient_apply, cons_val_zero, cons_val_one]; ring
  simp only [sqgGradient, of_apply, this, tsum_neg, add_neg_cancel]

/-- A solution of the affine closure on `[0, T]` with ambient gradient `A₀`, started from an
area-preserving matrix. -/
structure IsAffineClosure (b : ι → ℝ) (κ : ι → Fin 2 → ℝ) (β : ℝ → ι → ℝ)
    (A₀ F : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) : Prop where
  admissible : ∀ t ∈ Ico 0 T, Admissible b κ (β t)
  trace_ambient : ∀ t ∈ Ico 0 T, A₀ t 0 0 + A₀ t 1 1 = 0
  det_zero : (F 0).det = 1
  continuousOn : ∀ i j, ContinuousOn (fun t => F t i j) (Icc 0 T)
  deriv : ∀ t ∈ Ico 0 T, ∀ i j,
    HasDerivWithinAt (fun s => F s i j) (((A₀ t + sqgGradient (β t) κ (F t)) * F t) i j) (Ici t) t

lemma IsAffineClosure.det_eq_one {b : ι → ℝ} {κ : ι → Fin 2 → ℝ} {β : ℝ → ι → ℝ}
    {A₀ F : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ} (h : IsAffineClosure b κ β A₀ F T) :
    ∀ t ∈ Icc 0 T, (F t).det = 1 := by
  have hc : ContinuousOn (fun t => (F t).det) (Icc 0 T) := by
    simp only [det_fin_two]
    exact ((h.continuousOn 0 0).mul (h.continuousOn 1 1)).sub
      ((h.continuousOn 0 1).mul (h.continuousOn 1 0))
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => (F t).det) 0 (Ici t) t := by
    intro t ht
    have h1 := trace_sqgGradient (β t) κ (F t)
    have h2 := h.trace_ambient t ht
    simp only [det_fin_two]
    convert ((h.deriv t ht 0 0).mul (h.deriv t ht 1 1)).sub
      ((h.deriv t ht 0 1).mul (h.deriv t ht 1 0)) using 1
    simp only [mul_apply, Fin.sum_univ_two, Matrix.add_apply]
    linear_combination (-(F t 0 0 * F t 1 1 - F t 0 1 * F t 1 0)) * (h1 + h2)
  intro t ht
  rw [constant_of_has_deriv_right_zero hc hd t ht, h.det_zero]

/-- **Deformation growth in the affine closure of SQG.** If the ambient gradient stretches at rate
at most `K`, the Frobenius norm of the deformation obeys the Gronwall bound with rate `K` and
forcing `∑ bₙ |κₙ|`, which involves only the datum. The waves never raise the exponential rate. -/
theorem affineClosure_bound {b : ι → ℝ} {κ : ι → Fin 2 → ℝ} {β : ℝ → ι → ℝ}
    {A₀ F : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T K : ℝ} (h : IsAffineClosure b κ β A₀ F T)
    (hK : ∀ t ∈ Ico 0 T, pairing (A₀ t) (F t) ≤ K * frobSq (F t)) :
    ∀ t ∈ Icc 0 T, frob (F t) ≤ gronwallBound (frob (F 0)) K (∑' n, b n * len (κ n)) t := by
  have hdet := h.det_eq_one
  have hcont : ContinuousOn (fun t => frob (F t)) (Icc 0 T) := by
    apply ContinuousOn.sqrt
    exact ((((h.continuousOn 0 0).pow 2).add ((h.continuousOn 0 1).pow 2)).add
      ((h.continuousOn 1 0).pow 2)).add ((h.continuousOn 1 1).pow 2)
  have hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => frob (F s))
      (pairing (A₀ t + sqgGradient (β t) κ (F t)) (F t) / frob (F t)) (Ici t) t := by
    intro t ht
    have hpos : 0 < frobSq (F t) := by
      linarith [two_le_frobSq (hdet t (Ico_subset_Icc_self ht))]
    have hsq : HasDerivWithinAt (fun s => frobSq (F s))
        (2 * pairing (A₀ t + sqgGradient (β t) κ (F t)) (F t)) (Ici t) t := by
      have d := h.deriv t ht
      refine HasDerivWithinAt.congr_deriv (f := fun s => frobSq (F s))
        ((((d 0 0).pow 2).add ((d 0 1).pow 2)).add ((d 1 0).pow 2) |>.add ((d 1 1).pow 2)) ?_
      simp only [pairing, Fin.sum_univ_two]
      ring
    have hroot := hsq.sqrt hpos.ne'
    rw [mul_div_mul_left _ _ two_ne_zero] at hroot
    exact hroot
  have hbound : ∀ t ∈ Ico 0 T, pairing (A₀ t + sqgGradient (β t) κ (F t)) (F t) / frob (F t) ≤
      K * frob (F t) + ∑' n, b n * len (κ n) := by
    intro t ht
    have hd := hdet t (Ico_subset_Icc_self ht)
    have hpos : 0 < frob (F t) := Real.sqrt_pos.mpr (by linarith [two_le_frobSq hd])
    have hsplit : pairing (A₀ t + sqgGradient (β t) κ (F t)) (F t) =
        pairing (A₀ t) (F t) + pairing (sqgGradient (β t) κ (F t)) (F t) := by
      simp only [pairing, mul_apply, Fin.sum_univ_two, Matrix.add_apply]; ring
    rw [div_le_iff₀ hpos, hsplit]
    have h1 := hK t ht
    have h2 := (abs_le.mp (abs_pairing_sqgGradient_le (h.admissible t ht) hd)).2
    rw [← frob_sq] at h1
    nlinarith
  intro t ht
  have := le_gronwallBound_of_liminf_deriv_right_le hcont
    (fun x hx r hr => (hderiv x hx).liminf_right_slope_le hr) le_rfl hbound t ht
  simpa using this

/-- Without an ambient gradient the deformation grows at most linearly. -/
theorem affineClosure_linear_growth {b : ι → ℝ} {κ : ι → Fin 2 → ℝ} {β : ℝ → ι → ℝ}
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ} (h : IsAffineClosure b κ β 0 F T) :
    ∀ t ∈ Icc 0 T, frob (F t) ≤ frob (F 0) + (∑' n, b n * len (κ n)) * t := by
  intro t ht
  have := affineClosure_bound (K := 0) h (fun s _ => by simp [pairing]) t ht
  simpa [gronwallBound_K0] using this

end TruthMines.SupercriticalSQG.AffineClosure
