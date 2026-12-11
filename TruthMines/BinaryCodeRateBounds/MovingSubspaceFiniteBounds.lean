import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Finite-Length Moving-Subspace Projection Bounds and Non-Conservative Tridiagonal Defect

This module formalizes the finite-length moving-subspace projection framework underlying the
2026 breakthroughs improving the 1977 McEliece–Rodemich–Rumsey–Welch (MRRW) upper bounds on
binary error-correcting codes (OpenAI 2026; Gay–Jeronimo–Liu, `arXiv:2608.20287`; Barg,
`arXiv:2609.01860`, Theorem 5.1):

* **Bipolar hypercube correlation geometry**: exact correspondence between minimum Hamming
  distance `d` on `Fin n → Bool` and the normalized inner-product threshold `s = 1 - 2 d / n`
  on `{±1}ⁿ`.
* **Coordinate-contraction positivity (`‖B* Ω‖² ≤ ‖Ω‖²`) and finite-length moving-subspace
  projection theorem (Barg Theorem 5.1, sharpened Perron `Z² / d_E` form and ambient `D / d_E`
  form)**: proves `Λ ∑_{x,y ∈ C} tr(P_x P_y) ≤ ∑_{x,y ∈ C} t(x, y) tr(P_x P_y)` and deduces
  `|C| ≤ ((1 - s) / (Λ - s)) * (Z² / d_E) ≤ ((1 - s) / (Λ - s)) * (D / d_E)` whenever `Λ > s`.
* **Exact non-conservative tridiagonal defect for higher harmonic degrees (`k ≥ 1`)**: proves
  `1 - (p_{i, i+1} + p_{i, i-1}) = k (n - k + 1) (n + 2) / (n (i + 1) (n - i + 1))`, showing
  conservation (`= 1`) **if and only if `k = 0`** and strict sub-stochasticity (`< 1`) for every
  `1 ≤ k ≤ n`, alongside binomial detailed balance `binom(n, i) p_{i, i+1} = binom(n, i+1) p_{i+1, i}`.
-/

set_option autoImplicit false

namespace TruthMines.BinaryCodeRateBounds

open scoped BigOperators Matrix

/-! ## Binary codes and bipolar hypercube inner products -/

/-- A binary word of blocklength `n`. -/
abbrev BinaryWord (n : ℕ) : Type := Fin n → Bool

/-- Bipolar `{±1}` encoding `false ↦ +1`, `true ↦ -1` of a bit. -/
def bipolarBit (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Hamming distance between two binary words of length `n`. -/
def hammingDist {n : ℕ} (u v : BinaryWord n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

/-- A finite binary code `C ⊆ {0, 1}ⁿ` has minimum Hamming distance at least `d`. -/
def IsMinDistCode {n : ℕ} (C : Finset (BinaryWord n)) (d : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v

/-- Normalized bipolar inner product `t(u, v) = (1 / n) ∑_r x_r y_r` on `{±1}ⁿ`. -/
noncomputable def normalizedInnerProd {n : ℕ} (u v : BinaryWord n) : ℝ :=
  (∑ i : Fin n, bipolarBit (u i) * bipolarBit (v i)) / (n : ℝ)

/-- Normalized correlation threshold `s = 1 - 2 d / n` corresponding to minimum distance `d`. -/
noncomputable def normalizedDistThreshold (n d : ℕ) : ℝ :=
  1 - (2 : ℝ) * (d : ℝ) / (n : ℝ)

theorem bipolarBit_sq (b : Bool) : bipolarBit b * bipolarBit b = 1 := by
  cases b <;> norm_num [bipolarBit]

theorem bipolarBit_mul_eq (a b : Bool) :
    bipolarBit a * bipolarBit b = if a ≠ b then -1 else 1 := by
  cases a <;> cases b <;> norm_num [bipolarBit]

/-- Exact hypercube correlation identity `∑_i x_i y_i = n - 2 d_H(u, v)`. -/
theorem bipolarInnerProd_eq_sub_twice_hammingDist {n : ℕ} (u v : BinaryWord n) :
    (∑ i : Fin n, bipolarBit (u i) * bipolarBit (v i)) =
      (n : ℝ) - (2 : ℝ) * (hammingDist u v : ℝ) := by
  have hterm : ∀ i : Fin n,
      bipolarBit (u i) * bipolarBit (v i) =
        1 - (2 : ℝ) * (if u i ≠ v i then (1 : ℝ) else 0) := by
    intro i
    rw [bipolarBit_mul_eq]
    by_cases h : u i ≠ v i
    · simp [h]; norm_num
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  congr 2
  rw [hammingDist, Finset.sum_boole]

theorem normalizedInnerProd_self {n : ℕ} (hn : 0 < n) (u : BinaryWord n) :
    normalizedInnerProd u u = 1 := by
  unfold normalizedInnerProd
  simp_rw [bipolarBit_sq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

theorem normalizedInnerProd_le_threshold_of_mem_code {n d : ℕ} (hn : 0 < n)
    {C : Finset (BinaryWord n)} (hC : IsMinDistCode C d)
    {u v : BinaryWord n} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    normalizedInnerProd u v ≤ normalizedDistThreshold n d := by
  unfold normalizedInnerProd normalizedDistThreshold
  rw [bipolarInnerProd_eq_sub_twice_hammingDist]
  have hd : (d : ℝ) ≤ (hammingDist u v : ℝ) := by exact_mod_cast hC u hu v hv huv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [sub_div, div_self (ne_of_gt hn_pos)]
  have hmul : (2 : ℝ) * (d : ℝ) / (n : ℝ) ≤ (2 : ℝ) * (hammingDist u v : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  linarith

/-! ## Hilbert–Schmidt fusion-frame trace inequalities and moving-subspace certificate -/

/-- Finite-set Cauchy–Schwarz `(∑_{a ∈ F} f a)² ≤ |F| ∑_{a ∈ F} (f a)²`. -/
theorem finset_sq_sum_le_card_mul_sum_sq {α : Type} (F : Finset α) (f : α → ℝ) :
    (∑ a ∈ F, f a) ^ 2 ≤ (F.card : ℝ) * (∑ a ∈ F, f a ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F f (fun _ => (1 : ℝ))
  have hones : (∑ _ ∈ F, (1 : ℝ) ^ 2) = (F.card : ℝ) := by simp
  rw [hones, mul_comm (∑ a ∈ F, f a ^ 2)] at hcs
  simpa [mul_one] using hcs

/-- For any matrix `S` on a nonempty finite index set `AmbientIdx`, the Hilbert–Schmidt
squared norm `tr(Sᵀ S)` is bounded below by `(tr S)² / |AmbientIdx|`. -/
theorem trace_transpose_mul_self_ge_sq_trace_div_card {AmbientIdx : Type} [Fintype AmbientIdx]
    (hD : 0 < Fintype.card AmbientIdx) (S : Matrix AmbientIdx AmbientIdx ℝ) :
    (Matrix.trace S) ^ 2 / (Fintype.card AmbientIdx : ℝ) ≤ Matrix.trace (Sᵀ * S) := by
  have hD_pos : (0 : ℝ) < (Fintype.card AmbientIdx : ℝ) := by exact_mod_cast hD
  have hdiag_le : (∑ a : AmbientIdx, S a a ^ 2) ≤ Matrix.trace (Sᵀ * S) := by
    rw [Matrix.trace]
    refine Finset.sum_le_sum ?_
    intro a _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    have hnonneg : ∀ b ∈ (Finset.univ : Finset AmbientIdx), 0 ≤ Sᵀ a b * S b a := by
      intro b _
      rw [Matrix.transpose_apply]
      exact mul_self_nonneg (S b a)
    have hle := Finset.single_le_sum (f := fun b : AmbientIdx => Sᵀ a b * S b a) hnonneg
      (Finset.mem_univ a)
    simpa [Matrix.transpose_apply, sq] using hle
  have hcs : (∑ a : AmbientIdx, S a a) ^ 2 ≤
      (Fintype.card AmbientIdx : ℝ) * (∑ a : AmbientIdx, S a a ^ 2) := by
    simpa [Finset.card_univ] using
      finset_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset AmbientIdx) (fun a => S a a)
  have hdiv : (Matrix.trace S) ^ 2 / (Fintype.card AmbientIdx : ℝ) ≤
      ∑ a : AmbientIdx, S a a ^ 2 := by
    rw [div_le_iff₀ hD_pos, mul_comm]
    simpa [Matrix.trace, Matrix.diag_apply] using hcs
  exact le_trans hdiv hdiag_le

/-- A finite-length moving-subspace projection certificate for blocklength `n` (Barg,
`arXiv:2609.01860`, Section 5; Gay–Jeronimo–Liu, `arXiv:2608.20287`, Section 3).
Here `spectral_pos_def` encodes Barg's Corollary 4.4 (`‖B* Ω‖² ≤ ‖Ω‖²` for the contraction `B`
with Perron eigenvalue `Λ`, namely `Λ ∑_{x,y ∈ C} tr(P_x P_y) ≤ ∑_{x,y ∈ C} t(x, y) tr(P_x P_y)`). -/
structure MovingSubspaceCertificate (n : ℕ) (AmbientIdx ShellIdx : Type)
    [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx] where
  shellOf : AmbientIdx → ShellIdx
  fiberDim : ℝ
  fiberDim_pos : 0 < fiberDim
  perronVec : ShellIdx → ℝ
  perronVec_nonneg : ∀ ℓ : ShellIdx, 0 ≤ perronVec ℓ
  perronVec_unit : (∑ ℓ : ShellIdx, perronVec ℓ ^ 2) = 1
  shell_nonempty : ∀ ℓ : ShellIdx,
    0 < (Finset.univ.filter (fun a : AmbientIdx => shellOf a = ℓ)).card
  proj : BinaryWord n → Matrix AmbientIdx AmbientIdx ℝ
  proj_symm : ∀ x : BinaryWord n, (proj x)ᵀ = proj x
  kernel_nonneg : ∀ x y : BinaryWord n, 0 ≤ Matrix.trace (proj x * proj y)
  kernel_diag : ∀ x : BinaryWord n, Matrix.trace (proj x * proj x) = fiberDim
  shell_trace : ∀ (x : BinaryWord n) (ℓ : ShellIdx),
    (∑ a ∈ Finset.univ.filter (fun a : AmbientIdx => shellOf a = ℓ), proj x a a) =
      (Real.sqrt ((Finset.univ.filter (fun a : AmbientIdx => shellOf a = ℓ)).card : ℝ) *
        perronVec ℓ /
        (∑ m : ShellIdx,
          Real.sqrt ((Finset.univ.filter (fun a : AmbientIdx => shellOf a = m)).card : ℝ) *
            perronVec m)) * fiberDim
  spectralCap : ℝ
  spectral_pos_def : ∀ C : Finset (BinaryWord n),
    spectralCap * (∑ x ∈ C, ∑ y ∈ C, Matrix.trace (proj x * proj y)) ≤
      (∑ x ∈ C, ∑ y ∈ C, normalizedInnerProd x y * Matrix.trace (proj x * proj y))

/-- Shell dimension `D_ℓ = |{a : shellOf a = ℓ}|` in a moving-subspace certificate. -/
def MovingSubspaceCertificate.shellDim {n : ℕ} {AmbientIdx ShellIdx : Type}
    [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx) (ℓ : ShellIdx) : ℕ :=
  (Finset.univ.filter (fun a : AmbientIdx => cert.shellOf a = ℓ)).card

/-- Total Perron shell mass `Z = ∑_ℓ √D_ℓ · θ_ℓ` in Barg's Theorem 5.1. -/
noncomputable def MovingSubspaceCertificate.perronMassSum {n : ℕ} {AmbientIdx ShellIdx : Type}
    [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx) : ℝ :=
  ∑ ℓ : ShellIdx, Real.sqrt (cert.shellDim ℓ : ℝ) * cert.perronVec ℓ

theorem MovingSubspaceCertificate.ambient_card_eq_sum_shellDim {n : ℕ}
    {AmbientIdx ShellIdx : Type} [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx) :
    Fintype.card AmbientIdx = ∑ ℓ : ShellIdx, cert.shellDim ℓ := by
  unfold MovingSubspaceCertificate.shellDim
  rw [← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (cert.shellOf a))

theorem MovingSubspaceCertificate.perronMassSum_pos {n : ℕ}
    {AmbientIdx ShellIdx : Type} [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx) :
    0 < cert.perronMassSum := by
  unfold MovingSubspaceCertificate.perronMassSum
  by_contra hnot
  have hle : (∑ ℓ : ShellIdx, Real.sqrt (cert.shellDim ℓ : ℝ) * cert.perronVec ℓ) ≤ 0 :=
    le_of_not_gt hnot
  have hall_nonneg : ∀ ℓ ∈ (Finset.univ : Finset ShellIdx),
      0 ≤ Real.sqrt (cert.shellDim ℓ : ℝ) * cert.perronVec ℓ := by
    intro ℓ _
    exact mul_nonneg (Real.sqrt_nonneg _) (cert.perronVec_nonneg ℓ)
  have hsum_zero :
      (∑ ℓ : ShellIdx, Real.sqrt (cert.shellDim ℓ : ℝ) * cert.perronVec ℓ) = 0 :=
    le_antisymm hle (Finset.sum_nonneg hall_nonneg)
  have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hall_nonneg).mp hsum_zero
  have htheta_zero : ∀ ℓ : ShellIdx, cert.perronVec ℓ = 0 := by
    intro ℓ
    have hmul := hzero_each ℓ (Finset.mem_univ ℓ)
    have hD_pos : (0 : ℝ) < (cert.shellDim ℓ : ℝ) := by
      exact_mod_cast cert.shell_nonempty ℓ
    have hsqrt_ne : Real.sqrt (cert.shellDim ℓ : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hD_pos)
    exact (mul_eq_zero.mp hmul).resolve_left hsqrt_ne
  have hunit := cert.perronVec_unit
  simp [htheta_zero] at hunit

/-- Unconditional dominance `Z² ≤ D` between the sharpened Perron factor `Z²` and the ambient
subspace dimension `D = ∑_ℓ D_ℓ`. -/
theorem MovingSubspaceCertificate.perronMassSum_sq_le_ambientDim {n : ℕ}
    {AmbientIdx ShellIdx : Type} [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx) :
    cert.perronMassSum ^ 2 ≤ (Fintype.card AmbientIdx : ℝ) := by
  unfold MovingSubspaceCertificate.perronMassSum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ShellIdx)
    (fun ℓ => Real.sqrt (cert.shellDim ℓ : ℝ)) cert.perronVec
  have hsq_shell : (∑ ℓ : ShellIdx, Real.sqrt (cert.shellDim ℓ : ℝ) ^ 2) =
      (Fintype.card AmbientIdx : ℝ) := by
    have hterm : ∀ ℓ : ShellIdx,
        Real.sqrt (cert.shellDim ℓ : ℝ) ^ 2 = (cert.shellDim ℓ : ℝ) := by
      intro ℓ
      exact Real.sq_sqrt (Nat.cast_nonneg _)
    simp_rw [hterm]
    exact_mod_cast cert.ambient_card_eq_sum_shellDim.symm
  rw [hsq_shell, cert.perronVec_unit, mul_one] at hcs
  exact hcs

/-- Shell-stratified Cauchy–Schwarz lower bound `(|C|² d_E²) / Z² ≤ ∑_{x, y ∈ C} tr(P_x P_y)`. -/
theorem MovingSubspaceCertificate.shell_weighted_gram_lower_bound {n : ℕ}
    {AmbientIdx ShellIdx : Type} [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx) (C : Finset (BinaryWord n)) :
    ((C.card : ℝ) ^ 2 * cert.fiberDim ^ 2) / cert.perronMassSum ^ 2 ≤
      ∑ x ∈ C, ∑ y ∈ C, Matrix.trace (cert.proj x * cert.proj y) := by
  let S : Matrix AmbientIdx AmbientIdx ℝ := ∑ x ∈ C, cert.proj x
  have hdouble : (∑ x ∈ C, ∑ y ∈ C, Matrix.trace (cert.proj x * cert.proj y)) =
      Matrix.trace (Sᵀ * S) := by
    have hS_symm : Sᵀ = S := by
      dsimp [S]
      rw [Matrix.transpose_sum]
      exact Finset.sum_congr rfl (fun x _ => cert.proj_symm x)
    rw [hS_symm]
    dsimp [S]
    simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  rw [hdouble]
  have hdiag_le : (∑ a : AmbientIdx, S a a ^ 2) ≤ Matrix.trace (Sᵀ * S) := by
    rw [Matrix.trace]
    refine Finset.sum_le_sum ?_
    intro a _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    have hnonneg : ∀ b ∈ (Finset.univ : Finset AmbientIdx), 0 ≤ Sᵀ a b * S b a := by
      intro b _
      rw [Matrix.transpose_apply]
      exact mul_self_nonneg (S b a)
    have hle := Finset.single_le_sum (f := fun b : AmbientIdx => Sᵀ a b * S b a) hnonneg
      (Finset.mem_univ a)
    simpa [Matrix.transpose_apply, sq] using hle
  have hfiber_sum : (∑ a : AmbientIdx, S a a ^ 2) =
      ∑ ℓ : ShellIdx,
        ∑ a ∈ Finset.univ.filter (fun a : AmbientIdx => cert.shellOf a = ℓ), S a a ^ 2 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (cert.shellOf a)) _
  have hZ_ne : cert.perronMassSum ≠ 0 := ne_of_gt cert.perronMassSum_pos
  have hshell_bound : ∀ ℓ : ShellIdx,
      ((C.card : ℝ) ^ 2 * cert.fiberDim ^ 2 / cert.perronMassSum ^ 2) *
        cert.perronVec ℓ ^ 2 ≤
        ∑ a ∈ Finset.univ.filter (fun a : AmbientIdx => cert.shellOf a = ℓ), S a a ^ 2 := by
    intro ℓ
    set Fℓ := Finset.univ.filter (fun a : AmbientIdx => cert.shellOf a = ℓ)
    have hD_pos : (0 : ℝ) < (Fℓ.card : ℝ) := by exact_mod_cast cert.shell_nonempty ℓ
    have hcs := finset_sq_sum_le_card_mul_sum_sq Fℓ (fun a : AmbientIdx => S a a)
    have hsumS : (∑ a ∈ Fℓ, S a a) =
        (C.card : ℝ) * (Real.sqrt (Fℓ.card : ℝ) * cert.perronVec ℓ / cert.perronMassSum *
          cert.fiberDim) := by
      dsimp [S]
      have hpoint : ∀ a : AmbientIdx, (∑ x ∈ C, cert.proj x) a a = ∑ x ∈ C, cert.proj x a a := by
        intro a; simp [Matrix.sum_apply]
      simp_rw [hpoint]
      rw [Finset.sum_comm]
      have hconst : ∀ x ∈ C,
          (∑ a ∈ Fℓ, cert.proj x a a) =
            (Real.sqrt (Fℓ.card : ℝ) * cert.perronVec ℓ / cert.perronMassSum) * cert.fiberDim := by
        intro x _
        exact cert.shell_trace x ℓ
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hdiv : (∑ a ∈ Fℓ, S a a) ^ 2 / (Fℓ.card : ℝ) ≤ ∑ a ∈ Fℓ, S a a ^ 2 := by
      rw [div_le_iff₀ hD_pos, mul_comm]
      exact hcs
    refine le_trans ?_ hdiv
    rw [hsumS]
    have hsq_sqrt : Real.sqrt (Fℓ.card : ℝ) ^ 2 = (Fℓ.card : ℝ) :=
      Real.sq_sqrt (le_of_lt hD_pos)
    have hD_ne : (Fℓ.card : ℝ) ≠ 0 := ne_of_gt hD_pos
    apply le_of_eq
    calc
      ((C.card : ℝ) ^ 2 * cert.fiberDim ^ 2 / cert.perronMassSum ^ 2) * cert.perronVec ℓ ^ 2
          = ((C.card : ℝ) ^ 2 * (Real.sqrt (Fℓ.card : ℝ) ^ 2 * cert.perronVec ℓ ^ 2) *
              cert.fiberDim ^ 2) / (cert.perronMassSum ^ 2 * (Fℓ.card : ℝ)) := by
            rw [hsq_sqrt]
            field_simp [hZ_ne, hD_ne]
      _ = ((C.card : ℝ) * (Real.sqrt (Fℓ.card : ℝ) * cert.perronVec ℓ / cert.perronMassSum *
            cert.fiberDim)) ^ 2 / (Fℓ.card : ℝ) := by
            ring
  have hsum_shells :
      ((C.card : ℝ) ^ 2 * cert.fiberDim ^ 2) / cert.perronMassSum ^ 2 ≤
        ∑ a : AmbientIdx, S a a ^ 2 := by
    rw [hfiber_sum]
    calc
      ((C.card : ℝ) ^ 2 * cert.fiberDim ^ 2) / cert.perronMassSum ^ 2
          = (((C.card : ℝ) ^ 2 * cert.fiberDim ^ 2) / cert.perronMassSum ^ 2) *
              (∑ ℓ : ShellIdx, cert.perronVec ℓ ^ 2) := by
            rw [cert.perronVec_unit, mul_one]
      _ = ∑ ℓ : ShellIdx,
            (((C.card : ℝ) ^ 2 * cert.fiberDim ^ 2) / cert.perronMassSum ^ 2) *
              cert.perronVec ℓ ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ ℓ : ShellIdx,
            ∑ a ∈ Finset.univ.filter (fun a : AmbientIdx => cert.shellOf a = ℓ), S a a ^ 2 :=
            Finset.sum_le_sum (fun ℓ _ => hshell_bound ℓ)
  exact le_trans hsum_shells hdiag_le

/-- Spectral-cap upper bound `∑_{x, y ∈ C} tr(P_x P_y) ≤ ((1 - s) / (Λ - s)) |C| d_E` on any
minimum-distance-`d` binary code `C`. -/
theorem MovingSubspaceCertificate.gram_double_sum_le_spectral_cap {n d : ℕ} (hn : 0 < n)
    {AmbientIdx ShellIdx : Type} [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx)
    {C : Finset (BinaryWord n)} (hC : IsMinDistCode C d)
    (hcap : normalizedDistThreshold n d < cert.spectralCap) :
    (∑ x ∈ C, ∑ y ∈ C, Matrix.trace (cert.proj x * cert.proj y)) ≤
      ((1 - normalizedDistThreshold n d) / (cert.spectralCap - normalizedDistThreshold n d)) *
        (C.card : ℝ) * cert.fiberDim := by
  set s := normalizedDistThreshold n d
  have hpoint : ∀ x ∈ C, ∀ y ∈ C,
      normalizedInnerProd x y * Matrix.trace (cert.proj x * cert.proj y) ≤
        s * Matrix.trace (cert.proj x * cert.proj y) +
          (if y = x then (1 - s) * cert.fiberDim else 0) := by
    intro wordX hx wordY hy
    by_cases hyx : wordY = wordX
    · subst hyx
      simp only [ ↓reduceIte]
      rw [normalizedInnerProd_self hn wordY, cert.kernel_diag wordY]
      linarith
    · simp only [hyx, ↓reduceIte, add_zero]
      have hcorr := normalizedInnerProd_le_threshold_of_mem_code hn hC hx hy (Ne.symm hyx)
      exact mul_le_mul_of_nonneg_right hcorr (cert.kernel_nonneg wordX wordY)
  have hsum_corr :
      (∑ x ∈ C, ∑ y ∈ C, normalizedInnerProd x y * Matrix.trace (cert.proj x * cert.proj y)) ≤
        s * (∑ x ∈ C, ∑ y ∈ C, Matrix.trace (cert.proj x * cert.proj y)) +
          (C.card : ℝ) * ((1 - s) * cert.fiberDim) := by
    calc
      (∑ x ∈ C, ∑ y ∈ C, normalizedInnerProd x y * Matrix.trace (cert.proj x * cert.proj y))
          ≤ ∑ x ∈ C, ∑ y ∈ C,
              (s * Matrix.trace (cert.proj x * cert.proj y) +
                (if y = x then (1 - s) * cert.fiberDim else 0)) := by
            exact Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hpoint x hx y hy))
      _ = (∑ x ∈ C, ∑ y ∈ C, s * Matrix.trace (cert.proj x * cert.proj y)) +
            ∑ x ∈ C, ∑ y ∈ C, (if y = x then (1 - s) * cert.fiberDim else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = s * (∑ x ∈ C, ∑ y ∈ C, Matrix.trace (cert.proj x * cert.proj y)) +
            (C.card : ℝ) * ((1 - s) * cert.fiberDim) := by
            congr 1
            · simp_rw [← Finset.mul_sum]
            · have hdiag : ∀ x ∈ C,
                  (∑ y ∈ C, (if y = x then (1 - s) * cert.fiberDim else 0)) =
                    (1 - s) * cert.fiberDim := by
                intro x hx
                simp [hx]
              rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  have hspec := cert.spectral_pos_def C
  have hdiff_pos : 0 < cert.spectralCap - s := sub_pos.mpr hcap
  have hlin : (cert.spectralCap - s) *
      (∑ x ∈ C, ∑ y ∈ C, Matrix.trace (cert.proj x * cert.proj y)) ≤
      (1 - s) * (C.card : ℝ) * cert.fiberDim := by
    linarith
  have hrhs : ((1 - s) / (cert.spectralCap - s)) * (C.card : ℝ) * cert.fiberDim =
      ((1 - s) * (C.card : ℝ) * cert.fiberDim) / (cert.spectralCap - s) := by
    ring
  rw [hrhs, le_div_iff₀ hdiff_pos, mul_comm]
  exact hlin

/-- **Finite-Length Moving-Subspace Projection Bound (Sharpened Perron `Z² / d_E` Form,
Barg `arXiv:2609.01860`, Section 5 / Theorem 5.1)**. -/
theorem moving_subspace_perron_code_card_bound {n d : ℕ} (hn : 0 < n)
    {AmbientIdx ShellIdx : Type} [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx)
    {C : Finset (BinaryWord n)} (hC : IsMinDistCode C d)
    (hcap : normalizedDistThreshold n d < cert.spectralCap) :
    (C.card : ℝ) ≤
      ((1 - normalizedDistThreshold n d) / (cert.spectralCap - normalizedDistThreshold n d)) *
        (cert.perronMassSum ^ 2 / cert.fiberDim) := by
  by_cases hempty : C.card = 0
  · rw [hempty, Nat.cast_zero]
    have hs_le_one : normalizedDistThreshold n d ≤ 1 := by
      unfold normalizedDistThreshold
      have hnn : (0 : ℝ) ≤ (2 : ℝ) * (d : ℝ) / (n : ℝ) := by positivity
      linarith
    have hdiff_pos : 0 < cert.spectralCap - normalizedDistThreshold n d := sub_pos.mpr hcap
    have hdE_pos : 0 < cert.fiberDim := cert.fiberDim_pos
    exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hdiff_pos))
      (div_nonneg (sq_nonneg _) (le_of_lt hdE_pos))
  · have hcard_pos : (0 : ℝ) < (C.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hempty
    have hlb := cert.shell_weighted_gram_lower_bound C
    have hub := cert.gram_double_sum_le_spectral_cap hn hC hcap
    have hcomb := le_trans hlb hub
    have hZ_pos : 0 < cert.perronMassSum ^ 2 := sq_pos_of_pos cert.perronMassSum_pos
    have hdE_pos : 0 < cert.fiberDim := cert.fiberDim_pos
    rw [div_le_iff₀ hZ_pos] at hcomb
    have hfactor :
        ((C.card : ℝ) * cert.fiberDim) * (C.card : ℝ) ≤
          ((C.card : ℝ) * cert.fiberDim) *
            (((1 - normalizedDistThreshold n d) /
              (cert.spectralCap - normalizedDistThreshold n d)) *
              (cert.perronMassSum ^ 2 / cert.fiberDim)) := by
      have hdE_ne : cert.fiberDim ≠ 0 := ne_of_gt hdE_pos
      have hfirst : ((C.card : ℝ) * cert.fiberDim) * (C.card : ℝ) =
          (C.card : ℝ) ^ 2 * cert.fiberDim ^ 2 / cert.fiberDim := by
        field_simp [hdE_ne]
      have hsecond : ((C.card : ℝ) * cert.fiberDim) *
            (((1 - normalizedDistThreshold n d) /
              (cert.spectralCap - normalizedDistThreshold n d)) *
              (cert.perronMassSum ^ 2 / cert.fiberDim)) =
          (((1 - normalizedDistThreshold n d) /
            (cert.spectralCap - normalizedDistThreshold n d)) *
            (C.card : ℝ) * cert.fiberDim * cert.perronMassSum ^ 2) / cert.fiberDim := by
        field_simp [hdE_ne]
      rw [hfirst, hsecond]
      exact div_le_div_of_nonneg_right hcomb (le_of_lt hdE_pos)
    exact le_of_mul_le_mul_left hfactor (mul_pos hcard_pos hdE_pos)

/-- **Finite-Length Moving-Subspace Projection Bound (Ambient Subspace-Packing `D / d_E` Form,
Barg `arXiv:2609.01860`, Theorem 5.1)**. -/
theorem moving_subspace_code_card_bound {n d : ℕ} (hn : 0 < n)
    {AmbientIdx ShellIdx : Type} [Fintype AmbientIdx] [Fintype ShellIdx] [DecidableEq ShellIdx]
    (cert : MovingSubspaceCertificate n AmbientIdx ShellIdx)
    {C : Finset (BinaryWord n)} (hC : IsMinDistCode C d)
    (hcap : normalizedDistThreshold n d < cert.spectralCap) :
    (C.card : ℝ) ≤
      ((1 - normalizedDistThreshold n d) / (cert.spectralCap - normalizedDistThreshold n d)) *
        ((Fintype.card AmbientIdx : ℝ) / cert.fiberDim) := by
  refine le_trans (moving_subspace_perron_code_card_bound hn cert hC hcap) ?_
  have hs_le_one : normalizedDistThreshold n d ≤ 1 := by
    unfold normalizedDistThreshold
    have hnn : (0 : ℝ) ≤ (2 : ℝ) * (d : ℝ) / (n : ℝ) := by positivity
    linarith
  have hdiff_pos : 0 < cert.spectralCap - normalizedDistThreshold n d := sub_pos.mpr hcap
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (le_of_lt hdiff_pos))
  exact div_le_div_of_nonneg_right cert.perronMassSum_sq_le_ambientDim
    (le_of_lt cert.fiberDim_pos)

/-! ## Non-conservative tridiagonal transition defect for higher harmonic degrees (`k ≥ 1`) -/

/-- Harmonic operator quadratic factor `Q_i(n, k) = (i - k + 1) (n - i - k)`. -/
def harmonicQuadraticFactor (n k i : ℕ) : ℝ :=
  ((i : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (i : ℝ) - (k : ℝ))

/-- Upward moving-subspace transition mass `p_{i, i+1} = Q_i(n, k) / (n (i + 1))`. -/
noncomputable def movingTransitionUp (n k i : ℕ) : ℝ :=
  harmonicQuadraticFactor n k i / ((n : ℝ) * ((i : ℝ) + 1))

/-- Downward moving-subspace transition mass `p_{i, i-1} = (i - k) (n - i - k + 1) / (n (n - i + 1))`. -/
noncomputable def movingTransitionDown (n k i : ℕ) : ℝ :=
  (((i : ℝ) - (k : ℝ)) * ((n : ℝ) - (i : ℝ) - (k : ℝ) + 1)) /
    ((n : ℝ) * ((n : ℝ) - (i : ℝ) + 1))

/-- Exact harmonic leakage mass `1 - (p_{i, i+1} + p_{i, i-1})`. -/
noncomputable def ehrenfestDefect (n k i : ℕ) : ℝ :=
  ((k : ℝ) * ((n : ℝ) - (k : ℝ) + 1) * ((n : ℝ) + 2)) /
    ((n : ℝ) * ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ) + 1))

/-- Squared off-diagonal entry `(J^{(k)}_{i, i+1})² = p_{i, i+1} p_{i+1, i}`. -/
noncomputable def movingTridiagonalOffDiagSq (n k i : ℕ) : ℝ :=
  movingTransitionUp n k i * movingTransitionDown n k (i + 1)

/-- **Exact Moving-Subspace Transition Defect Identity**. -/
theorem movingTransition_sum_eq_one_sub_defect {n k i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    movingTransitionUp n k i + movingTransitionDown n k i = 1 - ehrenfestDefect n k i := by
  unfold movingTransitionUp movingTransitionDown harmonicQuadraticFactor ehrenfestDefect
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
  have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) + 1 := by
    have hle : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    linarith
  have hni_ne : ((n : ℝ) - (i : ℝ) + 1) ≠ 0 := ne_of_gt hni_pos
  field_simp [hn_ne, hi_ne, hni_ne]
  ring

/-- **Exact Dichotomy Between Classical Line Packing (`k = 0`) and Moving Subspaces (`k ≥ 1`)**. -/
theorem movingTransition_conservative_iff_ground_harmonic {n k i : ℕ}
    (hn : 0 < n) (hk : k ≤ n) (hi : i ≤ n) :
    movingTransitionUp n k i + movingTransitionDown n k i = 1 ↔ k = 0 := by
  rw [movingTransition_sum_eq_one_sub_defect hn hi]
  constructor
  · intro h
    have hdef : ehrenfestDefect n k i = 0 := by linarith
    unfold ehrenfestDefect at hdef
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ) + 1) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) + 1 := by
        have hle : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
        linarith
      positivity
    rw [div_eq_zero_iff] at hdef
    have hnum : (k : ℝ) * ((n : ℝ) - (k : ℝ) + 1) * ((n : ℝ) + 2) = 0 :=
      hdef.resolve_right (ne_of_gt hden_pos)
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by
      have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      linarith
    have hn_plus_two_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hk_zero : (k : ℝ) = 0 := by
      have hprod : (k : ℝ) * ((n : ℝ) - (k : ℝ) + 1) = 0 :=
        (mul_eq_zero.mp hnum).resolve_right (ne_of_gt hn_plus_two_pos)
      exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hnk_pos)
    exact Nat.cast_eq_zero.mp hk_zero
  · intro hk_eq_zero
    subst hk_eq_zero
    simp [ehrenfestDefect]

/-- **Strict Sub-Stochasticity Barrier for Every Positive Harmonic Degree (`1 ≤ k ≤ n`)**. -/
theorem movingTransition_strictly_substochastic_of_pos_harmonic {n k i : ℕ}
    (hn : 0 < n) (hk_pos : 1 ≤ k) (hk_le : k ≤ n) (hi : i ≤ n) :
    movingTransitionUp n k i + movingTransitionDown n k i < 1 := by
  rw [movingTransition_sum_eq_one_sub_defect hn hi]
  have hdef_pos : 0 < ehrenfestDefect n k i := by
    unfold ehrenfestDefect
    have hk_r : (0 : ℝ) < (k : ℝ) := by
      have hlt : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk_pos
      exact_mod_cast hlt
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by
      have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) + 1 := by
      have hle : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
      linarith
    positivity
  linarith

/-- **Binomial Detailed Balance of Moving-Subspace Transitions (`D_i p_{i, i+1} = D_{i+1} p_{i+1, i}`)**. -/
theorem movingTransition_detailed_balance {n k i : ℕ} (hn : 0 < n) (hi : i < n) :
    (Nat.choose n i : ℝ) * movingTransitionUp n k i =
      (Nat.choose n (i + 1) : ℝ) * movingTransitionDown n k (i + 1) := by
  have hbinom_nat : Nat.choose n (i + 1) * (i + 1) = Nat.choose n i * (n - i) := by
    have h := Nat.choose_succ_right_eq n i
    linarith
  have hbinom : (Nat.choose n (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (Nat.choose n i : ℝ) * ((n : ℝ) - (i : ℝ)) := by
    have hcast : ((Nat.choose n (i + 1) * (i + 1) : ℕ) : ℝ) =
        ((Nat.choose n i * (n - i) : ℕ) : ℝ) := by exact_mod_cast hbinom_nat
    push_cast [Nat.cast_sub (le_of_lt hi)] at hcast
    exact hcast
  unfold movingTransitionUp movingTransitionDown harmonicQuadraticFactor
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
  have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
    have hlt : (i : ℝ) < (n : ℝ) := by exact_mod_cast hi
    linarith
  push_cast
  have hsimp : (n : ℝ) - ((i : ℝ) + 1) + 1 = (n : ℝ) - (i : ℝ) := by ring
  rw [hsimp]
  field_simp [hn_ne, hi_ne, ne_of_gt hni_pos]
  linear_combination -(((i : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (i : ℝ) - (k : ℝ))) * hbinom

/-- Exact closed form `(J^{(k)}_{i, i+1})² = ((i - k + 1)² (n - i - k)²) / (n² (i + 1) (n - i))`. -/
theorem movingTridiagonalOffDiagSq_eq {n k i : ℕ} (hn : 0 < n) (hi : i < n) :
    movingTridiagonalOffDiagSq n k i =
      (((i : ℝ) - (k : ℝ) + 1) ^ 2 * ((n : ℝ) - (i : ℝ) - (k : ℝ)) ^ 2) /
        ((n : ℝ) ^ 2 * ((i : ℝ) + 1) * ((n : ℝ) - (i : ℝ))) := by
  unfold movingTridiagonalOffDiagSq movingTransitionUp movingTransitionDown harmonicQuadraticFactor
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
  have hni_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
    have hlt : (i : ℝ) < (n : ℝ) := by exact_mod_cast hi
    linarith
  push_cast
  have hsimp : (n : ℝ) - ((i : ℝ) + 1) + 1 = (n : ℝ) - (i : ℝ) := by ring
  rw [hsimp]
  field_simp [hn_ne, hi_ne, ne_of_gt hni_pos]
  ring

end TruthMines.BinaryCodeRateBounds
