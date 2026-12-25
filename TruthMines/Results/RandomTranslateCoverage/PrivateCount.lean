module

public import TruthMines.Results.RandomTranslateCoverage.Encoding
public import TruthMines.Results.RandomTranslateCoverage.ListCount
public import TruthMines.Results.RandomTranslateCoverage.Net
import Mathlib.Tactic.Linarith

/-!
# A quantitative bound on all shift sets with private surplus

Only scalar inequalities enter the scale conditions. The samples, finite nets
and lists are constructed in the proof, uniformly for each regular prefix
and each weight.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real

/-- Sufficient numerical conditions at one thinning scale. The retention
probability is 1/D. The sample has size at most m and its list at most M. -/
def ScaleBudget (N : ℕ) (k L J A T c m M : ℝ) : Prop :=
  ∃ (D : ℕ) (r d : ℝ), 0 < D ∧ 0 < r ∧ 0 < d ∧
    let t := 1 / (D : ℝ)
    t ≤ 1 / 2 ∧ 2 * t * T ≤ m ∧
    r / 2 ≤ 2 * T * c ∧ 4 * r ≤ (1 / (2 * L)) ^ (1 / t) ∧
    4 * T * exp (-(r ^ 2) / (16 * T * c ^ 2)) < 1 / 2 ∧
    (T * J + k * (T * k / N)) / k * d ≤ r ∧
    m + (4 / d + 1) ^ 2 * (A ^ 2 * N / (2 * r * k) ^ 2) ≤ M

variable {N : ℕ} [NeZero N] {k L J A T c : ℝ}

/-- Count every possible candidate B for a fixed exterior observation.
The same numerical bound holds regardless of the choice of W. -/
theorem private_family_count (W : ZMod N → ℝ) (P : Finset (ZMod N))
    (hk : 0 < k) (hP : P.card ≤ k) (hL : 1 ≤ L) (hJ : 0 ≤ J)
    (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hd : DifferenceBound P J)
    (hA : 0 ≤ A) (hf : ∀ j ≠ 0, ‖phaseSum P j‖ ≤ A)
    (hT : 0 < T) (hc : 0 < c) (hs : (2 * J + k * (2 * k / N)) / k ≤ c)
    (n : ℕ) (M m w : ℕ → ℝ) (hM : (N : ℝ) ≤ M 0) (hm : T ≤ m n)
    (hw : ∀ i ≤ n, 0 ≤ w i)
    (hstage : ∀ i < n, ScaleBudget N k L J A T c (m i) (M (i + 1)))
    (F : Finset (Finset (ZMod N))) (hF : ∀ B ∈ F, B.card ≤ T ∧ PrivateSurplus W P B (k / L)) :
    (F.card : ℝ) ≤ exp (∑ i ∈ range (n + 1), (w i * m i + M i * exp (-w i))) := by
  classical
  refine multiscale_count F n M m w (by simpa [ZMod.card] using hM) hw ?_
    (fun B hB => (hF B hB).1.trans hm)
  intro i hi
  obtain ⟨D, r, d, hD, hr, hd', ht', hsize, hr', hsig, htail, hmesh, hlist⟩ := hstage i hi
  obtain ⟨net, hcard, hz, hnet⟩ := disc_net hd'
  let _ : NeZero D := ⟨hD.ne'⟩
  let R : Finset (Fin D) := {0}
  have hR : R.card / (Fintype.card (Fin D) : ℝ) = 1 / (D : ℝ) := by simp [R]
  refine ⟨fun S => S ∪ candidates W P S net k (2 * r), ?_, ?_⟩
  · intro S hS
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add]
    apply le_trans _ hlist
    apply add_le_add hS
    apply (candidates_card W P S net hk (by positivity : 0 < 2 * r) hW hz hA hf).trans
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  · intro B hB
    obtain ⟨hBT, hpriv⟩ := hF B hB
    obtain ⟨S, hsub, hsmall, hcov⟩ := exists_encoding_sample W P net R hk hP hL hJ hW hd
      hT hc (le_trans (by gcongr) hs) hR (by positivity) ht' hr hr' hsig htail hnet
      hd'.le (le_trans (by gcongr) hmesh) B hBT hpriv
    exact ⟨S, hsub, hsmall.trans hsize, hcov⟩

end TruthMines.Results.RandomTranslateCoverage
