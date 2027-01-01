/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DressedFluxSpectralCluster

/-! # Exact near-N trace defect from the true summable spectrum

This is the last estimate of Lemma 3. It bounds the actual ratio of the
second and fourth traces, not just the first subleading mode.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open scoped BigOperators Topology Classical

/-- The explicit logarithmic higher-power trace bound in the source. -/
def clusterTraceBound (N : ℕ) (μ : ℝ) : ℝ :=
  2*Real.log (1 + (clusterRadius μ)^2/4/((N:ℝ)-μ-(clusterRadius μ)^2/4))

theorem largeModeTrace_bound {I : Type*} (t : I → ℝ) {N : ℕ} {μ : ℝ}
    (hN : 0 < N) (ht : Summable t) (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1)
    (hμ : 0 ≤ μ) (hμ' : μ < 1/4)
    (hmass : (∑' i, t i) ≤ N) (hp : (N:ℝ)-μ ≤ ∑' i, t i^2) :
    2*Real.log ((∑' i, t i^2)/(N:ℝ)) -
      Real.log ((∑' i, t i^4)/(N:ℝ)) ≤ clusterTraceBound N μ := by
  obtain ⟨C⟩ := largeModeCluster t N ht h0 h1 hμ hμ' hmass hp
  let τ := clusterRadius μ
  let S := C.large
  let R : ℝ := ∑' i : {i // i ∉ S}, t i
  let X := ∑ i ∈ S, t i^2
  let Y := ∑' i : {i // i ∉ S}, t i^2
  let P2 := ∑' i, t i^2
  let P4 := ∑' i, t i^4
  let F := ∑ i ∈ S, t i^4
  let B := (N:ℝ)-μ-τ^2/4
  let A := τ^2/4
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ⟨hτ0,hτ1,_⟩ := clusterRadius_bounds hμ hμ'
  change 0 ≤ τ at hτ0
  change τ < 1/2 at hτ1
  have hR0 : 0 ≤ R := tsum_nonneg (fun i => h0 i)
  have hR : R ≤ τ/2 := C.tail_le
  have h2 := power_summable ht h0 h1 (k:=2) (by decide)
  have h4 := power_summable ht h0 h1 (k:=4) (by decide)
  have hY0 : 0 ≤ Y := tsum_nonneg (fun _ => sq_nonneg _)
  have hY : Y ≤ A := by
    have htS : Summable (fun i : {i // i ∉ S} => t i) := ht.subtype {i | i ∉ S}
    have h2S : Summable (fun i : {i // i ∉ S} => t i^2) := h2.subtype {i | i ∉ S}
    have hpoint (i : {i // i ∉ S}) : t i ≤ R := by
      simpa [R] using htS.sum_le_tsum {i} (fun j _ => h0 j)
    have h := h2S.tsum_le_tsum (fun i : {i // i ∉ S} =>
      show t i^2 ≤ t i*R by rw [sq]; exact mul_le_mul_of_nonneg_left (hpoint i) (h0 i))
      (htS.mul_right R)
    rw [htS.tsum_mul_right] at h
    change Y ≤ R*R at h
    have h' : R^2 ≤ A := by
      dsimp [A]
      nlinarith [mul_nonneg (show 0≤τ/2-R by linarith) (show 0≤τ/2+R by linarith)]
    exact (by simpa [pow_two] using h : Y ≤ R^2).trans h'
  have hsplit : X+Y=P2 := h2.sum_add_tsum_subtype_compl S
  have hBX : B ≤ X := by
    change (N:ℝ)-μ ≤ P2 at hp
    change Y ≤ τ^2/4 at hY
    dsimp [B]
    linarith
  have hB : 0 < B := by
    dsimp [B]
    nlinarith [mul_nonneg hτ0 (show 0 ≤ 1/2-τ by linarith)]
  have hX : 0 < X := hB.trans_le hBX
  have hF : X^2 ≤ (N:ℝ)*F := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => t i^2)
    have hc : S.card = N := C.card_large
    simpa [X,F,← pow_mul,hc] using hcs
  have hF4 : F ≤ P4 := by
    have hs := h4.sum_add_tsum_subtype_compl S
    have hn : 0 ≤ ∑' i : {i // i ∉ S}, t i^4 := tsum_nonneg (fun i => pow_nonneg (h0 i) _)
    change F + (∑' i : {i // i ∉ S}, t i^4) = P4 at hs
    linarith
  have hP4 : 0 < P4 := by
    have hh := hF.trans (mul_le_mul_of_nonneg_left hF4 hN'.le)
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hN'.le h,sq_pos_of_pos hX]
  have hP2 : 0 < P2 := by linarith
  have hratio : P2^2/((N:ℝ)*P4) ≤ (1+A/B)^2 := by
    have hg : X^2 ≤ (N:ℝ)*P4 := hF.trans (mul_le_mul_of_nonneg_left hF4 hN'.le)
    have ha : 0 ≤ A := by dsimp [A]; positivity
    calc
      _ ≤ P2^2/X^2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hX) hg
      _ = (P2/X)^2 := by rw [div_pow]
      _ ≤ (1+A/B)^2 := by
        apply pow_le_pow_left₀ (div_nonneg hP2.le hX.le)
        rw [← hsplit,add_div,div_self hX.ne']
        exact add_le_add_right ((div_le_div_of_nonneg_right hY hX.le).trans
          (div_le_div_of_nonneg_left ha hB hBX)) _
  have hAB : 0 < 1+A/B := by dsimp [A]; positivity
  have hlog := Real.log_le_log (div_pos (sq_pos_of_pos hP2) (mul_pos hN' hP4)) hratio
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_mul hN'.ne' hP4.ne',
    Real.log_pow] at hlog
  unfold clusterTraceBound
  change 2*Real.log (P2/(N:ℝ))-Real.log (P4/(N:ℝ)) ≤ 2*Real.log (1+A/B)
  rw [Real.log_div hP2.ne' hN'.ne',Real.log_div hP4.ne' hN'.ne']
  linarith

end TruthMines.Results.YangMills4DMassGap.DressedFlux
