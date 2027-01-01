/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Vacuum-sector entropy of an actual thermal spectrum

The spectrum is the actual native ThermalTransfer eigenbasis and its
summable power traces; there is no finite-rank approximation. Character
projection is a separate finite orthogonality identity. Identifying
physical twisted Wilson traces with these sector traces is an explicit
hypothesis, not a consequence of the scalar entropy bound.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Classical

private theorem mask_summable {I : Type*} {w : I → ℝ} (hw : Summable w)
    (h0 : ∀ i, 0 ≤ w i) (s : Set I) :
    Summable (fun i => if i ∈ s then w i else 0) := by
  classical
  exact Summable.of_nonneg_of_le (fun i => by split_ifs <;> simp_all)
    (fun i => by split_ifs <;> simp_all) hw

private theorem square_summable_of_summable_nonneg {I : Type*} {w : I → ℝ}
    (hw : Summable w) (h0 : ∀ i, 0 ≤ w i) :
    Summable (fun i => w i ^ 2) := by
  have hle i : w i ≤ ∑' j, w j := le_hasSum hw.hasSum i (fun j _ => h0 j)
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => by rw [sq]; exact mul_le_mul_of_nonneg_left (hle i) (h0 i))
    (hw.mul_right _)

private theorem tsum_sq_le_sq_tsum {I : Type*} {w : I → ℝ}
    (hw : Summable w) (h0 : ∀ i, 0 ≤ w i) :
    (∑' i, w i ^ 2) ≤ (∑' i, w i)^2 := by
  have hle i : w i ≤ ∑' j, w j := le_hasSum hw.hasSum i (fun j _ => h0 j)
  have h := hasSum_le (fun i => show w i ^ 2 ≤ w i * (∑' j, w j) by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hle i) (h0 i))
    (square_summable_of_summable_nonneg hw h0).hasSum (hw.hasSum.mul_right _)
  simpa [pow_two] using h

/-- Conditional purity of a summable probability spectrum. The subset must
contain an actual maximal-probability mode. -/
theorem conditional_purity_of_top {I : Type*} (w : I → ℝ)
    (hw : HasSum w 1) (h0 : ∀ i, 0 ≤ w i) (s : Set I)
    (i₀ : I) (hi : i₀ ∈ s) (htop : ∀ i, w i ≤ w i₀)
    (hq : (1/2:ℝ) ≤ ∑' i, w i^2) :
    let P := ∑' i, if i ∈ s then w i else 0
    let Q := ∑' i, w i^2
    let R := ∑' i, if i ∈ s then w i^2 else 0
    0 < P ∧ Q ≤ R/P^2 ∧ R/P^2 ≤ 1 := by
  classical
  let g : I → ℝ := fun i => if i ∈ s then w i else 0
  let b : I → ℝ := fun i => if i ∈ s then 0 else w i
  have hg : Summable g := mask_summable hw.summable h0 s
  have hb : Summable b := by simpa [b,Set.mem_compl_iff] using mask_summable hw.summable h0 sᶜ
  have hg0 (i : I) : 0 ≤ g i := by dsimp [g]; split_ifs <;> simp_all
  have hb0 (i : I) : 0 ≤ b i := by dsimp [b]; split_ifs <;> simp_all
  let P := ∑' i, g i
  let B := ∑' i, b i
  let R := ∑' i, g i ^ 2
  let S := ∑' i, b i ^ 2
  let Q := ∑' i, w i ^ 2
  have hP : P+B=1 := by
    rw [← hw.tsum_eq, ← hg.tsum_add hb]
    apply tsum_congr
    intro i
    by_cases h : i ∈ s <;> simp [g,b,h]
  have hQ : R+S=Q := by
    rw [← (square_summable_of_summable_nonneg hg hg0).tsum_add
      (square_summable_of_summable_nonneg hb hb0)]
    apply tsum_congr
    intro i
    by_cases h : i ∈ s <;> simp [g,b,h]
  have htopQ : Q ≤ w i₀ := by
    have H := hasSum_le (fun i => show w i ^ 2 ≤ w i * w i₀ by
      rw [sq]; exact mul_le_mul_of_nonneg_left (htop i) (h0 i))
      (square_summable_of_summable_nonneg hw.summable h0).hasSum (hw.mul_right (w i₀))
    simpa [Q] using H
  have htopP : w i₀ ≤ P := by
    simpa [g,hi,P] using le_hasSum hg.hasSum i₀ (fun j _ => hg0 j)
  have hQP := htopQ.trans htopP
  have hp : 0 < P := by linarith
  have hb' : 0 ≤ B := tsum_nonneg hb0
  have hp1 : P ≤ 1 := by linarith
  have hS := tsum_sq_le_sq_tsum hb hb0
  have hR := tsum_sq_le_sq_tsum hg hg0
  have h1 : 0 ≤ Q*(1+P)-(1-P) := by
    have hPQ : (1/2:ℝ) ≤ P := hq.trans hQP
    nlinarith [mul_nonneg (show 0 ≤ Q-1/2 by linarith) hp.le]
  have h2 : 0 ≤ (1-P)*(Q*(1+P)-(1-P)) := mul_nonneg (by linarith) h1
  have hlow : Q * P^2 ≤ R := by
    have hs : S ≤ B^2 := hS
    rw [show B = 1-P by linarith] at hs
    nlinarith [hQ,h2]
  have heR : R = ∑' i, if i ∈ s then w i ^ 2 else 0 := by
    apply tsum_congr
    intro i
    by_cases h : i ∈ s <;> simp [g,h]
  change 0 < P ∧ Q ≤ (∑' i, if i ∈ s then w i^2 else 0)/P^2 ∧
      (∑' i, if i ∈ s then w i^2 else 0)/P^2 ≤ 1
  rw [← heR]
  exact ⟨hp,(le_div_iff₀ (sq_pos_of_pos hp)).2 hlow,
    (div_le_iff₀ (sq_pos_of_pos hp)).2 (by simpa only [one_mul] using hR)⟩

section Thermal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : ThermalTransfer H)

/-- Genuine restriction of the power trace to a subset of the eigenbasis. -/
def sectorTrace (s : Set T.Index) (p : ℕ) : ℝ :=
  ∑' i, if i ∈ s then T.value i ^ p else 0

theorem sectorTrace_summable (s : Set T.Index) {p : ℕ} (hp : 0 < p) :
    Summable (fun i => if i ∈ s then T.value i ^ p else 0) :=
  mask_summable (T.summable p hp) (fun i => pow_nonneg (T.nonneg i) _) s

/-- The log reciprocal purity on the actual thermal eigenbasis. -/
def logThermalDefect (p : ℕ) : ℝ :=
  2*Real.log (T.Z p) - Real.log (T.Z (2*p))

def logSectorDefect (s : Set T.Index) (p : ℕ) : ℝ :=
  2*Real.log (sectorTrace T s p) - Real.log (sectorTrace T s (2*p))

/-- The source's 0.0230 seed passes to the vacuum sector of the actual
transfer spectrum, provided the top mode belongs to that sector. -/
theorem vacuum_log_defect_le (s : Set T.Index) {p : ℕ} (hp : 0 < p)
    (i₀ : T.Index) (hi : i₀ ∈ s) (htop : ∀ i, T.value i ≤ T.value i₀)
    (hα : logThermalDefect T p ≤ 23/1000) :
    0 ≤ logSectorDefect T s p ∧ logSectorDefect T s p ≤ logThermalDefect T p ∧
      logThermalDefect T p ≤ 23/1000 := by
  classical
  let Q := T.Z (2*p)/(T.Z p)^2
  have hz := T.pos p hp
  have hz2 := T.pos (2*p) (by omega)
  have hQpos : 0 < Q := div_pos hz2 (sq_pos_of_pos hz)
  have hlog : Real.log Q = -logThermalDefect T p := by
    rw [Real.log_div hz2.ne' (by positivity),Real.log_pow]
    unfold logThermalDefect
    ring
  have hQ : (1/2:ℝ) ≤ Q := by
    have he : Real.exp (-(23/1000:ℝ)) ≤ Q := by
      rw [← Real.exp_log hQpos,Real.exp_le_exp,hlog]
      linarith
    linarith [Real.add_one_le_exp (-(23/1000:ℝ))]
  have hqsum : (∑' i, (T.mass p i)^2) = Q := by
    unfold Q ThermalTransfer.mass
    simp_rw [div_pow,← pow_mul,Nat.mul_comm p 2]
    rw [tsum_div_const]
    rfl
  have hpref : (∑' i, if i ∈ s then T.mass p i else 0) = sectorTrace T s p / T.Z p := by
    unfold sectorTrace ThermalTransfer.mass
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    by_cases h : i ∈ s <;> simp [h]
  have hRref : (∑' i, if i ∈ s then (T.mass p i)^2 else 0) =
      sectorTrace T s (2*p)/(T.Z p)^2 := by
    unfold sectorTrace ThermalTransfer.mass
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    by_cases h : i ∈ s
    · simp [h,div_pow,← pow_mul,Nat.mul_comm p 2]
    · simp [h]
  have hmass i : T.mass p i ≤ T.mass p i₀ :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (T.nonneg i) (htop i) p) hz.le
  have hh := conditional_purity_of_top (T.mass p) (T.hasSum_mass hp)
    (T.mass_nonneg hp) s i₀ hi hmass (by rw [hqsum]; exact hQ)
  dsimp only at hh
  rw [hqsum,hpref,hRref] at hh
  obtain ⟨hS,hlo,hup⟩ := hh
  have hs : 0 < sectorTrace T s p := (div_pos_iff.mp hS).resolve_right (fun h => hz.not_gt h.2) |>.1
  have hratio : (sectorTrace T s (2*p)/(T.Z p)^2)/(sectorTrace T s p/T.Z p)^2 =
      sectorTrace T s (2*p)/(sectorTrace T s p)^2 := by field_simp
  rw [hratio] at hlo hup
  have hpos : 0 < sectorTrace T s (2*p)/(sectorTrace T s p)^2 := hQpos.trans_le hlo
  have hs2 : 0 < sectorTrace T s (2*p) :=
    (div_pos_iff.mp hpos).resolve_right (fun h => (sq_pos_of_pos hs).not_gt h.2) |>.1
  have he : Real.log (sectorTrace T s (2*p)/(sectorTrace T s p)^2) =
      -logSectorDefect T s p := by
    rw [Real.log_div hs2.ne' (by positivity),Real.log_pow]
    unfold logSectorDefect
    ring
  have ha := Real.log_le_log hQpos hlo
  have hb := Real.log_le_log hpos hup
  rw [hlog,he] at ha
  rw [he,Real.log_one] at hb
  exact ⟨by linarith,by linarith,hα⟩

end Thermal

/-- Finite electric twist averaging projects onto the trivial character.
The terms are genuine character values, not a sign surrogate. -/
theorem electric_character_sum {K : Type*} [AddCommGroup K] [Fintype K]
    (Z : AddChar K ℂ → ℝ) :
    (∑ k : K, ∑ e : AddChar K ℂ, e k * (Z e : ℂ)) =
      (Fintype.card K : ℂ) * (Z 0 : ℂ) := by
  classical
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,AddChar.sum_eq_ite]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

end TruthMines.Results.YangMills4DMassGap.CenterCover
