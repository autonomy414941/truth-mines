/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverPartition
public import TruthMines.Results.YangMills4DMassGap.CenterCoverVacuum

/-! # Monopole-free electric vacuum-sector lift

This is the actual electric slice of the six wrapping fluxes. The character
trace realization is needed for the specific cover weight and the genuine
magnetically untwisted transfer; it is not inferred from positivity or
from Wilson-to-periodized-weight universality.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneAxes)
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Classical

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Actual flux class with magnetic coordinates zero and the three
electric coordinates on the planes containing direction zero. -/
def electricLabel (k : Fin 3 → A) : FluxLabel A :=
  fun p => if h : p.1.1 = 0 then
    k ⟨p.1.2.val-1,by have := p.2; omega⟩ else 0

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {S D : Fin 4 → ℕ} [∀ i, NeZero (S i)] [∀ i, NeZero (D i)]

/-- The actual monopole-free vacuum-sector box defect formed from electric
twists of the original centrally periodized weight. -/
def electricVacuumDefect (j : Multiplicative A →* H) (w : H → ℝ)
    (S D : Fin 4 → ℕ) [∀ i, NeZero (S i)] [∀ i, NeZero (D i)] : ℝ :=
  2*Real.log (∑ k : Fin 3 → A, coverTwistedPartition (L:=S) j w (faceSector (electricLabel k))) -
    Real.log (∑ k : Fin 3 → A, coverTwistedPartition (L:=D) j w (faceSector (electricLabel k))) -
      3*Real.log (Fintype.card A)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : ThermalTransfer K)

private theorem electric_sum_of_trace (e : T.Index → AddChar (Fin 3 → A) ℂ)
    (p : ℕ) (z : (Fin 3 → A) → ℝ)
    (hz : ∀ k, (z k : ℂ) = ∑ χ : AddChar (Fin 3 → A) ℂ,
      χ k * (sectorTrace T {i | e i = χ} p : ℂ)) :
    (∑ k, z k) = (Fintype.card A : ℝ)^3 * sectorTrace T {i | e i = 0} p := by
  have h := electric_character_sum (K:=Fin 3 → A)
    (fun χ => sectorTrace T {i | e i = χ} p)
  simp_rw [← hz] at h
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← Complex.ofReal_sum,
    ← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

theorem sectorTrace_pos_of_top (s : Set T.Index) {p : ℕ} (hp : 0 < p)
    (i₀ : T.Index) (hi : i₀ ∈ s) (htop : ∀ i, T.value i ≤ T.value i₀) :
    0 < sectorTrace T s p := by
  obtain ⟨i,hi'⟩ := T.some_pos
  have hv := hi'.trans_le (htop i)
  have h := le_hasSum (sectorTrace_summable T s hp).hasSum i₀
    (fun i _ => by split_ifs <;> simp [pow_nonneg (T.nonneg i) _])
  exact (pow_pos hv p).trans_le (by simpa [sectorTrace,hi] using h)

/-- Theorem 6 on the actual partition sums, under their actual sector
trace realization. Both time powers use the same transfer. -/
theorem vacuum_cover_lift (j : Multiplicative A →* H) (w : H → ℝ)
    (e : T.Index → AddChar (Fin 3 → A) ℂ) {p : ℕ} (hp : 0 < p)
    (i₀ : T.Index) (hi : e i₀ = 0) (htop : ∀ i, T.value i ≤ T.value i₀)
    (hS : ∀ k : Fin 3 → A,
      (coverTwistedPartition (L:=S) j w (faceSector (electricLabel k)) : ℂ) =
      ∑ χ : AddChar (Fin 3 → A) ℂ, χ k * (sectorTrace T {i | e i = χ} p : ℂ))
    (hD : ∀ k : Fin 3 → A,
      (coverTwistedPartition (L:=D) j w (faceSector (electricLabel k)) : ℂ) =
      ∑ χ : AddChar (Fin 3 → A) ℂ, χ k * (sectorTrace T {i | e i = χ} (2*p) : ℂ))
    (hα : logThermalDefect T p ≤ 23/1000) :
    0 ≤ electricVacuumDefect j w S D ∧
      electricVacuumDefect j w S D ≤ logThermalDefect T p ∧
        logThermalDefect T p ≤ 23/1000 := by
  have hs := electric_sum_of_trace T e p _ hS
  have hd := electric_sum_of_trace T e (2*p) _ hD
  have hq : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:A)⟩)
  have hs' := sectorTrace_pos_of_top T {i | e i = 0} hp i₀ hi htop
  have hd' := sectorTrace_pos_of_top T {i | e i = 0} (by omega : 0 < 2*p) i₀ hi htop
  have he : electricVacuumDefect j w S D = logSectorDefect T {i | e i = 0} p := by
    unfold electricVacuumDefect logSectorDefect
    rw [hs,hd,Real.log_mul (by positivity) hs'.ne',Real.log_mul (by positivity) hd'.ne',
      Real.log_pow]
    ring
  rw [he]
  exact vacuum_log_defect_le T {i | e i = 0} hp i₀ hi htop hα

end TruthMines.Results.YangMills4DMassGap.CenterCover
