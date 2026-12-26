module

public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter
public import TruthMines.Results.MahlerCount.Tests
public import TruthMines.Results.MahlerCount.Rare

/-!
# Comparing two descriptions at their first unequal coefficient
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


/-- Conditions needed for the decoding, valid throughout a range of scales. -/
structure Fine (d S : ℕ) (T : ℝ) : Prop where
  lower : 10 ≤ S
  upper : S^9 ≤ d
  height : 1 ≤ T
  separation : 4*T^3 < S
  precision : Accurate d S

variable {d n S t : ℕ} {T : ℝ} {z z' : Fin d → ℂ} {w : Word d S}

theorem Fine.pos (h : Fine d S T) : 1 ≤ S := le_trans (by decide) h.lower
theorem Fine.le (h : Fine d S T) : S ≤ d :=
  (Nat.le_self_pow (by decide : 9 ≠ 0) S).trans h.upper
theorem Fine.degree (h : Fine d S T) : 0 < d := h.pos.trans h.le

private theorem coeff_mul_le {n d : ℕ} (hn : n ≤ d) {u v : Series} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : energy d u ≤ a ^ 2) (hv : energy d v ≤ b ^ 2) :
    ‖coeff n (u * v)‖ ≤ a * b := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha hb)).mp
  rw [mul_pow]
  exact (coeff_mul_bound hn u v).trans (mul_le_mul hu hv (energy_nonneg _ _) (sq_nonneg _))

def crossed (n : ℕ) (z z' : Fin d → ℂ) (S : ℕ) (w : Word d S) :=
  ‖coeff n (mask z' S * residual z S w)‖

theorem crossed_global (hs : 1 ≤ S) (hn : n ≤ d) (hw : IsSample z S w)
    (z' : Fin d → ℂ) : crossed n z z' S w ≤ 10*(d:ℝ)*S^2 := by
  have hh : energy d (mask z' S) ≤ (1:ℝ)^2 := by
    simpa using (mask_contractive z' hs).energy_le d
  simpa [crossed] using coeff_mul_le hn zero_le_one (by positivity) hh hw.2

private theorem scale_error (hS : 10 ≤ S) (x : ℝ) (hx : 0 ≤ x) :
    (36/(S:ℝ)^10)*(10*x*S^2) ≤ x/S^2 := by
  have hs : (10:ℝ) ≤ S := by exact_mod_cast hS
  have hs0 : 0 < (S:ℝ) := by linarith
  have hh : (360:ℝ) ≤ (S:ℝ)^6 :=
    le_trans (by norm_num : (360:ℝ) ≤ 10^6) (pow_le_pow_left₀ (by norm_num) hs 6)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh hx]

theorem crossed_small (h : Fine d S T) (hn : n ≤ d) (hw : IsSample z S w)
    (ht : (large z S).card ≤ t) (ht' : (large z' S).card ≤ t)
    (he : bits z S t = bits z' S t) (hgood : n ∉ rare z S w) :
    crossed n z z' S w ≤ 2*((d:ℝ)/S^2) := by
  have hm := bits_close h.degree (by have := h.lower; omega) h.precision ht' ht he.symm
  have hc := (coeff_mul_le hn (by positivity) (by positivity) hm hw.2).trans
    (scale_error h.lower d (by positivity))
  have hl : ‖coeff n (mask z S * residual z S w)‖ ≤ (d:ℝ)/S^2 := by
    exact not_lt.mp fun ht => hgood (mem_union_right _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hn), ht⟩))
  unfold crossed
  rw [show mask z' S * residual z S w =
    (mask z' S - mask z S) * residual z S w + mask z S * residual z S w by ring, map_add]
  exact (norm_add_le ..).trans ((add_le_add hc hl).trans (by linarith))

theorem discrepancy_bound (h : Fine d S T) {p q : Polynomial ℤ}
    (P : RootData d T p) (Q : RootData d T q) (w : Word d S)
    (hn : n ≤ d) (he : ∀ k < n, p.coeff (d-k) = q.coeff (d-k)) :
    |((p.coeff (d-n) - q.coeff (d-n) : ℤ) : ℝ)| * n ≤
      T^3 * (crossed n P.z Q.z S w + crossed n Q.z P.z S w) := by
  let B := mask P.z S * mask Q.z S
  let a := |((p.coeff (d-n) - q.coeff (d-n) : ℤ) : ℝ)| * n
  let L := ‖coeff n (B * (powers P.z - powers Q.z))‖
  have hT := zero_le_one.trans h.height
  have h1 : 1 ≤ T^2 * ‖constantCoeff B‖ := by
    rw [show B = mask P.z S * mask Q.z S from rfl, map_mul, norm_mul, sq,
      mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le (mask_lower _ P.budget h.pos)
      (mask_lower _ Q.budget h.pos)
  have hc : L ≤ crossed n P.z Q.z S w + crossed n Q.z P.z S w := by
    unfold L crossed
    rw [show B * (powers P.z - powers Q.z) =
      mask Q.z S * residual P.z S w - mask P.z S * residual Q.z S w by
        unfold B residual; ring, map_sub]
    exact norm_sub_le ..
  calc
    _ ≤ a * (T^2 * ‖constantCoeff B‖) := le_mul_of_one_le_right (by positivity) h1
    _ = T^2 * (L * ‖(p.leadingCoeff:ℂ)‖) := by
      unfold L
      rw [first_difference P Q B hn he]; unfold a; ring
    _ ≤ T^2 * (L * T) := by
      have hl : 0 ≤ L := norm_nonneg _
      gcongr; exact P.bounded
    _ = T^3 * L := by ring
    _ ≤ _ := by gcongr

end TruthMines.Results.MahlerCount
