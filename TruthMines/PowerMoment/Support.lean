import TruthMines.AbcCounting.Cluster
import TruthMines.AbcCounting.Interval
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-! # Counting fractions with a shared set of bad primes -/

open Real Finset TruthMines.Core.NumberTheory ABC.Effective AbcCounting
  Vojta.Unbounded.LinearForms
open scoped Classical
noncomputable section
namespace PowerMoment

private lemma bin_cost {η H : ℝ} (he : 0 < η) (hH : 0 ≤ H) (k : ℝ) :
    H / (exp (-(0 + η * H + k)) / 2) + 1 ≤
      (2 * η⁻¹ * exp k + 1) * exp ((η + η) * H) := by
  have hh : H ≤ η⁻¹ * exp (η * H) := by
    rw [← div_eq_inv_mul, le_div_iff₀ he]
    linarith [add_one_le_exp (η * H)]
  rw [zero_add, exp_neg, div_div_eq_mul_div, div_inv_eq_mul, exp_add,
    add_mul, one_mul]
  apply add_le_add _ (one_le_exp_iff.mpr (by positivity))
  rw [add_mul η η H, exp_add]
  calc
    _ ≤ η⁻¹ * exp (η * H) * 2 * (exp (η * H) * exp k) := by gcongr
    _ = _ := by ring

/-- If all radicals divide a common integer times a factor no larger
than the denominator, both the common factor and the denominators
may be as large as the height bound. -/
theorem support_count {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H D : ℕ, 0 < D → D ≤ H → ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ t.2.2 ≤ H ∧
        ∃ R : ℕ, 0 < R ∧ rad t ∣ D * R ∧ R ≤ t.2.2) →
      (#s : ℝ) ≤ C * (H : ℝ) ^ ε := by
  let η := ε / 2
  have hη : 0 < η := half_pos he
  obtain ⟨B,k,_,hb⟩ := supported_clusters uniformFormsBound hη
  refine ⟨2 * (2 * η⁻¹ * exp k + 1) * (B + 1 : ℝ), by positivity, ?_⟩
  intro H D hd hD s hs
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (hd.trans_le hD)
  have hl := log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hd.trans_le hD)
  have ht (t) (h : t ∈ s.image orient) :
      Admissible t ∧ t.1 ≤ t.2.1 ∧ log t.2.2 ≤ log H ∧
        ∃ R : ℕ, 0 < R ∧ rad t ∣ D * R ∧ log R - log t.2.2 ≤ 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hc,R,hr,hdvd,hR⟩ := hs i hi
    obtain ⟨ho,hu,ho',_⟩ := orient_spec ha
    have hr' : rad (orient i) = rad i := by
      unfold orient
      split <;> simp [swap, rad, mul_comm i.1 i.2.1]
    rw [ho', hr']
    exact ⟨ho,hu,log_le_log (Nat.cast_pos.mpr (AbcCounting.sum_pos ha))
      (by exact_mod_cast hc),R,hr,hdvd,sub_nonpos.mpr
        (log_le_log (Nat.cast_pos.mpr hr) (by exact_mod_cast hR))⟩
  have hbound := bin_bound (s.image orient) position
    (show 0 < exp (-(0 + η * log H + k)) / 2 by positivity) hl (fun t h => by
      obtain ⟨ha,_,hc,_⟩ := ht t h
      exact ⟨(log_bounds ha).1, (log_bounds ha).2.trans hc⟩)
    (fun u hu => hb _ 0 hl le_rfl (by positivity) D hd
      (log_le_log (Nat.cast_pos.mpr hd) (by exact_mod_cast hD)) u (fun i hi => ht i (hu hi)))
  have hc : (#s : ℝ) ≤ 2 * (#(s.image orient) : ℝ) := by exact_mod_cast card_orient s
  apply hc.trans
  rw [Real.rpow_def_of_pos hH, mul_comm (log _), ← show η + η = ε from add_halves ε]
  calc
    _ ≤ 2 * ((2 * η⁻¹ * exp k + 1) * exp ((η + η) * log H) * (B + 1 : ℝ)) := by
      gcongr
      exact hbound.trans (mul_le_mul (bin_cost hη hl k) (by linarith) (by positivity)
        (by positivity))
    _ = _ := by ring

end PowerMoment
