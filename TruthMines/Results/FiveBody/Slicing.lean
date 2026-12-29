module

public import TruthMines.Results.FiveBody.Frame

/-!
# Summing volume estimates over fibers and dyadic shells
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {A B : Type*} [MeasureSpace A] [MeasureSpace B] [SFinite (volume : Measure B)]

lemma slice_bound {s : Set (A × B)} {t : Set A} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {F G : ℝ} (hF : 0 ≤ F) (_hG : 0 ≤ G) (htF : volume t ≤ ENNReal.ofReal F)
    (hproj : ∀ a b, (a,b) ∈ s → a ∈ t)
    (hfib : ∀ a ∈ t, volume (Prod.mk a ⁻¹' s) ≤ ENNReal.ofReal G) :
    volume s ≤ ENNReal.ofReal (F * G) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hs, ENNReal.ofReal_mul hF]
  refine le_trans (b := ∫⁻ a, t.indicator (fun _ => ENNReal.ofReal G) a)
    (lintegral_mono ?_) ?_
  · intro a
    by_cases ha : a ∈ t
    · simpa [ha] using hfib a ha
    · have he : Prod.mk a ⁻¹' s = ∅ := by
        ext b
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h => ha (hproj _ _ h)
      simp [he]
  · rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
    exact mul_le_mul_left htF _

lemma measure_dyadic {μ : Measure A} {s : Set A} (d : A → ℝ) {R C : ℝ} (hr : 0 < R) (hc : 0 ≤ C)
    (hs : ∀ a ∈ s, 0 ≤ d a ∧ d a ≤ R)
    (hz : μ {a ∈ s | d a = 0} = 0)
    (hshell : ∀ r : ℝ, 0 < r → r ≤ R →
      μ {a ∈ s | r/2 < d a ∧ d a ≤ r} ≤ ENNReal.ofReal (C * r)) :
    μ s ≤ ENNReal.ofReal (C * R * 2) := by
  let r (n : ℕ) := R / 2^n
  let shell (n : ℕ) := {a ∈ s | r n / 2 < d a ∧ d a ≤ r n}
  have sub : s ⊆ {a ∈ s | d a = 0} ∪ ⋃ n, shell n := by
    intro a ha
    obtain ⟨h0,h1⟩ := hs a ha
    rcases h0.eq_or_lt with h|h
    · exact Or.inl ⟨ha,h.symm⟩
    obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near ((one_le_div h).mpr h1)
      (by norm_num : (1:ℝ) < 2)
    right
    refine mem_iUnion.mpr ⟨n,ha,?_,?_⟩
    · unfold r
      rw [div_div, ← pow_succ, div_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀' h).mp hhi
    · exact (le_div_iff₀' (by positivity)).mpr ((le_div_iff₀ h).mp hlo)
  refine (measure_mono sub).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [hz, zero_add]
  refine (measure_iUnion_le _).trans ?_
  have he (n : ℕ) : μ (shell n) ≤ ENNReal.ofReal (C * R) * (2⁻¹)^n := by
    have hrn : r n ≤ R := div_le_self hr.le (one_le_pow₀ (by norm_num))
    refine (hshell (r n) (by unfold r; positivity) hrn).trans ?_
    unfold r
    rw [← mul_div_assoc, ENNReal.ofReal_div_of_pos (by positivity),
        div_eq_mul_inv, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.inv_pow]
    simp
  refine (ENNReal.tsum_le_tsum he).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
      ENNReal.ofReal_mul (show 0 ≤ C * R by positivity)]
  simp

lemma zero_product {s : Set (A × B)} {t : Set A} (ht : volume t = 0)
    (hsub : ∀ a b, (a,b) ∈ s → a ∈ t) : volume s = 0 := by
  rw [Measure.volume_eq_prod]
  apply measure_mono_null (t := t ×ˢ (univ : Set B))
  · exact fun z hz => ⟨hsub _ _ hz, trivial⟩
  · rw [Measure.prod_prod, ht, zero_mul]

end TruthMines.FiveBody
