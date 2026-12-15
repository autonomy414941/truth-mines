module

public import TruthMines.ZetaMultiplicity.HeightCount
public import Mathlib.Topology.Order.LiminfLimsup

/-! # The proportion of zeros of high multiplicity -/

@[expose] public noncomputable section

open Filter Topology

namespace TruthMines.ZetaMultiplicity

variable (M : Type) [Field M] [NumberField M] (n : ℕ)

/-- Fraction of the zero count contributed by zeros of order at least `n`.
Both counts weight each zero by its order. -/
def proportion (x : ℝ) : ℝ :=
  heightCount (large n (multiplicity M)) x / heightCount (multiplicity M) x

private lemma bounds (x : ℝ) :
    0 ≤ heightCount (large n (multiplicity M)) x ∧
    heightCount (large n (multiplicity M)) x ≤ heightCount (multiplicity M) x := by
  let S := zerosUpTo M x
  have hm : ∀ z, |z.im| ≤ x → multiplicity M z ≠ 0 → z ∈ S :=
    fun z hz hn => (mem_zerosUpTo M x z).mpr ⟨hz, hn⟩
  have hn : ∀ z, |z.im| ≤ x → large n (multiplicity M) z ≠ 0 → z ∈ S :=
    fun z hz hs => hm z hz (by intro he; simp [large, he] at hs)
  rw [height_sum _ _ hn, height_sum _ _ hm]
  constructor
  · apply Finset.sum_nonneg
    intro z _
    have hp : (0 : ℝ) ≤ multiplicity M z := by exact_mod_cast multiplicity_nonneg M z
    unfold large
    split_ifs <;> simp [hp]
  · apply Finset.sum_le_sum
    intro z _
    have hp : (0 : ℝ) ≤ multiplicity M z := by exact_mod_cast multiplicity_nonneg M z
    unfold large
    split_ifs <;> simp [hp]

theorem proportion_mem (x : ℝ) : proportion M n x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := bounds M n x
  exact ⟨div_nonneg hl (hl.trans hu), div_le_one_of_le₀ hu (hl.trans hu)⟩

theorem lower_density {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto f atTop (𝓝 a)) (hb : ∀ᶠ x in atTop, f x ≤ proportion M n x) :
    a ≤ liminf (proportion M n) atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (proportion M n) :=
    ⟨1, eventually_map.mpr (.of_forall fun x => (proportion_mem M n x).2)⟩
  exact h.liminf_eq.ge.trans (liminf_le_liminf hb h.isBoundedUnder_ge hu.isCoboundedUnder_ge)

theorem high_unbounded (hn : 0 < n)
    (ht : Tendsto (heightCount (multiplicity M)) atTop atTop)
    (h : 0 < liminf (proportion M n) atTop) (T : ℝ) :
    ∃ z : ℂ, T < |z.im| ∧ 0 < z.re ∧ z.re < 1 ∧ (n : ℤ) ≤ zetaOrder M z := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have hl : IsBoundedUnder (· ≥ ·) atTop (proportion M n) :=
    ⟨0, eventually_map.mpr (.of_forall fun x => (proportion_mem M n x).1)⟩
  obtain ⟨x, ⟨⟨hx, h₀⟩, h₁⟩, h₂⟩ := ((((eventually_ge_atTop T).and
    (ht.eventually (eventually_gt_atTop 0))).and (eventually_lt_of_lt_liminf hc' hl)).and
    ((ht.const_mul_atTop hc).eventually
      (eventually_gt_atTop (heightCount (large n (multiplicity M)) T)))).exists
  have hh := h₂.trans ((lt_div_iff₀ h₀).mp h₁)
  by_contra hall
  suffices he : heightCount (large n (multiplicity M)) x =
      heightCount (large n (multiplicity M)) T by exact (hh.ne he.symm).elim
  unfold heightCount
  congr 1
  funext z
  by_cases hz : |z.im| ≤ T
  · rw [ite_eq_left hz, ite_eq_left (hz.trans hx)]
  rw [ite_eq_right hz]
  have hb : ¬ (n : ℤ) ≤ multiplicity M z := by
    intro hlarge
    have hm := mult_strip M (z := z) (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hn) hlarge))
    rw [multiplicity, ite_eq_left hm] at hlarge
    exact hall ⟨z, lt_of_not_ge hz, hm.1, hm.2, hlarge⟩
  simp [large, hb]

end TruthMines.ZetaMultiplicity
