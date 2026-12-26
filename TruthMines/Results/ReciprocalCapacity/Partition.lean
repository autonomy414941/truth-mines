module

public import TruthMines.Results.ReciprocalCapacity.Layer

/-!
# Assembling a single disjoint partition

Before selecting anything, fix a sequence of covers. Each removal
leaves a remainder small for the charge of the *following* cover.
The charges at different steps need no common bound.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ σ : Measure X} {U : ℕ → Set (X × ℕ)}

omit [MeasurableSpace X] [BorelSpace X] [MetricSpace X] in
private lemma separate {R : ℕ → Set X} {K : ∀ n : ℕ, U n → Set X}
    (hrec : ∀ n, R (n+1) = R n \ ⋃ p, K n p)
    (hs : ∀ n p, K n p ⊆ R n)
    (hd : ∀ n, Pairwise (Function.onFun Disjoint (K n))) :
    Pairwise (Function.onFun Disjoint (fun p : (n : ℕ) × U n => K p.1 p.2)) := by
  have ha : Antitone R := antitone_nat_of_succ_le fun n => by rw [hrec]; exact sdiff_subset
  have hl {n m : ℕ} (h : n < m) (p : U n) (q : U m) : Disjoint (K n p) (K m q) := by
    have hu := (hs m q).trans (ha (Nat.succ_le_of_lt h))
    rw [hrec] at hu
    exact disjoint_left.mpr fun x hx hx' => (hu hx').2 (mem_iUnion.mpr ⟨p,hx⟩)
  rintro ⟨n,p⟩ ⟨m,q⟩ h
  rcases lt_trichotomy n m with hn | rfl | hm
  · exact hl hn p q
  · exact hd n (fun he => h (by cases he; rfl))
  · exact (hl hm q p).symm

variable [ProperSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]

theorem assemble_layers (hc : Capacity μ σ) (hu : ∀ n, (U n).Countable)
    (ht : ∀ n, (∑' j, μ (missed (U n) j)) < ∞) :
    ∃ K : ((n : ℕ) × U n) → Set X, Pairwise (Function.onFun Disjoint K) ∧
      (∀ i, IsCompact (K i) ∧ σ (K i) = 0) ∧ μ (⋃ i, K i)ᶜ = 0 ∧
      (∀ i, ediam (K i) ≤ 6 * ENNReal.ofReal (radius i.2.val.2)) ∧
      (∑' i, (i.2.val.2 : ℝ≥0∞) * μ (K i)) < ∞ := by
  let inst (n : ℕ) : Countable (U n) := (hu n).to_subtype
  let fin (n : ℕ) : IsFiniteMeasure (charge μ (U n)) := charge_finite (ht n)
  obtain ⟨S,hs,hsσ,hsμ⟩ := null_carrier hc
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  have he := hδ'.trans ENNReal.one_lt_top
  let M := {R : Set X // MeasurableSet R}
  choose L hL heL using fun n (R : M) =>
    select_layer (hu n) (ht n) hs hsσ hsμ (charge_ac μ (U (n+1))) R.property (hδ n)
  let step (n : ℕ) (R : M) : M :=
    ⟨R.val \ ⋃ p, L n R p, R.property.diff (MeasurableSet.iUnion fun p =>
      ((hL n R).compact p).measurableSet)⟩
  let R : ℕ → M := Nat.rec ⟨univ, MeasurableSet.univ⟩ step
  let K (i : (n : ℕ) × U n) := L i.1 (R i.1) i.2
  have hrec (n) : (R (n+1)).val = (R n).val \ ⋃ p, L n (R n) p := rfl
  have hs' (n) : charge μ (U (n+1)) (R (n+1)).val < δ n := heL n (R n)
  refine ⟨K, separate (K := fun n => L n (R n)) hrec (fun n => (hL n (R n)).subset)
    (fun n => (hL n (R n)).disjoint), fun i =>
    ⟨(hL i.1 (R i.1)).compact i.2, (hL i.1 (R i.1)).null i.2⟩, ?_,
    fun i => (hL i.1 (R i.1)).diam i.2, ?_⟩
  · have hsub (n) : (⋃ i, K i)ᶜ ⊆ (R n).val := by
      induction n with
      | zero => exact subset_univ _
      | succ n ih =>
        rw [hrec]
        refine fun x hx => ⟨ih hx, fun h => ?_⟩
        obtain ⟨p,hp⟩ := mem_iUnion.mp h
        exact hx (mem_iUnion.mpr ⟨⟨n,p⟩,hp⟩)
    exact nonpos_iff_eq_zero.mp <| ge_of_tendsto'
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top he.ne) fun n =>
        (measure_mono (hsub (n+1))).trans <| ((le_charge μ (U (n+1))) _).trans (hs' n).le
  · rw [ENNReal.tsum_sigma (fun n (p : U n) => (p.val.2 : ℝ≥0∞) * μ (L n (R n) p))]
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => (hL n (R n)).depth))
    rw [tsum_eq_zero_add' ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,
      (ENNReal.tsum_le_tsum (fun n => (hs' n).le)).trans_lt he⟩

/-- Necessity of finite cluster entropy and summable geometric sizes. -/
theorem clustered_of_coverable {d : ℕ} {c C : ℝ≥0∞}
    (h : Regular d σ c C) (hc : Coverable d μ) : Clustered d μ σ := by
  obtain ⟨e,he,he'⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  choose U hu hb ht using fun n => hc _ (he n)
  let inst (n : ℕ) : Countable (U n) := (hu n).to_subtype
  obtain ⟨K,hd,hk,hf,hdiam,hdepth⟩ :=
    assemble_layers (capacity_of_coverable h hc) hu ht
  have hm : (∑' i : (n : ℕ) × U n, ENNReal.ofReal (radius i.2.val.2) ^ d) < ∞ := by
    rw [ENNReal.tsum_sigma (fun n (p : U n) => ENNReal.ofReal (radius p.val.2) ^ d)]
    exact (ENNReal.tsum_le_tsum (fun n => (hb n).le)).trans_lt (he'.trans ENNReal.one_lt_top)
  refine ⟨_, inferInstance, K, hd, hk, hf, ?_, ?_⟩
  · apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun i => pow_le_pow_left₀ zero_le (hdiam i) d))
    simp_rw [mul_pow, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by finiteness) hm
  · apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun i =>
      entropy_le (measure_lt_top μ (K i)) d i.2.val.2))
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_lt_top.mpr ⟨hm, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdepth⟩

end TruthMines.ReciprocalCapacity
