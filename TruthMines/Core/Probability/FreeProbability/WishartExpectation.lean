/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartMatrix

/-! # The exact Wishart moments and the Marchenko–Pastur expected-moment limit -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.Probability.FreeProbability
open WishartWeights MarchenkoPastur

theorem cycle_card_row_col {β : Type*} [Fintype β] [LinearOrder β]
    (P : FullPairing β) (γ : Perm β) (f : β→Bool) (hγ : AlternatingCycle γ f) (hp : OppositePairs P f) :
    Nat.card (RowCycles P γ f hγ hp)+Nat.card (ColCycles P γ f hγ hp)=
      Nat.card (PairCycleVertex P γ) := by
  classical
  let p := fun q : PairCycleVertex P γ=>cycleSide P γ f hγ hp q=false
  have he (q : PairCycleVertex P γ) : (¬p q)=(cycleSide P γ f hγ hp q=true) := by
    unfold p
    cases cycleSide P γ f hγ hp q <;> simp
  let e : {q : PairCycleVertex P γ // ¬p q} ≃ ColCycles P γ f hγ hp :=
    ⟨fun q=>⟨q.val,he q.val ▸ q.property⟩,
      fun q=>⟨q.val,(he q.val).symm ▸ q.property⟩,fun _=>rfl,fun _=>rfl⟩
  have h := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum,Nat.card_congr e] at h
  exact h

theorem nc_opposite {k : ℕ} (P : FullPairing (Fin (2*k))) (hnc : IsNoncrossing P.val) :
    OppositePairs P oddSide := by
  intro i
  have h := nc_partner_flips P hnc i
  rw [← pairingPerm_apply] at h
  unfold oddSide
  by_cases hi : i.val%2=1
  · have hj : (pairingPerm P i).val%2≠1 := by omega
    simp only [hi,hj,decide_true,decide_false,Bool.not_true,Bool.not_false]
  · have hj : (pairingPerm P i).val%2=1 := by omega
    simp only [hi,hj,decide_true,decide_false,Bool.not_true,Bool.not_false]

theorem colCycles_card_nc {k : ℕ} (P : FullPairing (Fin (2*k))) (hnc : IsNoncrossing P.val)
    (hp : OppositePairs P oddSide) :
    Nat.card (ColCycles P (finRotate (2*k)) oddSide (rotate_alternating k) hp)=
      leftCount Fin.val 0 P.val.parts := by
  let γ := finRotate (2*k)
  let b := cycleSide P γ oddSide (rotate_alternating k) hp
  have hv (q : PairCycleVertex P γ) : b q=true ↔
      ∃ i : Fin (2*k),i.val%2=1 ∧ cycleVertex P γ i=q := by
    constructor
    · refine Quotient.inductionOn q ?_
      intro i hi
      exact ⟨i,of_decide_eq_true hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact decide_eq_true hi
  let e : ColCycles P γ oddSide (rotate_alternating k) hp ≃ OddCycle P :=
    ⟨fun q=>⟨q.val,(hv q.val).mp q.property⟩,
      fun q=>⟨q.val,(hv q.val).mpr q.property⟩,fun _=>rfl,fun _=>rfl⟩
  exact (Nat.card_congr e).trans (oddCycle_card_leftEven P hnc)

local instance {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) : Decidable (IsNoncrossing P) := Classical.propDecidable _

theorem weightedPairMoments_fin (z : ℂ) (k : ℕ) :
    weightedPairMoments 0 z k=
      ∑ P : FullPairing (Fin (2*k)),if IsNoncrossing P.val then z^(leftCount Fin.val 0 P.val.parts) else 0 := by
  classical
  unfold weightedPairMoments
  let e := Fin.valOrderEmb (2*k)
  have hmap : (univ : Finset (Fin (2*k))).map e.toEmbedding=range (2*k) := by
    ext i
    simp only [Finset.mem_map,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [← hmap]
  rw [← Finset.sum_filter,Finset.sum_subtype
    (p:=fun P : FullPairing (Fin (2*k))=>IsNoncrossing P.val) _
    (by intro P; simp only [mem_filter,mem_univ,true_and])]
  let f : NCPairing (univ : Finset (Fin (2*k))) ≃ {P : FullPairing (Fin (2*k)) // IsNoncrossing P.val} :=
    ⟨fun P=>⟨⟨P.val.val,P.property⟩,P.val.property⟩,
      fun P=>⟨⟨P.val.val,P.property⟩,P.val.property⟩,fun _=>rfl,fun _=>rfl⟩
  calc
    _ = ∑ P : NCPairing (univ : Finset (Fin (2*k))),z^(leftCount Fin.val 0 P.val.val.parts) := by
      symm
      apply Fintype.sum_equiv (mapPairingEquiv e)
      intro P
      congr 1
      change leftCount Fin.val 0 P.val.val.parts =
        leftCount id 0 (mapPartition e P.val.val).parts
      rw [mapPartition_parts,leftCount_map]
      rfl
    _ = _ := Fintype.sum_equiv f _ _ (fun _=>rfl)

theorem normalize_bipartite (z w : ℂ) (hz : z≠0) {a b d : ℕ} (h : a+b≤d) :
    z⁻¹^d*(z^a*w^b)=z⁻¹^(d-(a+b))*(w/z)^b := by
  have hw : w=z*(w/z) := by field_simp
  calc
    _ = (z^(a+b)*z⁻¹^d)*(w/z)^b := by
      conv_lhs => rw [hw]
      rw [pow_add,mul_pow]
      ring
    _ = _ := by rw [pow_inverse_normalize z hz h]

theorem wishartMoment_expectation (N M k : ℕ) [NeZero N] (hk : 0<k) :
    (∫ z,wishartMoment N M k z ∂iidComplexGaussian (Fin N×Fin M)) =
      ∑ P : FullPairing (Fin (2*k)),if hp : OppositePairs P oddSide then
        ((N:ℂ)⁻¹)^(k+1-Nat.card (PairCycleVertex P (finRotate (2*k))))*
          ((M:ℂ)/(N:ℂ))^(Nat.card (ColCycles P (finRotate (2*k)) oddSide (rotate_alternating k) hp))
      else 0 := by
  classical
  simp_rw [wishartMoment_nonempty N M k hk]
  rw [integral_const_mul,expectation_wishTraceRaw,mul_sum]
  apply sum_congr rfl
  intro P _
  unfold wishPairTerm
  by_cases hp : OppositePairs P oddSide
  · rw [dite_eq_left hp,dite_eq_left hp]
    have hz : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    have hb := cycleVertices_card_bound P (finRotate (2*k))
      (pairing_rotate_connected P (by omega : 0<2*k))
    have hcount := pair_count P
    simp only [Fintype.card_fin] at hcount
    have he : P.val.parts.card=k := by omega
    rw [he] at hb
    calc
      _ = ((N:ℂ)⁻¹)^(k+1-(Nat.card (RowCycles P (finRotate (2*k)) oddSide (rotate_alternating k) hp)+
          Nat.card (ColCycles P (finRotate (2*k)) oddSide (rotate_alternating k) hp)))*
            ((M:ℂ)/(N:ℂ))^Nat.card (ColCycles P (finRotate (2*k)) oddSide (rotate_alternating k) hp) :=
        normalize_bipartite (N:ℂ) M hz (d:=k+1) (by
        rw [cycle_card_row_col P (finRotate (2*k)) oddSide (rotate_alternating k) hp]
        exact hb)
      _ = _ := by rw [cycle_card_row_col P (finRotate (2*k)) oddSide (rotate_alternating k) hp]
  · simp [hp]

/-- The expected normalized matrix trace of every power converges
to the corresponding moment of the actual Marchenko–Pastur measure. -/
theorem wishart_expected_limit (m : ℕ→ℕ) (r : ℝ) (hr : 0≤r)
    (hRatio : Tendsto (fun N : ℕ=>(m N:ℝ)/(N+1)) atTop (𝓝 (r^2))) (k : ℕ) :
    Tendsto (fun N : ℕ=>∫ z,wishartMoment (N+1) (m N) k z ∂iidComplexGaussian (Fin (N+1)×Fin (m N)))
      atTop (𝓝 ((((∫ x : ℝ,x^k ∂mpLaw r):ℝ):ℂ))) := by
  classical
  cases k with
  | zero =>
    simp_rw [wishartMoment_zero,pow_zero]
    letI := mpLaw_probability hr
    simp
  | succ k =>
    simp_rw [wishartMoment_expectation _ _ _ (Nat.zero_lt_succ k)]
    rw [← weightedPairMoments_mp r hr,weightedPairMoments_fin]
    have hR : Tendsto (fun N : ℕ=>(m N:ℂ)/((N+1:ℕ):ℂ)) atTop (𝓝 ((r:ℂ)^2)) := by
      simpa [Function.comp_def,Complex.ofReal_div] using (Complex.continuous_ofReal.tendsto (r^2)).comp hRatio
    have hI : Tendsto (fun N : ℕ=>(((N+1:ℕ):ℂ))⁻¹) atTop (𝓝 0) := by
      have ht : Tendsto (fun N : ℕ=>((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp ht
    apply tendsto_finsetSum
    intro P _
    have hsize := pair_count P
    simp only [Fintype.card_fin] at hsize
    have hC : P.val.parts.card=k+1 := by omega
    by_cases hn : IsNoncrossing P.val
    · have hp := nc_opposite P hn
      have hcy := (cycle_card_eq_iff_nc P (by omega : 0<2*(k+1))).mpr hn
      rw [hC] at hcy
      simp only [hp,dite_eq_left,hn,ite_eq_left,hcy,Nat.sub_self,pow_zero,one_mul]
      rw [colCycles_card_nc P hn hp]
      exact hR.pow _
    · rw [ite_eq_right hn]
      by_cases hp : OppositePairs P oddSide
      · simp only [hp,dite_eq_left]
        have hb := cycleVertices_card_bound P _ (pairing_rotate_connected P (by omega : 0<2*(k+1)))
        have he : Nat.card (PairCycleVertex P (finRotate (2*(k+1))))≠P.val.parts.card+1 :=
          fun he=>hn ((cycle_card_eq_iff_nc P (by omega : 0<2*(k+1))).mp he)
        have hpos : 0<k+1+1-Nat.card (PairCycleVertex P (finRotate (2*(k+1)))) := by
          rw [hC] at hb he
          change Nat.card (PairCycleVertex P (finRotate (2*(k+1))))≤k+1+1 at hb
          omega
        have ht := (hI.pow (k+1+1-Nat.card (PairCycleVertex P (finRotate (2*(k+1)))))).mul
          (hR.pow (Nat.card (ColCycles P (finRotate (2*(k+1))) oddSide (rotate_alternating (k+1)) hp)))
        rw [zero_pow hpos.ne',zero_mul] at ht
        exact ht
      · simp [hp]

/-- Mingo–Speicher, Section 4.5.1, equation (4.18), with the
same normalization (XX^*/N), including rate zero. -/
theorem wishart_expected_nc_limit (m : ℕ→ℕ) (r : ℝ) (hr : 0≤r)
    (hRatio : Tendsto (fun N : ℕ=>(m N:ℝ)/(N+1)) atTop (𝓝 (r^2))) (k : ℕ) :
    Tendsto (fun N : ℕ=>∫ z,wishartMoment (N+1) (m N) k z ∂iidComplexGaussian (Fin (N+1)×Fin (m N)))
      atTop (𝓝 (∑ P : NCPartition (univ : Finset (Fin k)),((r:ℂ)^2)^P.val.parts.card)) := by
  rw [← mpLaw_moments r hr k]
  exact wishart_expected_limit m r hr hRatio k

end TruthMines.Core.Probability.GaussianWick.Wishart
