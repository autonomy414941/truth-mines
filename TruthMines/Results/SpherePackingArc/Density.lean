module

public import TruthMines.Results.SpherePackingArc.Strict

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open SpherePackingPW

namespace SpherePackingArc

open Real

private lemma approx (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r ρ : ℝ) (L : Submodule ℤ (Euc n)) (S : Finset (Euc n)),
      0 < r ∧ 0 < ρ ∧ IsFullRankLattice L ∧ S.Nonempty ∧ sep L S r ∧
      ρ = (S.card:ℝ)/covol L ∧ DeltaPacking n ≤ 2 * (2 * (ρ*unitBallVol n*(r/2)^n)) := by
  have hp : 0 < DeltaPacking n := lt_of_lt_of_le (by positivity)
    (deltaPacking_ge_inv_three_pow hn)
  have hne : {x : ℝ | ∃ (r : ℝ) (X : Set (Euc n)), IsPacking r X ∧
      x = packingUpperDensity r X}.Nonempty :=
    ⟨_,1,∅,⟨one_pos, by simp⟩,rfl⟩
  obtain ⟨_,⟨r,X,hX,rfl⟩,hnear⟩ := exists_lt_of_lt_csSup hne (half_lt_self hp)
  change DeltaPacking n/2 < packingUpperDensity r X at hnear
  have hfrac : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨s,S,hpos,hS,hs,hper⟩ := periodic_approx_packing hn hX
    ((half_pos hp).trans hnear) hfrac (by norm_num)
  have hside := add_pos hpos hX.1
  let L := scaleLattice (s+r) (stdLattice n)
  have hL : IsFullRankLattice L := scaleLattice_isFullRank (stdLattice_isFullRank n) hside.ne'
  have hvol : covol L = (s+r)^n := by
    unfold L
    rw [covol_scaleLattice (stdLattice_isFullRank n) hside,
      covol_stdLattice, mul_one]
  refine ⟨r,(S.card:ℝ)/covol L,L,S,hX.1,
    div_pos (Nat.cast_pos.mpr hS.card_pos) (covol_pos hL),hL,hS,hs,rfl,?_⟩
  rw [hvol, div_mul_eq_mul_div, div_mul_eq_mul_div]
  linarith

private lemma volume_factor {n : ℕ} (hn : 1 ≤ n)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    (2 * (2 * (ρ*unitBallVol n*(r/2)^n)))^(2/(n:ℝ)) =
    (2:ℝ)^(2/(n:ℝ)) * 2^(2/(n:ℝ)) * ((n:ℝ)*unitBallVol n^(2/(n:ℝ))) /
        (8*π) * (π*r^2/((n:ℝ)/2) * ρ^(2/(n:ℝ))) := by
  have hd : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hV := unitBallVol_pos n
  have hx : ((r/2)^n)^(2/(n:ℝ)) = r^2/4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hr).le, mul_div_cancel₀ _ hd.ne',
      Real.rpow_two, div_pow]
    ring
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), hx, Real.mul_rpow hρ.le hV.le]
  field_simp
  norm_num

/-- Unrestricted sphere packing. The definition uses all sets of centers
and the limsup of covered volume over Euclidean balls. -/
theorem strict_density :
    limsup (fun n : ℕ => DeltaPacking n ^ (2/(n:ℝ))) atTop <
      Real.exp 1 / (2*π) := by
  obtain ⟨B,M,_,hB,h⟩ := strict_periodic
  have H := (((tendsto_two_rpow_two_div_nat.mul tendsto_two_rpow_two_div_nat).mul
    tendsto_mul_unitBallVol_rpow).div_const (8*π)).mul_const B
  have hlt : 1 * 1 * (2*π*Real.exp 1) / (8*π) * B < Real.exp 1 / (2*π) := by
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left hB
      (by positivity : (0:ℝ) < 1 * 1 * (2*π*Real.exp 1) / (8*π))) ?_
    unfold pCrit
    field_simp
    norm_num
  obtain ⟨C,hC,hC'⟩ := exists_between hlt
  have hnon : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ DeltaPacking n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_trans (by positivity) (deltaPacking_ge_inv_three_pow hn)
  refine lt_of_le_of_lt (limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop
      (hnon.mono fun n hn => Real.rpow_nonneg hn (2/(n:ℝ)))) ?_) hC'
  filter_upwards [eventually_ge_atTop 1, hnon,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*M),
    H.eventually_lt_const hC] with n hn hn0 hm hbound
  obtain ⟨r,ρ,L,S,hr,hρ,hL,hS,hs,rfl,happrox⟩ := approx n hn
  have hd : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hper := h hn (by linarith) hL hS hr hs
  refine (Real.rpow_le_rpow hn0 happrox (by positivity : (0:ℝ) ≤ 2/(n:ℝ))).trans ?_
  rw [volume_factor hn hr hρ]
  have hV := unitBallVol_pos n
  exact (mul_le_mul_of_nonneg_left hper (by positivity)).trans hbound.le

end SpherePackingArc
