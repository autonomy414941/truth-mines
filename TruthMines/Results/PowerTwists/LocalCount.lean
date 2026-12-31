module

public import TruthMines.Results.PowerTwists.HeightRange
public import TruthMines.Results.PowerTwists.RealBands
public import TruthMines.Results.PowerTwists.RootBands

/-!
# Summing the small power factors at a fixed denominator

The cutoff makes each interval at least as wide as the modulus.
The resulting root-count series converges strictly inside the range
given by the genus inequality.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {F : ℤ[X]} {m : ℕ} {β : ℝ}

private lemma band_cost {H z L C : ℝ} {y : ℕ} (hy : 0 < y)
    (F : ℤ[X]) (m : ℕ) (β : ℝ) (S : Finset ℝ) :
    rho F (y^m) * (#S * (4*(L*C*2 * H * z^β * (y:ℝ)^((m:ℝ)*β))/↑(y^m))) =
      #S * (4*(L*C*2)) * H * z^β * (rho F (y^m) * (y:ℝ)^(-((m:ℝ)*(1-β)))) := by
  have hp : (0:ℝ) < y := by positivity
  rw [Nat.cast_pow,show -((m:ℝ)*(1-β)) = (m:ℝ)*β-m by ring,
    rpow_sub hp,rpow_natCast]
  ring

private lemma local_root_count (hf : Simple F) (hr : 0 < F.natDegree) (hF : F.Monic)
    (hm : 0 < m) (ha : 0 < β) (hg : 1 < (m:ℝ)*(1-β)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : ℤ) (H z : ℝ) (y : ℕ),
      0 < H → 0 < z → z ≤ 1 → 0 < y → (y:ℝ)^m ≤ H*z →
      Bound (fun p => InRange F m H z p y ∧ p.2 = b)
        (B*H*z^β * (rho F (y^m) * (y:ℝ)^(-((m:ℝ)*(1-β))))) := by
  obtain ⟨S,L,hL,h⟩ := real_bands hf hr
  obtain ⟨C,hC,hc⟩ := form_estimates F
  have hl := zero_lt_one.trans_le hL
  have hcp := zero_lt_one.trans_le hC
  have hu : β ≤ 1 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hm)
    linarith only [hg]
  refine ⟨#S * (4*(L*C*2)),by positivity,?_⟩
  intro b H z y hp hz hz' hy he
  have hy' : (1:ℝ) ≤ y := Nat.one_le_cast.mpr hy
  let W := L*C*2 * H * z^β * (y:ℝ)^((m:ℝ)*β)
  have hw : ((y^m:ℕ):ℝ) ≤ W := by
    rw [Nat.cast_pow]
    unfold W
    apply he.trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (one_le_rpow hy' (show 0 ≤ (m:ℝ)*β by positivity)))
    apply mul_le_mul _ _ hz.le (by positivity)
    · exact le_mul_of_one_le_left hp.le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hL hC) (by norm_num))
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hz hz' hu
  apply ((root_bands hF (pow_pos hy m) b S hw).weaken (band_cost hy F m β S).le).mono
  rintro p ⟨u,rfl⟩
  obtain ⟨t,ht,ht'⟩ := h p u.primitive
  refine ⟨u.primitive,rfl,u.divides,t,ht,?_⟩
  obtain ⟨h₁,h₂⟩ := hc hp u
  have hb := interpolate (by positivity) hz (zero_lt_one.trans_le hy') h₁ h₂ ha.le hu
  apply le_of_mul_le_mul_right _ (pow_pos hp F.natDegree)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le u.lower _) (abs_nonneg _)).trans
  apply ht'.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hb hl.le) u.upper (ht_nonneg _)
    (by positivity)).trans_eq
  unfold W
  ring

theorem local_count (hf : Simple F) (hr : 0 < F.natDegree) (hF : F.Monic)
    (hm : 2 ≤ m) (ha : 0 < β) (hg : 1 < (m:ℝ)*(1-β)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : ℤ) (H z : ℝ), 0 < H → 0 < z → z ≤ 1 →
      Bound (fun p => p.2 = b ∧ ∃ y : ℕ, InRange F m H z p y ∧ (y:ℝ)^m ≤ H*z)
        (B*H*z^β) := by
  obtain ⟨C,hC,h⟩ := local_root_count hf hr hF (by omega : 0 < m) ha hg
  let w (y : ℕ) := rho F (y^m) * (y:ℝ)^(-((m:ℝ)*(1-β)))
  have hs : Summable w := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have ht := summable_residues hF.ne_zero (power_divisors hf) (show 1 ≤ l by omega)
      (sub_pos.mpr hg)
    simpa only [add_sub_cancel,w] using ht
  have hw (y : ℕ) : 0 ≤ w y := mul_nonneg (rho_nonneg ..) (by positivity)
  have ht : 0 ≤ ∑' y, w y := tsum_nonneg hw
  refine ⟨C*(∑' y, w y)+1,by positivity,?_⟩
  intro b H z hp hz hz'
  let s := (Icc 1 ⌊H⌋₊).filter (fun y : ℕ => (y:ℝ)^m ≤ H*z)
  have hc (y : ℕ) (hy : y ∈ s) : Bound (fun p => InRange F m H z p y ∧ p.2 = b)
      (C*H*z^β * w y) :=
    h b H z y hp hz hz' (mem_Icc.mp (mem_filter.mp hy).1).1 (mem_filter.mp hy).2
  apply ((Bound.union hc).weaken (B := (C*(∑' y, w y)+1)*H*z^β) ?_).mono
  · rintro p ⟨he,y,u,hy⟩
    have hu : (y:ℝ) ≤ H := (le_self_pow₀ (Nat.one_le_cast.mpr u.root) (by omega : m ≠ 0)).trans
      (hy.trans (mul_le_of_le_one_right hp.le hz'))
    exact ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨u.root,Nat.le_floor hu⟩,hy⟩,u,he⟩
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs.sum_le_tsum s (fun y _ => hw y)) (by positivity)).trans
  rw [show C*H*z^β * ∑' y, w y = C*(∑' y, w y)*H*z^β by ring]
  gcongr
  linarith

end PowerTwists
