module

public import TruthMines.Results.LocalCurvatureSpectrum.Descending
public import TruthMines.Results.LocalCurvatureSpectrum.Homogeneous
public import Mathlib.Data.Finset.Sort

@[expose] public noncomputable section

namespace TruthMines.Results.LocalCurvatureSpectrum

open LocalBettiGrowth CategoryTheory Finset
open LocalBettiGrowth.ComplexTensor

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev rates (ms : List (RatedModule R)) : List ℝ := ms.map RatedModule.r

theorem rates_one_le (ms : List (RatedModule R)) : ∀ r∈rates ms, 1 ≤ r := by
  intro r hr
  obtain ⟨M,_,rfl⟩ := List.mem_map.mp hr
  exact M.one_le

namespace MaximalGenerators

variable (G : MaximalGenerators R)

theorem baseUnitBound (i : ℕ) : G.baseTheory.value i (unitCpx R) ≤ (G.koszulTotal:ℝ) := by
  change G.length (unitCpx R) (i:ℤ) ≤ _
  by_cases hi : i ≤ G.e
  · unfold LocalBettiGrowth.MaximalGenerators.length LocalBettiGrowth.MaximalGenerators.koszulTotal
    let z : ℕ → ℕ := fun j =>
      (Module.length R ((tensor G.complex.obj (unitCpx R).obj).homology (-(j:ℤ)))).toNat
    have hz : z i ≤ ∑ j∈range (G.e+1), z j :=
      single_le_sum (fun j _ => Nat.zero_le (z j)) (mem_range.mpr (by omega))
    exact_mod_cast hz
  · rw [G.baseSingle_vanish _ _ (by omega)]
    positivity

/-- The geometric convolution with heterogeneous rates has a uniform
free-unit upper bound in terms of complete homogeneous coefficients. -/
theorem rateTheory_upper (ms : List (RatedModule R)) (hn : ms≠[]) (i : ℕ) :
    (rateTheory G ms).value i (unitCpx R) ≤ (G.koszulTotal:ℝ)*((i+1:ℕ):ℝ)*homogeneous (rates ms) i := by
  induction ms generalizing i with
  | nil => exact (hn rfl).elim
  | cons M ms ih =>
    have h := averageValue_upper M.X M.positive M.rate_pos M.upper M.mean
      (rateTheory G ms) i (unitCpx R)
    change averageValue M.X M.mean (rateTheory G ms) i (unitCpx R) ≤ _
    apply h.trans
    by_cases ht : ms=[]
    · subst ms
      change (∑ j∈range (i+1), M.r^j*G.baseTheory.value ((i:ℤ)-j) (unitCpx R)) ≤ _
      change _ ≤ (G.koszulTotal:ℝ)*((i+1:ℕ):ℝ)*homogeneous [M.r] i
      rw [homogeneous_single]
      calc
        _ ≤ ∑ j∈range (i+1), M.r^i*(G.koszulTotal:ℝ) := by
          apply sum_le_sum
          intro j hj
          have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
          rw [← Nat.cast_sub hj']
          exact mul_le_mul (pow_le_pow_right₀ M.one_le hj') (baseUnitBound G (i-j))
            (G.baseTheory.nonneg _ _) (pow_nonneg M.rate_pos.le _)
        _ = _ := by simp [nsmul_eq_mul]; ring
    · change _ ≤ (G.koszulTotal:ℝ)*((i+1:ℕ):ℝ)*homogeneous (M.r::rates ms) i
      have he : homogeneous (M.r::rates ms) i =
          ∑ j∈range (i+1), M.r^j*homogeneous (rates ms) (i-j) := rfl
      calc
        _ ≤ ∑ j∈range (i+1), M.r^j*((G.koszulTotal:ℝ)*((i-j+1:ℕ):ℝ)*
            homogeneous (rates ms) (i-j)) := by
          apply sum_le_sum
          intro j hj
          rw [← Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
          exact mul_le_mul_of_nonneg_left (ih ht (i-j)) (pow_nonneg M.rate_pos.le j)
        _ ≤ ∑ j∈range (i+1), M.r^j*((G.koszulTotal:ℝ)*((i+1:ℕ):ℝ)*
            homogeneous (rates ms) (i-j)) := by
          apply sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg M.rate_pos.le j)
          apply mul_le_mul_of_nonneg_right _ (homogeneous_nonneg _ (rates_one_le ms) _)
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact_mod_cast (show i-j+1 ≤ i+1 by omega)
        _ = _ := by
          rw [he,mul_sum]
          apply sum_congr rfl
          intro j _
          ring

/-- Exact residue convolution and its nonzero zeroth initial coefficient
give the matching homogeneous lower bound. -/
theorem rateTheory_lower (ms : List (RatedModule R)) (i : ℕ) :
    homogeneous (rates ms) i ≤ (rateTheory G ms).value i (residueCpx R) := by
  induction ms generalizing i with
  | nil =>
    by_cases hi : i=0
    · subst i
      change homogeneous [] 0 ≤ G.length (residueCpx R) 0
      rw [homogeneous_zero,G.baseResidueZero]
    · change homogeneous [] i ≤ _
      have hz : homogeneous [] i=0 := by simp [homogeneous,hi]
      rw [hz]
      exact G.baseTheory.nonneg _ _
  | cons M ms ih =>
    change (∑ j∈range (i+1), M.r^j*homogeneous (rates ms) (i-j)) ≤ averageValue M.X M.mean (rateTheory G ms) i (residueCpx R)
    rw [averageValue_residue M.X M.positive M.rate_pos M.upper M.mean]
    apply sum_le_sum
    intro j hj
    rw [← Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
    exact mul_le_mul_of_nonneg_left (ih (i-j)) (pow_nonneg M.rate_pos.le j)

/-- The ring-only bound on the number of arbitrary distinct positive
finite curvature values. -/
def curvatureBound : ℕ := (G.e+1)^2*G.koszulTotal*G.residueTotal

theorem count_rates (ms : List (RatedModule R)) (hs : ms.Pairwise (fun M N => M.r < N.r)) :
    ms.length ≤ curvatureBound G := by
  by_cases hn : ms=[]
  · simp [hn]
  let F := rateTheory G ms
  let k := LocalBettiGrowth.MaximalGenerators.residueModule R
  let H := homogeneous (rates ms)
  have hrates := rates_one_le ms
  have hne : rates ms≠[] := by simpa using hn
  have hmono := homogeneous_mono (rates ms) hrates hne
  have hpos : 0 < H G.e := homogeneous_pos (rates ms) hrates hne _
  have V := (rateTheory_vanish G ms hs).1
  have hvanish : F.value ((G.e:ℤ)+1) (unitCpx R)=0 := V _ (by omega)
  have hlast : F.value (G.e+1:ℕ) (residueCpx R) ≤ ∑ j∈range (G.e+1), (k.rank (j+1):ℝ)*F.value ((G.e-j:ℕ):ℤ) (unitCpx R) := by
    have h := F.tensorBound k.freeCpx (unitCpx R) (G.e+1)
    rw [LengthTheory.tensorUnit_value,F.quasiIso _ _ k.pointCpx k.augmentation] at h
    rw [sum_range_succ',Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one,
      hvanish,mul_zero,add_zero] at h
    apply h.trans
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ G.e := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [show (G.e:ℤ)+1-((j+1:ℕ):ℤ)=(G.e-j:ℕ) by rw [Nat.cast_sub hj',Nat.cast_add,Nat.cast_one]; ring]
    exact le_rfl
  have hv : H (G.e+1) ≤ (G.koszulTotal:ℝ)*((G.e+1:ℕ):ℝ)*(G.residueTotal:ℝ)*H G.e := by
    apply (rateTheory_lower G ms (G.e+1)).trans
    apply hlast.trans
    calc
      _ ≤ ∑ j∈range (G.e+1), (k.rank (j+1):ℝ)*
          ((G.koszulTotal:ℝ)*((G.e+1:ℕ):ℝ)*H G.e) := by
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply (rateTheory_upper G ms hn (G.e-j)).trans
        have he : ((G.e-j+1:ℕ):ℝ) ≤ ((G.e+1:ℕ):ℝ) := by exact_mod_cast (show G.e-j+1 ≤ G.e+1 by omega)
        have hh : H (G.e-j) ≤ H G.e := hmono (by omega)
        have hnn : 0 ≤ H (G.e-j) := homogeneous_nonneg _ hrates _
        exact mul_le_mul (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) hh hnn (by positivity)
      _ = _ := by
        rw [← sum_mul,← Nat.cast_sum]
        change (G.residueTotal:ℝ)*_ = _
        ring
  have hc := homogeneous_count (rates ms) hrates G.e
  simp only [rates,List.length_map] at hc
  change (ms.length:ℝ)*H G.e ≤ ((G.e+1:ℕ):ℝ)*H (G.e+1) at hc
  have hmul : (ms.length:ℝ)*H G.e ≤ (curvatureBound G:ℝ)*H G.e := by
    apply hc.trans
    apply (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (G.e+1))).trans_eq
    simp only [curvatureBound,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    ring
  exact_mod_cast (le_of_mul_le_mul_right hmul hpos)

end MaximalGenerators

end TruthMines.Results.LocalCurvatureSpectrum
