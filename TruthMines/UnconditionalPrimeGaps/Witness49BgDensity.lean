import TruthMines.UnconditionalPrimeGaps.Witness49BgG0
import TruthMines.UnconditionalPrimeGaps.Witness49BgG1a
import TruthMines.UnconditionalPrimeGaps.Witness49BgG1b
import TruthMines.UnconditionalPrimeGaps.Witness49BgG2a
import TruthMines.UnconditionalPrimeGaps.Witness49BgG2b
import TruthMines.UnconditionalPrimeGaps.Witness49BgG2c

/-!
# Certified `K = 49` Background Simplex Densities (Full 75-Entry Dispatch)

Assembles `inChebTube_bgDensity49` across all `(idx, p, q)` (`m = 45..49`)
from the six low-memory kernel shards.
-/

namespace TruthMines.UnconditionalPrimeGaps

open MeasureTheory Set Real
open scoped BigOperators

lemma bgDensity_comm_nonneg {T_extra : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (m_sub3 : ℕ) (p q : Fin (T_extra + 1)) {τ : ℝ} (hτ : 0 ≤ τ) :
    bgDensity g φ m_sub3 p q τ = bgDensity g φ m_sub3 q p τ := by
  have hw₀ : Continuous (siteJ1 g φ 0 0) := continuous_siteJ1 hg hφ 0 0
  unfold bgDensity
  refine Fin.cases ?_ (fun a => ?_) p
  · refine Fin.cases ?_ (fun b => ?_) q
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ, siteJ1_comm g φ b.succ 0]
  · refine Fin.cases ?_ (fun b => ?_) q
    · simp only [Fin.cases_zero, Fin.cases_succ, siteJ1_comm g φ a.succ 0]
    · simp only [Fin.cases_succ]
      rw [siteJ1_comm g φ a.succ b.succ, siteJ1_comm g φ a.succ 0, siteJ1_comm g φ b.succ 0]
      congr 2
      have h0a := continuous_siteJ1 hg hφ 0 a.succ
      have h0b := continuous_siteJ1 hg hφ 0 b.succ
      have hpow := continuous_conv0Pow hw₀ m_sub3
      have hc : conv0 (siteJ1 g φ 0 a.succ) (siteJ1 g φ 0 b.succ) =
          conv0 (siteJ1 g φ 0 b.succ) (siteJ1 g φ 0 a.succ) :=
        funext (fun x => conv0_comm _ _ x)
      rw [← conv0_assoc h0a h0b hpow hτ, hc, conv0_assoc h0b h0a hpow hτ]

def bgPairTable : ℕ → ℕ → List (List ℤ × ℕ)
  | 0, 0 => bg49_pair_0_0
  | 0, 1 => bg49_pair_0_1
  | 0, 2 => bg49_pair_0_2
  | 0, 3 => bg49_pair_0_3
  | 0, 4 => bg49_pair_0_4
  | 1, 1 => bg49_pair_1_1
  | 1, 2 => bg49_pair_1_2
  | 1, 3 => bg49_pair_1_3
  | 1, 4 => bg49_pair_1_4
  | 2, 2 => bg49_pair_2_2
  | 2, 3 => bg49_pair_2_3
  | 2, 4 => bg49_pair_2_4
  | 3, 3 => bg49_pair_3_3
  | 3, 4 => bg49_pair_3_4
  | _, _ => bg49_pair_4_4

def bgDensity49_data (idx : Fin 5) (p q : Fin 5) : List ℤ × ℕ :=
  (bgPairTable (min p.1 q.1) (max p.1 q.1)).getD idx.1 ([], 0)

private lemma inChebTube_bgDensity49_upper (idx : Fin 5) (p q : Fin 5) (hpq : p.1 ≤ q.1) :
    InChebTube 88 α49 (bgDensity49_data idx p q).1 (bgDensity49_data idx p q).2
      (bgDensity g49 φ49 (42 + idx.1) p q) := by
  have hg0 := getD_blocks4_eq (x0 := fastBg0Pair 84 (fastBuildPackedMat (cJ88_49 0 1) (eJ88_49 0 1) (l1Site88_49 0 1) 48 84 340))
    (x1 := fastBg0Pair 84 (fastBuildPackedMat (cJ88_49 0 2) (eJ88_49 0 2) (l1Site88_49 0 2) 48 84 340))
    (x2 := fastBg0Pair 84 (fastBuildPackedMat (cJ88_49 0 3) (eJ88_49 0 3) (l1Site88_49 0 3) 48 84 340))
    (x3 := fastBg0Pair 84 (fastBuildPackedMat (cJ88_49 0 4) (eJ88_49 0 4) (l1Site88_49 0 4) 48 84 340))
    rfl rfl rfl rfl rfl rfl fastComputeBgG0_eq ([], 0) idx
  have hg1a := getD_blocks2_eq rfl rfl fastComputeBgG1a_eq ([], 0) idx
  have hg1b := getD_blocks2_eq rfl rfl fastComputeBgG1b_eq ([], 0) idx
  have hg2a := getD_blocks2_eq rfl rfl fastComputeBgG2a_eq ([], 0) idx
  have hg24 : (fastBg2Pair 84
      (fastBuildPackedMat (cJ88_49 0 2) (eJ88_49 0 2) (l1Site88_49 0 2) 48 84 340)
      (fastBuildPackedMat (cJ88_49 0 4) (eJ88_49 0 4) (l1Site88_49 0 4) 48 84 340)
      (fastBuildPackedMat (cJ88_49 2 4) (eJ88_49 2 4) (l1Site88_49 2 4) 48 84 340)).getD idx.1 ([], 0) =
      bg49_pair_2_4.getD idx.1 ([], 0) :=
    congrArg (fun l => l.getD idx.1 ([], 0)) fastComputeBg_2_4_eq
  have hg33 : (fastBg2Pair 84
      (fastBuildPackedMat (cJ88_49 0 3) (eJ88_49 0 3) (l1Site88_49 0 3) 48 84 340)
      (fastBuildPackedMat (cJ88_49 0 3) (eJ88_49 0 3) (l1Site88_49 0 3) 48 84 340)
      (fastBuildPackedMat (cJ88_49 3 3) (eJ88_49 3 3) (l1Site88_49 3 3) 48 84 340)).getD idx.1 ([], 0) =
      bg49_pair_3_3.getD idx.1 ([], 0) :=
    congrArg (fun l => l.getD idx.1 ([], 0)) fastComputeBg_3_3_eq
  have hg34 : (fastBg2Pair 84
      (fastBuildPackedMat (cJ88_49 0 3) (eJ88_49 0 3) (l1Site88_49 0 3) 48 84 340)
      (fastBuildPackedMat (cJ88_49 0 4) (eJ88_49 0 4) (l1Site88_49 0 4) 48 84 340)
      (fastBuildPackedMat (cJ88_49 3 4) (eJ88_49 3 4) (l1Site88_49 3 4) 48 84 340)).getD idx.1 ([], 0) =
      bg49_pair_3_4.getD idx.1 ([], 0) :=
    congrArg (fun l => l.getD idx.1 ([], 0)) fastComputeBg_3_4_eq
  have hg44 : (fastBg2Pair 84
      (fastBuildPackedMat (cJ88_49 0 4) (eJ88_49 0 4) (l1Site88_49 0 4) 48 84 340)
      (fastBuildPackedMat (cJ88_49 0 4) (eJ88_49 0 4) (l1Site88_49 0 4) 48 84 340)
      (fastBuildPackedMat (cJ88_49 4 4) (eJ88_49 4 4) (l1Site88_49 4 4) 48 84 340)).getD idx.1 ([], 0) =
      bg49_pair_4_4.getD idx.1 ([], 0) :=
    congrArg (fun l => l.getD idx.1 ([], 0)) fastComputeBg_4_4_eq
  revert hpq
  fin_cases p <;> fin_cases q <;> intro hpq
  · have hw := inChebTube_W43_49 ⟨idx.1 + 2, by omega⟩
    have hfn : conv0Pow (siteJ1 g49 φ49 0 0) (42 + (idx.1 + 2)) =
        bgDensity g49 φ49 (42 + idx.1) 0 0 := by
      ext x; unfold bgDensity; simp only [Fin.cases_zero]
      have h1 : 42 + (idx.1 + 2) = 42 + idx.1 + 2 := by omega
      rw [h1]
    rw [hfn] at hw
    exact inChebTube_of_pair_eq (bg49_pair_0_0_eq idx) hw
  · exact inChebTube_of_pair_eq hg0.1 (inChebTube_fastBg0Pair 48 84 340 0 idx)
  · exact inChebTube_of_pair_eq hg0.2.1 (inChebTube_fastBg0Pair 48 84 340 1 idx)
  · exact inChebTube_of_pair_eq hg0.2.2.1 (inChebTube_fastBg0Pair 48 84 340 2 idx)
  · exact inChebTube_of_pair_eq hg0.2.2.2 (inChebTube_fastBg0Pair 48 84 340 3 idx)
  · exact absurd hpq (by decide)
  · exact inChebTube_of_pair_eq hg1a.1 (inChebTube_fastBg2Pair 48 84 340 0 0 idx)
  · exact inChebTube_of_pair_eq hg1a.2 (inChebTube_fastBg2Pair 48 84 340 0 1 idx)
  · exact inChebTube_of_pair_eq hg1b.1 (inChebTube_fastBg2Pair 48 84 340 0 2 idx)
  · exact inChebTube_of_pair_eq hg1b.2 (inChebTube_fastBg2Pair 48 84 340 0 3 idx)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact inChebTube_of_pair_eq hg2a.1 (inChebTube_fastBg2Pair 48 84 340 1 1 idx)
  · exact inChebTube_of_pair_eq hg2a.2 (inChebTube_fastBg2Pair 48 84 340 1 2 idx)
  · exact inChebTube_of_pair_eq hg24 (inChebTube_fastBg2Pair 48 84 340 1 3 idx)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact inChebTube_of_pair_eq hg33 (inChebTube_fastBg2Pair 48 84 340 2 2 idx)
  · exact inChebTube_of_pair_eq hg34 (inChebTube_fastBg2Pair 48 84 340 2 3 idx)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact absurd hpq (by decide)
  · exact inChebTube_of_pair_eq hg44 (inChebTube_fastBg2Pair 48 84 340 3 3 idx)

theorem inChebTube_bgDensity49 (idx : Fin 5) (p q : Fin 5) :
    InChebTube 88 α49 (bgDensity49_data idx p q).1 (bgDensity49_data idx p q).2
      (bgDensity g49 φ49 (42 + idx.1) p q) := by
  rcases le_total p.1 q.1 with hpq | hqp
  · exact inChebTube_bgDensity49_upper idx p q hpq
  · have hsym_data : bgDensity49_data idx p q = bgDensity49_data idx q p := by
      dsimp [bgDensity49_data]; rw [Nat.min_comm, Nat.max_comm]
    rw [hsym_data]
    have hup := inChebTube_bgDensity49_upper idx q p hqp
    have hg : Continuous g49 := continuous_evalChebScaled 54 α49 cg49
    have hφ : ∀ a, Continuous (φ49 a) := fun a => continuous_evalChebScaled 54 α49 (cphis49 a)
    refine ⟨continuous_bgDensity hg hφ (42 + idx.1) p q, fun τ hτ => ?_⟩
    rw [bgDensity_comm_nonneg hg hφ (42 + idx.1) p q hτ.1]
    exact hup.2 τ hτ

end TruthMines.UnconditionalPrimeGaps
