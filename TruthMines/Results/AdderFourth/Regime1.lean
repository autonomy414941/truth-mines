module

public import TruthMines.Results.AdderFourth.Regime1Compact
public import TruthMines.Results.AdderFourth.Regime1CertAux
public import TruthMines.Results.AdderFourth.Regime1Cert00
public import TruthMines.Results.AdderFourth.Regime1Cert01
public import TruthMines.Results.AdderFourth.Regime1Cert02
public import TruthMines.Results.AdderFourth.Regime1Cert03
public import TruthMines.Results.AdderFourth.Regime1Cert04
public import TruthMines.Results.AdderFourth.Regime1Cert05
public import TruthMines.Results.AdderFourth.Regime1Cert06
public import TruthMines.Results.AdderFourth.Regime1Cert07
public import TruthMines.Results.AdderFourth.Regime1Cert08
public import TruthMines.Results.AdderFourth.Regime1Cert09
public import TruthMines.Results.AdderFourth.Regime1Cert10
public import TruthMines.Results.AdderFourth.Regime1Cert11
public import TruthMines.Results.AdderFourth.Regime1Cert12
public import TruthMines.Results.AdderFourth.Regime1Cert13
public import TruthMines.Results.AdderFourth.Regime1Cert14
public import TruthMines.Results.AdderFourth.Regime1Cert15
public import TruthMines.Results.AdderFourth.Regime1Cert16
public import TruthMines.Results.AdderFourth.Regime1Cert17
public import TruthMines.Results.AdderFourth.Regime1Cert18
public import TruthMines.Results.AdderFourth.Regime1Cert19
public import TruthMines.Results.AdderFourth.Regime1Cert20
public import TruthMines.Results.AdderFourth.Regime1Cert21
public import TruthMines.Results.AdderFourth.Regime1Cert22
public import TruthMines.Results.AdderFourth.Regime1Cert23
public import TruthMines.Results.AdderFourth.Regime1Cert24
public import TruthMines.Results.AdderFourth.Regime1Cert25
public import TruthMines.Results.AdderFourth.Regime1Cert26
public import TruthMines.Results.AdderFourth.Regime1Cert27
public import TruthMines.Results.AdderFourth.Regime1Cert28
public import TruthMines.Results.AdderFourth.Regime1Cert29
public import TruthMines.Results.AdderFourth.Regime1Cert30
public import TruthMines.Results.AdderFourth.Regime1Cert31
public import TruthMines.Results.AdderFourth.Regime1Cert32
public import TruthMines.Results.AdderFourth.Regime1Cert33
public import TruthMines.Results.AdderFourth.Regime1Cert34
public import TruthMines.Results.AdderFourth.Regime1Cert35
public import TruthMines.Results.AdderFourth.Regime1Cert36
public import TruthMines.Results.AdderFourth.Regime1Cert37
public import TruthMines.Results.AdderFourth.Regime1Cert38
public import TruthMines.Results.AdderFourth.Regime1Cert39
public import TruthMines.Results.AdderFourth.Regime1Cert40
public import TruthMines.Results.AdderFourth.Regime1Cert41
public import TruthMines.Results.AdderFourth.Regime1Cert42
public import TruthMines.Results.AdderFourth.Regime1Cert43
public import TruthMines.Results.AdderFourth.Regime1Cert44
public import TruthMines.Results.AdderFourth.Regime1Cert45
public import TruthMines.Results.AdderFourth.Regime1Cert46
public import TruthMines.Results.AdderFourth.Regime1Cert47

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderFourth.Regime1

open Finset Function Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

private theorem checkLDLRange_append {k0 m n k1 km : Nat}
    (hk1 : k0 + m = k1) (hkm : m + n = km)
    (hm : checkLDLRange k0 m = true) (hn : checkLDLRange k1 n = true) :
    checkLDLRange k0 km = true := by
  subst hk1; subst hkm
  induction m generalizing k0 with
  | zero => simpa using hn
  | succ m ih =>
    simp only [checkLDLRange, Bool.and_eq_true] at hm
    rw [Nat.succ_add]; simp only [checkLDLRange, Bool.and_eq_true]
    exact ⟨hm.1, ih hm.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hn)⟩

private theorem checkTailRange_append {k0 m n k1 km : Nat}
    (hk1 : k0 + m = k1) (hkm : m + n = km)
    (hm : checkTailRange k0 m = true) (hn : checkTailRange k1 n = true) :
    checkTailRange k0 km = true := by
  subst hk1; subst hkm
  induction m generalizing k0 with
  | zero => simpa using hn
  | succ m ih =>
    simp only [checkTailRange, Bool.and_eq_true] at hm
    rw [Nat.succ_add]; simp only [checkTailRange, Bool.and_eq_true]
    exact ⟨hm.1, ih hm.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hn)⟩

private theorem checkCompactRange_append {k0 m n k1 km : Nat}
    (hk1 : k0 + m = k1) (hkm : m + n = km)
    (hm : checkCompactRange k0 m = true) (hn : checkCompactRange k1 n = true) :
    checkCompactRange k0 km = true := by
  subst hk1; subst hkm
  induction m generalizing k0 with
  | zero => simpa using hn
  | succ m ih =>
    simp only [checkCompactRange, Bool.and_eq_true] at hm
    rw [Nat.succ_add]; simp only [checkCompactRange, Bool.and_eq_true]
    exact ⟨hm.1, ih hm.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hn)⟩

private theorem regime1_ldl_all : checkLDLRange 0 880 = true :=
  checkLDLRange_append rfl rfl
    (checkLDLRange_append rfl rfl regime1_ldl_0 regime1_ldl_220)
    (checkLDLRange_append rfl rfl regime1_ldl_440 regime1_ldl_660)

private theorem regime1_tail_all : checkTailRange 0 88 = true :=
  checkTailRange_append rfl rfl regime1_tail_0 regime1_tail_44

private theorem regime1_group_0 : checkCompactRange 0 11 = true :=
  checkCompactRange_append rfl rfl
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_0_2 regime1_compact_2_2) regime1_compact_4_2)
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_6_2 regime1_compact_8_2) regime1_compact_10_1)
private theorem regime1_group_1 : checkCompactRange 11 11 = true :=
  checkCompactRange_append rfl rfl
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_11_2 regime1_compact_13_2) regime1_compact_15_2)
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_17_2 regime1_compact_19_2) regime1_compact_21_1)
private theorem regime1_group_2 : checkCompactRange 22 11 = true :=
  checkCompactRange_append rfl rfl
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_22_2 regime1_compact_24_2) regime1_compact_26_2)
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_28_2 regime1_compact_30_2) regime1_compact_32_1)
private theorem regime1_group_3 : checkCompactRange 33 11 = true :=
  checkCompactRange_append rfl rfl
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_33_2 regime1_compact_35_2) regime1_compact_37_2)
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_39_2 regime1_compact_41_2) regime1_compact_43_1)
private theorem regime1_group_4 : checkCompactRange 44 11 = true :=
  checkCompactRange_append rfl rfl
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_44_2 regime1_compact_46_2) regime1_compact_48_2)
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_50_2 regime1_compact_52_2) regime1_compact_54_1)
private theorem regime1_group_5 : checkCompactRange 55 11 = true :=
  checkCompactRange_append rfl rfl
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_55_2 regime1_compact_57_2) regime1_compact_59_2)
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_61_2 regime1_compact_63_2) regime1_compact_65_1)
private theorem regime1_group_6 : checkCompactRange 66 11 = true :=
  checkCompactRange_append rfl rfl
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_66_2 regime1_compact_68_2) regime1_compact_70_2)
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_72_2 regime1_compact_74_2) regime1_compact_76_1)
private theorem regime1_group_7 : checkCompactRange 77 11 = true :=
  checkCompactRange_append rfl rfl
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_77_2 regime1_compact_79_2) regime1_compact_81_2)
    (checkCompactRange_append rfl rfl (checkCompactRange_append rfl rfl regime1_compact_83_2 regime1_compact_85_2) regime1_compact_87_1)

theorem exists_bounded_kernel1 (v : Param) (hb : v.b ≤ 11 / 50) :
    ∃ κ : Kernel 3 5 8, κ.Bounded v.a v.C ∧ κ.Attains v.a v.C := by
  obtain ⟨hSe, hMo⟩ := checkLDLRange_sound hb regime1_ldl_all
  obtain ⟨κ, hW, hatt⟩ := exists_kernel1 v hb hSe hMo
  refine ⟨κ, ?_, hatt⟩
  refine bounded_of_W1_second_deriv v (by linarith) hW fun w hw c hc0 ↦ ?_
  rcases le_or_gt c (7 / 4 : ℝ) with hc_hi | hc_gt
  · exact checkCompactRange_sound
      regime1_group_0 regime1_group_1 regime1_group_2 regime1_group_3
      regime1_group_4 regime1_group_5 regime1_group_6 regime1_group_7
      v hb hw hc0 hc_hi
  · exact checkTailRange_sound regime1_tail_all v hb hw hc_gt.le

theorem power_sum_lower_regime1 {n : ℕ} {a : ℝ}
    (ha_lo : 1 < a) (ha_hi : a ≤ (61 / 50 : ℝ)) (p : Law (Word n)) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (fun _ : Fin 4 ↦ p)) s ^ a := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  obtain ⟨κ, hbound, hatt⟩ := exists_bounded_kernel1 v (by simp [v]; linarith)
  rw [← hva]
  exact κ.power_sum_lower_of_kernel v.a_gt_one v.a_le_two v.C_pos hbound hatt p

end TruthMines.Results.AdderFourth.Regime1
