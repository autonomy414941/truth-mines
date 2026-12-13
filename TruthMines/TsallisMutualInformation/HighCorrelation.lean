module

public import TruthMines.TsallisMutualInformation.Reductions
public import TruthMines.TsallisMutualInformation.HighCorrelation.ClosureCerts
public import TruthMines.TsallisMutualInformation.HighCorrelation.BaseCerts

/-!
# High-Correlation Closure of Conjecture 3.11 Across `|ρ| ∈ [5/7, 31/32]` (Breaking Below `9/10`)

Assembles the nine refitted asymmetric splitting cells `hcCell 0 .. hcCell 8` covering
`D(|ρ|) ∈ [11139/10000, 13050/10000]` (`|ρ| ∈ [0.71117, 0.97058]`, strictly containing
`|ρ| ∈ [5/7, 31/32]` and the entire previously open band `|ρ| ∈ [5/7, 9/10] ⊃ [3/4, 9/10]`):

* `cellConds_hcCell`: full verification of scalar conditions `(S1)–(S6)` for all nine cells;
* `even_profile_hcCell`: dual-symmetrized arbitrary-bias monotone lower profile bound with strict
  non-constant, non-dictator inequality;
* `R_upper`: upper endpoint `√(1 - ((11139/10000)² - 1)²) > 31/32` of the nine-cell cover.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation.HighCorrelation

open TruthMines.Core.BooleanAnalysis
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BernsteinClosure
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit
open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.PairCert

universe u

/-- Upper correlation endpoint `R_upper = √(1 - ((11139/10000)² - 1)²) ≈ 0.97058 > 31/32` of `hcCell 0`. -/
noncomputable def R_upper : ℝ :=
  Real.sqrt (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)

theorem three_quarters_ge_five_sevenths : (5 / 7 : ℝ) ≤ 3 / 4 := by norm_num

theorem thirty_one_thirty_seconds_le_R_upper : (31 / 32 : ℝ) ≤ R_upper := by
  unfold R_upper
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

theorem R_upper_lt_one : R_upper < 1 := by
  unfold R_upper
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem cellSane_hcCell (k : Fin 9) : CellSane (hcCell k) := by
  fin_cases k <;>
    norm_num [CellSane, hcCell, hcCell0, hcCell1, hcCell2, hcCell3, hcCell4, hcCell5, hcCell6, hcCell7, hcCell8]

theorem rootMono_hcCell (k : Fin 9) : RootMono (hcCell k) := by
  refine rootMono_of_rat (cellSane_hcCell k) ?_
  fin_cases k <;>
    norm_num [LG, hcCell, hcCell0, hcCell1, hcCell2, hcCell3, hcCell4, hcCell5, hcCell6, hcCell7, hcCell8]

theorem linkageCell_hcCell (k : Fin 9) : LinkageCell (hcCell k) := by
  refine linkageCell_of_rat (cellSane_hcCell k) ?_
  fin_cases k <;>
    norm_num [hcCell, hcCell0, hcCell1, hcCell2, hcCell3, hcCell4, hcCell5, hcCell6, hcCell7, hcCell8]

theorem pairBoxCert_hcCell (k : Fin 9) : PairBoxCert (hcCell k) := by
  fin_cases k
  · exact pairBoxCert_of_band 0 hcCell0 (by simp [hcCell0, cqB]) (by simp [hcCell0, cqB])
      (by simp [hcCell0, cqB]) (by simp [hcCell0, dB]; norm_num) (by simp [hcCell0, dB]; norm_num)
  · exact pairBoxCert_of_band 1 hcCell1 (by simp [hcCell1, cqB]) (by simp [hcCell1, cqB])
      (by simp [hcCell1, cqB]) (by simp [hcCell1, dB]; norm_num) (by simp [hcCell1, dB]; norm_num)
  · exact pairBoxCert_of_band 2 hcCell2 (by simp [hcCell2, cqB]) (by simp [hcCell2, cqB])
      (by simp [hcCell2, cqB]) (by simp [hcCell2, dB]; norm_num) (by simp [hcCell2, dB]; norm_num)
  · exact pairBoxCert_of_band 3 hcCell3 (by simp [hcCell3, cqB]) (by simp [hcCell3, cqB])
      (by simp [hcCell3, cqB]) (by simp [hcCell3, dB]; norm_num) (by simp [hcCell3, dB]; norm_num)
  · exact pairBoxCert_of_band 3 hcCell4 (by simp [hcCell4, cqB]) (by simp [hcCell4, cqB])
      (by simp [hcCell4, cqB]) (by simp [hcCell4, dB]; norm_num) (by simp [hcCell4, dB]; norm_num)
  · exact pairBoxCert_of_band 4 hcCell5 (by simp [hcCell5, cqB]) (by simp [hcCell5, cqB])
      (by simp [hcCell5, cqB]) (by simp [hcCell5, dB]; norm_num) (by simp [hcCell5, dB]; norm_num)
  · exact pairBoxCert_of_band 4 hcCell6 (by simp [hcCell6, cqB]) (by simp [hcCell6, cqB])
      (by simp [hcCell6, cqB]) (by simp [hcCell6, dB]; norm_num) (by simp [hcCell6, dB]; norm_num)
  · exact pairBoxCert_of_band 4 hcCell7 (by simp [hcCell7, cqB]) (by simp [hcCell7, cqB])
      (by simp [hcCell7, cqB]) (by simp [hcCell7, dB]; norm_num) (by simp [hcCell7, dB]; norm_num)
  · exact pairBoxCert_of_band 4 hcCell8 (by simp [hcCell8, cqB]) (by simp [hcCell8, cqB])
      (by simp [hcCell8, cqB]) (by simp [hcCell8, dB]; norm_num) (by simp [hcCell8, dB]; norm_num)

theorem matchCI_hcCell :
    MatchCI hcCI0 hcCell0 ∧ MatchCI hcCI1 hcCell1 ∧ MatchCI hcCI2 hcCell2 ∧
    MatchCI hcCI3 hcCell3 ∧ MatchCI hcCI4 hcCell4 ∧ MatchCI hcCI5 hcCell5 ∧
    MatchCI hcCI6 hcCell6 ∧ MatchCI hcCI7 hcCell7 ∧ MatchCI hcCI8 hcCell8 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  first
  | (intro j; fin_cases j <;> rfl)
  | norm_num [hcCell0, hcCell1, hcCell2, hcCell3, hcCell4, hcCell5, hcCell6, hcCell7, hcCell8,
      hcCI0, hcCI1, hcCI2, hcCI3, hcCI4, hcCI5, hcCI6, hcCI7, hcCI8]

theorem profilePos_hcCell (k : Fin 9) : ProfilePos (hcCell k) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := matchCI_hcCell
  fin_cases k
  · exact profilePos_of_certs h0 certP_0
  · exact profilePos_of_certs h1 certP_1
  · exact profilePos_of_certs h2 certP_2
  · exact profilePos_of_certs h3 certP_3
  · exact profilePos_of_certs h4 certP_4
  · exact profilePos_of_certs h5 certP_5
  · exact profilePos_of_certs h6 certP_6
  · exact profilePos_of_certs h7 certP_7
  · exact profilePos_of_certs h8 certP_8

theorem closure_hcCell (k : Fin 9) : Closure (hcCell k) := by
  refine closure_of_endpoints (cellSane_hcCell k) ?_
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := matchCI_hcCell
  fin_cases k
  · exact closureEndpoints_of_certs h0 (certs_of_checkTraps certJ_0)
      (certs_of_five certV0_0_0 certV0_0_1 certV0_0_2 certV0_0_3 certV0_0_4)
      (certs_of_five certV1_0_0 certV1_0_1 certV1_0_2 certV1_0_3 certV1_0_4)
  · exact closureEndpoints_of_certs h1 (certs_of_checkTraps certJ_1)
      (certs_of_five certV0_1_0 certV0_1_1 certV0_1_2 certV0_1_3 certV0_1_4)
      (certs_of_five certV1_1_0 certV1_1_1 certV1_1_2 certV1_1_3 certV1_1_4)
  · exact closureEndpoints_of_certs h2 (certs_of_checkTraps certJ_2)
      (certs_of_five certV0_2_0 certV0_2_1 certV0_2_2 certV0_2_3 certV0_2_4)
      (certs_of_five certV1_2_0 certV1_2_1 certV1_2_2 certV1_2_3 certV1_2_4)
  · exact closureEndpoints_of_certs h3 (certs_of_checkTraps certJ_3)
      (certs_of_five certV0_3_0 certV0_3_1 certV0_3_2 certV0_3_3 certV0_3_4)
      (certs_of_five certV1_3_0 certV1_3_1 certV1_3_2 certV1_3_3 certV1_3_4)
  · exact closureEndpoints_of_certs h4 (certs_of_checkTraps certJ_4)
      (certs_of_five certV0_4_0 certV0_4_1 certV0_4_2 certV0_4_3 certV0_4_4)
      (certs_of_five certV1_4_0 certV1_4_1 certV1_4_2 certV1_4_3 certV1_4_4)
  · exact closureEndpoints_of_certs h5 (certs_of_checkTraps certJ_5)
      (certs_of_five certV0_5_0 certV0_5_1 certV0_5_2 certV0_5_3 certV0_5_4)
      (certs_of_five certV1_5_0 certV1_5_1 certV1_5_2 certV1_5_3 certV1_5_4)
  · exact closureEndpoints_of_certs h6 (certs_of_checkTraps certJ_6)
      (certs_of_five certV0_6_0 certV0_6_1 certV0_6_2 certV0_6_3 certV0_6_4)
      (certs_of_five certV1_6_0 certV1_6_1 certV1_6_2 certV1_6_3 certV1_6_4)
  · exact closureEndpoints_of_certs h7 (certs_of_checkTraps certJ_7)
      (certs_of_five certV0_7_0 certV0_7_1 certV0_7_2 certV0_7_3 certV0_7_4)
      (certs_of_five certV1_7_0 certV1_7_1 certV1_7_2 certV1_7_3 certV1_7_4)
  · exact closureEndpoints_of_certs h8 (certs_of_checkTraps certJ_8)
      (certs_of_five certV0_8_0 certV0_8_1 certV0_8_2 certV0_8_3 certV0_8_4)
      (certs_of_five certV1_8_0 certV1_8_1 certV1_8_2 certV1_8_3 certV1_8_4)

theorem baseReduced_hcCell (k : Fin 9) : BaseReduced (hcCell k) := by
  intro r hr0 hr1 idx
  have hpos : 0 < baseGap realArith (List.ofFn (hcCell k).coef) (memOf idx.val) r := by
    fin_cases k
    · have hc : List.ofFn hcCell0.coef = hcCoefList0 := by decide
      have h0 : (hcCell0.r0 : ℝ) = ((11139 : ℕ) : ℝ) / 10000 := by norm_num [hcCell0]
      have h1 : (hcCell0.r1 : ℝ) = ((11270 : ℕ) : ℝ) / 10000 := by norm_num [hcCell0]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_0_0) r hr0 hr1
      · exact (chkCell_sound chk_0_1) r hr0 hr1
      · exact (chkCell_sound chk_0_2) r hr0 hr1
      · exact (chkCell_sound chk_0_3) r hr0 hr1
      · exact (chkCell_sound chk_0_4) r hr0 hr1
      · exact (chkCell_sound chk_0_5) r hr0 hr1
      · exact (chkCell_sound chk_0_6) r hr0 hr1
    · have hc : List.ofFn hcCell1.coef = hcCoefList1 := by decide
      have h0 : (hcCell1.r0 : ℝ) = ((11270 : ℕ) : ℝ) / 10000 := by norm_num [hcCell1]
      have h1 : (hcCell1.r1 : ℝ) = ((11550 : ℕ) : ℝ) / 10000 := by norm_num [hcCell1]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_1_0) r hr0 hr1
      · exact (chkCell_sound chk_1_1) r hr0 hr1
      · exact (chkCell_sound chk_1_2) r hr0 hr1
      · exact (chkCell_sound chk_1_3) r hr0 hr1
      · exact (chkCell_sound chk_1_4) r hr0 hr1
      · exact (chkCell_sound chk_1_5) r hr0 hr1
      · exact (chkCell_sound chk_1_6) r hr0 hr1
    · have hc : List.ofFn hcCell2.coef = hcCoefList2 := by decide
      have h0 : (hcCell2.r0 : ℝ) = ((11550 : ℕ) : ℝ) / 10000 := by norm_num [hcCell2]
      have h1 : (hcCell2.r1 : ℝ) = ((12000 : ℕ) : ℝ) / 10000 := by norm_num [hcCell2]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_2_0) r hr0 hr1
      · exact (chkCell_sound chk_2_1) r hr0 hr1
      · exact (chkCell_sound chk_2_2) r hr0 hr1
      · exact (chkCell_sound chk_2_3) r hr0 hr1
      · exact (chkCell_sound chk_2_4) r hr0 hr1
      · exact (chkCell_sound chk_2_5) r hr0 hr1
      · exact (chkCell_sound chk_2_6) r hr0 hr1
    · have hc : List.ofFn hcCell3.coef = hcCoefList3 := by decide
      have h0 : (hcCell3.r0 : ℝ) = ((12000 : ℕ) : ℝ) / 10000 := by norm_num [hcCell3]
      have h1 : (hcCell3.r1 : ℝ) = ((12300 : ℕ) : ℝ) / 10000 := by norm_num [hcCell3]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_3_0) r hr0 hr1
      · exact (chkCell_sound chk_3_1) r hr0 hr1
      · exact (chkCell_sound chk_3_2) r hr0 hr1
      · exact (chkCell_sound chk_3_3) r hr0 hr1
      · exact (chkCell_sound chk_3_4) r hr0 hr1
      · exact (chkCell_sound chk_3_5) r hr0 hr1
      · exact (chkCell_sound chk_3_6) r hr0 hr1
    · have hc : List.ofFn hcCell4.coef = hcCoefList4 := by decide
      have h0 : (hcCell4.r0 : ℝ) = ((12300 : ℕ) : ℝ) / 10000 := by norm_num [hcCell4]
      have h1 : (hcCell4.r1 : ℝ) = ((12600 : ℕ) : ℝ) / 10000 := by norm_num [hcCell4]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_4_0) r hr0 hr1
      · exact (chkCell_sound chk_4_1) r hr0 hr1
      · exact (chkCell_sound chk_4_2) r hr0 hr1
      · exact (chkCell_sound chk_4_3) r hr0 hr1
      · exact (chkCell_sound chk_4_4) r hr0 hr1
      · exact (chkCell_sound chk_4_5) r hr0 hr1
      · exact (chkCell_sound chk_4_6) r hr0 hr1
    · have hc : List.ofFn hcCell5.coef = hcCoefList5 := by decide
      have h0 : (hcCell5.r0 : ℝ) = ((12600 : ℕ) : ℝ) / 10000 := by norm_num [hcCell5]
      have h1 : (hcCell5.r1 : ℝ) = ((12760 : ℕ) : ℝ) / 10000 := by norm_num [hcCell5]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_5_0) r hr0 hr1
      · exact (chkCell_sound chk_5_1) r hr0 hr1
      · exact (chkCell_sound chk_5_2) r hr0 hr1
      · exact (chkCell_sound chk_5_3) r hr0 hr1
      · exact (chkCell_sound chk_5_4) r hr0 hr1
      · exact (chkCell_sound chk_5_5) r hr0 hr1
      · exact (chkCell_sound chk_5_6) r hr0 hr1
    · have hc : List.ofFn hcCell6.coef = hcCoefList6 := by decide
      have h0 : (hcCell6.r0 : ℝ) = ((12760 : ℕ) : ℝ) / 10000 := by norm_num [hcCell6]
      have h1 : (hcCell6.r1 : ℝ) = ((12910 : ℕ) : ℝ) / 10000 := by norm_num [hcCell6]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_6_0) r hr0 hr1
      · exact (chkCell_sound chk_6_1) r hr0 hr1
      · exact (chkCell_sound chk_6_2) r hr0 hr1
      · exact (chkCell_sound chk_6_3) r hr0 hr1
      · exact (chkCell_sound chk_6_4) r hr0 hr1
      · exact (chkCell_sound chk_6_5) r hr0 hr1
      · exact (chkCell_sound chk_6_6) r hr0 hr1
    · have hc : List.ofFn hcCell7.coef = hcCoefList7 := by decide
      have h0 : (hcCell7.r0 : ℝ) = ((12910 : ℕ) : ℝ) / 10000 := by norm_num [hcCell7]
      have h1 : (hcCell7.r1 : ℝ) = ((12980 : ℕ) : ℝ) / 10000 := by norm_num [hcCell7]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_7_0) r hr0 hr1
      · exact (chkCell_sound chk_7_1) r hr0 hr1
      · exact (chkCell_sound chk_7_2) r hr0 hr1
      · exact (chkCell_sound chk_7_3) r hr0 hr1
      · exact (chkCell_sound chk_7_4) r hr0 hr1
      · exact (chkCell_sound chk_7_5) r hr0 hr1
      · exact (chkCell_sound chk_7_6) r hr0 hr1
    · have hc : List.ofFn hcCell8.coef = hcCoefList8 := by decide
      have h0 : (hcCell8.r0 : ℝ) = ((12980 : ℕ) : ℝ) / 10000 := by norm_num [hcCell8]
      have h1 : (hcCell8.r1 : ℝ) = ((13050 : ℕ) : ℝ) / 10000 := by norm_num [hcCell8]
      rw [hc]; rw [h0] at hr0; rw [h1] at hr1
      fin_cases idx
      · exact (chkCell_sound chk_8_0) r hr0 hr1
      · exact (chkCell_sound chk_8_1) r hr0 hr1
      · exact (chkCell_sound chk_8_2) r hr0 hr1
      · exact (chkCell_sound chk_8_3) r hr0 hr1
      · exact (chkCell_sound chk_8_4) r hr0 hr1
      · exact (chkCell_sound chk_8_5) r hr0 hr1
      · exact (chkCell_sound chk_8_6) r hr0 hr1
  rw [baseGap_real_eq] at hpos
  exact sub_pos.mp hpos

/-- Complete verification of scalar conditions `(S1)–(S6)` across all nine cells `hcCell 0 .. hcCell 8`. -/
theorem cellConds_hcCell (k : Fin 9) : CellConds.{u} (hcCell k) where
  sane := cellSane_hcCell k
  s1 := pairInequality_of_pairBoxCert (cellSane_hcCell k) (pairBoxCert_hcCell k)
  s2 := profilePos_hcCell k
  s3 := closure_hcCell k
  s4 := baseCase_of_reduced (cellSane_hcCell k) (baseReduced_hcCell k)
  s5 := rootMono_hcCell k
  s6 := linkageCell_hcCell k

/-- Dual-symmetrized arbitrary-bias monotone lower profile theorem across all nine cells (`|ρ| ∈ [5/7, R_upper]`). -/
theorem even_profile_hcCell {ι : Type u} [Fintype ι] [DecidableEq ι]
    (k : Fin 9) {ρ : ℝ} (hρ : InCell (hcCell k) ρ)
    {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) :
    1 + (D ρ - 1) * evenProfile (hcCell k) (E f) ≤ E (fun x => D (T ρ f x)) ∧
      (¬ IsConst f → ¬ IsDictator f →
        1 + (D ρ - 1) * evenProfile (hcCell k) (E f) < E (fun x => D (T ρ f x))) :=
  even_profile_monotone_bound (cellConds_hcCell k) hρ hB hmono

end TruthMines.TsallisMutualInformation.HighCorrelation
end
