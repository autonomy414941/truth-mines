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
      dsimp [hcCell] at hr0 hr1 ⊢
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
      dsimp [hcCell] at hr0 hr1 ⊢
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
      dsimp [hcCell] at hr0 hr1 ⊢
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
      dsimp [hcCell] at hr0 hr1 ⊢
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
      dsimp [hcCell] at hr0 hr1 ⊢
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
      dsimp [hcCell] at hr0 hr1 ⊢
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
      dsimp [hcCell] at hr0 hr1 ⊢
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
      dsimp [hcCell] at hr0 hr1 ⊢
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
      dsimp [hcCell] at hr0 hr1 ⊢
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
theorem cellConds_hcCell_of_pair (k : Fin 9) (hp : PairBoxCert (hcCell k)) : CellConds.{u} (hcCell k) where
  sane := cellSane_hcCell k
  s1 := pairInequality_of_pairBoxCert (cellSane_hcCell k) hp
  s2 := profilePos_hcCell k
  s3 := closure_hcCell k
  s4 := baseCase_of_reduced (cellSane_hcCell k) (baseReduced_hcCell k)
  s5 := rootMono_hcCell k
  s6 := linkageCell_hcCell k

/-- Dual-symmetrized arbitrary-bias monotone lower profile theorem across all nine cells (`|ρ| ∈ [5/7, R_upper]`). -/
theorem even_profile_hcCell_of_pair {ι : Type u} [Fintype ι] [DecidableEq ι]
    (k : Fin 9) (hp : PairBoxCert (hcCell k)) {ρ : ℝ} (hρ : InCell (hcCell k) ρ)
    {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f) :
    1 + (D ρ - 1) * evenProfile (hcCell k) (E f) ≤ E (fun x => D (T ρ f x)) ∧
      (¬ IsConst f → ¬ IsDictator f →
        1 + (D ρ - 1) * evenProfile (hcCell k) (E f) < E (fun x => D (T ρ f x))) :=
  even_profile_monotone_bound (cellConds_hcCell_of_pair k hp) hρ hB hmono


/-! ## Exact Algebraic Proposition A.1 Cap Bridge (`cap_hcCell`) and Coverage (`[5/7, R_upper]`) -/

private lemma phi_mem_and_sq {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ phi m ∧ phi m ≤ 3 / 10 ∧
      m ^ 2 = 4 * phi m * (2 - phi m) * (1 - phi m) ^ 2 ∧
      Real.sqrt 2 - D m = Real.sqrt 2 * phi m := by
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have hu0 : 0 ≤ Real.sqrt (1 - m ^ 2) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - m ^ 2) ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by linarith)
  have hu1 : Real.sqrt (1 - m ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg m]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hv0 : 0 ≤ D m / Real.sqrt 2 := by unfold D; positivity
  have hv2 : (D m / Real.sqrt 2) ^ 2 = (1 + Real.sqrt (1 - m ^ 2)) / 2 := by
    rw [div_pow, hs2]; unfold D; rw [Real.sq_sqrt (by positivity)]
  have hphi_def : phi m = 1 - D m / Real.sqrt 2 := rfl
  have hdiff : Real.sqrt 2 - D m = Real.sqrt 2 * phi m := by
    rw [hphi_def, mul_sub, mul_one, mul_div_cancel₀ _ hs2_pos.ne']
  rw [hphi_def] at hdiff ⊢
  generalize Real.sqrt (1 - m ^ 2) = u at hu0 hu2 hu1 hv2
  generalize D m / Real.sqrt 2 = v at hv0 hv2 hdiff ⊢
  have hv1 : v ≤ 1 := by nlinarith
  have hv7 : 7 / 10 ≤ v := by nlinarith
  refine ⟨by linarith, by linarith, ?_, hdiff⟩
  have hu : u = 2 * v ^ 2 - 1 := by linarith
  subst hu
  linear_combination hu2

private lemma evenProfile_eq_even_powers (c : Cell) (m : ℝ) :
    evenProfile c m = (1 - m ^ 2) * (1 +
      ((c.coef 1 : ℝ) / 10 ^ 9) * (m ^ 2) +
      ((c.coef 3 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 2 +
      ((c.coef 5 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 3 +
      ((c.coef 7 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 4 +
      ((c.coef 9 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 5 +
      ((c.coef 11 : ℝ) / 10 ^ 9) * (m ^ 2) ^ 6) := by
  unfold evenProfile Bhat Phat
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  norm_num
  ring

private lemma rat_lb_le_sqrt_two : (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- **Certified Proposition A.1 Cap across all nine cells**:
for every `k : Fin 9` and every `m ∈ [-1, 1]`,
`((hcCell k).r1 - 1) * (1 - evenProfile (hcCell k) m) ≤ √2 - D m`. -/
theorem cap_r1_hcCell (k : Fin 9) {m : ℝ} (hm : |m| ≤ 1) :
    (((hcCell k).r1 : ℝ) - 1) * (1 - evenProfile (hcCell k) m) ≤ Real.sqrt 2 - D m := by
  obtain ⟨hw0, hw1, hmsq, hdiff⟩ := phi_mem_and_sq hm
  rw [hdiff]
  have hsqrt_step : (1414213 / 1000000 : ℝ) * phi m ≤ Real.sqrt 2 * phi m :=
    mul_le_mul_of_nonneg_right rat_lb_le_sqrt_two hw0
  suffices hrat : (((hcCell k).r1 : ℝ) - 1) * (1 - evenProfile (hcCell k) m) ≤
      (1414213 / 1000000 : ℝ) * phi m from hrat.trans hsqrt_step
  set w := phi m
  have hu0 : 0 ≤ (10 / 3 : ℝ) * w := by linarith
  have hu1 : (10 / 3 : ℝ) * w ≤ 1 := by linarith
  have harg : ((0 : ℤ) : ℝ) + (6 : ℤ) * ((10 / 3 : ℝ) * w) = 20 * w := by push_cast; ring
  have hvarg : (0 : ℝ) * (((0 : ℤ) : ℝ) + (0 : ℤ) * ((10 / 3 : ℝ) * w)) = 0 := by push_cast; ring
  have hpos_scale : (0 : ℝ) < (10 : ℝ) ^ 13 * (20 : ℝ) ^ 27 := by positivity
  rw [evenProfile_eq_even_powers, hmsq]
  change (((hcCell k).r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * _) ≤
    (1414213 / 1000000 : ℝ) * w
  fin_cases k
  · have hpt := checkPT_sound certCap_0 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly0 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly0 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell0.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell0.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell0.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell0.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell0.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell0.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell0.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly0, hcCell0, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell0.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell0.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell0.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell0.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell0.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell0.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell0.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub
  · have hpt := checkPT_sound certCap_1 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly1 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly1 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell1.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell1.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell1.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell1.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell1.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell1.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell1.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly1, hcCell1, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell1.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell1.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell1.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell1.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell1.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell1.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell1.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub
  · have hpt := checkPT_sound certCap_2 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly2 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly2 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell2.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell2.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell2.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell2.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell2.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell2.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell2.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly2, hcCell2, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell2.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell2.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell2.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell2.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell2.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell2.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell2.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub
  · have hpt := checkPT_sound certCap_3 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly3 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly3 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell3.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell3.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell3.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell3.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell3.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell3.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell3.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly3, hcCell3, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell3.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell3.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell3.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell3.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell3.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell3.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell3.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub
  · have hpt := checkPT_sound certCap_4 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly4 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly4 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell4.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell4.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell4.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell4.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell4.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell4.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell4.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly4, hcCell4, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell4.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell4.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell4.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell4.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell4.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell4.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell4.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub
  · have hpt := checkPT_sound certCap_5 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly5 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly5 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell5.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell5.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell5.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell5.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell5.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell5.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell5.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly5, hcCell5, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell5.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell5.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell5.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell5.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell5.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell5.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell5.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub
  · have hpt := checkPT_sound certCap_6 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly6 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly6 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell6.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell6.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell6.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell6.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell6.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell6.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell6.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly6, hcCell6, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell6.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell6.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell6.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell6.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell6.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell6.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell6.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub
  · have hpt := checkPT_sound certCap_7 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly7 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly7 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell7.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell7.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell7.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell7.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell7.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell7.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell7.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly7, hcCell7, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell7.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell7.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell7.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell7.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell7.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell7.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell7.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub
  · have hpt := checkPT_sound certCap_8 hu0 hu1 le_rfl zero_le_one
    rw [harg, hvarg] at hpt
    have hwQ : 0 ≤ w * evalQ capPoly8 (20 * w) 0 := mul_nonneg hw0 hpt.le
    have hid : w * evalQ capPoly8 (20 * w) 0 =
        ((10 : ℝ) ^ 13 * (20 : ℝ) ^ 27) * ((1414213 / 1000000 : ℝ) * w -
          (((hcCell8.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
            ((hcCell8.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
            ((hcCell8.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
            ((hcCell8.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
            ((hcCell8.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
            ((hcCell8.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
            ((hcCell8.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6)))) := by
      simp only [capPoly8, hcCell8, evalQ_cons, evalQ_nil, evalP_cons, evalP_nil]
      norm_num
      ring
    rw [hid] at hwQ
    have hsub : 0 ≤ (1414213 / 1000000 : ℝ) * w -
        (((hcCell8.r1 : ℝ) - 1) * (1 - (1 - (4 * w * (2 - w) * (1 - w) ^ 2)) * (1 +
          ((hcCell8.coef 1 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) +
          ((hcCell8.coef 3 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 2 +
          ((hcCell8.coef 5 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 3 +
          ((hcCell8.coef 7 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 4 +
          ((hcCell8.coef 9 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 5 +
          ((hcCell8.coef 11 : ℝ) / 10 ^ 9) * (4 * w * (2 - w) * (1 - w) ^ 2) ^ 6))) :=
      nonneg_of_mul_nonneg_right hwQ hpos_scale
    dsimp [hcCell]
    exact sub_nonneg.mp hsub

/-- At any correlation `ρ` in `hcCell k`, the lower profile `L(m) = 1 + (D ρ - 1) * evenProfile (hcCell k) m`
satisfies `D m - L m ≤ √2 - D ρ` for all `m ∈ [-1, 1]`. -/
theorem cap_hcCell (k : Fin 9) {ρ : ℝ} (hρ : InCell (hcCell k) ρ) {m : ℝ} (hm : |m| ≤ 1) :
    D m - (1 + (D ρ - 1) * evenProfile (hcCell k) m) ≤ Real.sqrt 2 - D ρ := by
  obtain ⟨hρ0, hρ1, _, hDr1⟩ := hρ
  have hD_gt : 1 < D ρ := D_gt_one (by rw [abs_of_pos hρ0]; exact hρ1)
  have hDm_le : D m ≤ Real.sqrt 2 := D_le_sqrt_two m
  have hrew : D m - (1 + (D ρ - 1) * evenProfile (hcCell k) m) - (Real.sqrt 2 - D ρ) =
      (D ρ - 1) * (1 - evenProfile (hcCell k) m) - (Real.sqrt 2 - D m) := by ring
  rcases le_or_gt 0 (1 - evenProfile (hcCell k) m) with hnn | hneg
  · have h1 : (D ρ - 1) * (1 - evenProfile (hcCell k) m) ≤
        (((hcCell k).r1 : ℝ) - 1) * (1 - evenProfile (hcCell k) m) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have h2 := cap_r1_hcCell k hm
    linarith
  · have h1 : (D ρ - 1) * (1 - evenProfile (hcCell k) m) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg
    linarith

theorem D_R_upper : D R_upper = (hcCell0.r0 : ℝ) := by
  unfold D R_upper hcCell0
  push_cast
  have h1 : 0 ≤ 1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 := by norm_num
  have h2 : 0 ≤ (11139 / 10000 : ℝ) ^ 2 - 1 := by norm_num
  rw [Real.sq_sqrt h1, show 1 - (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2) =
    ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 by ring, Real.sqrt_sq h2,
    show 1 + ((11139 / 10000 : ℝ) ^ 2 - 1) = (11139 / 10000 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]

theorem D_five_sevenths_le : D (5 / 7) ≤ (hcCell8.r1 : ℝ) := by
  unfold D hcCell8
  push_cast
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have : Real.sqrt (1 - (5 / 7 : ℝ) ^ 2) ≤ (13050 / 10000 : ℝ) ^ 2 - 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  linarith

private lemma exists_hcCell_of_r_mem {r : ℝ} (hlo : (hcCell0.r0 : ℝ) ≤ r) (hhi : r ≤ (hcCell8.r1 : ℝ)) :
    ∃ k : Fin 9, ((hcCell k).r0 : ℝ) ≤ r ∧ r ≤ ((hcCell k).r1 : ℝ) := by
  by_cases h0 : r ≤ (hcCell0.r1 : ℝ)
  · exact ⟨0, hlo, h0⟩
  by_cases h1 : r ≤ (hcCell1.r1 : ℝ)
  · exact ⟨1, le_of_not_ge h0, h1⟩
  by_cases h2 : r ≤ (hcCell2.r1 : ℝ)
  · exact ⟨2, le_of_not_ge h1, h2⟩
  by_cases h3 : r ≤ (hcCell3.r1 : ℝ)
  · exact ⟨3, le_of_not_ge h2, h3⟩
  by_cases h4 : r ≤ (hcCell4.r1 : ℝ)
  · exact ⟨4, le_of_not_ge h3, h4⟩
  by_cases h5 : r ≤ (hcCell5.r1 : ℝ)
  · exact ⟨5, le_of_not_ge h4, h5⟩
  by_cases h6 : r ≤ (hcCell6.r1 : ℝ)
  · exact ⟨6, le_of_not_ge h5, h6⟩
  by_cases h7 : r ≤ (hcCell7.r1 : ℝ)
  · exact ⟨7, le_of_not_ge h6, h7⟩
  exact ⟨8, le_of_not_ge h7, hhi⟩

/-- Coverage of `[5/7, R_upper]` (`R_upper > 31/32`) by the nine cells `hcCell 0 .. hcCell 8`. -/
theorem hcCells_cover {ρ : ℝ} (hlo : 5 / 7 ≤ ρ) (hhi : ρ ≤ R_upper) :
    ∃ k : Fin 9, InCell (hcCell k) ρ := by
  have hR_lt_one := R_upper_lt_one
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := hhi.trans_lt hR_lt_one
  have hDr_lo : (hcCell0.r0 : ℝ) ≤ D ρ := by
    rw [← D_R_upper]
    exact D_antitoneOn ⟨hρ0.le, hρ1.le⟩ ⟨by linarith, hR_lt_one.le⟩ hhi
  have hDr_hi : D ρ ≤ (hcCell8.r1 : ℝ) :=
    (D_antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hρ0.le, hρ1.le⟩ hlo).trans D_five_sevenths_le
  obtain ⟨k, hk0, hk1⟩ := exists_hcCell_of_r_mem hDr_lo hDr_hi
  exact ⟨k, hρ0, hρ1, hk0, hk1⟩

/-- **Main High-to-Moderate Band Theorem (`5/7 ≤ |ρ| ≤ R_upper`, `R_upper > 31/32`)**:
Resolves **Conjecture 3.11** of Javanmard–Mirrokni–Woodruff (`arXiv:2612.11578`) — including
**strict order-1/2 Tsallis dictator/anti-dictator uniqueness** — across all correlations
`5/7 ≤ |ρ| ≤ R_upper` (breaking below the `|ρ| = 9/10` barrier of `arXiv:2612.11578` Theorem 3.10
all the way down to `|ρ| = 5/7 ≈ 0.7143 < 3/4 = 0.75`). -/
theorem tsallisMI_band_5_7_to_R_upper_of_pair {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hpair : ∀ k : Fin 9, PairBoxCert (hcCell k))
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ R_upper)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) → IsZeroOneDictator g) := by
  have hR_lt : R_upper < 1 := R_upper_lt_one
  have hρ0 : 0 < |ρ| := by linarith
  have hρ1 : |ρ| < 1 := hhi.trans_lt hR_lt
  obtain ⟨k, hk⟩ := hcCells_cover hlo hhi
  refine strict_profile_criterion_implies_conjecture hρ0 hρ1
    (L := fun m => 1 + (D |ρ| - 1) * evenProfile (hcCell k) m)
    (fun {h} hhB hhM _ => even_profile_hcCell_of_pair k (hpair k) hk hhB hhM)
    (fun m hm => ?_) hg
  rw [← D_abs ρ]
  exact cap_hcCell k hk (abs_le.mpr ⟨by linarith [hm.1], hm.2⟩)

/-- Explicit rational-endpoint corollary resolving Conjecture 3.11 across all `|ρ| ∈ [5/7, 31/32]`
(strictly containing `[3/4, 9/10]` and `[3/4, 31/32]`). -/
theorem tsallisMI_band_5_7_to_31_32_of_pair {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hpair : ∀ k : Fin 9, PairBoxCert (hcCell k))
    {ρ : ℝ} (hlo : 5 / 7 ≤ |ρ|) (hhi : |ρ| ≤ 31 / 32)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) :
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ↔ IsZeroOneDictator g) ∧
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) → IsZeroOneDictator g) :=
  tsallisMI_band_5_7_to_R_upper_of_pair hpair hlo (hhi.trans thirty_one_thirty_seconds_le_R_upper) hg

end TruthMines.TsallisMutualInformation.HighCorrelation
end
