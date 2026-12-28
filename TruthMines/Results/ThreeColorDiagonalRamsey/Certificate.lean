module

public import TruthMines.Results.DiagonalRamsey.FinalPrices
public import TruthMines.Results.ThreeColorDiagonalRamsey.OneColor
public import TruthMines.Results.ThreeColorDiagonalRamsey.TripleDescent
public import TruthMines.Results.ThreeColorDiagonalRamsey.TripleGrid

/-!
# Certified three-color correlation enclosure and low-degree simplex bound

This module verifies the degree-18 three-color Schur–Gram polynomial profile `tripleProfile`
over `tripleGrid`, certifies the three-move price inequality at the extreme degree-simplex
vertex `(0.353, 0.353, 0.2939)`, extends `TriplePrices` across the continuous degree simplex
`{0.16 ≤ p_c ≤ 0.353, 0.9999 ≤ p₀ + p₁ + p₂}` via `tripleMoveSum_le_vertex`, and derives the
Case B low-degree exponential bound `|S| ≤ exp (val UB_int * k + C_B)` with
`val UB_int = 3.15987475327 < log (118 / 5)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.ThreeColorDiagonalRamsey

open Finset Real
open scoped Classical
open TruthMines.Results.DiagonalRamsey
open TruthMines.Results.DiagonalRamsey.Twin

/-! ## Kernel verification of the three-color polynomial enclosure -/

def tripleProfile : TripleProfile where
  z := 37 / 100
  C := 655 / 1000
  A := 300891 / 1000000
  B := 175064 / 1000000
  w := 8 / 1000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem tripleProfile_valid : tripleProfile.Valid :=
  TripleProfile.check_sound (vs := tripleGrid) (by decide +kernel)

/-! ## Extreme-vertex price certificate and simplex extension -/

def pHi_int : ℕ := 35300000000
def pLo_int : ℕ := 29390000000
def zB_int : ℕ := 37000000000
def JB_int : ℕ := 425000100000
def uB_int : ℕ := 734650000000
def ldZ_int : ℕ := 46203545959
def UB_int : ℕ := 315987475327

def logsHi : Cert.Logs where
  inv := 104128722205
  boost := 51769714484

def logsLo : Cert.Logs where
  inv := 122451570556
  boost := 63601138321

private lemma tripleMoveTerm_le_of_cert {u J z pA pB pC ld r d : ℕ}
    {xA yB yC : Cert.Logs}
    (hz : z < Cert.scale) (hr : 0 < r)
    (hxA : xA.Valid pA z) (hyB : yB.Valid pB z) (hyC : yC.Valid pC z)
    (hld : Cert.minus (Cert.scale - z) Cert.scale ld)
    (hplus : Cert.plus Cert.scale r d)
    (hineq :
      J * xA.inv * Cert.scale ^ 2 +
        J * (pB * Cert.scale + (Cert.scale - pB) * z) * yB.boost +
        J * (pC * Cert.scale + (Cert.scale - pC) * z) * yC.boost +
        (5 * Cert.excess + d) * Cert.scale ^ 3 ≤
      u * Cert.scale ^ 3 +
        J * (Cert.scale - pB) * (Cert.scale - z) * ld +
        J * (Cert.scale - pC) * (Cert.scale - z) * ld) :
    tripleMoveTerm (Cert.val u) (Cert.val J) (Cert.val z)
      (Cert.val pA) (Cert.val pB) (Cert.val pC) ≤ Cert.val r := by
  have hh := (Nat.cast_le (α := ℝ)).mpr hineq
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sub hyB.upper.le, Nat.cast_sub hyC.upper.le, Nat.cast_sub hz.le] at hh
  have hs := Cert.scale_pos
  have halg :
      Cert.val J * Cert.val xA.inv +
        Cert.val J * (Cert.val pB + (1 - Cert.val pB) * Cert.val z) * Cert.val yB.boost +
        Cert.val J * (Cert.val pC + (1 - Cert.val pC) * Cert.val z) * Cert.val yC.boost +
        (5 * Cert.val Cert.excess + Cert.val d) ≤
      Cert.val u +
        Cert.val J * (1 - Cert.val pB) * (1 - Cert.val z) * Cert.val ld +
        Cert.val J * (1 - Cert.val pC) * (1 - Cert.val z) * Cert.val ld := by
    unfold Cert.val
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (Cert.scale : ℝ) ^ 4 by positivity)
    field_simp
    linarith only [hh]
  rw [Cert.excess_val] at halg
  have hpB_pos : 0 < Cert.val pB := by linarith [hyB.lower]
  have hpC_pos : 0 < Cert.val pC := by linarith [hyC.lower]
  have hpB1 : 0 < 1 - Cert.val pB := sub_pos.mpr (Cert.val_lt_one hyB.upper)
  have hpC1 : 0 < 1 - Cert.val pC := sub_pos.mpr (Cert.val_lt_one hyC.upper)
  have hz1 : 0 < 1 - Cert.val z := sub_pos.mpr (Cert.val_lt_one hz)
  have hz0 := Cert.val_nn z
  have hJ0 := Cert.val_nn J
  have heB : Cert.val pB * boost (Cert.val pB) (Cert.val z) =
      Cert.val pB + (1 - Cert.val pB) * Cert.val z := by
    unfold boost; field_simp; ring
  have heC : Cert.val pC * boost (Cert.val pC) (Cert.val z) =
      Cert.val pC + (1 - Cert.val pC) * Cert.val z := by
    unfold boost; field_simp; ring
  have hld' := (Cert.log_complement hld hz).le
  have hdr' : exp (-Cert.val d) ≤ Cert.val r :=
    (exp_neg_lt_of_plus hplus hr (by decide)).le
  unfold tripleMoveTerm
  refine (exp_le_exp.mpr ?_).trans hdr'
  unfold full partialCost charge
  rw [heB, heC]
  linarith only [halg,
    mul_le_mul_of_nonneg_left hxA.full hJ0,
    mul_le_mul_of_nonneg_left hyB.partialLog
      (show 0 ≤ Cert.val J * (Cert.val pB + (1 - Cert.val pB) * Cert.val z) by positivity),
    mul_le_mul_of_nonneg_left hyC.partialLog
      (show 0 ≤ Cert.val J * (Cert.val pC + (1 - Cert.val pC) * Cert.val z) by positivity),
    mul_le_mul_of_nonneg_left hld'
      (show 0 ≤ Cert.val J * (1 - Cert.val pB) * (1 - Cert.val z) by positivity),
    mul_le_mul_of_nonneg_left hld'
      (show 0 ≤ Cert.val J * (1 - Cert.val pC) * (1 - Cert.val z) by positivity)]

theorem vertex_tripleMoveSum_le :
    tripleMoveSum (Cert.val uB_int) (4.25 + 0.000001) (37 / 100)
      0.353 0.353 (0.9999 - 2 * 0.353) ≤ 65497 / 100000 := by
  have hz_lt : zB_int < Cert.scale := by decide
  have hHi : logsHi.Valid pHi_int zB_int := Cert.Logs.sound (by decide +kernel) hz_lt
  have hLo : logsLo.Valid pLo_int zB_int := Cert.Logs.sound (by decide +kernel) hz_lt
  have hld : Cert.minus (Cert.scale - zB_int) Cert.scale ldZ_int := by decide +kernel
  have m0 : tripleMoveTerm (Cert.val uB_int) (Cert.val JB_int) (Cert.val zB_int)
      (Cert.val pHi_int) (Cert.val pHi_int) (Cert.val pLo_int) ≤ Cert.val 16680286652 :=
    tripleMoveTerm_le_of_cert (d := 179094260386) hz_lt (by decide) hHi hHi hLo hld
      (by decide +kernel) (by decide)
  have m1 : tripleMoveTerm (Cert.val uB_int) (Cert.val JB_int) (Cert.val zB_int)
      (Cert.val pHi_int) (Cert.val pLo_int) (Cert.val pHi_int) ≤ Cert.val 16680286652 :=
    tripleMoveTerm_le_of_cert (d := 179094260386) hz_lt (by decide) hHi hLo hHi hld
      (by decide +kernel) (by decide)
  have m2 : tripleMoveTerm (Cert.val uB_int) (Cert.val JB_int) (Cert.val zB_int)
      (Cert.val pLo_int) (Cert.val pHi_int) (Cert.val pHi_int) ≤ Cert.val 32099140960 :=
    tripleMoveTerm_le_of_cert (d := 113634091759) hz_lt (by decide) hLo hHi hHi hld
      (by decide +kernel) (by decide)
  have hJ_eq : (4.25 + 0.000001 : ℝ) = Cert.val JB_int := by
    norm_num [Cert.val, JB_int, Cert.scale]
  have hz_eq : (37 / 100 : ℝ) = Cert.val zB_int := by
    norm_num [Cert.val, zB_int, Cert.scale]
  have hpHi_eq : (0.353 : ℝ) = Cert.val pHi_int := by
    norm_num [Cert.val, pHi_int, Cert.scale]
  have hpLo_eq : (0.9999 - 2 * 0.353 : ℝ) = Cert.val pLo_int := by
    norm_num [Cert.val, pLo_int, Cert.scale]
  unfold tripleMoveSum
  rw [hJ_eq, hz_eq, hpLo_eq, hpHi_eq]
  refine (add_le_add (add_le_add m0 m1) m2).trans ?_
  norm_num [Cert.val, Cert.scale]

theorem simplex_triplePrices {p₀ p₁ p₂ : ℝ}
    (hp0_lo : 0.16 ≤ p₀) (hp1_lo : 0.16 ≤ p₁) (hp2_lo : 0.16 ≤ p₂)
    (hp0_hi : p₀ ≤ 0.353) (hp1_hi : p₁ ≤ 0.353) (hp2_hi : p₂ ≤ 0.353)
    (hsum : 0.9999 ≤ p₀ + p₁ + p₂) :
    TriplePrices tripleProfile (37 / 100) (65497 / 100000)
      p₀ p₁ p₂ (4.25 + 0.000001) (Cert.val uB_int) := by
  have h16 : -log 0.16 < 1.84 := by
    have hh := Cert.inv_log (n := 16000000000) (x := 184000000000) (by decide +kernel) (by decide)
    norm_num [Cert.val, Cert.scale] at hh
    linarith
  have h119 : log 1.19 ≤ 0.19 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.19)]
  have he100k : exp 11.45 ≤ 100000 := by
    have hh := Cert.diagonal_log (n := 100000) (d := 1) (x := 1145000000000)
      (by decide +kernel) (by decide) (by decide)
    norm_num [Cert.val, Cert.scale] at hh
    exact ((lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 100000)).mp (by linarith)).le
  have hfull_le : ∀ {x : ℝ}, 0.16 ≤ x → full x (4.25 + 0.000001) ≤ 11.45 := by
    intro x hx
    have hlogx : -log x ≤ 1.84 :=
      (neg_le_neg (log_le_log (by norm_num) hx)).trans h16.le
    unfold full
    linarith
  have hmoves : tripleMoveSum (Cert.val uB_int) (4.25 + 0.000001) (37 / 100) p₀ p₁ p₂ ≤
      65497 / 100000 :=
    (tripleMoveSum_le_vertex (p_hi := 0.353) (S_min := 0.9999)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsum hp0_hi hp1_hi hp2_hi).trans vertex_tripleMoveSum_le
  refine ⟨tripleProfile_valid, ?_, ?_, hmoves,
    (exp_le_exp.mpr (hfull_le hp0_lo)).trans he100k,
    (exp_le_exp.mpr (hfull_le hp1_lo)).trans he100k,
    (exp_le_exp.mpr (hfull_le hp2_lo)).trans he100k,
    (exp_le_exp.mpr (by linarith)).trans he100k,
    (exp_le_exp.mpr (by linarith)).trans he100k⟩
  · norm_num [tripleProfile]
  · norm_num [tripleProfile]

/-! ## Finite simplex discretization and Case B low-degree bound -/

private abbrev Bucket := ℕ × ℕ × ℕ

private def ValidBucket (b : Bucket) : Prop :=
  29397 ≤ b.1 ∧ b.1 ≤ 35300 ∧
  29397 ≤ b.2.1 ∧ b.2.1 ≤ 35300 ∧
  29397 ≤ b.2.2 ∧ b.2.2 ≤ 35300 ∧
  99997 ≤ b.1 + b.2.1 + b.2.2

private instance : DecidablePred ValidBucket := fun _ ↦ inferInstance

@[irreducible] private def bucketBox : Finset Bucket :=
  (Finset.Icc 29397 35300) ×ˢ ((Finset.Icc 29397 35300) ×ˢ (Finset.Icc 29397 35300))

private lemma bucketBox_nonempty : bucketBox.Nonempty := by
  unfold bucketBox
  refine ⟨(29397, 29397, 29397), ?_⟩
  simp only [mem_product, mem_Icc]
  norm_num

private lemma mem_bucketBox {b : Bucket} (h : ValidBucket b) : b ∈ bucketBox := by
  obtain ⟨l0, u0, l1, u1, l2, u2, _⟩ := h
  unfold bucketBox
  simp only [mem_product, mem_Icc]
  exact ⟨⟨l0, u0⟩, ⟨l1, u1⟩, ⟨l2, u2⟩⟩

private lemma card_bucketBox : bucketBox.card = 5904 ^ 3 := by
  unfold bucketBox
  simp only [card_product, Nat.card_Icc]
  norm_num

private def epsB : ℝ := 1 / (2 * (5904 ^ 3 : ℝ))

private lemma bucket_joint_log (b : Bucket) (hb : ValidBucket b) :
    ∃ K_b : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (G₀ G₁ G₂ : SimpleGraph ι) (C₂ : ℝ) (X W : Finset ι) (k : ℕ),
      (∀ v i : ι, v ≠ i →
        (G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
        (¬ G₀.Adj v i ∧ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
        (¬ G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ G₂.Adj v i)) →
      X ⊆ W → W.Nonempty →
      Avoid G₀ W k → Avoid G₁ W k → Avoid G₂ W k →
      (∀ Y' i, Avoid G₀ Y' i → Avoid G₁ Y' k → Avoid G₂ Y' k →
        (Y'.card : ℝ) ≤ exp (Cert.val A2_int * i + Cert.val B2_int * k + C₂)) →
      (∀ Y' i, Avoid G₁ Y' i → Avoid G₀ Y' k → Avoid G₂ Y' k →
        (Y'.card : ℝ) ≤ exp (Cert.val A2_int * i + Cert.val B2_int * k + C₂)) →
      (∀ Y' i, Avoid G₂ Y' i → Avoid G₀ Y' k → Avoid G₁ Y' k →
        (Y'.card : ℝ) ≤ exp (Cert.val A2_int * i + Cert.val B2_int * k + C₂)) →
      epsB * W.card ≤ X.card →
      Degrees G₀ X W ((b.1 : ℝ) / 100000) →
      Degrees G₁ X W ((b.2.1 : ℝ) / 100000) →
      Degrees G₂ X W ((b.2.2 : ℝ) / 100000) →
      (1 + 3 * 4.25) * log W.card ≤
        3 * (Cert.val uB_int + 4.25 * Cert.val B2_int) * k + 3 * 4.25 * C₂ + K_b := by
  obtain ⟨hb0, hb0_hi, hb1, hb1_hi, hb2, hb2_hi, hbsum⟩ := hb
  let p₀ := ((b.1 : ℝ) - 1) / 100000
  let p₁ := ((b.2.1 : ℝ) - 1) / 100000
  let p₂ := ((b.2.2 : ℝ) - 1) / 100000
  have hb0_r : (29397 : ℝ) ≤ b.1 := by exact_mod_cast hb0
  have hb1_r : (29397 : ℝ) ≤ b.2.1 := by exact_mod_cast hb1
  have hb2_r : (29397 : ℝ) ≤ b.2.2 := by exact_mod_cast hb2
  have hb0_hir : (b.1 : ℝ) ≤ 35300 := by exact_mod_cast hb0_hi
  have hb1_hir : (b.2.1 : ℝ) ≤ 35300 := by exact_mod_cast hb1_hi
  have hb2_hir : (b.2.2 : ℝ) ≤ 35300 := by exact_mod_cast hb2_hi
  have hbsum_r : (99997 : ℝ) ≤ (b.1 : ℝ) + b.2.1 + b.2.2 := by
    exact_mod_cast hbsum
  have hp0_16 : 0.16 ≤ p₀ := by unfold p₀; linarith
  have hp1_16 : 0.16 ≤ p₁ := by unfold p₁; linarith
  have hp2_16 : 0.16 ≤ p₂ := by unfold p₂; linarith
  have hp0_hi : p₀ ≤ 0.353 := by unfold p₀; linarith
  have hp1_hi : p₁ ≤ 0.353 := by unfold p₁; linarith
  have hp2_hi : p₂ ≤ 0.353 := by unfold p₂; linarith
  have hp_sum : 0.9999 ≤ p₀ + p₁ + p₂ := by unfold p₀ p₁ p₂; linarith
  have hu_a : 4.25 * Cert.val A2_int ≤ Cert.val uB_int := by
    norm_num [Cert.val, A2_int, uB_int, Cert.scale]
  exact triple_joint_log (p₀ := p₀) (p₁ := p₁) (p₂ := p₂)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp0_16 (hp0_hi.trans (by norm_num))
    hp1_16 (hp1_hi.trans (by norm_num))
    hp2_16 (hp2_hi.trans (by norm_num))
    (by unfold p₀; linarith) (by unfold p₁; linarith) (by unfold p₂; linarith)
    hu_a
    (simplex_triplePrices hp0_16 hp1_16 hp2_16 hp0_hi hp1_hi hp2_hi hp_sum)
    (by unfold epsB; positivity)

private def bucketConst (b : Bucket) : ℝ :=
  if hb : ValidBucket b then Classical.choose (bucket_joint_log b hb) else 0

/-- **Case B (`p_c ≤ 0.353` on `|V_low| ≥ |S| / 2`)**:
if at least half the vertices of an avoiding `(k, k, k)` host `S` (`|S| ≥ 200000`) have
all three color degrees at most `0.353 * |S|`, then `|S| ≤ exp (val UB_int * k + C_B)`
with `val UB_int = 3.15987475327 < log (118 / 5)`. -/
theorem caseB_bound :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {G₀ G₁ G₂ : SimpleGraph ι} {V_low S : Finset ι} {k : ℕ},
        TriPartition G₀ G₁ G₂ →
        V_low ⊆ S →
        Avoid G₀ S k → Avoid G₁ S k → Avoid G₂ S k →
        (200000 : ℝ) ≤ S.card →
        (1 / 2 : ℝ) * S.card ≤ V_low.card →
        (∀ v ∈ V_low,
          ((nb G₀ S v).card : ℝ) ≤ 0.353 * S.card ∧
          ((nb G₁ S v).card : ℝ) ≤ 0.353 * S.card ∧
          ((nb G₂ S v).card : ℝ) ≤ 0.353 * S.card) →
        (S.card : ℝ) ≤ exp (Cert.val UB_int * k + C_B) := by
  obtain ⟨C₂, hC2_nn, hlvl2⟩ := level2_bound
  have hBne : bucketBox.Nonempty := bucketBox_nonempty
  let K_max := max 0 (bucketBox.sup' hBne bucketConst)
  have hK_nn : 0 ≤ K_max := le_max_left ..
  let C_B := (3 * 4.25 * C₂ + K_max) / (1 + 3 * 4.25)
  have hCB_nn : 0 ≤ C_B := by unfold C_B; positivity
  refine ⟨C_B, hCB_nn, ?_⟩
  intro ι _ _ G₀ G₁ G₂ V_low S k hpart hVS hk0 hk1 hk2 hS200k hVhalf hlow
  have hS_pos_nat : 0 < S.card := by
    have : (0 : ℝ) < S.card := by linarith
    exact_mod_cast this
  have hSne : S.Nonempty := card_pos.mp hS_pos_nat
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast hS_pos_nat
  let coord (G : SimpleGraph ι) (v : ι) : ℕ := (100000 * (nb G S v).card) / S.card
  let bucketOf (v : ι) : Bucket := (coord G₀ v, coord G₁ v, coord G₂ v)
  have hcoord_hi : ∀ {G : SimpleGraph ι} {v : ι},
      ((nb G S v).card : ℝ) ≤ 0.353 * S.card → coord G v ≤ 35300 := by
    intro G v hle
    have hmul : (100000 * (nb G S v).card : ℝ) ≤ (35300 * S.card : ℝ) := by linarith
    have hnat : 100000 * (nb G S v).card ≤ 35300 * S.card := by exact_mod_cast hmul
    exact Nat.div_le_of_le_mul (by linarith)
  have hvalid_of_mem : ∀ v ∈ V_low, ValidBucket (bucketOf v) := by
    intro v hv
    obtain ⟨h0, h1, h2⟩ := hlow v hv
    have u0 := hcoord_hi h0
    have u1 := hcoord_hi h1
    have u2 := hcoord_hi h2
    have lt0 : 100000 * (nb G₀ S v).card < (coord G₀ v + 1) * S.card := by
      rw [add_mul, one_mul, mul_comm (coord G₀ v)]
      exact Nat.lt_mul_div_succ _ hS_pos_nat
    have lt1 : 100000 * (nb G₁ S v).card < (coord G₁ v + 1) * S.card := by
      rw [add_mul, one_mul, mul_comm (coord G₁ v)]
      exact Nat.lt_mul_div_succ _ hS_pos_nat
    have lt2 : 100000 * (nb G₂ S v).card < (coord G₂ v + 1) * S.card := by
      rw [add_mul, one_mul, mul_comm (coord G₂ v)]
      exact Nat.lt_mul_div_succ _ hS_pos_nat
    have lt0r : (100000 : ℝ) * (nb G₀ S v).card < (coord G₀ v + 1 : ℝ) * S.card := by
      exact_mod_cast lt0
    have lt1r : (100000 : ℝ) * (nb G₁ S v).card < (coord G₁ v + 1 : ℝ) * S.card := by
      exact_mod_cast lt1
    have lt2r : (100000 : ℝ) * (nb G₂ S v).card < (coord G₂ v + 1 : ℝ) * S.card := by
      exact_mod_cast lt2
    have hdeg := degree_triple_sum hpart (hVS hv)
    have hsum_gt : (99996.5 : ℝ) * S.card <
        (coord G₀ v + coord G₁ v + coord G₂ v : ℝ) * S.card := by
      linarith
    have hsum_real := lt_of_mul_lt_mul_right hsum_gt hS_pos.le
    have hsum_nat : 99997 ≤ coord G₀ v + coord G₁ v + coord G₂ v := by
      by_contra! hlt
      have hr : (coord G₀ v + coord G₁ v + coord G₂ v : ℝ) ≤ 99996 := by
        exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    dsimp only [ValidBucket, bucketOf]
    exact ⟨by omega, u0, by omega, u1, by omega, u2, hsum_nat⟩
  have hmem_box : ∀ v ∈ V_low, bucketOf v ∈ bucketBox :=
    fun v hv ↦ mem_bucketBox (hvalid_of_mem v hv)
  have hex_bucket : ∃ b ∈ bucketBox,
      epsB * S.card ≤ ((V_low.filter fun v ↦ bucketOf v = b).card : ℝ) := by
    by_contra! hlt
    have hsum_fib :
        (∑ b ∈ bucketBox, ((V_low.filter fun v ↦ bucketOf v = b).card : ℝ)) = V_low.card := by
      rw [← Nat.cast_sum]
      have hf := Finset.sum_card_fiberwise_eq_card_filter V_low bucketBox bucketOf
      have hfilt : V_low.filter (fun v ↦ bucketOf v ∈ bucketBox) = V_low :=
        filter_eq_self.mpr hmem_box
      rw [hfilt] at hf
      exact_mod_cast hf
    have hsum_lt :
        (∑ b ∈ bucketBox, ((V_low.filter fun v ↦ bucketOf v = b).card : ℝ)) <
          ∑ _ ∈ bucketBox, epsB * S.card :=
      Finset.sum_lt_sum_of_nonempty hBne hlt
    rw [hsum_fib, sum_const, card_bucketBox, nsmul_eq_mul] at hsum_lt
    unfold epsB at hsum_lt
    push_cast at hsum_lt
    have hcard_eq : (5904 : ℝ) ^ 3 * (1 / (2 * 5904 ^ 3) * S.card) = (1 / 2 : ℝ) * S.card := by
      ring
    linarith
  obtain ⟨b, hb_box, hb_card⟩ := hex_bucket
  let X := V_low.filter fun v ↦ bucketOf v = b
  have hX_pos_real : (0 : ℝ) < X.card :=
    lt_of_lt_of_le (by unfold epsB; positivity) hb_card
  have hXne : X.Nonempty := card_pos.mp (by exact_mod_cast hX_pos_real)
  obtain ⟨v₀, hv₀⟩ := hXne
  have hv₀_low : v₀ ∈ V_low := (mem_filter.mp hv₀).1
  have hv₀_eq : bucketOf v₀ = b := (mem_filter.mp hv₀).2
  have hb_valid : ValidBucket b := hv₀_eq ▸ hvalid_of_mem v₀ hv₀_low
  have hdeg_of_coord : ∀ {G : SimpleGraph ι} {v : ι},
      (coord G v : ℝ) / 100000 * S.card ≤ (nb G S v).card := by
    intro G v
    have hnat : coord G v * S.card ≤ 100000 * (nb G S v).card := Nat.div_mul_le_self _ _
    have hreal : (coord G v : ℝ) * S.card ≤ 100000 * (nb G S v).card := by exact_mod_cast hnat
    linarith
  have hd0 : Degrees G₀ X S ((b.1 : ℝ) / 100000) := by
    intro v hv
    obtain ⟨_, hvb⟩ := mem_filter.mp hv
    rw [← hvb]; exact hdeg_of_coord
  have hd1 : Degrees G₁ X S ((b.2.1 : ℝ) / 100000) := by
    intro v hv
    obtain ⟨_, hvb⟩ := mem_filter.mp hv
    rw [← hvb]; exact hdeg_of_coord
  have hd2 : Degrees G₂ X S ((b.2.2 : ℝ) / 100000) := by
    intro v hv
    obtain ⟨_, hvb⟩ := mem_filter.mp hv
    rw [← hvb]; exact hdeg_of_coord
  have hKb_le : Classical.choose (bucket_joint_log b hb_valid) ≤ K_max := by
    have heq : Classical.choose (bucket_joint_log b hb_valid) = bucketConst b := by
      simp [bucketConst, hb_valid]
    rw [heq]
    exact (Finset.le_sup' bucketConst hb_box).trans (le_max_right ..)
  have hlog_bound := (Classical.choose_spec (bucket_joint_log b hb_valid))
    ι G₀ G₁ G₂ C₂ X S k
    hpart ((filter_subset _ _).trans hVS) hSne hk0 hk1 hk2
    (fun Y' i h0 h1 h2 ↦ hlvl2 hpart h0 h1 h2)
    (fun Y' i h1 h0 h2 ↦ hlvl2 hpart.swap01 h1 h0 h2)
    (fun Y' i h2 h0 h1 ↦ hlvl2 hpart.rot2 h2 h0 h1)
    hb_card hd0 hd1 hd2
  have hcoeff_le :
      3 * (Cert.val uB_int + 4.25 * Cert.val B2_int) / (1 + 3 * 4.25) ≤ Cert.val UB_int := by
    norm_num [Cert.val, uB_int, B2_int, UB_int, Cert.scale]
  have hlog_le : log (S.card : ℝ) ≤ Cert.val UB_int * k + C_B := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 1 + 3 * 4.25)
    have hCB_rew : (1 + 3 * 4.25) * (Cert.val UB_int * k + C_B) =
        (1 + 3 * 4.25) * Cert.val UB_int * k + 3 * 4.25 * C₂ + K_max := by
      unfold C_B; ring
    have hcoeff_mul : 3 * (Cert.val uB_int + 4.25 * Cert.val B2_int) * k ≤
        (1 + 3 * 4.25) * Cert.val UB_int * k := by
      have hm := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + 3 * 4.25)).mp hcoeff_le
      rw [mul_comm (Cert.val UB_int)] at hm
      exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hlog_bound, hKb_le, hCB_rew, hcoeff_mul]
  exact (log_le_iff_le_exp hS_pos).mp hlog_le

end TruthMines.Results.ThreeColorDiagonalRamsey
