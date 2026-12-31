module

public import TruthMines.Results.MixedTensor.ExactModel

/-!
# Exact zero-tolerance contradiction for three-factor cubic products (`tripleCubic`)

Rules out `ExactAvg (.tripleCubic r)` for both `r = .standard` (degree `16`)
and `r = .adjoint` (degree `24`), with arbitrary fourth-power coincidences.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace

lemma E_xx_le {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) {i q : Fin k.arity} (hiq : i < q) :
    M.E (fun p => M.x i p * M.x q p) ≤ 1 := by
  have h : (fun p => M.x i p * M.x q p) =
      fun p => 1 + adj (M.x i) p + adj (M.x q) p +
        adj (M.x i) p * adj (M.x q) p := by
    ext p; unfold adj; ring
  rw [h, M.E_add, M.E_add, M.E_add]
  linarith only [M.E_one_le, M.E_adj_le i, M.E_adj_le q, M.E_adjAdj_le hiq]

lemma E_xAdjSq_le {k : MixedKind} {α : Type} [Fintype α]
    (M : ExactAvg k α) {i q : Fin k.arity} (hne : i ≠ q) :
    M.E (fun p => M.x i p * adj (M.x q) p ^ 2) ≤ 1 := by
  have haa : M.E (fun p => adj (M.x i) p * adj (M.x q) p) ≤ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact M.E_adjAdj_le hlt
    · have hswap : (fun p => adj (M.x i) p * adj (M.x q) p) =
          fun p => adj (M.x q) p * adj (M.x i) p := by ext p; ring
      rw [hswap]; exact M.E_adjAdj_le hgt
  have h : (fun p => M.x i p * adj (M.x q) p ^ 2) =
      fun p => 1 + adj (M.x i) p + adj (M.x q) p + fourth (M.x q) p +
        adj (M.x i) p * adj (M.x q) p + adj (M.x i) p * fourth (M.x q) p := by
    ext p; unfold adj fourth; ring
  rw [h, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add]
  linarith only [M.E_one_le, M.E_adj_le i, M.E_adj_le q, M.E_fourth_le q,
    haa, M.E_adjFourth_le i q]

private lemma not_tripleCubic_standard {α : Type} [Fintype α]
    (M : ExactAvg (.tripleCubic .standard) α) : False := by
  have hEt : M.E M.t ≤ 0 := M.hextra
  have htar : M.E (fun p => (adj (M.x 2) p - 1) * M.t p) ≤ -1 := M.htarget
  have hEat : M.E (fun p => adj (M.x 2) p * M.t p) ≤ -1 := by
    have h : (fun p => adj (M.x 2) p * M.t p) =
        fun p => (adj (M.x 2) p - 1) * M.t p + M.t p := by ext p; ring
    rw [h, M.E_add]; linarith only [htar, hEt]
  have hQ0 : M.E (fun p => M.x 2 p * (adj (M.x 2) p - 1) ^ 2) ≤ 1 := by
    have h : (fun p => M.x 2 p * (adj (M.x 2) p - 1) ^ 2) =
        fun p => 1 + adj (M.x 2) p * fourth (M.x 2) p := by
      ext p; unfold adj fourth; ring
    rw [h, M.E_add]; linarith only [M.E_one_le, M.E_adjFourth_le 2 2]
  obtain ⟨_, hExy, _⟩ := M.pairing_eq
    (P := fun p => M.x 0 p * M.x 1 p)
    (Q := fun p => M.x 2 p * (adj (M.x 2) p - 1) ^ 2)
    (Z := fun p => (adj (M.x 2) p - 1) * M.t p)
    (fun p => mul_nonneg (M.hx 0 p) (M.hx 1 p))
    (fun p => mul_nonneg (M.hx 2 p) (sq_nonneg _))
    (fun p => by
      have ht : M.t p ^ 2 ≤ M.x 0 p * M.x 1 p * M.x 2 p := M.ht p
      have hm := mul_le_mul_of_nonneg_right ht (sq_nonneg (adj (M.x 2) p - 1))
      linarith only [hm, show ((adj (M.x 2) p - 1) * M.t p) ^ 2 =
        M.t p ^ 2 * (adj (M.x 2) p - 1) ^ 2 by ring,
        show M.x 0 p * M.x 1 p * M.x 2 p * (adj (M.x 2) p - 1) ^ 2 =
          (M.x 0 p * M.x 1 p) * (M.x 2 p * (adj (M.x 2) p - 1) ^ 2) by ring])
    (E_xx_le M (i := 0) (q := 1) (by decide)) hQ0 htar
  have hE1 : M.E (fun _ => 1) = 1 := by
    have h : (fun p => M.x 0 p * M.x 1 p) =
        fun p => 1 + adj (M.x 0) p + adj (M.x 1) p +
          adj (M.x 0) p * adj (M.x 1) p := by ext p; unfold adj; ring
    rw [h, M.E_add, M.E_add, M.E_add] at hExy
    linarith only [hExy, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1,
      M.E_adjAdj_le (i := 0) (q := 1) (by decide)]
  obtain ⟨heq1, _, _⟩ := M.pairing_eq
    (P := fun p => M.x 0 p * adj (M.x 2) p ^ 2)
    (Q := fun p => M.x 1 p * M.x 2 p)
    (Z := fun p => adj (M.x 2) p * M.t p)
    (fun p => mul_nonneg (M.hx 0 p) (sq_nonneg _))
    (fun p => mul_nonneg (M.hx 1 p) (M.hx 2 p))
    (fun p => by
      have ht : M.t p ^ 2 ≤ M.x 0 p * M.x 1 p * M.x 2 p := M.ht p
      have hm := mul_le_mul_of_nonneg_right ht (sq_nonneg (adj (M.x 2) p))
      linarith only [hm, show (adj (M.x 2) p * M.t p) ^ 2 =
        M.t p ^ 2 * adj (M.x 2) p ^ 2 by ring,
        show M.x 0 p * M.x 1 p * M.x 2 p * adj (M.x 2) p ^ 2 =
          (M.x 0 p * adj (M.x 2) p ^ 2) * (M.x 1 p * M.x 2 p) by ring])
    (E_xAdjSq_le M (i := 0) (q := 2) (by decide))
    (E_xx_le M (i := 1) (q := 2) (by decide)) hEat
  obtain ⟨heq2, _, _⟩ := M.pairing_eq
    (P := fun p => M.x 1 p * adj (M.x 2) p ^ 2)
    (Q := fun p => M.x 0 p * M.x 2 p)
    (Z := fun p => adj (M.x 2) p * M.t p)
    (fun p => mul_nonneg (M.hx 1 p) (sq_nonneg _))
    (fun p => mul_nonneg (M.hx 0 p) (M.hx 2 p))
    (fun p => by
      have ht : M.t p ^ 2 ≤ M.x 0 p * M.x 1 p * M.x 2 p := M.ht p
      have hm := mul_le_mul_of_nonneg_right ht (sq_nonneg (adj (M.x 2) p))
      linarith only [hm, show (adj (M.x 2) p * M.t p) ^ 2 =
        M.t p ^ 2 * adj (M.x 2) p ^ 2 by ring,
        show M.x 0 p * M.x 1 p * M.x 2 p * adj (M.x 2) p ^ 2 =
          (M.x 1 p * adj (M.x 2) p ^ 2) * (M.x 0 p * M.x 2 p) by ring])
    (E_xAdjSq_le M (i := 1) (q := 2) (by decide))
    (E_xx_le M (i := 0) (q := 2) (by decide)) hEat
  obtain ⟨p, hp⟩ := M.exists_ne_pair hE1 (i := 0) (q := 1) (by decide)
  apply hp
  have h1p := (heq1 p).1
  have h2p := (heq2 p).1
  have hpos : 0 < adj (M.x 2) p ^ 2 + M.x 2 p := by
    unfold adj
    have hid : (M.x 2 p - 1) ^ 2 + M.x 2 p = (M.x 2 p - 1 / 2) ^ 2 + 3 / 4 := by ring
    linarith only [hid, sq_nonneg (M.x 2 p - 1 / 2)]
  have hfac : (M.x 0 p - M.x 1 p) * (adj (M.x 2) p ^ 2 + M.x 2 p) = 0 := by
    linarith only [h1p, h2p]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')

private lemma not_tripleCubic_adjoint {α : Type} [Fintype α]
    (M : ExactAvg (.tripleCubic .adjoint) α) : False := by
  have hEt : M.E M.t ≤ 0 := M.hextra
  have htar : M.E (fun p => (adj (M.x 2) p - 1) * M.t p) ≤ -1 := M.htarget
  have hEat : M.E (fun p => adj (M.x 2) p * M.t p) ≤ -1 := by
    have h : (fun p => adj (M.x 2) p * M.t p) =
        fun p => (adj (M.x 2) p - 1) * M.t p + M.t p := by ext p; ring
    rw [h, M.E_add]; linarith only [htar, hEt]
  have hQ0 : M.E (fun p => M.x 2 p * (adj (M.x 2) p - 1) ^ 2) ≤ 1 := by
    have h : (fun p => M.x 2 p * (adj (M.x 2) p - 1) ^ 2) =
        fun p => 1 + adj (M.x 2) p * fourth (M.x 2) p := by
      ext p; unfold adj fourth; ring
    rw [h, M.E_add]; linarith only [M.E_one_le, M.E_adjFourth_le 2 2]
  obtain ⟨heq1, hExb2, _⟩ := M.pairing_eq
    (P := fun p => M.x 0 p * adj (M.x 1) p ^ 2)
    (Q := fun p => M.x 2 p * (adj (M.x 2) p - 1) ^ 2)
    (Z := fun p => (adj (M.x 2) p - 1) * M.t p)
    (fun p => mul_nonneg (M.hx 0 p) (sq_nonneg _))
    (fun p => mul_nonneg (M.hx 2 p) (sq_nonneg _))
    (fun p => by
      have ht : M.t p ^ 2 ≤ M.x 0 p * adj (M.x 1) p ^ 2 * M.x 2 p := M.ht p
      have hm := mul_le_mul_of_nonneg_right ht (sq_nonneg (adj (M.x 2) p - 1))
      linarith only [hm, show ((adj (M.x 2) p - 1) * M.t p) ^ 2 =
        M.t p ^ 2 * (adj (M.x 2) p - 1) ^ 2 by ring,
        show M.x 0 p * adj (M.x 1) p ^ 2 * M.x 2 p * (adj (M.x 2) p - 1) ^ 2 =
          (M.x 0 p * adj (M.x 1) p ^ 2) * (M.x 2 p * (adj (M.x 2) p - 1) ^ 2) by ring])
    (E_xAdjSq_le M (i := 0) (q := 1) (by decide)) hQ0 htar
  have hbu_le : M.E (fun p => adj (M.x 1) p ^ 2 * M.x 2 p) ≤ 1 := by
    have h : (fun p => adj (M.x 1) p ^ 2 * M.x 2 p) =
        fun p => M.x 2 p * adj (M.x 1) p ^ 2 := by ext p; ring
    rw [h]; exact E_xAdjSq_le M (i := 2) (q := 1) (by decide)
  obtain ⟨heq2, hExa2, _⟩ := M.pairing_eq
    (P := fun p => M.x 0 p * adj (M.x 2) p ^ 2)
    (Q := fun p => adj (M.x 1) p ^ 2 * M.x 2 p)
    (Z := fun p => adj (M.x 2) p * M.t p)
    (fun p => mul_nonneg (M.hx 0 p) (sq_nonneg _))
    (fun p => mul_nonneg (sq_nonneg _) (M.hx 2 p))
    (fun p => by
      have ht : M.t p ^ 2 ≤ M.x 0 p * adj (M.x 1) p ^ 2 * M.x 2 p := M.ht p
      have hm := mul_le_mul_of_nonneg_right ht (sq_nonneg (adj (M.x 2) p))
      linarith only [hm, show (adj (M.x 2) p * M.t p) ^ 2 =
        M.t p ^ 2 * adj (M.x 2) p ^ 2 by ring,
        show M.x 0 p * adj (M.x 1) p ^ 2 * M.x 2 p * adj (M.x 2) p ^ 2 =
          (M.x 0 p * adj (M.x 2) p ^ 2) * (adj (M.x 1) p ^ 2 * M.x 2 p) by ring])
    (E_xAdjSq_le M (i := 0) (q := 2) (by decide)) hbu_le hEat
  have hxb2_exp : (fun p => M.x 0 p * adj (M.x 1) p ^ 2) =
      fun p => 1 + adj (M.x 0) p + adj (M.x 1) p + fourth (M.x 1) p +
        adj (M.x 0) p * adj (M.x 1) p + adj (M.x 0) p * fourth (M.x 1) p := by
    ext p; unfold adj fourth; ring
  rw [hxb2_exp, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExb2
  have hE1 : M.E (fun _ => 1) = 1 := by
    linarith only [hExb2, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 1,
      M.E_adjAdj_le (i := 0) (q := 1) (by decide), M.E_adjFourth_le 0 1]
  have hEb : M.E (adj (M.x 1)) = 0 := by
    linarith only [hExb2, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 1,
      M.E_adjAdj_le (i := 0) (q := 1) (by decide), M.E_adjFourth_le 0 1]
  have hEB1 : M.E (fourth (M.x 1)) = 0 := by
    linarith only [hExb2, M.E_one_le, M.E_adj_le 0, M.E_adj_le 1, M.E_fourth_le 1,
      M.E_adjAdj_le (i := 0) (q := 1) (by decide), M.E_adjFourth_le 0 1]
  have hxa2_exp : (fun p => M.x 0 p * adj (M.x 2) p ^ 2) =
      fun p => 1 + adj (M.x 0) p + adj (M.x 2) p + fourth (M.x 2) p +
        adj (M.x 0) p * adj (M.x 2) p + adj (M.x 0) p * fourth (M.x 2) p := by
    ext p; unfold adj fourth; ring
  rw [hxa2_exp, M.E_add, M.E_add, M.E_add, M.E_add, M.E_add] at hExa2
  have hEa : M.E (adj (M.x 2)) = 0 := by
    linarith only [hExa2, M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_fourth_le 2,
      M.E_adjAdj_le (i := 0) (q := 2) (by decide), M.E_adjFourth_le 0 2]
  have hEB : M.E (fourth (M.x 2)) = 0 := by
    linarith only [hExa2, M.E_one_le, M.E_adj_le 0, M.E_adj_le 2, M.E_fourth_le 2,
      M.E_adjAdj_le (i := 0) (q := 2) (by decide), M.E_adjFourth_le 0 2]
  have hEu : M.E (M.x 2) = 1 := by
    have h : M.x 2 = fun p => 1 + adj (M.x 2) p := by ext p; unfold adj; ring
    rw [h, M.E_add]; linarith only [hE1, hEa]
  have hpos_law : ∀ p, 0 < M.x 2 p →
      adj (M.x 1) p ^ 2 = 1 + fourth (M.x 2) p ∧ adj (M.x 2) p ≠ 0 := by
    intro p hup
    have h1a := (heq1 p).1
    have h1b := (heq1 p).2
    have h2a := (heq2 p).1
    have h2b := (heq2 p).2
    have hane : adj (M.x 2) p ≠ 0 := by
      intro ha0
      rw [ha0] at h2a h1a
      have hb0 : adj (M.x 1) p ^ 2 = 0 := by
        have : adj (M.x 1) p ^ 2 * M.x 2 p = 0 := by linarith only [h2a]
        exact (mul_eq_zero.mp this).resolve_right hup.ne'
      rw [hb0] at h1a
      have : M.x 2 p * 1 = 0 := by linarith only [h1a]
      linarith only [this, hup]
    have hb4 : (adj (M.x 1) p ^ 2) ^ 2 = (adj (M.x 2) p * (adj (M.x 2) p - 1)) ^ 2 := by
      have hmul : M.x 2 p * ((adj (M.x 1) p ^ 2) ^ 2 -
          (adj (M.x 2) p * (adj (M.x 2) p - 1)) ^ 2) =
          adj (M.x 1) p ^ 2 * (adj (M.x 1) p ^ 2 * M.x 2 p - M.x 0 p * adj (M.x 2) p ^ 2) +
          adj (M.x 2) p ^ 2 * (M.x 0 p * adj (M.x 1) p ^ 2 -
            M.x 2 p * (adj (M.x 2) p - 1) ^ 2) := by ring
      rw [h1a, h2a] at hmul
      have h0 : M.x 2 p * ((adj (M.x 1) p ^ 2) ^ 2 -
          (adj (M.x 2) p * (adj (M.x 2) p - 1)) ^ 2) = 0 := by linarith only [hmul]
      linarith only [(mul_eq_zero.mp h0).resolve_left hup.ne']
    have ha_sign : 0 ≤ adj (M.x 2) p * (adj (M.x 2) p - 1) := by
      by_cases ht0 : M.t p = 0
      · rw [ht0, mul_zero, neg_zero] at h1b
        have hsq0 := (mul_eq_zero.mp h1b).resolve_left hup.ne'
        have ha1 : adj (M.x 2) p - 1 = 0 := sq_eq_zero_iff.mp hsq0
        rw [ha1, mul_zero]
      · have hle1 : (adj (M.x 2) p - 1) * M.t p ≤ 0 := by
          have hnn := mul_nonneg hup.le (sq_nonneg (adj (M.x 2) p - 1))
          linarith only [h1b, hnn]
        have hle2 : adj (M.x 2) p * M.t p ≤ 0 := by
          have hnn := mul_nonneg (sq_nonneg (adj (M.x 1) p)) hup.le
          linarith only [h2b, hnn]
        have hprod : 0 ≤ (adj (M.x 2) p * (adj (M.x 2) p - 1)) * M.t p ^ 2 := by
          have hp := mul_nonneg_of_nonpos_of_nonpos hle1 hle2
          linarith only [hp, show ((adj (M.x 2) p - 1) * M.t p) * (adj (M.x 2) p * M.t p) =
            (adj (M.x 2) p * (adj (M.x 2) p - 1)) * M.t p ^ 2 by ring]
        exact nonneg_of_mul_nonneg_left hprod (sq_pos_of_ne_zero ht0)
    have hb2_eq : adj (M.x 1) p ^ 2 = adj (M.x 2) p * (adj (M.x 2) p - 1) := by
      have hfac : (adj (M.x 1) p ^ 2 - adj (M.x 2) p * (adj (M.x 2) p - 1)) *
          (adj (M.x 1) p ^ 2 + adj (M.x 2) p * (adj (M.x 2) p - 1)) = 0 := by
        linarith only [hb4, show (adj (M.x 1) p ^ 2 - adj (M.x 2) p * (adj (M.x 2) p - 1)) *
          (adj (M.x 1) p ^ 2 + adj (M.x 2) p * (adj (M.x 2) p - 1)) =
          (adj (M.x 1) p ^ 2) ^ 2 - (adj (M.x 2) p * (adj (M.x 2) p - 1)) ^ 2 by ring]
      rcases mul_eq_zero.mp hfac with h | h
      · linarith only [h]
      · linarith only [h, sq_nonneg (adj (M.x 1) p), ha_sign]
    refine ⟨?_, hane⟩
    rw [hb2_eq]; unfold adj fourth; ring
  cases heq12 : M.eq4 1 2
  · have hEb2B : M.E (fun p => adj (M.x 1) p ^ 2 * fourth (M.x 2) p) ≤ 0 := by
      have h : (fun p => adj (M.x 1) p ^ 2 * fourth (M.x 2) p) =
          fun p => fourth (M.x 2) p + adj (M.x 1) p * fourth (M.x 2) p +
            fourth (M.x 1) p * fourth (M.x 2) p := by
        ext p; unfold adj fourth; ring
      rw [h, M.E_add, M.E_add]
      linarith only [hEB, M.E_adjFourth_le 1 2,
        M.E_fourthPair_le (i := 1) (q := 2) (by decide) heq12]
    let Phi : α → ℝ := fun p =>
      adj (M.x 1) p ^ 2 * fourth (M.x 2) p -
        (adj (M.x 1) p ^ 2 - 1 - fourth (M.x 2) p) - fourth (M.x 2) p
    have hPhi_nn : ∀ p, 0 ≤ Phi p := by
      intro p
      rcases eq_or_lt_of_le (M.hx 2 p) with hu0 | hup
      · unfold Phi fourth
        rw [← hu0]
        linarith
      · obtain ⟨hb2, _⟩ := hpos_law p hup
        unfold Phi
        rw [hb2]
        have hid : (1 + fourth (M.x 2) p) * fourth (M.x 2) p -
            (1 + fourth (M.x 2) p - 1 - fourth (M.x 2) p) - fourth (M.x 2) p =
            fourth (M.x 2) p ^ 2 := by ring
        rw [hid]; exact sq_nonneg _
    have hEPhi : M.E Phi ≤ 0 := by
      have h' : Phi = fun p => adj (M.x 1) p ^ 2 * fourth (M.x 2) p -
          adj (M.x 1) p - fourth (M.x 1) p := by
        ext p; unfold Phi adj fourth; ring
      rw [h', M.E_sub, M.E_sub]
      linarith only [hEb2B, hEb, hEB1]
    have hPhi0 := M.eq_zero_of_nonneg hPhi_nn hEPhi
    obtain ⟨p, hp1⟩ := M.exists_ne_one hE1 0
    apply hp1
    have hp0 := hPhi0 p
    have hup : 0 < M.x 2 p := by
      rcases eq_or_lt_of_le (M.hx 2 p) with hu0 | hup
      · unfold Phi fourth at hp0
        rw [← hu0] at hp0
        linarith only [hp0]
      · exact hup
    obtain ⟨hb2, _⟩ := hpos_law p hup
    unfold Phi at hp0
    rw [hb2] at hp0
    have hid0 : (1 + fourth (M.x 2) p) * fourth (M.x 2) p -
        (1 + fourth (M.x 2) p - 1 - fourth (M.x 2) p) - fourth (M.x 2) p =
        fourth (M.x 2) p ^ 2 := by ring
    have hB2_0 : fourth (M.x 2) p ^ 2 = 0 := by linarith only [hp0, hid0]
    have hB0 : fourth (M.x 2) p = 0 := sq_eq_zero_iff.mp hB2_0
    rw [hB0, add_zero] at hb2
    have ha2_eq_u : adj (M.x 2) p ^ 2 = M.x 2 p := by
      have : adj (M.x 2) p ^ 2 - M.x 2 p = fourth (M.x 2) p := by
        unfold adj fourth; ring
      linarith only [this, hB0]
    have h2a := (heq2 p).1
    rw [ha2_eq_u, hb2, one_mul] at h2a
    exact (mul_eq_right₀ hup.ne').mp h2a
  · have hc := M.hcoinc 1 2 (by decide) heq12
    have hu_zero : ∀ p, M.x 2 p = 0 := by
      intro p
      rcases eq_or_lt_of_le (M.hx 2 p) with hu0 | hup
      · exact hu0.symm
      · obtain ⟨hb2, hane⟩ := hpos_law p hup
        have hBeq := congrFun hc.1 p
        have hb0 : adj (M.x 1) p = 0 := by
          have : fourth (M.x 1) p = adj (M.x 1) p ^ 2 - adj (M.x 1) p - 1 := by
            unfold adj fourth; ring
          linarith only [this, hBeq, hb2]
        rcases coincident_dichotomy hc p with hsame | ⟨_, hprod, _, _, _⟩
        · apply False.elim (hane ?_)
          unfold adj at hb0 ⊢
          linarith only [hb0, hsame]
        · rw [hb0, zero_mul] at hprod
          norm_num at hprod
    have hEu0 : M.E (M.x 2) = 0 := by
      unfold ExactAvg.E; simp [hu_zero]
    linarith only [hEu, hEu0]

/-- Contradiction for `tripleCubic` (`r ∈ {.standard, .adjoint}`). -/
lemma ExactAvg.not_tripleCubic {r : FactorType} {α : Type} [Fintype α]
    (M : ExactAvg (.tripleCubic r) α) : False := by
  cases r with
  | standard => exact not_tripleCubic_standard M
  | adjoint => exact not_tripleCubic_adjoint M

end TruthMines.Results.MixedTensor
