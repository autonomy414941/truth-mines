module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TruthMines.Results.FullBasisFormulaDegree.CertData
public import TruthMines.Results.FullBasisFormulaDegree.SpineFactorization

/-!
# Sublinear Probabilistic Degree of Full-Binary-Basis (`B₂`) Formulas Over Every Commutative Ring

Establishes sublinear probabilistic degree for Boolean formulas over the full binary basis (`B₂`,
all `16` binary Boolean gates including `XOR` and `XNOR`) over **every** commutative ring `R`,
strengthening and generalizing the De Morgan `𝔽₂` sublinear probabilistic-degree problem of
Golovnev–Kulikov–Williams (*ITCS 2021*, `arXiv:1811.04828`, Open Problem 5.2) across the 4-letter
non-monotone spine obstruction noted as outside the scope of Obuchi's De Morgan proof (2026):

* `B2Formula.probDegree_one_eighth_le`: every `B₂`-formula `F` of leaf size `s ≥ 1` admits a
  probabilistic polynomial over `R` of worst-case error at most `1 / 8` and total degree at most
  `2^(1/8) · s^(79/80)`.
* `B2Formula.probDegree_one_third_le_pow_99`: every `B₂`-formula `F` of leaf size `s ≥ 1` admits a
  probabilistic polynomial over `R` of worst-case error at most `1 / 3` and total degree at most
  `s^(99/100)` (for *all* `s ≥ 1`, with unit leading constant `1`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TruthMines.Results.FullBasisFormulaDegree

open MvPolynomial Finset Classical
open TruthMines.Core.Probability.ProbabilisticPolynomials

/-! ### Real-exponent helper inequalities for `79/80`, `1/8`, and `99/100` -/

private lemma rpow_split_80 (x : ℝ) (hx : 0 ≤ x) :
    x ^ (79 / 80 : ℝ) * x ^ (1 / 80 : ℝ) = x := by
  rw [← Real.rpow_add' hx (by norm_num)]
  norm_num

private lemma rpow80_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x ≤ a ^ 80) :
    x ^ (1 / 80 : ℝ) ≤ a := by
  have h1 : x ^ (1 / 80 : ℝ) ≤ (a ^ 80) ^ (1 / 80 : ℝ) :=
    Real.rpow_le_rpow hx h (by norm_num)
  have h2 : (a ^ 80) ^ (1 / 80 : ℝ) = a := by
    have hp := Real.pow_rpow_inv_natCast ha (n := 80) (by norm_num)
    simpa using hp
  linarith

private lemma rpow8_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x ^ 8 ≤ a) :
    x ≤ a ^ (1 / 8 : ℝ) := by
  have h1 : (x ^ 8) ^ (1 / 8 : ℝ) ≤ a ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  have h2 : (x ^ 8) ^ (1 / 8 : ℝ) = x := by
    have hp := Real.pow_rpow_inv_natCast hx (n := 8) (by norm_num)
    simpa using hp
  linarith

private lemma rpow100_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x ≤ a ^ 100) :
    x ^ (1 / 100 : ℝ) ≤ a := by
  have h1 : x ^ (1 / 100 : ℝ) ≤ (a ^ 100) ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow hx h (by norm_num)
  have h2 : (a ^ 100) ^ (1 / 100 : ℝ) = a := by
    have hp := Real.pow_rpow_inv_natCast ha (n := 100) (by norm_num)
    simpa using hp
  linarith

private lemma one_le_two_rpow_80 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 80 : ℝ) :=
  Real.one_le_rpow (by norm_num) (by norm_num)

private lemma add_rpow79_80_le (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ z) :
    x ^ (79 / 80 : ℝ) + y ^ (79 / 80 : ℝ) ≤ (2 : ℝ) ^ (1 / 80 : ℝ) * z ^ (79 / 80 : ℝ) := by
  let v : Fin 2 → ℝ := fun i => if i.1 = 0 then x else y
  have hv : ∀ i, 0 ≤ v i := by
    intro i; dsimp [v]; split_ifs <;> assumption
  have hconc := sum_rpow_le v hv (p := 79 / 80) (by norm_num) (by norm_num)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fintype.card_fin] at hconc
  simp only [v, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at hconc
  rw [show (1 : ℝ) - 79 / 80 = 1 / 80 by norm_num] at hconc
  have hmono : (x + y) ^ (79 / 80 : ℝ) ≤ z ^ (79 / 80 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hxy (by norm_num)
  calc x ^ (79 / 80 : ℝ) + y ^ (79 / 80 : ℝ)
      ≤ (2 : ℝ) ^ (1 / 80 : ℝ) * (x + y) ^ (79 / 80 : ℝ) := by simpa using hconc
    _ ≤ (2 : ℝ) ^ (1 / 80 : ℝ) * z ^ (79 / 80 : ℝ) := by gcongr

private lemma two_t_bound_80 (u r a : ℝ) (hu : 0 ≤ u) (hr : 0 < r) (ha0 : 0 ≤ a)
    (ha : r ^ (1 / 80 : ℝ) ≤ a) :
    (2 : ℝ) ^ (1 / 80 : ℝ) * (2 * (u / r)) ^ (79 / 80 : ℝ) ≤
      2 * a * u ^ (79 / 80 : ℝ) / r := by
  have h2split : (2 : ℝ) ^ (1 / 80 : ℝ) * (2 : ℝ) ^ (79 / 80 : ℝ) = 2 := by
    rw [mul_comm]; exact rpow_split_80 2 (by norm_num)
  have hrs := rpow_split_80 r hr.le
  have hrp : 0 < r ^ (79 / 80 : ℝ) := Real.rpow_pos_of_pos hr _
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow hu hr.le]
  rw [← mul_assoc, h2split, le_div_iff₀ hr]
  have hq : r ^ (1 / 80 : ℝ) = r / r ^ (79 / 80 : ℝ) := by
    rw [eq_div_iff hrp.ne', mul_comm]; exact hrs
  have hrew : 2 * (u ^ (79 / 80 : ℝ) / r ^ (79 / 80 : ℝ)) * r =
      2 * u ^ (79 / 80 : ℝ) * r ^ (1 / 80 : ℝ) := by
    rw [hq]; field_simp
  rw [hrew]
  calc 2 * u ^ (79 / 80 : ℝ) * r ^ (1 / 80 : ℝ) ≤ 2 * u ^ (79 / 80 : ℝ) * a := by gcongr
    _ = 2 * a * u ^ (79 / 80 : ℝ) := by ring

/-! ### One inductive size-contraction step for `B₂`-formulas -/

private lemma inner_pp_b2 {R : Type} [CommRing R] {n : ℕ}
    (c' : ℝ) (hc : 0 < c') (ε' : ℝ) (hε' : 0 ≤ ε') (u : ℕ)
    (IH : ∀ G : B2Formula n, G.size < u → ∃ P : ProbPoly R n, P.Computes G.eval ε' ∧
      (P.degree : ℝ) ≤ c' * (G.size : ℝ) ^ (79 / 80 : ℝ))
    (s : B2Formula n ⊕ Bool) (w : ℕ) (hs : ∀ G, s = .inl G → G.size ≤ w) (hw : w < u) :
    ∃ P : ProbPoly R n, P.Computes (evalS s) ε' ∧
      (P.degree : ℝ) ≤ c' * (w : ℝ) ^ (79 / 80 : ℝ) := by
  rcases s with G | b
  · obtain ⟨P, hP, hd⟩ := IH G (lt_of_le_of_lt (hs G rfl) hw)
    refine ⟨P, hP, hd.trans ?_⟩
    gcongr
    exact_mod_cast hs G rfl
  · refine ⟨ProbPoly.ofPoly (MvPolynomial.C (bit R b)), ProbPoly.ofPoly_computes _ _ ?_ hε', ?_⟩
    · intro x; simp [evalS]
    · rw [ProbPoly.ofPoly_degree, totalDegree_C]; simp only [Nat.cast_zero]; positivity

set_option maxHeartbeats 2000000 in
/-- One size-contraction step for a non-degenerate `B₂`-formula `F` of size `F.size ≥ r ≥ 4`. -/
theorem stepB2 {R : Type} [CommRing R] {n : ℕ}
    (c' : ℝ) (hc : 0 < c') (r : ℕ) (hr : 4 ≤ r)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha : (6 * r : ℝ) ≤ a ^ 80) (hb0 : 0 ≤ b) (e : ℕ)
    (hb : 0.6932 * ((e : ℝ) + 1) ≤ b ^ 2 * r) (ε' : ℝ) (hε' : 0 ≤ ε')
    (F : B2Formula n) (hnd : F.NonDegen) (hu : r ≤ F.size)
    (IH : ∀ G : B2Formula n, G.size < F.size → ∃ P : ProbPoly R n, P.Computes G.eval ε' ∧
      (P.degree : ℝ) ≤ c' * (G.size : ℝ) ^ (79 / 80 : ℝ)) :
    ∃ P : ProbPoly R n, P.Computes F.eval (9 * r * ε' + 1 / 2 ^ (e + 1)) ∧
      (P.degree : ℝ) ≤ a * (3 / 4 + b) * c' * (F.size : ℝ) ^ (79 / 80 : ℝ) := by
  set u : ℕ := F.size with hu_def
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hur : (r : ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := lt_of_lt_of_le hr0 hur
  set t : ℝ := (u : ℝ) / r with ht_def
  have ht1 : 1 ≤ t := by rw [ht_def, le_div_iff₀ hr0]; linarith
  have htu : t ≤ u := by
    rw [ht_def, div_le_iff₀ hr0]
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    nlinarith
  obtain ⟨L, hgood, hsum, hcount, hdet⟩ := cutB2 t (by linarith) F hnd htu
  set N := L.length
  have hN : (N : ℝ) ≤ 3 * r := by
    have h1 : (N : ℝ) * t ≤ 3 * u := hcount
    rw [ht_def] at h1
    have h2 : (N : ℝ) * u ≤ 3 * r * u := by
      have hm := mul_le_mul_of_nonneg_right h1 hr0.le
      rw [mul_assoc, div_mul_cancel₀ _ hr0.ne'] at hm
      linarith
    exact le_of_mul_le_mul_right h2 hu0
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | hp
    · exfalso
      have hnil : L = [] := List.length_eq_zero_iff.mp h0
      rw [hnil] at hsum; simp at hsum
      have := F.size_pos; omega
    · exact hp
  have hsumR : ∑ j : Fin N, ((L[j.1]).w : ℝ) = u := by
    have hget := Fin.sum_univ_fun_getElem L (fun p => (p.w : ℝ))
    rw [hget]
    have e : (L.map (fun p => (p.w : ℝ))).sum = ((L.map B2Part.w).sum : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [e, hsum]
  have hmemj : ∀ j : Fin N, L[j.1] ∈ L := fun j => List.getElem_mem _
  have hwlt : ∀ j : Fin N, (L[j.1]).w < u := by
    intro j
    have h1 := (hgood _ (hmemj j)).2.2.2.2.2.1
    have h2 : 2 * t < u := by
      rw [ht_def]
      have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
      rw [mul_div_assoc', div_lt_iff₀ hr0]; nlinarith
    exact_mod_cast (lt_trans h1 h2)
  have hwAndlt : ∀ j : Fin N, (L[j.1]).wAnd < u := by
    intro j
    have hsplit := (hgood _ (hmemj j)).2.2.2.2.1
    have hlt := hwlt j
    omega
  have hwXorlt : ∀ j : Fin N, (L[j.1]).wXor < u := by
    intro j
    have hsplit := (hgood _ (hmemj j)).2.2.2.2.1
    have hlt := hwlt j
    omega
  have IH' : ∀ G : B2Formula n, G.size < u → ∃ P : ProbPoly R n, P.Computes G.eval ε' ∧
      (P.degree : ℝ) ≤ c' * (G.size : ℝ) ^ (79 / 80 : ℝ) := IH
  choose P0 hP0 using fun j : Fin N =>
    inner_pp_b2 c' hc ε' hε' u IH' (L[j.1]).f0 (L[j.1]).w (hgood _ (hmemj j)).1 (hwlt j)
  choose PDelta hPDelta using fun j : Fin N =>
    inner_pp_b2 c' hc ε' hε' u IH' (L[j.1]).fDelta (L[j.1]).wAnd
      (hgood _ (hmemj j)).2.2.1 (hwAndlt j)
  choose PPhi hPPhi using fun j : Fin N =>
    inner_pp_b2 c' hc ε' hε' u IH' (L[j.1]).fPhi (L[j.1]).wXor
      (hgood _ (hmemj j)).2.2.2.1 (hwXorlt j)
  set wt : Fin N → ℝ := fun j =>
    (2 : ℝ) ^ (1 / 80 : ℝ) * c' * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ) with hwt
  have hwt0 : ∀ j, 0 ≤ wt j := fun j => by positivity
  set X : ℝ := c' * a * (u : ℝ) ^ (79 / 80 : ℝ) with hX
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha0 with h0 | hp
    · rw [← h0] at ha; norm_num at ha; linarith
    · exact hp
  have hX0 : 0 < X := by positivity
  have hra : (r : ℝ) ^ (1 / 80 : ℝ) ≤ a := rpow80_le hr0.le ha0 (by linarith)
  have h2Na : (2 * (N : ℝ)) ^ (1 / 80 : ℝ) ≤ a :=
    rpow80_le (by positivity) ha0 (by linarith)
  have hsumw : ∑ j, wt j ≤ X := by
    have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    have hj := sum_rpow_le (J := Fin N) (fun j => ((L[j.1]).w : ℝ)) (fun j => Nat.cast_nonneg _)
      (p := 79 / 80) (by norm_num) (by norm_num)
    rw [hsumR, Fintype.card_fin] at hj
    rw [show (1 : ℝ) - 79 / 80 = 1 / 80 by norm_num] at hj
    have h2Nmul : (2 : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (1 / 80 : ℝ) =
        (2 * (N : ℝ)) ^ (1 / 80 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    rw [hwt, ← Finset.mul_sum, hX]
    calc ((2 : ℝ) ^ (1 / 80 : ℝ) * c') * ∑ j : Fin N, ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ)
        ≤ ((2 : ℝ) ^ (1 / 80 : ℝ) * c') *
            ((N : ℝ) ^ (1 / 80 : ℝ) * (u : ℝ) ^ (79 / 80 : ℝ)) := by gcongr
      _ = c' * ((2 : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (1 / 80 : ℝ)) * (u : ℝ) ^ (79 / 80 : ℝ) := by
          ring
      _ = c' * (2 * (N : ℝ)) ^ (1 / 80 : ℝ) * (u : ℝ) ^ (79 / 80 : ℝ) := by rw [h2Nmul]
      _ ≤ c' * a * (u : ℝ) ^ (79 / 80 : ℝ) := by gcongr
  have hmaxw : ∀ j, wt j ≤ 2 * X / r := by
    intro j
    have h1 : ((L[j.1]).w : ℝ) ≤ 2 * t := le_of_lt (hgood _ (hmemj j)).2.2.2.2.2.1
    have h2 := two_t_bound_80 (u : ℝ) r a hu0.le hr0 ha0 hra
    rw [hwt, hX]
    calc (2 : ℝ) ^ (1 / 80 : ℝ) * c' * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ)
        ≤ (2 : ℝ) ^ (1 / 80 : ℝ) * c' * (2 * t) ^ (79 / 80 : ℝ) := by gcongr
      _ = c' * ((2 : ℝ) ^ (1 / 80 : ℝ) * (2 * (u / r)) ^ (79 / 80 : ℝ)) := by rw [ht_def]; ring
      _ ≤ c' * (2 * a * (u : ℝ) ^ (79 / 80 : ℝ) / r) := by gcongr
      _ = 2 * (c' * a * (u : ℝ) ^ (79 / 80 : ℝ)) / r := by ring
  have hsq : ∑ j, wt j ^ 2 ≤ 2 * X ^ 2 / r := by
    calc ∑ j, wt j ^ 2 ≤ ∑ j, wt j * (2 * X / r) := by
          apply Finset.sum_le_sum; intro j _
          rw [sq]; exact mul_le_mul_of_nonneg_left (hmaxw j) (hwt0 j)
      _ = (2 * X / r) * ∑ j, wt j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ (2 * X / r) * X := by gcongr
      _ = 2 * X ^ 2 / r := by ring
  set τ : ℝ := X * b with hτ
  set D : ℝ := 3 / 4 * ∑ j, wt j + τ with hD
  have hD0 : 0 ≤ D := by
    have : 0 ≤ ∑ j, wt j := Finset.sum_nonneg (fun j _ => hwt0 j)
    positivity
  have hmiss : ∀ y : Fin N → Fin 4, ((univ.filter fun c => ¬ inBall wt D c y).card : ℝ) ≤
      1 / 2 ^ (e + 1) * Fintype.card (Fin N → Fin 4) := by
    intro y
    let g : Fin N → Fin 4 → ℝ := fun j a => if y j ≠ a then wt j else 0
    have hg : ∀ j a, 0 ≤ g j a ∧ g j a ≤ wt j := by
      intro j a; simp only [g]; split_ifs <;> constructor <;> linarith [hwt0 j]
    have hmean : ∀ j, (∑ a, g j a) / Fintype.card (Fin 4) = 3 / 4 * wt j := by
      intro j
      simp only [g]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Fintype.card_fin]
      rw [Finset.filter_ne, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      push_cast; ring
    have hV : (0 : ℝ) < 2 * X ^ 2 / r := by positivity
    have hH := hoeffding_count g wt hg τ (2 * X ^ 2 / r) (by positivity) hV hsq
    have hsub : univ.filter (fun c : Fin N → Fin 4 => ¬ inBall wt D c y) ⊆
        univ.filter (fun c : Fin N → Fin 4 =>
          ∑ j, (∑ a, g j a) / Fintype.card (Fin 4) + τ ≤ ∑ j, g j (c j)) := by
      intro c hc'
      simp only [mem_filter, mem_univ, true_and, inBall, not_le] at hc' ⊢
      rw [Finset.sum_congr rfl (fun j _ => hmean j), ← Finset.mul_sum]
      have heq : ∑ j ∈ diff c y, wt j = ∑ j, g j (c j) := by
        simp only [diff, g]; rw [Finset.sum_filter]
      rw [← heq]; exact le_of_lt hc'
    have h1 := Finset.card_le_card hsub
    have h2 : ((univ.filter fun c => ¬ inBall wt D c y).card : ℝ) ≤
        Fintype.card (Fin N → Fin 4) * Real.exp (-2 * τ ^ 2 / (2 * X ^ 2 / r)) :=
      le_trans (Nat.cast_le.mpr h1) (by convert hH)
    have h3 : Real.exp (-2 * τ ^ 2 / (2 * X ^ 2 / r)) ≤ 1 / 2 ^ (e + 1) := by
      have e1 : -2 * τ ^ 2 / (2 * X ^ 2 / r) = -(b ^ 2 * r) := by
        rw [hτ]; field_simp
      rw [e1]
      have hlog : Real.log 2 < 0.6932 := by
        have := Real.log_two_lt_d9; linarith
      have e2 : (1 : ℝ) / 2 ^ (e + 1) = Real.exp (-(((e + 1 : ℕ) : ℝ) * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]; simp
      rw [e2, Real.exp_le_exp]
      push_cast
      have : 0 < (e : ℝ) + 1 := by positivity
      nlinarith
    calc ((univ.filter fun c => ¬ inBall wt D c y).card : ℝ)
        ≤ Fintype.card (Fin N → Fin 4) * Real.exp (-2 * τ ^ 2 / (2 * X ^ 2 / r)) := h2
      _ ≤ Fintype.card (Fin N → Fin 4) * (1 / 2 ^ (e + 1)) := by gcongr
      _ = _ := by ring
  have hdet' : ∀ x x', (∀ j : Fin N, code4 (evalS (L[j.1]).f0 x) (evalS (L[j.1]).f1 x) =
      code4 (evalS (L[j.1]).f0 x') (evalS (L[j.1]).f1 x')) → F.eval x = F.eval x' := by
    intro x x' h
    apply hdet
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have := code4_inj (h ⟨i, hi⟩)
    simp only [B2Part.val, Prod.mk.injEq]
    exact this
  have hrind : ∀ j : Fin N,
      (rind4 (P0 j) (PDelta j) (PPhi j)).Good
        (fun x => code4 (evalS (L[j.1]).f0 x) (evalS (L[j.1]).f1 x)) (3 * ε') (wt j) := by
    intro j
    have hgp := hgood _ (hmemj j)
    have hd0 : ((P0 j).degree : ℝ) ≤ wt j := by
      refine (hP0 j).2.trans ?_
      rw [hwt]
      have h12 := one_le_two_rpow_80
      have hpos : 0 ≤ c' * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ) := by positivity
      calc c' * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ)
          = 1 * (c' * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (1 / 80 : ℝ) * (c' * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (1 / 80 : ℝ) * c' * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ) := by ring
    have hsplitR : ((L[j.1]).wAnd : ℝ) + ((L[j.1]).wXor : ℝ) ≤ ((L[j.1]).w : ℝ) := by
      exact_mod_cast hgp.2.2.2.2.1
    have hconc2 := add_rpow79_80_le ((L[j.1]).wAnd : ℝ) ((L[j.1]).wXor : ℝ) ((L[j.1]).w : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsplitR
    have hsumWD : c' * ((L[j.1]).wAnd : ℝ) ^ (79 / 80 : ℝ) +
        c' * ((L[j.1]).wXor : ℝ) ^ (79 / 80 : ℝ) ≤ wt j := by
      rw [hwt]
      calc c' * ((L[j.1]).wAnd : ℝ) ^ (79 / 80 : ℝ) +
            c' * ((L[j.1]).wXor : ℝ) ^ (79 / 80 : ℝ)
          = c' * (((L[j.1]).wAnd : ℝ) ^ (79 / 80 : ℝ) +
              ((L[j.1]).wXor : ℝ) ^ (79 / 80 : ℝ)) := by ring
        _ ≤ c' * ((2 : ℝ) ^ (1 / 80 : ℝ) * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (1 / 80 : ℝ) * c' * ((L[j.1]).w : ℝ) ^ (79 / 80 : ℝ) := by ring
    exact rind4_good (P0 j) (PDelta j) (PPhi j) _ _ _ _ hgp.2.2.2.2.2.2 ε' (wt j)
      (c' * ((L[j.1]).wAnd : ℝ) ^ (79 / 80 : ℝ)) (c' * ((L[j.1]).wXor : ℝ) ^ (79 / 80 : ℝ))
      (hP0 j).1 (hPDelta j).1 (hPPhi j).1 hd0 (hPDelta j).2 (hPPhi j).2 hsumWD
      (hwt0 j) (by positivity) (by positivity)
  obtain ⟨P, hP, hdeg⟩ := compose (R := R) (fun _ : Fin N => Fin 4)
    (fun j x => code4 (evalS (L[j.1]).f0 x) (evalS (L[j.1]).f1 x)) F.eval hdet'
    (fun j => rind4 (P0 j) (PDelta j) (PPhi j)) (fun _ => 3 * ε') wt hrind
    hwt0 D (1 / 2 ^ (e + 1)) hD0 (fun y => by convert hmiss y)
  refine ⟨P, hP.mono ?_, hdeg.trans ?_⟩
  · rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (N : ℝ) * (3 * ε') ≤ 3 * r * (3 * ε') := by gcongr
    linarith
  · rw [hD, hτ]
    calc 3 / 4 * ∑ j, wt j + X * b ≤ 3 / 4 * X + X * b := by gcongr
      _ = a * (3 / 4 + b) * c' * (u : ℝ) ^ (79 / 80 : ℝ) := by rw [hX]; ring

/-! ### Multi-level contraction chain and certificate discharge -/

/-- Level property for `B₂`-formulas at dyadic error `2^(-e)` and leading constant `c`. -/
def LvB2 (R : Type) [CommRing R] {n : ℕ} (e : ℕ) (c : ℝ) (G : B2Formula n) : Prop :=
  ∃ P : ProbPoly R n, P.Computes G.eval (1 / 2 ^ e) ∧
    (P.degree : ℝ) ≤ c * (G.size : ℝ) ^ (79 / 80 : ℝ)

private lemma exact_level_b2 {R : Type} [CommRing R] {n : ℕ}
    (e : ℕ) (c : ℝ) (r : ℕ) (hc : 0 ≤ c) (hrc : (r : ℝ) ≤ c ^ 80) (G : B2Formula n)
    (hG : G.size < r) : LvB2 R e c G := by
  obtain ⟨P, hP, hd⟩ := G.exact_probPoly (R := R) (ε := 1 / 2 ^ e) (by positivity)
  refine ⟨P, hP, ?_⟩
  have hs : (0 : ℝ) ≤ G.size := Nat.cast_nonneg _
  have h1 : (G.size : ℝ) ^ (1 / 80 : ℝ) ≤ c :=
    rpow80_le hs hc (le_trans (by exact_mod_cast hG.le) hrc)
  calc (P.degree : ℝ) ≤ G.size := by exact_mod_cast hd
    _ = (G.size : ℝ) ^ (79 / 80 : ℝ) * (G.size : ℝ) ^ (1 / 80 : ℝ) := (rpow_split_80 _ hs).symm
    _ ≤ (G.size : ℝ) ^ (79 / 80 : ℝ) * c := by gcongr
    _ = c * (G.size : ℝ) ^ (79 / 80 : ℝ) := by ring

/-- One level step for arbitrary (possibly degenerate) `B₂`-formulas, pruning degenerate gates
first before branching into `exact_level_b2` or `stepB2`. -/
private lemma level_step_b2 {R : Type} [CommRing R] {n : ℕ}
    (e e' r : ℕ) (a b c c' : ℝ) (hr : 4 ≤ r) (ha0 : 0 ≤ a)
    (ha : (6 * r : ℝ) ≤ a ^ 80) (hb0 : 0 ≤ b) (hb : 0.6932 * ((e : ℝ) + 1) ≤ b ^ 2 * r)
    (hrc : (r : ℝ) ≤ c ^ 80) (hc : 0 ≤ c) (hc' : 0 < c') (hθ : a * (3 / 4 + b) * c' ≤ c)
    (herr : 18 * r * 2 ^ e ≤ 2 ^ e') (F : B2Formula n)
    (IH : ∀ G : B2Formula n, G.size < F.size → LvB2 R e' c' G) : LvB2 R e c F := by
  set F' := F.prune
  have hF'eq : F'.eval = F.eval := funext F.eval_prune
  have hF'le : F'.size ≤ F.size := F.size_prune_le
  have hF'rpow : (F'.size : ℝ) ^ (79 / 80 : ℝ) ≤ (F.size : ℝ) ^ (79 / 80 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hF'le) (by norm_num)
  by_cases hsmall : F'.size < r
  · obtain ⟨P, hP, hd⟩ := exact_level_b2 (R := R) e c r hc hrc F' hsmall
    rw [hF'eq] at hP
    exact ⟨P, hP, hd.trans (by gcongr)⟩
  · have hge : r ≤ F'.size := Nat.le_of_not_lt hsmall
    obtain ⟨P, hP, hd⟩ := stepB2 (R := R) c' hc' r hr a b ha0 ha hb0 e hb (1 / 2 ^ e')
      (by positivity) F' F.nonDegen_prune hge
      (fun G hG => IH G (lt_of_lt_of_le hG hF'le))
    rw [hF'eq] at hP
    refine ⟨P, hP.mono ?_, (hd.trans ?_).trans (by gcongr)⟩
    · have h1 : ((18 * r * 2 ^ e : ℕ) : ℝ) ≤ ((2 ^ e' : ℕ) : ℝ) := by exact_mod_cast herr
      push_cast at h1
      have h3 : (0 : ℝ) < 2 ^ e' := by positivity
      rw [show (1 : ℝ) / 2 ^ e = 2 * (1 / 2 ^ (e + 1)) by rw [pow_succ]; field_simp]
      have hhalf : 9 * (r : ℝ) * (1 / 2 ^ e') ≤ 1 / 2 ^ (e + 1) := by
        rw [pow_succ, mul_one_div, div_le_div_iff₀ h3 (by positivity)]
        linarith [h1]
      linarith
    · gcongr

/-- Generic `k`-level contraction chain theorem for `B₂`-formulas. -/
theorem chain_main_b2 {R : Type} [CommRing R] {n : ℕ}
    (k : ℕ) (hk : 0 < k) (E Rr : ℕ → ℕ) (a b c : ℕ → ℝ) (t : ℕ)
    (hE0 : E 0 = 3)
    (hlev : ∀ i < k, 4 ≤ Rr i ∧ 0 ≤ a i ∧ (6 * Rr i : ℝ) ≤ a i ^ 80 ∧ 0 ≤ b i ∧
      0.6932 * ((E i : ℝ) + 1) ≤ b i ^ 2 * Rr i ∧ (Rr i : ℝ) ≤ c i ^ 80 ∧
      a i * (3 / 4 + b i) * c (i + 1) ≤ c i ∧ 18 * Rr i * 2 ^ (E i) ≤ 2 ^ (E (i + 1)))
    (hcpos : ∀ i ≤ k, 0 < c i)
    (hck : ((2 * t + 1 : ℕ) : ℝ) * 2 ^ (1 / 8 : ℝ) ≤ c k)
    (hmaj : 2 ^ (2 * t + 1) * 2 ^ (E k) ≤ 8 ^ (t + 1))
    (hc0 : c 0 ≤ 2 ^ (1 / 8 : ℝ)) (F : B2Formula n) :
    ∃ P : ProbPoly R n, P.Computes F.eval (1 / 8) ∧
      (P.degree : ℝ) ≤ 2 ^ (1 / 8 : ℝ) * (F.size : ℝ) ^ (79 / 80 : ℝ) := by
  suffices H : ∀ s, ∀ F : B2Formula n, F.size = s → ∃ P : ProbPoly R n,
      P.Computes F.eval (1 / 8) ∧
        (P.degree : ℝ) ≤ 2 ^ (1 / 8 : ℝ) * (F.size : ℝ) ^ (79 / 80 : ℝ) from H _ F rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IHs =>
    intro F hF
    have Hk : ∀ G : B2Formula n, G.size < s → LvB2 R (E k) (c k) G := by
      intro G hG
      obtain ⟨P, hP, hd⟩ := IHs G.size hG G rfl
      obtain ⟨Q, hQ, hQd⟩ := amplify P G.eval (1 / 8) (by norm_num) hP t
      refine ⟨Q, hQ.mono ?_, ?_⟩
      · have h1 : ((2 ^ (2 * t + 1) * 2 ^ (E k) : ℕ) : ℝ) ≤ ((8 ^ (t + 1) : ℕ) : ℝ) := by
          exact_mod_cast hmaj
        push_cast at h1
        rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
        rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
        linarith
      · calc (Q.degree : ℝ) ≤ ((2 * t + 1) * P.degree : ℕ) := by exact_mod_cast hQd
          _ = ((2 * t + 1 : ℕ) : ℝ) * P.degree := by push_cast; ring
          _ ≤ ((2 * t + 1 : ℕ) : ℝ) * (2 ^ (1 / 8 : ℝ) * (G.size : ℝ) ^ (79 / 80 : ℝ)) := by gcongr
          _ = (((2 * t + 1 : ℕ) : ℝ) * 2 ^ (1 / 8 : ℝ)) * (G.size : ℝ) ^ (79 / 80 : ℝ) := by ring
          _ ≤ c k * (G.size : ℝ) ^ (79 / 80 : ℝ) := by gcongr
    have Hall : ∀ j, j ≤ k → ∀ G : B2Formula n, G.size < s → LvB2 R (E (k - j)) (c (k - j)) G := by
      intro j
      induction j with
      | zero => intro _; simpa using Hk
      | succ j ihj =>
        intro hj G hG
        have hi : k - (j + 1) < k := by omega
        have hi1 : k - (j + 1) + 1 = k - j := by omega
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hlev _ hi
        rw [hi1] at h7 h8
        exact level_step_b2 _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 (hcpos _ (by omega)).le
          (hcpos _ (by omega)) h7 h8 G (fun G' hG' => ihj (by omega) G' (by omega))
    have H1 : ∀ G : B2Formula n, G.size < s → LvB2 R (E 1) (c 1) G := by
      have h1 := Hall (k - 1) (by omega)
      rwa [show k - (k - 1) = 1 by omega] at h1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hlev 0 hk
    obtain ⟨P, hP, hd⟩ := level_step_b2 (R := R) _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
      (hcpos 0 (by omega)).le (hcpos 1 (by omega)) h7 h8 F (fun G hG => H1 G (by omega))
    refine ⟨P, ?_, hd.trans ?_⟩
    · rw [hE0] at hP; norm_num at hP; exact hP
    · gcongr

private theorem from_nat_cert_b2 {R : Type} [CommRing R] {n : ℕ}
    (k tt S : ℕ) (E Rr A B C : ℕ → ℕ) (hS0 : 0 < S)
    (hchk : Cert.checkAllB2 S E Rr A B C k = true)
    (hf1 : 2 * (2 * tt + 1) ^ 8 * S ^ 8 ≤ C k ^ 8)
    (hf2 : 2 * tt + 1 + E k ≤ 3 * (tt + 1))
    (hf3 : C 0 ^ 8 ≤ 2 * S ^ 8)
    (hf4 : E 0 = 3) (hf5 : 0 < C k) (hf6 : 0 < k) (F : B2Formula n) :
    ∃ P : ProbPoly R n, P.Computes F.eval (1 / 8) ∧
      (P.degree : ℝ) ≤ 2 ^ (1 / 8 : ℝ) * (F.size : ℝ) ^ (79 / 80 : ℝ) := by
  have hS : (0 : ℝ) < S := by exact_mod_cast hS0
  have hl := Cert.checkAllB2_spec S E Rr A B C k hchk
  apply chain_main_b2 k hf6 E Rr (fun i => (A i : ℝ) / S) (fun i => (B i : ℝ) / S)
    (fun i => (C i : ℝ) / S) tt hf4
  · intro i hi
    have h := hl i hi
    simp only [Cert.okLvlB2, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6a⟩, h6b⟩, h7⟩ := h
    have h6 : 18 * Rr i * 2 ^ E i ≤ 2 ^ E (i + 1) := by
      calc 18 * Rr i * 2 ^ E i ≤ 2 ^ (E (i + 1) - E i) * 2 ^ E i :=
            Nat.mul_le_mul_right _ h6b
        _ = 2 ^ (E (i + 1) - E i + E i) := (pow_add 2 _ _).symm
        _ = 2 ^ E (i + 1) := by rw [Nat.sub_add_cancel h6a]
    refine ⟨h1, by positivity, ?_, by positivity, ?_, ?_, ?_, h6⟩
    · rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h2
    · rw [div_pow, mul_comm _ (Rr i : ℝ), mul_div_assoc', le_div_iff₀ (by positivity)]
      have hcast : ((6932 * (E i + 1) * S ^ 2 : ℕ) : ℝ) ≤ ((10000 * B i ^ 2 * Rr i : ℕ) : ℝ) := by
        exact_mod_cast h3
      push_cast at hcast
      norm_num
      linarith
    · rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h4
    · have hcast : ((A i * (3 * S + 4 * B i) * C (i + 1) : ℕ) : ℝ) ≤
          ((4 * S ^ 2 * C i : ℕ) : ℝ) := by
        exact_mod_cast h5
      push_cast at hcast
      have e1 : (A i : ℝ) / S * (3 / 4 + (B i : ℝ) / S) * ((C (i + 1) : ℝ) / S) =
          (A i * (3 * S + 4 * B i) * C (i + 1) : ℝ) / (4 * S ^ 3) := by
        field_simp
      have e2 : (C i : ℝ) / S = (4 * S ^ 2 * C i : ℝ) / (4 * S ^ 3) := by
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right hcast (by positivity)
  · intro i hi
    rcases Nat.lt_or_ge i k with h | h
    · have h' := hl i h
      simp only [Cert.okLvlB2, Bool.and_eq_true, decide_eq_true_eq] at h'
      have : (0 : ℝ) < C i := by exact_mod_cast h'.2
      positivity
    · have hik : i = k := by omega
      subst hik
      have : (0 : ℝ) < C i := by exact_mod_cast hf5
      positivity
  · have hm0 : (0 : ℝ) ≤ ((2 * tt + 1 : ℕ) : ℝ) * 2 ^ (1 / 8 : ℝ) := by positivity
    have hc0 : (0 : ℝ) ≤ (C k : ℝ) / S := by positivity
    have h28 : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← pow_le_pow_iff_left₀ hm0 hc0 (by norm_num : (8 : ℕ) ≠ 0)]
    rw [mul_pow, h28, div_pow, le_div_iff₀ (by positivity)]
    have hcast : ((2 * (2 * tt + 1) ^ 8 * S ^ 8 : ℕ) : ℝ) ≤ ((C k ^ 8 : ℕ) : ℝ) := by
      exact_mod_cast hf1
    push_cast at hcast ⊢
    linarith
  · calc 2 ^ (2 * tt + 1) * 2 ^ E k = 2 ^ (2 * tt + 1 + E k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (3 * (tt + 1)) := Nat.pow_le_pow_right (by omega) hf2
      _ = (2 ^ 3) ^ (tt + 1) := pow_mul 2 3 (tt + 1)
      _ = 8 ^ (tt + 1) := rfl
  · apply rpow8_le (by positivity) (by norm_num)
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hf3

/-- **Sublinear Probabilistic Degree of `B₂`-Formulas (`D^R_{1/8}(F) ≤ 2^(1/8) · s^(79/80)`)**:
every full-binary-basis Boolean formula `F` of leaf size `s` admits, over every commutative ring
`R`, a probabilistic polynomial of worst-case error at most `1 / 8` and degree at most
`2^(1/8) · s^(79/80)`. -/
theorem B2Formula.probDegree_one_eighth_le (R : Type) [CommRing R] {n : ℕ} (F : B2Formula n) :
    ∃ P : ProbPoly R n, P.Computes F.eval (1 / 8) ∧
      (P.degree : ℝ) ≤ 2 ^ (1 / 8 : ℝ) * (F.size : ℝ) ^ (79 / 80 : ℝ) :=
  from_nat_cert_b2 Cert.k Cert.tt Cert.S Cert.E Cert.Rr Cert.A Cert.B Cert.C
    Cert.check_final.2.2.2.2.2.2 Cert.check_levels Cert.check_final.1 Cert.check_final.2.1
    Cert.check_final.2.2.1 Cert.check_final.2.2.2.1 Cert.check_final.2.2.2.2.1
    Cert.check_final.2.2.2.2.2.1 F

/-! ### Small-size binary leaf-ball closure (`2 ≤ s < 2^50`) and `s^(99/100)` for all `s ≥ 1` -/

/-- Exact `{0, 1}`-indicator family of a single leaf subformula `G` (`G.size = 1`). -/
private noncomputable def leafIndB2 {R : Type} [CommRing R] {n : ℕ}
    (G : B2Formula n) : RInd R n Bool where
  Ω := Unit
  Y := fun _ b => if b then G.poly R else 1 - G.poly R

private lemma leafIndB2_good {R : Type} [CommRing R] {n : ℕ}
    (G : B2Formula n) (hG : G.size = 1) :
    (leafIndB2 (R := R) G).Good (fun x => G.eval x) 0 1 := by
  constructor
  · intro x
    have hempty : (leafIndB2 (R := R) G).bad (fun x => G.eval x) x = ∅ := by
      ext ω
      simp only [RInd.bad, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists, not_not]
      intro a
      simp only [leafIndB2]
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, B2Formula.eval_poly]
        by_cases hb : G.eval x = true <;> simp [hb, bit]
      · simp only [↓reduceIte, B2Formula.eval_poly]
        by_cases hb : G.eval x = true <;> simp [hb, bit]
    rw [hempty]; simp
  · intro ω a
    have h1 := G.totalDegree_poly_le (R := R)
    rw [hG] at h1
    cases a
    · simp only [leafIndB2, Bool.false_eq_true, ↓reduceIte]
      have hsub := totalDegree_sub (1 : MvPolynomial (Fin n) R) (G.poly R)
      rw [totalDegree_one] at hsub
      have hle : (1 - G.poly R).totalDegree ≤ 1 := hsub.trans (max_le (by omega) h1)
      exact_mod_cast hle
    · simp only [leafIndB2, ↓reduceIte]; exact_mod_cast h1

private lemma small_radius_20 (s : ℕ) (hs : s < 2 ^ 20) :
    (s : ℝ) / (115 / 100) ≤ (s : ℝ) ^ (99 / 100 : ℝ) := by
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsplit : (s : ℝ) ^ (99 / 100 : ℝ) * (s : ℝ) ^ (1 / 100 : ℝ) = s := by
    rw [← Real.rpow_add' h0 (by norm_num)]; norm_num
  have hq : (s : ℝ) ^ (1 / 100 : ℝ) ≤ 115 / 100 := by
    apply rpow100_le h0 (by norm_num)
    have hsle : (s : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hs.le
    linarith [show (2 : ℝ) ^ 20 ≤ (115 / 100) ^ 100 by norm_num]
  rw [div_le_iff₀ (by norm_num)]
  calc (s : ℝ) = (s : ℝ) ^ (99 / 100 : ℝ) * (s : ℝ) ^ (1 / 100 : ℝ) := hsplit.symm
    _ ≤ (s : ℝ) ^ (99 / 100 : ℝ) * (115 / 100) := by gcongr

private lemma small_radius_50 (s : ℕ) (hs : s < 2 ^ 50) :
    (s : ℝ) / (145 / 100) ≤ (s : ℝ) ^ (99 / 100 : ℝ) := by
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsplit : (s : ℝ) ^ (99 / 100 : ℝ) * (s : ℝ) ^ (1 / 100 : ℝ) = s := by
    rw [← Real.rpow_add' h0 (by norm_num)]; norm_num
  have hq : (s : ℝ) ^ (1 / 100 : ℝ) ≤ 145 / 100 := by
    apply rpow100_le h0 (by norm_num)
    have hsle : (s : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hs.le
    have hpow : (2 : ℝ) ^ 50 ≤ (145 / 100) ^ 100 := by
      have hsq : (2 : ℝ) ≤ (145 / 100 : ℝ) ^ 2 := by norm_num
      calc (2 : ℝ) ^ 50 ≤ ((145 / 100 : ℝ) ^ 2) ^ 50 :=
            pow_le_pow_left₀ (by norm_num) hsq 50
        _ = (145 / 100 : ℝ) ^ 100 := by ring
    linarith
  rw [div_le_iff₀ (by norm_num)]
  calc (s : ℝ) = (s : ℝ) ^ (99 / 100 : ℝ) * (s : ℝ) ^ (1 / 100 : ℝ) := hsplit.symm
    _ ≤ (s : ℝ) ^ (99 / 100 : ℝ) * (145 / 100) := by gcongr

private theorem small_case_b2 {R : Type} [CommRing R] {n : ℕ}
    (F : B2Formula n) (hs2 : 2 ≤ F.size) (hs : F.size < 2 ^ 50) :
    ∃ P : ProbPoly R n, P.Computes F.eval (1 / 3) ∧
      (P.degree : ℝ) ≤ (F.size : ℝ) ^ (99 / 100 : ℝ) := by
  set L := F.leaves
  set s := F.size
  have hlen : L.length = s := F.length_leaves
  set D : ℝ := (s : ℝ) ^ (99 / 100 : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  have hDs50 := small_radius_50 s hs
  have hmem : ∀ j : Fin L.length, L[j.1] ∈ L := fun j => List.getElem_mem _
  have hdet : ∀ x x', (∀ j : Fin L.length, (L[j.1]).eval x = (L[j.1]).eval x') →
      F.eval x = F.eval x' := by
    intro x x' h
    apply F.eval_congr_leaves
    intro G hG
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
    exact h ⟨i, hi⟩
  have hmiss : ∀ y : Fin L.length → Bool,
      ((univ.filter fun c => ¬ inBall (fun _ => (1 : ℝ)) D c y).card : ℝ) ≤
        1 / 3 * Fintype.card (Fin L.length → Bool) := by
    intro y
    have hcard : (Fintype.card (Fin L.length → Bool) : ℝ) = 2 ^ s := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hlen]; push_cast; ring
    rw [hcard]
    by_cases hsm : s ≤ 7
    · have hDs20 := small_radius_20 s (by omega)
      have hsub : univ.filter (fun c => ¬ inBall (fun _ => (1 : ℝ)) D c y) ⊆
          {fun j => !(y j)} := by
        intro c hc
        simp only [mem_filter, mem_univ, true_and, inBall, not_le, Finset.sum_const,
          nsmul_eq_mul, mul_one] at hc
        simp only [mem_singleton]
        have hdiff : diff c y = univ := by
          by_contra hne
          have hlt : (diff c y).card < L.length := by
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
            simpa using this
          have hcardle : ((diff c y).card : ℝ) ≤ s - 1 := by
            have : ((diff c y).card : ℝ) + 1 ≤ s := by
              exact_mod_cast (show (diff c y).card + 1 ≤ s by omega)
            linarith
          have h7 : (s : ℝ) ≤ 7 := by exact_mod_cast hsm
          have hlin : (s : ℝ) - 1 ≤ s / (115 / 100) := by
            rw [le_div_iff₀ (by norm_num)]; nlinarith
          linarith
        funext j
        have hj : j ∈ diff c y := by rw [hdiff]; exact mem_univ j
        simp only [diff, mem_filter, mem_univ, true_and] at hj
        cases hcj : c j <;> cases hyj : y j <;> simp_all
      have hcle := Finset.card_le_card hsub
      rw [card_singleton] at hcle
      have h1 : ((univ.filter fun c => ¬ inBall (fun _ => (1 : ℝ)) D c y).card : ℝ) ≤ 1 := by
        exact_mod_cast hcle
      have h4 : (4 : ℝ) ≤ 2 ^ s := by
        have : (2 : ℝ) ^ 2 ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs2
        linarith
      linarith
    · have hgt7 : 8 ≤ s := by omega
      let g : Fin L.length → Bool → ℝ := fun j a => if y j ≠ a then 1 else 0
      have hg : ∀ j a, 0 ≤ g j a ∧ g j a ≤ 1 := by
        intro j a; simp only [g]; split_ifs <;> norm_num
      have hmean : ∀ j, (∑ a, g j a) / Fintype.card Bool = 1 / 2 := by
        intro j; simp only [g, Fintype.sum_bool, Fintype.card_bool]
        cases y j <;> norm_num
      set τ : ℝ := D - s / 2 with hτ
      have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have hτ0 : 0 ≤ τ := by rw [hτ]; nlinarith
      have hV : ∑ j : Fin L.length, (1 : ℝ) ^ 2 ≤ s := by simp [hlen]
      have hH := hoeffding_count g (fun _ => 1) hg τ s hτ0 hs0 hV
      have hsub : univ.filter (fun c => ¬ inBall (fun _ => (1 : ℝ)) D c y) ⊆
          univ.filter (fun c : Fin L.length → Bool =>
            ∑ j, (∑ a, g j a) / Fintype.card Bool + τ ≤ ∑ j, g j (c j)) := by
        intro c hc'
        simp only [mem_filter, mem_univ, true_and, inBall, not_le] at hc' ⊢
        rw [Finset.sum_congr rfl (fun j _ => hmean j)]
        have heq : ∑ j ∈ diff c y, (1 : ℝ) = ∑ j, g j (c j) := by
          simp only [diff, g]; rw [Finset.sum_filter]
        rw [← heq]
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, hlen, nsmul_eq_mul] at hc' ⊢
        rw [hτ]; linarith
      have h1 := Finset.card_le_card hsub
      have h2 : ((univ.filter fun c => ¬ inBall (fun _ => (1 : ℝ)) D c y).card : ℝ) ≤
          Fintype.card (Fin L.length → Bool) * Real.exp (-2 * τ ^ 2 / s) :=
        le_trans (Nat.cast_le.mpr h1) (by convert hH)
      rw [hcard] at h2
      have h3 : Real.exp (-2 * τ ^ 2 / s) ≤ 1 / 4 := by
        have hlog : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
        have e2 : (1 : ℝ) / 4 = Real.exp (-(2 * Real.log 2)) := by
          rw [Real.exp_neg, show 2 * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
        rw [e2, Real.exp_le_exp, show -2 * τ ^ 2 / s = -(2 * τ ^ 2 / s) by ring, neg_le_neg_iff,
          le_div_iff₀ hs0]
        by_cases hs20 : s < 2 ^ 20
        · have hDs20 := small_radius_20 s hs20
          have hτb : (s : ℝ) * (100 / 115 - 1 / 2) ≤ τ := by
            rw [hτ]; rw [div_eq_mul_inv] at hDs20; nlinarith
          have h8 : (8 : ℝ) ≤ s := by exact_mod_cast hgt7
          have hpos1 : 0 ≤ (s : ℝ) * (100 / 115 - 1 / 2) := by positivity
          have hsq : ((s : ℝ) * (100 / 115 - 1 / 2)) ^ 2 ≤ τ ^ 2 := by gcongr
          nlinarith
        · have h20ge : (20 : ℝ) ≤ s := by
            have : 20 ≤ s := by omega
            exact_mod_cast this
          have hτb : (s : ℝ) * (100 / 145 - 1 / 2) ≤ τ := by
            rw [hτ]; rw [div_eq_mul_inv] at hDs50; nlinarith
          have hpos2 : 0 ≤ (s : ℝ) * (100 / 145 - 1 / 2) := by positivity
          have hsq : ((s : ℝ) * (100 / 145 - 1 / 2)) ^ 2 ≤ τ ^ 2 := by gcongr
          nlinarith
      calc ((univ.filter fun c => ¬ inBall (fun _ => (1 : ℝ)) D c y).card : ℝ)
          ≤ 2 ^ s * Real.exp (-2 * τ ^ 2 / s) := h2
        _ ≤ 2 ^ s * (1 / 4) := by gcongr
        _ ≤ 1 / 3 * 2 ^ s := by
          have : (0 : ℝ) ≤ 2 ^ s := by positivity
          linarith
  obtain ⟨P, hP, hdeg⟩ := compose (R := R) (fun _ : Fin L.length => Bool)
    (fun j x => (L[j.1]).eval x) F.eval hdet
    (fun j => leafIndB2 (L[j.1])) (fun _ => 0) (fun _ => 1)
    (fun j => leafIndB2_good _ (F.size_of_mem_leaves _ (hmem j))) (fun _ => by norm_num)
    D (1 / 3) hD0 (fun y => by convert hmiss y)
  exact ⟨P, hP.mono (by simp), hdeg⟩

/-- **Unit-Constant Sublinear Probabilistic Degree of `B₂`-Formulas (`D^R_{1/3}(F) ≤ s^(99/100)`)**:
for every commutative ring `R` and every full-binary-basis Boolean formula `F` of leaf size `s ≥ 1`
(allowing all `16` binary gates including `XOR` and `XNOR`), there exists a probabilistic
polynomial over `R` computing `F` with error at most `1 / 3` and total degree at most
`s^(99/100)`. -/
theorem B2Formula.probDegree_one_third_le_pow_99 (R : Type) [CommRing R] {n : ℕ}
    (F : B2Formula n) :
    ∃ P : ProbPoly R n, P.Computes F.eval (1 / 3) ∧
      (P.degree : ℝ) ≤ (F.size : ℝ) ^ (99 / 100 : ℝ) := by
  rcases Nat.lt_or_ge F.size 2 with h1 | h2
  · have hs : F.size = 1 := by have := F.size_pos; omega
    obtain ⟨P, hP, hd⟩ := F.exact_probPoly (R := R) (ε := 1 / 3) (by norm_num)
    refine ⟨P, hP, ?_⟩
    rw [hs] at hd ⊢
    simp only [Nat.cast_one, Real.one_rpow]
    exact_mod_cast hd
  · rcases Nat.lt_or_ge F.size (2 ^ 50) with h3 | h4
    · exact small_case_b2 F h2 h3
    · obtain ⟨P, hP, hd⟩ := B2Formula.probDegree_one_eighth_le R F
      refine ⟨P, hP.mono (by norm_num), hd.trans ?_⟩
      have h0 : (0 : ℝ) ≤ F.size := Nat.cast_nonneg _
      have hsplit : (F.size : ℝ) ^ (99 / 100 : ℝ) =
          (F.size : ℝ) ^ (79 / 80 : ℝ) * (F.size : ℝ) ^ (1 / 400 : ℝ) := by
        rw [← Real.rpow_add' h0 (by norm_num)]; norm_num
      have hq : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (F.size : ℝ) ^ (1 / 400 : ℝ) := by
        have e : (2 : ℝ) ^ (1 / 8 : ℝ) = ((2 : ℝ) ^ (50 : ℝ)) ^ (1 / 400 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        rw [e]
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        have h4R : ((2 ^ 50 : ℕ) : ℝ) ≤ F.size := by exact_mod_cast h4
        rw [show (2 : ℝ) ^ (50 : ℝ) = ((2 ^ 50 : ℕ) : ℝ) by norm_num]
        exact h4R
      rw [hsplit, mul_comm (2 ^ (1 / 8 : ℝ))]
      gcongr

/-- Specialization over `𝔽₂ = ZMod 2` resolving the full-binary-basis (`B₂`) probabilistic degree
bound `D^{𝔽₂}_{1/3}(F) ≤ s^(99/100)` for every `B₂`-formula `F`. -/
theorem B2Formula.probDegree_F2_le_pow_99 {n : ℕ} (F : B2Formula n) :
    ∃ P : ProbPoly (ZMod 2) n, P.Computes F.eval (1 / 3) ∧
      (P.degree : ℝ) ≤ (F.size : ℝ) ^ (99 / 100 : ℝ) :=
  B2Formula.probDegree_one_third_le_pow_99 (ZMod 2) F

end TruthMines.Results.FullBasisFormulaDegree
