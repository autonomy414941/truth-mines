module

public import TruthMines.Results.ErdosPrimePowerCofactorValues.Basic
public import TruthMines.Results.ErdosPrimePowerCofactorValues.SieveMoments

/-!
# Factored Candidate Triples and Off-Diagonal Sieve Moment Bounds

This module defines Campbell's three-tier factored candidate parameters
$\mathcal{A}_Y = \{e \cdot t \cdot r : e \in \mathcal{E}_Y, \, t \in \mathcal{T}_Y, \, r \in \mathcal{R}_Y\}$
at scale $X = Y^K$ (`K = 20521000000`)—refined by restricting $\mathcal{E}_Y$ to squarefree
integers $e \equiv 2 \pmod 4$ in $(Y, Y^{11}]$—and proves the harmonic lower bound on
$\mathcal{E}_Y$ together with both off-diagonal collision moment bounds ($c = d, r \ne s$ and
$c \ne d$).
-/

public noncomputable section

open Finset
open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.Results.ErdosPrimePowerCofactorValues

/-! ### 1. Locked-in exponent parameters and candidate sets -/

/-- Upper exponent $b_E = 11$ for $\mathcal{E}_Y \subset (Y, Y^{11}]$. -/
@[expose] def expBE : ℕ := 11

/-- Lower exponent $a_T = 12$ for middle primes $\mathcal{T}_Y \subset (Y^{12}, Y^{26244}]$. -/
@[expose] def expAT : ℕ := 12

/-- Upper exponent $b_T = 2187 \cdot 12 = 26244$ for $\mathcal{T}_Y$. -/
@[expose] def expBT : ℕ := 26244

/-- Divisor cutoff exponent $\theta_T = 5$ for $\mathcal{T}_Y$-averaging. -/
@[expose] def expThT : ℕ := 5

/-- Degree/size bound exponent $M_H = 3 (b_E + b_T) + 1 = 78766$ for $|H(c, d)| \le Y^{M_H}$. -/
@[expose] def expMH : ℕ := 78766

/-- Lower exponent $a_R = 119000$ for inner primes $\mathcal{R}_Y \subset (Y^{119000}, Y^{260253000}]$. -/
@[expose] def expAR : ℕ := 119000

/-- Upper exponent $b_R = 2187 \cdot 119000 = 260253000$ for $\mathcal{R}_Y$. -/
@[expose] def expBR : ℕ := 260253000

/-- Divisor cutoff exponent $\theta_R = 59498$ for $\mathcal{R}_Y$-averaging. -/
@[expose] def expThR : ℕ := 59498

/-- Combined upper exponent $b_A = b_E + b_T + b_R = 260279255$ for $a \in \mathcal{A}_Y$. -/
@[expose] def expBA : ℕ := 260279255

/-- Quadratic polynomial degree bound $M_R = 2 b_R + 78770 = 520584770$ for $\mathcal{R}_Y$ forms. -/
@[expose] def expMR : ℕ := 520700000

/-- Half-exponent $z_{\mathrm{half}} = 5000000000$ of the Selberg $\Lambda^2$ cutoff $z = Y^{2 z_{\mathrm{half}}}$. -/
@[expose] def expZHalf : ℕ := 5000000000

/-- Full cutoff exponent $z_{\mathrm{exp}} = 2 z_{\mathrm{half}} = 10000000000$. -/
@[expose] def expZ : ℕ := 10000000000

/-- Total scale exponent $K = 20521000000$ ($X = Y^K$, $K > 2 b_A + 2 z_{\mathrm{exp}} + 2$). -/
@[expose] def scaleK : ℕ := 20521000000

/-- Squarefree $e \in (Y, Y^{11}]$ with $e \equiv 2 \pmod 4$. -/
@[expose] def candE (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Y ^ expBE)).filter (fun e : ℕ ↦ Y < e ∧ e % 4 = 2 ∧ Squarefree e)

/-- Middle primes $t \in (Y^{12}, Y^{26244}]$. -/
@[expose] def candT (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Y ^ expBT)).filter (fun t : ℕ ↦ t.Prime ∧ Y ^ expAT < t)

/-- Inner primes $r \in (Y^{119000}, Y^{260253000}]$. -/
@[expose] def candR (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Y ^ expBR)).filter (fun r : ℕ ↦ r.Prime ∧ Y ^ expAR < r)

/-- First-two-tier products $c = e \cdot t$ ($e \in \mathcal{E}_Y, t \in \mathcal{T}_Y$). -/
@[expose] def candC (Y : ℕ) : Finset ℕ :=
  ((candE Y) ×ˢ (candT Y)).image (fun et ↦ et.1 * et.2)

/-- Full three-tier products $a = c \cdot r$ ($c \in \mathcal{C}_Y, r \in \mathcal{R}_Y$). -/
@[expose] def candA (Y : ℕ) : Finset ℕ :=
  ((candC Y) ×ˢ (candR Y)).image (fun cr ↦ cr.1 * cr.2)

/-- Resultant integer $H(c, d) = c^2 w_1(d) - d^2 w_1(c)$. -/
@[expose] def resultantH (c d : ℕ) : ℤ :=
  (c : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ) - (d : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ)

/-! ### 2. Structural properties, unique factorization, and harmonic lower bound on $\mathcal{E}_Y$ -/

theorem candE_props {Y e : ℕ} (he : e ∈ candE Y) :
    1 ≤ e ∧ Y < e ∧ e ≤ Y ^ expBE ∧ e % 4 = 2 ∧ Squarefree e := by
  rcases mem_filter.mp he with ⟨heI, hgt, hmod, hsq⟩
  exact ⟨(mem_Icc.mp heI).1, hgt, (mem_Icc.mp heI).2, hmod, hsq⟩

theorem candT_props {Y t : ℕ} (ht : t ∈ candT Y) :
    t.Prime ∧ Y ^ expAT < t ∧ t ≤ Y ^ expBT := by
  rcases mem_filter.mp ht with ⟨htI, hpr, hgt⟩
  exact ⟨hpr, hgt, (mem_Icc.mp htI).2⟩

theorem candR_props {Y r : ℕ} (hr : r ∈ candR Y) :
    r.Prime ∧ Y ^ expAR < r ∧ r ≤ Y ^ expBR := by
  rcases mem_filter.mp hr with ⟨hrI, hpr, hgt⟩
  exact ⟨hpr, hgt, (mem_Icc.mp hrI).2⟩

theorem injOn_candC (Y : ℕ) (hY : 2 ≤ Y) :
    Set.InjOn (fun et : ℕ × ℕ ↦ et.1 * et.2) ↑((candE Y) ×ˢ (candT Y)) := by
  rintro ⟨e₁, t₁⟩ h1 ⟨e₂, t₂⟩ h2 heq
  dsimp at heq
  rcases mem_product.mp h1 with ⟨he1, ht1⟩
  rcases mem_product.mp h2 with ⟨he2, ht2⟩
  rcases candE_props he1 with ⟨he1_pos, _, he1_le, _, _⟩
  rcases candE_props he2 with ⟨_, _, he2_le, _, _⟩
  rcases candT_props ht1 with ⟨ht1_pr, ht1_gt, _⟩
  rcases candT_props ht2 with ⟨ht2_pr, ht2_gt, _⟩
  have he2_lt_t1 : e₂ < t₁ :=
    lt_of_le_of_lt he2_le (lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by decide : expBE < expAT)) ht1_gt.le)
  have ht1_not_e2 : ¬ t₁ ∣ e₂ := fun hd ↦ by
    have := Nat.le_of_dvd (by omega) hd; omega
  have ht1_dvd : t₁ ∣ e₂ * t₂ := ⟨e₁, by linarith⟩
  have ht12 : t₁ = t₂ := by
    rcases ht1_pr.dvd_mul.mp ht1_dvd with h | h
    · exact absurd h ht1_not_e2
    · exact ((ht2_pr.dvd_iff_eq ht1_pr.ne_one).mp h).symm
  subst ht12
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right ht1_pr.pos heq) rfl

theorem candC_props {Y c : ℕ} (hY : 2 ≤ Y) (hc : c ∈ candC Y) :
    1 ≤ c ∧ Y ^ (expAT + 1) < c ∧ c ≤ Y ^ (expBE + expBT) ∧
      2 ∣ c ∧ ¬ 4 ∣ c ∧ Squarefree c := by
  rcases mem_image.mp hc with ⟨⟨e, t⟩, het, rfl⟩
  rcases mem_product.mp het with ⟨he, ht⟩
  dsimp at he ht ⊢
  rcases candE_props he with ⟨he1, he_gt, he_le, hmod, hsq_e⟩
  rcases candT_props ht with ⟨ht_pr, ht_gt, ht_le⟩
  have he_lt_t : e < t :=
    lt_of_le_of_lt he_le (lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by decide : expBE < expAT)) ht_gt.le)
  have ht_not_e : ¬ t ∣ e := fun hd ↦ by have := Nat.le_of_dvd he1 hd; omega
  have hcop : e.Coprime t := (ht_pr.coprime_iff_not_dvd.mpr ht_not_e).symm
  have ht_odd : t % 2 = 1 := by
    rcases ht_pr.eq_two_or_odd with rfl | h
    · have : 2 ^ expAT < 2 := lt_of_le_of_lt (Nat.pow_le_pow_left hY expAT) ht_gt
      exfalso; revert this; decide
    · exact h
  refine ⟨Nat.mul_pos he1 ht_pr.pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_comm expAT 1, pow_add, pow_one]
    exact Nat.mul_lt_mul'' he_gt ht_gt
  · rw [pow_add]; exact Nat.mul_le_mul he_le ht_le
  · exact dvd_mul_of_dvd_left ⟨2 * (e / 4) + 1, by omega⟩ t
  · intro h4
    have h2e : 2 ∣ e := ⟨2 * (e / 4) + 1, by omega⟩
    let u := e / 2
    have he_eq : e = 2 * u := by omega
    have hu_odd : u % 2 = 1 := by omega
    rw [he_eq, mul_assoc] at h4
    have h2_ut : 2 ∣ u * t := by
      rcases h4 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    rcases Nat.prime_two.dvd_mul.mp h2_ut with ⟨m, hm⟩ | ⟨m, hm⟩ <;> omega
  · exact (Nat.squarefree_mul hcop).mpr ⟨hsq_e, ht_pr.squarefree⟩

theorem injOn_candA (Y : ℕ) (hY : 2 ≤ Y) :
    Set.InjOn (fun cr : ℕ × ℕ ↦ cr.1 * cr.2) ↑((candC Y) ×ˢ (candR Y)) := by
  rintro ⟨c₁, r₁⟩ h1 ⟨c₂, r₂⟩ h2 heq
  dsimp at heq
  rcases mem_product.mp h1 with ⟨hc1, hr1⟩
  rcases mem_product.mp h2 with ⟨hc2, hr2⟩
  rcases candC_props hY hc1 with ⟨_, _, hc1_le, _, _, _⟩
  rcases candC_props hY hc2 with ⟨hc2_pos, _, hc2_le, _, _, _⟩
  rcases candR_props hr1 with ⟨hr1_pr, hr1_gt, _⟩
  rcases candR_props hr2 with ⟨hr2_pr, _, _⟩
  have hc2_lt_r1 : c₂ < r₁ :=
    lt_of_le_of_lt hc2_le (lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by omega) (by decide : expBE + expBT < expAR)) hr1_gt.le)
  have hr1_not_c2 : ¬ r₁ ∣ c₂ := fun hd ↦ by have := Nat.le_of_dvd hc2_pos hd; omega
  have hr1_dvd : r₁ ∣ c₂ * r₂ := ⟨c₁, by linarith⟩
  have hr12 : r₁ = r₂ := by
    rcases hr1_pr.dvd_mul.mp hr1_dvd with h | h
    · exact absurd h hr1_not_c2
    · exact ((hr2_pr.dvd_iff_eq hr1_pr.ne_one).mp h).symm
  subst hr12
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hr1_pr.pos heq) rfl

theorem candA_props {Y a : ℕ} (hY : 2 ≤ Y) (ha : a ∈ candA Y) :
    1 ≤ a ∧ a ≤ Y ^ expBA ∧ 2 ∣ a ∧ ¬ 4 ∣ a := by
  rcases mem_image.mp ha with ⟨⟨c, r⟩, hcr, rfl⟩
  rcases mem_product.mp hcr with ⟨hc, hr⟩
  dsimp at hc hr ⊢
  rcases candC_props hY hc with ⟨hc1, _, hc_le, h2c, h4c, _⟩
  rcases candR_props hr with ⟨hr_pr, hr_gt, hr_le⟩
  have hr_odd : r % 2 = 1 := by
    rcases hr_pr.eq_two_or_odd with hr2 | h
    · exfalso
      have hlt : 2 < r := calc
        2 ≤ Y := hY
        _ = Y ^ 1 := (pow_one Y).symm
        _ < Y ^ expAR := Nat.pow_lt_pow_right (lt_of_lt_of_le one_lt_two hY) (by decide : 1 < expAR)
        _ < r := hr_gt
      omega
    · exact h
  refine ⟨Nat.mul_pos hc1 hr_pr.pos, ?_, dvd_mul_of_dvd_left h2c r, ?_⟩
  · have hsum : expBE + expBT + expBR = expBA := rfl
    rw [← hsum, pow_add]
    exact Nat.mul_le_mul hc_le hr_le
  · intro h4
    rcases h2c with ⟨u, rfl⟩
    have hu_odd : ¬ 2 ∣ u := fun ⟨v, hv⟩ ↦ h4c ⟨v, by rw [hv]; ring⟩
    rw [mul_assoc] at h4
    have h2_ur : 2 ∣ u * r := by rcases h4 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    rcases Nat.prime_two.dvd_mul.mp h2_ur with h2u | ⟨m, hm⟩
    · exact hu_odd h2u
    · omega

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private lemma sum_evenModFour_div_odd_le {Z m : ℕ} (hZ : 1 ≤ Z) (hm1 : 1 ≤ m) (hm_odd : ¬ 2 ∣ m) :
    (∑ e ∈ (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2 ∧ m ∣ e), (1 : ℝ) / (e : ℝ)) ≤
      (1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ)) := by
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ 2 * m * (2 * j + 1), fun a b h ↦ by
    dsimp at h
    have : 2 * a + 1 = 2 * b + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m) h
    omega⟩
  have hsub : (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2 ∧ m ∣ e) ⊆
      (Finset.Icc 0 Z).map emb := by
    intro e he
    rcases mem_filter.mp he with ⟨heI, hmod, hme⟩
    rcases mem_Icc.mp heI with ⟨_, heZ⟩
    have h2e : 2 ∣ e := ⟨2 * (e / 4) + 1, by omega⟩
    let u := e / 2
    have he_eq : e = 2 * u := by omega
    have hu_odd : u % 2 = 1 := by omega
    have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd
    have hmu : m ∣ u := hcop2m.symm.dvd_of_dvd_mul_left (he_eq ▸ hme)
    rcases hmu with ⟨v, huv⟩
    have he_mv : e = 2 * (m * v) := by rw [he_eq, huv]
    have hv_odd : v % 2 = 1 := by
      by_contra hve; have : 2 ∣ v := ⟨v / 2, by omega⟩
      rcases this with ⟨w, hw⟩
      have h2u : 2 ∣ u := ⟨m * w, by rw [huv, hw]; ring⟩
      rcases h2u with ⟨z, hz⟩; omega
    refine mem_map.mpr ⟨v / 2, mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · have : v ≤ m * v := Nat.le_mul_of_pos_left v hm1
      have : v / 2 ≤ e := by omega
      exact this.trans heZ
    · change 2 * m * (2 * (v / 2) + 1) = e
      have : 2 * (v / 2) + 1 = v := by omega
      rw [this, he_mv]; ring
  calc ∑ e ∈ (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2 ∧ m ∣ e), (1 : ℝ) / (e : ℝ)
      ≤ ∑ e ∈ (Finset.Icc 0 Z).map emb, (1 : ℝ) / (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          div_nonneg zero_le_one (Nat.cast_nonneg _)
    _ = ∑ j ∈ Finset.Icc 0 Z, (1 : ℝ) / (((2 * m * (2 * j + 1) : ℕ) : ℝ)) := by
        rw [Finset.sum_map]; rfl
    _ ≤ (1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ)) := by
        have hsplit : Finset.Icc 0 Z = insert 0 (Finset.Icc 1 Z) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        have hnot : (0 : ℕ) ∉ Finset.Icc 1 Z := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have hj0 : (1 : ℝ) / (((2 * m * (2 * 0 + 1) : ℕ) : ℝ)) = 2 / (4 * (m : ℝ)) := by
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          push_cast; field_simp [hm0]; ring
        have hrest : ∑ j ∈ Finset.Icc 1 Z, 1 / (((2 * m * (2 * j + 1) : ℕ) : ℝ)) ≤
            (1 / (4 * (m : ℝ))) * ∑ j ∈ Finset.Icc 1 Z, (j : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
          have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          rw [show (1 / (4 * (m : ℝ))) * (j : ℝ)⁻¹ = 1 / (4 * (m : ℝ) * (j : ℝ)) by
            rw [inv_eq_one_div]; ring]
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          push_cast; nlinarith
        have hlog := mul_le_mul_of_nonneg_left (sum_inv_le_log Z hZ)
          (by positivity : (0 : ℝ) ≤ 1 / (4 * (m : ℝ)))
        rw [hj0]
        have hlin : 2 / (4 * (m : ℝ)) + (1 / (4 * (m : ℝ))) * (1 + Real.log (Z : ℝ)) =
            (1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ)) := by ring
        linarith

/-- Harmonic lower bound on squarefree $e \equiv 2 \pmod 4$ in $(Y, Y^{11}]$:
for all $Y \ge 50000000000$, $\sum_{e \in \mathcal{E}_Y} \frac{1}{e} \ge \frac{7}{4} \log Y$. -/
theorem sum_candE_inv_ge {Y : ℕ} (hY : 50000000000 ≤ Y) :
    (7 / 4 : ℝ) * Real.log (Y : ℝ) ≤ ∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ) := by
  classical
  have hlogY_ge20 : (20 : ℝ) ≤ Real.log (Y : ℝ) := by
    have he : Real.exp 1 ≤ 272 / 100 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hexp20 : Real.exp 20 ≤ (Y : ℝ) := by
      have h1 : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h2 : (Real.exp 1) ^ 20 ≤ (50000000000 : ℝ) :=
        (pow_le_pow_left₀ (Real.exp_nonneg 1) he 20).trans (by norm_num)
      exact h2.trans (by exact_mod_cast hY)
    calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos 20) hexp20
  let allE := (Finset.Icc 1 (Y ^ expBE)).filter (fun e : ℕ ↦ Y < e ∧ e % 4 = 2)
  let badE := (Finset.Icc 1 (Y ^ expBE)).filter (fun e : ℕ ↦ Y < e ∧ e % 4 = 2 ∧ ¬ Squarefree e)
  have hpart : allE = candE Y ∪ badE := by
    ext e; simp only [allE, badE, candE, mem_union, mem_filter]
    exact ⟨fun ⟨hI, hgt, hm⟩ ↦ by
        by_cases hsq : Squarefree e
        · exact Or.inl ⟨hI, hgt, hm, hsq⟩
        · exact Or.inr ⟨hI, hgt, hm, hsq⟩,
      fun h ↦ h.elim (fun ⟨hI, hgt, hm, _⟩ ↦ ⟨hI, hgt, hm⟩)
        (fun ⟨hI, hgt, hm, _⟩ ↦ ⟨hI, hgt, hm⟩)⟩
  have hdisj : Disjoint (candE Y) badE := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_filter.mp h2).2.2.2 (mem_filter.mp h1).2.2.2
  have hsum_split : (∑ e ∈ allE, (1 : ℝ) / (e : ℝ)) =
      (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) + ∑ e ∈ badE, (1 : ℝ) / (e : ℝ) := by
    rw [hpart, Finset.sum_union hdisj]
  -- 1) Lower bound on `allE`: embed `j ∈ range (Y^11 / 4 - Y)` via `j ↦ 4 * (Y + j) + 2`
  have hall_ge : (5 / 2 : ℝ) * Real.log (Y : ℝ) - 1 ≤ ∑ e ∈ allE, (1 : ℝ) / (e : ℝ) := by
    let M : ℕ := Y ^ expBE / 4 - Y
    have hY11_div4 : Y + 1 ≤ Y ^ expBE / 4 := by
      have : 4 * (Y + 1) ≤ Y ^ 11 := by
        calc 4 * (Y + 1) ≤ Y * Y := by nlinarith
          _ = Y ^ 2 := (sq Y).symm
          _ ≤ Y ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by dsimp [expBE]; omega)
    let emb : ℕ ↪ ℕ := ⟨fun i ↦ 4 * (Y + i) + 2, fun a b h ↦ by dsimp at h; omega⟩
    have himg : (range M).map emb ⊆ allE := by
      intro e he
      rcases mem_map.mp he with ⟨i, hi, rfl⟩
      have hi_lt : i < M := mem_range.mp hi
      change 4 * (Y + i) + 2 ∈ allE
      have hle : 4 * (Y + i) + 2 ≤ Y ^ expBE := by
        have h1 : Y + i + 1 ≤ Y ^ expBE / 4 := by dsimp [M] at hi_lt; omega
        have h2 : (Y + i + 1) * 4 ≤ Y ^ expBE :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp h1
        omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hle⟩, by omega, by omega⟩
    have htele : Real.log (((Y + M + 1 : ℕ) : ℝ)) - Real.log (((Y + 1 : ℕ) : ℝ)) ≤
        ∑ i ∈ range M, (1 : ℝ) / (((Y + i + 1 : ℕ) : ℝ)) := by
      have hsub_eq := Finset.sum_range_sub (fun i : ℕ ↦ Real.log (((Y + i + 1 : ℕ) : ℝ))) M
      simp only [add_zero] at hsub_eq
      rw [show Y + M + 1 = Y + M + 1 by rfl] at hsub_eq
      rw [← hsub_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set t : ℝ := ((Y + i + 1 : ℕ) : ℝ)
      have ht : 0 < t := by dsimp [t]; positivity
      have hnext : ((Y + (i + 1) + 1 : ℕ) : ℝ) = t + 1 := by dsimp [t]; push_cast; ring
      rw [hnext]
      have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < t + 1) ht)
      rw [Real.log_div (by positivity) ht.ne'] at hl
      have h1 : (t + 1) / t - 1 = 1 / t := by field_simp [ht.ne']; ring
      linarith
    have hlog_num : (Y : ℝ) ^ 11 / 4 ≤ ((Y + M + 1 : ℕ) : ℝ) := by
      have hYM : Y + M + 1 = Y ^ expBE / 4 + 1 := by dsimp [M]; omega
      rw [hYM, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have hnat : Y ^ expBE ≤ (Y ^ expBE / 4 + 1) * 4 := by
        have := Nat.div_add_mod (Y ^ expBE) 4
        have := Nat.mod_lt (Y ^ expBE) (by decide : 0 < 4)
        omega
      dsimp [expBE] at hnat
      exact_mod_cast hnat
    have hlog_den : (((Y + 1 : ℕ) : ℝ)) ≤ 2 * (Y : ℝ) := by push_cast; norm_cast; omega
    have hlog_lo : 10 * Real.log (Y : ℝ) - 4 ≤
        Real.log (((Y + M + 1 : ℕ) : ℝ)) - Real.log (((Y + 1 : ℕ) : ℝ)) := by
      have hl1 := Real.log_le_log (by positivity) hlog_num
      have hl2 := Real.log_le_log (by positivity) hlog_den
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Nat.cast_ofNat] at hl1
      rw [Real.log_mul (by norm_num) (by positivity)] at hl2
      have hlog4 : Real.log 4 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
          show Real.log 4 = 2 * Real.log 2 by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num]
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc (5 / 2 : ℝ) * Real.log (Y : ℝ) - 1
        = (1 / 4 : ℝ) * (10 * Real.log (Y : ℝ) - 4) := by ring
      _ ≤ (1 / 4 : ℝ) * ∑ i ∈ range M, (1 : ℝ) / (((Y + i + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hlog_lo.trans htele) (by norm_num)
      _ ≤ ∑ i ∈ range M, (1 : ℝ) / (((4 * (Y + i) + 2 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [show (1 / 4 : ℝ) * (1 / ((Y + i + 1 : ℕ) : ℝ)) =
              1 / (4 * ((Y + i + 1 : ℕ) : ℝ)) by ring]
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          push_cast; linarith
      _ = ∑ e ∈ (range M).map emb, (1 : ℝ) / (e : ℝ) := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ e ∈ allE, (1 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg _)
  -- 2) Upper bound on `badE`: cover by odd squares `(2 * k + 1) ^ 2` for `k ∈ Icc 1 (Y ^ 6)`
  have hbad_le : (∑ e ∈ badE, (1 : ℝ) / (e : ℝ)) ≤
      (1 / 16 : ℝ) * (3 + 11 * Real.log (Y : ℝ)) := by
    have hcov : badE ⊆ (Finset.Icc 1 (Y ^ 6)).biUnion (fun k ↦
        (Finset.Icc 1 (Y ^ expBE)).filter (fun e ↦ e % 4 = 2 ∧ (2 * k + 1) ^ 2 ∣ e)) := by
      intro e he
      rcases mem_filter.mp he with ⟨heI, _, hmod, hnotsq⟩
      rcases mem_Icc.mp heI with ⟨he1, he_le⟩
      unfold Squarefree at hnotsq
      push Not at hnotsq
      rcases hnotsq with ⟨x, hxx, hnu⟩
      have hx_ne0 : x ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul, zero_dvd_iff] at hxx; omega
      have hx_ne1 : x ≠ 1 := fun h1 ↦ hnu (Nat.isUnit_iff.mpr h1)
      have hx_odd : x % 2 = 1 := by
        by_contra hxe
        have h2x : 2 ∣ x := ⟨x / 2, by omega⟩
        rcases h2x with ⟨u, rfl⟩
        have h4e : 4 ∣ e := dvd_trans (⟨u * u, by ring⟩ : 4 ∣ (2 * u) * (2 * u)) hxx
        rcases h4e with ⟨w, rfl⟩; omega
      let k := x / 2
      have hk1 : 1 ≤ k := by omega
      have hxk : 2 * k + 1 = x := by omega
      have hk_le : k ≤ Y ^ 6 := by
        have hsq_le : (2 * k + 1) ^ 2 ≤ Y ^ 11 := by
          rw [hxk, sq]; exact (Nat.le_of_dvd he1 hxx).trans he_le
        by_contra hgt; push Not at hgt
        have h1 : 2 * Y ^ 6 + 1 < 2 * k + 1 := by omega
        have h2 : Y ^ 12 < (2 * k + 1) ^ 2 := by
          calc Y ^ 12 = (Y ^ 6) ^ 2 := by ring
            _ < (2 * Y ^ 6 + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
            _ < (2 * k + 1) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
        have h3 : Y ^ 11 ≤ Y ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk1, hk_le⟩,
        mem_filter.mpr ⟨heI, hmod, by rwa [hxk, sq]⟩⟩
    have hZ1 : 1 ≤ Y ^ expBE := Nat.one_le_pow _ _ (by omega)
    have htele_odd : ∑ k ∈ Finset.Icc 1 (Y ^ 6), (1 : ℝ) / (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ 1 / 4 := by
      have hbij : ∑ k ∈ Finset.Icc 1 (Y ^ 6), (1 : ℝ) / (((2 * k + 1) ^ 2 : ℕ) : ℝ) =
          ∑ j ∈ range (Y ^ 6), (1 : ℝ) / (((2 * (j + 1) + 1) ^ 2 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rcases mem_Icc.mp hk with ⟨h1, h2⟩; exact mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          have := (mem_Icc.mp hk₁).1; have := (mem_Icc.mp hk₂).1; omega
        · intro j hj; exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by simp⟩
        · intro k hk; have := (mem_Icc.mp hk).1; rw [Nat.sub_add_cancel this]
      rw [hbij]
      calc ∑ j ∈ range (Y ^ 6), (1 : ℝ) / (((2 * (j + 1) + 1) ^ 2 : ℕ) : ℝ)
          ≤ ∑ j ∈ range (Y ^ 6),
              (1 / 4 : ℝ) * ((1 / (((j + 1 : ℕ) : ℝ))) - (1 / (((j + 1 + 1 : ℕ) : ℝ)))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            set t : ℝ := ((j + 1 : ℕ) : ℝ)
            have ht : 0 < t := by dsimp [t]; positivity
            have h1 : (((j + 1 + 1 : ℕ) : ℝ)) = t + 1 := by dsimp [t]; push_cast; ring
            have h2 : (((2 * (j + 1) + 1) ^ 2 : ℕ) : ℝ) = (2 * t + 1) ^ 2 := by
              dsimp [t]; push_cast; ring
            rw [h1, h2]
            have hdiff : (1 / 4 : ℝ) * (1 / t - 1 / (t + 1)) = 1 / (4 * t * (t + 1)) := by
              field_simp [ht.ne', show t + 1 ≠ 0 by positivity]; ring
            rw [hdiff]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        _ = (1 / 4 : ℝ) * (1 - 1 / (((Y ^ 6 + 1 : ℕ) : ℝ))) := by
            rw [← Finset.mul_sum]
            congr 1
            have hsub := Finset.sum_range_sub (fun j : ℕ ↦ (1 : ℝ) / (((j + 1 : ℕ) : ℝ))) (Y ^ 6)
            have hneg : ∑ j ∈ range (Y ^ 6),
                ((1 : ℝ) / (((j + 1 : ℕ) : ℝ)) - 1 / (((j + 1 + 1 : ℕ) : ℝ))) =
                -(∑ j ∈ range (Y ^ 6),
                  ((1 : ℝ) / (((j + 1 + 1 : ℕ) : ℝ)) - 1 / (((j + 1 : ℕ) : ℝ)))) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hneg, hsub]
            simp only [zero_add, Nat.cast_one, div_one]
            ring
        _ ≤ 1 / 4 := by
            have : (0 : ℝ) ≤ 1 / (((Y ^ 6 + 1 : ℕ) : ℝ)) := by positivity
            linarith
    calc ∑ e ∈ badE, (1 : ℝ) / (e : ℝ)
        ≤ ∑ e ∈ (Finset.Icc 1 (Y ^ 6)).biUnion (fun k ↦
            (Finset.Icc 1 (Y ^ expBE)).filter (fun e ↦ e % 4 = 2 ∧ (2 * k + 1) ^ 2 ∣ e)),
            (1 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
            div_nonneg zero_le_one (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.Icc 1 (Y ^ 6),
            ∑ e ∈ (Finset.Icc 1 (Y ^ expBE)).filter (fun e ↦ e % 4 = 2 ∧ (2 * k + 1) ^ 2 ∣ e),
              (1 : ℝ) / (e : ℝ) :=
          sum_biUnion_le_nonneg _ _ _ fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.Icc 1 (Y ^ 6),
            (1 / (4 * (((2 * k + 1) ^ 2 : ℕ) : ℝ))) * (3 + Real.log (((Y ^ expBE : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hm1 : 1 ≤ (2 * k + 1) ^ 2 := Nat.pow_pos (by omega)
          have hmodd : ¬ 2 ∣ (2 * k + 1) ^ 2 := fun h2 ↦ by
            have : 2 ∣ 2 * k + 1 := Nat.prime_two.dvd_of_dvd_pow h2
            omega
          exact sum_evenModFour_div_odd_le hZ1 hm1 hmodd
      _ = ((1 / 4 : ℝ) * (3 + 11 * Real.log (Y : ℝ))) *
            ∑ k ∈ Finset.Icc 1 (Y ^ 6), (1 : ℝ) / (((2 * k + 1) ^ 2 : ℕ) : ℝ) := by
          have hlog11 : Real.log (((Y ^ expBE : ℕ) : ℝ)) = 11 * Real.log (Y : ℝ) := by
            dsimp [expBE]; rw [Nat.cast_pow, Real.log_pow]; norm_num
          rw [hlog11, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (1 / 16 : ℝ) * (3 + 11 * Real.log (Y : ℝ)) := by
          have := mul_le_mul_of_nonneg_left htele_odd
            (by positivity : 0 ≤ (1 / 4 : ℝ) * (3 + 11 * Real.log (Y : ℝ)))
          linarith
  linarith

/-- Factored prime-reciprocal lower bound on $\mathcal{A}_Y$:
for all $Y \ge 50000000000$, $\sum_{a \in \mathcal{A}_Y} \frac{1}{a} \ge \frac{63}{4} \log Y$. -/
theorem sum_candA_inv_ge {Y : ℕ} (hY : 50000000000 ≤ Y) :
    (63 / 4 : ℝ) * Real.log (Y : ℝ) ≤ ∑ a ∈ candA Y, (1 : ℝ) / (a : ℝ) := by
  have hY2 : 2 ≤ Y := by omega
  have hY243 : 243 ≤ Y := by omega
  have hA_eq : ∑ a ∈ candA Y, (1 : ℝ) / (a : ℝ) =
      (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) *
        (∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ)) *
        (∑ r ∈ candR Y, (1 : ℝ) / (r : ℝ)) := by
    have hmul_div : ∀ u v : ℝ, (1 : ℝ) / (u * v) = ((1 : ℝ) / u) * ((1 : ℝ) / v) :=
      fun _ _ ↦ by ring
    dsimp [candA]
    rw [Finset.sum_image (injOn_candA Y hY2), Finset.sum_product]
    simp_rw [Nat.cast_mul, hmul_div, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    dsimp [candC]
    rw [Finset.sum_image (injOn_candC Y hY2), Finset.sum_product]
    simp_rw [Nat.cast_mul, hmul_div, ← Finset.mul_sum, ← Finset.sum_mul]
  have hE := sum_candE_inv_ge hY
  have hT : (3 : ℝ) ≤ ∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) :=
    sum_primes_inv_Ioc_ge hY243 (by decide : 12 ≤ expAT)
  have hR : (3 : ℝ) ≤ ∑ r ∈ candR Y, (1 : ℝ) / (r : ℝ) :=
    sum_primes_inv_Ioc_ge hY243 (by decide : 12 ≤ expAR)
  have hlog_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
  rw [hA_eq]
  calc (63 / 4 : ℝ) * Real.log (Y : ℝ)
      = ((7 / 4 : ℝ) * Real.log (Y : ℝ)) * 3 * 3 := by ring
    _ ≤ (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) * 3 * 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (by norm_num)) (by norm_num)
    _ ≤ (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) *
          (∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ)) * 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hT (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by norm_num)
    _ ≤ (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) *
          (∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ)) *
          (∑ r ∈ candR Y, (1 : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hR
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-! ### 3. Resultant elimination, divisor-count cutoff, and multiplicative weight identities -/

/-- Normalized off-diagonal collision weight attached to $(a, b) = (c r, d s)$. -/
@[expose] def collisionPairWeight (c r d s : ℕ) : ℝ :=
  let u := r * primePowerCofactorSum c + c
  let v := s * primePowerCofactorSum d + d
  let diff := ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs
  if Nat.gcd u v ∣ diff then
    ((Nat.gcd u v : ℝ) * tailTotientSq u * tailTotientSq v * tailTotientSq diff) /
      (((c : ℝ) * (r : ℝ)) * ((d : ℝ) * (s : ℝ)))
  else 0

theorem collisionPairWeight_nonneg (c r d s : ℕ) :
    0 ≤ collisionPairWeight c r d s := by
  dsimp [collisionPairWeight, tailTotientSq]
  split_ifs
  · positivity
  · exact le_rfl

/-- Polynomial elimination identity eliminating $r$ and $s$ simultaneously:
$c w_1(d) (r w_1(c) + c) - d w_1(c) (s w_1(d) + d) + w_1(c) w_1(d) (d s - c r) = H(c, d)$. -/
theorem resultantH_elim_identity (c d r s : ℕ) :
    (c : ℤ) * (primePowerCofactorSum d : ℤ) * ((r * primePowerCofactorSum c + c : ℕ) : ℤ) -
      (d : ℤ) * (primePowerCofactorSum c : ℤ) * ((s * primePowerCofactorSum d + d : ℕ) : ℤ) +
      (primePowerCofactorSum c : ℤ) * (primePowerCofactorSum d : ℤ) *
        ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)) = resultantH c d := by
  unfold resultantH; push_cast; ring

theorem gcd_dvd_resultantH {c d r s : ℕ}
    (hdvd : Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum d + d) ∣
      ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs) :
    Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum d + d) ∣
      (resultantH c d).natAbs := by
  let u := r * primePowerCofactorSum c + c
  let v := s * primePowerCofactorSum d + d
  let g := Nat.gcd u v
  have hgu : (g : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u v)
  have hgv : (g : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u v)
  have hgd : (g : ℤ) ∣ ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)) := Int.natCast_dvd.mpr hdvd
  have hH : (g : ℤ) ∣ resultantH c d := by
    rw [← resultantH_elim_identity c d r s]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hgu _) (dvd_mul_of_dvd_right hgv _))
      (dvd_mul_of_dvd_right hgd _)
  exact Int.natCast_dvd.mp hH

/-- For distinct squarefree $c, d \ge 1$, $H(c, d) = c^2 w_1(d) - d^2 w_1(c) \ne 0$. -/
theorem resultantH_ne_zero_of_ne {c d : ℕ} (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hsq_c : Squarefree c) (hsq_d : Squarefree d) (hne : c ≠ d) :
    resultantH c d ≠ 0 := by
  intro h0
  dsimp [resultantH] at h0
  have heq_int : (c : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ) =
      (d : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ) := sub_eq_zero.mp h0
  have heq_nat : c ^ 2 * primePowerCofactorSum d = d ^ 2 * primePowerCofactorSum c := by
    exact_mod_cast heq_int
  have hcop_c : (c ^ 2).Coprime (primePowerCofactorSum c) :=
    (coprime_self_primePowerCofactorSum hc1).pow_left 2
  have hcop_d : (d ^ 2).Coprime (primePowerCofactorSum d) :=
    (coprime_self_primePowerCofactorSum hd1).pow_left 2
  have hc2_dvd : c ^ 2 ∣ d ^ 2 :=
    hcop_c.dvd_of_dvd_mul_right ⟨primePowerCofactorSum d, heq_nat.symm⟩
  have hd2_dvd : d ^ 2 ∣ c ^ 2 :=
    hcop_d.dvd_of_dvd_mul_right ⟨primePowerCofactorSum c, heq_nat⟩
  have hsq_dvd : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → Squarefree m → m ^ 2 ∣ n ^ 2 → m ∣ n := by
    intro m n _ hn hsqm hmn2
    rw [← Nat.prod_primeFactors_of_squarefree hsqm]
    have hsub : m.primeFactors ⊆ n.primeFactors := fun p hp ↦ by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_m2 : p ∣ m ^ 2 := (Nat.dvd_of_mem_primeFactors hp).trans (dvd_pow_self m (by decide))
      have hp_n : p ∣ n := hpr.dvd_of_dvd_pow (hp_m2.trans hmn2)
      exact Nat.mem_primeFactors.mpr ⟨hpr, hp_n, by omega⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
  exact hne (Nat.dvd_antisymm (hsq_dvd hc1 hd1 hsq_c hc2_dvd) (hsq_dvd hd1 hc1 hsq_d hd2_dvd))

theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hpow : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    by_contra hgt; push Not at hgt
    have : (2 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    rw [hpow] at this; linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_le

theorem resultantH_size_le {Y c d : ℕ} (hY : 50000000000 ≤ Y)
    (hc : c ∈ candC Y) (hd : d ∈ candC Y) :
    ((resultantH c d).natAbs : ℝ) ≤ (Y : ℝ) ^ expMH := by
  have hY2 : 2 ≤ Y := by omega
  rcases candC_props hY2 hc with ⟨hc1, _, hc_le, _, _, _⟩
  rcases candC_props hY2 hd with ⟨hd1, _, hd_le, _, _, _⟩
  have hlogY_sqrt : Real.log (Y : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) := by
    have hs_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hl := Real.log_le_sub_one_of_pos hs_pos
    have hsq : Real.log (Y : ℝ) = 2 * Real.log (Real.sqrt (Y : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg Y), Real.log_pow, Nat.cast_ofNat]
    linarith
  have hw_bound : ∀ {m : ℕ}, 1 ≤ m → m ≤ Y ^ (expBE + expBT) →
      (primePowerCofactorSum m : ℝ) ≤ (1 / 2 : ℝ) * (Y : ℝ) ^ (expBE + expBT + 1) := by
    intro m hm1 hm_le
    have hmR : (m : ℝ) ≤ (Y : ℝ) ^ (expBE + expBT) := by exact_mod_cast hm_le
    have hw := primePowerCofactorSum_le_mul_log_div_log_two hm1
    have hlogm : Real.log (m : ℝ) ≤ ((expBE + expBT : ℕ) : ℝ) * Real.log (Y : ℝ) := by
      have hl := Real.log_le_log (by positivity) hmR
      rwa [Real.log_pow] at hl
    have hlog2 := log_two_ge_half
    have hdiv : Real.log (m : ℝ) / Real.log 2 ≤ 2 * (((expBE + expBT : ℕ) : ℝ) * Real.log (Y : ℝ)) := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      have hnn : 0 ≤ ((expBE + expBT : ℕ) : ℝ) * Real.log (Y : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y)))
      nlinarith
    have hsqrt_ge : (210040 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 210040)]
      refine Real.sqrt_le_sqrt ?_
      have hnum : (210040 : ℝ) ^ 2 ≤ 50000000000 := by norm_num
      exact hnum.trans (by exact_mod_cast hY)
    have hfactor : 2 * (((expBE + expBT : ℕ) : ℝ) * Real.log (Y : ℝ)) ≤ (1 / 2 : ℝ) * (Y : ℝ) := by
      have hconst : ((expBE + expBT : ℕ) : ℝ) = 26255 := by norm_num [expBE, expBT]
      rw [hconst]
      have hsqY : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg Y)
      nlinarith
    calc (primePowerCofactorSum m : ℝ)
        ≤ (m : ℝ) * (Real.log (m : ℝ) / Real.log 2) := hw
      _ ≤ ((Y : ℝ) ^ (expBE + expBT)) * ((1 / 2 : ℝ) * (Y : ℝ)) :=
          mul_le_mul hmR (hdiv.trans hfactor)
            (div_nonneg (Real.log_nonneg (by exact_mod_cast hm1)) (Real.log_pos one_lt_two).le)
            (by positivity)
      _ = (1 / 2 : ℝ) * (Y : ℝ) ^ (expBE + expBT + 1) := by rw [pow_succ]; ring
  have hcR : (c : ℝ) ≤ (Y : ℝ) ^ (expBE + expBT) := by exact_mod_cast hc_le
  have hdR : (d : ℝ) ≤ (Y : ℝ) ^ (expBE + expBT) := by exact_mod_cast hd_le
  have hwc := hw_bound hc1 hc_le
  have hwd := hw_bound hd1 hd_le
  have habs : ((resultantH c d).natAbs : ℝ) ≤
      (c : ℝ) ^ 2 * (primePowerCofactorSum d : ℝ) +
        (d : ℝ) ^ 2 * (primePowerCofactorSum c : ℝ) := by
    have hnat : (resultantH c d).natAbs ≤
        c ^ 2 * primePowerCofactorSum d + d ^ 2 * primePowerCofactorSum c := by
      unfold resultantH
      have hsub := Int.natAbs_sub_le ((c : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ))
        ((d : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ))
      have h1 : ((c : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ)).natAbs =
          c ^ 2 * primePowerCofactorSum d := by
        have hE : (c : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ) =
            ((c ^ 2 * primePowerCofactorSum d : ℕ) : ℤ) := by push_cast; ring
        simp only [hE, Int.natAbs_natCast]
      have h2 : ((d : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ)).natAbs =
          d ^ 2 * primePowerCofactorSum c := by
        have hE : (d : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ) =
            ((d ^ 2 * primePowerCofactorSum c : ℕ) : ℤ) := by push_cast; ring
        simp only [hE, Int.natAbs_natCast]
      omega
    exact_mod_cast hnat
  have hterm1 : (c : ℝ) ^ 2 * (primePowerCofactorSum d : ℝ) ≤ (1 / 2 : ℝ) * (Y : ℝ) ^ expMH := by
    calc (c : ℝ) ^ 2 * (primePowerCofactorSum d : ℝ)
        ≤ ((Y : ℝ) ^ (expBE + expBT)) ^ 2 * ((1 / 2 : ℝ) * (Y : ℝ) ^ (expBE + expBT + 1)) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg c) hcR 2) hwd
            (Nat.cast_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * (Y : ℝ) ^ expMH := by
          have hM : 2 * (expBE + expBT) + (expBE + expBT + 1) = expMH := rfl
          rw [← pow_mul, mul_comm _ 2, mul_left_comm, ← pow_add, hM]
  have hterm2 : (d : ℝ) ^ 2 * (primePowerCofactorSum c : ℝ) ≤ (1 / 2 : ℝ) * (Y : ℝ) ^ expMH := by
    calc (d : ℝ) ^ 2 * (primePowerCofactorSum c : ℝ)
        ≤ ((Y : ℝ) ^ (expBE + expBT)) ^ 2 * ((1 / 2 : ℝ) * (Y : ℝ) ^ (expBE + expBT + 1)) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg d) hdR 2) hwc
            (Nat.cast_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * (Y : ℝ) ^ expMH := by
          have hM : 2 * (expBE + expBT) + (expBE + expBT + 1) = expMH := rfl
          rw [← pow_mul, mul_comm _ 2, mul_left_comm, ← pow_add, hM]
  linarith

/-- Scale threshold ensuring $d(n) = |\mathrm{divisors}(n)| \le Y$ for all $1 \le n \le Y^M$. -/
@[expose] def divisorCountThreshold (M : ℕ) : ℝ :=
  Real.exp (48 * (M : ℝ) * (Real.exp (2 * (M : ℝ) * Real.log 2)) ^ 2)

theorem card_divisors_le_of_threshold {Y M n : ℕ}
    (hM : 1 ≤ M) (hY : divisorCountThreshold M ≤ (Y : ℝ)) (hn1 : 1 ≤ n)
    (hn_le : (n : ℝ) ≤ (Y : ℝ) ^ M) :
    (n.divisors.card : ℝ) ≤ (Y : ℝ) := by
  classical
  let Breal : ℝ := Real.exp (2 * (M : ℝ) * Real.log 2)
  have hB_ge1 : 1 ≤ Breal := by
    dsimp [Breal]; rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by have := Real.log_pos one_lt_two; positivity)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogY_ge : 48 * (M : ℝ) * Breal ^ 2 ≤ Real.log (Y : ℝ) := by
    have hY_pos : (0 : ℝ) < Y := lt_of_lt_of_le (Real.exp_pos _) hY
    have hl := Real.log_le_log (Real.exp_pos _) hY
    rwa [Real.log_exp] at hl
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by nlinarith
  have hYR1 : (1 : ℝ) ≤ Y := by
    have : Real.exp 0 ≤ (Y : ℝ) := (Real.exp_le_exp.mpr (by positivity)).trans hY
    rwa [Real.exp_zero] at this
  let B₀ : ℕ := ⌊Breal⌋₊
  let S₁ := n.primeFactors.filter (· ≤ B₀)
  let S₂ := n.primeFactors.filter (B₀ < ·)
  have hpart : n.primeFactors = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, mem_union, mem_filter]
    exact ⟨fun h ↦ by by_cases hp : p ≤ B₀ <;> [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, by omega⟩],
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hdiv_eq : (n.divisors.card : ℝ) =
      (∏ p ∈ S₁, ((n.factorization p + 1 : ℕ) : ℝ)) *
        (∏ p ∈ S₂, ((n.factorization p + 1 : ℕ) : ℝ)) := by
    rw [Nat.card_divisors (by omega : n ≠ 0), hpart, Finset.prod_union hdisj,
      Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  -- 1) Large primes `p > B₀`: `((∏_{p ∈ S₂} (k_p + 1))^2)^M ≤ ∏_{p ∈ S₂} p^{k_p} ≤ n ≤ Y^M`
  have hS2_sq : (∏ p ∈ S₂, ((n.factorization p + 1 : ℕ) : ℝ)) ^ 2 ≤ (Y : ℝ) := by
    have hpowM : ((∏ p ∈ S₂, ((n.factorization p + 1 : ℕ) : ℝ)) ^ 2) ^ M ≤ (Y : ℝ) ^ M := by
      rw [← pow_mul, ← Finset.prod_pow]
      have hB_eq : Breal = (2 : ℝ) ^ (2 * M) := by
        dsimp [Breal]
        have : 2 * (M : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 * M)) := by
          rw [Real.log_pow]; push_cast; ring
        rw [this, Real.exp_log (by positivity)]
      calc ∏ p ∈ S₂, ((n.factorization p + 1 : ℕ) : ℝ) ^ (2 * M)
          ≤ ∏ p ∈ S₂, (((p ^ (n.factorization p) : ℕ) : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
              have hgt : B₀ < p := (mem_filter.mp hp).2
              have hp_ge_B : Breal ≤ (p : ℝ) := by
                have h1 : Breal < (B₀ : ℝ) + 1 := Nat.lt_floor_add_one Breal
                have h2 : (B₀ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
                linarith
              let k := n.factorization p
              have hk2 : k + 1 ≤ 2 ^ k := Nat.lt_pow_self one_lt_two
              calc ((k + 1 : ℕ) : ℝ) ^ (2 * M)
                  ≤ (((2 ^ k : ℕ) : ℝ)) ^ (2 * M) :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk2) _
                _ = ((2 : ℝ) ^ (2 * M)) ^ k := by
                    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm k (2 * M), pow_mul]
                _ = Breal ^ k := by rw [← hB_eq]
                _ ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hp_ge_B k
                _ = ((p ^ k : ℕ) : ℝ) := (Nat.cast_pow p k).symm
        _ ≤ (n : ℝ) := by
            rw [← Nat.cast_prod]
            have hdvd : (∏ p ∈ S₂, p ^ (n.factorization p)) ∣ n :=
              (Finset.prod_dvd_prod_of_subset S₂ n.primeFactors
                (fun p ↦ p ^ (n.factorization p)) (Finset.filter_subset _ _)).trans
                (dvd_of_eq (Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)))
            exact_mod_cast Nat.le_of_dvd hn1 hdvd
        _ ≤ (Y : ℝ) ^ M := hn_le
    by_contra hgt; push Not at hgt
    have : (Y : ℝ) ^ M < ((∏ p ∈ S₂, ((n.factorization p + 1 : ℕ) : ℝ)) ^ 2) ^ M :=
      pow_lt_pow_left₀ hgt (Nat.cast_nonneg Y) (by omega)
    linarith
  -- 2) Small primes `p ≤ B₀`: `|S₁| ≤ Breal` and each `k_p + 1 ≤ 3 M log Y`
  have hS1_sq : (∏ p ∈ S₁, ((n.factorization p + 1 : ℕ) : ℝ)) ^ 2 ≤ (Y : ℝ) := by
    have hcard_S1 : (S₁.card : ℝ) ≤ Breal := by
      have hsub : S₁ ⊆ Finset.Icc 1 B₀ := fun p hp ↦
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le,
          (mem_filter.mp hp).2⟩
      have hc : S₁.card ≤ B₀ := (Finset.card_le_card hsub).trans (by simp)
      exact (by exact_mod_cast hc : (S₁.card : ℝ) ≤ B₀).trans (Nat.floor_le (by positivity))
    have hkp_le : ∀ p ∈ S₁, ((n.factorization p + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) * Real.log (Y : ℝ) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      let k := n.factorization p
      have h2k_le : (2 : ℝ) ^ k ≤ (Y : ℝ) ^ M := by
        have hnat : 2 ^ k ≤ n :=
          (Nat.pow_le_pow_left hpr.two_le k).trans (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p))
        have hnatR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hnat
        exact hnatR.trans hn_le
      have hlog_k : (k : ℝ) * Real.log 2 ≤ (M : ℝ) * Real.log (Y : ℝ) := by
        have hl := Real.log_le_log (by positivity) h2k_le
        rwa [Real.log_pow, Real.log_pow] at hl
      have hk_le : (k : ℝ) ≤ 2 * (M : ℝ) * Real.log (Y : ℝ) := by
        have hlog2 := log_two_ge_half
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      push_cast; nlinarith
    have hlog_term : Real.log (3 * (M : ℝ) * Real.log (Y : ℝ)) ≤
        Real.log (Y : ℝ) / (4 * Breal) + 12 * (M : ℝ) * Breal := by
      have h1 := Real.log_le_sub_one_of_pos
        (show 0 < (3 * (M : ℝ) * Real.log (Y : ℝ)) / (12 * (M : ℝ) * Breal) by positivity)
      rw [Real.log_div ((by positivity : (0 : ℝ) < 3 * (M : ℝ) * Real.log (Y : ℝ)).ne')
        ((by positivity : (0 : ℝ) < 12 * (M : ℝ) * Breal).ne')] at h1
      have hsimp : (3 * (M : ℝ) * Real.log (Y : ℝ)) / (12 * (M : ℝ) * Breal) =
          Real.log (Y : ℝ) / (4 * Breal) := by
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        have hB_ne : Breal ≠ 0 := by positivity
        field_simp [hM_ne, hB_ne]; ring
      rw [hsimp] at h1
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 12 * (M : ℝ) * Breal by positivity)
      linarith
    have hprod_le : ∏ p ∈ S₁, ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (3 * (M : ℝ) * Real.log (Y : ℝ)) ^ S₁.card := by
      calc ∏ p ∈ S₁, ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ ∏ _p ∈ S₁, (3 * (M : ℝ) * Real.log (Y : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hkp_le
        _ = (3 * (M : ℝ) * Real.log (Y : ℝ)) ^ S₁.card := Finset.prod_const _
    have hpow_exp : ((3 * (M : ℝ) * Real.log (Y : ℝ)) ^ S₁.card) ^ 2 ≤ (Y : ℝ) := by
      have hpos_base : 0 < ((3 * (M : ℝ) * Real.log (Y : ℝ)) ^ S₁.card) ^ 2 := by positivity
      have hlog_ineq :
          Real.log (((3 * (M : ℝ) * Real.log (Y : ℝ)) ^ S₁.card) ^ 2) ≤ Real.log (Y : ℝ) := by
        rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
        have hmul1 : 2 * ((S₁.card : ℝ) * Real.log (3 * (M : ℝ) * Real.log (Y : ℝ))) ≤
            2 * (Breal * (Real.log (Y : ℝ) / (4 * Breal) + 12 * (M : ℝ) * Breal)) := by
          have hlog_nn : 0 ≤ Real.log (3 * (M : ℝ) * Real.log (Y : ℝ)) :=
            Real.log_nonneg (by nlinarith)
          nlinarith
        have hmul2 : 2 * (Breal * (Real.log (Y : ℝ) / (4 * Breal) + 12 * (M : ℝ) * Breal)) =
            (1 / 2 : ℝ) * Real.log (Y : ℝ) + 24 * (M : ℝ) * Breal ^ 2 := by
          field_simp [show Breal ≠ 0 by positivity]; ring
        linarith
      calc ((3 * (M : ℝ) * Real.log (Y : ℝ)) ^ S₁.card) ^ 2
          = Real.exp (Real.log (((3 * (M : ℝ) * Real.log (Y : ℝ)) ^ S₁.card) ^ 2)) :=
            (Real.exp_log hpos_base).symm
        _ ≤ Real.exp (Real.log (Y : ℝ)) := Real.exp_le_exp.mpr hlog_ineq
        _ = (Y : ℝ) := Real.exp_log (by positivity)
    exact (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hprod_le 2).trans hpow_exp
  have hsq_all : (n.divisors.card : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 := by
    rw [hdiv_eq, mul_pow]
    calc (∏ p ∈ S₁, ((n.factorization p + 1 : ℕ) : ℝ)) ^ 2 *
          (∏ p ∈ S₂, ((n.factorization p + 1 : ℕ) : ℝ)) ^ 2
        ≤ (Y : ℝ) * (Y : ℝ) := mul_le_mul hS1_sq hS2_sq (sq_nonneg _) (Nat.cast_nonneg Y)
      _ = (Y : ℝ) ^ 2 := (sq (Y : ℝ)).symm
  by_contra hgt; push Not at hgt
  have : (Y : ℝ) ^ 2 < (n.divisors.card : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hgt (Nat.cast_nonneg Y) (by decide)
  linarith

theorem tailTotientSq_le_twelve_pow (n : ℕ) :
    tailTotientSq n ≤ (12 : ℝ) ^ n.primeFactors.card := by
  classical
  unfold tailTotientSq
  calc ∏ p ∈ tailPrimeFactors n, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
      ≤ ∏ _p ∈ tailPrimeFactors n, (12 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun p hp ↦ by
          have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast (mem_tailPrimeFactors.mp hp).2.2.2
          have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 7 / 6 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          calc ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ (7 / 6 : ℝ) ^ 2 :=
                pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 2
            _ ≤ 12 := by norm_num
    _ = (12 : ℝ) ^ (tailPrimeFactors n).card := Finset.prod_const _
    _ ≤ (12 : ℝ) ^ n.primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) (Finset.card_le_card (filter_subset _ _))

theorem tailWeightHalf3_le_twelve_pow (n : ℕ) :
    tailWeightHalf 3 n ≤ (12 : ℝ) ^ n.primeFactors.card := by
  classical
  unfold tailWeightHalf
  calc ∏ p ∈ tailPrimeFactors n, (1 + (3 : ℝ) / Real.sqrt (p : ℝ))
      ≤ ∏ _p ∈ tailPrimeFactors n, (12 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
          have hp1 : (1 : ℝ) ≤ p := by
            have := (mem_tailPrimeFactors.mp hp).2.2.2; exact_mod_cast (by omega : 1 ≤ p)
          have hs1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp1
          have : (3 : ℝ) / Real.sqrt (p : ℝ) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
          linarith
    _ = (12 : ℝ) ^ (tailPrimeFactors n).card := Finset.prod_const _
    _ ≤ (12 : ℝ) ^ n.primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) (Finset.card_le_card (filter_subset _ _))

theorem tailWeight1_11_le_twelve_pow (n : ℕ) :
    tailWeight1 11 n ≤ (12 : ℝ) ^ n.primeFactors.card := by
  classical
  unfold tailWeight1
  calc ∏ p ∈ tailPrimeFactors n, (1 + (11 : ℝ) / (p : ℝ))
      ≤ ∏ _p ∈ tailPrimeFactors n, (12 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
          have hp1 : (1 : ℝ) ≤ p := by
            have := (mem_tailPrimeFactors.mp hp).2.2.2; exact_mod_cast (by omega : 1 ≤ p)
          have : (11 : ℝ) / (p : ℝ) ≤ 11 := (div_le_iff₀ (by positivity)).mpr (by linarith)
          linarith
    _ = (12 : ℝ) ^ (tailPrimeFactors n).card := Finset.prod_const _
    _ ≤ (12 : ℝ) ^ n.primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) (Finset.card_le_card (filter_subset _ _))

theorem tailTotientSq_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    tailTotientSq m ≤ tailTotientSq n := by
  classical
  have hsub : tailPrimeFactors m ⊆ tailPrimeFactors n := fun p hp ↦ by
    rcases mem_tailPrimeFactors.mp hp with ⟨hpr, hpm, _, hp7⟩
    exact mem_tailPrimeFactors.mpr ⟨hpr, hpm.trans hdvd, hn, hp7⟩
  unfold tailTotientSq
  have hsplit : tailPrimeFactors n =
      tailPrimeFactors m ∪ (tailPrimeFactors n \ tailPrimeFactors m) := by
    ext p; simp only [mem_union, mem_sdiff]
    exact ⟨fun h ↦ if hm' : p ∈ tailPrimeFactors m then Or.inl hm' else Or.inr ⟨h, hm'⟩,
      fun h ↦ h.elim (fun hm' ↦ hsub hm') And.left⟩
  rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
  have h1 : (1 : ℝ) ≤ ∏ p ∈ tailPrimeFactors n \ tailPrimeFactors m,
      ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
    calc (1 : ℝ) = ∏ _p ∈ tailPrimeFactors n \ tailPrimeFactors m, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ tailPrimeFactors n \ tailPrimeFactors m, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun p hp ↦ by
            have hp7 : (7 : ℝ) ≤ p := by
              exact_mod_cast (mem_tailPrimeFactors.mp (mem_sdiff.mp hp).1).2.2.2
            have hge1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := (one_le_div (by linarith)).mpr (by linarith)
            nlinarith
  nlinarith [Finset.prod_nonneg (s := tailPrimeFactors m)
    (fun p _ ↦ sq_nonneg ((p : ℝ) / ((p : ℝ) - 1)))]

theorem tailTotientSq_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    tailTotientSq (a * b) ≤ tailTotientSq a * tailTotientSq b := by
  classical
  have hprod_b : (∏ p ∈ tailPrimeFactors b \ tailPrimeFactors a,
      ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) ≤ tailTotientSq b := by
    unfold tailTotientSq
    have hsplit : tailPrimeFactors b =
        (tailPrimeFactors b \ tailPrimeFactors a) ∪ (tailPrimeFactors b ∩ tailPrimeFactors a) := by
      ext p; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    conv_rhs => rw [hsplit]
    rw [Finset.prod_union (by
      rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2)]
    have h1 : (1 : ℝ) ≤ ∏ p ∈ tailPrimeFactors b ∩ tailPrimeFactors a,
        ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
      calc (1 : ℝ) = ∏ _p ∈ tailPrimeFactors b ∩ tailPrimeFactors a, (1 : ℝ) := by simp
        _ ≤ ∏ p ∈ tailPrimeFactors b ∩ tailPrimeFactors a, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun p hp ↦ by
              have hp7 : (7 : ℝ) ≤ p := by
                exact_mod_cast (mem_tailPrimeFactors.mp (mem_inter.mp hp).1).2.2.2
              have hge1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) :=
                (one_le_div (by linarith)).mpr (by linarith)
              nlinarith
    nlinarith [Finset.prod_nonneg (s := tailPrimeFactors b \ tailPrimeFactors a)
      (fun p _ ↦ sq_nonneg ((p : ℝ) / ((p : ℝ) - 1)))]
  unfold tailTotientSq
  have hmul : tailPrimeFactors (a * b) = tailPrimeFactors a ∪ tailPrimeFactors b := by
    ext p; simp only [tailPrimeFactors, mem_filter, mem_union, Nat.primeFactors_mul ha hb]; tauto
  rw [hmul]
  have hs : tailPrimeFactors a ∪ tailPrimeFactors b =
      tailPrimeFactors a ∪ (tailPrimeFactors b \ tailPrimeFactors a) := by ext p; simp
  rw [hs, Finset.prod_union disjoint_sdiff_self_right]
  exact mul_le_mul_of_nonneg_left hprod_b (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

theorem tailWeight1_le_of_dvd {c : ℝ} (hc : 0 ≤ c) {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    tailWeight1 c m ≤ tailWeight1 c n := by
  classical
  have hsub : tailPrimeFactors m ⊆ tailPrimeFactors n := fun p hp ↦ by
    rcases mem_tailPrimeFactors.mp hp with ⟨hpr, hpm, _, hp7⟩
    exact mem_tailPrimeFactors.mpr ⟨hpr, hpm.trans hdvd, hn, hp7⟩
  unfold tailWeight1
  have hsplit : tailPrimeFactors n =
      tailPrimeFactors m ∪ (tailPrimeFactors n \ tailPrimeFactors m) := by
    ext p; simp only [mem_union, mem_sdiff]
    exact ⟨fun h ↦ if hm' : p ∈ tailPrimeFactors m then Or.inl hm' else Or.inr ⟨h, hm'⟩,
      fun h ↦ h.elim (fun hm' ↦ hsub hm') And.left⟩
  rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
  have h1 : (1 : ℝ) ≤ ∏ p ∈ tailPrimeFactors n \ tailPrimeFactors m, (1 + c / (p : ℝ)) := by
    calc (1 : ℝ) = ∏ _p ∈ tailPrimeFactors n \ tailPrimeFactors m, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ tailPrimeFactors n \ tailPrimeFactors m, (1 + c / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun p _ ↦
            le_add_of_nonneg_right (div_nonneg hc (Nat.cast_nonneg p))
  nlinarith [Finset.prod_nonneg (s := tailPrimeFactors m)
    (fun p _ ↦ show 0 ≤ 1 + c / (p : ℝ) by positivity)]

/-- Exact multiplicative union-intersection identity:
$\mathcal{B}^{(7)}_{1, c}(a) \, \mathcal{B}^{(7)}_{1, c}(b) =
  \mathcal{B}^{(7)}_{1, c}(a b) \, \mathcal{B}^{(7)}_{1, c}(\gcd(a, b))$ for $a, b \ne 0$. -/
theorem tailWeight1_mul_eq_mul_gcd (c : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    tailWeight1 c a * tailWeight1 c b =
      tailWeight1 c (a * b) * tailWeight1 c (Nat.gcd a b) := by
  classical
  unfold tailWeight1
  have hu : tailPrimeFactors (a * b) = tailPrimeFactors a ∪ tailPrimeFactors b := by
    ext p; simp only [tailPrimeFactors, mem_filter, mem_union, Nat.primeFactors_mul ha hb]; tauto
  have hi : tailPrimeFactors (Nat.gcd a b) = tailPrimeFactors a ∩ tailPrimeFactors b := by
    ext p
    have hg0 : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
    simp only [mem_tailPrimeFactors, mem_inter, Nat.dvd_gcd_iff, ha, hb, hg0,
      ne_eq, not_false_eq_true]
    tauto
  rw [hu, hi, Finset.prod_union_inter]

/-! ### 4. Unified scale threshold and Case A ($c = d, r \ne s$) off-diagonal bound -/

/-- Unified scale threshold $Y_0$ above which all divisor-count, $7$-rough radical, and logarithmic
absorptions hold simultaneously. -/
@[expose] def lowerBoundThreshold : ℝ :=
  max (max ((10 ^ 20 : ℕ) : ℝ) (Real.exp 300))
    (max (tailCutoffThreshold expMR) (divisorCountThreshold expMR))

theorem tailCutoffThreshold_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    tailCutoffThreshold M₁ ≤ tailCutoffThreshold M₂ := by
  unfold tailCutoffThreshold
  have hlog12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hM : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast h
  have hexp : Real.exp (4 * (M₁ : ℝ) * Real.log 12) ≤ Real.exp (4 * (M₂ : ℝ) * Real.log 12) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem sum_candE_inv_le {Y : ℕ} (hY : 2 ≤ Y) :
    ∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ) ≤ 1 + 11 * Real.log (Y : ℝ) := by
  have hZ1 : 1 ≤ Y ^ expBE := Nat.one_le_pow _ _ (by omega)
  have hsub : candE Y ⊆ Finset.Icc 1 (Y ^ expBE) := filter_subset _ _
  calc ∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)
      ≤ ∑ e ∈ Finset.Icc 1 (Y ^ expBE), (e : ℝ)⁻¹ := by
        simp_rw [one_div]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
    _ ≤ 1 + Real.log (((Y ^ expBE : ℕ) : ℝ)) := sum_inv_le_log (Y ^ expBE) hZ1
    _ = 1 + 11 * Real.log (Y : ℝ) := by
        dsimp [expBE]; rw [Nat.cast_pow, Real.log_pow]; norm_num

/-- Off-diagonal Case A ($c = d, r \ne s$): the $1 / c^2 \le 1 / (Y^{13} c)$ decay crushes the
dyadic GCD sum over $r \ne s \in \mathcal{R}_Y$ to $\le 1$. -/
theorem sum_sameC_collision_weight_le {Y : ℕ} (hY : lowerBoundThreshold ≤ (Y : ℝ)) :
    (∑ c ∈ candC Y, ∑ r ∈ candR Y, ∑ s ∈ (candR Y).erase r,
      collisionPairWeight c r c s) ≤ 1 := by
  classical
  have hY_big : 10 ^ 20 ≤ Y := by
    have : (((10 ^ 20 : ℕ) : ℝ)) ≤ (Y : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hY
    exact_mod_cast this
  have hY_num : 50000000000 ≤ Y := (by norm_num : 50000000000 ≤ 10 ^ 20).trans hY_big
  have hY_tail : tailCutoffThreshold expMR ≤ (Y : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hY_div : divisorCountThreshold expMR ≤ (Y : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hY
  have hY2 : 2 ≤ Y := by omega
  have hY243 : 243 ≤ Y := by omega
  have hYR_pos : (0 : ℝ) < Y := by positivity
  have hlogY_sqrt : Real.log (Y : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) := by
    have hs_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYR_pos
    have hl := Real.log_le_sub_one_of_pos hs_pos
    have hsq : Real.log (Y : ℝ) = 2 * Real.log (Real.sqrt (Y : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hYR_pos.le, Real.log_pow, Nat.cast_ofNat]
    linarith
  have hY_pos : 0 < Y := by omega
  have hlogY_le_Y : 1200000000 * Real.log (Y : ℝ) ≤ (Y : ℝ) ^ 2 := by
    have hlog_self : Real.log (Y : ℝ) ≤ (Y : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hYR_pos]
    have hlog_nn : 0 ≤ Real.log (Y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
    have hYR_num : (50000000000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_num
    nlinarith
  -- Size bound `r * w_1(c) + c ≤ Y ^ expMR` for `c ∈ candC Y, r ∈ candR Y`
  have hu_le_MR : ∀ c ∈ candC Y, ∀ r ∈ candR Y,
      ((r * primePowerCofactorSum c + c : ℕ) : ℝ) ≤ (Y : ℝ) ^ expMR := by
    intro c hc r hr
    rcases candC_props hY2 hc with ⟨hc1, _, hc_le, _, _, _⟩
    rcases candR_props hr with ⟨_, _, hr_le⟩
    have hpf_c : c.primeFactors.card ≤ c := by
      have hsub : c.primeFactors ⊆ Finset.Icc 1 c := fun p hp ↦
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          Nat.le_of_dvd hc1 (Nat.dvd_of_mem_primeFactors hp)⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hwc_le : primePowerCofactorSum c ≤ c * c :=
      (primePowerCofactorSum_le_mul_card_primeFactors c).trans (Nat.mul_le_mul_left c hpf_c)
    have hnat : r * primePowerCofactorSum c + c ≤ Y ^ expMR := by
      calc r * primePowerCofactorSum c + c
          ≤ Y ^ expBR * (Y ^ (expBE + expBT) * Y ^ (expBE + expBT)) + Y ^ (expBE + expBT) :=
            Nat.add_le_add (Nat.mul_le_mul hr_le
              (hwc_le.trans (Nat.mul_le_mul hc_le hc_le))) hc_le
        _ ≤ Y ^ (expBR + 2 * (expBE + expBT)) + Y ^ (expBR + 2 * (expBE + expBT)) :=
            Nat.add_le_add
              (by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right hY_pos (by decide))
              (Nat.pow_le_pow_right hY_pos (by decide))
        _ = 2 * Y ^ (expBR + 2 * (expBE + expBT)) := (two_mul _).symm
        _ ≤ Y * Y ^ (expBR + 2 * (expBE + expBT)) := Nat.mul_le_mul_right _ hY2
        _ = Y ^ (expBR + 2 * (expBE + expBT) + 1) := by rw [pow_succ']
        _ ≤ Y ^ expMR := Nat.pow_le_pow_right hY_pos
            (by decide : expBR + 2 * (expBE + expBT) + 1 ≤ expMR)
    exact_mod_cast hnat
  -- Inner sum over `s ∈ (candR Y).filter (r < ·)` for fixed `c ∈ candC Y, r ∈ candR Y`
  have hinner_gt : ∀ c ∈ candC Y, ∀ r ∈ candR Y,
      (∑ s ∈ (candR Y).filter (r < ·),
        (Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) / (s : ℝ)) ≤
        (Y : ℝ) ^ 3 := by
    intro c hc r hr
    rcases candC_props hY2 hc with ⟨hc1, _, _, _, _, _⟩
    let u := r * primePowerCofactorSum c + c
    have hu1 : 1 ≤ u := by dsimp [u]; omega
    have hu_MR : (u : ℝ) ≤ (Y : ℝ) ^ expMR := hu_le_MR c hc r hr
    have hdu : (u.divisors.card : ℝ) ≤ (Y : ℝ) :=
      card_divisors_le_of_threshold (by decide : 1 ≤ expMR) hY_div hu1 hu_MR
    have hcop_uc : u.Coprime (primePowerCofactorSum c) := by
      have hc_cop := coprime_self_primePowerCofactorSum hc1
      have : (r * primePowerCofactorSum c + c).Coprime (primePowerCofactorSum c) := by
        simpa [Nat.Coprime, mul_comm r, Nat.gcd_mul_left_add_left] using hc_cop
      exact this
    let J : ℕ := ⌊(expBR : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ + 1
    have hY_lt_2J : Y ^ expBR < 2 ^ J := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlt_log : (expBR : ℝ) * Real.log (Y : ℝ) < (J : ℝ) * Real.log 2 := by
        rw [← div_lt_iff₀ hlog2_pos]; dsimp [J]; rw [Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hexp := Real.exp_lt_exp.mpr hlt_log
      have hL : Real.exp ((expBR : ℝ) * Real.log (Y : ℝ)) = ((Y ^ expBR : ℕ) : ℝ) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hYR_pos _), Nat.cast_pow]
      have hR : Real.exp ((J : ℝ) * Real.log 2) = ((2 ^ J : ℕ) : ℝ) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos zero_lt_two _), Nat.cast_pow, Nat.cast_ofNat]
      rw [hL, hR] at hexp; exact_mod_cast hexp
    let B : ℕ → Finset ℕ := fun j ↦
      ((candR Y).filter (r < ·)).filter (fun s ↦ 2 ^ j < s ∧ s ≤ 2 ^ (j + 1))
    have hcov : (candR Y).filter (r < ·) ⊆ (range J).biUnion B := by
      intro s hs
      rcases mem_filter.mp hs with ⟨hsR, hrs⟩
      rcases candR_props hsR with ⟨hs_pr, _, hs_le⟩
      have hs2 : 2 ≤ s := hs_pr.two_le
      let j := Nat.log 2 (s - 1)
      have h2j_le : 2 ^ j ≤ s - 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt_2jp1 : s - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two (s - 1)
      have hj_lt : j < J := by
        by_contra hge; push Not at hge
        have : 2 ^ J ≤ 2 ^ j := Nat.pow_le_pow_right zero_lt_two hge
        omega
      exact mem_biUnion.mpr ⟨j, mem_range.mpr hj_lt,
        mem_filter.mpr ⟨hs, by omega, by omega⟩⟩
    have hshell : ∀ j : ℕ,
        (∑ s ∈ B j, (Nat.gcd u (s * primePowerCofactorSum c + c) : ℝ) / (s : ℝ)) ≤
          2 * (u.divisors.card : ℝ) := fun j ↦ by
      have hpt : ∀ s ∈ B j,
          (Nat.gcd u (s * primePowerCofactorSum c + c) : ℝ) / (s : ℝ) ≤
            ∑ g ∈ u.divisors,
              if g ∣ s - r then (g : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0 := by
        intro s hs
        rcases mem_filter.mp hs with ⟨hs_gt, hs_2j, _⟩
        have hrs : r < s := (mem_filter.mp hs_gt).2
        let g := Nat.gcd u (s * primePowerCofactorSum c + c)
        have hg_mem : g ∈ u.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩
        have hg_cop : g.Coprime (primePowerCofactorSum c) :=
          hcop_uc.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        have hg_sr : g ∣ s - r := by
          have h1 : g ∣ u := Nat.gcd_dvd_left _ _
          have h2 : g ∣ s * primePowerCofactorSum c + c := Nat.gcd_dvd_right _ _
          have hsub : (s * primePowerCofactorSum c + c) - u =
              primePowerCofactorSum c * (s - r) := by
            dsimp [u]; rw [Nat.mul_sub_left_distrib]; ring_nf; omega
          have hd : g ∣ primePowerCofactorSum c * (s - r) := by
            rw [← hsub]; exact Nat.dvd_sub h2 h1
          exact hg_cop.dvd_of_dvd_mul_left hd
        calc (g : ℝ) / (s : ℝ)
            ≤ (g : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg g) (by positivity)
                (by exact_mod_cast hs_2j.le)
          _ = if g ∣ s - r then (g : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0 := by simp [hg_sr]
          _ ≤ ∑ h ∈ u.divisors, if h ∣ s - r then (h : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun h : ℕ ↦ if h ∣ s - r then (h : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) hg_mem
      calc ∑ s ∈ B j, (Nat.gcd u (s * primePowerCofactorSum c + c) : ℝ) / (s : ℝ)
          ≤ ∑ s ∈ B j, ∑ g ∈ u.divisors,
              if g ∣ s - r then (g : ℝ) / ((2 ^ j : ℕ) : ℝ) else 0 :=
            Finset.sum_le_sum hpt
        _ = ∑ g ∈ u.divisors, ((g : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              (((B j).filter (fun s ↦ g ∣ s - r)).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ _g ∈ u.divisors, (2 : ℝ) := Finset.sum_le_sum fun g hg ↦ by
            have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
            have hcard_g : ((B j).filter (fun s ↦ g ∣ s - r)).card ≤ 2 ^ (j + 1) / g := by
              have hinj_k : Set.InjOn (fun s ↦ (s - r) / g)
                  ↑((B j).filter (fun s ↦ g ∣ s - r)) := by
                intro s₁ hs₁ s₂ hs₂ heq
                dsimp at heq
                have hr1 : r < s₁ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hs₁).1).1).2
                have hr2 : r < s₂ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hs₂).1).1).2
                have hd1 : ((s₁ - r) / g) * g = s₁ - r :=
                  Nat.div_mul_cancel (mem_filter.mp hs₁).2
                have hd2 : ((s₂ - r) / g) * g = s₂ - r :=
                  Nat.div_mul_cancel (mem_filter.mp hs₂).2
                have hsub_eq : s₁ - r = s₂ - r := by rw [← hd1, ← hd2, heq]
                omega
              have hmaps : ((B j).filter (fun s ↦ g ∣ s - r)).image (fun s ↦ (s - r) / g) ⊆
                  Finset.Icc 1 (2 ^ (j + 1) / g) := by
                intro k hk
                rcases mem_image.mp hk with ⟨s, hs, rfl⟩
                rcases mem_filter.mp hs with ⟨hsB, hgsr⟩
                rcases mem_filter.mp hsB with ⟨hs_gt, _, hs_le2⟩
                have hrs : r < s := (mem_filter.mp hs_gt).2
                have h1 : 1 ≤ (s - r) / g :=
                  (Nat.le_div_iff_mul_le hg1).mpr (by simpa using Nat.le_of_dvd (by omega) hgsr)
                have h2 : (s - r) / g ≤ 2 ^ (j + 1) / g :=
                  Nat.div_le_div_right (by omega)
                exact mem_Icc.mpr ⟨h1, h2⟩
              rw [← Finset.card_image_of_injOn hinj_k]
              exact (Finset.card_le_card hmaps).trans (by simp)
            have hprod : ((g : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (((2 ^ (j + 1) / g : ℕ) : ℝ)) ≤ 2 := by
              have hmul : g * (2 ^ (j + 1) / g) ≤ 2 ^ (j + 1) := Nat.mul_div_le _ _
              have hmulR : (g : ℝ) * (((2 ^ (j + 1) / g : ℕ) : ℝ)) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
                exact_mod_cast hmul
              rw [show ((g : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (((2 ^ (j + 1) / g : ℕ) : ℝ)) =
                  ((g : ℝ) * (((2 ^ (j + 1) / g : ℕ) : ℝ))) / ((2 ^ j : ℕ) : ℝ) by ring,
                div_le_iff₀ (by positivity)]
              have h2jp1 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
                rw [pow_succ]; push_cast; ring
              linarith
            exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_g) (by positivity)).trans hprod
        _ = 2 * (u.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2J_le : 2 * (J : ℝ) ≤ (Y : ℝ) ^ 2 := by
      have hlog2 := log_two_ge_half
      have hfl : (J : ℝ) ≤ 2 * (expBR : ℝ) * Real.log (Y : ℝ) + 1 := by
        dsimp [J]; push_cast
        have h1 : (expBR : ℝ) * Real.log (Y : ℝ) / Real.log 2 ≤
            2 * ((expBR : ℝ) * Real.log (Y : ℝ)) := by
          rw [div_le_iff₀ (Real.log_pos one_lt_two)]
          have : 0 ≤ (expBR : ℝ) * Real.log (Y : ℝ) := by
            have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y) : (1 : ℝ) ≤ Y)
            positivity
          nlinarith
        linarith [Nat.floor_le (by
          have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y) : (1 : ℝ) ≤ Y)
          have := Real.log_pos one_lt_two
          positivity : 0 ≤ (expBR : ℝ) * Real.log (Y : ℝ) / Real.log 2)]
      have hexpBR_val : (expBR : ℝ) = 260253000 := by norm_num [expBR]
      rw [hexpBR_val] at hfl
      have hY_exp300 : Real.exp 300 ≤ (Y : ℝ) :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hY
      have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
        have h300 : (300 : ℝ) ≤ Real.log (Y : ℝ) := by
          calc (300 : ℝ) = Real.log (Real.exp 300) := (Real.log_exp 300).symm
            _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos 300) hY_exp300
        linarith
      linarith
    calc ∑ s ∈ (candR Y).filter (r < ·), (Nat.gcd u (s * primePowerCofactorSum c + c) : ℝ) / (s : ℝ)
        ≤ ∑ s ∈ (range J).biUnion B, (Nat.gcd u (s * primePowerCofactorSum c + c) : ℝ) / (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ j ∈ range J, ∑ s ∈ B j, (Nat.gcd u (s * primePowerCofactorSum c + c) : ℝ) / (s : ℝ) :=
          sum_biUnion_le_nonneg _ _ _ fun _ ↦ by positivity
      _ ≤ ∑ _j ∈ range J, (2 * (u.divisors.card : ℝ)) := Finset.sum_le_sum fun j _ ↦ hshell j
      _ = (2 * (J : ℝ)) * (u.divisors.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (Y : ℝ) ^ 2 * (Y : ℝ) := mul_le_mul h2J_le hdu (Nat.cast_nonneg _) (by positivity)
      _ = (Y : ℝ) ^ 3 := by ring
  -- Pointwise bound on `collisionPairWeight c r c s` using `tailTotientSq ≤ Y`
  have hcw_le : ∀ c ∈ candC Y, ∀ r ∈ candR Y, ∀ s ∈ (candR Y).erase r,
      collisionPairWeight c r c s ≤
        ((Y : ℝ) ^ 3 / (c : ℝ) ^ 2) *
          ((Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
            ((r : ℝ) * (s : ℝ))) := by
    intro c hc r hr s hs
    rcases mem_erase.mp hs with ⟨hsr, hsR⟩
    rcases candC_props hY2 hc with ⟨hc1, _, hc_le, _, _, _⟩
    rcases candR_props hr with ⟨hr_pr, _, hr_le⟩
    rcases candR_props hsR with ⟨hs_pr, _, hs_le⟩
    let u := r * primePowerCofactorSum c + c
    let v := s * primePowerCofactorSum c + c
    let diff := ((c : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs
    have hu_Y : tailTotientSq u ≤ (Y : ℝ) :=
      (tailTotientSq_le_twelve_pow u).trans
        (twelve_pow_card_primeFactors_le_of_threshold (by decide) hY_tail (by dsimp [u]; omega)
          (hu_le_MR c hc r hr))
    have hv_Y : tailTotientSq v ≤ (Y : ℝ) :=
      (tailTotientSq_le_twelve_pow v).trans
        (twelve_pow_card_primeFactors_le_of_threshold (by decide) hY_tail (by dsimp [v]; omega)
          (hu_le_MR c hc s hsR))
    have hdiff1 : 1 ≤ diff := by
      dsimp [diff]
      refine Int.natAbs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hsr ?_)
      have hnat : c * s = c * r := by exact_mod_cast heq
      exact Nat.eq_of_mul_eq_mul_left hc1 hnat
    have hdiff_le : (diff : ℝ) ≤ (Y : ℝ) ^ expMR := by
      have h1 : diff ≤ c * (r + s) := by
        dsimp [diff]
        have : ((c : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs ≤
            ((c : ℤ) * (s : ℤ)).natAbs + ((c : ℤ) * (r : ℤ)).natAbs := Int.natAbs_sub_le _ _
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
        linarith
      have h2 : c * (r + s) ≤ Y ^ expMR := by
        calc c * (r + s) ≤ Y ^ (expBE + expBT) * (Y ^ expBR + Y ^ expBR) :=
              Nat.mul_le_mul hc_le (Nat.add_le_add hr_le hs_le)
          _ = 2 * (Y ^ (expBE + expBT) * Y ^ expBR) := by ring
          _ ≤ Y * Y ^ (expBE + expBT + expBR) := by
              rw [← pow_add]; exact Nat.mul_le_mul_right _ hY2
          _ = Y ^ (expBE + expBT + expBR + 1) := by rw [pow_succ']
          _ ≤ Y ^ expMR := Nat.pow_le_pow_right hY_pos
              (by decide : expBE + expBT + expBR + 1 ≤ expMR)
      exact_mod_cast h1.trans h2
    have hd_Y : tailTotientSq diff ≤ (Y : ℝ) :=
      (tailTotientSq_le_twelve_pow diff).trans
        (twelve_pow_card_primeFactors_le_of_threshold (by decide) hY_tail hdiff1 hdiff_le)
    dsimp [collisionPairWeight]
    split_ifs with hcond
    · have hprod3 : tailTotientSq u * tailTotientSq v * tailTotientSq diff ≤ (Y : ℝ) ^ 3 := by
        have hnn_u : 0 ≤ tailTotientSq u := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
        have hnn_v : 0 ≤ tailTotientSq v := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
        calc tailTotientSq u * tailTotientSq v * tailTotientSq diff
            ≤ ((Y : ℝ) * (Y : ℝ)) * (Y : ℝ) :=
              mul_le_mul (mul_le_mul hu_Y hv_Y hnn_v hYR_pos.le) hd_Y
                (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = (Y : ℝ) ^ 3 := by ring
      calc ((Nat.gcd u v : ℝ) * tailTotientSq u * tailTotientSq v * tailTotientSq diff) /
            (((c : ℝ) * (r : ℝ)) * ((c : ℝ) * (s : ℝ)))
          = ((tailTotientSq u * tailTotientSq v * tailTotientSq diff) / (c : ℝ) ^ 2) *
              ((Nat.gcd u v : ℝ) / ((r : ℝ) * (s : ℝ))) := by ring
        _ ≤ ((Y : ℝ) ^ 3 / (c : ℝ) ^ 2) * ((Nat.gcd u v : ℝ) / ((r : ℝ) * (s : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hprod3 (sq_nonneg _)) (by positivity)
    · positivity
  -- Split `s ∈ (candR Y).erase r` into `r < s` and `s < r`, sum over `r` (`≤ 19`), then over `c`
  have hdouble_R : ∀ c ∈ candC Y,
      (∑ r ∈ candR Y, ∑ s ∈ (candR Y).erase r,
        (Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
          ((r : ℝ) * (s : ℝ))) ≤ 38 * (Y : ℝ) ^ 3 := by
    intro c hc
    have hsplit_pair : (∑ r ∈ candR Y, ∑ s ∈ (candR Y).erase r,
        (Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
          ((r : ℝ) * (s : ℝ))) =
        2 * ∑ r ∈ candR Y, ((1 : ℝ) / (r : ℝ)) *
          ∑ s ∈ (candR Y).filter (r < ·),
            (Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
              (s : ℝ) := by
      have herase_eq : ∀ r ∈ candR Y, (candR Y).erase r =
          (candR Y).filter (r < ·) ∪ (candR Y).filter (· < r) := fun r _ ↦ by
        ext s; simp only [mem_erase, mem_union, mem_filter]
        exact ⟨fun ⟨hne, hs⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inr ⟨hs, h⟩) (fun h ↦ Or.inl ⟨hs, h⟩),
          fun h ↦ h.elim (fun ⟨hs, hlt⟩ ↦ ⟨hlt.ne', hs⟩) (fun ⟨hs, hlt⟩ ↦ ⟨hlt.ne, hs⟩)⟩
      have hdisj_r : ∀ r : ℕ, Disjoint ((candR Y).filter (r < ·)) ((candR Y).filter (· < r)) :=
        fun r ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
      calc (∑ r ∈ candR Y, ∑ s ∈ (candR Y).erase r, _)
          = (∑ r ∈ candR Y, ∑ s ∈ (candR Y).filter (r < ·),
              (Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
                ((r : ℝ) * (s : ℝ))) +
            (∑ r ∈ candR Y, ∑ s ∈ (candR Y).filter (· < r),
              (Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
                ((r : ℝ) * (s : ℝ))) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r hr ↦ by
              rw [herase_eq r hr, Finset.sum_union (hdisj_r r)]
        _ = 2 * ∑ r ∈ candR Y, ∑ s ∈ (candR Y).filter (r < ·),
              (Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
                ((r : ℝ) * (s : ℝ)) := by
            suffices hswap : (∑ r ∈ candR Y, ∑ s ∈ (candR Y).filter (· < r),
                (Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
                  ((r : ℝ) * (s : ℝ))) =
                ∑ s ∈ candR Y, ∑ r ∈ (candR Y).filter (s < ·),
                  (Nat.gcd (s * primePowerCofactorSum c + c) (r * primePowerCofactorSum c + c) : ℝ) /
                    ((s : ℝ) * (r : ℝ)) by
              rw [hswap, two_mul]
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by
              rw [Nat.gcd_comm, mul_comm (r : ℝ) (s : ℝ)]
        _ = _ := by
            congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsplit_pair]
    have h19 : ∑ r ∈ candR Y, (1 : ℝ) / (r : ℝ) ≤ 19 :=
      sum_primes_inv_Ioc_le hY243 (by decide : 12 ≤ expAR)
    calc 2 * ∑ r ∈ candR Y, ((1 : ℝ) / (r : ℝ)) *
          ∑ s ∈ (candR Y).filter (r < ·), _
        ≤ 2 * ∑ r ∈ candR Y, ((1 : ℝ) / (r : ℝ)) * ((Y : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r hr ↦
              mul_le_mul_of_nonneg_left (hinner_gt c hc r hr) (by positivity))
            zero_le_two
      _ = 2 * (∑ r ∈ candR Y, (1 : ℝ) / (r : ℝ)) * (Y : ℝ) ^ 3 := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 2 * 19 * (Y : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h19 zero_le_two) (by positivity)
      _ = 38 * (Y : ℝ) ^ 3 := by ring
  have hsum_c2 : ∑ c ∈ candC Y, (1 : ℝ) / (c : ℝ) ^ 2 ≤ 1 / (Y : ℝ) ^ 10 := by
    have hsub13 : ∀ c ∈ candC Y, (1 : ℝ) / (c : ℝ) ^ 2 ≤
        (1 / (Y : ℝ) ^ 13) * ((1 : ℝ) / (c : ℝ)) := fun c hc ↦ by
      rcases candC_props hY2 hc with ⟨hc1, hc_gt, _, _, _, _⟩
      have hcR_gt : (Y : ℝ) ^ 13 ≤ (c : ℝ) := by
        dsimp [expAT] at hc_gt; exact_mod_cast hc_gt.le
      rw [show (1 / (Y : ℝ) ^ 13) * ((1 : ℝ) / (c : ℝ)) = 1 / ((Y : ℝ) ^ 13 * (c : ℝ)) by ring,
        sq]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right hcR_gt (Nat.cast_nonneg c))
    have hsum_c1 : ∑ c ∈ candC Y, (1 : ℝ) / (c : ℝ) ≤ (Y : ℝ) ^ 3 := by
      have hmul_div : ∀ u v : ℝ, (1 : ℝ) / (u * v) = ((1 : ℝ) / u) * ((1 : ℝ) / v) :=
        fun _ _ ↦ by ring
      have heq_c : ∑ c ∈ candC Y, (1 : ℝ) / (c : ℝ) =
          (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) * (∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ)) := by
        dsimp [candC]
        rw [Finset.sum_image (injOn_candC Y hY2), Finset.sum_product]
        simp_rw [Nat.cast_mul, hmul_div, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [heq_c]
      have hE := sum_candE_inv_le hY2
      have hT : ∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ≤ 19 :=
        sum_primes_inv_Ioc_le hY243 (by decide : 12 ≤ expAT)
      have h1 : (1 + 11 * Real.log (Y : ℝ)) * 19 ≤ (Y : ℝ) ^ 3 := by
        have hYR_ge : (50000000000 : ℝ) ≤ Y := by exact_mod_cast hY_num
        nlinarith
      exact (mul_le_mul hE hT (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y) : (1 : ℝ) ≤ Y)])).trans h1
    calc ∑ c ∈ candC Y, (1 : ℝ) / (c : ℝ) ^ 2
        ≤ ∑ c ∈ candC Y, (1 / (Y : ℝ) ^ 13) * ((1 : ℝ) / (c : ℝ)) :=
          Finset.sum_le_sum hsub13
      _ = (1 / (Y : ℝ) ^ 13) * ∑ c ∈ candC Y, (1 : ℝ) / (c : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (Y : ℝ) ^ 13) * (Y : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hsum_c1 (by positivity)
      _ = 1 / (Y : ℝ) ^ 10 := by field_simp [hYR_pos.ne']
  calc ∑ c ∈ candC Y, ∑ r ∈ candR Y, ∑ s ∈ (candR Y).erase r, collisionPairWeight c r c s
      ≤ ∑ c ∈ candC Y, ∑ r ∈ candR Y, ∑ s ∈ (candR Y).erase r,
          ((Y : ℝ) ^ 3 / (c : ℝ) ^ 2) *
            ((Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum c + c) : ℝ) /
              ((r : ℝ) * (s : ℝ))) :=
        Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun r hr ↦
          Finset.sum_le_sum fun s hs ↦ hcw_le c hc r hr s hs
    _ ≤ ∑ c ∈ candC Y, ((Y : ℝ) ^ 3 / (c : ℝ) ^ 2) * (38 * (Y : ℝ) ^ 3) := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        simp_rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hdouble_R c hc) (by positivity)
    _ = (38 * (Y : ℝ) ^ 6) * ∑ c ∈ candC Y, (1 : ℝ) / (c : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (38 * (Y : ℝ) ^ 6) * (1 / (Y : ℝ) ^ 10) :=
        mul_le_mul_of_nonneg_left hsum_c2 (by positivity)
    _ = 38 / (Y : ℝ) ^ 4 := by field_simp [hYR_pos.ne']
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hpow4 : (50000000000 : ℝ) ^ 4 ≤ (Y : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hY_num) 4
        linarith [show (38 : ℝ) ≤ (50000000000 : ℝ) ^ 4 by norm_num]

/-! ### 5. Off-diagonal Case B ($c \ne d$): shared $\mathcal{T}$-quadratic primitivity and global $(3/2, 3)$ Hölder -/

private lemma quadT_factor_and_prim {Y e f t' : ℕ} (hY : 50000000000 ≤ Y)
    (he : e ∈ candE Y) (hf : f ∈ candE Y) (ht' : t' ∈ candT Y) :
    let g_ef := Nat.gcd e f
    let e₀ := e / g_ef
    let f₀ := f / g_ef
    let A_q : ℤ := (e₀ : ℤ) ^ 2 * ((t' * primePowerCofactorSum f + f : ℕ) : ℤ)
    let B_q : ℤ := -((f₀ : ℤ) ^ 2 * (t' : ℤ) ^ 2 * (primePowerCofactorSum e : ℤ))
    let C_q : ℤ := -((e : ℤ) * (f₀ : ℤ) ^ 2 * (t' : ℤ) ^ 2)
    (∀ l : ℕ, l.Prime → 7 ≤ l → ¬ ((l : ℤ) ∣ A_q ∧ (l : ℤ) ∣ B_q ∧ (l : ℤ) ∣ C_q)) ∧
    (∀ t ∈ candT Y, t ≠ t' →
      resultantH (e * t) (f * t') =
        ((g_ef ^ 2 : ℕ) : ℤ) * (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q) ∧
      Nat.gcd (e * t) (f * t') = g_ef ∧
      (((e * t) / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
          (primePowerCofactorSum (f * t') : ℤ) -
        (((f * t') / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
          (primePowerCofactorSum (e * t) : ℤ) =
        A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q ∧
      A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q ≠ 0 ∧
      ((A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs : ℝ) ≤ (Y : ℝ) ^ expMH) := by
  have hY2 : 2 ≤ Y := by omega
  rcases candE_props he with ⟨he1, _, he_le, _, _⟩
  rcases candE_props hf with ⟨hf1, _, hf_le, _, _⟩
  rcases candT_props ht' with ⟨ht'_pr, ht'_gt, _⟩
  let g_ef := Nat.gcd e f
  have hg_pos : 0 < g_ef := Nat.gcd_pos_of_pos_left f he1
  let e₀ := e / g_ef
  let f₀ := f / g_ef
  have he_eq : g_ef * e₀ = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e f)
  have hf_eq : g_ef * f₀ = f := Nat.mul_div_cancel' (Nat.gcd_dvd_right e f)
  have he₀_pos : 1 ≤ e₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at he_eq; omega
  have hf₀_pos : 1 ≤ f₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hf_eq; omega
  have hcop_ef₀ : e₀.Coprime f₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have he_lt_t' : e < t' :=
    lt_of_le_of_lt he_le (lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by omega) (by decide : expBE < expAT)) ht'_gt.le)
  have hf_lt_t' : f < t' :=
    lt_of_le_of_lt hf_le (lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by omega) (by decide : expBE < expAT)) ht'_gt.le)
  let A_q : ℤ := (e₀ : ℤ) ^ 2 * ((t' * primePowerCofactorSum f + f : ℕ) : ℤ)
  let B_q : ℤ := -((f₀ : ℤ) ^ 2 * (t' : ℤ) ^ 2 * (primePowerCofactorSum e : ℤ))
  let C_q : ℤ := -((e : ℤ) * (f₀ : ℤ) ^ 2 * (t' : ℤ) ^ 2)
  refine ⟨?_, ?_⟩
  · intro l hl _ ⟨hdA, hdB, hdC⟩
    have hA_nat : l ∣ e₀ ^ 2 * (t' * primePowerCofactorSum f + f) := by
      have h1 : l ∣ A_q.natAbs := Int.natCast_dvd.mp hdA
      have h2 : A_q.natAbs = e₀ ^ 2 * (t' * primePowerCofactorSum f + f) := by
        have hE : A_q = ((e₀ ^ 2 * (t' * primePowerCofactorSum f + f) : ℕ) : ℤ) := by
          simp [A_q]
        simp only [hE, Int.natAbs_natCast]
      rwa [h2] at h1
    have hB_nat : l ∣ f₀ ^ 2 * t' ^ 2 * primePowerCofactorSum e := by
      have h1 : l ∣ B_q.natAbs := Int.natCast_dvd.mp hdB
      have h2 : B_q.natAbs = f₀ ^ 2 * t' ^ 2 * primePowerCofactorSum e := by
        have hE : B_q = -(((f₀ ^ 2 * t' ^ 2 * primePowerCofactorSum e : ℕ) : ℤ)) := by
          simp [B_q]
        simp only [hE, Int.natAbs_neg, Int.natAbs_natCast]
      rwa [h2] at h1
    have hC_nat : l ∣ e * (f₀ ^ 2 * t' ^ 2) := by
      have h1 : l ∣ C_q.natAbs := Int.natCast_dvd.mp hdC
      have h2 : C_q.natAbs = e * (f₀ ^ 2 * t' ^ 2) := by
        have hE : C_q = -(((e * (f₀ ^ 2 * t' ^ 2) : ℕ) : ℤ)) := by
          simp [C_q, mul_assoc]
        simp only [hE, Int.natAbs_neg, Int.natAbs_natCast]
      rwa [h2] at h1
    have hft_dvd : l ∣ f₀ ^ 2 * t' ^ 2 := by
      by_contra hnot
      have hlw : l ∣ primePowerCofactorSum e := (hl.dvd_mul.mp hB_nat).resolve_left hnot
      have hle : l ∣ e := (hl.dvd_mul.mp hC_nat).resolve_right hnot
      exact hl.not_dvd_one ((coprime_self_primePowerCofactorSum he1).gcd_eq_one ▸
        Nat.dvd_gcd hle hlw)
    have hlt'_false : ¬ l ∣ t' := by
      intro hlt'
      have hlt_eq : l = t' := ((ht'_pr.dvd_iff_eq hl.ne_one).mp hlt').symm
      subst hlt_eq
      have he₀_le_e : e₀ ≤ e := Nat.div_le_self e g_ef
      have hnot_e₀ : ¬ l ∣ e₀ := fun hd ↦ by have := Nat.le_of_dvd he₀_pos hd; omega
      have hnot_e₀2 : ¬ l ∣ e₀ ^ 2 := fun hd ↦ hnot_e₀ (hl.dvd_of_dvd_pow hd)
      have hd_tf : l ∣ l * primePowerCofactorSum f + f :=
        (hl.dvd_mul.mp hA_nat).resolve_left hnot_e₀2
      have hdf : l ∣ f := (Nat.dvd_add_iff_right (dvd_mul_right l _)).mpr hd_tf
      have := Nat.le_of_dvd hf1 hdf; omega
    have hlf₀ : l ∣ f₀ :=
      hl.dvd_of_dvd_pow ((hl.dvd_mul.mp hft_dvd).resolve_right
        fun h2 ↦ hlt'_false (hl.dvd_of_dvd_pow h2))
    have hnot_e₀ : ¬ l ∣ e₀ := fun hle₀ ↦
      hl.not_dvd_one (hcop_ef₀.gcd_eq_one ▸ Nat.dvd_gcd hle₀ hlf₀)
    have hnot_e₀2 : ¬ l ∣ e₀ ^ 2 := fun hd ↦ hnot_e₀ (hl.dvd_of_dvd_pow hd)
    have hd_tf : l ∣ t' * primePowerCofactorSum f + f :=
      (hl.dvd_mul.mp hA_nat).resolve_left hnot_e₀2
    have hlf : l ∣ f := hlf₀.trans ⟨g_ef, by linarith⟩
    have hd_twf : l ∣ t' * primePowerCofactorSum f :=
      (Nat.dvd_add_iff_left hlf).mpr hd_tf
    have hnot_wf : ¬ l ∣ primePowerCofactorSum f := fun hlwf ↦
      hl.not_dvd_one ((coprime_self_primePowerCofactorSum hf1).gcd_eq_one ▸
        Nat.dvd_gcd hlf hlwf)
    exact hlt'_false ((hl.dvd_mul.mp hd_twf).resolve_right hnot_wf)
  · intro t ht hne_t
    rcases candT_props ht with ⟨ht_pr, ht_gt, _⟩
    have he_lt_t : e < t :=
      lt_of_le_of_lt he_le (lt_of_lt_of_le
        (Nat.pow_lt_pow_right (by omega) (by decide : expBE < expAT)) ht_gt.le)
    have hf_lt_t : f < t :=
      lt_of_le_of_lt hf_le (lt_of_lt_of_le
        (Nat.pow_lt_pow_right (by omega) (by decide : expBE < expAT)) ht_gt.le)
    have ht_not_e : ¬ t ∣ e := fun hd ↦ by have := Nat.le_of_dvd he1 hd; omega
    have ht_not_f : ¬ t ∣ f := fun hd ↦ by have := Nat.le_of_dvd hf1 hd; omega
    have ht'_not_e : ¬ t' ∣ e := fun hd ↦ by have := Nat.le_of_dvd he1 hd; omega
    have ht'_not_f : ¬ t' ∣ f := fun hd ↦ by have := Nat.le_of_dvd hf1 hd; omega
    have hwet : primePowerCofactorSum (e * t) = t * primePowerCofactorSum e + e :=
      primePowerCofactorSum_mul_prime he1 ht_pr ht_not_e
    have hwft' : primePowerCofactorSum (f * t') = t' * primePowerCofactorSum f + f :=
      primePowerCofactorSum_mul_prime hf1 ht'_pr ht'_not_f
    have hH_fac : resultantH (e * t) (f * t') =
        ((g_ef ^ 2 : ℕ) : ℤ) * (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q) := by
      dsimp [resultantH, A_q, B_q, C_q]
      rw [hwet, hwft']
      have heZ : (e : ℤ) = (g_ef : ℤ) * (e₀ : ℤ) := by exact_mod_cast he_eq.symm
      have hfZ : (f : ℤ) = (g_ef : ℤ) * (f₀ : ℤ) := by exact_mod_cast hf_eq.symm
      push_cast; rw [heZ, hfZ]; ring
    have hgcd_eq : Nat.gcd (e * t) (f * t') = g_ef := by
      have hcop_t_ft' : t.Coprime (f * t') :=
        (ht_pr.coprime_iff_not_dvd.mpr ht_not_f).mul_right
          ((Nat.coprime_primes ht_pr ht'_pr).mpr hne_t)
      have hcop_t'_e : t'.Coprime e := ht'_pr.coprime_iff_not_dvd.mpr ht'_not_e
      calc Nat.gcd (e * t) (f * t')
          = Nat.gcd e (f * t') := by
            rw [mul_comm e t]; exact hcop_t_ft'.gcd_mul_left_cancel e
        _ = Nat.gcd e f := by
            rw [Nat.gcd_comm, mul_comm f t', hcop_t'_e.gcd_mul_left_cancel f, Nat.gcd_comm]
    have hdiv_e : (e * t) / g_ef = e₀ * t := by
      rw [← he_eq, mul_assoc]; exact Nat.mul_div_right (e₀ * t) hg_pos
    have hdiv_f : (f * t') / g_ef = f₀ * t' := by
      rw [← hf_eq, mul_assoc]; exact Nat.mul_div_right (f₀ * t') hg_pos
    have hred_eq : (((e * t) / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
          (primePowerCofactorSum (f * t') : ℤ) -
        (((f * t') / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
          (primePowerCofactorSum (e * t) : ℤ) =
        A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q := by
      rw [hgcd_eq, hdiv_e, hdiv_f, hwet, hwft']
      dsimp [A_q, B_q, C_q]; ring
    have hc_mem : e * t ∈ candC Y := mem_image.mpr ⟨(e, t), mem_product.mpr ⟨he, ht⟩, rfl⟩
    have hd_mem : f * t' ∈ candC Y := mem_image.mpr ⟨(f, t'), mem_product.mpr ⟨hf, ht'⟩, rfl⟩
    have hc_ne_d : e * t ≠ f * t' := fun heq ↦ by
      have hp_eq : (e, t) = (f, t') :=
        injOn_candC Y hY2 (mem_product.mpr ⟨he, ht⟩) (mem_product.mpr ⟨hf, ht'⟩) heq
      exact hne_t (Prod.mk.inj hp_eq).2
    have hH_ne0 : resultantH (e * t) (f * t') ≠ 0 :=
      resultantH_ne_zero_of_ne (candC_props hY2 hc_mem).1 (candC_props hY2 hd_mem).1
        (candC_props hY2 hc_mem).2.2.2.2.2 (candC_props hY2 hd_mem).2.2.2.2.2 hc_ne_d
    have hQ_ne0 : A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q ≠ 0 := fun h0 ↦ by
      rw [hH_fac, h0, mul_zero] at hH_ne0; exact hH_ne0 rfl
    have hQ_size : ((A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs : ℝ) ≤ (Y : ℝ) ^ expMH := by
      have h1 : (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs ≤
          (resultantH (e * t) (f * t')).natAbs := by
        rw [hH_fac, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ (pow_pos hg_pos 2)
      exact (by exact_mod_cast h1 : ((A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs : ℝ) ≤
        (resultantH (e * t) (f * t')).natAbs).trans (resultantH_size_le hY hc_mem hd_mem)
    exact ⟨hH_fac, hgcd_eq, hred_eq, hQ_ne0, hQ_size⟩

set_option maxHeartbeats 1600000 in
/-- Off-diagonal Case B ($c \ne d$): Global $(3/2, 3)$ Hölder bound across
$((c, d), (r, s)) \in (\mathcal{C}_Y^2 \setminus \Delta) \times \mathcal{R}_Y^2$. -/
theorem sum_diffC_collision_weight_le {Y : ℕ} (hY : lowerBoundThreshold ≤ (Y : ℝ)) :
    (∑ c ∈ candC Y, ∑ d ∈ (candC Y).erase c, ∑ r ∈ candR Y, ∑ s ∈ candR Y,
      collisionPairWeight c r d s) ≤
      324000000000 * (Real.log (Y : ℝ)) ^ 2 := by
  classical
  have hY_big : 10 ^ 20 ≤ Y := by
    have : (((10 ^ 20 : ℕ) : ℝ)) ≤ (Y : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hY
    exact_mod_cast this
  have hY_num : 50000000000 ≤ Y := (by norm_num : 50000000000 ≤ 10 ^ 20).trans hY_big
  have hY_exp300 : Real.exp 300 ≤ (Y : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hY_tailMR : tailCutoffThreshold expMR ≤ (Y : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hY_tailMH : tailCutoffThreshold expMH ≤ (Y : ℝ) :=
    (tailCutoffThreshold_mono (by decide : expMH ≤ expMR)).trans hY_tailMR
  have hY2 : 2 ≤ Y := by omega
  have hY243 : 243 ≤ Y := by omega
  have hY_pos : 0 < Y := by omega
  have hYR_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  have hYbT : (12 * (2187 * expAT)) ^ 2 ≤ Y :=
    (by norm_num [expAT] : (12 * (2187 * expAT)) ^ 2 ≤ 10 ^ 20).trans hY_big
  have hYbR : (12 * (2187 * expAR)) ^ 2 ≤ Y :=
    (by norm_num [expAR] : (12 * (2187 * expAR)) ^ 2 ≤ 10 ^ 20).trans hY_big
  have hlogY_ge300 : (300 : ℝ) ≤ Real.log (Y : ℝ) := by
    calc (300 : ℝ) = Real.log (Real.exp 300) := (Real.log_exp 300).symm
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos 300) hY_exp300
  have h3_add_11 : (3 + Real.log (((Y ^ expBE : ℕ) : ℝ))) ^ 2 ≤
      ((1101 / 100 : ℝ) * Real.log (Y : ℝ)) ^ 2 := by
    have hl11 : Real.log (((Y ^ expBE : ℕ) : ℝ)) = 11 * Real.log (Y : ℝ) := by
      dsimp [expBE]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hl11]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- Index set `idxB = ((candC Y ×ˢ candC Y).filter (c ≠ d)) ×ˢ (candR Y ×ˢ candR Y)`
  let pairsCD := ((candC Y) ×ˢ (candC Y)).filter (fun cd : ℕ × ℕ ↦ cd.1 ≠ cd.2)
  let idxB := pairsCD ×ˢ ((candR Y) ×ˢ (candR Y))
  let w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun x ↦
    1 / (((x.1.1 : ℝ) * (x.2.1 : ℝ)) * ((x.1.2 : ℝ) * (x.2.2 : ℝ)))
  let u_val : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun x ↦
    let u := x.2.1 * primePowerCofactorSum x.1.1 + x.1.1
    let v := x.2.2 * primePowerCofactorSum x.1.2 + x.1.2
    if Nat.gcd u v ∣ (resultantH x.1.1 x.1.2).natAbs then (Nat.gcd u v : ℝ) else 0
  let v_val : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun x ↦
    let u := x.2.1 * primePowerCofactorSum x.1.1 + x.1.1
    let v := x.2.2 * primePowerCofactorSum x.1.2 + x.1.2
    let diff := ((x.1.2 : ℤ) * (x.2.2 : ℤ) - (x.1.1 : ℤ) * (x.2.1 : ℤ)).natAbs
    tailTotientSq u * tailTotientSq v * tailTotientSq diff
  have hsum_le_idx :
      (∑ c ∈ candC Y, ∑ d ∈ (candC Y).erase c, ∑ r ∈ candR Y, ∑ s ∈ candR Y,
        collisionPairWeight c r d s) ≤
      ∑ x ∈ idxB, w x * u_val x * v_val x := by
    have hprod_eq : (∑ x ∈ idxB, w x * u_val x * v_val x) =
        ∑ c ∈ candC Y, ∑ d ∈ (candC Y).erase c, ∑ r ∈ candR Y, ∑ s ∈ candR Y,
          w ((c, d), (r, s)) * u_val ((c, d), (r, s)) * v_val ((c, d), (r, s)) := by
      dsimp [idxB, pairsCD]
      rw [Finset.sum_product, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt_erase : (candC Y).filter (fun d ↦ c ≠ d) = (candC Y).erase c := by
        ext d; simp only [mem_filter, mem_erase, ne_comm]; tauto
      rw [hfilt_erase]
      exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_product ..
    rw [hprod_eq]
    refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
    dsimp [collisionPairWeight, w, u_val, v_val]
    split_ifs with h1 h2
    · ring_nf; exact le_rfl
    · exfalso; exact h2 (gcd_dvd_resultantH h1)
    · exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
          (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
    · simp
  -- Global Factor 1: `∑ x ∈ idxB, w x * u_val x * √(u_val x) ≤ 476000000000 * (log Y)^2`
  have hFactorA : (∑ x ∈ idxB, w x * u_val x * Real.sqrt (u_val x)) ≤
      476000000000 * (Real.log (Y : ℝ)) ^ 2 := by
    have hinnerA : ∀ cd ∈ pairsCD,
        (∑ rs ∈ (candR Y) ×ˢ (candR Y),
          (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) *
            u_val (cd, rs) * Real.sqrt (u_val (cd, rs))) ≤
          412500 * tailWeightHalf 3 (resultantH cd.1 cd.2).natAbs := by
      rintro ⟨c, d⟩ hcd
      rcases mem_filter.mp hcd with ⟨hcdP, hne_cd⟩
      rcases mem_product.mp hcdP with ⟨hc, hd⟩
      dsimp at hne_cd hc hd
      rcases candC_props hY2 hc with ⟨hc1, _, _, _, _, hsq_c⟩
      rcases candC_props hY2 hd with ⟨hd1, _, _, _, _, hsq_d⟩
      let H := (resultantH c d).natAbs
      have hH1 : 1 ≤ H := Int.natAbs_pos.mpr (resultantH_ne_zero_of_ne hc1 hd1 hsq_c hsq_d hne_cd)
      have hH_le : H ≤ Y ^ expMH := by
        exact_mod_cast (resultantH_size_le hY_num hc hd : (H : ℝ) ≤ (Y : ℝ) ^ expMH)
      have hpt : ∀ rs ∈ (candR Y) ×ˢ (candR Y),
          (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) * u_val ((c, d), rs) * Real.sqrt (u_val ((c, d), rs)) ≤
            ∑ h ∈ H.divisors,
              if h ∣ rs.1 * primePowerCofactorSum c + c ∧
                 h ∣ rs.2 * primePowerCofactorSum d + d then
                ((h : ℝ) * Real.sqrt (h : ℝ)) * ((1 / (rs.1 : ℝ)) * (1 / (rs.2 : ℝ)))
              else 0 := by
        rintro ⟨r, s⟩ _
        dsimp [u_val]
        let g := Nat.gcd (r * primePowerCofactorSum c + c) (s * primePowerCofactorSum d + d)
        split_ifs with hgH
        · have hg_mem : g ∈ H.divisors := Nat.mem_divisors.mpr ⟨hgH, by omega⟩
          have hgu : g ∣ r * primePowerCofactorSum c + c := Nat.gcd_dvd_left _ _
          have hgv : g ∣ s * primePowerCofactorSum d + d := Nat.gcd_dvd_right _ _
          calc (1 / ((r : ℝ) * (s : ℝ))) * (g : ℝ) * Real.sqrt (g : ℝ)
              = if g ∣ r * primePowerCofactorSum c + c ∧ g ∣ s * primePowerCofactorSum d + d then
                  ((g : ℝ) * Real.sqrt (g : ℝ)) * ((1 / (r : ℝ)) * (1 / (s : ℝ)))
                else 0 := by simp only [hgu, hgv, and_self, ↓reduceIte]; ring
            _ ≤ ∑ h ∈ H.divisors,
                  if h ∣ r * primePowerCofactorSum c + c ∧ h ∣ s * primePowerCofactorSum d + d then
                    ((h : ℝ) * Real.sqrt (h : ℝ)) * ((1 / (r : ℝ)) * (1 / (s : ℝ)))
                  else 0 :=
                Finset.single_le_sum
                  (f := fun h : ℕ ↦
                    if h ∣ r * primePowerCofactorSum c + c ∧ h ∣ s * primePowerCofactorSum d + d then
                      ((h : ℝ) * Real.sqrt (h : ℝ)) * ((1 / (r : ℝ)) * (1 / (s : ℝ))) else 0)
                  (fun _ _ ↦ by split_ifs <;> positivity) hg_mem
        · simp only [mul_zero, Real.sqrt_zero]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have hap_bound : ∀ {m : ℕ}, 1 ≤ m → ∀ h ∈ H.divisors,
          (∑ r ∈ (candR Y).filter (fun r ↦ h ∣ r * primePowerCofactorSum m + m),
            (1 : ℝ) / (r : ℝ)) ≤ 50 / (h.totient : ℝ) := by
        intro m hm1 h hh
        have hh1 : 1 ≤ h := Nat.pos_of_mem_divisors hh
        have hh_le : h ≤ Y ^ expMH := (Nat.le_of_dvd hH1 (Nat.dvd_of_mem_divisors hh)).trans hH_le
        let S_r := (candR Y).filter (fun r ↦ h ∣ r * primePowerCofactorSum m + m)
        by_cases hne_S : S_r.Nonempty
        · rcases hne_S with ⟨r₀, hr₀⟩
          have hr₀_dvd : h ∣ r₀ * primePowerCofactorSum m + m := (mem_filter.mp hr₀).2
          have hh_cop_wm : h.Coprime (primePowerCofactorSum m) := by
            refine Nat.coprime_of_dvd fun p hp hph hpwm ↦ ?_
            have hpm : p ∣ m :=
              (Nat.dvd_add_iff_right (hpwm.trans (dvd_mul_left _ r₀))).mpr (hph.trans hr₀_dvd)
            exact hp.not_dvd_one ((coprime_self_primePowerCofactorSum hm1).gcd_eq_one ▸
              Nat.dvd_gcd hpm hpwm)
          have hsub_mod : S_r ⊆ (Finset.Icc 1 (Y ^ expBR)).filter
              (fun r : ℕ ↦ r.Prime ∧ Y ^ expAR < r ∧ r % h = r₀ % h) := by
            intro r hr
            rcases mem_filter.mp hr with ⟨hrR, hrd⟩
            rcases mem_filter.mp hrR with ⟨hrI, hr_pr, hr_gt⟩
            refine mem_filter.mpr ⟨hrI, hr_pr, hr_gt, ?_⟩
            rcases le_or_gt r₀ r with hle | hlt
            · have hsub : (r * primePowerCofactorSum m + m) - (r₀ * primePowerCofactorSum m + m) =
                  primePowerCofactorSum m * (r - r₀) := by
                rw [Nat.mul_sub_left_distrib, mul_comm (primePowerCofactorSum m) r,
                  mul_comm (primePowerCofactorSum m) r₀]; omega
              have hdiv : h ∣ r - r₀ :=
                hh_cop_wm.dvd_of_dvd_mul_left (hsub ▸ Nat.dvd_sub hrd hr₀_dvd)
              rcases hdiv with ⟨k, hk⟩
              have hr_eq : r = r₀ + h * k := by omega
              rw [hr_eq, Nat.add_mul_mod_self_left]
            · have hsub : (r₀ * primePowerCofactorSum m + m) - (r * primePowerCofactorSum m + m) =
                  primePowerCofactorSum m * (r₀ - r) := by
                rw [Nat.mul_sub_left_distrib, mul_comm (primePowerCofactorSum m) r₀,
                  mul_comm (primePowerCofactorSum m) r]; omega
              have hdiv : h ∣ r₀ - r :=
                hh_cop_wm.dvd_of_dvd_mul_left (hsub ▸ Nat.dvd_sub hr₀_dvd hrd)
              rcases hdiv with ⟨k, hk⟩
              have hr₀_eq : r₀ = r + h * k := by omega
              rw [hr₀_eq, Nat.add_mul_mod_self_left]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_mod fun _ _ _ ↦ by positivity).trans
            (sum_primes_inv_mod_Ioc_le hY243 hYbR hh1 hh_le
              (by decide : expMH + 2 ≤ expAR) (by decide : expAR < expBR)
              (by decide : expBR - expMH ≤ 6561 * (expAR - expMH - 1)))
        · change ∑ r ∈ S_r, (1 : ℝ) / (r : ℝ) ≤ 50 / (h.totient : ℝ)
          rw [Finset.not_nonempty_iff_eq_empty.mp hne_S, Finset.sum_empty]
          positivity
      calc ∑ rs ∈ (candR Y) ×ˢ (candR Y),
            (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) * u_val ((c, d), rs) * Real.sqrt (u_val ((c, d), rs))
          ≤ ∑ rs ∈ (candR Y) ×ˢ (candR Y), ∑ h ∈ H.divisors,
              if h ∣ rs.1 * primePowerCofactorSum c + c ∧
                 h ∣ rs.2 * primePowerCofactorSum d + d then
                ((h : ℝ) * Real.sqrt (h : ℝ)) * ((1 / (rs.1 : ℝ)) * (1 / (rs.2 : ℝ)))
              else 0 := Finset.sum_le_sum hpt
        _ = ∑ h ∈ H.divisors, ((h : ℝ) * Real.sqrt (h : ℝ)) *
              ((∑ r ∈ (candR Y).filter (fun r ↦ h ∣ r * primePowerCofactorSum c + c),
                  (1 : ℝ) / (r : ℝ)) *
               (∑ s ∈ (candR Y).filter (fun s ↦ h ∣ s * primePowerCofactorSum d + d),
                  (1 : ℝ) / (s : ℝ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [Finset.sum_product, Finset.sum_filter, Finset.sum_filter,
              Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases h1 : h ∣ r * primePowerCofactorSum c + c
            · by_cases h2 : h ∣ s * primePowerCofactorSum d + d
              · simp [h1, h2]
              · simp [h1, h2]
            · simp [h1]
        _ ≤ ∑ h ∈ H.divisors,
              ((h : ℝ) * Real.sqrt (h : ℝ)) * ((50 / (h.totient : ℝ)) * (50 / (h.totient : ℝ))) :=
            Finset.sum_le_sum fun h hh ↦
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hap_bound hc1 h hh) (hap_bound hd1 h hh)
                  (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
                (by positivity)
        _ = 2500 * ∑ h ∈ H.divisors, ((h : ℝ) * Real.sqrt (h : ℝ)) / ((h.totient : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 2500 * (165 * tailWeightHalf 3 H) :=
            mul_le_mul_of_nonneg_left (sum_divisors_mul_sqrt_div_sq_totient_le hH1) (by norm_num)
        _ = 412500 * tailWeightHalf 3 H := by ring
    -- Factor out `1 / (c * d)` and rewrite over `((e, t), (f, t'))`
    have houterA : (∑ x ∈ idxB, w x * u_val x * Real.sqrt (u_val x)) ≤
        412500 * ∑ cd ∈ pairsCD,
          tailWeightHalf 3 (resultantH cd.1 cd.2).natAbs / ((cd.1 : ℝ) * (cd.2 : ℝ)) := by
      dsimp [idxB]; rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_le_sum fun cd hcd ↦ ?_
      have hrew : (∑ rs ∈ (candR Y) ×ˢ (candR Y),
          w (cd, rs) * u_val (cd, rs) * Real.sqrt (u_val (cd, rs))) =
          (1 / ((cd.1 : ℝ) * (cd.2 : ℝ))) *
            ∑ rs ∈ (candR Y) ×ˢ (candR Y),
              (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) * u_val (cd, rs) * Real.sqrt (u_val (cd, rs)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun rs _ ↦ by dsimp [w]; ring
      rw [hrew, show 412500 * (tailWeightHalf 3 (resultantH cd.1 cd.2).natAbs / ((cd.1 : ℝ) * (cd.2 : ℝ))) =
        (1 / ((cd.1 : ℝ) * (cd.2 : ℝ))) * (412500 * tailWeightHalf 3 (resultantH cd.1 cd.2).natAbs) by ring]
      exact mul_le_mul_of_nonneg_left (hinnerA cd hcd) (by positivity)
    -- Bound `∑ cd ∈ pairsCD, tailWeightHalf 3 |H(c, d)| / (c * d)` via `t = t'` and `t ≠ t'`
    have hCD_half : (∑ cd ∈ pairsCD,
        tailWeightHalf 3 (resultantH cd.1 cd.2).natAbs / ((cd.1 : ℝ) * (cd.2 : ℝ))) ≤
        1 / 1000000 + (19 * 2001 : ℝ) * ((1 / 4 : ℝ) * ((1101 / 100 : ℝ) * Real.log (Y : ℝ)) ^ 2) := by
      let prodET := (candE Y) ×ˢ (candT Y)
      have hinj2 : Set.InjOn (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ (p.1.1 * p.1.2, p.2.1 * p.2.2))
          ↑((prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2)) := by
        rintro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq heq
        dsimp at heq
        rcases mem_product.mp (mem_filter.mp hp).1 with ⟨hp1, hp2⟩
        rcases mem_product.mp (mem_filter.mp hq).1 with ⟨hq1, hq2⟩
        exact Prod.ext (injOn_candC Y hY2 hp1 hq1 (congrArg Prod.fst heq))
          (injOn_candC Y hY2 hp2 hq2 (congrArg Prod.snd heq))
      have himg2 : ((prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2)).image
          (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ (p.1.1 * p.1.2, p.2.1 * p.2.2)) = pairsCD := by
        ext ⟨c, d⟩
        simp only [pairsCD, candC, prodET, mem_image, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨e, t⟩, ⟨f, t'⟩⟩, ⟨⟨⟨he, ht⟩, ⟨hf, ht'⟩⟩, hne⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨⟨(e, t), ⟨he, ht⟩, rfl⟩, ⟨(f, t'), ⟨hf, ht'⟩, rfl⟩⟩, fun hcd ↦ hne ?_⟩
          exact injOn_candC Y hY2 (mem_product.mpr ⟨he, ht⟩) (mem_product.mpr ⟨hf, ht'⟩) hcd
        · rintro ⟨⟨⟨⟨e, t⟩, ⟨he, ht⟩, rfl⟩, ⟨⟨f, t'⟩, ⟨hf, ht'⟩, rfl⟩⟩, hne⟩
          exact ⟨((e, t), (f, t')),
            ⟨⟨⟨he, ht⟩, ⟨hf, ht'⟩⟩, fun hp ↦ by rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact hne rfl⟩,
            rfl⟩
      rw [← himg2, Finset.sum_image hinj2]
      let sameT := ((prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2)).filter (fun p ↦ p.1.2 = p.2.2)
      let diffT := ((prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2)).filter (fun p ↦ p.1.2 ≠ p.2.2)
      have hpartT : (prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2) = sameT ∪ diffT := by
        ext p; simp only [sameT, diffT, mem_union, mem_filter]; tauto
      have hdisjT : Disjoint sameT diffT := by
        rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [hpartT, Finset.sum_union hdisjT]
      refine add_le_add ?_ ?_
      · -- `t = t'` (`e ≠ f`): `tailWeightHalf ≤ Y` and `1 / t^2 ≤ 1 / (Y^{12} * t)`
        have hsub_same : sameT ⊆ ((candE Y ×ˢ candE Y) ×ˢ candT Y).image
            (fun eft : (ℕ × ℕ) × ℕ ↦ ((eft.1.1, eft.2), (eft.1.2, eft.2))) := by
          rintro ⟨⟨e, t⟩, ⟨f, t'⟩⟩ hp
          rcases mem_filter.mp hp with ⟨hp0, htt'⟩
          dsimp at htt'; subst htt'
          rcases mem_product.mp (mem_filter.mp hp0).1 with ⟨het, hft⟩
          exact mem_image.mpr ⟨((e, f), t),
            mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp het).1, (mem_product.mp hft).1⟩,
              (mem_product.mp het).2⟩, rfl⟩
        have hpt_same : ∀ p ∈ sameT,
            tailWeightHalf 3 (resultantH (p.1.1 * p.1.2) (p.2.1 * p.2.2)).natAbs /
              ((((p.1.1 * p.1.2 : ℕ) : ℝ)) * (((p.2.1 * p.2.2 : ℕ) : ℝ))) ≤
            (Y : ℝ) / (((p.1.1 : ℝ) * (p.2.1 : ℝ)) * ((p.1.2 : ℝ) ^ 2)) := by
          rintro ⟨⟨e, t⟩, ⟨f, t'⟩⟩ hp
          rcases mem_filter.mp hp with ⟨hp0, htt'⟩
          dsimp at htt'; subst htt'
          rcases mem_filter.mp hp0 with ⟨hpP, hne_p⟩
          rcases mem_product.mp hpP with ⟨het, hft⟩
          have hc_mem : e * t ∈ candC Y := mem_image.mpr ⟨(e, t), het, rfl⟩
          have hd_mem : f * t ∈ candC Y := mem_image.mpr ⟨(f, t), hft, rfl⟩
          have hc_ne_d : e * t ≠ f * t := fun heq ↦
            hne_p (injOn_candC Y hY2 het hft heq)
          have hH1 : 1 ≤ (resultantH (e * t) (f * t)).natAbs :=
            Int.natAbs_pos.mpr (resultantH_ne_zero_of_ne (candC_props hY2 hc_mem).1
              (candC_props hY2 hd_mem).1 (candC_props hY2 hc_mem).2.2.2.2.2
              (candC_props hY2 hd_mem).2.2.2.2.2 hc_ne_d)
          have htw_Y : tailWeightHalf 3 (resultantH (e * t) (f * t)).natAbs ≤ (Y : ℝ) :=
            (tailWeightHalf3_le_twelve_pow _).trans
              (twelve_pow_card_primeFactors_le_of_threshold (by decide) hY_tailMH hH1
                (resultantH_size_le hY_num hc_mem hd_mem))
          dsimp
          rw [Nat.cast_mul, Nat.cast_mul, show ((e : ℝ) * (t : ℝ)) * ((f : ℝ) * (t : ℝ)) =
            ((e : ℝ) * (f : ℝ)) * (t : ℝ) ^ 2 by ring]
          exact div_le_div_of_nonneg_right htw_Y (by positivity)
        have hinj_ef : Set.InjOn
            (fun eft : (ℕ × ℕ) × ℕ ↦ ((eft.1.1, eft.2), (eft.1.2, eft.2)))
            ↑(((candE Y) ×ˢ (candE Y)) ×ˢ (candT Y)) := by
          rintro ⟨⟨e₁, f₁⟩, t₁⟩ _ ⟨⟨e₂, f₂⟩, t₂⟩ _ heq
          dsimp at heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, _⟩
          rfl
        calc ∑ p ∈ sameT, _
            ≤ ∑ p ∈ sameT, (Y : ℝ) / (((p.1.1 : ℝ) * (p.2.1 : ℝ)) * ((p.1.2 : ℝ) ^ 2)) :=
              Finset.sum_le_sum hpt_same
          _ ≤ ∑ p ∈ ((candE Y ×ˢ candE Y) ×ˢ candT Y).image
                (fun eft : (ℕ × ℕ) × ℕ ↦ ((eft.1.1, eft.2), (eft.1.2, eft.2))),
                (Y : ℝ) / (((p.1.1 : ℝ) * (p.2.1 : ℝ)) * ((p.1.2 : ℝ) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_same fun _ _ _ ↦ by positivity
          _ = (Y : ℝ) * (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) ^ 2 *
                (∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ^ 2) := by
              rw [Finset.sum_image hinj_ef, Finset.sum_product, Finset.sum_product,
                sq (∑ e ∈ candE Y, _), Finset.sum_mul_sum, mul_assoc]
              dsimp
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
          _ ≤ 1 / 1000000 := by
              have hE := sum_candE_inv_le hY2
              have hT2 : ∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 19 / (Y : ℝ) ^ 12 := by
                calc ∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ^ 2
                    ≤ ∑ t ∈ candT Y, (1 / (Y : ℝ) ^ 12) * ((1 : ℝ) / (t : ℝ)) :=
                      Finset.sum_le_sum fun t ht ↦ by
                        have ht_pos : (0 : ℝ) < (t : ℝ) := by
                          exact_mod_cast (candT_props ht).1.pos
                        have ht_gt : (Y : ℝ) ^ 12 ≤ (t : ℝ) := by
                          have := (candT_props ht).2.1; dsimp [expAT] at this; exact_mod_cast this.le
                        rw [sq, show (1 / (Y : ℝ) ^ 12) * ((1 : ℝ) / (t : ℝ)) =
                          1 / ((Y : ℝ) ^ 12 * (t : ℝ)) by ring]
                        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                          (mul_le_mul_of_nonneg_right ht_gt (Nat.cast_nonneg t))
                  _ = (1 / (Y : ℝ) ^ 12) * ∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) := (Finset.mul_sum _ _ _).symm
                  _ ≤ (1 / (Y : ℝ) ^ 12) * 19 :=
                      mul_le_mul_of_nonneg_left (sum_primes_inv_Ioc_le hY243 (by decide)) (by positivity)
                  _ = 19 / (Y : ℝ) ^ 12 := by ring
              have hE_sq : (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) ^ 2 ≤ (Y : ℝ) ^ 2 := by
                have hlogY_sqrt : Real.log (Y : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) := by
                  have hs_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr (by positivity)
                  have hl := Real.log_le_sub_one_of_pos hs_pos
                  have hsq : Real.log (Y : ℝ) = 2 * Real.log (Real.sqrt (Y : ℝ)) := by
                    conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg Y), Real.log_pow, Nat.cast_ofNat]
                  linarith
                have h1 : 1 + 11 * Real.log (Y : ℝ) ≤ (Y : ℝ) := by
                  have hs_ge : (200000 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
                    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200000)]
                    refine Real.sqrt_le_sqrt ?_
                    have hnum2 : (200000 : ℝ) ^ 2 ≤ 50000000000 := by norm_num
                    exact hnum2.trans (by exact_mod_cast hY_num)
                  have hsqY := Real.mul_self_sqrt (Nat.cast_nonneg Y)
                  nlinarith
                exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (hE.trans h1) 2
              calc (Y : ℝ) * (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) ^ 2 *
                    (∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ^ 2)
                  ≤ (Y : ℝ) * (Y : ℝ) ^ 2 * (19 / (Y : ℝ) ^ 12) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hE_sq (Nat.cast_nonneg Y)) hT2
                      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
                _ = 19 / (Y : ℝ) ^ 9 := by field_simp [hYR_pos.ne']
                _ ≤ 1 / 1000000 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
                    have hpow9 : (50000000000 : ℝ) ^ 9 ≤ (Y : ℝ) ^ 9 :=
                      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hY_num) 9
                    linarith [show (19 : ℝ) * 1000000 ≤ (50000000000 : ℝ) ^ 9 by norm_num]
      · -- `t ≠ t'`: factor `g_ef^2` via `quadT_factor_and_prim` and average over `t`, `t'`, `e, f`
        have hsub_diff : diffT ⊆ (prodET ×ˢ prodET).filter (fun p ↦ p.1.2 ≠ p.2.2) :=
          fun p hp ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
        calc ∑ p ∈ diffT, _
            ≤ ∑ p ∈ (prodET ×ˢ prodET).filter (fun p ↦ p.1.2 ≠ p.2.2),
                tailWeightHalf 3 (resultantH (p.1.1 * p.1.2) (p.2.1 * p.2.2)).natAbs /
                  ((((p.1.1 * p.1.2 : ℕ) : ℝ)) * (((p.2.1 * p.2.2 : ℕ) : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_diff fun _ _ _ ↦
                div_nonneg (zero_le_one.trans (one_le_tailWeightHalf (by norm_num) _)) (by positivity)
          _ = ∑ e ∈ candE Y, ∑ f ∈ candE Y, (1 / ((e : ℝ) * (f : ℝ))) *
                ∑ t' ∈ candT Y, ((1 : ℝ) / (t' : ℝ)) *
                  ∑ t ∈ (candT Y).erase t',
                    tailWeightHalf 3 (resultantH (e * t) (f * t')).natAbs / (t : ℝ) := by
              dsimp [prodET]
              rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              simp_rw [Finset.sum_product]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t' _ ↦ ?_
              rw [← Finset.sum_filter]
              have her : (candT Y).filter (fun t ↦ t ≠ t') = (candT Y).erase t' := by
                ext t; simp only [mem_filter, mem_erase, ne_eq, and_comm]
              rw [her, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              set W := tailWeightHalf 3 (resultantH (e * t) (f * t')).natAbs
              rw [Nat.cast_mul, Nat.cast_mul]; ring
          _ ≤ ∑ e ∈ candE Y, ∑ f ∈ candE Y,
                (tailWeightHalf 3 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ))) * (19 * 2001) := by
              refine Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ ?_
              rw [show (tailWeightHalf 3 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ))) * (19 * 2001) =
                (1 / ((e : ℝ) * (f : ℝ))) * ((19 * 2001) * tailWeightHalf 3 (Nat.gcd e f)) by ring]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have ht'_sum : ∀ t' ∈ candT Y,
                  (∑ t ∈ (candT Y).erase t',
                    tailWeightHalf 3 (resultantH (e * t) (f * t')).natAbs / (t : ℝ)) ≤
                  2001 * tailWeightHalf 3 (Nat.gcd e f) := by
                intro t' ht'
                rcases quadT_factor_and_prim hY_num he hf ht' with ⟨hprim_q, hfac_q⟩
                let g_ef := Nat.gcd e f
                let e₀ := e / g_ef
                let f₀ := f / g_ef
                let A_q : ℤ := (e₀ : ℤ) ^ 2 * ((t' * primePowerCofactorSum f + f : ℕ) : ℤ)
                let B_q : ℤ := -((f₀ : ℤ) ^ 2 * (t' : ℤ) ^ 2 * (primePowerCofactorSum e : ℤ))
                let C_q : ℤ := -((e : ℤ) * (f₀ : ℤ) ^ 2 * (t' : ℤ) ^ 2)
                have hg_ne0 : g_ef ≠ 0 :=
                  (Nat.gcd_pos_of_pos_left f (candE_props he).1).ne'
                have hpt_t : ∀ t ∈ (candT Y).erase t',
                    tailWeightHalf 3 (resultantH (e * t) (f * t')).natAbs / (t : ℝ) ≤
                      tailWeightHalf 3 g_ef *
                        (tailWeightHalf 3 (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs /
                          (t : ℝ)) := by
                  intro t ht_e
                  rcases mem_erase.mp ht_e with ⟨hne_t, ht⟩
                  rcases hfac_q t ht hne_t with ⟨hH_eq, _, _, hQ_ne0, _⟩
                  have hmul_abs : (resultantH (e * t) (f * t')).natAbs =
                      g_ef ^ 2 * (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs := by
                    rw [hH_eq, Int.natAbs_mul, Int.natAbs_natCast]
                  have hle_w : tailWeightHalf 3 (resultantH (e * t) (f * t')).natAbs ≤
                      tailWeightHalf 3 g_ef *
                        tailWeightHalf 3 (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs := by
                    rw [hmul_abs, ← tailWeightHalf_sq 3 hg_ne0]
                    exact tailWeightHalf_mul_le (by norm_num) (pow_ne_zero 2 hg_ne0)
                      (Int.natAbs_ne_zero.mpr hQ_ne0)
                  rw [mul_div_assoc']
                  exact (div_le_div_of_nonneg_right hle_w (Nat.cast_nonneg t)).trans_eq (by ring)
                have hsub_quad : (candT Y).erase t' ⊆
                    (Finset.Icc 1 (Y ^ (2187 * expAT))).filter
                      (fun t : ℕ ↦ t.Prime ∧ Y ^ expAT < t ∧
                        A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q ≠ 0) := by
                  intro t ht_e
                  rcases mem_erase.mp ht_e with ⟨hne_t, ht⟩
                  rcases mem_filter.mp ht with ⟨htI, ht_pr, ht_gt⟩
                  exact mem_filter.mpr ⟨htI, ht_pr, ht_gt, (hfac_q t ht hne_t).2.2.2.1⟩
                have hquad2001 := sum_primes_tailWeightHalf_quad_le (Y := Y) (a := expAT)
                  (θ := expThT) (M := expMH) (A := A_q) (B := B_q) (C := C_q)
                  hY243 hYbT (by decide) (by decide) (by decide) (by decide) (by decide)
                  hY_tailMH hprim_q (fun t ht_pr ht_gt ht_le _ ↦ by
                    by_cases hteq : t = t'
                    · subst hteq
                      have hc_mem : e * t ∈ candC Y :=
                        mem_image.mpr ⟨(e, t), mem_product.mpr ⟨he, ht'⟩, rfl⟩
                      have hd_mem : f * t ∈ candC Y :=
                        mem_image.mpr ⟨(f, t), mem_product.mpr ⟨hf, ht'⟩, rfl⟩
                      have hH_same : resultantH (e * t) (f * t) =
                          ((g_ef ^ 2 : ℕ) : ℤ) * (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q) := by
                        have ht_not_e : ¬ t ∣ e := fun hd ↦ by
                          have := Nat.le_of_dvd (candE_props he).1 hd
                          have := (candE_props he).2.2.1
                          have : Y ^ expBE < Y ^ expAT := Nat.pow_lt_pow_right (by omega) (by decide)
                          omega
                        have ht_not_f : ¬ t ∣ f := fun hd ↦ by
                          have := Nat.le_of_dvd (candE_props hf).1 hd
                          have := (candE_props hf).2.2.1
                          have : Y ^ expBE < Y ^ expAT := Nat.pow_lt_pow_right (by omega) (by decide)
                          omega
                        dsimp [resultantH, A_q, B_q, C_q]
                        rw [primePowerCofactorSum_mul_prime (candE_props he).1 ht_pr ht_not_e,
                          primePowerCofactorSum_mul_prime (candE_props hf).1 ht_pr ht_not_f]
                        have heZ : (e : ℤ) = (g_ef : ℤ) * (e₀ : ℤ) :=
                          by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left e f)).symm
                        have hfZ : (f : ℤ) = (g_ef : ℤ) * (f₀ : ℤ) :=
                          by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right e f)).symm
                        push_cast; rw [heZ, hfZ]; ring
                      have h1 : (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs ≤
                          (resultantH (e * t) (f * t)).natAbs := by
                        rw [hH_same, Int.natAbs_mul, Int.natAbs_natCast]
                        exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero hg_ne0) 2)
                      exact (by exact_mod_cast h1 : _ ≤ ((resultantH (e * t) (f * t)).natAbs : ℝ)).trans
                        (resultantH_size_le hY_num hc_mem hd_mem)
                    · exact (hfac_q t (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht_pr.one_le, ht_le⟩,
                        ht_pr, ht_gt⟩) hteq).2.2.2.2)
                calc ∑ t ∈ (candT Y).erase t',
                      tailWeightHalf 3 (resultantH (e * t) (f * t')).natAbs / (t : ℝ)
                    ≤ tailWeightHalf 3 g_ef *
                        ∑ t ∈ (candT Y).erase t',
                          tailWeightHalf 3 (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs / (t : ℝ) := by
                      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_t
                  _ ≤ tailWeightHalf 3 g_ef * 2001 :=
                      mul_le_mul_of_nonneg_left
                        ((Finset.sum_le_sum_of_subset_of_nonneg hsub_quad fun _ _ _ ↦
                          div_nonneg (zero_le_one.trans (one_le_tailWeightHalf (by norm_num) _))
                            (Nat.cast_nonneg _)).trans hquad2001)
                        (zero_le_one.trans (one_le_tailWeightHalf (by norm_num) g_ef))
                  _ = 2001 * tailWeightHalf 3 g_ef := mul_comm _ _
              calc ∑ t' ∈ candT Y, ((1 : ℝ) / (t' : ℝ)) *
                    ∑ t ∈ (candT Y).erase t',
                      tailWeightHalf 3 (resultantH (e * t) (f * t')).natAbs / (t : ℝ)
                  ≤ ∑ t' ∈ candT Y, ((1 : ℝ) / (t' : ℝ)) * (2001 * tailWeightHalf 3 (Nat.gcd e f)) :=
                    Finset.sum_le_sum fun t' ht' ↦
                      mul_le_mul_of_nonneg_left (ht'_sum t' ht') (by positivity)
                _ = (∑ t' ∈ candT Y, (1 : ℝ) / (t' : ℝ)) * (2001 * tailWeightHalf 3 (Nat.gcd e f)) :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ 19 * (2001 * tailWeightHalf 3 (Nat.gcd e f)) :=
                    mul_le_mul_of_nonneg_right (sum_primes_inv_Ioc_le hY243 (by decide))
                      (mul_nonneg (by norm_num)
                        (zero_le_one.trans (one_le_tailWeightHalf (by norm_num) _)))
                _ = (19 * 2001) * tailWeightHalf 3 (Nat.gcd e f) := by ring
          _ ≤ (19 * 2001 : ℝ) * ((1 / 4 : ℝ) * ((1101 / 100 : ℝ) * Real.log (Y : ℝ)) ^ 2) := by
              simp_rw [← Finset.sum_mul]
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hsubE : candE Y ⊆ (Finset.Icc 1 (Y ^ expBE)).filter (fun e ↦ e % 4 = 2) :=
                fun e he ↦ mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.2.1⟩
              exact (sum_evenModFour_gcd_tailWeightHalf_le
                (Nat.one_le_pow _ _ (by omega)) hsubE).trans
                (mul_le_mul_of_nonneg_left h3_add_11 (by norm_num))
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (Y : ℝ)) ^ 2 := by nlinarith
    nlinarith
  -- Global Factor 2: `∑ x ∈ idxB, w x * v_val x ^ 3 ≤ 149000000000 * (log Y)^2`
  have hFactorB : (∑ x ∈ idxB, w x * v_val x ^ 3) ≤
      149000000000 * (Real.log (Y : ℝ)) ^ 2 := by
    have hinnerB : ∀ cd ∈ pairsCD,
        (∑ rs ∈ (candR Y) ×ˢ (candR Y),
          (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) * v_val (cd, rs) ^ 3) ≤
          (801 * 801 : ℝ) * tailWeight1 11 (Nat.gcd cd.1 cd.2) *
            tailWeight1 11
              ((((cd.1 / Nat.gcd cd.1 cd.2 : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum cd.2 : ℤ) -
                ((cd.2 / Nat.gcd cd.1 cd.2 : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum cd.1 : ℤ)).natAbs) := by
      rintro ⟨c, d⟩ hcd
      rcases mem_filter.mp hcd with ⟨hcdP, hne_cd⟩
      rcases mem_product.mp hcdP with ⟨hc, hd⟩
      dsimp at hne_cd hc hd
      rcases candC_props hY2 hc with ⟨hc1, _, hc_le, _, _, hsq_c⟩
      rcases candC_props hY2 hd with ⟨hd1, _, hd_le, _, _, hsq_d⟩
      let g_cd := Nat.gcd c d
      have hg_pos : 0 < g_cd := Nat.gcd_pos_of_pos_left d hc1
      let c₀ := c / g_cd
      let d₀ := d / g_cd
      have hc_eq : g_cd * c₀ = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c d)
      have hd_eq : g_cd * d₀ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right c d)
      have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hd_eq; omega
      have hcop_cd₀ : c₀.Coprime d₀ := Nat.coprime_div_gcd_div_gcd hg_pos
      have hcop_gc₀ : g_cd.Coprime c₀ := by
        refine Nat.coprime_of_dvd fun p hp hpg hpc₀ ↦ ?_
        have hpp : p * p ∣ c := by
          rcases hpg with ⟨u, hu⟩; rcases hpc₀ with ⟨v, hv⟩
          exact ⟨u * v, by rw [← hc_eq, hu, hv]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq_c p hpp))
      have hcop_c₀d : c₀.Coprime d := by
        rw [← hd_eq]; exact hcop_gc₀.symm.mul_right hcop_cd₀
      let H_red := ((c₀ : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ) -
        (d₀ : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ)).natAbs
      have hH_red_ne0 : H_red ≠ 0 := by
        have hH_fac : resultantH c d = ((g_cd ^ 2 : ℕ) : ℤ) *
            ((c₀ : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ) -
              (d₀ : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ)) := by
          dsimp [resultantH]
          have hcZ : (c : ℤ) = (g_cd : ℤ) * (c₀ : ℤ) := by exact_mod_cast hc_eq.symm
          have hdZ : (d : ℤ) = (g_cd : ℤ) * (d₀ : ℤ) := by exact_mod_cast hd_eq.symm
          rw [hcZ, hdZ]; ring
        have hne0 := resultantH_ne_zero_of_ne hc1 hd1 hsq_c hsq_d hne_cd
        intro h0
        have : ((c₀ : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ) -
            (d₀ : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ)) = 0 := Int.natAbs_eq_zero.mp h0
        rw [hH_fac, this, mul_zero] at hne0; exact hne0 rfl
      -- Helper size bound `m ≤ c^2` for `w_1(c)`
      have hpf_le : ∀ m : ℕ, 1 ≤ m → m.primeFactors.card ≤ m := fun m hm1 ↦ by
        have hsub : m.primeFactors ⊆ Finset.Icc 1 m := fun p hp ↦
          mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
            Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hwc_le : primePowerCofactorSum c ≤ Y ^ (2 * (expBE + expBT)) := by
        rw [two_mul, pow_add]
        calc primePowerCofactorSum c ≤ c * c.primeFactors.card :=
              primePowerCofactorSum_le_mul_card_primeFactors c
          _ ≤ c * c := Nat.mul_le_mul_left c (hpf_le c hc1)
          _ ≤ Y ^ (expBE + expBT) * Y ^ (expBE + expBT) := Nat.mul_le_mul hc_le hc_le
      have hwd_le : primePowerCofactorSum d ≤ Y ^ (2 * (expBE + expBT)) := by
        rw [two_mul, pow_add]
        calc primePowerCofactorSum d ≤ d * d.primeFactors.card :=
              primePowerCofactorSum_le_mul_card_primeFactors d
          _ ≤ d * d := Nat.mul_le_mul_left d (hpf_le d hd1)
          _ ≤ Y ^ (expBE + expBT) * Y ^ (expBE + expBT) := Nat.mul_le_mul hd_le hd_le
      -- Step 1: for fixed `r ∈ candR Y`, sum over `s ∈ candR Y`
      have hs_step : ∀ r ∈ candR Y,
          (∑ s ∈ candR Y,
            (tailWeight1 11 (s * primePowerCofactorSum d + d) *
              tailWeight1 11 ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs) / (s : ℝ)) ≤
          801 * tailWeight1 11 g_cd *
            tailWeight1 11 (c₀ * primePowerCofactorSum d * r + d * d₀) := by
        intro r hr
        rcases candR_props hr with ⟨hr_pr, hr_gt, hr_le⟩
        let L_r := c₀ * primePowerCofactorSum d * r + d * d₀
        have hLr_ne0 : L_r ≠ 0 := by
          dsimp [L_r]; have := Nat.mul_pos hd1 hd₀_pos; omega
        let A₀ : ℤ := (d₀ : ℤ) * (primePowerCofactorSum d : ℤ)
        let B₀ : ℤ := (d : ℤ) * (d₀ : ℤ) - (c₀ : ℤ) * (r : ℤ) * (primePowerCofactorSum d : ℤ)
        let C₀ : ℤ := -((c₀ : ℤ) * (d : ℤ) * (r : ℤ))
        have hpt_s : ∀ s ∈ candR Y,
            (tailWeight1 11 (s * primePowerCofactorSum d + d) *
              tailWeight1 11 ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs) / (s : ℝ) ≤
            (tailWeight1 11 g_cd * tailWeight1 11 L_r) *
              (tailWeight1 11 (A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs / (s : ℝ)) := by
          intro s hs
          have hds_ne_cr : d * s ≠ c * r := fun heq ↦ by
            have hp_eq := @injOn_candA Y hY2 (c, r) (mem_product.mpr ⟨hc, hr⟩)
              (d, s) (mem_product.mpr ⟨hd, hs⟩) heq.symm
            exact hne_cd (Prod.mk.inj hp_eq).1
          have hdiff_fac : ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs =
              g_cd * ((d₀ : ℤ) * (s : ℤ) - (c₀ : ℤ) * (r : ℤ)).natAbs := by
            have h1 : (d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ) =
                (g_cd : ℤ) * ((d₀ : ℤ) * (s : ℤ) - (c₀ : ℤ) * (r : ℤ)) := by
              have hcZ : (c : ℤ) = (g_cd : ℤ) * (c₀ : ℤ) := by exact_mod_cast hc_eq.symm
              have hdZ : (d : ℤ) = (g_cd : ℤ) * (d₀ : ℤ) := by exact_mod_cast hd_eq.symm
              rw [hcZ, hdZ]; ring
            rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
          let δ₀ := ((d₀ : ℤ) * (s : ℤ) - (c₀ : ℤ) * (r : ℤ)).natAbs
          have hδ₀_ne0 : δ₀ ≠ 0 := fun h0 ↦ by
            have : ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs = 0 := by
              rw [hdiff_fac]; exact mul_eq_zero_of_right g_cd h0
            exact hds_ne_cr (by exact_mod_cast sub_eq_zero.mp (Int.natAbs_eq_zero.mp this))
          have hw_diff : tailWeight1 11 ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs ≤
              tailWeight1 11 g_cd * tailWeight1 11 δ₀ := by
            rw [hdiff_fac]; exact tailWeight1_mul_le (by norm_num) hg_pos.ne' hδ₀_ne0
          let v := s * primePowerCofactorSum d + d
          have hv_ne0 : v ≠ 0 := by dsimp [v]; omega
          have hmul_eq := tailWeight1_mul_eq_mul_gcd 11 hv_ne0 hδ₀_ne0
          have hprod_Q : v * δ₀ = (A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs := by
            have hid_Q : ((v : ℤ)) * ((d₀ : ℤ) * (s : ℤ) - (c₀ : ℤ) * (r : ℤ)) =
                A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀ := by
              dsimp [v, A₀, B₀, C₀]; ring
            rw [← hid_Q, Int.natAbs_mul, Int.natAbs_natCast]
          have hgcd_dvd_Lr : Nat.gcd v δ₀ ∣ L_r := by
            have hid_L : (d₀ : ℤ) * (v : ℤ) - (primePowerCofactorSum d : ℤ) *
                ((d₀ : ℤ) * (s : ℤ) - (c₀ : ℤ) * (r : ℤ)) = (L_r : ℤ) := by
              dsimp [v, L_r]; ring
            have h1 : ((Nat.gcd v δ₀ : ℕ) : ℤ) ∣ (v : ℤ) :=
              Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left v δ₀)
            have h2 : ((Nat.gcd v δ₀ : ℕ) : ℤ) ∣ (d₀ : ℤ) * (s : ℤ) - (c₀ : ℤ) * (r : ℤ) :=
              Int.natCast_dvd.mpr (Nat.gcd_dvd_right v δ₀)
            have h3 : ((Nat.gcd v δ₀ : ℕ) : ℤ) ∣ (L_r : ℤ) := by
              rw [← hid_L]
              exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
            exact Int.natCast_dvd_natCast.mp h3
          have hw_gcd : tailWeight1 11 (Nat.gcd v δ₀) ≤ tailWeight1 11 L_r :=
            tailWeight1_le_of_dvd (by norm_num) hLr_ne0 hgcd_dvd_Lr
          have hcomb : tailWeight1 11 v * tailWeight1 11 ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs ≤
              (tailWeight1 11 g_cd * tailWeight1 11 L_r) *
                tailWeight1 11 (A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs := by
            calc tailWeight1 11 v * tailWeight1 11 _
                ≤ tailWeight1 11 v * (tailWeight1 11 g_cd * tailWeight1 11 δ₀) :=
                  mul_le_mul_of_nonneg_left hw_diff
                    (zero_le_one.trans (one_le_tailWeight1 (by norm_num) v))
              _ = tailWeight1 11 g_cd * (tailWeight1 11 v * tailWeight1 11 δ₀) := by ring
              _ = tailWeight1 11 g_cd *
                    (tailWeight1 11 (A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs *
                      tailWeight1 11 (Nat.gcd v δ₀)) := by rw [hmul_eq, hprod_Q]
              _ ≤ tailWeight1 11 g_cd *
                    (tailWeight1 11 (A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs *
                      tailWeight1 11 L_r) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hw_gcd
                      (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _)))
                    (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
              _ = (tailWeight1 11 g_cd * tailWeight1 11 L_r) *
                    tailWeight1 11 (A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs := by ring
          exact (div_le_div_of_nonneg_right hcomb (Nat.cast_nonneg s)).trans_eq (by ring)
        -- Primitivity and size of `Q₀(s)`
        have hprim_Q0 : ∀ l : ℕ, l.Prime → 7 ≤ l → ¬ ((l : ℤ) ∣ A₀ ∧ (l : ℤ) ∣ B₀ ∧ (l : ℤ) ∣ C₀) := by
          intro l hl _ ⟨hdA, hdB, _⟩
          have hA_nat : l ∣ d₀ * primePowerCofactorSum d := by
            have h1 := Int.natCast_dvd.mp hdA
            have h2 : A₀.natAbs = d₀ * primePowerCofactorSum d := by
              have hE : A₀ = ((d₀ * primePowerCofactorSum d : ℕ) : ℤ) := by
                simp [A₀]
              simp only [hE, Int.natAbs_natCast]
            rwa [h2] at h1
          rcases hl.dvd_mul.mp hA_nat with hld₀ | hlwd
          · have hld : l ∣ d := hld₀.trans ⟨g_cd, by linarith⟩
            have hdd₀ : (l : ℤ) ∣ (d : ℤ) * (d₀ : ℤ) :=
              dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hld₀) _
            have hcrw : (l : ℤ) ∣ (c₀ : ℤ) * (r : ℤ) * (primePowerCofactorSum d : ℤ) := by
              have := dvd_sub hdd₀ hdB
              dsimp [B₀] at this; rwa [sub_sub_cancel] at this
            have hcrw_nat : l ∣ c₀ * r * primePowerCofactorSum d := by
              have h1 := Int.natCast_dvd.mp hcrw
              have h2 : ((c₀ : ℤ) * (r : ℤ) * (primePowerCofactorSum d : ℤ)).natAbs =
                  c₀ * r * primePowerCofactorSum d := by
                have hE : (c₀ : ℤ) * (r : ℤ) * (primePowerCofactorSum d : ℤ) =
                    ((c₀ * r * primePowerCofactorSum d : ℕ) : ℤ) := by push_cast; ring
                simp only [hE, Int.natAbs_natCast]
              rwa [h2] at h1
            have hnot_wd : ¬ l ∣ primePowerCofactorSum d := fun hw ↦
              hl.not_dvd_one ((coprime_self_primePowerCofactorSum hd1).gcd_eq_one ▸
                Nat.dvd_gcd hld hw)
            have hcr : l ∣ c₀ * r := (hl.dvd_mul.mp hcrw_nat).resolve_right hnot_wd
            have hnot_r : ¬ l ∣ r := fun hlr ↦ by
              have hlr_eq : l = r := ((hr_pr.dvd_iff_eq hl.ne_one).mp hlr).symm
              subst hlr_eq
              have hd_lt_r : d < l :=
                lt_of_le_of_lt hd_le (lt_of_lt_of_le
                  (Nat.pow_lt_pow_right (lt_of_lt_of_le one_lt_two hY2) (by decide : expBE + expBT < expAR)) hr_gt.le)
              have := Nat.le_of_dvd hd1 hld; omega
            have hlc₀ : l ∣ c₀ := (hl.dvd_mul.mp hcr).resolve_right hnot_r
            exact hl.not_dvd_one (hcop_cd₀.gcd_eq_one ▸ Nat.dvd_gcd hlc₀ hld₀)
          · have hcrw : (l : ℤ) ∣ (c₀ : ℤ) * (r : ℤ) * (primePowerCofactorSum d : ℤ) :=
              dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hlwd) _
            have hdd₀ : (l : ℤ) ∣ (d : ℤ) * (d₀ : ℤ) := by
              have := dvd_add hdB hcrw; dsimp [B₀] at this; rwa [sub_add_cancel] at this
            have hdd₀_nat : l ∣ d * d₀ := by
              have h1 := Int.natCast_dvd.mp hdd₀
              have h2 : ((d : ℤ) * (d₀ : ℤ)).natAbs = d * d₀ := by
                have hE : (d : ℤ) * (d₀ : ℤ) = ((d * d₀ : ℕ) : ℤ) := by push_cast; ring
                simp only [hE, Int.natAbs_natCast]
              rwa [h2] at h1
            have hld : l ∣ d := by
              rcases hl.dvd_mul.mp hdd₀_nat with h | h
              · exact h
              · exact h.trans ⟨g_cd, by linarith⟩
            exact hl.not_dvd_one ((coprime_self_primePowerCofactorSum hd1).gcd_eq_one ▸
              Nat.dvd_gcd hld hlwd)
        have hsize_Q0 : ∀ s : ℕ, s.Prime → Y ^ expAR < s → s ≤ Y ^ (2187 * expAR) →
            A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀ ≠ 0 →
              ((A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs : ℝ) ≤ (Y : ℝ) ^ expMR := by
          intro s _ _ hs_le _
          have hid_Q : (((s * primePowerCofactorSum d + d : ℕ) : ℤ)) *
              ((d₀ : ℤ) * (s : ℤ) - (c₀ : ℤ) * (r : ℤ)) =
              A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀ := by
            dsimp [A₀, B₀, C₀]; ring
          have hd₀_le : d₀ ≤ Y ^ (expBE + expBT) := (Nat.div_le_self d g_cd).trans hd_le
          have hc₀_le : c₀ ≤ Y ^ (expBE + expBT) := (Nat.div_le_self c g_cd).trans hc_le
          have h1 : (A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs ≤
              (s * primePowerCofactorSum d + d) * (d₀ * s + c₀ * r) := by
            rw [← hid_Q, Int.natAbs_mul, Int.natAbs_natCast]
            refine Nat.mul_le_mul_left _ ?_
            have := Int.natAbs_sub_le ((d₀ : ℤ) * (s : ℤ)) ((c₀ : ℤ) * (r : ℤ))
            simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
          have h2 : (s * primePowerCofactorSum d + d) * (d₀ * s + c₀ * r) ≤ Y ^ expMR := by
            have hf1 : s * primePowerCofactorSum d + d ≤ Y ^ (expBR + 2 * (expBE + expBT) + 1) := by
              calc s * primePowerCofactorSum d + d
                  ≤ Y ^ expBR * Y ^ (2 * (expBE + expBT)) + Y ^ (expBE + expBT) :=
                    Nat.add_le_add (Nat.mul_le_mul hs_le hwd_le) hd_le
                _ ≤ Y ^ (expBR + 2 * (expBE + expBT)) + Y ^ (expBR + 2 * (expBE + expBT)) :=
                    Nat.add_le_add
                      (le_of_eq (pow_add Y expBR (2 * (expBE + expBT))).symm)
                      (Nat.pow_le_pow_right hY_pos (by decide))
                _ = 2 * Y ^ (expBR + 2 * (expBE + expBT)) := (two_mul _).symm
                _ ≤ Y * Y ^ (expBR + 2 * (expBE + expBT)) := Nat.mul_le_mul_right _ hY2
                _ = Y ^ (expBR + 2 * (expBE + expBT) + 1) := by rw [pow_succ']
            have hf2 : d₀ * s + c₀ * r ≤ Y ^ (expBR + (expBE + expBT) + 1) := by
              calc d₀ * s + c₀ * r
                  ≤ Y ^ (expBE + expBT) * Y ^ expBR + Y ^ (expBE + expBT) * Y ^ expBR :=
                    Nat.add_le_add (Nat.mul_le_mul hd₀_le hs_le) (Nat.mul_le_mul hc₀_le hr_le)
                _ = 2 * Y ^ (expBR + (expBE + expBT)) := by
                    rw [add_comm expBR, pow_add]; ring
                _ ≤ Y * Y ^ (expBR + (expBE + expBT)) := Nat.mul_le_mul_right _ hY2
                _ = Y ^ (expBR + (expBE + expBT) + 1) := by rw [pow_succ']
            calc (s * primePowerCofactorSum d + d) * (d₀ * s + c₀ * r)
                ≤ Y ^ (expBR + 2 * (expBE + expBT) + 1) * Y ^ (expBR + (expBE + expBT) + 1) :=
                  Nat.mul_le_mul hf1 hf2
              _ = Y ^ ((expBR + 2 * (expBE + expBT) + 1) + (expBR + (expBE + expBT) + 1)) :=
                  (pow_add _ _ _).symm
              _ ≤ Y ^ expMR := Nat.pow_le_pow_right hY_pos
                  (by decide : (expBR + 2 * (expBE + expBT) + 1) + (expBR + (expBE + expBT) + 1) ≤ expMR)
          exact_mod_cast h1.trans h2
        have hsub_s : candR Y ⊆ (Finset.Icc 1 (Y ^ (2187 * expAR))).filter
            (fun s : ℕ ↦ s.Prime ∧ Y ^ expAR < s ∧ A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀ ≠ 0) := by
          intro s hs
          rcases mem_filter.mp hs with ⟨hsI, hs_pr, hs_gt⟩
          refine mem_filter.mpr ⟨hsI, hs_pr, hs_gt, ?_⟩
          have hid_Q : (((s * primePowerCofactorSum d + d : ℕ) : ℤ)) *
              ((d₀ : ℤ) * (s : ℤ) - (c₀ : ℤ) * (r : ℤ)) =
              A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀ := by
            dsimp [A₀, B₀, C₀]; ring
          rw [← hid_Q]
          refine mul_ne_zero
            (by exact_mod_cast (by omega : s * primePowerCofactorSum d + d ≠ 0))
            (sub_ne_zero.mpr ?_)
          intro heq_int
          have heq_nat : d₀ * s = c₀ * r := by exact_mod_cast heq_int
          have hmul_g : d * s = c * r := by
            calc d * s = (g_cd * d₀) * s := by rw [hd_eq]
              _ = g_cd * (d₀ * s) := mul_assoc _ _ _
              _ = g_cd * (c₀ * r) := by rw [heq_nat]
              _ = c * r := by rw [← mul_assoc, hc_eq]
          have hp_eq := @injOn_candA Y hY2 (c, r) (mem_product.mpr ⟨hc, hr⟩)
            (d, s) (mem_product.mpr ⟨hd, hs⟩) hmul_g.symm
          exact hne_cd (Prod.mk.inj hp_eq).1
        calc ∑ s ∈ candR Y, _
            ≤ (tailWeight1 11 g_cd * tailWeight1 11 L_r) *
                ∑ s ∈ candR Y,
                  tailWeight1 11 (A₀ * (s : ℤ) ^ 2 + B₀ * (s : ℤ) + C₀).natAbs / (s : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_s
          _ ≤ (tailWeight1 11 g_cd * tailWeight1 11 L_r) * 801 :=
              mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ ↦
                  div_nonneg (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
                    (Nat.cast_nonneg _)).trans
                  (sum_primes_tailWeight1_quad_le (θ := expThR) hY243 hYbR (by decide) (by decide) (by decide)
                    (by decide) (by decide) hY_tailMR hprim_Q0 hsize_Q0))
                (mul_nonneg (zero_le_one.trans (one_le_tailWeight1 (by norm_num) g_cd))
                  (zero_le_one.trans (one_le_tailWeight1 (by norm_num) L_r)))
          _ = 801 * tailWeight1 11 g_cd * tailWeight1 11 L_r := by ring
      -- Step 2: sum over `r ∈ candR Y`
      let A₁ : ℤ := (c₀ : ℤ) * (primePowerCofactorSum c : ℤ) * (primePowerCofactorSum d : ℤ)
      let B₁ : ℤ := (c : ℤ) * (c₀ : ℤ) * (primePowerCofactorSum d : ℤ) +
        (d : ℤ) * (d₀ : ℤ) * (primePowerCofactorSum c : ℤ)
      let C₁ : ℤ := (c : ℤ) * (d : ℤ) * (d₀ : ℤ)
      have hpt_r : ∀ r ∈ candR Y,
          (tailWeight1 11 (r * primePowerCofactorSum c + c) *
            tailWeight1 11 (c₀ * primePowerCofactorSum d * r + d * d₀)) / (r : ℝ) ≤
          tailWeight1 11 H_red *
            (tailWeight1 11 (A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁).natAbs / (r : ℝ)) := by
        intro r hr
        rcases candR_props hr with ⟨hr_pr, hr_gt, _⟩
        let u := r * primePowerCofactorSum c + c
        let L_r := c₀ * primePowerCofactorSum d * r + d * d₀
        have hu_ne0 : u ≠ 0 := by dsimp [u]; omega
        have hLr_ne0 : L_r ≠ 0 := by
          dsimp [L_r]; have := Nat.mul_pos hd1 hd₀_pos; omega
        have hmul_eq := tailWeight1_mul_eq_mul_gcd 11 hu_ne0 hLr_ne0
        have hprod_Q1 : u * L_r = (A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁).natAbs := by
          have hid : (u : ℤ) * (L_r : ℤ) = A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁ := by
            dsimp [u, L_r, A₁, B₁, C₁]; ring
          simp only [← hid, Int.natAbs_mul, Int.natAbs_natCast]
        let g_r := Nat.gcd u L_r
        have hgr_cop_gcd : g_r.Coprime g_cd := by
          refine Nat.coprime_of_dvd fun l hl hlg hlcd ↦ ?_
          have hlu : l ∣ u := hlg.trans (Nat.gcd_dvd_left u L_r)
          have hlc : l ∣ c := hlcd.trans (Nat.gcd_dvd_left c d)
          have hl_rw : l ∣ r * primePowerCofactorSum c :=
            (Nat.dvd_add_iff_left hlc).mpr hlu
          have hnot_wc : ¬ l ∣ primePowerCofactorSum c := fun hw ↦
            hl.not_dvd_one ((coprime_self_primePowerCofactorSum hc1).gcd_eq_one ▸
              Nat.dvd_gcd hlc hw)
          have hlr : l ∣ r := (hl.dvd_mul.mp hl_rw).resolve_right hnot_wc
          have hlr_eq : l = r := ((hr_pr.dvd_iff_eq hl.ne_one).mp hlr).symm
          subst hlr_eq
          have hc_lt_r : c < l :=
            lt_of_le_of_lt hc_le (lt_of_lt_of_le
              (Nat.pow_lt_pow_right (lt_of_lt_of_le one_lt_two hY2) (by decide : expBE + expBT < expAR)) hr_gt.le)
          have := Nat.le_of_dvd hc1 hlc; omega
        have hgr_dvd_Hred : g_r ∣ H_red := by
          have hid_res : (c₀ : ℤ) * (primePowerCofactorSum d : ℤ) * (u : ℤ) -
              (primePowerCofactorSum c : ℤ) * (L_r : ℤ) =
              (g_cd : ℤ) * ((c₀ : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ) -
                (d₀ : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ)) := by
            dsimp [u, L_r]
            have hcZ : (c : ℤ) = (g_cd : ℤ) * (c₀ : ℤ) := by exact_mod_cast hc_eq.symm
            have hdZ : (d : ℤ) = (g_cd : ℤ) * (d₀ : ℤ) := by exact_mod_cast hd_eq.symm
            rw [hcZ, hdZ]; ring
          have h1 : (g_r : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u L_r)
          have h2 : (g_r : ℤ) ∣ (L_r : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u L_r)
          have h3 : (g_r : ℤ) ∣ (g_cd : ℤ) * ((c₀ : ℤ) ^ 2 * (primePowerCofactorSum d : ℤ) -
              (d₀ : ℤ) ^ 2 * (primePowerCofactorSum c : ℤ)) := by
            rw [← hid_res]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
          have h3_nat : g_r ∣ g_cd * H_red := by
            have := Int.natCast_dvd.mp h3
            rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
          exact hgr_cop_gcd.dvd_of_dvd_mul_left h3_nat
        have hw_gr : tailWeight1 11 g_r ≤ tailWeight1 11 H_red :=
          tailWeight1_le_of_dvd (by norm_num) hH_red_ne0 hgr_dvd_Hred
        have hcomb : tailWeight1 11 u * tailWeight1 11 L_r ≤
            tailWeight1 11 H_red * tailWeight1 11 (A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁).natAbs := by
          rw [hmul_eq, hprod_Q1, mul_comm (tailWeight1 11 H_red)]
          exact mul_le_mul_of_nonneg_left hw_gr
            (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
        exact (div_le_div_of_nonneg_right hcomb (Nat.cast_nonneg r)).trans_eq (by ring)
      have hprim_Q1 : ∀ l : ℕ, l.Prime → 7 ≤ l → ¬ ((l : ℤ) ∣ A₁ ∧ (l : ℤ) ∣ B₁ ∧ (l : ℤ) ∣ C₁) := by
        intro l hl _ ⟨hdA, hdB, hdC⟩
        have hA_nat : l ∣ c₀ * primePowerCofactorSum c * primePowerCofactorSum d := by
          have h1 := Int.natCast_dvd.mp hdA
          have h2 : A₁.natAbs = c₀ * primePowerCofactorSum c * primePowerCofactorSum d := by
            have hE : A₁ = ((c₀ * primePowerCofactorSum c * primePowerCofactorSum d : ℕ) : ℤ) := by
              simp [A₁]
            simp only [hE, Int.natAbs_natCast]
          rwa [h2] at h1
        have hB_nat : l ∣ c * c₀ * primePowerCofactorSum d + d * d₀ * primePowerCofactorSum c := by
          have h1 := Int.natCast_dvd.mp hdB
          have h2 : B₁.natAbs = c * c₀ * primePowerCofactorSum d + d * d₀ * primePowerCofactorSum c := by
            have hE : B₁ = ((c * c₀ * primePowerCofactorSum d + d * d₀ * primePowerCofactorSum c : ℕ) : ℤ) := by
              simp [B₁]
            simp only [hE, Int.natAbs_natCast]
          rwa [h2] at h1
        have hC_nat : l ∣ c * (d * d₀) := by
          have h1 := Int.natCast_dvd.mp hdC
          have h2 : C₁.natAbs = c * (d * d₀) := by
            have hE : C₁ = ((c * (d * d₀) : ℕ) : ℤ) := by
              simp [C₁, mul_assoc]
            simp only [hE, Int.natAbs_natCast]
          rwa [h2] at h1
        rcases hl.dvd_mul.mp hA_nat with h_c0wc | hlwd
        · rcases hl.dvd_mul.mp h_c0wc with hlc₀ | hlwc
          · have hlc : l ∣ c := hlc₀.trans ⟨g_cd, by linarith⟩
            have hd_term : l ∣ d * d₀ * primePowerCofactorSum c :=
              (Nat.dvd_add_iff_right (hlc₀.trans (dvd_mul_of_dvd_left (dvd_mul_left c₀ c) _))).mpr hB_nat
            have hnot_d : ¬ l ∣ d := fun hld ↦
              hl.not_dvd_one (hcop_c₀d.gcd_eq_one ▸ Nat.dvd_gcd hlc₀ hld)
            have hnot_dd₀ : ¬ l ∣ d * d₀ := fun hdd₀ ↦ by
              rcases hl.dvd_mul.mp hdd₀ with h | h
              · exact hnot_d h
              · exact hnot_d (h.trans ⟨g_cd, by linarith⟩)
            have hlwc : l ∣ primePowerCofactorSum c :=
              (hl.dvd_mul.mp hd_term).resolve_left hnot_dd₀
            exact hl.not_dvd_one ((coprime_self_primePowerCofactorSum hc1).gcd_eq_one ▸
              Nat.dvd_gcd hlc hlwc)
          · have hnot_c : ¬ l ∣ c := fun hlc ↦
              hl.not_dvd_one ((coprime_self_primePowerCofactorSum hc1).gcd_eq_one ▸
                Nat.dvd_gcd hlc hlwc)
            have hnot_c₀ : ¬ l ∣ c₀ := fun hlc₀ ↦ hnot_c (hlc₀.trans ⟨g_cd, by linarith⟩)
            have hdd₀ : l ∣ d * d₀ := (hl.dvd_mul.mp hC_nat).resolve_left hnot_c
            have hld : l ∣ d := by
              rcases hl.dvd_mul.mp hdd₀ with h | h
              · exact h
              · exact h.trans ⟨g_cd, by linarith⟩
            have hnot_wd : ¬ l ∣ primePowerCofactorSum d := fun hw ↦
              hl.not_dvd_one ((coprime_self_primePowerCofactorSum hd1).gcd_eq_one ▸
                Nat.dvd_gcd hld hw)
            have hc_term : l ∣ c * c₀ * primePowerCofactorSum d :=
              (Nat.dvd_add_iff_left (hlwc.trans (dvd_mul_left _ _))).mpr hB_nat
            rcases hl.dvd_mul.mp ((hl.dvd_mul.mp hc_term).resolve_right hnot_wd) with h1 | h2
            · exact hnot_c h1
            · exact hnot_c₀ h2
        · have hnot_d : ¬ l ∣ d := fun hld ↦
            hl.not_dvd_one ((coprime_self_primePowerCofactorSum hd1).gcd_eq_one ▸
              Nat.dvd_gcd hld hlwd)
          have hnot_dd₀ : ¬ l ∣ d * d₀ := fun hdd₀ ↦ by
            rcases hl.dvd_mul.mp hdd₀ with h | h
            · exact hnot_d h
            · exact hnot_d (h.trans ⟨g_cd, by linarith⟩)
          have hlc : l ∣ c := (hl.dvd_mul.mp hC_nat).resolve_right hnot_dd₀
          have hnot_wc : ¬ l ∣ primePowerCofactorSum c := fun hw ↦
            hl.not_dvd_one ((coprime_self_primePowerCofactorSum hc1).gcd_eq_one ▸
              Nat.dvd_gcd hlc hw)
          have hd_term : l ∣ d * d₀ * primePowerCofactorSum c :=
            (Nat.dvd_add_iff_right (hlwd.trans (dvd_mul_left _ _))).mpr hB_nat
          exact hnot_wc ((hl.dvd_mul.mp hd_term).resolve_left hnot_dd₀)
      have hsize_Q1 : ∀ r : ℕ, r.Prime → Y ^ expAR < r → r ≤ Y ^ (2187 * expAR) →
          A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁ ≠ 0 →
            ((A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁).natAbs : ℝ) ≤ (Y : ℝ) ^ expMR := by
        intro r _ _ hr_le _
        have hid : (((r * primePowerCofactorSum c + c : ℕ) : ℤ)) *
            (((c₀ * primePowerCofactorSum d * r + d * d₀ : ℕ) : ℤ)) =
            A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁ := by
          dsimp [A₁, B₁, C₁]; ring
        have hc₀_le : c₀ ≤ Y ^ (expBE + expBT) := (Nat.div_le_self c g_cd).trans hc_le
        have hd₀_le : d₀ ≤ Y ^ (expBE + expBT) := (Nat.div_le_self d g_cd).trans hd_le
        have h1 : (A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁).natAbs =
            (r * primePowerCofactorSum c + c) * (c₀ * primePowerCofactorSum d * r + d * d₀) := by
          simp only [← hid, Int.natAbs_mul, Int.natAbs_natCast]
        have hf1 : r * primePowerCofactorSum c + c ≤ Y ^ (expBR + 2 * (expBE + expBT) + 1) := by
          calc r * primePowerCofactorSum c + c
              ≤ Y ^ expBR * Y ^ (2 * (expBE + expBT)) + Y ^ (expBE + expBT) :=
                Nat.add_le_add (Nat.mul_le_mul hr_le hwc_le) hc_le
            _ ≤ 2 * Y ^ (expBR + 2 * (expBE + expBT)) := by
                rw [two_mul (Y ^ (expBR + 2 * (expBE + expBT)))]
                exact Nat.add_le_add
                  (le_of_eq (pow_add Y expBR (2 * (expBE + expBT))).symm)
                  (Nat.pow_le_pow_right hY_pos
                    (by decide : expBE + expBT ≤ expBR + 2 * (expBE + expBT)))
            _ ≤ Y ^ (expBR + 2 * (expBE + expBT) + 1) := by
                rw [pow_succ']; exact Nat.mul_le_mul_right _ hY2
        have hf2 : c₀ * primePowerCofactorSum d * r + d * d₀ ≤
            Y ^ (expBR + 3 * (expBE + expBT) + 1) := by
          have hm1 : c₀ * primePowerCofactorSum d * r ≤ Y ^ (expBR + 3 * (expBE + expBT)) := by
            calc c₀ * primePowerCofactorSum d * r
                ≤ Y ^ (expBE + expBT) * Y ^ (2 * (expBE + expBT)) * Y ^ expBR :=
                  Nat.mul_le_mul (Nat.mul_le_mul hc₀_le hwd_le) hr_le
              _ = Y ^ (expBR + 3 * (expBE + expBT)) := by
                  rw [← pow_add, ← pow_add]; rfl
          have hm2 : d * d₀ ≤ Y ^ (expBR + 3 * (expBE + expBT)) :=
            (Nat.mul_le_mul hd_le hd₀_le).trans (by
              rw [← pow_add]
              exact Nat.pow_le_pow_right hY_pos
                (by decide : (expBE + expBT) + (expBE + expBT) ≤ expBR + 3 * (expBE + expBT)))
          calc c₀ * primePowerCofactorSum d * r + d * d₀
              ≤ 2 * Y ^ (expBR + 3 * (expBE + expBT)) := by rw [two_mul]; exact Nat.add_le_add hm1 hm2
            _ ≤ Y ^ (expBR + 3 * (expBE + expBT) + 1) := by
                rw [pow_succ']; exact Nat.mul_le_mul_right _ hY2
        have htot : (r * primePowerCofactorSum c + c) *
            (c₀ * primePowerCofactorSum d * r + d * d₀) ≤ Y ^ expMR := by
          calc _ ≤ Y ^ (expBR + 2 * (expBE + expBT) + 1) * Y ^ (expBR + 3 * (expBE + expBT) + 1) :=
                Nat.mul_le_mul hf1 hf2
            _ = Y ^ ((expBR + 2 * (expBE + expBT) + 1) + (expBR + 3 * (expBE + expBT) + 1)) :=
                (pow_add _ _ _).symm
            _ ≤ Y ^ expMR := Nat.pow_le_pow_right hY_pos
                (by decide : (expBR + 2 * (expBE + expBT) + 1) + (expBR + 3 * (expBE + expBT) + 1) ≤ expMR)
        rw [h1]; exact_mod_cast htot
      have hsub_r : candR Y ⊆ (Finset.Icc 1 (Y ^ (2187 * expAR))).filter
          (fun r : ℕ ↦ r.Prime ∧ Y ^ expAR < r ∧ A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁ ≠ 0) := by
        intro r hr
        rcases mem_filter.mp hr with ⟨hrI, hr_pr, hr_gt⟩
        refine mem_filter.mpr ⟨hrI, hr_pr, hr_gt, ?_⟩
        have hid : (((r * primePowerCofactorSum c + c : ℕ) : ℤ)) *
            (((c₀ * primePowerCofactorSum d * r + d * d₀ : ℕ) : ℤ)) =
            A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁ := by
          dsimp [A₁, B₁, C₁]; ring
        rw [← hid]
        have hd_pos2 := Nat.mul_pos hd1 hd₀_pos
        exact mul_ne_zero
          (by exact_mod_cast (by omega : r * primePowerCofactorSum c + c ≠ 0))
          (by exact_mod_cast (by omega : c₀ * primePowerCofactorSum d * r + d * d₀ ≠ 0))
      calc ∑ rs ∈ (candR Y) ×ˢ (candR Y),
            (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) * v_val ((c, d), rs) ^ 3
          ≤ ∑ rs ∈ (candR Y) ×ˢ (candR Y),
              (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) *
                (tailWeight1 11 (rs.1 * primePowerCofactorSum c + c) *
                  tailWeight1 11 (rs.2 * primePowerCofactorSum d + d) *
                  tailWeight1 11 ((d : ℤ) * (rs.2 : ℤ) - (c : ℤ) * (rs.1 : ℤ)).natAbs) :=
            Finset.sum_le_sum fun rs _ ↦ by
              dsimp [v_val]
              rw [mul_pow, mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul
                (mul_le_mul (cube_tailTotientSq_le_tailWeight1 _)
                  (cube_tailTotientSq_le_tailWeight1 _)
                  (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) 3)
                  (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _)))
                (cube_tailTotientSq_le_tailWeight1 _)
                (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) 3)
                (mul_nonneg (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
                  (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _)))
        _ = ∑ r ∈ candR Y, (tailWeight1 11 (r * primePowerCofactorSum c + c) / (r : ℝ)) *
              ∑ s ∈ candR Y,
                (tailWeight1 11 (s * primePowerCofactorSum d + d) *
                  tailWeight1 11 ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs) / (s : ℝ) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ (801 * tailWeight1 11 g_cd) *
              ∑ r ∈ candR Y,
                (tailWeight1 11 (r * primePowerCofactorSum c + c) *
                  tailWeight1 11 (c₀ * primePowerCofactorSum d * r + d * d₀)) / (r : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun r hr ↦ ?_
            calc (tailWeight1 11 (r * primePowerCofactorSum c + c) / (r : ℝ)) *
                  ∑ s ∈ candR Y,
                    (tailWeight1 11 (s * primePowerCofactorSum d + d) *
                      tailWeight1 11 ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs) / (s : ℝ)
                ≤ (tailWeight1 11 (r * primePowerCofactorSum c + c) / (r : ℝ)) *
                    (801 * tailWeight1 11 g_cd *
                      tailWeight1 11 (c₀ * primePowerCofactorSum d * r + d * d₀)) :=
                  mul_le_mul_of_nonneg_left (hs_step r hr)
                    (div_nonneg (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
                      (Nat.cast_nonneg r))
              _ = (801 * tailWeight1 11 g_cd) *
                    ((tailWeight1 11 (r * primePowerCofactorSum c + c) *
                      tailWeight1 11 (c₀ * primePowerCofactorSum d * r + d * d₀)) / (r : ℝ)) := by ring
        _ ≤ (801 * tailWeight1 11 g_cd) * (tailWeight1 11 H_red * 801) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _)))
            calc ∑ r ∈ candR Y, _
                ≤ tailWeight1 11 H_red *
                    ∑ r ∈ candR Y,
                      tailWeight1 11 (A₁ * (r : ℤ) ^ 2 + B₁ * (r : ℤ) + C₁).natAbs / (r : ℝ) := by
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_r
              _ ≤ tailWeight1 11 H_red * 801 :=
                  mul_le_mul_of_nonneg_left
                    ((Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ ↦
                      div_nonneg (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
                        (Nat.cast_nonneg _)).trans
                      (sum_primes_tailWeight1_quad_le (θ := expThR) hY243 hYbR (by decide) (by decide) (by decide)
                        (by decide) (by decide) hY_tailMR hprim_Q1 hsize_Q1))
                    (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
        _ = (801 * 801 : ℝ) * tailWeight1 11 g_cd * tailWeight1 11 H_red := by ring
    -- Outer `(c, d)` sum for Global Factor 2
    have houterB : (∑ x ∈ idxB, w x * v_val x ^ 3) ≤
        (801 * 801 : ℝ) * ∑ cd ∈ pairsCD,
          (tailWeight1 11 (Nat.gcd cd.1 cd.2) *
            tailWeight1 11
              ((((cd.1 / Nat.gcd cd.1 cd.2 : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum cd.2 : ℤ) -
                ((cd.2 / Nat.gcd cd.1 cd.2 : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum cd.1 : ℤ)).natAbs)) /
            ((cd.1 : ℝ) * (cd.2 : ℝ)) := by
      dsimp [idxB]; rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_le_sum fun cd hcd ↦ ?_
      have hrew : (∑ rs ∈ (candR Y) ×ˢ (candR Y), w (cd, rs) * v_val (cd, rs) ^ 3) =
          (1 / ((cd.1 : ℝ) * (cd.2 : ℝ))) *
            ∑ rs ∈ (candR Y) ×ˢ (candR Y), (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) * v_val (cd, rs) ^ 3 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun rs _ ↦ by dsimp [w]; ring
      rw [hrew]
      set W : ℝ := tailWeight1 11 (Nat.gcd cd.1 cd.2) *
        tailWeight1 11
          ((((cd.1 / Nat.gcd cd.1 cd.2 : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum cd.2 : ℤ) -
            ((cd.2 / Nat.gcd cd.1 cd.2 : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum cd.1 : ℤ)).natAbs)
      have hB' : ∑ rs ∈ (candR Y) ×ˢ (candR Y),
          (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) * v_val (cd, rs) ^ 3 ≤ (801 * 801 : ℝ) * W :=
        (hinnerB cd hcd).trans_eq (mul_assoc (801 * 801 : ℝ) _ _)
      calc (1 / ((cd.1 : ℝ) * (cd.2 : ℝ))) *
            ∑ rs ∈ (candR Y) ×ˢ (candR Y), (1 / ((rs.1 : ℝ) * (rs.2 : ℝ))) * v_val (cd, rs) ^ 3
          ≤ (1 / ((cd.1 : ℝ) * (cd.2 : ℝ))) * ((801 * 801 : ℝ) * W) :=
            mul_le_mul_of_nonneg_left hB' (by positivity)
        _ = (801 * 801 : ℝ) * (W / ((cd.1 : ℝ) * (cd.2 : ℝ))) := by ring
    have hCD_one : (∑ cd ∈ pairsCD,
        (tailWeight1 11 (Nat.gcd cd.1 cd.2) *
          tailWeight1 11
            ((((cd.1 / Nat.gcd cd.1 cd.2 : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum cd.2 : ℤ) -
              ((cd.2 / Nat.gcd cd.1 cd.2 : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum cd.1 : ℤ)).natAbs)) /
          ((cd.1 : ℝ) * (cd.2 : ℝ))) ≤
        1 / 1000000 + (19 * 801 : ℝ) * ((1 / 8 : ℝ) * ((1101 / 100 : ℝ) * Real.log (Y : ℝ)) ^ 2) := by
      let prodET := (candE Y) ×ˢ (candT Y)
      have hinj2 : Set.InjOn (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ (p.1.1 * p.1.2, p.2.1 * p.2.2))
          ↑((prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2)) := by
        rintro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq heq
        dsimp at heq
        rcases mem_product.mp (mem_filter.mp hp).1 with ⟨hp1, hp2⟩
        rcases mem_product.mp (mem_filter.mp hq).1 with ⟨hq1, hq2⟩
        exact Prod.ext (injOn_candC Y hY2 hp1 hq1 (congrArg Prod.fst heq))
          (injOn_candC Y hY2 hp2 hq2 (congrArg Prod.snd heq))
      have himg2 : ((prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2)).image
          (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ (p.1.1 * p.1.2, p.2.1 * p.2.2)) = pairsCD := by
        ext ⟨c, d⟩
        simp only [pairsCD, candC, prodET, mem_image, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨e, t⟩, ⟨f, t'⟩⟩, ⟨⟨⟨he, ht⟩, ⟨hf, ht'⟩⟩, hne⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨⟨(e, t), ⟨he, ht⟩, rfl⟩, ⟨(f, t'), ⟨hf, ht'⟩, rfl⟩⟩, fun hcd ↦ hne ?_⟩
          exact injOn_candC Y hY2 (mem_product.mpr ⟨he, ht⟩) (mem_product.mpr ⟨hf, ht'⟩) hcd
        · rintro ⟨⟨⟨⟨e, t⟩, ⟨he, ht⟩, rfl⟩, ⟨⟨f, t'⟩, ⟨hf, ht'⟩, rfl⟩⟩, hne⟩
          exact ⟨((e, t), (f, t')),
            ⟨⟨⟨he, ht⟩, ⟨hf, ht'⟩⟩, fun hp ↦ by rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact hne rfl⟩,
            rfl⟩
      rw [← himg2, Finset.sum_image hinj2]
      let sameT := ((prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2)).filter (fun p ↦ p.1.2 = p.2.2)
      let diffT := ((prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2)).filter (fun p ↦ p.1.2 ≠ p.2.2)
      have hpartT : (prodET ×ˢ prodET).filter (fun p ↦ p.1 ≠ p.2) = sameT ∪ diffT := by
        ext p; simp only [sameT, diffT, mem_union, mem_filter]; tauto
      have hdisjT : Disjoint sameT diffT := by
        rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [hpartT, Finset.sum_union hdisjT]
      refine add_le_add ?_ ?_
      · -- `t = t'` (`e ≠ f`): `tailWeight1 * tailWeight1 ≤ Y ^ 2` and `1 / t^2 ≤ 1 / (Y^{12} * t)`
        have hsub_same : sameT ⊆ ((candE Y ×ˢ candE Y) ×ˢ candT Y).image
            (fun eft : (ℕ × ℕ) × ℕ ↦ ((eft.1.1, eft.2), (eft.1.2, eft.2))) := by
          rintro ⟨⟨e, t⟩, ⟨f, t'⟩⟩ hp
          rcases mem_filter.mp hp with ⟨hp0, htt'⟩
          dsimp at htt'; subst htt'
          rcases mem_product.mp (mem_filter.mp hp0).1 with ⟨het, hft⟩
          exact mem_image.mpr ⟨((e, f), t),
            mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp het).1, (mem_product.mp hft).1⟩,
              (mem_product.mp het).2⟩, rfl⟩
        have hpt_same : ∀ p ∈ sameT,
            (tailWeight1 11 (Nat.gcd (p.1.1 * p.1.2) (p.2.1 * p.2.2)) *
              tailWeight1 11
                ((((p.1.1 * p.1.2 / Nat.gcd (p.1.1 * p.1.2) (p.2.1 * p.2.2) : ℕ) : ℤ) ^ 2 *
                  (primePowerCofactorSum (p.2.1 * p.2.2) : ℤ) -
                  ((p.2.1 * p.2.2 / Nat.gcd (p.1.1 * p.1.2) (p.2.1 * p.2.2) : ℕ) : ℤ) ^ 2 *
                  (primePowerCofactorSum (p.1.1 * p.1.2) : ℤ)).natAbs)) /
              ((((p.1.1 * p.1.2 : ℕ) : ℝ)) * (((p.2.1 * p.2.2 : ℕ) : ℝ))) ≤
            (Y : ℝ) ^ 2 / (((p.1.1 : ℝ) * (p.2.1 : ℝ)) * ((p.1.2 : ℝ) ^ 2)) := by
          rintro ⟨⟨e, t⟩, ⟨f, t'⟩⟩ hp
          rcases mem_filter.mp hp with ⟨hp0, htt'⟩
          dsimp at htt'; subst htt'
          rcases mem_filter.mp hp0 with ⟨hpP, hne_p⟩
          rcases mem_product.mp hpP with ⟨het, hft⟩
          have hc_mem : e * t ∈ candC Y := mem_image.mpr ⟨(e, t), het, rfl⟩
          have hd_mem : f * t ∈ candC Y := mem_image.mpr ⟨(f, t), hft, rfl⟩
          have hc_ne_d : e * t ≠ f * t := fun heq ↦ hne_p (injOn_candC Y hY2 het hft heq)
          have hH1 : 1 ≤ (resultantH (e * t) (f * t)).natAbs :=
            Int.natAbs_pos.mpr (resultantH_ne_zero_of_ne (candC_props hY2 hc_mem).1
              (candC_props hY2 hd_mem).1 (candC_props hY2 hc_mem).2.2.2.2.2
              (candC_props hY2 hd_mem).2.2.2.2.2 hc_ne_d)
          let g := Nat.gcd (e * t) (f * t)
          have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (candC_props hY2 hc_mem).1
          have hg_le : (g : ℝ) ≤ (Y : ℝ) ^ expMH := by
            have h1 : g ≤ Y ^ (expBE + expBT) :=
              (Nat.le_of_dvd (candC_props hY2 hc_mem).1 (Nat.gcd_dvd_left _ _)).trans
                (candC_props hY2 hc_mem).2.2.1
            have h2 : Y ^ (expBE + expBT) ≤ Y ^ expMH :=
              Nat.pow_le_pow_right (by omega) (by decide : expBE + expBT ≤ expMH)
            exact_mod_cast h1.trans h2
          have hw_g : tailWeight1 11 g ≤ (Y : ℝ) :=
            (tailWeight1_11_le_twelve_pow g).trans
              (twelve_pow_card_primeFactors_le_of_threshold (by decide) hY_tailMH hg1 hg_le)
          have hred_dvd : ((((e * t / g : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum (f * t) : ℤ) -
              ((f * t / g : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum (e * t) : ℤ)).natAbs) ∣
              (resultantH (e * t) (f * t)).natAbs := by
            have hfac : resultantH (e * t) (f * t) = ((g ^ 2 : ℕ) : ℤ) *
                ((((e * t) / g : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum (f * t) : ℤ) -
                  (((f * t) / g : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum (e * t) : ℤ)) := by
              unfold resultantH
              have hcZ : ((e * t : ℕ) : ℤ) = (g : ℤ) * (((e * t) / g : ℕ) : ℤ) :=
                by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left (e * t) (f * t))).symm
              have hdZ : ((f * t : ℕ) : ℤ) = (g : ℤ) * (((f * t) / g : ℕ) : ℤ) :=
                by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right (e * t) (f * t))).symm
              rw [hcZ, hdZ]; push_cast; ring
            rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_left _ _
          have hw_H : tailWeight1 11
              ((((e * t / g : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum (f * t) : ℤ) -
                ((f * t / g : ℕ) : ℤ) ^ 2 * (primePowerCofactorSum (e * t) : ℤ)).natAbs) ≤ (Y : ℝ) :=
            (tailWeight1_le_of_dvd (by norm_num) (by omega) hred_dvd).trans
              ((tailWeight1_11_le_twelve_pow _).trans
                (twelve_pow_card_primeFactors_le_of_threshold (by decide) hY_tailMH hH1
                  (resultantH_size_le hY_num hc_mem hd_mem)))
          dsimp
          rw [Nat.cast_mul, Nat.cast_mul, show ((e : ℝ) * (t : ℝ)) * ((f : ℝ) * (t : ℝ)) =
            ((e : ℝ) * (f : ℝ)) * (t : ℝ) ^ 2 by ring, sq (Y : ℝ)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul hw_g hw_H (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
              (Nat.cast_nonneg Y))
            (by positivity)
        have hinj_ef : Set.InjOn
            (fun eft : (ℕ × ℕ) × ℕ ↦ ((eft.1.1, eft.2), (eft.1.2, eft.2)))
            ↑(((candE Y) ×ˢ (candE Y)) ×ˢ (candT Y)) := by
          rintro ⟨⟨e₁, f₁⟩, t₁⟩ _ ⟨⟨e₂, f₂⟩, t₂⟩ _ heq
          dsimp at heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, _⟩
          rfl
        calc ∑ p ∈ sameT, _
            ≤ ∑ p ∈ sameT, (Y : ℝ) ^ 2 / (((p.1.1 : ℝ) * (p.2.1 : ℝ)) * ((p.1.2 : ℝ) ^ 2)) :=
              Finset.sum_le_sum hpt_same
          _ ≤ ∑ p ∈ ((candE Y ×ˢ candE Y) ×ˢ candT Y).image
                (fun eft : (ℕ × ℕ) × ℕ ↦ ((eft.1.1, eft.2), (eft.1.2, eft.2))),
                (Y : ℝ) ^ 2 / (((p.1.1 : ℝ) * (p.2.1 : ℝ)) * ((p.1.2 : ℝ) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_same fun _ _ _ ↦ by positivity
          _ = (Y : ℝ) ^ 2 * (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) ^ 2 *
                (∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ^ 2) := by
              rw [Finset.sum_image hinj_ef, Finset.sum_product, Finset.sum_product,
                sq (∑ e ∈ candE Y, _), Finset.sum_mul_sum, mul_assoc]
              dsimp
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
          _ ≤ 1 / 1000000 := by
              have hE := sum_candE_inv_le hY2
              have hT2 : ∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 19 / (Y : ℝ) ^ 12 := by
                calc ∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ^ 2
                    ≤ ∑ t ∈ candT Y, (1 / (Y : ℝ) ^ 12) * ((1 : ℝ) / (t : ℝ)) :=
                      Finset.sum_le_sum fun t ht ↦ by
                        have ht_pos : (0 : ℝ) < (t : ℝ) := by
                          exact_mod_cast (candT_props ht).1.pos
                        have ht_gt : (Y : ℝ) ^ 12 ≤ (t : ℝ) := by
                          have := (candT_props ht).2.1; dsimp [expAT] at this; exact_mod_cast this.le
                        rw [sq, show (1 / (Y : ℝ) ^ 12) * ((1 : ℝ) / (t : ℝ)) =
                          1 / ((Y : ℝ) ^ 12 * (t : ℝ)) by ring]
                        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                          (mul_le_mul_of_nonneg_right ht_gt (Nat.cast_nonneg t))
                  _ = (1 / (Y : ℝ) ^ 12) * ∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) := (Finset.mul_sum _ _ _).symm
                  _ ≤ (1 / (Y : ℝ) ^ 12) * 19 :=
                      mul_le_mul_of_nonneg_left (sum_primes_inv_Ioc_le hY243 (by decide)) (by positivity)
                  _ = 19 / (Y : ℝ) ^ 12 := by ring
              have hE_sq : (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) ^ 2 ≤ (Y : ℝ) ^ 2 := by
                have hlogY_sqrt : Real.log (Y : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) := by
                  have hs_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr (by positivity)
                  have hl := Real.log_le_sub_one_of_pos hs_pos
                  have hsq : Real.log (Y : ℝ) = 2 * Real.log (Real.sqrt (Y : ℝ)) := by
                    conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg Y), Real.log_pow, Nat.cast_ofNat]
                  linarith
                have h1 : 1 + 11 * Real.log (Y : ℝ) ≤ (Y : ℝ) := by
                  have hs_ge : (200000 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
                    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200000)]
                    refine Real.sqrt_le_sqrt ?_
                    have hnum2 : (200000 : ℝ) ^ 2 ≤ 50000000000 := by norm_num
                    exact hnum2.trans (by exact_mod_cast hY_num)
                  have hsqY := Real.mul_self_sqrt (Nat.cast_nonneg Y)
                  nlinarith
                exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (hE.trans h1) 2
              calc (Y : ℝ) ^ 2 * (∑ e ∈ candE Y, (1 : ℝ) / (e : ℝ)) ^ 2 *
                    (∑ t ∈ candT Y, (1 : ℝ) / (t : ℝ) ^ 2)
                  ≤ (Y : ℝ) ^ 2 * (Y : ℝ) ^ 2 * (19 / (Y : ℝ) ^ 12) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hE_sq (sq_nonneg _)) hT2
                      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
                _ = 19 / (Y : ℝ) ^ 8 := by field_simp [hYR_pos.ne']
                _ ≤ 1 / 1000000 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
                    have hpow8 : (50000000000 : ℝ) ^ 8 ≤ (Y : ℝ) ^ 8 :=
                      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hY_num) 8
                    linarith [show (19 : ℝ) * 1000000 ≤ (50000000000 : ℝ) ^ 8 by norm_num]
      · -- `t ≠ t'`: `Nat.gcd (e * t) (f * t') = Nat.gcd e f` and `H_red = Q_A(t)`!
        have hsub_diff : diffT ⊆ (prodET ×ˢ prodET).filter (fun p ↦ p.1.2 ≠ p.2.2) :=
          fun p hp ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
        calc ∑ p ∈ diffT, _
            ≤ ∑ p ∈ (prodET ×ˢ prodET).filter (fun p ↦ p.1.2 ≠ p.2.2),
                (tailWeight1 11 (Nat.gcd (p.1.1 * p.1.2) (p.2.1 * p.2.2)) *
                  tailWeight1 11
                    ((((p.1.1 * p.1.2 / Nat.gcd (p.1.1 * p.1.2) (p.2.1 * p.2.2) : ℕ) : ℤ) ^ 2 *
                      (primePowerCofactorSum (p.2.1 * p.2.2) : ℤ) -
                      ((p.2.1 * p.2.2 / Nat.gcd (p.1.1 * p.1.2) (p.2.1 * p.2.2) : ℕ) : ℤ) ^ 2 *
                      (primePowerCofactorSum (p.1.1 * p.1.2) : ℤ)).natAbs)) /
                  ((((p.1.1 * p.1.2 : ℕ) : ℝ)) * (((p.2.1 * p.2.2 : ℕ) : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_diff fun _ _ _ ↦
                div_nonneg (mul_nonneg (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
                  (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))) (by positivity)
          _ = ∑ e ∈ candE Y, ∑ f ∈ candE Y, (1 / ((e : ℝ) * (f : ℝ))) *
                ∑ t' ∈ candT Y, ((1 : ℝ) / (t' : ℝ)) *
                  ∑ t ∈ (candT Y).erase t',
                    (tailWeight1 11 (Nat.gcd (e * t) (f * t')) *
                      tailWeight1 11
                        ((((e * t / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
                          (primePowerCofactorSum (f * t') : ℤ) -
                          ((f * t' / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
                          (primePowerCofactorSum (e * t) : ℤ)).natAbs)) / (t : ℝ) := by
              dsimp [prodET]
              rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              simp_rw [Finset.sum_product]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t' _ ↦ ?_
              rw [← Finset.sum_filter]
              have her : (candT Y).filter (fun t ↦ t ≠ t') = (candT Y).erase t' := by
                ext t; simp only [mem_filter, mem_erase, ne_eq, and_comm]
              rw [her, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              set W := tailWeight1 11 (Nat.gcd (e * t) (f * t')) *
                tailWeight1 11
                  ((((e * t / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
                    (primePowerCofactorSum (f * t') : ℤ) -
                    ((f * t' / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
                    (primePowerCofactorSum (e * t) : ℤ)).natAbs)
              rw [Nat.cast_mul, Nat.cast_mul]; ring
          _ ≤ ∑ e ∈ candE Y, ∑ f ∈ candE Y,
                (tailWeight1 11 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ))) * (19 * 801) := by
              refine Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ ?_
              rw [show (tailWeight1 11 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ))) * (19 * 801) =
                (1 / ((e : ℝ) * (f : ℝ))) * ((19 * 801) * tailWeight1 11 (Nat.gcd e f)) by ring]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have ht'_sum : ∀ t' ∈ candT Y,
                  (∑ t ∈ (candT Y).erase t',
                    (tailWeight1 11 (Nat.gcd (e * t) (f * t')) *
                      tailWeight1 11
                        ((((e * t / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
                          (primePowerCofactorSum (f * t') : ℤ) -
                          ((f * t' / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
                          (primePowerCofactorSum (e * t) : ℤ)).natAbs)) / (t : ℝ)) ≤
                  801 * tailWeight1 11 (Nat.gcd e f) := by
                intro t' ht'
                rcases quadT_factor_and_prim hY_num he hf ht' with ⟨hprim_q, hfac_q⟩
                let g_ef := Nat.gcd e f
                let e₀ := e / g_ef
                let f₀ := f / g_ef
                let A_q : ℤ := (e₀ : ℤ) ^ 2 * ((t' * primePowerCofactorSum f + f : ℕ) : ℤ)
                let B_q : ℤ := -((f₀ : ℤ) ^ 2 * (t' : ℤ) ^ 2 * (primePowerCofactorSum e : ℤ))
                let C_q : ℤ := -((e : ℤ) * (f₀ : ℤ) ^ 2 * (t' : ℤ) ^ 2)
                have hg_ne0 : g_ef ≠ 0 :=
                  (Nat.gcd_pos_of_pos_left f (candE_props he).1).ne'
                have hpt_t : ∀ t ∈ (candT Y).erase t',
                    (tailWeight1 11 (Nat.gcd (e * t) (f * t')) *
                      tailWeight1 11
                        ((((e * t / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
                          (primePowerCofactorSum (f * t') : ℤ) -
                          ((f * t' / Nat.gcd (e * t) (f * t') : ℕ) : ℤ) ^ 2 *
                          (primePowerCofactorSum (e * t) : ℤ)).natAbs)) / (t : ℝ) =
                    tailWeight1 11 g_ef *
                      (tailWeight1 11 (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs / (t : ℝ)) := by
                  intro t ht_e
                  rcases mem_erase.mp ht_e with ⟨hne_t, ht⟩
                  rcases hfac_q t ht hne_t with ⟨_, hgcd_eq, hred_eq, _, _⟩
                  rw [hred_eq, hgcd_eq, mul_div_assoc]
                have hsub_quad : (candT Y).erase t' ⊆
                    (Finset.Icc 1 (Y ^ (2187 * expAT))).filter
                      (fun t : ℕ ↦ t.Prime ∧ Y ^ expAT < t ∧
                        A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q ≠ 0) := by
                  intro t ht_e
                  rcases mem_erase.mp ht_e with ⟨hne_t, ht⟩
                  rcases mem_filter.mp ht with ⟨htI, ht_pr, ht_gt⟩
                  exact mem_filter.mpr ⟨htI, ht_pr, ht_gt, (hfac_q t ht hne_t).2.2.2.1⟩
                have hquad801 := sum_primes_tailWeight1_quad_le (Y := Y) (a := expAT)
                  (θ := expThT) (M := expMH) (A := A_q) (B := B_q) (C := C_q)
                  hY243 hYbT (by decide) (by decide) (by decide) (by decide) (by decide)
                  hY_tailMH hprim_q (fun t ht_pr ht_gt ht_le _ ↦ by
                    by_cases hteq : t = t'
                    · subst hteq
                      have hc_mem : e * t ∈ candC Y :=
                        mem_image.mpr ⟨(e, t), mem_product.mpr ⟨he, ht'⟩, rfl⟩
                      have hd_mem : f * t ∈ candC Y :=
                        mem_image.mpr ⟨(f, t), mem_product.mpr ⟨hf, ht'⟩, rfl⟩
                      have hH_same : resultantH (e * t) (f * t) =
                          ((g_ef ^ 2 : ℕ) : ℤ) * (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q) := by
                        have ht_not_e : ¬ t ∣ e := fun hd ↦ by
                          have := Nat.le_of_dvd (candE_props he).1 hd
                          have := (candE_props he).2.2.1
                          have : Y ^ expBE < Y ^ expAT := Nat.pow_lt_pow_right (by omega) (by decide)
                          omega
                        have ht_not_f : ¬ t ∣ f := fun hd ↦ by
                          have := Nat.le_of_dvd (candE_props hf).1 hd
                          have := (candE_props hf).2.2.1
                          have : Y ^ expBE < Y ^ expAT := Nat.pow_lt_pow_right (by omega) (by decide)
                          omega
                        dsimp [resultantH, A_q, B_q, C_q]
                        rw [primePowerCofactorSum_mul_prime (candE_props he).1 ht_pr ht_not_e,
                          primePowerCofactorSum_mul_prime (candE_props hf).1 ht_pr ht_not_f]
                        have heZ : (e : ℤ) = (g_ef : ℤ) * (e₀ : ℤ) :=
                          by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left e f)).symm
                        have hfZ : (f : ℤ) = (g_ef : ℤ) * (f₀ : ℤ) :=
                          by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right e f)).symm
                        push_cast; rw [heZ, hfZ]; ring
                      have h1 : (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs ≤
                          (resultantH (e * t) (f * t)).natAbs := by
                        rw [hH_same, Int.natAbs_mul, Int.natAbs_natCast]
                        exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero hg_ne0) 2)
                      exact (by exact_mod_cast h1 : _ ≤ ((resultantH (e * t) (f * t)).natAbs : ℝ)).trans
                        (resultantH_size_le hY_num hc_mem hd_mem)
                    · exact (hfac_q t (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht_pr.one_le, ht_le⟩,
                        ht_pr, ht_gt⟩) hteq).2.2.2.2)
                calc ∑ t ∈ (candT Y).erase t', _
                    = tailWeight1 11 g_ef *
                        ∑ t ∈ (candT Y).erase t',
                          tailWeight1 11 (A_q * (t : ℤ) ^ 2 + B_q * (t : ℤ) + C_q).natAbs / (t : ℝ) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hpt_t
                  _ ≤ tailWeight1 11 g_ef * 801 :=
                      mul_le_mul_of_nonneg_left
                        ((Finset.sum_le_sum_of_subset_of_nonneg hsub_quad fun _ _ _ ↦
                          div_nonneg (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _))
                            (Nat.cast_nonneg _)).trans hquad801)
                        (zero_le_one.trans (one_le_tailWeight1 (by norm_num) g_ef))
                  _ = 801 * tailWeight1 11 g_ef := mul_comm _ _
              calc ∑ t' ∈ candT Y, ((1 : ℝ) / (t' : ℝ)) * _
                  ≤ ∑ t' ∈ candT Y, ((1 : ℝ) / (t' : ℝ)) * (801 * tailWeight1 11 (Nat.gcd e f)) :=
                    Finset.sum_le_sum fun t' ht' ↦
                      mul_le_mul_of_nonneg_left (ht'_sum t' ht') (by positivity)
                _ = (∑ t' ∈ candT Y, (1 : ℝ) / (t' : ℝ)) * (801 * tailWeight1 11 (Nat.gcd e f)) :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ 19 * (801 * tailWeight1 11 (Nat.gcd e f)) :=
                    mul_le_mul_of_nonneg_right (sum_primes_inv_Ioc_le hY243 (by decide))
                      (mul_nonneg (by norm_num)
                        (zero_le_one.trans (one_le_tailWeight1 (by norm_num) _)))
                _ = (19 * 801) * tailWeight1 11 (Nat.gcd e f) := by ring
          _ ≤ (19 * 801 : ℝ) * ((1 / 8 : ℝ) * ((1101 / 100 : ℝ) * Real.log (Y : ℝ)) ^ 2) := by
              simp_rw [← Finset.sum_mul]
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hsubE : candE Y ⊆ (Finset.Icc 1 (Y ^ expBE)).filter (fun e ↦ e % 4 = 2) :=
                fun e he ↦ mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.2.1⟩
              exact (sum_evenModFour_gcd_tailWeight1_le
                (Nat.one_le_pow _ _ (by omega)) hsubE).trans
                (mul_le_mul_of_nonneg_left h3_add_11 (by norm_num))
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (Y : ℝ)) ^ 2 := by nlinarith
    nlinarith
  -- Combine Global Factor 1 and Global Factor 2 via `cubic_holder_le`
  have hholder := cubic_holder_le idxB w u_val v_val
    (fun _ _ ↦ by dsimp [w]; positivity)
    (fun _ _ ↦ by dsimp [u_val]; split_ifs <;> positivity)
    (fun _ _ ↦ by
      dsimp [v_val]
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
  have hA_nn : 0 ≤ ∑ x ∈ idxB, w x * u_val x * Real.sqrt (u_val x) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (mul_nonneg (by dsimp [w]; positivity) (by dsimp [u_val]; split_ifs <;> positivity))
      (Real.sqrt_nonneg _)
  have hB_nn : 0 ≤ ∑ x ∈ idxB, w x * v_val x ^ 3 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by dsimp [w]; positivity)
      (pow_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)) 3)
  have hcube_le : (∑ x ∈ idxB, w x * u_val x * v_val x) ^ 3 ≤
      (324000000000 * (Real.log (Y : ℝ)) ^ 2) ^ 3 := by
    calc (∑ x ∈ idxB, w x * u_val x * v_val x) ^ 3
        ≤ (∑ x ∈ idxB, w x * u_val x * Real.sqrt (u_val x)) ^ 2 *
            (∑ x ∈ idxB, w x * v_val x ^ 3) := hholder
      _ ≤ (476000000000 * (Real.log (Y : ℝ)) ^ 2) ^ 2 *
            (149000000000 * (Real.log (Y : ℝ)) ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ hA_nn hFactorA 2) hFactorB hB_nn (sq_nonneg _)
      _ = ((476000000000 : ℝ) ^ 2 * 149000000000) * (Real.log (Y : ℝ)) ^ 6 := by ring
      _ ≤ ((324000000000 : ℝ) ^ 3) * (Real.log (Y : ℝ)) ^ 6 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (324000000000 * (Real.log (Y : ℝ)) ^ 2) ^ 3 := by ring
  have hidx_le : (∑ x ∈ idxB, w x * u_val x * v_val x) ≤
      324000000000 * (Real.log (Y : ℝ)) ^ 2 := by
    by_contra hgt; push Not at hgt
    have : (324000000000 * (Real.log (Y : ℝ)) ^ 2) ^ 3 <
        (∑ x ∈ idxB, w x * u_val x * v_val x) ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  exact hsum_le_idx.trans hidx_le

end TruthMines.Results.ErdosPrimePowerCofactorValues
