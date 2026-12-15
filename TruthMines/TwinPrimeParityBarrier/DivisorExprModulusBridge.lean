module

public import Mathlib.Algebra.Squarefree.Basic
public import TruthMines.TwinPrimeParityBarrier.GrowingMultiBandScaleBridge

/-!
# Exact Correspondence Between `DivisorExpr` Bilinear Forms and Finite Squarefree CRT Averages

To compare arbitrary prime-blind divisor expressions `(EF, EU, EV : DivisorExpr k)` under combined
modulus budgets without coordinate-symmetry assumptions, this module establishes the exact identity
between the asymptotic sieve forms (`ordinaryBilinearForm`, `tiltedOrdinaryForm`, and
`primeErasedScoreForm`) and finite residue-class averages modulo any squarefree integer `M ≥ 1`
coprime to the presieving wheel `W`:

1. **Canonical Combined Modulus (`DivisorExpr.combinedModulus`) & Residue Periodicity
   (`eval_mod_eq_of_dvd`)**:
   Defines `E.combinedModulus := E.supp.lcm tupleLcm`, tracks its divisibility under constants,
   linear combinations, and coordinatewise-LCM products, and proves `E.eval h (n % M) = E.eval h n`
   whenever `E.combinedModulus ∣ M`.
2. **Exact Ordinary Form Correspondence (`mul_ordinaryCrtDensity_eq_mod_avg`,
   `mul_ordinaryBilinearForm_eq_mod_avg`, `mul_tiltedOrdinaryForm_eq_mod_avg`)**:
   Whenever `1 ≤ W`, `1 ≤ M`, `Nat.Coprime W M`, and `EF, EU, EV` have combined moduli dividing `M`,
   $$(W : \mathbb{R}) \cdot \mathrm{tiltedOrdinaryForm}\ u\ w\ W\ b_0\ h\ EF\ EU\ EV
     = \frac{1}{M} \sum_{r = 0}^{M - 1} D_{u, w}\bigl(F(r), F(r) - U(r), V(r)\bigr).$$
3. **Exact Squarefree Unit-CRT Prime Score Correspondence (`primeErasedDensity_eq_unitMod_avg`,
   `primeErasedBilinearForm_eq_unitMod_avg`, `primeErasedScoreForm_eq_unitMod_avg`)**:
   Whenever `(W, b₀)` is wheel-admissible (`∀ i, Nat.Coprime W (b₀ + h i)`), `Squarefree M`,
   `Nat.Coprime W M`, and `EF.combinedModulus ∣ M`, `EU.combinedModulus ∣ M`,
   $$\mathrm{primeErasedScoreForm}\ W\ b_0\ h\ i_0\ EF\ EU
     = \frac{1}{\varphi(M)} \sum_{\substack{0 \le r < M \\ \gcd(M, r + h_{i_0}) = 1}}
       \bigl(2 F(r) U(r) - U(r)^2\bigr),$$
   identifying erased prime-shift expectations with unit-CRT averages directly on `DivisorExpr k`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Canonical `DivisorExpr.combinedModulus` and Residue Periodicity -/

namespace DivisorExpr

/-- Canonical combined CRT modulus `lcm_{d ∈ E.supp} (tupleLcm d)` of a divisor expression. -/
def combinedModulus {k : ℕ} (E : DivisorExpr k) : ℕ :=
  E.supp.lcm tupleLcm

lemma tupleLcm_dvd_combinedModulus {k : ℕ} {E : DivisorExpr k} {d : Fin k → ℕ}
    (hd : d ∈ E.supp) : tupleLcm d ∣ E.combinedModulus :=
  Finset.dvd_lcm hd

lemma combinedModulus_dvd {k : ℕ} {E : DivisorExpr k} {M : ℕ}
    (h : ∀ d ∈ E.supp, tupleLcm d ∣ M) : E.combinedModulus ∣ M :=
  Finset.lcm_dvd h

lemma combinedModulus_pos {k : ℕ} {E : DivisorExpr k}
    (hpos : ∀ d ∈ E.supp, ∀ i : Fin k, 1 ≤ d i) : 1 ≤ E.combinedModulus := by
  unfold combinedModulus
  suffices h : ∀ S : Finset (Fin k → ℕ), (∀ d ∈ S, ∀ i : Fin k, 1 ≤ d i) →
      1 ≤ S.lcm tupleLcm from h E.supp hpos
  intro S
  refine Finset.induction_on S (by intro _; simp) ?_
  intro a s _ ih hs
  rw [Finset.lcm_insert]
  have ha1 : 1 ≤ tupleLcm a := tupleLcm_pos a (hs a (Finset.mem_insert_self a s))
  have hs1 : 1 ≤ s.lcm tupleLcm := ih fun d hd => hs d (Finset.mem_insert_of_mem hd)
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

lemma combinedModulus_const {k : ℕ} (c : ℝ) :
    (const (k := k) c).combinedModulus = 1 := by
  unfold combinedModulus const
  simp [tupleLcm_constTuple]

lemma combinedModulus_linComb_dvd {k : ℕ} (a b : ℝ) (E₁ E₂ : DivisorExpr k) :
    (linComb a b E₁ E₂).combinedModulus ∣ Nat.lcm E₁.combinedModulus E₂.combinedModulus := by
  refine combinedModulus_dvd fun d hd => ?_
  rcases Finset.mem_union.mp hd with hd1 | hd2
  · exact dvd_trans (tupleLcm_dvd_combinedModulus hd1) (Nat.dvd_lcm_left _ _)
  · exact dvd_trans (tupleLcm_dvd_combinedModulus hd2) (Nat.dvd_lcm_right _ _)

lemma combinedModulus_mul_dvd {k : ℕ} (E₁ E₂ : DivisorExpr k) :
    (mul E₁ E₂).combinedModulus ∣ E₁.combinedModulus * E₂.combinedModulus := by
  refine combinedModulus_dvd fun m hm => ?_
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  exact dvd_trans (tupleLcm_lcmTuple_dvd_mul p.1 p.2)
    (Nat.mul_dvd_mul (tupleLcm_dvd_combinedModulus hp1) (tupleLcm_dvd_combinedModulus hp2))

lemma combinedModulus_mul_dvd_lcm {k : ℕ} (E₁ E₂ : DivisorExpr k) :
    (mul E₁ E₂).combinedModulus ∣ Nat.lcm E₁.combinedModulus E₂.combinedModulus := by
  refine combinedModulus_dvd fun m hm => ?_
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  refine tupleLcm_dvd _ fun i => ?_
  exact Nat.lcm_dvd
    (dvd_trans (dvd_tupleLcm p.1 i)
      (dvd_trans (tupleLcm_dvd_combinedModulus hp1) (Nat.dvd_lcm_left _ _)))
    (dvd_trans (dvd_tupleLcm p.2 i)
      (dvd_trans (tupleLcm_dvd_combinedModulus hp2) (Nat.dvd_lcm_right _ _)))

/-- Exact periodicity of `E.eval h` modulo any multiple `M` of `E.combinedModulus`. -/
theorem eval_mod_eq_of_dvd {k M : ℕ} (h : Fin k → ℕ) (E : DivisorExpr k)
    (hdvd : E.combinedModulus ∣ M) (n : ℕ) :
    E.eval h (n % M) = E.eval h n := by
  unfold eval tupleDivisorSum
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdM : ∀ i : Fin k, d i ∣ M := fun i =>
    dvd_trans (dvd_tupleLcm d i) (dvd_trans (tupleLcm_dvd_combinedModulus hd) hdvd)
  have hiff : (∀ i : Fin k, d i ∣ (n % M + h i)) ↔ (∀ i : Fin k, d i ∣ (n + h i)) := by
    refine ⟨fun h1 i => ?_, fun h2 i => ?_⟩
    · have hsplit : n + h i = M * (n / M) + (n % M + h i) := by
        have := Nat.div_add_mod n M; omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left (hdM i) (n / M)) (h1 i)
    · have hsplit : M * (n / M) + (n % M + h i) = n + h i := by
        have := Nat.div_add_mod n M; omega
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (hdM i) (n / M))).mp (hsplit ▸ h2 i)
  by_cases hc : ∀ i : Fin k, d i ∣ (n + h i)
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hc))), (ite_eq_left_of_eq_true _ _ (eq_true hc))]
  · rw [(ite_eq_right_of_eq_false _ _ (eq_false (fun h1 => hc (hiff.mp h1)))), (ite_eq_right_of_eq_false _ _ (eq_false hc))]

end DivisorExpr

/-! ### Part 2: Exact Ordinary CRT Form Correspondence Modulo `M` -/

private lemma card_range_dvd_tuple_le_one {k : ℕ} (h m : Fin k → ℕ) :
    ((Finset.range (tupleLcm m)).filter (fun s => ∀ i : Fin k, m i ∣ (s + h i))).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  suffices hsym : ∀ x y : ℕ, x ≤ y → y < tupleLcm m →
      (∀ i, m i ∣ (x + h i)) → (∀ i, m i ∣ (y + h i)) → x = y by
    rcases le_total a b with hle | hle
    · exact hsym a b hle hb.1 ha.2 hb.2
    · exact (hsym b a hle ha.1 hb.2 ha.2).symm
  intro x y hxy hy hx_d hy_d
  have hdvd : tupleLcm m ∣ (y - x) := by
    refine tupleLcm_dvd m fun i => ?_
    have hsub : (y + h i) - (x + h i) = y - x := by omega
    rw [← hsub]
    exact Nat.dvd_sub (hy_d i) (hx_d i)
  have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- For any tuple `m` with `∀ i, 1 ≤ m i` and `tupleLcm m ∣ M` (`Nat.Coprime W M`),
`W * ordinaryCrtDensity W b₀ h m` equals the exact fraction of `r ∈ range M` satisfying
`∀ i, m i ∣ (r + h i)`. -/
theorem mul_ordinaryCrtDensity_eq_mod_avg
    {k W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) (hcopWM : Nat.Coprime W M)
    (b₀ : ℕ) (h m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i) (hLM : tupleLcm m ∣ M) :
    (W : ℝ) * ordinaryCrtDensity W b₀ h m =
      (((Finset.range M).filter (fun r => ∀ i : Fin k, m i ∣ (r + h i))).card : ℝ) / (M : ℝ) := by
  let L := tupleLcm m
  have hL1 : 1 ≤ L := tupleLcm_pos m hm
  let Q := M / L
  have hLQ_eq : L * Q = M := Nat.mul_div_cancel' hLM
  have hWL : Nat.Coprime W L := hcopWM.coprime_dvd_right hLM
  let SL := (Finset.range L).filter (fun s => ∀ i : Fin k, m i ∣ (s + h i))
  let SM := (Finset.range M).filter (fun r => ∀ i : Fin k, m i ∣ (r + h i))
  have hbij : SM.card = Q * SL.card := by
    rw [← Finset.card_range Q, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ => L * p.1 + p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hq, hs⟩
      have hq_lt : p.1 < Q := Finset.mem_range.mp hq
      rcases Finset.mem_filter.mp hs with ⟨hs_r, hs_d⟩
      have hs_lt : p.2 < L := Finset.mem_range.mp hs_r
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun i => ?_⟩
      · have : L * (p.1 + 1) ≤ L * Q := Nat.mul_le_mul_left L (by omega)
        rw [Nat.mul_add, Nat.mul_one, hLQ_eq] at this
        omega
      · have hmiL : m i ∣ L := dvd_tupleLcm m i
        have hrew : L * p.1 + p.2 + h i = L * p.1 + (p.2 + h i) := by omega
        rw [hrew]
        exact dvd_add (dvd_mul_of_dvd_left hmiL p.1) (hs_d i)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hs₁ : p₁.2 < L := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).1
      have hs₂ : p₂.2 < L := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).1
      have hmod : (L * p₁.1 + p₁.2) % L = (L * p₂.1 + p₂.2) % L := congrArg (· % L) heq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hs₂] at hmod
      have hq_eq : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left hL1 (by omega)
      exact Prod.ext hq_eq hmod
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_r, hr_d⟩
      have hr_lt : r < M := Finset.mem_range.mp hr_r
      refine ⟨(r / L, r % L), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
        Nat.div_add_mod r L⟩
      · exact Nat.div_lt_of_lt_mul (by rwa [hLQ_eq])
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hL1), fun i => ?_⟩
        have hmiL : m i ∣ L := dvd_tupleLcm m i
        have hsplit : L * (r / L) + (r % L + h i) = r + h i := by
          have := Nat.div_add_mod r L; omega
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hmiL (r / L))).mp (hsplit ▸ hr_d i)
  unfold ordinaryCrtDensity
  change (W : ℝ) * (if (crtResidues W b₀ h m).Nonempty then 1 / ((W * L : ℕ) : ℝ) else 0) =
    (SM.card : ℝ) / (M : ℝ)
  by_cases hSL : SL.Nonempty
  · have hSL_card : SL.card = 1 :=
      le_antisymm (card_range_dvd_tuple_le_one h m) (Finset.card_pos.mpr hSL)
    rcases hSL with ⟨s₀, hs₀⟩
    rcases Finset.mem_filter.mp hs₀ with ⟨hs₀_r, hs₀_d⟩
    have hs₀_lt : s₀ < L := Finset.mem_range.mp hs₀_r
    rcases Nat.chineseRemainder hWL b₀ s₀ with ⟨z, hzW, hzL⟩
    have hWL_pos : 1 ≤ W * L := Nat.mul_pos hW hL1
    let x := z % (W * L)
    have hx_mem : x ∈ crtResidues W b₀ h m := by
      simp only [crtResidues, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt z hWL_pos, ?_, fun i => ?_⟩
      · dsimp [x]
        rw [Nat.mod_mod_of_dvd z (dvd_mul_right W L)]
        exact hzW
      · have hxL : x % L = s₀ := by
          dsimp [x]
          rw [Nat.mod_mod_of_dvd z (dvd_mul_left L W)]
          rw [hzL, Nat.mod_eq_of_lt hs₀_lt]
        have hmiL : m i ∣ L := dvd_tupleLcm m i
        have hsplit : x + h i = L * (x / L) + (s₀ + h i) := by
          have := Nat.div_add_mod x L; omega
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_left hmiL (x / L)) (hs₀_d i)
    have hcrt_ne : (crtResidues W b₀ h m).Nonempty := ⟨x, hx_mem⟩
    rw [(ite_eq_left_of_eq_true _ _ (eq_true hcrt_ne)), hbij, hSL_card, mul_one, ← hLQ_eq]
    have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast (show W ≠ 0 by omega)
    have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    have hM_pos : 1 ≤ L * Q := hLQ_eq ▸ hM
    have hQ0 : (Q : ℝ) ≠ 0 := by
      have : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hM_pos; omega
      exact_mod_cast this
    push_cast
    field_simp [hW0, hL0, hQ0]
  · have hSL0 : SL.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSL)
    have hncrt : ¬ (crtResidues W b₀ h m).Nonempty := by
      rintro ⟨x, hx⟩
      rcases Finset.mem_filter.mp hx with ⟨_, _, hxd⟩
      refine hSL ⟨x % L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hL1), fun i => ?_⟩⟩
      have hmiL : m i ∣ L := dvd_tupleLcm m i
      have hsplit : L * (x / L) + (x % L + h i) = x + h i := by
        have := Nat.div_add_mod x L; omega
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hmiL (x / L))).mp (hsplit ▸ hxd i)
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hncrt)), hbij, hSL0, mul_zero]
    simp

/-- **Exact Ordinary Bilinear Form Correspondence Modulo `M`** -/
theorem mul_ordinaryBilinearForm_eq_mod_avg
    {k W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) (hcopWM : Nat.Coprime W M)
    (b₀ : ℕ) (h : Fin k → ℕ) (E₁ E₂ : DivisorExpr k)
    (hp₁ : ∀ d ∈ E₁.supp, ∀ i : Fin k, 1 ≤ d i)
    (hp₂ : ∀ d ∈ E₂.supp, ∀ i : Fin k, 1 ≤ d i)
    (hd₁ : E₁.combinedModulus ∣ M) (hd₂ : E₂.combinedModulus ∣ M) :
    (W : ℝ) * ordinaryBilinearForm W b₀ h E₁.supp E₂.supp E₁.coeff E₂.coeff =
      (1 / (M : ℝ)) * ∑ r ∈ Finset.range M, E₁.eval h r * E₂.eval h r := by
  unfold ordinaryBilinearForm DivisorExpr.eval tupleDivisorSum
  rw [Finset.mul_sum]
  calc
    (∑ d₁ ∈ E₁.supp, (W : ℝ) * ∑ d₂ ∈ E₂.supp,
        E₁.coeff d₁ * E₂.coeff d₂ * ordinaryCrtDensity W b₀ h (fun i => Nat.lcm (d₁ i) (d₂ i)))
        = ∑ d₁ ∈ E₁.supp, ∑ d₂ ∈ E₂.supp,
            E₁.coeff d₁ * E₂.coeff d₂ *
              ((((Finset.range M).filter
                (fun r => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i))).card : ℝ) / (M : ℝ)) := by
          refine Finset.sum_congr rfl fun d₁ hmem₁ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ hmem₂ => ?_
          have hm_pos : ∀ i : Fin k, 1 ≤ Nat.lcm (d₁ i) (d₂ i) := fun i => by
            have := hp₁ d₁ hmem₁ i; have := hp₂ d₂ hmem₂ i
            exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
          have hm_dvd : tupleLcm (fun i => Nat.lcm (d₁ i) (d₂ i)) ∣ M := by
            refine tupleLcm_dvd _ fun i => Nat.lcm_dvd ?_ ?_
            · exact dvd_trans (dvd_tupleLcm d₁ i)
                (dvd_trans (DivisorExpr.tupleLcm_dvd_combinedModulus hmem₁) hd₁)
            · exact dvd_trans (dvd_tupleLcm d₂ i)
                (dvd_trans (DivisorExpr.tupleLcm_dvd_combinedModulus hmem₂) hd₂)
          have hrew : (W : ℝ) * (E₁.coeff d₁ * E₂.coeff d₂ *
              ordinaryCrtDensity W b₀ h (fun i => Nat.lcm (d₁ i) (d₂ i))) =
              E₁.coeff d₁ * E₂.coeff d₂ *
                ((W : ℝ) * ordinaryCrtDensity W b₀ h (fun i => Nat.lcm (d₁ i) (d₂ i))) := by ring
          rw [hrew, mul_ordinaryCrtDensity_eq_mod_avg hW hM hcopWM b₀ h _ hm_pos hm_dvd]
    _ = (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          (∑ d₁ ∈ E₁.supp, if ∀ i, d₁ i ∣ (r + h i) then E₁.coeff d₁ else 0) *
          (∑ d₂ ∈ E₂.supp, if ∀ i, d₂ i ∣ (r + h i) then E₂.coeff d₂ else 0) := by
          rw [Finset.mul_sum]
          have hswap : (∑ r ∈ Finset.range M,
              (1 / (M : ℝ)) *
                ((∑ d₁ ∈ E₁.supp, if ∀ i, d₁ i ∣ (r + h i) then E₁.coeff d₁ else 0) *
                  (∑ d₂ ∈ E₂.supp, if ∀ i, d₂ i ∣ (r + h i) then E₂.coeff d₂ else 0))) =
              ∑ d₁ ∈ E₁.supp, ∑ d₂ ∈ E₂.supp, ∑ r ∈ Finset.range M,
                if ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i) then
                  E₁.coeff d₁ * E₂.coeff d₂ * (1 / (M : ℝ))
                else 0 := by
            calc
              _ = ∑ r ∈ Finset.range M, ∑ d₁ ∈ E₁.supp, ∑ d₂ ∈ E₂.supp,
                    (1 / (M : ℝ)) *
                      ((if ∀ i, d₁ i ∣ (r + h i) then E₁.coeff d₁ else 0) *
                        (if ∀ i, d₂ i ∣ (r + h i) then E₂.coeff d₂ else 0)) := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun d₁ _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
              _ = _ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d₁ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun r _ => ?_
                    by_cases h1 : ∀ i, d₁ i ∣ (r + h i)
                    · by_cases h2 : ∀ i, d₂ i ∣ (r + h i)
                      · have hl : ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i) :=
                          fun i => Nat.lcm_dvd (h1 i) (h2 i)
                        rw [(ite_eq_left_of_eq_true _ _ (eq_true h1)), (ite_eq_left_of_eq_true _ _ (eq_true h2)), (ite_eq_left_of_eq_true _ _ (eq_true hl))]; ring
                      · have hnl : ¬ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i)) :=
                          fun hl => h2 fun i => dvd_trans (Nat.dvd_lcm_right _ _) (hl i)
                        rw [(ite_eq_left_of_eq_true _ _ (eq_true h1)), (ite_eq_right_of_eq_false _ _ (eq_false h2)), (ite_eq_right_of_eq_false _ _ (eq_false hnl))]; ring
                    · have hnl : ¬ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i)) :=
                        fun hl => h1 fun i => dvd_trans (Nat.dvd_lcm_left _ _) (hl i)
                      rw [(ite_eq_right_of_eq_false _ _ (eq_false h1)), (ite_eq_right_of_eq_false _ _ (eq_false hnl))]; ring
          rw [hswap]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Exact Tilted Ordinary Form Correspondence Modulo `M`** -/
theorem mul_tiltedOrdinaryForm_eq_mod_avg
    {k W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) (hcopWM : Nat.Coprime W M)
    (u w : ℝ) (b₀ : ℕ) (h : Fin k → ℕ) (EF EU EV : DivisorExpr k)
    (hpF : ∀ d ∈ EF.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpV : ∀ d ∈ EV.supp, ∀ i : Fin k, 1 ≤ d i)
    (hdF : EF.combinedModulus ∣ M)
    (hdU : EU.combinedModulus ∣ M)
    (hdV : EV.combinedModulus ∣ M) :
    (W : ℝ) * tiltedOrdinaryForm u w W b₀ h EF EU EV =
      (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
        tiltedTwoSquareCost u w (EF.eval h r) (EF.eval h r - EU.eval h r) (EV.eval h r) := by
  have hpR : ∀ d ∈ (DivisorExpr.linComb 1 (-1) EF EU).supp, ∀ i, 1 ≤ d i :=
    linCombSupport_pos hpF hpU
  have hdR : (DivisorExpr.linComb 1 (-1) EF EU).combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_linComb_dvd 1 (-1) EF EU) (Nat.lcm_dvd hdF hdU)
  have hpVR : ∀ d ∈ (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU)).supp, ∀ i, 1 ≤ d i :=
    lcmMulSupport_pos hpV hpR
  have hdVR : (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU)).combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_mul_dvd_lcm EV _) (Nat.lcm_dvd hdV hdR)
  have hpVF : ∀ d ∈ (DivisorExpr.mul EV EF).supp, ∀ i, 1 ≤ d i := lcmMulSupport_pos hpV hpF
  have hdVF : (DivisorExpr.mul EV EF).combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_mul_dvd_lcm EV EF) (Nat.lcm_dvd hdV hdF)
  have hp1 : ∀ d ∈ (tiltedBranch1 u EF EU EV).supp, ∀ i, 1 ≤ d i := linCombSupport_pos hpF hpVR
  have hd1 : (tiltedBranch1 u EF EU EV).combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_linComb_dvd 1 (-u) EF _) (Nat.lcm_dvd hdF hdVR)
  have hp2 : ∀ d ∈ (tiltedBranch2 w EF EU EV).supp, ∀ i, 1 ≤ d i := linCombSupport_pos hpVF hpVR
  have hd2 : (tiltedBranch2 w EF EU EV).combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_linComb_dvd 1 (-w) _ _) (Nat.lcm_dvd hdVF hdVR)
  unfold tiltedOrdinaryForm DivisorExpr.ordinarySqForm
  rw [mul_add,
    mul_ordinaryBilinearForm_eq_mod_avg hW hM hcopWM b₀ h _ _ hp1 hp1 hd1 hd1,
    mul_ordinaryBilinearForm_eq_mod_avg hW hM hcopWM b₀ h _ _ hp2 hp2 hd2 hd2,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold tiltedTwoSquareCost tiltedBranch1 tiltedBranch2
  simp only [DivisorExpr.eval_linComb, DivisorExpr.eval_mul]
  ring

/-! ### Part 3: Exact Squarefree Unit-CRT Prime Score Correspondence Modulo `M` -/

private lemma coprime_of_squarefree_mul {L Q : ℕ} (hsq : Squarefree (L * Q)) :
    Nat.Coprime L Q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd L Q).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hne
  have hpL : p ∣ L := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left L Q)
  have hpQ : p ∣ Q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right L Q)
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (Nat.mul_dvd_mul hpL hpQ)))

private lemma coprime_add_of_mod_eq {D a b c : ℕ} (hmod : a % D = b % D) :
    Nat.Coprime D (a + c) ↔ Nat.Coprime D (b + c) := by
  have h1 : (a + c) % D = (b + c) % D := by rw [Nat.add_mod, hmod, ← Nat.add_mod]
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_rec D (a + c), Nat.gcd_rec D (b + c), h1]

private lemma card_range_coprime_shift_eq_totient {Q : ℕ} (hQ : 1 ≤ Q) (s : ℕ) :
    ((Finset.range Q).filter (fun t => Nat.Coprime Q (t + s))).card = Nat.totient Q := by
  rw [Nat.totient_eq_card_coprime Q]
  refine Finset.card_bij (fun t _ => (t + s) % Q) ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨_, hcop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQ), ?_⟩
    have hc0 := (coprime_add_of_mod_eq (D := Q) (c := 0) (Nat.mod_mod (t + s) Q)).mpr
      (by simpa using hcop)
    simpa using hc0
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ < Q := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
    have h2 : t₂ < Q := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
    have hc : (t₁ + s) + (Q - s % Q) ≡ (t₂ + s) + (Q - s % Q) [MOD Q] :=
      Nat.ModEq.add_right _ heq
    have hsimp : ∀ t < Q, ((t + s) + (Q - s % Q)) % Q = t := fun t ht_lt => by
      have hs_lt : s % Q < Q := Nat.mod_lt s hQ
      have hdiv := Nat.div_add_mod s Q
      have hrew : (t + s) + (Q - s % Q) = Q * (s / Q) + Q + t := by omega
      have hrew2 : Q * (s / Q) + Q + t = Q * (s / Q + 1) + t := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hrew, hrew2, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
    have hm : ((t₁ + s) + (Q - s % Q)) % Q = ((t₂ + s) + (Q - s % Q)) % Q := hc
    rwa [hsimp t₁ h1, hsimp t₂ h2] at hm
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, hcop⟩
    have hu_lt : u < Q := Finset.mem_range.mp hu_r
    let t := (u + (Q - s % Q)) % Q
    have ht_lt : t < Q := Nat.mod_lt _ hQ
    have hts_mod : (t + s) % Q = u := by
      dsimp [t]
      rw [Nat.mod_add_mod]
      have hs_lt : s % Q < Q := Nat.mod_lt s hQ
      have hdiv := Nat.div_add_mod s Q
      have hrew : u + (Q - s % Q) + s = Q * (s / Q) + Q + u := by omega
      have hrew2 : Q * (s / Q) + Q + u = Q * (s / Q + 1) + u := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hrew, hrew2, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, ?_⟩, hts_mod⟩
    have hu_mod : (t + s) % Q = u % Q := by rw [hts_mod, Nat.mod_eq_of_lt hu_lt]
    have hc0 := (coprime_add_of_mod_eq (D := Q) (c := 0) hu_mod).mpr (by simpa using hcop)
    simpa using hc0

/-- For squarefree `M` coprime to an admissible wheel `(W, b₀)` and any tuple `m` with
`∀ i, 1 ≤ m i` and `tupleLcm m ∣ M`, `primeErasedDensity W b₀ h i₀ m` equals the exact fraction
of unit-shifted residues `r ∈ range M` (`Nat.Coprime M (r + h i₀)`) satisfying
`∀ i, m i ∣ (r + h i)`. -/
theorem primeErasedDensity_eq_unitMod_avg
    {k W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) (hsq : Squarefree M) (hcopWM : Nat.Coprime W M)
    (b₀ : ℕ) (h : Fin k → ℕ) (hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    (i₀ : Fin k) (m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i) (hLM : tupleLcm m ∣ M) :
    primeErasedDensity W b₀ h i₀ m =
      ((((Finset.range M).filter
          (fun r => Nat.Coprime M (r + h i₀) ∧ ∀ i : Fin k, m i ∣ (r + h i))).card : ℝ)) /
        (Nat.totient M : ℝ) := by
  let L := tupleLcm m
  have hL1 : 1 ≤ L := tupleLcm_pos m hm
  let Q := M / L
  have hLQ_eq : L * Q = M := Nat.mul_div_cancel' hLM
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero fun hQ0 => by
    have hM0 : M = 0 := by rw [← hLQ_eq, hQ0, mul_zero]
    omega
  have hLQ : Nat.Coprime L Q := coprime_of_squarefree_mul (hLQ_eq.symm ▸ hsq)
  have hWL : Nat.Coprime W L := hcopWM.coprime_dvd_right hLM
  let UL := (Finset.range L).filter
    (fun s => Nat.Coprime L (s + h i₀) ∧ ∀ i : Fin k, m i ∣ (s + h i))
  let UQ := (Finset.range Q).filter (fun t => Nat.Coprime Q (t + h i₀))
  let UM := (Finset.range M).filter
    (fun r => Nat.Coprime M (r + h i₀) ∧ ∀ i : Fin k, m i ∣ (r + h i))
  have hbij : UM.card = UL.card * UQ.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun r _ => (r % L, r % Q)) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hcopM, hrd⟩
      rw [← hLQ_eq, Nat.coprime_mul_iff_left] at hcopM
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hL1),
        (coprime_add_of_mod_eq (Nat.mod_mod r L)).mpr hcopM.1, fun i => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hQ1),
          (coprime_add_of_mod_eq (Nat.mod_mod r Q)).mpr hcopM.2⟩⟩
      have hmiL : m i ∣ L := dvd_tupleLcm m i
      have hsplit : L * (r / L) + (r % L + h i) = r + h i := by
        have := Nat.div_add_mod r L; omega
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hmiL (r / L))).mp (hsplit ▸ hrd i)
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 : r₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hmodL : r₁ % L = r₂ % L := Prod.mk.inj heq |>.1
      have hmodQ : r₁ % Q = r₂ % Q := Prod.mk.inj heq |>.2
      suffices hsym : ∀ a b : ℕ, a ≤ b → b < M → a % L = b % L → a % Q = b % Q → a = b by
        rcases le_total r₁ r₂ with hle | hle
        · exact hsym r₁ r₂ hle h2 hmodL hmodQ
        · exact (hsym r₂ r₁ hle h1 hmodL.symm hmodQ.symm).symm
      intro a b hab hbM haL haQ
      have hdL : L ∣ (b - a) := by
        have := Nat.div_add_mod a L; have := Nat.div_add_mod b L
        have : a / L ≤ b / L := Nat.div_le_div_right hab
        refine ⟨b / L - a / L, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega
      have hdQ : Q ∣ (b - a) := by
        have := Nat.div_add_mod a Q; have := Nat.div_add_mod b Q
        have : a / Q ≤ b / Q := Nat.div_le_div_right hab
        refine ⟨b / Q - a / Q, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega
      have hdM : M ∣ (b - a) := hLQ_eq ▸ hLQ.mul_dvd_of_dvd_of_dvd hdL hdQ
      have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdM (by omega)
      omega
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hs, ht⟩
      rcases Finset.mem_filter.mp hs with ⟨hs_r, hs_cop, hs_d⟩
      rcases Finset.mem_filter.mp ht with ⟨ht_r, ht_cop⟩
      have hs_lt : p.1 < L := Finset.mem_range.mp hs_r
      have ht_lt : p.2 < Q := Finset.mem_range.mp ht_r
      rcases Nat.chineseRemainder hLQ p.1 p.2 with ⟨z, hzL, hzQ⟩
      let r := z % M
      have hrL : r % L = p.1 := by
        dsimp [r]
        rw [← hLQ_eq, Nat.mod_mod_of_dvd z (dvd_mul_right L Q)]
        rw [hzL, Nat.mod_eq_of_lt hs_lt]
      have hrQ : r % Q = p.2 := by
        dsimp [r]
        rw [← hLQ_eq, Nat.mod_mod_of_dvd z (dvd_mul_left Q L)]
        rw [hzQ, Nat.mod_eq_of_lt ht_lt]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt z hM), ?_, fun i => ?_⟩,
        Prod.ext hrL hrQ⟩
      · rw [← hLQ_eq, Nat.coprime_mul_iff_left]
        exact ⟨(coprime_add_of_mod_eq (by rw [hrL, Nat.mod_eq_of_lt hs_lt])).mpr hs_cop,
          (coprime_add_of_mod_eq (by rw [hrQ, Nat.mod_eq_of_lt ht_lt])).mpr ht_cop⟩
      · have hmiL : m i ∣ L := dvd_tupleLcm m i
        have hsplit : r + h i = L * (r / L) + (p.1 + h i) := by
          have := Nat.div_add_mod r L; omega
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_left hmiL (r / L)) (hs_d i)
  have hUQ_card : UQ.card = Nat.totient Q := card_range_coprime_shift_eq_totient hQ1 (h i₀)
  unfold primeErasedDensity
  change (if (unitCrtResidues W b₀ h i₀ m).Nonempty then
      (Nat.totient W : ℝ) / (Nat.totient (W * L) : ℝ) else 0) =
    (UM.card : ℝ) / (Nat.totient M : ℝ)
  by_cases hUL : UL.Nonempty
  · have hUL_le1 : UL.card ≤ 1 :=
      (Finset.card_le_card fun s hs => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.2⟩).trans
        (card_range_dvd_tuple_le_one h m)
    have hUL_card : UL.card = 1 := le_antisymm hUL_le1 (Finset.card_pos.mpr hUL)
    rcases hUL with ⟨s₀, hs₀⟩
    rcases Finset.mem_filter.mp hs₀ with ⟨hs₀_r, hs₀_cop, hs₀_d⟩
    have hs₀_lt : s₀ < L := Finset.mem_range.mp hs₀_r
    rcases Nat.chineseRemainder hWL b₀ s₀ with ⟨z, hzW, hzL⟩
    have hWL_pos : 1 ≤ W * L := Nat.mul_pos hW hL1
    let x := z % (W * L)
    have hxW : x % W = b₀ % W := by
      dsimp [x]; rw [Nat.mod_mod_of_dvd z (dvd_mul_right W L)]; exact hzW
    have hxL : x % L = s₀ := by
      dsimp [x]; rw [Nat.mod_mod_of_dvd z (dvd_mul_left L W)]
      rw [hzL, Nat.mod_eq_of_lt hs₀_lt]
    have hx_unit : x ∈ unitCrtResidues W b₀ h i₀ m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt z hWL_pos), hxW, fun i => ?_⟩, ?_⟩
      · have hmiL : m i ∣ L := dvd_tupleLcm m i
        have hsplit : x + h i = L * (x / L) + (s₀ + h i) := by
          have := Nat.div_add_mod x L; omega
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_left hmiL (x / L)) (hs₀_d i)
      · rw [Nat.coprime_comm, Nat.coprime_mul_iff_left]
        exact ⟨(coprime_add_of_mod_eq hxW).mpr (hadm i₀),
          (coprime_add_of_mod_eq (by rw [hxL, Nat.mod_eq_of_lt hs₀_lt])).mpr hs₀_cop⟩
    have hune : (unitCrtResidues W b₀ h i₀ m).Nonempty := ⟨x, hx_unit⟩
    rw [(ite_eq_left_of_eq_true _ _ (eq_true hune)), hbij, hUL_card, one_mul, hUQ_card,
      Nat.totient_mul hWL, ← hLQ_eq, Nat.totient_mul hLQ]
    have hφW : (Nat.totient W : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr hW).ne'
    have hφL : (Nat.totient L : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr hL1).ne'
    have hφQ : (Nat.totient Q : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr hQ1).ne'
    push_cast
    field_simp [hφW, hφL, hφQ]
  · have hUL0 : UL.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hUL)
    have hnunit : ¬ (unitCrtResidues W b₀ h i₀ m).Nonempty := by
      rintro ⟨x, hx⟩
      rcases Finset.mem_filter.mp hx with ⟨hxcrt, hxcop⟩
      rcases Finset.mem_filter.mp hxcrt with ⟨_, _, hxd⟩
      rw [Nat.coprime_comm, Nat.coprime_mul_iff_left] at hxcop
      refine hUL ⟨x % L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hL1),
        (coprime_add_of_mod_eq (Nat.mod_mod x L)).mpr hxcop.2, fun i => ?_⟩⟩
      have hmiL : m i ∣ L := dvd_tupleLcm m i
      have hsplit : L * (x / L) + (x % L + h i) = x + h i := by
        have := Nat.div_add_mod x L; omega
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hmiL (x / L))).mp (hsplit ▸ hxd i)
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hnunit)), hbij, hUL0, zero_mul]
    simp

private lemma eval_eq_erased_sum_of_coprime_mod
    {k M : ℕ} (h : Fin k → ℕ) (i₀ : Fin k) (E : DivisorExpr k)
    (hdM : E.combinedModulus ∣ M) {r : ℕ} (hcop : Nat.Coprime M (r + h i₀)) :
    E.eval h r = ∑ d ∈ erasedSupport i₀ E.supp,
      if ∀ i : Fin k, d i ∣ (r + h i) then E.coeff d else 0 := by
  unfold DivisorExpr.eval tupleDivisorSum erasedSupport
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  by_cases hd1 : d i₀ = 1
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true hd1))]
  · rw [(ite_eq_right_of_eq_false _ _ (eq_false hd1))]
    have hnall : ¬ (∀ i : Fin k, d i ∣ (r + h i)) := by
      intro hall
      have hdiM : d i₀ ∣ M :=
        dvd_trans (dvd_tupleLcm d i₀) (dvd_trans (DivisorExpr.tupleLcm_dvd_combinedModulus hd) hdM)
      have h1 : d i₀ ∣ 1 :=
        (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd hdiM (hall i₀)
      exact hd1 (Nat.dvd_one.mp h1)
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hnall))]

/-- **Exact Squarefree Unit-CRT Prime Bilinear Form Correspondence Modulo `M`** -/
theorem primeErasedBilinearForm_eq_unitMod_avg
    {k W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) (hsq : Squarefree M) (hcopWM : Nat.Coprime W M)
    (b₀ : ℕ) (h : Fin k → ℕ) (hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    (i₀ : Fin k) (E₁ E₂ : DivisorExpr k)
    (hp₁ : ∀ d ∈ E₁.supp, ∀ i : Fin k, 1 ≤ d i)
    (hp₂ : ∀ d ∈ E₂.supp, ∀ i : Fin k, 1 ≤ d i)
    (hd₁ : E₁.combinedModulus ∣ M) (hd₂ : E₂.combinedModulus ∣ M) :
    primeErasedBilinearForm W b₀ h i₀ E₁.supp E₂.supp E₁.coeff E₂.coeff =
      (1 / (Nat.totient M : ℝ)) *
        ∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime M (r + h i₀)),
          E₁.eval h r * E₂.eval h r := by
  let UM := (Finset.range M).filter (fun r => Nat.Coprime M (r + h i₀))
  unfold primeErasedBilinearForm
  calc
    (∑ d₁ ∈ erasedSupport i₀ E₁.supp, ∑ d₂ ∈ erasedSupport i₀ E₂.supp,
        E₁.coeff d₁ * E₂.coeff d₂ *
          primeErasedDensity W b₀ h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)))
        = ∑ d₁ ∈ erasedSupport i₀ E₁.supp, ∑ d₂ ∈ erasedSupport i₀ E₂.supp,
            E₁.coeff d₁ * E₂.coeff d₂ *
              (((UM.filter (fun r => ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i))).card : ℝ) /
                (Nat.totient M : ℝ)) := by
          refine Finset.sum_congr rfl fun d₁ hm₁ => Finset.sum_congr rfl fun d₂ hm₂ => ?_
          have hmem₁ := (Finset.mem_filter.mp hm₁).1
          have hmem₂ := (Finset.mem_filter.mp hm₂).1
          have hm_pos : ∀ i : Fin k, 1 ≤ Nat.lcm (d₁ i) (d₂ i) := fun i => by
            have := hp₁ d₁ hmem₁ i; have := hp₂ d₂ hmem₂ i
            exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
          have hm_dvd : tupleLcm (fun i => Nat.lcm (d₁ i) (d₂ i)) ∣ M := by
            refine tupleLcm_dvd _ fun i => Nat.lcm_dvd ?_ ?_
            · exact dvd_trans (dvd_tupleLcm d₁ i)
                (dvd_trans (DivisorExpr.tupleLcm_dvd_combinedModulus hmem₁) hd₁)
            · exact dvd_trans (dvd_tupleLcm d₂ i)
                (dvd_trans (DivisorExpr.tupleLcm_dvd_combinedModulus hmem₂) hd₂)
          rw [primeErasedDensity_eq_unitMod_avg hW hM hsq hcopWM b₀ h hadm i₀ _ hm_pos hm_dvd,
            Finset.filter_filter]
    _ = (1 / (Nat.totient M : ℝ)) * ∑ r ∈ UM, E₁.eval h r * E₂.eval h r := by
          rw [Finset.mul_sum]
          have hrew : (∑ r ∈ UM, (1 / (Nat.totient M : ℝ)) * (E₁.eval h r * E₂.eval h r)) =
              ∑ d₁ ∈ erasedSupport i₀ E₁.supp, ∑ d₂ ∈ erasedSupport i₀ E₂.supp, ∑ r ∈ UM,
                if ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i) then
                  E₁.coeff d₁ * E₂.coeff d₂ * (1 / (Nat.totient M : ℝ))
                else 0 := by
            calc
              _ = ∑ r ∈ UM, ∑ d₁ ∈ erasedSupport i₀ E₁.supp, ∑ d₂ ∈ erasedSupport i₀ E₂.supp,
                    (1 / (Nat.totient M : ℝ)) *
                      ((if ∀ i, d₁ i ∣ (r + h i) then E₁.coeff d₁ else 0) *
                        (if ∀ i, d₂ i ∣ (r + h i) then E₂.coeff d₂ else 0)) := by
                    refine Finset.sum_congr rfl fun r hr => ?_
                    have hcop := (Finset.mem_filter.mp hr).2
                    rw [eval_eq_erased_sum_of_coprime_mod h i₀ E₁ hd₁ hcop,
                      eval_eq_erased_sum_of_coprime_mod h i₀ E₂ hd₂ hcop,
                      Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun d₁ _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
              _ = _ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d₁ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun r _ => ?_
                    by_cases h1 : ∀ i, d₁ i ∣ (r + h i)
                    · by_cases h2 : ∀ i, d₂ i ∣ (r + h i)
                      · have hl : ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i) :=
                          fun i => Nat.lcm_dvd (h1 i) (h2 i)
                        rw [(ite_eq_left_of_eq_true _ _ (eq_true h1)), (ite_eq_left_of_eq_true _ _ (eq_true h2)), (ite_eq_left_of_eq_true _ _ (eq_true hl))]; ring
                      · have hnl : ¬ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i)) :=
                          fun hl => h2 fun i => dvd_trans (Nat.dvd_lcm_right _ _) (hl i)
                        rw [(ite_eq_left_of_eq_true _ _ (eq_true h1)), (ite_eq_right_of_eq_false _ _ (eq_false h2)), (ite_eq_right_of_eq_false _ _ (eq_false hnl))]; ring
                    · have hnl : ¬ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ (r + h i)) :=
                        fun hl => h1 fun i => dvd_trans (Nat.dvd_lcm_left _ _) (hl i)
                      rw [(ite_eq_right_of_eq_false _ _ (eq_false h1)), (ite_eq_right_of_eq_false _ _ (eq_false hnl))]; ring
          rw [hrew]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Exact Squarefree Unit-CRT Prime Score Form Correspondence Modulo `M`**:
Identifies `primeErasedScoreForm W b₀ h i₀ EF EU` with the exact uniform unit-CRT average of
`2 F(r) U(r) - U(r)^2` over `{r ∈ range M | Nat.Coprime M (r + h i₀)}`. -/
theorem primeErasedScoreForm_eq_unitMod_avg
    {k W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) (hsq : Squarefree M) (hcopWM : Nat.Coprime W M)
    (b₀ : ℕ) (h : Fin k → ℕ) (hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    (i₀ : Fin k) (EF EU : DivisorExpr k)
    (hpF : ∀ d ∈ EF.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i : Fin k, 1 ≤ d i)
    (hdF : EF.combinedModulus ∣ M) (hdU : EU.combinedModulus ∣ M) :
    primeErasedScoreForm W b₀ h i₀ EF EU =
      (1 / (Nat.totient M : ℝ)) *
        ∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime M (r + h i₀)),
          (2 * EF.eval h r * EU.eval h r - (EU.eval h r) ^ 2) := by
  unfold primeErasedScoreForm
  rw [primeErasedBilinearForm_eq_unitMod_avg hW hM hsq hcopWM b₀ h hadm i₀ EF EU hpF hpU hdF hdU,
    primeErasedBilinearForm_eq_unitMod_avg hW hM hsq hcopWM b₀ h hadm i₀ EU EU hpU hpU hdU hdU]
  have hrew : 2 * ((1 / (Nat.totient M : ℝ)) *
      ∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime M (r + h i₀)),
        EF.eval h r * EU.eval h r) -
      (1 / (Nat.totient M : ℝ)) *
        ∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime M (r + h i₀)),
          EU.eval h r * EU.eval h r =
      (1 / (Nat.totient M : ℝ)) *
        ((∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime M (r + h i₀)),
            2 * (EF.eval h r * EU.eval h r)) -
          ∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime M (r + h i₀)),
            EU.eval h r * EU.eval h r) := by
    rw [← Finset.mul_sum]; ring
  rw [hrew, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

end TruthMines.TwinPrimeParityBarrier
