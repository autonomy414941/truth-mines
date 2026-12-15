module

public import TruthMines.TwinPrimeParityBarrier.ConcreteLorentzTrial34

/-!
# General Multi-Band Product CRT Isomorphism and Arbitrary-Depth Multi-Prime Lorentz Probe Savings

`ConcreteLorentzTrial34.lean` established strict finite-$N$ separation of Depth-2 over all Depth-1
probes on a 2-prime prototype (`{157, 163}`) at $k = 34$ ($H_1 \le 156$). Scaling toward full
high-dimensional variational profiles (such as multi-band piecewise-linear outer sieves combined
with pair/multi-band truncated-Möbius inclusion-exclusion probes $c_* + \sum_i L_i + \sum_{i<j} H_i H_j$,
cf. `elliotglazer/prime-gaps` `bounds/158/probes.tex`) requires evaluating arbitrary products of
prime-band divisor sums across any finite family of pairwise coprime bands above the tuple diameter.

This module proves four unconditional theorems for arbitrary tuple size $k$, arbitrary admissible
wheel $(W, b_0)$, and arbitrary finite lists of pairwise coprime bands $P$:

1. **General Wheel-Absorption CRT Step (`crtResidues_singleCoordTuple_nonempty`,
   `wheelWindow_filter_singleCoord_eq`)**:
   Via `Nat.chineseRemainder`, proves for *any* `W ≥ 1`, `p ≥ 1` (`Coprime W p`), and `i₀ : Fin k`
   that `{n ∈ wheelWindow W b₀ N | p ∣ (n + h i₀)} = wheelWindow (W * p) r₀ N` for a unique CRT
   residue `r₀ < W * p`.
2. **Arbitrary-Length Multi-Band Product & Multiplicative Sieve CRT Evaluation
   (`abs_sum_wheelWindow_multiBandLinearProd_sub_le`)**:
   For *any* list `P : List (ℕ × ℝ)` of pairwise coprime moduli `p ≥ 2` coprime to `W` with band
   weights `α_p ∈ ℝ`, evaluates the genuine prime-blind divisor-sum product
   `∏_{(p, α) ∈ P} (1 + α S_p(n))` on `wheelWindow W b₀ N` in closed form:
   $$\left|\sum_{n \in \mathrm{wheelWindow}\ W\ b_0\ N} \prod_{(p, \alpha) \in P} (1 + \alpha S_p(n))
     - \frac{N}{W} \prod_{(p, \alpha) \in P} \left(1 + \alpha \frac{k}{p}\right)\right|
     \le \prod_{(p, \alpha) \in P} (1 + k |\alpha|).$$
3. **Arbitrary-Band Depth-$m$ Inclusion-Exclusion Lorentz Probe Saving Theorem
   (`abs_sum_wheelWindow_multiBandLorentzDepth_sub_le`)**:
   For *any* disjoint inner prime band list `P_in` (`p > g`) and outer weighted band list `P_out`
   (`q > g`), evaluates the multi-band inclusion-exclusion probe
   `V_IE(n) = (1 / 2) * (1 - ∏_{p ∈ P_in} (1 - S_p(n)))` inside `singleProbeTree m` at **arbitrary
   depth `m : ℕ`**, proving exact exponential contraction of the multi-band null-tail cost to
   $$\frac{N}{W} \left(2^{-m} + (1 - 2^{-m}) \prod_{p \in P_{\mathrm{in}}} \left(1 - \frac{k}{p}\right)\right)
     \prod_{(q, c) \in P_{\mathrm{out}}} \left(1 + (c^2 - 2 c)\frac{k}{q}\right).$$
4. **Concrete 4-Prime-Band Pair-Correlated Separation at $k = 34$ ($H_1 \le 156$)
   (`fourBandTrial34_depthTwo_lt_any_depthOne`)**:
   Instantiates `P_in = [157, 163]` (including the 2-body pair correlation `-S_{157} S_{163}`) and
   `P_out = [(167, 1/2), (173, 1/2)]` on `narrowTuple34Vec` with fixed wheel `(210, 167)`, reducing
   the normalized ordinary cost from `83485 / 115564 ≈ 0.72241` (Maynard–Tao Depth-0) and
   `16530645503 / 29573983240 ≈ 0.55896` (universal Depth-1 oracle floor over *all* `V_any : ℕ → ℝ`)
   down to `763804265 / 1478699162 ≈ 0.51654` (**28.50% saving below Maynard–Tao and 7.59% strict
   saving below every possible Depth-1 probe**).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: General `Nat.chineseRemainder` Wheel-Absorption Step -/

/-- Coordinate-symmetric divisor-sum expression `S_p(n) = ∑_{i : Fin k} 1_{p ∣ (n + h_i)}`. -/
def bandDivisorExpr (k p : ℕ) : DivisorExpr k :=
  ⟨primeBandSupport p, fun _ => 1⟩

lemma bandDivisorExpr_eval_eq {k p : ℕ} (hp : 1 < p) (h : Fin k → ℕ) (n : ℕ) :
    (bandDivisorExpr k p).eval h n =
      ∑ i : Fin k, if p ∣ (n + h i) then (1 : ℝ) else 0 := by
  unfold bandDivisorExpr DivisorExpr.eval tupleDivisorSum primeBandSupport
  rw [Finset.sum_image (fun i _ j _ hij => singleCoordTuple_injective hp hij)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : (∀ u : Fin k, singleCoordTuple p i u ∣ (n + h u)) ↔ p ∣ (n + h i) := by
    constructor
    · intro hall; simpa [singleCoordTuple] using hall i
    · intro hdvd u
      by_cases hu : u = i
      · subst hu; simpa [singleCoordTuple] using hdvd
      · simp [singleCoordTuple, hu]
  by_cases hdvd : p ∣ (n + h i)
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hdvd))),
      (ite_eq_left_of_eq_true _ _ (eq_true hdvd))]
  · have hnh : ¬ (∀ u : Fin k, singleCoordTuple p i u ∣ (n + h u)) :=
      fun hall => hdvd (hiff.mp hall)
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hnh)),
      (ite_eq_right_of_eq_false _ _ (eq_false hdvd))]

lemma bandDivisorExpr_eval_zero_or_one {k g p : ℕ} (h : Fin k → ℕ)
    (hinj : Function.Injective h) (hdiam : ∀ i : Fin k, h i ≤ g)
    (hp : g < p) (hp2 : 2 ≤ p) (n : ℕ) :
    (bandDivisorExpr k p).eval h n = 0 ∨ (bandDivisorExpr k p).eval h n = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    left
    unfold bandDivisorExpr DivisorExpr.eval tupleDivisorSum primeBandSupport
    simp
  · have hp1 : 1 < p := by omega
    rw [bandDivisorExpr_eval_eq hp1 h n]
    by_cases hex : ∃ i : Fin k, p ∣ (n + h i)
    · right
      rcases hex with ⟨i₀, hi₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hji
        have hndvd : ¬ (p ∣ (n + h j)) := by
          intro hj
          have hne_h : h i₀ ≠ h j := fun heq => hji.symm (hinj heq)
          have hbi := hdiam i₀
          have hbj := hdiam j
          rcases lt_or_gt_of_ne hne_h with hlt | hgt
          · have hsub : (n + h j) - (n + h i₀) = h j - h i₀ := by omega
            have hd := hsub ▸ Nat.dvd_sub hj hi₀
            have := Nat.le_of_dvd (by omega) hd; omega
          · have hsub : (n + h i₀) - (n + h j) = h i₀ - h j := by omega
            have hd := hsub ▸ Nat.dvd_sub hi₀ hj
            have := Nat.le_of_dvd (by omega) hd; omega
        simp [hndvd]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · left
      simp only [not_exists] at hex
      exact Finset.sum_eq_zero fun i _ => by simp [hex i]

/-- **General `Nat.chineseRemainder` CRT Existence for Single-Coordinate Moduli**:
For any `W ≥ 1`, `b₀ : ℕ`, `h : Fin k → ℕ`, `p ≥ 1` with `Coprime W p`, and `i₀ : Fin k`,
`crtResidues W b₀ h (singleCoordTuple p i₀)` is nonempty. -/
theorem crtResidues_singleCoordTuple_nonempty {k W p : ℕ} (hW : 1 ≤ W) (hp : 1 ≤ p)
    (b₀ : ℕ) (h : Fin k → ℕ) (hWp : Nat.Coprime W p) (i₀ : Fin k) :
    (crtResidues W b₀ h (singleCoordTuple p i₀)).Nonempty := by
  let t := (p - h i₀ % p) % p
  let c := Nat.chineseRemainder hWp b₀ t
  have hc_lt : c.1 < W * p := Nat.chineseRemainder_lt_mul hWp b₀ t (by omega) (by omega)
  have hcW : c.1 % W = b₀ % W := c.2.1
  have hcp : c.1 % p = t % p := c.2.2
  have ht_lt : t < p := Nat.mod_lt _ hp
  refine ⟨c.1, Finset.mem_filter.mpr ⟨?_, hcW, fun j => ?_⟩⟩
  · rw [Finset.mem_range, tupleLcm_singleCoordTuple]
    exact hc_lt
  · by_cases hj : j = i₀
    · subst hj
      have hmod_hi : h j % p < p := Nat.mod_lt _ hp
      simp only [singleCoordTuple, ↓reduceIte]
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.add_mod, hcp, Nat.mod_eq_of_lt ht_lt]
      dsimp [t]
      rw [Nat.mod_add_mod]
      have hsum : p - h j % p + h j % p = p := by omega
      rw [hsum, Nat.mod_self]
    · simp [singleCoordTuple, hj]

/-- **Exact Wheel-Absorption Progression Identity**:
Filtering `wheelWindow W b₀ N` by `p ∣ (n + h i₀)` (`Coprime W p`) yields a sub-wheel window
`wheelWindow (W * p) r₀ N` of modulus `W * p`. -/
theorem wheelWindow_filter_singleCoord_eq {k W p : ℕ} (hW : 1 ≤ W) (hp : 1 ≤ p)
    (b₀ N : ℕ) (h : Fin k → ℕ) (hWp : Nat.Coprime W p) (i₀ : Fin k)
    {r₀ : ℕ} (hr₀ : r₀ ∈ crtResidues W b₀ h (singleCoordTuple p i₀)) :
    (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i₀)) = wheelWindow (W * p) r₀ N := by
  have hm_pos : ∀ u : Fin k, 1 ≤ singleCoordTuple p i₀ u := fun u => by
    by_cases hu : u = i₀
    · subst hu; simpa [singleCoordTuple] using hp
    · simp [singleCoordTuple, hu]
  have hm_cop : ∀ u : Fin k, Nat.Coprime W (singleCoordTuple p i₀ u) := fun u => by
    by_cases hu : u = i₀
    · subst hu; simpa [singleCoordTuple] using hWp
    · simp [singleCoordTuple, hu]
  have heq_pred : (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i₀)) =
      (wheelWindow W b₀ N).filter (fun n => ∀ u : Fin k, singleCoordTuple p i₀ u ∣ (n + h u)) := by
    refine Finset.filter_congr fun n _ => ?_
    constructor
    · intro hdvd u
      by_cases hu : u = i₀
      · subst hu; simpa [singleCoordTuple] using hdvd
      · simp [singleCoordTuple, hu]
    · intro hall; simpa [singleCoordTuple] using hall i₀
  rw [heq_pred, wheelWindow_filter_dvd_eq_apWindow_of_mem hW b₀ N h _ hm_pos hm_cop hr₀,
    tupleLcm_singleCoordTuple]
  rfl

/-! ### Part 2: Arbitrary-Length Multi-Band Multiplicative Divisor-Sum CRT Evaluation -/

/-- Prime-blind `DivisorExpr` representing the multi-band product `∏_{(p, α) ∈ P} (1 + α S_p(n))`. -/
noncomputable def multiBandLinearProdExpr (k : ℕ) : List (ℕ × ℝ) → DivisorExpr k
  | [] => DivisorExpr.const 1
  | pa :: rest =>
      DivisorExpr.mul
        (DivisorExpr.linComb 1 pa.2 (DivisorExpr.const 1) (bandDivisorExpr k pa.1))
        (multiBandLinearProdExpr k rest)

lemma multiBandLinearProdExpr_eval_cons {k : ℕ} (h : Fin k → ℕ) (pa : ℕ × ℝ)
    (rest : List (ℕ × ℝ)) (n : ℕ) :
    (multiBandLinearProdExpr k (pa :: rest)).eval h n =
      (1 + pa.2 * (bandDivisorExpr k pa.1).eval h n) *
        (multiBandLinearProdExpr k rest).eval h n := by
  simp only [multiBandLinearProdExpr, DivisorExpr.eval_mul, DivisorExpr.eval_linComb,
    DivisorExpr.eval_const, one_mul]

/-- Closed-form ordinary main factor `∏_{(p, α) ∈ P} (1 + α * k / p)`. -/
noncomputable def multiBandOrdinaryFactor (k : ℕ) : List (ℕ × ℝ) → ℝ
  | [] => 1
  | pa :: rest => (1 + pa.2 * ((k : ℝ) / (pa.1 : ℝ))) * multiBandOrdinaryFactor k rest

/-- Closed-form CRT finite-window error factor `∏_{(p, α) ∈ P} (1 + k * |α|)`. -/
noncomputable def multiBandErrorFactor (k : ℕ) : List (ℕ × ℝ) → ℝ
  | [] => 1
  | pa :: rest => (1 + (k : ℝ) * |pa.2|) * multiBandErrorFactor k rest

lemma multiBandErrorFactor_nonneg (k : ℕ) : ∀ P : List (ℕ × ℝ), 0 ≤ multiBandErrorFactor k P
  | [] => zero_le_one
  | pa :: rest => mul_nonneg (by positivity) (multiBandErrorFactor_nonneg k rest)

/-- **General Arbitrary-Band Product CRT Theorem**:
For *any* tuple `h : Fin k → ℕ` and *any* list `P : List (ℕ × ℝ)` whose moduli `p = pa.1` are
pairwise coprime, `≥ 2`, and coprime to `W ≥ 1`, the finite sum of `(multiBandLinearProdExpr k P)`
over `wheelWindow W b₀ N` equals `(N / W) * multiBandOrdinaryFactor k P` within
`multiBandErrorFactor k P`. -/
theorem abs_sum_wheelWindow_multiBandLinearProd_sub_le {k : ℕ} (h : Fin k → ℕ) (N : ℕ) :
    ∀ (P : List (ℕ × ℝ)),
      (P.map Prod.fst).Pairwise Nat.Coprime →
      (∀ pa ∈ P, 2 ≤ pa.1) →
      ∀ {W : ℕ}, 1 ≤ W →
      (∀ pa ∈ P, Nat.Coprime W pa.1) →
      ∀ (b₀ : ℕ),
        |(∑ n ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k P).eval h n) -
          ((N : ℝ) / (W : ℝ)) * multiBandOrdinaryFactor k P| ≤
          multiBandErrorFactor k P
  | [], _, _, W, hW, _, b₀ => by
      simp only [multiBandLinearProdExpr, DivisorExpr.eval_const, multiBandOrdinaryFactor,
        multiBandErrorFactor, mul_one, Finset.sum_const, nsmul_eq_mul]
      exact abs_apWindow_card_sub_div_le_one hW b₀ N N
  | (p, α) :: rest, hpair, hge2, W, hW, hWcop, b₀ => by
      rw [List.map_cons, List.pairwise_cons] at hpair
      have hp2 : 2 ≤ p := hge2 (p, α) List.mem_cons_self
      have hp1 : 1 < p := by omega
      have hWp : Nat.Coprime W p := hWcop (p, α) List.mem_cons_self
      have ih_base := abs_sum_wheelWindow_multiBandLinearProd_sub_le h N rest hpair.2
        (fun pa hpa => hge2 pa (List.mem_cons_of_mem _ hpa)) hW
        (fun pa hpa => hWcop pa (List.mem_cons_of_mem _ hpa)) b₀
      have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (le_of_lt hp1)
      have hslice : ∀ i : Fin k,
          |(∑ n ∈ (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i)),
              (multiBandLinearProdExpr k rest).eval h n) -
            ((N : ℝ) / ((W : ℝ) * (p : ℝ))) * multiBandOrdinaryFactor k rest| ≤
            multiBandErrorFactor k rest := by
        intro i
        rcases crtResidues_singleCoordTuple_nonempty hW (le_of_lt hp1) b₀ h hWp i with ⟨r₀, hr₀⟩
        rw [wheelWindow_filter_singleCoord_eq hW (le_of_lt hp1) b₀ N h hWp i hr₀]
        have hWp_pos : 1 ≤ W * p := Nat.mul_pos hW (le_of_lt hp1)
        have hWpcop : ∀ pa ∈ rest, Nat.Coprime (W * p) pa.1 := fun pa hpa =>
          (hWcop pa (List.mem_cons_of_mem _ hpa)).mul_left
            (hpair.1 pa.1 (List.mem_map_of_mem hpa))
        have ih_i := abs_sum_wheelWindow_multiBandLinearProd_sub_le h N rest hpair.2
          (fun pa hpa => hge2 pa (List.mem_cons_of_mem _ hpa)) hWp_pos hWpcop r₀
        simpa [Nat.cast_mul] using ih_i
      have hexp : (∑ n ∈ wheelWindow W b₀ N,
            (multiBandLinearProdExpr k ((p, α) :: rest)).eval h n) =
          (∑ n ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k rest).eval h n) +
            α * ∑ i : Fin k,
              ∑ n ∈ (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i)),
                (multiBandLinearProdExpr k rest).eval h n := by
        calc
          (∑ n ∈ wheelWindow W b₀ N,
              (multiBandLinearProdExpr k ((p, α) :: rest)).eval h n)
              = ∑ n ∈ wheelWindow W b₀ N,
                  ((multiBandLinearProdExpr k rest).eval h n +
                    α * (((bandDivisorExpr k p).eval h n) *
                      (multiBandLinearProdExpr k rest).eval h n)) := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [multiBandLinearProdExpr_eval_cons]
                ring
          _ = (∑ n ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k rest).eval h n) +
                α * ∑ n ∈ wheelWindow W b₀ N,
                  ((bandDivisorExpr k p).eval h n *
                    (multiBandLinearProdExpr k rest).eval h n) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (∑ n ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k rest).eval h n) +
                α * ∑ i : Fin k,
                  ∑ n ∈ (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i)),
                    (multiBandLinearProdExpr k rest).eval h n := by
                congr 2
                calc
                  (∑ n ∈ wheelWindow W b₀ N,
                      (bandDivisorExpr k p).eval h n *
                        (multiBandLinearProdExpr k rest).eval h n)
                      = ∑ n ∈ wheelWindow W b₀ N, ∑ i : Fin k,
                          (if p ∣ (n + h i) then (1 : ℝ) else 0) *
                            (multiBandLinearProdExpr k rest).eval h n := by
                        refine Finset.sum_congr rfl fun n _ => ?_
                        rw [bandDivisorExpr_eval_eq hp1 h n, Finset.sum_mul]
                  _ = ∑ i : Fin k, ∑ n ∈ wheelWindow W b₀ N,
                        if p ∣ (n + h i) then (multiBandLinearProdExpr k rest).eval h n else 0 := by
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
                        by_cases hd : p ∣ (n + h i) <;> simp [hd]
                  _ = ∑ i : Fin k,
                        ∑ n ∈ (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i)),
                          (multiBandLinearProdExpr k rest).eval h n := by
                        refine Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
      rw [hexp]
      simp only [multiBandOrdinaryFactor, multiBandErrorFactor]
      let Δ₀ := (∑ n ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k rest).eval h n) -
        ((N : ℝ) / (W : ℝ)) * multiBandOrdinaryFactor k rest
      let Δ₁ := ∑ i : Fin k,
        ((∑ n ∈ (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i)),
            (multiBandLinearProdExpr k rest).eval h n) -
          ((N : ℝ) / ((W : ℝ) * (p : ℝ))) * multiBandOrdinaryFactor k rest)
      have hΔ₁_abs : |Δ₁| ≤ (k : ℝ) * multiBandErrorFactor k rest := by
        dsimp [Δ₁]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          (∑ i : Fin k,
              |(∑ n ∈ (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i)),
                  (multiBandLinearProdExpr k rest).eval h n) -
                ((N : ℝ) / ((W : ℝ) * (p : ℝ))) * multiBandOrdinaryFactor k rest|)
              ≤ ∑ _i : Fin k, multiBandErrorFactor k rest :=
                Finset.sum_le_sum fun i _ => hslice i
          _ = (k : ℝ) * multiBandErrorFactor k rest := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrew : ((∑ n ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k rest).eval h n) +
            α * ∑ i : Fin k,
              ∑ n ∈ (wheelWindow W b₀ N).filter (fun n => p ∣ (n + h i)),
                (multiBandLinearProdExpr k rest).eval h n) -
          ((N : ℝ) / (W : ℝ)) *
            ((1 + α * ((k : ℝ) / (p : ℝ))) * multiBandOrdinaryFactor k rest) =
          Δ₀ + α * Δ₁ := by
        dsimp [Δ₀, Δ₁]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hW_ne : (W : ℝ) ≠ 0 := hW_pos.ne'
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        field_simp [hW_ne, hp_ne]
        ring
      rw [hrew]
      have htri := abs_add_le Δ₀ (α * Δ₁)
      rw [abs_mul] at htri
      have hm := mul_le_mul_of_nonneg_left hΔ₁_abs (abs_nonneg α)
      change |Δ₀| ≤ multiBandErrorFactor k rest at ih_base
      nlinarith

/-! ### Part 3: Arbitrary-Band Depth-`m` Inclusion-Exclusion Lorentz Probe Saving Theorem -/

/-- Multi-band truncated-Möbius inner sieve `U(n) = ∏_{p ∈ P_in} (1 - S_p(n))`. -/
noncomputable def multiBandInnerExpr (k : ℕ) (P_in : List ℕ) : DivisorExpr k :=
  multiBandLinearProdExpr k (P_in.map (fun p => (p, (-1 : ℝ))))

/-- Multi-band inclusion-exclusion short probe
`V(n) = (1 / 2) * (1 - ∏_{p ∈ P_in} (1 - S_p(n)))` (containing all 1-body, 2-body, ..., `r`-body
band interactions `L_i`, `-H_i H_j`, ...). -/
noncomputable def multiBandProbeExpr (k : ℕ) (P_in : List ℕ) : DivisorExpr k :=
  DivisorExpr.linComb (1 / 2) (-1 / 2) (DivisorExpr.const 1) (multiBandInnerExpr k P_in)

lemma multiBandInnerExpr_eval_zero_or_one {k g : ℕ} (h : Fin k → ℕ)
    (hinj : Function.Injective h) (hdiam : ∀ i : Fin k, h i ≤ g) :
    ∀ (P_in : List ℕ), (∀ p ∈ P_in, g < p) → (∀ p ∈ P_in, 2 ≤ p) → ∀ n : ℕ,
      (multiBandInnerExpr k P_in).eval h n = 0 ∨
        (multiBandInnerExpr k P_in).eval h n = 1
  | [], _, _, _ =>
      Or.inr (by simp [multiBandInnerExpr, multiBandLinearProdExpr, DivisorExpr.eval_const])
  | p :: ps, hgt, hge2, n => by
      have hp := bandDivisorExpr_eval_zero_or_one h hinj hdiam
        (hgt p List.mem_cons_self) (hge2 p List.mem_cons_self) n
      have hps := multiBandInnerExpr_eval_zero_or_one h hinj hdiam ps
        (fun q hq => hgt q (List.mem_cons_of_mem _ hq))
        (fun q hq => hge2 q (List.mem_cons_of_mem _ hq)) n
      unfold multiBandInnerExpr at hps ⊢
      rw [List.map_cons, multiBandLinearProdExpr_eval_cons]
      rcases hp with hp | hp <;> rcases hps with hps | hps <;>
        rw [hp, hps] <;> norm_num

/-- Pointwise evaluation of `multiBandLinearProdExpr` squared when every band has `p > g`:
`(1 + c S_q(n))^2 = 1 + (c^2 + 2 c) S_q(n)` because `S_q(n) ∈ {0, 1}`. -/
lemma multiBandOuter_sq_eq {k g : ℕ} (h : Fin k → ℕ)
    (hinj : Function.Injective h) (hdiam : ∀ i : Fin k, h i ≤ g) :
    ∀ (P_out : List (ℕ × ℝ)), (∀ qc ∈ P_out, g < qc.1) → (∀ qc ∈ P_out, 2 ≤ qc.1) → ∀ n : ℕ,
      ((multiBandLinearProdExpr k P_out).eval h n) ^ 2 =
        (multiBandLinearProdExpr k
          (P_out.map (fun qc => (qc.1, qc.2 ^ 2 + 2 * qc.2)))).eval h n
  | [], _, _, _ => by simp [multiBandLinearProdExpr, DivisorExpr.eval_const]
  | (q, c) :: rest, hgt, hge2, n => by
      have hq := bandDivisorExpr_eval_zero_or_one h hinj hdiam
        (hgt (q, c) List.mem_cons_self) (hge2 (q, c) List.mem_cons_self) n
      have hrest := multiBandOuter_sq_eq h hinj hdiam rest
        (fun qc hqc => hgt qc (List.mem_cons_of_mem _ hqc))
        (fun qc hqc => hge2 qc (List.mem_cons_of_mem _ hqc)) n
      rw [List.map_cons, multiBandLinearProdExpr_eval_cons, multiBandLinearProdExpr_eval_cons,
        mul_pow, hrest]
      congr 1
      rcases hq with hq | hq <;> rw [hq] <;> ring

/-- **Exact Arbitrary-Depth, Arbitrary-Band Lorentz Probe CRT Theorem**:
For any disjoint inner prime bands `P_in` (`p > g`), outer weighted bands `P_out` (`q > g`), and
**arbitrary tree depth `m : ℕ`**, evaluates `lorentzTreeCost (singleProbeTree m (V_IE n)) (F n) (F n - U n)`
on `wheelWindow W b₀ N` in closed form, proving exponential `2^{-m}` suppression of the multi-band
null-complement tail `1 - ∏_{p ∈ P_in} (1 - k / p)`. -/
theorem abs_sum_wheelWindow_multiBandLorentzDepth_sub_le
    {k g W : ℕ} (hW : 1 ≤ W) (b₀ N m : ℕ)
    (h : Fin k → ℕ) (hinj : Function.Injective h) (hdiam : ∀ i : Fin k, h i ≤ g)
    (P_in : List ℕ) (P_out : List (ℕ × ℝ))
    (hgt_in : ∀ p ∈ P_in, g < p) (hgt_out : ∀ qc ∈ P_out, g < qc.1)
    (hge2_in : ∀ p ∈ P_in, 2 ≤ p) (hge2_out : ∀ qc ∈ P_out, 2 ≤ qc.1)
    (hpair : (P_in ++ P_out.map Prod.fst).Pairwise Nat.Coprime)
    (hW_in : ∀ p ∈ P_in, Nat.Coprime W p)
    (hW_out : ∀ qc ∈ P_out, Nat.Coprime W qc.1) :
    let EF := multiBandLinearProdExpr k P_out
    let EU := multiBandInnerExpr k P_in
    let EV := multiBandProbeExpr k P_in
    let P_out_sq := P_out.map (fun qc => (qc.1, qc.2 ^ 2 + 2 * qc.2))
    let P_in_neg := P_in.map (fun p => (p, (-1 : ℝ)))
    |(∑ n ∈ wheelWindow W b₀ N,
        lorentzTreeCost (singleProbeTree m (EV.eval h n))
          (EF.eval h n) (EF.eval h n - EU.eval h n)) -
      ((N : ℝ) / (W : ℝ)) *
        (((1 / 2 : ℝ) ^ m + (1 - (1 / 2 : ℝ) ^ m) * multiBandOrdinaryFactor k P_in_neg) *
          multiBandOrdinaryFactor k P_out_sq)| ≤
      (1 / 2 : ℝ) ^ m * multiBandErrorFactor k P_out_sq +
        |(1 - (1 / 2 : ℝ) ^ m)| * multiBandErrorFactor k (P_in_neg ++ P_out_sq) := by
  intro EF EU EV P_out_sq P_in_neg
  have hpt : ∀ n : ℕ,
      lorentzTreeCost (singleProbeTree m (EV.eval h n))
        (EF.eval h n) (EF.eval h n - EU.eval h n) =
      (1 / 2 : ℝ) ^ m * (multiBandLinearProdExpr k P_out_sq).eval h n +
        (1 - (1 / 2 : ℝ) ^ m) *
          (multiBandLinearProdExpr k (P_in_neg ++ P_out_sq)).eval h n := by
    intro n
    have hprod_app : ∀ (L₁ L₂ : List (ℕ × ℝ)),
        (multiBandLinearProdExpr k (L₁ ++ L₂)).eval h n =
          (multiBandLinearProdExpr k L₁).eval h n * (multiBandLinearProdExpr k L₂).eval h n := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp [multiBandLinearProdExpr, DivisorExpr.eval_const]
      | cons hd tl ih =>
          rw [List.cons_append, multiBandLinearProdExpr_eval_cons,
            multiBandLinearProdExpr_eval_cons, ih, mul_assoc]
    rw [hprod_app P_in_neg P_out_sq, ← multiBandOuter_sq_eq h hinj hdiam P_out hgt_out hge2_out n]
    have hU01 := multiBandInnerExpr_eval_zero_or_one h hinj hdiam P_in hgt_in hge2_in n
    have hV_eq : EV.eval h n = (1 / 2 : ℝ) * (1 - EU.eval h n) := by
      dsimp [EV, multiBandProbeExpr]
      rw [DivisorExpr.eval_linComb, DivisorExpr.eval_const]
      ring
    rw [hV_eq]
    have hEU_def : (multiBandLinearProdExpr k P_in_neg).eval h n = EU.eval h n := rfl
    rw [hEU_def]
    rcases hU01 with h0 | h1
    · rw [h0]
      have hhalf : (1 / 2 : ℝ) * (1 - 0) = 1 / 2 := by ring
      rw [hhalf, sub_zero, (lorentzTreeCost_singleProbe_null_eq m (EF.eval h n)).1]
      ring
    · rw [h1]
      have hzero : (1 / 2 : ℝ) * (1 - 1) = 0 := by ring
      rw [hzero]
      have hcost0 : ∀ d : ℕ, ∀ x y : ℝ, lorentzTreeCost (singleProbeTree d 0) x y = x ^ 2 := by
        intro d
        induction d with
        | zero => intro x _; simp [singleProbeTree, lorentzTreeCost]
        | succ d ih =>
            intro x y
            simp only [singleProbeTree, lorentzTreeCost, neg_zero, ih]
            ring
      rw [hcost0 m]
      dsimp [EF]
      ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmap_out_sq : P_out_sq.map Prod.fst = P_out.map Prod.fst := by
    dsimp [P_out_sq]; rw [List.map_map]; rfl
  have hmap_in_neg : P_in_neg.map Prod.fst = P_in := by
    dsimp [P_in_neg]; rw [List.map_map]; exact List.map_id' P_in
  have hpair_out : (P_out_sq.map Prod.fst).Pairwise Nat.Coprime := by
    rw [hmap_out_sq]
    exact (List.pairwise_append.mp hpair).2.1
  have hpair_both : ((P_in_neg ++ P_out_sq).map Prod.fst).Pairwise Nat.Coprime := by
    rw [List.map_append, hmap_in_neg, hmap_out_sq]
    exact hpair
  have hge2_out_sq : ∀ pa ∈ P_out_sq, 2 ≤ pa.1 := by
    intro pa hpa
    rcases List.mem_map.mp hpa with ⟨qc, hqc, rfl⟩
    exact hge2_out qc hqc
  have hW_out_sq : ∀ pa ∈ P_out_sq, Nat.Coprime W pa.1 := by
    intro pa hpa
    rcases List.mem_map.mp hpa with ⟨qc, hqc, rfl⟩
    exact hW_out qc hqc
  have hge2_both : ∀ pa ∈ P_in_neg ++ P_out_sq, 2 ≤ pa.1 := by
    intro pa hpa
    rcases List.mem_append.mp hpa with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩; exact hge2_in p hp
    · exact hge2_out_sq pa h2
  have hW_both : ∀ pa ∈ P_in_neg ++ P_out_sq, Nat.Coprime W pa.1 := by
    intro pa hpa
    rcases List.mem_append.mp hpa with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩; exact hW_in p hp
    · exact hW_out_sq pa h2
  have hb1 := abs_sum_wheelWindow_multiBandLinearProd_sub_le h N P_out_sq
    hpair_out hge2_out_sq hW hW_out_sq b₀
  have hb2 := abs_sum_wheelWindow_multiBandLinearProd_sub_le h N (P_in_neg ++ P_out_sq)
    hpair_both hge2_both hW hW_both b₀
  have hord_app : multiBandOrdinaryFactor k (P_in_neg ++ P_out_sq) =
      multiBandOrdinaryFactor k P_in_neg * multiBandOrdinaryFactor k P_out_sq := by
    induction P_in_neg with
    | nil => simp [multiBandOrdinaryFactor]
    | cons hd tl ih => simp only [List.cons_append, multiBandOrdinaryFactor, ih, mul_assoc]
  rw [hord_app] at hb2
  let δ₁ := (1 / 2 : ℝ) ^ m *
    ((∑ n ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k P_out_sq).eval h n) -
      ((N : ℝ) / (W : ℝ)) * multiBandOrdinaryFactor k P_out_sq)
  let δ₂ := (1 - (1 / 2 : ℝ) ^ m) *
    ((∑ n ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k (P_in_neg ++ P_out_sq)).eval h n) -
      ((N : ℝ) / (W : ℝ)) * (multiBandOrdinaryFactor k P_in_neg * multiBandOrdinaryFactor k P_out_sq))
  have hm1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg ((1 / 2 : ℝ) ^ m))
  have hm2 := mul_le_mul_of_nonneg_left hb2 (abs_nonneg (1 - (1 / 2 : ℝ) ^ m))
  rw [← abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m)] at hm1
  rw [← abs_mul] at hm2
  change |δ₁| ≤ _ at hm1
  change |δ₂| ≤ _ at hm2
  have hrew : ((1 / 2 : ℝ) ^ m *
        (∑ x ∈ wheelWindow W b₀ N, (multiBandLinearProdExpr k P_out_sq).eval h x) +
        (1 - (1 / 2 : ℝ) ^ m) *
          (∑ x ∈ wheelWindow W b₀ N,
            (multiBandLinearProdExpr k (P_in_neg ++ P_out_sq)).eval h x)) -
      ((N : ℝ) / (W : ℝ)) *
        (((1 / 2 : ℝ) ^ m + (1 - (1 / 2 : ℝ) ^ m) * multiBandOrdinaryFactor k P_in_neg) *
          multiBandOrdinaryFactor k P_out_sq) =
      δ₁ + δ₂ := by
    dsimp [δ₁, δ₂]; ring
  rw [hrew]
  have htri := abs_add_le δ₁ δ₂
  linarith

/-! ### Part 4: Concrete 4-Band Pair-Correlated Separation at `k = 34` (`H₁ ≤ 156`) -/

def fourBandIn34 : List ℕ := [157, 163]

noncomputable def fourBandOut34 : List (ℕ × ℝ) := [(167, -1 / 2), (173, -1 / 2)]

/-- **Exact 4-Band Pair-Correlated Depth-2 CRT Coefficient at `k = 34` (`763804265 / 1478699162`)**:
Evaluating `P_in = [157, 163]` (whose probe `V_IE = (1/2)(S_{157} + S_{163} - S_{157} S_{163})`
incorporates the 2-body pair term `-S_{157} S_{163}`) and `P_out = [(167, -1/2), (173, -1/2)]` at
Depth 2 yields `763804265 / 1478699162 ≈ 0.51654`, strictly below both Maynard–Tao Depth-0
(`83485 / 115564 ≈ 0.72241`, **28.50% reduction**) and the Depth-1 coefficient (`1730560565 / 2957398324 ≈ 0.58516`). -/
theorem fourBandTrial34_depth_coefficients :
    let P_out_sq := fourBandOut34.map (fun qc => (qc.1, qc.2 ^ 2 + 2 * qc.2))
    let P_in_neg := fourBandIn34.map (fun p => (p, (-1 : ℝ)))
    multiBandOrdinaryFactor 34 P_out_sq = 83485 / 115564 ∧
      (((1 / 2 : ℝ) ^ 1 + (1 - (1 / 2 : ℝ) ^ 1) * multiBandOrdinaryFactor 34 P_in_neg) *
        multiBandOrdinaryFactor 34 P_out_sq) = 1730560565 / 2957398324 ∧
      (((1 / 2 : ℝ) ^ 2 + (1 - (1 / 2 : ℝ) ^ 2) * multiBandOrdinaryFactor 34 P_in_neg) *
        multiBandOrdinaryFactor 34 P_out_sq) = 763804265 / 1478699162 ∧
      (763804265 / 1478699162 : ℝ) < 1730560565 / 2957398324 ∧
      (1730560565 / 2957398324 : ℝ) < 83485 / 115564 := by
  simp only [fourBandOut34, fourBandIn34, List.map, multiBandOrdinaryFactor]
  norm_num

/-- **Unconditional Finite-`N` 4-Band Pair-Correlated Strict Separation at `k = 34` (`H₁ ≤ 156`)**:
For every sufficiently large `N` (explicitly `N ≥ 16821699789`) and **every** arbitrary Depth-1
oracle probe function `V_any : ℕ → ℝ`, our concrete prime-blind 4-band pair-correlated Depth-2
probe `multiBandProbeExpr 34 fourBandIn34` (`(1/2)(S_{157} + S_{163} - S_{157} S_{163})`) achieves
a strictly smaller finite ordinary cost sum on `wheelWindow 210 167 N`. -/
theorem fourBandTrial34_depthTwo_lt_any_depthOne
    {N : ℕ} (hN : 16821699789 ≤ N) (V_any : ℕ → ℝ) :
    let EF := multiBandLinearProdExpr 34 fourBandOut34
    let EU := multiBandInnerExpr 34 fourBandIn34
    let EV := multiBandProbeExpr 34 fourBandIn34
    (∑ n ∈ wheelWindow 210 167 N,
        lorentzTreeCost (singleProbeTree 2 (EV.eval narrowTuple34Vec n))
          (EF.eval narrowTuple34Vec n)
          (EF.eval narrowTuple34Vec n - EU.eval narrowTuple34Vec n)) <
      ∑ n ∈ wheelWindow 210 167 N,
        lorentzTreeCost (singleProbeTree 1 (V_any n))
          (EF.eval narrowTuple34Vec n)
          (EF.eval narrowTuple34Vec n - EU.eval narrowTuple34Vec n) := by
  intro EF EU EV
  have hd2 := (abs_le.mp (abs_sum_wheelWindow_multiBandLorentzDepth_sub_le
    (k := 34) (g := 156) (W := 210) (by decide) 167 N 2
    narrowTuple34Vec injective_narrowTuple34Vec narrowTuple34Vec_le_156
    fourBandIn34 fourBandOut34
    (by simp [fourBandIn34])
    (fun qc hqc => by
      simp only [fourBandOut34, List.mem_cons, List.not_mem_nil, or_false] at hqc
      rcases hqc with rfl | rfl <;> decide)
    (by simp [fourBandIn34])
    (fun qc hqc => by
      simp only [fourBandOut34, List.mem_cons, List.not_mem_nil, or_false] at hqc
      rcases hqc with rfl | rfl <;> decide)
    (by simp only [fourBandIn34, fourBandOut34, List.map, List.cons_append, List.nil_append]; decide)
    (by simp only [fourBandIn34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq]; decide)
    (fun qc hqc => by
      simp only [fourBandOut34, List.mem_cons, List.not_mem_nil, or_false] at hqc
      rcases hqc with rfl | rfl <;> decide))).2
  have hq := sum_levelOne_cost_ge_quartic_envelope (wheelWindow 210 167 N) (fun _ => 1)
    (EF.eval narrowTuple34Vec)
    (fun n => EF.eval narrowTuple34Vec n - EU.eval narrowTuple34Vec n)
    V_any (fun _ _ => zero_le_one)
  simp only [one_mul] at hq
  let P_out_sq : List (ℕ × ℝ) := [(167, -3 / 4), (173, -3 / 4)]
  let P_out_lb : List (ℕ × ℝ) := [(167, -15 / 16), (173, -15 / 16)]
  let P_in_neg : List (ℕ × ℝ) := [(157, -1), (163, -1)]
  have hpt_lb : ∀ n : ℕ,
      (1 / 2 : ℝ) * (multiBandLinearProdExpr 34 P_out_sq).eval narrowTuple34Vec n -
        (1 / 2 : ℝ) * (multiBandLinearProdExpr 34 (P_in_neg ++ P_out_sq)).eval narrowTuple34Vec n +
        (multiBandLinearProdExpr 34 (P_in_neg ++ P_out_lb)).eval narrowTuple34Vec n ≤
      (EF.eval narrowTuple34Vec n) ^ 4 /
        ((EF.eval narrowTuple34Vec n) ^ 2 +
          (EF.eval narrowTuple34Vec n - EU.eval narrowTuple34Vec n) ^ 2) := by
    intro n
    have hU := multiBandInnerExpr_eval_zero_or_one narrowTuple34Vec
      injective_narrowTuple34Vec narrowTuple34Vec_le_156 fourBandIn34
      (by simp [fourBandIn34]) (by simp [fourBandIn34]) n
    have hs167 := bandDivisorExpr_eval_zero_or_one narrowTuple34Vec
      injective_narrowTuple34Vec narrowTuple34Vec_le_156 (by decide : 156 < 167) (by decide) n
    have hs173 := bandDivisorExpr_eval_zero_or_one narrowTuple34Vec
      injective_narrowTuple34Vec narrowTuple34Vec_le_156 (by decide : 156 < 173) (by decide) n
    have hprod_app : ∀ (L₁ L₂ : List (ℕ × ℝ)),
        (multiBandLinearProdExpr 34 (L₁ ++ L₂)).eval narrowTuple34Vec n =
          (multiBandLinearProdExpr 34 L₁).eval narrowTuple34Vec n *
            (multiBandLinearProdExpr 34 L₂).eval narrowTuple34Vec n := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp [multiBandLinearProdExpr, DivisorExpr.eval_const]
      | cons hd tl ih =>
          rw [List.cons_append, multiBandLinearProdExpr_eval_cons,
            multiBandLinearProdExpr_eval_cons, ih, mul_assoc]
    rw [hprod_app P_in_neg P_out_sq, hprod_app P_in_neg P_out_lb]
    have hEU_eq : (multiBandLinearProdExpr 34 P_in_neg).eval narrowTuple34Vec n =
        EU.eval narrowTuple34Vec n := rfl
    rw [hEU_eq]
    simp only [EF, fourBandOut34, P_out_sq, P_out_lb,
      multiBandLinearProdExpr, DivisorExpr.eval_mul, DivisorExpr.eval_linComb,
      DivisorExpr.eval_const]
    rcases hU with hU | hU <;> rcases hs167 with h3 | h3 <;> rcases hs173 with h4 | h4 <;>
      rw [hU, h3, h4] <;> norm_num
  have hsum_lb := Finset.sum_le_sum fun n (_ : n ∈ wheelWindow 210 167 N) => hpt_lb n
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lb
  have e1 := abs_sum_wheelWindow_multiBandLinearProd_sub_le (k := 34) narrowTuple34Vec N P_out_sq
    (by simp [P_out_sq]; decide)
    (fun pa hpa => by simp [P_out_sq] at hpa; rcases hpa with rfl | rfl <;> decide)
    (by decide : 1 ≤ 210)
    (fun pa hpa => by simp [P_out_sq] at hpa; rcases hpa with rfl | rfl <;> decide) 167
  have e2 := abs_sum_wheelWindow_multiBandLinearProd_sub_le (k := 34) narrowTuple34Vec N
    (P_in_neg ++ P_out_sq)
    (by simp [P_in_neg, P_out_sq]; decide)
    (fun pa hpa => by
      simp [P_in_neg, P_out_sq] at hpa
      rcases hpa with rfl | rfl | rfl | rfl <;> decide)
    (by decide : 1 ≤ 210)
    (fun pa hpa => by
      simp [P_in_neg, P_out_sq] at hpa
      rcases hpa with rfl | rfl | rfl | rfl <;> decide) 167
  have e3 := abs_sum_wheelWindow_multiBandLinearProd_sub_le (k := 34) narrowTuple34Vec N
    (P_in_neg ++ P_out_lb)
    (by simp [P_in_neg, P_out_lb]; decide)
    (fun pa hpa => by
      simp [P_in_neg, P_out_lb] at hpa
      rcases hpa with rfl | rfl | rfl | rfl <;> decide)
    (by decide : 1 ≤ 210)
    (fun pa hpa => by
      simp [P_in_neg, P_out_lb] at hpa
      rcases hpa with rfl | rfl | rfl | rfl <;> decide) 167
  simp only [fourBandOut34, fourBandIn34, P_out_sq, P_out_lb, P_in_neg, List.map,
    List.cons_append, List.nil_append, multiBandOrdinaryFactor, multiBandErrorFactor] at hd2 e1 e2 e3
  norm_num at hd2 e1 e2 e3
  have e1_lo := (abs_le.mp e1).1
  have e2_hi := (abs_le.mp e2).2
  have e3_lo := (abs_le.mp e3).1
  simp only [EF, EU, EV, fourBandOut34, fourBandIn34, P_out_sq, P_out_lb, P_in_neg,
    List.cons_append, List.nil_append] at hsum_lb hq ⊢
  have hneg12 : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  have hneg34 : (-3 / 4 : ℝ) = -(3 / 4 : ℝ) := by norm_num
  have hneg15 : (-15 / 16 : ℝ) = -(15 / 16 : ℝ) := by norm_num
  rw [hneg12] at hq ⊢
  rw [hneg34, hneg15] at hsum_lb
  have hN_cast : (16821699789 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

end TruthMines.TwinPrimeParityBarrier
