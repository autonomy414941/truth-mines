module

public import Mathlib.Order.LiminfLimsup
public import TruthMines.Results.ErdosPrimePowerCofactorValues.CollisionMoments

/-!
# Explicit Positive-Density Lower Bound $\liminf_{x \to \infty} V(x) / x \ge 10^{-12}$

This module combines the two-linear-form Selberg $\Lambda^2$ sieve bound
(`twoLinearFormsPrimeCount_le` from `TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms`) with
the three-tier factored candidate family $\mathcal{A}_Y = \mathcal{E}_Y \cdot \mathcal{T}_Y \cdot
\mathcal{R}_Y$ and off-diagonal collision moment bounds (`sum_sameC_collision_weight_le` and
`sum_diffC_collision_weight_le` from `CollisionMoments.lean`) to prove an explicit unconditional
positive lower density for Erdős's prime-power cofactor sum $w_1(n)$:

* `pairCollisionCount_le`: for distinct pairs $(c, r) \ne (d, s)$ in $\mathcal{C}_Y \times
  \mathcal{R}_Y$, minimal-$p_0$ lattice parameterization reduces outer-prime collisions
  $w_1(c r p) = w_1(d s q)$ to `twoLinearFormsPrimeCount_le` at cutoff $z = Y^{10^{10}}$.
* `exists_valueCount_ge_one_trillionth`: there exists an explicit $x_0 \ge 1$ such that
  $V(x) \ge 10^{-12} x$ for all $x \ge x_0$ (answering Campbell's Section 4 call in
  `arXiv:2611.07617v1` for explicit lower bounds on $\liminf_{x \to \infty} V(x) / x$, where
  Section 4 remarked without proof details that his construction yields $> 3 \times 10^{-20}$).
* `liminf_valueCount_div_ge`: $\liminf_{x \to \infty} V(x) / x \ge 10^{-12}$.
-/

public noncomputable section

open Finset Filter
open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.Results.ErdosPrimePowerCofactorValues

/-! ### 1. Scale window, candidate triples, and multiplicative helpers on `tailTotientSq` -/

/-- Integer scale $X_Y = Y^K$ (`K = scaleK = 20521000000`). -/
@[expose] def scaleX (Y : ℕ) : ℕ := Y ^ scaleK

/-- Outer prime window $P_Y(a) = \{p \in (X_Y / (64 a), X_Y / a] : p \text{ prime}\}$. -/
@[expose] def outerPrimes (Y a : ℕ) : Finset ℕ :=
  let Q : ℝ := ((scaleX Y : ℕ) : ℝ) / (a : ℝ)
  (Finset.Icc (1 : ℕ) ⌊Q⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ Q / 64 < (p : ℝ))

/-- Factored candidate pair set $\mathcal{I}_Y = \mathcal{C}_Y \times \mathcal{R}_Y$. -/
@[expose] def candPairs (Y : ℕ) : Finset (ℕ × ℕ) :=
  (candC Y) ×ˢ (candR Y)

/-- Full set of candidate triples $((c, r), p)$ with $(c, r) \in \mathcal{I}_Y$ and
$p \in P_Y(c r)$. -/
@[expose] def candTriples (Y : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (candPairs Y).biUnion (fun cr ↦ (outerPrimes Y (cr.1 * cr.2)).image (fun p ↦ (cr, p)))

private lemma one_le_tailTotientSq_term {n p : ℕ} (hp : p ∈ tailPrimeFactors n) :
    (1 : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
  have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_tailPrimeFactors.mp hp).2.2.2
  have h1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [one_le_div (by linarith)]; linarith
  nlinarith

private lemma one_le_tailTotientSq' (n : ℕ) : (1 : ℝ) ≤ tailTotientSq n := by
  unfold tailTotientSq
  calc (1 : ℝ) = ∏ _p ∈ tailPrimeFactors n, (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ tailPrimeFactors n, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun _ hp ↦ one_le_tailTotientSq_term hp

private lemma sum_biUnion_le_aux {α β : Type*} [DecidableEq β] (s : Finset α)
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

/-! ### 2. Cofactor evaluations and first-moment lower bound on `candTriples Y` -/

theorem cofactorSum_candPair {Y c r : ℕ} (hY : 2 ≤ Y) (hc : c ∈ candC Y) (hr : r ∈ candR Y) :
    primePowerCofactorSum (c * r) = r * primePowerCofactorSum c + c := by
  rcases candC_props hY hc with ⟨hc1, _, hc_le, _, _, _⟩
  rcases candR_props hr with ⟨hr_pr, hr_gt, _⟩
  have hc_lt_r : c < r :=
    lt_of_le_of_lt hc_le (lt_of_lt_of_le
      (Nat.pow_lt_pow_right (lt_of_lt_of_le one_lt_two hY)
        (by decide : expBE + expBT < expAR)) hr_gt.le)
  have hr_not_c : ¬ r ∣ c := fun hd ↦ not_lt_of_ge (Nat.le_of_dvd hc1 hd) hc_lt_r
  exact primePowerCofactorSum_mul_prime hc1 hr_pr hr_not_c

theorem outerPrimes_props {Y c r p : ℕ} (hY : 10 ^ 20 ≤ Y)
    (hc : c ∈ candC Y) (hr : r ∈ candR Y) (hp : p ∈ outerPrimes Y (c * r)) :
    p.Prime ∧ Y ^ expMR < p ∧ 1 ≤ (c * r) * p ∧ (c * r) * p ≤ scaleX Y ∧
      primePowerCofactorSum ((c * r) * p) = p * (r * primePowerCofactorSum c + c) + c * r := by
  have hY2 : 2 ≤ Y := (by norm_num : 2 ≤ 10 ^ 20).trans hY
  have hY_pos : 0 < Y := by omega
  have ha_mem : c * r ∈ candA Y := mem_image.mpr ⟨(c, r), mem_product.mpr ⟨hc, hr⟩, rfl⟩
  rcases candA_props hY2 ha_mem with ⟨ha1, ha_le, _, _⟩
  rcases mem_filter.mp hp with ⟨hpI, hp_pr, hp_gt⟩
  have hp_le_fl : p ≤ ⌊((scaleX Y : ℕ) : ℝ) / ((c * r : ℕ) : ℝ)⌋₊ := (mem_Icc.mp hpI).2
  have hQ_ge : ((Y ^ (expMR + 1) : ℕ) : ℝ) ≤ ((scaleX Y : ℕ) : ℝ) / ((c * r : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < ((c * r : ℕ) : ℝ))]
    have hnat : Y ^ (expMR + 1) * (c * r) ≤ scaleX Y := by
      calc Y ^ (expMR + 1) * (c * r)
          ≤ Y ^ (expMR + 1) * Y ^ expBA := Nat.mul_le_mul_left _ ha_le
        _ = Y ^ (expMR + 1 + expBA) := (pow_add Y (expMR + 1) expBA).symm
        _ ≤ Y ^ scaleK := Nat.pow_le_pow_right hY_pos
            (by decide : expMR + 1 + expBA ≤ scaleK)
    exact_mod_cast hnat
  have hMR_lt_p : Y ^ expMR < p := by
    have h64 : (64 : ℝ) < (Y : ℝ) := by
      have : (64 : ℕ) < 10 ^ 20 := by norm_num
      exact_mod_cast this.trans_le hY
    have h1 : ((Y ^ expMR : ℕ) : ℝ) < (((scaleX Y : ℕ) : ℝ) / ((c * r : ℕ) : ℝ)) / 64 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
      have hpow_succ : ((Y ^ (expMR + 1) : ℕ) : ℝ) = ((Y ^ expMR : ℕ) : ℝ) * (Y : ℝ) := by
        rw [pow_succ]; push_cast; ring
      have hpos_MR : (0 : ℝ) < ((Y ^ expMR : ℕ) : ℝ) := by
        exact_mod_cast (pow_pos hY_pos expMR)
      nlinarith
    exact_mod_cast h1.trans hp_gt
  have ha_lt_p : c * r < p :=
    lt_of_le_of_lt (ha_le.trans (Nat.pow_le_pow_right hY_pos (by decide : expBA ≤ expMR))) hMR_lt_p
  have hp_not_a : ¬ p ∣ c * r := fun hd ↦ not_lt_of_ge (Nat.le_of_dvd ha1 hd) ha_lt_p
  have hap_le : (c * r) * p ≤ scaleX Y := by
    have h1 : (p : ℝ) ≤ ((scaleX Y : ℕ) : ℝ) / ((c * r : ℕ) : ℝ) :=
      (by exact_mod_cast hp_le_fl : (p : ℝ) ≤ _).trans
        (Nat.floor_le (by positivity))
    have h2 : (((c * r) * p : ℕ) : ℝ) ≤ ((scaleX Y : ℕ) : ℝ) := by
      rw [Nat.cast_mul, mul_comm]
      exact (le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < ((c * r : ℕ) : ℝ))).mp h1
    exact_mod_cast h2
  refine ⟨hp_pr, hMR_lt_p, Nat.mul_pos ha1 hp_pr.pos, hap_le, ?_⟩
  rw [primePowerCofactorSum_mul_prime ha1 hp_pr hp_not_a, cofactorSum_candPair hY2 hc hr]

theorem card_candTriples_eq (Y : ℕ) :
    (candTriples Y).card = ∑ cr ∈ candPairs Y, (outerPrimes Y (cr.1 * cr.2)).card := by
  classical
  unfold candTriples
  have hdisj : Set.PairwiseDisjoint (↑(candPairs Y) : Set (ℕ × ℕ))
      (fun cr : ℕ × ℕ ↦ (outerPrimes Y (cr.1 * cr.2)).image (fun p ↦ (cr, p))) := by
    intro cr₁ _ cr₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨p₁, _, rfl⟩
    rcases mem_image.mp hx2 with ⟨p₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun cr _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
    (Prod.mk.inj h).2

theorem card_candTriples_ge {Y : ℕ} (hY : 10 ^ 20 ≤ Y) :
    ((1071 : ℝ) / (80 * (scaleK : ℝ))) * ((scaleX Y : ℕ) : ℝ) ≤
      ((candTriples Y).card : ℝ) := by
  have hY_num : 50000000000 ≤ Y := (by norm_num : 50000000000 ≤ 10 ^ 20).trans hY
  have hY2 : 2 ≤ Y := by omega
  have hY_pos : 0 < Y := by omega
  have hlogY_pos : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hK_pos : (0 : ℝ) < (scaleK : ℝ) := by norm_num [scaleK]
  have hX_pos : (0 : ℝ) < ((scaleX Y : ℕ) : ℝ) := by
    unfold scaleX; exact_mod_cast pow_pos hY_pos scaleK
  have hlogX : Real.log ((scaleX Y : ℕ) : ℝ) = (scaleK : ℝ) * Real.log (Y : ℝ) := by
    unfold scaleX; rw [Nat.cast_pow, Real.log_pow]
  have hterm : ∀ cr ∈ candPairs Y,
      (((17 / 20 : ℝ) * ((scaleX Y : ℕ) : ℝ)) / ((scaleK : ℝ) * Real.log (Y : ℝ))) *
        ((1 : ℝ) / ((cr.1 * cr.2 : ℕ) : ℝ)) ≤
      ((outerPrimes Y (cr.1 * cr.2)).card : ℝ) := by
    intro cr hcr
    rcases mem_product.mp hcr with ⟨hc, hr⟩
    have ha_mem : cr.1 * cr.2 ∈ candA Y := mem_image.mpr ⟨cr, hcr, rfl⟩
    rcases candA_props hY2 ha_mem with ⟨ha1, ha_le, _, _⟩
    let Q : ℝ := ((scaleX Y : ℕ) : ℝ) / ((cr.1 * cr.2 : ℕ) : ℝ)
    have hQ_ge : 15500 ≤ Q := by
      dsimp [Q]
      rw [le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < ((cr.1 * cr.2 : ℕ) : ℝ))]
      have hnat : 15500 * (cr.1 * cr.2) ≤ scaleX Y := by
        calc 15500 * (cr.1 * cr.2) ≤ Y * Y ^ expBA :=
              Nat.mul_le_mul ((by norm_num : 15500 ≤ 10 ^ 20).trans hY) ha_le
          _ = Y ^ (expBA + 1) := by rw [pow_succ']
          _ ≤ Y ^ scaleK := Nat.pow_le_pow_right hY_pos (by decide : expBA + 1 ≤ scaleK)
      exact_mod_cast hnat
    have hQ_le_X : Q ≤ ((scaleX Y : ℕ) : ℝ) :=
      div_le_self hX_pos.le (by exact_mod_cast ha1)
    have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
    have hlogQ_le : Real.log Q ≤ (scaleK : ℝ) * Real.log (Y : ℝ) :=
      hlogX ▸ Real.log_le_log (by linarith) hQ_le_X
    have hcard := outer_primes_card_ge hQ_ge
    change (17 / 20 : ℝ) * (Q / Real.log Q) ≤ ((outerPrimes Y (cr.1 * cr.2)).card : ℝ) at hcard
    refine le_trans ?_ hcard
    have hdiv : Q / ((scaleK : ℝ) * Real.log (Y : ℝ)) ≤ Q / Real.log Q :=
      div_le_div_of_nonneg_left (by linarith) hlogQ_pos hlogQ_le
    calc (((17 / 20 : ℝ) * ((scaleX Y : ℕ) : ℝ)) / ((scaleK : ℝ) * Real.log (Y : ℝ))) *
          ((1 : ℝ) / ((cr.1 * cr.2 : ℕ) : ℝ))
        = (17 / 20 : ℝ) * (Q / ((scaleK : ℝ) * Real.log (Y : ℝ))) := by
          dsimp [Q]; ring
      _ ≤ (17 / 20 : ℝ) * (Q / Real.log Q) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
  rw [card_candTriples_eq, Nat.cast_sum]
  have hsumA : (63 / 4 : ℝ) * Real.log (Y : ℝ) ≤
      ∑ cr ∈ candPairs Y, (1 : ℝ) / ((cr.1 * cr.2 : ℕ) : ℝ) := by
    have heq : (∑ a ∈ candA Y, (1 : ℝ) / (a : ℝ)) =
        ∑ cr ∈ candPairs Y, (1 : ℝ) / ((cr.1 * cr.2 : ℕ) : ℝ) :=
      Finset.sum_image (injOn_candA Y hY2)
    rw [← heq]
    exact sum_candA_inv_ge hY_num
  calc ((1071 : ℝ) / (80 * (scaleK : ℝ))) * ((scaleX Y : ℕ) : ℝ)
      = ((((17 / 20 : ℝ) * ((scaleX Y : ℕ) : ℝ)) / ((scaleK : ℝ) * Real.log (Y : ℝ))) *
          ((63 / 4 : ℝ) * Real.log (Y : ℝ))) := by
        field_simp [hK_pos.ne', hlogY_pos.ne']; ring
    _ ≤ ((((17 / 20 : ℝ) * ((scaleX Y : ℕ) : ℝ)) / ((scaleK : ℝ) * Real.log (Y : ℝ))) *
          ∑ cr ∈ candPairs Y, (1 : ℝ) / ((cr.1 * cr.2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumA (by positivity)
    _ ≤ ∑ cr ∈ candPairs Y, ((outerPrimes Y (cr.1 * cr.2)).card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm

/-! ### 3. Two-linear-form Selberg $\Lambda^2$ bound on off-diagonal pair collisions -/

set_option maxHeartbeats 800000 in
theorem pairCollisionCount_le {Y c r d s : ℕ} (hY : 10 ^ 20 ≤ Y)
    (hc : c ∈ candC Y) (hr : r ∈ candR Y) (hd : d ∈ candC Y) (hs : s ∈ candR Y)
    (hne : (c, r) ≠ (d, s)) :
    ((((outerPrimes Y (c * r)) ×ˢ (outerPrimes Y (d * s))).filter
        (fun pq ↦ primePowerCofactorSum ((c * r) * pq.1) =
          primePowerCofactorSum ((d * s) * pq.2))).card : ℝ) ≤
      ((225 / 8 : ℝ) / (((expZHalf : ℝ) * Real.log (Y : ℝ)) ^ 2)) *
        ((scaleX Y : ℕ) : ℝ) * collisionPairWeight c r d s +
      2 * ((Y ^ expZ : ℕ) : ℝ) +
      (((Y ^ expZ : ℕ) : ℝ)) ^ 2 * (1 + Real.log (((Y ^ expZ : ℕ) : ℝ))) ^ 4 := by
  classical
  have hY2 : 2 ≤ Y := (by norm_num : 2 ≤ 10 ^ 20).trans hY
  have hY_pos : 0 < Y := by omega
  have hlogY_pos : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  let a := c * r
  let b := d * s
  let u := r * primePowerCofactorSum c + c
  let v := s * primePowerCofactorSum d + d
  let g := Nat.gcd u v
  let diff := ((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)).natAbs
  let z : ℕ := Y ^ expZ
  have hz1 : 1 ≤ z := Nat.one_le_pow expZ Y hY_pos
  have hrem_nn : 0 ≤ 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
    have : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast hz1)
    positivity
  let Kset := ((outerPrimes Y a) ×ˢ (outerPrimes Y b)).filter
    (fun pq ↦ primePowerCofactorSum (a * pq.1) = primePowerCofactorSum (b * pq.2))
  change (Kset.card : ℝ) ≤ _
  by_cases hKne : Kset.Nonempty
  · rcases candC_props hY2 hc with ⟨hc1, _, _, _, _, _⟩
    rcases candC_props hY2 hd with ⟨hd1, _, hd_le, h2d, h4d, _⟩
    rcases candR_props hs with ⟨hs_pr, _, hs_le⟩
    have ha_ne_b : a ≠ b := fun hab ↦
      hne (@injOn_candA Y hY2 (c, r) (mem_product.mpr ⟨hc, hr⟩)
        (d, s) (mem_product.mpr ⟨hd, hs⟩) hab)
    have hdiff_pos : 1 ≤ diff := by
      dsimp [diff]
      refine Int.natAbs_pos.mpr (sub_ne_zero.mpr fun heq ↦ ha_ne_b ?_)
      have : b = a := by exact_mod_cast heq
      exact this.symm
    have hu_pos : 1 ≤ u := by dsimp [u]; omega
    have hv_pos : 1 ≤ v := by dsimp [v]; omega
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left v hu_pos
    let u₀ := u / g
    let v₀ := v / g
    have hu_eq : g * u₀ = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
    have hv_eq : g * v₀ = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
    have hu₀_pos : 1 ≤ u₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hu_eq; omega
    have hv₀_pos : 1 ≤ v₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hv_eq; omega
    have hcop_uv₀ : u₀.Coprime v₀ := Nat.coprime_div_gcd_div_gcd hg_pos
    -- `v ≤ Y ^ expMR` and `b ≤ 2 * v`
    have hv_le_MR : v ≤ Y ^ expMR := by
      have hpf_d : d.primeFactors.card ≤ d := by
        have hsub : d.primeFactors ⊆ Finset.Icc 1 d := fun p hp ↦
          mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
            Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hwd_le : primePowerCofactorSum d ≤ d * d :=
        (primePowerCofactorSum_le_mul_card_primeFactors d).trans (Nat.mul_le_mul_left d hpf_d)
      calc s * primePowerCofactorSum d + d
          ≤ Y ^ expBR * (Y ^ (expBE + expBT) * Y ^ (expBE + expBT)) + Y ^ (expBE + expBT) :=
            Nat.add_le_add (Nat.mul_le_mul hs_le (hwd_le.trans (Nat.mul_le_mul hd_le hd_le))) hd_le
        _ ≤ Y ^ (expBR + 2 * (expBE + expBT)) + Y ^ (expBR + 2 * (expBE + expBT)) :=
            Nat.add_le_add
              (by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right hY_pos (by decide))
              (Nat.pow_le_pow_right hY_pos (by decide))
        _ = 2 * Y ^ (expBR + 2 * (expBE + expBT)) := (two_mul _).symm
        _ ≤ Y * Y ^ (expBR + 2 * (expBE + expBT)) := Nat.mul_le_mul_right _ hY2
        _ = Y ^ (expBR + 2 * (expBE + expBT) + 1) := by rw [pow_succ']
        _ ≤ Y ^ expMR := Nat.pow_le_pow_right hY_pos
            (by decide : expBR + 2 * (expBE + expBT) + 1 ≤ expMR)
    have hb_le_2v : b ≤ 2 * v := by
      have hhalf := half_le_primePowerCofactorSum_of_two_exact h2d h4d
      have hd_div : 2 * (d / 2) = d := Nat.mul_div_cancel' h2d
      calc b = (2 * (d / 2)) * s := by dsimp [b]; rw [hd_div]
        _ = 2 * (s * (d / 2)) := by ring
        _ ≤ 2 * (s * primePowerCofactorSum d) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left s hhalf)
        _ ≤ 2 * v := by dsimp [v]; omega
    -- Choose minimal `p₀` in `Kset.image Prod.fst`
    let P0 := Kset.image Prod.fst
    let p₀ := P0.min' (hKne.image Prod.fst)
    have hp₀_memP0 : p₀ ∈ P0 := Finset.min'_mem P0 (hKne.image Prod.fst)
    rcases mem_image.mp hp₀_memP0 with ⟨⟨p₀_raw, q₀⟩, hpq₀_mem, hp₀_eq⟩
    dsimp at hp₀_eq
    have hpq₀_mem' : (p₀, q₀) ∈ Kset := hp₀_eq ▸ hpq₀_mem
    rcases mem_filter.mp hpq₀_mem' with ⟨hpq₀_prod, heq₀⟩
    rcases mem_product.mp hpq₀_prod with ⟨hp₀_out, hq₀_out⟩
    dsimp at heq₀ hp₀_out hq₀_out
    rcases outerPrimes_props hY hc hr hp₀_out with ⟨_, hMR_lt_p₀, _, _, hw_p₀⟩
    rcases outerPrimes_props hY hd hs hq₀_out with ⟨_, _, _, _, hw_q₀⟩
    have hv₀_le_p₀ : v₀ ≤ p₀ :=
      ((Nat.div_le_self v g).trans hv_le_MR).trans hMR_lt_p₀.le
    have hlin₀ : p₀ * u + a = q₀ * v + b := by
      have := heq₀; dsimp [a, b, u, v] at this ⊢
      rwa [hw_p₀, hw_q₀] at this
    have hdvd_diff : g ∣ diff := by
      have hid_int : (d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ) =
          (p₀ : ℤ) * (u : ℤ) - (q₀ : ℤ) * (v : ℤ) := by
        have hZ : ((p₀ * u + a : ℕ) : ℤ) = ((q₀ * v + b : ℕ) : ℤ) :=
          congrArg (Nat.cast : ℕ → ℤ) hlin₀
        dsimp [a, b] at hZ; linarith
      have hgu : (g : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u v)
      have hgv : (g : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u v)
      have hgZ : (g : ℤ) ∣ (d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ) := by
        rw [hid_int]
        exact dvd_sub (dvd_mul_of_dvd_right hgu _) (dvd_mul_of_dvd_right hgv _)
      exact Int.natCast_dvd.mp hgZ
    -- Set up the two linear forms `L_0(n) = v₀ n + (p₀ - v₀)` and `L_1(n) = u₀ n + (q₀ - u₀)`
    let a₀ : ℤ := (v₀ : ℤ)
    let b₀ : ℤ := (p₀ : ℤ) - (v₀ : ℤ)
    let a₁ : ℤ := (u₀ : ℤ)
    let b₁ : ℤ := (q₀ : ℤ) - (u₀ : ℤ)
    let y : ℝ := (2 * ((scaleX Y : ℕ) : ℝ) * (g : ℝ)) / ((a : ℝ) * (b : ℝ))
    have ha_pos : 1 ≤ a := Nat.mul_pos hc1 (candR_props hr).1.pos
    have hb_pos : 1 ≤ b := Nat.mul_pos hd1 hs_pr.pos
    have hy_nn : 0 ≤ y := by dsimp [y]; positivity
    have hcard_le_sieve : Kset.card ≤ linearFormsPrimeCount 2 ![a₀, a₁] ![b₀, b₁] y := by
      have hparam : ∀ pq ∈ Kset,
          p₀ ≤ pq.1 ∧ q₀ ≤ pq.2 ∧
            pq.1 = p₀ + ((pq.1 - p₀) / v₀) * v₀ ∧
            pq.2 = q₀ + ((pq.1 - p₀) / v₀) * u₀ := by
        rintro ⟨p, q⟩ hpq
        have hp_ge : p₀ ≤ p := Finset.min'_le P0 p (mem_image.mpr ⟨(p, q), hpq, rfl⟩)
        rcases mem_filter.mp hpq with ⟨hpq_prod, heq⟩
        rcases mem_product.mp hpq_prod with ⟨hp_out, hq_out⟩
        dsimp at heq hp_out hq_out
        rcases outerPrimes_props hY hc hr hp_out with ⟨_, _, _, _, hw_p⟩
        rcases outerPrimes_props hY hd hs hq_out with ⟨_, _, _, _, hw_q⟩
        have hlin : p * u + a = q * v + b := by
          have := heq; dsimp [a, b, u, v] at this ⊢; rwa [hw_p, hw_q] at this
        have hq_ge : q₀ ≤ q := by
          have : q₀ * v + b ≤ q * v + b := by
            rw [← hlin₀, ← hlin]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right u hp_ge) a
          have hmul : q₀ * v ≤ q * v := Nat.le_of_add_le_add_right this
          exact (Nat.mul_le_mul_right_iff hv_pos).mp hmul
        have hsub_uv : (p - p₀) * u = (q - q₀) * v := by
          have hZ : ((p : ℤ) - (p₀ : ℤ)) * (u : ℤ) = ((q : ℤ) - (q₀ : ℤ)) * (v : ℤ) := by
            have h1 := congrArg (Nat.cast : ℕ → ℤ) hlin
            have h0 := congrArg (Nat.cast : ℕ → ℤ) hlin₀
            push_cast at h1 h0; linarith
          have hsubp : ((p - p₀ : ℕ) : ℤ) = (p : ℤ) - (p₀ : ℤ) := Nat.cast_sub hp_ge
          have hsubq : ((q - q₀ : ℕ) : ℤ) = (q : ℤ) - (q₀ : ℤ) := Nat.cast_sub hq_ge
          rw [← hsubp, ← hsubq] at hZ
          exact_mod_cast hZ
        have hsub_u0v0 : (p - p₀) * u₀ = (q - q₀) * v₀ := by
          have : g * ((p - p₀) * u₀) = g * ((q - q₀) * v₀) := by
            calc g * ((p - p₀) * u₀) = (p - p₀) * (g * u₀) := by ring
              _ = (p - p₀) * u := by rw [hu_eq]
              _ = (q - q₀) * v := hsub_uv
              _ = (q - q₀) * (g * v₀) := by rw [hv_eq]
              _ = g * ((q - q₀) * v₀) := by ring
          exact Nat.eq_of_mul_eq_mul_left hg_pos this
        have hv₀_dvd : v₀ ∣ p - p₀ :=
          hcop_uv₀.symm.dvd_of_dvd_mul_right ⟨q - q₀, by rw [hsub_u0v0, mul_comm]⟩
        have hk_v0 : ((p - p₀) / v₀) * v₀ = p - p₀ := Nat.div_mul_cancel hv₀_dvd
        have hk_u0 : ((p - p₀) / v₀) * u₀ = q - q₀ := by
          have : (((p - p₀) / v₀) * u₀) * v₀ = (q - q₀) * v₀ := by
            calc (((p - p₀) / v₀) * u₀) * v₀ = (((p - p₀) / v₀) * v₀) * u₀ := by ring
              _ = (p - p₀) * u₀ := by rw [hk_v0]
              _ = (q - q₀) * v₀ := hsub_u0v0
          exact Nat.eq_of_mul_eq_mul_right hv₀_pos this
        exact ⟨hp_ge, hq_ge, by dsimp; rw [hk_v0]; exact (Nat.add_sub_of_le hp_ge).symm,
          by dsimp; rw [hk_u0]; exact (Nat.add_sub_of_le hq_ge).symm⟩
      refine Finset.card_le_card_of_injOn (fun pq : ℕ × ℕ ↦ (pq.1 - p₀) / v₀ + 1)
        (fun pq hpq ↦ ?_) (fun pq₁ h1 pq₂ h2 heq_n ↦ ?_)
      · rcases pq with ⟨p, q⟩
        rcases hparam (p, q) hpq with ⟨_, _, hp_eq, hq_eq⟩
        dsimp at hp_eq hq_eq
        rcases mem_filter.mp hpq with ⟨hpq_prod, _⟩
        rcases mem_product.mp hpq_prod with ⟨hp_out, hq_out⟩
        dsimp at hp_out hq_out
        rcases outerPrimes_props hY hc hr hp_out with ⟨hp_pr, _, _, hap_le, _⟩
        have hq_pr : q.Prime := (outerPrimes_props hY hd hs hq_out).1
        let k := (p - p₀) / v₀
        change k + 1 ∈ linearFormsPrimeFinset 2 ![a₀, a₁] ![b₀, b₁] y
        rw [mem_linearFormsPrimeFinset_iff]
        refine ⟨⟨Nat.succ_pos k, ?_⟩, fun i ↦ ?_⟩
        · rw [Nat.le_floor_iff hy_nn]
          have hkv_le : (k + 1) * v₀ ≤ p := by
            calc (k + 1) * v₀ = v₀ + ((p - p₀) / v₀) * v₀ := by dsimp [k]; ring
              _ ≤ p₀ + ((p - p₀) / v₀) * v₀ := Nat.add_le_add_right hv₀_le_p₀ _
              _ = p := hp_eq.symm
          have ha_kv : a * ((k + 1) * v₀) ≤ scaleX Y :=
            (Nat.mul_le_mul_left a hkv_le).trans hap_le
          have hmul_b : (b * a) * ((k + 1) * v₀) ≤ (2 * v) * scaleX Y := by
            calc (b * a) * ((k + 1) * v₀) = b * (a * ((k + 1) * v₀)) := by ring
              _ ≤ (2 * v) * scaleX Y := Nat.mul_le_mul hb_le_2v ha_kv
          have hreal_ineq : ((k + 1 : ℕ) : ℝ) * ((a : ℝ) * (b : ℝ) * (v₀ : ℝ)) ≤
              (2 * ((scaleX Y : ℕ) : ℝ) * (g : ℝ)) * (v₀ : ℝ) := by
            have hR : (((b * a) * ((k + 1) * v₀) : ℕ) : ℝ) ≤ (((2 * v) * scaleX Y : ℕ) : ℝ) := by
              exact_mod_cast hmul_b
            have hvR : (v : ℝ) = (g : ℝ) * (v₀ : ℝ) := by exact_mod_cast hv_eq.symm
            calc ((k + 1 : ℕ) : ℝ) * ((a : ℝ) * (b : ℝ) * (v₀ : ℝ))
                = (((b * a) * ((k + 1) * v₀) : ℕ) : ℝ) := by push_cast; ring
              _ ≤ (((2 * v) * scaleX Y : ℕ) : ℝ) := hR
              _ = (2 * ((scaleX Y : ℕ) : ℝ) * (g : ℝ)) * (v₀ : ℝ) := by
                  push_cast; rw [hvR]; ring
          have hdiv_y : ((k + 1 : ℕ) : ℝ) * ((a : ℝ) * (b : ℝ)) ≤
              2 * ((scaleX Y : ℕ) : ℝ) * (g : ℝ) :=
            le_of_mul_le_mul_right (by linarith) (by exact_mod_cast hv₀_pos : (0 : ℝ) < (v₀ : ℝ))
          dsimp [y]
          exact (le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * (b : ℝ))).mpr hdiv_y
        · fin_cases i
          · refine ⟨p, hp_pr, ?_⟩
            dsimp [a₀, b₀]
            have hpZ : (p : ℤ) = (p₀ : ℤ) + (k : ℤ) * (v₀ : ℤ) := by exact_mod_cast hp_eq
            rw [hpZ]; ring
          · refine ⟨q, hq_pr, ?_⟩
            dsimp [a₁, b₁]
            have hqZ : (q : ℤ) = (q₀ : ℤ) + (k : ℤ) * (u₀ : ℤ) := by exact_mod_cast hq_eq
            rw [hqZ]; ring
      · rcases pq₁ with ⟨p₁, q₁⟩
        rcases pq₂ with ⟨p₂, q₂⟩
        dsimp at heq_n
        have hk_eq : (p₁ - p₀) / v₀ = (p₂ - p₀) / v₀ := by omega
        rcases hparam (p₁, q₁) h1 with ⟨_, _, hp1, hq1⟩
        rcases hparam (p₂, q₂) h2 with ⟨_, _, hp2, hq2⟩
        exact Prod.ext (by rw [hp1, hp2, hk_eq]) (by rw [hq1, hq2, hk_eq])
    -- Apply `twoLinearFormsPrimeCount_le` with `E = 2 * D`, `D = u₀ * v₀ * (diff / g)`
    let q_diff := diff / g
    have hq_diff_eq : g * q_diff = diff := Nat.mul_div_cancel' hdvd_diff
    have hq_diff_pos : 1 ≤ q_diff :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq_diff_eq; omega
    let D := u₀ * v₀ * q_diff
    have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.mul_pos hu₀_pos hv₀_pos) hq_diff_pos
    let E := 2 * D
    have hdet_eq : (a₀ * b₁ - a₁ * b₀).natAbs = q_diff := by
      have hid_det : (g : ℤ) * (a₀ * b₁ - a₁ * b₀) =
          -((d : ℤ) * (s : ℤ) - (c : ℤ) * (r : ℤ)) := by
        have hZ : ((p₀ * u + a : ℕ) : ℤ) = ((q₀ * v + b : ℕ) : ℤ) :=
          congrArg (Nat.cast : ℕ → ℤ) hlin₀
        have huZ : (g : ℤ) * (u₀ : ℤ) = (u : ℤ) := by exact_mod_cast hu_eq
        have hvZ : (g : ℤ) * (v₀ : ℤ) = (v : ℤ) := by exact_mod_cast hv_eq
        dsimp [a₀, b₀, a₁, b₁, a, b] at hZ ⊢
        linear_combination (q₀ : ℤ) * hvZ - (p₀ : ℤ) * huZ - hZ
      have habs_det : g * (a₀ * b₁ - a₁ * b₀).natAbs = diff := by
        have := congrArg Int.natAbs hid_det
        simpa only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] using this
      exact Nat.eq_of_mul_eq_mul_left hg_pos (habs_det.trans hq_diff_eq.symm)
    have hsieve := twoLinearFormsPrimeCount_le
      (a₀ := a₀) (b₀ := b₀) (a₁ := a₁) (b₁ := b₁) (E := E) (y := y) (z := z)
      (by dsimp [a₀]; exact_mod_cast (Nat.one_le_iff_ne_zero.mp hv₀_pos))
      (by dsimp [a₁]; exact_mod_cast (Nat.one_le_iff_ne_zero.mp hu₀_pos))
      (by dsimp [E]; omega)
      ⟨D, rfl⟩
      (by dsimp [a₀, E, D]; exact ⟨2 * u₀ * q_diff, by ring⟩)
      (by dsimp [a₁, E, D]; exact ⟨2 * v₀ * q_diff, by ring⟩)
      (by rw [hdet_eq]; dsimp [E, D]; exact ⟨2 * (u₀ * v₀), by ring⟩)
      hy_nn hz1
    have hE_tot : ((E : ℝ) / E.totient) ^ 2 ≤
        (225 / 16 : ℝ) * (tailTotientSq u * tailTotientSq v * tailTotientSq diff) := by
      have h1 := sq_two_mul_div_totient_le hD_pos
      have hD_le : tailTotientSq D ≤ tailTotientSq u * tailTotientSq v * tailTotientSq diff := by
        dsimp [D]
        have hm1 : tailTotientSq (u₀ * v₀ * q_diff) ≤
            tailTotientSq (u₀ * v₀) * tailTotientSq q_diff :=
          tailTotientSq_mul_le (Nat.mul_pos hu₀_pos hv₀_pos).ne'
            (Nat.one_le_iff_ne_zero.mp hq_diff_pos)
        have hm2 : tailTotientSq (u₀ * v₀) ≤ tailTotientSq u₀ * tailTotientSq v₀ :=
          tailTotientSq_mul_le (Nat.one_le_iff_ne_zero.mp hu₀_pos)
            (Nat.one_le_iff_ne_zero.mp hv₀_pos)
        have hd1 : tailTotientSq u₀ ≤ tailTotientSq u :=
          tailTotientSq_le_of_dvd (Nat.one_le_iff_ne_zero.mp hu_pos) ⟨g, by linarith⟩
        have hd2 : tailTotientSq v₀ ≤ tailTotientSq v :=
          tailTotientSq_le_of_dvd (Nat.one_le_iff_ne_zero.mp hv_pos) ⟨g, by linarith⟩
        have hd3 : tailTotientSq q_diff ≤ tailTotientSq diff :=
          tailTotientSq_le_of_dvd (Nat.one_le_iff_ne_zero.mp hdiff_pos) ⟨g, by linarith⟩
        have := one_le_tailTotientSq' u₀
        have := one_le_tailTotientSq' v₀
        have := one_le_tailTotientSq' q_diff
        have := one_le_tailTotientSq' u
        have := one_le_tailTotientSq' v
        nlinarith [mul_le_mul (mul_le_mul hd1 hd2 (by linarith) (by linarith)) hd3
          (by linarith) (by positivity)]
      exact h1.trans (mul_le_mul_of_nonneg_left hD_le (by norm_num))
    have hlog_sqrt : (expZHalf : ℝ) * Real.log (Y : ℝ) ≤
        Real.log ((⌊Real.sqrt (z : ℝ)⌋₊ : ℝ) + 1) := by
      have hsqrt_eq : ⌊Real.sqrt (z : ℝ)⌋₊ = Y ^ expZHalf := by
        have hz_sq : (z : ℝ) = (((Y ^ expZHalf : ℕ) : ℝ)) ^ 2 := by
          dsimp [z]
          have : expZ = expZHalf * 2 := by decide
          rw [this, pow_mul, Nat.cast_pow]
        rw [hz_sq, Real.sqrt_sq (Nat.cast_nonneg _), Nat.floor_natCast]
      rw [hsqrt_eq]
      have hge : ((Y ^ expZHalf : ℕ) : ℝ) ≤ ((Y ^ expZHalf : ℕ) : ℝ) + 1 := by linarith
      have hl := Real.log_le_log (by exact_mod_cast pow_pos hY_pos expZHalf) hge
      have hlp : Real.log (((Y ^ expZHalf : ℕ) : ℝ)) = (expZHalf : ℝ) * Real.log (Y : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      rwa [hlp] at hl
    have hmain_le : ((E : ℝ) / E.totient) ^ 2 * (y / (Real.log ((⌊Real.sqrt (z : ℝ)⌋₊ : ℝ) + 1)) ^ 2) ≤
        ((225 / 8 : ℝ) / (((expZHalf : ℝ) * Real.log (Y : ℝ)) ^ 2)) *
          ((scaleX Y : ℕ) : ℝ) * collisionPairWeight c r d s := by
      have hden_pos : 0 < (expZHalf : ℝ) * Real.log (Y : ℝ) := by
        have : (0 : ℝ) < (expZHalf : ℝ) := by norm_num [expZHalf]
        positivity
      have hdiv_sq : y / (Real.log ((⌊Real.sqrt (z : ℝ)⌋₊ : ℝ) + 1)) ^ 2 ≤
          y / (((expZHalf : ℝ) * Real.log (Y : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_left hy_nn (sq_pos_of_pos hden_pos)
          (pow_le_pow_left₀ hden_pos.le hlog_sqrt 2)
      have hcw_eq : collisionPairWeight c r d s =
          ((g : ℝ) * tailTotientSq u * tailTotientSq v * tailTotientSq diff) /
            (((c : ℝ) * (r : ℝ)) * ((d : ℝ) * (s : ℝ))) := by
        dsimp [collisionPairWeight]
        split_ifs with hcond
        · rfl
        · exact absurd hdvd_diff hcond
      calc ((E : ℝ) / E.totient) ^ 2 * (y / (Real.log ((⌊Real.sqrt (z : ℝ)⌋₊ : ℝ) + 1)) ^ 2)
          ≤ ((225 / 16 : ℝ) * (tailTotientSq u * tailTotientSq v * tailTotientSq diff)) *
              (y / (((expZHalf : ℝ) * Real.log (Y : ℝ)) ^ 2)) :=
            mul_le_mul hE_tot hdiv_sq (by positivity)
              (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg
                (zero_le_one.trans (one_le_tailTotientSq' u))
                (zero_le_one.trans (one_le_tailTotientSq' v)))
                (zero_le_one.trans (one_le_tailTotientSq' diff))))
        _ = ((225 / 8 : ℝ) / (((expZHalf : ℝ) * Real.log (Y : ℝ)) ^ 2)) *
              ((scaleX Y : ℕ) : ℝ) * collisionPairWeight c r d s := by
            rw [hcw_eq]; dsimp [y, a, b]; push_cast; ring
    have hcardR : (Kset.card : ℝ) ≤ (linearFormsPrimeCount 2 ![a₀, a₁] ![b₀, b₁] y : ℝ) := by
      exact_mod_cast hcard_le_sieve
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hKne, Finset.card_empty, Nat.cast_zero]
    have hcw_nn := collisionPairWeight_nonneg c r d s
    have : 0 ≤ ((225 / 8 : ℝ) / (((expZHalf : ℝ) * Real.log (Y : ℝ)) ^ 2)) *
        ((scaleX Y : ℕ) : ℝ) * collisionPairWeight c r d s := by positivity
    linarith

/-! ### 4. Second-moment Cauchy--Schwarz assembly and extension to all real $x \ge x_0$ -/

theorem valueCount_scaleX_ge {Y : ℕ} (hY : lowerBoundThreshold ≤ (Y : ℝ)) :
    (11 / 10000000000000 : ℝ) * ((scaleX Y : ℕ) : ℝ) ≤
      (valueCount ((scaleX Y : ℕ) : ℝ) : ℝ) := by
  classical
  have hY_big : 10 ^ 20 ≤ Y := by
    have : (((10 ^ 20 : ℕ) : ℝ)) ≤ (Y : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hY
    exact_mod_cast this
  have hY_exp300 : Real.exp 300 ≤ (Y : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hY2 : 2 ≤ Y := by omega
  have hY_pos : 0 < Y := by omega
  have hYR_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  have hlogY_ge300 : (300 : ℝ) ≤ Real.log (Y : ℝ) := by
    calc (300 : ℝ) = Real.log (Real.exp 300) := (Real.log_exp 300).symm
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos 300) hY_exp300
  have hX_pos : (0 : ℝ) < ((scaleX Y : ℕ) : ℝ) := by
    unfold scaleX; exact_mod_cast pow_pos hY_pos scaleK
  let Ω := candTriples Y
  let F : ((ℕ × ℕ) × ℕ) → ℕ := fun x ↦ primePowerCofactorSum ((x.1.1 * x.1.2) * x.2)
  -- Image `Ω.image F` lies inside `valueSet (scaleX Y : ℝ)`
  have himg_sub : Ω.image F ⊆ valueSet ((scaleX Y : ℕ) : ℝ) := by
    intro v hv
    rcases mem_image.mp hv with ⟨⟨⟨c, r⟩, p⟩, hmem, rfl⟩
    rcases mem_biUnion.mp hmem with ⟨cr', hcr', hp_img⟩
    rcases mem_image.mp hp_img with ⟨p', hp', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases mem_product.mp hcr' with ⟨hc, hr⟩
    rcases outerPrimes_props hY_big hc hr hp' with ⟨_, _, hap1, hap_le, _⟩
    unfold valueSet
    rw [Nat.floor_natCast]
    exact mem_image.mpr ⟨(c * r) * p', mem_Icc.mpr ⟨hap1, hap_le⟩, rfl⟩
  have hV_ge_img : ((Ω.image F).card : ℝ) ≤ (valueCount ((scaleX Y : ℕ) : ℝ) : ℝ) := by
    exact_mod_cast Finset.card_le_card himg_sub
  -- Finite Cauchy--Schwarz on fibers of `F` over `Ω`
  let Coll := (Ω ×ˢ Ω).filter (fun xy ↦ F xy.1 = F xy.2)
  have hcs : ((Ω.card : ℝ) ^ 2) ≤ ((Ω.image F).card : ℝ) * (Coll.card : ℝ) := by
    let fib : ℕ → ℝ := fun v ↦ ((Ω.filter (fun x ↦ F x = v)).card : ℝ)
    have hsum1 : ∑ v ∈ Ω.image F, fib v = (Ω.card : ℝ) := by
      dsimp [fib]
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact congrArg (fun s : Finset _ ↦ (s.card : ℝ))
        (Finset.filter_true_of_mem fun x hx ↦ mem_image.mpr ⟨x, hx, rfl⟩)
    have hsum2 : ∑ v ∈ Ω.image F, (fib v) ^ 2 = (Coll.card : ℝ) := by
      have hnat : ∑ v ∈ Ω.image F, (Ω.filter (fun x ↦ F x = v)).card ^ 2 = Coll.card := by
        calc ∑ v ∈ Ω.image F, (Ω.filter (fun x ↦ F x = v)).card ^ 2
            = ∑ v ∈ Ω.image F,
                ((Ω.filter (fun x ↦ F x = v)) ×ˢ (Ω.filter (fun y ↦ F y = v))).card :=
              Finset.sum_congr rfl fun v _ ↦ by rw [sq, Finset.card_product]
          _ = ((Ω.image F).biUnion (fun v ↦
                (Ω.filter (fun x ↦ F x = v)) ×ˢ (Ω.filter (fun y ↦ F y = v)))).card := by
              refine (Finset.card_biUnion ?_).symm
              intro v₁ _ v₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]
              intro xy h1 h2
              have hv1 : F xy.1 = v₁ := (mem_filter.mp (mem_product.mp h1).1).2
              have hv2 : F xy.1 = v₂ := (mem_filter.mp (mem_product.mp h2).1).2
              exact hne (hv1.symm.trans hv2)
          _ = Coll.card := by
              congr 1; ext ⟨x, y⟩
              simp only [Coll, mem_biUnion, mem_image, mem_product, mem_filter]
              constructor
              · rintro ⟨v, _, ⟨hx, hFx⟩, ⟨hy, hFy⟩⟩
                exact ⟨⟨hx, hy⟩, hFx.trans hFy.symm⟩
              · rintro ⟨⟨hx, hy⟩, hFxy⟩
                exact ⟨F x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hFxy.symm⟩⟩
      rw [← hnat, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by dsimp [fib]; push_cast; rfl
    rw [← hsum1, ← hsum2]
    simpa [one_pow, mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Ω.image F) (fun _ ↦ (1 : ℝ)) fib)
  -- Split `Coll` into diagonal `x = y` and off-diagonal `(c, r) ≠ (d, s)`
  let OffPairs := ((candPairs Y) ×ˢ (candPairs Y)).filter (fun p ↦ p.1 ≠ p.2)
  have hColl_le : (Coll.card : ℝ) ≤ (Ω.card : ℝ) +
      ∑ p ∈ OffPairs,
        ((((outerPrimes Y (p.1.1 * p.1.2)) ×ˢ (outerPrimes Y (p.2.1 * p.2.2))).filter
          (fun pq ↦ primePowerCofactorSum ((p.1.1 * p.1.2) * pq.1) =
            primePowerCofactorSum ((p.2.1 * p.2.2) * pq.2))).card : ℝ) := by
    let Diag := Coll.filter (fun xy ↦ xy.1 = xy.2)
    let OffColl := Coll.filter (fun xy ↦ xy.1 ≠ xy.2)
    have hpart : Coll = Diag ∪ OffColl := by
      ext xy; simp only [Diag, OffColl, mem_union, mem_filter]
      exact ⟨fun h ↦ if heq : xy.1 = xy.2 then Or.inl ⟨h, heq⟩ else Or.inr ⟨h, heq⟩,
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint Diag OffColl :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hDiag_le : Diag.card ≤ Ω.card := by
      have hsub : Diag ⊆ Ω.image (fun x ↦ (x, x)) := by
        rintro ⟨x, y⟩ hxy
        rcases mem_filter.mp hxy with ⟨hC, heq⟩
        dsimp at heq; subst heq
        exact mem_image.mpr ⟨x, (mem_product.mp (mem_filter.mp hC).1).1, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    -- Every off-diagonal collision has `xy.1.1 ≠ xy.2.1`!
    let PairFib : ((ℕ × ℕ) × (ℕ × ℕ)) → Finset (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) := fun p ↦
      (((outerPrimes Y (p.1.1 * p.1.2)) ×ˢ (outerPrimes Y (p.2.1 * p.2.2))).filter
        (fun pq ↦ primePowerCofactorSum ((p.1.1 * p.1.2) * pq.1) =
          primePowerCofactorSum ((p.2.1 * p.2.2) * pq.2))).image
        (fun pq ↦ ((p.1, pq.1), (p.2, pq.2)))
    have hOff_sub : OffColl ⊆ OffPairs.biUnion PairFib := by
      rintro ⟨⟨cr₁, p₁⟩, ⟨cr₂, p₂⟩⟩ hxy
      rcases mem_filter.mp hxy with ⟨hC, hne_xy⟩
      rcases mem_filter.mp hC with ⟨hprod, hF_eq⟩
      rcases mem_product.mp hprod with ⟨hx1, hx2⟩
      have hmem_triple : ∀ {cr p}, (cr, p) ∈ Ω → cr ∈ candPairs Y ∧ p ∈ outerPrimes Y (cr.1 * cr.2) := by
        intro cr p hmem
        rcases mem_biUnion.mp hmem with ⟨cr', hcr', hp_img⟩
        rcases mem_image.mp hp_img with ⟨p', hp', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hcr', hp'⟩
      rcases hmem_triple hx1 with ⟨hcr1, hp1⟩
      rcases hmem_triple hx2 with ⟨hcr2, hp2⟩
      have hcr_ne : cr₁ ≠ cr₂ := fun hcr_eq ↦ by
        subst hcr_eq
        rcases mem_product.mp hcr1 with ⟨hc, hr⟩
        rcases outerPrimes_props hY_big hc hr hp1 with ⟨_, _, _, _, hw1⟩
        rcases outerPrimes_props hY_big hc hr hp2 with ⟨_, _, _, _, hw2⟩
        dsimp [F] at hF_eq
        rw [hw1, hw2] at hF_eq
        have hu_pos : 0 < cr₁.2 * primePowerCofactorSum cr₁.1 + cr₁.1 := by
          have hc1 := (candC_props hY2 hc).1
          omega
        have hp_eq : p₁ = p₂ := Nat.eq_of_mul_eq_mul_right hu_pos (Nat.add_right_cancel hF_eq)
        exact hne_xy (by rw [hp_eq])
      exact mem_biUnion.mpr ⟨(cr₁, cr₂),
        mem_filter.mpr ⟨mem_product.mpr ⟨hcr1, hcr2⟩, hcr_ne⟩,
        mem_image.mpr ⟨(p₁, p₂), mem_filter.mpr ⟨mem_product.mpr ⟨hp1, hp2⟩, hF_eq⟩, rfl⟩⟩
    have hOff_card : OffColl.card ≤
        ∑ p ∈ OffPairs,
          (((outerPrimes Y (p.1.1 * p.1.2)) ×ˢ (outerPrimes Y (p.2.1 * p.2.2))).filter
            (fun pq ↦ primePowerCofactorSum ((p.1.1 * p.1.2) * pq.1) =
              primePowerCofactorSum ((p.2.1 * p.2.2) * pq.2))).card :=
      (Finset.card_le_card hOff_sub).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast Nat.add_le_add hDiag_le hOff_card
  -- Bound the off-diagonal sum `S₂` by `(731 / 2000000000) * scaleX Y`
  set S₁ : ℝ := (Ω.card : ℝ)
  set S₂ : ℝ := ∑ p ∈ OffPairs,
    ((((outerPrimes Y (p.1.1 * p.1.2)) ×ˢ (outerPrimes Y (p.2.1 * p.2.2))).filter
      (fun pq ↦ primePowerCofactorSum ((p.1.1 * p.1.2) * pq.1) =
        primePowerCofactorSum ((p.2.1 * p.2.2) * pq.2))).card : ℝ)
  have hS₂_le : S₂ ≤ (731 / 2000000000 : ℝ) * ((scaleX Y : ℕ) : ℝ) := by
    let z : ℕ := Y ^ expZ
    let rem : ℝ := 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
    let coef : ℝ := ((225 / 8 : ℝ) / (((expZHalf : ℝ) * Real.log (Y : ℝ)) ^ 2)) *
      ((scaleX Y : ℕ) : ℝ)
    have hsum_pt : S₂ ≤ coef * (∑ p ∈ OffPairs, collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2) +
        (OffPairs.card : ℝ) * rem := by
      calc S₂ ≤ ∑ p ∈ OffPairs, (coef * collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2 + rem) :=
            Finset.sum_le_sum fun p hp ↦ by
              rcases mem_filter.mp hp with ⟨hpP, hne_p⟩
              rcases mem_product.mp hpP with ⟨hp1, hp2⟩
              rcases mem_product.mp hp1 with ⟨hc, hr⟩
              rcases mem_product.mp hp2 with ⟨hd, hs⟩
              have hpair := pairCollisionCount_le hY_big hc hr hd hs hne_p
              dsimp [coef, rem, z]; linarith
        _ = coef * (∑ p ∈ OffPairs, collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2) +
              (OffPairs.card : ℝ) * rem := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    -- Split `OffPairs` into Case A (`c = d, r ≠ s`) and Case B (`c ≠ d`)
    have hcw_sum_le : (∑ p ∈ OffPairs, collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2) ≤
        1 + 324000000000 * (Real.log (Y : ℝ)) ^ 2 := by
      let OffA := OffPairs.filter (fun p ↦ p.1.1 = p.2.1)
      let OffB := OffPairs.filter (fun p ↦ p.1.1 ≠ p.2.1)
      have hpAB : OffPairs = OffA ∪ OffB := by
        ext p; simp only [OffA, OffB, mem_union, mem_filter]
        exact ⟨fun h ↦ if heq : p.1.1 = p.2.1 then Or.inl ⟨h, heq⟩ else Or.inr ⟨h, heq⟩,
          fun h ↦ h.elim And.left And.left⟩
      have hdAB : Disjoint OffA OffB :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [hpAB, Finset.sum_union hdAB]
      refine add_le_add ?_ ?_
      · have hsubA : OffA ⊆ (candC Y).biUnion (fun c ↦
            (candR Y).biUnion (fun r ↦
              ((candR Y).erase r).image (fun s ↦ ((c, r), (c, s))))) := by
          rintro ⟨⟨c, r⟩, ⟨d, s⟩⟩ hp
          rcases mem_filter.mp hp with ⟨hp0, hcd_eq⟩
          dsimp at hcd_eq; subst hcd_eq
          rcases mem_filter.mp hp0 with ⟨hpP, hne_p⟩
          rcases mem_product.mp hpP with ⟨hcr, hcs⟩
          have hrs : s ≠ r := fun hsr ↦ hne_p (by rw [hsr])
          exact mem_biUnion.mpr ⟨c, (mem_product.mp hcr).1,
            mem_biUnion.mpr ⟨r, (mem_product.mp hcr).2,
              mem_image.mpr ⟨s, mem_erase.mpr ⟨hrs, (mem_product.mp hcs).2⟩, rfl⟩⟩⟩
        calc ∑ p ∈ OffA, collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2
            ≤ ∑ p ∈ (candC Y).biUnion (fun c ↦
                (candR Y).biUnion (fun r ↦
                  ((candR Y).erase r).image (fun s ↦ ((c, r), (c, s))))),
                collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubA
                fun _ _ _ ↦ collisionPairWeight_nonneg _ _ _ _
          _ ≤ ∑ c ∈ candC Y, ∑ r ∈ candR Y, ∑ s ∈ (candR Y).erase r,
                collisionPairWeight c r c s := by
              refine (sum_biUnion_le_aux _ _ _ fun _ ↦
                collisionPairWeight_nonneg _ _ _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
              refine (sum_biUnion_le_aux _ _ _ fun _ ↦
                collisionPairWeight_nonneg _ _ _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
              exact (Finset.sum_image_le_of_nonneg fun _ _ ↦
                collisionPairWeight_nonneg _ _ _ _)
          _ ≤ 1 := sum_sameC_collision_weight_le hY
      · have hsubB : OffB ⊆ (candC Y).biUnion (fun c ↦
            ((candC Y).erase c).biUnion (fun d ↦
              (candR Y).biUnion (fun r ↦
                (candR Y).image (fun s ↦ ((c, r), (d, s)))))) := by
          rintro ⟨⟨c, r⟩, ⟨d, s⟩⟩ hp
          rcases mem_filter.mp hp with ⟨hp0, hcd_ne⟩
          dsimp at hcd_ne
          rcases mem_filter.mp hp0 with ⟨hpP, _⟩
          rcases mem_product.mp hpP with ⟨hcr, hds⟩
          exact mem_biUnion.mpr ⟨c, (mem_product.mp hcr).1,
            mem_biUnion.mpr ⟨d, mem_erase.mpr ⟨Ne.symm hcd_ne, (mem_product.mp hds).1⟩,
              mem_biUnion.mpr ⟨r, (mem_product.mp hcr).2,
                mem_image.mpr ⟨s, (mem_product.mp hds).2, rfl⟩⟩⟩⟩
        calc ∑ p ∈ OffB, collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2
            ≤ ∑ p ∈ (candC Y).biUnion (fun c ↦
                ((candC Y).erase c).biUnion (fun d ↦
                  (candR Y).biUnion (fun r ↦
                    (candR Y).image (fun s ↦ ((c, r), (d, s)))))),
                collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubB
                fun _ _ _ ↦ collisionPairWeight_nonneg _ _ _ _
          _ ≤ ∑ c ∈ candC Y, ∑ d ∈ (candC Y).erase c, ∑ r ∈ candR Y, ∑ s ∈ candR Y,
                collisionPairWeight c r d s := by
              refine (sum_biUnion_le_aux _ _ _ fun _ ↦
                collisionPairWeight_nonneg _ _ _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
              refine (sum_biUnion_le_aux _ _ _ fun _ ↦
                collisionPairWeight_nonneg _ _ _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
              refine (sum_biUnion_le_aux _ _ _ fun _ ↦
                collisionPairWeight_nonneg _ _ _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
              exact (Finset.sum_image_le_of_nonneg fun _ _ ↦
                collisionPairWeight_nonneg _ _ _ _)
          _ ≤ 324000000000 * (Real.log (Y : ℝ)) ^ 2 := sum_diffC_collision_weight_le hY
    have hmain_part : coef * (∑ p ∈ OffPairs, collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2) ≤
        (365 / 1000000000 : ℝ) * ((scaleX Y : ℕ) : ℝ) := by
      have hlog_sq_ge1 : (1 : ℝ) ≤ (Real.log (Y : ℝ)) ^ 2 := by nlinarith
      have hcw2 : (∑ p ∈ OffPairs, collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2) ≤
          324000000001 * (Real.log (Y : ℝ)) ^ 2 := by linarith
      have hcoef_nn : 0 ≤ coef := by
        dsimp [coef]; have : (0 : ℝ) < (expZHalf : ℝ) := by norm_num [expZHalf]
        positivity
      calc coef * (∑ p ∈ OffPairs, collisionPairWeight p.1.1 p.1.2 p.2.1 p.2.2)
          ≤ coef * (324000000001 * (Real.log (Y : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcw2 hcoef_nn
        _ = (((225 / 8 : ℝ) * 324000000001) / ((expZHalf : ℝ) ^ 2)) * ((scaleX Y : ℕ) : ℝ) := by
            dsimp [coef]
            have hZ_ne : (expZHalf : ℝ) ≠ 0 := by norm_num [expZHalf]
            have hl_ne : Real.log (Y : ℝ) ≠ 0 := by linarith
            field_simp [hZ_ne, hl_ne]
        _ ≤ (365 / 1000000000 : ℝ) * ((scaleX Y : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num [expZHalf]) hX_pos.le
    -- Remainder bound `(OffPairs.card : ℝ) * rem ≤ (1 / 2000000000 : ℝ) * scaleX Y`
    have hrem_part : (OffPairs.card : ℝ) * rem ≤
        (1 / 2000000000 : ℝ) * ((scaleX Y : ℕ) : ℝ) := by
      have hcard_pairs : (candPairs Y).card ≤ Y ^ expBA := by
        have himg_card : (candA Y).card = (candPairs Y).card :=
          Finset.card_image_of_injOn (injOn_candA Y hY2)
        have hsub_Icc : candA Y ⊆ Finset.Icc 1 (Y ^ expBA) := fun a ha ↦
          mem_Icc.mpr ⟨(candA_props hY2 ha).1, (candA_props hY2 ha).2.1⟩
        rw [← himg_card]
        exact (Finset.card_le_card hsub_Icc).trans (by rw [Nat.card_Icc]; omega)
      have hOff_card_le : (OffPairs.card : ℝ) ≤ (Y : ℝ) ^ (2 * expBA) := by
        have h1 : OffPairs.card ≤ (candPairs Y).card * (candPairs Y).card :=
          (Finset.card_le_card (filter_subset _ _)).trans (le_of_eq (Finset.card_product _ _))
        have h2 : (candPairs Y).card * (candPairs Y).card ≤ Y ^ (2 * expBA) := by
          rw [two_mul, pow_add]; exact Nat.mul_le_mul hcard_pairs hcard_pairs
        exact_mod_cast h1.trans h2
      have hYR_big : ((10 : ℝ) ^ 20) ≤ (Y : ℝ) := by exact_mod_cast hY_big
      have hlogY_le_Y : Real.log (Y : ℝ) ≤ (Y : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hYR_pos]
      have h1logz : 1 + Real.log (z : ℝ) ≤ (Y : ℝ) ^ 2 := by
        have hlz : Real.log (z : ℝ) = (expZ : ℝ) * Real.log (Y : ℝ) := by
          dsimp [z]; rw [Nat.cast_pow, Real.log_pow]
        rw [hlz]
        have hexpZ_val : (expZ : ℝ) = 10000000000 := by norm_num [expZ]
        rw [hexpZ_val]
        nlinarith
      have hlogz_nn : 0 ≤ Real.log (z : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_pow expZ Y hY_pos)
      have hrem_le : rem ≤ (Y : ℝ) ^ (2 * expZ + 9) := by
        have hz_eq : (z : ℝ) = (Y : ℝ) ^ expZ := by dsimp [z]; rw [Nat.cast_pow]
        have hpow4 : (1 + Real.log (z : ℝ)) ^ 4 ≤ (Y : ℝ) ^ 8 := by
          calc (1 + Real.log (z : ℝ)) ^ 4 ≤ ((Y : ℝ) ^ 2) ^ 4 :=
                pow_le_pow_left₀ (by linarith) h1logz 4
            _ = (Y : ℝ) ^ 8 := by ring
        have hterm1 : 2 * (z : ℝ) ≤ (Y : ℝ) ^ (2 * expZ + 8) := by
          rw [hz_eq]
          calc 2 * (Y : ℝ) ^ expZ ≤ (Y : ℝ) * (Y : ℝ) ^ expZ :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (Y : ℝ) ^ (expZ + 1) := (pow_succ' (Y : ℝ) expZ).symm
            _ ≤ (Y : ℝ) ^ (2 * expZ + 8) :=
                pow_le_pow_right₀ (by linarith) (by decide : expZ + 1 ≤ 2 * expZ + 8)
        have hterm2 : (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 ≤ (Y : ℝ) ^ (2 * expZ + 8) := by
          have hz2 : (z : ℝ) ^ 2 = (Y : ℝ) ^ (2 * expZ) := by
            rw [hz_eq, ← pow_mul, mul_comm]
          rw [hz2, pow_add (Y : ℝ) (2 * expZ) 8]
          exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
        calc rem ≤ (Y : ℝ) ^ (2 * expZ + 8) + (Y : ℝ) ^ (2 * expZ + 8) :=
              add_le_add hterm1 hterm2
          _ = 2 * (Y : ℝ) ^ (2 * expZ + 8) := (two_mul _).symm
          _ ≤ (Y : ℝ) * (Y : ℝ) ^ (2 * expZ + 8) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (Y : ℝ) ^ (2 * expZ + 9) := (pow_succ' (Y : ℝ) (2 * expZ + 8)).symm
      have hrem_nn : 0 ≤ rem := by
        dsimp [rem]
        have : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_pow expZ Y hY_pos)
        positivity
      calc (OffPairs.card : ℝ) * rem
          ≤ (Y : ℝ) ^ (2 * expBA) * (Y : ℝ) ^ (2 * expZ + 9) :=
            mul_le_mul hOff_card_le hrem_le hrem_nn (by positivity)
        _ = (Y : ℝ) ^ (2 * expBA + (2 * expZ + 9)) := (pow_add _ _ _).symm
        _ ≤ (Y : ℝ) ^ (scaleK - 1) :=
            pow_le_pow_right₀ (by linarith)
              (by decide : 2 * expBA + (2 * expZ + 9) ≤ scaleK - 1)
        _ = ((1 : ℝ) / (Y : ℝ)) * ((scaleX Y : ℕ) : ℝ) := by
            have hK_eq : ((scaleX Y : ℕ) : ℝ) = (Y : ℝ) ^ (scaleK - 1) * (Y : ℝ) := by
              unfold scaleX
              rw [Nat.cast_pow, ← pow_succ, show scaleK - 1 + 1 = scaleK by decide]
            rw [hK_eq]; field_simp [hYR_pos.ne']
        _ ≤ (1 / 2000000000 : ℝ) * ((scaleX Y : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
            rw [div_le_div_iff₀ hYR_pos (by norm_num)]
            linarith
    linarith
  -- Combine `S₁ ≥ s₁ * X`, `S₂ ≤ s₂ * X`, and `S₁^2 ≤ V(X) * (S₁ + S₂)`
  set X : ℝ := ((scaleX Y : ℕ) : ℝ)
  set V : ℝ := (valueCount X : ℝ)
  let s₁ : ℝ := (1071 : ℝ) / (80 * (scaleK : ℝ))
  let s₂ : ℝ := 731 / 2000000000
  have hS₁_ge : s₁ * X ≤ S₁ := card_candTriples_ge hY_big
  have hs₁_pos : 0 < s₁ := by dsimp [s₁, scaleK]; norm_num
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le (mul_pos hs₁_pos hX_pos) hS₁_ge
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hcs_V : S₁ ^ 2 ≤ V * (S₁ + S₂) :=
    hcs.trans (mul_le_mul hV_ge_img hColl_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hcross : s₁ * S₂ ≤ s₂ * S₁ := by
    calc s₁ * S₂ ≤ s₁ * (s₂ * X) := mul_le_mul_of_nonneg_left hS₂_le hs₁_pos.le
      _ = s₂ * (s₁ * X) := by ring
      _ ≤ s₂ * S₁ := mul_le_mul_of_nonneg_left hS₁_ge (by dsimp [s₂]; norm_num)
  have hrat : (11 / 10000000000000 : ℝ) * (s₁ + s₂) ≤ s₁ ^ 2 := by
    dsimp [s₁, s₂, scaleK]; norm_num
  have hmul_ineq : ((11 / 10000000000000 : ℝ) * X) * (s₁ * (S₁ + S₂)) ≤
      V * (s₁ * (S₁ + S₂)) := by
    calc ((11 / 10000000000000 : ℝ) * X) * (s₁ * (S₁ + S₂))
        = ((11 / 10000000000000 : ℝ) * X) * (s₁ * S₁ + s₁ * S₂) := by ring
      _ ≤ ((11 / 10000000000000 : ℝ) * X) * (s₁ * S₁ + s₂ * S₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((11 / 10000000000000 : ℝ) * (s₁ + s₂)) * (X * S₁) := by ring
      _ ≤ (s₁ ^ 2) * (X * S₁) :=
          mul_le_mul_of_nonneg_right hrat (mul_nonneg hX_pos.le hS₁_pos.le)
      _ = s₁ * ((s₁ * X) * S₁) := by ring
      _ ≤ s₁ * (S₁ ^ 2) := by
          rw [sq S₁]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS₁_ge hS₁_pos.le) hs₁_pos.le
      _ ≤ s₁ * (V * (S₁ + S₂)) := mul_le_mul_of_nonneg_left hcs_V hs₁_pos.le
      _ = V * (s₁ * (S₁ + S₂)) := by ring
  exact le_of_mul_le_mul_right hmul_ineq (mul_pos hs₁_pos (by linarith))

/-- **Explicit Unconditional Positive-Density Lower Bound on $V(x)$**:
there exists $x_0 \ge 1$ such that for every real $x \ge x_0$,
$$V(x) \ge \frac{1}{10^{12}} x.$$ -/
theorem exists_valueCount_ge_one_trillionth :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (1 / 1000000000000 : ℝ) * x ≤ (valueCount x : ℝ) := by
  classical
  let Y₁ : ℕ := max (⌊lowerBoundThreshold⌋₊ + 1) (220 * scaleK)
  have hY₁_pos : 1 ≤ Y₁ := le_trans (by decide : 1 ≤ 220 * scaleK) (le_max_right _ _)
  let x₀ : ℝ := ((scaleX Y₁ : ℕ) : ℝ)
  have hx₀_ge1 : 1 ≤ x₀ := by
    dsimp [x₀, scaleX]; exact_mod_cast Nat.one_le_pow scaleK Y₁ hY₁_pos
  refine ⟨x₀, hx₀_ge1, fun x hx ↦ ?_⟩
  have hx_ge1 : 1 ≤ x := hx₀_ge1.trans hx
  let SY := (Finset.Icc Y₁ (⌊x⌋₊ + 1)).filter (fun Y : ℕ ↦ ((scaleX Y : ℕ) : ℝ) ≤ x)
  have hY₁_mem : Y₁ ∈ SY := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, ?_⟩, hx⟩
    have h1 : Y₁ ≤ scaleX Y₁ := by
      dsimp [scaleX]
      calc Y₁ = Y₁ ^ 1 := (pow_one Y₁).symm
        _ ≤ Y₁ ^ scaleK := Nat.pow_le_pow_right hY₁_pos (by decide : 1 ≤ scaleK)
    have h2 : scaleX Y₁ ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hx
    omega
  let Y := SY.max' ⟨Y₁, hY₁_mem⟩
  have hY_mem : Y ∈ SY := Finset.max'_mem SY ⟨Y₁, hY₁_mem⟩
  have hY₁_le_Y : Y₁ ≤ Y := (mem_Icc.mp (mem_filter.mp hY_mem).1).1
  have hX_le_x : ((scaleX Y : ℕ) : ℝ) ≤ x := (mem_filter.mp hY_mem).2
  have hY_thresh : lowerBoundThreshold ≤ (Y : ℝ) := by
    have h1 : lowerBoundThreshold ≤ ((⌊lowerBoundThreshold⌋₊ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
    exact h1.trans (by exact_mod_cast (le_max_left _ _).trans hY₁_le_Y)
  have hY_220K : 220 * scaleK ≤ Y := (le_max_right _ _).trans hY₁_le_Y
  have hx_lt_next : x < ((scaleX (Y + 1) : ℕ) : ℝ) := by
    by_contra hge; push Not at hge
    have hnext_le_fl : Y + 1 ≤ ⌊x⌋₊ + 1 := by
      have h1 : Y + 1 ≤ scaleX (Y + 1) := by
        dsimp [scaleX]
        calc Y + 1 = (Y + 1) ^ 1 := (pow_one _).symm
          _ ≤ (Y + 1) ^ scaleK := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ scaleK)
      have h2 : scaleX (Y + 1) ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hge
      omega
    have hnext_mem : Y + 1 ∈ SY :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hnext_le_fl⟩, hge⟩
    have := Finset.le_max' SY (Y + 1) hnext_mem
    omega
  have hnext_ratio : ((scaleX (Y + 1) : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * ((scaleX Y : ℕ) : ℝ) := by
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hY₁_pos.trans hY₁_le_Y))
    have h1 : ((Y : ℝ) + 1) / (Y : ℝ) ≤ Real.exp (1 / (Y : ℝ)) := by
      rw [show ((Y : ℝ) + 1) / (Y : ℝ) = 1 / (Y : ℝ) + 1 by field_simp [hY_pos.ne']; ring]
      exact Real.add_one_le_exp (1 / (Y : ℝ))
    have hpow : (((Y : ℝ) + 1) / (Y : ℝ)) ^ scaleK ≤ Real.exp (1 / 220 : ℝ) := by
      calc (((Y : ℝ) + 1) / (Y : ℝ)) ^ scaleK
          ≤ (Real.exp (1 / (Y : ℝ))) ^ scaleK :=
            pow_le_pow_left₀ (by positivity) h1 scaleK
        _ = Real.exp ((scaleK : ℝ) * (1 / (Y : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (1 / 220 : ℝ) := by
            refine Real.exp_le_exp.mpr ?_
            rw [mul_one_div, div_le_div_iff₀ hY_pos (by norm_num)]
            have : (220 : ℝ) * (scaleK : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_220K
            linarith
    have hexp220 : Real.exp (1 / 220 : ℝ) ≤ (11 / 10 : ℝ) := by
      have hp220 : (Real.exp (1 / 220 : ℝ)) ^ 220 ≤ (11 / 10 : ℝ) ^ 220 := by
        rw [← Real.exp_nat_mul]
        have h1_eq : (220 : ℕ) * (1 / 220 : ℝ) = 1 := by norm_num
        rw [h1_eq]
        exact (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
      by_contra hgt; push Not at hgt
      have : (11 / 10 : ℝ) ^ 220 < (Real.exp (1 / 220 : ℝ)) ^ 220 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      linarith
    have hratio := hpow.trans hexp220
    rw [div_pow, div_le_iff₀ (pow_pos hY_pos scaleK)] at hratio
    dsimp [scaleX]
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hratio
  have hmono : (valueCount ((scaleX Y : ℕ) : ℝ) : ℝ) ≤ (valueCount x : ℝ) := by
    have hsub : valueSet ((scaleX Y : ℕ) : ℝ) ⊆ valueSet x :=
      Finset.image_subset_image (Finset.Icc_subset_Icc_right (Nat.floor_mono hX_le_x))
    exact_mod_cast Finset.card_le_card hsub
  have hV_scale := valueCount_scaleX_ge hY_thresh
  calc (1 / 1000000000000 : ℝ) * x
      ≤ (1 / 1000000000000 : ℝ) * ((11 / 10 : ℝ) * ((scaleX Y : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hx_lt_next.le.trans hnext_ratio) (by norm_num)
    _ = (11 / 10000000000000 : ℝ) * ((scaleX Y : ℕ) : ℝ) := by ring
    _ ≤ (valueCount ((scaleX Y : ℕ) : ℝ) : ℝ) := hV_scale
    _ ≤ (valueCount x : ℝ) := hmono

/-- **Unconditional Positive Lower Bound on $\liminf_{x \to \infty} V(x) / x$**:
$$\liminf_{x \to \infty} \frac{V(x)}{x} \ge \frac{1}{10^{12}}.$$ -/
theorem liminf_valueCount_div_ge :
    (1 / 1000000000000 : ℝ) ≤ Filter.liminf (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop := by
  rcases exists_valueCount_ge_one_trillionth with ⟨x₀, hx₀, hbound⟩
  have hcob : Filter.IsCobounded (· ≥ ·)
      (Filter.map (fun x : ℝ ↦ (valueCount x : ℝ) / x) atTop) := by
    refine ⟨1, fun a ha ↦ ?_⟩
    rcases ((Filter.eventually_map.mp ha).and (eventually_ge_atTop (1 : ℝ))).exists with
      ⟨x, hxa, hx1⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hV_le : (valueCount x : ℝ) / x ≤ 1 := by
      rw [div_le_one hx_pos]
      have hcard : valueCount x ≤ ⌊x⌋₊ := by
        unfold valueCount valueSet
        exact Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
      exact (by exact_mod_cast hcard : (valueCount x : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
        (Nat.floor_le hx_pos.le)
    exact le_trans hxa hV_le
  refine Filter.le_liminf_of_le hcob ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hx₀.trans hx)
  exact (le_div_iff₀ hx_pos).mpr (hbound x hx)

end TruthMines.Results.ErdosPrimePowerCofactorValues
