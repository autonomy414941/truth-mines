import TruthMines.KrzyzEighthExact.ExtremizerExistence

/-!
# Pure-Kernel Rational Verification of the 1D Large-Mass Region (`t ≥ 7 / 2`)

This module proves unconditionally inside Lean 4's kernel (using `decide` over exact rational and
fixed-point `2^{-30}` integer arithmetic, with zero `native_decide`) that every holomorphic
Herglotz function `p : 𝔻 → ℂ` with total mass `t = p(0) ≥ 7 / 2` satisfies
`‖taylorCoeff (exp (-p)) 8‖ < 735 / 1000 < 2 / e`:

* `exp_neg_inv256_bounds`, `powLo30_le_exp`, `exp_le_powHi30`: elementary fixed-point `2^{-30}`
  binary-exponentiation enclosure of `Real.exp (-(m : ℝ) / 256)` to `< 2 × 10^{-5}`.
* `herglotz_exp_eighth_interval_le`: 1D Lipschitz transfer of `herglotz_exp_eighth_poly_comp_le`
  from a cell midpoint `t₀ = (a + b) / 2` to `[a, b]` via the scalar Mean Value Theorem and
  `bL2Sq_antitone 1 8`.
* `tailCells`, `allTailCells_ok`, and `herglotz_exp_eighth_lt_of_ge_seven_halves`: pure-kernel
  verification across 46 adaptive rank-1 dyadic intervals covering `[7 / 2, 113 / 16)` together
  with the monotone `B_0(113 / 16)` bound on `[113 / 16, ∞)` (also covering `N = 1` and `N = 2`
  completely since `8 / N ≥ 4 > 7 / 2`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KrzyzEighthExact

/-! ## Fixed-point `2^{-30}` binary exponentiation for `Real.exp (-m / 256)` -/

def fpScale30 : ℕ := 1073741824

def eloBase30 : ℕ := 1069555701
def ehiBase30 : ℕ := 1069555712

def mulLo30 (a b : ℕ) : ℕ := (a * b) / fpScale30
def mulHi30 (a b : ℕ) : ℕ := (a * b + (fpScale30 - 1)) / fpScale30

def powLo30Aux : ℕ → ℕ → ℕ
  | 0, _ => fpScale30
  | _ + 1, 0 => fpScale30
  | fuel + 1, m + 1 =>
      let h := powLo30Aux fuel ((m + 1) / 2)
      let sq := mulLo30 h h
      if (m + 1) % 2 = 0 then sq else mulLo30 sq eloBase30

def powHi30Aux : ℕ → ℕ → ℕ
  | 0, _ => fpScale30
  | _ + 1, 0 => fpScale30
  | fuel + 1, m + 1 =>
      let h := powHi30Aux fuel ((m + 1) / 2)
      let sq := mulHi30 h h
      if (m + 1) % 2 = 0 then sq else mulHi30 sq ehiBase30

def powLo30 (m : ℕ) : ℕ := powLo30Aux 20 m
def powHi30 (m : ℕ) : ℕ := powHi30Aux 20 m

lemma exp_neg_inv256_bounds :
    (eloBase30 : ℝ) / (fpScale30 : ℝ) ≤ Real.exp (-(1 / 256 : ℝ)) ∧
      Real.exp (-(1 / 256 : ℝ)) ≤ (ehiBase30 : ℝ) / (fpScale30 : ℝ) := by
  have hhi : Real.exp (-(1 / 256 : ℝ)) ≤ (130561 / 131072 : ℝ) := by
    let P : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2
    let g : ℝ → ℝ := fun u => P u * Real.exp u
    have hg_d : ∀ u : ℝ, HasDerivAt g ((u ^ 2 / 2) * Real.exp u) u := by
      intro u
      have hP : HasDerivAt P (-1 + u) u := by
        dsimp [P]
        exact (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
          ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)
      exact (hP.mul (Real.hasDerivAt_exp u)).congr_deriv (by dsimp [P]; ring)
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 256)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 256))
      · exact (Differentiable.continuous fun u => (hg_d u).differentiableAt).continuousOn
      · intro u _; exact (hg_d u).differentiableAt.differentiableWithinAt
      · intro u _; rw [(hg_d u).deriv]; positivity
    have hle : g 0 ≤ g (1 / 256) :=
      hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hg0 : g 0 = 1 := by dsimp [g, P]; norm_num
    have hg1 : g (1 / 256) = (130561 / 131072 : ℝ) * Real.exp (1 / 256) := by
      dsimp [g, P]; norm_num
    rw [hg0, hg1] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(1 / 256 : ℝ))).le
    have hcancel : (130561 / 131072 : ℝ) * Real.exp (1 / 256) * Real.exp (-(1 / 256 : ℝ)) =
        130561 / 131072 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hlo : (100270847 / 100663296 : ℝ) ≤ Real.exp (-(1 / 256 : ℝ)) := by
    let Q : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - u ^ 3 / 6
    let g : ℝ → ℝ := fun u => Q u * Real.exp u
    have hg_d : ∀ u : ℝ, HasDerivAt g (-(u ^ 3 / 6) * Real.exp u) u := by
      intro u
      have hQ : HasDerivAt Q (-1 + u - u ^ 2 / 2) u := by
        dsimp [Q]
        exact ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
          ((hasDerivAt_pow 2 u).div_const 2)).sub
          ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv (by ring)
      exact (hQ.mul (Real.hasDerivAt_exp u)).congr_deriv (by dsimp [Q]; ring)
    have hanti : AntitoneOn g (Set.Icc 0 (1 / 256)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 256))
      · exact (Differentiable.continuous fun u => (hg_d u).differentiableAt).continuousOn
      · intro u _; exact (hg_d u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hg_d u).deriv]
        have hu0 : 0 ≤ u := hu.1.le
        have hpow : 0 ≤ u ^ 3 / 6 := by positivity
        have hexp : 0 ≤ Real.exp u := (Real.exp_pos u).le
        nlinarith
    have hle : g (1 / 256) ≤ g 0 :=
      hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hg0 : g 0 = 1 := by dsimp [g, Q]; norm_num
    have hg1 : g (1 / 256) = (100270847 / 100663296 : ℝ) * Real.exp (1 / 256) := by
      dsimp [g, Q]; norm_num
    rw [hg0, hg1] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(1 / 256 : ℝ))).le
    have hcancel : (100270847 / 100663296 : ℝ) * Real.exp (1 / 256) * Real.exp (-(1 / 256 : ℝ)) =
        100270847 / 100663296 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hlo
    norm_num [eloBase30, fpScale30]
  · refine hhi.trans ?_
    norm_num [ehiBase30, fpScale30]

private lemma mulLo30_sound {a b : ℕ} {x y : ℝ}
    (hx : (a : ℝ) / (fpScale30 : ℝ) ≤ x) (hy : (b : ℝ) / (fpScale30 : ℝ) ≤ y) :
    (mulLo30 a b : ℝ) / (fpScale30 : ℝ) ≤ x * y := by
  have hS : (0 : ℝ) < (fpScale30 : ℝ) := by unfold fpScale30; norm_num
  have hdiv_le : ((mulLo30 a b * fpScale30 : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * b) fpScale30
  have h1 : (mulLo30 a b : ℝ) / (fpScale30 : ℝ) ≤ ((a : ℝ) / (fpScale30 : ℝ)) * ((b : ℝ) / (fpScale30 : ℝ)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS)]
    push_cast at hdiv_le
    nlinarith
  exact h1.trans (mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx))

private lemma mulHi30_sound {a b : ℕ} {x y : ℝ}
    (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (fpScale30 : ℝ)) (hy : y ≤ (b : ℝ) / (fpScale30 : ℝ)) :
    x * y ≤ (mulHi30 a b : ℝ) / (fpScale30 : ℝ) := by
  have hS : (0 : ℝ) < (fpScale30 : ℝ) := by unfold fpScale30; norm_num
  have hnat : a * b ≤ mulHi30 a b * fpScale30 := by
    unfold mulHi30 fpScale30
    have hmod := Nat.div_add_mod (a * b + (1073741824 - 1)) 1073741824
    have hrem : (a * b + (1073741824 - 1)) % 1073741824 < 1073741824 :=
      Nat.mod_lt _ (by decide)
    omega
  have hdiv_ge : ((a * b : ℕ) : ℝ) ≤ ((mulHi30 a b * fpScale30 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h1 : ((a : ℝ) / (fpScale30 : ℝ)) * ((b : ℝ) / (fpScale30 : ℝ)) ≤ (mulHi30 a b : ℝ) / (fpScale30 : ℝ) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
    push_cast at hdiv_ge
    nlinarith
  exact (mul_le_mul hx hy hy0 (by positivity)).trans h1

private lemma powLo30Aux_le_exp :
    ∀ (fuel m : ℕ), m < 2 ^ fuel →
      (powLo30Aux fuel m : ℝ) / (fpScale30 : ℝ) ≤ (Real.exp (-(1 / 256 : ℝ))) ^ m
  | 0, m, hm => by
      have hm0 : m = 0 := by omega
      subst hm0; unfold powLo30Aux fpScale30; norm_num
  | _ + 1, 0, _ => by
      unfold powLo30Aux fpScale30; norm_num
  | fuel + 1, k + 1, hm => by
      unfold powLo30Aux
      have hlt : (k + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hm; omega
      have hhalf := powLo30Aux_le_exp fuel ((k + 1) / 2) hlt
      have hsq := mulLo30_sound hhalf hhalf
      rw [← sq, ← pow_mul] at hsq
      by_cases hmod : (k + 1) % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hm_eq : 2 * ((k + 1) / 2) = k + 1 := by omega
        rwa [mul_comm, hm_eq] at hsq
      · simp only [hmod, ↓reduceIte]
        have hstep := mulLo30_sound hsq exp_neg_inv256_bounds.1
        rw [← pow_succ] at hstep
        have hm_eq : (k + 1) / 2 * 2 + 1 = k + 1 := by omega
        rwa [hm_eq] at hstep

private lemma exp_le_powHi30Aux :
    ∀ (fuel m : ℕ), m < 2 ^ fuel →
      (Real.exp (-(1 / 256 : ℝ))) ^ m ≤ (powHi30Aux fuel m : ℝ) / (fpScale30 : ℝ)
  | 0, m, hm => by
      have hm0 : m = 0 := by omega
      subst hm0; unfold powHi30Aux fpScale30; norm_num
  | _ + 1, 0, _ => by
      unfold powHi30Aux fpScale30; norm_num
  | fuel + 1, k + 1, hm => by
      unfold powHi30Aux
      have he_pos : 0 ≤ Real.exp (-(1 / 256 : ℝ)) := (Real.exp_pos _).le
      have hlt : (k + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ] at hm; omega
      have hhalf := exp_le_powHi30Aux fuel ((k + 1) / 2) hlt
      have hsq := mulHi30_sound (pow_nonneg he_pos _) (pow_nonneg he_pos _) hhalf hhalf
      rw [← sq, ← pow_mul] at hsq
      by_cases hmod : (k + 1) % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hm_eq : 2 * ((k + 1) / 2) = k + 1 := by omega
        rwa [mul_comm, hm_eq] at hsq
      · simp only [hmod, ↓reduceIte]
        have hstep := mulHi30_sound (pow_nonneg he_pos _) he_pos hsq exp_neg_inv256_bounds.2
        rw [← pow_succ] at hstep
        have hm_eq : (k + 1) / 2 * 2 + 1 = k + 1 := by omega
        rwa [hm_eq] at hstep

lemma powLo30_le_exp {m : ℕ} (hm : m < 2 ^ 20) :
    (powLo30 m : ℝ) / (fpScale30 : ℝ) ≤ Real.exp (-(m : ℝ) / 256) := by
  have hrew : Real.exp (-(m : ℝ) / 256) = (Real.exp (-(1 / 256 : ℝ))) ^ m := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hrew]; exact powLo30Aux_le_exp 20 m hm

lemma exp_le_powHi30 {m : ℕ} (hm : m < 2 ^ 20) :
    Real.exp (-(m : ℝ) / 256) ≤ (powHi30 m : ℝ) / (fpScale30 : ℝ) := by
  have hrew : Real.exp (-(m : ℝ) / 256) = (Real.exp (-(1 / 256 : ℝ))) ^ m := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hrew]; exact exp_le_powHi30Aux 20 m hm

/-! ## Euclidean triangle inequality and 1D Lipschitz interval transfer -/

private lemma sqrt_sum_add_sq_le {α : Type*} (s : Finset α) (u v : α → ℝ) :
    Real.sqrt (∑ i ∈ s, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (u i) ^ 2) + Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
  let A : ℝ := ∑ i ∈ s, (u i) ^ 2
  let B : ℝ := ∑ i ∈ s, (v i) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcross : ∑ i ∈ s, u i * v i ≤ Real.sqrt A * Real.sqrt B := by
    by_cases hAB : Real.sqrt A * Real.sqrt B = 0
    · rcases mul_eq_zero.mp hAB with hA0 | hB0
      · have hA_eq0 : A = 0 := by
          have := congrArg (· ^ 2) hA0; simpa [Real.sq_sqrt hA] using this
        have hu0 : ∀ i ∈ s, u i = 0 := fun i hi => by
          have hle : (u i) ^ 2 ≤ A := Finset.single_le_sum (fun k _ => sq_nonneg (u k)) hi
          nlinarith [sq_nonneg (u i)]
        rw [hAB, Finset.sum_eq_zero fun i hi => by rw [hu0 i hi, zero_mul]]
      · have hB_eq0 : B = 0 := by
          have := congrArg (· ^ 2) hB0; simpa [Real.sq_sqrt hB] using this
        have hv0 : ∀ i ∈ s, v i = 0 := fun i hi => by
          have hle : (v i) ^ 2 ≤ B := Finset.single_le_sum (fun k _ => sq_nonneg (v k)) hi
          nlinarith [sq_nonneg (v i)]
        rw [hAB, Finset.sum_eq_zero fun i hi => by rw [hv0 i hi, mul_zero]]
    · have hAB_pos : 0 < Real.sqrt A * Real.sqrt B :=
        lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hAB)
      have hsum_sq : 0 ≤ ∑ i ∈ s, (u i * Real.sqrt B - v i * Real.sqrt A) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp :
          (∑ i ∈ s, (u i * Real.sqrt B - v i * Real.sqrt A) ^ 2) =
            (Real.sqrt B) ^ 2 * A + (Real.sqrt A) ^ 2 * B -
              2 * (Real.sqrt A * Real.sqrt B) * (∑ i ∈ s, u i * v i) := by
        dsimp [A, B]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, Real.sq_sqrt hA, Real.sq_sqrt hB] at hsum_sq
      have h2AB : A * B = (Real.sqrt A * Real.sqrt B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
      have hlin : 2 * (Real.sqrt A * Real.sqrt B) * (∑ i ∈ s, u i * v i) ≤
          2 * (Real.sqrt A * Real.sqrt B) * (Real.sqrt A * Real.sqrt B) := by
        nlinarith
      exact le_of_mul_le_mul_left hlin (by positivity)
  have hsq_le : (∑ i ∈ s, (u i + v i) ^ 2) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have hlhs : (∑ i ∈ s, (u i + v i) ^ 2) = A + B + 2 * (∑ i ∈ s, u i * v i) := by
      dsimp [A, B]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hrhs : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
    linarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))]
  exact Real.sqrt_le_sqrt hsq_le

/-- Interval transfer of the rank-1 polynomial completion bound from `t₀ = (a + b) / 2` to `[a, b]`. -/
lemma herglotz_exp_eighth_interval_le
    {a b t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    {p : ℂ → ℂ} (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = (t : ℂ)) (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re)
    (L M : Fin 9 → ℝ) :
    let t₀ : ℝ := (a + b) / 2
    let Lm : Fin 1 → Fin 9 → ℝ := fun _ => L
    let Mm : Fin 1 → Fin 9 → ℝ := fun _ => M
    ‖taylorCoeff (fun z => Complex.exp (-p z)) 8‖ ≤
      (∑ i : Fin 9, ((L i) ^ 2 + (M i) ^ 2)) +
        Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) 8, (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff Lm Mm k) ^ 2) +
        ((b - a) / 2) * Real.sqrt (bL2Sq 1 8 a) := by
  intro t₀ Lm Mm
  have ht_pos : 0 < t := lt_of_lt_of_le ha hat
  have hbase := herglotz_exp_eighth_poly_comp_le ht_pos hp_diff hp0 hp_re Lm Mm
  simp only [Fin.sum_univ_one] at hbase
  let u : ℕ → ℝ := fun k => Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff Lm Mm k
  let v : ℕ → ℝ := fun k => Real.exp (-t) * pPoly k t - Real.exp (-t₀) * pPoly k t₀
  have huv : ∀ k : ℕ, Real.exp (-t) * pPoly k t - sqDiffCoeff Lm Mm k = u k + v k :=
    fun k => by dsimp [u, v]; ring
  have htri :
      Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) 8, (Real.exp (-t) * pPoly k t - sqDiffCoeff Lm Mm k) ^ 2) ≤
        Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) 8, (u k) ^ 2) +
          Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) 8, (v k) ^ 2) := by
    simp_rw [huv]
    exact sqrt_sum_add_sq_le (Finset.Icc (1 : ℕ) 8) u v
  have hlip :
      Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) 8, (v k) ^ 2) ≤
        ((b - a) / 2) * Real.sqrt (bL2Sq 1 8 a) := by
    let V : ℝ := ∑ k ∈ Finset.Icc (1 : ℕ) 8, (v k) ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb1_nn : 0 ≤ bL2Sq 1 8 a := by unfold bL2Sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hV0 : V = 0
    · change Real.sqrt V ≤ _
      rw [hV0, Real.sqrt_zero]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      have htt0 : t ≠ t₀ := by
        intro heq
        apply hV0
        dsimp [V, v]
        rw [heq]
        simp
      let lo : ℝ := min t t₀
      let hi : ℝ := max t t₀
      have hlo_lt_hi : lo < hi := min_lt_max.mpr htt0
      have ha_le_lo : a ≤ lo := le_min hat (by dsimp [t₀]; linarith)
      let ψ : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc (1 : ℕ) 8, v k * (Real.exp (-x) * dPoly 0 k x)
      have hψ_d : ∀ x : ℝ, HasDerivAt ψ
          (∑ k ∈ Finset.Icc (1 : ℕ) 8, v k * (Real.exp (-x) * dPoly 1 k x)) x := by
        intro x
        have hfun : ψ = ∑ k ∈ Finset.Icc (1 : ℕ) 8, fun y : ℝ => v k * (Real.exp (-y) * dPoly 0 k y) := by
          funext y; simp [ψ]
        rw [hfun]
        refine HasDerivAt.sum fun k _ => ?_
        exact (hasDerivAt_exp_neg_mul_dPoly 0 k x).const_mul (v k)
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ψ _ hlo_lt_hi
        (Differentiable.continuous fun x => (hψ_d x).differentiableAt).continuousOn
        (fun x _ => hψ_d x)
      have hdiff_abs : |ψ hi - ψ lo| = V := by
        have hsub_tt0 : ψ t - ψ t₀ = V := by
          dsimp [ψ, V, v, dPoly]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rcases lt_or_gt_of_ne htt0 with hlt | hgt
        · have h1 : lo = t := min_eq_left hlt.le
          have h2 : hi = t₀ := max_eq_right hlt.le
          rw [h1, h2, show ψ t₀ - ψ t = -(ψ t - ψ t₀) by ring, hsub_tt0, abs_neg, abs_of_pos hV_pos]
        · have h1 : lo = t₀ := min_eq_right hgt.le
          have h2 : hi = t := max_eq_left hgt.le
          rw [h1, h2, hsub_tt0, abs_of_pos hV_pos]
      have hslope_eq : V = (hi - lo) * |∑ k ∈ Finset.Icc (1 : ℕ) 8, v k * (Real.exp (-ξ) * dPoly 1 k ξ)| := by
        have hne : hi - lo ≠ 0 := sub_ne_zero.mpr hlo_lt_hi.ne'
        have hmvt : (∑ k ∈ Finset.Icc (1 : ℕ) 8, v k * (Real.exp (-ξ) * dPoly 1 k ξ)) * (hi - lo) =
            ψ hi - ψ lo := (eq_div_iff hne).mp hξ_eq
        have habs := congrArg abs hmvt
        rw [abs_mul, abs_of_pos (sub_pos.mpr hlo_lt_hi), hdiff_abs, mul_comm] at habs
        exact habs.symm
      let W : ℝ := ∑ k ∈ Finset.Icc (1 : ℕ) 8, (Real.exp (-ξ) * dPoly 1 k ξ) ^ 2
      have hW_le : W ≤ bL2Sq 1 8 a := by
        have hW_b : W ≤ bL2Sq 1 8 ξ := by
          unfold bL2Sq
          have hsub : Finset.Icc (1 : ℕ) 8 ⊆ Finset.range 9 := fun k hk =>
            Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        exact hW_b.trans (bL2Sq_antitone 1 8 (ha_le_lo.trans hξ_mem.1.le))
      have hcs : |∑ k ∈ Finset.Icc (1 : ℕ) 8, v k * (Real.exp (-ξ) * dPoly 1 k ξ)| ≤
          Real.sqrt V * Real.sqrt (bL2Sq 1 8 a) := by
        by_cases hB0 : bL2Sq 1 8 a = 0
        · have hW0 : W = 0 := le_antisymm (hW_le.trans hB0.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hw0 : ∀ k ∈ Finset.Icc (1 : ℕ) 8, Real.exp (-ξ) * dPoly 1 k ξ = 0 := fun k hk => by
            have hle := Finset.single_le_sum (fun j _ => sq_nonneg (Real.exp (-ξ) * dPoly 1 j ξ)) hk
            nlinarith [sq_nonneg (Real.exp (-ξ) * dPoly 1 k ξ)]
          rw [hB0, Real.sqrt_zero, mul_zero,
            Finset.sum_eq_zero fun k hk => by rw [hw0 k hk, mul_zero], abs_zero]
        · have hB_pos : 0 < bL2Sq 1 8 a := lt_of_le_of_ne hb1_nn (Ne.symm hB0)
          let sV := Real.sqrt V
          let sB := Real.sqrt (bL2Sq 1 8 a)
          have hsV : 0 < sV := Real.sqrt_pos.mpr hV_pos
          have hsB : 0 < sB := Real.sqrt_pos.mpr hB_pos
          calc
            |∑ k ∈ Finset.Icc (1 : ℕ) 8, v k * (Real.exp (-ξ) * dPoly 1 k ξ)|
                ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 8, |v k| * |Real.exp (-ξ) * dPoly 1 k ξ| := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                  refine Finset.sum_congr rfl fun k _ => abs_mul _ _
            _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 8,
                  ((sB / (2 * sV)) * (v k) ^ 2 + (sV / (2 * sB)) * (Real.exp (-ξ) * dPoly 1 k ξ) ^ 2) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  let a1 := |v k|
                  let b1 := |Real.exp (-ξ) * dPoly 1 k ξ|
                  have hsq : 0 ≤ (sB * a1 - sV * b1) ^ 2 / (2 * sV * sB) :=
                    div_nonneg (sq_nonneg _) (by positivity)
                  have hdiff :
                      ((sB / (2 * sV)) * (v k) ^ 2 + (sV / (2 * sB)) * (Real.exp (-ξ) * dPoly 1 k ξ) ^ 2) -
                        a1 * b1 =
                      (sB * a1 - sV * b1) ^ 2 / (2 * sV * sB) := by
                    have ha2 : (v k) ^ 2 = a1 ^ 2 := (sq_abs _).symm
                    have hb2 : (Real.exp (-ξ) * dPoly 1 k ξ) ^ 2 = b1 ^ 2 := (sq_abs _).symm
                    rw [ha2, hb2]
                    have hne : 2 * sV * sB ≠ 0 := by positivity
                    rw [eq_div_iff hne]
                    calc
                      (((sB / (2 * sV)) * a1 ^ 2 + (sV / (2 * sB)) * b1 ^ 2) - a1 * b1) * (2 * sV * sB)
                          = ((sB / (2 * sV)) * (2 * sV)) * sB * a1 ^ 2 +
                              ((sV / (2 * sB)) * (2 * sB)) * sV * b1 ^ 2 -
                              2 * sV * sB * a1 * b1 := by ring
                      _ = (sB * a1 - sV * b1) ^ 2 := by
                            rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsV.ne'),
                              div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsB.ne')]
                            ring
                  linarith
            _ = (sB / (2 * sV)) * V + (sV / (2 * sB)) * W := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ (sB / (2 * sV)) * V + (sV / (2 * sB)) * bL2Sq 1 8 a :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left hW_le (by positivity))
            _ = sV * sB := by
                  have hV_sq : V = sV ^ 2 := (Real.sq_sqrt hV_nn).symm
                  have hB_sq : bL2Sq 1 8 a = sB ^ 2 := (Real.sq_sqrt hb1_nn).symm
                  rw [hV_sq, hB_sq]
                  field_simp [hsV.ne', hsB.ne']
                  ring
      have hlen_le : hi - lo ≤ (b - a) / 2 := by
        dsimp [hi, lo, t₀]
        rcases le_total t ((a + b) / 2) with h1 | h1
        · rw [max_eq_right h1, min_eq_left h1]; linarith
        · rw [max_eq_left h1, min_eq_right h1]; linarith
      have hV_bound : V ≤ ((b - a) / 2) * (Real.sqrt V * Real.sqrt (bL2Sq 1 8 a)) :=
        hslope_eq.trans_le (mul_le_mul hlen_le hcs (abs_nonneg _) (by linarith))
      have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
      have hmul : Real.sqrt V * Real.sqrt V ≤ Real.sqrt V * (((b - a) / 2) * Real.sqrt (bL2Sq 1 8 a)) := by
        rw [Real.mul_self_sqrt hV_nn]
        linarith
      exact le_of_mul_le_mul_left hmul hsV_pos
  linarith [hbase, htri, hlip]

/-! ## Division-free integer Laguerre recurrences and 46-cell certificate checker -/

/-- Exact integer Laguerre polynomial `k! * 128^k * P_k(m / 256)`. -/
def pIntScaled : ℕ → ℤ → ℤ
  | 0, _ => 1
  | 1, m => -m
  | k + 2, m =>
      (256 * ((k + 1 : ℕ) : ℤ) - m) * pIntScaled (k + 1) m -
        16384 * (k : ℤ) * ((k + 1 : ℕ) : ℤ) * pIntScaled k m

def pDenom8 : ℤ := 40320 * (128 : ℤ) ^ 8

/-- Exact integer Laguerre polynomial `8! * 128^8 * P_k(m / 256)` for `k ≤ 8`. -/
def pInt8 (k : ℕ) (m : ℤ) : ℤ :=
  ((40320 / Nat.factorial k : ℕ) : ℤ) * (128 : ℤ) ^ (8 - k) * pIntScaled k m

def sumPrefix : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, f => sumPrefix k f + f k

lemma sumPrefix_eq (k : ℕ) (f : ℕ → ℤ) :
    sumPrefix k f = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumPrefix, ih, Finset.sum_range_succ]

def sumFin9 (g : Fin 9 → ℤ) : ℤ :=
  g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8

lemma sumFin9_eq (g : Fin 9 → ℤ) : sumFin9 g = ∑ i : Fin 9, g i := by
  unfold sumFin9
  simp [Fin.sum_univ_succ]
  ring

def sumRange9 (f : ℕ → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

lemma sumRange9_eq (f : ℕ → ℤ) : sumRange9 f = ∑ k ∈ Finset.range 9, f k := by
  unfold sumRange9
  simp [Finset.sum_range_succ]

def sumIcc18 (f : ℕ → ℤ) : ℤ :=
  f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

lemma sumIcc18_eq (f : ℕ → ℤ) : sumIcc18 f = ∑ k ∈ Finset.Icc (1 : ℕ) 8, f k := by
  have hset : Finset.Icc (1 : ℕ) 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  rw [hset]
  unfold sumIcc18
  simp
  ring

def vec9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℤ) (i : Fin 9) : ℤ :=
  match i.1 with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | _ => a8

/-- Exact integer derivative coefficient `8! * 128^8 * d_{k,l}(m / 256)` for `k ≤ 8`. -/
def dInt8 : ℕ → ℕ → ℤ → ℤ
  | 0, k, m => pInt8 k m
  | l + 1, k, m => -dInt8 l k m - 2 * sumPrefix k (fun j => dInt8 l j m)

lemma pIntScaled_cast (k : ℕ) (m : ℤ) :
    (pIntScaled k m : ℝ) =
      ((Nat.factorial k : ℝ) * (128 : ℝ) ^ k) * pPoly k ((m : ℝ) / 256) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | n
    · simp [pIntScaled, pPoly]
    · simp [pIntScaled, pPoly]; ring
    · simp only [pIntScaled, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have hrec := pPoly_succ_succ_mul n ((m : ℝ) / 256)
      have hfac1 : (Nat.factorial (n + 2) : ℝ) = ((n + 2 : ℕ) : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac0 : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow2 : (128 : ℝ) ^ (n + 2) = (128 : ℝ) ^ n * 16384 := by rw [pow_add]; norm_num
      have hpow1 : (128 : ℝ) ^ (n + 1) = (128 : ℝ) ^ n * 128 := by rw [pow_succ]
      rw [hfac1]
      have hsub :
          ((n + 2 : ℕ) : ℝ) * (Nat.factorial (n + 1) : ℝ) * (128 : ℝ) ^ (n + 2) *
              pPoly (n + 2) ((m : ℝ) / 256) =
            (Nat.factorial (n + 1) : ℝ) * (128 : ℝ) ^ (n + 2) *
              (((n + 2 : ℕ) : ℝ) * pPoly (n + 2) ((m : ℝ) / 256)) := by ring
      rw [hsub, hrec, hfac0, hpow2, hpow1]
      push_cast
      ring

lemma pInt8_cast {k : ℕ} (hk : k ≤ 8) (m : ℤ) :
    (pInt8 k m : ℝ) = (pDenom8 : ℝ) * pPoly k ((m : ℝ) / 256) := by
  unfold pInt8 pDenom8
  push_cast
  rw [pIntScaled_cast]
  have hfac_dvd : (40320 / Nat.factorial k) * Nat.factorial k = 40320 := by
    interval_cases k <;> decide
  have hfac_r : (((40320 / Nat.factorial k : ℕ) : ℝ) * (Nat.factorial k : ℝ)) = 40320 := by
    exact_mod_cast hfac_dvd
  have hpow_r : (128 : ℝ) ^ (8 - k) * (128 : ℝ) ^ k = (128 : ℝ) ^ 8 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  calc
    ((40320 / Nat.factorial k : ℕ) : ℝ) * (128 : ℝ) ^ (8 - k) *
        ((Nat.factorial k : ℝ) * (128 : ℝ) ^ k * pPoly k ((m : ℝ) / 256))
        = (((40320 / Nat.factorial k : ℕ) : ℝ) * (Nat.factorial k : ℝ)) *
            ((128 : ℝ) ^ (8 - k) * (128 : ℝ) ^ k) * pPoly k ((m : ℝ) / 256) := by ring
    _ = (40320 * (128 : ℝ) ^ 8) * pPoly k ((m : ℝ) / 256) := by rw [hfac_r, hpow_r]
    _ = _ := by norm_num

lemma dInt8_cast (l : ℕ) {k : ℕ} (hk : k ≤ 8) (m : ℤ) :
    (dInt8 l k m : ℝ) = (pDenom8 : ℝ) * dPoly l k ((m : ℝ) / 256) := by
  induction l generalizing k with
  | zero => exact pInt8_cast hk m
  | succ l ih =>
    simp only [dInt8, sumPrefix_eq, dPoly, Int.cast_sub, Int.cast_neg, Int.cast_mul,
      Int.cast_ofNat, Int.cast_sum]
    rw [ih hk]
    have hsum : (∑ j ∈ Finset.range k, (dInt8 l j m : ℝ)) =
        (pDenom8 : ℝ) * ∑ j ∈ Finset.range k, dPoly l j ((m : ℝ) / 256) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact ih ((Finset.mem_range.mp hj).le.trans hk)
    rw [hsum]
    ring

structure TailCell where
  ka : ℕ
  kb : ℕ
  L : Fin 9 → ℤ
  M : Fin 9 → ℤ
  r1 : ℕ
  r2 : ℕ

def rank1SqDiffInt (L M : Fin 9 → ℤ) (k : ℕ) : ℤ :=
  sumFin9 fun i => sumFin9 fun j =>
    if i.1 + j.1 = k then L i * L j - M i * M j else 0

def remDenomInt : ℤ := (fpScale30 : ℤ) * pDenom8
def dkScaleInt : ℤ := 40320 * (2 : ℤ) ^ 58

def checkTailCell (c : TailCell) : Bool :=
  let mMid : ℕ := c.ka + c.kb
  let elo : ℤ := (powLo30 mMid : ℤ)
  let ehi : ℤ := (powHi30 mMid : ℤ)
  let eInt : ℤ := sumFin9 fun i => (c.L i * c.L i + c.M i * c.M i)
  let remNumSq : ℤ :=
    sumIcc18 fun k =>
      let pk := pInt8 k (mMid : ℤ)
      let dk := dkScaleInt * rank1SqDiffInt c.L c.M k
      let u1 := elo * pk - dk
      let u2 := ehi * pk - dk
      max (u1 * u1) (u2 * u2)
  let ehi2a : ℤ := (powHi30 (4 * c.ka) : ℤ)
  let b1NumSq : ℤ := sumRange9 fun k => (dInt8 1 k (2 * (c.ka : ℤ))) ^ 2
  let lipLhs : ℤ := 1000000000000 * ((c.kb : ℤ) - (c.ka : ℤ)) ^ 2 * ehi2a * b1NumSq
  let lipRhs : ℤ := (c.r2 : ℤ) ^ 2 * 65536 * (fpScale30 : ℤ) * pDenom8 ^ 2
  decide
    (0 < c.ka ∧
      c.ka < c.kb ∧
      c.kb < 4096 ∧
      1000000000000 * remNumSq ≤ ((c.r1 : ℤ) * remDenomInt) ^ 2 ∧
      lipLhs ≤ lipRhs ∧
      1000000 * eInt + 268435456 * ((c.r1 : ℤ) + (c.r2 : ℤ)) < 735 * 1000 * 268435456)

def checkChain : List TailCell → ℕ → ℕ → Bool
  | [], cur, target => decide (cur = target)
  | c :: cs, cur, target => decide (c.ka = cur) && checkTailCell c && checkChain cs c.kb target

private lemma checkChain_append :
    ∀ (xs ys : List TailCell) (a b c : ℕ),
      checkChain xs a b = true → checkChain ys b c = true →
      checkChain (xs ++ ys) a c = true
  | [], ys, a, b, c, h1, h2 => by
      unfold checkChain at h1
      simp only [decide_eq_true_eq] at h1
      subst h1; exact h2
  | x :: xs, ys, a, b, c, h1, h2 => by
      simp only [List.cons_append, checkChain, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, checkChain_append xs ys x.kb b c h1.2 h2⟩

def tailCellsNearSevenHalves : List TailCell := [
  { ka := 448, kb := 449, L := vec9 4390 (-8526) 3792 (-1098) (-2483) (-1226) 193 1121 (-80), M := vec9 3488 (-2619) (-6099) 2428 3815 982 (-1246) (-805) 73, r1 := 93, r2 := 2912 },
  { ka := 449, kb := 450, L := vec9 4392 (-8502) 3788 (-1133) (-2489) (-1210) 210 1131 (-100), M := vec9 3505 (-2627) (-6088) 2471 3807 944 (-1281) (-804) 84, r1 := 73, r2 := 2905 },
  { ka := 450, kb := 451, L := vec9 4391 (-8478) 3782 (-1167) (-2476) (-1166) 248 1140 (-120), M := vec9 3515 (-2632) (-6091) 2521 3805 925 (-1305) (-798) 94, r1 := 49, r2 := 2897 },
  { ka := 451, kb := 452, L := vec9 4403 (-8433) 3767 (-1229) (-2465) (-1125) 273 1153 (-124), M := vec9 3547 (-2626) (-6094) 2577 3814 867 (-1339) (-809) 102, r1 := 88, r2 := 2890 },
  { ka := 452, kb := 453, L := vec9 4401 (-8411) 3775 (-1261) (-2470) (-1100) 289 1159 (-134), M := vec9 3557 (-2628) (-6076) 2614 3823 836 (-1370) (-801) 120, r1 := 101, r2 := 2883 },
  { ka := 453, kb := 455, L := vec9 4406 (-8380) 3764 (-1306) (-2466) (-1059) 326 1173 (-159), M := vec9 3580 (-2651) (-6058) 2666 3805 780 (-1426) (-803) 131, r1 := 113, r2 := 5750 },
  { ka := 455, kb := 457, L := vec9 4410 (-8328) 3761 (-1378) (-2478) (-1017) 365 1185 (-194), M := vec9 3610 (-2660) (-6034) 2749 3783 710 (-1508) (-795) 159, r1 := 92, r2 := 5721 },
  { ka := 457, kb := 459, L := vec9 4417 (-8279) 3744 (-1453) (-2435) (-926) 402 1198 (-192), M := vec9 3642 (-2677) (-6021) 2824 3802 616 (-1560) (-788) 188, r1 := 86, r2 := 5693 },
  { ka := 459, kb := 461, L := vec9 4410 (-8243) 3744 (-1501) (-2427) (-874) 467 1221 (-253), M := vec9 3651 (-2691) (-6007) 2906 3773 569 (-1602) (-776) 203, r1 := 66, r2 := 5664 }
]

def tailCellsLowerMid : List TailCell := [
  { ka := 461, kb := 463, L := vec9 4411 (-8203) 3746 (-1553) (-2416) (-825) 494 1230 (-272), M := vec9 3673 (-2712) (-5973) 2970 3761 480 (-1675) (-785) 219, r1 := 107, r2 := 5636 },
  { ka := 463, kb := 465, L := vec9 4395 (-8178) 3749 (-1586) (-2370) (-747) 545 1245 (-301), M := vec9 3670 (-2728) (-5960) 3053 3773 444 (-1682) (-752) 249, r1 := 85, r2 := 5608 },
  { ka := 465, kb := 469, L := vec9 4387 (-8123) 3752 (-1651) (-2367) (-707) 581 1256 (-369), M := vec9 3690 (-2750) (-5921) 3172 3718 342 (-1783) (-731) 283, r1 := 93, r2 := 11161 },
  { ka := 469, kb := 473, L := vec9 4382 (-8045) 3751 (-1757) (-2304) (-569) 649 1267 (-404), M := vec9 3715 (-2780) (-5881) 3297 3701 169 (-1891) (-733) 325, r1 := 60, r2 := 11055 },
  { ka := 473, kb := 477, L := vec9 4379 (-7996) 3745 (-1820) (-2275) (-490) 695 1280 (-483), M := vec9 3750 (-2841) (-5789) 3426 3656 47 (-1981) (-666) 389, r1 := 69, r2 := 10952 },
  { ka := 477, kb := 481, L := vec9 4368 (-7914) 3735 (-1914) (-2175) (-332) 772 1282 (-511), M := vec9 3769 (-2854) (-5767) 3586 3631 (-83) (-2056) (-642) 440, r1 := 88, r2 := 10855 },
  { ka := 481, kb := 485, L := vec9 4328 (-7867) 3755 (-1978) (-2122) (-230) 821 1294 (-553), M := vec9 3744 (-2878) (-5739) 3720 3586 (-177) (-2121) (-530) 530, r1 := 47, r2 := 10763 },
  { ka := 485, kb := 489, L := vec9 4321 (-7836) 3768 (-2003) (-2029) (-98) 899 1310 (-627), M := vec9 3760 (-2958) (-5631) 3809 3591 (-313) (-2145) (-545) 524, r1 := 75, r2 := 10676 },
  { ka := 489, kb := 493, L := vec9 4296 (-7780) 3781 (-2072) (-1965) 29 943 1277 (-692), M := vec9 3753 (-2986) (-5587) 3924 3544 (-425) (-2231) (-484) 582, r1 := 69, r2 := 10596 }
]

def tailCellsCentralMid : List TailCell := [
  { ka := 493, kb := 497, L := vec9 4267 (-7750) 3820 (-2071) (-1919) 107 1017 1281 (-754), M := vec9 3738 (-3037) (-5496) 4048 3482 (-505) (-2303) (-475) 607, r1 := 101, r2 := 10523 },
  { ka := 497, kb := 501, L := vec9 4228 (-7726) 3835 (-2084) (-1814) 180 1000 1260 (-761), M := vec9 3706 (-3090) (-5451) 4174 3450 (-619) (-2341) (-416) 679, r1 := 80, r2 := 10456 },
  { ka := 501, kb := 505, L := vec9 4201 (-7679) 3871 (-2133) (-1719) 332 1060 1253 (-815), M := vec9 3698 (-3118) (-5366) 4271 3470 (-738) (-2358) (-389) 687, r1 := 43, r2 := 10395 },
  { ka := 505, kb := 513, L := vec9 4133 (-7672) 3943 (-2127) (-1683) 398 1099 1247 (-919), M := vec9 3623 (-3228) (-5261) 4362 3338 (-898) (-2464) (-284) 774, r1 := 91, r2 := 20683 },
  { ka := 513, kb := 521, L := vec9 4064 (-7630) 3999 (-2127) (-1455) 628 1136 1148 (-1008), M := vec9 3563 (-3343) (-5126) 4557 3296 (-1083) (-2513) (-262) 789, r1 := 80, r2 := 20508 },
  { ka := 521, kb := 529, L := vec9 3997 (-7556) 4031 (-2150) (-1273) 780 1160 1100 (-1033), M := vec9 3519 (-3406) (-5015) 4819 3161 (-1241) (-2573) (-121) 927, r1 := 112, r2 := 20381 },
  { ka := 529, kb := 537, L := vec9 3869 (-7555) 4157 (-2086) (-1089) 902 1166 1069 (-1084), M := vec9 3391 (-3496) (-4855) 5034 3154 (-1355) (-2523) (-27) 976, r1 := 70, r2 := 20296 },
  { ka := 537, kb := 545, L := vec9 3800 (-7505) 4254 (-2066) (-1028) 931 1162 1050 (-1162), M := vec9 3346 (-3572) (-4635) 5229 2998 (-1555) (-2618) 75 1069, r1 := 63, r2 := 20245 },
  { ka := 545, kb := 553, L := vec9 3670 (-7499) 4421 (-1997) (-906) 1019 1149 970 (-1246), M := vec9 3212 (-3650) (-4443) 5389 2957 (-1696) (-2633) 101 1065, r1 := 81, r2 := 20221 }
]

def tailCellsUpperMid : List TailCell := [
  { ka := 553, kb := 561, L := vec9 3549 (-7490) 4558 (-1954) (-790) 1162 1202 909 (-1281), M := vec9 3075 (-3749) (-4310) 5477 2808 (-1849) (-2684) 173 1113, r1 := 33, r2 := 20213 },
  { ka := 561, kb := 569, L := vec9 3407 (-7475) 4680 (-1915) (-758) 1186 1239 891 (-1245), M := vec9 2942 (-3829) (-4105) 5566 2695 (-1946) (-2627) 190 1075, r1 := 6853, r2 := 20212 },
  { ka := 569, kb := 577, L := vec9 3209 (-7445) 4866 (-1857) (-845) 1099 1250 846 (-1111), M := vec9 2760 (-3849) (-3828) 5668 2667 (-1892) (-2471) 158 957, r1 := 20836, r2 := 20210 },
  { ka := 577, kb := 585, L := vec9 2592 (-8137) 5472 (-1570) (-1355) 881 1663 1251 (-834), M := vec9 1963 (-4112) (-3687) 5034 2297 (-2143) (-2706) (-288) 638, r1 := 99, r2 := 20198 },
  { ka := 585, kb := 593, L := vec9 3191 (-7367) 4648 (-2271) (-583) 1447 1300 510 (-987), M := vec9 3001 (-3702) (-3176) 6683 2997 (-1516) (-1832) 483 910, r1 := 85, r2 := 20171 },
  { ka := 593, kb := 601, L := vec9 3110 (-7331) 4689 (-2344) (-529) 1524 1342 446 (-887), M := vec9 2947 (-3733) (-2971) 6827 2915 (-1551) (-1660) 527 809, r1 := 121, r2 := 20123 },
  { ka := 601, kb := 609, L := vec9 (-2808) 7758 (-4582) 2476 539 (-1834) (-1711) (-543) 734, M := vec9 2343 (-4502) (-3862) 5328 1359 (-2846) (-2454) 59 614, r1 := 62, r2 := 20050 },
  { ka := 609, kb := 625, L := vec9 (-3237) 6695 (-3964) 2775 (-118) (-1922) (-1127) 146 749, M := vec9 2999 (-4079) (-3369) 5973 1227 (-2531) (-1561) 628 695, r1 := 68273, r2 := 39897 },
  { ka := 625, kb := 641, L := vec9 3589 (-6711) 2804 (-3534) 1237 2737 1135 (-573) (-675), M := vec9 4054 (-3611) (-2765) 7041 1038 (-2092) (-368) 1398 762, r1 := 92, r2 := 39314 }
]

def tailCellsFarSeven : List TailCell := [
  { ka := 641, kb := 657, L := vec9 3650 (-6519) 2474 (-3651) 1713 2799 913 (-873) (-500), M := vec9 4280 (-3562) (-2537) 6979 325 (-2171) 169 1610 584, r1 := 170, r2 := 38503 },
  { ka := 657, kb := 673, L := vec9 (-3647) 6377 (-2340) 3623 (-2104) (-2698) (-645) 1098 330, M := vec9 4334 (-3583) (-2302) 6948 (-234) (-2228) 613 1676 397, r1 := 109, r2 := 37497 },
  { ka := 673, kb := 705, L := vec9 (-3536) 6274 (-2386) 3464 (-2462) (-2422) (-321) 1304 50, M := vec9 4190 (-3710) (-1877) 6976 (-857) (-2276) 1107 1619 67, r1 := 73, r2 := 72711 },
  { ka := 705, kb := 737, L := vec9 2756 (-6382) 3909 (-3134) 1651 1950 348 (-1353) 239, M := vec9 2958 (-4116) (-812) 7431 (-866) (-2646) 848 1211 (-252), r1 := 77, r2 := 67930 },
  { ka := 737, kb := 769, L := vec9 (-3597) 5757 (-2678) 2869 (-3218) (-1089) 1058 1571 (-684), M := vec9 3354 (-4862) (-2119) 5403 (-3464) (-2827) 1936 1367 (-641), r1 := 87, r2 := 63852 },
  { ka := 769, kb := 801, L := vec9 (-3385) 5721 (-2763) 2563 (-3481) (-517) 1423 1462 (-1012), M := vec9 3200 (-4935) (-1500) 5455 (-3769) (-2237) 2564 1213 (-987), r1 := 46, r2 := 61271 },
  { ka := 801, kb := 833, L := vec9 1185 (-4090) 8896 (-5400) (-3186) 1477 1872 (-1263) 498, M := vec9 791 (-2466) 351 3370 (-1886) (-1763) 964 733 (-333), r1 := 96, r2 := 60209 },
  { ka := 833, kb := 865, L := vec9 891 (-3500) 9497 (-6013) (-3026) 2504 2392 (-1127) 419, M := vec9 434 (-1785) (-477) 1266 (-1064) (-36) 1304 552 (-213), r1 := 71, r2 := 60049 },
  { ka := 865, kb := 897, L := vec9 (-1836) 4940 (-5592) 2546 (-2926) (-1235) 673 841 (-755), M := vec9 1856 (-3865) 2077 6126 (-4590) (-2645) 1406 369 (-764), r1 := 65, r2 := 59950 },
  { ka := 897, kb := 904, L := vec9 507 (-3428) 8475 (-7966) (-3464) 1881 945 (-931) 186, M := vec9 (-209) 358 (-411) (-767) 591 403 (-49) 7 73, r1 := 835, r2 := 12964 }
]

def tailCells : List TailCell :=
  tailCellsNearSevenHalves ++ tailCellsLowerMid ++ tailCellsCentralMid ++ tailCellsUpperMid ++ tailCellsFarSeven

def checkTailEndpointB0 : Bool :=
  let ehiTail : ℤ := (powHi30 (4 * 904) : ℤ)
  let sumSqInt : ℤ := sumRange9 fun k => (pInt8 k 1808) ^ 2
  decide (1000000 * ehiTail * sumSqInt < 735 * 735 * (fpScale30 : ℤ) * pDenom8 ^ 2)

private theorem tailCellsNearSevenHalves_ok : checkChain tailCellsNearSevenHalves 448 461 = true := by decide
private theorem tailCellsLowerMid_ok : checkChain tailCellsLowerMid 461 493 = true := by decide
private theorem tailCellsCentralMid_ok : checkChain tailCellsCentralMid 493 553 = true := by decide
private theorem tailCellsUpperMid_ok : checkChain tailCellsUpperMid 553 641 = true := by decide
private theorem tailCellsFarSeven_ok : checkChain tailCellsFarSeven 641 904 = true := by decide

theorem allTailCells_ok : checkChain tailCells 448 904 = true := by
  unfold tailCells
  exact checkChain_append _ _ 448 641 904
    (checkChain_append _ _ 448 553 641
      (checkChain_append _ _ 448 493 553
        (checkChain_append _ _ 448 461 493 tailCellsNearSevenHalves_ok tailCellsLowerMid_ok)
        tailCellsCentralMid_ok)
      tailCellsUpperMid_ok)
    tailCellsFarSeven_ok

theorem tailEndpointB0_ok : checkTailEndpointB0 = true := by decide

private lemma checkTailCell_sound (c : TailCell) (hok : checkTailCell c = true)
    {t : ℝ} (hat : (c.ka : ℝ) / 128 ≤ t) (htb : t ≤ (c.kb : ℝ) / 128)
    {p : ℂ → ℂ} (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = (t : ℂ)) (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re) :
    ‖taylorCoeff (fun z => Complex.exp (-p z)) 8‖ < 735 / 1000 := by
  unfold checkTailCell at hok
  simp only [decide_eq_true_eq, sumFin9_eq, sumIcc18_eq, sumRange9_eq] at hok
  rcases hok with ⟨hka_pos, hkakb, hkb_lt, hrem_le, hlip_le, htot_lt⟩
  let a : ℝ := (c.ka : ℝ) / 128
  let b : ℝ := (c.kb : ℝ) / 128
  change a ≤ t at hat
  change t ≤ b at htb
  have ha_pos : 0 < a := by
    dsimp [a]; exact div_pos (Nat.cast_pos.mpr hka_pos) (by norm_num)
  have hS_pos : (0 : ℝ) < (fpScale30 : ℝ) := by unfold fpScale30; norm_num
  have hpD_pos : (0 : ℝ) < (pDenom8 : ℝ) := by unfold pDenom8; push_cast; norm_num
  have hrD_eq : (remDenomInt : ℝ) = (fpScale30 : ℝ) * (pDenom8 : ℝ) := by
    unfold remDenomInt; push_cast; rfl
  have hrD_pos : (0 : ℝ) < (remDenomInt : ℝ) := by rw [hrD_eq]; positivity
  have hdk_scale : (268435456 : ℝ) * (dkScaleInt : ℝ) = (remDenomInt : ℝ) := by
    unfold dkScaleInt remDenomInt fpScale30 pDenom8; push_cast; norm_num
  let Lr : Fin 9 → ℝ := fun i => (c.L i : ℝ) / 16384
  let Mr : Fin 9 → ℝ := fun i => (c.M i : ℝ) / 16384
  have hint := herglotz_exp_eighth_interval_le ha_pos hat htb hp_diff hp0 hp_re Lr Mr
  let t₀ : ℝ := (a + b) / 2
  have ht0_pos_eq : t₀ = (((c.ka + c.kb : ℕ) : ℤ) : ℝ) / 256 := by
    dsimp [t₀, a, b]; push_cast; ring
  have ht0_eq : -t₀ = -((c.ka + c.kb : ℕ) : ℝ) / 256 := by
    dsimp [t₀, a, b]; push_cast; ring
  have hmMid_lt : c.ka + c.kb < 2 ^ 20 := by omega
  have h4ka_lt : 4 * c.ka < 2 ^ 20 := by omega
  have helo_t0 : (powLo30 (c.ka + c.kb) : ℝ) ≤ (fpScale30 : ℝ) * Real.exp (-t₀) := by
    have h := powLo30_le_exp hmMid_lt
    rw [← ht0_eq, div_le_iff₀ hS_pos] at h
    linarith
  have hehi_t0 : (fpScale30 : ℝ) * Real.exp (-t₀) ≤ (powHi30 (c.ka + c.kb) : ℝ) := by
    have h := exp_le_powHi30 hmMid_lt
    rw [← ht0_eq, le_div_iff₀ hS_pos] at h
    linarith
  have hD_eq : ∀ k : ℕ,
      (268435456 : ℝ) * sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k =
        (rank1SqDiffInt c.L c.M k : ℝ) := by
    intro k
    unfold sqDiffCoeff rank1SqDiffInt
    simp only [Fin.sum_univ_one, Lr, Mr, sumFin9_eq, Int.cast_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> (push_cast; ring)
  have hrem_real :
      Real.sqrt (∑ k ∈ Finset.Icc (1 : ℕ) 8,
        (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k) ^ 2) ≤
      (c.r1 : ℝ) / 1000000 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (c.r1 : ℝ) / 1000000)]
    refine Real.sqrt_le_sqrt ?_
    have hscaled :
        (1000000000000 : ℝ) * (remDenomInt : ℝ) ^ 2 *
          (∑ k ∈ Finset.Icc (1 : ℕ) 8,
            (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k) ^ 2) ≤
          (c.r1 : ℝ) ^ 2 * (remDenomInt : ℝ) ^ 2 := by
      have hsum_term :
          (remDenomInt : ℝ) ^ 2 *
            (∑ k ∈ Finset.Icc (1 : ℕ) 8,
              (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k) ^ 2) ≤
            (((∑ k ∈ Finset.Icc (1 : ℕ) 8,
                let pk := pInt8 k ((c.ka + c.kb : ℕ) : ℤ)
                let dk := dkScaleInt * rank1SqDiffInt c.L c.M k
                let u1 := (powLo30 (c.ka + c.kb) : ℤ) * pk - dk
                let u2 := (powHi30 (c.ka + c.kb) : ℤ) * pk - dk
                max (u1 * u1) (u2 * u2) : ℤ)) : ℝ) := by
        rw [Finset.mul_sum, Int.cast_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk8 : k ≤ 8 := (Finset.mem_Icc.mp hk).2
        have hterm_eq :
            (remDenomInt : ℝ) *
              (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k) =
            ((fpScale30 : ℝ) * Real.exp (-t₀)) * (pInt8 k ((c.ka + c.kb : ℕ) : ℤ) : ℝ) -
              (dkScaleInt : ℝ) * (rank1SqDiffInt c.L c.M k : ℝ) := by
          have hp_eq : (pDenom8 : ℝ) * pPoly k t₀ = (pInt8 k ((c.ka + c.kb : ℕ) : ℤ) : ℝ) := by
            rw [ht0_pos_eq, ← pInt8_cast hk8]
          have hsub_dist :
              (remDenomInt : ℝ) *
                (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k) =
              (remDenomInt : ℝ) * (Real.exp (-t₀) * pPoly k t₀) -
                (remDenomInt : ℝ) * sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k := by ring
          have hpart1 : (remDenomInt : ℝ) * (Real.exp (-t₀) * pPoly k t₀) =
              ((fpScale30 : ℝ) * Real.exp (-t₀)) * (pInt8 k ((c.ka + c.kb : ℕ) : ℤ) : ℝ) := by
            rw [hrD_eq, ← hp_eq]; ring
          have hpart2 : (remDenomInt : ℝ) * sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k =
              (dkScaleInt : ℝ) * (rank1SqDiffInt c.L c.M k : ℝ) := by
            rw [← hdk_scale, ← hD_eq k]; ring
          rw [hsub_dist, hpart1, hpart2]
        have hsq_pull :
            (remDenomInt : ℝ) ^ 2 *
              (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k) ^ 2 =
            ((remDenomInt : ℝ) *
              (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k)) ^ 2 := by
          ring
        rw [hsq_pull, hterm_eq]
        let pk_r : ℝ := (pInt8 k ((c.ka + c.kb : ℕ) : ℤ) : ℝ)
        let dk_r : ℝ := (dkScaleInt : ℝ) * (rank1SqDiffInt c.L c.M k : ℝ)
        let u1_r : ℝ := (powLo30 (c.ka + c.kb) : ℝ) * pk_r - dk_r
        let u2_r : ℝ := (powHi30 (c.ka + c.kb) : ℝ) * pk_r - dk_r
        let x_r : ℝ := ((fpScale30 : ℝ) * Real.exp (-t₀)) * pk_r - dk_r
        change x_r ^ 2 ≤ _
        have hmax_cast :
            (((max (((powLo30 (c.ka + c.kb) : ℤ) * pInt8 k ((c.ka + c.kb : ℕ) : ℤ) -
                      dkScaleInt * rank1SqDiffInt c.L c.M k) *
                    ((powLo30 (c.ka + c.kb) : ℤ) * pInt8 k ((c.ka + c.kb : ℕ) : ℤ) -
                      dkScaleInt * rank1SqDiffInt c.L c.M k))
                  (((powHi30 (c.ka + c.kb) : ℤ) * pInt8 k ((c.ka + c.kb : ℕ) : ℤ) -
                      dkScaleInt * rank1SqDiffInt c.L c.M k) *
                    ((powHi30 (c.ka + c.kb) : ℤ) * pInt8 k ((c.ka + c.kb : ℕ) : ℤ) -
                      dkScaleInt * rank1SqDiffInt c.L c.M k)) : ℤ)) : ℝ) =
              max (u1_r ^ 2) (u2_r ^ 2) := by
          rw [Int.cast_max]; dsimp [u1_r, u2_r, pk_r, dk_r]; push_cast; ring_nf
        rw [hmax_cast]
        have hbetw : (u1_r ≤ x_r ∧ x_r ≤ u2_r) ∨ (u2_r ≤ x_r ∧ x_r ≤ u1_r) := by
          rcases le_total 0 pk_r with hp_nn | hp_np
          · left; exact ⟨sub_le_sub_right (mul_le_mul_of_nonneg_right helo_t0 hp_nn) _,
              sub_le_sub_right (mul_le_mul_of_nonneg_right hehi_t0 hp_nn) _⟩
          · right; exact ⟨sub_le_sub_right (mul_le_mul_of_nonpos_right hehi_t0 hp_np) _,
              sub_le_sub_right (mul_le_mul_of_nonpos_right helo_t0 hp_np) _⟩
        have hsq_conv : ∀ y z w : ℝ, y ≤ z → z ≤ w → z ^ 2 ≤ max (y ^ 2) (w ^ 2) := by
          intro y z w hyz hzw
          rcases le_total 0 z with hz0 | hz0
          · exact le_trans (pow_le_pow_left₀ hz0 hzw 2) (le_max_right _ _)
          · have : z ^ 2 ≤ y ^ 2 := by nlinarith
            exact le_trans this (le_max_left _ _)
        rcases hbetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hsq_conv u1_r x_r u2_r h1 h2
        · rw [max_comm]; exact hsq_conv u2_r x_r u1_r h1 h2
      have hcast_le :
          (1000000000000 : ℝ) *
            (((∑ k ∈ Finset.Icc (1 : ℕ) 8,
                let pk := pInt8 k ((c.ka + c.kb : ℕ) : ℤ)
                let dk := dkScaleInt * rank1SqDiffInt c.L c.M k
                let u1 := (powLo30 (c.ka + c.kb) : ℤ) * pk - dk
                let u2 := (powHi30 (c.ka + c.kb) : ℤ) * pk - dk
                max (u1 * u1) (u2 * u2) : ℤ)) : ℝ) ≤
            (c.r1 : ℝ) ^ 2 * (remDenomInt : ℝ) ^ 2 := by
        have h := (Int.cast_le (R := ℝ)).mpr hrem_le
        convert h using 1 <;> (push_cast; ring)
      nlinarith
    have hpos_fac : (0 : ℝ) < (1000000000000 : ℝ) * (remDenomInt : ℝ) ^ 2 := by positivity
    rw [div_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000 : ℝ) ^ 2)]
    have hrew : (1000000000000 : ℝ) * (remDenomInt : ℝ) ^ 2 *
        (∑ k ∈ Finset.Icc (1 : ℕ) 8,
          (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k) ^ 2) =
        ((remDenomInt : ℝ) ^ 2) *
          ((∑ k ∈ Finset.Icc (1 : ℕ) 8,
            (Real.exp (-t₀) * pPoly k t₀ - sqDiffCoeff (fun _ : Fin 1 => Lr) (fun _ : Fin 1 => Mr) k) ^ 2) *
            (1000000 : ℝ) ^ 2) := by ring
    rw [hrew] at hscaled
    have hrD2_pos : (0 : ℝ) < (remDenomInt : ℝ) ^ 2 := by positivity
    nlinarith
  have hlip_real : ((b - a) / 2) * Real.sqrt (bL2Sq 1 8 a) ≤ (c.r2 : ℝ) / 1000000 := by
    have hba_nn : 0 ≤ (b - a) / 2 := by
      dsimp [a, b]; have : (c.ka : ℝ) ≤ (c.kb : ℝ) := by exact_mod_cast hkakb.le
      linarith
    rw [← Real.sqrt_sq hba_nn, ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (c.r2 : ℝ) / 1000000)]
    refine Real.sqrt_le_sqrt ?_
    have hb1_eq : (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 * bL2Sq 1 8 a =
        ((fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256)) *
          (∑ k ∈ Finset.range 9, (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2) := by
      unfold bL2Sq
      have hpull : (∑ k ∈ Finset.range 9, (Real.exp (-a) * dPoly 1 k a) ^ 2) =
          Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256) * ∑ k ∈ Finset.range 9, (dPoly 1 k a) ^ 2 := by
        have he : Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256) = (Real.exp (-a)) ^ 2 := by
          rw [sq, ← Real.exp_add]; dsimp [a]; push_cast; ring_nf
        rw [he, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]
      have hsum_d : (pDenom8 : ℝ) ^ 2 * (∑ k ∈ Finset.range 9, (dPoly 1 k a) ^ 2) =
          ∑ k ∈ Finset.range 9, (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
        have ha_m : a = ((2 * (c.ka : ℤ) : ℤ) : ℝ) / 256 := by dsimp [a]; push_cast; ring
        have hd_eq : (pDenom8 : ℝ) * dPoly 1 k a = (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) := by
          rw [ha_m, ← dInt8_cast 1 hk8]
        calc
          (pDenom8 : ℝ) ^ 2 * (dPoly 1 k a) ^ 2 = ((pDenom8 : ℝ) * dPoly 1 k a) ^ 2 := by ring
          _ = (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2 := by rw [hd_eq]
      calc
        (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 *
            (Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256) * ∑ k ∈ Finset.range 9, (dPoly 1 k a) ^ 2)
            = ((fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256)) *
                ((pDenom8 : ℝ) ^ 2 * ∑ k ∈ Finset.range 9, (dPoly 1 k a) ^ 2) := by ring
        _ = ((fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256)) *
              (∑ k ∈ Finset.range 9, (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2) := by rw [hsum_d]
    have hehi_2a : (fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256) ≤
        (powHi30 (4 * c.ka) : ℝ) := by
      have h := exp_le_powHi30 h4ka_lt
      rw [le_div_iff₀ hS_pos] at h
      linarith
    have hba_sq : (65536 : ℝ) * ((b - a) / 2) ^ 2 = ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 := by
      dsimp [a, b]; ring
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 9, (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcast_lip :
        (1000000000000 : ℝ) * ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 *
          (powHi30 (4 * c.ka) : ℝ) *
          (∑ k ∈ Finset.range 9, (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2) ≤
        (c.r2 : ℝ) ^ 2 * 65536 * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := by
      have h := (Int.cast_le (R := ℝ)).mpr hlip_le
      convert h using 1 <;> (push_cast; ring)
    have hscaled :
        ((65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) *
          ((((b - a) / 2) ^ 2 * bL2Sq 1 8 a) * 1000000000000) ≤
        ((65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (c.r2 : ℝ) ^ 2 := by
      calc
        ((65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) *
            ((((b - a) / 2) ^ 2 * bL2Sq 1 8 a) * 1000000000000)
            = (1000000000000 : ℝ) * ((65536 : ℝ) * ((b - a) / 2) ^ 2) *
                ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 * bL2Sq 1 8 a) := by ring
        _ = (1000000000000 : ℝ) * ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 *
              (((fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256)) *
                (∑ k ∈ Finset.range 9, (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2)) := by
              rw [hba_sq, hb1_eq]
        _ ≤ (1000000000000 : ℝ) * ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 *
              ((powHi30 (4 * c.ka) : ℝ) *
                (∑ k ∈ Finset.range 9, (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hehi_2a hsum_nn) ?_
              positivity
        _ = (1000000000000 : ℝ) * ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 *
              (powHi30 (4 * c.ka) : ℝ) *
              (∑ k ∈ Finset.range 9, (dInt8 1 k (2 * (c.ka : ℤ)) : ℝ) ^ 2) := by ring
        _ ≤ (c.r2 : ℝ) ^ 2 * 65536 * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := hcast_lip
        _ = ((65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (c.r2 : ℝ) ^ 2 := by ring
    have hfac_pos : (0 : ℝ) < (65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := by positivity
    have h1 : (((b - a) / 2) ^ 2 * bL2Sq 1 8 a) * 1000000000000 ≤ (c.r2 : ℝ) ^ 2 :=
      le_of_mul_le_mul_left hscaled hfac_pos
    have h2 : ((c.r2 : ℝ) / 1000000) ^ 2 = (c.r2 : ℝ) ^ 2 / 1000000000000 := by ring
    rw [h2, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000)]
    exact h1
  have heVal_eq :
      (268435456 : ℝ) * (∑ i : Fin 9, ((Lr i) ^ 2 + (Mr i) ^ 2)) =
        ∑ i : Fin 9, ((c.L i : ℝ) * (c.L i : ℝ) + (c.M i : ℝ) * (c.M i : ℝ)) := by
    dsimp [Lr, Mr]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have htot_real :
      (∑ i : Fin 9, ((Lr i) ^ 2 + (Mr i) ^ 2)) +
        (c.r1 : ℝ) / 1000000 + (c.r2 : ℝ) / 1000000 < 735 / 1000 := by
    have hcast := (Int.cast_lt (R := ℝ)).mpr htot_lt
    push_cast at hcast
    rw [← heVal_eq] at hcast
    linarith
  dsimp only at hint
  linarith

private lemma checkChain_sound :
    ∀ (cs : List TailCell) (cur target : ℕ),
      checkChain cs cur target = true →
      ∀ {t : ℝ}, (cur : ℝ) / 128 ≤ t → t < (target : ℝ) / 128 →
      ∀ {p : ℂ → ℂ}, DifferentiableOn ℂ p (Metric.ball 0 1) →
        p 0 = (t : ℂ) → (∀ z ∈ Metric.ball 0 1, 0 < (p z).re) →
        ‖taylorCoeff (fun z => Complex.exp (-p z)) 8‖ < 735 / 1000
  | [], cur, target, hok, t, h1, h2, _, _, _, _ => by
      unfold checkChain at hok
      simp only [decide_eq_true_eq] at hok
      subst hok
      linarith
  | c :: cs, cur, target, hok, t, h1, h2, p, hp_d, hp0, hp_re => by
      unfold checkChain at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hka, hcell⟩, hrest⟩
      subst hka
      rcases le_or_gt t ((c.kb : ℝ) / 128) with hle_kb | hgt_kb
      · exact checkTailCell_sound c hcell h1 hle_kb hp_d hp0 hp_re
      · exact checkChain_sound cs c.kb target hrest hgt_kb.le h2 hp_d hp0 hp_re

/-- **Unconditional 1D Large-Mass Bound (`t ≥ 7 / 2`)**:
for every `t ≥ 7 / 2` (`t ≥ 3.5`) and every holomorphic Herglotz function `p : 𝔻 → ℂ` with
`p 0 = (t : ℂ)` and `∀ z ∈ Metric.ball 0 1, 0 < (p z).re`,
`‖taylorCoeff (fun z => Complex.exp (-p z)) 8‖ < 735 / 1000` (and `< 2 / Real.exp 1`). -/
theorem herglotz_exp_eighth_lt_of_ge_seven_halves
    {t : ℝ} (ht : (7 / 2 : ℝ) ≤ t)
    {p : ℂ → ℂ} (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = (t : ℂ)) (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re) :
    ‖taylorCoeff (fun z => Complex.exp (-p z)) 8‖ < 735 / 1000 := by
  rcases lt_or_ge t ((904 : ℝ) / 128) with hlt_tail | hge_tail
  · have h448 : ((448 : ℕ) : ℝ) / 128 ≤ t := by norm_num; linarith
    exact checkChain_sound tailCells 448 904 allTailCells_ok h448 hlt_tail hp_diff hp0 hp_re
  · have ht_pos : 0 < t := by linarith
    have hb := herglotz_exp_eighth_le_bL2 ht_pos hp_diff hp0 hp_re
    have hanti : bL2Sq 0 8 t ≤ bL2Sq 0 8 ((904 : ℝ) / 128) := bL2Sq_antitone 0 8 hge_tail
    have hok := tailEndpointB0_ok
    unfold checkTailEndpointB0 at hok
    simp only [decide_eq_true_eq, sumRange9_eq] at hok
    have hS_pos : (0 : ℝ) < (fpScale30 : ℝ) := by unfold fpScale30; norm_num
    have hpD_pos : (0 : ℝ) < (pDenom8 : ℝ) := by unfold pDenom8; push_cast; norm_num
    have hb_eq : (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 * bL2Sq 0 8 ((904 : ℝ) / 128) =
        ((fpScale30 : ℝ) * Real.exp (-((4 * 904 : ℕ) : ℝ) / 256)) *
          (∑ k ∈ Finset.range 9, (pInt8 k 1808 : ℝ) ^ 2) := by
      unfold bL2Sq
      have hpull : (∑ k ∈ Finset.range 9, (Real.exp (-((904 : ℝ) / 128)) * dPoly 0 k ((904 : ℝ) / 128)) ^ 2) =
          Real.exp (-((4 * 904 : ℕ) : ℝ) / 256) * ∑ k ∈ Finset.range 9, (dPoly 0 k ((904 : ℝ) / 128)) ^ 2 := by
        have he : Real.exp (-((4 * 904 : ℕ) : ℝ) / 256) = (Real.exp (-((904 : ℝ) / 128))) ^ 2 := by
          rw [sq, ← Real.exp_add]; push_cast; ring_nf
        rw [he, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]
      have hsum_p : (pDenom8 : ℝ) ^ 2 * (∑ k ∈ Finset.range 9, (dPoly 0 k ((904 : ℝ) / 128)) ^ 2) =
          ∑ k ∈ Finset.range 9, (pInt8 k 1808 : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
        have h904 : ((904 : ℝ) / 128) = ((1808 : ℤ) : ℝ) / 256 := by push_cast; norm_num
        have hp_eq : (pDenom8 : ℝ) * dPoly 0 k ((904 : ℝ) / 128) = (pInt8 k 1808 : ℝ) := by
          rw [dPoly, h904, ← pInt8_cast hk8]
        calc
          (pDenom8 : ℝ) ^ 2 * (dPoly 0 k ((904 : ℝ) / 128)) ^ 2 =
              ((pDenom8 : ℝ) * dPoly 0 k ((904 : ℝ) / 128)) ^ 2 := by ring
          _ = (pInt8 k 1808 : ℝ) ^ 2 := by rw [hp_eq]
      calc
        (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 *
            (Real.exp (-((4 * 904 : ℕ) : ℝ) / 256) * ∑ k ∈ Finset.range 9, (dPoly 0 k ((904 : ℝ) / 128)) ^ 2)
            = ((fpScale30 : ℝ) * Real.exp (-((4 * 904 : ℕ) : ℝ) / 256)) *
                ((pDenom8 : ℝ) ^ 2 * ∑ k ∈ Finset.range 9, (dPoly 0 k ((904 : ℝ) / 128)) ^ 2) := by ring
        _ = ((fpScale30 : ℝ) * Real.exp (-((4 * 904 : ℕ) : ℝ) / 256)) *
              (∑ k ∈ Finset.range 9, (pInt8 k 1808 : ℝ) ^ 2) := by rw [hsum_p]
    have hehi : (fpScale30 : ℝ) * Real.exp (-((4 * 904 : ℕ) : ℝ) / 256) ≤
        (powHi30 (4 * 904) : ℝ) := by
      have h := exp_le_powHi30 (by decide : 4 * 904 < 2 ^ 20)
      rw [le_div_iff₀ hS_pos] at h
      linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 9, (pInt8 k 1808 : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_lt : bL2Sq 0 8 ((904 : ℝ) / 128) < (735 / 1000 : ℝ) ^ 2 := by
      have hcast_lt :
          (1000000 : ℝ) * (powHi30 (4 * 904) : ℝ) *
            (∑ k ∈ Finset.range 9, (pInt8 k 1808 : ℝ) ^ 2) <
          (735 : ℝ) * 735 * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := by
        have h := (Int.cast_lt (R := ℝ)).mpr hok
        convert h using 1 <;> (push_cast; ring)
      have hscaled_lt :
          ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (1000000 * bL2Sq 0 8 ((904 : ℝ) / 128)) <
          ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (735 * 735) := by
        calc
          ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (1000000 * bL2Sq 0 8 ((904 : ℝ) / 128))
              = (1000000 : ℝ) * ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 * bL2Sq 0 8 ((904 : ℝ) / 128)) := by ring
          _ = (1000000 : ℝ) *
                (((fpScale30 : ℝ) * Real.exp (-((4 * 904 : ℕ) : ℝ) / 256)) *
                  (∑ k ∈ Finset.range 9, (pInt8 k 1808 : ℝ) ^ 2)) := by rw [hb_eq]
          _ ≤ (1000000 : ℝ) *
                ((powHi30 (4 * 904) : ℝ) * (∑ k ∈ Finset.range 9, (pInt8 k 1808 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hehi hsum_nn) (by norm_num)
          _ = (1000000 : ℝ) * (powHi30 (4 * 904) : ℝ) *
                (∑ k ∈ Finset.range 9, (pInt8 k 1808 : ℝ) ^ 2) := by ring
          _ < (735 : ℝ) * 735 * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := hcast_lt
          _ = ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (735 * 735) := by ring
      have hfac_pos : (0 : ℝ) < (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := by positivity
      have h1 : 1000000 * bL2Sq 0 8 ((904 : ℝ) / 128) < 735 * 735 :=
        lt_of_mul_lt_mul_left hscaled_lt hfac_pos.le
      linarith
    have hsqrt_lt : Real.sqrt (bL2Sq 0 8 ((904 : ℝ) / 128)) < 735 / 1000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 735 / 1000)]
      exact Real.sqrt_lt_sqrt (by unfold bL2Sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq_lt
    exact (hb.trans (Real.sqrt_le_sqrt hanti)).trans_lt hsqrt_lt

theorem herglotz_exp_eighth_lt_two_div_e_of_ge_seven_halves
    {t : ℝ} (ht : (7 / 2 : ℝ) ≤ t)
    {p : ℂ → ℂ} (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp0 : p 0 = (t : ℂ)) (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re) :
    ‖taylorCoeff (fun z => Complex.exp (-p z)) 8‖ < 2 / Real.exp 1 :=
  (herglotz_exp_eighth_lt_of_ge_seven_halves ht hp_diff hp0 hp_re).trans beta735_lt_two_div_e

end TruthMines.KrzyzEighthExact
