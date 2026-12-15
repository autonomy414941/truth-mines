module

public import TruthMines.TwinPrimeParityBarrier.RegimeIIPrimeCompositeSplit

/-!
# Divided-Out-$e$ Consecutive Binary Linear Forms, Residue-Averaged Smooth Fourth Moments, Exponent-`59` Budget Discharge, and Well-Factorable Switched Linear Sieves

This module completes four structural upgrades on the Type-II dispersion and switched-triprime
components of the exact six-term Vaughan–Hyperbola reduction for `TwinPrimeConjecture` ($H_1 = 2$):

1. **Exact Divided-Out-$e$ Consecutive-Integer Binary Linear-Form Representation of
   `fourthMomentProgressionOffDiag` (`fiberLinearIntercept`, `fiberConsecutiveInterval`,
   `residueFiber_Ioc_eq_image_fiberConsecutiveInterval`,
   `fourthMomentProgressionOffDiag_fiber_eq_consecutiveLinearForms`,
   `fiberLinearForm_det_eq_and_ne_zero`)**:
   On every short-modulus residue fiber $U_{e, a} \times V_{e, \tilde{a}}$ (`1 ≤ e ≤ V₂`,
   `Coprime a e`), factoring out $e \mid (u v + 2)$ via $\lambda(e)^2 = 1$ reindexes
   `fourthMomentProgressionOffDiag` **identically** onto consecutive integers
   $k \in \mathrm{Finset.Icc}\ \lfloor(V_1 + e - \tilde{a})/e\rfloor\ \lfloor(V_2 - \tilde{a})/e\rfloor$
   as the mean square of binary Chowla correlations $\sum_k \lambda(u_1 k + c_1)\,\lambda(u_2 k + c_2)$
   with nonzero integer determinant $u_1 c_2 - u_2 c_1 = 2(u_1 - u_2)/e \neq 0$.
2. **Squarefree-Smooth Modulus Restriction & Residue-Averaged Fourth-Moment Dispersion
   (`abs_vaughanTypeIISmoothBoxFiberSum_le_of_smoothFibers`,
   `abs_vaughanTypeIISmoothBoxFiberSum_le_of_residueAvg`)**:
   Eliminates non-squarefree odd moduli completely from the Type-II fourth-moment hypothesis and
   proves via double Cauchy–Schwarz across $a \in (\mathbb{Z}/e\mathbb{Z})^\times$ that a
   **residue-averaged** fourth-moment bound
   $\sum_{a \in (\mathbb{Z}/e\mathbb{Z})^\times} Q_2(U_{b, e, a}, V_{b, e, \tilde{a}}) \le \eta_4 (\Delta U)^2 (\Delta V)^2 / e^3$
   over squarefree $< z$-smooth odd moduli $e \in \mathrm{smoothShortOddModuli}\ z\ E_0$ suffices
   with **zero loss** (improving the constant from `2` to `√2 ≤ 2`).
3. **Explicit Exponent-`59` (`4 * (A + H_dyad) + 19`) Fourth-Moment Off-Diagonal Budget Discharge
   (`fourthMomentOffDiagBudget_eventually_lt_twinSieveScale`,
   `concreteFourthMomentBudget_eventually_lt_of_exp59`)**:
   Proves unconditionally that $\eta_4(N) \le C_4 / (1 + \log N)^{4(A + H_{\mathrm{dyad}}) + 19}$
   (exponent **`59`** for the concrete tiling `A = 1, H_dyad = 9`) makes the entire fourth-moment
   off-diagonal term $o(\mathrm{twinSieveScale}\ C_2\ N)$ (strictly `< ε₀ * W` for every `C₄ ≥ 0`
   and `ε₀ > 0`, whereas exponent `58` yields only `O(W)`).
4. **Well-Factorable Linear Upper-Bound Sieve for Chen-Switched Triprimes & Master Refined Concrete
   Reduction (`pascadiWellExp_27_100_eq`, `IsWellFactorable`, `isWellFactorable_principal_one`,
   `siftedTriprimeShifts_card_le_globalSwitchedLinearSieve`,
   `twinPrimeConjecture_of_refined_dyadic_vaughan_hyperbola`)**:
   Certifies $\vartheta(27/100) = 595/1000$, formalizes Fouvry–Iwaniec / BFI `IsWellFactorable`
   weights (with non-vacuity witness) and the linear upper-bound switched-triprime inequality
   without non-well-factorable `lcm(d₁, d₂)` quadratic forms, and assembles the refined box-free
   reduction to `TwinPrimeConjecture`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Divided-Out-`e` Consecutive Binary Linear-Form Representation on Residue Fibers -/

/-- Exact integer intercept `c_e(u, a) = (u * partnerModTwo e a + 2) / e` after dividing `e` out of
`u * (e * k + partnerModTwo e a) + 2`. -/
def fiberLinearIntercept (e u a : ℕ) : ℕ :=
  (u * partnerModTwo e a + 2) / e

/-- Consecutive quotient interval `[⌊(V₁ + (e - b)) / e⌋, ⌊(V₂ - b) / e⌋]` parameterizing
`v = e * k + b ∈ Ioc V₁ V₂`. -/
def fiberConsecutiveInterval (V₁ V₂ e b : ℕ) : Finset ℕ :=
  Finset.Icc ((V₁ + (e - b)) / e) ((V₂ - b) / e)

/-- Exact parameterization `residueFiber (Finset.Ioc V₁ V₂) e b = (fiberConsecutiveInterval V₁ V₂ e b).image (e * · + b)`
whenever `1 ≤ e`, `b < e`, and `b ≤ V₂`. -/
theorem residueFiber_Ioc_eq_image_fiberConsecutiveInterval
    {V₁ V₂ e b : ℕ} (he : 1 ≤ e) (hb_lt : b < e) (hb_V₂ : b ≤ V₂) :
    residueFiber (Finset.Ioc V₁ V₂) e b =
      (fiberConsecutiveInterval V₁ V₂ e b).image (fun k => e * k + b) := by
  ext v
  unfold residueFiber fiberConsecutiveInterval
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hV₁v, hvV₂⟩, hmod⟩
    let k := v / e
    have hdiv : e * k + b = v := by
      have := Nat.div_add_mod v e
      dsimp [k]; omega
    have hk_lo : (V₁ + (e - b)) / e ≤ k := by
      have hlt_mul : V₁ + (e - b) < (k + 1) * e := by
        have : (k + 1) * e = e * k + e := by ring
        omega
      have hdiv_lt : (V₁ + (e - b)) / e < k + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt_mul)
      omega
    have hk_hi : k ≤ (V₂ - b) / e := by
      rw [Nat.le_div_iff_mul_le he]
      have : k * e = e * k := mul_comm k e
      omega
    exact ⟨k, ⟨hk_lo, hk_hi⟩, hdiv⟩
  · rintro ⟨k, ⟨hk_lo, hk_hi⟩, rfl⟩
    have hV₁_lt : V₁ < e * k + b := by
      have hdiv_mul : ((V₁ + (e - b)) / e) * e + (V₁ + (e - b)) % e = V₁ + (e - b) := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have hmod_lt : (V₁ + (e - b)) % e < e := Nat.mod_lt _ he
      have hle_mul : ((V₁ + (e - b)) / e) * e ≤ k * e := Nat.mul_le_mul_right e hk_lo
      have hke : k * e = e * k := mul_comm k e
      omega
    have hle_V₂ : e * k + b ≤ V₂ := by
      have h1 : k * e ≤ V₂ - b := (Nat.le_div_iff_mul_le he).mp hk_hi
      have hke : k * e = e * k := mul_comm k e
      omega
    have hmod_eq : (e * k + b) % e = b := by
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod_of_dvd _ dvd_rfl,
        Nat.mod_eq_of_lt hb_lt]
    exact ⟨⟨hV₁_lt, hle_V₂⟩, hmod_eq⟩

/-- For `1 ≤ e`, `Coprime a e`, and `u % e = a % e`, `e` divides `u * partnerModTwo e a + 2` and
`u * (e * k + partnerModTwo e a) + 2 = e * (u * k + fiberLinearIntercept e u a)`. -/
theorem mul_partnerModTwo_linearForm_eq
    {e u a : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime a e) (hu : u % e = a % e) (k : ℕ) :
    e ∣ (u * partnerModTwo e a + 2) ∧
      u * (e * k + partnerModTwo e a) + 2 = e * (u * k + fiberLinearIntercept e u a) := by
  have hb_lt : partnerModTwo e a < e := partnerModTwo_lt he hcop
  have hdvd : e ∣ (u * partnerModTwo e a + 2) :=
    (dvd_mul_add_two_iff_partnerModTwo (partnerModTwo e a) he hcop hu).mpr
      (Nat.mod_eq_of_lt hb_lt)
  refine ⟨hdvd, ?_⟩
  unfold fiberLinearIntercept
  have hmul : e * ((u * partnerModTwo e a + 2) / e) = u * partnerModTwo e a + 2 :=
    Nat.mul_div_cancel' hdvd
  calc
    u * (e * k + partnerModTwo e a) + 2
        = e * (u * k) + (u * partnerModTwo e a + 2) := by ring
    _ = e * (u * k) + e * ((u * partnerModTwo e a + 2) / e) := by rw [hmul]
    _ = e * (u * k + (u * partnerModTwo e a + 2) / e) := by ring

/-- **Exact Divided-Out-`e` Consecutive Binary Linear-Form Representation of
`fourthMomentProgressionOffDiag` on Short-Modulus Residue Fibers**:
Whenever `1 ≤ U₁`, `1 ≤ e`, `e ≤ V₂`, `a < e`, and `Coprime a e`, `fourthMomentProgressionOffDiag`
on `(residueFiber (Ioc U₁ U₂) e a, residueFiber (Ioc V₁ V₂) e (partnerModTwo e a))` equals the
off-diagonal mean square of consecutive-integer binary Chowla sums
`∑_{k ∈ fiberConsecutiveInterval} λ(u₁ * k + c_e(u₁, a)) * λ(u₂ * k + c_e(u₂, a))`. -/
theorem fourthMomentProgressionOffDiag_fiber_eq_consecutiveLinearForms
    {U₁ U₂ V₁ V₂ e a : ℕ} (hU₁ : 1 ≤ U₁) (he : 1 ≤ e) (heV₂ : e ≤ V₂)
    (ha_lt : a < e) (hcop : Nat.Coprime a e) :
    fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc U₁ U₂) e a)
        (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)) =
      ∑ u₁ ∈ residueFiber (Finset.Ioc U₁ U₂) e a,
        ∑ u₂ ∈ (residueFiber (Finset.Ioc U₁ U₂) e a).erase u₁,
          (∑ k ∈ fiberConsecutiveInterval V₁ V₂ e (partnerModTwo e a),
            (liouvilleSign (u₁ * k + fiberLinearIntercept e u₁ a) : ℝ) *
              (liouvilleSign (u₂ * k + fiberLinearIntercept e u₂ a) : ℝ)) ^ 2 := by
  let U_a := residueFiber (Finset.Ioc U₁ U₂) e a
  let b := partnerModTwo e a
  let V_a := residueFiber (Finset.Ioc V₁ V₂) e b
  have hb_lt : b < e := partnerModTwo_lt he hcop
  have hU_pos : ∀ u ∈ U_a, 1 ≤ u := by
    intro u hu
    have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
    omega
  rw [← offDiagFourthMoment_shiftedLiouville_eq U_a V_a hU_pos]
  unfold offDiagFourthMoment
  refine Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ => ?_
  have hu₂_mem : u₂ ∈ U_a := (Finset.mem_erase.mp hu₂).2
  have hu₁_mod : u₁ % e = a % e := by
    rw [(Finset.mem_filter.mp hu₁).2, Nat.mod_eq_of_lt ha_lt]
  have hu₂_mod : u₂ % e = a % e := by
    rw [(Finset.mem_filter.mp hu₂_mem).2, Nat.mod_eq_of_lt ha_lt]
  congr 1
  dsimp [V_a]
  rw [residueFiber_Ioc_eq_image_fiberConsecutiveInterval he hb_lt (hb_lt.le.trans heV₂)]
  have hinj : Set.InjOn (fun k : ℕ => e * k + b)
      (fiberConsecutiveInterval V₁ V₂ e b : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    dsimp at heq
    have hmul_eq : e * k₁ = e * k₂ := by omega
    exact mul_left_cancel₀ (by omega : e ≠ 0) hmul_eq
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases mul_partnerModTwo_linearForm_eq he hcop hu₁_mod k with ⟨hdvd₁, hlin₁⟩
  rcases mul_partnerModTwo_linearForm_eq he hcop hu₂_mod k with ⟨hdvd₂, hlin₂⟩
  have hc₁_pos : 1 ≤ u₁ * k + fiberLinearIntercept e u₁ a := by
    have : 1 ≤ fiberLinearIntercept e u₁ a :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdvd₁) he
    omega
  have hc₂_pos : 1 ≤ u₂ * k + fiberLinearIntercept e u₂ a := by
    have : 1 ≤ fiberLinearIntercept e u₂ a :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdvd₂) he
    omega
  rw [hlin₁, hlin₂,
    liouvilleSign_mul (by omega) (by omega),
    liouvilleSign_mul (by omega) (by omega)]
  push_cast
  have hsq_e : (liouvilleSign e : ℝ) * (liouvilleSign e : ℝ) = 1 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (liouvilleSign_sq e)
    push_cast at this
    exact this
  calc
    ((liouvilleSign e : ℝ) * (liouvilleSign (u₁ * k + fiberLinearIntercept e u₁ a) : ℝ)) *
        ((liouvilleSign e : ℝ) * (liouvilleSign (u₂ * k + fiberLinearIntercept e u₂ a) : ℝ))
        = ((liouvilleSign e : ℝ) * (liouvilleSign e : ℝ)) *
            ((liouvilleSign (u₁ * k + fiberLinearIntercept e u₁ a) : ℝ) *
              (liouvilleSign (u₂ * k + fiberLinearIntercept e u₂ a) : ℝ)) := by ring
    _ = (liouvilleSign (u₁ * k + fiberLinearIntercept e u₁ a) : ℝ) *
          (liouvilleSign (u₂ * k + fiberLinearIntercept e u₂ a) : ℝ) := by
          rw [hsq_e, one_mul]

/-- **Nonzero Integer Determinant of Divided-Out-`e` Fiber Linear Forms**:
For any distinct `u₁ ≠ u₂` in the same coprime residue class `a` modulo `e` (`1 ≤ e`, `a < e`,
`Coprime a e`), the binary linear forms `u₁ * k + c_e(u₁, a)` and `u₂ * k + c_e(u₂, a)` have
exact determinant `(u₁ : ℤ) * c_e(u₂, a) - (u₂ : ℤ) * c_e(u₁, a) = 2 * ((u₁ - u₂) / e) ≠ 0`. -/
theorem fiberLinearForm_det_eq_and_ne_zero
    {e a u₁ u₂ : ℕ} (he : 1 ≤ e) (ha_lt : a < e) (hcop : Nat.Coprime a e)
    (hu₁ : u₁ % e = a) (hu₂ : u₂ % e = a) (hne : u₁ ≠ u₂) :
    (e : ℤ) * ((u₁ : ℤ) * (fiberLinearIntercept e u₂ a : ℤ) -
        (u₂ : ℤ) * (fiberLinearIntercept e u₁ a : ℤ)) =
      2 * ((u₁ : ℤ) - (u₂ : ℤ)) ∧
      (u₁ : ℤ) * (fiberLinearIntercept e u₂ a : ℤ) -
        (u₂ : ℤ) * (fiberLinearIntercept e u₁ a : ℤ) ≠ 0 := by
  have hu₁_mod : u₁ % e = a % e := by rw [hu₁, Nat.mod_eq_of_lt ha_lt]
  have hu₂_mod : u₂ % e = a % e := by rw [hu₂, Nat.mod_eq_of_lt ha_lt]
  have hdvd₁ := (mul_partnerModTwo_linearForm_eq he hcop hu₁_mod 0).1
  have hdvd₂ := (mul_partnerModTwo_linearForm_eq he hcop hu₂_mod 0).1
  unfold fiberLinearIntercept
  have hm₁ : e * ((u₁ * partnerModTwo e a + 2) / e) = u₁ * partnerModTwo e a + 2 :=
    Nat.mul_div_cancel' hdvd₁
  have hm₂ : e * ((u₂ * partnerModTwo e a + 2) / e) = u₂ * partnerModTwo e a + 2 :=
    Nat.mul_div_cancel' hdvd₂
  have hm₁_z : (e : ℤ) * (((u₁ * partnerModTwo e a + 2) / e : ℕ) : ℤ) =
      (u₁ : ℤ) * (partnerModTwo e a : ℤ) + 2 := by exact_mod_cast hm₁
  have hm₂_z : (e : ℤ) * (((u₂ * partnerModTwo e a + 2) / e : ℕ) : ℤ) =
      (u₂ : ℤ) * (partnerModTwo e a : ℤ) + 2 := by exact_mod_cast hm₂
  have hdet :
      (e : ℤ) * ((u₁ : ℤ) * (((u₂ * partnerModTwo e a + 2) / e : ℕ) : ℤ) -
          (u₂ : ℤ) * (((u₁ * partnerModTwo e a + 2) / e : ℕ) : ℤ)) =
        2 * ((u₁ : ℤ) - (u₂ : ℤ)) := by
    linear_combination (u₁ : ℤ) * hm₂_z - (u₂ : ℤ) * hm₁_z
  refine ⟨hdet, ?_⟩
  intro hzero
  rw [hzero, mul_zero] at hdet
  apply hne
  omega

/-! ### Part 2: Squarefree-Smooth Modulus Restriction & Residue-Averaged Fourth-Moment Dispersion -/

/-- **Residue-Averaged Un-Normalized Fourth-Moment Bound on `vaughanTypeIISmoothBoxFiberSum`**:
Replaces the uniform per-fiber bound over all odd moduli by a **residue-averaged** fourth-moment
bound over **only** squarefree `< z`-smooth odd moduli `e ∈ smoothShortOddModuli z E₀`:
`∑_{a ∈ (ℤ/eℤ)^×} Q₂(U_{b, e, a}, V_{b, e, ã}) ≤ η₄ * (U₂ b - U₁ b)^2 * (V₂ b - V₁ b)^2 / e^3`. -/
theorem abs_vaughanTypeIISmoothBoxFiberSum_le_of_residueAvg
    (B : Finset ℕ) {z E₀ U₀ V₀ : ℕ} {C_dyad η₄ : ℝ}
    (hE₀ : 1 ≤ E₀) (hC_nn : 0 ≤ C_dyad) (hη_nn : 0 ≤ η₄)
    (U₁ U₂ V₁ V₂ : ℕ → ℕ)
    (hbox : ∀ b ∈ B,
      1 ≤ U₂ b ∧ 2 ≤ V₂ b ∧ E₀ ≤ V₂ b - V₁ b ∧
        (U₂ b : ℝ) ≤ C_dyad * ((U₂ b - U₁ b : ℕ) : ℝ))
    (havg : ∀ b ∈ B, ∀ e ∈ smoothShortOddModuli z E₀,
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
          (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))) ≤
        η₄ * (((U₂ b - U₁ b : ℕ) : ℝ) ^ 2 * ((V₂ b - V₁ b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) :
    |vaughanTypeIISmoothBoxFiberSum z E₀ U₀ V₀ B U₁ U₂ V₁ V₂| ≤
      ∑ b ∈ B,
        (4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3) +
          2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
            (1 + Real.log (E₀ : ℝ)) * ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((1 + Real.log (U₂ b : ℝ)) ^ 3)) := by
  unfold vaughanTypeIISmoothBoxFiberSum
  let dom := B.sigma fun _b => (smoothShortOddModuli z E₀).sigma fun e => unitResiduesMod e
  let enc : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun x => encodeFiberIdx x.1 x.2.1 x.2.2
  have hinj : Set.InjOn enc (dom : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
    rintro ⟨b₁, e₁, a₁⟩ _ ⟨b₂, e₂, a₂⟩ _ heq
    have h := congrArg decodeFiberIdx heq
    simp only [enc, decodeFiberIdx_encodeFiberIdx] at h
    rcases Prod.mk.inj h with ⟨hb, h2⟩
    rcases Prod.mk.inj h2 with ⟨he, ha⟩
    subst hb he ha
    rfl
  have hstep_abs :
      |∑ j ∈ smoothShortFiberSet B z E₀,
        ((ArithmeticFunction.moebius (decodeFiberIdx j).2.1 : ℝ) /
          Real.log (((U₂ (decodeFiberIdx j).1 * V₂ (decodeFiberIdx j).1 : ℕ)) : ℝ)) *
          bilinearCorrelation
            (shortModulusUFiber U₁ U₂ j) (shortModulusVFiber V₁ V₂ j)
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
        ∑ b ∈ B, ∑ e ∈ smoothShortOddModuli z E₀, ∑ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
              (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))| := by
    change |∑ j ∈ dom.image enc, _| ≤ _
    rw [Finset.sum_image hinj, Finset.sum_sigma]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
    rw [Finset.sum_sigma]
    rcases hbox b hb with ⟨hU₂, hV₂, _, _⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    simp only [enc, shortModulusUFiber, shortModulusVFiber, decodeFiberIdx_encodeFiberIdx]
    have hlog_pos : 0 < Real.log ((U₂ b * V₂ b : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < U₂ b * V₂ b by nlinarith))
    rw [abs_mul, abs_div, abs_of_pos hlog_pos]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact div_le_div_of_nonneg_right (by simpa using abs_moebius_cast_le_one e) hlog_pos.le
  refine hstep_abs.trans (Finset.sum_le_sum fun b hb => ?_)
  rcases hbox b hb with ⟨hU₂, hV₂, hEV, hdyad⟩
  let ΔU : ℝ := ((U₂ b - U₁ b : ℕ) : ℝ)
  let ΔV : ℝ := ((V₂ b - V₁ b : ℕ) : ℝ)
  let L3 : ℝ := (1 + Real.log (U₂ b : ℝ)) ^ 3
  have hΔU_nn : 0 ≤ ΔU := Nat.cast_nonneg _
  have hΔV_nn : 0 ≤ ΔV := Nat.cast_nonneg _
  have hL3_nn : 0 ≤ L3 := by
    dsimp [L3]
    have := Real.log_nonneg (by exact_mod_cast hU₂ : (1 : ℝ) ≤ (U₂ b : ℝ))
    positivity
  have hlogV_pos : 0 < Real.log (V₂ b : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < V₂ b by omega))
  have hlog_le : Real.log (V₂ b : ℝ) ≤ Real.log ((U₂ b * V₂ b : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left (V₂ b) hU₂))
  have hlogUV_pos : 0 < Real.log ((U₂ b * V₂ b : ℕ) : ℝ) := lt_of_lt_of_le hlogV_pos hlog_le
  -- Bound each `e ∈ smoothShortOddModuli z E₀` via 2-step Cauchy–Schwarz across `a ∈ unitResiduesMod e`:
  have he_bound : ∀ e ∈ smoothShortOddModuli z E₀,
      (∑ a ∈ unitResiduesMod e,
        (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
          |bilinearCorrelation
            (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
            (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
        (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) +
          (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * ΔU * ΔV * Real.sqrt L3) *
            ((1 : ℝ) / (e : ℝ)) := by
    intro e he_sm
    have he_sh := smoothShortOddModuli_subset_shortOddModuli z E₀ he_sm
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_sh).1 with ⟨he1, heE₀⟩
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    let A : ℕ → ℝ := fun a =>
      ∑ u ∈ residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a, (vaughanAlpha V₀ u) ^ 2
    let Q : ℕ → ℝ := fun a =>
      fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
        (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
    have hA_nn : ∀ a, 0 ≤ A a := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hQ_nn : ∀ a, 0 ≤ Q a := fun _ => fourthMomentProgressionOffDiag_nonneg _ _
    have hpt_a : ∀ a ∈ unitResiduesMod e,
        (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
          |bilinearCorrelation
            (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
            (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
          ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) +
            Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
      intro a ha_mem
      let U_a := residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a
      let V_a := residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)
      let B_a : ℝ := ∑ v ∈ V_a, (vaughanBeta U₀ v) ^ 2
      have ha_cop : Nat.Coprime a e := (Finset.mem_filter.mp ha_mem).2
      have hp_lt : partnerModTwo e a < e := partnerModTwo_lt he1 ha_cop
      have hU_pos : ∀ u ∈ U_a, 1 ≤ u := fun u hu => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1; omega
      have hdisp := abs_bilinearShiftedLiouville_le_l2_diag_add_fourthMoment
        U_a V_a (vaughanAlpha V₀) (vaughanBeta U₀) hU_pos
      have hB_le : B_a ≤ (Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ) := by
        calc
          B_a ≤ ∑ _v ∈ V_a, (Real.log (V₂ b : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun v hv => ?_
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1 with ⟨hv_lo, hv_hi⟩
            have habs : |vaughanBeta U₀ v| ≤ Real.log (V₂ b : ℝ) :=
              (abs_vaughanBeta_le_log U₀ v).trans
                (Real.log_le_log (by exact_mod_cast (show 0 < v by omega)) (Nat.cast_le.mpr hv_hi))
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at hsq
          _ = (Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ) := by simp [mul_comm]
      have hVa_le : (V_a.card : ℝ) ≤ (2 * ΔV) / (e : ℝ) := by
        have hcb := (card_residueFiber_Ioc_bounds (V₁ b) (V₂ b) he1 hp_lt).2
        have hdiv_le : (((V₂ b - V₁ b) / e : ℕ) : ℝ) ≤ ΔV / (e : ℝ) := by
          dsimp [ΔV]
          rw [le_div_iff₀ he_pos]; exact_mod_cast Nat.div_mul_le_self (V₂ b - V₁ b) e
        have h1_le : (1 : ℝ) ≤ ΔV / (e : ℝ) := by
          dsimp [ΔV]
          rw [le_div_iff₀ he_pos, one_mul]; exact Nat.cast_le.mpr (heE₀.trans hEV)
        have hcb_r : (V_a.card : ℝ) ≤ (((V₂ b - V₁ b) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
        linarith [show (2 * ΔV) / (e : ℝ) = ΔV / (e : ℝ) + ΔV / (e : ℝ) by ring]
      have hsqrt_AB :
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a) ≤
            Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ) := by
        have h1 : Real.sqrt (A a * B_a) ≤
            Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by
          calc
            Real.sqrt (A a * B_a)
                ≤ Real.sqrt (A a * ((Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ))) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_le (hA_nn a))
            _ = Real.sqrt ((Real.log (V₂ b : ℝ)) ^ 2 * (A a * (V_a.card : ℝ))) := by ring_nf
            _ = Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlogV_pos.le,
                    Real.sqrt_mul (hA_nn a)]
        have hrat : Real.log (V₂ b : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ) ≤ 1 :=
          (div_le_one hlogUV_pos).mpr hlog_le
        calc
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)
              ≤ (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
                  (Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (Real.log (V₂ b : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
                (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by ring
          _ ≤ 1 * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ) := one_mul _
      have hdiag :
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a * (V_a.card : ℝ)) ≤
            ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) := by
        rw [Real.sqrt_mul (mul_nonneg (hA_nn a) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
          ← mul_assoc]
        calc
          ((1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)) *
              Real.sqrt (V_a.card : ℝ)
              ≤ (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) * Real.sqrt (V_a.card : ℝ) :=
                mul_le_mul_of_nonneg_right hsqrt_AB (Real.sqrt_nonneg _)
          _ = (V_a.card : ℝ) * Real.sqrt (A a) := by
                rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
          _ ≤ ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) :=
                mul_le_mul_of_nonneg_right hVa_le (Real.sqrt_nonneg _)
      have hoff :
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
              (Real.sqrt (A a * B_a) * Real.sqrt (Real.sqrt (Q a))) ≤
            Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
        rw [← mul_assoc]
        calc
          ((1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)) *
              Real.sqrt (Real.sqrt (Q a))
              ≤ (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) * Real.sqrt (Real.sqrt (Q a)) :=
                mul_le_mul_of_nonneg_right hsqrt_AB (Real.sqrt_nonneg _)
          _ = Real.sqrt (V_a.card : ℝ) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by ring
          _ ≤ Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVa_le) (by positivity)
      have hmul_disp := mul_le_mul_of_nonneg_left hdisp
        (by positivity : 0 ≤ (1 : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ))
      rw [mul_add] at hmul_disp
      exact hmul_disp.trans (add_le_add hdiag hoff)
    have hcard_le_e : ((unitResiduesMod e).card : ℝ) ≤ (e : ℝ) := by
      have hsub : unitResiduesMod e ⊆ Finset.range e := Finset.filter_subset _ _
      have hnat : (unitResiduesMod e).card ≤ e :=
        (Finset.card_le_card hsub).trans (by simp)
      exact Nat.cast_le.mpr hnat
    have hsum_A_le : (∑ a ∈ unitResiduesMod e, A a) ≤ (U₂ b : ℝ) * L3 :=
      sum_unitResiduesMod_vaughanAlpha_sq_le V₀ (U₁ b) (U₂ b) e hU₂
    -- Diagonal Cauchy–Schwarz over `a`:
    have hcs_diag :
        (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) ≤
          Real.sqrt (e : ℝ) * Real.sqrt ((U₂ b : ℝ) * L3) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
        (fun _ => (1 : ℝ)) (fun a => Real.sqrt (A a))
      have hsqA : (∑ a ∈ unitResiduesMod e, (Real.sqrt (A a)) ^ 2) =
          ∑ a ∈ unitResiduesMod e, A a :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hA_nn a)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      rw [hsqA] at hcs
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hcard_le_e)
        (Real.sqrt_le_sqrt hsum_A_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    -- Off-diagonal 2-step Cauchy–Schwarz over `a`:
    have hcs_Q1 :
        (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a)) ≤
          Real.sqrt η₄ * ((ΔU * ΔV) / (e : ℝ)) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
        (fun _ => (1 : ℝ)) (fun a => Real.sqrt (Q a))
      have hsqQ : (∑ a ∈ unitResiduesMod e, (Real.sqrt (Q a)) ^ 2) =
          ∑ a ∈ unitResiduesMod e, Q a :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hQ_nn a)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      rw [hsqQ] at hcs
      have hQ_avg := havg b hb e he_sm
      have hprod_Q :
          ((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a) ≤
            η₄ * ((ΔU * ΔV) / (e : ℝ)) ^ 2 := by
        calc
          ((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a)
              ≤ (e : ℝ) * (η₄ * (ΔU ^ 2 * ΔV ^ 2) / (e : ℝ) ^ 3) :=
                mul_le_mul hcard_le_e hQ_avg
                  (Finset.sum_nonneg fun a _ => hQ_nn a) he_pos.le
          _ = η₄ * ((ΔU * ΔV) / (e : ℝ)) ^ 2 := by
                have hne : (e : ℝ) ≠ 0 := ne_of_gt he_pos
                field_simp [hne]
      calc
        (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a))
            ≤ Real.sqrt ((unitResiduesMod e).card : ℝ) *
                Real.sqrt (∑ a ∈ unitResiduesMod e, Q a) := hcs
        _ = Real.sqrt (((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a)) :=
              (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
        _ ≤ Real.sqrt (η₄ * ((ΔU * ΔV) / (e : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_Q
        _ = Real.sqrt η₄ * ((ΔU * ΔV) / (e : ℝ)) := by
              rw [Real.sqrt_mul hη_nn, Real.sqrt_sq (by positivity)]
    have hcs_off :
        (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) ≤
          Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * Real.sqrt L3 *
            Real.sqrt ΔU * Real.sqrt ((ΔU * ΔV) / (e : ℝ)) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
        (fun a => Real.sqrt (A a)) (fun a => Real.sqrt (Real.sqrt (Q a)))
      have hsqA : (∑ a ∈ unitResiduesMod e, (Real.sqrt (A a)) ^ 2) =
          ∑ a ∈ unitResiduesMod e, A a :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hA_nn a)
      have hsqQ : (∑ a ∈ unitResiduesMod e, (Real.sqrt (Real.sqrt (Q a))) ^ 2) =
          ∑ a ∈ unitResiduesMod e, Real.sqrt (Q a) :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [hsqA, hsqQ] at hcs
      have hA_dyad : (∑ a ∈ unitResiduesMod e, A a) ≤ C_dyad * ΔU * L3 :=
        hsum_A_le.trans (mul_le_mul_of_nonneg_right hdyad hL3_nn)
      have hsA : Real.sqrt (∑ a ∈ unitResiduesMod e, A a) ≤
          Real.sqrt C_dyad * Real.sqrt ΔU * Real.sqrt L3 := by
        calc
          Real.sqrt (∑ a ∈ unitResiduesMod e, A a)
              ≤ Real.sqrt (C_dyad * ΔU * L3) := Real.sqrt_le_sqrt hA_dyad
          _ = Real.sqrt C_dyad * Real.sqrt ΔU * Real.sqrt L3 := by
                rw [Real.sqrt_mul (mul_nonneg hC_nn hΔU_nn), Real.sqrt_mul hC_nn]
      have hsQ : Real.sqrt (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a)) ≤
          Real.sqrt (Real.sqrt η₄) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)) := by
        calc
          Real.sqrt (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a))
              ≤ Real.sqrt (Real.sqrt η₄ * ((ΔU * ΔV) / (e : ℝ))) := Real.sqrt_le_sqrt hcs_Q1
          _ = Real.sqrt (Real.sqrt η₄) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)) :=
                Real.sqrt_mul (Real.sqrt_nonneg _) _
      calc
        (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a)))
            ≤ (Real.sqrt C_dyad * Real.sqrt ΔU * Real.sqrt L3) *
                (Real.sqrt (Real.sqrt η₄) * Real.sqrt ((ΔU * ΔV) / (e : ℝ))) :=
              hcs.trans (mul_le_mul hsA hsQ (Real.sqrt_nonneg _) (by positivity))
        _ = Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * Real.sqrt L3 *
              Real.sqrt ΔU * Real.sqrt ((ΔU * ΔV) / (e : ℝ)) := by ring
    -- Combine diagonal + off-diagonal for fixed `e`:
    have hsum_a :
        (∑ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
              (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
          ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) +
            Real.sqrt ((2 * ΔV) / (e : ℝ)) *
              (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
      refine (Finset.sum_le_sum hpt_a).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hdiag_e :
        ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) ≤
          (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
      have hsq_e : Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) := Real.mul_self_sqrt he_pos.le
      have hne_se : Real.sqrt (e : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he_pos)
      calc
        ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a))
            ≤ ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (e : ℝ) * Real.sqrt ((U₂ b : ℝ) * L3)) :=
              mul_le_mul_of_nonneg_left hcs_diag (by positivity)
        _ = (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
              nth_rw 1 [← hsq_e]
              field_simp [hne_se]
    have hoff_e :
        Real.sqrt ((2 * ΔV) / (e : ℝ)) *
            (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) ≤
          (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * ΔU * ΔV * Real.sqrt L3) *
            ((1 : ℝ) / (e : ℝ)) := by
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hsV : Real.sqrt ((2 * ΔV) / (e : ℝ)) ≤ 2 * Real.sqrt (ΔV / (e : ℝ)) := by
        rw [show (2 * ΔV) / (e : ℝ) = 2 * (ΔV / (e : ℝ)) by ring, Real.sqrt_mul zero_le_two]
        exact mul_le_mul_of_nonneg_right hsqrt2_le (Real.sqrt_nonneg _)
      have hsUV : Real.sqrt ((ΔU * ΔV) / (e : ℝ)) = Real.sqrt ΔU * Real.sqrt (ΔV / (e : ℝ)) := by
        rw [show (ΔU * ΔV) / (e : ℝ) = ΔU * (ΔV / (e : ℝ)) by ring, Real.sqrt_mul hΔU_nn]
      have hsqU : Real.sqrt ΔU * Real.sqrt ΔU = ΔU := Real.mul_self_sqrt hΔU_nn
      have hsqVe : Real.sqrt (ΔV / (e : ℝ)) * Real.sqrt (ΔV / (e : ℝ)) = ΔV / (e : ℝ) :=
        Real.mul_self_sqrt (div_nonneg hΔV_nn he_pos.le)
      calc
        Real.sqrt ((2 * ΔV) / (e : ℝ)) *
            (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a)))
            ≤ (2 * Real.sqrt (ΔV / (e : ℝ))) *
                (Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * Real.sqrt L3 *
                  Real.sqrt ΔU * Real.sqrt ((ΔU * ΔV) / (e : ℝ))) :=
              mul_le_mul hsV hcs_off
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * Real.sqrt L3 *
              (Real.sqrt ΔU * Real.sqrt ΔU) *
              (Real.sqrt (ΔV / (e : ℝ)) * Real.sqrt (ΔV / (e : ℝ))) := by
              rw [hsUV]; ring
        _ = (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * ΔU * ΔV * Real.sqrt L3) *
              ((1 : ℝ) / (e : ℝ)) := by
              rw [hsqU, hsqVe]; ring
    exact hsum_a.trans (add_le_add hdiag_e hoff_e)
  -- Sum over `e ∈ smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀`:
  have hsub_Icc : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ :=
    (smoothShortOddModuli_subset_shortOddModuli z E₀).trans (Finset.filter_subset _ _)
  calc
    (∑ e ∈ smoothShortOddModuli z E₀, ∑ a ∈ unitResiduesMod e,
      (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
        |bilinearCorrelation
          (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
          (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
          (vaughanAlpha V₀) (vaughanBeta U₀)
          (fun n => (liouvilleSign (n + 2) : ℝ))|)
        ≤ ∑ e ∈ smoothShortOddModuli z E₀,
            ((2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) +
              (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * ΔU * ΔV * Real.sqrt L3) *
                ((1 : ℝ) / (e : ℝ))) := Finset.sum_le_sum he_bound
    _ ≤ ∑ e ∈ Finset.Icc 1 E₀,
          ((2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) +
            (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * ΔU * ΔV * Real.sqrt L3) *
              ((1 : ℝ) / (e : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity)
    _ = (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) *
          (∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / Real.sqrt (e : ℝ)) +
        (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * ΔU * ΔV * Real.sqrt L3) *
          (∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * (2 * Real.sqrt (E₀ : ℝ)) +
        (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) * ΔU * ΔV * Real.sqrt L3) *
          (1 + Real.log (E₀ : ℝ)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le_two_mul_sqrt E₀) (by positivity))
            (mul_le_mul_of_nonneg_left (harmonicSum_Icc_le_one_add_log hE₀) (by positivity))
    _ = 4 * Real.sqrt (E₀ : ℝ) * ΔV * Real.sqrt ((U₂ b : ℝ) * L3) +
          2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
            (1 + Real.log (E₀ : ℝ)) * ΔU * ΔV * Real.sqrt L3 := by ring

/-- **Pointwise-on-Smooth-Fibers Implies Residue-Averaged Bound (Factor `8`)**:
Whenever `E₀ ≤ U₂ b - U₁ b` and `E₀ ≤ V₂ b - V₁ b`, any pointwise bound
`Q₂(U_j, V_j) ≤ η₄ * |U_j|^2 * |V_j|^2` restricted **only** to squarefree smooth fibers
`j ∈ smoothShortFiberSet B z E₀` implies the residue-averaged hypothesis of
`abs_vaughanTypeIISmoothBoxFiberSum_le_of_residueAvg` with parameter `8 * η₄`. -/
theorem residueAvg_le_eight_mul_of_pointwise_smoothFibers
    (B : Finset ℕ) {z E₀ : ℕ} {η₄ : ℝ} (hη_nn : 0 ≤ η₄)
    (U₁ U₂ V₁ V₂ : ℕ → ℕ)
    (hwidth : ∀ b ∈ B, E₀ ≤ U₂ b - U₁ b ∧ E₀ ≤ V₂ b - V₁ b)
    (hoff_sm : ∀ j ∈ smoothShortFiberSet B z E₀,
      fourthMomentProgressionOffDiag
        (shortModulusUFiber U₁ U₂ j) (shortModulusVFiber V₁ V₂ j) ≤
        η₄ * ((shortModulusUFiber U₁ U₂ j).card : ℝ) ^ 2 *
          ((shortModulusVFiber V₁ V₂ j).card : ℝ) ^ 2) :
    ∀ b ∈ B, ∀ e ∈ smoothShortOddModuli z E₀,
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
          (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))) ≤
        (8 * η₄) * (((U₂ b - U₁ b : ℕ) : ℝ) ^ 2 * ((V₂ b - V₁ b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
  intro b hb e he_sm
  rcases hwidth b hb with ⟨hEU, hEV⟩
  have he_sh := smoothShortOddModuli_subset_shortOddModuli z E₀ he_sm
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_sh).1 with ⟨he1, heE₀⟩
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
  let ΔU : ℝ := ((U₂ b - U₁ b : ℕ) : ℝ)
  let ΔV : ℝ := ((V₂ b - V₁ b : ℕ) : ℝ)
  have hpt : ∀ a ∈ unitResiduesMod e,
      fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
        (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)) ≤
        (η₄ * ((2 * ΔU) / (e : ℝ)) * ((2 * ΔV) / (e : ℝ)) ^ 2) *
          ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) := by
    intro a ha
    have hj_mem : encodeFiberIdx b e a ∈ smoothShortFiberSet B z E₀ := by
      unfold smoothShortFiberSet
      refine Finset.mem_image.mpr ⟨⟨b, ⟨e, a⟩⟩, ?_, rfl⟩
      exact Finset.mem_sigma.mpr ⟨hb, Finset.mem_sigma.mpr ⟨he_sm, ha⟩⟩
    have hj_bound := hoff_sm (encodeFiberIdx b e a) hj_mem
    simp only [shortModulusUFiber, shortModulusVFiber, decodeFiberIdx_encodeFiberIdx] at hj_bound
    have ha_lt : a < e := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have ha_cop : Nat.Coprime a e := (Finset.mem_filter.mp ha).2
    have hp_lt : partnerModTwo e a < e := partnerModTwo_lt he1 ha_cop
    have hUa_le : ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) ≤ (2 * ΔU) / (e : ℝ) := by
      have hcb := (card_residueFiber_Ioc_bounds (U₁ b) (U₂ b) he1 ha_lt).2
      have hdiv_le : (((U₂ b - U₁ b) / e : ℕ) : ℝ) ≤ ΔU / (e : ℝ) := by
        dsimp [ΔU]; rw [le_div_iff₀ he_pos]; exact_mod_cast Nat.div_mul_le_self (U₂ b - U₁ b) e
      have h1_le : (1 : ℝ) ≤ ΔU / (e : ℝ) := by
        dsimp [ΔU]; rw [le_div_iff₀ he_pos, one_mul]; exact Nat.cast_le.mpr (heE₀.trans hEU)
      have hcb_r : ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) ≤
          (((U₂ b - U₁ b) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
      linarith [show (2 * ΔU) / (e : ℝ) = ΔU / (e : ℝ) + ΔU / (e : ℝ) by ring]
    have hVa_le :
        ((residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)).card : ℝ) ≤
          (2 * ΔV) / (e : ℝ) := by
      have hcb := (card_residueFiber_Ioc_bounds (V₁ b) (V₂ b) he1 hp_lt).2
      have hdiv_le : (((V₂ b - V₁ b) / e : ℕ) : ℝ) ≤ ΔV / (e : ℝ) := by
        dsimp [ΔV]; rw [le_div_iff₀ he_pos]; exact_mod_cast Nat.div_mul_le_self (V₂ b - V₁ b) e
      have h1_le : (1 : ℝ) ≤ ΔV / (e : ℝ) := by
        dsimp [ΔV]; rw [le_div_iff₀ he_pos, one_mul]; exact Nat.cast_le.mpr (heE₀.trans hEV)
      have hcb_r :
          ((residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)).card : ℝ) ≤
            (((V₂ b - V₁ b) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
      linarith [show (2 * ΔV) / (e : ℝ) = ΔV / (e : ℝ) + ΔV / (e : ℝ) by ring]
    have hVsq :
        ((residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)).card : ℝ) ^ 2 ≤
          ((2 * ΔV) / (e : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hVa_le 2
    calc
      fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
          (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
          ≤ η₄ * (((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) *
              ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ)) *
              ((residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)).card : ℝ) ^ 2 := by
            linarith [hj_bound,
              show ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) ^ 2 =
                ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) *
                  ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) by ring]
      _ ≤ η₄ * (((2 * ΔU) / (e : ℝ)) *
            ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ)) *
            ((2 * ΔV) / (e : ℝ)) ^ 2 := by
            have h1 : η₄ * (((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) *
                ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ)) ≤
                η₄ * (((2 * ΔU) / (e : ℝ)) *
                  ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hUa_le (Nat.cast_nonneg _)) hη_nn
            exact mul_le_mul h1 hVsq (sq_nonneg _) (by positivity)
      _ = (η₄ * ((2 * ΔU) / (e : ℝ)) * ((2 * ΔV) / (e : ℝ)) ^ 2) *
            ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) := by ring
  have hu_sum :
      (∑ a ∈ unitResiduesMod e, ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ)) ≤ ΔU := by
    rw [← Nat.cast_sum]
    have h1 := sum_unitResiduesMod_card_residueFiber_le (Finset.Ioc (U₁ b) (U₂ b)) e
    rw [Nat.card_Ioc] at h1
    exact Nat.cast_le.mpr h1
  calc
    (∑ a ∈ unitResiduesMod e,
      fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
        (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)))
        ≤ (η₄ * ((2 * ΔU) / (e : ℝ)) * ((2 * ΔV) / (e : ℝ)) ^ 2) *
            ∑ a ∈ unitResiduesMod e,
              ((residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a).card : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hpt
    _ ≤ (η₄ * ((2 * ΔU) / (e : ℝ)) * ((2 * ΔV) / (e : ℝ)) ^ 2) * ΔU :=
          mul_le_mul_of_nonneg_left hu_sum (by positivity)
    _ = (8 * η₄) * (ΔU ^ 2 * ΔV ^ 2) / (e : ℝ) ^ 3 := by
          have hne : (e : ℝ) ≠ 0 := ne_of_gt he_pos
          field_simp [hne]; ring

/-! ### Part 3: Explicit Exponent-`4(A + H_dyad) + 19` (`59` for `A = 1, H_dyad = 9`) Fourth-Moment Discharge -/

/-- **Unconditional Convergence of the Fourth-Moment Off-Diagonal Budget at Saving Exponent
`4 * (A + H_dyad) + 19`**:
Because `(1 + log N)^(A + H_dyad) * (1 + log E₀) * √((1 + log N)^3) * (log N)^2 ≤ (1 + log N)^(A + H_dyad + 9/2)`
whose fourth power has exponent `4 * (A + H_dyad) + 18`, saving exponent `4 * (A + H_dyad) + 19`
leaves a net factor `(1 + log N)^{-1/4} → 0` and guarantees strict `< ε₀ * twinSieveScale C₂ N`
convergence for **every** `C₄ ≥ 0` and `ε₀ > 0`. -/
theorem fourthMomentOffDiagBudget_eventually_lt_twinSieveScale
    {C₂ C_dyad C_box C₄ θ_E ε₀ : ℝ}
    (hC₂ : 0 < C₂) (_hCd : 0 ≤ C_dyad) (hCb : 0 ≤ C_box) (_hC₄ : 0 ≤ C₄)
    (hθE0 : 0 ≤ θ_E) (hθE1 : θ_E ≤ 1) (hε₀ : 0 < ε₀)
    (A H_dyad : ℕ) (η₄ : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₄ N)
    (hη_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η₄ N ≤ C₄ / (1 + Real.log (N : ℝ)) ^ (4 * (A + H_dyad) + 19)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      2 * Real.sqrt C_dyad * C_box * Real.sqrt (Real.sqrt (η₄ N)) *
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (A + H_dyad) *
        (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
        Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) <
        ε₀ * twinSieveScale C₂ N := by
  let M_c : ℝ := 2 * Real.sqrt C_dyad * C_box
  have hMc_nn : 0 ≤ M_c := by dsimp [M_c]; positivity
  let T_c : ℝ := 2 * C₂ * ε₀
  have hTc_pos : 0 < T_c := by dsimp [T_c]; positivity
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3, hη_nn, hη_hi,
    hlog_top.eventually_gt_atTop (max 1 ((M_c ^ 4 * C₄ + 1) / T_c ^ 4))]
    with N hN3 hη0 hη_le hlog_big
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog1 : 1 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hlog_le_L : Real.log (N : ℝ) ≤ L := by dsimp [L]; linarith
  have h1logE_le_L : 1 + Real.log ((R_scale θ_E N : ℕ) : ℝ) ≤ L := by
    have hE_le : ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc
        ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) ^ θ_E := R_scale_cast_le_rpow hθE0 hN1
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) hθE1
        _ = (N : ℝ) := Real.rpow_one _
    have hE_pos : (0 : ℝ) < ((R_scale θ_E N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (one_le_R_scale θ_E N)
    have hle := Real.log_le_log hE_pos hE_le
    dsimp [L]; linarith
  have h1logE_nn : 0 ≤ 1 + Real.log ((R_scale θ_E N : ℕ) : ℝ) := by
    have := Real.log_nonneg
      (by exact_mod_cast (one_le_R_scale θ_E N) : (1 : ℝ) ≤ ((R_scale θ_E N : ℕ) : ℝ))
    linarith
  let F : ℝ := M_c * Real.sqrt (Real.sqrt (η₄ N)) *
    L ^ (A + H_dyad) * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
    Real.sqrt (L ^ 3) * (Real.log (N : ℝ)) ^ 2
  let F_hi : ℝ := M_c * Real.sqrt (Real.sqrt (η₄ N)) *
    L ^ (A + H_dyad + 3) * Real.sqrt (L ^ 3)
  have hF_nn : 0 ≤ F := by dsimp [F]; positivity
  have hF_le_Fhi : F ≤ F_hi := by
    have hpow_split : L ^ (A + H_dyad) * L * L ^ 2 = L ^ (A + H_dyad + 3) := by
      calc
        L ^ (A + H_dyad) * L * L ^ 2
            = L ^ (A + H_dyad) * L ^ 1 * L ^ 2 := by rw [pow_one]
        _ = L ^ (A + H_dyad + 1) * L ^ 2 := by rw [← pow_add]
        _ = L ^ (A + H_dyad + 3) := by rw [← pow_add]
    have h1 : (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤ L * L ^ 2 :=
      mul_le_mul h1logE_le_L (pow_le_pow_left₀ hlog_pos.le hlog_le_L 2)
        (sq_nonneg _) hL_pos.le
    calc
      F = (M_c * Real.sqrt (Real.sqrt (η₄ N)) * Real.sqrt (L ^ 3) * L ^ (A + H_dyad)) *
            ((1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by
            dsimp [F]; ring
      _ ≤ (M_c * Real.sqrt (Real.sqrt (η₄ N)) * Real.sqrt (L ^ 3) * L ^ (A + H_dyad)) *
            (L * L ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M_c * Real.sqrt (Real.sqrt (η₄ N)) * (L ^ (A + H_dyad) * L * L ^ 2) *
            Real.sqrt (L ^ 3) := by ring
      _ = F_hi := by dsimp [F_hi]; rw [hpow_split]
  -- Compute `(F_hi ^ 2) ^ 2` without expanding symbolic powers of `L`:
  have hFhi_sq : F_hi ^ 2 = M_c ^ 2 * Real.sqrt (η₄ N) * L ^ (2 * (A + H_dyad) + 9) := by
    have hs1 : (Real.sqrt (Real.sqrt (η₄ N))) ^ 2 = Real.sqrt (η₄ N) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hs2 : (Real.sqrt (L ^ 3)) ^ 2 = L ^ 3 :=
      Real.sq_sqrt (pow_nonneg hL_pos.le 3)
    have hlp : (L ^ (A + H_dyad + 3)) ^ 2 * L ^ 3 = L ^ (2 * (A + H_dyad) + 9) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    calc
      F_hi ^ 2
          = M_c ^ 2 * (Real.sqrt (Real.sqrt (η₄ N))) ^ 2 *
              ((L ^ (A + H_dyad + 3)) ^ 2 * (Real.sqrt (L ^ 3)) ^ 2) := by
            dsimp [F_hi]; ring
      _ = M_c ^ 2 * Real.sqrt (η₄ N) * L ^ (2 * (A + H_dyad) + 9) := by
            rw [hs1, hs2, hlp]
  have hFhi_pow4 :
      (F_hi ^ 2) ^ 2 ≤ (M_c ^ 4 * C₄) / L := by
    have hs1 : (Real.sqrt (η₄ N)) ^ 2 = η₄ N := Real.sq_sqrt hη0
    have hlp : (L ^ (2 * (A + H_dyad) + 9)) ^ 2 = L ^ (4 * (A + H_dyad) + 18) := by
      rw [← pow_mul]; congr 1; omega
    have hL19 : L ^ (4 * (A + H_dyad) + 19) = L ^ (4 * (A + H_dyad) + 18) * L := by
      rw [show 4 * (A + H_dyad) + 19 = (4 * (A + H_dyad) + 18) + 1 by omega, pow_add, pow_one]
    have hL18_ne : L ^ (4 * (A + H_dyad) + 18) ≠ 0 := ne_of_gt (pow_pos hL_pos _)
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    calc
      (F_hi ^ 2) ^ 2
          = (M_c ^ 2) ^ 2 * (Real.sqrt (η₄ N)) ^ 2 * (L ^ (2 * (A + H_dyad) + 9)) ^ 2 := by
            rw [hFhi_sq]; ring
      _ = M_c ^ 4 * η₄ N * L ^ (4 * (A + H_dyad) + 18) := by
            rw [hs1, hlp]; ring
      _ ≤ M_c ^ 4 * (C₄ / L ^ (4 * (A + H_dyad) + 19)) * L ^ (4 * (A + H_dyad) + 18) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hη_le (pow_nonneg hMc_nn 4))
              (pow_nonneg hL_pos.le _)
      _ = (M_c ^ 4 * C₄) / L := by
            rw [hL19]
            field_simp [hL18_ne, hL_ne]
  have hFhi4_lt : (F_hi ^ 2) ^ 2 < (T_c ^ 2) ^ 2 := by
    have hgt : (M_c ^ 4 * C₄ + 1) / T_c ^ 4 < L :=
      ((le_max_right _ _).trans_lt hlog_big).trans_le hlog_le_L
    have hmul_lt : M_c ^ 4 * C₄ < T_c ^ 4 * L := by
      have := (div_lt_iff₀ (pow_pos hTc_pos 4)).mp hgt
      linarith
    have hdiv_lt : (M_c ^ 4 * C₄) / L < T_c ^ 4 := (div_lt_iff₀ hL_pos).mpr hmul_lt
    exact hFhi_pow4.trans_lt (hdiv_lt.trans_eq (by ring))
  have hFhi2_lt : F_hi ^ 2 < T_c ^ 2 := by
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (sq_nonneg T_c) hge 2
    linarith
  have hFhi_lt : F_hi < T_c := by
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ hTc_pos.le hge 2
    linarith
  have hF_lt : F < T_c := hF_le_Fhi.trans_lt hFhi_lt
  unfold twinSieveScale
  rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
  have hmulN := mul_lt_mul_of_pos_right hF_lt hN_pos
  dsimp [F, M_c, T_c] at hmulN
  linarith

/-- **Concrete Exponent-`59` (`4 * (1 + 9) + 19 = 59`) Fourth-Moment Off-Diagonal Budget Discharge**:
On `concreteFineBoxes N` (`A = 1, H_dyad = 9, C_box = 1, C_dyad = 2^19, θ_E = 25/100`), saving
`η₄(N) ≤ C₄ / (1 + log N)^59` makes the entire fourth-moment off-diagonal term strictly smaller
than `ε₀ * twinSieveScale C₂ N` for **every** `C₄ ≥ 0` and `ε₀ > 0` (resolving the `O(W)` boundary
of exponent `58`). -/
theorem concreteFourthMomentBudget_eventually_lt_of_exp59
    {C₂ C₄ ε₀ : ℝ} (hC₂ : 0 < C₂) (hC₄ : 0 ≤ C₄) (hε₀ : 0 < ε₀)
    (η₄ : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₄ N)
    (hη_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η₄ N ≤ C₄ / (1 + Real.log (N : ℝ)) ^ 59) :
    ∀ᶠ N : ℕ in Filter.atTop,
      2 * Real.sqrt ((2 : ℝ) ^ 19) * Real.sqrt (Real.sqrt (η₄ N)) *
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 10 *
        (1 + Real.log ((R_scale (25 / 100) N : ℕ) : ℝ)) *
        Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) <
        ε₀ * twinSieveScale C₂ N := by
  have hexp : 4 * (1 + 9) + 19 = 59 := by decide
  have h10 : 1 + 9 = 10 := by decide
  have hgen := fourthMomentOffDiagBudget_eventually_lt_twinSieveScale
    (C₂ := C₂) (C_dyad := (2 : ℝ) ^ 19) (C_box := 1) (C₄ := C₄)
    (θ_E := 25 / 100) (ε₀ := ε₀)
    hC₂ (pow_nonneg zero_le_two 19) zero_le_one hC₄
    (by norm_num) (by norm_num) hε₀ 1 9 η₄ hη_nn (by rwa [hexp])
  refine hgen.mono fun N hN => ?_
  rw [h10, mul_one] at hN
  exact hN

/-! ### Part 4: Exact `ϑ(27/100) = 595/1000` & Well-Factorable Switched Linear Upper-Bound Sieve -/

/-- Exact value `pascadiWellExp (27 / 100) = min(635/1000, 595/1000) = 595 / 1000`. -/
theorem pascadiWellExp_27_100_eq :
    pascadiWellExp (27 / 100) = 595 / 1000 := by
  unfold pascadiWellExp
  norm_num

/-- **Fouvry–Iwaniec / Bombieri–Friedlander–Iwaniec Well-Factorable Weight of Level `Q`**:
A sequence `lam : ℕ → ℝ` supported on `1 ≤ d ≤ Q` is well-factorable of level `Q` if for every
factorization `Q = Q₁ * Q₂` (`1 ≤ Q₁`, `1 ≤ Q₂`), `lam` factors on `d ≥ 1` as the Dirichlet
convolution `γ₁ * γ₂` of `1`-bounded sequences supported on `[1, Q₁]` and `[1, Q₂]`. -/
def IsWellFactorable (Q : ℝ) (lam : ℕ → ℝ) : Prop :=
  (∀ d : ℕ, (d = 0 ∨ Q < (d : ℝ)) → lam d = 0) ∧
  ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q = Q₁ * Q₂ →
    ∃ γ₁ γ₂ : ℕ → ℝ,
      (∀ d₁ : ℕ, |γ₁ d₁| ≤ 1 ∧ ((d₁ = 0 ∨ Q₁ < (d₁ : ℝ)) → γ₁ d₁ = 0)) ∧
      (∀ d₂ : ℕ, |γ₂ d₂| ≤ 1 ∧ ((d₂ = 0 ∨ Q₂ < (d₂ : ℝ)) → γ₂ d₂ = 0)) ∧
      ∀ d : ℕ, 1 ≤ d → lam d = ∑ p ∈ d.divisorsAntidiagonal, γ₁ p.1 * γ₂ p.2

/-- Non-vacuity witness: the principal weight `1_{d = 1}` is well-factorable of every level `Q ≥ 1`. -/
theorem isWellFactorable_principal_one {Q : ℝ} (hQ : 1 ≤ Q) :
    IsWellFactorable Q (fun d => if d = 1 then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases hd with rfl | hgt
    · simp
    · have hne1 : d ≠ 1 := by
        intro h1; subst h1; norm_num at hgt; linarith
      simp [hne1]
  · intro Q₁ Q₂ hQ₁ hQ₂ _
    refine ⟨(fun d => if d = 1 then 1 else 0), (fun d => if d = 1 then 1 else 0), ?_, ?_, ?_⟩
    · intro d₁
      dsimp
      refine ⟨by split_ifs <;> norm_num, fun hd => ?_⟩
      rcases hd with rfl | hgt
      · simp
      · have hne1 : d₁ ≠ 1 := by intro h1; subst h1; norm_num at hgt; linarith
        simp [hne1]
    · intro d₂
      dsimp
      refine ⟨by split_ifs <;> norm_num, fun hd => ?_⟩
      rcases hd with rfl | hgt
      · simp
      · have hne1 : d₂ ≠ 1 := by intro h1; subst h1; norm_num at hgt; linarith
        simp [hne1]
    · intro d hd1
      by_cases hd_eq1 : d = 1
      · subst hd_eq1
        simp
      · simp only [hd_eq1, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        have hmul : p.1 * p.2 = d := Nat.mem_divisorsAntidiagonal.mp hp |>.1
        by_cases hp1 : p.1 = 1
        · have hp2 : p.2 ≠ 1 := by
            intro h2; rw [hp1, h2] at hmul; exact hd_eq1 hmul.symm
          simp [hp1, hp2]
        · simp [hp1]

/-- Joint non-vacuity witness for `IsWellFactorable` and the linear upper-bound sieve dominance
hypotheses of `siftedTriprimeShifts_card_le_globalSwitchedLinearSieve`. -/
theorem switchedLinearSieve_principal_one_witness {D_switch : ℕ} (hDs : 1 ≤ D_switch) (D : ℕ) :
    let lam0 : ℕ → ℝ := fun d => if d = 1 then 1 else 0
    IsWellFactorable (D_switch : ℝ) lam0 ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ n then lam0 d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → D < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ p then lam0 d else 0) := by
  dsimp only
  have heval : ∀ m : ℕ,
      (∑ d ∈ Finset.Icc 1 D_switch, if d ∣ m then (if d = 1 then (1 : ℝ) else 0) else 0) = 1 := by
    intro m
    have h1_mem : 1 ∈ Finset.Icc 1 D_switch := Finset.mem_Icc.mpr ⟨le_rfl, hDs⟩
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd1; simp [hd1]
    · intro hnot; exact absurd h1_mem hnot
  refine ⟨isWellFactorable_principal_one (Nat.one_le_cast.mpr hDs), ?_, ?_⟩
  · intro n _; rw [heval n]; exact zero_le_one
  · intro p _ _; rw [heval p]

/-- **Global Chen-Switched Linear Upper-Bound Sieve Inequality (Without `lcm(d₁, d₂)` Quadratic Forms)**:
For any linear upper-bound sieve weight `lamPlus : ℕ → ℝ` up to `D_switch` (`1 ≤ D_switch`) that is
non-negative on positive integers and `≥ 1` on primes `p > D` (satisfied by Iwaniec's well-factorable
linear upper-bound sieve weights `λ̃⁺`), `(siftedTriprimeShifts z D N).card` is bounded directly by
the **linear** progression sum `∑_{d ≤ D_switch} lamPlus d * #{t ∈ orderedTriprimeTriples | d ∣ q₁ q₂ q₃ - 2}`
on the Type-II bilinear triprime ensemble `orderedTriprimeTriples z D N`. -/
theorem siftedTriprimeShifts_card_le_globalSwitchedLinearSieve
    {z D N D_switch : ℕ} (_hDs : 1 ≤ D_switch) (lamPlus : ℕ → ℝ)
    (hnn : ∀ n : ℕ, 1 ≤ n →
      0 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ n then lamPlus d else 0)
    (hprime : ∀ p : ℕ, Nat.Prime p → D < p →
      1 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ p then lamPlus d else 0) :
    ((siftedTriprimeShifts z D N).card : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 D_switch,
        lamPlus d *
          (((orderedTriprimeTriples z D N).filter
            (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
  let M₃ := orderedTriprimeTriples z D N
  let P₃ := M₃.filter (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))
  let W (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ m then lamPlus d else 0
  have hbij_card : (siftedTriprimeShifts z D N).card ≤ P₃.card := by
    have hinj_map : ∀ p ∈ siftedTriprimeShifts z D N,
        ∃ t ∈ P₃, t.1 * t.2.1 * t.2.2 - 2 = p := by
      intro p hp
      simp only [siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter,
        Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨⟨hDp, hpN⟩, hp_prime, hrough⟩, hΩ3⟩
      rcases exists_ordered_triprime_of_bigOmega_eq_three hrough hΩ3 with
        ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq₁₂, hq₂₃, hmul⟩
      refine ⟨(q₁, q₂, q₃), ?_, by dsimp; omega⟩
      simp only [P₃, M₃, orderedTriprimeTriples, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_Icc]
      refine ⟨⟨(q₁, q₂), ?_, q₃, ⟨⟨hq₂₃, ?_⟩, hq₃, by dsimp; omega⟩, rfl⟩, ?_⟩
      · simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hq₁_le : q₁ ≤ N + 2 := by
          have : 1 ≤ q₂ * q₃ := Nat.mul_pos hq₂.pos hq₃.pos
          have : q₁ * 1 ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_left q₁ this
          rw [← mul_assoc, hmul] at this
          omega
        have hq₂_le : q₂ ≤ N + 2 := by
          have : 1 ≤ q₁ * q₃ := Nat.mul_pos hq₁.pos hq₃.pos
          have : 1 * q₂ ≤ (q₁ * q₃) * q₂ := Nat.mul_le_mul_right q₂ this
          have hrew : (q₁ * q₃) * q₂ = q₁ * q₂ * q₃ := by ring
          rw [hrew, hmul] at this
          omega
        have hsq : q₁ * q₂ * q₂ ≤ N + 2 := by
          have : q₁ * q₂ * q₂ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) hq₂₃
          omega
        exact ⟨⟨⟨hzq₁, hq₁_le⟩, ⟨le_trans hzq₁ hq₁₂, hq₂_le⟩⟩, hq₁, hq₂, hq₁₂, hsq⟩
      · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁.pos hq₂.pos)).mpr
          (by rw [mul_comm, hmul]; omega)
      · have heq_p : q₁ * q₂ * q₃ - 2 = p := by omega
        rwa [heq_p]
    have hsurj_img : siftedTriprimeShifts z D N ⊆
        P₃.image (fun t => t.1 * t.2.1 * t.2.2 - 2) := by
      intro p hp
      rcases hinj_map p hp with ⟨t, ht, htp⟩
      exact Finset.mem_image.mpr ⟨t, ht, htp⟩
    exact (Finset.card_le_card hsurj_img).trans Finset.card_image_le
  have hD_lt_M : ∀ t ∈ M₃, D + 2 < t.1 * t.2.1 * t.2.2 := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨pq, _, hq3⟩
    rcases Finset.mem_image.mp hq3 with ⟨q₃, hq3f, heqt⟩
    rw [← heqt]
    exact (Finset.mem_filter.mp hq3f).2.2
  have hP_le_W : (P₃.card : ℝ) ≤ ∑ t ∈ M₃, W (t.1 * t.2.1 * t.2.2 - 2) := by
    calc
      (P₃.card : ℝ) = ∑ _t ∈ P₃, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ P₃, W (t.1 * t.2.1 * t.2.2 - 2) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rcases Finset.mem_filter.mp ht with ⟨htM, hpr⟩
            have hgt := hD_lt_M t htM
            exact hprime _ hpr (by omega)
      _ ≤ ∑ t ∈ M₃, W (t.1 * t.2.1 * t.2.2 - 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ M₃) fun t ht _ => ?_
            have hgt := hD_lt_M t ht
            exact hnn _ (by omega)
  have hexp :
      (∑ t ∈ M₃, W (t.1 * t.2.1 * t.2.2 - 2)) =
        ∑ d ∈ Finset.Icc 1 D_switch,
          lamPlus d * ((M₃.filter (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
    dsimp [W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter]
    simp [mul_comm]
  exact ((Nat.cast_le.mpr hbij_card).trans hP_le_W).trans_eq hexp

/-! ### Part 5: Master Refined Vaughan–Hyperbola Reductions to `TwinPrimeConjecture` ($H_1 = 2$) -/

open Classical in
/-- **Refined Parametric Vaughan–Hyperbola Reduction to `TwinPrimeConjecture` ($H_1 = 2$)**:
Simultaneously discharges **five** terms unconditionally inside Lean 4:
1. Proper prime powers (`oddRoughNonPrimeVonMangoldtSum`),
2. Un-normalized multi-box Type-II diagonal (`unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale`),
3. Fine-box `1 / log(u * v)` discretization (`vaughanTypeIILogDiscSum`),
4. Uncovered hyperbolic boundary (`vaughanTypeIIUncoveredSum`), and
5. Exponent-`4(A + H_dyad) + 19` residue-averaged smooth-modulus Type-II fourth-moment budget
   (`fourthMomentOffDiagBudget_eventually_lt_twinSieveScale` +
   `abs_vaughanTypeIISmoothBoxFiberSum_le_of_residueAvg`),
while replacing non-well-factorable `lcm(d₁, d₂)` Selberg weights on switched triprimes by
well-factorable linear upper-bound sieve weights (`IsWellFactorable` +
`siftedTriprimeShifts_card_le_globalSwitchedLinearSieve`) and decomposing `oddRegimeIIVonMangoldtSum`
into `oddPrimeRegimeIISum + oddCompositeRegimeIISum`. -/
theorem twinPrimeConjecture_of_refined_abstract_vaughan_hyperbola
    {C₂ C_box C_dyad C_log C_unc C₄ c_box c_u0 θ_E θ_U θ_U₀ θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCb : 0 ≤ C_box) (hCd : 0 ≤ C_dyad) (hCl : 0 ≤ C_log)
    (hCunc : 0 ≤ C_unc) (hC₄ : 0 ≤ C₄)
    (hcb : 0 < c_box) (hcu0 : 0 < c_u0)
    (hθE : 0 ≤ θ_E) (hθEU : θ_E < θ_U) (hθEU₀ : θ_E < θ_U₀) (hθE1 : θ_E ≤ 1)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (A H_dyad : ℕ)
    (U₀ V₀ : ℕ → ℕ)
    (B : ℕ → Finset ℕ) (U₁ U₂ V₁ V₂ W₁ W₂ : ℕ → ℕ → ℕ)
    (η₄ : ℕ → ℝ) (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch : ℕ → ℝ)
    (hUV₀ : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ U₀ N ∧ U₀ N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      1 ≤ V₀ N ∧ V₀ N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (V₀ N + 1) * (U₀ N + 1) ∧
      c_u0 * (N : ℝ) ^ θ_U₀ ≤ (U₀ N : ℝ))
    (hbox_tiling : ∀ᶠ N : ℕ in Filter.atTop,
      (∀ b ∈ B N,
        typeIIBox (U₁ N) (U₂ N) (V₁ N) (V₂ N) b ⊆
          typeIIHyperbolaSet (U₀ N) (V₀ N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N) ∧
      Set.PairwiseDisjoint (B N : Set ℕ) (typeIIBox (U₁ N) (U₂ N) (V₁ N) (V₂ N)))
    (hbox_cover : ∀ᶠ N : ℕ in Filter.atTop,
      (∀ uv ∈ typeIIUncoveredSet (U₀ N) (V₀ N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
          (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N),
        uv.1 ∈ Finset.Ioc (V₀ N) (N / U₀ N) ∧ uv.2 ∈ Finset.Ioc (W₁ N uv.1) (W₂ N uv.1)) ∧
      (∀ u ∈ Finset.Ioc (V₀ N) (N / U₀ N),
        ((W₂ N u - W₁ N u : ℕ) : ℝ) ≤
          (C_unc / (1 + Real.log (N : ℝ)) ^ 6) * ((N : ℝ) / (u : ℝ))))
    (hbox_mass : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) ≤
        C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
    (hbox_fine : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ B N,
        1 ≤ U₁ N b ∧ U₁ N b ≤ U₂ N b ∧ U₂ N b ≤ N ∧
        c_box * (N : ℝ) ^ θ_U ≤ (U₂ N b : ℝ) ∧
        1 ≤ V₁ N b ∧ 2 ≤ V₂ N b ∧ V₁ N b ≤ V₂ N b ∧ V₂ N b ≤ N ∧
        2 ≤ (U₁ N b + 1) * (V₁ N b + 1) ∧
        R_scale θ_E N ≤ V₂ N b - V₁ N b ∧
        (U₂ N b : ℝ) ≤
          C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad) * ((U₂ N b - U₁ N b : ℕ) : ℝ) ∧
        Real.log (((U₂ N b * V₂ N b : ℕ) : ℝ) /
            (((U₁ N b + 1) * (V₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((U₁ N b + 1) * (V₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          C_log / (1 + Real.log (N : ℝ)) ^ (A + H_dyad + 7))
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₄ N)
    (hη_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η₄ N ≤ C₄ / (1 + Real.log (N : ℝ)) ^ (4 * (A + H_dyad) + 19))
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ D_switch N ∧ IsWellFactorable (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
            (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ b ∈ B N, ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale θ_E N),
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (U₁ N b) (U₂ N b)) e a)
            (residueFiber (Finset.Ioc (V₁ N b) (V₂ N b)) e (partnerModTwo e a))) ≤
          η₄ N * (((U₂ N b - U₁ N b : ℕ) : ℝ) ^ 2 * ((V₂ N b - V₁ N b : ℕ) : ℝ) ^ 2) /
            (e : ℝ) ^ 3) ∧
      (vaughanTypeIOddSmoothSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale θ_E N)
          (U₀ N) (V₀ N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        oddPrimeRegimeIISum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale θ_E N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        oddCompositeRegimeIISum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale θ_E N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch N) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hev_D2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ Dfn N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 2] with N hN
    exact Nat.le_floor hN
  have hev_pp := oddRoughNonPrimeVonMangoldtSum_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 1000 : ℝ)) hC₂ (by norm_num) Dfn Dfn (hev_D2.mono fun _ h => by omega)
  have hbox_mass_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ B N, ((U₂ N b - 0 : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) ≤
        (C_dyad * C_box) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (A + 2 * H_dyad) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hbox_mass, hbox_fine] with N hN1 hmassN hfineN
    have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
      linarith
    calc
      (∑ b ∈ B N, ((U₂ N b - 0 : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ))
          ≤ ∑ b ∈ B N, (C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad)) *
              (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨_, _, _, _, _, _, _, _, _, _, hdy, _⟩
            have hsub : ((U₂ N b - 0 : ℕ) : ℝ) = (U₂ N b : ℝ) := by simp
            rw [hsub]
            calc
              (U₂ N b : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)
                  ≤ (C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad) *
                      ((U₂ N b - U₁ N b : ℕ) : ℝ)) * ((V₂ N b - V₁ N b : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg _)
              _ = (C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad)) *
                    (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by ring
      _ = (C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad)) *
            ∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad)) *
            (C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hmassN (mul_nonneg hCd (pow_nonneg h1log_nn _))
      _ = (C_dyad * C_box) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (A + 2 * H_dyad) := by
          rw [pow_add]; ring
  have hbox_u_zero : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ B N,
        U₂ N b ≤ N ∧
        c_box * (N : ℝ) ^ θ_U ≤ (U₂ N b : ℝ) ∧
        (U₂ N b : ℝ) ≤ (1 : ℝ) * ((U₂ N b - 0 : ℕ) : ℝ) :=
    hbox_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨_, _, hUleN, hUlo, _, _, _, _, _, _, _, _⟩
      exact ⟨hUleN, hUlo, by simp⟩
  have hbox_fine_strip : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ B N,
        1 ≤ U₁ N b ∧ U₁ N b ≤ U₂ N b ∧ U₂ N b ≤ N ∧
        1 ≤ V₁ N b ∧ 2 ≤ V₂ N b ∧ V₁ N b ≤ V₂ N b ∧ V₂ N b ≤ N ∧
        2 ≤ (U₁ N b + 1) * (V₁ N b + 1) ∧
        R_scale θ_E N ≤ V₂ N b - V₁ N b ∧
        (U₂ N b : ℝ) ≤
          C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad) * ((U₂ N b - U₁ N b : ℕ) : ℝ) ∧
        Real.log (((U₂ N b * V₂ N b : ℕ) : ℝ) /
            (((U₁ N b + 1) * (V₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((U₁ N b + 1) * (V₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          C_log / (1 + Real.log (N : ℝ)) ^ (A + H_dyad + 7) :=
    hbox_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ U₀ N ∧ U₀ N ≤ N ∧ 1 ≤ V₀ N ∧ c_u0 * (N : ℝ) ^ θ_U₀ ≤ (U₀ N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hUV₀] with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ (mul_nonneg hCd hCb) zero_le_one hcb hθE hθEU (by norm_num : (0 : ℝ) < 1 / 1000)
    (A + 2 * H_dyad) B (fun _ _ => 0) U₂ V₁ V₂ hbox_mass_zero hbox_u_zero
  have hev_logDisc := vaughanTypeIILogDiscSum_eventually_lt_twinSieveScale
    hC₂ hCb hCd hCl hθE hθE1 (by norm_num : (0 : ℝ) < 1 / 1000)
    A H_dyad Dfn U₀ V₀ B U₁ U₂ V₁ V₂ hbox_mass hbox_fine_strip
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc hcu0 hθE hθEU₀ hθE1 (by norm_num : (0 : ℝ) < 1 / 1000)
    Dfn Dfn U₀ V₀ B U₁ U₂ V₁ V₂ W₁ W₂ hU₀_geom hbox_cover
  have hev_off := fourthMomentOffDiagBudget_eventually_lt_twinSieveScale
    hC₂ hCd hCb hC₄ hθE hθE1 (by norm_num : (0 : ℝ) < 1 / 2000)
    A H_dyad η₄ hη_nn hη_hi
  have hnet_pos : (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 4 / 1000) (C₂ := C₂) (by norm_num) (by norm_num) hC₂ ?_
  refine (hfreq.and_eventually
    (Filter.Eventually.and (Filter.eventually_ge_atTop 1)
      (Filter.Eventually.and hev_D2
        (Filter.Eventually.and hUV₀
          (Filter.Eventually.and hbox_tiling
            (Filter.Eventually.and hev_pp
              (Filter.Eventually.and hev_diag
                (Filter.Eventually.and hev_logDisc
                  (Filter.Eventually.and hev_unc
                    (Filter.Eventually.and hev_off
                      (Filter.Eventually.and hη_nn
                        (Filter.Eventually.and hbox_mass hbox_fine)))))))))))).mono ?_
  rintro N ⟨⟨hDs1, _hwf, hlam_nn, hlam_pr, hcand_hi, hsw_hi, havg_sm, hbud⟩,
    hN1_ge, hD2_N, ⟨hU₀1, hU₀D, hV₀1, _, _, _⟩, ⟨hbox_sub, hbox_disj⟩,
    hpp_lt, hdiag_lt, hlog_lt, hunc_lt, hoff_lt, hη0, hmassN, hfineN⟩
  have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hN1_ge)
    linarith
  let C_dyadN : ℝ := C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad)
  have hCdN_nn : 0 ≤ C_dyadN := mul_nonneg hCd (pow_nonneg h1log_nn _)
  have hsqrt_CdN : Real.sqrt C_dyadN = Real.sqrt C_dyad * (1 + Real.log (N : ℝ)) ^ H_dyad := by
    dsimp [C_dyadN]
    rw [Real.sqrt_mul hCd]
    congr 1
    have hpow2 :
        (1 + Real.log (N : ℝ)) ^ (2 * H_dyad) = ((1 + Real.log (N : ℝ)) ^ H_dyad) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hpow2, Real.sqrt_sq (pow_nonneg h1log_nn _)]
  have hT_hi : ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (2 / (θ_switch - ε)) *
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
        twinSieveScale C₂ N + E_switch N :=
    (siftedTriprimeShifts_card_le_globalSwitchedLinearSieve hDs1 (lamPlus N) hlam_nn hlam_pr).trans
      hsw_hi
  have hexact := sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola
    (Dfn N) (R_scale θ_E N) (U₀ N) (V₀ N) (Dfn N) N
    hD2_N hU₀1 hU₀D hV₀1 (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N) hbox_sub hbox_disj
  have hbox_cond : ∀ b ∈ B N,
      1 ≤ U₂ N b ∧ 2 ≤ V₂ N b ∧ R_scale θ_E N ≤ V₂ N b - V₁ N b ∧
        (U₂ N b : ℝ) ≤ C_dyadN * ((U₂ N b - U₁ N b : ℕ) : ℝ) := by
    intro b hb
    rcases hfineN b hb with ⟨h1, h12, _, _, _, hV2, _, _, _, hEV, hdy, _⟩
    exact ⟨h1.trans h12, hV2, hEV, hdy⟩
  have htypeII_abs := abs_vaughanTypeIISmoothBoxFiberSum_le_of_residueAvg
    (B N) (z := Dfn N) (E₀ := R_scale θ_E N) (U₀ := U₀ N) (V₀ := V₀ N)
    (one_le_R_scale θ_E N) hCdN_nn hη0 (U₁ N) (U₂ N) (V₁ N) (V₂ N) hbox_cond havg_sm
  rw [Finset.sum_add_distrib] at htypeII_abs
  have hoff_sum_le :
      (∑ b ∈ B N,
        2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
          (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
          ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3)) ≤
        2 * Real.sqrt C_dyad * C_box * Real.sqrt (Real.sqrt (η₄ N)) *
          (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (A + H_dyad) *
          (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
          Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) := by
    have h1logE_nn : 0 ≤ 1 + Real.log ((R_scale θ_E N : ℕ) : ℝ) := by
      have := Real.log_nonneg
        (by exact_mod_cast (one_le_R_scale θ_E N) : (1 : ℝ) ≤ ((R_scale θ_E N : ℕ) : ℝ))
      linarith
    calc
      (∑ b ∈ B N,
        2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
          (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
          ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3))
          ≤ ∑ b ∈ B N,
              (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
                (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨h1, h12, hUleN, _, _, _, _, _, _, _, _, _⟩
            have hU2_1 : 1 ≤ U₂ N b := h1.trans h12
            have h1logU_nn : 0 ≤ 1 + Real.log (U₂ N b : ℝ) := by
              have := Real.log_nonneg (Nat.one_le_cast.mpr hU2_1)
              linarith
            have hlogU_le : 1 + Real.log (U₂ N b : ℝ) ≤ 1 + Real.log (N : ℝ) := by
              linarith [Real.log_le_log (Nat.cast_pos.mpr hU2_1) (Nat.cast_le.mpr hUleN)]
            have hsqrt_le : Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3) ≤
                Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) :=
              Real.sqrt_le_sqrt (pow_le_pow_left₀ h1logU_nn hlogU_le 3)
            calc
              2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                  (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                  ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
                  Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3)
                  = (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                      (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                      (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ))) *
                      Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3) := by ring
              _ ≤ (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                      (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                      (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ))) *
                      Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) :=
                    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
              _ = (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
                    (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                    Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
                    (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by ring
      _ = (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
            (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
            ∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.sqrt C_dyadN * Real.sqrt (Real.sqrt (η₄ N)) *
            (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
            (C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hmassN (by positivity)
      _ = 2 * Real.sqrt C_dyad * C_box * Real.sqrt (Real.sqrt (η₄ N)) *
            (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (A + H_dyad) *
            (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) := by
          rw [hsqrt_CdN, pow_add]; ring
  have hregII_split := oddRegimeIIVonMangoldtSum_eq_prime_add_composite
    (Dfn N) (R_scale θ_E N) (Dfn N) N
  have htypeII_hi := (le_abs_self _).trans htypeII_abs
  have hlog_hi := (le_abs_self _).trans hlog_lt.le
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  have hpp_lo := (abs_lt.mp hpp_lt).1
  have hcast_sum :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
        ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
    push_cast; rfl
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * E_switch N ≤
        (5 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hcast_sum, hexact, hregII_split]
    dsimp [Dfn] at htypeII_hi hlog_hi hunc_hi hpp_lo hdiag_lt hoff_sum_le hoff_lt ⊢
    linarith [htypeII_hi, hdiag_lt, hoff_sum_le, hoff_lt, hlog_hi, hunc_hi, hpp_lo, hbud]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (4 / (θ_switch - ε)) *
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
        twinSieveScale C₂ N + 2 * E_switch N := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith [hT_hi, hrew]
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  dsimp [Dfn] at hcand_hi h2T ⊢
  linarith

open Classical in
/-- **Master Concrete Box-Free Refined Vaughan–Hyperbola Reduction to `TwinPrimeConjecture`
($H_1 = 2$)**:
Instantiates `twinPrimeConjecture_of_refined_abstract_vaughan_hyperbola` on `concreteFineBoxes N`
(`A = 1, H_dyad = 9`):
- Fourth-moment off-diagonal budget is **completely discharged** via saving exponent
  `59 = 4 * (1 + 9) + 19` (`η₄ N ≤ C₄ / (1 + log N)^59`);
- Type-II fourth-moment hypothesis is required **only in residue-averaged form over squarefree
  `< z`-smooth odd moduli `e ∈ smoothShortOddModuli ⌊N^{27/100}⌋₊ (R_scale (25/100) N)`**;
- Switched triprimes use a **well-factorable linear upper-bound sieve** (`IsWellFactorable` without
  `lcm(d₁, d₂)` quadratic forms);
- Regime II is split into `oddPrimeRegimeIISum + oddCompositeRegimeIISum`. -/
theorem twinPrimeConjecture_of_refined_dyadic_vaughan_hyperbola
    {C₂ C₄ θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hC₄ : 0 ≤ C₄)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (η₄ : ℕ → ℝ) (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₄ N)
    (hη_exp59 : ∀ᶠ N : ℕ in Filter.atTop,
      η₄ N ≤ C₄ / (1 + Real.log (N : ℝ)) ^ 59)
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ D_switch N ∧ IsWellFactorable (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
            (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ b ∈ concreteFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (25 / 100) N),
          (∑ a ∈ unitResiduesMod e,
            fourthMomentProgressionOffDiag
              (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
              (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
            η₄ N *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) ∧
      (vaughanTypeIOddSmoothSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (25 / 100) N)
          (concreteCutoff N) (concreteCutoff N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        oddPrimeRegimeIISum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (25 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        oddCompositeRegimeIISum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (25 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch N) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hexp : 4 * (1 + 9) + 19 = 59 := by decide
  exact twinPrimeConjecture_of_refined_abstract_vaughan_hyperbola
    (C₂ := C₂) (C_box := 1) (C_dyad := (2 : ℝ) ^ 19) (C_log := 3 * (3 : ℝ) ^ 18)
    (C_unc := 4 * (3 : ℝ) ^ 18) (C₄ := C₄) (c_box := 1 / 4) (c_u0 := 1 / 4)
    (θ_E := 25 / 100) (θ_U := 265 / 1000) (θ_U₀ := 265 / 1000)
    (θ_switch := θ_switch) (ε := ε)
    hC₂ zero_le_one (pow_nonneg zero_le_two 19)
    (mul_nonneg zero_le_three (pow_nonneg zero_le_three 18))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18))
    hC₄ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hθ hε_hi 1 9
    concreteCutoff concreteCutoff concreteFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    η₄ D_switch lamPlus E_disc E_switch
    eventually_concreteCutoff_UV₀
    eventually_concreteFineBoxes_tiling
    eventually_concreteFineBoxes_cover
    eventually_concreteFineBoxes_mass
    eventually_concreteFineBoxes_fine
    hη_nn (by rwa [hexp]) hfreq

end TruthMines.TwinPrimeParityBarrier
