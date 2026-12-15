module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TruthMines.TwinPrimeParityBarrier.SiftedBilinearLiouvilleBridge

/-!
# Vaughan's Bilinear Decomposition, Multiplicative Odd-Modulus Sifting, and Diagonal Budget Bounds

`SiftedBilinearLiouvilleBridge.lean` reduced `TwinPrimeConjecture` in the one-quarter roughness
regime ($\beta = 27 / 100$) to bounding a dyadic family of sifted Type-II bilinear sums of the
bare shifted Liouville kernel $\lambda(u v + 2)$. Two explicit structural bridges connect the
prime-supported candidate sum $\sum_{p \in \mathcal{S}(z, D, N)} \lambda(p + 2)$ to those bare
bilinear correlations without losing the sifted twin-prime scale
`twinSieveScale C₂ N = 2 C₂ N / (log N)^2`:

1. **Exact Four-Term Vaughan Identity in `ArithmeticFunction ℝ`
   (`vonMangoldt_eq_vaughan_four_terms`, `vonMangoldt_eq_typeI_add_typeII_of_gt`,
   `vaughanTypeICoeff_eq_zero_of_gt_mul`, `vaughanAlpha_eq_zero_of_le`,
   `vaughanBeta_eq_zero_of_le`, `vaughanTypeII_apply_eq_strict_box`)**:
   Proves Vaughan's exact Dirichlet-ring identity
   $$\Lambda = \Lambda_{\le U_0} - \Lambda_{\le U_0} * \mu_{\le V_0} * \zeta
     + \mu_{\le V_0} * \log + \bigl((\mu - \mu_{\le V_0}) * \zeta\bigr) * (\Lambda - \Lambda_{\le U_0}),$$
   verifies that $\Lambda_{\le U_0}(n) = 0$ for $n > U_0$, that the Type-I coefficient
   $-(\Lambda_{\le U_0} * \mu_{\le V_0})(d)$ vanishes for $d > U_0 V_0$, and that the Type-II
   convolution $((\mu - \mu_{\le V_0}) * \zeta) * (\Lambda - \Lambda_{\le U_0})(n)$ is supported
   strictly on bilinear factorizations $n = u v$ with $u > V_0$ and $v > U_0$.
2. **Exact Odd-Modulus Multiplicative Sifting Factorization into Bare `λ(u v + 2)` Fibers
   (`coprime_of_odd_dvd_mul_add_two`, `odd_dvd_mul_add_two_iff_partnerModTwo`,
   `sum_oddModulus_sifted_bilinear_eq_fibers`, `sum_sieveWeight_bilinear_eq_bare_fibers`)**:
   Because $n + 2$ is odd for every odd $n$, any sifting approximation
   $\sum_{e \in E,\ e \mid n + 2} \rho(e)$ to $\mathbf{1}_{\mathrm{IsRough}\,z\,(n + 2)}$ is
   supported on odd moduli $e$. For every odd $e \ge 1$, `e ∣ u * v + 2` forces `gcd(u, e) = 1`
   and partitions **identically** (with zero remainder) into $\varphi(e)$ coprime residue fibers
   $U_{e, a} = \{u \in U : u \equiv a \pmod e\}$ and
   $V_{e, b(e, a)} = \{v \in V : v \equiv -2 a^{-1} \pmod e\}$, turning every sifted Type-II sum
   into an exact linear combination of bare unmodulated `bilinearCorrelation` boxes of $\lambda(u v + 2)$.
3. **Explicit Cauchy–Schwarz Diagonal Floor & Polynomial-Width Diagonal Budget Vanishing
   (`one_div_sqrt_card_le_savingFactor`, `savingFactor_mul_box_le_offDiag_add_diag`,
   `multiBox_diagonal_budget_le`, `multiBox_diagonal_eventually_lt_twinSieveScale`)**:
   Proves that the Cauchy–Schwarz dispersion factor $\sqrt{1 - \eta(1 - 1/|P_U|)}$ satisfies the
   universal diagonal floor $\ge 1 / \sqrt{|P_U|}$ for all $\eta \le 1$, splits subadditively into
   off-diagonal $\sqrt{1 - \eta}\,|P_U|\,|P_V|$ plus diagonal $|P_U|\,|P_V| / \sqrt{|P_U|}$, and
   that whenever total weighted box mass satisfies $\sum_j |P_U j|\,|P_V j| \le C N (1 + \log N)^A$
   while every Type-II fiber has polynomial width $|P_U j| \ge N^{\theta_{\mathrm{diag}}}$
   ($\theta_{\mathrm{diag}} > 0$), the total diagonal budget is unconditionally
   $O(N^{1 - \theta_{\mathrm{diag}}/2} (\log N)^A) = o(\mathrm{twinSieveScale}\ C_2\ N)$.
4. **Prime-vs-Proper-Prime-Power Decomposition & Vaughan-Connected `TwinPrimeConjecture` Theorem
   (`sum_vonMangoldt_rough_eq_primes_add_primePowers`,
   `twinPrimeConjecture_of_vaughan_offDiag_progression_liouville`)**:
   Separates genuine primes ($\Lambda(p) = \log p$) from proper prime powers on `Ioc D N` and
   discharges the multi-box diagonal budget unconditionally inside the `TwinPrimeConjecture`
   reduction.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Exact Four-Term Vaughan Identity in `ArithmeticFunction ℝ` -/

/-- Truncates an `ArithmeticFunction ℝ` to arguments `n ≤ R` (`0` for `n > R` and at `n = 0`). -/
def truncArith (R : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ R then f n else 0
  map_zero' := by simp [f.map_zero]

@[simp]
lemma truncArith_apply_of_le {R n : ℕ} (h : n ≤ R) (f : ArithmeticFunction ℝ) :
    truncArith R f n = f n := by
  change (if n ≤ R then f n else 0) = f n
  simp [h]

@[simp]
lemma truncArith_apply_of_gt {R n : ℕ} (h : R < n) (f : ArithmeticFunction ℝ) :
    truncArith R f n = 0 := by
  change (if n ≤ R then f n else 0) = 0
  have hnot : ¬ (n ≤ R) := by omega
  simp [hnot]

/-- Type-I Dirichlet convolution weight `- (Λ_{≤ U₀} * μ_{≤ V₀})`, supported on `1 ≤ d ≤ U₀ * V₀`. -/
noncomputable def vaughanTypeICoeff (U₀ V₀ : ℕ) : ArithmeticFunction ℝ :=
  -(truncArith U₀ ArithmeticFunction.vonMangoldt *
    truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ))

/-- Type-II left factor `((μ - μ_{≤ V₀}) * ζ)`, vanishing for all `u ≤ V₀`. -/
noncomputable def vaughanAlpha (V₀ : ℕ) : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
    truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

/-- Type-II right factor `(Λ - Λ_{≤ U₀})`, vanishing for all `v ≤ U₀`. -/
noncomputable def vaughanBeta (U₀ : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.vonMangoldt - truncArith U₀ ArithmeticFunction.vonMangoldt

/-- **Vaughan's Exact Four-Term Identity in `ArithmeticFunction ℝ`**:
In the Dirichlet convolution ring `ArithmeticFunction ℝ`, for all cutoffs `U₀, V₀ : ℕ`,
`Λ = Λ_{≤ U₀} + vaughanTypeICoeff U₀ V₀ * ζ + μ_{≤ V₀} * log + vaughanAlpha V₀ * vaughanBeta U₀`. -/
theorem vonMangoldt_eq_vaughan_four_terms (U₀ V₀ : ℕ) :
    ArithmeticFunction.vonMangoldt =
      truncArith U₀ ArithmeticFunction.vonMangoldt +
        vaughanTypeICoeff U₀ V₀ * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
        truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log +
        vaughanAlpha V₀ * vaughanBeta U₀ := by
  unfold vaughanTypeICoeff vaughanAlpha vaughanBeta
  set vM := ArithmeticFunction.vonMangoldt
  set vMU := truncArith U₀ ArithmeticFunction.vonMangoldt
  set μR := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  set μV := truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  set ζR := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hμζ : μR * ζR = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hvMζ : vM * ζR = ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  calc
    vM = vMU - (vMU * μV) * ζR + μV * (vM * ζR) + (μR * ζR - μV * ζR) * (vM - vMU) := by
      rw [hμζ]; ring
    _ = vMU + -(vMU * μV) * ζR + μV * ArithmeticFunction.log +
          ((μR - μV) * ζR) * (vM - vMU) := by
      rw [hvMζ]; ring

/-- For `n > U₀`, the short term `Λ_{≤ U₀}(n)` vanishes, leaving only Type-I progressions and the
Type-II bilinear convolution `(vaughanAlpha V₀ * vaughanBeta U₀) n`. -/
theorem vonMangoldt_eq_typeI_add_typeII_of_gt {U₀ V₀ n : ℕ} (hn : U₀ < n) :
    ArithmeticFunction.vonMangoldt n =
      (vaughanTypeICoeff U₀ V₀ * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
        (truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log) n +
        (vaughanAlpha V₀ * vaughanBeta U₀) n := by
  have hid := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (vonMangoldt_eq_vaughan_four_terms U₀ V₀)
  simp only [ArithmeticFunction.add_apply] at hid
  rw [truncArith_apply_of_gt hn] at hid
  linarith

/-- **Type-I Modulus Cutoff**: `vaughanTypeICoeff U₀ V₀ d = 0` whenever `d > U₀ * V₀`. -/
theorem vaughanTypeICoeff_eq_zero_of_gt_mul {U₀ V₀ d : ℕ} (hd : U₀ * V₀ < d) :
    vaughanTypeICoeff U₀ V₀ d = 0 := by
  unfold vaughanTypeICoeff
  rw [ArithmeticFunction.neg_apply, ArithmeticFunction.mul_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hprod : p.1 * p.2 = d := Nat.mem_divisorsAntidiagonal.mp hp |>.1
  by_cases h1 : p.1 ≤ U₀
  · have h2 : V₀ < p.2 := by
      by_contra hle2
      push Not at hle2
      have := Nat.mul_le_mul h1 hle2
      omega
    rw [truncArith_apply_of_gt h2, mul_zero]
  · push Not at h1
    rw [truncArith_apply_of_gt h1, zero_mul]

/-- **Type-II Left Support Lower Cutoff**: `vaughanAlpha V₀ u = 0` for every `u ≤ V₀`. -/
theorem vaughanAlpha_eq_zero_of_le {V₀ u : ℕ} (hu : u ≤ V₀) :
    vaughanAlpha V₀ u = 0 := by
  by_cases hu0 : u = 0
  · subst hu0; exact (vaughanAlpha V₀).map_zero
  · unfold vaughanAlpha
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hprod, hne0⟩
    have hp1_le_u : p.1 ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) ⟨p.2, hprod.symm⟩
    have hp1_le_V0 : p.1 ≤ V₀ := hp1_le_u.trans hu
    simp [sub_eq_add_neg, truncArith_apply_of_le hp1_le_V0]

/-- **Type-II Right Support Lower Cutoff**: `vaughanBeta U₀ v = 0` for every `v ≤ U₀`. -/
theorem vaughanBeta_eq_zero_of_le {U₀ v : ℕ} (hv : v ≤ U₀) :
    vaughanBeta U₀ v = 0 := by
  unfold vaughanBeta
  simp [sub_eq_add_neg, truncArith_apply_of_le hv]

/-- **Strict Type-II Bilinear Box Restriction**:
For every `n : ℕ`, `(vaughanAlpha V₀ * vaughanBeta U₀) n` sums exclusively over divisor pairs
`(u, v) ∈ n.divisorsAntidiagonal` with `V₀ < u` and `U₀ < v`. -/
theorem vaughanTypeII_apply_eq_strict_box (U₀ V₀ n : ℕ) :
    (vaughanAlpha V₀ * vaughanBeta U₀) n =
      ∑ p ∈ n.divisorsAntidiagonal.filter (fun p => V₀ < p.1 ∧ U₀ < p.2),
        vaughanAlpha V₀ p.1 * vaughanBeta U₀ p.2 := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : V₀ < p.1 ∧ U₀ < p.2
  · simp [h]
  · rw [(ite_eq_right_of_eq_false _ _ (eq_false h))]
    by_cases h1 : V₀ < p.1
    · have h2 : p.2 ≤ U₀ := by omega
      rw [vaughanBeta_eq_zero_of_le h2, mul_zero]
    · have h1' : p.1 ≤ V₀ := by omega
      rw [vaughanAlpha_eq_zero_of_le h1', zero_mul]

/-! ### Part 2: Odd-Modulus Multiplicative Sifting into Bare `λ(u v + 2)` Fibers -/

/-- Whenever an odd integer `e` divides `u * v + 2`, `u` is automatically coprime to `e`. -/
theorem coprime_of_odd_dvd_mul_add_two {e u v : ℕ} (hodd : e % 2 = 1)
    (hdvd : e ∣ u * v + 2) :
    Nat.Coprime u e := by
  rw [Nat.Coprime]
  let g := Nat.gcd u e
  have hgu : g ∣ u := Nat.gcd_dvd_left u e
  have hge : g ∣ e := Nat.gcd_dvd_right u e
  have hguv : g ∣ u * v := dvd_mul_of_dvd_left hgu v
  have hg_sum : g ∣ u * v + 2 := dvd_trans hge hdvd
  have hg2 : g ∣ 2 := (Nat.dvd_add_right hguv).mp hg_sum
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro hg0
    have he0 : e = 0 := Nat.eq_zero_of_zero_dvd (hg0 ▸ hge)
    omega)
  by_contra hne1
  have hg_eq2 : g = 2 := by omega
  have h2e : 2 ∣ e := hg_eq2 ▸ hge
  omega

/-- Unique partner residue `b ≡ -2 * a⁻¹ (mod e)` (`b < e`) solving `a * b + 2 ≡ 0 (mod e)`. -/
def partnerModTwo (e a : ℕ) : ℕ :=
  if h : 1 ≤ e ∧ Nat.Coprime a e then
    letI : NeZero e := ⟨by omega⟩
    (((↑(ZMod.unitOfCoprime a h.2)⁻¹ : ZMod e) * (-2 : ZMod e))).val
  else 0

lemma partnerModTwo_lt {e a : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime a e) :
    partnerModTwo e a < e := by
  unfold partnerModTwo
  split_ifs with h
  · exact @ZMod.val_lt e ⟨by omega⟩ _
  · exact absurd ⟨he, hcop⟩ h

/-- **Exact Multiplicative Splitting of `e ∣ u * v + 2` on Coprime Residue Classes**:
For any `e ≥ 1` and `a` coprime to `e`, if `u % e = a % e`, then
`e ∣ u * v + 2 ↔ v % e = partnerModTwo e a`. -/
theorem dvd_mul_add_two_iff_partnerModTwo {e a u : ℕ} (v : ℕ)
    (he : 1 ≤ e) (hcop : Nat.Coprime a e) (hu : u % e = a % e) :
    e ∣ u * v + 2 ↔ v % e = partnerModTwo e a := by
  have : NeZero e := ⟨by omega⟩
  unfold partnerModTwo
  split_ifs with h
  · rw [← ZMod.natCast_eq_zero_iff]
    let ua : (ZMod e)ˣ := ZMod.unitOfCoprime a h.2
    have hua : (ua : ZMod e) = (a : ZMod e) := ZMod.coe_unitOfCoprime a h.2
    have hu_zmod : (u : ZMod e) = (a : ZMod e) := by
      apply ZMod.val_injective e
      rw [ZMod.val_natCast, ZMod.val_natCast, hu]
    have hcast : ((u * v + 2 : ℕ) : ZMod e) = (ua : ZMod e) * (v : ZMod e) + 2 := by
      push_cast
      rw [hu_zmod, hua]
    rw [hcast]
    constructor
    · intro hz
      have hv_eq : (v : ZMod e) = (↑ua⁻¹ : ZMod e) * (-2 : ZMod e) := by
        calc
          (v : ZMod e) = (↑ua⁻¹ : ZMod e) * ((ua : ZMod e) * (v : ZMod e)) := by
            rw [← mul_assoc]; simp
          _ = (↑ua⁻¹ : ZMod e) * (-2 : ZMod e) := by
            congr 1; linear_combination hz
      have hval := congrArg ZMod.val hv_eq
      rwa [ZMod.val_natCast] at hval
    · intro hv_mod
      have hv_eq : (v : ZMod e) = (↑ua⁻¹ : ZMod e) * (-2 : ZMod e) := by
        apply ZMod.val_injective e
        rwa [ZMod.val_natCast]
      rw [hv_eq, ← mul_assoc]
      simp
  · exact absurd ⟨he, hcop⟩ h

/-- Unit residue classes `a ∈ [0, e)` coprime to `e`. -/
def unitResiduesMod (e : ℕ) : Finset ℕ :=
  (Finset.range e).filter (fun a => Nat.Coprime a e)

/-- Residue fiber `{x ∈ S | x % e = r}` of a finite support `S`. -/
def residueFiber (S : Finset ℕ) (e r : ℕ) : Finset ℕ :=
  S.filter (fun x => x % e = r)

/-- **Exact Odd-Modulus Sifted Bilinear Fiber Decomposition (Zero Error)**:
For every odd modulus `e` (`e % 2 = 1`), the coupled congruence indicator `1_{e ∣ u * v + 2}` inside
any bilinear sum factors **identically** into `φ(e)` unmodulated `bilinearCorrelation` boxes on
`residueFiber U e a × residueFiber V e (partnerModTwo e a)`. -/
theorem sum_oddModulus_sifted_bilinear_eq_fibers
    {e : ℕ} (hodd : e % 2 = 1) (U V : Finset ℕ) (α β f : ℕ → ℝ) :
    (∑ u ∈ U, ∑ v ∈ V,
      α u * β v * (if e ∣ u * v + 2 then (1 : ℝ) else 0) * f (u * v)) =
      ∑ a ∈ unitResiduesMod e,
        bilinearCorrelation (residueFiber U e a) (residueFiber V e (partnerModTwo e a))
          α β f := by
  have he : 1 ≤ e := by omega
  have he0 : 0 < e := he
  -- Swap the outer `a` sum to match each `u ∈ U` with its unique residue `a = u % e` when coprime:
  symm
  unfold bilinearCorrelation residueFiber
  calc
    (∑ a ∈ unitResiduesMod e,
        ∑ u ∈ U.filter (fun x => x % e = a),
          ∑ v ∈ V.filter (fun y => y % e = partnerModTwo e a),
            α u * β v * f (u * v))
        = ∑ u ∈ U, ∑ a ∈ unitResiduesMod e,
            if u % e = a then
              ∑ v ∈ V.filter (fun y => y % e = partnerModTwo e a),
                α u * β v * f (u * v)
            else 0 := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
    _ = ∑ u ∈ U, ∑ v ∈ V,
          α u * β v * (if e ∣ u * v + 2 then (1 : ℝ) else 0) * f (u * v) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hcop : Nat.Coprime u e
          · have ha_mem : u % e ∈ unitResiduesMod e := by
              unfold unitResiduesMod
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u he0), ?_⟩
              rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
              exact hcop
            rw [Finset.sum_eq_single (u % e)]
            · simp only [↓reduceIte]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hcop_mod : Nat.Coprime (u % e) e := (Finset.mem_filter.mp ha_mem).2
              have hu_mod : u % e = (u % e) % e :=
                (Nat.mod_eq_of_lt (Nat.mod_lt u he0)).symm
              have hiff := dvd_mul_add_two_iff_partnerModTwo v he hcop_mod hu_mod
              by_cases hdvd : e ∣ u * v + 2
              · have hm := hiff.mp hdvd
                simp [hm, hdvd]
              · have hnm : ¬ (v % e = partnerModTwo e (u % e)) :=
                  fun hm => hdvd (hiff.mpr hm)
                simp [hnm, hdvd]
            · intro a _ ha_ne
              exact ite_eq_right_of_eq_false _ _ (eq_false ha_ne.symm)
            · intro hnot; exact absurd ha_mem hnot
          · have hzeroL : (∑ a ∈ unitResiduesMod e,
                if u % e = a then
                  ∑ v ∈ V.filter (fun y => y % e = partnerModTwo e a),
                    α u * β v * f (u * v)
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun a ha => ?_
              have hne : u % e ≠ a := by
                intro heq
                have hcop_a : Nat.Coprime a e := (Finset.mem_filter.mp ha).2
                rw [← heq, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm] at hcop_a
                exact hcop hcop_a
              exact ite_eq_right_of_eq_false _ _ (eq_false hne)
            rw [hzeroL]
            symm
            refine Finset.sum_eq_zero fun v _ => ?_
            have hndvd : ¬ (e ∣ u * v + 2) :=
              fun hdvd => hcop (coprime_of_odd_dvd_mul_add_two hodd hdvd)
            simp [hndvd]

/-- General linear sifting weight `∑_{e ∈ E_supp, e ∣ m} ρ(e)` supported on odd moduli `E_supp`. -/
def oddSieveWeight (E_supp : Finset ℕ) (ρ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ e ∈ E_supp, if e ∣ m then ρ e else 0

/-- **Full Sieve-Weighted Type-II Bilinear Expansion into Bare Shifted-Liouville Boxes**:
For any odd modulus support `E_supp` (`∀ e ∈ E_supp, e % 2 = 1`) and sieve weights `ρ : ℕ → ℝ`,
the sifted Type-II bilinear sum of `oddSieveWeight E_supp ρ (u * v + 2) * λ(u * v + 2)` expands
identically into a weighted sum of bare `bilinearCorrelation` boxes of `λ(u * v + 2)`. -/
theorem sum_sieveWeight_bilinear_eq_bare_fibers
    (E_supp : Finset ℕ) (hodd : ∀ e ∈ E_supp, e % 2 = 1) (ρ : ℕ → ℝ)
    (U V : Finset ℕ) (α β : ℕ → ℝ) :
    (∑ u ∈ U, ∑ v ∈ V,
      α u * β v * oddSieveWeight E_supp ρ (u * v + 2) *
        (liouvilleSign (u * v + 2) : ℝ)) =
      ∑ e ∈ E_supp, ρ e *
        ∑ a ∈ unitResiduesMod e,
          bilinearCorrelation (residueFiber U e a) (residueFiber V e (partnerModTwo e a))
            α β (fun n => (liouvilleSign (n + 2) : ℝ)) := by
  unfold oddSieveWeight
  calc
    (∑ u ∈ U, ∑ v ∈ V,
        α u * β v * (∑ e ∈ E_supp, if e ∣ u * v + 2 then ρ e else 0) *
          (liouvilleSign (u * v + 2) : ℝ))
        = ∑ u ∈ U, ∑ v ∈ V, ∑ e ∈ E_supp,
            ρ e * (α u * β v * (if e ∣ u * v + 2 then (1 : ℝ) else 0) *
              (liouvilleSign (u * v + 2) : ℝ)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hd : e ∣ u * v + 2
          · simp [hd]; ring
          · simp [hd]
    _ = ∑ e ∈ E_supp, ρ e *
          (∑ u ∈ U, ∑ v ∈ V,
            α u * β v * (if e ∣ u * v + 2 then (1 : ℝ) else 0) *
              (liouvilleSign (u * v + 2) : ℝ)) := by
          conv_lhs =>
            arg 2; ext u
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ e ∈ E_supp, ρ e *
          ∑ a ∈ unitResiduesMod e,
            bilinearCorrelation (residueFiber U e a) (residueFiber V e (partnerModTwo e a))
              α β (fun n => (liouvilleSign (n + 2) : ℝ)) := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [sum_oddModulus_sifted_bilinear_eq_fibers (hodd e he) U V α β
            (fun n => (liouvilleSign (n + 2) : ℝ))]

/-! ### Part 3: Cauchy–Schwarz Diagonal Floor & Polynomial-Width Diagonal Budget -/

/-- **Exact Cauchy–Schwarz Diagonal Floor**:
Even at maximal off-diagonal cancellation `η = 1` (and for every `η ≤ 1`), the bilinear dispersion
factor `√(1 - η (1 - 1 / |P_U|))` is bounded below by the diagonal floor `1 / √|P_U|`. -/
theorem one_div_sqrt_card_le_savingFactor {M : ℝ} (hM : 1 ≤ M) {η : ℝ} (hη1 : η ≤ 1) :
    1 / Real.sqrt M ≤ Real.sqrt (1 - η * (1 - 1 / M)) := by
  have hM_pos : 0 < M := by linarith
  have h1m_nn : 0 ≤ 1 - 1 / M := by
    have : 1 / M ≤ 1 := (div_le_one hM_pos).mpr hM
    linarith
  have hle : 1 / M ≤ 1 - η * (1 - 1 / M) := by
    have hm := mul_le_mul_of_nonneg_right hη1 h1m_nn
    linarith
  rw [one_div, ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (by simpa [one_div] using hle)

/-- **Subadditive Off-Diagonal + Diagonal Split of the Bilinear Saving Factor**:
For `1 ≤ M` and `0 ≤ η ≤ 1`,
`√(1 - η (1 - 1 / M)) ≤ √(1 - η) + 1 / √M`. -/
theorem savingFactor_le_sqrt_offDiag_add_inv_sqrt {M : ℝ} (hM : 1 ≤ M)
    {η : ℝ} (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Real.sqrt (1 - η * (1 - 1 / M)) ≤ Real.sqrt (1 - η) + 1 / Real.sqrt M := by
  have hM_pos : 0 < M := by linarith
  have h1_le : 1 - η * (1 - 1 / M) ≤ (1 - η) + 1 / M := by
    have hdiv_pos : 0 ≤ 1 / M := by positivity
    have : η * (1 / M) ≤ 1 * (1 / M) := mul_le_mul_of_nonneg_right hη1 hdiv_pos
    linarith
  have hA_nn : 0 ≤ 1 - η := by linarith
  have hB_nn : 0 ≤ 1 / M := by positivity
  have hsubadd : Real.sqrt ((1 - η) + 1 / M) ≤ Real.sqrt (1 - η) + Real.sqrt (1 / M) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    have hsqA : (Real.sqrt (1 - η)) ^ 2 = 1 - η := Real.sq_sqrt hA_nn
    have hsqB : (Real.sqrt (1 / M)) ^ 2 = 1 / M := Real.sq_sqrt hB_nn
    have hprod_nn : 0 ≤ 2 * Real.sqrt (1 - η) * Real.sqrt (1 / M) := by positivity
    nlinarith
  have hinv_sqrt : Real.sqrt (1 / M) = 1 / Real.sqrt M := by
    rw [one_div, Real.sqrt_inv, ← one_div]
  rw [← hinv_sqrt]
  exact (Real.sqrt_le_sqrt h1_le).trans hsubadd

/-- **Uniform Lower-Width Multi-Box Diagonal Budget Bound**:
Whenever every box `j ∈ J` has width `U_min ≤ (P_U j).card` (`0 < U_min`), the total diagonal
Cauchy–Schwarz budget satisfies
`∑_{j ∈ J} (|P_U j| * |P_V j|) / √|P_U j| ≤ (∑_{j ∈ J} |P_U j| * |P_V j|) / √U_min`. -/
theorem multiBox_diagonal_budget_le
    (J : Finset ℕ) (P_U P_V : ℕ → Finset ℕ) {U_min : ℝ} (hU_pos : 0 < U_min)
    (hwidth : ∀ j ∈ J, U_min ≤ ((P_U j).card : ℝ)) :
    (∑ j ∈ J, (((P_U j).card : ℝ) * ((P_V j).card : ℝ)) /
        Real.sqrt ((P_U j).card : ℝ)) ≤
      (∑ j ∈ J, ((P_U j).card : ℝ) * ((P_V j).card : ℝ)) / Real.sqrt U_min := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  have hsq_le : Real.sqrt U_min ≤ Real.sqrt ((P_U j).card : ℝ) :=
    Real.sqrt_le_sqrt (hwidth j hj)
  have hsq_pos : 0 < Real.sqrt U_min := Real.sqrt_pos.mpr hU_pos
  exact div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_le

/-- **Asymptotic Vanishing of Multi-Box Diagonal Budget Relative to `twinSieveScale C₂ N`**:
Whenever total weighted box mass satisfies
`∑_{j ∈ J N} |P_U N j| * |P_V N j| ≤ C_mass * N * (1 + log N)^A` (`C_mass ≥ 0`, arbitrary log power
`A : ℕ` absorbing Vaughan divisor multiplicities, dyadic boxes, and sieve weights) while every
Type-II fiber has polynomial width `N^{θ_diag} ≤ |P_U N j|` (`θ_diag > 0`), the total diagonal
contribution is strictly below `ε * twinSieveScale C₂ N` for all sufficiently large `N`. -/
theorem multiBox_diagonal_eventually_lt_twinSieveScale
    {C₂ C_mass θ_diag ε : ℝ} (hC₂ : 0 < C₂) (hCm : 0 ≤ C_mass)
    (hθ : 0 < θ_diag) (hε : 0 < ε) (A : ℕ)
    (J : ℕ → Finset ℕ) (P_U P_V : ℕ → ℕ → Finset ℕ)
    (hmass : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ j ∈ J N, ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) ≤
        C_mass * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
    (hwidth : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ j ∈ J N, (N : ℝ) ^ θ_diag ≤ ((P_U N j).card : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∑ j ∈ J N, (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
          Real.sqrt ((P_U N j).card : ℝ)) <
        ε * twinSieveScale C₂ N := by
  let η : ℝ := θ_diag / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let δ : ℝ := min 1 (η / ((A + 3 : ℕ) : ℝ))
  have hA3_pos : (0 : ℝ) < ((A + 3 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη_pos hA3_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hA2_δ : ((A + 2 : ℕ) : ℝ) * δ ≤ η := by
    have hle : δ ≤ η / ((A + 3 : ℕ) : ℝ) := min_le_right _ _
    calc
      ((A + 2 : ℕ) : ℝ) * δ
          ≤ ((A + 2 : ℕ) : ℝ) * (η / ((A + 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ ≤ ((A + 3 : ℕ) : ℝ) * (η / ((A + 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show A + 2 ≤ A + 3 by omega)) (by positivity)
      _ = η := mul_div_cancel₀ η (ne_of_gt hA3_pos)
  let K : ℝ := (C_mass + 1) * (2 / δ) ^ (A + 2)
  have hK_pos : 0 < K := by positivity
  let target : ℝ := 2 * C₂ * ε
  have htarget_pos : 0 < target := by positivity
  let X₀ : ℝ := max (Real.exp 1) ((K / target) ^ (1 / η))
  let N₀ : ℕ := max 3 (⌊X₀⌋₊ + 1)
  have hN0_ev : ∀ᶠ N : ℕ in Filter.atTop, N₀ ≤ N :=
    Filter.eventually_atTop.mpr ⟨N₀, fun _ h => h⟩
  refine ((hmass.and hwidth).and hN0_ev).mono fun N ⟨⟨hmN, hwN⟩, hN_ge⟩ => ?_
  have hN_gt_X0 : X₀ < (N : ℝ) := by
    have h1 : ⌊X₀⌋₊ + 1 ≤ N := (le_max_right 3 _).trans hN_ge
    have h2 : X₀ < ((⌊X₀⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one X₀
    exact h2.trans_le (by exact_mod_cast h1)
  have hN_gt_e : Real.exp 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt_X0
  have hN1_r : (1 : ℝ) < (N : ℝ) :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans hN_gt_e
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1_r
  have hlog2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  have hUmin_pos : 0 < (N : ℝ) ^ θ_diag := Real.rpow_pos_of_pos hN_pos θ_diag
  have hsqrt_Umin : Real.sqrt ((N : ℝ) ^ θ_diag) = (N : ℝ) ^ (θ_diag / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
    congr 1; ring
  have hdiag_le1 :
      (∑ j ∈ J N, (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
          Real.sqrt ((P_U N j).card : ℝ)) ≤
        (C_mass * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) / (N : ℝ) ^ (θ_diag / 2) := by
    calc
      (∑ j ∈ J N, (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
          Real.sqrt ((P_U N j).card : ℝ))
          ≤ (∑ j ∈ J N, ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
              Real.sqrt ((N : ℝ) ^ θ_diag) :=
            multiBox_diagonal_budget_le (J N) (P_U N) (P_V N) hUmin_pos hwN
      _ = (∑ j ∈ J N, ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
            (N : ℝ) ^ (θ_diag / 2) := by rw [hsqrt_Umin]
      _ ≤ (C_mass * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) / (N : ℝ) ^ (θ_diag / 2) :=
            div_le_div_of_nonneg_right hmN (Real.rpow_nonneg hN_pos.le _)
  -- Elementary bound 1 + log N ≤ (2 / δ) * N^δ:
  have h1log_le : 1 + Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ δ := by
    have hexp := Real.add_one_le_exp (δ * Real.log (N : ℝ))
    have hrpow_eq : Real.exp (δ * Real.log (N : ℝ)) = (N : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hrpow_eq] at hexp
    have hlog_le : Real.log (N : ℝ) ≤ (1 / δ) * (N : ℝ) ^ δ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ_pos]; linarith
    have h1_le : (1 : ℝ) ≤ (1 / δ) * (N : ℝ) ^ δ := by
      have h1a : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_le1
      have h1b : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1_r.le hδ_pos.le
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 / δ) * (N : ℝ) ^ δ := mul_le_mul h1a h1b zero_le_one (by positivity)
    have hsum2 : (1 / δ) * (N : ℝ) ^ δ + (1 / δ) * (N : ℝ) ^ δ =
        (2 / δ) * (N : ℝ) ^ δ := by ring
    linarith
  have hlog_pow : (1 + Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2 ≤
      (2 / δ) ^ (A + 2) * (N : ℝ) ^ (((A + 2 : ℕ) : ℝ) * δ) := by
    have hl2 : (Real.log (N : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le (by linarith) 2
    calc
      (1 + Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2
          ≤ (1 + Real.log (N : ℝ)) ^ A * (1 + Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = (1 + Real.log (N : ℝ)) ^ (A + 2) := by rw [← pow_add]
      _ ≤ ((2 / δ) * (N : ℝ) ^ δ) ^ (A + 2) :=
            pow_le_pow_left₀ (by positivity) h1log_le (A + 2)
      _ = (2 / δ) ^ (A + 2) * ((N : ℝ) ^ δ) ^ (A + 2) := mul_pow _ _ _
      _ = (2 / δ) ^ (A + 2) * (N : ℝ) ^ (((A + 2 : ℕ) : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ δ) (A + 2),
              ← Real.rpow_mul hN_pos.le, mul_comm δ]
  unfold twinSieveScale
  rw [mul_div_assoc', lt_div_iff₀ hlog2_pos]
  have hrpow_div : (N : ℝ) / (N : ℝ) ^ (θ_diag / 2) = (N : ℝ) ^ (1 - θ_diag / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hN_pos]
  have hexp_le : (1 - θ_diag / 2) + ((A + 2 : ℕ) : ℝ) * δ ≤ 1 - η := by
    have hη_def : η = θ_diag / 4 := rfl
    linarith [hA2_δ, hη_def]
  have hrpow_le : (N : ℝ) ^ (1 - θ_diag / 2) * (N : ℝ) ^ (((A + 2 : ℕ) : ℝ) * δ) ≤
      (N : ℝ) ^ (1 - η) := by
    rw [← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1_r.le hexp_le
  have hstep1 :
      (∑ j ∈ J N, (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
          Real.sqrt ((P_U N j).card : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
        C_mass * (2 / δ) ^ (A + 2) * (N : ℝ) ^ (1 - η) := by
    calc
      (∑ j ∈ J N, (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
          Real.sqrt ((P_U N j).card : ℝ)) * (Real.log (N : ℝ)) ^ 2
          ≤ ((C_mass * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) / (N : ℝ) ^ (θ_diag / 2)) *
              (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hdiag_le1 hlog2_pos.le
      _ = C_mass * ((N : ℝ) / (N : ℝ) ^ (θ_diag / 2)) *
            ((1 + Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2) := by ring
      _ = C_mass * (N : ℝ) ^ (1 - θ_diag / 2) *
            ((1 + Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2) := by rw [hrpow_div]
      _ ≤ C_mass * (N : ℝ) ^ (1 - θ_diag / 2) *
            ((2 / δ) ^ (A + 2) * (N : ℝ) ^ (((A + 2 : ℕ) : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_left hlog_pow
              (mul_nonneg hCm (Real.rpow_nonneg hN_pos.le _))
      _ = (C_mass * (2 / δ) ^ (A + 2)) *
            ((N : ℝ) ^ (1 - θ_diag / 2) * (N : ℝ) ^ (((A + 2 : ℕ) : ℝ) * δ)) := by ring
      _ ≤ (C_mass * (2 / δ) ^ (A + 2)) * (N : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = C_mass * (2 / δ) ^ (A + 2) * (N : ℝ) ^ (1 - η) := by ring
  have hstep2 : C_mass * (2 / δ) ^ (A + 2) * (N : ℝ) ^ (1 - η) <
      K * (N : ℝ) ^ (1 - η) := by
    dsimp [K]
    have hpow_pos : 0 < (2 / δ) ^ (A + 2) * (N : ℝ) ^ (1 - η) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hN_pos _)
    nlinarith
  have hN_gt_K : (K / target) ^ (1 / η) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt_X0
  have hKdiv_lt : K / target < (N : ℝ) ^ η := by
    have hKdiv_pos : 0 < K / target := div_pos hK_pos htarget_pos
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg hKdiv_pos.le _) hN_gt_K hη_pos
    rw [← Real.rpow_mul hKdiv_pos.le, one_div_mul_cancel (ne_of_gt hη_pos),
      Real.rpow_one] at hrp
    exact hrp
  have hstep3 : K * (N : ℝ) ^ (1 - η) < ε * (2 * C₂ * (N : ℝ)) := by
    have hK_lt : K < target * (N : ℝ) ^ η := by
      have := (div_lt_iff₀ htarget_pos).mp hKdiv_lt
      linarith
    have hr1 : 0 < (N : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hN_pos _
    calc
      K * (N : ℝ) ^ (1 - η) < (target * (N : ℝ) ^ η) * (N : ℝ) ^ (1 - η) :=
        mul_lt_mul_of_pos_right hK_lt hr1
      _ = target * ((N : ℝ) ^ η * (N : ℝ) ^ (1 - η)) := by ring
      _ = target * (N : ℝ) := by
        rw [← Real.rpow_add hN_pos, show η + (1 - η) = 1 by ring, Real.rpow_one]
      _ = ε * (2 * C₂ * (N : ℝ)) := by dsimp [target]; ring
  exact (hstep1.trans_lt hstep2).trans hstep3

/-! ### Part 4: Prime vs. Proper-Prime-Power Split & Diagonal-Discharged `TwinPrimeConjecture` -/

open Classical in
/-- **Exact Von Mangoldt Split on Rough Shifted Windows (`siftedTwinCandidates` + Prime Powers)**:
Separates the von Mangoldt–weighted shifted Liouville sum on `{n ∈ Ioc D N | IsRough z (n + 2)}`
into the `log p`-weighted prime sum over `siftedTwinCandidates z D N` plus the proper-prime-power
remainder `{n ∈ Ioc D N | ¬ Prime n ∧ IsRough z (n + 2)}`. -/
theorem sum_vonMangoldt_rough_eq_primes_add_primePowers
    (z D N : ℕ) :
    (∑ n ∈ (Finset.Ioc D N).filter (fun n => IsRough z (n + 2)),
        ArithmeticFunction.vonMangoldt n * (liouvilleSign (n + 2) : ℝ)) =
      (∑ p ∈ siftedTwinCandidates z D N,
        Real.log (p : ℝ) * (liouvilleSign (p + 2) : ℝ)) +
      (∑ n ∈ (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n ∧ IsRough z (n + 2)),
        ArithmeticFunction.vonMangoldt n * (liouvilleSign (n + 2) : ℝ)) := by
  classical
  let S := (Finset.Ioc D N).filter (fun n => IsRough z (n + 2))
  have hsplit := (Finset.sum_filter_add_sum_filter_not S Nat.Prime
    (fun n => ArithmeticFunction.vonMangoldt n * (liouvilleSign (n + 2) : ℝ))).symm
  have hP : S.filter Nat.Prime = siftedTwinCandidates z D N := by
    ext n
    simp only [S, siftedTwinCandidates, Finset.mem_filter]
    tauto
  have hNP : S.filter (fun n => ¬ Nat.Prime n) =
      (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n ∧ IsRough z (n + 2)) := by
    ext n
    simp only [S, Finset.mem_filter]
    tauto
  rw [hP, hNP] at hsplit
  rw [hsplit]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr]

/-- **Vaughan-Connected Multi-Box Progression Chowla Theorem for `TwinPrimeConjecture`
(with Diagonal Budget Discharged Unconditionally)**:
Improves `twinPrimeConjecture_of_sifted_multiBox_progression_liouville` by proving and discharging
the Cauchy–Schwarz diagonal budget `∑_{j ∈ J N} |P_U| |P_V| / √|P_U| < (1 / 1000) * twinSieveScale C₂ N`
**unconditionally inside the theorem** from polynomial Type-II fiber width `N^{θ_diag} ≤ |P_U N j|`
(`θ_diag > 0`) and polylogarithmic total box mass `∑ |P_U| |P_V| ≤ C_mass * N * (1 + log N)^A`, so
only the pure off-diagonal term `∑_{j ∈ J N} √(1 - η N) |P_U| |P_V|` enters the `(4 / 1000)` budget. -/
theorem twinPrimeConjecture_of_vaughan_offDiag_progression_liouville
    {C₂ C_mass θ_diag θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCm : 0 ≤ C_mass) (hθ_diag : 0 < θ_diag)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε : 0 ≤ ε) (hε_hi : ε ≤ 1 / 1000)
    (A : ℕ)
    (η : ℕ → ℝ) (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (J : ℕ → Finset ℕ) (P_U P_V : ℕ → ℕ → Finset ℕ)
    (α β : ℕ → ℕ → ℕ → ℝ)
    (E_disc E_switch E_vaughan : ℕ → ℝ)
    (hmass : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ j ∈ J N, ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) ≤
        C_mass * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
    (hwidth : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ j ∈ J N, (N : ℝ) ^ θ_diag ≤ ((P_U N j).card : ℝ))
    (hfreq : ∃ᶠ N in Filter.atTop,
      0 < η N ∧ η N ≤ 1 ∧
      1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      (∀ j ∈ J N, 2 ≤ (P_U N j).card ∧ 1 ≤ (P_V N j).card) ∧
      (∀ j ∈ J N, ∀ u ∈ P_U N j, 1 ≤ u ∧ |α N j u| ≤ 1) ∧
      (∀ j ∈ J N, ∀ v ∈ P_V N j, |β N j v| ≤ 1) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((z₀ N : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 (z₀ N), ∑ d₂ ∈ Finset.Icc 1 (z₀ N),
          lam N d₁ * lam N d₂ *
            (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ j ∈ J N, ∀ u₁ ∈ P_U N j, ∀ u₂ ∈ P_U N j, u₂ < u₁ →
        |∑ m ∈ linearizedProgression u₁ u₂ 2 (P_V N j),
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)| ≤
        (1 - η N) * ((P_V N j).card : ℝ)) ∧
      |((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, liouvilleSign (p + 2) : ℤ) : ℝ) -
        ∑ j ∈ J N,
          bilinearCorrelation (P_U N j) (P_V N j) (α N j) (β N j)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤ E_vaughan N ∧
      ((∑ j ∈ J N,
          Real.sqrt (1 - η N) *
            ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) +
        E_vaughan N + E_disc N + 2 * E_switch N) ≤
        (4 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hdiag_ev := multiBox_diagonal_eventually_lt_twinSieveScale
    hC₂ hCm hθ_diag (show (0 : ℝ) < 1 / 1000 by norm_num) A J P_U P_V hmass hwidth
  refine twinPrimeConjecture_of_sifted_multiBox_progression_liouville
    hC₂ hθ hε hε_hi η z₀ lam J P_U P_V α β E_disc E_switch E_vaughan ?_
  refine (hfreq.and_eventually hdiag_ev).mono fun N ⟨hN, hdiag_lt⟩ => ?_
  rcases hN with ⟨hη0, hη1, hz₀1, hlam1, hUV, hα, hβw, hS_lo, hT_selb, hprog, hdecomp, hoff_err⟩
  refine ⟨hη0, hη1, hz₀1, hlam1, hUV, hα, hβw, hS_lo, hT_selb, hprog, hdecomp, ?_⟩
  have hsplit_sum :
      (∑ j ∈ J N,
        Real.sqrt (1 - η N * (1 - 1 / ((P_U N j).card : ℝ))) *
          ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) ≤
      (∑ j ∈ J N,
        Real.sqrt (1 - η N) * ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) +
      (∑ j ∈ J N,
        (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
          Real.sqrt ((P_U N j).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hU1 : (1 : ℝ) ≤ ((P_U N j).card : ℝ) := by
      have := (hUV j hj).1
      exact_mod_cast (show 1 ≤ (P_U N j).card by omega)
    have hsf := savingFactor_le_sqrt_offDiag_add_inv_sqrt hU1 hη0.le hη1
    have hbox_nn : 0 ≤ ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsf hbox_nn
    calc
      Real.sqrt (1 - η N * (1 - 1 / ((P_U N j).card : ℝ))) *
          ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)
          = Real.sqrt (1 - η N * (1 - 1 / ((P_U N j).card : ℝ))) *
              (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) := by ring
      _ ≤ (Real.sqrt (1 - η N) + 1 / Real.sqrt ((P_U N j).card : ℝ)) *
            (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) := hmul
      _ = Real.sqrt (1 - η N) * ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ) +
            (((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) /
              Real.sqrt ((P_U N j).card : ℝ) := by ring
  linarith

end TruthMines.TwinPrimeParityBarrier
