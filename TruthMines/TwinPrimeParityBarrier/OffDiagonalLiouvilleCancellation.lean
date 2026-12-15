module

public import TruthMines.TwinPrimeParityBarrier.PascadiQuarterRoughBudget

/-!
# Complete Multiplicativity, Off-Diagonal Affine Linearization, and Density-Exact Progression DFT Bounds

In the Type-II bilinear dispersion framework (`BilinearSpectralCancellation.lean` &
`PascadiQuarterRoughBudget.lean`), breaking the parity barrier for `TwinPrimeConjecture` at one-quarter
roughness ($\beta = 27 / 100$) reduces to obtaining non-trivial cancellation in the off-diagonal
two-slope affine Liouville correlations
$$\sum_{v \in V} \lambda(u_1 v + 2)\,\lambda(u_2 v + 2) \qquad (u_1 \neq u_2).$$

This module proves four unconditional structural and spectral theorems advancing off-diagonal
shifted Liouville cancellation:

1. **Exact Additivity of `bigOmega`, Complete Multiplicativity of `liouvilleSign`, and Prime-Dilation
   Anti-Symmetry (`bigOmega_mul`, `liouvilleSign_mul`, `liouvilleSign_prime_mul`,
   `sum_liouvilleSign_disjoint_prime_dilation_eq_zero`)**:
   Proves $\Omega(a b) = \Omega(a) + \Omega(b)$ and $\lambda(a b) = \lambda(a)\lambda(b)$ for all
   nonzero $a, b \in \mathbb{N}$, $\lambda(q m) = -\lambda(m)$ for every prime $q$, and exact
   zero-sum parity cancellation $\sum_{m \in S \cup q S} \lambda(m) = 0$ on every disjoint
   prime-dilated pair (e.g. $S = (N, 2N]$ and $q \ge 2$).
2. **Off-Diagonal Affine-to-Progression Linearization (`offDiag_affine_liouville_eq_progression_shift`,
   `sum_offDiag_affine_liouville_eq_progression_shift`)**:
   Eliminates the two distinct slopes $(u_1, u_2)$ ($1 \le u_2 \le u_1$) unconditionally:
   $$\lambda(u_1 v + h)\,\lambda(u_2 v + h)
     = \lambda(u_1)\,\lambda(u_2)\,\lambda(m)\,\lambda\bigl(m + h(u_1 - u_2)\bigr)$$
   for $m = u_1 u_2 v + h u_2 \equiv h u_2 \pmod{u_1 u_2}$, reducing the two-slope correlation
   $\sum_{v \in V} \lambda(u_1 v + h)\lambda(u_2 v + h)$ identically to a single-variable fixed-shift
   Chowla correlation along an arithmetic progression of modulus $u_1 u_2$.
3. **Zero-Dilution-Loss Dual-Fiber `ZMod (d * Q)` Progression DFT Bound
   (`norm_zmodDualFiberShiftedCorrelation_sub_majorArc_le`)**:
   Restricting *both* signals on `ZMod (d * Q)` to their respective residue fibers
   $x \equiv r \pmod d$ and $y \equiv r + \Delta \pmod d$ preserves the progression correlation
   $\sum_{q < Q} f(d q + r)\overline{b(d q + r + \Delta)}$ identically while bounding both $L^2$
   energies by $Q$ rather than $d Q$, eliminating the $\sqrt{d}$ progression-dilution loss in
   `norm_zmodShiftedCorrelation_sub_majorArc_le`.
4. **End-to-End Connected Linearized Progression Chowla Reduction for `TwinPrimeConjecture`
   (`twinPrimeConjecture_of_linearized_progression_liouville_saving`)**:
   Connects the linearized single-variable progression correlation directly to
   `twinPrimeConjecture_of_connected_switchedSelberg_and_offDiagBilinear` at $\beta = 27 / 100$
   for all $\theta_{\mathrm{switch}} - \varepsilon \ge 54 / 100$.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ComplexConjugate

/-! ### Part 1: Complete Multiplicativity of `liouvilleSign` & Prime-Dilation Cancellation -/

/-- Exact additivity of `bigOmega` ($\Omega(a b) = \Omega(a) + \Omega(b)$) on nonzero naturals. -/
theorem bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  exact (Nat.perm_primeFactorsList_mul ha hb).length_eq.trans List.length_append

/-- **Complete Multiplicativity of `liouvilleSign`**:
For all nonzero `a, b : ℕ`, `liouvilleSign (a * b) = liouvilleSign a * liouvilleSign b`. -/
theorem liouvilleSign_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouvilleSign (a * b) = liouvilleSign a * liouvilleSign b := by
  unfold liouvilleSign
  rw [bigOmega_mul ha hb, pow_add]

lemma liouvilleSign_prime {q : ℕ} (hq : Nat.Prime q) : liouvilleSign q = -1 := by
  unfold liouvilleSign bigOmega
  rw [Nat.primeFactorsList_prime hq]
  rfl

/-- **Prime-Dilation Anti-Symmetry**:
Multiplying any nonzero integer `m` by a prime `q` flips `liouvilleSign` identically. -/
theorem liouvilleSign_prime_mul {q m : ℕ} (hq : Nat.Prime q) (hm : m ≠ 0) :
    liouvilleSign (q * m) = -liouvilleSign m := by
  rw [liouvilleSign_mul hq.ne_zero hm, liouvilleSign_prime hq, neg_one_mul]

lemma liouvilleSign_sq (m : ℕ) : liouvilleSign m * liouvilleSign m = 1 := by
  unfold liouvilleSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **Exact Dyadic / Disjoint Prime-Dilation Parity Cancellation**:
On any finite set `S` of nonzero integers disjoint from its prime dilation `q · S` (such as
`S = Finset.Ioc N (2 * N)` for any prime `q ≥ 2` and `N ≥ 1`), the Liouville sum over `S ∪ q · S`
vanishes identically. -/
theorem sum_liouvilleSign_disjoint_prime_dilation_eq_zero
    {q : ℕ} (hq : Nat.Prime q) (S : Finset ℕ) (h0 : ∀ m ∈ S, m ≠ 0)
    (hdisj : Disjoint S (S.image (fun m => q * m))) :
    (∑ m ∈ S ∪ S.image (fun m => q * m), liouvilleSign m) = 0 := by
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hq.pos hab)]
  have hneg : (∑ m ∈ S, liouvilleSign (q * m)) = -∑ m ∈ S, liouvilleSign m := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m hm => liouvilleSign_prime_mul hq (h0 m hm)
  rw [hneg, add_neg_cancel]

/-! ### Part 2: Off-Diagonal Two-Slope Affine-to-Progression Linearization -/

/-- Image arithmetic progression `{u₁ * u₂ * v + h * u₂ | v ∈ V}` of common difference `u₁ * u₂`. -/
def linearizedProgression (u₁ u₂ h : ℕ) (V : Finset ℕ) : Finset ℕ :=
  V.image (fun v => u₁ * u₂ * v + h * u₂)

lemma card_linearizedProgression {u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂)
    (h : ℕ) (V : Finset ℕ) :
    (linearizedProgression u₁ u₂ h V).card = V.card := by
  unfold linearizedProgression
  refine Finset.card_image_of_injective V fun v₁ v₂ heq => ?_
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu₁ hu₂) (Nat.add_right_cancel heq)

/-- **Exact Off-Diagonal Affine-to-Progression Linearization Identity**:
For all `1 ≤ u₂ ≤ u₁`, `1 ≤ h`, and `v : ℕ`,
`λ(u₁ v + h) λ(u₂ v + h) = λ(u₁) λ(u₂) λ(m) λ(m + h(u₁ - u₂))` where `m = u₁ u₂ v + h u₂`. -/
theorem offDiag_affine_liouville_eq_progression_shift
    {u₁ u₂ h : ℕ} (hu₂ : 1 ≤ u₂) (hu : u₂ ≤ u₁) (hh : 1 ≤ h) (v : ℕ) :
    liouvilleSign (u₁ * v + h) * liouvilleSign (u₂ * v + h) =
      liouvilleSign u₁ * liouvilleSign u₂ *
        liouvilleSign (u₁ * u₂ * v + h * u₂) *
        liouvilleSign ((u₁ * u₂ * v + h * u₂) + h * (u₁ - u₂)) := by
  have hu₁_ne : u₁ ≠ 0 := by omega
  have hu₂_ne : u₂ ≠ 0 := by omega
  have hv1_ne : u₁ * v + h ≠ 0 := by omega
  have hv2_ne : u₂ * v + h ≠ 0 := by omega
  have hm1 : u₁ * (u₂ * v + h) = u₁ * u₂ * v + h * u₁ := by ring
  have hm2 : u₂ * (u₁ * v + h) = u₁ * u₂ * v + h * u₂ := by ring
  have hshift : (u₁ * u₂ * v + h * u₂) + h * (u₁ - u₂) = u₁ * u₂ * v + h * u₁ := by
    rw [Nat.mul_sub_left_distrib]
    have hle : h * u₂ ≤ h * u₁ := Nat.mul_le_mul_left h hu
    omega
  rw [hshift, ← hm1, ← hm2,
    liouvilleSign_mul hu₂_ne hv1_ne, liouvilleSign_mul hu₁_ne hv2_ne]
  calc
    liouvilleSign (u₁ * v + h) * liouvilleSign (u₂ * v + h)
        = (liouvilleSign u₁ * liouvilleSign u₁) *
            (liouvilleSign u₂ * liouvilleSign u₂) *
            (liouvilleSign (u₁ * v + h) * liouvilleSign (u₂ * v + h)) := by
          rw [liouvilleSign_sq u₁, liouvilleSign_sq u₂]; ring
    _ = liouvilleSign u₁ * liouvilleSign u₂ *
          (liouvilleSign u₂ * liouvilleSign (u₁ * v + h)) *
          (liouvilleSign u₁ * liouvilleSign (u₂ * v + h)) := by ring

/-- **Linearized Single-Variable Progression Sum Identity**:
Transforms the two-slope correlation `∑_{v ∈ V} λ(u₁ v + h) λ(u₂ v + h)` (`1 ≤ u₂ ≤ u₁`, `1 ≤ h`)
into the single-variable fixed-shift correlation `∑_{m ∈ P} λ(m) λ(m + h(u₁ - u₂))` over
`P = linearizedProgression u₁ u₂ h V`. -/
theorem sum_offDiag_affine_liouville_eq_progression_shift
    {u₁ u₂ h : ℕ} (hu₂ : 1 ≤ u₂) (hu : u₂ ≤ u₁) (hh : 1 ≤ h) (V : Finset ℕ) :
    (∑ v ∈ V, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ)) =
      (liouvilleSign u₁ : ℝ) * (liouvilleSign u₂ : ℝ) *
        ∑ m ∈ linearizedProgression u₁ u₂ h V,
          (liouvilleSign m : ℝ) * (liouvilleSign (m + h * (u₁ - u₂)) : ℝ) := by
  have hu₁ : 1 ≤ u₁ := le_trans hu₂ hu
  unfold linearizedProgression
  rw [Finset.sum_image (fun v₁ _ v₂ _ heq =>
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu₁ hu₂) (Nat.add_right_cancel heq)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hid := congrArg (fun z : ℤ => (z : ℝ))
    (offDiag_affine_liouville_eq_progression_shift hu₂ hu hh v)
  push_cast at hid
  linarith

/-! ### Part 3: Zero-Dilution-Loss Dual-Fiber `ZMod (d * Q)` Progression DFT Bound -/

/-- Restricts a `ZMod (d * Q)` signal `f` to the residue fiber `x.val % d = r % d` (`Q` points). -/
def zmodFiberRestrict (d Q r : ℕ) (f : ZMod (d * Q) → ℂ) (x : ZMod (d * Q)) : ℂ :=
  if x.val % d = r % d then f x else 0

lemma card_zmod_fiber_eq {d Q : ℕ} [NeZero (d * Q)] (hd : 1 ≤ d) (r : ℕ) :
    ((Finset.univ : Finset (ZMod (d * Q))).filter (fun x => x.val % d = r % d)).card = Q := by
  let r₀ := r % d
  have hr₀ : r₀ < d := Nat.mod_lt r hd
  have hbij : ((Finset.univ : Finset (ZMod (d * Q))).filter (fun x => x.val % d = r₀)) =
      (Finset.range Q).image (fun q => ((d * q + r₀ : ℕ) : ZMod (d * Q))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hmod
      have hx_lt : x.val < Q * d := by
        have hlt0 : x.val < d * Q := ZMod.val_lt x
        linarith
      refine ⟨x.val / d, (Nat.div_lt_iff_lt_mul hd).mpr hx_lt, ?_⟩
      have hdiv := Nat.div_add_mod x.val d
      rw [hmod] at hdiv
      calc
        ((d * (x.val / d) + r₀ : ℕ) : ZMod (d * Q))
            = ((x.val : ℕ) : ZMod (d * Q)) := by rw [hdiv]
        _ = x := ZMod.natCast_zmod_val x
    · rintro ⟨q, hq, rfl⟩
      have hlt : d * q + r₀ < d * Q := by
        have : d * (q + 1) ≤ d * Q := Nat.mul_le_mul_left d (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      rw [ZMod.val_natCast_of_lt hlt, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr₀]
  rw [hbij]
  refine (Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ hq => ?_).trans (Finset.card_range Q)
  have hq₁_lt : q₁ < Q := Finset.mem_range.mp hq₁
  have hq₂_lt : q₂ < Q := Finset.mem_range.mp hq₂
  have hlt1 : d * q₁ + r₀ < d * Q := by
    have : d * (q₁ + 1) ≤ d * Q := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hlt2 : d * q₂ + r₀ < d * Q := by
    have : d * (q₂ + 1) ≤ d * Q := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hval := congrArg ZMod.val hq
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel hval)

lemma sum_normSq_zmodFiberRestrict_le {d Q : ℕ} [NeZero (d * Q)] (hd : 1 ≤ d) (r : ℕ)
    (f : ZMod (d * Q) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ x : ZMod (d * Q), ‖zmodFiberRestrict d Q r f x‖ ^ 2) ≤ (Q : ℝ) := by
  calc
    (∑ x : ZMod (d * Q), ‖zmodFiberRestrict d Q r f x‖ ^ 2)
        = ∑ x ∈ (Finset.univ : Finset (ZMod (d * Q))).filter (fun x => x.val % d = r % d),
            ‖f x‖ ^ 2 := by
          unfold zmodFiberRestrict
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : x.val % d = r % d <;> simp [h]
    _ ≤ ∑ _x ∈ (Finset.univ : Finset (ZMod (d * Q))).filter (fun x => x.val % d = r % d),
          (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := hf x
          nlinarith [norm_nonneg (f x)]
    _ = (Q : ℝ) := by
          rw [Finset.sum_const, card_zmod_fiber_eq hd r, nsmul_eq_mul, mul_one]

/-- **Zero-Dilution-Loss Dual-Fiber `ZMod (d * Q)` Progression Spectral Bound**:
For any modulus `d ≥ 1`, progression length `Q` (`[NeZero (d * Q)]`), residue `r`, integer shift
`Δ : ℕ`, and signals `f, b : ZMod (d * Q) → ℂ` (`‖f‖_∞ ≤ 1`), restricting *both* `f` (to `r mod d`)
and `b` (to `(r + Δ) mod d`) leaves the `Q`-term progression correlation unchanged while eliminating
the `√d` progression-dilution factor from `norm_zmodShiftedCorrelation_sub_majorArc_le`. -/
theorem norm_zmodDualFiberShiftedCorrelation_sub_majorArc_le
    {d Q : ℕ} [NeZero (d * Q)] (hd : 1 ≤ d) (r Δ : ℕ)
    (f b : ZMod (d * Q) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (𝓜 : Finset (ZMod (d * Q))) :
    ‖(∑ x ∈ (Finset.univ : Finset (ZMod (d * Q))).filter (fun x => x.val % d = r % d),
          f x * conj (b (x + (Δ : ZMod (d * Q))))) -
        (((d * Q : ℕ) : ℂ))⁻¹ *
          ∑ ξ ∈ 𝓜,
            zmodDFT (d * Q) (zmodFiberRestrict d Q r f) ξ *
              conj (zmodDFT (d * Q) (zmodFiberRestrict d Q (r + Δ) b) ξ) *
              zmodExp (d * Q) (-(ξ * (Δ : ZMod (d * Q))))‖ ≤
      Real.sqrt (Q : ℝ) *
        Real.sqrt ((((d * Q : ℕ) : ℝ))⁻¹ *
          ∑ ξ ∈ Finset.univ \ 𝓜,
            ‖zmodDFT (d * Q) (zmodFiberRestrict d Q (r + Δ) b) ξ‖ ^ 2) := by
  let a_fib := zmodFiberRestrict d Q r f
  let b_fib := zmodFiberRestrict d Q (r + Δ) b
  have hcorr_eq :
      (∑ x ∈ (Finset.univ : Finset (ZMod (d * Q))).filter (fun x => x.val % d = r % d),
        f x * conj (b (x + (Δ : ZMod (d * Q))))) =
      ∑ x : ZMod (d * Q), a_fib x * conj (b_fib (x + (Δ : ZMod (d * Q)))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [a_fib, b_fib, zmodFiberRestrict]
    by_cases hxr : x.val % d = r % d
    · have hshift_mod : (x + (Δ : ZMod (d * Q))).val % d = (r + Δ) % d := by
        have hcast : x + (Δ : ZMod (d * Q)) = ((x.val + Δ : ℕ) : ZMod (d * Q)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast,
          Nat.mod_mod_of_dvd (x.val + Δ) (dvd_mul_right d Q),
          Nat.add_mod, hxr, ← Nat.add_mod]
      simp [hxr, hshift_mod]
    · simp [hxr]
  rw [hcorr_eq]
  have hspec := norm_zmodShiftedCorrelation_sub_majorArc_le (d * Q) a_fib b_fib
    (Δ : ZMod (d * Q)) 𝓜
  have ha_le : Real.sqrt (∑ x : ZMod (d * Q), ‖a_fib x‖ ^ 2) ≤ Real.sqrt (Q : ℝ) :=
    Real.sqrt_le_sqrt (sum_normSq_zmodFiberRestrict_le hd r f hf)
  exact hspec.trans (mul_le_mul_of_nonneg_right ha_le (Real.sqrt_nonneg _))

/-! ### Part 4: End-to-End Connected Linearized Progression Chowla Theorem for `TwinPrimeConjecture` -/

/-- **End-to-End Connected Linearized Progression Chowla Theorem for `TwinPrimeConjecture`**:
Combines `sum_offDiag_affine_liouville_eq_progression_shift` (eliminating the two-slope affine
obstruction via complete multiplicativity) with
`twinPrimeConjecture_of_connected_switchedSelberg_and_offDiagBilinear` (`β = 27 / 100`, valid for
all `θ_switch - ε ≥ 54 / 100`). Any saving `1 - η` (`0 < η ≤ 1`) on the ordered single-variable
progression-shifted Liouville correlations `∑_{m ∈ P_{u₁,u₂}(V)} λ(m) λ(m + 2(u₁ - u₂))` across
`u₂ < u₁` in `U ⊆ [1, ∞)` implies `TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_of_linearized_progression_liouville_saving
    {C₂ θ_switch ε η : ℝ} (hC₂ : 0 < C₂) (hθ : 54 / 100 ≤ θ_switch - ε)
    (hε : 0 ≤ ε) (hε_hi : ε ≤ 1 / 1000) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (U V : ℕ → Finset ℕ) (α β : ℕ → ℕ → ℝ)
    (E_disc E_switch E_rem : ℕ → ℝ)
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      2 ≤ (U N).card ∧ 1 ≤ (V N).card ∧
      (∀ u ∈ U N, 1 ≤ u ∧ |α N u| ≤ 1) ∧ (∀ v ∈ V N, |β N v| ≤ 1) ∧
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
      (∀ u₁ ∈ U N, ∀ u₂ ∈ U N, u₂ < u₁ →
        |∑ m ∈ linearizedProgression u₁ u₂ 2 (V N),
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)| ≤
          (1 - η) * ((V N).card : ℝ)) ∧
      |((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, liouvilleSign (p + 2) : ℤ) : ℝ) -
        bilinearCorrelation (U N) (V N) (α N) (β N) (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
          E_rem N ∧
      (Real.sqrt (1 - η * (1 - 1 / ((U N).card : ℝ))) *
          ((U N).card : ℝ) * ((V N).card : ℝ) +
        E_rem N + E_disc N + 2 * E_switch N) ≤
        (5 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  refine twinPrimeConjecture_of_connected_switchedSelberg_and_offDiagBilinear
    hC₂ hθ hε hε_hi hη0 hη1 z₀ lam U V α β E_disc E_switch E_rem ?_
  refine hfreq.mp (Filter.Eventually.of_forall fun N hN => ?_)
  rcases hN with ⟨hz₀1, hlam1, hU, hV, hα, hβ, hS_lo, hT_selb, hprog, hdecomp, herr⟩
  refine ⟨hz₀1, hlam1, hU, hV, fun u hu => (hα u hu).2, hβ, hS_lo, hT_selb, ?_, hdecomp, herr⟩
  have hterm_le : ∀ u₁ ∈ U N, ∀ u₂ ∈ (U N).erase u₁,
      α N u₁ * α N u₂ *
        (∑ v ∈ V N, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ)) ≤
      (1 - η) * ((V N).card : ℝ) := by
    intro u₁ hu₁ u₂ hu₂_er
    have hu₂ : u₂ ∈ U N := Finset.mem_of_mem_erase hu₂_er
    have hne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_er).1
    have hα1 : |α N u₁| ≤ 1 := (hα u₁ hu₁).2
    have hα2 : |α N u₂| ≤ 1 := (hα u₂ hu₂).2
    have hl1 : |(liouvilleSign u₁ : ℝ)| = 1 := by
      have hsq : (liouvilleSign u₁ : ℝ) ^ 2 = 1 := liouvilleSign_cast_sq u₁
      exact (sq_eq_one_iff.mp hsq).elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
    have hl2 : |(liouvilleSign u₂ : ℝ)| = 1 := by
      have hsq : (liouvilleSign u₂ : ℝ) ^ 2 = 1 := liouvilleSign_cast_sq u₂
      exact (sq_eq_one_iff.mp hsq).elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
    have hα_prod : |α N u₁| * |α N u₂| ≤ 1 := by
      calc |α N u₁| * |α N u₂| ≤ 1 * 1 :=
            mul_le_mul hα1 hα2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlin := sum_offDiag_affine_liouville_eq_progression_shift
        (hα u₂ hu₂).1 hlt.le (by decide : 1 ≤ 2) (V N)
      have hb := hprog u₁ hu₁ u₂ hu₂ hlt
      calc
        α N u₁ * α N u₂ *
            (∑ v ∈ V N, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ))
            ≤ |α N u₁ * α N u₂ *
                (∑ v ∈ V N, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ))| :=
              le_abs_self _
        _ = |α N u₁| * |α N u₂| *
              |∑ m ∈ linearizedProgression u₁ u₂ 2 (V N),
                (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)| := by
              rw [hlin, abs_mul, abs_mul, abs_mul, abs_mul, hl1, hl2, mul_one, one_mul]
        _ ≤ 1 * ((1 - η) * ((V N).card : ℝ)) :=
              mul_le_mul hα_prod hb (abs_nonneg _) zero_le_one
        _ = (1 - η) * ((V N).card : ℝ) := one_mul _
    · have hsym : (∑ v ∈ V N, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ)) =
          ∑ v ∈ V N, (liouvilleSign (u₂ * v + 2) : ℝ) * (liouvilleSign (u₁ * v + 2) : ℝ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hlin := sum_offDiag_affine_liouville_eq_progression_shift
        (hα u₁ hu₁).1 hgt.le (by decide : 1 ≤ 2) (V N)
      have hb := hprog u₂ hu₂ u₁ hu₁ hgt
      calc
        α N u₁ * α N u₂ *
            (∑ v ∈ V N, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ))
            ≤ |α N u₁ * α N u₂ *
                (∑ v ∈ V N, (liouvilleSign (u₂ * v + 2) : ℝ) * (liouvilleSign (u₁ * v + 2) : ℝ))| := by
              rw [← hsym]; exact le_abs_self _
        _ = |α N u₁| * |α N u₂| *
              |∑ m ∈ linearizedProgression u₂ u₁ 2 (V N),
                (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₂ - u₁)) : ℝ)| := by
              rw [hlin, abs_mul, abs_mul, abs_mul, abs_mul, hl2, hl1, mul_one, one_mul]
        _ ≤ 1 * ((1 - η) * ((V N).card : ℝ)) :=
              mul_le_mul hα_prod hb (abs_nonneg _) zero_le_one
        _ = (1 - η) * ((V N).card : ℝ) := one_mul _
  calc
    (∑ u₁ ∈ U N, ∑ u₂ ∈ (U N).erase u₁,
        α N u₁ * α N u₂ *
          ∑ v ∈ V N, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ))
        ≤ ∑ u₁ ∈ U N, ∑ _u₂ ∈ (U N).erase u₁, (1 - η) * ((V N).card : ℝ) :=
          Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun u₂ hu₂ => hterm_le u₁ hu₁ u₂ hu₂
    _ = ∑ u₁ ∈ U N, (((U N).card : ℝ) - 1) * ((1 - η) * ((V N).card : ℝ)) := by
          refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem hu₁, nsmul_eq_mul]
          have hU1 : 1 ≤ (U N).card := le_trans (by decide : 1 ≤ 2) hU
          rw [Nat.cast_sub hU1, Nat.cast_one]
    _ = (1 - η) * ((U N).card : ℝ) * (((U N).card : ℝ) - 1) * ((V N).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

end TruthMines.TwinPrimeParityBarrier
