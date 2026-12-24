module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscTorsion
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.IntegralGoodModel
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.LangTheorem
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.GeometricTorsion
public import TruthMines.Core.NumberTheory.Arith.Place.BaseField
public import TruthMines.Core.NumberTheory.Arith.Place.Infinity
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import TruthMines.Core.NumberTheory.Arith.Place.Unramified
public import Mathlib.GroupTheory.Torsion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RepresentationTheory.Rep.Res
import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.FinitePlaces

/-!
# Formal-disc divisibility, local Mattuck quotient finiteness, and unramified local `H¹` vanishing

Building on `LocalReduction.FormalDiscTorsion` (`norm_nativeZ_add_sub_le` and
`eq_zero_of_nsmul_eq_zero_of_specializesInfinity`) and `LocalReduction.LangTheorem`,
this module establishes the local inputs for finite-layer inflation–restriction control
of `p`-primary Selmer groups:

- **Subdisc `n`-divisibility and prime-to-`ℓ` automorphism**
  (`nativeFormalDisc_exists_nsmul_of_norm_lt_sq`, `nativeFormalDiscMulEquiv_of_algClosed`,
  `placeNativeFormalDiscMulEquiv`): over any complete nonarchimedean field `K` embedding
  isometrically into a complete algebraically closed characteristic-zero field, every point
  `P₀ ∈ E₁(K)` with `‖z(P₀)‖ < ‖(n : K)‖²` lies in `n • E₁(K)` via Newton iteration in `K`.
  In particular, when `‖(n : K)‖ = 1` (equivalently `ℓ ∤ n` at residue characteristic `ℓ`),
  `n • ·` is an additive automorphism of `E₁(K)` (Silverman, *The Arithmetic of Elliptic Curves*,
  Propositions IV.2.3, IV.3.2(b), and VII.2.2).
- **Local Mattuck quotient finiteness** (`place_finite_quotient_nsmul`): for every finite place
  `v` of a number field, every elliptic curve `W / K_v`, and every positive integer `n`
  (including multiples of the residue characteristic), `W(K_v) / n W(K_v)` is finite.
- **Unconditional local Galois cohomology finiteness and vanishing**
  (`finite_localCompletionH1`, `archimedean_localCompletionH1_odd_torsion_eq_zero`,
  `unramifiedGoodReduction_localCompletionH1_primaryTorsion_eq_zero`): for every finite Galois
  extension `L / K` of number fields and every place `w | v`, `H¹(Gal(L_w / K_v), W(L_w))` is
  finite; its odd-order torsion vanishes at archimedean places; and its `p`-primary torsion
  vanishes at unramified finite places `v ∤ p` where `W` has an integral good model
  (Mazur, *Invent. Math.* 18 (1972), Proposition 4.3; Milne, *Arithmetic Duality Theorems*,
  Proposition I.3.8; finite-layer analogue of Greenberg, LNM 1716 (1999), Lemma 3.3).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section FormalDiscDivisibility

open WeierstrassCurve Filter Topology
open scoped Classical Padic WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers residue_eq_zero_iff_norm)

private theorem existsUnique_formalDisc_param
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral (integers K)]
    {t : K} (ht : ‖t‖ < 1) :
    ∃! P : W.toAffine.Point, nativeProjectiveSpecializesInfinity W P ∧ nativeZ W P = t := by
  let T : integers K := ⟨t, mem_integers.mpr ht.le⟩
  have hT : T ∈ IsLocalRing.maximalIdeal (integers K) :=
    (IsLocalRing.residue_eq_zero_iff T).mp ((residue_eq_zero_iff_norm (x := T)).mpr ht)
  exact nativeSpecializationKernel_parameter W T hT

private theorem eq_zero_of_nativeZ_eq_zero
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral (integers K)]
    {P : W.toAffine.Point} (hP : nativeProjectiveSpecializesInfinity W P)
    (hz : nativeZ W P = 0) : P = 0 :=
  (existsUnique_formalDisc_param W (t := (0 : K)) (by simp)).unique
    ⟨hP, hz⟩ ⟨trivial, rfl⟩

/-- **Subdisc `n`-divisibility by Newton iteration**:
over a complete nonarchimedean field `K` embedding isometrically into a complete algebraically
closed field of characteristic zero, every point `P₀ ∈ E₁(K)` with `‖z(P₀)‖ < ‖(n : K)‖ ^ 2`
(and `(n : K) ≠ 0`) lies in `n • E₁(K)`. -/
theorem nativeFormalDisc_exists_nsmul_of_norm_lt_sq
    {K F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [CharZero F]
    (f : K →+* F) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral (integers K)]
    {n : ℕ} (hn_ne : (n : K) ≠ 0)
    (P₀ : nativeFormalDisc_of_algClosed f hnorm W)
    (hP₀ : ‖nativeZ W P₀.val‖ < ‖(n : K)‖ ^ 2) :
    ∃ Q : nativeFormalDisc_of_algClosed f hnorm W, n • Q = P₀ := by
  let E₁ := nativeFormalDisc_of_algClosed f hnorm W
  have hiso := (nativeFormalDisc_add_isometry_of_algClosed f hnorm W).2.2
  let μ : ℝ := ‖(n : K)‖
  have hμ_pos : 0 < μ := norm_pos_iff.mpr hn_ne
  have hμ_le1 : μ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K n
  have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
  let r₀ : ℝ := ‖nativeZ W P₀.val‖
  have hr₀_nonneg : 0 ≤ r₀ := norm_nonneg _
  let ρ : ℝ := r₀ / μ ^ 2
  have hρ_nonneg : 0 ≤ ρ := div_nonneg hr₀_nonneg hμ2_pos.le
  have hρ_lt1 : ρ < 1 := (div_lt_one hμ2_pos).mpr hP₀
  have hparam (t : K) (ht : ‖t‖ < 1) : ∃ Q : E₁, nativeZ W Q.val = t := by
    obtain ⟨Qval, ⟨hQred, hQz⟩, _⟩ := existsUnique_formalDisc_param W ht
    exact ⟨⟨Qval, hQred⟩, hQz⟩
  have hsmall_inv (R : E₁) (hR : ‖nativeZ W R.val‖ < μ) :
      ‖(n : K)⁻¹ * nativeZ W R.val‖ < 1 := by
    rw [norm_mul, norm_inv, inv_mul_lt_one₀ hμ_pos]
    exact hR
  let step (R : E₁) : E₁ :=
    if hR : ‖nativeZ W R.val‖ < μ then
      (hparam ((n : K)⁻¹ * nativeZ W R.val) (hsmall_inv R hR)).choose
    else 0
  have hstep_z (R : E₁) (hR : ‖nativeZ W R.val‖ < μ) :
      nativeZ W (step R).val = (n : K)⁻¹ * nativeZ W R.val := by
    dsimp [step]
    rw [dite_eq_left_of_eq_true (eq_true hR)]
    exact (hparam ((n : K)⁻¹ * nativeZ W R.val) (hsmall_inv R hR)).choose_spec
  let remSeq : ℕ → E₁ := fun k => Nat.recOn k P₀ (fun _ Rk => Rk - n • step Rk)
  let partSum : ℕ → E₁ := fun k => ∑ j ∈ Finset.range k, step (remSeq j)
  have hrem_succ (k : ℕ) : remSeq (k + 1) = remSeq k - n • step (remSeq k) := rfl
  have hpart_succ (k : ℕ) : partSum (k + 1) = partSum k + step (remSeq k) :=
    Finset.sum_range_succ (fun j => step (remSeq j)) k
  have hrem_eq : ∀ k : ℕ, P₀ - n • partSum k = remSeq k := by
    intro k
    induction k with
    | zero => simp [partSum, remSeq]
    | succ k ihk =>
      rw [hpart_succ, hrem_succ, nsmul_add, sub_add_eq_sub_sub, ihk]
  have hrem_bound : ∀ k : ℕ, ‖nativeZ W (remSeq k).val‖ ≤ ρ ^ (k + 1) * μ ^ 2 := by
    intro k
    induction k with
    | zero =>
      change r₀ ≤ ρ ^ 1 * μ ^ 2
      rw [pow_one, div_mul_cancel₀ _ hμ2_pos.ne']
    | succ k ihk =>
      have hρk_lt1 : ρ ^ (k + 1) < 1 := pow_lt_one₀ hρ_nonneg hρ_lt1 k.succ_ne_zero
      have hRk_lt_μ2 : ‖nativeZ W (remSeq k).val‖ < μ ^ 2 :=
        ihk.trans_lt (mul_lt_of_lt_one_left hμ2_pos hρk_lt1)
      have hμ2_le_μ : μ ^ 2 ≤ μ := by
        rw [sq]
        exact mul_le_of_le_one_right hμ_pos.le hμ_le1
      have hRk_lt_μ : ‖nativeZ W (remSeq k).val‖ < μ := hRk_lt_μ2.trans_le hμ2_le_μ
      rw [hrem_succ]
      have hsub_iso : ‖nativeZ W (-(n • step (remSeq k)).val + (remSeq k).val) -
          nativeZ W (-(n • step (remSeq k)).val + (n • step (remSeq k)).val)‖ =
          ‖nativeZ W (remSeq k).val - nativeZ W (n • step (remSeq k)).val‖ :=
        hiso (-(n • step (remSeq k)).val) (remSeq k).val (n • step (remSeq k)).val
          (-(n • step (remSeq k))).prop (remSeq k).prop (n • step (remSeq k)).prop
      have hval_sub : (remSeq k - n • step (remSeq k)).val =
          -(n • step (remSeq k)).val + (remSeq k).val := by
        change (remSeq k).val - (n • step (remSeq k)).val = _
        abel
      rw [neg_add_cancel, show nativeZ W 0 = 0 from rfl, sub_zero, ← hval_sub] at hsub_iso
      rw [hsub_iso]
      have hnz : nativeZ W (remSeq k).val = (n : K) * nativeZ W (step (remSeq k)).val := by
        rw [hstep_z (remSeq k) hRk_lt_μ, mul_inv_cancel_left₀ hn_ne]
      rw [hnz, ← norm_neg, neg_sub]
      have hq := (nativeFormalDisc_nsmul_approx_of_algClosed f hnorm W n
        (step (remSeq k)).prop).1
      refine hq.trans ?_
      have hstep_norm : ‖nativeZ W (step (remSeq k)).val‖ = μ⁻¹ * ‖nativeZ W (remSeq k).val‖ := by
        rw [hstep_z (remSeq k) hRk_lt_μ, norm_mul, norm_inv]
      rw [hstep_norm]
      have hle_r₀ : ‖nativeZ W (remSeq k).val‖ ≤ r₀ := by
        calc ‖nativeZ W (remSeq k).val‖
            ≤ ρ ^ (k + 1) * μ ^ 2 := ihk
          _ = ρ ^ k * (ρ * μ ^ 2) := by ring
          _ = ρ ^ k * r₀ := by rw [div_mul_cancel₀ _ hμ2_pos.ne']
          _ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right (pow_le_one₀ hρ_nonneg hρ_lt1.le) hr₀_nonneg
          _ = r₀ := one_mul r₀
      calc (μ⁻¹ * ‖nativeZ W (remSeq k).val‖) ^ 2
          = (μ ^ 2)⁻¹ * (‖nativeZ W (remSeq k).val‖ * ‖nativeZ W (remSeq k).val‖) := by ring
        _ ≤ (μ ^ 2)⁻¹ * ((ρ ^ (k + 1) * μ ^ 2) * r₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hμ2_pos.le)
          exact mul_le_mul ihk hle_r₀ (norm_nonneg _)
            (mul_nonneg (pow_nonneg hρ_nonneg _) hμ2_pos.le)
        _ = ρ ^ (k + 2) * μ ^ 2 := by
          have hr₀_eq : r₀ = ρ * μ ^ 2 := (div_mul_cancel₀ r₀ hμ2_pos.ne').symm
          rw [hr₀_eq]
          field_simp [hμ2_pos.ne']
          ring
  have hstep_bound : ∀ k : ℕ, ‖nativeZ W (step (remSeq k)).val‖ ≤ (ρ * μ) * ρ ^ k := by
    intro k
    have hρk_lt1 : ρ ^ (k + 1) < 1 := pow_lt_one₀ hρ_nonneg hρ_lt1 k.succ_ne_zero
    have hμ2_le_μ : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right hμ_pos.le hμ_le1
    have hRk_lt_μ : ‖nativeZ W (remSeq k).val‖ < μ :=
      ((hrem_bound k).trans_lt (mul_lt_of_lt_one_left hμ2_pos hρk_lt1)).trans_le hμ2_le_μ
    rw [hstep_z (remSeq k) hRk_lt_μ, norm_mul, norm_inv]
    calc μ⁻¹ * ‖nativeZ W (remSeq k).val‖
        ≤ μ⁻¹ * (ρ ^ (k + 1) * μ ^ 2) :=
          mul_le_mul_of_nonneg_left (hrem_bound k) (inv_nonneg.mpr hμ_pos.le)
      _ = (ρ * μ) * ρ ^ k := by
        field_simp [hμ_pos.ne']
        ring
  let tSeq : ℕ → K := fun k => nativeZ W (partSum k).val
  have htSeq_step (k : ℕ) : ‖tSeq (k + 1) - tSeq k‖ ≤ (ρ * μ) * ρ ^ k := by
    dsimp only [tSeq]
    rw [hpart_succ]
    have hps_iso : ‖nativeZ W ((partSum k).val + (step (remSeq k)).val) -
        nativeZ W ((partSum k).val + 0)‖ =
        ‖nativeZ W (step (remSeq k)).val - nativeZ W 0‖ :=
      hiso (partSum k).val (step (remSeq k)).val 0
        (partSum k).prop (step (remSeq k)).prop trivial
    rw [add_zero, show nativeZ W 0 = 0 from rfl, sub_zero] at hps_iso
    change ‖nativeZ W ((partSum k).val + (step (remSeq k)).val) -
      nativeZ W (partSum k).val‖ ≤ (ρ * μ) * ρ ^ k
    rw [hps_iso]
    exact hstep_bound k
  have hcauchy : CauchySeq tSeq := by
    refine cauchySeq_of_le_geometric ρ (ρ * μ) hρ_lt1 fun k => ?_
    rw [dist_comm, dist_eq_norm]
    exact htSeq_step k
  obtain ⟨tLim, htLim⟩ : ∃ x : K, Tendsto tSeq atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete hcauchy
  have htSeq_le : ∀ k : ℕ, ‖tSeq k‖ ≤ ρ * μ := by
    intro k
    induction k with
    | zero =>
      simp only [tSeq, partSum, Finset.range_zero, Finset.sum_empty]
      change ‖nativeZ W 0‖ ≤ ρ * μ
      rw [show nativeZ W 0 = 0 from rfl, norm_zero]
      exact mul_nonneg hρ_nonneg hμ_pos.le
    | succ k ihk =>
      rw [show tSeq (k + 1) = (tSeq (k + 1) - tSeq k) + tSeq k by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ihk)
      exact (htSeq_step k).trans
        (mul_le_of_le_one_right (mul_nonneg hρ_nonneg hμ_pos.le)
          (pow_le_one₀ hρ_nonneg hρ_lt1.le))
  have htLim_le : ‖tLim‖ ≤ ρ * μ :=
    le_of_tendsto ((continuous_norm.tendsto tLim).comp htLim) (Eventually.of_forall htSeq_le)
  have htLim_lt1 : ‖tLim‖ < 1 :=
    htLim_le.trans_lt ((mul_lt_of_lt_one_left hμ_pos hρ_lt1).trans_le hμ_le1)
  obtain ⟨Qlim, hQlim⟩ := hparam tLim htLim_lt1
  refine ⟨Qlim, ?_⟩
  let Elim : E₁ := n • Qlim - P₀
  have hElim_le : ∀ k : ℕ, ‖nativeZ W Elim.val‖ ≤ max (ρ ^ (k + 1) * μ ^ 2) ‖tLim - tSeq k‖ := by
    intro k
    have hdecomp : Elim = n • (Qlim - partSum k) - remSeq k := by
      dsimp only [Elim]
      rw [← hrem_eq k, nsmul_sub]
      abel
    rw [hdecomp]
    let nrk : W.toAffine.Point := -((remSeq k).val)
    have hnrk_prop : nativeProjectiveSpecializesInfinity W nrk := (-(remSeq k)).prop
    have h1 : ‖nativeZ W (nrk + (n • (Qlim - partSum k)).val) - nativeZ W (nrk + 0)‖ =
        ‖nativeZ W (n • (Qlim - partSum k)).val - nativeZ W 0‖ :=
      hiso nrk (n • (Qlim - partSum k)).val 0 hnrk_prop (n • (Qlim - partSum k)).prop trivial
    rw [add_zero, show nativeZ W 0 = 0 from rfl, sub_zero] at h1
    change ‖nativeZ W ((n • (Qlim - partSum k)).val - (remSeq k).val)‖ ≤ _
    have hcomm : (n • (Qlim - partSum k)).val - (remSeq k).val =
        nrk + (n • (Qlim - partSum k)).val := by
      dsimp only [nrk]
      abel
    rw [hcomm,
      show nativeZ W (nrk + (n • (Qlim - partSum k)).val) =
        (nativeZ W (nrk + (n • (Qlim - partSum k)).val) - nativeZ W nrk) +
          nativeZ W nrk by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [h1]
      have hn_le := (nativeFormalDisc_nsmul_approx_of_algClosed f hnorm W n
        (Qlim - partSum k).prop).2
      refine hn_le.trans ((le_max_right (ρ ^ (k + 1) * μ ^ 2) ‖tLim - tSeq k‖).trans' ?_)
      have h2 : ‖nativeZ W (-((partSum k).val) + Qlim.val) -
          nativeZ W (-((partSum k).val) + (partSum k).val)‖ =
          ‖nativeZ W Qlim.val - nativeZ W (partSum k).val‖ :=
        hiso (-((partSum k).val)) Qlim.val (partSum k).val
          (-(partSum k)).prop Qlim.prop (partSum k).prop
      rw [neg_add_cancel, show nativeZ W 0 = 0 from rfl, sub_zero, add_comm, ← sub_eq_add_neg,
        hQlim] at h2
      exact h2.le
    · have hneg_iso : ‖nativeZ W (nrk + (remSeq k).val) - nativeZ W (nrk + 0)‖ =
          ‖nativeZ W (remSeq k).val - nativeZ W 0‖ :=
        hiso nrk (remSeq k).val 0 hnrk_prop (remSeq k).prop trivial
      have hnrk_cancel : nrk + (remSeq k).val = 0 := neg_add_cancel (remSeq k).val
      rw [hnrk_cancel, add_zero, show nativeZ W 0 = 0 from rfl, sub_zero, zero_sub,
        norm_neg] at hneg_iso
      rw [hneg_iso]
      exact (hrem_bound k).trans (le_max_left _ _)
  have htend_zero :
      Tendsto (fun k : ℕ => max (ρ ^ (k + 1) * μ ^ 2) ‖tLim - tSeq k‖) atTop (𝓝 0) := by
    have hp0 : Tendsto (fun k : ℕ => ρ ^ (k + 1) * μ ^ 2) atTop (𝓝 0) := by
      have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt1
      have hmul := hpow0.mul_const (ρ * μ ^ 2)
      rw [zero_mul] at hmul
      exact hmul.congr fun k => by ring
    have ht0 : Tendsto (fun k : ℕ => ‖tLim - tSeq k‖) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := tLim)).sub htLim
      rw [sub_self] at hsub
      have hcomp := (continuous_norm.tendsto (0 : K)).comp hsub
      rw [norm_zero] at hcomp
      exact hcomp
    simpa using hp0.max ht0
  have hnorm0 : ‖nativeZ W Elim.val‖ ≤ 0 :=
    ge_of_tendsto htend_zero (Eventually.of_forall hElim_le)
  have hE0 : Elim = 0 :=
    Subtype.ext (eq_zero_of_nativeZ_eq_zero W Elim.prop (norm_le_zero_iff.mp hnorm0))
  exact sub_eq_zero.mp hE0

/-- **Silverman IV.2.3, IV.3.2(b), and VII.2.2 (prime-to-residue-characteristic unique
divisibility of `E₁`)**:
whenever `‖(n : K)‖ = 1`, multiplication by `n` is an additive automorphism of
`nativeFormalDisc_of_algClosed f hnorm W`. -/
def nativeFormalDiscMulEquiv_of_algClosed
    {K F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [CharZero F]
    (f : K →+* F) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral (integers K)] (n : ℕ) (hn : ‖(n : K)‖ = 1) :
    nativeFormalDisc_of_algClosed f hnorm W ≃+ nativeFormalDisc_of_algClosed f hnorm W := by
  let E₁ := nativeFormalDisc_of_algClosed f hnorm W
  have hn_ne : (n : K) ≠ 0 := fun h0 => by simp [h0] at hn
  let mulHom : E₁ →+ E₁ :=
    { toFun := fun P => n • P
      map_zero' := nsmul_zero n
      map_add' := fun P Q => nsmul_add P Q n }
  refine AddEquiv.ofBijective mulHom ⟨?_, ?_⟩
  · intro P Q hPQ
    have hdiff : mulHom (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
    let _ : Algebra K F := f.toAlgebra
    let V := W.baseChange F
    have _ : V.IsElliptic := by dsimp [V]; infer_instance
    let φ : W.toAffine.Point →+ V.toAffine.Point := baseChangePointHom F W
    have _ : V.IsIntegral (integers F) := isIntegral_baseChange_of_isometry f hnorm W
    have hD_spec : nativeProjectiveSpecializesInfinity V (φ (P - Q).val) :=
      (nativeProjectiveSpecializesInfinity_baseChange_iff f hnorm W (P - Q).val).mpr (P - Q).prop
    have hF_norm : ‖(n : F)‖ = 1 := by rw [← map_natCast f n, hnorm, hn]
    have hF_tors : n • φ (P - Q).val = 0 := by
      rw [← map_nsmul, show n • (P - Q).val = 0 from congrArg Subtype.val hdiff, map_zero]
    have hφ0 := eq_zero_of_nsmul_eq_zero_of_specializesInfinity V hD_spec hF_norm hF_tors
    have hD0 : (P - Q).val = 0 :=
      baseChangePointHom_injective F W (hφ0.trans (map_zero φ).symm)
    exact sub_eq_zero.mp (Subtype.ext hD0)
  · intro P₀
    refine nativeFormalDisc_exists_nsmul_of_norm_lt_sq f hnorm W hn_ne P₀ ?_
    rw [hn, one_pow]
    exact formalParameter_small W P₀.prop

end FormalDiscDivisibility

section CompletedNumberField

open WeierstrassCurve Set
open scoped Classical Padic
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)

/-- Multiplication by `n` as an additive automorphism of the formal identity disc
`placeNativeFormalDisc v W` at a finite place `v` of residue characteristic `ℓ` whenever `¬ ℓ ∣ n`. -/
def placeNativeFormalDiscMulEquiv
    {A : Type*} [Field A] [NumberField A] {ℓ : ℕ} [Fact ℓ.Prime]
    (v : PPlace A ℓ) (W : WeierstrassCurve v.place.Completion)
    [W.IsElliptic] [W.IsIntegral (integers v.place.Completion)]
    (n : ℕ) (hn : ¬ ℓ ∣ n) :
    placeNativeFormalDisc v W ≃+ placeNativeFormalDisc v W :=
  nativeFormalDiscMulEquiv_of_algClosed
    (IsAlgClosed.lift : v.place.Completion →ₐ[ℚ_[ℓ]] ℂ_[ℓ]).toRingHom
    (v.norm_algHom (IsAlgClosed.lift : v.place.Completion →ₐ[ℚ_[ℓ]] ℂ_[ℓ]))
    W n (by
      have hcop : ℓ.Coprime n := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hn
      have hpad : ‖(n : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
      rw [show (n : v.place.Completion) =
          algebraMap ℚ_[ℓ] v.place.Completion (n : ℚ_[ℓ]) by simp,
        norm_algebraMap', hpad])

@[simp]
theorem placeNativeFormalDiscMulEquiv_apply
    {A : Type*} [Field A] [NumberField A] {ℓ : ℕ} [Fact ℓ.Prime]
    (v : PPlace A ℓ) (W : WeierstrassCurve v.place.Completion)
    [W.IsElliptic] [W.IsIntegral (integers v.place.Completion)]
    (n : ℕ) (hn : ¬ ℓ ∣ n) (P : placeNativeFormalDisc v W) :
    placeNativeFormalDiscMulEquiv v W n hn P = n • P := rfl

private theorem pplace_finite_quotient_nsmul_integral
    {A : Type*} [Field A] [NumberField A] {ℓ : ℕ} [Fact ℓ.Prime]
    (v : PPlace A ℓ) (W : WeierstrassCurve v.place.Completion)
    [W.IsElliptic] [W.IsIntegral (integers v.place.Completion)]
    {n : ℕ} (hn : n ≠ 0) :
    Finite (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) n).range) := by
  let K := v.place.Completion
  let τ : K →ₐ[ℚ_[ℓ]] ℂ_[ℓ] := IsAlgClosed.lift
  let E₁ := placeNativeFormalDisc v W
  let Hn := (nsmulAddMonoidHom (α := W.toAffine.Point) n).range
  let π : W.toAffine.Point →+ W.toAffine.Point ⧸ Hn := QuotientAddGroup.mk' Hn
  let K₀ : AddSubgroup (W.toAffine.Point ⧸ Hn) := E₁.map π
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let δ : ℝ := ‖(n : K)‖ ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (norm_pos_iff.mpr hnK)
  have hiso := (nativeFormalDisc_add_isometry_of_algClosed τ.toRingHom (v.norm_algHom τ) W).2.2
  have hsubdisc_in_Hn (P : E₁) (hP : ‖nativeZ W P.val‖ < δ) : P.val ∈ Hn := by
    obtain ⟨Q, hQ⟩ :=
      nativeFormalDisc_exists_nsmul_of_norm_lt_sq τ.toRingHom (v.norm_algHom τ) W hnK P hP
    exact ⟨Q.val, congrArg Subtype.val hQ⟩
  have hC_compact : IsCompact (Metric.closedBall (0 : K) 1) := isCompact_closedBall (0 : K) 1
  obtain ⟨S, hS⟩ := hC_compact.elim_finite_subcover
    (fun c : K => Metric.ball c δ) (fun _ => Metric.isOpen_ball)
    (fun c _ => Set.mem_iUnion.mpr ⟨c, Metric.mem_ball_self hδ_pos⟩)
  let pick (c : K) : E₁ :=
    if hc : ∃ Q : E₁, ‖nativeZ W Q.val - c‖ < δ then hc.choose else 0
  let F : Finset (W.toAffine.Point ⧸ Hn) := insert 0 (S.image fun c => π (pick c).val)
  have hK₀_sub : (K₀ : Set (W.toAffine.Point ⧸ Hn)) ⊆ (F : Set (W.toAffine.Point ⧸ Hn)) := by
    rintro _ ⟨P, hP, rfl⟩
    have hz_mem : nativeZ W P ∈ Metric.closedBall (0 : K) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (formalParameter_small W hP).le
    have hcov := hS hz_mem
    rw [Set.mem_iUnion₂] at hcov
    obtain ⟨c, hcS, hdist⟩ := hcov
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    let P' : E₁ := ⟨P, hP⟩
    have hex : ∃ Q : E₁, ‖nativeZ W Q.val - c‖ < δ := ⟨P', hdist⟩
    have hpick_spec : ‖nativeZ W (pick c).val - c‖ < δ := by
      dsimp [pick]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hex.choose_spec
    have hdiff_z : ‖nativeZ W (P' - pick c).val‖ < δ := by
      have hsub_iso : ‖nativeZ W (-(pick c).val + P'.val) -
          nativeZ W (-(pick c).val + (pick c).val)‖ =
          ‖nativeZ W P'.val - nativeZ W (pick c).val‖ :=
        hiso (-(pick c).val) P'.val (pick c).val (-(pick c)).prop P'.prop (pick c).prop
      rw [neg_add_cancel, show nativeZ W 0 = 0 from rfl, sub_zero, add_comm, ← sub_eq_add_neg]
        at hsub_iso
      change ‖nativeZ W (P'.val - (pick c).val)‖ < δ
      rw [hsub_iso, show nativeZ W P'.val - nativeZ W (pick c).val =
          (nativeZ W P'.val - c) + -(nativeZ W (pick c).val - c) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hdist ?_)
      rwa [norm_neg]
    have hmem_Hn : P - (pick c).val ∈ Hn := hsubdisc_in_Hn (P' - pick c) hdiff_z
    have hπ_eq : π P = π (pick c).val := by
      rw [← sub_eq_zero, ← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hmem_Hn
    rw [hπ_eq]
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hcS))
  have _ : Finite K₀ := (F.finite_toSet.subset hK₀_sub).to_subtype
  have _ : Finite (W.toAffine.Point ⧸ E₁) :=
    nativeInftyCoset_finiteQuotient W E₁ (fun _ h => h)
  have hQ_sub : E₁ ≤ K₀.comap π := fun x hx => ⟨x, hx, rfl⟩
  have hQ_fin : Finite ((W.toAffine.Point ⧸ Hn) ⧸ K₀) :=
    Finite.of_surjective
      (QuotientAddGroup.map E₁ K₀ π hQ_sub)
      (QuotientAddGroup.map_surjective_of_surjective E₁ K₀ π
        (QuotientAddGroup.mk_surjective.comp (QuotientAddGroup.mk'_surjective Hn)) hQ_sub)
  exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := K₀)).symm

/-- **Mattuck local quotient finiteness**:
for every finite place `v` of a number field `A`, every elliptic curve `W` over
`(Place.fin v).Completion`, and every positive integer `n`, the quotient `W(K_v) / n W(K_v)`
is finite. -/
theorem place_finite_quotient_nsmul
    {A : Type*} [Field A] [NumberField A]
    (v : FinPlace A) (W : WeierstrassCurve (Place.fin v).Completion)
    [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Finite (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) n).range) := by
  let ℓ := v.resPrime.val
  have _ : Fact ℓ.Prime := ⟨v.resPrime.property⟩
  let vp : PPlace A ℓ := ⟨v, rfl⟩
  let Wp : WeierstrassCurve vp.place.Completion := W
  have _ : Wp.IsElliptic := ‹W.IsElliptic›
  let O := integers vp.place.Completion
  obtain ⟨C, hMin⟩ := Wp.exists_isMinimal O
  have _ : (C • Wp).IsMinimal O := hMin
  have _ : Finite ((C • Wp).toAffine.Point ⧸
      (nsmulAddMonoidHom (α := (C • Wp).toAffine.Point) n).range) :=
    pplace_finite_quotient_nsmul_integral vp (C • Wp) hn
  let e : (C • Wp).toAffine.Point ≃+ Wp.toAffine.Point := variableChangePointEquiv C Wp
  let Hc := (nsmulAddMonoidHom (α := (C • Wp).toAffine.Point) n).range
  let Hw := (nsmulAddMonoidHom (α := Wp.toAffine.Point) n).range
  have hsub : Hc ≤ Hw.comap e.toAddMonoidHom := by
    rintro _ ⟨Q, rfl⟩
    change e (n • Q) ∈ Hw
    rw [map_nsmul]
    exact ⟨e Q, rfl⟩
  exact Finite.of_surjective
    (QuotientAddGroup.map Hc Hw e.toAddMonoidHom hsub)
    (QuotientAddGroup.map_surjective_of_surjective Hc Hw e.toAddMonoidHom
      (QuotientAddGroup.mk_surjective.comp e.surjective) hsub)

end CompletedNumberField


section LocalGaloisCohomology

open CategoryTheory Rep groupCohomology WeierstrassCurve WeierstrassCurve.Affine
  IsLocalRing NumberField
open scoped Classical Padic WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers mem_integers mapInt mapRes)

private theorem card_nsmul_cocycle_eq_coboundary
    {G : Type} [Group G] [Fintype G] (A : Rep ℤ G) (z : cocycles₁ A) (g : G) :
    Nat.card G • (z : G → A) g =
      A.ρ g (-∑ τ : G, (z : G → A) τ) - (-∑ τ : G, (z : G → A) τ) := by
  have hz : ∀ g₁ g₂ : G, (z : G → A) (g₁ * g₂) =
      A.ρ g₁ ((z : G → A) g₂) + (z : G → A) g₁ :=
    (mem_cocycles₁_iff (z : G → A)).mp z.prop
  have hact : A.ρ g (-∑ τ : G, (z : G → A) τ) - (-∑ τ : G, (z : G → A) τ) =
      (∑ τ : G, (z : G → A) τ) - ∑ τ : G, A.ρ g ((z : G → A) τ) := by
    rw [map_neg, map_sum]
    abel
  have hperm : (∑ τ : G, (z : G → A) τ) = ∑ τ : G, (z : G → A) (g * τ) :=
    (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl).symm
  rw [hact, hperm, ← Finset.sum_sub_distrib]
  have hterm : ∀ τ : G, (z : G → A) (g * τ) - A.ρ g ((z : G → A) τ) = (z : G → A) g := by
    intro τ
    rw [hz g τ, add_sub_cancel_left]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]

private theorem finiteGroupH1_card_nsmul_eq_zero
    {G : Type} [Group G] [Finite G] (A : Rep ℤ G)
    (c : groupCohomology.H1 A) :
    Nat.card G • c = 0 := by
  classical
  let _ := Fintype.ofFinite G
  induction c using H1_induction_on with
  | h z =>
    rw [← map_nsmul, H1π_eq_zero_iff]
    exact ⟨-∑ τ : G, (z : G → A) τ, funext fun g => (card_nsmul_cocycle_eq_coboundary A z g).symm⟩

private theorem finite_groupCohomology_H1
    {G : Type} [Group G] [Finite G] (A : Rep ℤ G)
    (htors : Finite {a : A // Nat.card G • a = 0})
    (hquot : Finite (A ⧸ (nsmulAddMonoidHom (α := A) (Nat.card G)).range)) :
    Finite (groupCohomology.H1 A) := by
  classical
  let _ := Fintype.ofFinite G
  let m := Nat.card G
  let Hn := (nsmulAddMonoidHom (α := A) m).range
  let Q := A ⧸ Hn
  let T := {a : A // m • a = 0}
  have _ : Finite Q := hquot
  have _ : Finite T := htors
  let π : A →+ Q := QuotientAddGroup.mk' Hn
  let rep : Q → A := fun q => Quotient.out q
  have hrep (q : Q) : π (rep q) = q := Quotient.out_eq q
  let S (z : cocycles₁ A) : A := -∑ τ : G, (z : G → A) τ
  have hS_cob (z : cocycles₁ A) (g : G) :
      m • (z : G → A) g = A.ρ g (S z) - S z :=
    card_nsmul_cocycle_eq_coboundary A z g
  have hu_ex (z : cocycles₁ A) : ∃ u : A, m • u = S z - rep (π (S z)) := by
    have hmem : S z - rep (π (S z)) ∈ Hn := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change π (S z - rep (π (S z))) = 0
      rw [map_sub, hrep, sub_self]
    obtain ⟨u, hu⟩ := hmem
    exact ⟨u, hu⟩
  let u (z : cocycles₁ A) : A := (hu_ex z).choose
  have hu_spec (z : cocycles₁ A) : m • u z = S z - rep (π (S z)) := (hu_ex z).choose_spec
  let z' (z : cocycles₁ A) (g : G) : A := (z : G → A) g - (A.ρ g (u z) - u z)
  have hz'_mul (z : cocycles₁ A) (g : G) :
      m • z' z g = A.ρ g (rep (π (S z))) - rep (π (S z)) := by
    dsimp [z']
    rw [smul_sub, hS_cob z g, smul_sub, ← map_nsmul, hu_spec z, map_sub]
    abel
  have hπ_surj : Function.Surjective (H1π A) := fun c => by
    induction c using H1_induction_on with
    | h z => exact ⟨z, rfl⟩
  let zc (c : groupCohomology.H1 A) : cocycles₁ A := (hπ_surj c).choose
  have hzc (c : groupCohomology.H1 A) : H1π A (zc c) = c := (hπ_surj c).choose_spec
  let qc (c : groupCohomology.H1 A) : Q := π (S (zc c))
  let base (q : Q) : groupCohomology.H1 A :=
    if hq : ∃ c : groupCohomology.H1 A, qc c = q then hq.choose else 0
  have hbase (c : groupCohomology.H1 A) : qc (base (qc c)) = qc c := by
    have hex : ∃ c' : groupCohomology.H1 A, qc c' = qc c := ⟨c, rfl⟩
    dsimp [base]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  let Ψ : groupCohomology.H1 A → Q × (G → T) := fun c =>
    (qc c, fun g => ⟨z' (zc c) g - z' (zc (base (qc c))) g, by
      rw [smul_sub, hz'_mul (zc c) g, hz'_mul (zc (base (qc c))) g]
      change (A.ρ g (rep (qc c)) - rep (qc c)) -
        (A.ρ g (rep (qc (base (qc c)))) - rep (qc (base (qc c)))) = 0
      rw [hbase c, sub_self]⟩)
  have hΨ_inj : Function.Injective Ψ := by
    intro c₁ c₂ hEq
    have hq_eq : qc c₁ = qc c₂ := congrArg Prod.fst hEq
    have hf_eq := congrArg Prod.snd hEq
    have hz'_eq : ∀ g : G, z' (zc c₁) g = z' (zc c₂) g := by
      intro g
      have hg : z' (zc c₁) g - z' (zc (base (qc c₁))) g =
          z' (zc c₂) g - z' (zc (base (qc c₂))) g :=
        congrArg Subtype.val (congrFun hf_eq g)
      rw [hq_eq] at hg
      exact sub_left_injective hg
    have hdiff_zero : H1π A (zc c₁ - zc c₂) = 0 := by
      rw [H1π_eq_zero_iff]
      refine ⟨u (zc c₁) - u (zc c₂), funext fun g => ?_⟩
      have hg := hz'_eq g
      dsimp [z'] at hg
      change A.ρ g (u (zc c₁) - u (zc c₂)) - (u (zc c₁) - u (zc c₂)) =
        (zc c₁ : G → A) g - (zc c₂ : G → A) g
      rw [map_sub]
      have : (zc c₁ : G → A) g - (zc c₂ : G → A) g =
          (A.ρ g (u (zc c₁)) - u (zc c₁)) - (A.ρ g (u (zc c₂)) - u (zc c₂)) := by
        calc (zc c₁ : G → A) g - (zc c₂ : G → A) g
            = ((zc c₁ : G → A) g - (A.ρ g (u (zc c₁)) - u (zc c₁))) -
                ((zc c₂ : G → A) g - (A.ρ g (u (zc c₂)) - u (zc c₂))) +
                ((A.ρ g (u (zc c₁)) - u (zc c₁)) - (A.ρ g (u (zc c₂)) - u (zc c₂))) := by abel
          _ = (A.ρ g (u (zc c₁)) - u (zc c₁)) - (A.ρ g (u (zc c₂)) - u (zc c₂)) := by
                rw [hg, sub_self, zero_add]
      rw [this]
      abel
    rw [← hzc c₁, ← hzc c₂, ← sub_eq_zero, ← map_sub]
    exact hdiff_zero
  exact Finite.of_injective Ψ hΨ_inj

/-- The `ℤ`-representation of the local Galois group `Gal(L_w / K_v)` on `W(L_w)` for a
place `w` of `L` lying over a place `v` of `K`. -/
def localCompletionPointRep
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} (hw : w.comap (algebraMap K L) = v)
    (W : WeierstrassCurve K) :
    letI := Place.mapAlgebra _ hw
    Rep ℤ Gal(w.Completion / v.Completion) :=
  letI := Place.mapAlgebra _ hw
  Rep.of {
    toFun := fun σ =>
      (Point.map (W' := (W.baseChange v.Completion).toAffine) σ.toAlgHom).toIntLinearMap
    map_one' := LinearMap.ext fun P => Point.map_id P
    map_mul' := fun σ τ => LinearMap.ext fun P =>
      (Point.map_map τ.toAlgHom σ.toAlgHom P).symm
  }

/-- **Unconditional finiteness of local Galois cohomology**:
for every finite Galois extension `L / K` of number fields, every place `w | v`, and every
elliptic curve `W / K`, the local Galois cohomology group `H¹(Gal(L_w / K_v), W(L_w))` is
finite. -/
theorem finite_localCompletionH1
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    {v : Place K} {w : Place L} (hw : w.comap (algebraMap K L) = v)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    letI := Place.mapAlgebra _ hw
    Finite (groupCohomology.H1 (localCompletionPointRep hw W)) := by
  classical
  let _ := Place.mapAlgebra _ hw
  have _ := Place.mapAlgebra_finite _ hw
  have _ := Place.mapAlgebra_isGalois hw
  let A := localCompletionPointRep hw W
  let m := Nat.card Gal(w.Completion / v.Completion)
  have hm_pos : 0 < m := Nat.card_pos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  let V_v : WeierstrassCurve v.Completion := W.baseChange v.Completion
  let V_w : WeierstrassCurve w.Completion := V_v.baseChange w.Completion
  have _ : V_v.IsElliptic := by dsimp [V_v]; infer_instance
  have _ : V_w.IsElliptic := by dsimp [V_w]; infer_instance
  have _ : CharZero w.Completion :=
    (RingHom.charZero_iff (algebraMap L w.Completion).injective).mp inferInstance
  let Ω := AlgebraicClosure w.Completion
  have _ : CharZero Ω :=
    (RingHom.charZero_iff (algebraMap w.Completion Ω).injective).mp inferInstance
  have _ : (V_w.toAffine⁄Ω).IsElliptic :=
    inferInstanceAs (V_w.map (algebraMap w.Completion Ω)).IsElliptic
  have htors : Finite {a : A // m • a = 0} := by
    have hfinΩ : {Q : (V_w.toAffine⁄Ω).Point | m • Q = 0}.Finite :=
      finite_torsion_algebraicallyClosed (V_w.toAffine⁄Ω) hm_ne
    have _ : Finite {Q : (V_w.toAffine⁄Ω).Point // m • Q = 0} := hfinΩ.to_subtype
    let bc : V_w.toAffine.Point →+ (V_w.toAffine⁄Ω).Point := baseChangePointHom Ω V_w
    let ι : {a : A // m • a = 0} → {Q : (V_w.toAffine⁄Ω).Point // m • Q = 0} := fun x =>
      let xP : V_w.toAffine.Point := x.val
      have hx0 : m • xP = 0 := x.prop
      ⟨bc xP, by rw [← map_nsmul, hx0, map_zero]⟩
    have hι_inj : Function.Injective ι := fun x y h => by
      have hbc : bc (x.val : V_w.toAffine.Point) = bc (y.val : V_w.toAffine.Point) :=
        congrArg Subtype.val h
      exact Subtype.ext (baseChangePointHom_injective Ω V_w hbc)
    exact Finite.of_injective ι hι_inj
  have hquot : Finite (A ⧸ (nsmulAddMonoidHom (α := A) m).range) := by
    cases w with
    | fin w₀ =>
      exact place_finite_quotient_nsmul w₀ V_w hm_ne
    | inf w₀ =>
      cases v with
      | fin v₀ =>
        exfalso
        have hbase := Place.base_comap (algebraMap K L) (Place.inf w₀)
        rw [hw] at hbase
        cases hbase
      | inf v₀ =>
        rcases w₀.isReal_or_isComplex with hwR | hwC
        · have hm1 : m = 1 := by
            dsimp [m]
            rw [← Nat.card_congr (Place.stabilizerEquiv hw).toEquiv,
              Place.card_stabilizer, Place.Infinity.relDeg_inf hw]
            have hnotC : ¬ w₀.IsComplex :=
              (NumberField.InfinitePlace.not_isComplex_iff_isReal).mpr hwR
            simp [hnotC]
          have _ : Subsingleton (A ⧸ (nsmulAddMonoidHom (α := A) m).range) :=
            Subsingleton.intro fun q₁ q₂ => by
              obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₁
              obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₂
              rw [← sub_eq_zero, ← map_sub]
              apply (QuotientAddGroup.eq_zero_iff _).mpr
              refine ⟨x₁ - x₂, ?_⟩
              change m • (x₁ - x₂) = x₁ - x₂
              rw [hm1, one_nsmul]
          infer_instance
        · let eC : (Place.inf w₀).Completion ≃+* ℂ := Place.Infinity.ringEquivComplex hwC
          have _ : IsAlgClosed (Place.inf w₀).Completion :=
            IsAlgClosed.of_ringEquiv ℂ (Place.inf w₀).Completion eC.symm
          have hsurj : Function.Surjective (fun Q : V_w.toAffine.Point => m • Q) :=
            nsmul_surjective_algebraicallyClosed V_w.toAffine m hm_ne
          have _ : Subsingleton (A ⧸ (nsmulAddMonoidHom (α := A) m).range) :=
            Subsingleton.intro fun q₁ q₂ => by
              obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₁
              obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₂
              rw [← sub_eq_zero, ← map_sub]
              apply (QuotientAddGroup.eq_zero_iff _).mpr
              obtain ⟨Q, hQ⟩ := hsurj (x₁ - x₂)
              exact ⟨(Q : A), hQ⟩
          infer_instance
  exact finite_groupCohomology_H1 A htors hquot

/-- **Archimedean odd-torsion local `H¹` vanishing**:
at every archimedean place `w | v` of a finite Galois extension `L / K` of number fields,
`Gal(L_w / K_v)` has order `1` or `2`, so every odd-order torsion class in
`H¹(Gal(L_w / K_v), W(L_w))` vanishes. -/
theorem archimedean_localCompletionH1_odd_torsion_eq_zero
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L}
    (hw : (Place.inf w).comap (algebraMap K L) = Place.inf v)
    (W : WeierstrassCurve K) {n : ℕ} (hn : Odd n) :
    letI := Place.mapAlgebra _ hw
    ∀ c : groupCohomology.H1 (localCompletionPointRep hw W),
      n • c = 0 → c = 0 := by
  let _ := Place.mapAlgebra _ hw
  have _ := Place.mapAlgebra_finite _ hw
  have _ := Place.mapAlgebra_isGalois hw
  intro c hnc
  let m := Nat.card Gal((Place.inf w).Completion / (Place.inf v).Completion)
  have hm_ann : m • c = 0 := finiteGroupH1_card_nsmul_eq_zero _ c
  have hm_dvd : m ∣ 2 := by
    dsimp [m]
    rw [← Nat.card_congr (Place.stabilizerEquiv hw).toEquiv,
      Place.card_stabilizer, Place.Infinity.relDeg_inf hw]
    split_ifs <;> decide
  obtain ⟨r, hr⟩ := hm_dvd
  have h2c : (2 : ℕ) • c = 0 := by
    rw [hr, mul_nsmul, hm_ann, smul_zero]
  obtain ⟨k, rfl⟩ := hn
  have hcalc : (2 * k + 1) • c = c := by
    rw [add_nsmul, one_nsmul, mul_nsmul, h2c, smul_zero, zero_add]
  rwa [← hcalc]

set_option maxHeartbeats 600000 in
private theorem pplace_unramifiedGoodReduction_H1_primaryTorsion_eq_zero
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    {ℓ : ℕ} [Fact ℓ.Prime] (vp : PPlace K ℓ) (wp : PPlace L ℓ)
    (hwp : wp.place.comap (algebraMap K L) = vp.place)
    (hw_fin : wp.val.comap (algebraMap K L) = vp.val)
    (he : wp.val.relE (algebraMap K L) = 1)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : integralGoodModelAt W vp.place)
    {p : ℕ} [Fact p.Prime] (hp : ℓ ≠ p) (k : ℕ) :
    letI := Place.mapAlgebra _ hwp
    ∀ c : groupCohomology.H1 (localCompletionPointRep hwp W),
      (p ^ k) • c = 0 → c = 0 := by
  classical
  let v := vp.val
  let w := wp.val
  let _ : NormedAlgebra vp.place.Completion wp.place.Completion :=
    Place.mapAlgebra _ hwp
  have _ : FiniteDimensional vp.place.Completion wp.place.Completion :=
    Place.mapAlgebra_finite _ hwp
  have _ : IsGalois vp.place.Completion wp.place.Completion :=
    Place.mapAlgebra_isGalois hwp
  let O_v := integers vp.place.Completion
  let O_w := integers wp.place.Completion
  let k_v := ResidueField O_v
  let k_w := ResidueField O_w
  have hres_alg (x : O_v) :
      residue O_w (algebraMap O_v O_w x) = algebraMap k_v k_w (residue O_v x) := by
    rw [← Arith.Local.mapRes_algebraMap, Arith.Local.mapRes_residue]
    rfl
  let V_v : WeierstrassCurve vp.place.Completion := W.baseChange vp.place.Completion
  let V_w : WeierstrassCurve wp.place.Completion := V_v.baseChange wp.place.Completion
  have _ : V_v.IsElliptic := by dsimp [V_v]; infer_instance
  have _ : V_w.IsElliptic := by dsimp [V_w]; infer_instance
  have hGood_v : V_v.HasGoodReduction O_v :=
    completionGoodReduction_of_smallCoeffs vp W hgood
  have _ : V_v.IsMinimal O_v := hGood_v.toIsMinimal
  let _ : V_v.IsIntegral O_v := inferInstance
  have _ : (V_v.reduction O_v).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction O_v).mp hGood_v
  let _ : V_w.IsIntegral O_w :=
    isIntegral_baseChange_of_isometry
      (algebraMap vp.place.Completion wp.place.Completion)
      (norm_algebraMap' wp.place.Completion) V_v
  have hΔ_w : ‖V_w.Δ‖ = 1 := by
    change ‖((W.map (algebraMap K vp.place.Completion)).map
      (algebraMap vp.place.Completion wp.place.Completion)).Δ‖ = 1
    rw [WeierstrassCurve.map_Δ, norm_algebraMap', WeierstrassCurve.map_Δ]
    exact (vp.place.norm_algebraMap W.Δ).trans hgood.2.2.2.2.2
  have hGood_w : V_w.HasGoodReduction O_w :=
    completionGoodReduction_of_integral_norm_one wp V_w hΔ_w
  have _ : V_w.IsMinimal O_w := hGood_w.toIsMinimal
  have hmem_v (P : V_v.toAffine.Point) : P ∈ placeNativeSmoothReductionSubgroup vp V_v := by
    cases P with
    | zero => exact (placeNativeSmoothReductionSubgroup vp V_v).zero_mem
    | some _ _ h =>
      exact some_mem_placeNativeSmoothReductionSubgroup_of_goodReduction vp V_v hGood_v h
  have hmem_w (P : V_w.toAffine.Point) : P ∈ placeNativeSmoothReductionSubgroup wp V_w := by
    cases P with
    | zero => exact (placeNativeSmoothReductionSubgroup wp V_w).zero_mem
    | some _ _ h =>
      exact some_mem_placeNativeSmoothReductionSubgroup_of_goodReduction wp V_w hGood_w h
  let red_v : V_v.toAffine.Point →+ (V_v.reduction O_v).toAffine.Point :=
    { toFun := fun P => placeNativeSmoothReductionHom vp V_v ⟨P, hmem_v P⟩
      map_zero' := map_zero (placeNativeSmoothReductionHom vp V_v)
      map_add' := fun P Q => map_add (placeNativeSmoothReductionHom vp V_v)
        ⟨P, hmem_v P⟩ ⟨Q, hmem_v Q⟩ }
  let red_w : V_w.toAffine.Point →+ (V_w.reduction O_w).toAffine.Point :=
    { toFun := fun P => placeNativeSmoothReductionHom wp V_w ⟨P, hmem_w P⟩
      map_zero' := map_zero (placeNativeSmoothReductionHom wp V_w)
      map_add' := fun P Q => map_add (placeNativeSmoothReductionHom wp V_w)
        ⟨P, hmem_w P⟩ ⟨Q, hmem_w Q⟩ }
  have hred_v_surj : Function.Surjective red_v := fun Q => by
    obtain ⟨P, hP⟩ := (placeNativeSmoothReduction_shortExact vp V_v).2.2 Q
    exact ⟨P.val, hP⟩
  have hred_w_surj : Function.Surjective red_w := fun Q => by
    obtain ⟨P, hP⟩ := (placeNativeSmoothReduction_shortExact wp V_w).2.2 Q
    exact ⟨P.val, hP⟩
  have hred_w_spec (P : V_w.toAffine.Point) :
      nativeSmoothSpecializes V_w P (red_w P) :=
    (⟨P, hmem_w P⟩ : NativeSmoothDomain V_w).property.choose_spec
  have hred_v_spec (P : V_v.toAffine.Point) :
      nativeSmoothSpecializes V_v P (red_v P) :=
    (⟨P, hmem_v P⟩ : NativeSmoothDomain V_v).property.choose_spec
  have hred_w_ker (P : V_w.toAffine.Point) :
      red_w P = 0 ↔ P ∈ placeNativeFormalDisc wp V_w :=
    nativeSmoothReduction_eq_zero_iff V_w ⟨P, hmem_w P⟩
  have hmodel_coeff (x : O_v) (y : O_w)
      (hxy : algebraMap O_w wp.place.Completion y =
        algebraMap vp.place.Completion wp.place.Completion (algebraMap O_v vp.place.Completion x)) :
      y = algebraMap O_v O_w x :=
    Subtype.ext hxy
  have hred_curve_eq :
      (V_w.reduction O_w).toAffine = ((V_v.reduction O_v).toAffine⁄k_w) := by
    have hMVv : (V_v.integralModel O_v).map (algebraMap O_v vp.place.Completion) = V_v :=
      baseChange_integralModel_eq O_v V_v
    have hMVw : (V_w.integralModel O_w).map (algebraMap O_w wp.place.Completion) = V_w :=
      baseChange_integralModel_eq O_w V_w
    have ha (sel : ∀ {R : Type} [CommRing R], WeierstrassCurve R → R)
        (hmap : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (U : WeierstrassCurve R),
          sel (U.map f) = f (sel U)) :
        sel (V_w.reduction O_w) = sel ((V_v.reduction O_v).map (algebraMap k_v k_w)) := by
      change sel ((V_w.integralModel O_w).map (residue O_w)) =
        sel (((V_v.integralModel O_v).map (residue O_v)).map (algebraMap k_v k_w))
      rw [hmap, hmap, hmap, ← hres_alg]
      congr 1
      apply hmodel_coeff
      have h1 : algebraMap O_w wp.place.Completion (sel (V_w.integralModel O_w)) = sel V_w := by
        rw [← hmap, hMVw]
      have h2 : algebraMap O_v vp.place.Completion (sel (V_v.integralModel O_v)) = sel V_v := by
        rw [← hmap, hMVv]
      rw [h1, h2]
      exact hmap (algebraMap vp.place.Completion wp.place.Completion) V_v
    have hW_eq : V_w.reduction O_w = (V_v.reduction O_v).map (algebraMap k_v k_w) := by
      ext
      · exact ha (fun U => U.a₁) (fun _ _ => rfl)
      · exact ha (fun U => U.a₂) (fun _ _ => rfl)
      · exact ha (fun U => U.a₃) (fun _ _ => rfl)
      · exact ha (fun U => U.a₄) (fun _ _ => rfl)
      · exact ha (fun U => U.a₆) (fun _ _ => rfl)
    exact congrArg WeierstrassCurve.toAffine hW_eq
  let eRed : (V_w.reduction O_w).toAffine.Point ≃+ ((V_v.reduction O_v).toAffine⁄k_w).Point :=
    affineCurveEqPointEquiv hred_curve_eq
  let π_w : V_w.toAffine.Point →+ ((V_v.reduction O_v).toAffine⁄k_w).Point :=
    eRed.toAddMonoidHom.comp red_w
  have hπ_w_surj : Function.Surjective π_w := eRed.surjective.comp hred_w_surj
  have hπ_w_ker (P : V_w.toAffine.Point) : π_w P = 0 ↔ P ∈ placeNativeFormalDisc wp V_w := by
    change eRed (red_w P) = 0 ↔ _
    rw [AddEquiv.map_eq_zero_iff]
    exact hred_w_ker P
  let G := Gal(wp.place.Completion / vp.place.Completion)
  let A := localCompletionPointRep hwp W
  have hiso_gal (τ : G) : Isometry ⇑τ.toRingHom := by
    obtain ⟨g, rfl⟩ := (Place.stabilizerEquiv hwp).surjective τ
    exact Place.map_isometry _ (Place.stabilizer_comap g)
  let barEquiv : G →* Gal(k_w / k_v) :=
    (Automorphic.Shintani.Congruence.actualResidueFrobHom hwp).comp
      (Place.stabilizerEquiv hwp).symm.toMonoidHom
  let barAlg (τ : G) : k_w →ₐ[k_v] k_w := (barEquiv τ).toAlgHom
  have hbarAlg_res (τ : G) (Z : O_w) :
      barAlg τ (residue O_w Z) = residue O_w (mapInt τ.toRingHom (hiso_gal τ) Z) := by
    change IsLocalRing.residue O_w (Automorphic.Shintani.Congruence.actualIntegerFrob
      ((Place.stabilizerEquiv hwp).symm τ) Z) = _
    congr 1
    apply Subtype.ext
    change Place.stabilizerEquiv hwp ((Place.stabilizerEquiv hwp).symm τ)
      (Z : wp.place.Completion) = τ (Z : wp.place.Completion)
    rw [MulEquiv.apply_symm_apply]
  have hπ_w_equivariant (τ : G) (P : V_w.toAffine.Point) :
      π_w (A.ρ τ P) =
        Point.map (W' := (V_v.reduction O_v).toAffine) (barAlg τ) (π_w P) := by
    have hspecP := hred_w_spec P
    cases P with
    | zero =>
      have h0 : A.ρ τ (0 : A) = (0 : V_w.toAffine.Point) := map_zero (A.ρ τ)
      change π_w (A.ρ τ (0 : A)) =
        Point.map (W' := (V_v.reduction O_v).toAffine) (barAlg τ) (π_w (0 : V_w.toAffine.Point))
      rw [h0, map_zero, map_zero]
    | some x y hns =>
      obtain ⟨hns', hmapP⟩ : ∃ hns' : V_w.toAffine.Nonsingular (τ x) (τ y),
          A.ρ τ (Point.some x y hns) = Point.some (τ x) (τ y) hns' :=
        ⟨_, Point.map_some (W' := V_v.toAffine) (f := τ.toAlgHom) hns⟩
      rw [hmapP]
      generalize hRP : red_w (Point.some x y hns) = R at hspecP ⊢
      cases R with
      | zero =>
        have hinf : nativeProjectiveSpecializesInfinity V_w (Point.some x y hns) := hspecP
        have hxy := (reduces_infinity_affine_iff (x := x) (y := y)).mp
          ((nativeProjectiveSpecializesInfinity_iff V_w (Point.some x y hns)).mp hinf)
        have hnorm_τ (u : wp.place.Completion) : ‖τ u‖ = ‖u‖ :=
          (hiso_gal τ).norm_map_of_map_zero (map_zero τ.toRingHom) u
        have hinf' : nativeProjectiveSpecializesInfinity V_w (Point.some (τ x) (τ y) hns') := by
          rw [nativeProjectiveSpecializesInfinity_iff]
          apply reduces_infinity_affine_iff.mpr
          rw [hnorm_τ, hnorm_τ]
          exact hxy
        have hred0 : red_w (Point.some (τ x) (τ y) hns') = 0 :=
          nativeSmoothSpecializes_unique V_w (hred_w_spec _) hinf'
        dsimp only [π_w, AddMonoidHom.comp_apply]
        rw [hRP, hred0]
        change eRed 0 = Point.map (W' := (V_v.reduction O_v).toAffine) (barAlg τ) (eRed 0)
        rw [map_zero, map_zero]
      | some xbar ybar hns_bar =>
        obtain ⟨X, Y, hX, hY, hrX, hrY⟩ := hspecP
        let X' : O_w := mapInt τ.toRingHom (hiso_gal τ) X
        let Y' : O_w := mapInt τ.toRingHom (hiso_gal τ) Y
        have hns_bar' : ((V_v.reduction O_v).toAffine⁄k_w).Nonsingular xbar ybar :=
          hred_curve_eq ▸ hns_bar
        have hns_τbar : ((V_v.reduction O_v).toAffine⁄k_w).Nonsingular
            (barAlg τ xbar) (barAlg τ ybar) :=
          ((V_v.reduction O_v).toAffine.baseChange_nonsingular
            (barAlg τ).injective xbar ybar).mpr hns_bar'
        have hns_τbar_w : (V_w.reduction O_w).toAffine.Nonsingular
            (barAlg τ xbar) (barAlg τ ybar) := hred_curve_eq.symm ▸ hns_τbar
        have hspec' : nativeSmoothSpecializes V_w (Point.some (τ x) (τ y) hns')
            (Point.some (barAlg τ xbar) (barAlg τ ybar) hns_τbar_w) := by
          refine ⟨X', Y', ?_, ?_, ?_, ?_⟩
          · change τ (X : wp.place.Completion) = τ x
            rw [hX]
          · change τ (Y : wp.place.Completion) = τ y
            rw [hY]
          · rw [← hrX]
            exact (hbarAlg_res τ X).symm
          · rw [← hrY]
            exact (hbarAlg_res τ Y).symm
        have hred' : red_w (Point.some (τ x) (τ y) hns') =
            Point.some (barAlg τ xbar) (barAlg τ ybar) hns_τbar_w :=
          nativeSmoothSpecializes_unique V_w (hred_w_spec _) hspec'
        dsimp only [π_w, AddMonoidHom.comp_apply]
        rw [hRP, hred']
        have he1 : eRed.toAddMonoidHom
            (Point.some (barAlg τ xbar) (barAlg τ ybar) hns_τbar_w) =
            Point.some (barAlg τ xbar) (barAlg τ ybar) hns_τbar := rfl
        have he2 : eRed.toAddMonoidHom (Point.some xbar ybar hns_bar) =
            Point.some xbar ybar hns_bar' := rfl
        rw [he1, he2, Point.map_some]
  let bc_vw : V_v.toAffine.Point →+ V_w.toAffine.Point :=
    baseChangePointHom wp.place.Completion V_v
  let bc_red : (V_v.reduction O_v).toAffine.Point →+ ((V_v.reduction O_v).toAffine⁄k_w).Point :=
    baseChangePointHom k_w (V_v.reduction O_v)
  have hπ_w_baseChange (Q : V_v.toAffine.Point) :
      π_w (bc_vw Q) = bc_red (red_v Q) := by
    have hspecQ := hred_v_spec Q
    cases Q with
    | zero =>
      change π_w (bc_vw 0) = bc_red (red_v 0)
      rw [map_zero, map_zero, map_zero, map_zero]
    | some x y hns =>
      obtain ⟨hns', hmapQ⟩ := baseChangePointHom_some wp.place.Completion V_v hns
      rw [hmapQ]
      generalize hRQ : red_v (Point.some x y hns) = R at hspecQ ⊢
      cases R with
      | zero =>
        have hinf : nativeProjectiveSpecializesInfinity V_v (Point.some x y hns) := hspecQ
        have hxy := (reduces_infinity_affine_iff (x := x) (y := y)).mp
          ((nativeProjectiveSpecializesInfinity_iff V_v (Point.some x y hns)).mp hinf)
        have hinf' : nativeProjectiveSpecializesInfinity V_w (Point.some _ _ hns') := by
          rw [nativeProjectiveSpecializesInfinity_iff]
          apply reduces_infinity_affine_iff.mpr
          rw [norm_algebraMap', norm_algebraMap']
          exact hxy
        have hred0 : red_w (Point.some _ _ hns') = 0 :=
          nativeSmoothSpecializes_unique V_w (hred_w_spec _) hinf'
        dsimp only [π_w, AddMonoidHom.comp_apply]
        rw [hred0]
        change eRed 0 = bc_red 0
        rw [map_zero, map_zero]
      | some xbar ybar hns_bar =>
        obtain ⟨X, Y, hX, hY, hrX, hrY⟩ := hspecQ
        let X' : O_w := algebraMap O_v O_w X
        let Y' : O_w := algebraMap O_v O_w Y
        obtain ⟨hns_bar', hmap_red⟩ := baseChangePointHom_some k_w (V_v.reduction O_v) hns_bar
        have hns_bar_w : (V_w.reduction O_w).toAffine.Nonsingular
            (algebraMap k_v k_w xbar) (algebraMap k_v k_w ybar) :=
          hred_curve_eq.symm ▸ hns_bar'
        have hspec' : nativeSmoothSpecializes V_w (Point.some _ _ hns')
            (Point.some (algebraMap k_v k_w xbar) (algebraMap k_v k_w ybar) hns_bar_w) := by
          refine ⟨X', Y', ?_, ?_, ?_, ?_⟩
          · change algebraMap vp.place.Completion wp.place.Completion (X : vp.place.Completion) = _
            rw [hX]
          · change algebraMap vp.place.Completion wp.place.Completion (Y : vp.place.Completion) = _
            rw [hY]
          · rw [← hrX, hres_alg]
          · rw [← hrY, hres_alg]
        have hred' : red_w (Point.some _ _ hns') =
            Point.some (algebraMap k_v k_w xbar) (algebraMap k_v k_w ybar) hns_bar_w :=
          nativeSmoothSpecializes_unique V_w (hred_w_spec _) hspec'
        dsimp only [π_w, AddMonoidHom.comp_apply]
        rw [hred']
        have he1 : eRed.toAddMonoidHom
            (Point.some (algebraMap k_v k_w xbar) (algebraMap k_v k_w ybar) hns_bar_w) =
            Point.some (algebraMap k_v k_w xbar) (algebraMap k_v k_w ybar) hns_bar' := rfl
        rw [he1]
        exact hmap_red.symm
  obtain ⟨g₀, hg₀⟩ := Arith.FinPlace.exists_isArithFrobAt K w
  have hstab_eq : MulAction.stabilizer Gal(L/K) wp.place = Subgroup.zpowers g₀ :=
    Arith.FinPlace.stabilizer_of_isArithFrobAt he hg₀
  let g₀_stab : MulAction.stabilizer Gal(L/K) wp.place :=
    ⟨g₀, Arith.FinPlace.mem_stabilizer_of_isArithFrobAt hg₀⟩
  let σ : G := Place.stabilizerEquiv hwp g₀_stab
  have hσ_gen : Subgroup.zpowers σ = ⊤ := by
    rw [eq_top_iff]
    intro τ _
    obtain ⟨g, rfl⟩ := (Place.stabilizerEquiv hwp).surjective τ
    have hg_mem : (g : Gal(L/K)) ∈ Subgroup.zpowers g₀ := hstab_eq ▸ g.prop
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
    have hg_pow : g₀_stab ^ m = g := Subtype.ext hm
    rw [← hg_pow, map_zpow]
    exact Subgroup.zpow_mem_zpowers σ m
  let d := w.relF (algebraMap K L)
  have hcard_G : Nat.card G = d := by
    dsimp [G, d]
    rw [← Nat.card_congr (Place.stabilizerEquiv hwp).toEquiv,
      Place.card_stabilizer, show wp.place.relDeg (algebraMap K L) =
        w.relE (algebraMap K L) * w.relF (algebraMap K L) from
          Arith.FinPlace.relDeg_fin _ w, he, one_mul]
  have hσ_pow : σ ^ d = 1 := by
    rw [← hcard_G]
    exact pow_card_eq_one'
  have hcard_kw : Nat.card k_w = Nat.card k_v ^ d := by
    dsimp [k_w, k_v, O_w, O_v, d]
    rw [wp.card_res, vp.card_res]
    exact Arith.FinPlace.absNorm_relF hw_fin
  have hbarAlg_σ : barAlg σ = qPowerFrobAlgHom k_v k_w := by
    let : Fintype k_v := Fintype.ofFinite k_v
    let : Module.Finite k_v k_w := Module.Finite.of_finite
    let : Algebra.IsAlgebraic k_v k_w := Algebra.IsAlgebraic.of_finite k_v k_w
    have heq : barEquiv σ = FiniteField.frobeniusAlgEquivOfAlgebraic k_v k_w := by
      change Automorphic.Shintani.Congruence.actualResidueFrobHom hwp
        ((Place.stabilizerEquiv hwp).symm ((Place.stabilizerEquiv hwp) g₀_stab)) = _
      rw [MulEquiv.symm_apply_apply]
      exact Automorphic.Shintani.Congruence.actualResidueFrobHom_arithmetic hwp hg₀
    ext r
    change (barEquiv σ) r = qPowerFrobAlgHom k_v k_w r
    rw [heq, qPowerFrobAlgHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
      Nat.card_eq_fintype_card]
  let redRep : Rep ℤ G :=
    Rep.res barEquiv (finiteFieldPointRep k_v k_w (V_v.reduction O_v).toAffine)
  have _ : Subsingleton (groupCohomology.H1 redRep) := by
    refine frobCyclicH1_subsingleton k_v k_w (V_v.reduction O_v).toAffine
      redRep (AddEquiv.refl _) σ hσ_gen d hσ_pow hcard_kw fun P => ?_
    change Point.map (W' := (V_v.reduction O_v).toAffine) (barAlg σ) P =
      frobPointEndo k_v k_w (V_v.reduction O_v).toAffine P
    unfold frobPointEndo
    rw [hbarAlg_σ]
  let π_A : A →+ ((V_v.reduction O_v).toAffine⁄k_w).Point := π_w
  have hπ_A_equivariant (τ : G) (P : A) :
      π_A (A.ρ τ P) = Point.map (W' := (V_v.reduction O_v).toAffine) (barAlg τ) (π_A P) :=
    hπ_w_equivariant τ P
  intro c hc
  induction c using H1_induction_on with
  | h z =>
    have hz : ∀ τ₁ τ₂ : G, (z : G → A) (τ₁ * τ₂) =
        A.ρ τ₁ ((z : G → A) τ₂) + (z : G → A) τ₁ :=
      (mem_cocycles₁_iff (z : G → A)).mp z.prop
    let zbarFun : G → redRep := fun τ => π_A ((z : G → A) τ)
    have hzbar_mem : zbarFun ∈ cocycles₁ redRep := by
      rw [mem_cocycles₁_iff]
      intro τ₁ τ₂
      change π_A ((z : G → A) (τ₁ * τ₂)) =
        Point.map (W' := (V_v.reduction O_v).toAffine) (barAlg τ₁) (π_A ((z : G → A) τ₂)) +
          π_A ((z : G → A) τ₁)
      rw [hz τ₁ τ₂, map_add, hπ_A_equivariant]
    have hzbar_zero : H1π redRep ⟨zbarFun, hzbar_mem⟩ = 0 := Subsingleton.elim _ _
    rw [H1π_eq_zero_iff] at hzbar_zero
    obtain ⟨qbar_w, hqbar_w⟩ := hzbar_zero
    let qbar_pt : ((V_v.reduction O_v).toAffine⁄k_w).Point := qbar_w
    obtain ⟨Q₀_raw, hQ₀_raw⟩ := hπ_w_surj qbar_pt
    let Q₀ : A := Q₀_raw
    have hQ₀ : π_A Q₀ = qbar_pt := hQ₀_raw
    let z₁Fun : G → A := fun τ => (z : G → A) τ - (A.ρ τ Q₀ - Q₀)
    have hz₁_mem : z₁Fun ∈ cocycles₁ A := by
      rw [mem_cocycles₁_iff]
      intro τ₁ τ₂
      dsimp [z₁Fun]
      have hmulQ : A.ρ (τ₁ * τ₂) Q₀ = A.ρ τ₁ (A.ρ τ₂ Q₀) := by
        rw [map_mul]
        rfl
      rw [hz τ₁ τ₂, hmulQ, map_sub, map_sub]
      abel
    let z₁ : cocycles₁ A := ⟨z₁Fun, hz₁_mem⟩
    have hz_eq_z₁ : H1π A z = H1π A z₁ := by
      rw [← sub_eq_zero, ← map_sub, H1π_eq_zero_iff]
      refine ⟨Q₀, funext fun τ => ?_⟩
      change A.ρ τ Q₀ - Q₀ = (z : G → A) τ - ((z : G → A) τ - (A.ρ τ Q₀ - Q₀))
      abel
    have hz₁_ker (τ : G) : π_A ((z₁ : G → A) τ) = 0 := by
      change π_A ((z : G → A) τ - (A.ρ τ Q₀ - Q₀)) = 0
      rw [map_sub, map_sub, hπ_A_equivariant, hQ₀]
      have hτ := congrFun hqbar_w τ
      change Point.map (W' := (V_v.reduction O_v).toAffine) (barAlg τ) qbar_pt - qbar_pt =
        π_A ((z : G → A) τ) at hτ
      rw [hτ, sub_self]
    have hz₁_disc (τ : G) : ((z₁ : G → A) τ : V_w.toAffine.Point) ∈
        placeNativeFormalDisc wp V_w :=
      (hπ_w_ker _).mp (hz₁_ker τ)
    rw [hz_eq_z₁] at hc ⊢
    rw [← map_nsmul, H1π_eq_zero_iff] at hc
    obtain ⟨B_raw, hB⟩ := hc
    let B : A := B_raw
    have hB_eq (τ : G) : A.ρ τ B - B = (p ^ k) • (z₁ : G → A) τ := congrFun hB τ
    have hB_lang : π_A B ∈ (langPointEndo k_v k_w (V_v.reduction O_v).toAffine).ker := by
      rw [AddMonoidHom.mem_ker]
      change frobPointEndo k_v k_w (V_v.reduction O_v).toAffine (π_A B) - π_A B = 0
      have hact_σ : frobPointEndo k_v k_w (V_v.reduction O_v).toAffine (π_A B) =
          π_A (A.ρ σ B) := by
        rw [hπ_A_equivariant σ B]
        unfold frobPointEndo
        rw [hbarAlg_σ]
      rw [hact_σ, ← map_sub, hB_eq σ, map_nsmul, hz₁_ker σ, nsmul_zero]
    rw [langPointEndo_ker, ← baseChangePointHom_range_eq k_w (V_v.reduction O_v)] at hB_lang
    obtain ⟨q₀, hq₀⟩ := hB_lang
    obtain ⟨B₀, hB₀⟩ := hred_v_surj q₀
    let B₀_A : A := bc_vw B₀
    let B₁ : A := B - B₀_A
    have hB₀_fix (τ : G) : A.ρ τ B₀_A = B₀_A := by
      cases B₀ with
      | zero => exact map_zero (A.ρ τ)
      | some x y hns =>
        obtain ⟨hns', hmap0⟩ := baseChangePointHom_some wp.place.Completion V_v hns
        change Point.map (W' := V_v.toAffine) τ.toAlgHom (bc_vw (Point.some x y hns)) =
          bc_vw (Point.some x y hns)
        rw [hmap0, Point.map_some, Point.some.injEq]
        exact ⟨τ.commutes x, τ.commutes y⟩
    have hB₁_cob (τ : G) : A.ρ τ B₁ - B₁ = (p ^ k) • (z₁ : G → A) τ := by
      dsimp [B₁]
      rw [map_sub, hB₀_fix τ]
      calc (A.ρ τ B - B₀_A) - (B - B₀_A)
          = A.ρ τ B - B := by abel
        _ = (p ^ k) • (z₁ : G → A) τ := hB_eq τ
    have hB₁_disc : (B₁ : V_w.toAffine.Point) ∈ placeNativeFormalDisc wp V_w := by
      apply (hπ_w_ker _).mp
      change π_A (B - B₀_A) = 0
      rw [map_sub]
      have hbc_red : π_A B₀_A = bc_red q₀ := by
        rw [← hB₀]
        exact hπ_w_baseChange B₀
      rw [hbc_red, hq₀, sub_self]
    have hndvd : ¬ ℓ ∣ p ^ k := by
      intro hdvd
      have hprime_ℓ : Nat.Prime ℓ := Fact.out
      have hdvd_p : ℓ ∣ p := hprime_ℓ.dvd_of_dvd_pow hdvd
      have heq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hprime_ℓ (Fact.out : p.Prime)).mp hdvd_p
      exact hp heq
    let eDisc := placeNativeFormalDiscMulEquiv wp V_w (p ^ k) hndvd
    let C₁ : placeNativeFormalDisc wp V_w := eDisc.symm ⟨(B₁ : V_w.toAffine.Point), hB₁_disc⟩
    let C₁_A : A := C₁.val
    have hC₁_mul : (p ^ k) • C₁_A = B₁ := by
      have h := eDisc.apply_symm_apply ⟨(B₁ : V_w.toAffine.Point), hB₁_disc⟩
      exact congrArg Subtype.val h
    have hC₁_ker : π_A C₁_A = 0 := (hπ_w_ker C₁.val).mpr C₁.prop
    have hC₁_act_ker (τ : G) : π_A (A.ρ τ C₁_A) = 0 := by
      rw [hπ_A_equivariant, hC₁_ker, map_zero]
    rw [H1π_eq_zero_iff]
    refine ⟨C₁_A, funext fun τ => ?_⟩
    let diff_A : A := (A.ρ τ C₁_A - C₁_A) - (z₁ : G → A) τ
    have hdiff_disc : (diff_A : V_w.toAffine.Point) ∈ placeNativeFormalDisc wp V_w := by
      apply (hπ_w_ker _).mp
      change π_A ((A.ρ τ C₁_A - C₁_A) - (z₁ : G → A) τ) = 0
      rw [map_sub, map_sub, hC₁_act_ker τ, hC₁_ker, hz₁_ker τ, sub_self, sub_self]
    have hmul_zero_A : (p ^ k) • diff_A = 0 := by
      dsimp [diff_A]
      rw [smul_sub, smul_sub, ← map_nsmul (A.ρ τ) (p ^ k) C₁_A, hC₁_mul, hB₁_cob τ, sub_self]
    let D : placeNativeFormalDisc wp V_w := ⟨(diff_A : V_w.toAffine.Point), hdiff_disc⟩
    have hD_map : eDisc D = 0 := Subtype.ext hmul_zero_A
    have hzero : diff_A = 0 := congrArg Subtype.val (eDisc.map_eq_zero_iff.mp hD_map)
    exact sub_eq_zero.mp hzero

/-- **Unramified good-reduction prime-to-`ℓ` local `H¹` vanishing**
(Mazur, *Invent. Math.* 18 (1972), Proposition 4.3; Milne, *Arithmetic Duality Theorems*,
Proposition I.3.8; finite-layer analogue of Greenberg, LNM 1716 (1999), Lemma 3.3):
at any finite place `w | v` of a finite Galois extension `L / K` of number fields such that
`L / K` is unramified at `w` (`w.relE = 1`), `W` has an integral good model at `v`, and the
residue characteristic `v.resPrime` differs from the prime `p`, the `p`-primary torsion of
`H¹(Gal(L_w / K_v), W(L_w))` vanishes. -/
theorem unramifiedGoodReduction_localCompletionH1_primaryTorsion_eq_zero
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    {v : FinPlace K} {w : FinPlace L}
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : integralGoodModelAt W (Place.fin v))
    {p : ℕ} [Fact p.Prime] (hp : v.resPrime.val ≠ p) (k : ℕ) :
    letI := Place.mapAlgebra _ hw
    ∀ c : groupCohomology.H1 (localCompletionPointRep hw W),
      (p ^ k) • c = 0 → c = 0 := by
  have hw_fin : w.comap (algebraMap K L) = v := Place.fin.inj hw
  let ℓ := v.resPrime.val
  have _ : Fact ℓ.Prime := ⟨v.resPrime.property⟩
  have hw_prime : w.resPrime.val = ℓ := by
    dsimp [ℓ]
    rw [← hw_fin]
    exact congrArg Subtype.val (w.resPrime_comap (algebraMap K L)).symm
  let vp : PPlace K ℓ := ⟨v, rfl⟩
  let wp : PPlace L ℓ := ⟨w, hw_prime⟩
  exact pplace_unramifiedGoodReduction_H1_primaryTorsion_eq_zero vp wp hw hw_fin he W hgood hp k

end LocalGaloisCohomology

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
