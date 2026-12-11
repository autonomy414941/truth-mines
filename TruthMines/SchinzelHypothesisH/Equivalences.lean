import Mathlib.NumberTheory.LSeries.PrimesInAP
import TruthMines.SchinzelHypothesisH.FixedDivisorCriterion

/-!
# Self-Strengthening Equivalences, Coprime-Progression Amplification, and Unconditional Linear Dirichlet Slice of Hypothesis H

This module proves three non-weakening reductions and unconditional theorems for Schinzel's
Hypothesis H:

1. **Affine Progression Closure (`isSchinzelTupleZ_image_affineComp`)**:
   For any Schinzel tuple `F`, any modulus `q > 0`, and any residue `r ∈ ℤ` such that `q` is
   coprime to `|P_F(r)|`, the affine pullback `{f(q X + r) : f ∈ F}` is again a `ℤ`-irreducible
   Schinzel tuple of the same cardinality.
2. **Three-Way Non-Weakening Equivalence
   (`schinzelHypothesisH_iff_atLeastOneNat`, `schinzelHypothesisH_iff_coprimeProgressionsDistinct`)**:
   - The single-witness statement (`∀ F, IsSchinzelTupleZ F → ∃ n : ℕ, IsSimultaneousPrimeAt F n`)
     is strictly equivalent to full `SchinzelHypothesisH` (`Set.Infinite`).
   - Full `SchinzelHypothesisH` is strictly equivalent to the strengthened statement producing
     infinitely many `m : ℕ` in **every** coprime progression `q m + r` at which all polynomials
     `f ∈ F` take **pairwise distinct** positive prime values.
3. **Unconditional `(k = 1, deg = 1)` Theorem (`schinzel_singleton_degree_one_unconditional`)**:
   Every singleton Schinzel tuple `{f}` of degree `1` takes positive prime values at infinitely
   many `n : ℕ`, deduced unconditionally from Dirichlet's theorem on primes in arithmetic
   progressions (`Nat.forall_exists_prime_gt_and_modEq`).
-/

set_option autoImplicit false

namespace TruthMines.SchinzelHypothesisH

open Polynomial

noncomputable section

/-- Affine linear polynomial `q X + r ∈ ℤ[X]` for `q : ℕ` and `r : ℤ`. -/
def affinePoly (q : ℕ) (r : ℤ) : ℤ[X] :=
  C (q : ℤ) * X + C r

@[simp]
theorem eval_affinePoly (q : ℕ) (r n : ℤ) :
    (affinePoly q r).eval n = (q : ℤ) * n + r := by
  simp [affinePoly]

theorem eval_comp_affinePoly (f : ℤ[X]) (q : ℕ) (r n : ℤ) :
    (f.comp (affinePoly q r)).eval n = f.eval ((q : ℤ) * n + r) := by
  rw [Polynomial.eval_comp, eval_affinePoly]

theorem natDegree_affinePoly {q : ℕ} (hq : 0 < q) (r : ℤ) :
    (affinePoly q r).natDegree = 1 := by
  unfold affinePoly
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hq0]

theorem leadingCoeff_affinePoly {q : ℕ} (hq : 0 < q) (r : ℤ) :
    (affinePoly q r).leadingCoeff = (q : ℤ) := by
  rw [Polynomial.leadingCoeff, natDegree_affinePoly hq r]
  unfold affinePoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero]

theorem natDegree_comp_affinePoly (f : ℤ[X]) {q : ℕ} (hq : 0 < q) (r : ℤ) :
    (f.comp (affinePoly q r)).natDegree = f.natDegree := by
  rw [Polynomial.natDegree_comp, natDegree_affinePoly hq r, mul_one]

theorem leadingCoeff_comp_affinePoly (f : ℤ[X]) {q : ℕ} (hq : 0 < q) (r : ℤ) :
    (f.comp (affinePoly q r)).leadingCoeff = f.leadingCoeff * (q : ℤ) ^ f.natDegree := by
  have hdeg : (affinePoly q r).natDegree ≠ 0 := by
    rw [natDegree_affinePoly hq r]; decide
  rw [Polynomial.leadingCoeff_comp hdeg, leadingCoeff_affinePoly hq r]

private noncomputable def ratAffineEquiv {q : ℕ} (hq : 0 < q) (r : ℤ) : ℚ[X] ≃+* ℚ[X] := by
  let g : ℚ[X] := C (q : ℚ) * X + C (r : ℚ)
  let gInv : ℚ[X] := C (q : ℚ)⁻¹ * (X - C (r : ℚ))
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hg_inv : g.comp gInv = X := by
    dsimp [g, gInv]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hqQ, Polynomial.C_1, one_mul, sub_add_cancel]
  have hinv_g : gInv.comp g = X := by
    dsimp [g, gInv]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hqQ,
      Polynomial.C_1, one_mul]
  exact
    { toFun := fun p => p.comp g
      invFun := fun p => p.comp gInv
      left_inv := fun p => by dsimp; rw [Polynomial.comp_assoc, hg_inv, Polynomial.comp_X]
      right_inv := fun p => by dsimp; rw [Polynomial.comp_assoc, hinv_g, Polynomial.comp_X]
      map_mul' := fun p₁ p₂ => by simp [Polynomial.mul_comp]
      map_add' := fun p₁ p₂ => by simp [Polynomial.add_comp] }

private theorem map_rat_comp_affinePoly (f : ℤ[X]) {q : ℕ} (hq : 0 < q) (r : ℤ) :
    (f.comp (affinePoly q r)).map (Int.castRingHom ℚ) =
      ratAffineEquiv hq r (f.map (Int.castRingHom ℚ)) := by
  rw [Polynomial.map_comp]
  congr 1
  unfold affinePoly
  simp

theorem comp_affinePoly_injective {q : ℕ} (hq : 0 < q) (r : ℤ) :
    Function.Injective (fun f : ℤ[X] => f.comp (affinePoly q r)) := by
  intro f₁ f₂ heq
  have hmap : (f₁.comp (affinePoly q r)).map (Int.castRingHom ℚ) =
      (f₂.comp (affinePoly q r)).map (Int.castRingHom ℚ) := congr_arg _ heq
  rw [map_rat_comp_affinePoly f₁ hq r, map_rat_comp_affinePoly f₂ hq r] at hmap
  have hmap_eq := (ratAffineEquiv hq r).injective hmap
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_eq

/-- **Affine Progression Closure of Schinzel Tuples**:
If `F` is a `ℤ`-irreducible Schinzel tuple, `q > 0`, and `q` is coprime to `|P_F(r)|`, then
`F.image (fun f => f.comp (q X + r))` is again a `ℤ`-irreducible Schinzel tuple of cardinality
`F.card`. -/
theorem isSchinzelTupleZ_image_affineComp {F : Finset ℤ[X]} (hF : IsSchinzelTupleZ F)
    {q : ℕ} (hq : 0 < q) (r : ℤ)
    (hcop : Nat.Coprime q ((prodPoly F).eval r).natAbs) :
    IsSchinzelTupleZ (F.image (fun f : ℤ[X] => f.comp (affinePoly q r))) ∧
      (F.image (fun f : ℤ[X] => f.comp (affinePoly q r))).card = F.card := by
  have hinj := comp_affinePoly_injective hq r
  refine ⟨?_, Finset.card_image_of_injective F hinj⟩
  rw [isSchinzelTupleZ_iff_isSchinzelTupleQ]
  have hFQ : IsSchinzelTupleQ F := isSchinzelTupleZ_iff_isSchinzelTupleQ.mp hF
  have hnoFixed : HasNoFixedPrimeDivisor (F.image (fun f : ℤ[X] => f.comp (affinePoly q r))) := by
    intro p hp
    by_cases hpq : p ∣ q
    · refine ⟨0, ?_⟩
      rw [Finset.prod_image (fun _ _ _ _ h => hinj h)]
      simp only [eval_comp_affinePoly, mul_zero, zero_add, ← eval_prodPoly]
      intro hdvd
      have hnat_dvd : p ∣ ((prodPoly F).eval r).natAbs := Int.ofNat_dvd_left.mp hdvd
      have hdvd_gcd : p ∣ Nat.gcd q ((prodPoly F).eval r).natAbs := Nat.dvd_gcd hpq hnat_dvd
      rw [hcop] at hdvd_gcd
      exact hp.not_dvd_one hdvd_gcd
    · obtain ⟨n₀, hn₀⟩ := hF.2 p hp
      rw [← eval_prodPoly] at hn₀
      have : Fact p.Prime := ⟨hp⟩
      have hqp_ne : (q : ZMod p) ≠ 0 := by
        intro h0
        exact hpq ((ZMod.natCast_eq_zero_iff q p).mp h0)
      let x : ZMod p := (q : ZMod p)⁻¹ * ((n₀ - r : ℤ) : ZMod p)
      let m₀ : ℤ := (x.val : ℤ)
      refine ⟨m₀, ?_⟩
      rw [Finset.prod_image (fun _ _ _ _ h => hinj h)]
      simp only [eval_comp_affinePoly, ← eval_prodPoly]
      have hmod : (p : ℤ) ∣ ((q : ℤ) * m₀ + r) - n₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hx_cast : (m₀ : ZMod p) = x := by
          dsimp [m₀]; simp
        push_cast
        rw [hx_cast]
        dsimp [x]
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ hqp_ne, one_mul]
        ring
      rwa [dvd_eval_iff_of_dvd_sub (prodPoly F) hmod]
  refine ⟨?_, hnoFixed⟩
  intro g hg
  rw [Finset.mem_image] at hg
  rcases hg with ⟨f, hf, rfl⟩
  obtain ⟨hdeg, hlc, hirrQ⟩ := hFQ.1 f hf
  refine ⟨?_, ?_, ?_⟩
  · rwa [natDegree_comp_affinePoly f hq r]
  · rw [leadingCoeff_comp_affinePoly f hq r]
    have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    exact mul_pos hlc (pow_pos hq_pos _)
  · rw [map_rat_comp_affinePoly f hq r]
    exact (MulEquiv.irreducible_iff (ratAffineEquiv hq r).toMulEquiv).mpr hirrQ

/-! ## Non-Weakening Self-Strengthening Equivalences -/

/-- Single-witness variant of Hypothesis H: every Schinzel tuple admits **at least one** `n : ℕ`
at which all polynomials in `F` simultaneously take positive prime values. -/
def HypothesisHAtLeastOneNat : Prop :=
  ∀ F : Finset ℤ[X], IsSchinzelTupleZ F →
    ∃ n : ℕ, IsSimultaneousPrimeAt F (n : ℤ)

/-- Strengthened coprime-progression & pairwise-distinct-primes variant of Hypothesis H. -/
def HypothesisHCoprimeProgressionsDistinct : Prop :=
  ∀ F : Finset ℤ[X], IsSchinzelTupleZ F →
    ∀ (q : ℕ), 0 < q → ∀ (r : ℤ), Nat.Coprime q ((prodPoly F).eval r).natAbs →
      Set.Infinite
        {m : ℕ | IsSimultaneousPrimeAt F ((q : ℤ) * (m : ℤ) + r) ∧
          Set.InjOn (fun f : ℤ[X] => f.eval ((q : ℤ) * (m : ℤ) + r)) (F : Set ℤ[X])}

/-- **Self-Strengthening Single-Witness Equivalence (`AtLeastOneNat ↔ InfinitelyMany`)**:
Existence of at least one simultaneous prime evaluation in `ℕ` for every Schinzel tuple is
strictly equivalent to full `HypothesisH` (`Set.Infinite`). -/
theorem hypothesisH_iff_atLeastOneNat :
    HypothesisH ↔ HypothesisHAtLeastOneNat := by
  constructor
  · intro h F hF
    exact (h F hF).nonempty
  · intro h1 F hF
    rw [Set.infinite_iff_exists_gt]
    intro N
    have hshift : IsSchinzelTupleZ (F.image (fun f : ℤ[X] => f.comp (affinePoly 1 ((N + 1 : ℕ) : ℤ)))) :=
      (isSchinzelTupleZ_image_affineComp hF Nat.one_pos ((N + 1 : ℕ) : ℤ)
        (Nat.coprime_one_left _)).1
    obtain ⟨m, hm⟩ := h1 _ hshift
    refine ⟨m + N + 1, ?_, by omega⟩
    intro f hf
    have hmem : f.comp (affinePoly 1 ((N + 1 : ℕ) : ℤ)) ∈
        F.image (fun g : ℤ[X] => g.comp (affinePoly 1 ((N + 1 : ℕ) : ℤ))) :=
      Finset.mem_image_of_mem _ hf
    have hpm := hm _ hmem
    rw [eval_comp_affinePoly] at hpm
    have heq : ((1 : ℕ) : ℤ) * (m : ℤ) + ((N + 1 : ℕ) : ℤ) = ((m + N + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rwa [heq] at hpm

/-- **Coprime Arithmetic-Progression & Pairwise-Distinct Primes Equivalence**:
Full `HypothesisH` is strictly equivalent to producing infinitely many simultaneous
**pairwise distinct** prime evaluations along every coprime arithmetic progression `q m + r`. -/
theorem hypothesisH_iff_coprimeProgressionsDistinct :
    HypothesisH ↔ HypothesisHCoprimeProgressionsDistinct := by
  classical
  constructor
  · intro h F hF q hq r hcop
    let G : Finset ℤ[X] := F.image (fun f : ℤ[X] => f.comp (affinePoly q r))
    have hG : IsSchinzelTupleZ G := (isSchinzelTupleZ_image_affineComp hF hq r hcop).1
    have hinfG : Set.Infinite {m : ℕ | IsSimultaneousPrimeAt G (m : ℤ)} := h G hG
    have hprim_iff : ∀ m : ℕ,
        IsSimultaneousPrimeAt G (m : ℤ) ↔
          IsSimultaneousPrimeAt F ((q : ℤ) * (m : ℤ) + r) := by
      intro m
      constructor
      · intro hm f hf
        have := hm (f.comp (affinePoly q r)) (Finset.mem_image_of_mem _ hf)
        rwa [eval_comp_affinePoly] at this
      · intro hm g hg
        rw [Finset.mem_image] at hg
        rcases hg with ⟨f, hf, rfl⟩
        rw [eval_comp_affinePoly]
        exact hm f hf
    have hinf_ap : Set.Infinite {m : ℕ | IsSimultaneousPrimeAt F ((q : ℤ) * (m : ℤ) + r)} := by
      simpa [hprim_iff] using hinfG
    -- Exclude the finite set of collision integers where two distinct `f₁, f₂ ∈ F` agree.
    let collInt : Finset ℤ :=
      F.biUnion fun f₁ => (F.erase f₁).biUnion fun f₂ => (f₁ - f₂).roots.toFinset
    have hcoll_fin : Set.Finite {m : ℕ | ((q : ℤ) * (m : ℤ) + r) ∈ (collInt : Set ℤ)} := by
      let ψ : ℕ → ℤ := fun m => (q : ℤ) * (m : ℤ) + r
      have hψ_inj : Function.Injective ψ := by
        intro m₁ m₂ heq
        dsimp [ψ] at heq
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
        have : (m₁ : ℤ) = (m₂ : ℤ) := mul_left_cancel₀ hqZ.ne' (by linarith)
        exact_mod_cast this
      exact (collInt.finite_toSet).preimage hψ_inj.injOn
    have hdiff_inf :
        Set.Infinite ({m : ℕ | IsSimultaneousPrimeAt F ((q : ℤ) * (m : ℤ) + r)} \
          {m : ℕ | ((q : ℤ) * (m : ℤ) + r) ∈ (collInt : Set ℤ)}) :=
      hinf_ap.sdiff hcoll_fin
    refine hdiff_inf.mono ?_
    rintro m ⟨hsim, hnot_coll⟩
    refine ⟨hsim, ?_⟩
    intro f₁ hf₁ f₂ hf₂ heval
    by_contra hne
    apply hnot_coll
    change ((q : ℤ) * (m : ℤ) + r) ∈ collInt
    dsimp [collInt]
    rw [Finset.mem_biUnion]
    refine ⟨f₁, hf₁, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨f₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hf₂⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    exact heval
  · intro h F hF
    have h1 := h F hF 1 Nat.one_pos 0 (Nat.coprime_one_left _)
    refine h1.mono ?_
    rintro m ⟨hsim, _⟩
    simpa using hsim

/-! ## Unconditional Proof of the `(k = 1, deg = 1)` Slice via Dirichlet's Theorem -/

/-- **Unconditional Single-Linear-Polynomial Case of Schinzel's Hypothesis H**:
Every singleton Schinzel tuple `{f}` with `f.natDegree = 1` takes positive prime values at
infinitely many `n : ℕ`. -/
theorem schinzel_singleton_degree_one_unconditional {f : ℤ[X]}
    (hf : IsSchinzelTupleZ {f}) (hdeg : f.natDegree = 1) :
    Set.Infinite {n : ℕ | IsPositivePrimeInt (f.eval (n : ℤ))} := by
  have hlc_pos : 0 < f.leadingCoeff := (hf.1 f (Finset.mem_singleton_self f)).2.1
  let a : ℤ := f.coeff 1
  let b : ℤ := f.coeff 0
  have ha_eq : a = f.leadingCoeff := by
    dsimp [a]; rw [Polynomial.leadingCoeff, hdeg]
  have ha_pos : 0 < a := by rwa [ha_eq]
  have hf_eval : ∀ x : ℤ, f.eval x = a * x + b := by
    intro x
    have hform : f = C a * X + C b := by
      dsimp [a, b]
      conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one]
      ring
    rw [hform]
    simp
  let q : ℕ := a.toNat
  have hq_eq : (q : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have hq_pos : 0 < q := by
    have : (0 : ℤ) < (q : ℤ) := by rwa [hq_eq]
    exact_mod_cast this
  -- Shift by `k₀ = b.natAbs + 1` so `c_z = a * k₀ + b ≥ k₀ ≥ 1`.
  let k₀ : ℕ := b.natAbs + 1
  let c_z : ℤ := a * (k₀ : ℤ) + b
  have hc_pos : 0 < c_z := by
    dsimp [c_z, k₀]
    have hb_ge : -(b.natAbs : ℤ) ≤ b := by omega
    have ha_ge1 : (1 : ℤ) ≤ a := ha_pos
    nlinarith
  let c : ℕ := c_z.toNat
  have hc_eq : (c : ℤ) = c_z := Int.toNat_of_nonneg hc_pos.le
  have hcop : c.Coprime q := by
    by_contra hncop
    have hg_ne1 : Nat.gcd c q ≠ 1 := hncop
    let p : ℕ := (Nat.gcd c q).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hg_ne1
    have hp_c : p ∣ c := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left c q)
    have hp_q : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right c q)
    have hp_a : (p : ℤ) ∣ a := by
      rw [← hq_eq]; exact Int.ofNat_dvd.mpr hp_q
    have hp_cz : (p : ℤ) ∣ c_z := by
      rw [← hc_eq]; exact Int.ofNat_dvd.mpr hp_c
    have hp_b : (p : ℤ) ∣ b := by
      have : b = c_z - a * (k₀ : ℤ) := by dsimp [c_z]; ring
      rw [this]
      exact dvd_sub hp_cz (dvd_mul_of_dvd_left hp_a _)
    obtain ⟨n, hn⟩ := hf.2 p hp
    rw [Finset.prod_singleton, hf_eval n] at hn
    exact hn (dvd_add (dvd_mul_of_dvd_left hp_a n) hp_b)
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨P, hP_gt, hP_prime, hP_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (q * N + c) hq_pos.ne' hcop
  have hP_ge_c : c ≤ P := by omega
  have hq_dvd : q ∣ P - c := (Nat.modEq_iff_dvd' hP_ge_c).mp hP_mod.symm
  rcases hq_dvd with ⟨m, hm⟩
  have hm_gt : N < m := by
    by_contra hle
    push Not at hle
    have : q * m ≤ q * N := Nat.mul_le_mul_left q hle
    omega
  refine ⟨m + k₀, ?_, by omega⟩
  have heval_P : f.eval ((m + k₀ : ℕ) : ℤ) = (P : ℤ) := by
    rw [hf_eval]
    have hP_eq : P = q * m + c := by omega
    calc a * ((m + k₀ : ℕ) : ℤ) + b
      _ = a * (m : ℤ) + (a * (k₀ : ℤ) + b) := by push_cast; ring
      _ = (q : ℤ) * (m : ℤ) + (c : ℤ) := by rw [hq_eq, hc_eq]
      _ = (P : ℤ) := by rw [hP_eq]; push_cast; ring
  change IsPositivePrimeInt (f.eval ((m + k₀ : ℕ) : ℤ))
  rw [heval_P]
  exact isPositivePrimeInt_iff_exists_natPrime.mpr ⟨P, hP_prime, rfl⟩

end

end TruthMines.SchinzelHypothesisH
