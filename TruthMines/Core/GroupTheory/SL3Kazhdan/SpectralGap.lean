/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TruthMines.Core.GroupTheory.SL3Kazhdan.Soundness

/-!
# Uniform Kazhdan Spectral Gap and `t`-Step Lazy-Walk Contraction on `SL₃(𝔽_p)`

Pushes the certified integer group-ring sum-of-squares identity
`8192 Δ² - 1024 Δ = B₂ᵀ G_ℤ B₂ ⪰ 0` from `SL₃(ℤ)` to every prime quotient
`SL₃(𝔽_p) = Matrix.SpecialLinearGroup (Fin 3) (ZMod p)` and derives uniform spectral expansion:

* `kazhdan_sos_ineq_modp`: for every prime `p` and `f : SL₃(𝔽_p) → ℝ`,
  `1024 * (f ⬝ᵥ (lapMat p *ᵥ f)) ≤ 8192 * ((lapMat p *ᵥ f) ⬝ᵥ (lapMat p *ᵥ f))`;
* `eq_const_of_lapMat_mulVec_eq_zero`: combined with elementary transvection generation
  `sl3_top_eq_closure_transvections p`, the kernel of `lapMat p` consists strictly of constant
  functions;
* `lapMat_eigenvalue_bounds`: every nonzero eigenvalue `λ` of `lapMat p` satisfies
  `1 / 8 ≤ λ ≤ 24`;
* `norm_sq_lazyWalkMat_pow_mulVec_le`, `right_lazyWalk_expander_mixing`, and
  `left_lazyWalk_expander_mixing`: the `24`-regular lazy walk
  `lazyWalkMat p = I - (1 / 24) • lapMat p` (realized explicitly by the `24^t`-tuple of `t`-step
  paths `LazyWalkIdx t` with syntactic path-inversion involution `LazyWalkIdx.inv`) contracts every
  mean-zero function in `ℓ₂` by at most `(191 / 192) ^ t` on both the right and left Cayley graphs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.GroupTheory.SL3Kazhdan

open Matrix
open scoped BigOperators

/-- Finite simple/quasi-simple matrix group `SL₃(𝔽_p)` over `ZMod p`. -/
abbrev SL3Fp (p : ℕ) : Type :=
  Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

/-- Reduction homomorphism `SL₃(ℤ) →* SL₃(𝔽_p)`. -/
def modpHom (p : ℕ) : Matrix.SpecialLinearGroup (Fin 3) ℤ →* SL3Fp p :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))

@[simp]
theorem modpHom_b1Gen_zero (p : ℕ) : modpHom p (b1Gen 0) = 1 := by
  rw [b1Gen_zero, map_one]

theorem modpHom_b1Gen_succ (p : ℕ) (j : Fin 12) :
    modpHom p (b1Gen ⟨j.val + 1, by omega⟩) =
      transvectionSL3 (ZMod p) (transvectionList j) := by
  rw [b1Gen_succ j]
  exact map_intCast_transvectionSL3 (ZMod p) (transvectionList j)

theorem modpHom_b1Gen_inv (p : ℕ) (i : Fin 13) :
    modpHom p (b1Gen (b1InvFin i)) = (modpHom p (b1Gen i))⁻¹ := by
  rw [← b1Gen_inv i, map_inv]

theorem lapCoeff_b1InvFin (i : Fin 13) : lapCoeff (b1InvFin i) = lapCoeff i := by
  rw [← cast_lapCoeffZ (b1InvFin i), ← cast_lapCoeffZ i, lapCoeffZ_b1InvFin i]

/-! ## 1. Unnormalized Right-Cayley Laplacian `lapMat p` on `SL₃(𝔽_p)` -/

/-- Unnormalized 12-transvection right-Cayley Laplacian `Δ = 12 I - ∑_{s ∈ S} R_{T_s}` on
`SL₃(𝔽_p)`. -/
def lapMat (p : ℕ) [Fact p.Prime] : Matrix (SL3Fp p) (SL3Fp p) ℝ :=
  Matrix.of fun x y =>
    ∑ i : Fin 13, if x * modpHom p (b1Gen i) = y then lapCoeff i else 0

theorem lapMat_mulVec (p : ℕ) [Fact p.Prime] (f : SL3Fp p → ℝ) (x : SL3Fp p) :
    (lapMat p *ᵥ f) x = ∑ i : Fin 13, lapCoeff i * f (x * modpHom p (b1Gen i)) := by
  change (∑ y : SL3Fp p,
    (∑ i : Fin 13, if x * modpHom p (b1Gen i) = y then lapCoeff i else 0) * f y) = _
  have hexp : ∀ y : SL3Fp p,
      (∑ i : Fin 13, if x * modpHom p (b1Gen i) = y then lapCoeff i else 0) * f y =
      ∑ i : Fin 13, if x * modpHom p (b1Gen i) = y then lapCoeff i * f y else 0 := by
    intro y
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem lapMat_mulVec_eq_sub_transvections (p : ℕ) [Fact p.Prime]
    (f : SL3Fp p → ℝ) (x : SL3Fp p) :
    (lapMat p *ᵥ f) x =
      12 * f x - ∑ s : TransvectionIdx, f (x * transvectionSL3 (ZMod p) s) := by
  rw [lapMat_mulVec, Fin.sum_univ_succ]
  have h0 : lapCoeff 0 * f (x * modpHom p (b1Gen 0)) = 12 * f x := by
    simp [lapCoeff]
  rw [h0]
  let e : Fin 12 ≃ TransvectionIdx :=
    Equiv.ofBijective transvectionList transvectionList_bijective
  have hsum : (∑ j : Fin 12, lapCoeff j.succ * f (x * modpHom p (b1Gen j.succ))) =
      -(∑ s : TransvectionIdx, f (x * transvectionSL3 (ZMod p) s)) := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro j _
    have hsucc : j.succ = (⟨j.val + 1, by omega⟩ : Fin 13) := rfl
    have hc : lapCoeff j.succ = -1 := by simp [lapCoeff]
    have he : e j = transvectionList j := rfl
    rw [hc, hsucc, modpHom_b1Gen_succ p j, he]
    ring
  rw [hsum, sub_eq_add_neg]

theorem lapMat_symm_apply (p : ℕ) [Fact p.Prime] (x y : SL3Fp p) :
    lapMat p y x = lapMat p x y := by
  dsimp only [lapMat, Matrix.of_apply]
  let invE : Fin 13 ≃ Fin 13 := Equiv.ofBijective b1InvFin b1InvFin_bijective
  rw [← Equiv.sum_comp invE]
  apply Finset.sum_congr rfl
  intro i _
  have hi : invE i = b1InvFin i := rfl
  rw [hi, lapCoeff_b1InvFin i, modpHom_b1Gen_inv p i]
  have hiff : (y * (modpHom p (b1Gen i))⁻¹ = x) ↔ (x * modpHom p (b1Gen i) = y) := by
    constructor
    · intro h
      rw [← h, mul_assoc, inv_mul_cancel, mul_one]
    · intro h
      rw [← h, mul_assoc, mul_inv_cancel, mul_one]
  by_cases h : x * modpHom p (b1Gen i) = y
  · have h' : y * (modpHom p (b1Gen i))⁻¹ = x := hiff.mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : y * (modpHom p (b1Gen i))⁻¹ ≠ x := fun hh => h (hiff.mp hh)
    simp only [h, h', ↓reduceIte]

theorem lapMat_isHermitian (p : ℕ) [Fact p.Prime] : (lapMat p).IsHermitian := by
  ext x y
  simpa [Matrix.conjTranspose_apply] using lapMat_symm_apply p x y

/-! ## 2. Dirichlet Form, Spectrum Upper Bound `≤ 24`, and Connectedness -/

private theorem card_transvectionIdx : Fintype.card TransvectionIdx = 12 := by
  decide

private theorem sum_mulRight_sq (p : ℕ) [Fact p.Prime]
    (f : SL3Fp p → ℝ) (g : SL3Fp p) :
    (∑ x : SL3Fp p, f (x * g) ^ 2) = ∑ x : SL3Fp p, f x ^ 2 := by
  simpa using Equiv.sum_comp (Equiv.mulRight g) (fun z : SL3Fp p => f z ^ 2)

theorem two_mul_dotProduct_lapMat_mulVec (p : ℕ) [Fact p.Prime] (f : SL3Fp p → ℝ) :
    2 * (f ⬝ᵥ (lapMat p *ᵥ f)) =
      ∑ x : SL3Fp p, ∑ s : TransvectionIdx,
        (f x - f (x * transvectionSL3 (ZMod p) s)) ^ 2 := by
  rw [Finset.sum_comm]
  have hinner : ∀ s : TransvectionIdx,
      (∑ x : SL3Fp p, (f x - f (x * transvectionSL3 (ZMod p) s)) ^ 2) =
        2 * (∑ x : SL3Fp p, f x ^ 2) -
          2 * (∑ x : SL3Fp p, f x * f (x * transvectionSL3 (ZMod p) s)) := by
    intro s
    have hexp : ∀ x : SL3Fp p,
        (f x - f (x * transvectionSL3 (ZMod p) s)) ^ 2 =
          (f x ^ 2 + f (x * transvectionSL3 (ZMod p) s) ^ 2) -
            2 * (f x * f (x * transvectionSL3 (ZMod p) s)) := by
      intro x; ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_mulRight_sq p f (transvectionSL3 (ZMod p) s)]
    ring
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_transvectionIdx, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hlhs : 2 * (f ⬝ᵥ (lapMat p *ᵥ f)) =
      24 * (∑ x : SL3Fp p, f x ^ 2) -
        2 * (∑ x : SL3Fp p, ∑ s : TransvectionIdx, f x * f (x * transvectionSL3 (ZMod p) s)) := by
    change 2 * (∑ x : SL3Fp p, f x * (lapMat p *ᵥ f) x) = _
    have hpt : ∀ x : SL3Fp p,
        f x * (lapMat p *ᵥ f) x =
          12 * f x ^ 2 -
            ∑ s : TransvectionIdx, f x * f (x * transvectionSL3 (ZMod p) s) := by
      intro x
      rw [lapMat_mulVec_eq_sub_transvections p f x, mul_sub, Finset.mul_sum]
      ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hlhs]
  ring

theorem dotProduct_lapMat_mulVec_nonneg (p : ℕ) [Fact p.Prime] (f : SL3Fp p → ℝ) :
    0 ≤ f ⬝ᵥ (lapMat p *ᵥ f) := by
  have h2 : 0 ≤ 2 * (f ⬝ᵥ (lapMat p *ᵥ f)) := by
    rw [two_mul_dotProduct_lapMat_mulVec]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem dotProduct_lapMat_mulVec_le (p : ℕ) [Fact p.Prime] (f : SL3Fp p → ℝ) :
    f ⬝ᵥ (lapMat p *ᵥ f) ≤ 24 * (f ⬝ᵥ f) := by
  have h2 : 2 * (f ⬝ᵥ (lapMat p *ᵥ f)) ≤ 48 * (f ⬝ᵥ f) := by
    rw [two_mul_dotProduct_lapMat_mulVec, Finset.sum_comm]
    have hbound : ∀ s : TransvectionIdx,
        (∑ x : SL3Fp p, (f x - f (x * transvectionSL3 (ZMod p) s)) ^ 2) ≤
          4 * (f ⬝ᵥ f) := by
      intro s
      have hpt : ∀ x : SL3Fp p,
          (f x - f (x * transvectionSL3 (ZMod p) s)) ^ 2 ≤
            2 * f x ^ 2 + 2 * f (x * transvectionSL3 (ZMod p) s) ^ 2 := by
        intro x
        nlinarith [sq_nonneg (f x + f (x * transvectionSL3 (ZMod p) s))]
      calc
        (∑ x : SL3Fp p, (f x - f (x * transvectionSL3 (ZMod p) s)) ^ 2)
          ≤ ∑ x : SL3Fp p, (2 * f x ^ 2 + 2 * f (x * transvectionSL3 (ZMod p) s) ^ 2) :=
            Finset.sum_le_sum fun x _ => hpt x
        _ = 2 * (∑ x : SL3Fp p, f x ^ 2) +
              2 * (∑ x : SL3Fp p, f (x * transvectionSL3 (ZMod p) s) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 * (f ⬝ᵥ f) := by
            rw [sum_mulRight_sq p f (transvectionSL3 (ZMod p) s)]
            change 2 * (∑ x : SL3Fp p, f x ^ 2) + 2 * (∑ x : SL3Fp p, f x ^ 2) =
              4 * (∑ x : SL3Fp p, f x * f x)
            have hsq : (∑ x : SL3Fp p, f x ^ 2) = ∑ x : SL3Fp p, f x * f x :=
              Finset.sum_congr rfl fun x _ => sq (f x)
            rw [hsq]; ring
    calc
      (∑ s : TransvectionIdx, ∑ x : SL3Fp p,
          (f x - f (x * transvectionSL3 (ZMod p) s)) ^ 2)
        ≤ ∑ _s : TransvectionIdx, 4 * (f ⬝ᵥ f) :=
          Finset.sum_le_sum fun s _ => hbound s
      _ = 48 * (f ⬝ᵥ f) := by
          rw [Finset.sum_const, Finset.card_univ, card_transvectionIdx, nsmul_eq_mul]
          ring
  linarith

theorem eq_const_of_lapMat_mulVec_eq_zero (p : ℕ) [Fact p.Prime]
    {v : SL3Fp p → ℝ} (hv : lapMat p *ᵥ v = 0) (x y : SL3Fp p) :
    v x = v y := by
  have hdir : (∑ z : SL3Fp p, ∑ s : TransvectionIdx,
      (v z - v (z * transvectionSL3 (ZMod p) s)) ^ 2) = 0 := by
    rw [← two_mul_dotProduct_lapMat_mulVec, hv, dotProduct_zero, mul_zero]
  have hall_z : ∀ z : SL3Fp p,
      (∑ s : TransvectionIdx, (v z - v (z * transvectionSL3 (ZMod p) s)) ^ 2) = 0 := by
    have hiff := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => Finset.sum_nonneg fun s _ =>
        sq_nonneg (v z - v (z * transvectionSL3 (ZMod p) s)))).mp hdir
    exact fun z => hiff z (Finset.mem_univ z)
  have hall_zs : ∀ (z : SL3Fp p) (s : TransvectionIdx),
      v (z * transvectionSL3 (ZMod p) s) = v z := by
    intro z s
    have hiff := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s' _ => sq_nonneg (v z - v (z * transvectionSL3 (ZMod p) s')))).mp (hall_z z)
    have hsq := hiff s (Finset.mem_univ s)
    have hsub : v z - v (z * transvectionSL3 (ZMod p) s) = 0 := sq_eq_zero_iff.mp hsq
    linarith
  let H : Subgroup (SL3Fp p) :=
    { carrier := { g : SL3Fp p | ∀ z : SL3Fp p, v (z * g) = v z }
      one_mem' := fun z => by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ z => by rw [← mul_assoc, h₂ (z * g₁), h₁ z]
      inv_mem' := fun {g} hg z => by
        have h := hg (z * g⁻¹)
        rw [mul_assoc, inv_mul_cancel, mul_one] at h
        exact h.symm }
  have htop : (⊤ : Subgroup (SL3Fp p)) ≤ H := by
    rw [← sl3_top_eq_closure_transvections p, Subgroup.closure_le]
    rintro g ⟨s, rfl⟩ z
    exact hall_zs z s
  have hmem : x⁻¹ * y ∈ H := htop (Subgroup.mem_top (x⁻¹ * y))
  have hxy := hmem x
  rw [← mul_assoc, mul_inv_cancel, one_mul] at hxy
  exact hxy.symm

/-! ## 3. Pushforward of the `SL₃(ℤ)` Kazhdan SOS Identity to `SL₃(𝔽_p)` -/

theorem kazhdan_sos_ineq_modp (p : ℕ) [Fact p.Prime] (f : SL3Fp p → ℝ) :
    1024 * (f ⬝ᵥ (lapMat p *ᵥ f)) ≤
      8192 * ((lapMat p *ᵥ f) ⬝ᵥ (lapMat p *ᵥ f)) := by
  let F : Matrix.SpecialLinearGroup (Fin 3) ℤ → ℝ :=
    fun g => ∑ x : SL3Fp p, f x * f (x * modpHom p g)
  have hid := kazhdan_groupRing_eval_eq F
  have hlhs_eq :
      (∑ u : Fin 121, ∑ v : Fin 121, (gMatZ u v : ℝ) * F ((b2SL3 u)⁻¹ * b2SL3 v)) =
        ∑ z : SL3Fp p,
          ∑ u : Fin 121, ∑ v : Fin 121,
            (gMatZ u v : ℝ) * f (z * modpHom p (b2SL3 u)) * f (z * modpHom p (b2SL3 v)) := by
    have hFuv : ∀ u v : Fin 121,
        F ((b2SL3 u)⁻¹ * b2SL3 v) =
          ∑ z : SL3Fp p, f (z * modpHom p (b2SL3 u)) * f (z * modpHom p (b2SL3 v)) := by
      intro u v
      dsimp only [F]
      rw [← Equiv.sum_comp (Equiv.mulRight (modpHom p (b2SL3 u)))]
      apply Finset.sum_congr rfl
      intro z _
      change f (z * modpHom p (b2SL3 u)) *
        f ((z * modpHom p (b2SL3 u)) * modpHom p ((b2SL3 u)⁻¹ * b2SL3 v)) = _
      rw [map_mul, map_inv, ← mul_assoc, mul_assoc z, mul_inv_cancel, mul_one]
    simp_rw [hFuv]
    have hmul_in : ∀ u : Fin 121,
        (∑ v : Fin 121, (gMatZ u v : ℝ) *
          ∑ z : SL3Fp p, f (z * modpHom p (b2SL3 u)) * f (z * modpHom p (b2SL3 v))) =
        ∑ z : SL3Fp p, ∑ v : Fin 121,
          (gMatZ u v : ℝ) * f (z * modpHom p (b2SL3 u)) * f (z * modpHom p (b2SL3 v)) := by
      intro u
      have h1 : ∀ v : Fin 121,
          (gMatZ u v : ℝ) *
            (∑ z : SL3Fp p, f (z * modpHom p (b2SL3 u)) * f (z * modpHom p (b2SL3 v))) =
          ∑ z : SL3Fp p,
            (gMatZ u v : ℝ) * f (z * modpHom p (b2SL3 u)) * f (z * modpHom p (b2SL3 v)) := by
        intro v
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _; ring
      simp_rw [h1]
      exact Finset.sum_comm
    simp_rw [hmul_in]
    exact Finset.sum_comm
  have hlhs_nonneg :
      0 ≤ ∑ u : Fin 121, ∑ v : Fin 121, (gMatZ u v : ℝ) * F ((b2SL3 u)⁻¹ * b2SL3 v) := by
    rw [hlhs_eq]
    exact Finset.sum_nonneg fun z _ =>
      gMatZ_quadForm_nonneg (fun u => f (z * modpHom p (b2SL3 u)))
  have hlap1_eq :
      (∑ i : Fin 13, lapCoeff i * F (b1Gen i)) = f ⬝ᵥ (lapMat p *ᵥ f) := by
    dsimp only [F]
    have h1 : ∀ i : Fin 13,
        lapCoeff i * (∑ x : SL3Fp p, f x * f (x * modpHom p (b1Gen i))) =
          ∑ x : SL3Fp p, f x * (lapCoeff i * f (x * modpHom p (b1Gen i))) := by
      intro i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    change (∑ x : SL3Fp p, ∑ i : Fin 13, f x * (lapCoeff i * f (x * modpHom p (b1Gen i)))) =
      ∑ x : SL3Fp p, f x * (lapMat p *ᵥ f) x
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum, lapMat_mulVec]
  have hlap2_eq :
      (∑ i : Fin 13, ∑ j : Fin 13, lapCoeff i * lapCoeff j * F (b1Gen i * b1Gen j)) =
        (lapMat p *ᵥ f) ⬝ᵥ (lapMat p *ᵥ f) := by
    let invE : Fin 13 ≃ Fin 13 := Equiv.ofBijective b1InvFin b1InvFin_bijective
    have hshift : ∀ i j : Fin 13,
        F (b1Gen i * b1Gen j) =
          ∑ z : SL3Fp p, f (z * (modpHom p (b1Gen i))⁻¹) * f (z * modpHom p (b1Gen j)) := by
      intro i j
      dsimp only [F]
      rw [← Equiv.sum_comp (Equiv.mulRight (modpHom p (b1Gen i))⁻¹)]
      apply Finset.sum_congr rfl
      intro z _
      change f (z * (modpHom p (b1Gen i))⁻¹) *
        f ((z * (modpHom p (b1Gen i))⁻¹) * modpHom p (b1Gen i * b1Gen j)) = _
      rw [map_mul, ← mul_assoc, mul_assoc z, inv_mul_cancel, mul_one]
    simp_rw [hshift]
    rw [← Equiv.sum_comp invE]
    have hinv_row : ∀ i : Fin 13,
        (∑ j : Fin 13,
          lapCoeff (invE i) * lapCoeff j *
            ∑ z : SL3Fp p,
              f (z * (modpHom p (b1Gen (invE i)))⁻¹) * f (z * modpHom p (b1Gen j))) =
        ∑ z : SL3Fp p,
          (lapCoeff i * f (z * modpHom p (b1Gen i))) * (lapMat p *ᵥ f) z := by
      intro i
      have hi : invE i = b1InvFin i := rfl
      have hterm : ∀ j : Fin 13,
          lapCoeff (invE i) * lapCoeff j *
            (∑ z : SL3Fp p,
              f (z * (modpHom p (b1Gen (invE i)))⁻¹) * f (z * modpHom p (b1Gen j))) =
          ∑ z : SL3Fp p,
            (lapCoeff i * f (z * modpHom p (b1Gen i))) *
              (lapCoeff j * f (z * modpHom p (b1Gen j))) := by
        intro j
        rw [hi, lapCoeff_b1InvFin i, modpHom_b1Gen_inv p i, inv_inv, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_sum, lapMat_mulVec]
    simp_rw [hinv_row]
    rw [Finset.sum_comm]
    change (∑ z : SL3Fp p, ∑ i : Fin 13,
        (lapCoeff i * f (z * modpHom p (b1Gen i))) * (lapMat p *ᵥ f) z) =
      ∑ z : SL3Fp p, (lapMat p *ᵥ f) z * (lapMat p *ᵥ f) z
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_mul, lapMat_mulVec]
  rw [hlap1_eq, hlap2_eq] at hid
  linarith

/-! ## 4. Spectral Gap `≥ 1 / 8` and Indexed `24^t`-Regular Lazy-Walk Contraction -/

/-- The `24`-element 1-step lazy-walk index `Bool × TransvectionIdx` (`12` identity steps with
`false`, `12` elementary transvection steps with `true`). -/
abbrev LazyStepIdx : Type :=
  Bool × TransvectionIdx

theorem card_lazyStepIdx : Fintype.card LazyStepIdx = 24 := by
  decide

/-- Syntactic inverse involution on `LazyStepIdx`. -/
def LazyStepIdx.inv (e : LazyStepIdx) : LazyStepIdx :=
  (e.1, e.2.inv)

@[simp]
theorem LazyStepIdx.inv_inv (e : LazyStepIdx) : e.inv.inv = e := by
  rcases e with ⟨b, s⟩
  simp [LazyStepIdx.inv]

/-- 1-step lazy-walk generator in `SL₃(R)` (`1` when `e.1 = false`, `transvectionSL3 R e.2` when
`e.1 = true`). -/
def lazyStepSL3 (R : Type*) [CommRing R] (e : LazyStepIdx) :
    Matrix.SpecialLinearGroup (Fin 3) R :=
  if e.1 then transvectionSL3 R e.2 else 1

theorem lazyStepSL3_inv (R : Type*) [CommRing R] (e : LazyStepIdx) :
    lazyStepSL3 R e.inv = (lazyStepSL3 R e)⁻¹ := by
  rcases e with ⟨b, s⟩
  cases b <;> simp [LazyStepIdx.inv, lazyStepSL3, transvectionSL3_inv]

/-- Index type `Fin t → LazyStepIdx` of `t`-step lazy-walk paths (`24^t` parallel edges). -/
abbrev LazyWalkIdx (t : ℕ) : Type :=
  Fin t → LazyStepIdx

theorem card_lazyWalkIdx (t : ℕ) : Fintype.card (LazyWalkIdx t) = 24 ^ t := by
  simp only [LazyWalkIdx, Fintype.card_fun, Fintype.card_fin, card_lazyStepIdx]

/-- Syntactic path-reversal and step-inversion involution on `t`-step walk labels. -/
def LazyWalkIdx.inv {t : ℕ} (w : LazyWalkIdx t) : LazyWalkIdx t :=
  fun k => (w k.rev).inv

@[simp]
theorem LazyWalkIdx.inv_inv {t : ℕ} (w : LazyWalkIdx t) : w.inv.inv = w := by
  funext k
  simp [LazyWalkIdx.inv]

/-- Group element `g_{w_0} g_{w_1} ⋯ g_{w_{t-1}} ∈ SL₃(R)` traversed by a `t`-step walk `w`. -/
def lazyWalkSL3 (R : Type*) [CommRing R] :
    ∀ (t : ℕ), LazyWalkIdx t → Matrix.SpecialLinearGroup (Fin 3) R
  | 0, _ => 1
  | t + 1, w => lazyWalkSL3 R t (Fin.init w) * lazyStepSL3 R (w (Fin.last t))

theorem lazyWalkSL3_cons (R : Type*) [CommRing R] :
    ∀ (t : ℕ) (e : LazyStepIdx) (w : LazyWalkIdx t),
      lazyWalkSL3 R (t + 1) (@Fin.cons t (fun _ => LazyStepIdx) e w) =
        lazyStepSL3 R e * lazyWalkSL3 R t w
  | 0, e, _ => by simp [lazyWalkSL3]
  | t + 1, e, w => by
    let wCons : LazyWalkIdx (t + 2) := @Fin.cons (t + 1) (fun _ => LazyStepIdx) e w
    have hinit : Fin.init wCons = @Fin.cons t (fun _ => LazyStepIdx) e (Fin.init w) := by
      funext k
      dsimp only [wCons, Fin.init]
      exact Fin.cases rfl (fun _ => rfl) k
    have hlast : wCons (Fin.last (t + 1)) = w (Fin.last t) := by
      change wCons (Fin.last t).succ = w (Fin.last t)
      rfl
    change lazyWalkSL3 R (t + 1) (Fin.init wCons) *
        lazyStepSL3 R (wCons (Fin.last (t + 1))) = _
    rw [hinit, hlast, lazyWalkSL3_cons R t e (Fin.init w), mul_assoc]
    rfl

theorem lazyWalkSL3_inv (R : Type*) [CommRing R] :
    ∀ (t : ℕ) (w : LazyWalkIdx t),
      lazyWalkSL3 R t (LazyWalkIdx.inv w) = (lazyWalkSL3 R t w)⁻¹
  | 0, _ => by simp [lazyWalkSL3]
  | t + 1, w => by
    have hw_inv :
        LazyWalkIdx.inv w =
          @Fin.cons t (fun _ => LazyStepIdx)
            ((w (Fin.last t)).inv) (LazyWalkIdx.inv (Fin.init w)) := by
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [LazyWalkIdx.inv]
      · intro j
        change (w j.succ.rev).inv = (w j.rev.castSucc).inv
        rw [Fin.rev_succ]
    rw [hw_inv, lazyWalkSL3_cons, lazyStepSL3_inv, lazyWalkSL3_inv R t (Fin.init w)]
    change (lazyStepSL3 R (w (Fin.last t)))⁻¹ * (lazyWalkSL3 R t (Fin.init w))⁻¹ =
      (lazyWalkSL3 R t (Fin.init w) * lazyStepSL3 R (w (Fin.last t)))⁻¹
    rw [_root_.mul_inv_rev]

/-- Normalized `24`-regular right lazy-walk Markov operator `W = I - (1 / 24) Δ` on `SL₃(𝔽_p)`. -/
def lazyWalkMat (p : ℕ) [Fact p.Prime] : Matrix (SL3Fp p) (SL3Fp p) ℝ :=
  1 - ((1 : ℝ) / 24) • lapMat p

theorem lazyWalkMat_symm_apply (p : ℕ) [Fact p.Prime] (x y : SL3Fp p) :
    lazyWalkMat p y x = lazyWalkMat p x y := by
  simp [lazyWalkMat, Matrix.one_apply, eq_comm, lapMat_symm_apply p x y]

theorem lazyWalkMat_mulVec_eq_avg (p : ℕ) [Fact p.Prime]
    (f : SL3Fp p → ℝ) (x : SL3Fp p) :
    (lazyWalkMat p *ᵥ f) x =
      ((24 : ℝ)⁻¹) * ∑ e : LazyStepIdx, f (x * lazyStepSL3 (ZMod p) e) := by
  have hsub : (lazyWalkMat p *ᵥ f) x = f x - ((1 : ℝ) / 24) * (lapMat p *ᵥ f) x := by
    simp [lazyWalkMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [hsub, lapMat_mulVec_eq_sub_transvections p f x]
  have hsum : (∑ e : LazyStepIdx, f (x * lazyStepSL3 (ZMod p) e)) =
      12 * f x + ∑ s : TransvectionIdx, f (x * transvectionSL3 (ZMod p) s) := by
    rw [Fintype.sum_prod_type]
    have hbool : ∀ b : Bool,
        (∑ s : TransvectionIdx, f (x * lazyStepSL3 (ZMod p) (b, s))) =
          if b then ∑ s : TransvectionIdx, f (x * transvectionSL3 (ZMod p) s)
          else 12 * f x := by
      intro b
      cases b
      · simp only [lazyStepSL3, Bool.false_eq_true, ↓reduceIte, mul_one,
          Finset.sum_const, Finset.card_univ, card_transvectionIdx, nsmul_eq_mul]
        ring
      · simp only [lazyStepSL3, ↓reduceIte]
    simp [hbool, add_comm]
  rw [hsum]
  ring

private theorem sum_fin_succ_snoc {α : Type} [Fintype α] (t : ℕ)
    (Φ : (Fin (t + 1) → α) → ℝ) :
    (∑ w : Fin (t + 1) → α, Φ w) =
      ∑ w0 : Fin t → α, ∑ e : α, Φ (@Fin.snoc t (fun _ => α) w0 e) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) => α)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem lazyWalkMat_pow_mulVec_eq_avg (p : ℕ) [Fact p.Prime]
    (t : ℕ) (f : SL3Fp p → ℝ) (x : SL3Fp p) :
    ((lazyWalkMat p ^ t) *ᵥ f) x =
      (((24 : ℝ) ^ t)⁻¹) *
        ∑ w : LazyWalkIdx t, f (x * lazyWalkSL3 (ZMod p) t w) := by
  induction t generalizing f x with
  | zero =>
    simp [lazyWalkSL3]
  | succ t ih =>
    have hpow : (lazyWalkMat p ^ (t + 1)) *ᵥ f =
        (lazyWalkMat p ^ t) *ᵥ (lazyWalkMat p *ᵥ f) := by
      rw [pow_succ, ← Matrix.mulVec_mulVec]
    rw [hpow, ih (lazyWalkMat p *ᵥ f) x]
    simp_rw [lazyWalkMat_mulVec_eq_avg p f]
    rw [← Finset.mul_sum, ← mul_assoc]
    have hinv : (((24 : ℝ) ^ t)⁻¹) * ((24 : ℝ)⁻¹) = (((24 : ℝ) ^ (t + 1))⁻¹) := by
      rw [pow_succ, mul_inv]
    rw [hinv]
    congr 1
    rw [sum_fin_succ_snoc t (fun w => f (x * lazyWalkSL3 (ZMod p) (t + 1) w))]
    apply Finset.sum_congr rfl
    intro w0 _
    apply Finset.sum_congr rfl
    intro e _
    let wSnoc : LazyWalkIdx (t + 1) := @Fin.snoc t (fun _ => LazyStepIdx) w0 e
    have hstep : lazyWalkSL3 (ZMod p) (t + 1) wSnoc =
        lazyWalkSL3 (ZMod p) t w0 * lazyStepSL3 (ZMod p) e := by
      change lazyWalkSL3 (ZMod p) t (Fin.init wSnoc) *
        lazyStepSL3 (ZMod p) (wSnoc (Fin.last t)) = _
      dsimp only [wSnoc]
      rw [Fin.init_snoc, Fin.snoc_last]
    change f ((x * lazyWalkSL3 (ZMod p) t w0) * lazyStepSL3 (ZMod p) e) =
      f (x * lazyWalkSL3 (ZMod p) (t + 1) wSnoc)
    rw [hstep, mul_assoc]

/-! ## 5. Eigenbasis Expansion, `(191 / 192)^t` Contraction, and Right/Left Expander Mixing -/

theorem lapMat_eigenvalue_zero_or_ge_one_eighth (p : ℕ) [Fact p.Prime]
    (j : SL3Fp p) :
    (lapMat_isHermitian p).eigenvalues j = 0 ∨
      ((1 : ℝ) / 8 ≤ (lapMat_isHermitian p).eigenvalues j ∧
        (lapMat_isHermitian p).eigenvalues j ≤ 24) := by
  let hH := lapMat_isHermitian p
  let e : SL3Fp p → ℝ := (hH.eigenvectorBasis j).ofLp
  let lam : ℝ := hH.eigenvalues j
  have he_eig : lapMat p *ᵥ e = lam • e := hH.mulVec_eigenvectorBasis j
  have he_norm : e ⬝ᵥ e = 1 := by
    have hunit : star (hH.eigenvectorUnitary : Matrix (SL3Fp p) (SL3Fp p) ℝ) *
        (hH.eigenvectorUnitary : Matrix (SL3Fp p) (SL3Fp p) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hcol : ∀ x k : SL3Fp p,
        (hH.eigenvectorUnitary : Matrix (SL3Fp p) (SL3Fp p) ℝ) x k =
          (hH.eigenvectorBasis k).ofLp x := fun _ _ => rfl
    have hent := congrFun (congrFun hunit j) j
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, dotProduct, hcol, e] using hent
  have hquad1 : e ⬝ᵥ (lapMat p *ᵥ e) = lam := by
    rw [he_eig, dotProduct_smul, smul_eq_mul, he_norm, mul_one]
  have hquad2 : (lapMat p *ᵥ e) ⬝ᵥ (lapMat p *ᵥ e) = lam ^ 2 := by
    rw [he_eig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, he_norm]
    ring
  by_cases h0 : lam = 0
  · exact Or.inl h0
  · right
    have hnonneg : 0 ≤ lam := by
      rw [← hquad1]; exact dotProduct_lapMat_mulVec_nonneg p e
    have hpos : 0 < lam := lt_of_le_of_ne hnonneg (Ne.symm h0)
    have hsos := kazhdan_sos_ineq_modp p e
    rw [hquad1, hquad2] at hsos
    have hle24 := dotProduct_lapMat_mulVec_le p e
    rw [hquad1, he_norm, mul_one] at hle24
    refine ⟨?_, hle24⟩
    nlinarith

private theorem dotProduct_self_nonneg {α : Type*} [Fintype α] (u : α → ℝ) :
    0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun x _ => mul_self_nonneg (u x)

private theorem sq_dotProduct_le {α : Type*} [Fintype α] (u v : α → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have hlag :
      2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) =
        ∑ x : α, ∑ y : α, (u x * v y - u y * v x) ^ 2 := by
    change 2 * ((∑ x : α, u x * u x) * (∑ y : α, v y * v y) -
      (∑ x : α, u x * v x) ^ 2) = _
    have hexp : ∀ x y : α,
        (u x * v y - u y * v x) ^ 2 =
          (u x * u x) * (v y * v y) + (u y * u y) * (v x * v x) -
            2 * ((u x * v x) * (u y * v y)) := by
      intro x y; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ x : α, ∑ y : α, (u x * u x) * (v y * v y)) =
        (∑ x : α, u x * u x) * (∑ y : α, v y * v y) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    have h2 : (∑ x : α, ∑ y : α, (u y * u y) * (v x * v x)) =
        (∑ x : α, u x * u x) * (∑ y : α, v y * v y) := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : (∑ x : α, ∑ y : α, 2 * ((u x * v x) * (u y * v y))) =
        2 * (∑ x : α, u x * v x) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, Finset.sum_mul]
    rw [h1, h2, h3]
    ring
  have hnonneg : 0 ≤ ∑ x : α, ∑ y : α, (u x * v y - u y * v x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private theorem abs_dotProduct_le_sqrt {α : Type*} [Fintype α] (u v : α → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dotProduct_self_nonneg u)]
  exact Real.sqrt_le_sqrt (sq_dotProduct_le u v)

private theorem lazyWalkMat_pow_mulVec_eigenvector (p : ℕ) [Fact p.Prime] (j : SL3Fp p) :
    ∀ t : ℕ,
      (lazyWalkMat p ^ t) *ᵥ ((lapMat_isHermitian p).eigenvectorBasis j).ofLp =
        ((1 - (lapMat_isHermitian p).eigenvalues j / 24) ^ t) •
          ((lapMat_isHermitian p).eigenvectorBasis j).ofLp
  | 0 => by simp
  | t + 1 => by
    let e := ((lapMat_isHermitian p).eigenvectorBasis j).ofLp
    let lam := (lapMat_isHermitian p).eigenvalues j
    have h1 : lazyWalkMat p *ᵥ e = (1 - lam / 24) • e := by
      have heig : lapMat p *ᵥ e = lam • e :=
        (lapMat_isHermitian p).mulVec_eigenvectorBasis j
      ext x
      simp only [lazyWalkMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        heig, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    calc
      (lazyWalkMat p ^ (t + 1)) *ᵥ e
        = (lazyWalkMat p ^ t) *ᵥ (lazyWalkMat p *ᵥ e) := by
            rw [pow_succ, ← Matrix.mulVec_mulVec]
      _ = (lazyWalkMat p ^ t) *ᵥ ((1 - lam / 24) • e) := by rw [h1]
      _ = (1 - lam / 24) • ((lazyWalkMat p ^ t) *ᵥ e) := Matrix.mulVec_smul _ _ _
      _ = (1 - lam / 24) • (((1 - lam / 24) ^ t) • e) := by
            rw [lazyWalkMat_pow_mulVec_eigenvector p j t]
      _ = ((1 - lam / 24) ^ (t + 1)) • e := by
            rw [smul_smul, ← pow_succ']

theorem norm_sq_lazyWalkMat_pow_mulVec_le (p : ℕ) [Fact p.Prime] (t : ℕ)
    {f : SL3Fp p → ℝ} (hf : ∑ x : SL3Fp p, f x = 0) :
    (((lazyWalkMat p ^ t) *ᵥ f) ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ f)) ≤
      ((191 / 192 : ℝ) ^ t) ^ 2 * (f ⬝ᵥ f) := by
  let hH := lapMat_isHermitian p
  let U : Matrix (SL3Fp p) (SL3Fp p) ℝ := (hH.eigenvectorUnitary : Matrix (SL3Fp p) (SL3Fp p) ℝ)
  let e : SL3Fp p → (SL3Fp p → ℝ) := fun j => (hH.eigenvectorBasis j).ofLp
  let lam : SL3Fp p → ℝ := hH.eigenvalues
  let c : SL3Fp p → ℝ := fun j => e j ⬝ᵥ f
  have hcol : ∀ x j : SL3Fp p, U x j = e j x := fun _ _ => rfl
  have hortho : ∀ i j : SL3Fp p, e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    intro i j
    have hunit : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hent := congrFun (congrFun hunit i) j
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, dotProduct, hcol] using hent
  have hf_decomp : f = ∑ j : SL3Fp p, c j • e j := by
    have hunitR : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    have hmv : (U * star U) *ᵥ f = f := by rw [hunitR, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hmv
    ext x
    rw [← hmv]
    simp only [Matrix.mulVec, dotProduct, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, hcol, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, c]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hnorm_lin : ∀ d : SL3Fp p → ℝ,
      (∑ i : SL3Fp p, d i • e i) ⬝ᵥ (∑ j : SL3Fp p, d j • e j) =
        ∑ i : SL3Fp p, (d i) ^ 2 := by
    intro d
    unfold dotProduct
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hexp_x : ∀ x : SL3Fp p,
        (∑ i : SL3Fp p, d i * e i x) * (∑ j : SL3Fp p, d j * e j x) =
          ∑ i : SL3Fp p, ∑ j : SL3Fp p, (d i * d j) * (e i x * e j x) := by
      intro x
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    simp_rw [hexp_x]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    have hinner : ∀ j : SL3Fp p,
        (∑ x : SL3Fp p, (d i * d j) * (e i x * e j x)) =
          if i = j then (d i) ^ 2 else 0 := by
      intro j
      rw [← Finset.mul_sum]
      change (d i * d j) * (e i ⬝ᵥ e j) = _
      rw [hortho i j]
      split_ifs with hij
      · subst hij; ring
      · ring
    simp_rw [hinner]
    simp
  have hf_parseval : f ⬝ᵥ f = ∑ j : SL3Fp p, (c j) ^ 2 := by
    conv_lhs => rw [hf_decomp]
    exact hnorm_lin c
  have hWf_decomp : (lazyWalkMat p ^ t) *ᵥ f =
      ∑ j : SL3Fp p, (((1 - lam j / 24) ^ t) * c j) • e j := by
    conv_lhs => rw [hf_decomp]
    ext x
    have hlin : ∀ (S : Finset (SL3Fp p)),
        ((lazyWalkMat p ^ t) *ᵥ (∑ j ∈ S, c j • e j)) x =
          ∑ j ∈ S, (c j • ((lazyWalkMat p ^ t) *ᵥ e j)) x := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Matrix.mulVec_add, Matrix.mulVec_smul,
            Pi.add_apply, ih]
    rw [hlin Finset.univ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hej := congrFun (lazyWalkMat_pow_mulVec_eigenvector p j t) x
    simp only [Pi.smul_apply, smul_eq_mul] at hej
    rw [hej]
    ring
  have hWf_parseval :
      (((lazyWalkMat p ^ t) *ᵥ f) ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ f)) =
        ∑ j : SL3Fp p, (((1 - lam j / 24) ^ t) * c j) ^ 2 := by
    rw [hWf_decomp]
    exact hnorm_lin (fun j => ((1 - lam j / 24) ^ t) * c j)
  rw [hWf_parseval, hf_parseval, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rcases lapMat_eigenvalue_zero_or_ge_one_eighth p j with h0 | ⟨hge, hle⟩
  · have he_zero : lapMat p *ᵥ e j = 0 := by
      have heig : lapMat p *ᵥ e j = lam j • e j := hH.mulVec_eigenvectorBasis j
      have h0' : lam j = 0 := h0
      rw [heig, h0', zero_smul]
    have hconst : ∀ x : SL3Fp p, e j x = e j 1 :=
      fun x => eq_const_of_lapMat_mulVec_eq_zero p he_zero x 1
    have hcj0 : c j = 0 := by
      change (∑ x : SL3Fp p, e j x * f x) = 0
      simp_rw [hconst]
      rw [← Finset.mul_sum, hf, mul_zero]
    rw [hcj0]
    simp
  · have hmu_nonneg : 0 ≤ 1 - lam j / 24 := by linarith
    have hmu_le : 1 - lam j / 24 ≤ 191 / 192 := by linarith
    have hpow_nonneg : 0 ≤ (1 - lam j / 24) ^ t := pow_nonneg hmu_nonneg t
    have hpow_le : (1 - lam j / 24) ^ t ≤ (191 / 192 : ℝ) ^ t :=
      pow_le_pow_left₀ hmu_nonneg hmu_le t
    have hsq_le : ((1 - lam j / 24) ^ t) ^ 2 ≤ ((191 / 192 : ℝ) ^ t) ^ 2 :=
      pow_le_pow_left₀ hpow_nonneg hpow_le 2
    calc
      (((1 - lam j / 24) ^ t) * c j) ^ 2
        = ((1 - lam j / 24) ^ t) ^ 2 * (c j) ^ 2 := by ring
      _ ≤ ((191 / 192 : ℝ) ^ t) ^ 2 * (c j) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (c j))

/-- Right-Cayley `t`-step lazy-walk Expander Mixing Lemma on `SL₃(𝔽_p)` with uniform spectral
contraction `(191 / 192)^t`. -/
theorem right_lazyWalk_expander_mixing (p : ℕ) [Fact p.Prime] (t : ℕ)
    (f g : SL3Fp p → ℝ) :
    |(((24 : ℝ) ^ t)⁻¹ *
        ∑ x : SL3Fp p, ∑ w : LazyWalkIdx t,
          f x * g (x * lazyWalkSL3 (ZMod p) t w)) -
      ((Fintype.card (SL3Fp p) : ℝ)⁻¹) *
        (∑ x : SL3Fp p, f x) * (∑ x : SL3Fp p, g x)| ≤
      (191 / 192 : ℝ) ^ t * Real.sqrt (f ⬝ᵥ f) * Real.sqrt (g ⬝ᵥ g) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (SL3Fp p) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := SL3Fp p)
  have hcard_ne : (Fintype.card (SL3Fp p) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  let mf : ℝ := ((Fintype.card (SL3Fp p) : ℝ)⁻¹) * ∑ x : SL3Fp p, f x
  let mg : ℝ := ((Fintype.card (SL3Fp p) : ℝ)⁻¹) * ∑ x : SL3Fp p, g x
  let f0 : SL3Fp p → ℝ := fun x => f x - mf
  let g0 : SL3Fp p → ℝ := fun x => g x - mg
  have hf0_sum : (∑ x : SL3Fp p, f0 x) = 0 := by
    dsimp only [f0, mf]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
    ring
  have hg0_sum : (∑ x : SL3Fp p, g0 x) = 0 := by
    dsimp only [g0, mg]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
    ring
  have hW_const : ∀ c : ℝ, (lazyWalkMat p ^ t) *ᵥ (fun _ : SL3Fp p => c) = fun _ => c := by
    intro c
    ext x
    rw [lazyWalkMat_pow_mulVec_eq_avg, Finset.sum_const, Finset.card_univ,
        card_lazyWalkIdx, nsmul_eq_mul]
    push_cast
    have h24 : ((24 : ℝ) ^ t) ≠ 0 := pow_ne_zero t (by norm_num)
    field_simp [h24]
  have hbilin :
      (((24 : ℝ) ^ t)⁻¹ *
        ∑ x : SL3Fp p, ∑ w : LazyWalkIdx t,
          f x * g (x * lazyWalkSL3 (ZMod p) t w)) =
        f ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ g) := by
    change _ = ∑ x : SL3Fp p, f x * ((lazyWalkMat p ^ t) *ᵥ g) x
    simp_rw [lazyWalkMat_pow_mulVec_eq_avg p t g]
    have h1 : ∀ x : SL3Fp p,
        f x * ((((24 : ℝ) ^ t)⁻¹) * ∑ w : LazyWalkIdx t, g (x * lazyWalkSL3 (ZMod p) t w)) =
          (((24 : ℝ) ^ t)⁻¹) * (∑ w : LazyWalkIdx t, f x * g (x * lazyWalkSL3 (ZMod p) t w)) := by
      intro x
      rw [← mul_assoc, mul_comm (f x) (((24 : ℝ) ^ t)⁻¹), mul_assoc, Finset.mul_sum]
    simp_rw [h1, ← Finset.mul_sum]
  have hWg_split : (lazyWalkMat p ^ t) *ᵥ g =
      (fun _ => mg) + (lazyWalkMat p ^ t) *ᵥ g0 := by
    have hg_eq : g = (fun _ => mg) + g0 := by ext x; simp [g0]
    conv_lhs => rw [hg_eq]
    rw [Matrix.mulVec_add, hW_const mg]
  have hW_symm_const :
      (fun _ : SL3Fp p => mf) ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ g0) = 0 := by
    change (∑ x : SL3Fp p, mf * ((lazyWalkMat p ^ t) *ᵥ g0) x) = 0
    simp_rw [lazyWalkMat_pow_mulVec_eq_avg p t g0]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hsum_w : ∀ w : LazyWalkIdx t,
        (∑ x : SL3Fp p, g0 (x * lazyWalkSL3 (ZMod p) t w)) = 0 := by
      intro w
      have hcomp := Equiv.sum_comp (Equiv.mulRight (lazyWalkSL3 (ZMod p) t w)) g0
      change (∑ x : SL3Fp p, g0 (x * lazyWalkSL3 (ZMod p) t w)) = ∑ x : SL3Fp p, g0 x at hcomp
      rw [hcomp, hg0_sum]
    simp_rw [hsum_w]
    simp
  have hdiff_eq :
      f ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ g) -
        ((Fintype.card (SL3Fp p) : ℝ)⁻¹) * (∑ x : SL3Fp p, f x) * (∑ x : SL3Fp p, g x) =
      f0 ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ g0) := by
    have hf_eq : f = (fun _ => mf) + f0 := by ext x; simp [f0]
    conv_lhs => arg 1; rw [hf_eq, hWg_split]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hW_symm_const, add_zero]
    have hf0_mg : f0 ⬝ᵥ (fun _ : SL3Fp p => mg) = 0 := by
      change (∑ x : SL3Fp p, f0 x * mg) = 0
      rw [← Finset.sum_mul, hf0_sum, zero_mul]
    have hmf_mg : (fun _ : SL3Fp p => mf) ⬝ᵥ (fun _ : SL3Fp p => mg) =
        ((Fintype.card (SL3Fp p) : ℝ)⁻¹) * (∑ x : SL3Fp p, f x) * (∑ x : SL3Fp p, g x) := by
      change (∑ _x : SL3Fp p, mf * mg) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [mf, mg]
      field_simp [hcard_ne]
    rw [hf0_mg, zero_add, hmf_mg]
    ring
  have hf0_le : f0 ⬝ᵥ f0 ≤ f ⬝ᵥ f := by
    have hpyth : f ⬝ᵥ f = f0 ⬝ᵥ f0 + (Fintype.card (SL3Fp p) : ℝ) * mf ^ 2 := by
      change (∑ x : SL3Fp p, f x * f x) =
        (∑ x : SL3Fp p, (f x - mf) * (f x - mf)) + _
      have hexp : ∀ x : SL3Fp p,
          (f x - mf) * (f x - mf) = f x * f x - 2 * mf * f x + mf ^ 2 := by
        intro x; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmf_def : (Fintype.card (SL3Fp p) : ℝ) * mf = ∑ x : SL3Fp p, f x := by
        dsimp only [mf]; field_simp [hcard_ne]
      rw [← hmf_def]; ring
    nlinarith [sq_nonneg mf, hcard_pos]
  have hg0_le : g0 ⬝ᵥ g0 ≤ g ⬝ᵥ g := by
    have hpyth : g ⬝ᵥ g = g0 ⬝ᵥ g0 + (Fintype.card (SL3Fp p) : ℝ) * mg ^ 2 := by
      change (∑ x : SL3Fp p, g x * g x) =
        (∑ x : SL3Fp p, (g x - mg) * (g x - mg)) + _
      have hexp : ∀ x : SL3Fp p,
          (g x - mg) * (g x - mg) = g x * g x - 2 * mg * g x + mg ^ 2 := by
        intro x; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmg_def : (Fintype.card (SL3Fp p) : ℝ) * mg = ∑ x : SL3Fp p, g x := by
        dsimp only [mg]; field_simp [hcard_ne]
      rw [← hmg_def]; ring
    nlinarith [sq_nonneg mg, hcard_pos]
  rw [hbilin, hdiff_eq]
  have hcs := abs_dotProduct_le_sqrt f0 ((lazyWalkMat p ^ t) *ᵥ g0)
  have hW_norm := norm_sq_lazyWalkMat_pow_mulVec_le p t hg0_sum
  have hpow_nonneg : 0 ≤ (191 / 192 : ℝ) ^ t := pow_nonneg (by norm_num) t
  have hsqrt_W :
      Real.sqrt (((lazyWalkMat p ^ t) *ᵥ g0) ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ g0)) ≤
        (191 / 192 : ℝ) ^ t * Real.sqrt (g0 ⬝ᵥ g0) := by
    calc
      Real.sqrt (((lazyWalkMat p ^ t) *ᵥ g0) ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ g0))
        ≤ Real.sqrt (((191 / 192 : ℝ) ^ t) ^ 2 * (g0 ⬝ᵥ g0)) :=
            Real.sqrt_le_sqrt hW_norm
      _ = Real.sqrt (((191 / 192 : ℝ) ^ t) ^ 2) * Real.sqrt (g0 ⬝ᵥ g0) :=
            Real.sqrt_mul (sq_nonneg _) _
      _ = (191 / 192 : ℝ) ^ t * Real.sqrt (g0 ⬝ᵥ g0) := by
            rw [Real.sqrt_sq hpow_nonneg]
  calc
    |f0 ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ g0)|
      ≤ Real.sqrt (f0 ⬝ᵥ f0) *
          Real.sqrt (((lazyWalkMat p ^ t) *ᵥ g0) ⬝ᵥ ((lazyWalkMat p ^ t) *ᵥ g0)) := hcs
    _ ≤ Real.sqrt (f ⬝ᵥ f) * ((191 / 192 : ℝ) ^ t * Real.sqrt (g ⬝ᵥ g)) := by
          refine mul_le_mul (Real.sqrt_le_sqrt hf0_le) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          exact le_trans hsqrt_W
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg0_le) hpow_nonneg)
    _ = (191 / 192 : ℝ) ^ t * Real.sqrt (f ⬝ᵥ f) * Real.sqrt (g ⬝ᵥ g) := by ring

/-- Left-Cayley `t`-step lazy-walk Expander Mixing Lemma on `SL₃(𝔽_p)` with uniform spectral
contraction `(191 / 192)^t`. -/
theorem left_lazyWalk_expander_mixing (p : ℕ) [Fact p.Prime] (t : ℕ)
    (f g : SL3Fp p → ℝ) :
    |(((24 : ℝ) ^ t)⁻¹ *
        ∑ x : SL3Fp p, ∑ w : LazyWalkIdx t,
          f x * g (lazyWalkSL3 (ZMod p) t w * x)) -
      ((Fintype.card (SL3Fp p) : ℝ)⁻¹) *
        (∑ x : SL3Fp p, f x) * (∑ x : SL3Fp p, g x)| ≤
      (191 / 192 : ℝ) ^ t * Real.sqrt (f ⬝ᵥ f) * Real.sqrt (g ⬝ᵥ g) := by
  let f' : SL3Fp p → ℝ := fun x => f x⁻¹
  let g' : SL3Fp p → ℝ := fun x => g x⁻¹
  have hright := right_lazyWalk_expander_mixing p t f' g'
  have hsum_f : (∑ x : SL3Fp p, f' x) = ∑ x : SL3Fp p, f x :=
    Equiv.sum_comp (Equiv.inv (SL3Fp p)) f
  have hsum_g : (∑ x : SL3Fp p, g' x) = ∑ x : SL3Fp p, g x :=
    Equiv.sum_comp (Equiv.inv (SL3Fp p)) g
  have hdot_f : f' ⬝ᵥ f' = f ⬝ᵥ f :=
    Equiv.sum_comp (Equiv.inv (SL3Fp p)) (fun x => f x * f x)
  have hdot_g : g' ⬝ᵥ g' = g ⬝ᵥ g :=
    Equiv.sum_comp (Equiv.inv (SL3Fp p)) (fun x => g x * g x)
  let wInvEquiv : LazyWalkIdx t ≃ LazyWalkIdx t :=
    Equiv.ofBijective LazyWalkIdx.inv (Function.Involutive.bijective LazyWalkIdx.inv_inv)
  have hwalk_eq :
      (∑ x : SL3Fp p, ∑ w : LazyWalkIdx t,
        f' x * g' (x * lazyWalkSL3 (ZMod p) t w)) =
      ∑ x : SL3Fp p, ∑ w : LazyWalkIdx t,
        f x * g (lazyWalkSL3 (ZMod p) t w * x) := by
    rw [← Equiv.sum_comp (Equiv.inv (SL3Fp p))]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp wInvEquiv]
    apply Finset.sum_congr rfl
    intro w _
    have hw : wInvEquiv w = LazyWalkIdx.inv w := rfl
    rw [hw]
    change f (x⁻¹)⁻¹ * g ((x⁻¹ * lazyWalkSL3 (ZMod p) t (LazyWalkIdx.inv w))⁻¹) =
      f x * g (lazyWalkSL3 (ZMod p) t w * x)
    rw [_root_.mul_inv_rev, inv_inv, lazyWalkSL3_inv, inv_inv]
  rw [hwalk_eq, hsum_f, hsum_g, hdot_f, hdot_g] at hright
  exact hright

end TruthMines.Core.GroupTheory.SL3Kazhdan
