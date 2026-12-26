/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TensorialHodgeRiemannCharacterization.CattaniCut
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Coordinate-Free `𝔰𝔩₂` Weyl Operator Proof of Tensor-Product Kähler Preservation

This module establishes preservation of `SatisfiesKahlerPackage` under `IsTensorProductGPDA` via
the nilpotent polynomial `SL₂(ℝ)` Weyl operator `s = exp(E) exp(-F) exp(E)` and its positive-definite
Weil pairing `⟨u, v⟩ = (-1)^k deg(s(u) · v)`. Because `E_{X ⊗ Y} = E_X ⊗ 1 + 1 ⊗ E_Y` and
`F_{X ⊗ Y} = F_X ⊗ 1 + 1 ⊗ F_Y` are sums of commuting nilpotent tensor operators, `s_{X ⊗ Y} =
s_X ⊗ s_Y` holds by polynomial exponential multiplicativity, transferring the Kähler package to
`X ⊗ Y` without basis choices or Pascal/Vandermonde determinants. Combining this with
`kahlerPackage_of_isHyperplaneCut` (`CattaniCut.lean`) proves the forward direction (`→`) of
`Claim.kahlerPackage_iff_tensorCutHardLefschetz`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TensorialHodgeRiemannCharacterization

open scoped BigOperators TensorProduct

section TruncatedExponentialAndWeyl

/-- Left multiplication by `a : R` as an `ℝ`-linear endomorphism of a commutative `ℝ`-algebra `R`. -/
def mulLeftLin {R : Type*} [CommRing R] [Algebra ℝ R] (a : R) : R →ₗ[ℝ] R :=
  Algebra.lsmul ℝ ℝ R a

theorem mulLeftLin_apply {R : Type*} [CommRing R] [Algebra ℝ R] (a x : R) :
    mulLeftLin a x = a * x := rfl

theorem mulLeftLin_pow_apply {R : Type*} [CommRing R] [Algebra ℝ R] (a : R) (p : ℕ) (x : R) :
    ((mulLeftLin a) ^ p) x = a ^ p * x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih, mulLeftLin_apply, pow_succ', mul_assoc]

/-- Degree-`N` truncated polynomial exponential `∑_{p = 0}^N (p!)⁻¹ • T^p` of a linear endomorphism
`T : V →ₗ[ℝ] V`. -/
noncomputable def truncExp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (T : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  ∑ p ∈ Finset.range (N + 1), ((Nat.factorial p : ℝ)⁻¹) • (T ^ p)

theorem truncExp_eq_of_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N M : ℕ} (hNM : N ≤ M) (T : V →ₗ[ℝ] V) (hnil : T ^ (N + 1) = 0) :
    truncExp M T = truncExp N T := by
  have hpow_zero : ∀ p : ℕ, N + 1 ≤ p → T ^ p = 0 := by
    intro p hp
    rcases Nat.exists_eq_add_of_le hp with ⟨d, rfl⟩
    rw [pow_add, hnil, zero_mul]
  unfold truncExp
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM)) ?_
  intro p _ hpN
  have hle : N + 1 ≤ p := Nat.not_lt.mp (fun h => hpN (Finset.mem_range.mpr h))
  rw [hpow_zero p hle, smul_zero]

/-- Multiplicativity of `truncExp` on commuting nilpotent endomorphisms: if `T₁ * T₂ = T₂ * T₁`,
`T₁ ^ (m + 1) = 0`, and `T₂ ^ (n + 1) = 0`, then
`truncExp (m + n) (T₁ + T₂) = truncExp m T₁ * truncExp n T₂`. -/
theorem truncExp_add_of_comm_nilpotent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m n : ℕ} (T₁ T₂ : V →ₗ[ℝ] V)
    (hcomm : Commute T₁ T₂)
    (hnil₁ : T₁ ^ (m + 1) = 0) (hnil₂ : T₂ ^ (n + 1) = 0) :
    truncExp (m + n) (T₁ + T₂) = (truncExp m T₁).comp (truncExp n T₂) := by
  classical
  have hpow₁ : ∀ i : ℕ, m < i → T₁ ^ i = 0 := by
    intro i hi
    rcases Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi) with ⟨d, rfl⟩
    rw [pow_add, hnil₁, zero_mul]
  have hpow₂ : ∀ j : ℕ, n < j → T₂ ^ j = 0 := by
    intro j hj
    rcases Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj) with ⟨d, rfl⟩
    rw [pow_add, hnil₂, zero_mul]
  change ∑ p ∈ Finset.range (m + n + 1), ((Nat.factorial p : ℝ)⁻¹) • ((T₁ + T₂) ^ p) =
    (∑ i ∈ Finset.range (m + 1), ((Nat.factorial i : ℝ)⁻¹) • (T₁ ^ i)) *
      (∑ j ∈ Finset.range (n + 1), ((Nat.factorial j : ℝ)⁻¹) • (T₂ ^ j))
  have hnat : ∀ (c : ℕ) (f : V →ₗ[ℝ] V), f * (c : V →ₗ[ℝ] V) = (c : ℝ) • f := by
    intro c f
    induction c with
    | zero => simp
    | succ c ih =>
      push_cast
      rw [mul_add, mul_one, ih, add_smul, one_smul]
  have hLHS : ∑ p ∈ Finset.range (m + n + 1), ((Nat.factorial p : ℝ)⁻¹) • ((T₁ + T₂) ^ p) =
      ∑ p ∈ Finset.range (m + n + 1), ∑ i ∈ Finset.range (p + 1),
        (((Nat.factorial i : ℝ)⁻¹ * (Nat.factorial (p - i) : ℝ)⁻¹) • (T₁ ^ i * T₂ ^ (p - i))) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hcomm.add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hnat (p.choose i), smul_smul]
    congr 1
    have hfac_ne1 : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfac_ne2 : (Nat.factorial (p - i) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - i))
    have hfac_p : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hchoose : (Nat.choose p i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (p - i) : ℝ) =
        (Nat.factorial p : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hip
    field_simp [hfac_ne1, hfac_ne2, hfac_p]
    linarith [hchoose]
  rw [hLHS]
  let term : ℕ × ℕ → (V →ₗ[ℝ] V) := fun ij =>
    ((Nat.factorial ij.1 : ℝ)⁻¹ * (Nat.factorial ij.2 : ℝ)⁻¹) • (T₁ ^ ij.1 * T₂ ^ ij.2)
  let Tri : Finset (ℕ × ℕ) :=
    ((Finset.range (m + n + 1)) ×ˢ (Finset.range (m + n + 1))).filter fun ij => ij.1 + ij.2 ≤ m + n
  let Rect : Finset (ℕ × ℕ) := (Finset.range (m + 1)) ×ˢ (Finset.range (n + 1))
  have hTri_eq : (∑ p ∈ Finset.range (m + n + 1), ∑ i ∈ Finset.range (p + 1),
      (((Nat.factorial i : ℝ)⁻¹ * (Nat.factorial (p - i) : ℝ)⁻¹) • (T₁ ^ i * T₂ ^ (p - i)))) =
      ∑ ij ∈ Tri, term ij := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun pi _ => (pi.2, pi.1 - pi.2)) ?_ ?_ ?_ ?_
    · intro ⟨p, i⟩ hpi
      simp only [Finset.mem_sigma, Finset.mem_range] at hpi
      simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro ⟨p₁, i₁⟩ h1 ⟨p₂, i₂⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hsub⟩
      have hp : p₁ = p₂ := by omega
      subst hp
      rfl
    · intro ⟨i, j⟩ hij
      simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · simp
    · intro ⟨p, i⟩ _
      rfl
  have hRect_sub : Rect ⊆ Tri := by
    intro ⟨i, j⟩ hij
    simp only [Rect, Finset.mem_product, Finset.mem_range] at hij
    simp only [Tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hRect_eq_Tri : ∑ ij ∈ Tri, term ij = ∑ ij ∈ Rect, term ij := by
    symm
    refine Finset.sum_subset hRect_sub ?_
    intro ⟨i, j⟩ _ hnot
    simp only [Rect, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
    rcases hnot with hi | hj
    · dsimp [term]
      rw [hpow₁ i (by omega), zero_mul, smul_zero]
    · dsimp [term]
      rw [hpow₂ j (by omega), mul_zero, smul_zero]
  have hRHS : (∑ i ∈ Finset.range (m + 1), ((Nat.factorial i : ℝ)⁻¹) • (T₁ ^ i)) *
      (∑ j ∈ Finset.range (n + 1), ((Nat.factorial j : ℝ)⁻¹) • (T₂ ^ j)) =
      ∑ ij ∈ Rect, term ij := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hTri_eq, hRect_eq_Tri, hRHS]

/-- Nilpotent `SL₂(ℝ)` Weyl operator `s = exp_N(E) ∘ exp_N(-F) ∘ exp_N(E)`. -/
noncomputable def weylOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (E F : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  (truncExp N E).comp ((truncExp N (-F)).comp (truncExp N E))

/-- Tensor-product multiplicativity of `weylOp`. -/
theorem weylOp_tensor {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {m n : ℕ} (E₁ F₁ : V →ₗ[ℝ] V) (E₂ F₂ : W →ₗ[ℝ] W)
    (hE₁ : E₁ ^ (m + 1) = 0) (hF₁ : F₁ ^ (m + 1) = 0)
    (hE₂ : E₂ ^ (n + 1) = 0) (hF₂ : F₂ ^ (n + 1) = 0) :
    weylOp (m + n)
      (TensorProduct.map E₁ LinearMap.id + TensorProduct.map LinearMap.id E₂)
      (TensorProduct.map F₁ LinearMap.id + TensorProduct.map LinearMap.id F₂) =
      TensorProduct.map (weylOp m E₁ F₁) (weylOp n E₂ F₂) := by
  let E₁' : (V ⊗[ℝ] W) →ₗ[ℝ] (V ⊗[ℝ] W) := TensorProduct.map E₁ LinearMap.id
  let E₂' : (V ⊗[ℝ] W) →ₗ[ℝ] (V ⊗[ℝ] W) := TensorProduct.map LinearMap.id E₂
  let nF₁' : (V ⊗[ℝ] W) →ₗ[ℝ] (V ⊗[ℝ] W) := TensorProduct.map (-F₁) LinearMap.id
  let nF₂' : (V ⊗[ℝ] W) →ₗ[ℝ] (V ⊗[ℝ] W) := TensorProduct.map LinearMap.id (-F₂)
  have hpow_mapL : ∀ (T : V →ₗ[ℝ] V) (p : ℕ),
      (TensorProduct.map T (LinearMap.id : W →ₗ[ℝ] W)) ^ p = TensorProduct.map (T ^ p) LinearMap.id := by
    intro T p
    induction p with
    | zero => exact (TensorProduct.map_id).symm
    | succ p ih =>
      rw [pow_succ', ih, pow_succ']
      change (TensorProduct.map T LinearMap.id).comp (TensorProduct.map (T ^ p) LinearMap.id) = _
      rw [← TensorProduct.map_comp, LinearMap.id_comp]
      rfl
  have hpow_mapR : ∀ (T : W →ₗ[ℝ] W) (p : ℕ),
      (TensorProduct.map (LinearMap.id : V →ₗ[ℝ] V) T) ^ p = TensorProduct.map LinearMap.id (T ^ p) := by
    intro T p
    induction p with
    | zero => exact (TensorProduct.map_id).symm
    | succ p ih =>
      rw [pow_succ', ih, pow_succ']
      change (TensorProduct.map LinearMap.id T).comp (TensorProduct.map LinearMap.id (T ^ p)) = _
      rw [← TensorProduct.map_comp, LinearMap.id_comp]
      rfl
  have hcommE : Commute E₁' E₂' := by
    change E₁'.comp E₂' = E₂'.comp E₁'
    dsimp [E₁', E₂']
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.comp_id, LinearMap.id_comp]
  have hcommF : Commute nF₁' nF₂' := by
    change nF₁'.comp nF₂' = nF₂'.comp nF₁'
    dsimp [nF₁', nF₂']
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.comp_id, LinearMap.id_comp]
  have hnilE₁' : E₁' ^ (m + 1) = 0 := by
    dsimp [E₁']; rw [hpow_mapL, hE₁, TensorProduct.map_zero_left]
  have hnilE₂' : E₂' ^ (n + 1) = 0 := by
    dsimp [E₂']; rw [hpow_mapR, hE₂, TensorProduct.map_zero_right]
  have hnF₁ : (-F₁) ^ (m + 1) = 0 := by rw [neg_pow, hF₁, mul_zero]
  have hnF₂ : (-F₂) ^ (n + 1) = 0 := by rw [neg_pow, hF₂, mul_zero]
  have hnilF₁' : nF₁' ^ (m + 1) = 0 := by
    dsimp [nF₁']; rw [hpow_mapL, hnF₁, TensorProduct.map_zero_left]
  have hnilF₂' : nF₂' ^ (n + 1) = 0 := by
    dsimp [nF₂']; rw [hpow_mapR, hnF₂, TensorProduct.map_zero_right]
  have htruncL : ∀ (k : ℕ) (T : V →ₗ[ℝ] V),
      truncExp k (TensorProduct.map T (LinearMap.id : W →ₗ[ℝ] W)) =
        TensorProduct.map (truncExp k T) LinearMap.id := by
    intro k T
    apply TensorProduct.ext'
    intro v w
    unfold truncExp
    rw [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.sum_apply, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ← TensorProduct.smul_tmul', hpow_mapL,
      TensorProduct.map_tmul, LinearMap.id_apply]
  have htruncR : ∀ (k : ℕ) (T : W →ₗ[ℝ] W),
      truncExp k (TensorProduct.map (LinearMap.id : V →ₗ[ℝ] V) T) =
        TensorProduct.map LinearMap.id (truncExp k T) := by
    intro k T
    apply TensorProduct.ext'
    intro v w
    unfold truncExp
    rw [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.sum_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, TensorProduct.tmul_smul, hpow_mapR,
      TensorProduct.map_tmul, LinearMap.id_apply]
  have hexpE : truncExp (m + n) (E₁' + E₂') =
      TensorProduct.map (truncExp m E₁) (truncExp n E₂) := by
    rw [truncExp_add_of_comm_nilpotent E₁' E₂' hcommE hnilE₁' hnilE₂', htruncL, htruncR,
      ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  have hnegF_eq : -(TensorProduct.map F₁ (LinearMap.id : W →ₗ[ℝ] W) +
      TensorProduct.map (LinearMap.id : V →ₗ[ℝ] V) F₂) = nF₁' + nF₂' := by
    apply TensorProduct.ext'
    intro v w
    simp only [nF₁', nF₂', LinearMap.neg_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel
  have hexpF : truncExp (m + n) (-(TensorProduct.map F₁ LinearMap.id +
      TensorProduct.map LinearMap.id F₂)) =
      TensorProduct.map (truncExp m (-F₁)) (truncExp n (-F₂)) := by
    rw [hnegF_eq, truncExp_add_of_comm_nilpotent nF₁' nF₂' hcommF hnilF₁' hnilF₂',
      htruncL, htruncR, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  unfold weylOp
  change (truncExp (m + n) (E₁' + E₂')).comp
    ((truncExp (m + n) (-(TensorProduct.map F₁ LinearMap.id + TensorProduct.map LinearMap.id F₂))).comp
      (truncExp (m + n) (E₁' + E₂'))) = _
  rw [hexpE, hexpF, ← TensorProduct.map_comp, ← TensorProduct.map_comp]

end TruncatedExponentialAndWeyl

section AbstractSL2Weyl

/-- Abstract nilpotent `𝔰𝔩₂` polynomial commutator identities implying
`weylOp N E F * E = (-F) * weylOp N E F` in `V →ₗ[ℝ] V`. -/
theorem weylOp_mul_E_eq_neg_F_mul_weylOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (E F H : V →ₗ[ℝ] V)
    (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : ℝ) • E)
    (hHF : H * F - F * H = (-2 : ℝ) • F)
    (hEnil : E ^ (N + 1) = 0)
    (hFnil : F ^ (N + 1) = 0) :
    (weylOp N E F).comp E = (-F).comp (weylOp N E F) := by
  have hnFE : (-F) * E = E * (-F) + H := by
    ext v
    have hv := LinearMap.congr_fun hEF v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.add_apply, map_neg] at hv ⊢
    rw [← hv]
    abel
  have hnFH : (-F) * H = H * (-F) + (2 : ℝ) • (-F) := by
    ext v
    have hv := LinearMap.congr_fun hHF v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.smul_apply] at hv ⊢
    have h2 : (-2 : ℝ) • F v = -((2 : ℝ) • F v) := neg_smul (2 : ℝ) (F v)
    rw [h2] at hv
    have h3 : -(F (H v)) = -(H (F v)) + -((2 : ℝ) • F v) := by
      calc
        -(F (H v)) = (H (F v) - F (H v)) - H (F v) := by abel
        _ = -((2 : ℝ) • F v) - H (F v) := by rw [hv]
        _ = -(H (F v)) + -((2 : ℝ) • F v) := by abel
    rw [h3, map_neg, smul_neg]
  have hHE' : H * E = E * H + (2 : ℝ) • E := by
    ext v
    have hv := LinearMap.congr_fun hHE v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply] at hv ⊢
    rw [← hv]
    abel
  have hFp_E : ∀ p : ℕ,
      (-F) ^ p * E =
        E * (-F) ^ p + (p : ℝ) • (H * (-F) ^ (p - 1)) +
          ((p : ℝ) * ((p : ℝ) - 1)) • ((-F) ^ (p - 1)) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      by_cases hp0 : p = 0
      · subst hp0
        simp [hnFE]
      · have hsub1 : p + 1 - 1 = p := Nat.add_sub_cancel p 1
        have hp_pow : (-F) ^ p = (-F) * (-F) ^ (p - 1) := by
          rcases Nat.exists_eq_succ_of_ne_zero hp0 with ⟨q, rfl⟩
          simp [pow_succ']
        rw [pow_succ', mul_assoc, ih, hsub1]
        simp only [mul_add, mul_smul_comm]
        have hterm1 : (-F) * (E * (-F) ^ p) = E * (-F) ^ (p + 1) + H * (-F) ^ p := by
          rw [← mul_assoc, hnFE, add_mul, pow_succ', mul_assoc]
        have hterm2 : (-F) * (H * (-F) ^ (p - 1)) =
            H * (-F) ^ p + (2 : ℝ) • (-F) ^ p := by
          rw [← mul_assoc, hnFH, add_mul, mul_assoc, smul_mul_assoc, ← hp_pow]
        have hterm3 : (-F) * (-F) ^ (p - 1) = (-F) ^ p := hp_pow.symm
        rw [hterm1, hterm2, hterm3]
        ext v
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Nat.cast_add, Nat.cast_one,
          smul_add, smul_smul, add_sub_cancel_right, ← pow_succ']
        have hscalar : (p : ℝ) * 2 + (p : ℝ) * ((p : ℝ) - 1) = ((p : ℝ) + 1) * (p : ℝ) := by
          ring
        have hadd1 : (H * (-F) ^ p) v + (p : ℝ) • (H * (-F) ^ p) v =
            ((p : ℝ) + 1) • (H * (-F) ^ p) v := by
          rw [add_smul, one_smul, add_comm]
        calc
          (E * (-F) ^ (p + 1)) v + (H * (-F) ^ p) v +
              ((p : ℝ) • (H * (-F) ^ p) v + ((p : ℝ) * 2) • ((-F) ^ p) v) +
              ((p : ℝ) * ((p : ℝ) - 1)) • ((-F) ^ p) v
            = (E * (-F) ^ (p + 1)) v +
                ((H * (-F) ^ p) v + (p : ℝ) • (H * (-F) ^ p) v) +
                (((p : ℝ) * 2) • ((-F) ^ p) v + ((p : ℝ) * ((p : ℝ) - 1)) • ((-F) ^ p) v) := by
              abel
          _ = (E * (-F) ^ (p + 1)) v + ((p : ℝ) + 1) • (H * (-F) ^ p) v +
                (((p : ℝ) + 1) * (p : ℝ)) • ((-F) ^ p) v := by
              rw [hadd1, ← add_smul, hscalar]
  have hnF_Ep : ∀ p : ℕ,
      (-F) * E ^ p =
        E ^ p * (-F) + (p : ℝ) • (E ^ (p - 1) * H) +
          ((p : ℝ) * ((p : ℝ) - 1)) • (E ^ (p - 1)) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      by_cases hp0 : p = 0
      · subst hp0
        simp [hnFE]
      · have hsub1 : p + 1 - 1 = p := Nat.add_sub_cancel p 1
        have hp_pow : E ^ p = E ^ (p - 1) * E := by
          rcases Nat.exists_eq_succ_of_ne_zero hp0 with ⟨q, rfl⟩
          simp [pow_succ]
        rw [pow_succ, ← mul_assoc, ih, hsub1]
        simp only [add_mul, smul_mul_assoc]
        have hterm1 : E ^ p * (-F) * E = E ^ (p + 1) * (-F) + E ^ p * H := by
          rw [mul_assoc, hnFE, mul_add, ← mul_assoc, ← pow_succ]
        have hterm2 : E ^ (p - 1) * H * E = E ^ p * H + (2 : ℝ) • E ^ p := by
          rw [mul_assoc, hHE', mul_add, ← mul_assoc, mul_smul_comm, ← hp_pow]
        have hterm3 : E ^ (p - 1) * E = E ^ p := hp_pow.symm
        rw [hterm1, hterm2, hterm3]
        ext v
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Nat.cast_add, Nat.cast_one,
          smul_add, smul_smul, add_sub_cancel_right, ← pow_succ]
        have hscalar : (p : ℝ) * 2 + (p : ℝ) * ((p : ℝ) - 1) = ((p : ℝ) + 1) * (p : ℝ) := by
          ring
        have hadd1 : (E ^ p * H) v + (p : ℝ) • (E ^ p * H) v =
            ((p : ℝ) + 1) • (E ^ p * H) v := by
          rw [add_smul, one_smul, add_comm]
        calc
          (E ^ (p + 1) * (-F)) v + (E ^ p * H) v +
              ((p : ℝ) • (E ^ p * H) v + ((p : ℝ) * 2) • (E ^ p) v) +
              ((p : ℝ) * ((p : ℝ) - 1)) • (E ^ p) v
            = (E ^ (p + 1) * (-F)) v + ((E ^ p * H) v + (p : ℝ) • (E ^ p * H) v) +
                (((p : ℝ) * 2) • (E ^ p) v + ((p : ℝ) * ((p : ℝ) - 1)) • (E ^ p) v) := by
              abel
          _ = (E ^ (p + 1) * (-F)) v + ((p : ℝ) + 1) • (E ^ p * H) v +
                (((p : ℝ) + 1) * (p : ℝ)) • (E ^ p) v := by
              rw [hadd1, ← add_smul, hscalar]
  have hnFnil : (-F) ^ (N + 1) = 0 := by rw [neg_pow, hFnil, mul_zero]
  have hE_high : ∀ q : ℕ, N + 1 ≤ q → E ^ q = 0 := by
    intro q hq
    rcases Nat.exists_eq_add_of_le hq with ⟨d, rfl⟩
    rw [pow_add, hEnil, zero_mul]
  have hnF_high : ∀ q : ℕ, N + 1 ≤ q → (-F) ^ q = 0 := by
    intro q hq
    rcases Nat.exists_eq_add_of_le hq with ⟨d, rfl⟩
    rw [pow_add, hnFnil, zero_mul]
  have hexpE_ext : truncExp N E = truncExp (N + 2) E :=
    (truncExp_eq_of_pow_eq_zero (by omega) E hEnil).symm
  have hexpnF_ext : truncExp N (-F) = truncExp (N + 2) (-F) :=
    (truncExp_eq_of_pow_eq_zero (by omega) (-F) hnFnil).symm
  have hfac1 : ∀ q : ℕ,
      (Nat.factorial (q + 1) : ℝ)⁻¹ * ((q + 1 : ℕ) : ℝ) = (Nat.factorial q : ℝ)⁻¹ := by
    intro q
    have hfac : (Nat.factorial (q + 1) : ℝ) = ((q + 1 : ℕ) : ℝ) * (Nat.factorial q : ℝ) := by
      exact_mod_cast Nat.factorial_succ q
    have hq1_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    have hfq_ne : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    rw [hfac]
    field_simp [hq1_ne, hfq_ne]
  have hfac2 : ∀ r : ℕ,
      (Nat.factorial (r + 1 + 1) : ℝ)⁻¹ *
        (((r + 1 + 1 : ℕ) : ℝ) * (((r + 1 + 1 : ℕ) : ℝ) - 1)) =
      (Nat.factorial r : ℝ)⁻¹ := by
    intro r
    have hf1 : (Nat.factorial (r + 1 + 1) : ℝ) =
        ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.factorial r : ℝ) := by
      have hs1 := Nat.factorial_succ (r + 1)
      have hs2 := Nat.factorial_succ r
      rw [hs2] at hs1
      have hmul : (r + 1 + 1) * ((r + 1) * Nat.factorial r) =
          (r + 2) * (r + 1) * Nat.factorial r := by ring
      rw [hmul] at hs1
      exact_mod_cast hs1
    have hr2_ne : ((r + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfr_ne : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hf1]
    have hnum : ((r + 1 + 1 : ℕ) : ℝ) * (((r + 1 + 1 : ℕ) : ℝ) - 1) =
        ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hnum]
    field_simp [hr2_ne, hr1_ne, hfr_ne]
  have hIdA : (truncExp N (-F)) * E = (E + H + (-F)) * (truncExp N (-F)) := by
    rw [hexpnF_ext]
    unfold truncExp
    rw [Finset.sum_mul]
    simp_rw [smul_mul_assoc]
    have hsum1 : ∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • ((-F) ^ p * E) =
        (∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • (E * (-F) ^ p)) +
        (∑ p ∈ Finset.range (N + 3),
          ((Nat.factorial p : ℝ)⁻¹ * (p : ℝ)) • (H * (-F) ^ (p - 1))) +
        (∑ p ∈ Finset.range (N + 3),
          ((Nat.factorial p : ℝ)⁻¹ * ((p : ℝ) * ((p : ℝ) - 1))) • ((-F) ^ (p - 1))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hFp_E p, smul_add, smul_add, smul_smul, smul_smul]
    change ∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • ((-F) ^ p * E) =
      (E + H + (-F)) * ∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • ((-F) ^ p)
    rw [hsum1]
    have hpart1 : ∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • (E * (-F) ^ p) =
        E * ∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • ((-F) ^ p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => (mul_smul_comm _ E _).symm
    have hpart2 : ∑ p ∈ Finset.range (N + 3),
        ((Nat.factorial p : ℝ)⁻¹ * (p : ℝ)) • (H * (-F) ^ (p - 1)) =
        H * ∑ q ∈ Finset.range (N + 3), ((Nat.factorial q : ℝ)⁻¹) • ((-F) ^ q) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero, Nat.add_sub_cancel]
      have htail : ∑ q ∈ Finset.range (N + 3), ((Nat.factorial q : ℝ)⁻¹) • ((-F) ^ q) =
          ∑ q ∈ Finset.range (N + 2), ((Nat.factorial q : ℝ)⁻¹) • ((-F) ^ q) := by
        rw [Finset.sum_range_succ, hnF_high (N + 2) (by omega), smul_zero, add_zero]
      rw [htail, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_smul_comm, hfac1 q]
    have hpart3 : ∑ p ∈ Finset.range (N + 3),
        ((Nat.factorial p : ℝ)⁻¹ * ((p : ℝ) * ((p : ℝ) - 1))) • ((-F) ^ (p - 1)) =
        (-F) * ∑ r ∈ Finset.range (N + 3), ((Nat.factorial r : ℝ)⁻¹) • ((-F) ^ r) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, add_zero, Nat.zero_add,
        Nat.cast_one, sub_self, Nat.add_sub_cancel]
      have htail : ∑ r ∈ Finset.range (N + 3), ((Nat.factorial r : ℝ)⁻¹) • ((-F) ^ r) =
          ∑ r ∈ Finset.range (N + 1), ((Nat.factorial r : ℝ)⁻¹) • ((-F) ^ r) := by
        rw [Finset.sum_range_succ, hnF_high (N + 2) (by omega), smul_zero, add_zero,
          Finset.sum_range_succ, hnF_high (N + 1) (by omega), smul_zero, add_zero]
      rw [htail, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_smul_comm, ← pow_succ', hfac2 r]
    rw [hpart1, hpart2, hpart3, ← add_mul, ← add_mul]
  have hIdB : (-F) * (truncExp N E) = (truncExp N E) * (E + H + (-F)) := by
    rw [hexpE_ext]
    unfold truncExp
    rw [Finset.mul_sum]
    have hsum1 : ∑ p ∈ Finset.range (N + 3), (-F) * (((Nat.factorial p : ℝ)⁻¹) • (E ^ p)) =
        (∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • (E ^ p * (-F))) +
        (∑ p ∈ Finset.range (N + 3),
          ((Nat.factorial p : ℝ)⁻¹ * (p : ℝ)) • (E ^ (p - 1) * H)) +
        (∑ p ∈ Finset.range (N + 3),
          ((Nat.factorial p : ℝ)⁻¹ * ((p : ℝ) * ((p : ℝ) - 1))) • (E ^ (p - 1))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_smul_comm, hnF_Ep p, smul_add, smul_add, smul_smul, smul_smul]
    change ∑ p ∈ Finset.range (N + 3), (-F) * (((Nat.factorial p : ℝ)⁻¹) • (E ^ p)) =
      (∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • (E ^ p)) * (E + H + (-F))
    rw [hsum1]
    have hpart1 : ∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • (E ^ p * (-F)) =
        (∑ p ∈ Finset.range (N + 3), ((Nat.factorial p : ℝ)⁻¹) • (E ^ p)) * (-F) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => (smul_mul_assoc _ (E ^ p) (-F)).symm
    have hpart2 : ∑ p ∈ Finset.range (N + 3),
        ((Nat.factorial p : ℝ)⁻¹ * (p : ℝ)) • (E ^ (p - 1) * H) =
        (∑ q ∈ Finset.range (N + 3), ((Nat.factorial q : ℝ)⁻¹) • (E ^ q)) * H := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero, Nat.add_sub_cancel]
      have htail : ∑ q ∈ Finset.range (N + 3), ((Nat.factorial q : ℝ)⁻¹) • (E ^ q) =
          ∑ q ∈ Finset.range (N + 2), ((Nat.factorial q : ℝ)⁻¹) • (E ^ q) := by
        rw [Finset.sum_range_succ, hE_high (N + 2) (by omega), smul_zero, add_zero]
      rw [htail, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_mul_assoc, hfac1 q]
    have hpart3 : ∑ p ∈ Finset.range (N + 3),
        ((Nat.factorial p : ℝ)⁻¹ * ((p : ℝ) * ((p : ℝ) - 1))) • (E ^ (p - 1)) =
        (∑ r ∈ Finset.range (N + 3), ((Nat.factorial r : ℝ)⁻¹) • (E ^ r)) * E := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, add_zero, Nat.zero_add,
        Nat.cast_one, sub_self, Nat.add_sub_cancel]
      have htail : ∑ r ∈ Finset.range (N + 3), ((Nat.factorial r : ℝ)⁻¹) • (E ^ r) =
          ∑ r ∈ Finset.range (N + 1), ((Nat.factorial r : ℝ)⁻¹) • (E ^ r) := by
        rw [Finset.sum_range_succ, hE_high (N + 2) (by omega), smul_zero, add_zero,
          Finset.sum_range_succ, hE_high (N + 1) (by omega), smul_zero, add_zero]
      rw [htail, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_mul_assoc, ← pow_succ, hfac2 r]
    rw [hpart1, hpart2, hpart3, mul_add, mul_add]
    abel
  have hIdC : (truncExp N E) * E = E * (truncExp N E) := by
    unfold truncExp
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
  change (truncExp N E) * ((truncExp N (-F)) * (truncExp N E)) * E =
    (-F) * ((truncExp N E) * ((truncExp N (-F)) * (truncExp N E)))
  calc
    (truncExp N E) * ((truncExp N (-F)) * (truncExp N E)) * E
      = (truncExp N E) * (truncExp N (-F)) * ((truncExp N E) * E) := by
          simp only [mul_assoc]
    _ = (truncExp N E) * ((truncExp N (-F)) * E) * (truncExp N E) := by
          rw [hIdC]; simp only [mul_assoc]
    _ = ((truncExp N E) * (E + H + (-F))) * ((truncExp N (-F)) * (truncExp N E)) := by
          rw [hIdA]; simp only [mul_assoc]
    _ = (-F) * ((truncExp N E) * ((truncExp N (-F)) * (truncExp N E))) := by
          rw [← hIdB]; simp only [mul_assoc]

end AbstractSL2Weyl

section LowestWeightAndWitness

/-- Action of `H`, `F`, `(-F)^q`, and `weylOp N E F` on a lowest-weight vector `z`
(`H z = -c • z`, `F z = 0`, `E^(c + 1) z = 0`, `c ≤ N`). -/
theorem sl2_F_E_pow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E F H : V →ₗ[ℝ] V)
    (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : ℝ) • E)
    {w₀ : ℝ} {u : V} (hu : H u = w₀ • u) :
    ∀ p : ℕ,
      H ((E ^ p) u) = (w₀ + 2 * (p : ℝ)) • ((E ^ p) u) ∧
      F ((E ^ p) u) = (E ^ p) (F u) -
        ((p : ℝ) * (w₀ + (p : ℝ) - 1)) • ((E ^ (p - 1)) u) := by
  have hHE_apply : ∀ x : V, H (E x) = E (H x) + (2 : ℝ) • E x := by
    intro x
    have hx := LinearMap.congr_fun hHE x
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at hx
    calc
      H (E x) = (H (E x) - E (H x)) + E (H x) := by abel
      _ = (2 : ℝ) • E x + E (H x) := by rw [hx]
      _ = E (H x) + (2 : ℝ) • E x := by abel
  have hFE_apply : ∀ x : V, F (E x) = E (F x) - H x := by
    intro x
    have hx := LinearMap.congr_fun hEF x
    simp only [Module.End.mul_apply, LinearMap.sub_apply] at hx
    calc
      F (E x) = E (F x) - (E (F x) - F (E x)) := by abel
      _ = E (F x) - H x := by rw [hx]
  intro p
  induction p with
  | zero =>
    simp [hu]
  | succ p ih =>
    rcases ih with ⟨ihH, ihF⟩
    constructor
    · rw [pow_succ', Module.End.mul_apply, hHE_apply, ihH, map_smul, ← add_smul]
      congr 1
      push_cast
      ring
    · by_cases hp0 : p = 0
      · subst hp0
        simp only [Nat.zero_add, pow_one, Nat.cast_one, add_sub_cancel_right, one_mul,
          Nat.sub_self, pow_zero, Module.End.one_apply, hFE_apply, hu]
      · have hsub : p + 1 - 1 = p := Nat.add_sub_cancel p 1
        have hpow_p : E ((E ^ (p - 1)) u) = (E ^ p) u := by
          rcases Nat.exists_eq_succ_of_ne_zero hp0 with ⟨q, rfl⟩
          simp [pow_succ']
        rw [pow_succ', Module.End.mul_apply, hFE_apply, ihF, ihH, hsub, map_sub, map_smul,
          hpow_p, ← Module.End.mul_apply, ← pow_succ']
        have hsc : ((p : ℝ) * (w₀ + (p : ℝ) - 1)) + (w₀ + 2 * (p : ℝ)) =
            (((p + 1 : ℕ) : ℝ) * (w₀ + ((p + 1 : ℕ) : ℝ) - 1)) := by
          push_cast
          ring
        rw [sub_sub, ← add_smul, hsc]

theorem weylOp_apply_lowest_weight {V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (E F H : V →ₗ[ℝ] V)
    (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : ℝ) • E)
    {c : ℕ} (hcN : c ≤ N) {z : V}
    (hHz : H z = (-(c : ℝ)) • z)
    (hFz : F z = 0)
    (hEcz : (E ^ (c + 1)) z = 0) :
    weylOp N E F z = ((Nat.factorial c : ℝ)⁻¹) • ((E ^ c) z) := by
  classical
  have hFE := sl2_F_E_pow E F H hEF hHE hHz
  have hEp_high : ∀ p : ℕ, c + 1 ≤ p → (E ^ p) z = 0 := by
    intro p hp
    rcases Nat.exists_eq_add_of_le hp with ⟨d, rfl⟩
    rw [Nat.add_comm (c + 1) d, pow_add, Module.End.mul_apply, hEcz, map_zero]
  have hnF_step : ∀ p : ℕ, (-F) ((E ^ p) z) =
      (-(p : ℝ) * ((c : ℝ) + 1 - (p : ℝ))) • ((E ^ (p - 1)) z) := by
    intro p
    have h1 := (hFE p).2
    rw [hFz, map_zero, zero_sub] at h1
    change -(F ((E ^ p) z)) = _
    rw [h1, neg_neg]
    congr 1
    ring
  -- Formula for ((-F)^q) ((E^p) z) for p ≤ c
  have hnFq_Ep : ∀ (q p : ℕ), p ≤ c →
      ((-F) ^ q) ((E ^ p) z) =
        if q ≤ p then
          ((-1 : ℝ) ^ q * (Nat.factorial p : ℝ) * (Nat.factorial (c - p + q) : ℝ) *
            ((Nat.factorial (p - q) : ℝ)⁻¹ * (Nat.factorial (c - p) : ℝ)⁻¹)) • ((E ^ (p - q)) z)
        else 0 := by
    intro q
    induction q with
    | zero =>
      intro p hp
      simp only [Nat.zero_le, ↓reduceIte, pow_zero, Module.End.one_apply, one_mul, Nat.add_zero,
        Nat.sub_zero]
      have hf1 : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hf2 : (Nat.factorial (c - p) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c - p))
      have hsc : (Nat.factorial p : ℝ) * (Nat.factorial (c - p) : ℝ) *
          ((Nat.factorial p : ℝ)⁻¹ * (Nat.factorial (c - p) : ℝ)⁻¹) = 1 := by
        field_simp [hf1, hf2]
      rw [hsc, one_smul]
    | succ q ih =>
      intro p hp
      rw [pow_succ', Module.End.mul_apply, ih p hp]
      by_cases hqp : q + 1 ≤ p
      · have hqp0 : q ≤ p := by omega
        have hpq_pos : 1 ≤ p - q := by omega
        simp only [hqp0, hqp, ↓reduceIte, map_smul, hnF_step (p - q), smul_smul]
        have hsub_eq : p - q - 1 = p - (q + 1) := by omega
        rw [hsub_eq]
        congr 1
        have hfpq : (Nat.factorial (p - q) : ℝ) =
            ((p - q : ℕ) : ℝ) * (Nat.factorial (p - (q + 1)) : ℝ) := by
          have heq : p - q = (p - (q + 1)) + 1 := by omega
          rw [heq, Nat.factorial_succ]
          push_cast
          ring
        have hfcq : (Nat.factorial (c - p + (q + 1)) : ℝ) =
            ((c - p + q + 1 : ℕ) : ℝ) * (Nat.factorial (c - p + q) : ℝ) := by
          have heq : c - p + (q + 1) = (c - p + q) + 1 := by omega
          rw [heq, Nat.factorial_succ]
          push_cast
          ring
        have hcast1 : ((p - q : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := Nat.cast_sub hqp0
        have hcast2 : (c : ℝ) + 1 - ((p - q : ℕ) : ℝ) = ((c - p + q + 1 : ℕ) : ℝ) := by
          have hc_le : p ≤ c := hp
          push_cast [Nat.cast_sub hc_le, Nat.cast_sub hqp0]
          ring
        have hne1 : ((p - q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hne2 : (Nat.factorial (p - (q + 1)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : (Nat.factorial (c - p) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfpq, hfcq, hcast2, pow_succ]
        field_simp [hne1, hne2, hne3]
      · simp only [hqp, ↓reduceIte]
        by_cases hqp0 : q ≤ p
        · have heq_pq : q = p := by omega
          subst heq_pq
          simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, Module.End.one_apply, map_smul]
          have h0 : (-F) z = 0 := by simp [hFz]
          rw [h0, smul_zero]
        · simp only [hqp0, ↓reduceIte, map_zero]
  -- Evaluate exp_N(E) z
  have hexpEz : (truncExp N E) z =
      ∑ p ∈ Finset.range (c + 1), ((Nat.factorial p : ℝ)⁻¹) • ((E ^ p) z) := by
    unfold truncExp
    rw [LinearMap.sum_apply]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hcN)) ?_
    intro p _ hpc
    have hle : c + 1 ≤ p := Nat.not_lt.mp (fun h => hpc (Finset.mem_range.mpr h))
    rw [hEp_high p hle, smul_zero]
  -- Evaluate exp_N(-F) (exp_N(E) z)
  have hexpnF_expEz : (truncExp N (-F)) ((truncExp N E) z) =
      ((Nat.factorial c : ℝ)⁻¹) • ((E ^ c) z) := by
    rw [hexpEz, map_sum]
    have hinner : ∀ p ∈ Finset.range (c + 1),
        (truncExp N (-F)) (((Nat.factorial p : ℝ)⁻¹) • ((E ^ p) z)) =
          ∑ q ∈ Finset.range (p + 1),
            ((-1 : ℝ) ^ q * (Nat.factorial (c - p + q) : ℝ) *
              ((Nat.factorial q : ℝ)⁻¹ * (Nat.factorial (p - q) : ℝ)⁻¹ *
                (Nat.factorial (c - p) : ℝ)⁻¹)) • ((E ^ (p - q)) z) := by
      intro p hp_mem
      have hpc : p ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
      rw [map_smul]
      unfold truncExp
      rw [LinearMap.sum_apply, Finset.smul_sum]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_trans hpc hcN))) ?_).symm.trans
        (Finset.sum_congr rfl fun q hq => ?_)
      · intro q _ hqp_not
        have hgt : ¬ q ≤ p := fun hle => hqp_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        rw [LinearMap.smul_apply, hnFq_Ep q p hpc]
        simp only [hgt, ↓reduceIte, smul_zero]
      · have hqp : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [LinearMap.smul_apply, hnFq_Ep q p hpc]
        simp only [hqp, ↓reduceIte, smul_smul]
        congr 1
        have hfp : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
        field_simp [hfp]
    rw [Finset.sum_congr rfl hinner]
    -- Reindex (p, q) with 0 ≤ q ≤ p ≤ c to (m = p - q, q) with 0 ≤ m ≤ c and 0 ≤ q ≤ c - m
    let coeff : ℕ → ℕ → ℝ := fun m q =>
      (-1 : ℝ) ^ q * (Nat.factorial (c - m) : ℝ) *
        ((Nat.factorial q : ℝ)⁻¹ * (Nat.factorial m : ℝ)⁻¹ * (Nat.factorial (c - m - q) : ℝ)⁻¹)
    have hreindex :
        (∑ p ∈ Finset.range (c + 1), ∑ q ∈ Finset.range (p + 1),
          ((-1 : ℝ) ^ q * (Nat.factorial (c - p + q) : ℝ) *
            ((Nat.factorial q : ℝ)⁻¹ * (Nat.factorial (p - q) : ℝ)⁻¹ *
              (Nat.factorial (c - p) : ℝ)⁻¹)) • ((E ^ (p - q)) z)) =
        ∑ m ∈ Finset.range (c + 1), ∑ q ∈ Finset.range (c - m + 1),
          (coeff m q) • ((E ^ m) z) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun pq _ => ⟨pq.1 - pq.2, pq.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨p, q⟩ hpq
        simp only [Finset.mem_sigma, Finset.mem_range] at hpq ⊢
        omega
      · intro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
        rcases Sigma.mk.inj_iff.mp heq with ⟨hm, hq_eq⟩
        have hm' : p₁ - q₁ = p₂ - q₂ := hm
        have hq12 : q₁ = q₂ := eq_of_heq hq_eq
        subst hq12
        have hp12 : p₁ = p₂ := by omega
        subst hp12
        rfl
      · intro ⟨m, q⟩ hmq
        simp only [Finset.mem_sigma, Finset.mem_range] at hmq
        refine ⟨⟨m + q, q⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · ext
          · exact Nat.add_sub_cancel m q
          · rfl
      · intro ⟨p, q⟩ hpq
        simp only [Finset.mem_sigma, Finset.mem_range] at hpq
        dsimp [coeff]
        have h1 : c - (p - q) = c - p + q := by omega
        have h2 : c - (p - q) - q = c - p := by omega
        rw [h2, h1]
    rw [hreindex]
    have hbin_sum : ∀ m ∈ Finset.range (c + 1),
        ∑ q ∈ Finset.range (c - m + 1), (coeff m q) • ((E ^ m) z) =
          if m = c then ((Nat.factorial c : ℝ)⁻¹) • ((E ^ c) z) else 0 := by
      intro m hm_mem
      have hmc : m ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
      rw [← Finset.sum_smul]
      have hsum_c : ∑ q ∈ Finset.range (c - m + 1), coeff m q =
          ((Nat.factorial m : ℝ)⁻¹) * ((-1 : ℝ) + 1) ^ (c - m) := by
        rw [add_pow (-1 : ℝ) 1 (c - m), Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq_le : q ≤ c - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        simp only [one_pow, mul_one]
        dsimp [coeff]
        have hchoose : (Nat.choose (c - m) q : ℝ) * (Nat.factorial q : ℝ) *
            (Nat.factorial (c - m - q) : ℝ) = (Nat.factorial (c - m) : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hq_le
        have hfq : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hfcmq : (Nat.factorial (c - m - q) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfq, hfm, hfcmq]
        nlinarith [hchoose]
      rw [hsum_c]
      by_cases hmeq : m = c
      · subst hmeq
        simp
      · have hne0 : c - m ≠ 0 := by omega
        simp [hmeq, zero_pow hne0]
    rw [Finset.sum_congr rfl hbin_sum, Finset.sum_ite_eq']
    have hc_mem : c ∈ Finset.range (c + 1) := Finset.mem_range.mpr (Nat.lt_succ_self c)
    simp only [hc_mem, ↓reduceIte]
  -- Apply outer exp_N(E): since E (E^c z) = E^(c + 1) z = 0, only r = 0 survives
  unfold weylOp
  change (truncExp N E) ((truncExp N (-F)) ((truncExp N E) z)) = _
  rw [hexpnF_expEz, map_smul]
  unfold truncExp
  rw [LinearMap.sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0
    rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', rfl⟩
    rw [LinearMap.smul_apply]
    have hkill : ((E ^ (r' + 1)) ((E ^ c) z)) = 0 := by
      rw [← Module.End.mul_apply, ← pow_add]
      exact hEp_high (r' + 1 + c) (by omega)
    rw [hkill, smul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ N)))

/-- Centered grading weight operator `H_X` acting as `(2k - m) • id` on `X.piece k`. -/
noncomputable def weightOp {m : ℕ} (X : GradedPoincareDualityAlgebra m) :
    X.Carrier →ₗ[ℝ] X.Carrier :=
  ∑ k ∈ Finset.range (m + 1),
    ((2 * (k : ℝ) - (m : ℝ)) : ℝ) • ((X.piece k).subtype.comp (projPiece X k))

theorem weightOp_of_mem {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk : k ≤ m) {x : X.Carrier} (hx : x ∈ X.piece k) :
    weightOp X x = ((2 * (k : ℝ) - (m : ℝ)) : ℝ) • x := by
  unfold weightOp
  rw [LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      projPiece_of_mem X k hx]
  · intro j _ hjk
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    have h0 : projPiece X j x = 0 := by
      exact Subtype.ext (by
        change (DirectSum.decompose X.piece x j : X.Carrier) = 0
        rw [DirectSum.decompose_of_mem_ne X.piece hx hjk.symm])
    rw [h0, ZeroMemClass.coe_zero, smul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Coordinate-free `𝔰𝔩₂` Weyl-operator Kähler witness on `(X, L)`. -/
structure WeylKahlerWitness {m : ℕ} (X : GradedPoincareDualityAlgebra m) (L : X.piece 1) where
  F : X.Carrier →ₗ[ℝ] X.Carrier
  F_zero : ∀ x ∈ X.piece 0, F x = 0
  F_mem : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ X.piece k, F x ∈ X.piece (k - 1)
  sl2_comm : mulLeftLin (L : X.Carrier) * F - F * mulLeftLin (L : X.Carrier) = weightOp X
  inner : X.Carrier →ₗ[ℝ] X.Carrier →ₗ[ℝ] ℝ
  inner_symm : ∀ u v : X.Carrier, inner u v = inner v u
  inner_pos : ∀ u : X.Carrier, u ≠ 0 → 0 < inner u u
  inner_orthog : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ∀ u ∈ X.piece k₁, ∀ v ∈ X.piece k₂, inner u v = 0
  weyl_mem : ∀ k : ℕ, k ≤ m → ∀ u ∈ X.piece k,
    weylOp m (mulLeftLin (L : X.Carrier)) F u ∈ X.piece (m - k)
  weyl_pairing : ∀ k : ℕ, k ≤ m → ∀ u ∈ X.piece k, ∀ v ∈ X.piece k,
    (-1 : ℝ) ^ k * X.deg (weylOp m (mulLeftLin (L : X.Carrier)) F u * v) = inner u v

theorem mulLeftLin_pow_nilpotent {m : ℕ} (X : GradedPoincareDualityAlgebra m) (L : X.piece 1) :
    (mulLeftLin (L : X.Carrier)) ^ (m + 1) = 0 := by
  have hpiece : ∀ (k : ℕ) (x : X.Carrier), x ∈ X.piece k →
      ((mulLeftLin (L : X.Carrier)) ^ (m + 1)) x = 0 := by
    intro k x hx
    rw [mulLeftLin_pow_apply]
    have hm : (L : X.Carrier) ^ (m + 1) * x ∈ X.piece (m + 1 + k) :=
      SetLike.mul_mem_graded (pow_mem_piece_one X L.2 (m + 1)) hx
    rw [X.vanish_gt (m + 1 + k) (by omega)] at hm
    exact hm
  ext x
  classical
  rw [← DirectSum.sum_support_decompose X.piece x, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  exact hpiece k _ (DirectSum.decompose X.piece x k).2

theorem witness_F_pow_nilpotent {m : ℕ} {X : GradedPoincareDualityAlgebra m} {L : X.piece 1}
    (W : WeylKahlerWitness X L) : W.F ^ (m + 1) = 0 := by
  have hstep : ∀ (p k : ℕ) (x : X.Carrier), x ∈ X.piece k →
      (k < p → ((W.F ^ p) x) = 0) ∧ (p ≤ k → ((W.F ^ p) x) ∈ X.piece (k - p)) := by
    intro p
    induction p with
    | zero =>
      intro k x hx
      refine ⟨fun h => by omega, fun _ => by simpa using hx⟩
    | succ p ih =>
      intro k x hx
      rcases ih k x hx with ⟨ih_lt, ih_le⟩
      refine ⟨?_, ?_⟩
      · intro hkp
        rw [pow_succ', Module.End.mul_apply]
        by_cases hlt : k < p
        · rw [ih_lt hlt, map_zero]
        · have heq : k = p := by omega
          subst heq
          have hmem0 : (W.F ^ k) x ∈ X.piece 0 := by simpa using ih_le le_rfl
          exact W.F_zero _ hmem0
      · intro hple
        rw [pow_succ', Module.End.mul_apply]
        have hmem_p : (W.F ^ p) x ∈ X.piece (k - p) := ih_le (by omega)
        have h1 : 1 ≤ k - p := by omega
        have hsub : k - p - 1 = k - (p + 1) := by omega
        rw [← hsub]
        exact W.F_mem (k - p) h1 _ hmem_p
  ext x
  classical
  rw [← DirectSum.sum_support_decompose X.piece x, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkm : k ≤ m
  · exact (hstep (m + 1) k _ (DirectSum.decompose X.piece x k).2).1 (by omega)
  · have hzero : ((DirectSum.decompose X.piece x k : X.piece k) : X.Carrier) = 0 := by
      let y : X.Carrier := ((DirectSum.decompose X.piece x k : X.piece k) : X.Carrier)
      have hy : y ∈ X.piece k := (DirectSum.decompose X.piece x k).2
      rw [X.vanish_gt k (by omega)] at hy
      exact hy
    rw [hzero, map_zero]

theorem witness_HE_comm {m : ℕ} {X : GradedPoincareDualityAlgebra m} {L : X.piece 1} :
    weightOp X * mulLeftLin (L : X.Carrier) - mulLeftLin (L : X.Carrier) * weightOp X =
      (2 : ℝ) • mulLeftLin (L : X.Carrier) := by
  have hpiece : ∀ (k : ℕ) (x : X.Carrier), x ∈ X.piece k →
      (weightOp X * mulLeftLin (L : X.Carrier) - mulLeftLin (L : X.Carrier) * weightOp X) x =
        ((2 : ℝ) • mulLeftLin (L : X.Carrier)) x := by
    intro k x hx
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, mulLeftLin_apply]
    by_cases hkm : k < m
    · have hLx : (L : X.Carrier) * x ∈ X.piece (k + 1) := by
        have hm := SetLike.mul_mem_graded L.2 hx
        rwa [Nat.add_comm 1 k] at hm
      rw [weightOp_of_mem X (by omega) hLx, weightOp_of_mem X (by omega) hx, mul_smul_comm,
        ← sub_smul]
      congr 1
      push_cast
      ring
    · have hLx0 : (L : X.Carrier) * x = 0 := by
        have hm : (L : X.Carrier) * x ∈ X.piece (1 + k) := SetLike.mul_mem_graded L.2 hx
        rw [X.vanish_gt (1 + k) (by omega)] at hm
        exact hm
      by_cases hkeq : k = m
      · subst hkeq
        rw [weightOp_of_mem X le_rfl hx, mul_smul_comm, hLx0, map_zero, smul_zero, sub_zero,
          smul_zero]
      · have hx0 : x = 0 := by
          have hm := hx
          rw [X.vanish_gt k (by omega)] at hm
          exact hm
        simp [hx0]
  ext x
  classical
  rw [← DirectSum.sum_support_decompose X.piece x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => hpiece k _ (DirectSum.decompose X.piece x k).2

theorem witness_HF_comm {m : ℕ} {X : GradedPoincareDualityAlgebra m} {L : X.piece 1}
    (W : WeylKahlerWitness X L) :
    weightOp X * W.F - W.F * weightOp X = (-2 : ℝ) • W.F := by
  have hpiece : ∀ (k : ℕ) (x : X.Carrier), x ∈ X.piece k →
      (weightOp X * W.F - W.F * weightOp X) x = ((-2 : ℝ) • W.F) x := by
    intro k x hx
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [W.F_zero x hx, weightOp_of_mem X (Nat.zero_le m) hx, map_smul, W.F_zero x hx,
        map_zero, smul_zero, sub_zero, smul_zero]
    · by_cases hkm : k ≤ m
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hFx : W.F x ∈ X.piece (k - 1) := W.F_mem k hk1 x hx
        rw [weightOp_of_mem X (by omega) hFx, weightOp_of_mem X hkm hx, map_smul, ← sub_smul]
        congr 1
        rw [Nat.cast_sub hk1]
        push_cast
        ring
      · have hx0 : x = 0 := by
          have hm := hx
          rw [X.vanish_gt k (by omega)] at hm
          exact hm
        simp [hx0]
  ext x
  classical
  rw [← DirectSum.sum_support_decompose X.piece x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => hpiece k _ (DirectSum.decompose X.piece x k).2

/-- Any graded Poincaré duality algebra `(W, E)` admitting a `WeylKahlerWitness` satisfies
`Hard Lefschetz` and `Hodge–Riemann` at `E`. -/
theorem kahler_of_weylKahlerWitness {N : ℕ} (W : GradedPoincareDualityAlgebra N)
    (E : W.piece 1) (wit : WeylKahlerWitness W E) :
    SatisfiesHardLefschetz W {E} ∧ SatisfiesHodgeRiemann W {E} := by
  let Eop := mulLeftLin (E : W.Carrier)
  -- Strong induction on k (2 * k ≤ N) proving both HR and HL in degree k
  have hBoth : ∀ k : ℕ, 2 * k ≤ N →
      (∀ z ∈ W.piece k, z ≠ 0 → (E : W.Carrier) ^ (N - 2 * k + 1) * z = 0 →
        0 < (-1 : ℝ) ^ k * W.deg ((E : W.Carrier) ^ (N - 2 * k) * z * z)) ∧
      IsLefschetzMultiplier W k ((E : W.Carrier) ^ (N - 2 * k)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hHR0 : ∀ z ∈ W.piece 0, z ≠ 0 → (E : W.Carrier) ^ (N - 2 * 0 + 1) * z = 0 →
          0 < (-1 : ℝ) ^ 0 * W.deg ((E : W.Carrier) ^ (N - 2 * 0) * z * z) := by
        intro z hz hzne hprim
        have hHz : weightOp W z = (-(N : ℝ)) • z := by
          simpa using weightOp_of_mem W (Nat.zero_le N) hz
        have hFz : wit.F z = 0 := wit.F_zero z hz
        have hEcz : (Eop ^ (N + 1)) z = 0 := by
          rw [mulLeftLin_pow_apply]
          simpa using hprim
        have hweyl := weylOp_apply_lowest_weight N Eop wit.F (weightOp W)
          wit.sl2_comm witness_HE_comm le_rfl hHz hFz hEcz
        have hpair := wit.weyl_pairing 0 (Nat.zero_le N) z hz z hz
        rw [hweyl, mulLeftLin_pow_apply, smul_mul_assoc, map_smul, smul_eq_mul] at hpair
        have hfac_pos : 0 < (Nat.factorial N : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos N)
        have hdeg_eq : (-1 : ℝ) ^ 0 * W.deg ((E : W.Carrier) ^ (N - 2 * 0) * z * z) =
            (Nat.factorial N : ℝ) * wit.inner z z := by
          have h1 : (-1 : ℝ) ^ 0 * ((Nat.factorial N : ℝ)⁻¹ * W.deg ((E : W.Carrier) ^ N * z * z)) =
              wit.inner z z := by
            simpa [mul_assoc] using hpair
          have hne : (Nat.factorial N : ℝ) ≠ 0 := ne_of_gt hfac_pos
          simp only [pow_zero, one_mul] at h1 ⊢
          calc
            W.deg ((E : W.Carrier) ^ N * z * z) =
                (Nat.factorial N : ℝ) * ((Nat.factorial N : ℝ)⁻¹ *
                  W.deg ((E : W.Carrier) ^ N * z * z)) := by
              field_simp [hne]
            _ = (Nat.factorial N : ℝ) * wit.inner z z := by rw [h1]
        rw [hdeg_eq]
        exact mul_pos hfac_pos (wit.inner_pos z hzne)
      refine ⟨hHR0, ?_⟩
      rw [isLefschetzMultiplier_iff_inj W hk (pow_mem_piece_one W E.2 _)]
      intro x hx hmul0
      by_contra hxne
      have hprim : (E : W.Carrier) ^ (N - 2 * 0 + 1) * x = 0 := by
        have hexp : N - 2 * 0 + 1 = (N - 2 * 0) + 1 := rfl
        rw [hexp, pow_succ', mul_assoc, hmul0, mul_zero]
      have hpos := hHR0 x hx hxne hprim
      have h0 : W.deg ((E : W.Carrier) ^ (N - 2 * 0) * x * x) = 0 := by
        rw [hmul0, zero_mul, map_zero]
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    | succ k ih =>
      intro hk
      have hk_prev : 2 * k ≤ N := by omega
      have hMult_prev := (ih hk_prev).2
      let c : ℕ := N - 2 * (k + 1)
      have hcN : c ≤ N := by omega
      have hHR_k1 : ∀ z ∈ W.piece (k + 1), z ≠ 0 → (E : W.Carrier) ^ (c + 1) * z = 0 →
          0 < (-1 : ℝ) ^ (k + 1) * W.deg ((E : W.Carrier) ^ c * z * z) := by
        intro z hz hzne hprim
        have hHz : weightOp W z = (-(c : ℝ)) • z := by
          rw [weightOp_of_mem W (by omega) hz]
          congr 1
          have hle : 2 * (k + 1) ≤ N := hk
          dsimp [c]
          rw [Nat.cast_sub hle]
          push_cast
          ring
        -- Use [F, E^(c + 1)] z = 0 and HL at degree k to deduce F z = 0
        have hFE := (sl2_F_E_pow Eop wit.F (weightOp W) wit.sl2_comm witness_HE_comm hHz (c + 1)).2
        have hcoef0 : ((c + 1 : ℕ) : ℝ) * (-(c : ℝ) + ((c + 1 : ℕ) : ℝ) - 1) = 0 := by
          push_cast; ring
        rw [hcoef0, zero_smul, sub_zero, mulLeftLin_pow_apply, hprim, map_zero,
          mulLeftLin_pow_apply] at hFE
        have hEp_Fz : (E : W.Carrier) ^ (N - 2 * k) * wit.F z = 0 := by
          have hexp : N - 2 * k = (c + 1) + 1 := by omega
          rw [hexp, pow_succ', mul_assoc, ← hFE, mul_zero]
        have hFz_mem : wit.F z ∈ W.piece k := by
          simpa using wit.F_mem (k + 1) (by omega) z hz
        have hFz : wit.F z = 0 := hMult_prev.2.1 (wit.F z) hFz_mem hEp_Fz
        have hEcz : (Eop ^ (c + 1)) z = 0 := by rwa [mulLeftLin_pow_apply]
        have hweyl := weylOp_apply_lowest_weight N Eop wit.F (weightOp W)
          wit.sl2_comm witness_HE_comm hcN hHz hFz hEcz
        have hpair := wit.weyl_pairing (k + 1) (by omega) z hz z hz
        rw [hweyl, mulLeftLin_pow_apply, smul_mul_assoc, map_smul, smul_eq_mul] at hpair
        have hfac_pos : 0 < (Nat.factorial c : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
        have hfac_ne : (Nat.factorial c : ℝ) ≠ 0 := ne_of_gt hfac_pos
        have hdeg_eq : (-1 : ℝ) ^ (k + 1) * W.deg ((E : W.Carrier) ^ c * z * z) =
            (Nat.factorial c : ℝ) * wit.inner z z := by
          calc
            (-1 : ℝ) ^ (k + 1) * W.deg ((E : W.Carrier) ^ c * z * z) =
                (Nat.factorial c : ℝ) * ((-1 : ℝ) ^ (k + 1) *
                  ((Nat.factorial c : ℝ)⁻¹ * W.deg ((E : W.Carrier) ^ c * z * z))) := by
              field_simp [hfac_ne]
            _ = (Nat.factorial c : ℝ) * wit.inner z z := by rw [hpair]
        rw [hdeg_eq]
        exact mul_pos hfac_pos (wit.inner_pos z hzne)
      refine ⟨hHR_k1, ?_⟩
      rw [isLefschetzMultiplier_iff_inj W hk (pow_mem_piece_one W E.2 _)]
      intro x hx hmul0
      by_contra hxne
      have hprim : (E : W.Carrier) ^ (c + 1) * x = 0 := by
        rw [pow_succ', mul_assoc]
        change (E : W.Carrier) * ((E : W.Carrier) ^ (N - 2 * (k + 1)) * x) = 0
        rw [hmul0, mul_zero]
      have hpos := hHR_k1 x hx hxne hprim
      have h0 : W.deg ((E : W.Carrier) ^ c * x * x) = 0 := by
        change W.deg (((E : W.Carrier) ^ (N - 2 * (k + 1)) * x) * x) = 0
        rw [hmul0, zero_mul, map_zero]
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  refine ⟨?_, ?_⟩
  · intro k hk M hM
    rw [Set.mem_singleton_iff] at hM
    rw [hM]
    exact (hBoth k hk).2
  · intro k hk M hM z hz hzne hprim
    rw [Set.mem_singleton_iff] at hM
    rw [hM] at hprim ⊢
    exact (hBoth k hk).1 z hz hzne hprim

end LowestWeightAndWitness


section ConstructWitnessFromKahler

theorem invMulPieceMap_mul_self {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    {j : ℕ} (hj : 2 * j ≤ m) (P : X.Carrier) (hP : P ∈ X.piece (m - 2 * j))
    (hMult : IsLefschetzMultiplier X j P) (u : X.piece j) :
    invMulPieceMap X hj P hP (mulPieceMap X hj P hP u) = u := by
  have hinv := mul_invMulPieceMap X hj P hP hMult (mulPieceMap X hj P hP u)
  change P * (invMulPieceMap X hj P hP (mulPieceMap X hj P hP u) : X.Carrier) = P * u.1 at hinv
  have hdiff : P * ((invMulPieceMap X hj P hP (mulPieceMap X hj P hP u) : X.Carrier) - u.1) = 0 := by
    rw [mul_sub, hinv, sub_self]
  have hmem : (invMulPieceMap X hj P hP (mulPieceMap X hj P hP u) : X.Carrier) - u.1 ∈ X.piece j :=
    Submodule.sub_mem _ (invMulPieceMap X hj P hP (mulPieceMap X hj P hP u)).2 u.2
  have hzero := hMult.2.1 _ hmem hdiff
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- Primitive projection in any degree `j` (`2 * j ≤ m`), including `j = 0`. -/
noncomputable def primProjAll {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (j : ℕ) (hj : 2 * j ≤ m) : X.piece j →ₗ[ℝ] X.piece j :=
  if hj0 : 1 ≤ j then primProjMap X hj0 hj L else LinearMap.id

theorem primProjAll_is_prim {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (hHL : SatisfiesHardLefschetz X {L})
    (j : ℕ) (hj : 2 * j ≤ m) (v : X.piece j) :
    (L : X.Carrier) ^ (m - 2 * j + 1) * (primProjAll X L j hj v : X.Carrier) = 0 := by
  unfold primProjAll
  split_ifs with hj0
  · exact primProjMap_is_prim X hj0 hj L (hHL (j - 1) (by omega) L (Set.mem_singleton L)) v
  · have hj_eq : j = 0 := by omega
    subst hj_eq
    simp only [LinearMap.id_apply, Nat.mul_zero, Nat.sub_zero]
    let y : X.Carrier := (L : X.Carrier) ^ (m + 1) * v.1
    have hy : y ∈ X.piece ((m + 1) + 0) :=
      SetLike.mul_mem_graded (pow_mem_piece_one X L.2 (m + 1)) v.2
    rw [X.vanish_gt ((m + 1) + 0) (by omega)] at hy
    exact hy

theorem primProjAll_eq_self_of_prim {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (j : ℕ) (hj : 2 * j ≤ m) (z : X.piece j)
    (hz : (L : X.Carrier) ^ (m - 2 * j + 1) * z.1 = 0) :
    primProjAll X L j hj z = z := by
  unfold primProjAll
  split_ifs with hj0
  · exact primProjMap_eq_self_of_prim X hj0 hj L z hz
  · rfl

theorem primProjMap_raiseOne_eq_zero {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (hHL : SatisfiesHardLefschetz X {L})
    {j : ℕ} (hj0 : 1 ≤ j) (hj : 2 * j ≤ m) (w : X.piece (j - 1)) :
    primProjMap X hj0 hj L (raiseOneMap X hj0 L w) = 0 := by
  have hj1 : 2 * (j - 1) ≤ m := by omega
  have hMult := hHL (j - 1) hj1 L (Set.mem_singleton L)
  have hstep : primStepMap X hj0 hj L (raiseOneMap X hj0 L w) =
      mulPieceMap X hj1 ((L : X.Carrier) ^ (m - 2 * (j - 1)))
        (pow_mem_piece_one X L.2 _) w := by
    apply Subtype.ext
    change (L : X.Carrier) ^ (m - 2 * j + 1) * ((L : X.Carrier) * w.1) =
      (L : X.Carrier) ^ (m - 2 * (j - 1)) * w.1
    rw [← mul_assoc, ← pow_succ]
    have hexp : m - 2 * j + 1 + 1 = m - 2 * (j - 1) := by omega
    rw [hexp]
  unfold primProjMap
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  rw [hstep, invMulPieceMap_mul_self X hj1 _ _ hMult w, sub_self]

def shiftToDualMap {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (j k : ℕ) (_hjk : j ≤ k) (hkj : k + j ≤ m) :
    X.piece k →ₗ[ℝ] X.piece (m - j) where
  toFun x := ⟨(L : X.Carrier) ^ (m - k - j) * x.1, by
    have hm := SetLike.mul_mem_graded (pow_mem_piece_one X L.2 (m - k - j)) x.2
    have hd : (m - k - j) + k = m - j := by omega
    rwa [hd] at hm⟩
  map_add' x y := by ext; exact mul_add _ x.1 y.1
  map_smul' c x := by ext; exact mul_smul_comm c _ x.1

/-- Closed-form primitive string extractor `Π_{j, k} : X.piece k →ₗ[ℝ] X.piece j` (zero outside
`j ≤ k ∧ k + j ≤ m`). -/
noncomputable def stringProjTotal {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (j k : ℕ) : X.piece k →ₗ[ℝ] X.piece j :=
  if h : j ≤ k ∧ k + j ≤ m then
    (primProjAll X L j (by omega)).comp
      ((invMulPieceMap X (by omega : 2 * j ≤ m) ((L : X.Carrier) ^ (m - 2 * j))
        (pow_mem_piece_one X L.2 _)).comp (shiftToDualMap X L j k h.1 h.2))
  else 0

theorem stringProjTotal_is_prim {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (hHL : SatisfiesHardLefschetz X {L})
    (j k : ℕ) (x : X.piece k) :
    (L : X.Carrier) ^ (m - 2 * j + 1) * (stringProjTotal X L j k x : X.Carrier) = 0 := by
  unfold stringProjTotal
  split_ifs with h
  · exact primProjAll_is_prim X L hHL j (by omega) _
  · simp

def raisePowMap {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (j k : ℕ) (hjk : j ≤ k) :
    X.piece j →ₗ[ℝ] X.piece k where
  toFun z := ⟨(L : X.Carrier) ^ (k - j) * z.1, by
    have hm := SetLike.mul_mem_graded (pow_mem_piece_one X L.2 (k - j)) z.2
    have hd : (k - j) + j = k := by omega
    rwa [hd] at hm⟩
  map_add' u v := by ext; exact mul_add _ u.1 v.1
  map_smul' c u := by ext; exact mul_smul_comm c _ u.1

theorem stringProjTotal_on_prim_string {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (hHL : SatisfiesHardLefschetz X {L})
    {r k : ℕ} (hrk : r ≤ k) (hkr : k + r ≤ m) (z : X.piece r)
    (hz : (L : X.Carrier) ^ (m - 2 * r + 1) * z.1 = 0) (j : ℕ) :
    stringProjTotal X L j k (raisePowMap X L r k hrk z) =
      if hjr : j = r then hjr ▸ z else 0 := by
  unfold stringProjTotal
  by_cases h : j ≤ k ∧ k + j ≤ m
  · rw [dite_eq_left_of_eq_true (eq_true h), LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hjr : j = r
    · subst hjr
      simp only [↓reduceDIte]
      have hj : 2 * j ≤ m := by omega
      have hshift : shiftToDualMap X L j k h.1 h.2 (raisePowMap X L j k hrk z) =
          mulPieceMap X hj ((L : X.Carrier) ^ (m - 2 * j)) (pow_mem_piece_one X L.2 _) z := by
        apply Subtype.ext
        change (L : X.Carrier) ^ (m - k - j) * ((L : X.Carrier) ^ (k - j) * z.1) =
          (L : X.Carrier) ^ (m - 2 * j) * z.1
        rw [← mul_assoc, ← pow_add]
        have hexp : m - k - j + (k - j) = m - 2 * j := by omega
        rw [hexp]
      rw [hshift, invMulPieceMap_mul_self X hj _ _ (hHL j hj L (Set.mem_singleton L)) z,
        primProjAll_eq_self_of_prim X L j hj z hz]
    · simp only [hjr, ↓reduceDIte]
      have hj : 2 * j ≤ m := by omega
      by_cases hlt : j < r
      · have hzero : shiftToDualMap X L j k h.1 h.2 (raisePowMap X L r k hrk z) = 0 := by
          apply Subtype.ext
          change (L : X.Carrier) ^ (m - k - j) * ((L : X.Carrier) ^ (k - r) * z.1) = 0
          rw [← mul_assoc, ← pow_add]
          have hexp : m - k - j + (k - r) = (r - j - 1) + (m - 2 * r + 1) := by omega
          rw [hexp, pow_add, mul_assoc, hz, mul_zero]
        rw [hzero, map_zero, map_zero]
      · have hgt : r < j := by omega
        have hj0 : 1 ≤ j := by omega
        let w : X.piece (j - 1) := raisePowMap X L r (j - 1) (by omega) z
        have hshift : shiftToDualMap X L j k h.1 h.2 (raisePowMap X L r k hrk z) =
            mulPieceMap X hj ((L : X.Carrier) ^ (m - 2 * j)) (pow_mem_piece_one X L.2 _)
              (raiseOneMap X hj0 L w) := by
          apply Subtype.ext
          change (L : X.Carrier) ^ (m - k - j) * ((L : X.Carrier) ^ (k - r) * z.1) =
            (L : X.Carrier) ^ (m - 2 * j) * ((L : X.Carrier) * ((L : X.Carrier) ^ (j - 1 - r) * z.1))
          rw [← mul_assoc, ← pow_add, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
          have hexp : m - k - j + (k - r) = (m - 2 * j + 1) + (j - 1 - r) := by omega
          rw [hexp]
        rw [hshift, invMulPieceMap_mul_self X hj _ _ (hHL j hj L (Set.mem_singleton L))]
        unfold primProjAll
        rw [dite_eq_left_of_eq_true (eq_true hj0)]
        exact primProjMap_raiseOne_eq_zero X L hHL hj0 hj w
  · rw [dite_eq_right_of_eq_false (eq_false h), LinearMap.zero_apply]
    by_cases hjr : j = r
    · subst hjr
      exact False.elim (h ⟨hrk, hkr⟩)
    · simp only [hjr, ↓reduceDIte]

theorem lefschetz_decomp_eq {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (hHL : SatisfiesHardLefschetz X {L})
    {k : ℕ} (hkm : k ≤ m) (x : X.piece k) :
    x = ∑ j ∈ Finset.range (min k (m - k) + 1),
      if h : j ≤ k then raisePowMap X L j k h (stringProjTotal X L j k x) else 0 := by
  -- Step 1: prove existence of some primitive string decomposition for all k ≤ m
  have hexists_low : ∀ (q : ℕ), 2 * q ≤ m → ∀ y : X.piece q,
      ∃ z : (j : ℕ) → X.piece j,
        (∀ j ≤ q, (L : X.Carrier) ^ (m - 2 * j + 1) * (z j).1 = 0) ∧
        y = ∑ j ∈ Finset.range (q + 1),
          if h : j ≤ q then raisePowMap X L j q h (z j) else 0 := by
    intro q
    induction q with
    | zero =>
      intro hq y
      refine ⟨fun j => if h : j = 0 then h ▸ y else 0, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [↓reduceDIte, Nat.mul_zero, Nat.sub_zero]
        let u : X.Carrier := (L : X.Carrier) ^ (m + 1) * y.1
        have hu : u ∈ X.piece ((m + 1) + 0) :=
          SetLike.mul_mem_graded (pow_mem_piece_one X L.2 (m + 1)) y.2
        rw [X.vanish_gt ((m + 1) + 0) (by omega)] at hu
        exact hu
      · rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        simp only [le_rfl, ↓reduceDIte]
        apply Subtype.ext
        change y.1 = (L : X.Carrier) ^ (0 - 0) * y.1
        rw [Nat.sub_self, pow_zero, one_mul]
    | succ q ih =>
      intro hq y
      have hq_prev : 2 * q ≤ m := by omega
      have hq1 : 1 ≤ q + 1 := by omega
      let z_top : X.piece (q + 1) := primProjMap X hq1 hq L y
      let w : X.piece q :=
        invMulPieceMap X hq_prev ((L : X.Carrier) ^ (m - 2 * q))
          (pow_mem_piece_one X L.2 _) (primStepMap X hq1 hq L y)
      have hy_split : y = z_top + raiseOneMap X hq1 L w := by
        dsimp [z_top, primProjMap, w]
        abel
      rcases ih hq_prev w with ⟨z', hz'_prim, hw_eq⟩
      let z : (j : ℕ) → X.piece j := fun j =>
        if h : j = q + 1 then h ▸ z_top else z' j
      refine ⟨z, ?_, ?_⟩
      · intro j hj
        dsimp [z]
        split_ifs with hjeq
        · subst hjeq
          exact primProjMap_is_prim X hq1 hq L (hHL q hq_prev L (Set.mem_singleton L)) y
        · exact hz'_prim j (by omega)
      · rw [Finset.sum_range_succ]
        have hlast : (if h : q + 1 ≤ q + 1 then raisePowMap X L (q + 1) (q + 1) h (z (q + 1)) else 0) =
            z_top := by
          simp only [le_rfl, ↓reduceDIte, z]
          apply Subtype.ext
          change (L : X.Carrier) ^ ((q + 1) - (q + 1)) * z_top.1 = z_top.1
          rw [Nat.sub_self, pow_zero, one_mul]
        have hinit : (∑ j ∈ Finset.range (q + 1),
            if h : j ≤ q + 1 then raisePowMap X L j (q + 1) h (z j) else 0) =
            raiseOneMap X hq1 L w := by
          rw [hw_eq, map_sum]
          refine Finset.sum_congr rfl fun j hj_mem => ?_
          have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
          have hjq1 : j ≤ q + 1 := by omega
          have hjne : j ≠ q + 1 := by omega
          simp only [hjq, hjq1, ↓reduceDIte, z, hjne]
          apply Subtype.ext
          change (L : X.Carrier) ^ (q + 1 - j) * (z' j).1 =
            (L : X.Carrier) * ((L : X.Carrier) ^ (q - j) * (z' j).1)
          rw [← mul_assoc, ← pow_succ']
          have hexp : q - j + 1 = q + 1 - j := by omega
          rw [hexp]
        rw [hlast, hinit, add_comm (raiseOneMap X hq1 L w) z_top]
        exact hy_split
  have hexists_all :
      ∃ z : (j : ℕ) → X.piece j,
        (∀ j ≤ min k (m - k), (L : X.Carrier) ^ (m - 2 * j + 1) * (z j).1 = 0) ∧
        x = ∑ j ∈ Finset.range (min k (m - k) + 1),
          if h : j ≤ k then raisePowMap X L j k h (z j) else 0 := by
    by_cases h2k : 2 * k ≤ m
    · have hmin : min k (m - k) = k := Nat.min_eq_left (by omega)
      rw [hmin]
      exact hexists_low k h2k x
    · have hk' : 2 * (m - k) ≤ m := by omega
      have hmin : min k (m - k) = m - k := Nat.min_eq_right (by omega)
      rw [hmin]
      let x_dual : X.piece (m - (m - k)) := ⟨x.1, by
        have heq : m - (m - k) = k := by omega
        rw [heq]
        exact x.2⟩
      let y : X.piece (m - k) :=
        invMulPieceMap X hk' ((L : X.Carrier) ^ (m - 2 * (m - k)))
          (pow_mem_piece_one X L.2 _) x_dual
      have hy_mul : (L : X.Carrier) ^ (m - 2 * (m - k)) * y.1 = x.1 :=
        mul_invMulPieceMap X hk' _ _ (hHL (m - k) hk' L (Set.mem_singleton L)) x_dual
      rcases hexists_low (m - k) hk' y with ⟨z, hz_prim, hy_eq⟩
      refine ⟨z, hz_prim, ?_⟩
      apply Subtype.ext
      rw [← hy_mul]
      have hy_val : y.1 = ∑ j ∈ Finset.range (m - k + 1),
          ((if h : j ≤ m - k then raisePowMap X L j (m - k) h (z j) else 0 : X.piece (m - k)) :
            X.Carrier) := by
        rw [← Submodule.coe_sum, ← hy_eq]
      rw [hy_val, Finset.mul_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j hj_mem => ?_
      have hj_le : j ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hjk : j ≤ k := by omega
      simp only [hj_le, hjk, ↓reduceDIte]
      change (L : X.Carrier) ^ (m - 2 * (m - k)) * ((L : X.Carrier) ^ (m - k - j) * (z j).1) =
        (L : X.Carrier) ^ (k - j) * (z j).1
      rw [← mul_assoc, ← pow_add]
      have hexp : (m - 2 * (m - k)) + (m - k - j) = k - j := by omega
      rw [hexp]
  rcases hexists_all with ⟨z, hz_prim, hx_eq⟩
  have hproj : ∀ j₀ ∈ Finset.range (min k (m - k) + 1),
      stringProjTotal X L j₀ k x = z j₀ := by
    intro j₀ hj₀_mem
    have hj₀_le : j₀ ≤ min k (m - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem)
    conv_lhs => rw [hx_eq]
    rw [map_sum, Finset.sum_eq_single j₀]
    · have hj₀k : j₀ ≤ k := le_trans hj₀_le (Nat.min_le_left k (m - k))
      have hkj₀ : k + j₀ ≤ m := by
        have h1 : j₀ ≤ m - k := le_trans hj₀_le (Nat.min_le_right k (m - k))
        omega
      simp only [hj₀k, ↓reduceDIte]
      rw [stringProjTotal_on_prim_string X L hHL hj₀k hkj₀ (z j₀) (hz_prim j₀ hj₀_le) j₀]
      simp only [↓reduceDIte]
    · intro r hr_mem hr_ne
      have hr_le : r ≤ min k (m - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
      have hrk : r ≤ k := le_trans hr_le (Nat.min_le_left k (m - k))
      have hkr : k + r ≤ m := by
        have h1 : r ≤ m - k := le_trans hr_le (Nat.min_le_right k (m - k))
        omega
      simp only [hrk, ↓reduceDIte]
      rw [stringProjTotal_on_prim_string X L hHL hrk hkr (z r) (hz_prim r hr_le) j₀]
      have hne_symm : j₀ ≠ r := hr_ne.symm
      simp only [hne_symm, ↓reduceDIte]
    · intro hnot
      exact False.elim (hnot hj₀_mem)
  conv_lhs => rw [hx_eq]
  refine Finset.sum_congr rfl fun j hj_mem => ?_
  rw [hproj j hj_mem]

noncomputable def loweringPieceMap {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (k : ℕ) : X.piece k →ₗ[ℝ] X.piece (k - 1) :=
  if _ : 1 ≤ k ∧ k ≤ m then
    ∑ j ∈ Finset.range (min (k - 1) (m - k) + 1),
      if hj : j ≤ k - 1 then
        (((k - j : ℕ) : ℝ) * ((m - j - k + 1 : ℕ) : ℝ)) •
          ((raisePowMap X L j (k - 1) hj).comp (stringProjTotal X L j k))
      else 0
  else 0

noncomputable def loweringOp {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) : X.Carrier →ₗ[ℝ] X.Carrier :=
  ∑ k ∈ Finset.range (m + 1),
    if _ : 1 ≤ k then
      ((X.piece (k - 1)).subtype.comp (loweringPieceMap X L k)).comp (projPiece X k)
    else 0

theorem loweringOp_zero_piece {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (x : X.Carrier) (hx : x ∈ X.piece 0) :
    loweringOp X L x = 0 := by
  unfold loweringOp
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hk
  · simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    have hk0 : k ≠ 0 := by omega
    have h0 : projPiece X k x = 0 := by
      exact Subtype.ext (by
        change (DirectSum.decompose X.piece x k : X.Carrier) = 0
        rw [DirectSum.decompose_of_mem_ne X.piece hx hk0.symm])
    rw [h0, map_zero, ZeroMemClass.coe_zero]
  · rfl

theorem loweringOp_of_mem_piece {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (x : X.piece k) :
    loweringOp X L x.1 = (loweringPieceMap X L k x : X.Carrier) := by
  unfold loweringOp
  rw [LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp only [hk1, ↓reduceDIte, LinearMap.comp_apply, Submodule.coe_subtype]
    have hproj : projPiece X k x.1 = x := projPiece_of_mem X k x.2
    rw [hproj]
  · intro q _ hqk
    split_ifs with hq1
    · simp only [LinearMap.comp_apply, Submodule.coe_subtype]
      have h0 : projPiece X q x.1 = 0 := by
        exact Subtype.ext (by
          change (DirectSum.decompose X.piece x.1 q : X.Carrier) = 0
          rw [DirectSum.decompose_of_mem_ne X.piece x.2 hqk.symm])
      rw [h0, map_zero, ZeroMemClass.coe_zero]
    · rfl
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)))

theorem loweringOp_mem_piece {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (k : ℕ) (hk1 : 1 ≤ k) (x : X.Carrier) (hx : x ∈ X.piece k) :
    loweringOp X L x ∈ X.piece (k - 1) := by
  by_cases hkm : k ≤ m
  · rw [loweringOp_of_mem_piece X L hk1 hkm ⟨x, hx⟩]
    exact (loweringPieceMap X L k ⟨x, hx⟩).2
  · have hx0 : x = 0 := by
      have hm := hx
      rw [X.vanish_gt k (by omega)] at hm
      exact hm
    rw [hx0, map_zero]
    exact Submodule.zero_mem _

theorem loweringOp_on_prim_string {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (hHL : SatisfiesHardLefschetz X {L})
    {r k : ℕ} (hrk : r ≤ k) (hkr : k + r ≤ m) (z : X.piece r)
    (hz : (L : X.Carrier) ^ (m - 2 * r + 1) * z.1 = 0) :
    (r < k →
      loweringOp X L ((L : X.Carrier) ^ (k - r) * z.1) =
        (((k - r : ℕ) : ℝ) * ((m - r - k + 1 : ℕ) : ℝ)) •
          ((L : X.Carrier) ^ (k - 1 - r) * z.1)) ∧
    (r = k → loweringOp X L ((L : X.Carrier) ^ (k - r) * z.1) = 0) := by
  have hkm : k ≤ m := by omega
  let u : X.piece k := raisePowMap X L r k hrk z
  have hu_val : u.1 = (L : X.Carrier) ^ (k - r) * z.1 := rfl
  rw [← hu_val]
  refine ⟨?_, ?_⟩
  · intro hrlt
    have hk1 : 1 ≤ k := by omega
    rw [loweringOp_of_mem_piece X L hk1 hkm u]
    unfold loweringPieceMap
    simp only [hk1, hkm, and_self, ↓reduceDIte, LinearMap.sum_apply, Submodule.coe_sum]
    have hr_mem : r ∈ Finset.range (min (k - 1) (m - k) + 1) := by
      rw [Finset.mem_range]
      have h1 : r ≤ k - 1 := by omega
      have h2 : r ≤ m - k := by omega
      have h3 : r ≤ min (k - 1) (m - k) := Nat.le_min.mpr ⟨h1, h2⟩
      omega
    rw [Finset.sum_eq_single r]
    · have hrk1 : r ≤ k - 1 := by omega
      simp only [hrk1, ↓reduceDIte, LinearMap.smul_apply, LinearMap.comp_apply,
        SetLike.val_smul]
      have hpr : stringProjTotal X L r k u = z := by
        dsimp [u]
        rw [stringProjTotal_on_prim_string X L hHL hrk hkr z hz r]
        simp only [↓reduceDIte]
      rw [hpr]
      rfl
    · intro j _ hjr
      split_ifs with hjk1
      · simp only [LinearMap.smul_apply, LinearMap.comp_apply, SetLike.val_smul]
        have hpj : stringProjTotal X L j k u = 0 := by
          dsimp [u]
          rw [stringProjTotal_on_prim_string X L hHL hrk hkr z hz j]
          simp only [hjr, ↓reduceDIte]
        rw [hpj, map_zero, ZeroMemClass.coe_zero, smul_zero]
      · rfl
    · intro hnot
      exact False.elim (hnot hr_mem)
  · intro hreq
    subst hreq
    by_cases hk0 : r = 0
    · subst hk0
      exact loweringOp_zero_piece X L u.1 u.2
    · have hk1 : 1 ≤ r := by omega
      rw [loweringOp_of_mem_piece X L hk1 hkm u]
      unfold loweringPieceMap
      simp only [hk1, hkm, and_self, ↓reduceDIte, LinearMap.sum_apply, Submodule.coe_sum]
      refine Finset.sum_eq_zero fun j hj_mem => ?_
      have hj_le : j ≤ min (r - 1) (m - r) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hjr_lt : j < r := by
        have h1 : j ≤ r - 1 := le_trans hj_le (Nat.min_le_left _ _)
        omega
      have hjr_ne : j ≠ r := ne_of_lt hjr_lt
      split_ifs with hjk1
      · simp only [LinearMap.smul_apply, LinearMap.comp_apply, SetLike.val_smul]
        have hpj : stringProjTotal X L j r u = 0 := by
          dsimp [u]
          rw [stringProjTotal_on_prim_string X L hHL le_rfl hkr z hz j]
          simp only [hjr_ne, ↓reduceDIte]
        rw [hpj, map_zero, ZeroMemClass.coe_zero, smul_zero]
      · rfl

theorem loweringOp_sl2_comm {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (hHL : SatisfiesHardLefschetz X {L}) :
    mulLeftLin (L : X.Carrier) * loweringOp X L -
      loweringOp X L * mulLeftLin (L : X.Carrier) = weightOp X := by
  have hstring : ∀ {r k : ℕ} (hrk : r ≤ k) (hkr : k + r ≤ m) (z : X.piece r),
      (L : X.Carrier) ^ (m - 2 * r + 1) * z.1 = 0 →
      (mulLeftLin (L : X.Carrier) * loweringOp X L -
        loweringOp X L * mulLeftLin (L : X.Carrier)) ((L : X.Carrier) ^ (k - r) * z.1) =
        ((2 * (k : ℝ) - (m : ℝ)) : ℝ) • ((L : X.Carrier) ^ (k - r) * z.1) := by
    intro r k hrk hkr z hz
    simp only [LinearMap.sub_apply, Module.End.mul_apply, mulLeftLin_apply]
    have hF := loweringOp_on_prim_string X L hHL hrk hkr z hz
    have hLF : (L : X.Carrier) * loweringOp X L ((L : X.Carrier) ^ (k - r) * z.1) =
        (((k - r : ℕ) : ℝ) * ((m - r - k + 1 : ℕ) : ℝ)) • ((L : X.Carrier) ^ (k - r) * z.1) := by
      by_cases hrlt : r < k
      · rw [hF.1 hrlt, mul_smul_comm, ← mul_assoc, ← pow_succ']
        have hexp : k - 1 - r + 1 = k - r := by omega
        rw [hexp]
      · have hreq : r = k := by omega
        have hsub0 : k - r = 0 := by omega
        rw [hF.2 hreq, mul_zero, hsub0, Nat.cast_zero, zero_mul, zero_smul]
    have hFL : loweringOp X L ((L : X.Carrier) * ((L : X.Carrier) ^ (k - r) * z.1)) =
        (((k + 1 - r : ℕ) : ℝ) * ((m - r - k : ℕ) : ℝ)) • ((L : X.Carrier) ^ (k - r) * z.1) := by
      have hmul_pow : (L : X.Carrier) * ((L : X.Carrier) ^ (k - r) * z.1) =
          (L : X.Carrier) ^ (k + 1 - r) * z.1 := by
        rw [← mul_assoc, ← pow_succ']
        have hexp : k - r + 1 = k + 1 - r := by omega
        rw [hexp]
      rw [hmul_pow]
      by_cases hkr_lt : k + r < m
      · have hrk1 : r ≤ k + 1 := by omega
        have hkr1 : (k + 1) + r ≤ m := by omega
        have hrlt1 : r < k + 1 := by omega
        have hF1 := (loweringOp_on_prim_string X L hHL hrk1 hkr1 z hz).1 hrlt1
        have hsub1 : k + 1 - 1 - r = k - r := by omega
        have hsub2 : m - r - (k + 1) + 1 = m - r - k := by omega
        rw [hF1, hsub1, hsub2]
      · have hkr_eq : k + r = m := by omega
        have hsub0 : m - r - k = 0 := by omega
        have hexp_prim : k + 1 - r = m - 2 * r + 1 := by omega
        rw [hexp_prim, hz, map_zero, hsub0, Nat.cast_zero, mul_zero, zero_smul]
    rw [hLF, hFL, ← sub_smul]
    congr 1
    have hrm : r ≤ m := by omega
    have hkm' : k ≤ m - r := by omega
    rw [Nat.cast_sub hrk, Nat.cast_sub (by omega : r ≤ k + 1), Nat.cast_sub hkm']
    have hsub_p1 : ((m - r - k + 1 : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) - (k : ℝ) + 1 := by
      push_cast [Nat.cast_sub hkm']
      ring
    rw [hsub_p1, Nat.cast_sub hrm]
    push_cast
    ring
  have hpiece : ∀ (k : ℕ) (x : X.Carrier), x ∈ X.piece k →
      (mulLeftLin (L : X.Carrier) * loweringOp X L -
        loweringOp X L * mulLeftLin (L : X.Carrier)) x = weightOp X x := by
    intro k x hx
    by_cases hkm : k ≤ m
    · rw [weightOp_of_mem X hkm hx]
      have hdec := congrArg Subtype.val (lefschetz_decomp_eq X L hHL hkm ⟨x, hx⟩)
      change x = _ at hdec
      rw [Submodule.coe_sum] at hdec
      conv_lhs => rw [hdec]
      conv_rhs => rw [hdec]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr_mem => ?_
      have hr_le : r ≤ min k (m - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
      have hrk : r ≤ k := le_trans hr_le (Nat.min_le_left _ _)
      have hkr : k + r ≤ m := by
        have h1 : r ≤ m - k := le_trans hr_le (Nat.min_le_right _ _)
        omega
      simp only [hrk, ↓reduceDIte]
      exact hstring hrk hkr (stringProjTotal X L r k ⟨x, hx⟩)
        (stringProjTotal_is_prim X L hHL r k ⟨x, hx⟩)
    · have hx0 : x = 0 := by
        have hm := hx
        rw [X.vanish_gt k (by omega)] at hm
        exact hm
      rw [hx0, map_zero, map_zero]
  ext x
  classical
  rw [← DirectSum.sum_support_decompose X.piece x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => hpiece k _ (DirectSum.decompose X.piece x k).2

noncomputable def kahlerInnerPiece {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (k : ℕ) : X.piece k →ₗ[ℝ] X.piece k →ₗ[ℝ] ℝ :=
  ∑ j ∈ Finset.range (min k (m - k) + 1),
    ((Nat.factorial (k - j) : ℝ) * (Nat.factorial (m - j - k) : ℝ)⁻¹) •
      ((lefschetzForm X j L).compl₁₂ (stringProjTotal X L j k) (stringProjTotal X L j k))

noncomputable def kahlerInner {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) : X.Carrier →ₗ[ℝ] X.Carrier →ₗ[ℝ] ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (kahlerInnerPiece X L k).compl₁₂ (projPiece X k) (projPiece X k)

/-- Every `(X, L)` satisfying single-polarization `HL` and `HR` admits a `WeylKahlerWitness`. -/
noncomputable def weylKahlerWitness_of_kahler {m : ℕ} (X : GradedPoincareDualityAlgebra m)
    (L : X.piece 1) (hHL : SatisfiesHardLefschetz X {L})
    (hHR : SatisfiesHodgeRiemann X {L}) : WeylKahlerWitness X L := by
  let E := mulLeftLin (L : X.Carrier)
  let F := loweringOp X L
  have hcomm : E * F - F * E = weightOp X := loweringOp_sl2_comm X L hHL
  have hEnil : E ^ (m + 1) = 0 := mulLeftLin_pow_nilpotent X L
  have hFnil : F ^ (m + 1) = 0 := by
    have hstep : ∀ (p k : ℕ) (x : X.Carrier), x ∈ X.piece k →
        (k < p → ((F ^ p) x) = 0) ∧ (p ≤ k → ((F ^ p) x) ∈ X.piece (k - p)) := by
      intro p
      induction p with
      | zero =>
        intro k x hx
        refine ⟨fun h => by omega, fun _ => by simpa using hx⟩
      | succ p ih =>
        intro k x hx
        rcases ih k x hx with ⟨ih_lt, ih_le⟩
        refine ⟨?_, ?_⟩
        · intro hkp
          rw [pow_succ', Module.End.mul_apply]
          by_cases hlt : k < p
          · rw [ih_lt hlt, map_zero]
          · have heq : k = p := by omega
            subst heq
            exact loweringOp_zero_piece X L _ (by simpa using ih_le le_rfl)
        · intro hple
          rw [pow_succ', Module.End.mul_apply]
          have hmem_p : (F ^ p) x ∈ X.piece (k - p) := ih_le (by omega)
          have hsub : k - p - 1 = k - (p + 1) := by omega
          rw [← hsub]
          exact loweringOp_mem_piece X L (k - p) (by omega) _ hmem_p
    ext x
    classical
    rw [← DirectSum.sum_support_decompose X.piece x, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkm : k ≤ m
    · exact (hstep (m + 1) k _ (DirectSum.decompose X.piece x k).2).1 (by omega)
    · have hzero : ((DirectSum.decompose X.piece x k : X.piece k) : X.Carrier) = 0 := by
        let y : X.Carrier := ((DirectSum.decompose X.piece x k : X.piece k) : X.Carrier)
        have hy : y ∈ X.piece k := (DirectSum.decompose X.piece x k).2
        rw [X.vanish_gt k (by omega)] at hy
        exact hy
      rw [hzero, map_zero]
  have hHF : weightOp X * F - F * weightOp X = (-2 : ℝ) • F := by
    have hpiece : ∀ (k : ℕ) (x : X.Carrier), x ∈ X.piece k →
        (weightOp X * F - F * weightOp X) x = ((-2 : ℝ) • F) x := by
      intro k x hx
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
      by_cases hk0 : k = 0
      · subst hk0
        rw [loweringOp_zero_piece X L x hx, weightOp_of_mem X (Nat.zero_le m) hx, map_smul,
          loweringOp_zero_piece X L x hx, map_zero, smul_zero, sub_zero, smul_zero]
      · by_cases hkm : k ≤ m
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hFx : F x ∈ X.piece (k - 1) := loweringOp_mem_piece X L k hk1 x hx
          rw [weightOp_of_mem X (by omega) hFx, weightOp_of_mem X hkm hx, map_smul, ← sub_smul]
          congr 1
          rw [Nat.cast_sub hk1]
          push_cast
          ring
        · have hx0 : x = 0 := by
            have hm := hx
            rw [X.vanish_gt k (by omega)] at hm
            exact hm
          simp [hx0]
    ext x
    classical
    rw [← DirectSum.sum_support_decompose X.piece x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => hpiece k _ (DirectSum.decompose X.piece x k).2
  have hsE : (weylOp m E F).comp E = (-F).comp (weylOp m E F) :=
    weylOp_mul_E_eq_neg_F_mul_weylOp m E F (weightOp X) hcomm witness_HE_comm hHF hEnil hFnil
  -- Action of weylOp m E F on primitive string L^a * z (a ≤ m - 2 * r)
  have hweyl_string : ∀ {r : ℕ} (hr : 2 * r ≤ m) (z : X.piece r),
      (L : X.Carrier) ^ (m - 2 * r + 1) * z.1 = 0 →
      ∀ a : ℕ, a ≤ m - 2 * r →
        weylOp m E F ((L : X.Carrier) ^ a * z.1) =
          ((-1 : ℝ) ^ a * (Nat.factorial a : ℝ) *
            (Nat.factorial (m - 2 * r - a) : ℝ)⁻¹) •
            ((L : X.Carrier) ^ (m - 2 * r - a) * z.1) := by
    intro r hr z hz a
    induction a with
    | zero =>
      intro _
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.sub_zero]
      have hHz : weightOp X z.1 = (-( (m - 2 * r : ℕ) : ℝ)) • z.1 := by
        rw [weightOp_of_mem X (by omega) z.2]
        congr 1
        rw [Nat.cast_sub hr]
        push_cast
        ring
      have hFz : F z.1 = 0 := by
        simpa [Nat.sub_self, pow_zero, one_mul] using
          (loweringOp_on_prim_string X L hHL le_rfl (by omega) z hz).2 rfl
      have hEcz : (E ^ ((m - 2 * r) + 1)) z.1 = 0 := by
        rw [mulLeftLin_pow_apply]
        exact hz
      rw [← mulLeftLin_pow_apply]
      exact weylOp_apply_lowest_weight m E F (weightOp X) hcomm witness_HE_comm
        (by omega) hHz hFz hEcz
    | succ a ih =>
      intro ha1
      have ha : a ≤ m - 2 * r := by omega
      have hstep : (L : X.Carrier) ^ (a + 1) * z.1 = E ((L : X.Carrier) ^ a * z.1) := by
        rw [pow_succ', mul_assoc]; rfl
      rw [hstep, ← LinearMap.comp_apply, hsE, LinearMap.comp_apply, ih ha, map_smul,
        LinearMap.neg_apply]
      let k' : ℕ := r + (m - 2 * r - a)
      have hrk' : r ≤ k' := by omega
      have hk'r : k' + r ≤ m := by omega
      have hrlt' : r < k' := by omega
      have hsub_k' : k' - r = m - 2 * r - a := by omega
      have hF_eval := (loweringOp_on_prim_string X L hHL hrk' hk'r z hz).1 hrlt'
      rw [hsub_k'] at hF_eval
      change ((-1 : ℝ) ^ a * (Nat.factorial a : ℝ) * (Nat.factorial (m - 2 * r - a) : ℝ)⁻¹) •
        (-(F ((L : X.Carrier) ^ (m - 2 * r - a) * z.1))) = _
      rw [hF_eval]
      have hsub1 : k' - 1 - r = m - 2 * r - (a + 1) := by omega
      have hsub2 : m - r - k' + 1 = a + 1 := by omega
      rw [hsub1, hsub2, ← neg_smul, smul_smul]
      congr 1
      have hfac_a : (Nat.factorial (a + 1) : ℝ) = ((a + 1 : ℕ) : ℝ) * (Nat.factorial a : ℝ) := by
        exact_mod_cast Nat.factorial_succ a
      have hfac_c : (Nat.factorial (m - 2 * r - a) : ℝ) =
          ((m - 2 * r - a : ℕ) : ℝ) * (Nat.factorial (m - 2 * r - (a + 1)) : ℝ) := by
        have heq : m - 2 * r - a = (m - 2 * r - (a + 1)) + 1 := by omega
        rw [heq, Nat.factorial_succ]
        push_cast
        ring
      have hne1 : ((m - 2 * r - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : (Nat.factorial (m - 2 * r - (a + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac_a, hfac_c, pow_succ]
      field_simp [hne1, hne2]
  have hpiece_nonneg : ∀ (k : ℕ), k ≤ m → ∀ u : X.piece k,
      0 ≤ kahlerInnerPiece X L k u u ∧ (kahlerInnerPiece X L k u u = 0 → u = 0) := by
    intro k hkm u
    unfold kahlerInnerPiece
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_eq_mul]
    have hterm_nonneg : ∀ j ∈ Finset.range (min k (m - k) + 1),
        0 ≤ ((Nat.factorial (k - j) : ℝ) * (Nat.factorial (m - j - k) : ℝ)⁻¹) *
          lefschetzForm X j L (stringProjTotal X L j k u) (stringProjTotal X L j k u) := by
      intro j hj_mem
      have hj_le : j ≤ min k (m - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hj2 : 2 * j ≤ m := by
        have h1 : j ≤ k := le_trans hj_le (Nat.min_le_left _ _)
        have h2 : j ≤ m - k := le_trans hj_le (Nat.min_le_right _ _)
        omega
      have hfac_pos : 0 < (Nat.factorial (k - j) : ℝ) * (Nat.factorial (m - j - k) : ℝ)⁻¹ :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      let zj := stringProjTotal X L j k u
      by_cases hzj : zj.1 = 0
      · have h0 : lefschetzForm X j L zj zj = 0 := by
          change (-1 : ℝ) ^ j * X.deg ((L : X.Carrier) ^ (m - 2 * j) * zj.1 * zj.1) = 0
          rw [hzj, mul_zero, map_zero, mul_zero]
        rw [h0, mul_zero]
      · have hpos := hHR j hj2 L (Set.mem_singleton L) zj.1 zj.2 hzj
          (stringProjTotal_is_prim X L hHL j k u)
        exact le_of_lt (mul_pos hfac_pos hpos)
    refine ⟨Finset.sum_nonneg hterm_nonneg, ?_⟩
    intro hsum0
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0
    rw [lefschetz_decomp_eq X L hHL hkm u]
    refine Finset.sum_eq_zero fun j hj_mem => ?_
    have hj_le : j ≤ min k (m - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hj2 : 2 * j ≤ m := by
      have h1 : j ≤ k := le_trans hj_le (Nat.min_le_left _ _)
      have h2 : j ≤ m - k := le_trans hj_le (Nat.min_le_right _ _)
      omega
    have hfac_pos : 0 < (Nat.factorial (k - j) : ℝ) * (Nat.factorial (m - j - k) : ℝ)⁻¹ :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hj0 := hall0 j hj_mem
    let zj := stringProjTotal X L j k u
    have hzj0 : zj = 0 := by
      apply Subtype.ext
      by_contra hzne
      have hpos := mul_pos hfac_pos
        (hHR j hj2 L (Set.mem_singleton L) zj.1 zj.2 hzne (stringProjTotal_is_prim X L hHL j k u))
      change 0 < ((Nat.factorial (k - j) : ℝ) * (Nat.factorial (m - j - k) : ℝ)⁻¹) *
        lefschetzForm X j L zj zj at hpos
      rw [hj0] at hpos
      exact lt_irrefl 0 hpos
    change (if h : j ≤ k then raisePowMap X L j k h zj else 0) = 0
    rw [hzj0]
    split_ifs <;> simp
  refine
    { F := F
      F_zero := loweringOp_zero_piece X L
      F_mem := loweringOp_mem_piece X L
      sl2_comm := hcomm
      inner := kahlerInner X L
      inner_symm := ?_
      inner_pos := ?_
      inner_orthog := ?_
      weyl_mem := ?_
      weyl_pairing := ?_ }
  · intro u v
    unfold kahlerInner kahlerInnerPiece
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    change (-1 : ℝ) ^ j * X.deg ((L : X.Carrier) ^ (m - 2 * j) * _ * _) =
      (-1 : ℝ) ^ j * X.deg ((L : X.Carrier) ^ (m - 2 * j) * _ * _)
    rw [mul_assoc, mul_comm (stringProjTotal X L j k (projPiece X k u) : X.Carrier), ← mul_assoc]
  · intro x hxne
    unfold kahlerInner
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply]
    have hnonneg : ∀ k ∈ Finset.range (m + 1),
        0 ≤ kahlerInnerPiece X L k (projPiece X k x) (projPiece X k x) :=
      fun k hk => (hpiece_nonneg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _).1
    by_contra hnot_pos
    have hle0 : ∑ k ∈ Finset.range (m + 1),
        kahlerInnerPiece X L k (projPiece X k x) (projPiece X k x) ≤ 0 := not_lt.mp hnot_pos
    have hsum0 : ∑ k ∈ Finset.range (m + 1),
        kahlerInnerPiece X L k (projPiece X k x) (projPiece X k x) = 0 :=
      le_antisymm hle0 (Finset.sum_nonneg hnonneg)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    apply hxne
    classical
    rw [← DirectSum.sum_support_decompose X.piece x]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkm : k ≤ m
    · have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
      have hpk0 := (hpiece_nonneg k hkm (projPiece X k x)).2 (hall0 k hk_mem)
      exact congrArg Subtype.val hpk0
    · let y : X.Carrier := ((DirectSum.decompose X.piece x k : X.piece k) : X.Carrier)
      have hy : y ∈ X.piece k := (DirectSum.decompose X.piece x k).2
      rw [X.vanish_gt k (by omega)] at hy
      exact hy
  · intro k₁ k₂ hne u hu v hv
    unfold kahlerInner
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk1 : k = k₁
    · subst hk1
      have h0 : projPiece X k v = 0 := by
        exact Subtype.ext (by
          change (DirectSum.decompose X.piece v k : X.Carrier) = 0
          rw [DirectSum.decompose_of_mem_ne X.piece hv hne.symm])
      rw [h0, map_zero]
    · have h0 : projPiece X k u = 0 := by
        exact Subtype.ext (by
          change (DirectSum.decompose X.piece u k : X.Carrier) = 0
          rw [DirectSum.decompose_of_mem_ne X.piece hu (Ne.symm hk1)])
      rw [h0, map_zero, LinearMap.zero_apply]
  · intro k hkm u hu
    have hdec := congrArg Subtype.val (lefschetz_decomp_eq X L hHL hkm ⟨u, hu⟩)
    change u = _ at hdec
    rw [Submodule.coe_sum] at hdec
    rw [hdec, map_sum]
    refine Submodule.sum_mem _ fun r hr_mem => ?_
    have hr_le : r ≤ min k (m - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    have hrk : r ≤ k := le_trans hr_le (Nat.min_le_left _ _)
    have hrmk : r ≤ m - k := le_trans hr_le (Nat.min_le_right _ _)
    have hr2 : 2 * r ≤ m := by omega
    simp only [hrk, ↓reduceDIte]
    change weylOp m E F ((L : X.Carrier) ^ (k - r) * (stringProjTotal X L r k ⟨u, hu⟩).1) ∈
      X.piece (m - k)
    rw [hweyl_string hr2 (stringProjTotal X L r k ⟨u, hu⟩)
      (stringProjTotal_is_prim X L hHL r k ⟨u, hu⟩) (k - r) (by omega)]
    refine Submodule.smul_mem _ _ ?_
    have hm := SetLike.mul_mem_graded
      (pow_mem_piece_one X L.2 (m - 2 * r - (k - r)))
      (stringProjTotal X L r k ⟨u, hu⟩).2
    have hd : (m - 2 * r - (k - r)) + r = m - k := by omega
    rwa [hd] at hm
  · intro k hkm u hu v hv
    unfold kahlerInner
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply]
    rw [Finset.sum_eq_single k]
    · rw [projPiece_of_mem X k hu, projPiece_of_mem X k hv]
      have hdec_u := congrArg Subtype.val (lefschetz_decomp_eq X L hHL hkm ⟨u, hu⟩)
      have hdec_v := congrArg Subtype.val (lefschetz_decomp_eq X L hHL hkm ⟨v, hv⟩)
      change u = _ at hdec_u
      change v = _ at hdec_v
      rw [Submodule.coe_sum] at hdec_u hdec_v
      conv_lhs => rw [hdec_u, hdec_v]
      rw [map_sum, Finset.sum_mul, map_sum, Finset.mul_sum]
      unfold kahlerInnerPiece
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r hr_mem => ?_
      have hr_le : r ≤ min k (m - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
      have hrk : r ≤ k := le_trans hr_le (Nat.min_le_left _ _)
      have hrmk : r ≤ m - k := le_trans hr_le (Nat.min_le_right _ _)
      have hr2 : 2 * r ≤ m := by omega
      rw [Finset.mul_sum, map_sum, Finset.mul_sum, Finset.sum_eq_single r]
      · simp only [hrk, ↓reduceDIte]
        change (-1 : ℝ) ^ k * X.deg (weylOp m E F ((L : X.Carrier) ^ (k - r) *
          (stringProjTotal X L r k ⟨u, hu⟩).1) *
          ((L : X.Carrier) ^ (k - r) * (stringProjTotal X L r k ⟨v, hv⟩).1)) = _
        rw [hweyl_string hr2 (stringProjTotal X L r k ⟨u, hu⟩)
          (stringProjTotal_is_prim X L hHL r k ⟨u, hu⟩) (k - r) (by omega),
          smul_mul_assoc, map_smul, smul_eq_mul]
        have hmul_eq : ((L : X.Carrier) ^ (m - 2 * r - (k - r)) *
            (stringProjTotal X L r k ⟨u, hu⟩).1) *
            ((L : X.Carrier) ^ (k - r) * (stringProjTotal X L r k ⟨v, hv⟩).1) =
            (L : X.Carrier) ^ (m - 2 * r) *
              (stringProjTotal X L r k ⟨u, hu⟩).1 *
              (stringProjTotal X L r k ⟨v, hv⟩).1 := by
          have hexp : (m - 2 * r - (k - r)) + (k - r) = m - 2 * r := by omega
          calc
            ((L : X.Carrier) ^ (m - 2 * r - (k - r)) *
                (stringProjTotal X L r k ⟨u, hu⟩).1) *
                ((L : X.Carrier) ^ (k - r) * (stringProjTotal X L r k ⟨v, hv⟩).1)
              = ((L : X.Carrier) ^ (m - 2 * r - (k - r)) * (L : X.Carrier) ^ (k - r)) *
                  (stringProjTotal X L r k ⟨u, hu⟩).1 *
                  (stringProjTotal X L r k ⟨v, hv⟩).1 := by ring
            _ = (L : X.Carrier) ^ (m - 2 * r) *
                  (stringProjTotal X L r k ⟨u, hu⟩).1 *
                  (stringProjTotal X L r k ⟨v, hv⟩).1 := by rw [← pow_add, hexp]
        rw [hmul_eq]
        have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - r) = (-1 : ℝ) ^ r := by
          have hsplit : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - r) * (-1 : ℝ) ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hrk]
          rw [hsplit]
          calc
            ((-1 : ℝ) ^ (k - r) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ (k - r) =
                ((-1 : ℝ) ^ (k - r) * (-1 : ℝ) ^ (k - r)) * (-1 : ℝ) ^ r := by ring
            _ = (-1 : ℝ) ^ r := by rw [← mul_pow]; norm_num
        have hsub_c : m - 2 * r - (k - r) = m - r - k := by omega
        rw [hsub_c]
        let degVal : ℝ := X.deg ((L : X.Carrier) ^ (m - 2 * r) *
          (stringProjTotal X L r k ⟨u, hu⟩).1 * (stringProjTotal X L r k ⟨v, hv⟩).1)
        change (-1 : ℝ) ^ k * (((-1 : ℝ) ^ (k - r) * (Nat.factorial (k - r) : ℝ) *
            (Nat.factorial (m - r - k) : ℝ)⁻¹) * degVal) =
          ((Nat.factorial (k - r) : ℝ) * (Nat.factorial (m - r - k) : ℝ)⁻¹) *
            ((-1 : ℝ) ^ r * degVal)
        calc
          (-1 : ℝ) ^ k * (((-1 : ℝ) ^ (k - r) * (Nat.factorial (k - r) : ℝ) *
              (Nat.factorial (m - r - k) : ℝ)⁻¹) * degVal) =
              ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - r)) *
                ((Nat.factorial (k - r) : ℝ) * (Nat.factorial (m - r - k) : ℝ)⁻¹) * degVal := by
            ring
          _ = ((Nat.factorial (k - r) : ℝ) * (Nat.factorial (m - r - k) : ℝ)⁻¹) *
                ((-1 : ℝ) ^ r * degVal) := by
            rw [hsign]; ring
      · intro r' hr'_mem hr'_ne
        have hr'_le : r' ≤ min k (m - k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'_mem)
        have hr'k : r' ≤ k := le_trans hr'_le (Nat.min_le_left _ _)
        have hr'mk : r' ≤ m - k := le_trans hr'_le (Nat.min_le_right _ _)
        simp only [hrk, hr'k, ↓reduceDIte]
        change (-1 : ℝ) ^ k * X.deg (weylOp m E F ((L : X.Carrier) ^ (k - r) *
          (stringProjTotal X L r k ⟨u, hu⟩).1) *
          ((L : X.Carrier) ^ (k - r') * (stringProjTotal X L r' k ⟨v, hv⟩).1)) = 0
        rw [hweyl_string hr2 (stringProjTotal X L r k ⟨u, hu⟩)
          (stringProjTotal_is_prim X L hHL r k ⟨u, hu⟩) (k - r) (by omega),
          smul_mul_assoc, map_smul, smul_eq_mul]
        have hprod0 : ((L : X.Carrier) ^ (m - 2 * r - (k - r)) *
            (stringProjTotal X L r k ⟨u, hu⟩).1) *
            ((L : X.Carrier) ^ (k - r') * (stringProjTotal X L r' k ⟨v, hv⟩).1) = 0 := by
          have hexp_sum : (m - 2 * r - (k - r)) + (k - r') = m - r - r' := by omega
          have hcomm_mul : ((L : X.Carrier) ^ (m - 2 * r - (k - r)) *
              (stringProjTotal X L r k ⟨u, hu⟩).1) *
              ((L : X.Carrier) ^ (k - r') * (stringProjTotal X L r' k ⟨v, hv⟩).1) =
              (L : X.Carrier) ^ (m - r - r') *
                (stringProjTotal X L r k ⟨u, hu⟩).1 *
                (stringProjTotal X L r' k ⟨v, hv⟩).1 := by
            calc
              ((L : X.Carrier) ^ (m - 2 * r - (k - r)) *
                  (stringProjTotal X L r k ⟨u, hu⟩).1) *
                  ((L : X.Carrier) ^ (k - r') * (stringProjTotal X L r' k ⟨v, hv⟩).1)
                = ((L : X.Carrier) ^ (m - 2 * r - (k - r)) * (L : X.Carrier) ^ (k - r')) *
                    (stringProjTotal X L r k ⟨u, hu⟩).1 *
                    (stringProjTotal X L r' k ⟨v, hv⟩).1 := by ring
              _ = (L : X.Carrier) ^ (m - r - r') *
                    (stringProjTotal X L r k ⟨u, hu⟩).1 *
                    (stringProjTotal X L r' k ⟨v, hv⟩).1 := by rw [← pow_add, hexp_sum]
          rw [hcomm_mul]
          by_cases hlt : r' < r
          · have hexp1 : m - r - r' = (r - r' - 1) + (m - 2 * r + 1) := by omega
            rw [hexp1, pow_add, mul_assoc ((L : X.Carrier) ^ (r - r' - 1)),
              stringProjTotal_is_prim X L hHL r k ⟨u, hu⟩, mul_zero, zero_mul]
          · have hgt : r < r' := by omega
            have hexp2 : m - r - r' = (r' - r - 1) + (m - 2 * r' + 1) := by omega
            calc
              (L : X.Carrier) ^ (m - r - r') *
                  (stringProjTotal X L r k ⟨u, hu⟩).1 *
                  (stringProjTotal X L r' k ⟨v, hv⟩).1
                = ((stringProjTotal X L r k ⟨u, hu⟩).1 * (L : X.Carrier) ^ (r' - r - 1)) *
                    ((L : X.Carrier) ^ (m - 2 * r' + 1) *
                      (stringProjTotal X L r' k ⟨v, hv⟩).1) := by
                  rw [hexp2, pow_add]; ring
              _ = 0 := by
                  rw [stringProjTotal_is_prim X L hHL r' k ⟨v, hv⟩, mul_zero]
        rw [hprod0, map_zero, mul_zero, mul_zero]
      · intro hnot
        exact False.elim (hnot hr_mem)
    · intro q _ hqk
      have h0 : projPiece X q u = 0 := by
        exact Subtype.ext (by
          change (DirectSum.decompose X.piece u q : X.Carrier) = 0
          rw [DirectSum.decompose_of_mem_ne X.piece hu hqk.symm])
      rw [h0, map_zero, LinearMap.zero_apply]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)))

end ConstructWitnessFromKahler

section TensorProductWitness

/-- Tensor product of two `ℝ`-bilinear forms `(v₁ ⊗ w₁, v₂ ⊗ w₂) ↦ B₁ v₁ v₂ * B₂ w₁ w₂`. -/
noncomputable def tensorBilin {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (B₁ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B₂ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    (V ⊗[ℝ] W) →ₗ[ℝ] (V ⊗[ℝ] W) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ
      (fun v₁ w₁ =>
        TensorProduct.lift
          (LinearMap.mk₂ ℝ (fun v₂ w₂ => B₁ v₁ v₂ * B₂ w₁ w₂)
            (fun v₂ v₂' w₂ => by rw [map_add, add_mul])
            (fun c v₂ w₂ => by simp only [map_smul, smul_eq_mul]; ring)
            (fun v₂ w₂ w₂' => by rw [map_add, mul_add])
            (fun c v₂ w₂ => by simp only [map_smul, smul_eq_mul]; ring)))
      (fun v₁ v₁' w₁ => by
        apply TensorProduct.ext'
        intro v₂ w₂
        simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          map_add, add_mul])
      (fun c v₁ w₁ => by
        apply TensorProduct.ext'
        intro v₂ w₂
        simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          map_smul, smul_eq_mul]
        ring)
      (fun v₁ w₁ w₁' => by
        apply TensorProduct.ext'
        intro v₂ w₂
        simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          map_add, mul_add])
      (fun c v₁ w₁ => by
        apply TensorProduct.ext'
        intro v₂ w₂
        simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          map_smul, smul_eq_mul]
        ring))

@[simp]
theorem tensorBilin_tmul {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (B₁ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B₂ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (v₁ v₂ : V) (w₁ w₂ : W) :
    tensorBilin B₁ B₂ (v₁ ⊗ₜ[ℝ] w₁) (v₂ ⊗ₜ[ℝ] w₂) = B₁ v₁ v₂ * B₂ w₁ w₂ :=
  rfl

theorem tensorBilin_symm {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {B₁ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {B₂ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hB₁ : ∀ v₁ v₂, B₁ v₁ v₂ = B₁ v₂ v₁) (hB₂ : ∀ w₁ w₂, B₂ w₁ w₂ = B₂ w₂ w₁)
    (z₁ z₂ : V ⊗[ℝ] W) :
    tensorBilin B₁ B₂ z₁ z₂ = tensorBilin B₁ B₂ z₂ z₁ := by
  refine TensorProduct.inductionOn (motive := fun u => tensorBilin B₁ B₂ u z₂ = tensorBilin B₁ B₂ z₂ u)
    z₁ ?_ ?_
  · intro v₁ w₁
    refine TensorProduct.inductionOn
      (motive := fun u => tensorBilin B₁ B₂ (v₁ ⊗ₜ[ℝ] w₁) u = tensorBilin B₁ B₂ u (v₁ ⊗ₜ[ℝ] w₁))
      z₂ ?_ ?_
    · intro v₂ w₂
      simp only [tensorBilin_tmul, hB₁ v₁ v₂, hB₂ w₁ w₂]
    · intro u₁ u₂ ih₁ ih₂
      rw [map_add, ih₁, ih₂, map_add, LinearMap.add_apply]
  · intro u₁ u₂ ih₁ ih₂
    rw [map_add, LinearMap.add_apply, ih₁, ih₂, map_add]

def listTmulSum {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (l : List (V × W)) : V ⊗[ℝ] W :=
  (l.map fun p => p.1 ⊗ₜ[ℝ] p.2).sum

theorem exists_listTmulSum {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (z : V ⊗[ℝ] W) :
    ∃ l : List (V × W), z = listTmulSum l := by
  refine TensorProduct.inductionOn (motive := fun u => ∃ l : List (V × W), u = listTmulSum l) z ?_ ?_
  · intro v w
    exact ⟨[(v, w)], by simp [listTmulSum]⟩
  · intro z₁ z₂ ih₁ ih₂
    rcases ih₁ with ⟨l₁, rfl⟩
    rcases ih₂ with ⟨l₂, rfl⟩
    exact ⟨l₁ ++ l₂, by simp [listTmulSum, List.map_append, List.sum_append]⟩

theorem tensorBilin_pos {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {B₁ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {B₂ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hB₁_symm : ∀ v₁ v₂, B₁ v₁ v₂ = B₁ v₂ v₁)
    (hB₂_symm : ∀ w₁ w₂, B₂ w₁ w₂ = B₂ w₂ w₁)
    (hB₁_pos : ∀ v, v ≠ 0 → 0 < B₁ v v)
    (hB₂_pos : ∀ w, w ≠ 0 → 0 < B₂ w w) :
    ∀ z : V ⊗[ℝ] W, z ≠ 0 → 0 < tensorBilin B₁ B₂ z z := by
  have hB₂_nonneg : ∀ w : W, 0 ≤ B₂ w w := fun w => by
    by_cases hw : w = 0
    · subst hw; simp
    · exact le_of_lt (hB₂_pos w hw)
  -- Schur-complement induction on the length of the pure-tensor list representation
  have hlist : ∀ (n : ℕ) (l : List (V × W)), l.length = n →
      0 ≤ tensorBilin B₁ B₂ (listTmulSum l) (listTmulSum l) ∧
      (tensorBilin B₁ B₂ (listTmulSum l) (listTmulSum l) = 0 → listTmulSum l = 0) := by
    intro n
    induction n with
    | zero =>
      intro l hlen
      cases l with
      | nil => simp [listTmulSum]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro l hlen
      cases l with
      | nil => simp at hlen
      | cons hd tl =>
        have htl_len : tl.length = n := Nat.succ.inj hlen
        let v₀ : V := hd.1
        let w₀ : W := hd.2
        have hcons : listTmulSum (hd :: tl) = v₀ ⊗ₜ[ℝ] w₀ + listTmulSum tl := by
          simp [listTmulSum, v₀, w₀]
        by_cases hv₀ : v₀ = 0
        · have heq : listTmulSum (hd :: tl) = listTmulSum tl := by
            rw [hcons, hv₀, TensorProduct.zero_tmul, zero_add]
          rw [heq]
          exact ih tl htl_len
        · have ha_pos : 0 < B₁ v₀ v₀ := hB₁_pos v₀ hv₀
          have ha_ne : B₁ v₀ v₀ ≠ 0 := ne_of_gt ha_pos
          let coeff : V → ℝ := fun v => B₁ v₀ v / B₁ v₀ v₀
          let tl' : List (V × W) := tl.map fun p => (p.1 - (coeff p.1) • v₀, p.2)
          let w_shift : List (V × W) → W := fun xs => (xs.map fun p => (coeff p.1) • p.2).sum
          let w₀' : W := w₀ + w_shift tl
          have hsplit_tl : ∀ xs : List (V × W),
              v₀ ⊗ₜ[ℝ] w_shift xs +
                listTmulSum (xs.map fun p => (p.1 - (coeff p.1) • v₀, p.2)) =
                listTmulSum xs := by
            intro xs
            induction xs with
            | nil => simp [w_shift, listTmulSum]
            | cons p rest ih_xs =>
              simp only [w_shift, listTmulSum, List.map_cons, List.sum_cons,
                List.map_map, Function.comp_def] at ih_xs ⊢
              rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul]
              have hcancel : (coeff p.1 • v₀) ⊗ₜ[ℝ] p.2 + (p.1 - coeff p.1 • v₀) ⊗ₜ[ℝ] p.2 =
                  p.1 ⊗ₜ[ℝ] p.2 := by
                rw [← TensorProduct.add_tmul, add_sub_cancel]
              calc
                ((coeff p.1 • v₀) ⊗ₜ[ℝ] p.2 + v₀ ⊗ₜ[ℝ] (List.map (fun q => coeff q.1 • q.2) rest).sum) +
                    ((p.1 - coeff p.1 • v₀) ⊗ₜ[ℝ] p.2 +
                      (List.map (fun q => (q.1 - coeff q.1 • v₀) ⊗ₜ[ℝ] q.2) rest).sum)
                  = ((coeff p.1 • v₀) ⊗ₜ[ℝ] p.2 + (p.1 - coeff p.1 • v₀) ⊗ₜ[ℝ] p.2) +
                      (v₀ ⊗ₜ[ℝ] (List.map (fun q => coeff q.1 • q.2) rest).sum +
                        (List.map (fun q => (q.1 - coeff q.1 • v₀) ⊗ₜ[ℝ] q.2) rest).sum) := by
                    abel
                _ = p.1 ⊗ₜ[ℝ] p.2 + (List.map (fun q => q.1 ⊗ₜ[ℝ] q.2) rest).sum := by
                    rw [hcancel, ih_xs]
          have hdecomp : listTmulSum (hd :: tl) = v₀ ⊗ₜ[ℝ] w₀' + listTmulSum tl' := by
            dsimp [w₀', tl']
            rw [TensorProduct.tmul_add, add_assoc, hsplit_tl tl, hcons]
          have horth : ∀ xs : List (V × W),
              tensorBilin B₁ B₂ (v₀ ⊗ₜ[ℝ] w₀')
                (listTmulSum (xs.map fun p => (p.1 - (coeff p.1) • v₀, p.2))) = 0 := by
            intro xs
            induction xs with
            | nil => simp [listTmulSum]
            | cons p rest ih_xs =>
              simp only [listTmulSum, List.map_cons, List.sum_cons] at ih_xs ⊢
              rw [map_add, ih_xs, add_zero, tensorBilin_tmul]
              have hb0 : B₁ v₀ (p.1 - (coeff p.1) • v₀) = 0 := by
                rw [map_sub, map_smul, smul_eq_mul]
                dsimp [coeff]
                rw [div_mul_cancel₀ _ ha_ne, sub_self]
              rw [hb0, zero_mul]
          have horth1 : tensorBilin B₁ B₂ (v₀ ⊗ₜ[ℝ] w₀') (listTmulSum tl') = 0 := horth tl
          have horth2 : tensorBilin B₁ B₂ (listTmulSum tl') (v₀ ⊗ₜ[ℝ] w₀') = 0 := by
            rw [tensorBilin_symm hB₁_symm hB₂_symm]; exact horth1
          have hquad : tensorBilin B₁ B₂ (listTmulSum (hd :: tl)) (listTmulSum (hd :: tl)) =
              B₁ v₀ v₀ * B₂ w₀' w₀' + tensorBilin B₁ B₂ (listTmulSum tl') (listTmulSum tl') := by
            simp only [hdecomp, map_add, LinearMap.add_apply, horth1, horth2, tensorBilin_tmul]
            ring
          have htl'_len : tl'.length = n := by simp [tl', htl_len]
          rcases ih tl' htl'_len with ⟨htl'_nonneg, htl'_zero⟩
          have hfirst_nonneg : 0 ≤ B₁ v₀ v₀ * B₂ w₀' w₀' :=
            mul_nonneg (le_of_lt ha_pos) (hB₂_nonneg w₀')
          rw [hquad]
          refine ⟨add_nonneg hfirst_nonneg htl'_nonneg, ?_⟩
          intro hsum0
          have h1 : B₁ v₀ v₀ * B₂ w₀' w₀' = 0 := by linarith
          have h2 : tensorBilin B₁ B₂ (listTmulSum tl') (listTmulSum tl') = 0 := by linarith
          have hBw0 : B₂ w₀' w₀' = 0 := (mul_eq_zero.mp h1).resolve_left ha_ne
          have hw₀'0 : w₀' = 0 := by
            by_contra hwne
            exact ne_of_gt (hB₂_pos w₀' hwne) hBw0
          rw [hdecomp, hw₀'0, TensorProduct.tmul_zero, zero_add, htl'_zero h2]
  intro z hzne
  rcases exists_listTmulSum z with ⟨l, rfl⟩
  rcases hlist l.length l rfl with ⟨hnonneg, hzero⟩
  exact lt_of_le_of_ne hnonneg (fun h0 => hzne (hzero h0.symm))

def tensorOneSumMap {m n : ℕ} (X : GradedPoincareDualityAlgebra m)
    (Y : GradedPoincareDualityAlgebra n) :
    (X.piece 1 × Y.piece 1) →ₗ[ℝ] (tensorGPDA X Y).piece 1 where
  toFun p := ⟨(p.1 : X.Carrier) ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] (p.2 : Y.Carrier), by
    change _ ∈ tensorPiece X Y 1
    have h1 : (p.1 : X.Carrier) ⊗ₜ[ℝ] (1 : Y.Carrier) ∈ tensorPiece X Y (1 + 0) :=
      tmul_mem_tensorPiece X Y p.1.2 (one_mem_piece_zero Y)
    have h2 : (1 : X.Carrier) ⊗ₜ[ℝ] (p.2 : Y.Carrier) ∈ tensorPiece X Y (0 + 1) :=
      tmul_mem_tensorPiece X Y (one_mem_piece_zero X) p.2.2
    rw [Nat.add_zero] at h1
    rw [Nat.zero_add] at h2
    exact Submodule.add_mem _ h1 h2⟩
  map_add' p q := by
    apply Subtype.ext
    show ((p.1.1 + q.1.1) ⊗ₜ[ℝ] (1 : Y.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] (p.2.1 + q.2.1) :
        X.Carrier ⊗[ℝ] Y.Carrier) =
      (p.1.1 ⊗ₜ[ℝ] (1 : Y.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] p.2.1) +
        (q.1.1 ⊗ₜ[ℝ] (1 : Y.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] q.2.1)
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  map_smul' c p := by
    apply Subtype.ext
    show ((c • p.1.1) ⊗ₜ[ℝ] (1 : Y.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] (c • p.2.1) :
        X.Carrier ⊗[ℝ] Y.Carrier) =
      c • (p.1.1 ⊗ₜ[ℝ] (1 : Y.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] p.2.1)
    rw [smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

@[simp]
theorem tensorOneSumMap_coe {m n : ℕ} (X : GradedPoincareDualityAlgebra m)
    (Y : GradedPoincareDualityAlgebra n) (p : X.piece 1 × Y.piece 1) :
    ((tensorOneSumMap X Y p : (tensorGPDA X Y).Carrier) : X.Carrier ⊗[ℝ] Y.Carrier) =
      (p.1 : X.Carrier) ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] (p.2 : Y.Carrier) :=
  rfl

/-- Tensor product of two `WeylKahlerWitness`es on `(X, L₁)` and `(Y, L₂)`. -/
noncomputable def weylKahlerWitness_tensor {m n : ℕ}
    (X : GradedPoincareDualityAlgebra m) (L₁ : X.piece 1) (W₁ : WeylKahlerWitness X L₁)
    (Y : GradedPoincareDualityAlgebra n) (L₂ : Y.piece 1) (W₂ : WeylKahlerWitness Y L₂) :
    WeylKahlerWitness (tensorGPDA X Y) (tensorOneSumMap X Y (L₁, L₂)) := by
  let Z := tensorGPDA X Y
  let E_elem : Z.piece 1 := tensorOneSumMap X Y (L₁, L₂)
  let E₁ := mulLeftLin (L₁ : X.Carrier)
  let E₂ := mulLeftLin (L₂ : Y.Carrier)
  let E_Z : (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier) :=
    TensorProduct.map E₁ LinearMap.id + TensorProduct.map LinearMap.id E₂
  let F_Z : (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier) :=
    TensorProduct.map W₁.F LinearMap.id + TensorProduct.map LinearMap.id W₂.F
  have hEZ_eq : (mulLeftLin (E_elem : Z.Carrier) :
      (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier)) = E_Z := by
    apply TensorProduct.ext'
    intro x y
    show (((L₁ : X.Carrier) ⊗ₜ[ℝ] (1 : Y.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] (L₂ : Y.Carrier)) *
        (x ⊗ₜ[ℝ] y) : X.Carrier ⊗[ℝ] Y.Carrier) =
      E_Z (x ⊗ₜ[ℝ] y)
    dsimp [E_Z, E₁, E₂]
    rw [mulLeftLin_apply, mulLeftLin_apply, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
  have hweyl_eq : (weylOp (m + n) (mulLeftLin (E_elem : Z.Carrier)) F_Z :
      (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier)) =
      TensorProduct.map (weylOp m E₁ W₁.F) (weylOp n E₂ W₂.F) := by
    rw [hEZ_eq]
    exact weylOp_tensor E₁ W₁.F E₂ W₂.F
      (mulLeftLin_pow_nilpotent X L₁) (witness_F_pow_nilpotent W₁)
      (mulLeftLin_pow_nilpotent Y L₂) (witness_F_pow_nilpotent W₂)
  refine
    { F := F_Z
      F_zero := ?_
      F_mem := ?_
      sl2_comm := ?_
      inner := tensorBilin W₁.inner W₂.inner
      inner_symm := tensorBilin_symm W₁.inner_symm W₂.inner_symm
      inner_pos := tensorBilin_pos W₁.inner_symm W₂.inner_symm W₁.inner_pos W₂.inner_pos
      inner_orthog := ?_
      weyl_mem := ?_
      weyl_pairing := ?_ }
  · intro z hz
    have hz' : (z : X.Carrier ⊗[ℝ] Y.Carrier) ∈ Submodule.span ℝ (tensorGenSet X Y 0) := hz
    refine Submodule.span_induction (p := fun w _ => F_Z w = 0) ?_ ?_ ?_ ?_ hz'
    · rintro _ ⟨i, j, x, y, hij0, hx, hy, rfl⟩
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      dsimp [F_Z]
      rw [W₁.F_zero x hx, W₂.F_zero y hy,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    · exact map_zero F_Z
    · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
    · intro c u _ hu; rw [map_smul, hu, smul_zero]
  · intro k hk1 z hz
    have hz' : (z : X.Carrier ⊗[ℝ] Y.Carrier) ∈ Submodule.span ℝ (tensorGenSet X Y k) := hz
    refine Submodule.span_induction (p := fun w _ => F_Z w ∈ tensorPiece X Y (k - 1)) ?_ ?_ ?_ ?_ hz'
    · rintro _ ⟨i, j, x, y, rfl, hx, hy, rfl⟩
      dsimp [F_Z]
      refine Submodule.add_mem _ ?_ ?_
      · by_cases hi0 : i = 0
        · subst hi0
          rw [W₁.F_zero x hx, TensorProduct.zero_tmul]
          exact Submodule.zero_mem _
        · have hi1 : 1 ≤ i := by omega
          have hmem := tmul_mem_tensorPiece X Y (W₁.F_mem i hi1 x hx) hy
          have hd : (i - 1) + j = i + j - 1 := by omega
          rwa [hd] at hmem
      · by_cases hj0 : j = 0
        · subst hj0
          rw [W₂.F_zero y hy, TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        · have hj1 : 1 ≤ j := by omega
          have hmem := tmul_mem_tensorPiece X Y hx (W₂.F_mem j hj1 y hy)
          have hd : i + (j - 1) = i + j - 1 := by omega
          rwa [hd] at hmem
    · exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  · -- [E_Z, F_Z] = weightOp Z
    let EZ0 : (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier) :=
      mulLeftLin (E_elem : Z.Carrier)
    let WZ0 : (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier) :=
      weightOp Z
    let H_sum : (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier) :=
      TensorProduct.map (weightOp X) LinearMap.id + TensorProduct.map LinearMap.id (weightOp Y)
    have hcomm_map : E_Z * F_Z - F_Z * E_Z = H_sum := by
      apply TensorProduct.ext'
      intro x y
      have hx := LinearMap.congr_fun W₁.sl2_comm x
      have hy := LinearMap.congr_fun W₂.sl2_comm y
      simp only [LinearMap.sub_apply, Module.End.mul_apply] at hx hy ⊢
      simp only [E_Z, F_Z, H_sum, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
        LinearMap.id_apply]
      rw [← hx, ← hy, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      dsimp [E₁, E₂]
      abel
    show EZ0 * F_Z - F_Z * EZ0 = WZ0
    have hEZ0 : EZ0 = E_Z := hEZ_eq
    rw [hEZ0, hcomm_map]
    apply TensorProduct.ext'
    intro x y
    classical
    have hx_sum := (DirectSum.sum_support_decompose X.piece x).symm
    have hy_sum := (DirectSum.sum_support_decompose Y.piece y).symm
    conv_lhs => rw [hx_sum, hy_sum]
    conv_rhs => rw [hx_sum, hy_sum]
    rw [TensorProduct.sum_tmul]
    simp_rw [TensorProduct.tmul_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let xi : X.Carrier := ((DirectSum.decompose X.piece x i : X.piece i) : X.Carrier)
    let yj : Y.Carrier := ((DirectSum.decompose Y.piece y j : Y.piece j) : Y.Carrier)
    have hxi : xi ∈ X.piece i := (DirectSum.decompose X.piece x i).2
    have hyj : yj ∈ Y.piece j := (DirectSum.decompose Y.piece y j).2
    change H_sum (xi ⊗ₜ[ℝ] yj) = weightOp Z (xi ⊗ₜ[ℝ] yj)
    by_cases him : i ≤ m
    · by_cases hjn : j ≤ n
      · have hmemZ : (xi ⊗ₜ[ℝ] yj : Z.Carrier) ∈ Z.piece (i + j) :=
          tmul_mem_tensorPiece X Y hxi hyj
        have hwZ : (weightOp Z (xi ⊗ₜ[ℝ] yj) : X.Carrier ⊗[ℝ] Y.Carrier) =
            ((2 * ((i + j : ℕ) : ℝ) - ((m + n : ℕ) : ℝ)) : ℝ) • (xi ⊗ₜ[ℝ] yj) :=
          weightOp_of_mem Z (by omega) hmemZ
        rw [hwZ]
        dsimp [H_sum]
        rw [weightOp_of_mem X him hxi, weightOp_of_mem Y hjn hyj,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
        congr 1
        push_cast
        ring
      · have hy0 : yj = 0 := by
          rw [Y.vanish_gt j (by omega)] at hyj; exact hyj
        rw [hy0, TensorProduct.tmul_zero, map_zero]
        exact (map_zero (weightOp Z)).symm
    · have hx0 : xi = 0 := by
        rw [X.vanish_gt i (by omega)] at hxi; exact hxi
      rw [hx0, TensorProduct.zero_tmul, map_zero]
      exact (map_zero (weightOp Z)).symm
  · intro k₁ k₂ hne u hu v hv
    let u₀ : X.Carrier ⊗[ℝ] Y.Carrier := u
    let v₀ : X.Carrier ⊗[ℝ] Y.Carrier := v
    have hu' : u₀ ∈ Submodule.span ℝ (tensorGenSet X Y k₁) := hu
    have hv' : v₀ ∈ Submodule.span ℝ (tensorGenSet X Y k₂) := hv
    show tensorBilin W₁.inner W₂.inner u₀ v₀ = 0
    refine Submodule.span_induction
      (p := fun w _ => tensorBilin W₁.inner W₂.inner w v₀ = 0) ?_ ?_ ?_ ?_ hu'
    · rintro _ ⟨i₁, j₁, x₁, y₁, rfl, hx₁, hy₁, rfl⟩
      refine Submodule.span_induction
        (p := fun w _ => tensorBilin W₁.inner W₂.inner (x₁ ⊗ₜ[ℝ] y₁) w = 0) ?_ ?_ ?_ ?_ hv'
      · rintro _ ⟨i₂, j₂, x₂, y₂, rfl, hx₂, hy₂, rfl⟩
        rw [tensorBilin_tmul]
        by_cases hi : i₁ = i₂
        · have hj : j₁ ≠ j₂ := by omega
          rw [W₂.inner_orthog j₁ j₂ hj y₁ hy₁ y₂ hy₂, mul_zero]
        · rw [W₁.inner_orthog i₁ i₂ hi x₁ hx₁ x₂ hx₂, zero_mul]
      · exact map_zero _
      · intro w₁ w₂ _ _ hw₁ hw₂; rw [map_add, hw₁, hw₂, add_zero]
      · intro c w _ hw; rw [map_smul, smul_eq_mul, hw, mul_zero]
    · rw [map_zero, LinearMap.zero_apply]
    · intro w₁ w₂ _ _ hw₁ hw₂; rw [map_add, LinearMap.add_apply, hw₁, hw₂, add_zero]
    · intro c w _ hw; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hw, mul_zero]
  · intro k hkmn u hu
    let sZ : (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier) :=
      TensorProduct.map (weylOp m E₁ W₁.F) (weylOp n E₂ W₂.F)
    let u₀ : X.Carrier ⊗[ℝ] Y.Carrier := u
    have hu' : u₀ ∈ Submodule.span ℝ (tensorGenSet X Y k) := hu
    have hs_eq : (weylOp (m + n) (mulLeftLin (E_elem : Z.Carrier)) F_Z u :
        X.Carrier ⊗[ℝ] Y.Carrier) = sZ u₀ :=
      LinearMap.congr_fun hweyl_eq u₀
    show (weylOp (m + n) (mulLeftLin (E_elem : Z.Carrier)) F_Z u : X.Carrier ⊗[ℝ] Y.Carrier) ∈
      tensorPiece X Y (m + n - k)
    rw [hs_eq]
    refine Submodule.span_induction
      (p := fun w _ => sZ w ∈ tensorPiece X Y (m + n - k)) ?_ ?_ ?_ ?_ hu'
    · rintro _ ⟨i, j, x, y, rfl, hx, hy, rfl⟩
      dsimp [sZ]
      by_cases him : i ≤ m
      · by_cases hjn : j ≤ n
        · have hmem := tmul_mem_tensorPiece X Y
            (W₁.weyl_mem i him x hx) (W₂.weyl_mem j hjn y hy)
          have hd : (m - i) + (n - j) = m + n - (i + j) := by omega
          rwa [hd] at hmem
        · have hy0 : y = 0 := by rw [Y.vanish_gt j (by omega)] at hy; exact hy
          rw [hy0, map_zero, TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
      · have hx0 : x = 0 := by rw [X.vanish_gt i (by omega)] at hx; exact hx
        rw [hx0, map_zero, TensorProduct.zero_tmul]
        exact Submodule.zero_mem _
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro w₁ w₂ _ _ hw₁ hw₂; rw [map_add]; exact Submodule.add_mem _ hw₁ hw₂
    · intro c w _ hw; rw [map_smul]; exact Submodule.smul_mem _ c hw
  · intro k hkmn u hu v hv
    let sZ : (X.Carrier ⊗[ℝ] Y.Carrier) →ₗ[ℝ] (X.Carrier ⊗[ℝ] Y.Carrier) :=
      TensorProduct.map (weylOp m E₁ W₁.F) (weylOp n E₂ W₂.F)
    let u₀ : X.Carrier ⊗[ℝ] Y.Carrier := u
    let v₀ : X.Carrier ⊗[ℝ] Y.Carrier := v
    let wu₀ : X.Carrier ⊗[ℝ] Y.Carrier :=
      weylOp (m + n) (mulLeftLin (E_elem : Z.Carrier)) F_Z u
    have hu' : u₀ ∈ Submodule.span ℝ (tensorGenSet X Y k) := hu
    have hv' : v₀ ∈ Submodule.span ℝ (tensorGenSet X Y k) := hv
    have hs_eq : wu₀ = sZ u₀ := LinearMap.congr_fun hweyl_eq u₀
    show (-1 : ℝ) ^ k * tensorDeg X Y (wu₀ * v₀) =
      tensorBilin W₁.inner W₂.inner u₀ v₀
    rw [hs_eq]
    refine Submodule.span_induction
      (p := fun w _ => (-1 : ℝ) ^ k * tensorDeg X Y (sZ w * v₀) =
        tensorBilin W₁.inner W₂.inner w v₀)
      ?_ ?_ ?_ ?_ hu'
    · rintro _ ⟨i₁, j₁, x₁, y₁, hk_eq1, hx₁, hy₁, rfl⟩
      refine Submodule.span_induction
        (p := fun w _ =>
          (-1 : ℝ) ^ k * tensorDeg X Y (sZ (x₁ ⊗ₜ[ℝ] y₁) * w) =
            tensorBilin W₁.inner W₂.inner (x₁ ⊗ₜ[ℝ] y₁) w)
        ?_ ?_ ?_ ?_ hv'
      · rintro _ ⟨i₂, j₂, x₂, y₂, hk_eq2, hx₂, hy₂, rfl⟩
        simp only [sZ, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          tensorDeg_tmul, tensorBilin_tmul]
        by_cases him1 : i₁ ≤ m
        · by_cases hjn1 : j₁ ≤ n
          · by_cases hi_eq : i₁ = i₂
            · have hj_eq : j₁ = j₂ := by omega
              subst hi_eq; subst hj_eq; subst hk_eq1
              rw [pow_add]
              calc
                ((-1 : ℝ) ^ i₁ * (-1 : ℝ) ^ j₁) *
                    (X.deg (weylOp m E₁ W₁.F x₁ * x₂) * Y.deg (weylOp n E₂ W₂.F y₁ * y₂)) =
                    ((-1 : ℝ) ^ i₁ * X.deg (weylOp m E₁ W₁.F x₁ * x₂)) *
                      ((-1 : ℝ) ^ j₁ * Y.deg (weylOp n E₂ W₂.F y₁ * y₂)) := by
                  ring
                _ = W₁.inner x₁ x₂ * W₂.inner y₁ y₂ := by
                  rw [W₁.weyl_pairing i₁ him1 x₁ hx₁ x₂ hx₂,
                    W₂.weyl_pairing j₁ hjn1 y₁ hy₁ y₂ hy₂]
            · rw [W₁.inner_orthog i₁ i₂ hi_eq x₁ hx₁ x₂ hx₂, zero_mul]
              have hprod_mem : weylOp m E₁ W₁.F x₁ * x₂ ∈ X.piece ((m - i₁) + i₂) :=
                SetLike.mul_mem_graded (W₁.weyl_mem i₁ him1 x₁ hx₁) hx₂
              have hdeg0 : X.deg (weylOp m E₁ W₁.F x₁ * x₂) = 0 :=
                X.deg_vanish ((m - i₁) + i₂) (by omega) _ hprod_mem
              rw [hdeg0, zero_mul, mul_zero]
          · have hy0 : y₁ = 0 := by rw [Y.vanish_gt j₁ (by omega)] at hy₁; exact hy₁
            rw [hy0, map_zero, zero_mul, map_zero, mul_zero, mul_zero, map_zero,
              LinearMap.zero_apply, mul_zero]
        · have hx0 : x₁ = 0 := by rw [X.vanish_gt i₁ (by omega)] at hx₁; exact hx₁
          rw [hx0, map_zero, zero_mul, map_zero, zero_mul, mul_zero, map_zero,
            LinearMap.zero_apply, zero_mul]
      · simp
      · intro w₁ w₂ _ _ hw₁ hw₂
        rw [mul_add, map_add, mul_add, hw₁, hw₂, map_add]
      · intro c w _ hw
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm ((-1 : ℝ) ^ k) c, hw,
          map_smul, smul_eq_mul]
    · rw [map_zero, zero_mul, map_zero, mul_zero, map_zero, LinearMap.zero_apply]
    · intro w₁ w₂ _ _ hw₁ hw₂
      rw [map_add, add_mul, map_add, mul_add, hw₁, hw₂, map_add, LinearMap.add_apply]
    · intro c w _ hw
      rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, mul_left_comm ((-1 : ℝ) ^ k) c, hw,
        map_smul, LinearMap.smul_apply, smul_eq_mul]

end TensorProductWitness

section ForwardDirection

theorem tensorOneSumMap_surjective {m n : ℕ} (X : GradedPoincareDualityAlgebra m)
    (Y : GradedPoincareDualityAlgebra n) :
    Function.Surjective (tensorOneSumMap X Y) := by
  intro z
  have hz : ((z : (tensorGPDA X Y).Carrier) : X.Carrier ⊗[ℝ] Y.Carrier) ∈
      Submodule.span ℝ (tensorGenSet X Y 1) := z.2
  have hmem_range : ∀ w ∈ Submodule.span ℝ (tensorGenSet X Y 1),
      ∃ p : X.piece 1 × Y.piece 1,
        ((tensorOneSumMap X Y p : (tensorGPDA X Y).Carrier) : X.Carrier ⊗[ℝ] Y.Carrier) = w := by
    intro w hw
    refine Submodule.span_induction
      (p := fun u _ =>
        ∃ p : X.piece 1 × Y.piece 1,
          ((tensorOneSumMap X Y p : (tensorGPDA X Y).Carrier) : X.Carrier ⊗[ℝ] Y.Carrier) = u)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, j, x, y, hij1, hx, hy, rfl⟩
      by_cases hi1 : i = 1
      · have hj0 : j = 0 := by omega
        subst hi1; subst hj0
        rcases eq_smul_one_of_mem_piece_zero Y hy with ⟨c, rfl⟩
        refine ⟨(c • ⟨x, hx⟩, 0), ?_⟩
        show ((c • x) ⊗ₜ[ℝ] (1 : Y.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] (0 : Y.Carrier) :
            X.Carrier ⊗[ℝ] Y.Carrier) = x ⊗ₜ[ℝ] (c • (1 : Y.Carrier))
        rw [TensorProduct.tmul_zero, add_zero]
        exact TensorProduct.smul_tmul c x (1 : Y.Carrier)
      · have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1
        rcases eq_smul_one_of_mem_piece_zero X hx with ⟨c, rfl⟩
        refine ⟨(0, c • ⟨y, hy⟩), ?_⟩
        show ((0 : X.Carrier) ⊗ₜ[ℝ] (1 : Y.Carrier) + (1 : X.Carrier) ⊗ₜ[ℝ] (c • y) :
            X.Carrier ⊗[ℝ] Y.Carrier) = (c • (1 : X.Carrier)) ⊗ₜ[ℝ] y
        rw [TensorProduct.zero_tmul, zero_add]
        exact (TensorProduct.smul_tmul c (1 : X.Carrier) y).symm
    · exact ⟨0, by
        have h0 : tensorOneSumMap X Y 0 = 0 := map_zero _
        rw [h0]; rfl⟩
    · rintro u v _ _ ⟨p, hp⟩ ⟨q, hq⟩
      refine ⟨p + q, ?_⟩
      have hadd : tensorOneSumMap X Y (p + q) = tensorOneSumMap X Y p + tensorOneSumMap X Y q :=
        map_add _ p q
      rw [hadd]
      change ((tensorOneSumMap X Y p : (tensorGPDA X Y).Carrier) : X.Carrier ⊗[ℝ] Y.Carrier) +
        ((tensorOneSumMap X Y q : (tensorGPDA X Y).Carrier) : X.Carrier ⊗[ℝ] Y.Carrier) = u + v
      rw [hp, hq]
    · rintro c u _ ⟨p, hp⟩
      refine ⟨c • p, ?_⟩
      have hsm : tensorOneSumMap X Y (c • p) = c • tensorOneSumMap X Y p := map_smul _ c p
      rw [hsm]
      change c • ((tensorOneSumMap X Y p : (tensorGPDA X Y).Carrier) : X.Carrier ⊗[ℝ] Y.Carrier) =
        c • u
      rw [hp]
  rcases hmem_range z.1 hz with ⟨p, hp⟩
  exact ⟨p, Subtype.ext hp⟩

theorem kahlerPackage_of_isTensorProduct {m n : ℕ}
    {X : GradedPoincareDualityAlgebra m} {KX : Set (X.piece 1)}
    {Y : GradedPoincareDualityAlgebra n} {KY : Set (Y.piece 1)}
    {C : GradedPoincareDualityAlgebra (m + n)} {KC : Set (C.piece 1)}
    (hConeX : IsOpenConvexCone KX) (hKPX : SatisfiesKahlerPackage X KX)
    (hConeY : IsOpenConvexCone KY) (hKPY : SatisfiesKahlerPackage Y KY)
    (hTen : IsTensorProductGPDA X KX Y KY C KC) :
    IsOpenConvexCone KC ∧ SatisfiesKahlerPackage C KC := by
  have hCone_ten : IsOpenConvexCone (tensorCone X Y KX KY) := by
    have himg : tensorCone X Y KX KY = tensorOneSumMap X Y '' (KX ×ˢ KY) := by
      ext z
      constructor
      · rintro ⟨x, hx, y, hy, hzx⟩
        exact ⟨(x, y), ⟨hx, hy⟩, Subtype.ext hzx.symm⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, tensorOneSumMap_coe X Y (x, y)⟩
    rw [himg]
    exact isOpenConvexCone_map_surjective (tensorOneSumMap X Y) (tensorOneSumMap_surjective X Y)
      (isOpenConvexCone_prod hConeX hConeY)
  have hKP_ten : SatisfiesKahlerPackage (tensorGPDA X Y) (tensorCone X Y KX KY) := by
    have hpt : ∀ z ∈ tensorCone X Y KX KY,
        SatisfiesHardLefschetz (tensorGPDA X Y) {z} ∧
        SatisfiesHodgeRiemann (tensorGPDA X Y) {z} := by
      rintro z ⟨x, hx, y, hy, hzx⟩
      have hHLx : SatisfiesHardLefschetz X {x} := fun k hk M hM => by
        rw [Set.mem_singleton_iff] at hM; rw [hM]; exact hKPX.1 k hk x hx
      have hHRx : SatisfiesHodgeRiemann X {x} := fun k hk M hM w hw hwne hprim => by
        rw [Set.mem_singleton_iff] at hM; rw [hM] at hprim ⊢
        exact hKPX.2 k hk x hx w hw hwne hprim
      have hHLy : SatisfiesHardLefschetz Y {y} := fun k hk M hM => by
        rw [Set.mem_singleton_iff] at hM; rw [hM]; exact hKPY.1 k hk y hy
      have hHRy : SatisfiesHodgeRiemann Y {y} := fun k hk M hM w hw hwne hprim => by
        rw [Set.mem_singleton_iff] at hM; rw [hM] at hprim ⊢
        exact hKPY.2 k hk y hy w hw hwne hprim
      let W₁ := weylKahlerWitness_of_kahler X x hHLx hHRx
      let W₂ := weylKahlerWitness_of_kahler Y y hHLy hHRy
      let W₁₂ := weylKahlerWitness_tensor X x W₁ Y y W₂
      have hz_eq : z = tensorOneSumMap X Y (x, y) := Subtype.ext hzx
      rw [hz_eq]
      exact kahler_of_weylKahlerWitness (tensorGPDA X Y) (tensorOneSumMap X Y (x, y)) W₁₂
    refine ⟨?_, ?_⟩
    · intro k hk z hz
      exact (hpt z hz).1 k hk z (Set.mem_singleton z)
    · intro k hk z hz
      exact (hpt z hz).2 k hk z (Set.mem_singleton z)
  have hiso := gpdaIso_of_isTensorProduct X KX Y KY C KC hTen
  exact ⟨hiso.isOpenConvexCone hCone_ten, hiso.satisfiesKahlerPackage hKP_ten⟩

/-- **Forward Direction (`→`) of `Claim.kahlerPackage_iff_tensorCutHardLefschetz`**:
If `(A, KA)` satisfies `IsOpenConvexCone KA` and `SatisfiesKahlerPackage A KA`, then every
`(C, KC)` in `TensorCutClosure A KA` satisfies `IsOpenConvexCone KC`, `SatisfiesKahlerPackage C KC`,
and in particular `SatisfiesHardLefschetz C KC`. -/
theorem forward_direction {n : ℕ} (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1))
    (hConeA : IsOpenConvexCone KA) (hKPA : SatisfiesKahlerPackage A KA) :
    ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A KA m C KC → SatisfiesHardLefschetz C KC := by
  have hall : ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
      TensorCutClosure A KA m C KC → IsOpenConvexCone KC ∧ SatisfiesKahlerPackage C KC := by
    intro m C KC hTC
    induction hTC with
    | base_self =>
      exact ⟨hConeA, hKPA⟩
    | base_kahler B KB hConeB hKPB =>
      exact ⟨hConeB, hKPB⟩
    | tensor C' KC' _ _ hTen ihX ihY =>
      exact kahlerPackage_of_isTensorProduct ihX.1 ihX.2 ihY.1 ihY.2 hTen
    | cut L C' KC' _ hL _ hCut ihX =>
      exact kahlerPackage_of_isHyperplaneCut ihX.1 ihX.2 hL hCut
  intro m C KC hTC
  exact (hall m C KC hTC).2.1

end ForwardDirection

end TruthMines.Results.TensorialHodgeRiemannCharacterization
