module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Rational
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin

/-!
# Anisotropic 4D `SU(2)` Single-Plaquette Alignment (`⟨u_p⟩ ≥ I₂(s) / I₁(s)`), Bessel Wronskian Positivity, and Volume-Uniform Term-I Pocket KP Bounds

Unconditional proof of the anisotropic four-dimensional `SU(2)` single-plaquette
alignment lower bound and thermodynamic free-energy increment bound on periodic tori
`Λ = ∏_{μ=0}^3 (ℤ / L_μ ℤ)` with even longitudinal extent `L_{μ₀} ≥ 4`:

1. **Positive-Definite Matrix Factorization of `SU(2)` Weyl Characters (`spinCharacter_mul_inv_eq_sum_cPart`)**:
   - Constructs the symmetrized `m`-fold tensor representation `symRepMat m : SUN 2 → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ`,
     proves multiplicativity, unitary inversion `symRepMat m (B⁻¹) = (symRepMat m B)ᴴ`, and exact trace
     identity `spinCharacter m U = ((symRepMat m U).trace).re` via explicit `SUN 2` conjugacy to
     `su2Diag θ` and fiberwise `Equiv.Perm (Fin m)` counting, expressing `χ_m(A B⁻¹)` as a finite sum
     of products of real continuous half-space functions with zero `6j`-symbol sign dependence.
2. **Modified-Bessel Sturm–Liouville Wronskian Positivity (`besselWronskian_pos`, `deriv_besselRatio_pos`)**:
   - Differentiates `modifiedBesselI`, establishes `(s I_n'(s))' = (s + n² / s) I_n(s)` and the exact
     Wronskian cancellation `(s W_n(s))' = ((n² - 1) / s) I_n(s) I_1(s) > 0` for `n ≥ 2`, `s > 0`,
     proving `W_n(s) > 0` and `(I_n / I_1)'(s) = W_n(s) / I_1(s)² > 0`.
3. **Uniformly Convergent Centered Plaquette Character Expansion (`hasSum_centeredPlaquetteCharacterExpansion`)**:
   - Expands `(u(U) - I₂(s) / I₁(s)) exp(-s(1 - u(U))) / Z₁(s) = ∑_{m ≥ 1} b_m(s) χ_m(U)` with
     strictly positive Wronskian coefficients `b_m(s) = (m + 1) W_{m+1}(s) / I₁(s)² > 0`.
4. **Anisotropic Single-Plaquette Alignment & Pocket KP Corollaries (`planeAnisoExpectation_halfTrace_ge_besselRatio`, `anisoOnePlane_delta_le_log_singlePlaquetteRatio`)**:
   - Proves `⟨u_{p₀}⟩_{c, Λ} ≥ I₂(s) / I₁(s)` for any plane-anisotropic nonnegative coupling map `c`
     on any plaquette `p₀` whose plane has an even torus axis `L_μ ≥ 4`, deduces
     `δ_{Λ, S}(s₀; β) ≤ |S| log(Z₁(s₀) / Z₁(β))` for `1`-plane and `k`-plane tilts across `0 ≤ s₀ ≤ β`,
     and certifies the rational Term-I `2⁴`-cell pocket KP exponents across all `β ≥ 41 / 20 = 2.05`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open _root_.MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

attribute [local instance 10000] _root_.TruthMines.Core.MeasureTheory.GaugeTheory.instMeasurableSpaceSUN

/-! ## Section 1: Positive-Definite Symmetric-Tensor Factorization of `SU(2)` Spin Characters -/

/-- Index type `(Fin m → Fin 2)` of the `m`-fold tensor power `(ℂ²)⊗m`. -/
abbrev SymTensorIdx (m : ℕ) := Fin m → Fin 2

/-- `m`-fold tensor power matrix `(U⊗m)_{I, J} = ∏_{r : Fin m} U_{I r, J r}`. -/
def tensorPowMat (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (SymTensorIdx m) (SymTensorIdx m) ℂ :=
  Matrix.of fun I J => ∏ r : Fin m, U (I r) (J r)

/-- Symmetrization projector `(P_sym)_{I, J} = (m!)⁻¹ ∑_{π ∈ S_m} 1_{I = J ∘ π}` onto `Sym^m(ℂ²)`. -/
noncomputable def symProjMat (m : ℕ) :
    Matrix (SymTensorIdx m) (SymTensorIdx m) ℂ :=
  Matrix.of fun I J => ((m.factorial : ℂ))⁻¹ *
    ∑ π : Equiv.Perm (Fin m), if I = J ∘ ⇑π then (1 : ℂ) else 0

/-- Symmetrized `m`-fold `SU(2)` matrix representation `D_m(U) = P_sym * U⊗m`. -/
noncomputable def symRepMat (m : ℕ) (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    Matrix (SymTensorIdx m) (SymTensorIdx m) ℂ :=
  symProjMat m * tensorPowMat m U.1

theorem tensorPowMat_one (m : ℕ) :
    tensorPowMat m (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext I J
  simp only [tensorPowMat, Matrix.of_apply]
  by_cases hIJ : I = J
  · subst hIJ
    simp
  · have hex : ∃ r : Fin m, I r ≠ J r := by
      by_contra hall
      apply hIJ
      funext r
      by_contra hr
      exact hall ⟨r, hr⟩
    rcases hex with ⟨r₀, hr₀⟩
    rw [Matrix.one_apply_ne hIJ]
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (Matrix.one_apply_ne hr₀)

theorem tensorPowMat_mul (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPowMat m (A * B) = tensorPowMat m A * tensorPowMat m B := by
  ext I J
  simp only [tensorPowMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensorPowMat_conjTranspose (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPowMat m Uᴴ = (tensorPowMat m U)ᴴ := by
  ext I J
  simp [tensorPowMat, Matrix.conjTranspose_apply, star_prod]

theorem symProjMat_conjTranspose (m : ℕ) :
    (symProjMat m)ᴴ = symProjMat m := by
  ext I J
  simp only [symProjMat, Matrix.conjTranspose_apply, Matrix.of_apply,
    star_mul', star_inv₀, star_sum]
  have hstar_fac : star (m.factorial : ℂ) = (m.factorial : ℂ) := Complex.conj_natCast _
  rw [hstar_fac]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m)))
    (fun π => star (if J = I ∘ ⇑π then (1 : ℂ) else 0))
    (fun π => if I = J ∘ ⇑π then (1 : ℂ) else 0) fun π => ?_
  have hiff : (J = I ∘ ⇑π) ↔ (I = J ∘ ⇑π⁻¹) := by
    constructor
    · intro h
      funext r
      have hr := congrFun h (π.symm r)
      dsimp only [Function.comp_apply] at hr ⊢
      rw [π.apply_symm_apply] at hr
      exact hr.symm
    · intro h
      funext r
      have hr := congrFun h (π r)
      dsimp only [Function.comp_apply] at hr ⊢
      have hsr : π⁻¹ (π r) = r := π.symm_apply_apply r
      rw [hsr] at hr
      exact hr.symm
  change star (if J = I ∘ ⇑π then (1 : ℂ) else 0) = if I = J ∘ ⇑π⁻¹ then (1 : ℂ) else 0
  by_cases h : J = I ∘ ⇑π
  · rw [ite_eq_left_iff.mpr fun hc => (hc h).elim,
      ite_eq_left_iff.mpr fun hc => (hc (hiff.mp h)).elim, star_one]
  · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim,
      ite_eq_right_iff.mpr fun hc => (h (hiff.mpr hc)).elim, star_zero]

theorem symProjMat_mul_self (m : ℕ) :
    symProjMat m * symProjMat m = symProjMat m := by
  ext I K
  simp only [Matrix.mul_apply, symProjMat, Matrix.of_apply]
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hsum :
      (∑ J : SymTensorIdx m,
        (((m.factorial : ℂ))⁻¹ * ∑ π₁ : Equiv.Perm (Fin m), if I = J ∘ ⇑π₁ then (1 : ℂ) else 0) *
        (((m.factorial : ℂ))⁻¹ * ∑ π₂ : Equiv.Perm (Fin m), if J = K ∘ ⇑π₂ then (1 : ℂ) else 0)) =
      ((m.factorial : ℂ))⁻¹ * ((m.factorial : ℂ))⁻¹ *
        ∑ π₁ : Equiv.Perm (Fin m), ∑ π₂ : Equiv.Perm (Fin m),
          ∑ J : SymTensorIdx m,
            (if I = J ∘ ⇑π₁ then (1 : ℂ) else 0) * (if J = K ∘ ⇑π₂ then (1 : ℂ) else 0) := by
    calc
      _ = ∑ J : SymTensorIdx m, ((m.factorial : ℂ))⁻¹ * ((m.factorial : ℂ))⁻¹ *
            ((∑ π₁ : Equiv.Perm (Fin m), if I = J ∘ ⇑π₁ then (1 : ℂ) else 0) *
             (∑ π₂ : Equiv.Perm (Fin m), if J = K ∘ ⇑π₂ then (1 : ℂ) else 0)) := by
          refine Finset.sum_congr rfl fun J _ => by ring
      _ = ((m.factorial : ℂ))⁻¹ * ((m.factorial : ℂ))⁻¹ *
            ∑ J : SymTensorIdx m,
              (∑ π₁ : Equiv.Perm (Fin m), if I = J ∘ ⇑π₁ then (1 : ℂ) else 0) *
              (∑ π₂ : Equiv.Perm (Fin m), if J = K ∘ ⇑π₂ then (1 : ℂ) else 0) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = _ := by
          congr 1
          simp_rw [Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_comm
  rw [hsum]
  have hJ : ∀ π₁ π₂ : Equiv.Perm (Fin m),
      (∑ J : SymTensorIdx m,
        (if I = J ∘ ⇑π₁ then (1 : ℂ) else 0) * (if J = K ∘ ⇑π₂ then (1 : ℂ) else 0)) =
      if I = K ∘ ⇑(π₂ * π₁) then 1 else 0 := by
    intro π₁ π₂
    rw [Finset.sum_eq_single (I ∘ ⇑π₁.symm)]
    · have h1 : I = (I ∘ ⇑π₁.symm) ∘ ⇑π₁ := by
        funext r; dsimp only [Function.comp_apply]; rw [π₁.symm_apply_apply]
      have h2 : (I ∘ ⇑π₁.symm = K ∘ ⇑π₂) ↔ (I = K ∘ ⇑(π₂ * π₁)) := by
        constructor
        · intro h
          funext r
          have hr := congrFun h (π₁ r)
          dsimp only [Function.comp_apply, Equiv.Perm.mul_apply] at hr ⊢
          rw [π₁.symm_apply_apply] at hr
          exact hr
        · intro h
          funext r
          have hr := congrFun h (π₁.symm r)
          dsimp only [Function.comp_apply, Equiv.Perm.mul_apply] at hr ⊢
          rw [π₁.apply_symm_apply] at hr
          exact hr
      rw [ite_eq_left_iff.mpr fun hc => (hc h1).elim, one_mul]
      by_cases hb : I ∘ ⇑π₁.symm = K ∘ ⇑π₂
      · rw [ite_eq_left_iff.mpr fun hc => (hc hb).elim,
          ite_eq_left_iff.mpr fun hc => (hc (h2.mp hb)).elim]
      · rw [ite_eq_right_iff.mpr fun hc => (hb hc).elim,
          ite_eq_right_iff.mpr fun hc => (hb (h2.mpr hc)).elim]
    · intro J _ hne
      have hnot : ¬(I = J ∘ ⇑π₁) := by
        intro h
        apply hne
        funext r
        have hr := congrFun h (π₁.symm r)
        dsimp only [Function.comp_apply] at hr ⊢
        rw [π₁.apply_symm_apply] at hr
        exact hr.symm
      rw [ite_eq_right_iff.mpr fun hc => (hnot hc).elim, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hJ]
  have hπ₂ : ∀ π₁ : Equiv.Perm (Fin m),
      (∑ π₂ : Equiv.Perm (Fin m), if I = K ∘ ⇑(π₂ * π₁) then (1 : ℂ) else 0) =
      ∑ π : Equiv.Perm (Fin m), if I = K ∘ ⇑π then (1 : ℂ) else 0 := fun π₁ =>
    Fintype.sum_equiv (Equiv.mulRight π₁) _ _ (fun _ => rfl)
  simp_rw [hπ₂, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hfac]

theorem symProjMat_comm_tensorPowMat (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    symProjMat m * tensorPowMat m U = tensorPowMat m U * symProjMat m := by
  ext I K
  simp only [Matrix.mul_apply, symProjMat, tensorPowMat, Matrix.of_apply]
  have hL :
      (∑ J : SymTensorIdx m,
        (((m.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin m), if I = J ∘ ⇑π then (1 : ℂ) else 0) *
        ∏ r : Fin m, U (J r) (K r)) =
      ((m.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin m),
        ∑ J : SymTensorIdx m,
          (if I = J ∘ ⇑π then (1 : ℂ) else 0) * ∏ r : Fin m, U (J r) (K r) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    congr 1; exact Finset.sum_comm
  have hR :
      (∑ J : SymTensorIdx m,
        (∏ r : Fin m, U (I r) (J r)) *
        (((m.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin m), if J = K ∘ ⇑π then (1 : ℂ) else 0)) =
      ((m.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin m),
        ∑ J : SymTensorIdx m,
          (if J = K ∘ ⇑π then (1 : ℂ) else 0) * ∏ r : Fin m, U (I r) (J r) := by
    calc
      _ = ∑ J : SymTensorIdx m, ((m.factorial : ℂ))⁻¹ *
            ((∑ π : Equiv.Perm (Fin m), if J = K ∘ ⇑π then (1 : ℂ) else 0) *
             ∏ r : Fin m, U (I r) (J r)) := by
          refine Finset.sum_congr rfl fun J _ => by ring
      _ = _ := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_eq_single (I ∘ ⇑π.symm)]
  · rw [Finset.sum_eq_single (K ∘ ⇑π)]
    · have h1 : I = (I ∘ ⇑π.symm) ∘ ⇑π := by
        funext r; dsimp only [Function.comp_apply]; rw [π.symm_apply_apply]
      rw [ite_eq_left_iff.mpr fun hc => (hc h1).elim,
        ite_eq_left_iff.mpr fun hc => (hc rfl).elim, one_mul, one_mul]
      exact Fintype.prod_equiv π.symm (fun r => U ((I ∘ ⇑π.symm) r) (K r))
        (fun r => U (I r) ((K ∘ ⇑π) r)) (fun r => by
          dsimp only [Function.comp_apply]
          rw [π.apply_symm_apply])
    · intro J _ hne
      rw [ite_eq_right_iff.mpr fun hc => (hne hc).elim, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro J _ hne
    have hnot : ¬(I = J ∘ ⇑π) := by
      intro h
      apply hne
      funext r
      have hr := congrFun h (π.symm r)
      dsimp only [Function.comp_apply] at hr ⊢
      rw [π.apply_symm_apply] at hr
      exact hr.symm
    rw [ite_eq_right_iff.mpr fun hc => (hnot hc).elim, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim


theorem symRepMat_one (m : ℕ) :
    symRepMat m 1 = symProjMat m := by
  unfold symRepMat
  have h1 : (1 : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2).1 = 1 := rfl
  rw [h1, tensorPowMat_one, Matrix.mul_one]

theorem symRepMat_mul (m : ℕ) (A B : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    symRepMat m (A * B) = symRepMat m A * symRepMat m B := by
  have hcoe : (A * B).1 = A.1 * B.1 := rfl
  calc
    symRepMat m (A * B)
      = symProjMat m * (tensorPowMat m A.1 * tensorPowMat m B.1) := by
          unfold symRepMat; rw [hcoe, tensorPowMat_mul]
    _ = (symProjMat m * symProjMat m) * (tensorPowMat m A.1 * tensorPowMat m B.1) := by
          rw [symProjMat_mul_self]
    _ = symProjMat m * (symProjMat m * tensorPowMat m A.1) * tensorPowMat m B.1 := by
          simp only [Matrix.mul_assoc]
    _ = symProjMat m * (tensorPowMat m A.1 * symProjMat m) * tensorPowMat m B.1 := by
          rw [symProjMat_comm_tensorPowMat]
    _ = symRepMat m A * symRepMat m B := by
          unfold symRepMat; simp only [Matrix.mul_assoc]

theorem symRepMat_inv (m : ℕ) (B : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    symRepMat m (B⁻¹) = (symRepMat m B)ᴴ := by
  have hinv : (B⁻¹).1 = (B.1)ᴴ := by
    change (star B).1 = (B.1)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  calc
    symRepMat m (B⁻¹) = symProjMat m * tensorPowMat m (B.1)ᴴ := by
      unfold symRepMat; rw [hinv]
    _ = tensorPowMat m (B.1)ᴴ * symProjMat m :=
      symProjMat_comm_tensorPowMat m (B.1)ᴴ
    _ = (tensorPowMat m B.1)ᴴ * (symProjMat m)ᴴ := by
      rw [tensorPowMat_conjTranspose, symProjMat_conjTranspose]
    _ = (symRepMat m B)ᴴ := by
      unfold symRepMat; rw [Matrix.conjTranspose_mul]

theorem symRepMat_trace_conj (m : ℕ) (g U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    (symRepMat m (g * U * g⁻¹)).trace = (symRepMat m U).trace := by
  rw [symRepMat_mul, symRepMat_mul, Matrix.trace_mul_comm]
  calc
    (symRepMat m (g⁻¹) * (symRepMat m g * symRepMat m U)).trace
      = ((symRepMat m (g⁻¹) * symRepMat m g) * symRepMat m U).trace := by
          rw [Matrix.mul_assoc]
    _ = (symRepMat m (g⁻¹ * g) * symRepMat m U).trace := by
          rw [← symRepMat_mul]
    _ = (symProjMat m * symRepMat m U).trace := by
          rw [inv_mul_cancel, symRepMat_one]
    _ = ((symProjMat m * symProjMat m) * tensorPowMat m U.1).trace := by
          unfold symRepMat; rw [Matrix.mul_assoc]
    _ = (symRepMat m U).trace := by
          rw [symProjMat_mul_self]; rfl

theorem continuous_symRepMat_entry (m : ℕ) (I J : SymTensorIdx m) :
    Continuous (fun U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 => symRepMat m U I J) := by
  have hfn :
      (fun U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 => symRepMat m U I J) =
      fun U => ∑ K : SymTensorIdx m, symProjMat m I K * ∏ r : Fin m, U.1 (K r) (J r) := by
    funext U
    simp [symRepMat, Matrix.mul_apply, tensorPowMat]
  rw [hfn]
  refine continuous_finsetSum _ fun K _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun r _ => ?_
  exact (continuous_apply (J r)).comp ((continuous_apply (K r)).comp continuous_subtype_val)

theorem re_trace_symRepMat_mul_inv_eq_sum_cPart (m : ℕ)
    (A B : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    ((symRepMat m (A * B⁻¹)).trace).re =
      ∑ I : SymTensorIdx m, ∑ J : SymTensorIdx m, ∑ s : Fin 2,
        cPart s (symRepMat m A I J) * cPart s (symRepMat m B I J) := by
  rw [symRepMat_mul, symRepMat_inv]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Fin.sum_univ_two]
  simp [cPart, Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- Explicit `SUN 2` matrix built from first column `(a₀ + i a₁, b₀ + i b₁)` of unit Euclidean norm. -/
noncomputable def su2OfRealCol (a₀ a₁ b₀ b₁ : ℝ)
    (h : a₀ ^ 2 + a₁ ^ 2 + b₀ ^ 2 + b₁ ^ 2 = 1) :
    TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 :=
  ⟨!![(a₀ : ℂ) + (a₁ : ℂ) * Complex.I, -((b₀ : ℂ) - (b₁ : ℂ) * Complex.I);
      (b₀ : ℂ) + (b₁ : ℂ) * Complex.I, (a₀ : ℂ) - (a₁ : ℂ) * Complex.I], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Fin.zero_eta, Fin.mk_one] <;>
        apply Complex.ext <;> simp <;> nlinarith
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext <;> simp <;> nlinarith⟩

/-- Diagonal maximal-torus element `diag(e^{i θ}, e^{-i θ}) ∈ SU(2)`. -/
noncomputable def su2Diag (θ : ℝ) : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 :=
  su2OfRealCol (Real.cos θ) (Real.sin θ) 0 0 (by
    nlinarith [Real.sin_sq_add_cos_sq θ])

theorem su2Diag_apply_zero_zero (θ : ℝ) :
    (su2Diag θ).1 0 0 = Complex.exp ((θ : ℂ) * Complex.I) := by
  simp only [su2Diag, su2OfRealCol, Matrix.of_apply, Matrix.cons_val_zero]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem su2Diag_apply_one_one (θ : ℝ) :
    (su2Diag θ).1 1 1 = Complex.exp (-((θ : ℂ) * Complex.I)) := by
  simp only [su2Diag, su2OfRealCol, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem su2Diag_apply_offDiag_zero_one (θ : ℝ) :
    (su2Diag θ).1 0 1 = 0 := by
  simp [su2Diag, su2OfRealCol]

theorem su2Diag_apply_offDiag_one_zero (θ : ℝ) :
    (su2Diag θ).1 1 0 = 0 := by
  simp [su2Diag, su2OfRealCol]

theorem halfTrace_su2Diag (θ : ℝ) :
    halfTrace (su2Diag θ) = Real.cos θ := by
  unfold halfTrace Matrix.trace
  simp only [Fin.sum_univ_two, Matrix.diag_apply, su2Diag, su2OfRealCol,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem su2_eq_of_first_col {A B : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2}
    (h00 : A.1 0 0 = B.1 0 0) (h10 : A.1 1 0 = B.1 1 0) : A = B := by
  have hcA := su2_entries_conj A
  have hcB := su2_entries_conj B
  have h11 : A.1 1 1 = B.1 1 1 := by rw [hcA.1, hcB.1, h00]
  have h01 : A.1 0 1 = B.1 0 1 := by
    have hsA : A.1 0 1 = -star (A.1 1 0) := by rw [hcA.2, star_neg, star_star, neg_neg]
    have hsB : B.1 0 1 = -star (B.1 1 0) := by rw [hcB.2, star_neg, star_star, neg_neg]
    rw [hsA, hsB, h10]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11]

/-- Every `U ∈ SU(2)` is conjugate in `SU(2)` to `su2Diag θ` for some `θ ∈ [0, π]`. -/
theorem exists_conj_su2Diag (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    ∃ (g : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) (θ : ℝ),
      θ ∈ Set.Icc 0 Real.pi ∧ U = g * su2Diag θ * g⁻¹ := by
  have hconj := su2_entries_conj U
  let x : ℝ := (U.1 0 0).re
  let y : ℝ := (U.1 0 0).im
  let u : ℝ := (U.1 0 1).re
  let v : ℝ := (U.1 0 1).im
  have h00 : U.1 0 0 = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im (U.1 0 0)).symm
  have h01 : U.1 0 1 = (u : ℂ) + (v : ℂ) * Complex.I := (Complex.re_add_im (U.1 0 1)).symm
  have h11 : U.1 1 1 = (x : ℂ) - (y : ℂ) * Complex.I := by
    rw [hconj.1, h00]; apply Complex.ext <;> simp
  have h10 : U.1 1 0 = -((u : ℂ) - (v : ℂ) * Complex.I) := by
    rw [hconj.2, h01]; apply Complex.ext <;> simp
  have hdet1 : x ^ 2 + y ^ 2 + u ^ 2 + v ^ 2 = 1 := by
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
    rw [Matrix.det_fin_two, h00, h01, h10, h11] at hd
    have hdr := congrArg Complex.re hd
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re] at hdr
    nlinarith
  have hx_lo : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg u, sq_nonneg v]
  have hx_hi : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg u, sq_nonneg v]
  let θ : ℝ := Real.arccos x
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
  have hcos : Real.cos θ = x := Real.cos_arccos hx_lo hx_hi
  have hsin_eq : Real.sin θ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  let s : ℝ := Real.sin θ
  have hs_nonneg : 0 ≤ s := by dsimp only [s]; rw [hsin_eq]; exact Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = y ^ 2 + u ^ 2 + v ^ 2 := by
    dsimp only [s]
    rw [hsin_eq, Real.sq_sqrt (by nlinarith)]
    linarith
  by_cases hs0 : s = 0
  · have hy0 : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg u, sq_nonneg v]
    have hu0 : u = 0 := by nlinarith [sq_nonneg y, sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith [sq_nonneg y, sq_nonneg u, sq_nonneg v]
    refine ⟨1, θ, hθ_mem, ?_⟩
    simp only [one_mul, inv_one, mul_one]
    refine su2_eq_of_first_col ?_ ?_
    · simp [h00, su2Diag, su2OfRealCol, hcos, show Real.sin θ = 0 from hs0, hy0]
    · simp [h10, su2Diag, su2OfRealCol, hu0, hv0]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    by_cases hy : y ≤ 0
    · let r : ℝ := Real.sqrt (2 * s * (s - y))
      have hr_arg : 0 < 2 * s * (s - y) := by nlinarith
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_sq : r ^ 2 = 2 * s * (s - y) := Real.sq_sqrt (le_of_lt hr_arg)
      have hnorm : (u * r⁻¹) ^ 2 + (v * r⁻¹) ^ 2 + (0 : ℝ) ^ 2 + ((s - y) * r⁻¹) ^ 2 = 1 := by
        have hsum : (u * r⁻¹) ^ 2 + (v * r⁻¹) ^ 2 + (0 : ℝ) ^ 2 + ((s - y) * r⁻¹) ^ 2 =
            (u ^ 2 + v ^ 2 + (s - y) ^ 2) * (r ^ 2)⁻¹ := by ring
        rw [hsum, show u ^ 2 + v ^ 2 + (s - y) ^ 2 = 2 * s * (s - y) by nlinarith, ← hr_sq,
          mul_inv_cancel₀ (pow_ne_zero 2 hr_ne)]
      let g := su2OfRealCol (u * r⁻¹) (v * r⁻¹) 0 ((s - y) * r⁻¹) hnorm
      refine ⟨g, θ, hθ_mem, eq_mul_inv_iff_mul_eq.mpr ?_⟩
      refine su2_eq_of_first_col ?_ ?_
      · change (U.1 * g.1) 0 0 = (g.1 * (su2Diag θ).1) 0 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, g, su2Diag, su2OfRealCol,
          hcos, show Real.sin θ = s from rfl, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
          ring
      · change (U.1 * g.1) 1 0 = (g.1 * (su2Diag θ).1) 1 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, g, su2Diag, su2OfRealCol,
          hcos, show Real.sin θ = s from rfl, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have huv : u ^ 2 + v ^ 2 = s ^ 2 - y ^ 2 := by linarith
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        · apply sub_eq_zero.mp
          calc
            _ = (-(u ^ 2 + v ^ 2) + (s ^ 2 - y ^ 2)) * r⁻¹ := by ring
            _ = 0 := by rw [huv]; ring
        · ring
    · have hy_pos : 0 < y := lt_of_not_ge hy
      let r : ℝ := Real.sqrt (2 * s * (s + y))
      have hr_arg : 0 < 2 * s * (s + y) := by nlinarith
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_sq : r ^ 2 = 2 * s * (s + y) := Real.sq_sqrt (le_of_lt hr_arg)
      have hnorm : (0 : ℝ) ^ 2 + ((s + y) * r⁻¹) ^ 2 + (-u * r⁻¹) ^ 2 + (v * r⁻¹) ^ 2 = 1 := by
        have hsum : (0 : ℝ) ^ 2 + ((s + y) * r⁻¹) ^ 2 + (-u * r⁻¹) ^ 2 + (v * r⁻¹) ^ 2 =
            (u ^ 2 + v ^ 2 + (s + y) ^ 2) * (r ^ 2)⁻¹ := by ring
        rw [hsum, show u ^ 2 + v ^ 2 + (s + y) ^ 2 = 2 * s * (s + y) by nlinarith, ← hr_sq,
          mul_inv_cancel₀ (pow_ne_zero 2 hr_ne)]
      let g := su2OfRealCol 0 ((s + y) * r⁻¹) (-u * r⁻¹) (v * r⁻¹) hnorm
      refine ⟨g, θ, hθ_mem, eq_mul_inv_iff_mul_eq.mpr ?_⟩
      refine su2_eq_of_first_col ?_ ?_
      · change (U.1 * g.1) 0 0 = (g.1 * (su2Diag θ).1) 0 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, g, su2Diag, su2OfRealCol,
          hcos, show Real.sin θ = s from rfl, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have huv : u ^ 2 + v ^ 2 = s ^ 2 - y ^ 2 := by linarith
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        · apply sub_eq_zero.mp
          calc
            _ = (-(u ^ 2 + v ^ 2) + (s ^ 2 - y ^ 2)) * r⁻¹ := by ring
            _ = 0 := by rw [huv]; ring
        · ring
      · change (U.1 * g.1) 1 0 = (g.1 * (su2Diag θ).1) 1 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, g, su2Diag, su2OfRealCol,
          hcos, show Real.sin θ = s from rfl, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
          ring

private def zeroCount {m : ℕ} (I : SymTensorIdx m) : ℕ :=
  (Finset.univ.filter (fun r : Fin m => I r = 0)).card

private theorem zeroCount_le {m : ℕ} (I : SymTensorIdx m) :
    zeroCount I ≤ m := by
  simpa [zeroCount] using Finset.card_le_univ (Finset.univ.filter (fun r : Fin m => I r = 0))

private def canonTuple (m k : ℕ) : SymTensorIdx m :=
  fun r => if r.val < k then 0 else 1

private theorem card_filter_val_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun r : Fin m => r.val < k)).card = k := by
  calc
    (Finset.univ.filter (fun r : Fin m => r.val < k)).card
      = (Finset.univ : Finset (Fin k)).card := by
        refine (Finset.card_bij (fun (i : Fin k) _ => Fin.castLE hk i) ?_ ?_ ?_).symm
        · intro i _
          simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castLE, true_and]
          exact i.isLt
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro r hr
          have hlt : r.val < k := (Finset.mem_filter.mp hr).2
          exact ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    _ = k := by simp

private theorem exists_perm_canonTuple {m k : ℕ} (hk : k ≤ m)
    {I : SymTensorIdx m} (hI : zeroCount I = k) :
    ∃ σ₀ : Equiv.Perm (Fin m), I = canonTuple m k ∘ ⇑σ₀ := by
  let P : Fin m → Prop := fun r => I r = 0
  let Q : Fin m → Prop := fun r => r.val < k
  have hcardP : Fintype.card { r : Fin m // P r } = k := by
    rw [Fintype.card_subtype]
    exact hI
  have hcardQ : Fintype.card { r : Fin m // Q r } = k := by
    rw [Fintype.card_subtype]
    exact card_filter_val_lt hk
  have hcardNP : Fintype.card { r : Fin m // ¬P r } = m - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcardP]
  have hcardNQ : Fintype.card { r : Fin m // ¬Q r } = m - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcardQ]
  let e₁ : { r : Fin m // P r } ≃ { r : Fin m // Q r } :=
    Fintype.equivOfCardEq (hcardP.trans hcardQ.symm)
  let e₂ : { r : Fin m // ¬P r } ≃ { r : Fin m // ¬Q r } :=
    Fintype.equivOfCardEq (hcardNP.trans hcardNQ.symm)
  let σ₀ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl Q))
  refine ⟨σ₀, ?_⟩
  funext r
  dsimp only [Function.comp_apply, canonTuple, σ₀, Equiv.trans_apply]
  rcases hs : (Equiv.sumCompl P).symm r with ⟨r', hr'⟩ | ⟨r', hr'⟩
  · have hrr' : r' = r := by
      have h := congrArg (Equiv.sumCompl P) hs
      exact (by simpa using h : r = r').symm
    have hIr : I r = 0 := hrr' ▸ hr'
    have hQr : ((e₁ ⟨r', hr'⟩).1).val < k := (e₁ ⟨r', hr'⟩).2
    simp [Equiv.sumCongr_apply, Equiv.sumCompl_apply_inl, hIr, hQr]
  · have hrr' : r' = r := by
      have h := congrArg (Equiv.sumCompl P) hs
      exact (by simpa using h : r = r').symm
    have hIr_ne : I r ≠ 0 := hrr' ▸ hr'
    have hIr1 : I r = 1 := by
      rcases Fin.exists_fin_two.mp ⟨I r, rfl⟩ with h0 | h1
      · exact (hIr_ne h0).elim
      · exact h1
    have hQr : ¬(((e₂ ⟨r', hr'⟩).1).val < k) := (e₂ ⟨r', hr'⟩).2
    simp [Equiv.sumCongr_apply, Equiv.sumCompl_apply_inr, hIr1, hQr]

private theorem zeroCount_comp_perm {m : ℕ} (I : SymTensorIdx m) (σ : Equiv.Perm (Fin m)) :
    zeroCount (I ∘ ⇑σ) = zeroCount I := by
  unfold zeroCount
  refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h
    exact σ.injective h
  · intro r hr
    refine ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply,
      σ.apply_symm_apply, true_and] at hr ⊢
    exact hr

private theorem zeroCount_canonTuple {m k : ℕ} (hk : k ≤ m) :
    zeroCount (canonTuple m k) = k := by
  unfold zeroCount canonTuple
  have hf :
      (Finset.univ.filter (fun r : Fin m => (if r.val < k then (0 : Fin 2) else 1) = 0)) =
      Finset.univ.filter (fun r : Fin m => r.val < k) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : r.val < k <;> simp [h]
  rw [hf]
  exact card_filter_val_lt hk

private theorem tensorPowMat_su2Diag_diag (m : ℕ) (θ : ℝ) (I : SymTensorIdx m) :
    tensorPowMat m (su2Diag θ).1 I I =
      Complex.exp ((((2 * (zeroCount I : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
  simp only [tensorPowMat, Matrix.of_apply]
  have hfactor : ∀ r : Fin m,
      (su2Diag θ).1 (I r) (I r) =
        Complex.exp ((((if I r = 0 then (1 : ℝ) else -1) * θ : ℝ) : ℂ) * Complex.I) := by
    intro r
    rcases Fin.exists_fin_two.mp ⟨I r, rfl⟩ with hr0 | hr1
    · rw [hr0, su2Diag_apply_zero_zero]; simp
    · rw [hr1, su2Diag_apply_one_one]; simp
  simp_rw [hfactor, ← Complex.exp_sum]
  congr 1
  have hsum_real :
      (∑ r : Fin m, (if I r = 0 then (1 : ℝ) else -1)) =
        2 * (zeroCount I : ℝ) - (m : ℝ) := by
    have hpt : ∀ r : Fin m,
        (if I r = 0 then (1 : ℝ) else -1) = (if I r = 0 then (2 : ℝ) else 0) - 1 := by
      intro r
      by_cases h : I r = 0
      · simp [h]; norm_num
      · simp [h]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have h2 :
        (∑ r : Fin m, if I r = 0 then (2 : ℝ) else 0) = 2 * (zeroCount I : ℝ) := by
      rw [← Finset.sum_filter]
      simp [zeroCount, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h2]
  calc
    (∑ x : Fin m, ((((if I x = 0 then (1 : ℝ) else -1) * θ : ℝ) : ℂ) * Complex.I))
      = ((((∑ x : Fin m, if I x = 0 then (1 : ℝ) else -1) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [Finset.sum_mul]
          push_cast
          rw [Finset.sum_mul]
    _ = ((((2 * (zeroCount I : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [hsum_real]

private theorem re_trace_symRepMat_su2Diag_eq_sum_cos (m : ℕ) (θ : ℝ) :
    ((symRepMat m (su2Diag θ)).trace).re =
      ∑ k ∈ Finset.range (m + 1), Real.cos ((2 * (k : ℝ) - (m : ℝ)) * θ) := by
  have hdiag_only : ∀ I K : SymTensorIdx m, K ≠ I →
      tensorPowMat m (su2Diag θ).1 K I = 0 := by
    intro I K hne
    simp only [tensorPowMat, Matrix.of_apply]
    have hex : ∃ r : Fin m, K r ≠ I r := by
      by_contra hall
      apply hne
      funext r
      by_contra hr
      exact hall ⟨r, hr⟩
    rcases hex with ⟨r₀, hr₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rcases Fin.exists_fin_two.mp ⟨K r₀, rfl⟩ with hK0 | hK1 <;>
      rcases Fin.exists_fin_two.mp ⟨I r₀, rfl⟩ with hI0 | hI1
    · exact absurd (hK0.trans hI0.symm) hr₀
    · rw [hK0, hI1]; exact su2Diag_apply_offDiag_zero_one θ
    · rw [hK1, hI0]; exact su2Diag_apply_offDiag_one_zero θ
    · exact absurd (hK1.trans hI1.symm) hr₀
  have htr :
      (symRepMat m (su2Diag θ)).trace =
        ∑ I : SymTensorIdx m,
          symProjMat m I I *
            Complex.exp ((((2 * (zeroCount I : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
    unfold Matrix.trace symRepMat
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single I]
    · rw [tensorPowMat_su2Diag_diag]
    · intro K _ hne; rw [hdiag_only I K hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ I)).elim
  have hpart :
      (symRepMat m (su2Diag θ)).trace =
        ∑ k ∈ Finset.range (m + 1),
          Complex.exp ((((2 * (k : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [htr]
    have hfiber := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (SymTensorIdx m)))
      (t := Finset.range (m + 1))
      (g := fun I : SymTensorIdx m => zeroCount I)
      (fun I _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (zeroCount_le I)))
      (fun I => symProjMat m I I *
        Complex.exp ((((2 * (zeroCount I : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I))).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hconst_exp :
        (∑ I ∈ Finset.univ.filter (fun I : SymTensorIdx m => zeroCount I = k),
          symProjMat m I I *
            Complex.exp ((((2 * (zeroCount I : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I)) =
        (∑ I ∈ Finset.univ.filter (fun I : SymTensorIdx m => zeroCount I = k),
          symProjMat m I I) *
          Complex.exp ((((2 * (k : ℝ) - (m : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [(Finset.mem_filter.mp hI).2]
    rw [hconst_exp]
    have hproj_sum :
        (∑ I ∈ Finset.univ.filter (fun I : SymTensorIdx m => zeroCount I = k),
          symProjMat m I I) = 1 := by
      simp only [symProjMat, Matrix.of_apply, ← Finset.mul_sum]
      have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hinner :
          (∑ I ∈ Finset.univ.filter (fun I : SymTensorIdx m => zeroCount I = k),
            ∑ π : Equiv.Perm (Fin m), if I = I ∘ ⇑π then (1 : ℂ) else 0) =
          (m.factorial : ℂ) := by
        have hrew : ∀ I ∈ Finset.univ.filter (fun I : SymTensorIdx m => zeroCount I = k),
            (∑ π : Equiv.Perm (Fin m), if I = I ∘ ⇑π then (1 : ℂ) else 0) =
            ∑ σ : Equiv.Perm (Fin m), if I = canonTuple m k ∘ ⇑σ then (1 : ℂ) else 0 := by
          intro I hI
          rcases exists_perm_canonTuple hk_le (Finset.mem_filter.mp hI).2 with ⟨σ₀, hσ₀⟩
          refine Fintype.sum_equiv (Equiv.mulLeft σ₀)
            (fun π => if I = I ∘ ⇑π then (1 : ℂ) else 0)
            (fun σ => if I = canonTuple m k ∘ ⇑σ then (1 : ℂ) else 0) fun π => ?_
          change (if I = I ∘ ⇑π then (1 : ℂ) else 0) =
            if I = canonTuple m k ∘ ⇑(σ₀ * π) then (1 : ℂ) else 0
          have hiff : (I = I ∘ ⇑π) ↔ (I = canonTuple m k ∘ ⇑(σ₀ * π)) := by
            nth_rw 2 [hσ₀]
            rfl
          by_cases h1 : I = I ∘ ⇑π
          · rw [ite_eq_left_iff.mpr fun hc => (hc h1).elim,
              ite_eq_left_iff.mpr fun hc => (hc (hiff.mp h1)).elim]
          · rw [ite_eq_right_iff.mpr fun hc => (h1 hc).elim,
              ite_eq_right_iff.mpr fun hc => (h1 (hiff.mpr hc)).elim]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        have hper_σ : ∀ σ : Equiv.Perm (Fin m),
            (∑ I ∈ Finset.univ.filter (fun I : SymTensorIdx m => zeroCount I = k),
              if I = canonTuple m k ∘ ⇑σ then (1 : ℂ) else 0) = 1 := by
          intro σ
          have hmem : canonTuple m k ∘ ⇑σ ∈
              Finset.univ.filter (fun I : SymTensorIdx m => zeroCount I = k) := by
            simp [Finset.mem_filter, zeroCount_comp_perm, zeroCount_canonTuple hk_le]
          rw [Finset.sum_eq_single (canonTuple m k ∘ ⇑σ)]
          · simp
          · intro I _ hne; simp [hne]
          · intro h; exact (h hmem).elim
        simp_rw [hper_σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hinner, inv_mul_cancel₀ hfac]
    rw [hproj_sum, one_mul]
  rw [hpart, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let φ : ℝ := (2 * (k : ℝ) - (m : ℝ)) * θ
  change (Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ
  rw [Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

theorem spinCharacter_eq_re_trace_symRepMat (m : ℕ)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    spinCharacter m U = ((symRepMat m U).trace).re := by
  rcases exists_conj_su2Diag U with ⟨g, θ₀, hθ₀, rfl⟩
  have htr_conj : (g * su2Diag θ₀ * g⁻¹).1.trace = (su2Diag θ₀).1.trace := by
    have hcoe : (g * su2Diag θ₀ * g⁻¹).1 = g.1 * (su2Diag θ₀).1 * (g⁻¹).1 := rfl
    rw [hcoe, Matrix.trace_mul_comm]
    have hinv : (g⁻¹).1 * g.1 = 1 := by
      change (g⁻¹ * g).1 = 1
      rw [inv_mul_cancel]
      rfl
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hhalf : halfTrace (g * su2Diag θ₀ * g⁻¹) = Real.cos θ₀ := by
    unfold halfTrace
    rw [htr_conj]
    exact halfTrace_su2Diag θ₀
  rw [symRepMat_trace_conj]
  unfold spinCharacter
  rw [hhalf]
  have heq_Ioo : Set.EqOn
      (fun θ : ℝ => (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ))
      (fun θ : ℝ => ((symRepMat m (su2Diag θ)).trace).re)
      (Set.Ioo 0 Real.pi) := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsin_ne : 2 * Real.sin θ ≠ 0 := by positivity
    apply mul_right_cancel₀ hsin_ne
    dsimp only
    rw [re_trace_symRepMat_su2Diag_eq_sum_cos, Finset.sum_mul]
    have hprostha : ∀ k : ℕ,
        Real.cos ((2 * (k : ℝ) - (m : ℝ)) * θ) * (2 * Real.sin θ) =
          Real.sin ((2 * ((k + 1 : ℕ) : ℝ) - (m : ℝ) - 1) * θ) -
            Real.sin ((2 * (k : ℝ) - (m : ℝ) - 1) * θ) := by
      intro k
      push_cast
      have h1 : (2 * ((k : ℝ) + 1) - (m : ℝ) - 1) * θ =
          (2 * (k : ℝ) - (m : ℝ)) * θ + θ := by ring
      have h2 : (2 * (k : ℝ) - (m : ℝ) - 1) * θ =
          (2 * (k : ℝ) - (m : ℝ)) * θ - θ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hprostha]
    rw [Finset.sum_range_sub (fun k : ℕ => Real.sin ((2 * (k : ℝ) - (m : ℝ) - 1) * θ)) (m + 1)]
    push_cast
    have ha : (2 * ((m : ℝ) + 1) - (m : ℝ) - 1) * θ = ((m + 1 : ℕ) : ℝ) * θ := by
      push_cast; ring
    have hb : (2 * (0 : ℝ) - (m : ℝ) - 1) * θ = -(((m + 1 : ℕ) : ℝ) * θ) := by
      push_cast; ring
    rw [ha, hb, Real.sin_neg]
    have hang := spinCharacter_angle m θ
    linarith
  have hcont_L : Continuous (fun θ : ℝ => (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ)) :=
    (Polynomial.continuous _).comp Real.continuous_cos
  have hcont_R : Continuous (fun θ : ℝ => ((symRepMat m (su2Diag θ)).trace).re) := by
    have hfn : (fun θ : ℝ => ((symRepMat m (su2Diag θ)).trace).re) =
        fun θ => ∑ k ∈ Finset.range (m + 1), Real.cos ((2 * (k : ℝ) - (m : ℝ)) * θ) :=
      funext (re_trace_symRepMat_su2Diag_eq_sum_cos m)
    rw [hfn]
    refine continuous_finsetSum _ fun k _ => ?_
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hclos : Set.EqOn
      (fun θ : ℝ => (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ))
      (fun θ : ℝ => ((symRepMat m (su2Diag θ)).trace).re)
      (Set.Icc 0 Real.pi) := by
    rw [← closure_Ioo (ne_of_lt Real.pi_pos)]
    exact heq_Ioo.closure hcont_L hcont_R
  exact hclos hθ₀

/-- Positive-definite finite real-bilinear factorization of every `SU(2)` Weyl character
`χ_m(A B⁻¹) = ∑_{I, J, s} c_s(D_m(A)_{I, J}) c_s(D_m(B)_{I, J})` with zero `6j`-sign dependence. -/
theorem spinCharacter_mul_inv_eq_sum_cPart (m : ℕ)
    (A B : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    spinCharacter m (A * B⁻¹) =
      ∑ I : SymTensorIdx m, ∑ J : SymTensorIdx m, ∑ s : Fin 2,
        cPart s (symRepMat m A I J) * cPart s (symRepMat m B I J) := by
  rw [spinCharacter_eq_re_trace_symRepMat, re_trace_symRepMat_mul_inv_eq_sum_cPart]


/-! ## Section 2: Modified-Bessel Sturm–Liouville ODE, Wronskian Positivity, and `(I_n / I_1)' > 0` -/

/-- Exact derivative `I_n'(s)` of `modifiedBesselI n`: `I_0' = I_1` and `I_{m+1}' = (I_m + I_{m+2}) / 2`. -/
noncomputable def besselI_deriv (n : ℕ) (s : ℝ) : ℝ :=
  match n with
  | 0 => modifiedBesselI 1 s
  | m + 1 => (modifiedBesselI m s + modifiedBesselI (m + 2) s) / 2

/-- Everywhere-defined derivative `(s I_{m+1}'(s))'` from the Bessel recurrence. -/
noncomputable def besselSturmDeriv (m : ℕ) (s : ℝ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * modifiedBesselI m s + s * modifiedBesselI (m + 1) s -
    ((m + 1 : ℕ) : ℝ) * besselI_deriv (m + 1) s

/-- Modified-Bessel Wronskian `W_n(s) = I_n'(s) I_1(s) - I_n(s) I_1'(s)`. -/
noncomputable def besselWronskian (n : ℕ) (s : ℝ) : ℝ :=
  besselI_deriv n s * modifiedBesselI 1 s - modifiedBesselI n s * besselI_deriv 1 s

theorem hasDerivAt_modifiedBesselI (n : ℕ) (s : ℝ) :
    HasDerivAt (modifiedBesselI n) (besselI_deriv n s) s := by
  let w (θ : ℝ) : ℝ := Real.cos ((n : ℝ) * θ)
  let F (t θ : ℝ) : ℝ := Real.exp (t * Real.cos θ) * w θ
  let F' (t θ : ℝ) : ℝ := Real.exp (t * Real.cos θ) * w θ * Real.cos θ
  have hF (t : ℝ) : Continuous (F t) := by dsimp [F, w]; fun_prop
  have hF' (t : ℝ) : Continuous (F' t) := by dsimp [F', w]; fun_prop
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
    (F := F) (F' := F') (x₀ := s) (s := Metric.ball s 1)
    (bound := fun _ : ℝ => Real.exp (|s| + 1))
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF s).intervalIntegrable _ _) ((hF' s).aestronglyMeasurable)
    (Eventually.of_forall fun θ _ t ht => by
      have hball : |t - s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
      have ht_abs : |t| ≤ |s| + 1 := by
        have hh := abs_add_le (t - s) s
        rw [sub_add_cancel] at hh
        linarith
      have htc : t * Real.cos θ ≤ |t| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg t)
      have he := Real.exp_le_exp.mpr (htc.trans ht_abs)
      dsimp only [F', w]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ (Real.exp (|s| + 1) * 1) * 1 :=
          mul_le_mul (mul_le_mul he (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_nonneg _))
            (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ t _ => by
      dsimp only [F, F']
      convert (((hasDerivAt_id' t).mul_const (Real.cos θ)).exp.mul_const (w θ)) using 1
      ring)
  have hdiv := hd.2.div_const Real.pi
  have hfn : (fun t => (∫ θ in (0 : ℝ)..Real.pi, F t θ) / Real.pi) = modifiedBesselI n := rfl
  rw [hfn] at hdiv
  have hval : (∫ θ in (0 : ℝ)..Real.pi, F' s θ) / Real.pi = besselI_deriv n s := by
    cases n with
    | zero =>
      dsimp only [besselI_deriv, modifiedBesselI, F', w]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp
    | succ m =>
      dsimp only [besselI_deriv, modifiedBesselI, F', w]
      have hca : Continuous (fun θ : ℝ => Real.exp (s * Real.cos θ) * Real.cos ((m : ℝ) * θ)) := by
        fun_prop
      have hcb : Continuous (fun θ : ℝ =>
          Real.exp (s * Real.cos θ) * Real.cos (((m + 2 : ℕ) : ℝ) * θ)) := by
        fun_prop
      have htrig :
          (∫ θ in (0 : ℝ)..Real.pi,
            Real.exp (s * Real.cos θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ) =
          ((∫ θ in (0 : ℝ)..Real.pi, Real.exp (s * Real.cos θ) * Real.cos ((m : ℝ) * θ)) +
           (∫ θ in (0 : ℝ)..Real.pi,
             Real.exp (s * Real.cos θ) * Real.cos (((m + 2 : ℕ) : ℝ) * θ))) / 2 := by
        rw [← intervalIntegral.integral_add (hca.intervalIntegrable _ _)
          (hcb.intervalIntegrable _ _), ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h1 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        have h2 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]
        ring
      rw [htrig]
      ring
  rwa [hval] at hdiv

theorem continuous_modifiedBesselI (n : ℕ) : Continuous (modifiedBesselI n) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_modifiedBesselI n s).continuousAt

theorem continuous_besselI_deriv (n : ℕ) : Continuous (besselI_deriv n) := by
  cases n with
  | zero => exact continuous_modifiedBesselI 1
  | succ m =>
    unfold besselI_deriv
    exact ((continuous_modifiedBesselI m).add (continuous_modifiedBesselI (m + 2))).div_const 2

theorem modifiedBesselI_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    modifiedBesselI n 0 = 0 := by
  unfold modifiedBesselI
  have hcongr :
      (∫ θ in (0 : ℝ)..Real.pi, Real.exp ((0 : ℝ) * Real.cos θ) * Real.cos ((n : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) := by
    refine intervalIntegral.integral_congr fun θ _ => by simp
  rw [hcongr]
  have hnr : (n : ℝ) ≠ 0 := by
    have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast hpos.ne'
  rw [intervalIntegral.integral_comp_mul_left _ hnr, _root_.integral_cos]
  simp [Real.sin_nat_mul_pi]

theorem mul_besselI_deriv_succ_eq_sub (m : ℕ) (s : ℝ) :
    s * besselI_deriv (m + 1) s =
      s * modifiedBesselI m s - ((m + 1 : ℕ) : ℝ) * modifiedBesselI (m + 1) s := by
  dsimp only [besselI_deriv]
  linarith [modifiedBesselI_three_term m s]

theorem mul_besselI_deriv_succ_eq_add (m : ℕ) (s : ℝ) :
    s * besselI_deriv (m + 1) s =
      s * modifiedBesselI (m + 2) s + ((m + 1 : ℕ) : ℝ) * modifiedBesselI (m + 1) s := by
  dsimp only [besselI_deriv]
  linarith [modifiedBesselI_three_term m s]

/-- Modified-Bessel Sturm–Liouville ODE `(s I_{m+1}'(s))' = besselSturmDeriv m s` on all of `ℝ`. -/
theorem hasDerivAt_mul_besselI_deriv_succ (m : ℕ) (s : ℝ) :
    HasDerivAt (fun t => t * besselI_deriv (m + 1) t) (besselSturmDeriv m s) s := by
  have hfn : (fun t => t * besselI_deriv (m + 1) t) =
      fun t => t * modifiedBesselI m t - ((m + 1 : ℕ) : ℝ) * modifiedBesselI (m + 1) t :=
    funext (mul_besselI_deriv_succ_eq_sub m)
  rw [hfn]
  have hd1 := (hasDerivAt_id' s).mul (hasDerivAt_modifiedBesselI m s)
  have hd2 := (hasDerivAt_modifiedBesselI (m + 1) s).const_mul ((m + 1 : ℕ) : ℝ)
  have hd := hd1.sub hd2
  have hval : 1 * modifiedBesselI m s + s * besselI_deriv m s -
      ((m + 1 : ℕ) : ℝ) * besselI_deriv (m + 1) s = besselSturmDeriv m s := by
    unfold besselSturmDeriv
    cases m with
    | zero =>
      dsimp only [besselI_deriv]
      push_cast
      ring
    | succ k =>
      rw [mul_besselI_deriv_succ_eq_add k s]
      push_cast
      ring
  rwa [hval] at hd

theorem mul_besselSturmDeriv (m : ℕ) (s : ℝ) :
    s * besselSturmDeriv m s =
      (s ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) * modifiedBesselI (m + 1) s := by
  unfold besselSturmDeriv
  calc
    s * (((m + 1 : ℕ) : ℝ) * modifiedBesselI m s + s * modifiedBesselI (m + 1) s -
        ((m + 1 : ℕ) : ℝ) * besselI_deriv (m + 1) s)
      = ((m + 1 : ℕ) : ℝ) * s * modifiedBesselI m s + s ^ 2 * modifiedBesselI (m + 1) s -
          ((m + 1 : ℕ) : ℝ) * (s * besselI_deriv (m + 1) s) := by ring
    _ = ((m + 1 : ℕ) : ℝ) * s * modifiedBesselI m s + s ^ 2 * modifiedBesselI (m + 1) s -
          ((m + 1 : ℕ) : ℝ) *
            (s * modifiedBesselI m s - ((m + 1 : ℕ) : ℝ) * modifiedBesselI (m + 1) s) := by
          rw [mul_besselI_deriv_succ_eq_sub]
    _ = (s ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) * modifiedBesselI (m + 1) s := by ring

/-- Everywhere-continuous derivative `(s W_{m+1}(s))'` prior to dividing by `s`. -/
noncomputable def besselWronskianScaledDeriv (m : ℕ) (s : ℝ) : ℝ :=
  besselSturmDeriv m s * modifiedBesselI 1 s - modifiedBesselI (m + 1) s * besselSturmDeriv 0 s

theorem continuous_besselWronskianScaledDeriv (m : ℕ) :
    Continuous (besselWronskianScaledDeriv m) := by
  unfold besselWronskianScaledDeriv besselSturmDeriv
  have h1 := continuous_modifiedBesselI m
  have h2 := continuous_modifiedBesselI (m + 1)
  have h3 := continuous_besselI_deriv (m + 1)
  have h4 := continuous_modifiedBesselI 0
  have h5 := continuous_modifiedBesselI 1
  have h6 := continuous_besselI_deriv 1
  fun_prop

theorem hasDerivAt_mul_besselWronskian (m : ℕ) (s : ℝ) :
    HasDerivAt (fun t => t * besselWronskian (m + 1) t)
      (besselWronskianScaledDeriv m s) s := by
  have hfn : (fun t => t * besselWronskian (m + 1) t) =
      fun t => (t * besselI_deriv (m + 1) t) * modifiedBesselI 1 t -
        modifiedBesselI (m + 1) t * (t * besselI_deriv 1 t) := by
    funext t; unfold besselWronskian; ring
  rw [hfn]
  have hd1 := (hasDerivAt_mul_besselI_deriv_succ m s).mul (hasDerivAt_modifiedBesselI 1 s)
  have hd2 := (hasDerivAt_modifiedBesselI (m + 1) s).mul (hasDerivAt_mul_besselI_deriv_succ 0 s)
  convert hd1.sub hd2 using 1
  unfold besselWronskianScaledDeriv
  ring

theorem mul_besselWronskianScaledDeriv (m : ℕ) (s : ℝ) :
    s * besselWronskianScaledDeriv m s =
      (((m + 1 : ℕ) : ℝ) ^ 2 - 1) * modifiedBesselI (m + 1) s * modifiedBesselI 1 s := by
  unfold besselWronskianScaledDeriv
  calc
    s * (besselSturmDeriv m s * modifiedBesselI 1 s -
        modifiedBesselI (m + 1) s * besselSturmDeriv 0 s)
      = (s * besselSturmDeriv m s) * modifiedBesselI 1 s -
          modifiedBesselI (m + 1) s * (s * besselSturmDeriv 0 s) := by ring
    _ = ((s ^ 2 + ((m + 1 : ℕ) : ℝ) ^ 2) * modifiedBesselI (m + 1) s) * modifiedBesselI 1 s -
          modifiedBesselI (m + 1) s * ((s ^ 2 + ((0 + 1 : ℕ) : ℝ) ^ 2) * modifiedBesselI 1 s) := by
          rw [mul_besselSturmDeriv m s, mul_besselSturmDeriv 0 s]
    _ = (((m + 1 : ℕ) : ℝ) ^ 2 - 1) * modifiedBesselI (m + 1) s * modifiedBesselI 1 s := by
          push_cast; ring

theorem besselWronskianScaledDeriv_eq_div (m : ℕ) {s : ℝ} (hs : s ≠ 0) :
    besselWronskianScaledDeriv m s =
      ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) / s) * modifiedBesselI (m + 1) s * modifiedBesselI 1 s := by
  apply mul_left_cancel₀ hs
  rw [mul_besselWronskianScaledDeriv]
  field_simp [hs]

/-- Exact Sturm–Liouville integral formula
`W_n(s) = ((n² - 1) / s) ∫_0^s (I_n(t) I_1(t) / t) dt` for `n ≥ 1`, `s > 0`. -/
theorem besselWronskian_eq_integral {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    besselWronskian n s =
      (((n : ℝ) ^ 2 - 1) / s) *
        ∫ t in (0 : ℝ)..s, modifiedBesselI n t * modifiedBesselI 1 t / t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := s)
    (fun t _ => hasDerivAt_mul_besselWronskian m t)
    ((continuous_besselWronskianScaledDeriv m).intervalIntegrable _ _)
  rw [zero_mul, sub_zero] at hftc
  have hae :
      (∫ t in (0 : ℝ)..s, besselWronskianScaledDeriv m t) =
      (((m + 1 : ℕ) : ℝ) ^ 2 - 1) *
        ∫ t in (0 : ℝ)..s, modifiedBesselI (m + 1) t * modifiedBesselI 1 t / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t hmem
    rw [uIoc_of_le hs.le] at hmem
    have ht_pos : 0 < t := hmem.1
    rw [besselWronskianScaledDeriv_eq_div m ht_pos.ne']
    ring
  apply mul_left_cancel₀ hs.ne'
  rw [← hftc, hae]
  field_simp [hs.ne']

/-- Strict Bessel Wronskian positivity `W_n(s) > 0` for all `n ≥ 2` and `s > 0`. -/
theorem besselWronskian_pos {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < besselWronskian n s := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := s)
    (fun t _ => hasDerivAt_mul_besselWronskian m t)
    ((continuous_besselWronskianScaledDeriv m).intervalIntegrable _ _)
  rw [zero_mul, sub_zero] at hftc
  have hsq_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by
    have hm_ge2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    nlinarith
  have hint_pos : 0 < ∫ t in (0 : ℝ)..s, besselWronskianScaledDeriv m t := by
    apply intervalIntegral.integral_pos hs (continuous_besselWronskianScaledDeriv m).continuousOn
    · intro t ht
      have ht_pos : 0 < t := ht.1
      rw [besselWronskianScaledDeriv_eq_div m ht_pos.ne']
      exact mul_nonneg (mul_nonneg (div_nonneg hsq_pos.le ht_pos.le)
        (modifiedBesselI_pos (m + 1) ht_pos).le) (modifiedBesselI_pos 1 ht_pos).le
    · refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hs2 : 0 < s / 2 := half_pos hs
      rw [besselWronskianScaledDeriv_eq_div m hs2.ne']
      exact mul_pos (mul_pos (div_pos hsq_pos hs2)
        (modifiedBesselI_pos (m + 1) hs2)) (modifiedBesselI_pos 1 hs2)
  rw [hftc] at hint_pos
  exact pos_of_mul_pos_right hint_pos hs.le

theorem hasDerivAt_besselRatio (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => modifiedBesselI n t / modifiedBesselI 1 t)
      (besselWronskian n s / modifiedBesselI 1 s ^ 2) s := by
  have hd := HasDerivAt.div (hasDerivAt_modifiedBesselI n s) (hasDerivAt_modifiedBesselI 1 s)
    (modifiedBesselI_pos 1 hs).ne'
  unfold besselWronskian
  exact hd

/-- Strict derivative positivity `(I_n / I_1)'(s) = W_n(s) / I_1(s)² > 0` for all `n ≥ 2`, `s > 0`. -/
theorem deriv_besselRatio_pos {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < deriv (fun t => modifiedBesselI n t / modifiedBesselI 1 t) s := by
  rw [(hasDerivAt_besselRatio n hs).deriv]
  exact div_pos (besselWronskian_pos hn hs) (sq_pos_of_pos (modifiedBesselI_pos 1 hs))

/-- Exact logarithmic derivative `(log Z₁(s))' = -(1 - I₂(s) / I₁(s))` for `s > 0`, where
`Z₁(s) = wilsonCharacterCoeff 0 s = e^{-s} (2 I₁(s) / s)`. -/
theorem hasDerivAt_log_wilsonCharacterCoeff_zero {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => Real.log (wilsonCharacterCoeff 0 t))
      (-(1 - modifiedBesselI 2 s / modifiedBesselI 1 s)) s := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) * (2 * modifiedBesselI 1 t / t)
  have hg_ev : g =ᶠ[nhds s] wilsonCharacterCoeff 0 := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simpa [g] using (wilsonCharacterCoeff_eq_bessel 0 ht).symm
  have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_id' s).neg.exp
  have hd_num : HasDerivAt (fun t : ℝ => 2 * modifiedBesselI 1 t) (2 * besselI_deriv 1 s) s :=
    (hasDerivAt_modifiedBesselI 1 s).const_mul 2
  have hd_quot : HasDerivAt (fun t : ℝ => 2 * modifiedBesselI 1 t / t)
      ((2 * besselI_deriv 1 s * s - 2 * modifiedBesselI 1 s * 1) / s ^ 2) s :=
    hd_num.div (hasDerivAt_id' s) hs.ne'
  have hnum_simp :
      (2 * besselI_deriv 1 s * s - 2 * modifiedBesselI 1 s * 1) / s ^ 2 =
      2 * modifiedBesselI 2 s / s := by
    have hrec := mul_besselI_deriv_succ_eq_add 0 s
    push_cast at hrec
    have h1 : 2 * besselI_deriv 1 s * s - 2 * modifiedBesselI 1 s * 1 =
        2 * s * modifiedBesselI 2 s := by linarith
    rw [h1]
    field_simp [hs.ne']
  rw [hnum_simp] at hd_quot
  have hd_g : HasDerivAt g
      (-Real.exp (-s) * (2 * modifiedBesselI 1 s / s) +
        Real.exp (-s) * (2 * modifiedBesselI 2 s / s)) s :=
    hd_exp.mul hd_quot
  have hd_Z : HasDerivAt (wilsonCharacterCoeff 0)
      (-Real.exp (-s) * (2 * modifiedBesselI 1 s / s) +
        Real.exp (-s) * (2 * modifiedBesselI 2 s / s)) s :=
    hd_g.congr_of_eventuallyEq hg_ev.symm
  have hZ_pos : 0 < wilsonCharacterCoeff 0 s := wilsonCharacterCoeff_pos 0 hs
  have hd_log := hd_Z.log hZ_pos.ne'
  have hI1_ne : modifiedBesselI 1 s ≠ 0 := (modifiedBesselI_pos 1 hs).ne'
  have hexp_ne : Real.exp (-s) ≠ 0 := (Real.exp_pos (-s)).ne'
  have hval :
      (-Real.exp (-s) * (2 * modifiedBesselI 1 s / s) +
        Real.exp (-s) * (2 * modifiedBesselI 2 s / s)) / wilsonCharacterCoeff 0 s =
      -(1 - modifiedBesselI 2 s / modifiedBesselI 1 s) := by
    rw [wilsonCharacterCoeff_eq_bessel 0 hs]
    push_cast
    field_simp [hs.ne', hI1_ne, hexp_ne]
    ring
  rwa [hval] at hd_log


/-! ## Section 3: Uniformly Convergent Centered Single-Plaquette Character Expansion -/

/-- Wronskian character coefficients `b_m(s) = (m + 1) W_{m+1}(s) / I₁(s)²` (`b₀(s) = 0`) of the
centered single-plaquette density `(u(U) - I₂(s)/I₁(s)) exp(-s(1 - u(U))) / Z₁(s)`. -/
noncomputable def centeredCharacterCoeff (m : ℕ) (s : ℝ) : ℝ :=
  if m = 0 then 0
  else ((m + 1 : ℕ) : ℝ) * besselWronskian (m + 1) s / modifiedBesselI 1 s ^ 2

@[simp] theorem centeredCharacterCoeff_zero (s : ℝ) :
    centeredCharacterCoeff 0 s = 0 := rfl

theorem centeredCharacterCoeff_succ (j : ℕ) (s : ℝ) :
    centeredCharacterCoeff (j + 1) s =
      ((j + 2 : ℕ) : ℝ) * besselWronskian (j + 2) s / modifiedBesselI 1 s ^ 2 := by
  unfold centeredCharacterCoeff
  rw [ite_eq_right_iff.mpr fun h => (Nat.succ_ne_zero j h).elim]

/-- Strict positivity `b_m(s) > 0` for all `m ≥ 1` and `s > 0`. -/
theorem centeredCharacterCoeff_pos {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    0 < centeredCharacterCoeff m s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [centeredCharacterCoeff_succ]
  exact div_pos (mul_pos (by positivity) (besselWronskian_pos (by omega : 2 ≤ j + 2) hs))
    (sq_pos_of_pos (modifiedBesselI_pos 1 hs))

/-- Exact three-term Chebyshev combination identity for `b_{j+1}(s)`. -/
theorem centeredCharacterCoeff_succ_eq_three_term (j : ℕ) {s : ℝ} (hs : 0 < s) :
    centeredCharacterCoeff (j + 1) s =
      (((j + 1 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff j s -
        ((j + 2 : ℕ) : ℝ) * (modifiedBesselI 2 s / modifiedBesselI 1 s) *
          wilsonNormalizedCoeff (j + 1) s +
        (((j + 3 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff (j + 2) s := by
  have hI1_ne : modifiedBesselI 1 s ≠ 0 := (modifiedBesselI_pos 1 hs).ne'
  rw [centeredCharacterCoeff_succ,
    wilsonNormalizedCoeff_eq_besselRatio j hs,
    wilsonNormalizedCoeff_eq_besselRatio (j + 1) hs,
    wilsonNormalizedCoeff_eq_besselRatio (j + 2) hs]
  unfold besselWronskian
  have hd1 : besselI_deriv 1 s = (modifiedBesselI 0 s + modifiedBesselI 2 s) / 2 := rfl
  have hdj : besselI_deriv (j + 2) s =
      (modifiedBesselI (j + 1) s + modifiedBesselI (j + 3) s) / 2 := rfl
  rw [hd1, hdj]
  have hrec0 : s * (modifiedBesselI 0 s - modifiedBesselI 2 s) =
      2 * ((1 : ℕ) : ℝ) * modifiedBesselI 1 s := modifiedBesselI_three_term 0 s
  have hrecj : s * (modifiedBesselI (j + 1) s - modifiedBesselI (j + 3) s) =
      2 * ((j + 2 : ℕ) : ℝ) * modifiedBesselI (j + 2) s := modifiedBesselI_three_term (j + 1) s
  field_simp [hI1_ne]
  apply mul_left_cancel₀ hs.ne'
  apply sub_eq_zero.mp
  calc
    _ = (s * (modifiedBesselI (j + 1) s - modifiedBesselI (j + 3) s)) * modifiedBesselI 1 s -
          ((j + 2 : ℕ) : ℝ) * modifiedBesselI (j + 2) s *
            (s * (modifiedBesselI 0 s - modifiedBesselI 2 s)) := by
        push_cast; ring
    _ = 0 := by
        rw [hrecj, hrec0]
        push_cast; ring

theorem spinCharacter_su2Diag_zero (m : ℕ) :
    spinCharacter m (su2Diag 0) = ((m + 1 : ℕ) : ℝ) := by
  rw [spinCharacter_eq_re_trace_symRepMat, re_trace_symRepMat_su2Diag_eq_sum_cos]
  simp [Finset.sum_const, nsmul_eq_mul]

private theorem halfTrace_mul_spinCharacter_zero
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    halfTrace U * spinCharacter 0 U = spinCharacter 1 U / 2 := by
  unfold spinCharacter
  simp

private theorem halfTrace_mul_spinCharacter_succ (m : ℕ)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    halfTrace U * spinCharacter (m + 1) U =
      (spinCharacter m U + spinCharacter (m + 2) U) / 2 := by
  have hRec :
      Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.U ℝ (m : ℤ) := by
    push_cast
    simp
  have heval := congrArg (Polynomial.eval (halfTrace U)) hRec
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at heval
  unfold spinCharacter
  linarith

/-- Exact finite-`N` partial-sum identity for the centered single-plaquette character expansion. -/
theorem centeredPlaquette_partial_sum_eq {s : ℝ} (hs : 0 < s)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) (N : ℕ) :
    (∑ j ∈ Finset.range N, centeredCharacterCoeff (j + 1) s * spinCharacter (j + 1) U) =
      (halfTrace U - modifiedBesselI 2 s / modifiedBesselI 1 s) *
        (∑ k ∈ Finset.range (N + 1),
          ((k + 1 : ℕ) : ℝ) * wilsonNormalizedCoeff k s * spinCharacter k U) -
        (((N + 1 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff N s * spinCharacter (N + 1) U +
        (((N + 2 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff (N + 1) s * spinCharacter N U := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_zero, Finset.sum_range_one, Nat.zero_add,
      wilsonNormalizedCoeff_eq_besselRatio 0 hs, wilsonNormalizedCoeff_eq_besselRatio 1 hs,
      div_self (modifiedBesselI_pos 1 hs).ne']
    have h0 : spinCharacter 0 U = 1 := by unfold spinCharacter; simp
    have h1 := halfTrace_mul_spinCharacter_zero U
    rw [h0] at h1 ⊢
    push_cast
    linarith
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k =>
        ((k + 1 : ℕ) : ℝ) * wilsonNormalizedCoeff k s * spinCharacter k U) (N + 1),
      centeredCharacterCoeff_succ_eq_three_term N hs]
    have hcheb := halfTrace_mul_spinCharacter_succ N U
    have hmul :
        (halfTrace U - modifiedBesselI 2 s / modifiedBesselI 1 s) *
          (((N + 1 + 1 : ℕ) : ℝ) * wilsonNormalizedCoeff (N + 1) s *
            spinCharacter (N + 1) U) =
        ((N + 2 : ℕ) : ℝ) * wilsonNormalizedCoeff (N + 1) s *
          (halfTrace U * spinCharacter (N + 1) U) -
        ((N + 2 : ℕ) : ℝ) * (modifiedBesselI 2 s / modifiedBesselI 1 s) *
          wilsonNormalizedCoeff (N + 1) s * spinCharacter (N + 1) U := by
      push_cast; ring
    rw [mul_add, hmul, hcheb]
    push_cast
    ring

private theorem summable_sq_mul_wilsonNormalizedCoeff {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * wilsonNormalizedCoeff k s) := by
  have h := (hasSum_wilsonNormalizedCharacterExpansion hs (su2Diag 0)).summable
  simpa only [spinCharacter_su2Diag_zero, sq, mul_assoc, mul_left_comm, mul_comm] using h

theorem tendsto_centeredPlaquette_partial {s : ℝ} (hs : 0 < s)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    Tendsto
      (fun N : ℕ =>
        ∑ j ∈ Finset.range N, centeredCharacterCoeff (j + 1) s * spinCharacter (j + 1) U)
      atTop
      (nhds ((halfTrace U - modifiedBesselI 2 s / modifiedBesselI 1 s) *
        (wilsonPlaquetteKernel s U / wilsonCharacterCoeff 0 s))) := by
  have hfn :
      (fun N : ℕ =>
        ∑ j ∈ Finset.range N, centeredCharacterCoeff (j + 1) s * spinCharacter (j + 1) U) =
      fun N : ℕ =>
        (halfTrace U - modifiedBesselI 2 s / modifiedBesselI 1 s) *
          (∑ k ∈ Finset.range (N + 1),
            ((k + 1 : ℕ) : ℝ) * wilsonNormalizedCoeff k s * spinCharacter k U) -
          (((N + 1 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff N s * spinCharacter (N + 1) U +
          (((N + 2 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff (N + 1) s * spinCharacter N U :=
    funext (centeredPlaquette_partial_sum_eq hs U)
  rw [hfn]
  have hmain :
      Tendsto
        (fun N : ℕ =>
          ∑ k ∈ Finset.range (N + 1),
            ((k + 1 : ℕ) : ℝ) * wilsonNormalizedCoeff k s * spinCharacter k U)
        atTop
        (nhds (wilsonPlaquetteKernel s U / wilsonCharacterCoeff 0 s)) :=
    ((hasSum_wilsonNormalizedCharacterExpansion hs.le U).tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hmaj := (summable_sq_mul_wilsonNormalizedCoeff hs.le).tendsto_atTop_zero
  have hb1 :
      Tendsto
        (fun N : ℕ =>
          (((N + 1 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff N s * spinCharacter (N + 1) U)
        atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_) hmaj
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hcoeff_nn : 0 ≤ wilsonNormalizedCoeff N s := by
      rw [wilsonNormalizedCoeff_eq_besselRatio N hs]
      exact div_nonneg (modifiedBesselI_pos (N + 1) hs).le (modifiedBesselI_pos 1 hs).le
    rw [abs_of_nonneg (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ) / 2), abs_of_nonneg hcoeff_nn]
    calc
      (((N + 1 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff N s * |spinCharacter (N + 1) U|
        ≤ (((N + 1 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff N s * ((N + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (abs_spinCharacter_le (N + 1) U)
            (mul_nonneg (by positivity) hcoeff_nn)
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * wilsonNormalizedCoeff N s := by
          have hpoly : (((N + 1 : ℕ) : ℝ) / 2) * ((N + 2 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
          nlinarith
  have hb2 :
      Tendsto
        (fun N : ℕ =>
          (((N + 2 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff (N + 1) s * spinCharacter N U)
        atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_) (hmaj.comp (tendsto_add_atTop_nat 1))
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hcoeff_nn : 0 ≤ wilsonNormalizedCoeff (N + 1) s := by
      rw [wilsonNormalizedCoeff_eq_besselRatio (N + 1) hs]
      exact div_nonneg (modifiedBesselI_pos (N + 2) hs).le (modifiedBesselI_pos 1 hs).le
    rw [abs_of_nonneg (by positivity : 0 ≤ ((N + 2 : ℕ) : ℝ) / 2), abs_of_nonneg hcoeff_nn]
    calc
      (((N + 2 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff (N + 1) s * |spinCharacter N U|
        ≤ (((N + 2 : ℕ) : ℝ) / 2) * wilsonNormalizedCoeff (N + 1) s * ((N + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (abs_spinCharacter_le N U)
            (mul_nonneg (by positivity) hcoeff_nn)
      _ ≤ ((N + 1 + 1 : ℕ) : ℝ) ^ 2 * wilsonNormalizedCoeff (N + 1) s := by
          have hpoly :
              (((N + 2 : ℕ) : ℝ) / 2) * ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
          nlinarith
  simpa using ((hmain.const_mul (halfTrace U - modifiedBesselI 2 s / modifiedBesselI 1 s)).sub hb1).add hb2

/-- Absolute uniform character majorant `∑_{j ≥ 0} (j + 2) b_{j+1}(s) < ∞` on `SU(2)`. -/
theorem summable_centeredCharacterMajorant {s : ℝ} (hs : 0 < s) :
    Summable (fun j : ℕ => centeredCharacterCoeff (j + 1) s * ((j + 2 : ℕ) : ℝ)) := by
  have hlim := tendsto_centeredPlaquette_partial hs (su2Diag 0)
  simp only [spinCharacter_su2Diag_zero] at hlim
  exact summable_of_sum_range_le
    (c := (halfTrace (su2Diag 0) - modifiedBesselI 2 s / modifiedBesselI 1 s) *
      (wilsonPlaquetteKernel s (su2Diag 0) / wilsonCharacterCoeff 0 s))
    (fun j => mul_nonneg (centeredCharacterCoeff_pos (Nat.succ_le_succ (Nat.zero_le j)) hs).le
      (by positivity))
    (fun N => ge_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun M hNM =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun j _ _ =>
        mul_nonneg (centeredCharacterCoeff_pos (Nat.succ_le_succ (Nat.zero_le j)) hs).le
          (by positivity)⟩))

/-- Pointwise absolutely convergent centered single-plaquette character expansion
`(u(U) - I₂(s)/I₁(s)) e^{-s(1 - u(U))} / Z₁(s) = ∑_{j ≥ 0} b_{j+1}(s) χ_{j+1}(U)` with `b_{j+1}(s) > 0`. -/
theorem hasSum_centeredPlaquetteCharacterExpansion {s : ℝ} (hs : 0 < s)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    HasSum
      (fun j : ℕ => centeredCharacterCoeff (j + 1) s * spinCharacter (j + 1) U)
      ((halfTrace U - modifiedBesselI 2 s / modifiedBesselI 1 s) *
        (wilsonPlaquetteKernel s U / wilsonCharacterCoeff 0 s)) := by
  have hsumm : Summable (fun j : ℕ => centeredCharacterCoeff (j + 1) s * spinCharacter (j + 1) U) := by
    refine Summable.of_norm_bounded (summable_centeredCharacterMajorant hs) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (centeredCharacterCoeff_pos (Nat.succ_le_succ (Nat.zero_le j)) hs)]
    exact mul_le_mul_of_nonneg_left (abs_spinCharacter_le (j + 1) U)
      (centeredCharacterCoeff_pos (Nat.succ_le_succ (Nat.zero_le j)) hs).le
  have heq :
      (∑' j : ℕ, centeredCharacterCoeff (j + 1) s * spinCharacter (j + 1) U) =
        (halfTrace U - modifiedBesselI 2 s / modifiedBesselI 1 s) *
          (wilsonPlaquetteKernel s U / wilsonCharacterCoeff 0 s) :=
    tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat (tendsto_centeredPlaquette_partial hs U)
  exact heq ▸ hsumm.hasSum


/-! ## Section 4: Plane-Anisotropic Link Reflection Positivity Cone and Theorem A
(`⟨u_{p₀}⟩_{c, Λ} ≥ I₂(s) / I₁(s)`) -/

/-- The `6` positively oriented coordinate planes `{ (μ, ν) ∈ Fin 4 × Fin 4 // μ < ν }`. -/
abbrev OrientedPlane4D := { q : Fin 4 × Fin 4 // q.1 < q.2 }

/-- Coordinate plane of an oriented 4D plaquette `p`. -/
def plaqPlane {L : Fin 4 → ℕ} (p : Plaquette4D L) : OrientedPlane4D :=
  ⟨p.1.2, p.2⟩

/-- Canonical oriented coordinate plane built from any two distinct axes `μ ≠ ν`. -/
def mkOrientedPlane4D {μ ν : Fin 4} (hne : μ ≠ ν) : OrientedPlane4D :=
  ⟨(min μ ν, max μ ν), min_lt_max.mpr hne⟩

/-- Plane-anisotropic 4D `SU(2)` Wilson action `S_c(U) = ∑_p c(plane(p)) (1 - u_p)`. -/
noncomputable def planeAnisoAction {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) : ℝ :=
  ∑ p : Plaquette4D L, c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy U p))

/-- Plane-anisotropic 4D `SU(2)` Boltzmann weight `exp(-S_c(U))`. -/
noncomputable def planeAnisoWeight {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) : ℝ :=
  Real.exp (-planeAnisoAction c U)

/-- Plane-anisotropic 4D `SU(2)` partition function `Z_c(Λ) = ∫ exp(-S_c(U)) dμ_Haar(U)`. -/
noncomputable def planeAnisoPartition (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ) : ℝ :=
  ∫ U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L,
    planeAnisoWeight c U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L)

/-- Plane-anisotropic 4D `SU(2)` Gibbs expectation `⟨F⟩_{c, Λ}`. -/
noncomputable def planeAnisoExpectation {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ)
    (F : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ) : ℝ :=
  (∫ U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L,
    planeAnisoWeight c U * F U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L)) /
    planeAnisoPartition L c

/-- Multi-plane tilted coupling `c_{S, s, β}(P) = s` for `P ∈ S` and `β` for `P ∉ S`. -/
def anisoMultiPlaneCoupling (S : Finset OrientedPlane4D) (s β : ℝ) : OrientedPlane4D → ℝ :=
  fun P => if P ∈ S then s else β

/-- Single-plane tilted coupling `c_{P₀, s, β}(P) = s` on `P₀` and `β` on the remaining `5` planes. -/
def anisoOnePlaneCoupling (P₀ : OrientedPlane4D) (s β : ℝ) : OrientedPlane4D → ℝ :=
  anisoMultiPlaneCoupling {P₀} s β

@[simp] theorem anisoMultiPlaneCoupling_self (S : Finset OrientedPlane4D) (β : ℝ) :
    anisoMultiPlaneCoupling S β β = fun _ => β := by
  funext P; unfold anisoMultiPlaneCoupling; split_ifs <;> rfl

@[simp] theorem anisoOnePlaneCoupling_self (P₀ : OrientedPlane4D) (β : ℝ) :
    anisoOnePlaneCoupling P₀ β β = fun _ => β :=
  anisoMultiPlaneCoupling_self {P₀} β

@[simp] theorem anisoOnePlaneCoupling_apply_self (P₀ : OrientedPlane4D) (s β : ℝ) :
    anisoOnePlaneCoupling P₀ s β P₀ = s := by
  simp [anisoOnePlaneCoupling, anisoMultiPlaneCoupling]

theorem planeAnisoAction_const_eq_wilsonAction {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) :
    planeAnisoAction (fun _ => β) U =
      TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β U := by
  unfold planeAnisoAction TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction halfTrace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by push_cast; ring

theorem planeAnisoWeight_const_eq_boltzmannWeight {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) :
    planeAnisoWeight (fun _ => β) U =
      TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight β U := by
  unfold planeAnisoWeight TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight
  rw [planeAnisoAction_const_eq_wilsonAction]

theorem planeAnisoPartition_const_eq_partitionFunction (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    planeAnisoPartition L (fun _ => β) =
      TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
  unfold planeAnisoPartition TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction
  simp_rw [planeAnisoWeight_const_eq_boltzmannWeight]

theorem planeAnisoExpectation_const_eq_wilsonExpectation {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ) :
    planeAnisoExpectation (fun _ => β) F =
      TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation 2 L β F := by
  unfold planeAnisoExpectation TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation
  rw [planeAnisoPartition_const_eq_partitionFunction]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [planeAnisoWeight_const_eq_boltzmannWeight, mul_comm]

theorem continuous_plaqHalfTrace {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    Continuous (fun U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L =>
      halfTrace (plaquetteHolonomy U p)) :=
  continuous_halfTrace.comp (continuous_plaquetteHolonomy p)

theorem continuous_planeAnisoAction {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ) :
    Continuous (planeAnisoAction (L := L) c) := by
  unfold planeAnisoAction
  refine continuous_finsetSum _ fun p _ => ?_
  exact continuous_const.mul (continuous_const.sub (continuous_plaqHalfTrace p))

theorem continuous_planeAnisoWeight {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ) :
    Continuous (planeAnisoWeight (L := L) c) :=
  Real.continuous_exp.comp (continuous_planeAnisoAction c).neg

theorem planeAnisoPartition_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ) :
    0 < planeAnisoPartition L c := by
  unfold planeAnisoPartition
  exact (continuous_planeAnisoWeight c).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _)
    (fun U => (Real.exp_pos _).le)
    (Real.exp_pos (-planeAnisoAction c (fun _ => 1))).ne'

theorem halfTrace_plaquetteHolonomy_gaugeTransform {L : Fin 4 → ℕ}
    (g : Site4D L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) (p : Plaquette4D L) :
    halfTrace (plaquetteHolonomy (TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g U) p) =
      halfTrace (plaquetteHolonomy U p) := by
  unfold halfTrace
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem planeAnisoAction_translateConfig {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ)
    (a : Site4D L) (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) :
    planeAnisoAction c (translateConfig a U) = planeAnisoAction c U := by
  unfold planeAnisoAction
  simp_rw [plaquetteHolonomy_translateConfig]
  exact Fintype.sum_equiv (translatePlaquetteEquiv a)
    (fun p => c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy U (translatePlaquetteEquiv a p))))
    (fun q => c (plaqPlane q) * (1 - halfTrace (plaquetteHolonomy U q)))
    (fun p => by
      have hpl : plaqPlane (translatePlaquetteEquiv a p) = plaqPlane p := by
        rcases p with ⟨⟨x, μ, ν⟩, hlt⟩; rfl
      rw [hpl])

theorem planeAnisoExpectation_translateConfig {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ) (a : Site4D L)
    {F : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ} (hF : Continuous F) :
    planeAnisoExpectation c (fun U => F (translateConfig a U)) =
      planeAnisoExpectation c F := by
  have hmp := measurePreserving_translateConfig (N := 2) (L := L) a
  let G : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ :=
    fun U => planeAnisoWeight c U * F U
  have hG_cont : Continuous G := (continuous_planeAnisoWeight c).mul hF
  have hrew : (fun U => planeAnisoWeight c U * F (translateConfig a U)) =
      fun U => G (translateConfig a U) := by
    funext U
    dsimp only [G, planeAnisoWeight]
    rw [planeAnisoAction_translateConfig]
  unfold planeAnisoExpectation
  apply congrArg (· / planeAnisoPartition L c)
  rw [hrew, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hG_cont.aestronglyMeasurable,
    hmp.map_eq]

theorem planeAnisoAction_pullSpacetimePerm (σ : Equiv.Perm (Fin 4))
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (c : OrientedPlane4D → ℝ)
    (U' : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 (spacetimePermDim σ L)) :
    planeAnisoAction c (pullSpacetimePerm 2 σ L U') =
      planeAnisoAction (fun P' => c ((permOrientedPair4D σ).symm P')) U' := by
  unfold planeAnisoAction
  have hpt : ∀ p : Plaquette4D L,
      halfTrace (plaquetteHolonomy (pullSpacetimePerm 2 σ L U') p) =
        halfTrace (plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L p)) := by
    intro p
    unfold halfTrace
    rw [plaquetteHolonomy_pullSpacetimePerm_re_trace]
  simp_rw [hpt]
  exact Fintype.sum_equiv (spacetimePlaquetteEquiv σ L)
    (fun p => c (plaqPlane p) *
      (1 - halfTrace (plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L p))))
    (fun q => c ((permOrientedPair4D σ).symm (plaqPlane q)) *
      (1 - halfTrace (plaquetteHolonomy U' q)))
    (fun p => by
      have hpl : (permOrientedPair4D σ).symm (plaqPlane (spacetimePlaquetteEquiv σ L p)) =
          plaqPlane p := (permOrientedPair4D σ).left_inv (plaqPlane p)
      rw [hpl])

theorem planeAnisoPartition_spacetimePerm (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (c : OrientedPlane4D → ℝ) :
    planeAnisoPartition L c =
      planeAnisoPartition (spacetimePermDim σ L)
        (fun P' => c ((permOrientedPair4D σ).symm P')) := by
  have hmp : MeasurePreserving (pullSpacetimePerm 2 σ L)
      (TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 (spacetimePermDim σ L))
      (TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) :=
    measurePreserving_piCongrLeft
      (fun _ : Link4D L => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
      (spacetimePermLinkEquiv σ L).symm
  unfold planeAnisoPartition
  rw [← hmp.integral_comp' (planeAnisoWeight c)]
  refine integral_congr_ae (Eventually.of_forall fun U' => ?_)
  dsimp only [Function.comp_apply, planeAnisoWeight]
  rw [planeAnisoAction_pullSpacetimePerm]

theorem planeAnisoExpectation_pullSpacetimePerm (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (c : OrientedPlane4D → ℝ)
    (F : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ) :
    planeAnisoExpectation (L := spacetimePermDim σ L)
        (fun P' => c ((permOrientedPair4D σ).symm P'))
        (fun U' => F (pullSpacetimePerm 2 σ L U')) =
      planeAnisoExpectation c F := by
  have hmp : MeasurePreserving (pullSpacetimePerm 2 σ L)
      (TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 (spacetimePermDim σ L))
      (TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) :=
    measurePreserving_piCongrLeft
      (fun _ : Link4D L => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
      (spacetimePermLinkEquiv σ L).symm
  unfold planeAnisoExpectation
  rw [planeAnisoPartition_spacetimePerm σ L c]
  congr 1
  rw [← hmp.integral_comp' (fun U => planeAnisoWeight c U * F U)]
  refine integral_congr_ae (Eventually.of_forall fun U' => ?_)
  dsimp only [Function.comp_apply, planeAnisoWeight]
  rw [planeAnisoAction_pullSpacetimePerm]

private theorem real_linkReflect_integral_eq_pairIntegral
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {G : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ} (hG_cont : Continuous G)
    (hG_gauge : ∀ (g : Site4D L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
      (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L),
      G (TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g U) = G U) :
    (∫ U, G U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L)) =
      ∫ q : (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
            (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2),
        G (pairLinkCfg heven hM2 q.1 q.2)
        ∂((Measure.pi fun _ : LinkPosSub M L => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2).prod
          (Measure.pi fun _ : LinkPosSub M L => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)) := by
  let μP : Measure (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    Measure.pi fun _ => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2
  let μC : Measure (CrossingSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    Measure.pi fun _ => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2
  let μNC : Measure (NonCrossingSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    Measure.pi fun _ => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2
  let μN : Measure (LinkNegSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    Measure.pi fun _ => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Link4D L => TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) (IsCrossingLink M)
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : NonCrossingSub M L => TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
    (IsPosNonCrossing M)
  have hmp1 : MeasurePreserving e1
      (TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) (μC.prod μNC) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D L => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
      (IsCrossingLink M)
  have hmp2 : MeasurePreserving e2 μNC (μP.prod μN) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun _ : NonCrossingSub M L => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2)
      (IsPosNonCrossing M)
  have he1_cont : Continuous (fun q :
      (CrossingSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
      (NonCrossingSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) => e1.symm q) := by
    refine continuous_pi fun e => ?_
    by_cases hC : IsCrossingLink M e
    · have hfn : (fun q : (CrossingSub M L → _) × (NonCrossingSub M L → _) => e1.symm q e) =
          fun q => q.1 ⟨e, hC⟩ :=
        funext fun q => MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
          (fun _ : Link4D L => TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
          (IsCrossingLink M) q hC
      rw [hfn]; exact (continuous_apply _).comp continuous_fst
    · have hfn : (fun q : (CrossingSub M L → _) × (NonCrossingSub M L → _) => e1.symm q e) =
          fun q => q.2 ⟨e, hC⟩ :=
        funext fun q => MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
          (fun _ : Link4D L => TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
          (IsCrossingLink M) q hC
      rw [hfn]; exact (continuous_apply _).comp continuous_snd
  have hG1_int : Integrable (fun p => G (e1.symm p)) (μC.prod μNC) :=
    (hG_cont.comp he1_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hmp1.symm.integral_comp' G, integral_prod _ hG1_int]
  have hfiber_const : ∀ uC : CrossingSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2,
      (∫ uNC, G (e1.symm (uC, uNC)) ∂μNC) =
        ∫ q, G (pairLinkCfg heven hM2 q.1 q.2) ∂(μP.prod μP) := by
    intro uC
    rw [← hmp2.symm.integral_comp' (fun uNC => G (e1.symm (uC, uNC)))]
    change (∫ r : (LinkPosSub M L → _) × (LinkNegSub M L → _),
      G (assembleLinkCfg uC r.1 r.2) ∂(μP.prod μN)) = _
    let gC := crossingGauge heven hM2 uC
    let eqP := leftRightMulPiEquiv
      (fun ep : LinkPosSub M L => gC ep.1.1.1)
      (fun ep : LinkPosSub M L => (gC (shiftSite ep.1.1.1 ep.1.1.2))⁻¹)
    let eqN := leftRightMulPiEquiv
      (fun en : LinkNegSub M L => gC en.1.1.1)
      (fun en : LinkNegSub M L => (gC (shiftSite en.1.1.1 en.1.1.2))⁻¹)
    have hpt_gauge : ∀ r : (LinkPosSub M L → _) × (LinkNegSub M L → _),
        G (assembleLinkCfg uC r.1 r.2) =
          G (assembleLinkCfg (fun _ => 1) (eqP r.1) (eqN r.2)) := by
      intro r
      rw [← hG_gauge gC (assembleLinkCfg uC r.1 r.2), gaugeTransform_crossingGauge_eq]
      rfl
    simp_rw [hpt_gauge]
    let eqProd1 := MeasurableEquiv.prodCongr eqP eqN
    have hmp_prod1 : MeasurePreserving eqProd1 (μP.prod μN) (μP.prod μN) :=
      (measurePreserving_leftRightMulPiEquiv _ _).prod
        (measurePreserving_leftRightMulPiEquiv _ _)
    change (∫ r, G (assembleLinkCfg (fun _ => 1) (eqProd1 r).1 (eqProd1 r).2) ∂(μP.prod μN)) = _
    rw [hmp_prod1.integral_comp' (fun s => G (assembleLinkCfg (fun _ => 1) s.1 s.2))]
    let eqProd2 := MeasurableEquiv.prodCongr
      (MeasurableEquiv.refl (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2))
      (posToNegLinkMeasurableEquiv 2 heven hM2)
    have hmp_prod2 : MeasurePreserving eqProd2 (μP.prod μP) (μP.prod μN) :=
      (MeasurePreserving.id μP).prod (measurePreserving_posToNegLink 2 heven hM2)
    rw [← hmp_prod2.integral_comp' (fun s => G (assembleLinkCfg (fun _ => 1) s.1 s.2))]
    rfl
  simp_rw [hfiber_const, integral_const]
  have hμC1 : μC.real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [hμC1, one_smul]

private def IsAnisoLinkNegPlaquette (M : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  ¬IsCrossingPlaquette M p ∧ ¬IsLinkPosPlaquette M p

private instance instDecidablePredIsAnisoLinkNegPlaquette (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsAnisoLinkNegPlaquette M (L := L)) := by
  intro p; unfold IsAnisoLinkNegPlaquette; infer_instance

private theorem not_isCrossing_of_isLinkPos (M : ℕ) {L : Fin 4 → ℕ}
    {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) : ¬IsCrossingPlaquette M p := by
  rintro ⟨hμ, ht⟩
  unfold IsLinkPosPlaquette at hp
  simp only [hμ, ↓reduceIte] at hp
  omega

private theorem isLinkPosPlaquette_links {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) :
    IsLinkPosHalf M (p.1.1, p.1.2.1) ∧
    IsLinkPosHalf M (shiftSite p.1.1 p.1.2.1, p.1.2.2) ∧
    IsLinkPosHalf M (shiftSite p.1.1 p.1.2.2, p.1.2.1) ∧
    IsLinkPosHalf M (p.1.1, p.1.2.2) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  unfold IsLinkPosPlaquette at hp
  dsimp only at hp ⊢
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte] at hp
    have hx_eq : ((x 0).val : ZMod (L 0)) = x 0 := ZMod.natCast_zmod_val (x 0)
    have hs0_val : ((shiftSite x 0) 0).val = (x 0).val + 1 := by
      have hcast : (shiftSite x 0) 0 = (((x 0).val + 1 : ℕ) : ZMod (L 0)) := by
        simp only [shiftSite, Function.update_self, Nat.cast_add, Nat.cast_one]
        rw [hx_eq]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    have hsν_val : ((shiftSite x ν) 0).val = (x 0).val := by
      simp [shiftSite, Function.update_of_ne (Ne.symm hν)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold IsLinkPosHalf; simp only [↓reduceIte]; exact hp
    · unfold IsLinkPosHalf; simp only [hν, ↓reduceIte, hs0_val]; omega
    · unfold IsLinkPosHalf; simp only [↓reduceIte, hsν_val]; exact hp
    · unfold IsLinkPosHalf; simp only [hν, ↓reduceIte]; omega
  · simp only [hμ, ↓reduceIte] at hp
    have hsμ_val : ((shiftSite x μ) 0).val = (x 0).val := by
      simp [shiftSite, Function.update_of_ne (Ne.symm hμ)]
    have hsν_val : ((shiftSite x ν) 0).val = (x 0).val := by
      simp [shiftSite, Function.update_of_ne (Ne.symm hν)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold IsLinkPosHalf; simp only [hμ, ↓reduceIte]; exact hp
    · unfold IsLinkPosHalf; simp only [hν, ↓reduceIte, hsμ_val]; exact hp
    · unfold IsLinkPosHalf; simp only [hμ, ↓reduceIte, hsν_val]; exact hp
    · unfold IsLinkPosHalf; simp only [hν, ↓reduceIte]; exact hp

private theorem isAnisoLinkNegPlaquette_iff_reflect_pos {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (p : Plaquette4D L) :
    IsAnisoLinkNegPlaquette M p ↔ IsLinkPosPlaquette M (linkReflectPlaquette p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hltL : (x 0).val < L 0 := ZMod.val_lt (x 0)
  by_cases hμ : μ = 0
  · subst hμ
    simp only [IsAnisoLinkNegPlaquette, IsCrossingPlaquette, IsLinkPosPlaquette,
      linkReflectPlaquette_apply, ↓reduceIte, true_and, siteReflect, Function.update_self]
    by_cases h0 : (x 0).val = 0
    · have hx0 : x 0 = 0 := by rw [← ZMod.natCast_zmod_val (x 0), h0, Nat.cast_zero]
      simp [hx0]
    · rw [zmod_val_neg_of_pos (by omega)]
      omega
  · simp only [IsAnisoLinkNegPlaquette, IsCrossingPlaquette, IsLinkPosPlaquette,
      linkReflectPlaquette_apply, hμ, ↓reduceIte, false_and, not_false_eq_true, true_and,
      linkReflectSite_time_val (by omega : 2 ≤ L 0)]
    split_ifs with h0 h1 <;> omega

private theorem plaquetteHolonomy_pairLinkCfg_pos {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uP vP : LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
    {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) :
    plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) p =
      plaquetteHolonomy (pairLinkCfg heven hM2 uP (fun _ => 1)) p := by
  have hb := isLinkPosPlaquette_links heven hM2 hp
  unfold plaquetteHolonomy
  rw [pairLinkCfg_pos heven hM2 uP vP hb.1,
    pairLinkCfg_pos heven hM2 uP vP hb.2.1,
    pairLinkCfg_pos heven hM2 uP vP hb.2.2.1,
    pairLinkCfg_pos heven hM2 uP vP hb.2.2.2,
    pairLinkCfg_pos heven hM2 uP (fun _ => 1) hb.1,
    pairLinkCfg_pos heven hM2 uP (fun _ => 1) hb.2.1,
    pairLinkCfg_pos heven hM2 uP (fun _ => 1) hb.2.2.1,
    pairLinkCfg_pos heven hM2 uP (fun _ => 1) hb.2.2.2]

private theorem plaqPlane_linkReflectPlaquette {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    plaqPlane (linkReflectPlaquette p) = plaqPlane p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = 0
  · subst hμ; simp [linkReflectPlaquette_apply, plaqPlane]
  · simp [linkReflectPlaquette_apply, hμ, plaqPlane]

private noncomputable def anisoActionLinkPos {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (c : OrientedPlane4D → ℝ)
    (uP : LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkPosPlaquette M),
    c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy (pairLinkCfg heven hM2 uP (fun _ => 1)) p))

private theorem continuous_anisoActionLinkPos {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (c : OrientedPlane4D → ℝ) :
    Continuous (anisoActionLinkPos heven hM2 c) := by
  unfold anisoActionLinkPos
  refine continuous_finsetSum _ fun p _ => ?_
  exact continuous_const.mul (continuous_const.sub
    ((continuous_plaqHalfTrace p).comp (continuous_pairLinkCfg_one (N := 2) heven hM2)))

private noncomputable def restCrossEntryFn {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (c : OrientedPlane4D → ℝ) (pc₀ : CrossingPlaqSub M L)
    (α : CrossEntryIdx 2 M L)
    (uP : LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) : ℝ :=
  if α.1 = pc₀ then 0
  else Real.sqrt (c (plaqPlane α.1.1) / 2) * crossEntryFn heven hM2 α uP

private theorem continuous_restCrossEntryFn {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (c : OrientedPlane4D → ℝ) (pc₀ : CrossingPlaqSub M L)
    (α : CrossEntryIdx 2 M L) :
    Continuous (restCrossEntryFn heven hM2 c pc₀ α) := by
  unfold restCrossEntryFn
  by_cases h : α.1 = pc₀
  · simp only [h, ↓reduceIte]; exact continuous_const
  · simp only [h, ↓reduceIte]; exact continuous_const.mul (continuous_crossEntryFn heven hM2 α)

private noncomputable def restCrossSum {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (c : OrientedPlane4D → ℝ) (pc₀ : CrossingPlaqSub M L)
    (uP vP : LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) : ℝ :=
  ∑ α : CrossEntryIdx 2 M L,
    restCrossEntryFn heven hM2 c pc₀ α uP * restCrossEntryFn heven hM2 c pc₀ α vP

private theorem continuous_restCrossSum {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (c : OrientedPlane4D → ℝ) (pc₀ : CrossingPlaqSub M L) :
    Continuous (fun q :
      (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
      (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) =>
      restCrossSum heven hM2 c pc₀ q.1 q.2) := by
  unfold restCrossSum
  refine continuous_finsetSum _ fun α _ => ?_
  exact ((continuous_restCrossEntryFn heven hM2 c pc₀ α).comp continuous_fst).mul
    ((continuous_restCrossEntryFn heven hM2 c pc₀ α).comp continuous_snd)

private theorem planeAnisoAction_erase_pairLinkCfg_split
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (c : OrientedPlane4D → ℝ) (hc : ∀ P, 0 ≤ c P)
    (pc₀ : CrossingPlaqSub M L)
    (uP vP : LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    (∑ p ∈ Finset.univ.erase pc₀.1,
      c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) p))) =
    anisoActionLinkPos heven hM2 c uP + anisoActionLinkPos heven hM2 c vP +
      (∑ pc : CrossingPlaqSub M L, if pc = pc₀ then 0 else c (plaqPlane pc.1)) -
      restCrossSum heven hM2 c pc₀ uP vP := by
  let U := pairLinkCfg heven hM2 uP vP
  let g : Plaquette4D L → ℝ :=
    fun p => c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy U p))
  have hpart1 :
      (∑ p ∈ Finset.univ.erase pc₀.1, g p) =
        (∑ p ∈ (Finset.univ.erase pc₀.1).filter (IsCrossingPlaquette M), g p) +
        (∑ p ∈ (Finset.univ.erase pc₀.1).filter (fun p => ¬IsCrossingPlaquette M p), g p) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase pc₀.1) (IsCrossingPlaquette M) g).symm
  have hnotC_eq :
      (Finset.univ.erase pc₀.1).filter (fun p => ¬IsCrossingPlaquette M p) =
      (Finset.univ : Finset (Plaquette4D L)).filter (fun p => ¬IsCrossingPlaquette M p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => h (heq ▸ pc₀.2), h⟩⟩
  have hpart2 :
      (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => ¬IsCrossingPlaquette M p), g p) =
        (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkPosPlaquette M), g p) +
        (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsAnisoLinkNegPlaquette M), g p) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Plaquette4D L)).filter (fun p => ¬IsCrossingPlaquette M p))
      (IsLinkPosPlaquette M) g).symm
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have hf1 : (Finset.univ : Finset (Plaquette4D L)).filter
        (fun p => ¬IsCrossingPlaquette M p ∧ IsLinkPosPlaquette M p) =
        (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkPosPlaquette M) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨not_isCrossing_of_isLinkPos M h, h⟩⟩
    rw [hf1] at hsplit
    exact hsplit
  have hpos_eq :
      (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkPosPlaquette M), g p) =
        anisoActionLinkPos heven hM2 c uP := by
    unfold anisoActionLinkPos
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only [g, U]
    rw [plaquetteHolonomy_pairLinkCfg_pos heven hM2 uP vP (Finset.mem_filter.mp hp).2]
  have hneg_eq :
      (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsAnisoLinkNegPlaquette M), g p) =
        anisoActionLinkPos heven hM2 c vP := by
    unfold anisoActionLinkPos
    refine Finset.sum_bij (fun p _ => linkReflectPlaquette p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (isAnisoLinkNegPlaquette_iff_reflect_pos heven hM2 p).mp hp.2⟩
    · intro p₁ _ p₂ _ heq
      have h := congrArg linkReflectPlaquette heq
      rwa [linkReflectPlaquette_involutive, linkReflectPlaquette_involutive] at h
    · intro q hq
      refine ⟨linkReflectPlaquette q, ?_, linkReflectPlaquette_involutive q⟩
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [isAnisoLinkNegPlaquette_iff_reflect_pos heven hM2, linkReflectPlaquette_involutive]
      exact hq.2
    · intro p hp
      have hpos_rp : IsLinkPosPlaquette M (linkReflectPlaquette p) :=
        (isAnisoLinkNegPlaquette_iff_reflect_pos heven hM2 p).mp (Finset.mem_filter.mp hp).2
      have htr : halfTrace (plaquetteHolonomy U p) =
          halfTrace (plaquetteHolonomy (pairLinkCfg heven hM2 vP uP) (linkReflectPlaquette p)) := by
        unfold halfTrace
        have h1 := plaquetteHolonomy_linkReflectConfig_re_trace (pairLinkCfg heven hM2 vP uP) p
        rw [linkReflectConfig_pairLinkCfg] at h1
        exact congrArg (· / 2) h1
      dsimp only [g]
      rw [plaqPlane_linkReflectPlaquette, htr,
        plaquetteHolonomy_pairLinkCfg_pos heven hM2 vP uP hpos_rp]
  have hcross_eq :
      (∑ p ∈ (Finset.univ.erase pc₀.1).filter (IsCrossingPlaquette M), g p) =
        (∑ pc : CrossingPlaqSub M L, if pc = pc₀ then 0 else c (plaqPlane pc.1)) -
          restCrossSum heven hM2 c pc₀ uP vP := by
    have hsub :
        (∑ p ∈ (Finset.univ.erase pc₀.1).filter (IsCrossingPlaquette M), g p) =
          ∑ pc : CrossingPlaqSub M L, if pc = pc₀ then 0 else g pc.1 := by
      have hall :
          (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsCrossingPlaquette M),
            if p = pc₀.1 then (0 : ℝ) else g p) =
          ∑ pc : CrossingPlaqSub M L, if pc = pc₀ then 0 else g pc.1 := by
        refine (Finset.sum_bij (fun (pc : CrossingPlaqSub M L) _ => pc.1)
          (fun pc _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, pc.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
          (fun pc _ => by
            by_cases h : pc = pc₀
            · subst h; simp
            · have hne : pc.1 ≠ pc₀.1 := fun hc => h (Subtype.ext hc)
              simp [h, hne])).symm
      rw [← hall]
      have herase :
          (Finset.univ.erase pc₀.1).filter (IsCrossingPlaquette M) =
          ((Finset.univ : Finset (Plaquette4D L)).filter (IsCrossingPlaquette M)).erase pc₀.1 :=
        Finset.filter_erase _ _ _
      rw [herase]
      have hmem : pc₀.1 ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsCrossingPlaquette M) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pc₀.2⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ pc₀.1 := (Finset.mem_erase.mp hp).1
      simp [hne]
    rw [hsub]
    have hterm : ∀ pc : CrossingPlaqSub M L,
        (if pc = pc₀ then 0 else g pc.1) =
          (if pc = pc₀ then 0 else c (plaqPlane pc.1)) -
            ∑ a : Fin 2, ∑ b : Fin 2, ∑ s : Fin 2,
              restCrossEntryFn heven hM2 c pc₀ (pc, a, b, s) uP *
                restCrossEntryFn heven hM2 c pc₀ (pc, a, b, s) vP := by
      intro pc
      by_cases hpc : pc = pc₀
      · subst hpc
        simp [restCrossEntryFn]
      · simp only [hpc, ↓reduceIte, g, U, halfTrace, restCrossEntryFn]
        rw [crossingPlaquette_trace_pairLinkCfg, re_trace_mul_inv_eq_sum_cPart]
        have hsq : Real.sqrt (c (plaqPlane pc.1) / 2) * Real.sqrt (c (plaqPlane pc.1) / 2) =
            c (plaqPlane pc.1) / 2 :=
          Real.mul_self_sqrt (div_nonneg (hc (plaqPlane pc.1)) (by norm_num))
        have hinner :
            (∑ a : Fin 2, ∑ b : Fin 2, ∑ s : Fin 2,
              (Real.sqrt (c (plaqPlane pc.1) / 2) * crossEntryFn heven hM2 (pc, a, b, s) uP) *
              (Real.sqrt (c (plaqPlane pc.1) / 2) * crossEntryFn heven hM2 (pc, a, b, s) vP)) =
            (c (plaqPlane pc.1) / 2) *
              ∑ a : Fin 2, ∑ b : Fin 2, ∑ s : Fin 2,
                crossEntryFn heven hM2 (pc, a, b, s) uP *
                  crossEntryFn heven hM2 (pc, a, b, s) vP := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun s _ => ?_
          calc
            _ = (Real.sqrt (c (plaqPlane pc.1) / 2) * Real.sqrt (c (plaqPlane pc.1) / 2)) *
                  (crossEntryFn heven hM2 (pc, a, b, s) uP *
                    crossEntryFn heven hM2 (pc, a, b, s) vP) := by ring
            _ = _ := by rw [hsq]
        rw [hinner]
        change c (plaqPlane pc.1) * (1 - (∑ a : Fin 2, ∑ b : Fin 2, ∑ s : Fin 2,
            crossEntryFn heven hM2 (pc, a, b, s) uP *
              crossEntryFn heven hM2 (pc, a, b, s) vP) / 2) = _
        ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    unfold restCrossSum
    change (∑ pc : CrossingPlaqSub M L, ∑ a : Fin 2, ∑ b : Fin 2, ∑ s : Fin 2,
        restCrossEntryFn heven hM2 c pc₀ (pc, a, b, s) uP *
          restCrossEntryFn heven hM2 c pc₀ (pc, a, b, s) vP) =
      ∑ α : CrossingPlaqSub M L × Fin 2 × Fin 2 × Fin 2,
        restCrossEntryFn heven hM2 c pc₀ α uP * restCrossEntryFn heven hM2 c pc₀ α vP
    simp only [Fintype.sum_prod_type]
  change (∑ p ∈ Finset.univ.erase pc₀.1, g p) = _
  rw [hpart1, hnotC_eq, hpart2, hpos_eq, hneg_eq, hcross_eq]
  ring

/-- **Step 1 (Link Reflection Positivity Character Cone)**:
On any 4D periodic torus with `L 0 = 2 M ≥ 4` and any nonnegative plane couplings `c(P) ≥ 0`,
integrating out all plaquettes except a crossing plaquette `pc₀` leaves nonnegative Weyl-character
expectations `⟨χ_m(U_{pc₀})⟩_{\mathrm{rest}} ≥ 0` for every spin `m : ℕ`. -/
theorem restIntegral_spinCharacter_nonneg
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (c : OrientedPlane4D → ℝ) (hc : ∀ P, 0 ≤ c P)
    (pc₀ : CrossingPlaqSub M L) (m : ℕ) :
    0 ≤ ∫ U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L,
      Real.exp (-(∑ p ∈ Finset.univ.erase pc₀.1,
        c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy U p)))) *
        spinCharacter m (plaquetteHolonomy U pc₀.1)
      ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) := by
  let μP : Measure (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :=
    Measure.pi fun _ => TruthMines.Core.MeasureTheory.GaugeTheory.sunHaar 2
  let G : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ := fun U =>
    Real.exp (-(∑ p ∈ Finset.univ.erase pc₀.1,
      c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy U p)))) *
      spinCharacter m (plaquetteHolonomy U pc₀.1)
  have hG_cont : Continuous G := by
    refine (Real.continuous_exp.comp (continuous_finsetSum _ fun p _ => ?_).neg).mul ?_
    · exact continuous_const.mul (continuous_const.sub (continuous_plaqHalfTrace p))
    · unfold spinCharacter
      exact (Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp (continuous_plaqHalfTrace pc₀.1)
  have hG_gauge : ∀ (g : Site4D L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2)
      (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L),
      G (TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g U) = G U := by
    intro g U
    dsimp only [G]
    have hrest :
        (∑ p ∈ Finset.univ.erase pc₀.1,
          c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy
            (TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g U) p))) =
        ∑ p ∈ Finset.univ.erase pc₀.1,
          c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy U p)) := by
      refine Finset.sum_congr rfl fun p _ => by rw [halfTrace_plaquetteHolonomy_gaugeTransform]
    have hchar :
        spinCharacter m (plaquetteHolonomy
          (TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransform g U) pc₀.1) =
        spinCharacter m (plaquetteHolonomy U pc₀.1) := by
      unfold spinCharacter
      rw [halfTrace_plaquetteHolonomy_gaugeTransform]
    rw [hrest, hchar]
  change 0 ≤ ∫ U, G U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L)
  rw [real_linkReflect_integral_eq_pairIntegral heven hM2 hG_cont hG_gauge]
  let c0 : ℝ := Real.exp (-(∑ pc : CrossingPlaqSub M L, if pc = pc₀ then 0 else c (plaqPlane pc.1)))
  let ep₀ : LinkPosSub M L := crossPosLink heven hM2 pc₀
  let CharIdx := SymTensorIdx m × SymTensorIdx m × Fin 2
  let φ : CharIdx → (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
    fun γ uP => cPart γ.2.2 (symRepMat m (uP ep₀) γ.1 γ.2.1)
  have hφ_cont : ∀ γ : CharIdx, Continuous (φ γ) := fun γ =>
    (continuous_cPart γ.2.2).comp
      ((continuous_symRepMat_entry m γ.1 γ.2.1).comp (continuous_apply ep₀))
  let w : (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
    fun uP => Real.exp (-anisoActionLinkPos heven hM2 c uP)
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_anisoActionLinkPos heven hM2 c).neg
  let H : (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
          (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
    fun q => w q.1 * w q.2 * ∑ γ : CharIdx, φ γ q.1 * φ γ q.2
  have hH_cont : Continuous H := by
    refine ((hw_cont.comp continuous_fst).mul (hw_cont.comp continuous_snd)).mul ?_
    refine continuous_finsetSum _ fun γ _ => ?_
    exact ((hφ_cont γ).comp continuous_fst).mul ((hφ_cont γ).comp continuous_snd)
  have hG_pair : ∀ q :
      (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
      (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2),
      G (pairLinkCfg heven hM2 q.1 q.2) =
        c0 * (Real.exp (restCrossSum heven hM2 c pc₀ q.1 q.2) * H q) := by
    intro ⟨uP, vP⟩
    dsimp only [G, c0, H, w, φ, ep₀]
    rw [planeAnisoAction_erase_pairLinkCfg_split heven hM2 c hc pc₀ uP vP]
    have hchar_eq :
        spinCharacter m (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc₀.1) =
          ∑ γ : CharIdx,
            cPart γ.2.2 (symRepMat m (uP (crossPosLink heven hM2 pc₀)) γ.1 γ.2.1) *
              cPart γ.2.2 (symRepMat m (vP (crossPosLink heven hM2 pc₀)) γ.1 γ.2.1) := by
      have htr := crossingPlaquette_trace_pairLinkCfg heven hM2 uP vP pc₀
      have hht : halfTrace (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc₀.1) =
          halfTrace (uP (crossPosLink heven hM2 pc₀) * (vP (crossPosLink heven hM2 pc₀))⁻¹) := by
        unfold halfTrace; rw [htr]
      have hsc : spinCharacter m (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc₀.1) =
          spinCharacter m
            (uP (crossPosLink heven hM2 pc₀) * (vP (crossPosLink heven hM2 pc₀))⁻¹) := by
        unfold spinCharacter; rw [hht]
      rw [hsc, spinCharacter_mul_inv_eq_sum_cPart]
      change (∑ I : SymTensorIdx m, ∑ J : SymTensorIdx m, ∑ s : Fin 2, _) =
        ∑ γ : SymTensorIdx m × SymTensorIdx m × Fin 2, _
      simp only [Fintype.sum_prod_type]
    rw [hchar_eq]
    have hexp :
        Real.exp (-(anisoActionLinkPos heven hM2 c uP + anisoActionLinkPos heven hM2 c vP +
            (∑ pc : CrossingPlaqSub M L, if pc = pc₀ then 0 else c (plaqPlane pc.1)) -
            restCrossSum heven hM2 c pc₀ uP vP)) =
          Real.exp (-(∑ pc : CrossingPlaqSub M L, if pc = pc₀ then 0 else c (plaqPlane pc.1))) *
            Real.exp (restCrossSum heven hM2 c pc₀ uP vP) *
            Real.exp (-anisoActionLinkPos heven hM2 c uP) *
            Real.exp (-anisoActionLinkPos heven hM2 c vP) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp]
    ring
  simp_rw [hG_pair, integral_const_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have hX_cont := continuous_restCrossSum heven hM2 c pc₀
  let term : ℕ →
      (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
      (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
    fun n q => ((restCrossSum heven hM2 c pc₀ q.1 q.2) ^ n / (n.factorial : ℝ)) * H q
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := fun n =>
    ((hX_cont.pow n).div_const _).mul hH_cont
  let S : ℕ → (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
              (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
    fun K q =>
      (∑ n ∈ Finset.range K, (restCrossSum heven hM2 c pc₀ q.1 q.2) ^ n / (n.factorial : ℝ)) * H q
  have hS_cont : ∀ K : ℕ, Continuous (S K) := fun K =>
    (continuous_finsetSum _ fun n _ => (hX_cont.pow n).div_const _).mul hH_cont
  have hS_int_nonneg : ∀ K : ℕ, 0 ≤ ∫ q, S K q ∂(μP.prod μP) := by
    intro K
    have hSK_sum : ∀ q, S K q = ∑ n ∈ Finset.range K, term n q := fun q => by
      dsimp only [S, term]; rw [Finset.sum_mul]
    simp_rw [hSK_sum]
    rw [integral_finsetSum (Finset.range K) (fun n _ =>
      (hterm_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_nonneg fun n _ => ?_
    let ξ : (Fin n → CrossEntryIdx 2 M L) → CharIdx →
        (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
      fun f γ uP => w uP * φ γ uP * ∏ i : Fin n, restCrossEntryFn heven hM2 c pc₀ (f i) uP
    have hξ_cont : ∀ f γ, Continuous (ξ f γ) := fun f γ =>
      (hw_cont.mul (hφ_cont γ)).mul
        (continuous_finsetProd _ fun i _ => continuous_restCrossEntryFn heven hM2 c pc₀ (f i))
    let fsum : (Fin n → CrossEntryIdx 2 M L) →
        (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
        (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
      fun f q => ∑ γ : CharIdx, ξ f γ q.1 * ξ f γ q.2
    have hfsum_cont : ∀ f, Continuous (fsum f) := fun f =>
      continuous_finsetSum _ fun γ _ =>
        ((hξ_cont f γ).comp continuous_fst).mul ((hξ_cont f γ).comp continuous_snd)
    have hterm_eq : ∀ q, term n q = ((n.factorial : ℝ))⁻¹ *
        ∑ f : (Fin n → CrossEntryIdx 2 M L), fsum f q := by
      intro ⟨uP, vP⟩
      dsimp only [term, restCrossSum, H, ξ, fsum]
      rw [Fintype.sum_pow]
      have hprod : ∀ f : Fin n → CrossEntryIdx 2 M L,
          (∏ i : Fin n,
            restCrossEntryFn heven hM2 c pc₀ (f i) uP *
              restCrossEntryFn heven hM2 c pc₀ (f i) vP) =
          (∏ i : Fin n, restCrossEntryFn heven hM2 c pc₀ (f i) uP) *
            (∏ i : Fin n, restCrossEntryFn heven hM2 c pc₀ (f i) vP) :=
        fun _ => Finset.prod_mul_distrib
      simp_rw [hprod, div_eq_inv_mul, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [hterm_eq]
    rw [integral_const_mul]
    refine mul_nonneg (by positivity) ?_
    rw [integral_finsetSum _ (fun f _ =>
      (hfsum_cont f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_nonneg fun f _ => ?_
    dsimp only [fsum]
    let gterm : CharIdx →
        (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
        (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
      fun γ q => ξ f γ q.1 * ξ f γ q.2
    have hg_cont : ∀ γ, Continuous (gterm γ) := fun γ =>
      ((hξ_cont f γ).comp continuous_fst).mul ((hξ_cont f γ).comp continuous_snd)
    have hg_eq : ∀ q, (∑ γ : CharIdx, ξ f γ q.1 * ξ f γ q.2) = ∑ γ : CharIdx, gterm γ q :=
      fun _ => rfl
    simp_rw [hg_eq]
    rw [integral_finsetSum _ (fun γ _ =>
      (hg_cont γ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_nonneg fun γ _ => ?_
    dsimp only [gterm]
    rw [integral_prod_mul (μ := μP) (ν := μP) (ξ f γ) (ξ f γ)]
    exact mul_self_nonneg _
  obtain ⟨M_X, hMX⟩ : ∃ M_X : ℝ,
      ∀ q : (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
            (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2),
        |restCrossSum heven hM2 c pc₀ q.1 q.2| ≤ M_X :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ hX_cont.continuousOn
      |> fun ⟨C, hC⟩ => ⟨max C 0, fun q => by
          have hq := hC q (Set.mem_univ _)
          rw [Real.norm_eq_abs] at hq
          exact le_max_of_le_left hq⟩
  obtain ⟨M_H, hMH⟩ : ∃ M_H : ℝ,
      ∀ q : (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
            (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2),
        |H q| ≤ M_H :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ hH_cont.continuousOn
      |> fun ⟨C, hC⟩ => ⟨max C 0, fun q => by
          have hq := hC q (Set.mem_univ _)
          rw [Real.norm_eq_abs] at hq
          exact le_max_of_le_left hq⟩
  have hMH_nn : 0 ≤ M_H := le_trans (abs_nonneg (H (fun _ => 1, fun _ => 1))) (hMH _)
  let bound : (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) ×
              (LinkPosSub M L → TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) → ℝ :=
    fun _ => Real.exp M_X * M_H
  have hS_bound : ∀ K : ℕ, ∀ᵐ q ∂(μP.prod μP), ‖S K q‖ ≤ bound q := by
    intro K
    refine Eventually.of_forall fun q => ?_
    dsimp only [S, bound]
    rw [Real.norm_eq_abs, abs_mul]
    have hsum_le :
        |∑ n ∈ Finset.range K, (restCrossSum heven hM2 c pc₀ q.1 q.2) ^ n / (n.factorial : ℝ)| ≤
          Real.exp M_X := by
      calc
        _ ≤ ∑ n ∈ Finset.range K,
              |(restCrossSum heven hM2 c pc₀ q.1 q.2) ^ n / (n.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range K, M_X ^ n / (n.factorial : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have habsF : |(n.factorial : ℝ)| = (n.factorial : ℝ) :=
              abs_of_nonneg (Nat.cast_nonneg n.factorial)
            rw [abs_div, abs_pow, habsF]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hMX q) n) (Nat.cast_nonneg _)
        _ ≤ ∑' n : ℕ, M_X ^ n / (n.factorial : ℝ) :=
            (NormedSpace.expSeries_div_summable M_X).sum_le_tsum (Finset.range K)
              (fun n _ => div_nonneg (pow_nonneg (le_trans (abs_nonneg _) (hMX q)) n)
                (Nat.cast_nonneg _))
        _ = Real.exp M_X := by
            rw [Real.exp_eq_exp_ℝ]
            exact (NormedSpace.expSeries_div_hasSum_exp M_X).tsum_eq
    exact mul_le_mul hsum_le (hMH q) (abs_nonneg _) (Real.exp_pos M_X).le
  have hS_lim : ∀ᵐ q ∂(μP.prod μP),
      Tendsto (fun K => S K q) atTop
        (nhds (Real.exp (restCrossSum heven hM2 c pc₀ q.1 q.2) * H q)) := by
    refine Eventually.of_forall fun q => ?_
    have hexp_hasSum :
        HasSum (fun n : ℕ => (restCrossSum heven hM2 c pc₀ q.1 q.2) ^ n / (n.factorial : ℝ))
          (Real.exp (restCrossSum heven hM2 c pc₀ q.1 q.2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (restCrossSum heven hM2 c pc₀ q.1 q.2)
    exact hexp_hasSum.tendsto_sum_nat.mul_const (H q)
  have hdom := tendsto_integral_of_dominated_convergence bound
    (fun K => (hS_cont K).aestronglyMeasurable)
    (integrable_const _) hS_bound hS_lim
  exact ge_of_tendsto' hdom hS_int_nonneg

/-- Crossing-plaquette case of **Theorem A**: for `L 0 = 2 M ≥ 4`, nonnegative plane couplings `c ≥ 0`,
and any crossing plaquette `pc₀` with `s = c (plaqPlane pc₀.1) > 0`,
`⟨u_{pc₀}⟩_{c, Λ} ≥ I₂(s) / I₁(s)`. -/
theorem planeAnisoExpectation_halfTrace_ge_besselRatio_crossing
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (c : OrientedPlane4D → ℝ) (hc : ∀ P, 0 ≤ c P)
    (pc₀ : CrossingPlaqSub M L) (hs : 0 < c (plaqPlane pc₀.1)) :
    modifiedBesselI 2 (c (plaqPlane pc₀.1)) / modifiedBesselI 1 (c (plaqPlane pc₀.1)) ≤
      planeAnisoExpectation c (fun U => halfTrace (plaquetteHolonomy U pc₀.1)) := by
  let s : ℝ := c (plaqPlane pc₀.1)
  have hs_pos : 0 < s := hs
  let S_rest : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ := fun U =>
    ∑ p ∈ Finset.univ.erase pc₀.1, c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy U p))
  have hS_rest_cont : Continuous S_rest := by
    refine continuous_finsetSum _ fun p _ => ?_
    exact continuous_const.mul (continuous_const.sub (continuous_plaqHalfTrace p))
  have hw_rest_cont : Continuous (fun U => Real.exp (-S_rest U)) :=
    Real.continuous_exp.comp hS_rest_cont.neg
  let P : ℕ → TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ := fun N U =>
    Real.exp (-S_rest U) *
      ∑ j ∈ Finset.range N,
        centeredCharacterCoeff (j + 1) s * spinCharacter (j + 1) (plaquetteHolonomy U pc₀.1)
  have hP_cont : ∀ N : ℕ, Continuous (P N) := by
    intro N
    refine hw_rest_cont.mul (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
    unfold spinCharacter
    exact (Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ)).continuous.comp
      (continuous_plaqHalfTrace pc₀.1)
  have hP_int_nonneg : ∀ N : ℕ,
      0 ≤ ∫ U, P N U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) := by
    intro N
    have hPN_sum : P N = fun U =>
        ∑ j ∈ Finset.range N,
          centeredCharacterCoeff (j + 1) s *
            (Real.exp (-S_rest U) * spinCharacter (j + 1) (plaquetteHolonomy U pc₀.1)) := by
      funext U; dsimp only [P]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hPN_sum]
    dsimp only
    rw [integral_finsetSum _ (fun j _ => by
      have hc_j : Continuous (fun U =>
          centeredCharacterCoeff (j + 1) s *
            (Real.exp (-S_rest U) * spinCharacter (j + 1) (plaquetteHolonomy U pc₀.1))) := by
        refine continuous_const.mul (hw_rest_cont.mul ?_)
        unfold spinCharacter
        exact (Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ)).continuous.comp
          (continuous_plaqHalfTrace pc₀.1)
      exact hc_j.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (centeredCharacterCoeff_pos (Nat.succ_le_succ (Nat.zero_le j)) hs_pos).le
      (restIntegral_spinCharacter_nonneg heven hM2 c hc pc₀ (j + 1))
  obtain ⟨M_R, hMR⟩ : ∃ M_R : ℝ,
      ∀ U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L,
        |Real.exp (-S_rest U)| ≤ M_R :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ hw_rest_cont.continuousOn
      |> fun ⟨C, hC⟩ => ⟨max C 0, fun U => by
          have hU := hC U (Set.mem_univ _)
          rw [Real.norm_eq_abs] at hU
          exact le_max_of_le_left hU⟩
  let M_C : ℝ := ∑' j : ℕ, centeredCharacterCoeff (j + 1) s * ((j + 2 : ℕ) : ℝ)
  have hMC_nn : 0 ≤ M_C := tsum_nonneg fun j =>
    mul_nonneg (centeredCharacterCoeff_pos (Nat.succ_le_succ (Nat.zero_le j)) hs_pos).le
      (by positivity)
  let bound : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ := fun _ => M_R * M_C
  have hP_bound : ∀ N : ℕ,
      ∀ᵐ U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L), ‖P N U‖ ≤ bound U := by
    intro N
    refine Eventually.of_forall fun U => ?_
    dsimp only [P, bound]
    rw [Real.norm_eq_abs, abs_mul]
    have hsum_le :
        |∑ j ∈ Finset.range N,
          centeredCharacterCoeff (j + 1) s * spinCharacter (j + 1) (plaquetteHolonomy U pc₀.1)| ≤
        M_C := by
      calc
        _ ≤ ∑ j ∈ Finset.range N,
              |centeredCharacterCoeff (j + 1) s *
                spinCharacter (j + 1) (plaquetteHolonomy U pc₀.1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range N,
              centeredCharacterCoeff (j + 1) s * ((j + 2 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hb_pos := centeredCharacterCoeff_pos (Nat.succ_le_succ (Nat.zero_le j)) hs_pos
            rw [abs_mul, abs_of_pos hb_pos]
            exact mul_le_mul_of_nonneg_left
              (abs_spinCharacter_le (j + 1) (plaquetteHolonomy U pc₀.1)) hb_pos.le
        _ ≤ M_C :=
            (summable_centeredCharacterMajorant hs_pos).sum_le_tsum (Finset.range N)
              (fun j _ => mul_nonneg
                (centeredCharacterCoeff_pos (Nat.succ_le_succ (Nat.zero_le j)) hs_pos).le
                (by positivity))
    exact mul_le_mul (hMR U) hsum_le (abs_nonneg _)
      (le_trans (abs_nonneg (Real.exp (-S_rest (fun _ => 1)))) (hMR (fun _ => 1)))
  have hP_lim :
      ∀ᵐ U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L),
        Tendsto (fun N => P N U) atTop
          (nhds (Real.exp (-S_rest U) *
            ((halfTrace (plaquetteHolonomy U pc₀.1) - modifiedBesselI 2 s / modifiedBesselI 1 s) *
              (wilsonPlaquetteKernel s (plaquetteHolonomy U pc₀.1) /
                wilsonCharacterCoeff 0 s)))) := by
    refine Eventually.of_forall fun U => ?_
    exact (tendsto_centeredPlaquette_partial hs_pos (plaquetteHolonomy U pc₀.1)).const_mul
      (Real.exp (-S_rest U))
  have hdom := tendsto_integral_of_dominated_convergence bound
    (fun N => (hP_cont N).aestronglyMeasurable)
    (integrable_const _) hP_bound hP_lim
  have hlim_nonneg : 0 ≤ ∫ U,
      Real.exp (-S_rest U) *
        ((halfTrace (plaquetteHolonomy U pc₀.1) - modifiedBesselI 2 s / modifiedBesselI 1 s) *
          (wilsonPlaquetteKernel s (plaquetteHolonomy U pc₀.1) / wilsonCharacterCoeff 0 s))
      ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) :=
    ge_of_tendsto' hdom hP_int_nonneg
  have hwt_split : ∀ U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L,
      Real.exp (-S_rest U) *
        ((halfTrace (plaquetteHolonomy U pc₀.1) - modifiedBesselI 2 s / modifiedBesselI 1 s) *
          (wilsonPlaquetteKernel s (plaquetteHolonomy U pc₀.1) / wilsonCharacterCoeff 0 s)) =
      (wilsonCharacterCoeff 0 s)⁻¹ *
        (planeAnisoWeight c U * halfTrace (plaquetteHolonomy U pc₀.1) -
          (modifiedBesselI 2 s / modifiedBesselI 1 s) * planeAnisoWeight c U) := by
    intro U
    have hact : planeAnisoAction c U =
        s * (1 - halfTrace (plaquetteHolonomy U pc₀.1)) + S_rest U := by
      unfold planeAnisoAction
      exact (Finset.add_sum_erase Finset.univ
        (fun p => c (plaqPlane p) * (1 - halfTrace (plaquetteHolonomy U p)))
        (Finset.mem_univ pc₀.1)).symm
    have hexp : planeAnisoWeight c U =
        wilsonPlaquetteKernel s (plaquetteHolonomy U pc₀.1) * Real.exp (-S_rest U) := by
      unfold planeAnisoWeight wilsonPlaquetteKernel
      rw [hact, neg_add, Real.exp_add]
      congr 2; dsimp only [s]; ring
    rw [hexp]
    dsimp only [s]
    simp only [div_eq_mul_inv]
    ring
  simp_rw [hwt_split, integral_const_mul] at hlim_nonneg
  have hZ1_pos : 0 < wilsonCharacterCoeff 0 s := wilsonCharacterCoeff_pos 0 hs_pos
  have hdiff_nonneg : 0 ≤ ∫ U,
      (planeAnisoWeight c U * halfTrace (plaquetteHolonomy U pc₀.1) -
        (modifiedBesselI 2 s / modifiedBesselI 1 s) * planeAnisoWeight c U)
      ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) :=
    nonneg_of_mul_nonneg_right hlim_nonneg (inv_pos.mpr hZ1_pos)
  have hint1 : Integrable (fun U => planeAnisoWeight c U * halfTrace (plaquetteHolonomy U pc₀.1))
      (TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) :=
    ((continuous_planeAnisoWeight c).mul (continuous_plaqHalfTrace pc₀.1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U => (modifiedBesselI 2 s / modifiedBesselI 1 s) * planeAnisoWeight c U)
      (TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) :=
    (continuous_const.mul (continuous_planeAnisoWeight c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint1 hint2, integral_const_mul] at hdiff_nonneg
  have hZ_pos : 0 < planeAnisoPartition L c := planeAnisoPartition_pos L c
  unfold planeAnisoExpectation
  refine (le_div_iff₀ hZ_pos).mpr ?_
  change modifiedBesselI 2 s / modifiedBesselI 1 s *
      (∫ U, planeAnisoWeight c U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L)) ≤ _
  linarith

/-- **Theorem A (Plane-Anisotropic 4D `SU(2)` Single-Plaquette Alignment Lower Bound)**:
On any 4D periodic torus `Λ = ∏_{μ=0}^3 (ℤ / L_μ ℤ)` and for any nonnegative plane couplings
`c : OrientedPlane4D → ℝ` (`c(P) ≥ 0`), if `p₀` is a plaquette whose plane `(μ, ν)` contains at
least one even torus axis `μ₀ ∈ {p₀.1.2.1, p₀.1.2.2}` with `L μ₀ = 2 M ≥ 4`, and if
`s := c (plaqPlane p₀) > 0`, then
`⟨u_{p₀}⟩_{c, Λ} ≥ I₂(s) / I₁(s)`. -/
theorem planeAnisoExpectation_halfTrace_ge_besselRatio
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ) (hc : ∀ P, 0 ≤ c P)
    (p₀ : Plaquette4D L)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = p₀.1.2.1 ∨ μ₀ = p₀.1.2.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M)
    (hs : 0 < c (plaqPlane p₀)) :
    modifiedBesselI 2 (c (plaqPlane p₀)) / modifiedBesselI 1 (c (plaqPlane p₀)) ≤
      planeAnisoExpectation c (fun U => halfTrace (plaquetteHolonomy U p₀)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap μ₀ 0
  let L' : Fin 4 → ℕ := spacetimePermDim σ L
  have heven' : L' 0 = 2 * M := by
    dsimp only [L', spacetimePermDim, σ]
    rw [Equiv.symm_swap, Equiv.swap_apply_right]
    exact heven
  let c' : OrientedPlane4D → ℝ := fun P' => c ((permOrientedPair4D σ).symm P')
  have hc' : ∀ P', 0 ≤ c' P' := fun P' => hc _
  let p₁ : Plaquette4D L' := spacetimePlaquetteEquiv σ L p₀
  have hp₁_plane : c' (plaqPlane p₁) = c (plaqPlane p₀) := by
    dsimp only [c', p₁]
    have hleft : (permOrientedPair4D σ).symm (plaqPlane (spacetimePlaquetteEquiv σ L p₀)) =
        plaqPlane p₀ := (permOrientedPair4D σ).left_inv (plaqPlane p₀)
    rw [hleft]
  have hp₁_dir0 : p₁.1.2.1 = 0 := by
    change min (σ p₀.1.2.1) (σ p₀.1.2.2) = 0
    rcases hμ₀ with h1 | h2
    · rw [← h1]; dsimp only [σ]; rw [Equiv.swap_apply_left]
      exact min_eq_left (Fin.zero_le _)
    · rw [← h2]; dsimp only [σ]; rw [Equiv.swap_apply_left]
      exact min_eq_right (Fin.zero_le _)
  let a : Site4D L' := -p₁.1.1
  let p₂ : Plaquette4D L' := translatePlaquetteEquiv a p₁
  have hp₂_cross : IsCrossingPlaquette M p₂ := by
    refine ⟨hp₁_dir0, Or.inl ?_⟩
    have hx0 : p₂.1.1 = 0 := by
      dsimp only [p₂, a, translatePlaquetteEquiv]
      exact add_neg_cancel p₁.1.1
    rw [hx0]
    simp
  have hp₂_plane : plaqPlane p₂ = plaqPlane p₁ := by
    rcases p₁ with ⟨⟨x, μ, ν⟩, hlt⟩; rfl
  let pc₀ : CrossingPlaqSub M L' := ⟨p₂, hp₂_cross⟩
  have hs' : 0 < c' (plaqPlane pc₀.1) := by
    dsimp only [pc₀]
    rwa [hp₂_plane, hp₁_plane]
  have hcross := planeAnisoExpectation_halfTrace_ge_besselRatio_crossing heven' hM2 c' hc' pc₀ hs'
  dsimp only [pc₀] at hcross
  rw [hp₂_plane, hp₁_plane] at hcross
  have htrans :
      planeAnisoExpectation c' (fun U' => halfTrace (plaquetteHolonomy U' p₂)) =
        planeAnisoExpectation c' (fun U' => halfTrace (plaquetteHolonomy U' p₁)) := by
    have h1 := planeAnisoExpectation_translateConfig (L := L') c' a
      (continuous_plaqHalfTrace p₁)
    have hpt : (fun U' : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L' =>
        halfTrace (plaquetteHolonomy (translateConfig a U') p₁)) =
        fun U' => halfTrace (plaquetteHolonomy U' p₂) := by
      funext U'
      rw [plaquetteHolonomy_translateConfig]
    rwa [hpt] at h1
  have hperm :
      planeAnisoExpectation c' (fun U' => halfTrace (plaquetteHolonomy U' p₁)) =
        planeAnisoExpectation c (fun U => halfTrace (plaquetteHolonomy U p₀)) := by
    have h1 := planeAnisoExpectation_pullSpacetimePerm σ L c
      (fun U => halfTrace (plaquetteHolonomy U p₀))
    have hpt : (fun U' : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L' =>
        halfTrace (plaquetteHolonomy (pullSpacetimePerm 2 σ L U') p₀)) =
        fun U' => halfTrace (plaquetteHolonomy U' p₁) := by
      funext U'
      unfold halfTrace
      rw [plaquetteHolonomy_pullSpacetimePerm_re_trace]
    rwa [hpt] at h1
  rwa [htrans, hperm] at hcross

/-- Single-plane tilted specialization of **Theorem A**: with coupling `s > 0` on plane `P₀`
and `β ≥ 0` on the other `5` planes, every plaquette `p₀` in plane `P₀` on an even `L_{μ₀} ≥ 4`
axis satisfies `⟨u_{p₀}⟩_{s, β, Λ} ≥ I₂(s) / I₁(s)`. -/
theorem anisoOnePlaneExpectation_halfTrace_ge_besselRatio
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {P₀ : OrientedPlane4D} {s β : ℝ} (hs : 0 < s) (hβ : 0 ≤ β)
    (p₀ : Plaquette4D L) (hp₀ : plaqPlane p₀ = P₀)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = p₀.1.2.1 ∨ μ₀ = p₀.1.2.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M) :
    modifiedBesselI 2 s / modifiedBesselI 1 s ≤
      planeAnisoExpectation (anisoOnePlaneCoupling P₀ s β)
        (fun U => halfTrace (plaquetteHolonomy U p₀)) := by
  have hc : ∀ P, 0 ≤ anisoOnePlaneCoupling P₀ s β P := by
    intro P; unfold anisoOnePlaneCoupling anisoMultiPlaneCoupling
    split_ifs <;> linarith
  have hc_p₀ : anisoOnePlaneCoupling P₀ s β (plaqPlane p₀) = s := by
    rw [hp₀, anisoOnePlaneCoupling_apply_self]
  have h := planeAnisoExpectation_halfTrace_ge_besselRatio
    (anisoOnePlaneCoupling P₀ s β) hc p₀ hμ₀ heven hM2 (by rwa [hc_p₀])
  rwa [hc_p₀] at h

/-- Isotropic `SU(2)` Wilson specialization (`s = β > 0`): every plaquette `p₀` touching an even
axis `L_{μ₀} = 2 M ≥ 4` satisfies `⟨u_{p₀}⟩_{β, Λ} ≥ I₂(β) / I₁(β)`. -/
theorem wilsonExpectation_su2_halfTrace_ge_besselRatio
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (p₀ : Plaquette4D L)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = p₀.1.2.1 ∨ μ₀ = p₀.1.2.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M) :
    modifiedBesselI 2 β / modifiedBesselI 1 β ≤
      TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation 2 L β
        (fun U => halfTrace (plaquetteHolonomy U p₀)) := by
  rw [← planeAnisoExpectation_const_eq_wilsonExpectation]
  exact planeAnisoExpectation_halfTrace_ge_besselRatio (fun _ => β) (fun _ => hβ.le)
    p₀ hμ₀ heven hM2 hβ


/-! ## Section 5: Thermodynamic Free-Energy Increment Bounds (`δ_{Λ, S}(s₀; β) ≤ |S| log(Z₁(s₀) / Z₁(β))`)
and Rational Term-I Pocket KP Certificates (`β ≥ 41 / 20`) -/

/-- There are `6` positively oriented coordinate planes in `4D`. -/
theorem card_orientedPlane4D : Fintype.card OrientedPlane4D = 6 := by decide

/-- Each coordinate plane `P` contains exactly `|Site4D L|` plaquettes on `Λ`. -/
theorem card_filter_plaqPlane_eq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (P : OrientedPlane4D) :
    ((Finset.univ : Finset (Plaquette4D L)).filter (fun p => plaqPlane p = P)).card =
      Fintype.card (Site4D L) := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun p => p.1.1.1
      invFun := fun x => ⟨⟨(x, P.1), P.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨x, q⟩, hq⟩, hp⟩ => by
        rcases P with ⟨P1, hP⟩
        have hqP : q = P1 := congrArg Subtype.val hp
        subst hqP
        rfl
      right_inv := fun _ => rfl }

/-- A set `S` of coordinate planes contains `|S| * |Site4D L|` plaquettes on `Λ`. -/
theorem card_filter_plaqPlane_mem (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D) :
    ((Finset.univ : Finset (Plaquette4D L)).filter (fun p => plaqPlane p ∈ S)).card =
      S.card * Fintype.card (Site4D L) := by
  have hbij :
      (Finset.univ : Finset (Plaquette4D L)).filter (fun p => plaqPlane p ∈ S) =
        S.biUnion (fun P => (Finset.univ : Finset (Plaquette4D L)).filter
          (fun p => plaqPlane p = P)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hp => ⟨plaqPlane p, hp, rfl⟩, fun ⟨P, hPS, hpP⟩ => hpP ▸ hPS⟩
  rw [hbij, Finset.card_biUnion]
  · simp [card_filter_plaqPlane_eq]
  · intro P₁ _ P₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)

private theorem abs_halfTrace_le_one
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    |halfTrace U| ≤ 1 := by
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp U.2).1)
  norm_num at h
  unfold halfTrace
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem one_sub_halfTrace_nonneg
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    0 ≤ 1 - halfTrace U := by
  have h := (abs_le.mp (abs_halfTrace_le_one U)).2
  linarith

private theorem one_sub_halfTrace_le_two
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2) :
    1 - halfTrace U ≤ 2 := by
  have h := (abs_le.mp (abs_halfTrace_le_one U)).1
  linarith

/-- On `m = 1`, `normalizedRatio 1 s` coincides identically with `adjacentRatio 1 s`. -/
theorem normalizedRatio_one_eq_adjacentRatio_one (s : ℝ) :
    normalizedRatio 1 s = adjacentRatio 1 s := by
  simp [normalizedRatio]

/-- Every `adjacentRatio n` is continuous on all of `ℝ` (including at `s = 0`). -/
theorem continuous_adjacentRatio (n : ℕ) : Continuous (adjacentRatio n) := by
  unfold adjacentRatio
  exact (continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_angularMoment n 1 s).continuousAt).div
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_angularMoment n 0 s).continuousAt)
    (fun s => (angularMoment_zero_pos n s).ne')

/-- `normalizedRatio 1` is continuous on all of `ℝ` (with `normalizedRatio 1 0 = 0` and
`normalizedRatio 1 s = I₂(s) / I₁(s)` for `s > 0`). -/
theorem continuous_normalizedRatio_one : Continuous (normalizedRatio 1) := by
  have h : normalizedRatio 1 = adjacentRatio 1 :=
    funext normalizedRatio_one_eq_adjacentRatio_one
  rw [h]
  exact continuous_adjacentRatio 1

/-- **All-Nonnegative Extension of Theorem A (`0 ≤ c(P)`, including `c(plaqPlane p₀) = 0`)**:
Under any nonnegative plane-anisotropic couplings `c : OrientedPlane4D → ℝ` (`c(P) ≥ 0`),
every plaquette `p₀` touching an even axis `L μ₀ = 2 M ≥ 4` satisfies
`normalizedRatio 1 (c (plaqPlane p₀)) ≤ ⟨u_{p₀}⟩_{c, Λ}` (yielding `I₂(s)/I₁(s) ≤ ⟨u_{p₀}⟩`
for `s > 0` and `0 ≤ ⟨u_{p₀}⟩` at `s = 0`). -/
theorem planeAnisoExpectation_halfTrace_ge_normalizedRatio_one
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ) (hc : ∀ P, 0 ≤ c P)
    (p₀ : Plaquette4D L)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = p₀.1.2.1 ∨ μ₀ = p₀.1.2.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M) :
    normalizedRatio 1 (c (plaqPlane p₀)) ≤
      planeAnisoExpectation c (fun U => halfTrace (plaquetteHolonomy U p₀)) := by
  rcases (hc (plaqPlane p₀)).eq_or_lt with hs0 | hs_pos
  · rw [← hs0, normalizedRatio_beta_zero (by decide : (1 : ℕ) ≠ 0)]
    let ε : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ)
    let cSeq : ℕ → OrientedPlane4D → ℝ :=
      fun n => Function.update c (plaqPlane p₀) (ε n)
    have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
    have hcSeq_nn : ∀ n P, 0 ≤ cSeq n P := by
      intro n P
      dsimp only [cSeq]
      by_cases hP : P = plaqPlane p₀
      · subst hP; rw [Function.update_self]; exact (hε_pos n).le
      · rw [Function.update_of_ne hP]; exact hc P
    have hterm_nn : ∀ n,
        0 ≤ planeAnisoExpectation (cSeq n) (fun U => halfTrace (plaquetteHolonomy U p₀)) := by
      intro n
      have hpos_p₀ : 0 < cSeq n (plaqPlane p₀) := by
        dsimp only [cSeq]; rw [Function.update_self]; exact hε_pos n
      have hA := planeAnisoExpectation_halfTrace_ge_besselRatio
        (cSeq n) (hcSeq_nn n) p₀ hμ₀ heven hM2 hpos_p₀
      have hratio_nn : 0 ≤
          modifiedBesselI 2 (cSeq n (plaqPlane p₀)) /
            modifiedBesselI 1 (cSeq n (plaqPlane p₀)) :=
        div_nonneg (modifiedBesselI_pos 2 hpos_p₀).le (modifiedBesselI_pos 1 hpos_p₀).le
      exact hratio_nn.trans hA
    have hcSeq_tendsto : ∀ P, Tendsto (fun n => cSeq n P) atTop (nhds (c P)) := by
      intro P
      dsimp only [cSeq]
      by_cases hP : P = plaqPlane p₀
      · subst hP
        rw [← hs0]
        simpa only [Function.update_self, ε, Nat.cast_add, Nat.cast_one] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · simp only [Function.update_of_ne hP]
        exact tendsto_const_nhds
    have hW_le_one : ∀ n (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L),
        ‖planeAnisoWeight (cSeq n) U‖ ≤ 1 := by
      intro n U
      unfold planeAnisoWeight
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
      exact Finset.sum_nonneg fun p _ =>
        mul_nonneg (hcSeq_nn n (plaqPlane p)) (one_sub_halfTrace_nonneg _)
    have hW_tendsto : ∀ U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L,
        Tendsto (fun n => planeAnisoWeight (cSeq n) U) atTop (nhds (planeAnisoWeight c U)) := by
      intro U
      unfold planeAnisoWeight planeAnisoAction
      refine Continuous.tendsto Real.continuous_exp _ |>.comp (Tendsto.neg ?_)
      exact tendsto_finsetSum _ fun p _ =>
        (hcSeq_tendsto (plaqPlane p)).mul tendsto_const_nhds
    have hden_tendsto :
        Tendsto (fun n => planeAnisoPartition L (cSeq n)) atTop
          (nhds (planeAnisoPartition L c)) := by
      unfold planeAnisoPartition
      exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (continuous_planeAnisoWeight (cSeq n)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun n => Eventually.of_forall (hW_le_one n))
        (Eventually.of_forall hW_tendsto)
    have hnum_tendsto :
        Tendsto (fun n => ∫ U, planeAnisoWeight (cSeq n) U * halfTrace (plaquetteHolonomy U p₀)
          ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L)) atTop
          (nhds (∫ U, planeAnisoWeight c U * halfTrace (plaquetteHolonomy U p₀)
            ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => ((continuous_planeAnisoWeight (cSeq n)).mul
          (continuous_plaqHalfTrace p₀)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun n => Eventually.of_forall fun U => ?_)
        (Eventually.of_forall fun U => (hW_tendsto U).mul tendsto_const_nhds)
      rw [norm_mul]
      have hu : ‖halfTrace (plaquetteHolonomy U p₀)‖ ≤ 1 := by
        rw [Real.norm_eq_abs]; exact abs_halfTrace_le_one _
      exact (mul_le_mul (hW_le_one n U) hu (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hexp_tendsto :
        Tendsto (fun n => planeAnisoExpectation (cSeq n)
          (fun U => halfTrace (plaquetteHolonomy U p₀))) atTop
          (nhds (planeAnisoExpectation c (fun U => halfTrace (plaquetteHolonomy U p₀)))) :=
      hnum_tendsto.div hden_tendsto (planeAnisoPartition_pos L c).ne'
    exact ge_of_tendsto hexp_tendsto (Eventually.of_forall hterm_nn)
  · rw [normalizedRatio_eq_I 1 hs_pos]
    exact planeAnisoExpectation_halfTrace_ge_besselRatio c hc p₀ hμ₀ heven hM2 hs_pos

/-- At zero coupling, `Z₁(0) = wilsonCharacterCoeff 0 0 = 1`. -/
@[simp] theorem wilsonCharacterCoeff_zero_zero : wilsonCharacterCoeff 0 0 = 1 := by
  unfold wilsonCharacterCoeff wilsonPlaquetteKernel
  simp

/-- Exact Weyl-angle representation `Z₁(s) = (2 / π) e^{-s} angularMoment 1 0 s` valid for all
`s : ℝ` (removing the `1 / s` apparent singularity at `s = 0`). -/
theorem wilsonCharacterCoeff_zero_eq_angularMoment (s : ℝ) :
    wilsonCharacterCoeff 0 s = (2 / Real.pi) * Real.exp (-s) * angularMoment 1 0 s := by
  let f : ℝ → ℝ := fun x => Real.exp (-s * (1 - x))
  have hf : Continuous f := by dsimp [f]; fun_prop
  unfold wilsonCharacterCoeff
  have hpt : (fun U : TruthMines.Core.MeasureTheory.GaugeTheory.SUN 2 =>
      wilsonPlaquetteKernel s U * spinCharacter 0 U) =
      fun U => f (halfTrace U) := by
    funext U
    simp [wilsonPlaquetteKernel, f]
  rw [hpt, integral_halfTrace_sunHaar f hf]
  have hint :
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (Real.cos θ)) =
        Real.exp (-s) * angularMoment 1 0 s := by
    unfold angularMoment
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [f, angularWeight]
    rw [show -s * (1 - Real.cos θ) = -s + s * Real.cos θ by ring, Real.exp_add]
    simp only [pow_zero, mul_one]
    ring
  rw [hint]
  ring

/-- `Z₁(s) = wilsonCharacterCoeff 0 s > 0` for all `s : ℝ`. -/
theorem wilsonCharacterCoeff_zero_pos_all (s : ℝ) : 0 < wilsonCharacterCoeff 0 s := by
  rw [wilsonCharacterCoeff_zero_eq_angularMoment]
  exact mul_pos (mul_pos (div_pos two_pos Real.pi_pos) (Real.exp_pos (-s)))
    (angularMoment_zero_pos 1 s)

/-- All-`ℝ` derivative `Z₁'(s) = - Z₁(s) (1 - normalizedRatio 1 s)` (valid including at `s = 0`). -/
theorem hasDerivAt_wilsonCharacterCoeff_zero_all (s : ℝ) :
    HasDerivAt (wilsonCharacterCoeff 0)
      (- wilsonCharacterCoeff 0 s * (1 - normalizedRatio 1 s)) s := by
  have hfn : wilsonCharacterCoeff 0 =
      fun t => ((2 / Real.pi) * Real.exp (-t)) * angularMoment 1 0 t :=
    funext fun t => by rw [wilsonCharacterCoeff_zero_eq_angularMoment]
  have hneg_exp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_id' s).neg.exp
  have hexp : HasDerivAt (fun t : ℝ => (2 / Real.pi) * Real.exp (-t))
      ((2 / Real.pi) * (-Real.exp (-s))) s :=
    hneg_exp.const_mul (2 / Real.pi)
  have hd := hexp.mul (hasDerivAt_angularMoment 1 0 s)
  change HasDerivAt (fun t => ((2 / Real.pi) * Real.exp (-t)) * angularMoment 1 0 t) _ s at hd
  rw [← hfn] at hd
  refine hd.congr_deriv ?_
  rw [wilsonCharacterCoeff_zero_eq_angularMoment s,
    normalizedRatio_one_eq_adjacentRatio_one, adjacentRatio]
  have h0ne : angularMoment 1 0 s ≠ 0 := (angularMoment_zero_pos 1 s).ne'
  field_simp [h0ne]
  ring

/-- All-`ℝ` logarithmic derivative `(log Z₁(s))' = -(1 - normalizedRatio 1 s)` (valid at `s = 0`). -/
theorem hasDerivAt_log_wilsonCharacterCoeff_zero_all (s : ℝ) :
    HasDerivAt (fun t => Real.log (wilsonCharacterCoeff 0 t))
      (-(1 - normalizedRatio 1 s)) s := by
  have hpos := (wilsonCharacterCoeff_zero_pos_all s).ne'
  refine ((hasDerivAt_wilsonCharacterCoeff_zero_all s).log hpos).congr_deriv ?_
  field_simp [hpos]

/-- **Exact FTC Identity for the Single-Plaquette Partition Ratio**:
`log (Z₁(s₀) / Z₁(β)) = ∫ u in s₀..β, (1 - normalizedRatio 1 u)` for all `s₀, β : ℝ`
(including `s₀ = 0`). -/
theorem log_wilsonCharacterCoeff_ratio_eq_integral (s₀ β : ℝ) :
    Real.log (wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β) =
      ∫ u in s₀..β, (1 - normalizedRatio 1 u) := by
  have hder : ∀ u ∈ Set.uIcc s₀ β,
      HasDerivAt (fun t => -Real.log (wilsonCharacterCoeff 0 t))
        (1 - normalizedRatio 1 u) u := fun u _ => by
    have h := (hasDerivAt_log_wilsonCharacterCoeff_zero_all u).const_mul (-1)
    simpa only [neg_one_mul, neg_neg] using h
  have hint : IntervalIntegrable (fun u => 1 - normalizedRatio 1 u) volume s₀ β :=
    (continuous_const.sub continuous_normalizedRatio_one).intervalIntegrable s₀ β
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint,
    Real.log_div (wilsonCharacterCoeff_zero_pos_all s₀).ne'
      (wilsonCharacterCoeff_zero_pos_all β).ne']
  ring

/-- Equivalent `adjacentRatio 1` form of `log_wilsonCharacterCoeff_ratio_eq_integral`. -/
theorem log_wilsonCharacterCoeff_ratio_eq_integral_adjacentRatio (s₀ β : ℝ) :
    Real.log (wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β) =
      ∫ u in s₀..β, (1 - adjacentRatio 1 u) := by
  rw [log_wilsonCharacterCoeff_ratio_eq_integral]
  simp_rw [normalizedRatio_one_eq_adjacentRatio_one]

/-- Total plaquette defect `∑_{p : plaqPlane p ∈ S} (1 - u_p)` across planes `P ∈ S`. -/
noncomputable def multiPlaneDefectSum {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => plaqPlane p ∈ S),
    (1 - halfTrace (plaquetteHolonomy U p))

theorem planeAnisoAction_multiPlane_eq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D) (s β : ℝ)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) :
    planeAnisoAction (anisoMultiPlaneCoupling S s β) U =
      TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β U +
        (s - β) * multiPlaneDefectSum S U := by
  rw [← planeAnisoAction_const_eq_wilsonAction]
  unfold planeAnisoAction anisoMultiPlaneCoupling multiPlaneDefectSum
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

private theorem continuous_multiPlaneDefectSum {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D) :
    Continuous (multiPlaneDefectSum (L := L) S) := by
  unfold multiPlaneDefectSum
  exact continuous_finsetSum _ fun p _ => continuous_const.sub (continuous_plaqHalfTrace p)

private theorem abs_multiPlaneDefectSum_le {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) :
    |multiPlaneDefectSum S U| ≤ 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
  have hnn : 0 ≤ multiPlaneDefectSum S U :=
    Finset.sum_nonneg fun p _ => one_sub_halfTrace_nonneg _
  rw [abs_of_nonneg hnn]
  calc
    multiPlaneDefectSum S U
      ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
          unfold multiPlaneDefectSum
          calc
            (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => plaqPlane p ∈ S),
                (1 - halfTrace (plaquetteHolonomy U p)))
              ≤ ∑ p : Plaquette4D L, (1 - halfTrace (plaquetteHolonomy U p)) :=
                  Finset.sum_le_univ_sum_of_nonneg fun p => one_sub_halfTrace_nonneg _
            _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) :=
                  Finset.sum_le_sum fun p _ => one_sub_halfTrace_le_two _
    _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem abs_wilsonAction_su2_le {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L) :
    |TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β U| ≤
      2 * |β| * (Fintype.card (Plaquette4D L) : ℝ) := by
  rw [← planeAnisoAction_const_eq_wilsonAction]
  unfold planeAnisoAction
  calc
    |∑ p : Plaquette4D L, β * (1 - halfTrace (plaquetteHolonomy U p))|
      ≤ ∑ p : Plaquette4D L, |β * (1 - halfTrace (plaquetteHolonomy U p))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D L, (2 * |β|) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg (one_sub_halfTrace_nonneg _)]
          nlinarith [one_sub_halfTrace_le_two (plaquetteHolonomy U p), abs_nonneg β]
    _ = 2 * |β| * (Fintype.card (Plaquette4D L) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

/-- Exact logarithmic derivative `(d / ds) log Z_{S, s, β}(Λ) = - ⟨multiPlaneDefectSum S⟩_{S, s, β}`. -/
theorem hasDerivAt_log_planeAnisoPartition_multiPlane
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D) (s β : ℝ) :
    HasDerivAt
      (fun x => Real.log (planeAnisoPartition L (anisoMultiPlaneCoupling S x β)))
      (- planeAnisoExpectation (L := L) (anisoMultiPlaneCoupling S s β)
        (multiPlaneDefectSum (L := L) S)) s := by
  set M_D : ℝ := 2 * (Fintype.card (Plaquette4D L) : ℝ)
  set M_W : ℝ := 2 * |β| * (Fintype.card (Plaquette4D L) : ℝ)
  let F : ℝ → TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ :=
    fun x U => planeAnisoWeight (anisoMultiPlaneCoupling S x β) U
  let F' : ℝ → TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L → ℝ :=
    fun x U => - (F x U * multiPlaneDefectSum S U)
  have hF_cont : ∀ x, Continuous (F x) := fun x =>
    continuous_planeAnisoWeight (L := L) (anisoMultiPlaneCoupling S x β)
  have hF'_cont : ∀ x, Continuous (F' x) := fun x =>
    ((hF_cont x).mul (continuous_multiPlaneDefectSum (L := L) S)).neg
  set B : ℝ := M_D * Real.exp (M_W + (|s - β| + 1) * M_D)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L)
    (F := F) (F' := F') (x₀ := s) (s := Metric.ball s 1)
    (bound := fun _ => B)
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun x => (hF_cont x).aestronglyMeasurable)
    ((hF_cont s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont s).aestronglyMeasurable
    (Eventually.of_forall fun U x hx => by
      have hball : |x - s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
      have hxb : |x - β| ≤ |s - β| + 1 := by
        have hh := abs_add_le (x - s) (s - β)
        rw [sub_add_sub_cancel] at hh
        linarith
      have hD : |multiPlaneDefectSum S U| ≤ M_D := abs_multiPlaneDefectSum_le S U
      have hM_D_nn : 0 ≤ M_D := (abs_nonneg _).trans hD
      have hexp_arg : - planeAnisoAction (anisoMultiPlaneCoupling S x β) U ≤
          M_W + (|s - β| + 1) * M_D := by
        rw [planeAnisoAction_multiPlane_eq]
        have h1 : - TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β U ≤ M_W :=
          (neg_le_abs _).trans (abs_wilsonAction_su2_le β U)
        have h2 : - ((x - β) * multiPlaneDefectSum S U) ≤ (|s - β| + 1) * M_D := by
          refine (neg_le_abs _).trans ?_
          rw [abs_mul]
          exact mul_le_mul hxb hD (abs_nonneg _) (by positivity)
        linarith
      dsimp only [F', F, planeAnisoWeight, B]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul hD (Real.exp_le_exp.mpr hexp_arg) (Real.exp_nonneg _) hM_D_nn)
    (integrable_const B)
    (Eventually.of_forall fun U x _ => by
      dsimp only [F, F']
      have hpt : (fun t => planeAnisoWeight (anisoMultiPlaneCoupling S t β) U) =
          fun t => Real.exp (-(TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β U +
            (t - β) * multiPlaneDefectSum S U)) := by
        funext t
        unfold planeAnisoWeight
        rw [planeAnisoAction_multiPlane_eq]
      rw [hpt]
      have hlin : HasDerivAt
          (fun t : ℝ => -(TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β U +
            (t - β) * multiPlaneDefectSum S U))
          (- multiPlaneDefectSum S U) x := by
        have h1 := (((hasDerivAt_id' x).sub_const β).mul_const (multiPlaneDefectSum S U)).const_add
          (TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction β U)
        exact h1.neg.congr_deriv (by ring)
      have hexp := hlin.exp
      rw [← planeAnisoAction_multiPlane_eq S x β U] at hexp
      exact hexp.congr_deriv (by unfold planeAnisoWeight; ring))).2
  have hd_log := hd.log (planeAnisoPartition_pos L (anisoMultiPlaneCoupling S s β)).ne'
  refine hd_log.congr_deriv ?_
  unfold planeAnisoExpectation
  have hint_neg :
      (∫ U, F' s U ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L)) =
        - ∫ U, planeAnisoWeight (anisoMultiPlaneCoupling S s β) U * multiPlaneDefectSum S U
            ∂(TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 2 L) := by
    dsimp only [F', F]
    exact integral_neg _
  rw [hint_neg, neg_div]
  rfl

theorem planeAnisoExpectation_multiPlaneDefectSum_eq
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (c : OrientedPlane4D → ℝ) (S : Finset OrientedPlane4D) :
    planeAnisoExpectation (L := L) c (multiPlaneDefectSum (L := L) S) =
      ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => plaqPlane p ∈ S),
        (1 - planeAnisoExpectation c (fun U => halfTrace (plaquetteHolonomy U p))) := by
  set Pset := (Finset.univ : Finset (Plaquette4D L)).filter (fun p => plaqPlane p ∈ S)
  have hZ_ne : planeAnisoPartition L c ≠ 0 := (planeAnisoPartition_pos L c).ne'
  have hW_cont : Continuous (planeAnisoWeight (L := L) c) := continuous_planeAnisoWeight c
  unfold planeAnisoExpectation multiPlaneDefectSum
  have hmul :
      (fun U : TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 2 L =>
        planeAnisoWeight c U *
          ∑ p ∈ Pset, (1 - halfTrace (plaquetteHolonomy U p))) =
      fun U => ∑ p ∈ Pset,
        (planeAnisoWeight c U - planeAnisoWeight c U * halfTrace (plaquetteHolonomy U p)) := by
    funext U
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hmul, integral_finsetSum Pset
    (f := fun p U => planeAnisoWeight c U -
      planeAnisoWeight c U * halfTrace (plaquetteHolonomy U p))
    (fun p _ =>
      (hW_cont.sub (hW_cont.mul (continuous_plaqHalfTrace p))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_sub (f := planeAnisoWeight c)
    (g := fun U => planeAnisoWeight c U * halfTrace (plaquetteHolonomy U p))
    (hW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hW_cont.mul (continuous_plaqHalfTrace p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    sub_div]
  change planeAnisoPartition L c / planeAnisoPartition L c - _ = _
  rw [div_self hZ_ne]

/-- Per-site free-energy increment `δ_{Λ, S}(s₀; β) = |Λ|⁻¹ log (Z_{S, s₀, β}(Λ) / Z_β(Λ))`
when coordinate planes `P ∈ S` are tilted from `β` to `s₀`. -/
noncomputable def anisoMultiPlaneDelta (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D) (s₀ β : ℝ) : ℝ :=
  Real.log (planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β) /
    TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β) /
    (Fintype.card (Site4D L) : ℝ)

/-- Per-site single-plane free-energy increment `δ_{Λ, P₀}(α; β) = |Λ|⁻¹ log (Z_{P₀, αβ, β}(Λ) / Z_β(Λ))`
at relative coupling `α` (`s₀ = α * β`). -/
noncomputable def anisoOnePlaneDelta (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (P₀ : OrientedPlane4D) (α β : ℝ) : ℝ :=
  anisoMultiPlaneDelta L {P₀} (α * β) β

private theorem card_site4D_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    0 < (Fintype.card (Site4D L) : ℝ) := by
  have : Nonempty (Site4D L) := ⟨0⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- **Master Log-Partition Upper Bound from Theorem A**:
Whenever every tilted plane `P ∈ S` contains at least one even torus axis `L μ₀ = 2 M ≥ 4`,
for all `0 ≤ s₀ ≤ β`:
`log Z_{S, s₀, β}(Λ) - log Z_β(Λ) ≤ |S| * |Λ| * log (Z₁(s₀) / Z₁(β))`. -/
theorem anisoMultiPlane_log_partition_sub_le_of_evenPlanes
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D)
    (hEven : ∀ P ∈ S, ∃ μ₀ : Fin 4, (μ₀ = P.1.1 ∨ μ₀ = P.1.2) ∧
      ∃ M : ℕ, L μ₀ = 2 * M ∧ 2 ≤ M)
    {s₀ β : ℝ} (hs₀ : 0 ≤ s₀) (hsβ : s₀ ≤ β) :
    Real.log (planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β)) -
        Real.log (TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β) ≤
      (S.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
        Real.log (wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β) := by
  set K : ℝ := (S.card : ℝ) * (Fintype.card (Site4D L) : ℝ)
  let Ψ : ℝ → ℝ := fun s =>
    Real.log (planeAnisoPartition L (anisoMultiPlaneCoupling S s β)) -
      K * Real.log (wilsonCharacterCoeff 0 s)
  have hΨ_deriv : ∀ s : ℝ,
      HasDerivAt Ψ
        (K * (1 - normalizedRatio 1 s) -
          planeAnisoExpectation (L := L) (anisoMultiPlaneCoupling S s β)
            (multiPlaneDefectSum (L := L) S)) s := by
    intro s
    have h1 := hasDerivAt_log_planeAnisoPartition_multiPlane (L := L) S s β
    have h2 := (hasDerivAt_log_wilsonCharacterCoeff_zero_all s).const_mul K
    exact (h1.sub h2).congr_deriv (by ring)
  have hΨ_cont : Continuous Ψ :=
    continuous_iff_continuousAt.mpr fun s => (hΨ_deriv s).continuousAt
  have hmono : MonotoneOn Ψ (Set.Icc s₀ β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ β) hΨ_cont.continuousOn
      (fun s _ => (hΨ_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs_mem : s ∈ Set.Icc s₀ β := interior_subset hs
    have hs_nn : 0 ≤ s := hs₀.trans hs_mem.1
    have hβ_nn : 0 ≤ β := hs_nn.trans hs_mem.2
    have hc : ∀ P, 0 ≤ anisoMultiPlaneCoupling S s β P := by
      intro P; unfold anisoMultiPlaneCoupling; split_ifs <;> assumption
    rw [(hΨ_deriv s).deriv, sub_nonneg, planeAnisoExpectation_multiPlaneDefectSum_eq]
    set Pset := (Finset.univ : Finset (Plaquette4D L)).filter (fun p => plaqPlane p ∈ S)
    calc
      (∑ p ∈ Pset,
          (1 - planeAnisoExpectation (anisoMultiPlaneCoupling S s β)
            (fun U => halfTrace (plaquetteHolonomy U p))))
        ≤ ∑ _p ∈ Pset, (1 - normalizedRatio 1 s) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS : plaqPlane p ∈ S := (Finset.mem_filter.mp hp).2
            obtain ⟨μ₀, hμ₀, M, heven, hM2⟩ := hEven (plaqPlane p) hpS
            have hA := planeAnisoExpectation_halfTrace_ge_normalizedRatio_one
              (anisoMultiPlaneCoupling S s β) hc p hμ₀ heven hM2
            have hc_p : anisoMultiPlaneCoupling S s β (plaqPlane p) = s := by
              unfold anisoMultiPlaneCoupling
              exact ite_eq_left_iff.mpr fun h => (h hpS).elim
            rw [hc_p] at hA
            linarith
      _ = (Pset.card : ℝ) * (1 - normalizedRatio 1 s) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = K * (1 - normalizedRatio 1 s) := by
            dsimp only [Pset, K]
            rw [card_filter_plaqPlane_mem, Nat.cast_mul]
  have hle : Ψ s₀ ≤ Ψ β := hmono ⟨le_rfl, hsβ⟩ ⟨hsβ, le_rfl⟩ hsβ
  dsimp only [Ψ] at hle
  rw [anisoMultiPlaneCoupling_self, planeAnisoPartition_const_eq_partitionFunction] at hle
  rw [Real.log_div (wilsonCharacterCoeff_zero_pos_all s₀).ne'
    (wilsonCharacterCoeff_zero_pos_all β).ne']
  linarith

/-- Partition-ratio form `Z_{S, s₀, β}(Λ) ≤ (Z₁(s₀) / Z₁(β))^{|S| |Λ|} Z_β(Λ)` (`0 ≤ s₀ ≤ β`). -/
theorem anisoMultiPlane_partition_le_of_evenPlanes
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D)
    (hEven : ∀ P ∈ S, ∃ μ₀ : Fin 4, (μ₀ = P.1.1 ∨ μ₀ = P.1.2) ∧
      ∃ M : ℕ, L μ₀ = 2 * M ∧ 2 ≤ M)
    {s₀ β : ℝ} (hs₀ : 0 ≤ s₀) (hsβ : s₀ ≤ β) :
    planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β) ≤
      (wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β) ^
        (S.card * Fintype.card (Site4D L)) *
      TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
  have hZ0 : 0 < planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β) :=
    planeAnisoPartition_pos L _
  have hZβ : 0 < TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
    rw [← planeAnisoPartition_const_eq_partitionFunction]
    exact planeAnisoPartition_pos L _
  have hZ1 : 0 < wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β :=
    div_pos (wilsonCharacterCoeff_zero_pos_all s₀) (wilsonCharacterCoeff_zero_pos_all β)
  have hlog := anisoMultiPlane_log_partition_sub_le_of_evenPlanes S hEven hs₀ hsβ
  have hexp := Real.exp_le_exp.mpr
    (show Real.log (planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β)) ≤
        ((S.card * Fintype.card (Site4D L) : ℕ) : ℝ) *
          Real.log (wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β) +
        Real.log (TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β) by
      push_cast; linarith)
  rw [Real.exp_log hZ0, Real.exp_add, Real.exp_nat_mul, Real.exp_log hZ1,
    Real.exp_log hZβ] at hexp
  exact hexp

/-- Exponential-integral partition bound
`Z_{S, s₀, β}(Λ) ≤ exp(|S| |Λ| ∫_{s₀}^β (1 - normalizedRatio 1 u) du) Z_β(Λ)` (`0 ≤ s₀ ≤ β`). -/
theorem anisoMultiPlane_partition_le_exp_integral_of_evenPlanes
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D)
    (hEven : ∀ P ∈ S, ∃ μ₀ : Fin 4, (μ₀ = P.1.1 ∨ μ₀ = P.1.2) ∧
      ∃ M : ℕ, L μ₀ = 2 * M ∧ 2 ≤ M)
    {s₀ β : ℝ} (hs₀ : 0 ≤ s₀) (hsβ : s₀ ≤ β) :
    planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β) ≤
      Real.exp ((S.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
        ∫ u in s₀..β, (1 - normalizedRatio 1 u)) *
      TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
  have hZ0 : 0 < planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β) :=
    planeAnisoPartition_pos L _
  have hZβ : 0 < TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
    rw [← planeAnisoPartition_const_eq_partitionFunction]
    exact planeAnisoPartition_pos L _
  have hlog := anisoMultiPlane_log_partition_sub_le_of_evenPlanes S hEven hs₀ hsβ
  rw [log_wilsonCharacterCoeff_ratio_eq_integral] at hlog
  have hexp := Real.exp_le_exp.mpr
    (show Real.log (planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β)) ≤
        ((S.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
          ∫ u in s₀..β, (1 - normalizedRatio 1 u)) +
        Real.log (TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β) by
      linarith)
  rwa [Real.exp_log hZ0, Real.exp_add, Real.exp_log hZβ] at hexp

/-- Per-site free-energy increment bound `δ_{Λ, S}(s₀; β) ≤ |S| log (Z₁(s₀) / Z₁(β))`
for all `0 ≤ s₀ ≤ β` whenever every `P ∈ S` contains an even torus axis `L μ₀ = 2 M ≥ 4`. -/
theorem anisoMultiPlane_delta_le_log_singlePlaquetteRatio_of_evenPlanes
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D)
    (hEven : ∀ P ∈ S, ∃ μ₀ : Fin 4, (μ₀ = P.1.1 ∨ μ₀ = P.1.2) ∧
      ∃ M : ℕ, L μ₀ = 2 * M ∧ 2 ≤ M)
    {s₀ β : ℝ} (hs₀ : 0 ≤ s₀) (hsβ : s₀ ≤ β) :
    anisoMultiPlaneDelta L S s₀ β ≤
      (S.card : ℝ) * Real.log (wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β) := by
  have hZ0 : 0 < planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β) :=
    planeAnisoPartition_pos L _
  have hZβ : 0 < TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β := by
    rw [← planeAnisoPartition_const_eq_partitionFunction]
    exact planeAnisoPartition_pos L _
  have hV : 0 < (Fintype.card (Site4D L) : ℝ) := card_site4D_pos L
  unfold anisoMultiPlaneDelta
  rw [Real.log_div hZ0.ne' hZβ.ne', div_le_iff₀ hV]
  have hlog := anisoMultiPlane_log_partition_sub_le_of_evenPlanes S hEven hs₀ hsβ
  linarith

/-- Pigeonhole helper: if at least `3` of the `4` coordinate axes of `Λ` are even `≥ 4`
(i.e. at most one axis `μ_odd` fails `L μ = 2 M ≥ 4`, covering both all-even tori and
`1`-odd-axis tori such as `(7, 14, 14, 14)`), then **every** coordinate plane `P` in `4D`
contains an even axis `L μ₀ = 2 M ≥ 4`. -/
theorem evenPlanes_of_atMostOneOddAxis
    {L : Fin 4 → ℕ}
    {μ_odd : Fin 4}
    (hAxes : ∀ μ : Fin 4, μ ≠ μ_odd → ∃ M : ℕ, L μ = 2 * M ∧ 2 ≤ M)
    (S : Finset OrientedPlane4D) :
    ∀ P ∈ S, ∃ μ₀ : Fin 4, (μ₀ = P.1.1 ∨ μ₀ = P.1.2) ∧
      ∃ M : ℕ, L μ₀ = 2 * M ∧ 2 ≤ M := by
  intro P _
  by_cases h1 : P.1.1 = μ_odd
  · have h2 : P.1.2 ≠ μ_odd := by
      intro h2eq
      exact P.2.ne (h1.trans h2eq.symm)
    exact ⟨P.1.2, Or.inr rfl, hAxes P.1.2 h2⟩
  · exact ⟨P.1.1, Or.inl rfl, hAxes P.1.1 h1⟩

/-- **Multi-Plane Free-Energy Increment Corollary**:
On any 4D periodic torus `Λ` where all (or at least `3` of `4`) axes satisfy `L μ = 2 M_μ ≥ 4`,
for any `S : Finset OrientedPlane4D` and all `0 ≤ s₀ ≤ β`:
`δ_{Λ, S}(s₀; β) ≤ |S| log (Z₁(s₀) / Z₁(β))`. -/
theorem anisoMultiPlane_delta_le_log_singlePlaquetteRatio
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEvenAll : ∀ μ : Fin 4, ∃ M : ℕ, L μ = 2 * M ∧ 2 ≤ M)
    (S : Finset OrientedPlane4D) {s₀ β : ℝ} (hs₀ : 0 ≤ s₀) (hsβ : s₀ ≤ β) :
    anisoMultiPlaneDelta L S s₀ β ≤
      (S.card : ℝ) * Real.log (wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β) :=
  anisoMultiPlane_delta_le_log_singlePlaquetteRatio_of_evenPlanes S
    (evenPlanes_of_atMostOneOddAxis (μ_odd := 0) (fun μ _ => hEvenAll μ) S) hs₀ hsβ

/-- **Multi-Plane Partition Upper Bound on Even Tori (`0 ≤ s₀ ≤ β`)**:
`Z_{S, s₀, β}(Λ) ≤ exp(|S| |Λ| ∫_{s₀}^β (1 - normalizedRatio 1 u) du) Z_β(Λ)`. -/
theorem anisoMultiPlane_partition_le_exp_integral
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hEvenAll : ∀ μ : Fin 4, ∃ M : ℕ, L μ = 2 * M ∧ 2 ≤ M)
    (S : Finset OrientedPlane4D) {s₀ β : ℝ} (hs₀ : 0 ≤ s₀) (hsβ : s₀ ≤ β) :
    planeAnisoPartition L (anisoMultiPlaneCoupling S s₀ β) ≤
      Real.exp ((S.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
        ∫ u in s₀..β, (1 - normalizedRatio 1 u)) *
      TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 2 L β :=
  anisoMultiPlane_partition_le_exp_integral_of_evenPlanes S
    (evenPlanes_of_atMostOneOddAxis (μ_odd := 0) (fun μ _ => hEvenAll μ) S) hs₀ hsβ

/-- **Single-Plane Free-Energy Increment Bound (`0 ≤ α ≤ 1, 0 ≤ β`)**:
If plane `P₀` contains at least one even torus axis `L μ₀ = 2 M ≥ 4`, then
`δ_{Λ, P₀}(α; β) ≤ log (Z₁(α β) / Z₁(β))`. -/
theorem anisoOnePlane_delta_le_log_singlePlaquetteRatio
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (P₀ : OrientedPlane4D)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = P₀.1.1 ∨ μ₀ = P₀.1.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) :
    anisoOnePlaneDelta L P₀ α β ≤
      Real.log (wilsonCharacterCoeff 0 (α * β) / wilsonCharacterCoeff 0 β) := by
  have hEven : ∀ P ∈ ({P₀} : Finset OrientedPlane4D),
      ∃ μ₁ : Fin 4, (μ₁ = P.1.1 ∨ μ₁ = P.1.2) ∧ ∃ M₁ : ℕ, L μ₁ = 2 * M₁ ∧ 2 ≤ M₁ := by
    intro P hP
    rcases Finset.mem_singleton.mp hP with rfl
    exact ⟨μ₀, hμ₀, M, heven, hM2⟩
  have h := anisoMultiPlane_delta_le_log_singlePlaquetteRatio_of_evenPlanes
    {P₀} hEven (mul_nonneg hα0 hβ) (mul_le_of_le_one_left hβ hα1)
  simpa [anisoOnePlaneDelta] using h

/-- At `α = 0` (`s₀ = 0`, `0 ≤ β`), `δ_{Λ, P₀}(0; β) ≤ - log Z₁(β)`. -/
theorem anisoOnePlane_delta_zero_le
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (P₀ : OrientedPlane4D)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = P₀.1.1 ∨ μ₀ = P₀.1.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) :
    anisoOnePlaneDelta L P₀ 0 β ≤ -Real.log (wilsonCharacterCoeff 0 β) := by
  have h := anisoOnePlane_delta_le_log_singlePlaquetteRatio P₀ hμ₀ heven hM2
    le_rfl zero_le_one hβ
  simpa [zero_mul, wilsonCharacterCoeff_zero_zero,
    Real.log_inv] using h

/-- **Closed-Form Modified-Bessel Single-Plane Free-Energy Bound (`0 < α ≤ 1, 0 < β`)**:
`δ_{Λ, P₀}(α; β) ≤ (1 - α) β + log (I₁(α β) / (α I₁(β)))`. -/
theorem anisoOnePlane_delta_le_closedForm_bessel
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (P₀ : OrientedPlane4D)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = P₀.1.1 ∨ μ₀ = P₀.1.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) :
    anisoOnePlaneDelta L P₀ α β ≤
      (1 - α) * β +
        Real.log (modifiedBesselI 1 (α * β) / (α * modifiedBesselI 1 β)) := by
  have hαβ : 0 < α * β := mul_pos hα0 hβ
  have hbase := anisoOnePlane_delta_le_log_singlePlaquetteRatio P₀ hμ₀ heven hM2
    hα0.le hα1 hβ.le
  have hratio :
      wilsonCharacterCoeff 0 (α * β) / wilsonCharacterCoeff 0 β =
        Real.exp ((1 - α) * β) *
          (modifiedBesselI 1 (α * β) / (α * modifiedBesselI 1 β)) := by
    rw [wilsonCharacterCoeff_eq_bessel 0 hαβ, wilsonCharacterCoeff_eq_bessel 0 hβ,
      show (1 - α) * β = -(α * β) - (-β) by ring, Real.exp_sub]
    have hIβ : modifiedBesselI 1 β ≠ 0 := (modifiedBesselI_pos 1 hβ).ne'
    have hexp : Real.exp (-β) ≠ 0 := (Real.exp_pos (-β)).ne'
    push_cast
    field_simp [hα0.ne', hβ.ne', hIβ, hexp]
  have hq_pos : 0 < modifiedBesselI 1 (α * β) / (α * modifiedBesselI 1 β) :=
    div_pos (modifiedBesselI_pos 1 hαβ) (mul_pos hα0 (modifiedBesselI_pos 1 hβ))
  rw [hratio, Real.log_mul (Real.exp_pos _).ne' hq_pos.ne', Real.log_exp] at hbase
  exact hbase

/-! ### Computable Rational Riemann Upper Bounds & All-`β ≥ 41 / 20` Term-I KP Certificates -/

/-- Computable left-endpoint rational Riemann upper bound on
`∫_{a}^{b} (1 - normalizedRatio 1 u) du = log (Z₁(a) / Z₁(b))` using `K` uniform subintervals
and depth-`d` continued-fraction lower bounds `(normalizedRationalBounds x_k d 1).1`. -/
def riemannBesselDefectUB (a b : ℚ) (d K : ℕ) : ℚ :=
  ((b - a) / (K : ℚ)) *
    ∑ k ∈ Finset.range K,
      (1 - (normalizedRationalBounds (a + (k : ℚ) * ((b - a) / (K : ℚ))) d 1).1)

/-- Monotone left-endpoint rational enclosure
`∫_{a}^{b} (1 - normalizedRatio 1 u) du ≤ riemannBesselDefectUB a b d K`
for all `0 ≤ a ≤ b` and `K ≥ 1`. -/
theorem integral_one_sub_normalizedRatio_le_riemannUB
    {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (d : ℕ) {K : ℕ} (hK : 0 < K) :
    (∫ u in (a : ℝ)..(b : ℝ), (1 - normalizedRatio 1 u)) ≤
      (riemannBesselDefectUB a b d K : ℝ) := by
  let h : ℚ := (b - a) / (K : ℚ)
  let x : ℕ → ℚ := fun k => a + (k : ℚ) * h
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg K)
  have hx0 : (x 0 : ℝ) = (a : ℝ) := by simp [x]
  have hxK : (x K : ℝ) = (b : ℝ) := by
    have hKq : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hq : x K = b := by dsimp only [x, h]; field_simp [hKq]; ring
    exact_mod_cast hq
  have hf_cont : Continuous (fun u : ℝ => 1 - normalizedRatio 1 u) :=
    continuous_const.sub continuous_normalizedRatio_one
  have hsum :
      (∑ k ∈ Finset.range K, ∫ u in (x k : ℝ)..(x (k + 1) : ℝ), (1 - normalizedRatio 1 u)) =
        ∫ u in (a : ℝ)..(b : ℝ), (1 - normalizedRatio 1 u) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hf_cont.intervalIntegrable _ _), hx0, hxK]
  rw [← hsum]
  calc
    (∑ k ∈ Finset.range K, ∫ u in (x k : ℝ)..(x (k + 1) : ℝ), (1 - normalizedRatio 1 u))
      ≤ ∑ k ∈ Finset.range K,
          (h : ℝ) * (1 - ((normalizedRationalBounds (x k) d 1).1 : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hxk_nn : 0 ≤ x k :=
            add_nonneg ha (mul_nonneg (Nat.cast_nonneg k) hh_nn)
          have hxkR_nn : (0 : ℝ) ≤ (x k : ℝ) := by exact_mod_cast hxk_nn
          have hxk_le_q : x k ≤ x (k + 1) := by
            dsimp only [x]; push_cast; linarith [hh_nn]
          have hxk_le : (x k : ℝ) ≤ (x (k + 1) : ℝ) := by exact_mod_cast hxk_le_q
          have hmono := intervalIntegral.integral_mono_on hxk_le
            (hf_cont.intervalIntegrable _ _)
            (intervalIntegrable_const (μ := volume)
              (c := 1 - ((normalizedRationalBounds (x k) d 1).1 : ℝ)))
            (fun u hu => by
              have hu_nn : 0 ≤ u := hxkR_nn.trans hu.1
              have h1 : ((normalizedRationalBounds (x k) d 1).1 : ℝ) ≤
                  normalizedRatio 1 (x k : ℝ) :=
                (normalizedRatio_mem_rationalBounds hxk_nn d 1).1
              have h2 : normalizedRatio 1 (x k : ℝ) ≤ normalizedRatio 1 u :=
                normalizedRatio_monoOn_nonneg 1 hxkR_nn hu_nn hu.1
              linarith)
          have hconst :
              (∫ _u in (x k : ℝ)..(x (k + 1) : ℝ),
                (1 - ((normalizedRationalBounds (x k) d 1).1 : ℝ))) =
                (h : ℝ) * (1 - ((normalizedRationalBounds (x k) d 1).1 : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            congr 1
            dsimp only [x]
            push_cast
            ring
          exact hmono.trans_eq hconst
    _ = (riemannBesselDefectUB a b d K : ℝ) := by
          rw [← Finset.mul_sum]
          unfold riemannBesselDefectUB
          dsimp only [x, h]
          push_cast
          rfl

/-- Rational upper bound directly on `log (Z₁(a) / Z₁(b))` for `0 ≤ a ≤ b` and `K ≥ 1`. -/
theorem log_wilsonCharacterCoeff_ratio_le_riemannUB
    {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (d : ℕ) {K : ℕ} (hK : 0 < K) :
    Real.log (wilsonCharacterCoeff 0 (a : ℝ) / wilsonCharacterCoeff 0 (b : ℝ)) ≤
      (riemannBesselDefectUB a b d K : ℝ) := by
  rw [log_wilsonCharacterCoeff_ratio_eq_integral]
  exact integral_one_sub_normalizedRatio_le_riemannUB ha hab d hK

/-- **Fixed-`s₀` Monotone Extension to All `β ≥ β₀`**:
Once `1 - r_LB(β₀) ≤ q_c` and `riemannBesselDefectUB s₀ β₀ d K + c ≤ q_c * (β₀ - s₀)`,
the single-plane Cramér margin `q_c * (β - s₀) - log (Z₁(s₀) / Z₁(β)) ≥ c` holds for
all `β ≥ β₀`. -/
theorem fixedEndpoint_cramerMargin_ge_of_beta_ge
    {s₀ β₀ q_c c : ℚ} (hs₀ : 0 ≤ s₀) (hsβ₀ : s₀ ≤ β₀)
    (d : ℕ) {K : ℕ} (hK : 0 < K)
    (hslope : 1 - (normalizedRationalBounds β₀ d 1).1 ≤ q_c)
    (hcert : riemannBesselDefectUB s₀ β₀ d K + c ≤ q_c * (β₀ - s₀))
    {β : ℝ} (hβ : (β₀ : ℝ) ≤ β) :
    (c : ℝ) ≤
      (q_c : ℝ) * (β - (s₀ : ℝ)) -
        Real.log (wilsonCharacterCoeff 0 (s₀ : ℝ) / wilsonCharacterCoeff 0 β) := by
  have hf_cont : Continuous (fun u : ℝ => 1 - normalizedRatio 1 u) :=
    continuous_const.sub continuous_normalizedRatio_one
  rw [log_wilsonCharacterCoeff_ratio_eq_integral,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (s₀ : ℝ) (β₀ : ℝ))
      (hf_cont.intervalIntegrable (β₀ : ℝ) β)]
  have h1 := integral_one_sub_normalizedRatio_le_riemannUB hs₀ hsβ₀ d hK
  have hβ₀_nn : 0 ≤ β₀ := hs₀.trans hsβ₀
  have hβ₀R_nn : (0 : ℝ) ≤ (β₀ : ℝ) := by exact_mod_cast hβ₀_nn
  have hslopeR : 1 - ((normalizedRationalBounds β₀ d 1).1 : ℝ) ≤ (q_c : ℝ) := by
    exact_mod_cast hslope
  have h2 : (∫ u in (β₀ : ℝ)..β, (1 - normalizedRatio 1 u)) ≤
      (β - (β₀ : ℝ)) * (q_c : ℝ) := by
    calc
      (∫ u in (β₀ : ℝ)..β, (1 - normalizedRatio 1 u))
        ≤ ∫ _u in (β₀ : ℝ)..β, (q_c : ℝ) :=
          intervalIntegral.integral_mono_on hβ (hf_cont.intervalIntegrable _ _)
            (intervalIntegrable_const (μ := volume) (c := (q_c : ℝ))) fun u hu => by
              have hu_nn : 0 ≤ u := hβ₀R_nn.trans hu.1
              have hr1 : ((normalizedRationalBounds β₀ d 1).1 : ℝ) ≤
                  normalizedRatio 1 (β₀ : ℝ) :=
                (normalizedRatio_mem_rationalBounds hβ₀_nn d 1).1
              have hr2 : normalizedRatio 1 (β₀ : ℝ) ≤ normalizedRatio 1 u :=
                normalizedRatio_monoOn_nonneg 1 hβ₀R_nn hu_nn hu.1
              linarith
      _ = (β - (β₀ : ℝ)) * (q_c : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have hcertR : (riemannBesselDefectUB s₀ β₀ d K : ℝ) + (c : ℝ) ≤
      (q_c : ℝ) * ((β₀ : ℝ) - (s₀ : ℝ)) := by
    exact_mod_cast hcert
  linarith

/-- **Proportional-`α` Linearly Scaling Extension to All `β ≥ β₀ > 0`**:
Once `riemannBesselDefectUB (α * β₀) β₀ d K + c ≤ q_c * (1 - α) * β₀`, the rescaled Cramér
margin `q_c * (1 - α) * β - log (Z₁(α β) / Z₁(β)) ≥ c * (β / β₀)` holds for all `β ≥ β₀`
(growing linearly `∝ β` in the weak-coupling continuum limit). -/
theorem proportionalEndpoint_cramerMargin_ge_of_beta_ge
    {α β₀ q_c c : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ₀ : 0 < β₀)
    (d : ℕ) {K : ℕ} (hK : 0 < K)
    (hcert : riemannBesselDefectUB (α * β₀) β₀ d K + c ≤ q_c * (1 - α) * β₀)
    {β : ℝ} (hβ : (β₀ : ℝ) ≤ β) :
    (c : ℝ) * (β / (β₀ : ℝ)) ≤
      (q_c : ℝ) * (1 - (α : ℝ)) * β -
        Real.log (wilsonCharacterCoeff 0 ((α : ℝ) * β) / wilsonCharacterCoeff 0 β) := by
  have hβ₀R : (0 : ℝ) < (β₀ : ℝ) := by exact_mod_cast hβ₀
  have hβ_pos : 0 < β := hβ₀R.trans_le hβ
  set r : ℝ := β / (β₀ : ℝ)
  have hr_ge : 1 ≤ r := (one_le_div hβ₀R).mpr hβ
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  let G : ℝ → ℝ := fun v => -(1 / r) * Real.log (wilsonCharacterCoeff 0 (r * v))
  have hG_deriv : ∀ v ∈ Set.uIcc (((α * β₀ : ℚ) : ℝ)) (β₀ : ℝ),
      HasDerivAt G (1 - normalizedRatio 1 (r * v)) v := by
    intro v _
    have h1 := (hasDerivAt_log_wilsonCharacterCoeff_zero_all (r * v)).comp v
      ((hasDerivAt_id' v).const_mul r)
    have h2 := h1.const_mul (-(1 / r))
    refine h2.congr_deriv ?_
    field_simp [hr_pos.ne']
  have hf_cont : Continuous (fun v : ℝ => 1 - normalizedRatio 1 (r * v)) :=
    continuous_const.sub (continuous_normalizedRatio_one.comp (continuous_const.mul continuous_id))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (hf_cont.intervalIntegrable _ _)
  have hr_end1 : r * (β₀ : ℝ) = β := div_mul_cancel₀ β hβ₀R.ne'
  have hr_end0 : r * (((α * β₀ : ℚ) : ℝ)) = (α : ℝ) * β := by
    push_cast
    dsimp only [r]
    field_simp [hβ₀R.ne']
  have hG_diff :
      G (β₀ : ℝ) - G (((α * β₀ : ℚ) : ℝ)) =
        (1 / r) * Real.log (wilsonCharacterCoeff 0 ((α : ℝ) * β) /
          wilsonCharacterCoeff 0 β) := by
    dsimp only [G]
    rw [hr_end1, hr_end0,
      Real.log_div (wilsonCharacterCoeff_zero_pos_all _).ne'
        (wilsonCharacterCoeff_zero_pos_all _).ne']
    ring
  rw [hG_diff] at hFTC
  have ha_nn : 0 ≤ α * β₀ := mul_nonneg hα0 hβ₀.le
  have hab : α * β₀ ≤ β₀ := mul_le_of_le_one_left hβ₀.le hα1
  have habR : (((α * β₀ : ℚ) : ℝ)) ≤ (β₀ : ℝ) := by exact_mod_cast hab
  have haR_nn : (0 : ℝ) ≤ (((α * β₀ : ℚ) : ℝ)) := by exact_mod_cast ha_nn
  have hf0_cont : Continuous (fun v : ℝ => 1 - normalizedRatio 1 v) :=
    continuous_const.sub continuous_normalizedRatio_one
  have hint_le :
      (∫ v in (((α * β₀ : ℚ) : ℝ))..(β₀ : ℝ), (1 - normalizedRatio 1 (r * v))) ≤
        (riemannBesselDefectUB (α * β₀) β₀ d K : ℝ) := by
    refine (intervalIntegral.integral_mono_on habR
      (hf_cont.intervalIntegrable _ _)
      (hf0_cont.intervalIntegrable _ _)
      fun v hv => ?_).trans
      (integral_one_sub_normalizedRatio_le_riemannUB ha_nn hab d hK)
    have hv_nn : 0 ≤ v := haR_nn.trans hv.1
    have hrv_ge : v ≤ r * v := le_mul_of_one_le_left hv_nn hr_ge
    have hmono := normalizedRatio_monoOn_nonneg 1 hv_nn (hv_nn.trans hrv_ge) hrv_ge
    linarith
  rw [hFTC] at hint_le
  have hlog_le :
      Real.log (wilsonCharacterCoeff 0 ((α : ℝ) * β) / wilsonCharacterCoeff 0 β) ≤
        r * (riemannBesselDefectUB (α * β₀) β₀ d K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hint_le hr_pos.le
    have hcancel : r * ((1 / r) *
        Real.log (wilsonCharacterCoeff 0 ((α : ℝ) * β) / wilsonCharacterCoeff 0 β)) =
        Real.log (wilsonCharacterCoeff 0 ((α : ℝ) * β) / wilsonCharacterCoeff 0 β) := by
      field_simp [hr_pos.ne']
    rwa [hcancel] at hmul
  have hcertR : (riemannBesselDefectUB (α * β₀) β₀ d K : ℝ) + (c : ℝ) ≤
      (q_c : ℝ) * (1 - (α : ℝ)) * (β₀ : ℝ) := by
    exact_mod_cast hcert
  have hmul_cert := mul_le_mul_of_nonneg_left hcertR hr_pos.le
  have hq_eq : r * ((q_c : ℝ) * (1 - (α : ℝ)) * (β₀ : ℝ)) =
      (q_c : ℝ) * (1 - (α : ℝ)) * β := by
    dsimp only [r]
    field_simp [hβ₀R.ne']
  linarith

private theorem cubic_taylor_le_exp {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have hquad : ∀ u : ℝ, 0 ≤ u → 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    intro u hu
    let f₂ : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
    have hf₂_der : ∀ t : ℝ, HasDerivAt f₂ (Real.exp t - (1 + t)) t := by
      intro t
      have hp : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2) (1 + t) t := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
        exact (((hasDerivAt_id' t).const_add 1).add hsq).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp t).sub hp
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (continuous_iff_continuousAt.mpr fun t => (hf₂_der t).continuousAt).continuousOn
      (fun t _ => (hf₂_der t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hf₂_der t).deriv]
        linarith [Real.add_one_le_exp t])
    have h0u : f₂ 0 ≤ f₂ u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp only [f₂] at h0u
    norm_num at h0u
    linarith
  let f₃ : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hf₃_der : ∀ t : ℝ, HasDerivAt f₃ (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
    intro t
    have hp : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 + x ^ 3 / 6)
        (1 + t + t ^ 2 / 2) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have hcb : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (t ^ 2 / 2) t := by
        simpa using ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
      exact ((((hasDerivAt_id' t).const_add 1).add hsq).add hcb).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp t).sub hp
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    (continuous_iff_continuousAt.mpr fun t => (hf₃_der t).continuousAt).continuousOn
    (fun t _ => (hf₃_der t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht_nn : 0 ≤ t := (interior_subset ht).1
      rw [(hf₃_der t).deriv]
      linarith [hquad t ht_nn])
  have h0y : f₃ 0 ≤ f₃ y := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  dsimp only [f₃] at h0y
  norm_num at h0y
  linarith

private theorem kp_exp_factor_lt_one {M rate : ℝ}
    {y : ℝ} (hy : 0 ≤ y)
    (hrate : 1 + 8 * y ≤ 16 * rate)
    (hpow : M < (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ^ 8) :
    M * Real.exp 1 * Real.exp (-16 * rate) < 1 := by
  have hexp_pow : (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ^ 8 ≤ Real.exp (8 * y) := by
    calc
      (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ^ 8
        ≤ (Real.exp y) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (cubic_taylor_le_exp hy) 8
      _ = Real.exp (8 * y) := by
          rw [← Real.exp_nat_mul]
          norm_num
  have hM_lt : M < Real.exp (8 * y) := hpow.trans_le hexp_pow
  have hexp_le : Real.exp (8 * y) ≤ Real.exp (16 * rate - 1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hM_lt2 : M < Real.exp (16 * rate - 1) := hM_lt.trans_le hexp_le
  have hpos : 0 < Real.exp (1 - 16 * rate) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_right hM_lt2 hpos
  rw [← Real.exp_add, show (16 * rate - 1) + (1 - 16 * rate) = 0 by ring,
    Real.exp_zero] at hmul
  calc
    M * Real.exp 1 * Real.exp (-16 * rate)
      = M * (Real.exp 1 * Real.exp (-16 * rate)) := by ring
    _ = M * Real.exp (1 - 16 * rate) := by
        rw [← Real.exp_add, show (1 : ℝ) + (-16 * rate) = 1 - 16 * rate by ring]
    _ < 1 := hmul

/-- **Term-I KP-1a (Fixed Single-Plane `q_c = 47 / 50 = 0.94`, Fixed `s₀ = 3 / 10`, All `β ≥ 41 / 20`)**:
For any plane `P₀` containing an even torus axis `L μ₀ = 2 M ≥ 4` and all `β ≥ 41 / 20 = 2.05`,
the per-site Cramér margin satisfies `(47 / 50) (β - 3 / 10) - δ_{Λ, {P₀}}(3 / 10; β) ≥ 34 / 100`
and the `2⁴`-cell (`16`-site) Kotecký–Preiss weight satisfies `80 * e * exp(-16 * margin) < 1`. -/
theorem termI_kp1a_fixedOnePlane_094
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (P₀ : OrientedPlane4D)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = P₀.1.1 ∨ μ₀ = P₀.1.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : (41 / 20 : ℝ) ≤ β) :
    (34 / 100 : ℝ) ≤
        (47 / 50 : ℝ) * (β - 3 / 10) - anisoMultiPlaneDelta L {P₀} (3 / 10) β ∧
      (80 : ℝ) * Real.exp 1 *
        Real.exp (-16 * ((47 / 50 : ℝ) * (β - 3 / 10) -
          anisoMultiPlaneDelta L {P₀} (3 / 10) β)) < 1 := by
  have hEven : ∀ P ∈ ({P₀} : Finset OrientedPlane4D),
      ∃ μ₁ : Fin 4, (μ₁ = P.1.1 ∨ μ₁ = P.1.2) ∧ ∃ M₁ : ℕ, L μ₁ = 2 * M₁ ∧ 2 ≤ M₁ := by
    intro P hP; rcases Finset.mem_singleton.mp hP with rfl; exact ⟨μ₀, hμ₀, M, heven, hM2⟩
  have hdelta := anisoMultiPlane_delta_le_log_singlePlaquetteRatio_of_evenPlanes (L := L)
    {P₀} hEven (s₀ := 3 / 10) (β := β) (by norm_num) (by linarith)
  rw [Finset.card_singleton, Nat.cast_one, one_mul] at hdelta
  have hcramer := fixedEndpoint_cramerMargin_ge_of_beta_ge
    (s₀ := 3 / 10) (β₀ := 41 / 20) (q_c := 47 / 50) (c := 34 / 100)
    (by norm_num) (by norm_num) 2 (K := 12) (by decide)
    (by norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep])
    (by norm_num [riemannBesselDefectUB, normalizedRationalBounds, adjacentRationalBounds,
      adjacentRationalStep, Finset.sum_range_succ])
    (by simpa using hβ)
  have hrate : (34 / 100 : ℝ) ≤
      (47 / 50 : ℝ) * (β - 3 / 10) - anisoMultiPlaneDelta L {P₀} (3 / 10) β := by
    norm_num at hcramer ⊢
    linarith
  refine ⟨hrate, kp_exp_factor_lt_one (y := 111 / 200) (by norm_num)
    (by linarith) (by norm_num)⟩

/-- **Term-I KP-1b (Proportional Single-Plane `q_c = 47 / 50 = 0.94`, `α = 1 / 5`, All `β ≥ 41 / 20`)**:
For any plane `P₀` containing an even torus axis `L μ₀ = 2 M ≥ 4` and all `β ≥ 41 / 20 = 2.05`,
`(47 / 50) (1 - 1 / 5) β - δ_{Λ, P₀}(1 / 5; β) ≥ (34 / 100) * (β / (41 / 20))` (linearly growing
in `β`) and `80 * e * exp(-16 * margin) < 1`. -/
theorem termI_kp1b_propOnePlane_094
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (P₀ : OrientedPlane4D)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = P₀.1.1 ∨ μ₀ = P₀.1.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : (41 / 20 : ℝ) ≤ β) :
    (34 / 100 : ℝ) * (β / (41 / 20 : ℝ)) ≤
        (47 / 50 : ℝ) * (1 - 1 / 5) * β - anisoOnePlaneDelta L P₀ (1 / 5) β ∧
      (80 : ℝ) * Real.exp 1 *
        Real.exp (-16 * ((47 / 50 : ℝ) * (1 - 1 / 5) * β -
          anisoOnePlaneDelta L P₀ (1 / 5) β)) < 1 := by
  have hdelta := anisoOnePlane_delta_le_log_singlePlaquetteRatio (L := L) P₀ hμ₀ heven hM2
    (α := 1 / 5) (β := β) (by norm_num) (by norm_num) (by linarith)
  have hcramer := proportionalEndpoint_cramerMargin_ge_of_beta_ge
    (α := 1 / 5) (β₀ := 41 / 20) (q_c := 47 / 50) (c := 34 / 100)
    (by norm_num) (by norm_num) (by norm_num) 2 (K := 12) (by decide)
    (by norm_num [riemannBesselDefectUB, normalizedRationalBounds, adjacentRationalBounds,
      adjacentRationalStep, Finset.sum_range_succ])
    (by simpa using hβ)
  have hrate_scaled : (34 / 100 : ℝ) * (β / (41 / 20 : ℝ)) ≤
      (47 / 50 : ℝ) * (1 - 1 / 5) * β - anisoOnePlaneDelta L P₀ (1 / 5) β := by
    norm_num at hcramer ⊢
    linarith
  have hratio_ge : (1 : ℝ) ≤ β / (41 / 20 : ℝ) := (one_le_div (by norm_num)).mpr hβ
  have hrate_floor : (34 / 100 : ℝ) ≤
      (47 / 50 : ℝ) * (1 - 1 / 5) * β - anisoOnePlaneDelta L P₀ (1 / 5) β := by
    nlinarith
  refine ⟨hrate_scaled, kp_exp_factor_lt_one (y := 111 / 200) (by norm_num)
    (by linarith) (by norm_num)⟩

/-- **Term-I KP-2 (1-Plane Localized 4-Tube `q_c = 61 / 50 = 1.22`, `s₀ = 0`, All `β ≥ 41 / 20`)**:
Across all `6` coordinate planes (`6 * 80 * e` union factor), for all `β ≥ 41 / 20 = 2.05`,
`(61 / 50) β - δ_{Λ, P₀}(0; β) ≥ 85 / 100` (`≥ 45 / 100`) and
`6 * 80 * e * exp(-16 * margin) < 1`. -/
theorem termI_kp2_onePlaneFourTube_122
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (P₀ : OrientedPlane4D)
    {μ₀ : Fin 4} (hμ₀ : μ₀ = P₀.1.1 ∨ μ₀ = P₀.1.2)
    {M : ℕ} (heven : L μ₀ = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : (41 / 20 : ℝ) ≤ β) :
    (85 / 100 : ℝ) ≤ (61 / 50 : ℝ) * β - anisoOnePlaneDelta L P₀ 0 β ∧
      (6 * 80 : ℝ) * Real.exp 1 *
        Real.exp (-16 * ((61 / 50 : ℝ) * β - anisoOnePlaneDelta L P₀ 0 β)) < 1 := by
  have hdelta := anisoOnePlane_delta_zero_le (L := L) P₀ hμ₀ heven hM2 (β := β) (by linarith)
  have hcramer := fixedEndpoint_cramerMargin_ge_of_beta_ge
    (s₀ := 0) (β₀ := 41 / 20) (q_c := 61 / 50) (c := 85 / 100)
    (by norm_num) (by norm_num) 2 (K := 6) (by decide)
    (by norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep])
    (by norm_num [riemannBesselDefectUB, normalizedRationalBounds, adjacentRationalBounds,
      adjacentRationalStep, Finset.sum_range_succ])
    (by simpa using hβ)
  have hrate : (85 / 100 : ℝ) ≤ (61 / 50 : ℝ) * β - anisoOnePlaneDelta L P₀ 0 β := by
    norm_num at hcramer ⊢
    linarith
  refine ⟨hrate, kp_exp_factor_lt_one (y := 63 / 40) (by norm_num)
    (by linarith) (by norm_num)⟩

/-- **Term-I KP-3 (2-Plane Non-Abelian Commutator Pair `q_c = 47 / 50 = 0.94`, `|S| = 2`,
`s₀ = 3 / 10`, All `β ≥ 41 / 20`)**:
Across all `15` coordinate plane-pairs (`15 * 80 * e` union factor), for any `S` with `S.card = 2`
each touching an even axis `L μ₀ = 2 M ≥ 4` and all `β ≥ 41 / 20 = 2.05`,
`2 * (47 / 50) (β - 3 / 10) - δ_{Λ, S}(3 / 10; β) ≥ 68 / 100` (`≥ 51 / 100`) and
`15 * 80 * e * exp(-16 * margin) < 1`. -/
theorem termI_kp3_twoPlaneCommutator_094
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset OrientedPlane4D) (hcard : S.card = 2)
    (hEven : ∀ P ∈ S, ∃ μ₀ : Fin 4, (μ₀ = P.1.1 ∨ μ₀ = P.1.2) ∧
      ∃ M : ℕ, L μ₀ = 2 * M ∧ 2 ≤ M)
    {β : ℝ} (hβ : (41 / 20 : ℝ) ≤ β) :
    (68 / 100 : ℝ) ≤
        2 * (47 / 50 : ℝ) * (β - 3 / 10) - anisoMultiPlaneDelta L S (3 / 10) β ∧
      (15 * 80 : ℝ) * Real.exp 1 *
        Real.exp (-16 * (2 * (47 / 50 : ℝ) * (β - 3 / 10) -
          anisoMultiPlaneDelta L S (3 / 10) β)) < 1 := by
  have hdelta := anisoMultiPlane_delta_le_log_singlePlaquetteRatio_of_evenPlanes (L := L)
    S hEven (s₀ := 3 / 10) (β := β) (by norm_num) (by linarith)
  rw [hcard, Nat.cast_ofNat] at hdelta
  have hcramer := fixedEndpoint_cramerMargin_ge_of_beta_ge
    (s₀ := 3 / 10) (β₀ := 41 / 20) (q_c := 47 / 50) (c := 34 / 100)
    (by norm_num) (by norm_num) 2 (K := 12) (by decide)
    (by norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep])
    (by norm_num [riemannBesselDefectUB, normalizedRationalBounds, adjacentRationalBounds,
      adjacentRationalStep, Finset.sum_range_succ])
    (by simpa using hβ)
  have hrate : (68 / 100 : ℝ) ≤
      2 * (47 / 50 : ℝ) * (β - 3 / 10) - anisoMultiPlaneDelta L S (3 / 10) β := by
    norm_num at hcramer ⊢
    linarith
  refine ⟨hrate, kp_exp_factor_lt_one (y := 247 / 200) (by norm_num)
    (by linarith) (by norm_num)⟩

/-- **Term-I KP-4 (6-Plane `96`-Plaquette `2⁴`-Cell Average `q_c = 47 / 50 = 0.94`, `s₀ = 0`,
All `β ≥ 41 / 20`)**:
On any 4D periodic torus `Λ` with at least `3` even axes `≥ 4`, for `S = Finset.univ` (`|S| = 6`)
and all `β ≥ 41 / 20 = 2.05`,
`6 * (47 / 50) β - δ_{Λ, univ}(0; β) ≥ 171 / 100` (`≥ 34 / 100`) and
`80 * e * exp(-16 * margin) < 1`. -/
theorem termI_kp4_sixPlaneCell96_094
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ_odd : Fin 4}
    (hAxes : ∀ μ : Fin 4, μ ≠ μ_odd → ∃ M : ℕ, L μ = 2 * M ∧ 2 ≤ M)
    {β : ℝ} (hβ : (41 / 20 : ℝ) ≤ β) :
    (171 / 100 : ℝ) ≤
        6 * (47 / 50 : ℝ) * β -
          anisoMultiPlaneDelta L (Finset.univ : Finset OrientedPlane4D) 0 β ∧
      (80 : ℝ) * Real.exp 1 *
        Real.exp (-16 * (6 * (47 / 50 : ℝ) * β -
          anisoMultiPlaneDelta L (Finset.univ : Finset OrientedPlane4D) 0 β)) < 1 := by
  have hEven := evenPlanes_of_atMostOneOddAxis hAxes (Finset.univ : Finset OrientedPlane4D)
  have hdelta := anisoMultiPlane_delta_le_log_singlePlaquetteRatio_of_evenPlanes (L := L)
    (Finset.univ : Finset OrientedPlane4D) hEven (s₀ := 0) (β := β) le_rfl (by linarith)
  have hcard6 : (Finset.univ : Finset OrientedPlane4D).card = 6 := by
    rw [Finset.card_univ, card_orientedPlane4D]
  rw [hcard6, Nat.cast_ofNat] at hdelta
  simp only [wilsonCharacterCoeff_zero_zero, one_div, Real.log_inv] at hdelta
  have hcramer := fixedEndpoint_cramerMargin_ge_of_beta_ge
    (s₀ := 0) (β₀ := 41 / 20) (q_c := 47 / 50) (c := 57 / 200)
    (by norm_num) (by norm_num) 2 (K := 6) (by decide)
    (by norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep])
    (by norm_num [riemannBesselDefectUB, normalizedRationalBounds, adjacentRationalBounds,
      adjacentRationalStep, Finset.sum_range_succ])
    (by simpa using hβ)
  have hrate : (171 / 100 : ℝ) ≤
      6 * (47 / 50 : ℝ) * β -
        anisoMultiPlaneDelta L (Finset.univ : Finset OrientedPlane4D) 0 β := by
    norm_num at hcramer ⊢
    linarith
  refine ⟨hrate, kp_exp_factor_lt_one (y := 111 / 200) (by norm_num)
    (by linarith) (by norm_num)⟩

end TruthMines.YangMills4DMassGap
