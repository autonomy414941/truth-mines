import TruthMines.QuquartPPTSchmidtNumber.SchurGraphGaugeAndHyperplane

/-!
# Universal `I_3`-Schur `2`-Positive Lift No-Go Theorems Across All `54`-Parameter Couplings `D' : Fin 3 → M_3(ℂ)`

Proves unconditional `2`-positive `I_3`-Schur lift impossibility theorems for Yang–Leung–Tang
Question 3.9 (`M_PPT(3, 4)`) across arbitrary couplings `D' : Fin 3 → M_3(ℂ)`:
* `not_isTwoPositive_choiIdentityLift_choiKyeLeeMap`: eliminates the generalized Choi–Kye–Lee
  family `Φ_{[a, b, c]}` for all `6a + b + c < 10`, `0 ≤ 2a + 2 - b - c` via discrete
  grid-plaquette `ℂP¹` winding-number obstruction.
* `not_isTwoPositive_choiIdentityLift_of_fourDim_neg_subspace`: eliminates all maps with Morse
  index `≥ 4` via algebraic quartic `ℂP²` subspace-hyperplane intersection.
* `not_isTwoPositive_choiIdentityLift_of_five_family_witness` &
  `not_isTwoPositive_choiIdentityLift_upbWitness`: eliminates all `5`-element orthogonal and
  non-orthogonal `3 ⊗ 3` UPB Terhal–Horodecki witness maps.
* `not_isTwoPositive_choiIdentityLift_of_slice_twoDim_neg`: eliminates all maps with slice second
  eigenvalue `λ_2(C_u) < 0` at any nonzero direction `u ∈ ℂ³ \ {0}`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 3: Universal topological `ℂP¹` winding-number obstruction & Choi–Kye–Lee elimination -/

private theorem star_sum_conjTranspose_mulVec_dotProduct {d : ℕ}
    (D' : Fin d → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin d × Fin 3 → ℂ) (v : Fin 3 → ℂ) :
    star (∑ i : Fin d, (D' i)ᴴ.mulVec (fun b => φ (i, b))) ⬝ᵥ v =
      ∑ p : Fin d × Fin 3, star (φ p) * ((D' p.1).mulVec v) p.2 := by
  rw [Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.sum_apply,
    Pi.star_apply, star_sum, star_mul', star_star]
  calc
    (∑ c : Fin 3, (∑ i : Fin d, ∑ b : Fin 3, D' i b c * star (φ (i, b))) * v c)
        = ∑ c : Fin 3, ∑ i : Fin d, ∑ b : Fin 3, D' i b c * star (φ (i, b)) * v c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin d, ∑ c : Fin 3, ∑ b : Fin 3, D' i b c * star (φ (i, b)) * v c :=
          Finset.sum_comm
    _ = ∑ i : Fin d, ∑ b : Fin 3, ∑ c : Fin 3, D' i b c * star (φ (i, b)) * v c :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ b : Fin 3, star (φ (i, b)) * ∑ c : Fin 3, D' i b c * v c := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring

/-- **Universal Topological `ℂP¹` Winding-Number Obstruction for `St(2, 3)` Coupling Hyperplanes**:
for *any* coupling family `D' : Fin 3 → M_3(ℂ)` (with no structural hypothesis on `D'`), *any* map
`κ' : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` nonnegative on all coupling hyperplanes `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ`, *any*
projective line `z ↦ z • u_0 + u_1` (`u_0 ≠ 0`, `∀ z, z • u_0 + u_1 ≠ 0`), and *any* continuous
degree-`0` family `ψ : ℂ → (Fin 3 × Fin 3 → ℂ)` with `ψ(z) ∈ ℂ³ ⊗ (z • u_0 + u_1)ᗮ` converging
coordinatewise to `ψ_∞ ∈ ℂ³ ⊗ u_0ᗮ` as `‖z‖ → ∞`, `choiMatrix κ'` cannot be strictly negative on
`ψ_∞` and on `ψ(z)` for every `z ∈ ℂ`. -/
theorem exists_hyperplane_nonneg_point_along_projective_line
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hHyp : ∀ (u : Fin 3 → ℂ), u ≠ 0 → ∀ (φ : Fin 3 × Fin 3 → ℂ),
      (∀ i : Fin 3, star u ⬝ᵥ (fun b => φ (i, b)) = 0) →
      star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => φ (i, b))) = 0 →
      0 ≤ (star φ ⬝ᵥ (choiMatrix κ').mulVec φ).re)
    {u₀ u₁ : Fin 3 → ℂ} (hu₀ : u₀ ≠ 0)
    (hu_ne : ∀ z : ℂ, z • u₀ + u₁ ≠ 0)
    (ψ : ℂ → Fin 3 × Fin 3 → ℂ)
    (ψ_inf : Fin 3 × Fin 3 → ℂ)
    (hψ_cont : ∀ p : Fin 3 × Fin 3, Continuous (fun z => ψ z p))
    (hslice : ∀ (z : ℂ) (i : Fin 3), star (z • u₀ + u₁) ⬝ᵥ (fun b => ψ z (i, b)) = 0)
    (hslice_inf : ∀ i : Fin 3, star u₀ ⬝ᵥ (fun b => ψ_inf (i, b)) = 0)
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ z : ℂ, R ≤ ‖z‖ → ∀ p : Fin 3 × Fin 3, ‖ψ z p - ψ_inf p‖ < ε) :
    0 ≤ (star ψ_inf ⬝ᵥ (choiMatrix κ').mulVec ψ_inf).re ∨
      ∃ z : ℂ, 0 ≤ (star (ψ z) ⬝ᵥ (choiMatrix κ').mulVec (ψ z)).re := by
  let g₀ : ℂ → ℂ := fun z => ∑ p : Fin 3 × Fin 3, star (ψ z p) * ((D' p.1).mulVec u₀) p.2
  let g₁ : ℂ → ℂ := fun z => ∑ p : Fin 3 × Fin 3, star (ψ z p) * ((D' p.1).mulVec u₁) p.2
  let c_inf : ℂ := ∑ p : Fin 3 × Fin 3, star (ψ_inf p) * ((D' p.1).mulVec u₀) p.2
  by_cases hc : c_inf = 0
  · refine Or.inl (hHyp u₀ hu₀ ψ_inf hslice_inf ?_)
    have hconj : star (star (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ_inf (i, b))) ⬝ᵥ u₀) =
        star u₀ ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ_inf (i, b))) := by
      simp [dotProduct, mul_comm]
    rw [← hconj, star_sum_conjTranspose_mulVec_dotProduct]
    change star c_inf = 0
    rw [hc, star_zero]
  · right
    have hc_norm : 0 < ‖c_inf‖ := norm_pos_iff.mpr hc
    let B₀ : ℝ := 1 + ∑ p : Fin 3 × Fin 3, ‖((D' p.1).mulVec u₀) p.2‖
    have hB₀_pos : 0 < B₀ := by
      have hnn : 0 ≤ ∑ p : Fin 3 × Fin 3, ‖((D' p.1).mulVec u₀) p.2‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      dsimp [B₀]; linarith
    let ε₀ : ℝ := ‖c_inf‖ / (4 * B₀)
    have hε₀_pos : 0 < ε₀ := div_pos hc_norm (mul_pos (by norm_num) hB₀_pos)
    obtain ⟨R₁, hR₁_pos, hR₁_bd⟩ := hlim ε₀ hε₀_pos
    let K₁ : ℝ := ∑ p : Fin 3 × Fin 3, (‖ψ_inf p‖ + ε₀) * ‖((D' p.1).mulVec u₁) p.2‖
    have hK₁_nn : 0 ≤ K₁ := Finset.sum_nonneg fun p _ =>
      mul_nonneg (by linarith [norm_nonneg (ψ_inf p)]) (norm_nonneg _)
    let R : ℝ := max R₁ (1 + (4 * K₁) / ‖c_inf‖)
    have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos (le_max_left _ _)
    let f : ℂ → ℂ := fun z => star c_inf * (z * g₀ z + g₁ z)
    have hg₀_cont : Continuous g₀ :=
      continuous_finsetSum _ fun p _ => (continuous_star.comp (hψ_cont p)).mul continuous_const
    have hg₁_cont : Continuous g₁ :=
      continuous_finsetSum _ fun p _ => (continuous_star.comp (hψ_cont p)).mul continuous_const
    have hf_cont : Continuous f :=
      continuous_const.mul ((continuous_id.mul hg₀_cont).add hg₁_cont)
    obtain ⟨z_star, hz_zero⟩ := exists_zero_of_winding_asymptotic hf_cont hR_pos
      (m := 1) (by decide : (1 : ℤ) ≠ 0) fun θ => by
        let eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
        let zθ : ℂ := (R : ℂ) * eθ
        have heθ_norm : ‖eθ‖ = 1 := by
          dsimp [eθ]
          exact Complex.norm_exp_ofReal_mul_I θ
        have hR_norm : ‖(R : ℂ)‖ = R := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
        have hzθ_norm : ‖zθ‖ = R := by
          dsimp [zθ]
          rw [norm_mul, heθ_norm, mul_one, hR_norm]
        have hR₁_le : R₁ ≤ ‖zθ‖ := by rw [hzθ_norm]; exact le_max_left _ _
        have hg₀_diff : ‖g₀ zθ - c_inf‖ ≤ ‖c_inf‖ / 4 := by
          have hsub : g₀ zθ - c_inf =
              ∑ p : Fin 3 × Fin 3,
                star (ψ zθ p - ψ_inf p) * ((D' p.1).mulVec u₀) p.2 := by
            change (∑ p : Fin 3 × Fin 3, star (ψ zθ p) * ((D' p.1).mulVec u₀) p.2) -
              (∑ p : Fin 3 × Fin 3, star (ψ_inf p) * ((D' p.1).mulVec u₀) p.2) = _
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => by rw [star_sub, sub_mul]
          rw [hsub]
          calc
            ‖∑ p : Fin 3 × Fin 3, star (ψ zθ p - ψ_inf p) * ((D' p.1).mulVec u₀) p.2‖
                ≤ ∑ p : Fin 3 × Fin 3,
                    ‖star (ψ zθ p - ψ_inf p) * ((D' p.1).mulVec u₀) p.2‖ := norm_sum_le _ _
            _ = ∑ p : Fin 3 × Fin 3,
                  ‖ψ zθ p - ψ_inf p‖ * ‖((D' p.1).mulVec u₀) p.2‖ := by
                refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
            _ ≤ ∑ p : Fin 3 × Fin 3, ε₀ * ‖((D' p.1).mulVec u₀) p.2‖ :=
                Finset.sum_le_sum fun p _ =>
                  mul_le_mul_of_nonneg_right (le_of_lt (hR₁_bd zθ hR₁_le p)) (norm_nonneg _)
            _ = ε₀ * ∑ p : Fin 3 × Fin 3, ‖((D' p.1).mulVec u₀) p.2‖ :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ε₀ * B₀ := by
                refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε₀_pos)
                dsimp [B₀]; linarith
            _ = ‖c_inf‖ / 4 := by
                dsimp [ε₀]
                field_simp [ne_of_gt hB₀_pos]
        have hg₁_bd : ‖g₁ zθ‖ ≤ K₁ := by
          calc
            ‖g₁ zθ‖ ≤ ∑ p : Fin 3 × Fin 3, ‖star (ψ zθ p) * ((D' p.1).mulVec u₁) p.2‖ :=
              norm_sum_le _ _
            _ = ∑ p : Fin 3 × Fin 3, ‖ψ zθ p‖ * ‖((D' p.1).mulVec u₁) p.2‖ := by
              refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
            _ ≤ K₁ := by
              refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have htri : ‖ψ zθ p‖ ≤ ‖ψ_inf p‖ + ‖ψ zθ p - ψ_inf p‖ := by
                have h1 : ψ zθ p = ψ_inf p + (ψ zθ p - ψ_inf p) := by ring
                conv_lhs => rw [h1]
                exact norm_add_le _ _
              linarith [hR₁_bd zθ hR₁_le p]
        let sθ : ℂ := star (Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
        have hsθ_eq : sθ = star eθ := by
          change star (Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) = star eθ
          congr 1
          have h1 : (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by simp
          rw [h1]
        have hexp_cancel : sθ * zθ = (R : ℂ) := by
          rw [hsθ_eq]
          have hst : star eθ = Complex.exp (-((θ : ℂ) * Complex.I)) := by
            change star (Complex.exp ((θ : ℂ) * Complex.I)) = _
            rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
              Complex.conj_I, mul_neg]
          dsimp [zθ]
          calc
            star eθ * ((R : ℂ) * eθ) = (R : ℂ) * (star eθ * eθ) := by ring
            _ = (R : ℂ) * 1 := by
              rw [hst, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
            _ = (R : ℂ) := mul_one _
        have hsθ_norm : ‖sθ‖ = 1 := by
          rw [hsθ_eq, norm_star, heθ_norm]
        have hprod_expand :
            sθ * f zθ =
              (R : ℂ) * (star c_inf * c_inf) +
              (R : ℂ) * (star c_inf * (g₀ zθ - c_inf)) +
              sθ * (star c_inf * g₁ zθ) := by
          have hf_def : f zθ = star c_inf * (zθ * g₀ zθ + g₁ zθ) := rfl
          rw [hf_def]
          have hz_s : sθ * (star c_inf * (zθ * g₀ zθ + g₁ zθ)) =
              (sθ * zθ) * (star c_inf * g₀ zθ) + sθ * (star c_inf * g₁ zθ) := by ring
          rw [hz_s, hexp_cancel]
          ring
        have hmain_re : ((R : ℂ) * (star c_inf * c_inf)).re = R * ‖c_inf‖ ^ 2 := by
          have hcc : star c_inf * c_inf = ((‖c_inf‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hcc]
          norm_cast
        have herr₁_re : |((R : ℂ) * (star c_inf * (g₀ zθ - c_inf))).re| ≤ R * ‖c_inf‖ ^ 2 / 4 := by
          calc
            |((R : ℂ) * (star c_inf * (g₀ zθ - c_inf))).re|
                ≤ ‖(R : ℂ) * (star c_inf * (g₀ zθ - c_inf))‖ := Complex.abs_re_le_norm _
            _ = R * (‖c_inf‖ * ‖g₀ zθ - c_inf‖) := by
                rw [norm_mul, norm_mul, norm_star, hR_norm]
            _ ≤ R * (‖c_inf‖ * (‖c_inf‖ / 4)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hg₀_diff (norm_nonneg _)) (le_of_lt hR_pos)
            _ = R * ‖c_inf‖ ^ 2 / 4 := by ring
        have herr₂_re : |(sθ * (star c_inf * g₁ zθ)).re| ≤ ‖c_inf‖ * K₁ := by
          calc
            |(sθ * (star c_inf * g₁ zθ)).re| ≤ ‖sθ * (star c_inf * g₁ zθ)‖ :=
                Complex.abs_re_le_norm _
            _ = ‖c_inf‖ * ‖g₁ zθ‖ := by
                rw [norm_mul, hsθ_norm, one_mul, norm_mul, norm_star]
            _ ≤ ‖c_inf‖ * K₁ := mul_le_mul_of_nonneg_left hg₁_bd (norm_nonneg _)
        have hR_large : 1 + (4 * K₁) / ‖c_inf‖ ≤ R := le_max_right _ _
        have hc_sq : 0 < ‖c_inf‖ ^ 2 := sq_pos_of_pos hc_norm
        have hRc_pos : 0 < R * ‖c_inf‖ ^ 2 := mul_pos hR_pos hc_sq
        have hK_bound : 4 * (‖c_inf‖ * K₁) < R * ‖c_inf‖ ^ 2 := by
          have h1 : ‖c_inf‖ * (1 + (4 * K₁) / ‖c_inf‖) ≤ ‖c_inf‖ * R :=
            mul_le_mul_of_nonneg_left hR_large (le_of_lt hc_norm)
          have h2 : ‖c_inf‖ * (1 + (4 * K₁) / ‖c_inf‖) = ‖c_inf‖ + 4 * K₁ := by
            field_simp [ne_of_gt hc_norm]
          rw [h2] at h1
          have h3 : ‖c_inf‖ * (‖c_inf‖ + 4 * K₁) ≤ ‖c_inf‖ * (‖c_inf‖ * R) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hc_norm)
          nlinarith
        change 0 < (sθ * f zθ).re
        rw [hprod_expand, Complex.add_re, Complex.add_re, hmain_re]
        have hb1 := (abs_le.mp herr₁_re).1
        have hb2 := (abs_le.mp herr₂_re).1
        linarith
    refine ⟨z_star, hHyp (z_star • u₀ + u₁) (hu_ne z_star) (ψ z_star) (hslice z_star) ?_⟩
    have hst_ne : star c_inf ≠ 0 := star_ne_zero.mpr hc
    have hgz0 : z_star * g₀ z_star + g₁ z_star = 0 :=
      (mul_eq_zero.mp hz_zero).resolve_left hst_ne
    have hsum_eq : star (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ z_star (i, b))) ⬝ᵥ
        (z_star • u₀ + u₁) = z_star * g₀ z_star + g₁ z_star := by
      rw [dotProduct_add, dotProduct_smul, star_sum_conjTranspose_mulVec_dotProduct,
        star_sum_conjTranspose_mulVec_dotProduct]
      rfl
    have hconj :
        star (star (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ z_star (i, b))) ⬝ᵥ
          (z_star • u₀ + u₁)) =
        star (z_star • u₀ + u₁) ⬝ᵥ
          (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ z_star (i, b))) := by
      simp [dotProduct, mul_comm]
    rw [← hconj, hsum_eq, hgz0, star_zero]

/-- Generalized Choi–Kye–Lee `9 × 9` Choi matrix `C[a, b, c]` on `Fin 3 × Fin 3`
(Choi 1975 for `(1, 1, 0)`; Cho–Kye–Lee 1992): diagonal `(i, i)` entries `a`, cyclic superdiagonal
`(i, i + 1)` entries `b`, cyclic subdiagonal `(i, i + 2)` entries `c`, and off-diagonal
`(i, i), (j, j)` entries `-1` (`i ≠ j`). -/
def choiKyeLeeChoi (a b c : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q =>
    if p = q then
      if p.2 = p.1 then (a : ℂ)
      else if p.2 = p.1 + 1 then (b : ℂ)
      else (c : ℂ)
    else if p.1 = p.2 ∧ q.1 = q.2 then (-1 : ℂ)
    else 0

/-- Generalized Choi–Kye–Lee linear map `Φ_{[a, b, c]} : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
def choiKyeLeeMap (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  mapOfChoi (choiKyeLeeChoi a b c)

private theorem choiKyeLeeChoi_quadForm_of_real_diag (a b c : ℝ)
    (φ : Fin 3 × Fin 3 → ℂ) (d₀ d₁ d₂ : ℝ)
    (h0 : φ (0, 0) = (d₀ : ℂ)) (h1 : φ (1, 1) = (d₁ : ℂ)) (h2 : φ (2, 2) = (d₂ : ℂ)) :
    (star φ ⬝ᵥ (choiKyeLeeChoi a b c).mulVec φ).re =
      a * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) +
      b * (Complex.normSq (φ (0, 1)) + Complex.normSq (φ (1, 2)) + Complex.normSq (φ (2, 0))) +
      c * (Complex.normSq (φ (0, 2)) + Complex.normSq (φ (1, 0)) + Complex.normSq (φ (2, 1))) -
      2 * (d₀ * d₁ + d₁ * d₂ + d₂ * d₀) := by
  let v := (choiKyeLeeChoi a b c).mulVec φ
  have hv00 : v (0, 0) = (a : ℂ) * φ (0, 0) - φ (1, 1) - φ (2, 2) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three]; ring
  have hv01 : v (0, 1) = (b : ℂ) * φ (0, 1) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct]
  have hv02 : v (0, 2) = (c : ℂ) * φ (0, 2) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct]
  have hv10 : v (1, 0) = (c : ℂ) * φ (1, 0) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct]
  have hv11 : v (1, 1) = -φ (0, 0) + (a : ℂ) * φ (1, 1) - φ (2, 2) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three]; ring
  have hv12 : v (1, 2) = (b : ℂ) * φ (1, 2) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct]
  have hv20 : v (2, 0) = (b : ℂ) * φ (2, 0) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct]
  have hv21 : v (2, 1) = (c : ℂ) * φ (2, 1) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct]
  have hv22 : v (2, 2) = -φ (0, 0) - φ (1, 1) + (a : ℂ) * φ (2, 2) := by
    dsimp [v, choiKyeLeeChoi]; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three]; ring
  have hns : ∀ (r : ℝ) (w : ℂ), (star w * ((r : ℂ) * w)).re = r * Complex.normSq w := by
    intro r w
    have hmul : star w * ((r : ℂ) * w) = ((r * Complex.normSq w : ℝ) : ℂ) := by
      have hw : w * star w = (Complex.normSq w : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      calc
        star w * ((r : ℂ) * w) = (r : ℂ) * (w * star w) := by ring
        _ = ((r * Complex.normSq w : ℝ) : ℂ) := by rw [hw]; push_cast; ring
    rw [hmul, Complex.ofReal_re]
  change (star φ ⬝ᵥ v).re = _
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Pi.star_apply, hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21,
    hv22, h0, h1, h2, Complex.add_re, hns]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.add_re,
    Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem ckl_proj_sos_neg {a b c p₀ p₁ p₂ d r2 : ℝ}
    (h10 : 6 * a + b + c < 10) (hbc : 0 ≤ 2 * a + 2 - b - c)
    (hr2 : 0 ≤ r2) (hd_r2 : d = 3 * (r2 + 1))
    (hp_sum : p₀ + p₁ + p₂ = d)
    (hp_pair : p₀ * p₁ + p₁ * p₂ + p₂ * p₀ = 3 * (r2 ^ 2 + r2 + 1)) :
    a * ((1 - d⁻¹ * p₀) ^ 2 + (1 - d⁻¹ * p₁) ^ 2 + (1 - d⁻¹ * p₂) ^ 2) +
      b * (d⁻¹ ^ 2 * p₀ * p₁ + d⁻¹ ^ 2 * p₁ * p₂ + d⁻¹ ^ 2 * p₂ * p₀) +
      c * (d⁻¹ ^ 2 * p₀ * p₂ + d⁻¹ ^ 2 * p₁ * p₀ + d⁻¹ ^ 2 * p₂ * p₁) -
      2 * ((1 - d⁻¹ * p₀) * (1 - d⁻¹ * p₁) +
           (1 - d⁻¹ * p₁) * (1 - d⁻¹ * p₂) +
           (1 - d⁻¹ * p₂) * (1 - d⁻¹ * p₀)) < 0 := by
  have hd_pos : 0 < d := by rw [hd_r2]; linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hmul_d2 :
      d ^ 2 *
        (a * ((1 - d⁻¹ * p₀) ^ 2 + (1 - d⁻¹ * p₁) ^ 2 + (1 - d⁻¹ * p₂) ^ 2) +
         b * (d⁻¹ ^ 2 * p₀ * p₁ + d⁻¹ ^ 2 * p₁ * p₂ + d⁻¹ ^ 2 * p₂ * p₀) +
         c * (d⁻¹ ^ 2 * p₀ * p₂ + d⁻¹ ^ 2 * p₁ * p₀ + d⁻¹ ^ 2 * p₂ * p₁) -
         2 * ((1 - d⁻¹ * p₀) * (1 - d⁻¹ * p₁) +
              (1 - d⁻¹ * p₁) * (1 - d⁻¹ * p₂) +
              (1 - d⁻¹ * p₂) * (1 - d⁻¹ * p₀))) =
      (9 / 4) * (6 * a + b + c - 10) * (r2 + 1) ^ 2 -
        (3 / 4) * (2 * a + 2 - b - c) * (r2 - 1) ^ 2 := by
    calc
      d ^ 2 *
        (a * ((1 - d⁻¹ * p₀) ^ 2 + (1 - d⁻¹ * p₁) ^ 2 + (1 - d⁻¹ * p₂) ^ 2) +
         b * (d⁻¹ ^ 2 * p₀ * p₁ + d⁻¹ ^ 2 * p₁ * p₂ + d⁻¹ ^ 2 * p₂ * p₀) +
         c * (d⁻¹ ^ 2 * p₀ * p₂ + d⁻¹ ^ 2 * p₁ * p₀ + d⁻¹ ^ 2 * p₂ * p₁) -
         2 * ((1 - d⁻¹ * p₀) * (1 - d⁻¹ * p₁) +
              (1 - d⁻¹ * p₁) * (1 - d⁻¹ * p₂) +
              (1 - d⁻¹ * p₂) * (1 - d⁻¹ * p₀)))
          = a * ((d - p₀) ^ 2 + (d - p₁) ^ 2 + (d - p₂) ^ 2) +
            (b + c) * (p₀ * p₁ + p₁ * p₂ + p₂ * p₀) -
            2 * ((d - p₀) * (d - p₁) + (d - p₁) * (d - p₂) + (d - p₂) * (d - p₀)) := by
            field_simp [hd_ne]
            ring
      _ = 2 * (a - 1) * d ^ 2 -
            (2 * a + 2 - b - c) * (p₀ * p₁ + p₁ * p₂ + p₂ * p₀) := by
            rw [← hp_sum]
            ring
      _ = (9 / 4) * (6 * a + b + c - 10) * (r2 + 1) ^ 2 -
            (3 / 4) * (2 * a + 2 - b - c) * (r2 - 1) ^ 2 := by
            rw [hp_pair, hd_r2]
            ring
  have hrhs_neg :
      (9 / 4) * (6 * a + b + c - 10) * (r2 + 1) ^ 2 -
        (3 / 4) * (2 * a + 2 - b - c) * (r2 - 1) ^ 2 < 0 := by
    have hr2_pos : 1 ≤ (r2 + 1) ^ 2 := by nlinarith
    have hsq_nn : 0 ≤ (r2 - 1) ^ 2 := sq_nonneg _
    nlinarith
  rw [← hmul_d2] at hrhs_neg
  exact neg_of_mul_neg_right hrhs_neg (sq_nonneg d)

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for Choi–Kye–Lee Maps Across
All Couplings `D' : Fin 3 → M_3(ℂ)`**:
for *every* parameter triple `(a, b, c)` satisfying `6 * a + b + c < 10` and
`0 ≤ 2 * a + 2 - b - c` — including Choi's canonical indecomposable `1`-positive map
`choiKyeLeeMap 1 1 0`, every boundary Choi map `a = 1, 0 ≤ b + c < 4`, and interior indecomposable
Choi–Kye–Lee maps such as `choiKyeLeeMap (6/5) 1 (1/20)` — and *every* `54`-real-parameter coupling
family `D' : Fin 3 → M_3(ℂ)`, the lifted map
`trivialLift Fin.castSuccEmb (choiKyeLeeMap a b c) + choiRankLift 1 D' : M_4(ℂ) →ₗ[ℂ] M_3(ℂ)` is
**never `2`-positive**. -/
theorem not_isTwoPositive_choiIdentityLift_choiKyeLeeMap
    {a b c : ℝ} (h10 : 6 * a + b + c < 10) (hbc : 0 ≤ 2 * a + 2 - b - c)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb (choiKyeLeeMap a b c) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  intro hΨ2
  have hHyp : ∀ (u : Fin 3 → ℂ), u ≠ 0 → ∀ (φ : Fin 3 × Fin 3 → ℂ),
      (∀ i : Fin 3, star u ⬝ᵥ (fun b' => φ (i, b')) = 0) →
      star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => φ (i, b'))) = 0 →
      0 ≤ (star φ ⬝ᵥ (choiMatrix (choiKyeLeeMap a b c)).mulVec φ).re := by
    intro u hu φ hs hc
    have hSR2 : HasSchmidtRankAtMost 2 ((schurGraphMatrix D').mulVec φ) :=
      hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane D' hu φ hs hc
    have hcone : InSchmidtCone 2 (schurGraphDilate D' (pureProj φ)) := by
      unfold schurGraphDilate
      rw [mul_pureProj_mul_conjTranspose]
      exact inSchmidtCone_pureProj hSR2
    have htr := trace_choiMatrix_mul_nonneg_of_isKPositive hΨ2 hcone
    rw [trace_choiIdentityLift_mul_schurGraphDilate, trace_mul_pureProj] at htr
    exact (Complex.nonneg_iff.mp htr).1
  let s3 : ℝ := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let ω : ℂ := (-1 / 2 : ℂ) + ((s3 / 2 : ℝ) : ℂ) * Complex.I
  have hω_re : ω.re = -1 / 2 := by
    dsimp [ω]; simp
  have hω_im : ω.im = s3 / 2 := by
    dsimp [ω]; simp
  have hω_normSq : Complex.normSq ω = 1 := by
    rw [Complex.normSq_apply, hω_re, hω_im]
    nlinarith [hs3_sq]
  have hω_norm : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hω_normSq]
    nlinarith [norm_nonneg ω]
  let u₀ : Fin 3 → ℂ := ![(1 : ℂ), 1, 1]
  let u₁ : Fin 3 → ℂ := ![(1 : ℂ), ω, star ω]
  have hu₀_ne : u₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hu₁_norm : ∀ k : Fin 3, ‖u₁ k‖ = 1 := by
    intro k
    fin_cases k
    · simp [u₁]
    · simpa [u₁] using hω_norm
    · simpa [u₁, norm_star] using hω_norm
  let uz : ℂ → Fin 3 → ℂ := fun z => z • u₀ + u₁
  let den : ℂ → ℝ := fun z => 3 * (Complex.normSq z + 1)
  have hden_ge : ∀ z : ℂ, 3 ≤ den z := fun z => by
    dsimp [den]; nlinarith [Complex.normSq_nonneg z]
  have hden_pos : ∀ z : ℂ, 0 < den z := fun z => lt_of_lt_of_le (by norm_num) (hden_ge z)
  have huz_normSq_sum : ∀ z : ℂ,
      Complex.normSq (uz z 0) + Complex.normSq (uz z 1) + Complex.normSq (uz z 2) = den z := by
    intro z
    have h0 : uz z 0 = z + 1 := by simp [uz, u₀, u₁]
    have h1 : uz z 1 = z + ω := by simp [uz, u₀, u₁]
    have h2 : uz z 2 = z + star ω := by simp [uz, u₀, u₁]
    rw [h0, h1, h2, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, hω_re, hω_im, den, Complex.normSq_apply]
    nlinarith [hs3_sq]
  have huz_pair_sum : ∀ z : ℂ,
      Complex.normSq (uz z 0) * Complex.normSq (uz z 1) +
        Complex.normSq (uz z 1) * Complex.normSq (uz z 2) +
        Complex.normSq (uz z 2) * Complex.normSq (uz z 0) =
      3 * (Complex.normSq z ^ 2 + Complex.normSq z + 1) := by
    intro z
    have h0 : uz z 0 = z + 1 := by simp [uz, u₀, u₁]
    have h1 : uz z 1 = z + ω := by simp [uz, u₀, u₁]
    have h2 : uz z 2 = z + star ω := by simp [uz, u₀, u₁]
    rw [h0, h1, h2, Complex.normSq_apply (z + 1), Complex.normSq_apply (z + ω),
      Complex.normSq_apply (z + star ω), Complex.normSq_apply z]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, hω_re, hω_im]
    linear_combination
      (z.re ^ 2 + (1 / 2) * z.re + 13 / 16 + (1 / 16) * s3 ^ 2) * hs3_sq
  have huz_dot : ∀ z : ℂ, star (uz z) ⬝ᵥ uz z = (den z : ℂ) := by
    intro z
    have hns : ∀ w : ℂ, star w * w = (Complex.normSq w : ℂ) := fun w => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [dotProduct, Fin.sum_univ_three]
    simp only [Pi.star_apply, hns]
    exact_mod_cast huz_normSq_sum z
  have hu_ne : ∀ z : ℂ, z • u₀ + u₁ ≠ 0 := by
    intro z h0
    have hd := huz_dot z
    change star (z • u₀ + u₁) ⬝ᵥ (z • u₀ + u₁) = (den z : ℂ) at hd
    rw [h0, dotProduct_zero] at hd
    exact ne_of_gt (hden_pos z) (by exact_mod_cast hd.symm)
  let ψ : ℂ → Fin 3 × Fin 3 → ℂ := fun z p =>
    (if p.1 = p.2 then (1 : ℂ) else 0) -
      (((den z)⁻¹ : ℝ) : ℂ) * (star (uz z p.1) * uz z p.2)
  let ψ_inf : Fin 3 × Fin 3 → ℂ := fun p =>
    (if p.1 = p.2 then (1 : ℂ) else 0) - (1 / 3 : ℂ)
  have hψ_cont : ∀ p : Fin 3 × Fin 3, Continuous (fun z => ψ z p) := by
    intro p
    have hden_cont : Continuous den :=
      continuous_const.mul (Complex.continuous_normSq.add continuous_const)
    have hinv_cont : Continuous (fun z => (((den z)⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hden_cont.inv₀ fun z => ne_of_gt (hden_pos z))
    have huz_cont : ∀ k : Fin 3, Continuous (fun z => uz z k) := fun k => by
      have heq : (fun z : ℂ => uz z k) = fun z => z * u₀ k + u₁ k := rfl
      rw [heq]
      exact (continuous_id.mul continuous_const).add continuous_const
    exact continuous_const.sub
      (hinv_cont.mul ((continuous_star.comp (huz_cont p.1)).mul (huz_cont p.2)))
  have hslice : ∀ (z : ℂ) (i : Fin 3), star (z • u₀ + u₁) ⬝ᵥ (fun b' => ψ z (i, b')) = 0 := by
    intro z i
    change star (uz z) ⬝ᵥ (fun b' => ψ z (i, b')) = 0
    have hsplit : (fun b' : Fin 3 => ψ z (i, b')) =
        (fun b' => if i = b' then (1 : ℂ) else 0) -
          ((((den z)⁻¹ : ℝ) : ℂ) * star (uz z i)) • uz z := by
      ext b'
      dsimp [ψ]
      simp [mul_assoc]
    rw [hsplit, dotProduct_sub, dotProduct_smul, huz_dot z]
    have hfirst : star (uz z) ⬝ᵥ (fun b' : Fin 3 => if i = b' then (1 : ℂ) else 0) =
        star (uz z i) := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hfirst]
    have hinv : (((den z)⁻¹ : ℝ) : ℂ) * (den z : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (ne_of_gt (hden_pos z))
    calc
      star (uz z i) - (((den z)⁻¹ : ℝ) : ℂ) * star (uz z i) * (den z : ℂ)
          = star (uz z i) - star (uz z i) * ((((den z)⁻¹ : ℝ) : ℂ) * (den z : ℂ)) := by ring
      _ = 0 := by rw [hinv, mul_one, sub_self]
  have hslice_inf : ∀ i : Fin 3, star u₀ ⬝ᵥ (fun b' => ψ_inf (i, b')) = 0 := by
    intro i
    fin_cases i <;>
      · simp [dotProduct, Fin.sum_univ_three, u₀, ψ_inf]
        ring
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ z : ℂ, R ≤ ‖z‖ → ∀ p : Fin 3 × Fin 3, ‖ψ z p - ψ_inf p‖ < ε := by
    intro ε hε
    refine ⟨max 1 (2 / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro z hz p
    rcases p with ⟨p1, p2⟩
    have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hz_eps : 2 / ε ≤ ‖z‖ := le_trans (le_max_right _ _) hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
    have hden_neC : (den z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hden_pos z))
    have hdiff : ψ z (p1, p2) - ψ_inf (p1, p2) =
        ((den z : ℂ) - 3 * (star (uz z p1) * uz z p2)) / (3 * (den z : ℂ)) := by
      dsimp [ψ, ψ_inf]
      have hinv_eq : (((den z)⁻¹ : ℝ) : ℂ) = (den z : ℂ)⁻¹ := by push_cast; rfl
      rw [hinv_eq]
      field_simp [hden_neC]
      ring
    have hnum_eq : (den z : ℂ) - 3 * (star (uz z p1) * uz z p2) =
        3 - 3 * (star z * u₁ p2 + star (u₁ p1) * z + star (u₁ p1) * u₁ p2) := by
      have hu₀_p1 : u₀ p1 = 1 := by fin_cases p1 <;> rfl
      have hu₀_p2 : u₀ p2 = 1 := by fin_cases p2 <;> rfl
      have huz1 : uz z p1 = z + u₁ p1 := by simp [uz, hu₀_p1]
      have huz2 : uz z p2 = z + u₁ p2 := by simp [uz, hu₀_p2]
      have hden_c : (den z : ℂ) = 3 * ((Complex.normSq z : ℂ) + 1) := by
        dsimp [den]; push_cast; ring
      have hzz : star z * z = (Complex.normSq z : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hden_c, huz1, huz2, star_add, ← hzz]
      ring
    have hnum_bd : ‖(den z : ℂ) - 3 * (star (uz z p1) * uz z p2)‖ ≤ 6 * ‖z‖ + 6 := by
      rw [hnum_eq]
      have hinner : ‖star z * u₁ p2 + star (u₁ p1) * z + star (u₁ p1) * u₁ p2‖ ≤
          2 * ‖z‖ + 1 := by
        calc
          ‖star z * u₁ p2 + star (u₁ p1) * z + star (u₁ p1) * u₁ p2‖
              ≤ ‖star z * u₁ p2 + star (u₁ p1) * z‖ + ‖star (u₁ p1) * u₁ p2‖ :=
                norm_add_le _ _
          _ ≤ ‖star z * u₁ p2‖ + ‖star (u₁ p1) * z‖ + ‖star (u₁ p1) * u₁ p2‖ := by
                linarith [norm_add_le (star z * u₁ p2) (star (u₁ p1) * z)]
          _ = ‖z‖ * 1 + 1 * ‖z‖ + 1 * 1 := by
                rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, hu₁_norm, hu₁_norm]
          _ = 2 * ‖z‖ + 1 := by ring
      calc
        ‖(3 : ℂ) - 3 * (star z * u₁ p2 + star (u₁ p1) * z + star (u₁ p1) * u₁ p2)‖
            ≤ ‖(3 : ℂ)‖ + ‖(3 : ℂ) * (star z * u₁ p2 + star (u₁ p1) * z +
                star (u₁ p1) * u₁ p2)‖ := norm_sub_le _ _
        _ = 3 + 3 * ‖star z * u₁ p2 + star (u₁ p1) * z + star (u₁ p1) * u₁ p2‖ := by
            rw [norm_mul]; norm_num
        _ ≤ 3 + 3 * (2 * ‖z‖ + 1) := by linarith
        _ = 6 * ‖z‖ + 6 := by ring
    have hden_norm : ‖(3 : ℂ) * (den z : ℂ)‖ = 9 * (‖z‖ ^ 2 + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hden_pos z)]
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h3]
      dsimp [den]
      rw [Complex.normSq_eq_norm_sq]
      ring
    rw [hdiff, norm_div, hden_norm]
    have hden9_pos : 0 < 9 * (‖z‖ ^ 2 + 1) := by positivity
    rw [div_lt_iff₀ hden9_pos]
    have h2_le : 2 ≤ ‖z‖ * ε := (div_le_iff₀ hε).mp hz_eps
    have hmul_z : 2 * ‖z‖ ≤ ε * ‖z‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right h2_le (le_of_lt hz_pos)
      linarith [show ‖z‖ * ε * ‖z‖ = ε * ‖z‖ ^ 2 by ring]
    nlinarith [hnum_bd, hz1, hmul_z, hε]
  have hquad_inf : (star ψ_inf ⬝ᵥ (choiMatrix (choiKyeLeeMap a b c)).mulVec ψ_inf).re < 0 := by
    rw [choiKyeLeeMap, choiMatrix_mapOfChoi]
    have hdiag_inf : ∀ i : Fin 3, ψ_inf (i, i) = ((2 / 3 : ℝ) : ℂ) := by
      intro i; dsimp [ψ_inf]; norm_num
    have hoff_inf : ∀ {i j : Fin 3}, i ≠ j → Complex.normSq (ψ_inf (i, j)) = 1 / 9 := by
      intro i j hij
      have h1 : ψ_inf (i, j) = (-1 / 3 : ℂ) := by
        dsimp [ψ_inf]; rw [ite_eq_right_iff.mpr fun h => absurd h hij]; ring
      rw [h1, Complex.normSq_apply]; norm_num
    rw [choiKyeLeeChoi_quadForm_of_real_diag a b c ψ_inf (2 / 3) (2 / 3) (2 / 3)
      (hdiag_inf 0) (hdiag_inf 1) (hdiag_inf 2)]
    rw [hoff_inf (by decide), hoff_inf (by decide), hoff_inf (by decide),
      hoff_inf (by decide), hoff_inf (by decide), hoff_inf (by decide)]
    linarith
  have hquad_z : ∀ z : ℂ,
      (star (ψ z) ⬝ᵥ (choiMatrix (choiKyeLeeMap a b c)).mulVec (ψ z)).re < 0 := by
    intro z
    rw [choiKyeLeeMap, choiMatrix_mapOfChoi]
    set p₀ : ℝ := Complex.normSq (uz z 0)
    set p₁ : ℝ := Complex.normSq (uz z 1)
    set p₂ : ℝ := Complex.normSq (uz z 2)
    set d : ℝ := den z
    have hp_sum : p₀ + p₁ + p₂ = d := huz_normSq_sum z
    have hp_pair : p₀ * p₁ + p₁ * p₂ + p₂ * p₀ =
        3 * (Complex.normSq z ^ 2 + Complex.normSq z + 1) := huz_pair_sum z
    have hdiag : ∀ i : Fin 3, ψ z (i, i) = ((1 - d⁻¹ * Complex.normSq (uz z i) : ℝ) : ℂ) := by
      intro i
      have hdef : ψ z (i, i) = (1 : ℂ) - (((d⁻¹ : ℝ) : ℂ) * (star (uz z i) * uz z i)) := by
        dsimp [ψ, d]; simp
      have hzz : star (uz z i) * uz z i = (Complex.normSq (uz z i) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hdef, hzz]
      push_cast; ring
    have hoff_ns : ∀ {i j : Fin 3}, i ≠ j →
        Complex.normSq (ψ z (i, j)) =
          d⁻¹ ^ 2 * Complex.normSq (uz z i) * Complex.normSq (uz z j) := by
      intro i j hij
      have hpsi_ij : ψ z (i, j) = -(((d⁻¹ : ℝ) : ℂ) * (star (uz z i) * uz z j)) := by
        dsimp [ψ, d]; rw [ite_eq_right_iff.mpr fun h => absurd h hij, zero_sub]
      rw [hpsi_ij, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
      ring
    rw [choiKyeLeeChoi_quadForm_of_real_diag a b c (ψ z)
      (1 - d⁻¹ * p₀) (1 - d⁻¹ * p₁) (1 - d⁻¹ * p₂) (hdiag 0) (hdiag 1) (hdiag 2)]
    rw [hoff_ns (by decide), hoff_ns (by decide), hoff_ns (by decide),
      hoff_ns (by decide), hoff_ns (by decide), hoff_ns (by decide)]
    exact ckl_proj_sos_neg h10 hbc (Complex.normSq_nonneg z) rfl hp_sum hp_pair
  rcases exists_hyperplane_nonneg_point_along_projective_line D' hHyp hu₀_ne hu_ne ψ ψ_inf
    hψ_cont hslice hslice_inf hlim with hinf_nn | ⟨z_star, hz_nn⟩
  · exact not_lt_of_ge hinf_nn hquad_inf
  · exact not_lt_of_ge hz_nn (hquad_z z_star)

/-! ### Section 1: Universal algebraic quartic `ℂP²` subspace-hyperplane intersection -/

/-- `4 × 4` holomorphic incidence matrix `M(v)` (`v = star u ∈ ℂ³`) of a `4`-frame
`φ : Fin 4 → Fin 3 × Fin 3 → ℂ` against the three slice equations `vᵀ φ_k(i, ·) = 0` (`i : Fin 3`)
and the coupling hyperplane equation `vᵀ (∑ i, (D'_i)ᴴ φ_k(i, ·)) = 0`. -/
private def couplingIncidenceMatrix
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (v : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r k =>
    Fin.lastCases
      (∑ b : Fin 3, v b * (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => φ k (i, b'))) b)
      (fun i : Fin 3 => ∑ b : Fin 3, v b * φ k (i, b))
      r

private theorem couplingIncidenceMatrix_linear
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (s t : ℂ) (v₀ v₁ : Fin 3 → ℂ) :
    couplingIncidenceMatrix D' φ (s • v₀ + t • v₁) =
      s • couplingIncidenceMatrix D' φ v₀ + t • couplingIncidenceMatrix D' φ v₁ := by
  ext r k
  refine Fin.lastCases ?_ (fun i => ?_) r
  · simp only [couplingIncidenceMatrix, Matrix.of_apply, Fin.lastCases_last, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  · simp only [couplingIncidenceMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring

private theorem mem_coupling_hyperplane_of_couplingIncidenceMatrix_mulVec_zero
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (v : Fin 3 → ℂ) {c : Fin 4 → ℂ}
    (hker : (couplingIncidenceMatrix D' φ v).mulVec c = 0) :
    let u : Fin 3 → ℂ := star v
    let ψ : Fin 3 × Fin 3 → ℂ := ∑ k : Fin 4, c k • φ k
    (∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0) ∧
      star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0 := by
  dsimp only
  rw [star_star]
  constructor
  · intro i
    have hrow := congrFun hker i.castSucc
    simp only [Matrix.mulVec, dotProduct, couplingIncidenceMatrix, Matrix.of_apply,
      Fin.lastCases_castSucc, Pi.zero_apply] at hrow
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ k : Fin 4, ∑ b : Fin 3, v b * (c k * φ k (i, b)))
          = ∑ k : Fin 4, (∑ b : Fin 3, v b * φ k (i, b)) * c k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := hrow
  · have hrow := congrFun hker (Fin.last 3)
    simp only [Matrix.mulVec, dotProduct, couplingIncidenceMatrix, Matrix.of_apply,
      Fin.lastCases_last, Pi.zero_apply] at hrow
    have hsum_lin :
        (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => (∑ k : Fin 4, c k • φ k) (i, b))) =
          ∑ k : Fin 4, c k • (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => φ k (i, b))) := by
      have hslice : ∀ i : Fin 3,
          (D' i)ᴴ.mulVec (fun b => (∑ k : Fin 4, c k • φ k) (i, b)) =
            ∑ k : Fin 4, c k • (D' i)ᴴ.mulVec (fun b => φ k (i, b)) := by
        intro i
        have hfun : (fun b : Fin 3 => (∑ k : Fin 4, c k • φ k) (i, b)) =
            ∑ k : Fin 4, c k • (fun b => φ k (i, b)) := by
          ext b; simp [Finset.sum_apply]
        rw [hfun]
        ext b
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hslice]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.smul_sum).symm
    rw [hsum_lin]
    let Y : Fin 4 → Fin 3 → ℂ := fun k =>
      ∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b' => φ k (i, b'))
    change v ⬝ᵥ (∑ k : Fin 4, c k • Y k) = 0
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ k : Fin 4, ∑ b : Fin 3, v b * (c k * Y k b))
          = ∑ k : Fin 4, (∑ b : Fin 3, v b * Y k b) * c k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := hrow

/-- **Universal Algebraic Quartic Subspace-Hyperplane Intersection Along Every Projective Line in
`ℂP²`**:
for *every* `4` linearly independent vectors `φ : Fin 4 → Fin 3 × Fin 3 → ℂ` in `ℂ³ ⊗ ℂ³`,
*every* coupling family `D' : Fin 3 → M_3(ℂ)`, and *every* linearly independent pair
`v₀, v₁ ∈ ℂ³` (spanning any projective line `ℓ ⊂ ℂP²`), there exist `x : Fin 2 → ℂ` (`x ≠ 0`) and
`c : Fin 4 → ℂ` (`c ≠ 0`) such that `u = star (x 0 • v₀ + x 1 • v₁) ≠ 0` and
`ψ = ∑ k, c k • φ k ≠ 0` lies in `(ℂ³ ⊗ uᗮ) ∩ (Z u)ᗮ`. -/
theorem exists_nonzero_in_fourDim_subspace_inter_coupling_hyperplane
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (hφ_lin : ∀ c : Fin 4 → ℂ, (∑ k : Fin 4, c k • φ k) = 0 → c = 0)
    {v₀ v₁ : Fin 3 → ℂ}
    (hv_lin : ∀ s t : ℂ, s • v₀ + t • v₁ = 0 → s = 0 ∧ t = 0) :
    ∃ (x : Fin 2 → ℂ) (c : Fin 4 → ℂ),
      x ≠ 0 ∧ c ≠ 0 ∧
      star (x 0 • v₀ + x 1 • v₁) ≠ 0 ∧
      (∑ k : Fin 4, c k • φ k) ≠ 0 ∧
      (∀ i : Fin 3,
        star (star (x 0 • v₀ + x 1 • v₁)) ⬝ᵥ
          (fun b => (∑ k : Fin 4, c k • φ k) (i, b)) = 0) ∧
      star (star (x 0 • v₀ + x 1 • v₁)) ⬝ᵥ
        (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => (∑ k : Fin 4, c k • φ k) (i, b))) = 0 := by
  obtain ⟨x, c, hx_ne, hc_ne, hmul0⟩ :=
    exists_bilinear_zero_fin2 (by decide : 0 < 4)
      (couplingIncidenceMatrix D' φ v₀)
      (couplingIncidenceMatrix D' φ v₁)
  rw [← couplingIncidenceMatrix_linear] at hmul0
  have hv_ne : x 0 • v₀ + x 1 • v₁ ≠ 0 := by
    intro h0
    obtain ⟨hx0, hx1⟩ := hv_lin (x 0) (x 1) h0
    apply hx_ne
    ext a; fin_cases a
    · exact hx0
    · exact hx1
  have hu_ne : star (x 0 • v₀ + x 1 • v₁) ≠ 0 := star_ne_zero.mpr hv_ne
  have hψ_ne : (∑ k : Fin 4, c k • φ k) ≠ 0 := fun h0 => hc_ne (hφ_lin c h0)
  obtain ⟨hslice, hcoupl⟩ :=
    mem_coupling_hyperplane_of_couplingIncidenceMatrix_mulVec_zero D' φ
      (x 0 • v₀ + x 1 • v₁) hmul0
  exact ⟨x, c, hx_ne, hc_ne, hu_ne, hψ_ne, hslice, hcoupl⟩

/-! ### Section 2: Unconditional elimination of Morse-index-`≥ 4` maps and all `3 ⊗ 3` UPB / rank-`≤ 5` witnesses -/

private theorem choiMatrix_nonneg_on_coupling_hyperplane_of_isTwoPositive_lift
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hΨ2 : IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D'))
    {u : Fin 3 → ℂ} (hu : u ≠ 0) (ψ : Fin 3 × Fin 3 → ℂ)
    (hslice : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0)
    (hcoupl : star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0) :
    0 ≤ (star ψ ⬝ᵥ (choiMatrix κ').mulVec ψ).re := by
  have hSR2 : HasSchmidtRankAtMost 2 ((schurGraphMatrix D').mulVec ψ) :=
    hasSchmidtRankAtMost_two_schurGraphMatrix_mulVec_of_orthog_hyperplane D' hu ψ hslice hcoupl
  have hcone : InSchmidtCone 2 (schurGraphDilate D' (pureProj ψ)) := by
    unfold schurGraphDilate
    rw [mul_pureProj_mul_conjTranspose]
    exact inSchmidtCone_pureProj hSR2
  have htr := trace_choiMatrix_mul_nonneg_of_isKPositive hΨ2 hcone
  rw [trace_choiIdentityLift_mul_schurGraphDilate, trace_mul_pureProj] at htr
  exact (Complex.nonneg_iff.mp htr).1

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for All Maps Negative on a
`4`-Dimensional Subspace (`Morse Index ≥ 4`) Across Arbitrary Couplings `D' : Fin 3 → M_3(ℂ)`**:
if `choiMatrix κ'` is strictly negative on every nonzero linear combination of `4` linearly
independent vectors `φ : Fin 4 → Fin 3 × Fin 3 → ℂ`, then *no* coupling `D' : Fin 3 → M_3(ℂ)` can
lift `κ'` to a `2`-positive map `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem not_isTwoPositive_choiIdentityLift_of_fourDim_neg_subspace
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (φ : Fin 4 → Fin 3 × Fin 3 → ℂ)
    (hφ_lin : ∀ c : Fin 4 → ℂ, (∑ k : Fin 4, c k • φ k) = 0 → c = 0)
    (hneg : ∀ c : Fin 4 → ℂ, c ≠ 0 →
      (star (∑ k : Fin 4, c k • φ k) ⬝ᵥ
        (choiMatrix κ').mulVec (∑ k : Fin 4, c k • φ k)).re < 0)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  intro hΨ2
  let v₀ : Fin 3 → ℂ := ![(1 : ℂ), 0, 0]
  let v₁ : Fin 3 → ℂ := ![(0 : ℂ), 1, 0]
  have hv_lin : ∀ s t : ℂ, s • v₀ + t • v₁ = 0 → s = 0 ∧ t = 0 := by
    intro s t h0
    have hs : s = 0 := by simpa [v₀, v₁] using congrFun h0 (0 : Fin 3)
    have ht : t = 0 := by simpa [v₀, v₁] using congrFun h0 (1 : Fin 3)
    exact ⟨hs, ht⟩
  obtain ⟨x, c, _, hc_ne, hu_ne, _, hslice, hcoupl⟩ :=
    exists_nonzero_in_fourDim_subspace_inter_coupling_hyperplane D' φ hφ_lin hv_lin
  have hnn :=
    choiMatrix_nonneg_on_coupling_hyperplane_of_isTwoPositive_lift hΨ2 hu_ne
      (∑ k : Fin 4, c k • φ k) hslice hcoupl
  exact not_lt_of_ge hnn (hneg c hc_ne)

/-- Given `m < Fintype.card α` vectors in `α → ℂ`, there exists a nonzero vector `x : α → ℂ`
simultaneously orthogonal (`star (g j) ⬝ᵥ x = 0`) to all `m` vectors. -/
theorem exists_ne_zero_orthog_family {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : m < Fintype.card α) (g : Fin m → α → ℂ) :
    ∃ x : α → ℂ, x ≠ 0 ∧ ∀ j : Fin m, star (g j) ⬝ᵥ x = 0 := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let ι : Fin (m + 1) → α := fun c => e ⟨c.1, by omega⟩
  have hι_inj : Function.Injective ι := by
    intro c₁ c₂ h
    have he := e.injective h
    exact Fin.ext (Fin.mk.inj he)
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun r c =>
      Fin.lastCases (0 : ℂ) (fun j : Fin m => star (g j (ι c))) r
  have hdet0 : A.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) fun c => by
      simp [A]
  obtain ⟨y, hy_ne, hy_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let x : α → ℂ := fun a => ∑ c : Fin (m + 1), if ι c = a then y c else 0
  have hx_at : ∀ c : Fin (m + 1), x (ι c) = y c := by
    intro c
    dsimp [x]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hι_inj.ne hc']
    · intro h; exact absurd (Finset.mem_univ c) h
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hy_ne
    ext c
    rw [← hx_at c, h0]
    rfl
  refine ⟨x, hx_ne, fun j => ?_⟩
  have hrow := congrFun hy_ker j.castSucc
  simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fin.lastCases_castSucc,
    Pi.zero_apply] at hrow
  calc
    star (g j) ⬝ᵥ x
        = ∑ a : α, star (g j a) * ∑ c : Fin (m + 1), (if ι c = a then y c else 0) := rfl
    _ = ∑ c : Fin (m + 1), ∑ a : α, star (g j a) * (if ι c = a then y c else 0) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ c : Fin (m + 1), star (g j (ι c)) * y c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single (ι c)]
          · simp
          · intro a _ ha; simp [ha.symm]
          · intro h; exact absurd (Finset.mem_univ (ι c)) h
    _ = 0 := hrow

private theorem linearIndependent_of_ne_zero_pairwise_orthog {α : Type*} [Fintype α] {n : ℕ}
    (φ : Fin n → α → ℂ)
    (hne : ∀ k : Fin n, φ k ≠ 0)
    (horth : ∀ j k : Fin n, j ≠ k → star (φ j) ⬝ᵥ φ k = 0) :
    ∀ c : Fin n → ℂ, (∑ k : Fin n, c k • φ k) = 0 → c = 0 := by
  intro c hsum
  ext j
  have hdot : star (φ j) ⬝ᵥ (∑ k : Fin n, c k • φ k) = 0 := by
    rw [hsum, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  have hsingle : (∑ k : Fin n, star (φ j) ⬝ᵥ (c k • φ k)) =
      c j * (star (φ j) ⬝ᵥ φ j) := by
    rw [Finset.sum_eq_single j]
    · rw [dotProduct_smul, smul_eq_mul]
    · intro k _ hkj
      rw [dotProduct_smul, horth j k hkj.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsingle] at hdot
  have hnorm_ne : star (φ j) ⬝ᵥ φ j ≠ 0 := by
    intro h0
    apply hne j
    ext a
    have hsum_ns : (∑ a' : α, Complex.normSq (φ j a')) = 0 := by
      have h1 : star (φ j) ⬝ᵥ φ j = ((∑ a' : α, Complex.normSq (φ j a') : ℝ) : ℂ) := by
        rw [dotProduct]
        push_cast
        refine Finset.sum_congr rfl fun a' _ => by
          rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [h0] at h1
      exact_mod_cast h1.symm
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => Complex.normSq_nonneg _).mp
      hsum_ns a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ha0
  exact (mul_eq_zero.mp hdot).resolve_right hnorm_ne

/-- Every `5`-vector family `f : Fin 5 → Fin 3 × Fin 3 → ℂ` in `ℂ³ ⊗ ℂ³` admits `4` nonzero,
pairwise-orthogonal, linearly independent vectors `φ : Fin 4 → Fin 3 × Fin 3 → ℂ` in its orthogonal
complement `(span f)ᗮ`. -/
theorem exists_four_pairwise_orthog_in_orthog_five_fin3_prod
    (f : Fin 5 → Fin 3 × Fin 3 → ℂ) :
    ∃ φ : Fin 4 → Fin 3 × Fin 3 → ℂ,
      (∀ k : Fin 4, φ k ≠ 0) ∧
      (∀ j k : Fin 4, j ≠ k → star (φ j) ⬝ᵥ φ k = 0) ∧
      (∀ c : Fin 4 → ℂ, (∑ k : Fin 4, c k • φ k) = 0 → c = 0) ∧
      (∀ (a : Fin 5) (k : Fin 4), star (f a) ⬝ᵥ φ k = 0) := by
  have hcard : Fintype.card (Fin 3 × Fin 3) = 9 := by simp
  obtain ⟨φ₀, hφ₀_ne, hφ₀_f⟩ :=
    exists_ne_zero_orthog_family (m := 5) (by rw [hcard]; decide) f
  let g₁ : Fin 6 → Fin 3 × Fin 3 → ℂ := Fin.lastCases φ₀ f
  obtain ⟨φ₁, hφ₁_ne, hφ₁_g⟩ :=
    exists_ne_zero_orthog_family (m := 6) (by rw [hcard]; decide) g₁
  let g₂ : Fin 7 → Fin 3 × Fin 3 → ℂ := Fin.lastCases φ₁ g₁
  obtain ⟨φ₂, hφ₂_ne, hφ₂_g⟩ :=
    exists_ne_zero_orthog_family (m := 7) (by rw [hcard]; decide) g₂
  let g₃ : Fin 8 → Fin 3 × Fin 3 → ℂ := Fin.lastCases φ₂ g₂
  obtain ⟨φ₃, hφ₃_ne, hφ₃_g⟩ :=
    exists_ne_zero_orthog_family (m := 8) (by rw [hcard]; decide) g₃
  let φ : Fin 4 → Fin 3 × Fin 3 → ℂ := ![φ₀, φ₁, φ₂, φ₃]
  have hsymm : ∀ {u v : Fin 3 × Fin 3 → ℂ}, star u ⬝ᵥ v = 0 → star v ⬝ᵥ u = 0 := by
    intro u v h
    have hst := congrArg star h
    simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
      mul_comm] using hst
  have h01 : star φ₀ ⬝ᵥ φ₁ = 0 := by
    simpa only [g₁, Fin.lastCases_last] using hφ₁_g (Fin.last 5)
  have h02 : star φ₀ ⬝ᵥ φ₂ = 0 := by
    simpa only [g₂, g₁, Fin.lastCases_castSucc, Fin.lastCases_last] using
      hφ₂_g (Fin.last 5).castSucc
  have h12 : star φ₁ ⬝ᵥ φ₂ = 0 := by
    simpa only [g₂, Fin.lastCases_last] using hφ₂_g (Fin.last 6)
  have h03 : star φ₀ ⬝ᵥ φ₃ = 0 := by
    simpa only [g₃, g₂, g₁, Fin.lastCases_castSucc, Fin.lastCases_last] using
      hφ₃_g (Fin.last 5).castSucc.castSucc
  have h13 : star φ₁ ⬝ᵥ φ₃ = 0 := by
    simpa only [g₃, g₂, Fin.lastCases_castSucc, Fin.lastCases_last] using
      hφ₃_g (Fin.last 6).castSucc
  have h23 : star φ₂ ⬝ᵥ φ₃ = 0 := by
    simpa only [g₃, Fin.lastCases_last] using hφ₃_g (Fin.last 7)
  have hne : ∀ k : Fin 4, φ k ≠ 0 := by
    intro k; fin_cases k
    · exact hφ₀_ne
    · exact hφ₁_ne
    · exact hφ₂_ne
    · exact hφ₃_ne
  have horth : ∀ j k : Fin 4, j ≠ k → star (φ j) ⬝ᵥ φ k = 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact h01
    · exact h02
    · exact h03
    · exact hsymm h01
    · exact absurd rfl hjk
    · exact h12
    · exact h13
    · exact hsymm h02
    · exact hsymm h12
    · exact absurd rfl hjk
    · exact h23
    · exact hsymm h03
    · exact hsymm h13
    · exact hsymm h23
    · exact absurd rfl hjk
  refine ⟨φ, hne, horth, linearIndependent_of_ne_zero_pairwise_orthog φ hne horth, ?_⟩
  intro a k
  fin_cases k
  · exact hφ₀_f a
  · simpa [φ, g₁] using hφ₁_g a.castSucc
  · simpa [φ, g₂, g₁] using hφ₂_g a.castSucc.castSucc
  · simpa [φ, g₃, g₂, g₁] using hφ₃_g a.castSucc.castSucc.castSucc

/-- **Unconditional Elimination of `I_3`-Schur `2`-Positive Lifts for All `3 ⊗ 3` UPB and
Rank-`≤ 5` Terhal–Horodecki Witness Maps Across Arbitrary Couplings `D' : Fin 3 → M_3(ℂ)`**:
for *every* `5`-element vector family `f : Fin 5 → Fin 3 × Fin 3 → ℂ` (in particular, *every*
`5`-element orthogonal or non-orthogonal `3 ⊗ 3` Unextendible Product Basis `{x_a ⊗ y_a}_{a=0}^4`),
*every* operator `P : M_9(ℂ)` vanishing on `(span f)ᗮ` (such as `∑ a, w_a • pureProj (f a)`),
*every* `ε > 0`, and *every* `54`-real-parameter coupling `D' : Fin 3 → M_3(ℂ)`, the witness map
`mapOfChoi (P - (ε : ℂ) • 1)` is **never** lifted to a `2`-positive map `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem not_isTwoPositive_choiIdentityLift_of_five_family_witness
    (f : Fin 5 → Fin 3 × Fin 3 → ℂ)
    (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hP_ker : ∀ ψ : Fin 3 × Fin 3 → ℂ, (∀ a : Fin 5, star (f a) ⬝ᵥ ψ = 0) → P.mulVec ψ = 0)
    {ε : ℝ} (hε : 0 < ε)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb (mapOfChoi (P - (ε : ℂ) • (1 : Matrix _ _ ℂ))) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  obtain ⟨φ, _, _, hφ_lin, hφ_f⟩ := exists_four_pairwise_orthog_in_orthog_five_fin3_prod f
  refine not_isTwoPositive_choiIdentityLift_of_fourDim_neg_subspace φ hφ_lin (fun c hc => ?_) D'
  rw [choiMatrix_mapOfChoi]
  let ψ : Fin 3 × Fin 3 → ℂ := ∑ k : Fin 4, c k • φ k
  have hψ_ne : ψ ≠ 0 := fun h0 => hc (hφ_lin c h0)
  have hψ_orth : ∀ a : Fin 5, star (f a) ⬝ᵥ ψ = 0 := by
    intro a
    dsimp [ψ]
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dotProduct_smul, hφ_f a k, smul_zero]
  have hP0 : P.mulVec ψ = 0 := hP_ker ψ hψ_orth
  change (star ψ ⬝ᵥ ((P - (ε : ℂ) • 1).mulVec ψ)).re < 0
  rw [Matrix.sub_mulVec, hP0, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
    dotProduct_smul, smul_eq_mul]
  have hns_pos : 0 < ∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p) := by
    by_contra hle
    push Not at hle
    have hsum0 : (∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p)) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    apply hψ_ne
    ext p
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp
        hsum0 p (Finset.mem_univ p))
  have hdot_eq : star ψ ⬝ᵥ ψ = ((∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p) : ℝ) : ℂ) := by
    rw [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun p _ => by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  rw [hdot_eq]
  have hre : (-((ε : ℂ) * ((∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p) : ℝ) : ℂ))).re =
      -(ε * ∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p)) := by
    have hcast : -((ε : ℂ) * ((∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p) : ℝ) : ℂ)) =
        ((-(ε * ∑ p : Fin 3 × Fin 3, Complex.normSq (ψ p)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hre]
  nlinarith

/-- Specialization of `not_isTwoPositive_choiIdentityLift_of_five_family_witness` to explicit
weighted rank-one projectors `∑ a : Fin 5, w_a • pureProj (x_a ⊗ y_a) - ε • 1`, eliminating all
orthogonal and non-orthogonal `5`-element `3 ⊗ 3` UPB Terhal–Horodecki witnesses across arbitrary
couplings `D' : Fin 3 → M_3(ℂ)`. -/
theorem not_isTwoPositive_choiIdentityLift_upbWitness
    (x y : Fin 5 → Fin 3 → ℂ) (w : Fin 5 → ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb
          (mapOfChoi ((∑ a : Fin 5, w a • pureProj (vecTensor (x a) (y a))) -
            (ε : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ))) +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  refine not_isTwoPositive_choiIdentityLift_of_five_family_witness
    (fun a => vecTensor (x a) (y a))
    (∑ a : Fin 5, w a • pureProj (vecTensor (x a) (y a)))
    (fun ψ horth => ?_) hε D'
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.smul_mulVec, pureProj_mulVec, horth a, zero_smul, smul_zero]

/-! ### Section 3: Cauchy-interlacing slice elimination (`λ_2(C_u) < 0`) & holomorphic `ℂP¹` pencil obstruction -/

/-- **Unconditional Cauchy-Interlacing Slice Elimination (`λ_2(C_u) < 0`) Across Arbitrary Couplings
`D' : Fin 3 → M_3(ℂ)`**:
if for even *one* direction `u ∈ ℂ³ \ {0}` there exist two vectors `ψ₀, ψ₁ ∈ ℂ³ ⊗ uᗮ` on whose
nonzero span `c₀ • ψ₀ + c₁ • ψ₁` (`(c₀, c₁) ≠ (0, 0)`) `choiMatrix κ'` is strictly negative, then
*no* coupling `D' : Fin 3 → M_3(ℂ)` lifts `κ'` to a `2`-positive map `M_4(ℂ) →ₗ[ℂ] M_3(ℂ)`. -/
theorem not_isTwoPositive_choiIdentityLift_of_slice_twoDim_neg
    {κ' : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    {u : Fin 3 → ℂ} (hu : u ≠ 0)
    (ψ₀ ψ₁ : Fin 3 × Fin 3 → ℂ)
    (hslice₀ : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ₀ (i, b)) = 0)
    (hslice₁ : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ₁ (i, b)) = 0)
    (hneg : ∀ c₀ c₁ : ℂ, (c₀ ≠ 0 ∨ c₁ ≠ 0) →
      (star (c₀ • ψ₀ + c₁ • ψ₁) ⬝ᵥ (choiMatrix κ').mulVec (c₀ • ψ₀ + c₁ • ψ₁)).re < 0)
    (D' : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsKPositive 2
      (trivialLift Fin.castSuccEmb κ' +
        choiRankLift (1 : Matrix (Fin 3) (Fin 3) ℂ) D') := by
  intro hΨ2
  let α₀ : ℂ := star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ₀ (i, b)))
  let α₁ : ℂ := star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ₁ (i, b)))
  have hex : ∃ c₀ c₁ : ℂ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ * α₀ + c₁ * α₁ = 0 := by
    by_cases hα₀ : α₀ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hα₀]⟩
    · exact ⟨-α₁, α₀, Or.inr hα₀, by ring⟩
  rcases hex with ⟨c₀, c₁, hc_ne, hcancel⟩
  let ψ : Fin 3 × Fin 3 → ℂ := c₀ • ψ₀ + c₁ • ψ₁
  have hslice : ∀ i : Fin 3, star u ⬝ᵥ (fun b => ψ (i, b)) = 0 := by
    intro i
    have hfun : (fun b : Fin 3 => ψ (i, b)) =
        c₀ • (fun b => ψ₀ (i, b)) + c₁ • (fun b => ψ₁ (i, b)) := by
      ext b; simp [ψ]
    rw [hfun, dotProduct_add, dotProduct_smul, dotProduct_smul, hslice₀ i, hslice₁ i,
      smul_zero, smul_zero, add_zero]
  have hcoupl : star u ⬝ᵥ (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) = 0 := by
    have hsum : (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ (i, b))) =
        c₀ • (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ₀ (i, b))) +
          c₁ • (∑ i : Fin 3, (D' i)ᴴ.mulVec (fun b => ψ₁ (i, b))) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfun : (fun b : Fin 3 => ψ (i, b)) =
          c₀ • (fun b => ψ₀ (i, b)) + c₁ • (fun b => ψ₁ (i, b)) := by
        ext b; simp [ψ]
      rw [hfun, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hsum, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact hcancel
  have hnn :=
    choiMatrix_nonneg_on_coupling_hyperplane_of_isTwoPositive_lift hΨ2 hu ψ hslice hcoupl
  exact not_lt_of_ge hnn (hneg c₀ c₁ hc_ne)

end TruthMines.QuquartPPTSchmidtNumber
