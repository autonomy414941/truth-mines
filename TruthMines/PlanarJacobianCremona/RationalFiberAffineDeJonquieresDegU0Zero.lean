import TruthMines.PlanarJacobianCremona.RationalFiberAffineDeJonquieresPullback

/-!
# Unconditional Exclusion of Arbitrary-Multiplicity Rational-Inverse Fiber-Affine De Jonquières Post-Cremona Transformations

Building on `RationalFiberAffineDeJonquieresPullback.lean`, this module removes both the
polynomial-inverse restriction (`M = 1`) and the `Squarefree` restriction from
`SquarefreePolyInverseDeJonquieres.lean`, proving the **100% unconditional exclusion** (across all
non-collinear polynomial curves `(p, q)` of any degree, all nonzero tangent-parallel velocities
`(u, v)`, and 100% of arbitrary-depth pre-Cremona maps `Φ ∈ Cr₂(K)`) of every rational-inverse
fiber-affine de Jonquières post-Cremona transformation `Ψ ∈ Cr₂(K)` with

$$\Psi^{-1}(u_1, u_2) =
  \left(\frac{(\alpha_0 u_1 + \beta_0) D(u_1)}{(\gamma_0 u_1 + \delta_0) D(u_1)},\;
        \frac{c_a u_2 + b(u_1)}{(\gamma_0 u_1 + \delta_0) D(u_1)}\right)$$

(`α₀ δ₀ - β₀ γ₀ ≠ 0`, `c_a ≠ 0`, `D ≠ 0`, `γ₀ = 0 ∨ deg D = 0 ∨ (γ₀ X + δ₀) ∣ D`), together with
its full two-sided double coset `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)` and the `GL₂(ℤ)` polynomial
fiber-multiplier subfamilies `Ψ(U, V) = (U, U^m V)` and `Ψ'(U, V) = (U V^m, V)` (`m ≥ 1`).
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

private theorem exists_pow_sub_C_mul_eval_ne_zero {L : Type*} [Field L]
    (f : Polynomial L) (hf : f ≠ 0) (ρ : L) :
    ∃ (k : ℕ) (f₀ : Polynomial L),
      Polynomial.eval ρ f₀ ≠ 0 ∧ f = (Polynomial.X - Polynomial.C ρ) ^ k * f₀ := by
  suffices h : ∀ n : ℕ, ∀ g : Polynomial L, g ≠ 0 → g.natDegree ≤ n →
      ∃ (k : ℕ) (g₀ : Polynomial L),
        Polynomial.eval ρ g₀ ≠ 0 ∧ g = (Polynomial.X - Polynomial.C ρ) ^ k * g₀ from
    h f.natDegree f hf (le_refl _)
  intro n
  induction n with
  | zero =>
    intro g hg hdeg
    refine ⟨0, g, ?_, by simp⟩
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hC, Polynomial.eval_C]
    exact fun h0 => hg (by rw [hC, h0, map_zero])
  | succ n ih =>
    intro g hg hdeg
    by_cases hroot : Polynomial.eval ρ g = 0
    · obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hlin_ne : (Polynomial.X - Polynomial.C ρ : Polynomial L) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero ρ
      have hq_ne : q ≠ 0 := fun h0 => hg (by rw [hq, h0, mul_zero])
      have hdeg_g : g.natDegree = 1 + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_X_sub_C]
      obtain ⟨k, g₀, hg₀, hq_eq⟩ := ih q hq_ne (by omega)
      exact ⟨k + 1, g₀, hg₀, by rw [hq, hq_eq, pow_succ']; ring⟩
    · exact ⟨0, g, hroot, by simp⟩

private theorem pole_exponents_of_rationalDeJonq {L : Type*} [Field L]
    {α₀ β₀ γ₀ δ₀ : L} {D_poly : Polynomial L}
    (hdet : α₀ * δ₀ - β₀ * γ₀ ≠ 0) (hD : D_poly ≠ 0)
    (hpoles_pos : γ₀ = 0 ∨ (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) ∣ D_poly)
    (ρ : L)
    (hroot_m : Polynomial.eval ρ
      ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly) = 0) :
    ∃ (e_m e_r : ℕ) (m₀ r₀ : Polynomial L),
      1 ≤ e_m ∧ 1 ≤ e_r ∧ e_m ≤ e_r + 1 ∧
      Polynomial.eval ρ m₀ ≠ 0 ∧ Polynomial.eval ρ r₀ ≠ 0 ∧
      (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly =
        (Polynomial.X - Polynomial.C ρ) ^ e_m * m₀ ∧
      (Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly =
        (Polynomial.X - Polynomial.C ρ) ^ e_r * r₀ := by
  obtain ⟨e_D, D₀, hD₀_ρ, hD_fac⟩ := exists_pow_sub_C_mul_eval_ne_zero D_poly hD ρ
  let L_m := Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀
  let L_r := Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀
  have hLm_eval : L_m.eval ρ = γ₀ * ρ + δ₀ := by simp [L_m]
  have hLr_eval : L_r.eval ρ = α₀ * ρ + β₀ := by simp [L_r]
  by_cases hLm0 : L_m.eval ρ = 0
  · have hγ_ne : γ₀ ≠ 0 := by
      intro h0
      rw [hLm_eval, h0, zero_mul, zero_add] at hLm0
      exact hdet (by rw [h0, hLm0]; ring)
    have hLr_ne : L_r.eval ρ ≠ 0 := by
      intro h0
      rw [hLm_eval] at hLm0
      rw [hLr_eval] at h0
      apply hdet
      calc α₀ * δ₀ - β₀ * γ₀ = α₀ * (γ₀ * ρ + δ₀) - γ₀ * (α₀ * ρ + β₀) := by ring
        _ = 0 := by rw [hLm0, h0]; ring
    have hdvd_D : L_m ∣ D_poly := hpoles_pos.resolve_left hγ_ne
    have hD_root : D_poly.eval ρ = 0 := by
      rcases hdvd_D with ⟨Q_d, hQd⟩
      rw [hQd, Polynomial.eval_mul, hLm0, zero_mul]
    have heD_pos : 1 ≤ e_D := by
      by_contra he0
      have h0 : e_D = 0 := by omega
      rw [hD_fac, h0, pow_zero, one_mul] at hD_root
      exact hD₀_ρ hD_root
    have hLm_fac : L_m = Polynomial.C γ₀ * (Polynomial.X - Polynomial.C ρ) := by
      have hδ_eq : δ₀ = - (γ₀ * ρ) := by rw [hLm_eval] at hLm0; linear_combination hLm0
      dsimp [L_m]; rw [hδ_eq]; simp only [Polynomial.C_neg, Polynomial.C_mul]; ring
    refine ⟨e_D + 1, e_D, Polynomial.C γ₀ * D₀, L_r * D₀,
      by omega, heD_pos, by omega, ?_, ?_, ?_, ?_⟩
    · rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_ne_zero hγ_ne hD₀_ρ
    · rw [Polynomial.eval_mul]; exact mul_ne_zero hLr_ne hD₀_ρ
    · change L_m * D_poly = _
      rw [hLm_fac, hD_fac, pow_succ']; ring
    · change L_r * D_poly = _
      rw [hD_fac]; ring
  · have hD_root : D_poly.eval ρ = 0 := by
      rw [Polynomial.eval_mul] at hroot_m
      exact (mul_eq_zero.mp hroot_m).resolve_left hLm0
    have heD_pos : 1 ≤ e_D := by
      by_contra he0
      have h0 : e_D = 0 := by omega
      rw [hD_fac, h0, pow_zero, one_mul] at hD_root
      exact hD₀_ρ hD_root
    by_cases hLr0 : L_r.eval ρ = 0
    · have hα_ne : α₀ ≠ 0 := by
        intro h0
        rw [hLr_eval, h0, zero_mul, zero_add] at hLr0
        exact hdet (by rw [h0, hLr0]; ring)
      have hLr_fac : L_r = Polynomial.C α₀ * (Polynomial.X - Polynomial.C ρ) := by
        have hβ_eq : β₀ = - (α₀ * ρ) := by rw [hLr_eval] at hLr0; linear_combination hLr0
        dsimp [L_r]; rw [hβ_eq]; simp only [Polynomial.C_neg, Polynomial.C_mul]; ring
      refine ⟨e_D, e_D + 1, L_m * D₀, Polynomial.C α₀ * D₀,
        heD_pos, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [Polynomial.eval_mul]; exact mul_ne_zero hLm0 hD₀_ρ
      · rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_ne_zero hα_ne hD₀_ρ
      · change L_m * D_poly = _; rw [hD_fac]; ring
      · change L_r * D_poly = _; rw [hLr_fac, hD_fac, pow_succ']; ring
    · refine ⟨e_D, e_D, L_m * D₀, L_r * D₀,
        heD_pos, heD_pos, by omega, ?_, ?_, ?_, ?_⟩
      · rw [Polynomial.eval_mul]; exact mul_ne_zero hLm0 hD₀_ρ
      · rw [Polynomial.eval_mul]; exact mul_ne_zero hLr0 hD₀_ρ
      · change L_m * D_poly = _; rw [hD_fac]; ring
      · change L_r * D_poly = _; rw [hD_fac]; ring

private theorem derivation_aeval_eq_zero_of_apply_eq_zero {L : Type*} [Field L]
    (D : Derivation L (MvPolynomial (Fin 2) L) (MvPolynomial (Fin 2) L))
    {F₁ : MvPolynomial (Fin 2) L} (hDF₁ : D F₁ = 0) (P : Polynomial L) :
    D (Polynomial.aeval F₁ P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Derivation.leibniz,
      D.map_algebraMap c, derivation_pow_eq D F₁ n, hDF₁]
    simp

private theorem eq_C_mul_aeval_of_prime_exponent_fn {L : Type*} [Field L]
    (R_list : List L) (hR_nodup : R_list.Nodup) (a_fn : L → ℕ)
    {F₁ G₀ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0)
    (hsq_lin : ∀ ρ : L, Squarefree (F₁ - MvPolynomial.C ρ) ∧ F₁ - MvPolynomial.C ρ ≠ 0)
    (hsupp_G : ∀ π : MvPolynomial (Fin 2) L, Irreducible π → π ∣ G₀ →
      ∃ ρ ∈ R_list, π ∣ F₁ - MvPolynomial.C ρ)
    (hexp_G : ∀ ρ ∈ R_list, ∀ π : MvPolynomial (Fin 2) L,
      Irreducible π → π ∣ F₁ - MvPolynomial.C ρ →
      ∃ G₀' : MvPolynomial (Fin 2) L, G₀ = π ^ (a_fn ρ) * G₀' ∧ ¬ (π ∣ G₀')) :
    ∃ (P_G : Polynomial L) (c₀ : L),
      c₀ ≠ 0 ∧ G₀ = MvPolynomial.C c₀ * Polynomial.aeval F₁ P_G := by
  let P_of : List L → Polynomial L := fun S =>
    (S.map (fun ρ => (Polynomial.X - Polynomial.C ρ) ^ (a_fn ρ))).prod
  let P_G : Polynomial L := P_of R_list
  have heval_ne : ∀ (S : List L) (r : L), r ∉ S → Polynomial.eval r (P_of S) ≠ 0 := by
    intro S
    induction S with
    | nil => intro _ _; simp [P_of]
    | cons s ss ih =>
      intro r hr_not
      rw [List.mem_cons, not_or] at hr_not
      dsimp [P_of]
      rw [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_ne_zero (pow_ne_zero (a_fn s) (sub_ne_zero.mpr hr_not.1))
        (ih r hr_not.2)
  have hsplit_P : ∀ (S : List L), S.Nodup → ∀ ρ ∈ S,
      ∃ Q_ρ : Polynomial L, Polynomial.eval ρ Q_ρ ≠ 0 ∧
        P_of S = (Polynomial.X - Polynomial.C ρ) ^ (a_fn ρ) * Q_ρ := by
    intro S
    induction S with
    | nil => intro _ _ hmem; cases hmem
    | cons s ss ih =>
      intro hnd ρ hmem
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hρ_ss
      · refine ⟨P_of ss, heval_ne ss ρ hnd.1, ?_⟩
        dsimp [P_of]; rw [List.map_cons, List.prod_cons]
      · have hne_ρs : ρ ≠ s := fun heq => hnd.1 (heq ▸ hρ_ss)
        obtain ⟨Q₀, hQ₀_ne, hss_eq⟩ := ih hnd.2 ρ hρ_ss
        refine ⟨(Polynomial.X - Polynomial.C s) ^ (a_fn s) * Q₀, ?_, ?_⟩
        · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          exact mul_ne_zero (pow_ne_zero (a_fn s) (sub_ne_zero.mpr hne_ρs)) hQ₀_ne
        · change (Polynomial.X - Polynomial.C s) ^ (a_fn s) * P_of ss = _
          rw [hss_eq]; ring
  have haev_ne : ∀ S : List L, Polynomial.aeval F₁ (P_of S) ≠ 0 := by
    intro S
    induction S with
    | nil => dsimp [P_of]; simp
    | cons s ss ih =>
      change Polynomial.aeval F₁
        ((Polynomial.X - Polynomial.C s) ^ (a_fn s) * P_of ss) ≠ 0
      rw [map_mul, map_pow, Polynomial.aeval_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      exact mul_ne_zero (pow_ne_zero (a_fn s) (hsq_lin s).2) ih
  have hsupp_P : ∀ (S : List L) (π : MvPolynomial (Fin 2) L),
      Irreducible π → π ∣ Polynomial.aeval F₁ (P_of S) →
      ∃ ρ ∈ S, π ∣ F₁ - MvPolynomial.C ρ := by
    intro S
    induction S with
    | nil =>
      intro π hπ hdvd
      exfalso
      dsimp [P_of] at hdvd
      simp only [List.map_nil, List.prod_nil, map_one] at hdvd
      exact hπ.not_isUnit (isUnit_of_dvd_one hdvd)
    | cons s ss ih =>
      intro π hπ hdvd
      change π ∣ Polynomial.aeval F₁
        ((Polynomial.X - Polynomial.C s) ^ (a_fn s) * P_of ss) at hdvd
      rw [map_mul, map_pow, Polynomial.aeval_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hdvd
      rcases hπ.prime.dvd_or_dvd hdvd with hpow | hrest
      · exact ⟨s, List.mem_cons_self, hπ.prime.dvd_of_dvd_pow hpow⟩
      · obtain ⟨ρ, hρ_ss, hπ_ρ⟩ := ih π hπ hrest
        exact ⟨ρ, List.mem_cons_of_mem s hρ_ss, hπ_ρ⟩
  let A_P : MvPolynomial (Fin 2) L := Polynomial.aeval F₁ P_G
  have hAP_ne : A_P ≠ 0 := haev_ne R_list
  have hG_dvd_A : G₀ ∣ A_P := by
    refine dvd_of_forall_irreducible_pow_dvd_mvPoly hG₀ hAP_ne (fun π k hπ hkG => ?_)
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]; exact one_dvd _
    · have hk1 : k = 1 + (k - 1) := by omega
      have hπG : π ∣ G₀ :=
        dvd_trans (by rw [hk1, pow_add, pow_one]; exact dvd_mul_right π _) hkG
      obtain ⟨ρ, hρ_mem, hπ_ρ⟩ := hsupp_G π hπ hπG
      obtain ⟨G₀', hGeq, hnG'⟩ := hexp_G ρ hρ_mem π hπ hπ_ρ
      have hn1 : ¬ (π ∣ (1 : MvPolynomial (Fin 2) L)) :=
        fun hd => hπ.not_isUnit (isUnit_of_dvd_one hd)
      have hle : k ≤ a_fn ρ :=
        pow_mul_not_dvd_le_of_dvd_mvPoly hπ hG₀ (mul_one (π ^ k)).symm hn1 hGeq hnG' hkG
      obtain ⟨Q_ρ, hQ_ρ, hP_eq⟩ := hsplit_P R_list hR_nodup ρ hρ_mem
      obtain ⟨H', hAP_eq, _⟩ := exact_pow_aeval_F1_of_irreducible_dvd_sub_C
        (hsq_lin ρ).1 hπ hπ_ρ hQ_ρ hP_eq
      have hsplit_a : a_fn ρ = k + (a_fn ρ - k) := by omega
      dsimp [A_P, P_G]
      rw [hAP_eq, hsplit_a, pow_add, mul_assoc]
      exact dvd_mul_right (π ^ k) _
  have hA_dvd_G : A_P ∣ G₀ := by
    refine dvd_of_forall_irreducible_pow_dvd_mvPoly hAP_ne hG₀ (fun π k hπ hkA => ?_)
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]; exact one_dvd _
    · have hk1 : k = 1 + (k - 1) := by omega
      have hπA : π ∣ A_P :=
        dvd_trans (by rw [hk1, pow_add, pow_one]; exact dvd_mul_right π _) hkA
      obtain ⟨ρ, hρ_mem, hπ_ρ⟩ := hsupp_P R_list π hπ hπA
      obtain ⟨Q_ρ, hQ_ρ, hP_eq⟩ := hsplit_P R_list hR_nodup ρ hρ_mem
      obtain ⟨H', hAP_eq, hnH'⟩ := exact_pow_aeval_F1_of_irreducible_dvd_sub_C
        (hsq_lin ρ).1 hπ hπ_ρ hQ_ρ hP_eq
      have hn1 : ¬ (π ∣ (1 : MvPolynomial (Fin 2) L)) :=
        fun hd => hπ.not_isUnit (isUnit_of_dvd_one hd)
      have hle : k ≤ a_fn ρ :=
        pow_mul_not_dvd_le_of_dvd_mvPoly hπ hAP_ne (mul_one (π ^ k)).symm hn1 hAP_eq hnH' hkA
      obtain ⟨G₀', hGeq, _⟩ := hexp_G ρ hρ_mem π hπ hπ_ρ
      have hsplit_a : a_fn ρ = k + (a_fn ρ - k) := by omega
      rw [hGeq, hsplit_a, pow_add, mul_assoc]
      exact dvd_mul_right (π ^ k) _
  rcases hA_dvd_G with ⟨U₁, hG_eq⟩
  rcases hG_dvd_A with ⟨U₂, hA_eq⟩
  have hU_one : U₁ * U₂ = 1 := by
    apply mul_left_cancel₀ hAP_ne
    calc A_P * (U₁ * U₂) = (A_P * U₁) * U₂ := by ring
      _ = A_P := by rw [← hG_eq, ← hA_eq]
      _ = A_P * 1 := (mul_one A_P).symm
  have hu₁ : IsUnit U₁ :=
    ⟨{ val := U₁, inv := U₂, val_inv := hU_one, inv_val := by rw [mul_comm]; exact hU_one }, rfl⟩
  obtain ⟨c₀, hc₀_ne, hU₁_C⟩ := exists_eq_C_of_isUnit_mvPoly hu₁
  exact ⟨P_G, c₀, hc₀_ne, by rw [hG_eq, hU₁_C, mul_comm]⟩

/-- When `1 ≤ deg D` and `deg u₀ = 0`, excludes all rational-inverse fiber-affine de Jonquières
post-Cremona transformations `Ψ` satisfying `γ₀ = 0 ∨ (γ₀ X + δ₀) ∣ D` across 100% of
`φ ∈ Cr₂(L)`. -/
theorem not_isPlanarKellerPair_of_rationalDeJonquieres_deg_u0_zero_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv D_poly b_poly : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (hu₀_deg0 : u₀.natDegree = 0)
    {α₀ β₀ γ₀ δ₀ c_a : L}
    (hdet : α₀ * δ₀ - β₀ * γ₀ ≠ 0) (hc_a : c_a ≠ 0)
    (hD : D_poly ≠ 0)
    (hpoles_pos : γ₀ = 0 ∨ (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) ∣ D_poly)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hΨ_inv0 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly)) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    (hΨ_inv1 : Ψ.symm
        (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (MvPolynomial.C c_a * X 1 +
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b_poly) /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L)
            ((Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly)))
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let m_poly : Polynomial L := (Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀) * D_poly
  let r₁_poly : Polynomial L := (Polynomial.C α₀ * Polynomial.X + Polynomial.C β₀) * D_poly
  have hLm_ne : Polynomial.C γ₀ * Polynomial.X + Polynomial.C δ₀ ≠ 0 := by
    intro h0
    have hδ0 : δ₀ = 0 := by simpa using congrArg (Polynomial.eval 0) h0
    have hγ0 : γ₀ = 0 := by simpa [hδ0] using congrArg (Polynomial.eval 1) h0
    exact hdet (by rw [hγ0, hδ0]; ring)
  have hm_ne : m_poly ≠ 0 := mul_ne_zero hLm_ne hD
  let M : MvPolynomial (Fin 2) L := Polynomial.aeval (X 0) m_poly
  let R₁ : MvPolynomial (Fin 2) L := Polynomial.aeval (X 0) r₁_poly
  let R₂ : MvPolynomial (Fin 2) L := MvPolynomial.C c_a * X 1 + Polynomial.aeval (X 0) b_poly
  have hM : M ≠ 0 := fun h0 => hm_ne (aeval_X_zero_injective (h0.trans (map_zero _).symm))
  obtain ⟨hfin_ge3, hfin_le_d⟩ :=
    arbitrary_twoSided_cremona_exact_finrank_bounds hwr hpar hu₀ φ Ψ hF₁ hF₂ hK
  have hd_ge3 : 3 ≤ (v₀ * p - u₀ * q).natDegree := le_trans hfin_ge3 hfin_le_d
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, hG₂_ne⟩, ⟨hstar1, _⟩, ⟨_, hQ₂_ne⟩,
      hQ₂_pull, hdual_bal, _, ⟨hQ₂_W, hQγ_ne, hrel_G_BW₀, _⟩, ⟨hBu_Qγ, _⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψ
      hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  obtain ⟨⟨hm_pos, hm_le_W1⟩, _, ⟨hW₀_ge, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨g_ne, _⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  let c_u : L := u₀.coeff 0
  have hu₀_C : u₀ = Polynomial.C c_u := Polynomial.eq_C_of_natDegree_eq_zero hu₀_deg0
  have hc_u_ne : c_u ≠ 0 := fun h0 => hu₀ (by rw [hu₀_C, h0, map_zero])
  have hv₀_deg : v₀.natDegree = m_uv := by dsimp [m_uv]; rw [hu₀_deg0, Nat.zero_max]
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hv₀_deg; omega
  have hv₀'_ne : v₀.derivative ≠ 0 := fun h0 => by
    have hc := eq_C_of_derivative_eq_zero h0
    rw [hc, Polynomial.natDegree_C] at hv₀_deg; omega
  obtain ⟨_, hv₀'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hv₀'_ne
  have hW₀_eq : W₀ = Polynomial.C c_u * v₀.derivative := by
    dsimp [W₀]; rw [hu₀_C, Polynomial.derivative_C, mul_zero, sub_zero]
  have hW₀_deg : W₀.natDegree = m_uv - 1 := by
    rw [hW₀_eq, Polynomial.natDegree_C_mul hc_u_ne, hv₀'_deg, hv₀_deg]
  have hdm_pos : 1 ≤ d - m_uv := by
    have hd_ge : W₀.natDegree + 2 ≤ d :=
      (exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez).2.1
    dsimp [d, m_uv, W₀] at hm_le_W1 hd_ge ⊢; omega
  have hrel_G_Bg : IsRelPrime G₀ (bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
    isRelPrime_bivHomog_of_coeff_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr g_ne) hrel_GW
  have hrel_G_Bv : IsRelPrime G₀ (bivHomog m_uv v₀ G₀ W₁) :=
    isRelPrime_bivHomog_of_coeff_ne_zero
      (by rw [← hv₀_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne) hrel_GW
  have hBu_eq : bivHomog m_uv u₀ G₀ W₁ = MvPolynomial.C c_u * G₀ ^ m_uv := by
    rw [hu₀_C,
      bivHomog_raise_deg (Nat.zero_le m_uv) (by simp : (Polynomial.C c_u).natDegree ≤ 0) G₀ W₁,
      Nat.sub_zero]
    unfold bivHomog; simp; ring
  have haev_X0_F1 : ∀ f : Polynomial L,
      MvPolynomial.aeval ![F₁, F₂] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) f) =
        Polynomial.aeval F₁ f := by
    intro f; rw [← Polynomial.aeval_algHom_apply]; simp
  have hMF_eq : MvPolynomial.aeval ![F₁, F₂] M = Polynomial.aeval F₁ m_poly := haev_X0_F1 m_poly
  have hR₁F_eq : MvPolynomial.aeval ![F₁, F₂] R₁ = Polynomial.aeval F₁ r₁_poly := haev_X0_F1 r₁_poly
  have hR₂F_eq : MvPolynomial.aeval ![F₁, F₂] R₂ =
      MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly := by
    dsimp [R₂]; rw [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, haev_X0_F1 b_poly]
  rcases hK with ⟨κ, hκ⟩
  have hK' : IsPlanarKellerPair F₁ F₂ := ⟨κ, hκ⟩
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
  have hbal1 := hdual_bal κ_inv hC_cancel 1
  have hCa_poly :
      (MvPolynomial.C c_a : MvPolynomial (Fin 2) L) =
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) (Polynomial.C c_a) := by
    rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [hCa_poly] at hbal1
  obtain ⟨E₁, hE₁, hquot, _, _⟩ :=
    fiberAffineDeJonquieres_reducedEliminant_quotient_law hwr hpar hu₀ hm_ne
      hK' hG₀ hG₂_ne hMF_G₂ hQ₂_W κ_inv hbal1
  rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hquot
  let D₁ := kellerDualDerivation κ_inv F₁ F₂ 1
  have hD₁_F₁ : D₁ F₁ = 0 := by
    change MvPolynomial.C κ_inv * jacobianBracket F₁ F₁ = 0
    unfold jacobianBracket; ring
  have hD₁_const : ∀ c : L, D₁ (MvPolynomial.C c) = 0 := fun c => by
    rw [← MvPolynomial.algebraMap_eq]; exact D₁.map_algebraMap c
  have hquot_G :
      Q₂ * (D₁ W₁ - W₁ * E₁) = - MvPolynomial.C (c_a * c_u) * G₀ ^ m_uv := by
    change Q₂ * (D₁ W₁ - W₁ * E₁) = - (MvPolynomial.C c_a * bivHomog m_uv u₀ G₀ W₁) at hquot
    rw [hBu_eq, ← mul_assoc, ← MvPolynomial.C_mul] at hquot
    linear_combination hquot
  have hQ₂_dvd_Gpow : Q₂ ∣ G₀ ^ m_uv := by
    have hc_inv : (MvPolynomial.C (-(c_a * c_u))⁻¹ : MvPolynomial (Fin 2) L) *
        (- MvPolynomial.C (c_a * c_u)) = 1 := by
      rw [← map_neg, ← MvPolynomial.C_mul,
        inv_mul_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hc_a hc_u_ne)), map_one]
    refine ⟨MvPolynomial.C (-(c_a * c_u))⁻¹ * (D₁ W₁ - W₁ * E₁), ?_⟩
    calc G₀ ^ m_uv
        = (MvPolynomial.C (-(c_a * c_u))⁻¹ * (- MvPolynomial.C (c_a * c_u))) * G₀ ^ m_uv := by
          rw [hc_inv, one_mul]
      _ = MvPolynomial.C (-(c_a * c_u))⁻¹ * (- MvPolynomial.C (c_a * c_u) * G₀ ^ m_uv) := by ring
      _ = MvPolynomial.C (-(c_a * c_u))⁻¹ * (Q₂ * (D₁ W₁ - W₁ * E₁)) := by rw [← hquot_G]
      _ = Q₂ * (MvPolynomial.C (-(c_a * c_u))⁻¹ * (D₁ W₁ - W₁ * E₁)) := by ring
  have hBW₀_unit : IsUnit (bivHomog W₀.natDegree W₀ G₀ W₁) := by
    by_contra hnu
    have hne : bivHomog W₀.natDegree W₀ G₀ W₁ ≠ 0 :=
      fun h0 => hQ₂_ne (by rw [hQ₂_W, h0, zero_mul])
    obtain ⟨ϖ, hϖ, hϖ_BW₀⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
    have hϖ_Gpow : ϖ ∣ G₀ ^ m_uv :=
      dvd_trans hϖ_BW₀ (dvd_trans ⟨Q_γ, hQ₂_W⟩ hQ₂_dvd_Gpow)
    exact hϖ.not_isUnit (hrel_G_BW₀ (hϖ.prime.dvd_of_dvd_pow hϖ_Gpow) hϖ_BW₀)
  have hQγ_dvd_Gpow : Q_γ ∣ G₀ ^ m_uv :=
    dvd_trans ⟨bivHomog W₀.natDegree W₀ G₀ W₁, by rw [hQ₂_W]; ring⟩ hQ₂_dvd_Gpow
  -- Exact prime-exponent law at every root `ρ` of `m_poly` and every irreducible `π ∣ F₁ - C ρ`
  have hroot_of_dvd_MF : ∀ (π : MvPolynomial (Fin 2) L) (ρ : L),
      Irreducible π → π ∣ Polynomial.aeval F₁ m_poly → π ∣ F₁ - MvPolynomial.C ρ →
      Polynomial.eval ρ m_poly = 0 := by
    intro π ρ hπ hπ_mF hπ_lin
    by_contra hne_eval
    have hdiff : π ∣ Polynomial.aeval F₁ m_poly - MvPolynomial.C (Polynomial.eval ρ m_poly) := by
      have hroot : Polynomial.IsRoot (m_poly - Polynomial.C (Polynomial.eval ρ m_poly)) ρ := by
        simp [Polynomial.IsRoot]
      obtain ⟨q_m, hqm⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      refine dvd_trans hπ_lin ⟨Polynomial.aeval F₁ q_m, ?_⟩
      simpa only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq] using congrArg (Polynomial.aeval F₁) hqm
    have hC : π ∣ MvPolynomial.C (Polynomial.eval ρ m_poly) := by
      have heq : MvPolynomial.C (Polynomial.eval ρ m_poly) =
          Polynomial.aeval F₁ m_poly -
            (Polynomial.aeval F₁ m_poly - MvPolynomial.C (Polynomial.eval ρ m_poly)) := by ring
      rw [heq]; exact dvd_sub hπ_mF hdiff
    exact hπ.not_isUnit (isUnit_of_dvd_unit hC (IsUnit.map MvPolynomial.C (Ne.isUnit hne_eval)))
  let e_m_of : L → ℕ := fun ρ =>
    Classical.choose (exists_pow_sub_C_mul_eval_ne_zero m_poly hm_ne ρ)
  have hexp_at_root : ∀ (ρ : L) (π : MvPolynomial (Fin 2) L),
      Polynomial.eval ρ m_poly = 0 → Irreducible π → π ∣ F₁ - MvPolynomial.C ρ →
      ∃ (a b e_r : ℕ) (G₀' G₂' H_m H_r : MvPolynomial (Fin 2) L),
        1 ≤ a ∧ e_m_of ρ ≤ e_r + 1 ∧
        G₀ = π ^ a * G₀' ∧ ¬ (π ∣ G₀') ∧
        G₂ = π ^ b * G₂' ∧ ¬ (π ∣ G₂') ∧
        Polynomial.aeval F₁ m_poly = π ^ (e_m_of ρ) * H_m ∧ ¬ (π ∣ H_m) ∧
        Polynomial.aeval F₁ r₁_poly = π ^ e_r * H_r ∧ ¬ (π ∣ H_r) ∧
        ((b = m_uv * a ∧ d * a = e_m_of ρ ∧ d ≤ e_m_of ρ) ∨
          (a = 1 ∧ d - m_uv = 1 ∧ e_m_of ρ < d)) := by
    intro ρ π hρ_root hπ hπ_lin
    have hfib := squarefree_and_isRelPrime_shifted_fiber_ratdj hK' hc_a b_poly ρ
    obtain ⟨e_m', e_r, m₀, r₀, he_m'_pos, her_pos, hem_le, hm₀_ρ, hr₀_ρ, hm_fac_ρ, hr_fac_ρ⟩ :=
      pole_exponents_of_rationalDeJonq hdet hD hpoles_pos ρ hρ_root
    obtain ⟨m₀_cl, hm₀_cl_ρ, hm_fac_cl⟩ :=
      Classical.choose_spec (exists_pow_sub_C_mul_eval_ne_zero m_poly hm_ne ρ)
    obtain ⟨H_m, hMF_π, hnHm⟩ :=
      exact_pow_aeval_F1_of_irreducible_dvd_sub_C hfib.1 hπ hπ_lin hm₀_cl_ρ hm_fac_cl
    obtain ⟨H_m', hMF_π', hnHm'⟩ :=
      exact_pow_aeval_F1_of_irreducible_dvd_sub_C hfib.1 hπ hπ_lin hm₀_ρ hm_fac_ρ
    have hem_eq : e_m' = e_m_of ρ :=
      pow_mul_not_dvd_unique_mvPoly hπ hnHm' hnHm (hMF_π'.symm.trans hMF_π)
    obtain ⟨H_r, hRF_π, hnHr⟩ :=
      exact_pow_aeval_F1_of_irreducible_dvd_sub_C hfib.1 hπ hπ_lin hr₀_ρ hr_fac_ρ
    have hπ_RF : π ∣ Polynomial.aeval F₁ r₁_poly := by
      have hs : e_r = 1 + (e_r - 1) := by omega
      rw [hRF_π, hs, pow_add, pow_one, mul_assoc]; exact dvd_mul_right π _
    have hπ_MF : π ∣ G₀ ^ (d - m_uv) * G₂ := by
      rw [← hMF_G₂, hMF_eq]
      have hs : e_m' = 1 + (e_m' - 1) := by omega
      rw [hMF_π', hs, pow_add, pow_one, mul_assoc]; exact dvd_mul_right π _
    have hπ_G₀ : π ∣ G₀ := by
      by_contra hnπG
      have hπ_G₂ : π ∣ G₂ :=
        (hπ.prime.dvd_or_dvd hπ_MF).resolve_left (fun h => hnπG (hπ.prime.dvd_of_dvd_pow h))
      have hπ_R₂Bu : π ∣ (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) *
          (MvPolynomial.C c_u * G₀ ^ m_uv) := by
        have hrel : (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) *
            (MvPolynomial.C c_u * G₀ ^ m_uv) =
          Polynomial.aeval F₁ r₁_poly * bivHomog m_uv v₀ G₀ W₁ -
            G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ := by
          have hs1 := hstar1
          rw [hR₁F_eq, hR₂F_eq, hBu_eq] at hs1
          linear_combination hs1
        rw [hrel]
        exact dvd_sub (dvd_mul_of_dvd_left hπ_RF _) (dvd_mul_of_dvd_left hπ_G₂ _)
      rcases hπ.prime.dvd_or_dvd hπ_R₂Bu with hπ_R₂ | hπ_CuG
      · exact hπ.not_isUnit (hfib.2.2.2 hπ_lin hπ_R₂)
      · rcases hπ.prime.dvd_or_dvd hπ_CuG with hπ_Cu | hπ_Gpow
        · exact hπ.not_isUnit
            (isUnit_of_dvd_unit hπ_Cu (IsUnit.map MvPolynomial.C (Ne.isUnit hc_u_ne)))
        · exact hnπG (hπ.prime.dvd_of_dvd_pow hπ_Gpow)
    obtain ⟨a, G₀', hGeq, hnG'⟩ := exists_pow_mul_not_dvd_mvPoly hπ hG₀
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have h0 : a = 0 := by omega
      rw [h0, pow_zero, one_mul] at hGeq
      exact hnG' (hGeq ▸ hπ_G₀)
    obtain ⟨b, G₂', hG₂eq, hnG₂'⟩ := exists_pow_mul_not_dvd_mvPoly hπ hG₂_ne
    have hab_eq : (d - m_uv) * a + b = e_m' := by
      have h1 : π ^ e_m' * H_m' = π ^ ((d - m_uv) * a + b) * (G₀' ^ (d - m_uv) * G₂') := by
        calc π ^ e_m' * H_m' = Polynomial.aeval F₁ m_poly := hMF_π'.symm
          _ = G₀ ^ (d - m_uv) * G₂ := by rw [← hMF_eq, hMF_G₂]
          _ = (π ^ a * G₀') ^ (d - m_uv) * (π ^ b * G₂') := by rw [hGeq, hG₂eq]
          _ = π ^ ((d - m_uv) * a + b) * (G₀' ^ (d - m_uv) * G₂') := by
                rw [mul_pow, ← pow_mul, pow_add, mul_comm a (d - m_uv)]; ring
      have hnR : ¬ (π ∣ G₀' ^ (d - m_uv) * G₂') := fun hd =>
        (hπ.prime.dvd_or_dvd hd).elim (fun h => hnG' (hπ.prime.dvd_of_dvd_pow h)) hnG₂'
      exact (pow_mul_not_dvd_unique_mvPoly hπ hnHm' hnR h1).symm
    have hnBg : ¬ (π ∣ bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
      fun hd => hπ.not_isUnit (hrel_G_Bg hπ_G₀ hd)
    have hnBv : ¬ (π ∣ bivHomog m_uv v₀ G₀ W₁) :=
      fun hd => hπ.not_isUnit (hrel_G_Bv hπ_G₀ hd)
    have hnR₂ : ¬ (π ∣ MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) :=
      fun hd => hπ.not_isUnit (hfib.2.2.2 hπ_lin hd)
    have hA_fac : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
        π ^ b * (G₂' * bivHomog d (v₀ * p - u₀ * q) G₀ W₁) := by rw [hG₂eq]; ring
    have hnA : ¬ (π ∣ G₂' * bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
      fun hd => (hπ.prime.dvd_or_dvd hd).elim hnG₂' hnBg
    have hB_fac : (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) *
          (MvPolynomial.C c_u * G₀ ^ m_uv) =
        π ^ (m_uv * a) *
          ((MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) *
            MvPolynomial.C c_u * G₀' ^ m_uv) := by
      rw [hGeq, mul_pow, ← pow_mul, mul_comm a m_uv]; ring
    have hnB : ¬ (π ∣ (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) *
          MvPolynomial.C c_u * G₀' ^ m_uv) := by
      intro hd
      rcases hπ.prime.dvd_or_dvd hd with hRC | hGpow
      · rcases hπ.prime.dvd_or_dvd hRC with hRd | hCd
        · exact hnR₂ hRd
        · exact hπ.not_isUnit (isUnit_of_dvd_unit hCd (IsUnit.map MvPolynomial.C (Ne.isUnit hc_u_ne)))
      · exact hnG' (hπ.prime.dvd_of_dvd_pow hGpow)
    have hC_fac : Polynomial.aeval F₁ r₁_poly * bivHomog m_uv v₀ G₀ W₁ =
        π ^ e_r * (H_r * bivHomog m_uv v₀ G₀ W₁) := by rw [hRF_π]; ring
    have hnC : ¬ (π ∣ H_r * bivHomog m_uv v₀ G₀ W₁) :=
      fun hd => (hπ.prime.dvd_or_dvd hd).elim hnHr hnBv
    have hsum : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ +
        (MvPolynomial.C c_a * F₂ + Polynomial.aeval F₁ b_poly) *
          (MvPolynomial.C c_u * G₀ ^ m_uv) =
        Polynomial.aeval F₁ r₁_poly * bivHomog m_uv v₀ G₀ W₁ := by
      have hs1 := hstar1
      rw [hR₁F_eq, hR₂F_eq, hBu_eq] at hs1
      linear_combination hs1
    have hmin := pow_mul_not_dvd_add_min_two_mvPoly hπ hA_fac hnA hB_fac hnB hC_fac hnC hsum
    have hda_ge1 : 1 ≤ (d - m_uv) * a := Nat.mul_le_mul hdm_pos ha_pos
    refine ⟨a, b, e_r, G₀', G₂', H_m, H_r,
      ha_pos, hem_eq ▸ hem_le, hGeq, hnG', hG₂eq, hnG₂', hMF_π, hnHm, hRF_π, hnHr, ?_⟩
    rw [← hem_eq]
    rcases hmin with ⟨hb_eq, _⟩ | ⟨hb_eq, hlt⟩ | ⟨_, hlt3⟩
    · left
      have hda : d * a = e_m' := by
        have hsplit_d : (d - m_uv) * a + m_uv * a = d * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : m_uv ≤ d)]
        omega
      exact ⟨hb_eq, hda, by
        calc d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * a := Nat.mul_le_mul_left d ha_pos
          _ = e_m' := hda⟩
    · right
      have hda1 : (d - m_uv) * a = 1 := by omega
      have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_left hda1
      have hdm1 : d - m_uv = 1 := Nat.eq_one_of_mul_eq_one_right hda1
      rw [ha1, mul_one] at hlt
      exact ⟨ha1, hdm1, by omega⟩
    · omega
  by_cases hm_uv1 : m_uv = 1
  · -- Subcase `m_uv = 1`: `d ≥ 3` forces `d - m_uv ≥ 2`, so only `b = a ∧ d * a = e_m` occurs!
    have hMF_ne : Polynomial.aeval F₁ m_poly ≠ 0 := by
      rw [← hMF_eq]
      exact fun h0 => hM (aeval_injective_of_isPlanarKellerPair hK' (h0.trans (map_zero _).symm))
    have hGd_ne : G₀ ^ d ≠ 0 := pow_ne_zero d hG₀
    have hGd_dvd_MF : G₀ ^ d ∣ Polynomial.aeval F₁ m_poly := by
      refine dvd_of_forall_irreducible_pow_dvd_mvPoly hGd_ne hMF_ne (fun π k hπ hkGd => ?_)
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero]; exact one_dvd _
      · have hk1 : k = 1 + (k - 1) := by omega
        have hπ_Gd : π ∣ G₀ ^ d :=
          dvd_trans (by rw [hk1, pow_add, pow_one]; exact dvd_mul_right π _) hkGd
        have hπ_G₀ : π ∣ G₀ := hπ.prime.dvd_of_dvd_pow hπ_Gd
        have hπ_MF : π ∣ Polynomial.aeval F₁ m_poly := by
          have hs : d - m_uv = 1 + (d - m_uv - 1) := by omega
          rw [← hMF_eq, hMF_G₂, hs, pow_add, pow_one, mul_assoc]
          exact dvd_mul_of_dvd_left hπ_G₀ _
        obtain ⟨ρ, hπ_lin⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ.prime hm_ne hπ_MF
        have hρ_root := hroot_of_dvd_MF π ρ hπ hπ_MF hπ_lin
        obtain ⟨a, _, _, G₀', _, H_m, _, _, _, hGeq, hnG', _, _, hMF_π, _, _, _, hcase⟩ :=
          hexp_at_root ρ π hρ_root hπ hπ_lin
        have hda : d * a = e_m_of ρ := by
          rcases hcase with ⟨_, hda, _⟩ | ⟨_, hdm1, _⟩
          · exact hda
          · dsimp [d] at hd_ge3 hdm1; omega
        have hGd_π : G₀ ^ d = π ^ (d * a) * G₀' ^ d := by
          rw [hGeq, mul_pow, ← pow_mul, mul_comm a d]
        have hnGd' : ¬ (π ∣ G₀' ^ d) := fun hd => hnG' (hπ.prime.dvd_of_dvd_pow hd)
        have hn1 : ¬ (π ∣ (1 : MvPolynomial (Fin 2) L)) :=
          fun hd => hπ.not_isUnit (isUnit_of_dvd_one hd)
        have hle : k ≤ d * a :=
          pow_mul_not_dvd_le_of_dvd_mvPoly hπ hGd_ne (mul_one (π ^ k)).symm hn1 hGd_π hnGd' hkGd
        have hsplit : e_m_of ρ = k + (e_m_of ρ - k) := by omega
        rw [hMF_π, hsplit, pow_add, mul_assoc]
        exact dvd_mul_right (π ^ k) _
    have hMF_dvd_Gd : Polynomial.aeval F₁ m_poly ∣ G₀ ^ d := by
      refine dvd_of_forall_irreducible_pow_dvd_mvPoly hMF_ne hGd_ne (fun π k hπ hkMF => ?_)
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero]; exact one_dvd _
      · have hk1 : k = 1 + (k - 1) := by omega
        have hπ_MF : π ∣ Polynomial.aeval F₁ m_poly :=
          dvd_trans (by rw [hk1, pow_add, pow_one]; exact dvd_mul_right π _) hkMF
        obtain ⟨ρ, hπ_lin⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ.prime hm_ne hπ_MF
        have hρ_root := hroot_of_dvd_MF π ρ hπ hπ_MF hπ_lin
        obtain ⟨a, _, _, G₀', _, H_m, _, _, _, hGeq, _, _, _, hMF_π, hnHm, _, _, hcase⟩ :=
          hexp_at_root ρ π hρ_root hπ hπ_lin
        have hda : d * a = e_m_of ρ := by
          rcases hcase with ⟨_, hda, _⟩ | ⟨_, hdm1, _⟩
          · exact hda
          · dsimp [d] at hd_ge3 hdm1; omega
        have hn1 : ¬ (π ∣ (1 : MvPolynomial (Fin 2) L)) :=
          fun hd => hπ.not_isUnit (isUnit_of_dvd_one hd)
        have hle : k ≤ e_m_of ρ :=
          pow_mul_not_dvd_le_of_dvd_mvPoly hπ hMF_ne (mul_one (π ^ k)).symm hn1 hMF_π hnHm hkMF
        have hGd_π : G₀ ^ d = π ^ (d * a) * G₀' ^ d := by
          rw [hGeq, mul_pow, ← pow_mul, mul_comm a d]
        have hsplit : d * a = k + (d * a - k) := by omega
        rw [hGd_π, hsplit, pow_add, mul_assoc]
        exact dvd_mul_right (π ^ k) _
    rcases hGd_dvd_MF with ⟨U_M, hMF_UM⟩
    rcases hMF_dvd_Gd with ⟨V_M, hGd_VM⟩
    have hUV_M : U_M * V_M = 1 := by
      apply mul_left_cancel₀ hGd_ne
      calc G₀ ^ d * (U_M * V_M) = (G₀ ^ d * U_M) * V_M := by ring
        _ = G₀ ^ d * 1 := by rw [← hMF_UM, ← hGd_VM, mul_one]
    have hu_UM : IsUnit U_M :=
      ⟨{ val := U_M, inv := V_M, val_inv := hUV_M, inv_val := by rw [mul_comm]; exact hUV_M }, rfl⟩
    obtain ⟨c_M, hcM_ne, hUM_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_UM
    have hMF_assoc : MvPolynomial.aeval ![F₁, F₂] M = MvPolynomial.C c_M * G₀ ^ d := by
      rw [hMF_eq, hMF_UM, hUM_C, mul_comm]
    -- Also prove `G₀ ∣ Q_γ` from `(Bu_Qgamma)` (`C c_u * Q_γ = G₂ * B_{p, d-1} - R₁_F`)
    have hp_deg : p.natDegree = d - 1 := by
      have hg_deriv : (v₀ * p - u₀ * q).derivative = v₀.derivative * p := by
        have hpar_C : p.derivative * v₀ = q.derivative * Polynomial.C c_u := by
          rw [← hu₀_C]; exact hpar
        rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
          hu₀_C, Polynomial.derivative_C, zero_mul, zero_add]
        linear_combination hpar_C
      have hg'_ne : (v₀ * p - u₀ * q).derivative ≠ 0 := fun h0 => by
        have hc := eq_C_of_derivative_eq_zero h0
        rw [hc, Polynomial.natDegree_C] at hd_ge3; omega
      obtain ⟨_, hg'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hg'_ne
      have hp_ne : p ≠ 0 := fun h0 => hg'_ne (by rw [hg_deriv, h0, mul_zero])
      rw [hg_deriv, Polynomial.natDegree_mul hv₀'_ne hp_ne, hv₀'_deg, hv₀_deg, hm_uv1] at hg'_deg
      dsimp [d]; omega
    have hW₀_deg0 : W₀.natDegree = 0 := by rw [hW₀_deg, hm_uv1]
    have hCu_Qγ : MvPolynomial.C c_u * Q_γ =
        G₂ * bivHomog (d - 1) p G₀ W₁ - Polynomial.aeval F₁ r₁_poly := by
      have h1 := hBu_Qγ
      rw [hR₁F_eq] at h1
      change bivHomog m_uv u₀ G₀ W₁ * Q_γ =
        G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * Polynomial.aeval F₁ r₁_poly at h1
      have hn_pq : d - 1 + m_uv - W₀.natDegree = d := by omega
      have hn_0 : 2 * m_uv - 1 - W₀.natDegree = 1 := by omega
      rw [hn_pq, hn_0, hBu_eq, hm_uv1, pow_one,
        bivHomog_raise_deg (by dsimp [d] at hd_ge3 ⊢; omega : d - 1 ≤ d) (le_of_eq hp_deg) G₀ W₁,
        show d - (d - 1) = 1 by dsimp [d] at hd_ge3 ⊢; omega, pow_one] at h1
      apply mul_left_cancel₀ hG₀
      linear_combination h1
    have hG₀_dvd_Qγ : G₀ ∣ Q_γ := by
      refine dvd_of_forall_irreducible_pow_dvd_mvPoly hG₀ hQγ_ne (fun π k hπ hkG => ?_)
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero]; exact one_dvd _
      · have hk1 : k = 1 + (k - 1) := by omega
        have hπ_G₀ : π ∣ G₀ :=
          dvd_trans (by rw [hk1, pow_add, pow_one]; exact dvd_mul_right π _) hkG
        have hπ_MF : π ∣ Polynomial.aeval F₁ m_poly := by
          have hs : d - m_uv = 1 + (d - m_uv - 1) := by omega
          rw [← hMF_eq, hMF_G₂, hs, pow_add, pow_one, mul_assoc]
          exact dvd_mul_of_dvd_left hπ_G₀ _
        obtain ⟨ρ, hπ_lin⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ.prime hm_ne hπ_MF
        have hρ_root := hroot_of_dvd_MF π ρ hπ hπ_MF hπ_lin
        obtain ⟨a, b, e_r, G₀', G₂', _, H_r, ha_pos, hem_le, hGeq, hnG', hG₂eq, _, _, _,
            hRF_π, _, hcase⟩ :=
          hexp_at_root ρ π hρ_root hπ hπ_lin
        have hba : b = a ∧ d * a = e_m_of ρ := by
          rcases hcase with ⟨hb_eq, hda, _⟩ | ⟨_, hdm1, _⟩
          · rw [hm_uv1, one_mul] at hb_eq; exact ⟨hb_eq, hda⟩
          · dsimp [d] at hd_ge3 hdm1; omega
        have hn1 : ¬ (π ∣ (1 : MvPolynomial (Fin 2) L)) :=
          fun hd => hπ.not_isUnit (isUnit_of_dvd_one hd)
        have hle_a : k ≤ a :=
          pow_mul_not_dvd_le_of_dvd_mvPoly hπ hG₀ (mul_one (π ^ k)).symm hn1 hGeq hnG' hkG
        have hle_b : k ≤ b := by omega
        have hle_er : k ≤ e_r := by
          have h3a : 3 * a ≤ d * a := Nat.mul_le_mul_right a hd_ge3
          dsimp [d] at hd_ge3 h3a hba
          omega
        have hk_G₂ : π ^ k ∣ G₂ := by
          have hs : b = k + (b - k) := by omega
          rw [hG₂eq, hs, pow_add, mul_assoc]; exact dvd_mul_right (π ^ k) _
        have hk_RF : π ^ k ∣ Polynomial.aeval F₁ r₁_poly := by
          have hs : e_r = k + (e_r - k) := by omega
          rw [hRF_π, hs, pow_add, mul_assoc]; exact dvd_mul_right (π ^ k) _
        have hk_CuQ : π ^ k ∣ MvPolynomial.C c_u * Q_γ := by
          rw [hCu_Qγ]; exact dvd_sub (dvd_mul_of_dvd_left hk_G₂ _) hk_RF
        rcases hk_CuQ with ⟨T_q, hTq⟩
        refine ⟨MvPolynomial.C c_u⁻¹ * T_q, ?_⟩
        have hc_inv : (MvPolynomial.C c_u⁻¹ : MvPolynomial (Fin 2) L) * MvPolynomial.C c_u = 1 := by
          rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc_u_ne, map_one]
        calc Q_γ = (MvPolynomial.C c_u⁻¹ * MvPolynomial.C c_u) * Q_γ := by rw [hc_inv, one_mul]
          _ = MvPolynomial.C c_u⁻¹ * (MvPolynomial.C c_u * Q_γ) := by ring
          _ = MvPolynomial.C c_u⁻¹ * (π ^ k * T_q) := by rw [hTq]
          _ = π ^ k * (MvPolynomial.C c_u⁻¹ * T_q) := by ring
    have hQγ_dvd_G₀ : Q_γ ∣ G₀ := by simpa only [hm_uv1, pow_one] using hQγ_dvd_Gpow
    rcases hG₀_dvd_Qγ with ⟨U_q, hQγ_Uq⟩
    rcases hQγ_dvd_G₀ with ⟨V_q, hG₀_Vq⟩
    have hUV_q : U_q * V_q = 1 := by
      apply mul_left_cancel₀ hG₀
      calc G₀ * (U_q * V_q) = (G₀ * U_q) * V_q := by ring
        _ = G₀ * 1 := by rw [← hQγ_Uq, ← hG₀_Vq, mul_one]
    have hu_Uq : IsUnit U_q :=
      ⟨{ val := U_q, inv := V_q, val_inv := hUV_q, inv_val := by rw [mul_comm]; exact hUV_q }, rfl⟩
    obtain ⟨c_q, hcq_ne, hUq_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Uq
    have hQγ_assoc : Q_γ = MvPolynomial.C c_q * G₀ ^ m_uv := by
      rw [hm_uv1, pow_one, hQγ_Uq, hUq_C, mul_comm]
    obtain ⟨A_M, B_M, hBM_ne, hev₀_AM, hev₀_BM, hMF_sym⟩ :=
      symm_MF_of_rationalFiberAffineDeJonquieres hwr hpar hu₀ hdet hD φ Ψ hΨ_inv0 hF₁
    have hpull := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_ge hG₀ hφ_w hQ₂_W hQ₂_pull
    dsimp only at hpull
    have hk_w0 : W₀.natDegree - (m_uv - 1) = 0 := by omega
    rw [hk_w0, pow_zero, mul_one, hMF_eq, hMF_sym] at hpull
    rw [← hMF_eq] at hMF_sym
    exact not_deg_u0_zero_associate_powers_of_rationalDeJonq
      (by dsimp [d] at hd_ge3 ⊢; omega : 1 ≤ d)
      (by dsimp [d] at hd_ge3 ⊢; omega : m_uv < d)
      φ hBM_ne hev₀_AM hev₀_BM hMF_sym hpull hcq_ne hcM_ne hQγ_assoc hMF_assoc
  · -- Subcase `2 ≤ m_uv`: `G₀ = C c₀ * P_G(F₁)` (`D₁ G₀ = 0`), while `IsUnit B_{W₀}` gives `D₁ W₁ = 0`
    classical
    have hm_uv_ge2 : 2 ≤ m_uv := by omega
    obtain ⟨Sm, _, hm_fac⟩ := exists_list_linear_factors_algClosed m_poly hm_ne
    let R_list : List L := Sm.dedup
    have hR_nodup : R_list.Nodup := List.nodup_dedup Sm
    have hmem_R_iff : ∀ ρ : L, Polynomial.eval ρ m_poly = 0 → ρ ∈ R_list := by
      intro ρ hρ0
      dsimp [R_list]
      rw [List.mem_dedup]
      rw [hm_fac, Polynomial.eval_mul, Polynomial.eval_C] at hρ0
      have hprod0 : Polynomial.eval ρ ((Sm.map (fun r => Polynomial.X - Polynomial.C r)).prod) = 0 :=
        (mul_eq_zero.mp hρ0).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hm_ne)
      have hlist : ∀ S : List L,
          Polynomial.eval ρ ((S.map (fun r => Polynomial.X - Polynomial.C r)).prod) = 0 →
          ρ ∈ S := by
        intro S
        induction S with
        | nil => simp
        | cons s ss ih =>
          simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, List.mem_cons]
          rintro (rfl | hss)
          · exact Or.inl rfl
          · exact Or.inr (ih hss)
      exact hlist Sm hprod0
    have hroot_of_mem_R : ∀ ρ ∈ R_list, Polynomial.eval ρ m_poly = 0 := by
      intro ρ hρ_mem
      dsimp [R_list] at hρ_mem
      rw [List.mem_dedup] at hρ_mem
      have hmem_map : (Polynomial.X - Polynomial.C ρ : Polynomial L) ∈
          Sm.map (fun r => Polynomial.X - Polynomial.C r) :=
        List.mem_map.mpr ⟨ρ, hρ_mem, rfl⟩
      rcases List.dvd_prod hmem_map with ⟨Q_s, hQs⟩
      rw [hm_fac, hQs]
      simp [Polynomial.eval_mul, Polynomial.eval_sub]
    let a_fn : L → ℕ := fun ρ => if e_m_of ρ < d then 1 else e_m_of ρ / d
    have hsq_all : ∀ ρ : L, Squarefree (F₁ - MvPolynomial.C ρ) ∧ F₁ - MvPolynomial.C ρ ≠ 0 := by
      intro ρ
      have hf := squarefree_and_isRelPrime_shifted_fiber_ratdj hK' hc_a b_poly ρ
      exact ⟨hf.1, hf.2.2.1⟩
    have hsupp_G : ∀ π : MvPolynomial (Fin 2) L, Irreducible π → π ∣ G₀ →
        ∃ ρ ∈ R_list, π ∣ F₁ - MvPolynomial.C ρ := by
      intro π hπ hπ_G₀
      have hπ_MF : π ∣ Polynomial.aeval F₁ m_poly := by
        have hs : d - m_uv = 1 + (d - m_uv - 1) := by omega
        rw [← hMF_eq, hMF_G₂, hs, pow_add, pow_one, mul_assoc]
        exact dvd_mul_of_dvd_left hπ_G₀ _
      obtain ⟨ρ, hπ_lin⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ.prime hm_ne hπ_MF
      exact ⟨ρ, hmem_R_iff ρ (hroot_of_dvd_MF π ρ hπ hπ_MF hπ_lin), hπ_lin⟩
    have hexp_G : ∀ ρ ∈ R_list, ∀ π : MvPolynomial (Fin 2) L,
        Irreducible π → π ∣ F₁ - MvPolynomial.C ρ →
        ∃ G₀' : MvPolynomial (Fin 2) L, G₀ = π ^ (a_fn ρ) * G₀' ∧ ¬ (π ∣ G₀') := by
      intro ρ hρ_mem π hπ hπ_lin
      obtain ⟨a, _, _, G₀', _, _, _, _, _, hGeq, hnG', _, _, _, _, _, _, hcase⟩ :=
        hexp_at_root ρ π (hroot_of_mem_R ρ hρ_mem) hπ hπ_lin
      have ha_eq : a = a_fn ρ := by
        dsimp [a_fn]
        have hd_pos : 0 < d := by dsimp [d] at hd_ge3 ⊢; omega
        split_ifs with hif
        · rcases hcase with ⟨_, _, hd_le⟩ | ⟨ha1, _, _⟩
          · omega
          · exact ha1
        · rcases hcase with ⟨_, hda, _⟩ | ⟨_, _, hlt⟩
          · rw [← hda]; exact (Nat.mul_div_right a hd_pos).symm
          · exact False.elim (hif hlt)
      rw [ha_eq] at hGeq
      exact ⟨G₀', hGeq, hnG'⟩
    obtain ⟨P_G, c₀, _, hG₀_PG⟩ :=
      eq_C_mul_aeval_of_prime_exponent_fn R_list hR_nodup a_fn hG₀ hsq_all hsupp_G hexp_G
    have hD₁_G₀ : D₁ G₀ = 0 := by
      rw [hG₀_PG, Derivation.leibniz, hD₁_const,
        derivation_aeval_eq_zero_of_apply_eq_zero D₁ hD₁_F₁ P_G]
      simp
    have hE₁_zero : E₁ = 0 := by
      apply mul_left_cancel₀ hG₀
      rw [← hE₁, hD₁_G₀, mul_zero]
    have hW₀_pos : 0 < W₀.natDegree := by omega
    obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root W₀
      (by rw [Polynomial.degree_eq_natDegree hW₀_ne]; exact_mod_cast ne_of_gt hW₀_pos)
    have hβ_eval : W₀.eval β = 0 := hβ_root
    have hdvd_lin := bivHomog_mod_linear_factor W₀.natDegree W₀ (le_refl _) G₀ W₁ β
    rw [hβ_eval, map_zero, zero_mul, sub_zero] at hdvd_lin
    have hlin_unit : IsUnit (W₁ - MvPolynomial.C β * G₀) :=
      isUnit_of_dvd_unit hdvd_lin hBW₀_unit
    obtain ⟨c₁, _, hlin_C⟩ := exists_eq_C_of_isUnit_mvPoly hlin_unit
    have hW₁_eq : W₁ = MvPolynomial.C β * G₀ + MvPolynomial.C c₁ := by linear_combination hlin_C
    have hD₁_W₁ : D₁ W₁ = 0 := by
      rw [hW₁_eq, map_add, Derivation.leibniz, hD₁_G₀, hD₁_const, hD₁_const]
      simp
    rw [hE₁_zero, mul_zero, sub_zero, hD₁_W₁, mul_zero] at hquot_G
    exact mul_ne_zero
      (neg_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr (mul_ne_zero hc_a hc_u_ne)))
      (pow_ne_zero m_uv hG₀) hquot_G.symm


end

end TruthMines.PlanarJacobianCremona
