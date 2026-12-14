import TruthMines.PlanarJacobianCremona.ProjectiveFiberUnitQuotientExclusion

/-!
# Unconditional Exclusion of Squarefree Polynomial-Inverse Fiber-Affine De Jonquières Post-Cremona Transformations

This compact module generalizes `AffineBlowupPostExclusion.lean` (`Ψ_blow(U, V) = (U, V / U)`) to
exclude **100% of pre-Cremona transformations `φ ∈ Cr₂(K)`** composed with **every**
polynomial-inverse fiber-affine de Jonquières post-Cremona transformation

$$\Psi(U, V) = \left(U,\; \frac{V - b(U)}{a(U)}\right), \qquad
  \Psi^{-1}(u_1, u_2) = \bigl(u_1,\; a(u_1) u_2 + b(u_1)\bigr)$$

with arbitrary polynomial shift `b ∈ K[X]` and arbitrary nonzero squarefree denominator
`a ∈ K[X]` (`Squarefree a`, e.g., multi-fiber affine blow-downs
`a(U) = (U - λ₁)(U - λ₂)⋯(U - λᵣ)` of any degree `r ≥ 0`), as well as the entire two-sided double
coset `Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)`, across **100% of non-collinear polynomial curves `(p, q)`** and
**100% of nonzero tangent-parallel velocities `(u, v)`** over any characteristic-zero field `K`.

## Proof Architecture

1. **Characteristic-Zero Squarefree Base Change (`squarefree_map_of_squarefree_charZero`)**:
   In `[Field K] [CharZero K]`, `Squarefree a` implies `IsUnit (EuclideanDomain.gcd a a.derivative)`
   (if an irreducible `π` divided both `a = π * q` and `a' = π' * q + π * q'`, then `π ∣ π' * q`,
   contradicting `deg π' < deg π` with `π' ≠ 0` and `¬ (π * π ∣ a)`), yielding a Bézout identity
   `s * a + t * a.derivative = 1` that maps directly to `L = AlgebraicClosure K`.
2. **Polynomiality of `(W, Γ)` (`M = 1`) and Cleared Master Jacobian**:
   `M = 1` forces `G₀ ∈ Lˣ` (`W = φ(w) ∈ L[x₁, x₂]`) while `reducedEliminant_Qgamma_pullback_eq`
   forces `Γ = φ(γ) = -Q_γ G₀^{deg W₀ - (m_{uv} - 1)} ∈ L[x₁, x₂]`, giving
   `F₁ = p(W) + Γ u₀(W)`, `a(F₁) F₂ + b(F₁) = q(W) + Γ v₀(W)`, and
   `C κ * a(F₁) = Γ * W₀(W) * [Γ, W]`.
3. **Multi-Fiber Squarefree Bézout Root Peeling (`a(F₁) ∣ [Γ, W]`)**:
   Factoring `a_L(X) = C c_a * ∏ᵢ (X - C λᵢ)` with `List.Nodup` roots over `L`, each shifted fiber
   `F₁ - C λᵢ` is squarefree and pairwise coprime, so `Squarefree (a_L(F₁))`. Every irreducible
   factor `π ∣ a_L(F₁)` divides `F₁ - C λ` for some root `λ` of `a_L`, hence divides the nonzero
   shifted eliminant `P_λ(W) = g(W) - λ v₀(W) + b(λ) u₀(W)` (`deg P_λ = deg g > max(deg u₀, deg v₀)`),
   hence divides `W - C α` and `Γ - C c_α` via `au(α) u₀(α) + bv(α) v₀(α) = 1`, proving
   `π ∣ [Γ, W]`. Thus `a_L(F₁) ∣ [Γ, W]`, forcing `IsUnit Γ` and contradicting transcendence of `γ`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

noncomputable section

private theorem squarefree_of_bezout_derivative {L : Type*} [Field L]
    {f s t : Polynomial L} (hbez : s * f + t * f.derivative = 1) :
    Squarefree f := by
  intro r hr
  rcases hr with ⟨k, hk⟩
  have hderiv : f.derivative = r * ((r.derivative * 2) * k + r * k.derivative) := by
    rw [hk, Polynomial.derivative_mul, Polynomial.derivative_mul]
    ring
  have hr_f : r ∣ f := ⟨r * k, by rw [hk]; ring⟩
  have hr_df : r ∣ f.derivative := ⟨(r.derivative * 2) * k + r * k.derivative, hderiv⟩
  have hr_one : r ∣ (1 : Polynomial L) := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hr_f s) (dvd_mul_of_dvd_right hr_df t)
  exact isUnit_of_dvd_one hr_one

/-- Over a characteristic-zero field `K`, squarefreeness of `a ∈ K[X]` is preserved under arbitrary
field extensions `iKL : K →+* L`. -/
theorem squarefree_map_of_squarefree_charZero {K L : Type*} [Field K] [CharZero K] [Field L]
    (iKL : K →+* L) {a : Polynomial K} (ha : Squarefree a) :
    Squarefree (a.map iKL) := by
  classical
  have ha_ne : a ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ ha)
  let g := EuclideanDomain.gcd a a.derivative
  have hg_a : g ∣ a := EuclideanDomain.gcd_dvd_left a a.derivative
  have hg_da : g ∣ a.derivative := EuclideanDomain.gcd_dvd_right a a.derivative
  have hg_ne : g ≠ 0 := fun h0 => ha_ne (zero_dvd_iff.mp (h0 ▸ hg_a))
  have hg_unit : IsUnit g := by
    by_contra hnu
    obtain ⟨π, hπ, hπ_g⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg_ne
    have hπ_a : π ∣ a := dvd_trans hπ_g hg_a
    have hπ_da : π ∣ a.derivative := dvd_trans hπ_g hg_da
    rcases hπ_a with ⟨q_a, hq_a⟩
    have hda_eq : a.derivative = π.derivative * q_a + π * q_a.derivative := by
      rw [hq_a, Polynomial.derivative_mul]
    have hπ_prod : π ∣ π.derivative * q_a := by
      have hsub : π.derivative * q_a = a.derivative - π * q_a.derivative := by
        linear_combination -hda_eq
      rw [hsub]
      exact dvd_sub hπ_da (dvd_mul_right π _)
    rcases hπ.prime.dvd_or_dvd hπ_prod with hπ_dπ | hπ_q
    · have hdπ_ne : π.derivative ≠ 0 := by
        intro h0
        have hdeg0 : π.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hπ
        exact hπ.not_isUnit
          (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun hc0 => hπ.ne_zero (by simp [hc0]))))
      have hle := Polynomial.natDegree_le_of_dvd hπ_dπ hdπ_ne
      obtain ⟨hge1, hdπ_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hdπ_ne
      omega
    · rcases hπ_q with ⟨q₂, rfl⟩
      exact hπ.not_isUnit (ha π ⟨q₂, by rw [hq_a]; ring⟩)
  rcases hg_unit with ⟨ug, hug⟩
  have hbez_g : g = EuclideanDomain.gcdA a a.derivative * a +
      EuclideanDomain.gcdB a a.derivative * a.derivative := by
    dsimp [g]
    rw [mul_comm _ a, mul_comm _ a.derivative]
    exact EuclideanDomain.gcd_eq_gcd_ab a a.derivative
  let s : Polynomial K := ↑ug⁻¹ * EuclideanDomain.gcdA a a.derivative
  let t : Polynomial K := ↑ug⁻¹ * EuclideanDomain.gcdB a a.derivative
  have hbezK : s * a + t * a.derivative = 1 := by
    dsimp [s, t]
    calc ↑ug⁻¹ * EuclideanDomain.gcdA a a.derivative * a +
            ↑ug⁻¹ * EuclideanDomain.gcdB a a.derivative * a.derivative
        = ↑ug⁻¹ * (EuclideanDomain.gcdA a a.derivative * a +
            EuclideanDomain.gcdB a a.derivative * a.derivative) := by ring
      _ = ↑ug⁻¹ * ↑ug := by rw [← hbez_g, ← hug]
      _ = 1 := ug.inv_mul
  have hbezL : (s.map iKL) * (a.map iKL) + (t.map iKL) * (a.map iKL).derivative = 1 := by
    rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hbezK, Polynomial.map_one]
  exact squarefree_of_bezout_derivative hbezL

private theorem dvd_aeval_sub_C_eval_dj {L : Type*} [Field L]
    (W : MvPolynomial (Fin 2) L) (α : L) (f : Polynomial L) :
    (W - MvPolynomial.C α) ∣
      (Polynomial.aeval W f - MvPolynomial.C (Polynomial.eval α f)) := by
  have hroot : Polynomial.IsRoot (f - Polynomial.C (Polynomial.eval α f)) α := by
    simp [Polynomial.IsRoot]
  obtain ⟨q_p, hq_p⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨Polynomial.aeval W q_p, ?_⟩
  have h1 := congrArg (Polynomial.aeval W) hq_p
  simpa only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq] using h1

private theorem aeval_prod_linear_factors_dj {L : Type*} [Field L]
    (W : MvPolynomial (Fin 2) L) (S : List L) :
    Polynomial.aeval W ((S.map (fun α => Polynomial.X - Polynomial.C α)).prod) =
      (S.map (fun α => W - MvPolynomial.C α)).prod := by
  induction S with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ih]

private theorem nodup_of_squarefree_prod_linear {L : Type*} [Field L]
    (S : List L)
    (hsq : Squarefree ((S.map (fun α => Polynomial.X - Polynomial.C α)).prod)) :
    S.Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons] at hsq
    refine List.nodup_cons.mpr ⟨?_, ih (hsq.squarefree_of_dvd (dvd_mul_left _ _))⟩
    intro ha_mem
    have hdvd_tail : (Polynomial.X - Polynomial.C a) ∣
        (as.map (fun α => Polynomial.X - Polynomial.C α)).prod :=
      List.dvd_prod (List.mem_map_of_mem (f := fun α => Polynomial.X - Polynomial.C α) ha_mem)
    rcases hdvd_tail with ⟨q_t, hq_t⟩
    have hu := hsq (Polynomial.X - Polynomial.C a) ⟨q_t, by rw [hq_t]; ring⟩
    have hdeg1 : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
    have hdeg0 : (Polynomial.X - Polynomial.C a).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    omega

private theorem squarefree_mul_of_isRelPrime_mvPoly {L : Type*} [Field L]
    {A B : MvPolynomial (Fin 2) L} (hsqA : Squarefree A) (hsqB : Squarefree B)
    (hrel : IsRelPrime A B) :
    Squarefree (A * B) := by
  have hA_ne : A ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqA)
  have hB_ne : B ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqB)
  intro r hr
  by_contra hnu
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hr
    exact mul_ne_zero hA_ne hB_ne (zero_dvd_iff.mp hr)
  obtain ⟨π, hπ, hπ_r⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr_ne
  have hπ2_AB : π * π ∣ A * B := dvd_trans (mul_dvd_mul hπ_r hπ_r) hr
  have hπ_AB : π ∣ A * B := dvd_trans (dvd_mul_right π π) hπ2_AB
  rcases hπ.prime.dvd_or_dvd hπ_AB with hπA | hπB
  · have hnπB : ¬ (π ∣ B) := fun hπB => hπ.not_isUnit (hrel hπA hπB)
    rcases hπA with ⟨A', rfl⟩
    rcases hπ2_AB with ⟨Q, hQ⟩
    have hπ_A'B : π ∣ A' * B := ⟨Q, mul_left_cancel₀ hπ.ne_zero (by linear_combination hQ)⟩
    rcases hπ.prime.dvd_or_dvd hπ_A'B with ⟨A'', rfl⟩ | hπB
    · exact hπ.not_isUnit (hsqA π ⟨A'', by ring⟩)
    · exact hnπB hπB
  · have hnπA : ¬ (π ∣ A) := fun hπA => hπ.not_isUnit (hrel hπA hπB)
    rcases hπB with ⟨B', rfl⟩
    rcases hπ2_AB with ⟨Q, hQ⟩
    have hπ_AB' : π ∣ A * B' := ⟨Q, mul_left_cancel₀ hπ.ne_zero (by linear_combination hQ)⟩
    rcases hπ.prime.dvd_or_dvd hπ_AB' with hπA | ⟨B'', rfl⟩
    · exact hnπA hπA
    · exact hπ.not_isUnit (hsqB π ⟨B'', by ring⟩)

private theorem squarefree_aeval_F1_of_squarefree_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {F₁ F₂ : MvPolynomial (Fin 2) L} (hK : IsPlanarKellerPair F₁ F₂)
    {a : Polynomial L} (ha : Squarefree a) :
    Squarefree (Polynomial.aeval F₁ a) := by
  have ha_ne : a ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ ha)
  obtain ⟨Sa, _, ha_fac⟩ := exists_list_linear_factors_algClosed a ha_ne
  have hlc_ne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
  have hsq_prod : Squarefree ((Sa.map (fun α => Polynomial.X - Polynomial.C α)).prod) :=
    ha.squarefree_of_dvd ⟨Polynomial.C a.leadingCoeff, by rw [mul_comm]; exact ha_fac⟩
  have hnodup : Sa.Nodup := nodup_of_squarefree_prod_linear Sa hsq_prod
  have haF₁ : Polynomial.aeval F₁ a =
      MvPolynomial.C a.leadingCoeff * (Sa.map (fun α => F₁ - MvPolynomial.C α)).prod := by
    conv_lhs => rw [ha_fac]
    rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, aeval_prod_linear_factors_dj]
  rw [haF₁]
  have huC : IsUnit (MvPolynomial.C a.leadingCoeff : MvPolynomial (Fin 2) L) :=
    (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 a.leadingCoeff hlc_ne)).isUnit
  have hsq_list : ∀ S : List L, S.Nodup →
      Squarefree ((S.map (fun α => F₁ - MvPolynomial.C α)).prod) := by
    intro S hnd
    induction S with
    | nil => simp
    | cons lam ls ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hnot_mem, hnd_ls⟩
      simp only [List.map_cons, List.prod_cons]
      have hirr_lin : Irreducible (X 0 - MvPolynomial.C lam : MvPolynomial (Fin 2) L) := by
        have heq : (X 0 - MvPolynomial.C lam : MvPolynomial (Fin 2) L) =
            MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C (-lam) := by
          simp [sub_eq_add_neg]
        rw [heq]; exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
      have hsq_head : Squarefree (F₁ - MvPolynomial.C lam) := by
        simpa [map_sub] using (squarefree_aeval_of_irreducible hK hirr_lin).1
      have hrel_tail : IsRelPrime (F₁ - MvPolynomial.C lam)
          ((ls.map (fun α => F₁ - MvPolynomial.C α)).prod) := by
        clear ih hnd_ls hsq_head hirr_lin
        induction ls with
        | nil =>
          intro d _ hd1
          exact isUnit_of_dvd_one (by simpa using hd1)
        | cons μ ms ih_rel =>
          have hne_μ : lam ≠ μ := fun heq => hnot_mem (by simp [heq])
          have hnot_ms : lam ∉ ms := fun hm => hnot_mem (List.mem_cons_of_mem μ hm)
          simp only [List.map_cons, List.prod_cons]
          have hrel_one : IsRelPrime (F₁ - MvPolynomial.C lam) (F₁ - MvPolynomial.C μ) := by
            intro d hd1 hd2
            have hsub : MvPolynomial.C (μ - lam) =
                (F₁ - MvPolynomial.C lam) - (F₁ - MvPolynomial.C μ) := by
              rw [map_sub]; ring
            have hd_c : d ∣ MvPolynomial.C (μ - lam) := by rw [hsub]; exact dvd_sub hd1 hd2
            have hμ_ne : μ - lam ≠ 0 := sub_ne_zero.mpr hne_μ.symm
            exact isUnit_of_dvd_unit hd_c
              (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (μ - lam) hμ_ne)).isUnit
          exact hrel_one.mul_right (ih_rel hnot_ms)
      exact squarefree_mul_of_isRelPrime_mvPoly hsq_head (ih hnd_ls) hrel_tail
  exact squarefree_mul_of_isRelPrime_mvPoly huC.squarefree (hsq_list Sa hnodup)
    (fun d hdC _ => isUnit_of_dvd_unit hdC huC)

private theorem pderiv_one_aeval_X0 {R : Type*} [CommRing R] (f : Polynomial R) :
    MvPolynomial.pderiv (1 : Fin 2) (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Derivation.leibniz,
      pderiv_C, smul_zero, add_zero, smul_eq_mul]
    have hpow : MvPolynomial.pderiv (1 : Fin 2) ((X 0 : MvPolynomial (Fin 2) R) ^ n) = 0 := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Derivation.leibniz, ih, smul_zero, add_zero]
        have h01 : MvPolynomial.pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) R) = 0 := by
          simp [pderiv_X]
        rw [h01, smul_zero]
    rw [hpow, mul_zero]

private theorem aeval_F1_F2_aeval_X0 {R : Type*} [CommRing R]
    (F₁ F₂ : MvPolynomial (Fin 2) R) (f : Polynomial R) :
    MvPolynomial.aeval ![F₁, F₂] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) f) =
      Polynomial.aeval F₁ f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

private theorem jacobianBracket_fiberAffine_poly {R : Type*} [CommRing R]
    (F₁ F₂ : MvPolynomial (Fin 2) R) (a b : Polynomial R) :
    jacobianBracket F₁ (Polynomial.aeval F₁ a * F₂ + Polynomial.aeval F₁ b) =
      Polynomial.aeval F₁ a * jacobianBracket F₁ F₂ := by
  have h1 : MvPolynomial.aeval ![F₁, F₂] (X 0 : MvPolynomial (Fin 2) R) = F₁ := by simp
  have h2 : MvPolynomial.aeval ![F₁, F₂]
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) a * X 1 +
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) b) =
      Polynomial.aeval F₁ a * F₂ + Polynomial.aeval F₁ b := by
    rw [map_add, map_mul, aeval_F1_F2_aeval_X0, aeval_F1_F2_aeval_X0]
    simp
  have h3 : jacobianBracket (X 0 : MvPolynomial (Fin 2) R)
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) a * X 1 +
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) b) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) a := by
    unfold jacobianBracket
    have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) R) = 1 := by simp [pderiv_X]
    have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) R) = 0 := by simp [pderiv_X]
    have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) R) = 1 := by simp [pderiv_X]
    rw [hp00, hp10, zero_mul, sub_zero, one_mul, map_add, Derivation.leibniz,
      pderiv_one_aeval_X0, pderiv_one_aeval_X0, hp11]
    simp
  calc jacobianBracket F₁ (Polynomial.aeval F₁ a * F₂ + Polynomial.aeval F₁ b)
      = jacobianBracket (MvPolynomial.aeval ![F₁, F₂] (X 0))
          (MvPolynomial.aeval ![F₁, F₂]
            (Polynomial.aeval (X 0) a * X 1 + Polynomial.aeval (X 0) b)) := by
        rw [h1, h2]
    _ = MvPolynomial.aeval ![F₁, F₂]
          (jacobianBracket (X 0)
            (Polynomial.aeval (X 0) a * X 1 + Polynomial.aeval (X 0) b)) *
          jacobianBracket F₁ F₂ :=
        jacobianBracket_aeval F₁ F₂ _ _
    _ = Polynomial.aeval F₁ a * jacobianBracket F₁ F₂ := by
        rw [h3, aeval_F1_F2_aeval_X0]

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(L)` × Squarefree Polynomial-Inverse
Fiber-Affine De Jonquières Post-Cremona `Ψ⁻¹(u₁, u₂) = (u₁, a(u₁) u₂ + b(u₁))` Over Algebraically
Closed Fields `L`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_squarefreePolyInvDeJonquieres_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv a b : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (ha_sq : Squarefree a)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    (hΨ_inv0 : Ψ.symm
      (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0))
    (hΨ_inv1 : Ψ.symm
      (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a * X 1 +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  let M : MvPolynomial (Fin 2) L := 1
  let R₁ : MvPolynomial (Fin 2) L := X 0
  let R₂ : MvPolynomial (Fin 2) L :=
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a * X 1 +
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b
  have hM : M ≠ 0 := one_ne_zero
  have hΨ_inv0' : Ψ.symm (am (X 0)) = am R₁ / am M := by
    dsimp [am, M, R₁]; rw [hΨ_inv0, map_one, div_one]
  have hΨ_inv1' : Ψ.symm (am (X 1)) = am R₂ / am M := by
    dsimp [am, M, R₂]; rw [hΨ_inv1, map_one, div_one]
  obtain ⟨⟨_, hm_uv_le⟩, _, ⟨hW₀_ge, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, _⟩, _, _, hQ₂_pull, _, ⟨_, ⟨hQ₂_W, _, _, _⟩, _⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψ
      hM hΨ_inv0' hΨ_inv1' hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hMF_one : MvPolynomial.aeval ![F₁, F₂] M = 1 := by dsimp [M]; simp
  have hd_sub_pos : 1 ≤ d - m_uv := by
    have hd_ge2 : W₀.natDegree + 2 ≤ d :=
      (exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez).2.1
    dsimp [d, m_uv, W₀] at hm_uv_le hd_ge2 ⊢; omega
  have hu_G₀ : IsUnit G₀ := by
    have h1 : G₀ ^ (d - m_uv) * G₂ = 1 := by
      calc G₀ ^ (d - m_uv) * G₂ = MvPolynomial.aeval ![F₁, F₂] M := hMF_G₂.symm
        _ = 1 := hMF_one
    have hd_split : d - m_uv = 1 + (d - m_uv - 1) := by omega
    rw [hd_split, pow_add, pow_one, mul_assoc] at h1
    exact ⟨{ val := G₀, inv := G₀ ^ (d - m_uv - 1) * G₂, val_inv := h1,
             inv_val := by rw [mul_comm]; exact h1 }, rfl⟩
  obtain ⟨g₀, hg₀_ne, hG₀_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_G₀
  let W : MvPolynomial (Fin 2) L := MvPolynomial.C g₀⁻¹ * W₁
  have hφ_W : φ (am (X 1)) = am W := by
    have hφ_w' : φ (am (X 1)) = am W₁ / am G₀ := hφ_w
    have hg_am : am (MvPolynomial.C g₀) ≠ 0 :=
      fun h0 => hg₀_ne (MvPolynomial.C_eq_zero.mp (hinj (h0.trans (map_zero am).symm)))
    have hinv_am : am (MvPolynomial.C g₀⁻¹) = (am (MvPolynomial.C g₀))⁻¹ := by
      apply mul_left_cancel₀ hg_am
      rw [← map_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hg₀_ne, map_one, map_one,
        mul_inv_cancel₀ hg_am]
    dsimp [W]
    rw [hφ_w', hG₀_C, map_mul, hinv_am, div_eq_mul_inv, mul_comm]
  let k_w := W₀.natDegree - (m_uv - 1)
  have hpull := reducedEliminant_Qgamma_pullback_eq φ hW₀_ne hW₀_ge hG₀ hφ_w hQ₂_W hQ₂_pull
  dsimp only at hpull
  rw [hMF_one, map_one, map_one, mul_one] at hpull
  let Γ : MvPolynomial (Fin 2) L := - (Q_γ * G₀ ^ k_w)
  have hφ_Γ : φ (am (X 0)) = am Γ := by
    dsimp [Γ]
    have h1 : φ.symm (am (- (Q_γ * G₀ ^ k_w))) = am (X 0) := by
      rw [map_neg, map_neg, hpull, neg_neg]
    have h2 := congrArg φ h1
    rw [φ.apply_symm_apply] at h2
    exact h2.symm
  have hφ_poly : ∀ f : Polynomial L,
      φ (am (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) L) f)) =
        am (Polynomial.aeval W f) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        map_mul, map_pow, hφ_W]
      congr 1
      have hCa : am (MvPolynomial.C c) = algebraMap L _ c := by
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      rw [hCa, AlgEquiv.commutes]
  -- Evaluate `φ ∘ sweepFieldEmbedding ∘ Ψ` on arbitrary `P : MvPolynomial (Fin 2) L`
  have hcomp_poly : ∀ P : MvPolynomial (Fin 2) L,
      φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (am P))) =
        am (MvPolynomial.aeval ![F₁, F₂] P) := by
    let amAlg := IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L))
    let lhsHom : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      (φ.toAlgHom.comp (sweepFieldEmbedding hwr hpar hu₀)).comp (Ψ.toAlgHom.comp amAlg)
    let rhsHom : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      amAlg.comp (MvPolynomial.aeval ![F₁, F₂])
    have heq : lhsHom = rhsHom := by
      apply MvPolynomial.algHom_ext
      intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (am (X 0)))) =
          am (MvPolynomial.aeval ![F₁, F₂] (X 0))
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]
        exact hF₁.symm
      · change φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (am (X 1)))) =
          am (MvPolynomial.aeval ![F₁, F₂] (X 1))
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hF₂.symm
    exact fun P => congrArg (fun h => h P) heq
  have hF₁_eq : F₁ = Polynomial.aeval W p + Γ * Polynomial.aeval W u₀ := by
    apply hinj
    have hΨ0 : Ψ (am R₁) = am (X 0) := by
      have h := congrArg Ψ hΨ_inv0
      rw [Ψ.apply_symm_apply] at h; exact h.symm
    have h1 := hcomp_poly R₁
    rw [hΨ0] at h1
    dsimp only [R₁] at h1
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero] at h1
    rw [← h1]
    have hsw : sweepFieldEmbedding hwr hpar hu₀ (am (X 0)) = am (sweepT₁ p u₀) := by
      dsimp only [am]
      rw [sweepFieldEmbedding_algebraMap]
      simp
    rw [hsw]
    simp only [sweepT₁, map_add, map_mul, hφ_Γ, hφ_poly]
  have hR₂F_eq : Polynomial.aeval F₁ a * F₂ + Polynomial.aeval F₁ b =
      Polynomial.aeval W q + Γ * Polynomial.aeval W v₀ := by
    apply hinj
    have hΨ1 : Ψ (am R₂) = am (X 1) := by
      have h := congrArg Ψ hΨ_inv1
      rw [Ψ.apply_symm_apply] at h; exact h.symm
    have h1 := hcomp_poly R₂
    rw [hΨ1] at h1
    have haev_R₂ : MvPolynomial.aeval ![F₁, F₂] R₂ =
        Polynomial.aeval F₁ a * F₂ + Polynomial.aeval F₁ b := by
      dsimp only [R₂]
      rw [map_add, map_mul, aeval_F1_F2_aeval_X0, aeval_F1_F2_aeval_X0,
        MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [haev_R₂] at h1
    rw [← h1]
    have hsw : sweepFieldEmbedding hwr hpar hu₀ (am (X 1)) = am (sweepT₂ q v₀) := by
      dsimp only [am]
      rw [sweepFieldEmbedding_algebraMap]
      simp
    rw [hsw]
    simp only [sweepT₂, map_add, map_mul, hφ_Γ, hφ_poly]
  rcases hK with ⟨κ, hκ⟩
  have hK' : IsPlanarKellerPair F₁ F₂ := ⟨κ, hκ⟩
  have ha_ne : a ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ ha_sq)
  have hsq_aF₁ : Squarefree (Polynomial.aeval F₁ a) :=
    squarefree_aeval_F1_of_squarefree_algClosed hK' ha_sq
  have haF₁_ne : Polynomial.aeval F₁ a ≠ 0 :=
    fun h0 => not_squarefree_zero (h0 ▸ hsq_aF₁)
  -- Master cleared Jacobian identity: `C κ * a(F₁) = Γ * W₀(W) * [Γ, W]`
  have hjb_FR₂ : jacobianBracket F₁ (Polynomial.aeval F₁ a * F₂ + Polynomial.aeval F₁ b) =
      MvPolynomial.C (κ : L) * Polynomial.aeval F₁ a := by
    rw [jacobianBracket_fiberAffine_poly, hκ, mul_comm]
  have hjb_sweep := cleared_denominator_sweep_jacobian_identity
    (A := Γ) (B := (1 : MvPolynomial (Fin 2) L)) (W := W)
    (F₁ := F₁) (F₂ := Polynomial.aeval F₁ a * F₂ + Polynomial.aeval F₁ b)
    hpar (one_ne_zero : (1 : MvPolynomial (Fin 2) L) ≠ 0)
    (by rw [one_mul, one_mul, hF₁_eq]) (by rw [one_mul, one_mul, hR₂F_eq])
  have hjb_1W : jacobianBracket (1 : MvPolynomial (Fin 2) L) W = 0 := by
    unfold jacobianBracket; simp
  rw [one_pow, one_mul, one_mul, hjb_1W, mul_zero, sub_zero, hjb_FR₂] at hjb_sweep
  -- Multi-fiber Bézout root peeling: every irreducible `π ∣ a(F₁)` divides `[Γ, W]`
  obtain ⟨Sa, _, ha_fac⟩ := exists_list_linear_factors_algClosed a ha_ne
  have hlc_a_ne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
  have haF₁_fac : Polynomial.aeval F₁ a =
      MvPolynomial.C a.leadingCoeff * (Sa.map (fun lam => F₁ - MvPolynomial.C lam)).prod := by
    conv_lhs => rw [ha_fac]
    rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, aeval_prod_linear_factors_dj]
  let g_poly := v₀ * p - u₀ * q
  obtain ⟨hg_ne, hg_gt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  have haF₁_dvd_jb : Polynomial.aeval F₁ a ∣ jacobianBracket Γ W := by
    refine dvd_of_squarefree_of_forall_irreducible_dvd haF₁_ne hsq_aF₁ ?_
    intro π hπ hπ_aF₁
    have hπ_aF₁' := hπ_aF₁
    rw [haF₁_fac] at hπ_aF₁'
    have hnπ_lca : ¬ (π ∣ MvPolynomial.C a.leadingCoeff) := fun hd =>
      hπ.not_isUnit (isUnit_of_dvd_unit hd
        (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 a.leadingCoeff hlc_a_ne)).isUnit)
    have hπ_prod_a : π ∣ (Sa.map (fun lam => F₁ - MvPolynomial.C lam)).prod :=
      (hπ.prime.dvd_or_dvd hπ_aF₁').resolve_left hnπ_lca
    obtain ⟨L_f, hLf_mem, hπ_Lf_F₁⟩ := hπ.prime.exists_mem_multiset_dvd
      (by simpa using hπ_prod_a :
        π ∣ (Multiset.ofList (Sa.map (fun lam => F₁ - MvPolynomial.C lam))).prod)
    rw [Multiset.mem_coe, List.mem_map] at hLf_mem
    rcases hLf_mem with ⟨lam, _, rfl⟩
    -- Shifted eliminant `P_lam = g_poly - C lam * v₀ + C (b.eval lam) * u₀` has degree `d > m_uv`
    let P_lam : Polynomial L :=
      g_poly + (- Polynomial.C lam * v₀ + Polynomial.C (Polynomial.eval lam b) * u₀)
    have hP_lam_ne : P_lam ≠ 0 := by
      have hsub_le : (- Polynomial.C lam * v₀ + Polynomial.C (Polynomial.eval lam b) * u₀).natDegree ≤
          max u₀.natDegree v₀.natDegree := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · rw [neg_mul, Polynomial.natDegree_neg]
          exact le_trans (Polynomial.natDegree_C_mul_le lam v₀) (le_max_right _ _)
        · exact le_trans (Polynomial.natDegree_C_mul_le (Polynomial.eval lam b) u₀)
            (le_max_left _ _)
      have hlt_deg : (- Polynomial.C lam * v₀ + Polynomial.C (Polynomial.eval lam b) * u₀).natDegree <
          g_poly.natDegree := lt_of_le_of_lt hsub_le hg_gt
      intro h0
      have hdeg_pos : 0 < P_lam.natDegree := by
        dsimp [P_lam]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg]
        omega
      rw [h0, Polynomial.natDegree_zero] at hdeg_pos
      exact lt_irrefl 0 hdeg_pos
    have hπ_b_sub : π ∣ Polynomial.aeval F₁ b - MvPolynomial.C (Polynomial.eval lam b) :=
      dvd_trans hπ_Lf_F₁ (dvd_aeval_sub_C_eval_dj F₁ lam b)
    have hπ_Plam : π ∣ Polynomial.aeval W P_lam := by
      have hPlam_eq : Polynomial.aeval W P_lam =
          Polynomial.aeval W v₀ * (F₁ - MvPolynomial.C lam) -
            Polynomial.aeval W u₀ *
              (Polynomial.aeval F₁ a * F₂ +
                (Polynomial.aeval F₁ b - MvPolynomial.C (Polynomial.eval lam b))) := by
        have hg_eq : Polynomial.aeval W g_poly =
            Polynomial.aeval W v₀ * Polynomial.aeval W p -
              Polynomial.aeval W u₀ * Polynomial.aeval W q := by
          dsimp [g_poly]; simp only [map_sub, map_mul]
        dsimp [P_lam]
        simp only [map_add, map_neg, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [hg_eq]
        linear_combination
          Polynomial.aeval W v₀ * hF₁_eq.symm - Polynomial.aeval W u₀ * hR₂F_eq.symm
      rw [hPlam_eq]
      refine dvd_sub (dvd_mul_of_dvd_right hπ_Lf_F₁ _)
        (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hπ_aF₁ F₂) hπ_b_sub) _)
    obtain ⟨SP, _, hP_fac⟩ := exists_list_linear_factors_algClosed P_lam hP_lam_ne
    have hlc_P_ne : P_lam.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_lam_ne
    have hPW_fac : Polynomial.aeval W P_lam =
        MvPolynomial.C P_lam.leadingCoeff * (SP.map (fun α => W - MvPolynomial.C α)).prod := by
      conv_lhs => rw [hP_fac]
      rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, aeval_prod_linear_factors_dj]
    rw [hPW_fac] at hπ_Plam
    have hnπ_lcP : ¬ (π ∣ MvPolynomial.C P_lam.leadingCoeff) := fun hd =>
      hπ.not_isUnit (isUnit_of_dvd_unit hd
        (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 P_lam.leadingCoeff hlc_P_ne)).isUnit)
    have hπ_prod_P : π ∣ (SP.map (fun α => W - MvPolynomial.C α)).prod :=
      (hπ.prime.dvd_or_dvd hπ_Plam).resolve_left hnπ_lcP
    obtain ⟨L_w, hLw_mem, hπ_Lf_W⟩ := hπ.prime.exists_mem_multiset_dvd
      (by simpa using hπ_prod_P :
        π ∣ (Multiset.ofList (SP.map (fun α => W - MvPolynomial.C α))).prod)
    rw [Multiset.mem_coe, List.mem_map] at hLw_mem
    rcases hLw_mem with ⟨α, _, rfl⟩
    have hπ_p : π ∣ Polynomial.aeval W p - MvPolynomial.C (Polynomial.eval α p) :=
      dvd_trans hπ_Lf_W (dvd_aeval_sub_C_eval_dj W α p)
    have hπ_q : π ∣ Polynomial.aeval W q - MvPolynomial.C (Polynomial.eval α q) :=
      dvd_trans hπ_Lf_W (dvd_aeval_sub_C_eval_dj W α q)
    have hπ_u : π ∣ Polynomial.aeval W u₀ - MvPolynomial.C (Polynomial.eval α u₀) :=
      dvd_trans hπ_Lf_W (dvd_aeval_sub_C_eval_dj W α u₀)
    have hπ_v : π ∣ Polynomial.aeval W v₀ - MvPolynomial.C (Polynomial.eval α v₀) :=
      dvd_trans hπ_Lf_W (dvd_aeval_sub_C_eval_dj W α v₀)
    have hbez_α : Polynomial.eval α au * Polynomial.eval α u₀ +
        Polynomial.eval α bv * Polynomial.eval α v₀ = 1 := by
      have h := congrArg (Polynomial.eval α) hbez
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] using h
    let a_α := Polynomial.eval α au
    let b_α := Polynomial.eval α bv
    let c_α := a_α * (lam - Polynomial.eval α p) +
        b_α * (Polynomial.eval lam b - Polynomial.eval α q)
    have hπ_Γ : π ∣ (Γ - MvPolynomial.C c_α) := by
      have hlin : Γ - MvPolynomial.C c_α =
          MvPolynomial.C a_α * (F₁ - MvPolynomial.C lam) +
          MvPolynomial.C b_α *
            (Polynomial.aeval F₁ a * F₂ +
              (Polynomial.aeval F₁ b - MvPolynomial.C (Polynomial.eval lam b))) -
          MvPolynomial.C a_α * (Polynomial.aeval W p - MvPolynomial.C (Polynomial.eval α p)) -
          MvPolynomial.C b_α * (Polynomial.aeval W q - MvPolynomial.C (Polynomial.eval α q)) -
          MvPolynomial.C a_α * Γ *
            (Polynomial.aeval W u₀ - MvPolynomial.C (Polynomial.eval α u₀)) -
          MvPolynomial.C b_α * Γ *
            (Polynomial.aeval W v₀ - MvPolynomial.C (Polynomial.eval α v₀)) := by
        have hbez_C : MvPolynomial.C a_α * MvPolynomial.C (Polynomial.eval α u₀) +
            MvPolynomial.C b_α * MvPolynomial.C (Polynomial.eval α v₀) =
            (1 : MvPolynomial (Fin 2) L) := by
          rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_add, hbez_α, map_one]
        dsimp [c_α]
        have hR₂F_sub : Polynomial.aeval F₁ a * F₂ +
            (Polynomial.aeval F₁ b - MvPolynomial.C (Polynomial.eval lam b)) =
            Polynomial.aeval W q + Γ * Polynomial.aeval W v₀ -
              MvPolynomial.C (Polynomial.eval lam b) := by
          linear_combination hR₂F_eq
        rw [hR₂F_sub, hF₁_eq, map_add, map_mul, map_mul, map_sub, map_sub]
        linear_combination - Γ * hbez_C
      rw [hlin]
      refine dvd_sub (dvd_sub (dvd_sub (dvd_sub ?_ ?_) ?_) ?_) ?_
      · exact dvd_add (dvd_mul_of_dvd_right hπ_Lf_F₁ _)
          (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hπ_aF₁ F₂) hπ_b_sub) _)
      · exact dvd_mul_of_dvd_right hπ_p _
      · exact dvd_mul_of_dvd_right hπ_q _
      · exact dvd_mul_of_dvd_right hπ_u _
      · exact dvd_mul_of_dvd_right hπ_v _
    exact dvd_jacobianBracket_of_dvd_sub_C hπ_Γ hπ_Lf_W
  rcases haF₁_dvd_jb with ⟨S_jb, hS_jb⟩
  have hunit_eq : Γ * (Polynomial.aeval W W₀ * S_jb) = MvPolynomial.C (κ : L) := by
    apply mul_left_cancel₀ haF₁_ne
    calc Polynomial.aeval F₁ a * (Γ * (Polynomial.aeval W W₀ * S_jb))
        = Γ * Polynomial.aeval W W₀ * (Polynomial.aeval F₁ a * S_jb) := by ring
      _ = Γ * Polynomial.aeval W W₀ * jacobianBracket Γ W := by rw [← hS_jb]
      _ = Polynomial.aeval F₁ a * MvPolynomial.C (κ : L) := by rw [← hjb_sweep, mul_comm]
  have hu_Γ : IsUnit Γ := by
    have hu_C : IsUnit (MvPolynomial.C (κ : L) : MvPolynomial (Fin 2) L) :=
      IsUnit.map MvPolynomial.C κ.isUnit
    rw [← hunit_eq] at hu_C
    exact isUnit_of_mul_isUnit_left hu_C
  obtain ⟨γ₀, _, hΓ_C⟩ := exists_eq_C_of_isUnit_mvPoly hu_Γ
  have hCa : am (MvPolynomial.C γ₀) = algebraMap L _ γ₀ := by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  have hX0_C : (X 0 : MvPolynomial (Fin 2) L) = MvPolynomial.C γ₀ := by
    apply hinj
    have h1 := congrArg φ.symm hφ_Γ
    rw [φ.symm_apply_apply, hΓ_C, hCa, AlgEquiv.commutes, ← hCa] at h1
    exact h1
  have he0 := congrArg (MvPolynomial.aeval ![(0 : L), 0]) hX0_C
  have he1 := congrArg (MvPolynomial.aeval ![(1 : L), 0]) hX0_C
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, MvPolynomial.aeval_C] at he0 he1
  exact zero_ne_one (he0.trans he1.symm)

private theorem pderiv_map_mvPoly_sqdj {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv i (MvPolynomial.map iKL P) =
      MvPolynomial.map iKL (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C, pderiv_C, pderiv_C, map_zero]
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X P₁ j ih =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz,
      map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, MvPolynomial.map_X, ih]
    by_cases hij : j = i
    · subst hij
      have hpK : pderiv j (X j : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hpL : pderiv j (X j : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
      rw [hpK, hpL, map_one]
    · have hpK : pderiv i (X j : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X, hij]
      have hpL : pderiv i (X j : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X, hij]
      rw [hpK, hpL, map_zero]

private theorem map_aeval_X_poly_sqdj {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **Unconditional General-Field Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Squarefree
Polynomial-Inverse Fiber-Affine De Jonquières Post-Cremona `Ψ⁻¹(u₁, u₂) = (u₁, a(u₁) u₂ + b(u₁))`
Across All Curves and Velocities**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_squarefreePolyInvDeJonquieres
    {K : Type*} [Field K] [CharZero K]
    {p q u v a b : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (ha_sq : Squarefree a)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hΨ_inv0 : Ψ.symm
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))
    (hΨ_inv1 : Ψ.symm
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) a * X 1 +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) b))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let L := AlgebraicClosure K
  let iKL : K →+* L := algebraMap K L
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let pL := p.map iKL
  let qL := q.map iKL
  let uL := u.map iKL
  let vL := v.map iKL
  let aL := a.map iKL
  let bL := b.map iKL
  have haL_sq : Squarefree aL := squarefree_map_of_squarefree_charZero iKL ha_sq
  have hwrL : pL.derivative * qL.derivative.derivative ≠
      qL.derivative * pL.derivative.derivative := by
    intro h0; apply hwr
    apply Polynomial.map_injective iKL iKL.injective
    simpa only [pL, qL, Polynomial.derivative_map, Polynomial.map_mul] using h0
  have hparL : pL.derivative * vL = qL.derivative * uL := by
    dsimp only [pL, qL, uL, vL]
    rw [Polynomial.derivative_map, Polynomial.derivative_map,
      ← Polynomial.map_mul, ← Polynomial.map_mul, hpar]
  have huL : uL ≠ 0 := fun h0 =>
    hu (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  let φL := baseChangeCremona iKL φ
  let ΨL := baseChangeCremona iKL Ψ
  have hΨL_inv0 : ΨL.symm (amL (X 0)) = amL (X 0) := by
    have h1 : baseChangeFracHom iKL (amK (X 0)) = amL (X 0) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [← h1, show ΨL.symm (baseChangeFracHom iKL (amK (X 0))) =
      baseChangeFracHom iKL (Ψ.symm (amK (X 0))) from baseChangeCremona_symm_fracHom iKL Ψ _,
      hΨ_inv0]
  have hΨL_inv1 : ΨL.symm (amL (X 1)) =
      amL (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) aL * X 1 +
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) bL) := by
    have h1 : baseChangeFracHom iKL (amK (X 1)) = amL (X 1) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [← h1, show ΨL.symm (baseChangeFracHom iKL (amK (X 1))) =
      baseChangeFracHom iKL (Ψ.symm (amK (X 1))) from baseChangeCremona_symm_fracHom iKL Ψ _,
      hΨ_inv1, baseChangeFracHom_algebraMap]
    simp only [aL, bL, map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_sqdj]
    rfl
  have hsweep_comm : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL z) =
        baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu z) := by
    let hom1 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (sweepFieldEmbedding hwrL hparL huL).toRingHom.comp (baseChangeFracHom iKL)
    let hom2 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (baseChangeFracHom iKL).comp (sweepFieldEmbedding hwr hpar hu).toRingHom
    have heq : hom1 = hom2 := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply MvPolynomial.ringHom_ext
      · intro c_s
        change sweepFieldEmbedding hwrL hparL huL
            (baseChangeFracHom iKL (amK (MvPolynomial.C c_s))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (MvPolynomial.C c_s)))
        rw [baseChangeFracHom_algebraMap, MvPolynomial.map_C,
          sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
          MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
          baseChangeFracHom_algebraMap, MvPolynomial.map_C]
      · intro i
        change sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL (amK (X i))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (X i)))
        rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X,
          sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
          baseChangeFracHom_algebraMap]
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, sweepT₁,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_sqdj]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_sqdj]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  have hKL : IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
    rcases hK with ⟨uK, huK⟩
    refine ⟨Units.map iKL.toMonoidHom uK, ?_⟩
    have hmap_jb :
        jacobianBracket (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) =
          MvPolynomial.map iKL (jacobianBracket F₁ F₂) := by
      unfold jacobianBracket
      rw [pderiv_map_mvPoly_sqdj, pderiv_map_mvPoly_sqdj,
        pderiv_map_mvPoly_sqdj, pderiv_map_mvPoly_sqdj,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]; rfl
  obtain ⟨d, u₀, v₀, au, bv, hd_ne, hu₀, huL_eq, hvL_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hparL huL
  let φL' := (velocityScalingCremona d hd_ne).trans φL
  have hFL₁ : amL (MvPolynomial.map iKL F₁) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) := by
    have h0 : amL (X 0) = baseChangeFracHom iKL (amK (X 0)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    change amL (MvPolynomial.map iKL F₁) =
      φL (velocityScalingCremona d hd_ne (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hd_ne hu₀
        huL_eq hvL_eq hpar₀,
      h0, show ΨL (baseChangeFracHom iKL (amK (X 0))) =
        baseChangeFracHom iKL (Ψ (amK (X 0))) from baseChangeCremona_fracHom iKL Ψ _,
      hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₁, baseChangeFracHom_algebraMap]
  have hFL₂ : amL (MvPolynomial.map iKL F₂) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) := by
    have h1 : amL (X 1) = baseChangeFracHom iKL (amK (X 1)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    change amL (MvPolynomial.map iKL F₂) =
      φL (velocityScalingCremona d hd_ne (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hd_ne hu₀
        huL_eq hvL_eq hpar₀,
      h1, show ΨL (baseChangeFracHom iKL (amK (X 1))) =
        baseChangeFracHom iKL (Ψ (amK (X 1))) from baseChangeCremona_fracHom iKL Ψ _,
      hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₂, baseChangeFracHom_algebraMap]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_squarefreePolyInvDeJonquieres_algClosed
    hwrL hpar₀ hu₀ hbez haL_sq φL' ΨL hΨL_inv0 hΨL_inv1 hFL₁ hFL₂ hKL

/-- **Unconditional Full-`Aff₂(K)` Double-Coset Exclusion (`Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)`) for Every
Squarefree Polynomial-Inverse Fiber-Affine De Jonquières Post-Cremona `Ψ` Across All Curves, All
Velocities, and 100% of `φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_squarefreePolyInvDeJonquieresWithFullAff
    {K : Type*} [Field K] [CharZero K]
    {a b : Polynomial K} (ha_sq : Squarefree a)
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hΨ_inv0 : Ψ.symm
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))
    (hΨ_inv1 : Ψ.symm
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) a * X 1 +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) b))
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_postAut_preAff_conjugate Ψ
    (fun {_ _ _ _} hwr' hpar' hu' φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_squarefreePolyInvDeJonquieres
        hwr' hpar' hu' ha_sq φ' Ψ hΨ_inv0 hΨ_inv1 h1 h2)
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂

/-- Explicit first-coordinate unit translation `(x, y) ↦ (x - 1, y)` in `Aut(𝔸²_K)`. -/
def firstCoordSubOneAut (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 - 1, X 1])
    (MvPolynomial.aeval ![X 0 + 1, X 1])
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)

/-- **Explicit Multi-Fiber Quadratic Polynomial-Inverse De Jonquières Post-Cremona Witness**
`Ψ_2fib(U, V) = (U, V / (U (U + 1)))` (`Ψ_2fib⁻¹(u₁, u₂) = (u₁, u₁ (u₁ + 1) u₂)`), strictly
outside `PGL₃(K)`, `Ψ_Cr`, `Ψ_m`, and `Ψ_blow`. -/
def twoFiberAffineBlowupCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let B := laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by ring))
  let S := firstCoordSubOneAut K
  ((B.trans (cremonaOfPolyAut S)).trans B).trans (cremonaOfPolyAut S.symm)

/-- **Non-Vacuity Witness for `twoFiberAffineBlowupCremona`**: verifies that
`twoFiberAffineBlowupCremona K` satisfies the exact squarefree polynomial-inverse fiber-affine de
Jonquières hypotheses with quadratic denominator `a(X) = X * (X + 1)` (`Squarefree a`, `deg a = 2`)
and `b = 0`. -/
theorem twoFiberAffineBlowupCremona_witness {K : Type*} [Field K] [CharZero K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := twoFiberAffineBlowupCremona K
    let a : Polynomial K := Polynomial.X * (Polynomial.X + 1)
    let b : Polynomial K := 0
    Squarefree a ∧
      a.natDegree = 2 ∧
      Ψ.symm (am (X 0)) = am (X 0) ∧
      Ψ.symm (am (X 1)) =
        am (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) a * X 1 +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) b) := by
  intro am Ψ a b
  have ha_sq : Squarefree a := by
    refine squarefree_of_bezout_derivative
      (s := -4) (t := 2 * Polynomial.X + 1) ?_
    dsimp [a]
    rw [Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_one]
    ring
  have ha_deg : a.natDegree = 2 := by
    dsimp [a]
    have h1 : (Polynomial.X : Polynomial K).natDegree = 1 := Polynomial.natDegree_X
    have h2 : (Polynomial.X + 1 : Polynomial K).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    have hne1 : (Polynomial.X : Polynomial K) ≠ 0 := Polynomial.X_ne_zero
    have hne2 : (Polynomial.X + 1 : Polynomial K) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at h2; exact Nat.one_ne_zero h2.symm
    rw [Polynomial.natDegree_mul hne1 hne2, h1, h2]
  let B := laurentMonomialCremona K 1 0 (-1) 1 (Or.inl (by ring))
  let S := firstCoordSubOneAut K
  have hB0 : B.symm (am (X 0)) = am (X 0) := by
    dsimp [B, am]; rw [laurentMonomialCremona_symm_X_zero]
    have h1 : ((1 : ℤ) * 1 - 0 * -1) * 1 = 1 := by ring
    have h2 : -((1 : ℤ) * 1 - 0 * -1) * 0 = 0 := by ring
    rw [h1, h2, zpow_one, zpow_zero, mul_one]
  have hB1 : B.symm (am (X 1)) = am (X 0 * X 1) := by
    dsimp [B, am]; rw [laurentMonomialCremona_symm_X_one]
    have h1 : -((1 : ℤ) * 1 - 0 * -1) * -1 = 1 := by ring
    have h2 : ((1 : ℤ) * 1 - 0 * -1) * 1 = 1 := by ring
    rw [h1, h2, zpow_one, zpow_one, map_mul]
  have hΨ0 : Ψ.symm (am (X 0)) = am (X 0) := by
    change B.symm ((cremonaOfPolyAut S).symm (B.symm ((cremonaOfPolyAut S.symm).symm (am (X 0))))) =
      am (X 0)
    rw [cremonaOfPolyAut_symm_algebraMap]
    have hS0 : S.symm.symm (X 0) = X 0 - 1 := by
      change S (X 0) = X 0 - 1; simp [S, firstCoordSubOneAut]
    rw [hS0, map_sub, map_one, map_sub, hB0, map_one, ← map_one am, ← map_sub,
      cremonaOfPolyAut_symm_algebraMap]
    have hS0' : S.symm (X 0 - 1) = X 0 := by simp [S, firstCoordSubOneAut]
    rw [hS0', hB0]
  have hΨ1 : Ψ.symm (am (X 1)) =
      am (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) a * X 1 +
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) b) := by
    change B.symm ((cremonaOfPolyAut S).symm (B.symm ((cremonaOfPolyAut S.symm).symm (am (X 1))))) = _
    rw [cremonaOfPolyAut_symm_algebraMap]
    have hS1 : S.symm.symm (X 1) = X 1 := by
      change S (X 1) = X 1; simp [S, firstCoordSubOneAut]
    rw [hS1, hB1, cremonaOfPolyAut_symm_algebraMap]
    have hS1' : S.symm (X 0 * X 1) = (X 0 + 1) * X 1 := by simp [S, firstCoordSubOneAut]
    rw [hS1', map_mul, map_add, map_one, map_mul, map_add, hB0, map_one, hB1]
    dsimp [a, b]
    simp only [map_zero, add_zero, map_mul, map_add, map_one, Polynomial.aeval_X]
    ring
  exact ⟨ha_sq, ha_deg, hΨ0, hΨ1⟩

end

end TruthMines.PlanarJacobianCremona
