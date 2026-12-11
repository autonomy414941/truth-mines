import TruthMines.PiPlusEAndHermiteLindemann.SymmetricExponentialForms

/-!
# Complete Pure-Kernel Proofs of the Hermite–Lindemann Theorem (`Schanuel` Rank `1`), Hermite's Theorem (`e` Transcendental), and Lindemann's Theorem (`π` Transcendental)

Using `symmetric_exponential_form_ne_zero` together with a formal-adjoint sum-of-squares symmetric
linear-form factorization that eliminates `exp(0)` coefficient cancellation without Galois-group
splitting casework, this module proves:

1. **The Full Hermite–Lindemann Theorem (`hermite_lindemann_complex`)**:
   For every nonzero algebraic complex number `α ∈ ℂ` (`IsAlgebraic ℚ α`, `α ≠ 0`), `Complex.exp α`
   is transcendental over `ℚ` (and over `ℤ`).
2. **Unconditional Rank-One Schanuel's Conjecture (`schanuelRankClause_one`)**:
   `SchanuelRankClause 1` holds unconditionally for all `ℚ`-linearly independent `z : Fin 1 → ℂ`
   (along with `schanuelRankClause_zero`).
3. **Hermite's Theorem (1873)**: `eulerNumber = Real.exp 1` is transcendental over `ℚ` and `ℤ`
   (`transcendental_eulerNumber`, `transcendental_eulerNumber_int`, `irrational_eulerNumber`),
   and `Real.exp r` is transcendental for every nonzero algebraic real `r`.
4. **Lindemann's Theorem (1882)**: `Real.pi` is transcendental over `ℚ` and `ℤ`
   (`transcendental_pi`, `transcendental_pi_int`, `transcendental_complex_pi`), deduced from
   `Complex.exp (Complex.I * Real.pi) = -1`.
-/

set_option autoImplicit false

noncomputable section

open scoped Polynomial

namespace TruthMines.PiPlusEAndHermiteLindemann

/-! ## Extracting Monic Nonzero-Constant Defining Polynomials -/

private lemma exists_nonzero_int_poly_eval_zero_ne_zero_aux :
    ∀ (n : ℕ) (P : ℤ[X]), P.natDegree ≤ n → P ≠ 0 →
      ∀ {a : ℂ}, a ≠ 0 → Polynomial.aeval a P = 0 →
        ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.eval 0 ≠ 0 ∧ Polynomial.aeval a Q = 0
  | 0, P, hdeg, hP_ne, a, _, _ => by
    refine ⟨P, hP_ne, ?_, by assumption⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hP_ne ⊢
    simpa using hP_ne
  | n + 1, P, hdeg, hP_ne, a, ha0, haeval => by
    by_cases h0 : P.eval 0 ≠ 0
    · exact ⟨P, hP_ne, h0, haeval⟩
    · push Not at h0
      have hdvd : Polynomial.X ∣ P :=
        Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero P).trans h0)
      rcases hdvd with ⟨Q, rfl⟩
      have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul hP_ne
      have hQ_deg : Q.natDegree ≤ n := by
        have hmul_deg : (Polynomial.X * Q).natDegree = Q.natDegree + 1 := by
          rw [mul_comm, Polynomial.natDegree_mul_X hQ_ne]
        omega
      have hQ_aeval : Polynomial.aeval a Q = 0 := by
        rw [map_mul, Polynomial.aeval_X] at haeval
        exact (mul_eq_zero.mp haeval).resolve_left ha0
      exact exists_nonzero_int_poly_eval_zero_ne_zero_aux n Q hQ_deg hQ_ne ha0 hQ_aeval

private lemma exists_nonzero_int_poly_eval_zero_ne_zero {a : ℂ}
    (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P.eval 0 ≠ 0 ∧ Polynomial.aeval a P = 0 := by
  have ha_int : IsAlgebraic ℤ a := isAlgebraic_int_iff_rat.mpr ha
  rcases ha_int with ⟨P, hP_ne, haeval⟩
  exact exists_nonzero_int_poly_eval_zero_ne_zero_aux P.natDegree P le_rfl hP_ne ha0 haeval

private lemma exists_monic_rat_poly_eval_zero_ne_zero {a : ℂ}
    (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) :
    ∃ q : ℚ[X], q.Monic ∧ q.eval 0 ≠ 0 ∧ a ∈ q.aroots ℂ := by
  obtain ⟨P, hP_ne, hP0, haeval⟩ := exists_nonzero_int_poly_eval_zero_ne_zero ha ha0
  let pQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hpQ_ne : pQ ≠ 0 :=
    Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int |>.mpr hP_ne
  have hpQ0 : pQ.eval 0 ≠ 0 := by
    have : pQ.eval 0 = algebraMap ℤ ℚ (P.eval 0) := by
      simp [pQ]
    rw [this]
    exact Int.cast_ne_zero.mpr hP0
  let q : ℚ[X] := Polynomial.C (pQ.leadingCoeff)⁻¹ * pQ
  have hlc_ne : pQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpQ_ne
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc_ne
  have hq0 : q.eval 0 ≠ 0 := by
    dsimp [q]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (inv_ne_zero hlc_ne) hpQ0
  have ha_mem : a ∈ q.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨hq_monic.ne_zero, ?_⟩
    dsimp [q, pQ]
    have haeval_q : Polynomial.aeval a (P.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, haeval]
    rw [map_mul, Polynomial.aeval_C]
    change (algebraMap ℚ ℂ pQ.leadingCoeff⁻¹) * Polynomial.aeval a (P.map (algebraMap ℤ ℚ)) = 0
    rw [haeval_q, mul_zero]
  exact ⟨q, hq_monic, hq0, ha_mem⟩

/-! ## Universal Symmetric Linear-Form Root Polynomial Construction -/

private lemma exists_fin_roots_with_symmetric_eval {q : ℚ[X]} (hq : q.Monic) (hq0 : q.eval 0 ≠ 0)
    {a : ℂ} (ha : a ∈ q.aroots ℂ) :
    ∃ (d : ℕ) (α : Fin d → ℂ) (i₀ : Fin d),
      α i₀ = a ∧
      (∀ i : Fin d, α i ≠ 0) ∧
      (∀ φ : MvPolynomial (Fin d) ℚ, φ.IsSymmetric →
        MvPolynomial.aeval α φ ∈ Set.range (algebraMap ℚ ℂ)) := by
  classical
  let d : ℕ := (q.aroots ℂ).card
  have hd_eq : Fintype.card (q.aroots ℂ).ToType = Fintype.card (Fin d) := by simp [d]
  let e : Fin d ≃ (q.aroots ℂ).ToType := (Fintype.equivOfCardEq hd_eq).symm
  let α : Fin d → ℂ := fun i => (e i).fst
  have huniv : Finset.univ.val.map α = q.aroots ℂ := by
    change Finset.univ.val.map ((fun x : (q.aroots ℂ).ToType => x.fst) ∘ e) = q.aroots ℂ
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]
  have hexists_i0 : ∃ i₀ : Fin d, α i₀ = a := by
    rw [← huniv] at ha
    rcases Multiset.mem_map.mp ha with ⟨i₀, _, hi₀⟩
    exact ⟨i₀, hi₀⟩
  rcases hexists_i0 with ⟨i₀, hi₀⟩
  refine ⟨d, α, i₀, hi₀, ?_, ?_⟩
  · intro i h0
    have hmem : α i ∈ q.aroots ℂ := by
      rw [← huniv]
      exact Multiset.mem_map_of_mem α (Finset.mem_univ i)
    rw [h0, Polynomial.mem_aroots] at hmem
    have hev0 : Polynomial.aeval (0 : ℂ) q = algebraMap ℚ ℂ (q.eval 0) := by
      rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      simp [map_sum]
    rw [hev0] at hmem
    exact hq0 (Rat.cast_eq_zero.mp hmem.2)
  · intro φ hφ
    have hmap_eq :
        MvPolynomial.aeval α φ =
          MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin d) ℚ (Finset.univ.val.map α) ⟨φ, hφ⟩ :=
      (MvPolynomial.symmetricSubalgebra.aevalMultiset_map α ⟨φ, hφ⟩).symm
    rw [hmap_eq, huniv]
    have hsmul : ((q.aroots ℂ).map (q.leadingCoeff • ·)) = q.aroots ℂ := by
      rw [hq.leadingCoeff]
      simp
    rw [← hsmul]
    exact MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
      (σ := Fin d) (S := ℚ) (R := ℚ) (A := ℂ) (q := q) (p := ⟨φ, hφ⟩) (IsAlgClosed.splits _)

private lemma strip_X_powers :
    ∀ (n : ℕ) (G : ℤ[X]), G.natDegree ≤ n → G ≠ 0 →
      ∃ (z : ℕ) (F : ℤ[X]), F.eval 0 ≠ 0 ∧ G = Polynomial.X ^ z * F
  | 0, G, hdeg, hG_ne => by
    refine ⟨0, G, ?_, by simp⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hG_ne ⊢
    simpa using hG_ne
  | n + 1, G, hdeg, hG_ne => by
    by_cases h0 : G.eval 0 ≠ 0
    · exact ⟨0, G, h0, by simp⟩
    · push Not at h0
      have hdvd : Polynomial.X ∣ G :=
        Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero G).trans h0)
      rcases hdvd with ⟨H, rfl⟩
      have hH_ne : H ≠ 0 := right_ne_zero_of_mul hG_ne
      have hH_deg : H.natDegree ≤ n := by
        have hmul_deg : (Polynomial.X * H).natDegree = H.natDegree + 1 := by
          rw [mul_comm, Polynomial.natDegree_mul_X hH_ne]
        omega
      obtain ⟨z, F, hF0, hHF⟩ := strip_X_powers n H hH_deg hH_ne
      refine ⟨z + 1, F, hF0, ?_⟩
      rw [hHF, pow_succ', mul_assoc]

private lemma roots_multiset_prod_X_sub_C :
    ∀ (s : Multiset ℂ), (s.map (fun c => (Polynomial.X - Polynomial.C c : ℂ[X]))).prod.roots = s := by
  intro s
  refine Multiset.induction_on s (by simp) ?_
  intro a t ih
  rw [Multiset.map_cons, Multiset.prod_cons]
  have hprod_ne : (t.map (fun c => (Polynomial.X - Polynomial.C c : ℂ[X]))).prod ≠ 0 := by
    refine Multiset.prod_ne_zero ?_
    intro hmem
    rcases Multiset.mem_map.mp hmem with ⟨c, _, heq⟩
    exact Polynomial.X_sub_C_ne_zero c heq
  rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hprod_ne),
    Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

private lemma exists_int_poly_for_symmetric_linear_forms
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (α : σ → ℂ)
    (hsym : ∀ φ : MvPolynomial σ ℚ, φ.IsSymmetric →
      MvPolynomial.aeval α φ ∈ Set.range (algebraMap ℚ ℂ))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (act : Equiv.Perm σ → (ι ≃ ι))
    (w : ι → σ → ℤ)
    (hw_sym : ∀ (π : Equiv.Perm σ) (u : ι) (j : σ), w (act π u) j = w u (π.symm j)) :
    ∃ (z : ℕ) (F : ℤ[X]),
      F.eval 0 ≠ 0 ∧
      z = (Finset.univ.filter (fun u : ι => (∑ i : σ, (w u i : ℂ) * α i) = 0)).card ∧
      (z : ℂ) + ((F.aroots ℂ).map Complex.exp).sum =
        ∑ u : ι, Complex.exp (∑ i : σ, (w u i : ℂ) * α i) := by
  let γ : ι → ℂ := fun u => ∑ i : σ, (w u i : ℂ) * α i
  let L_mv : ι → MvPolynomial σ ℚ :=
    fun u => ∑ i : σ, MvPolynomial.C (w u i : ℚ) * MvPolynomial.X i
  let G_mv : (MvPolynomial σ ℚ)[X] :=
    ∏ u : ι, (Polynomial.X - Polynomial.C (L_mv u))
  -- Step 1: Every coefficient of `G_mv` is symmetric in `σ`
  have hG_mv_sym : ∀ k : ℕ, (G_mv.coeff k).IsSymmetric := by
    intro k π
    have hL_ren : ∀ u : ι, MvPolynomial.rename π (L_mv u) = L_mv (act π u) := by
      intro u
      dsimp only [L_mv]
      rw [map_sum]
      simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
      rw [← Equiv.sum_comp π (fun j => MvPolynomial.C (w (act π u) j : ℚ) * MvPolynomial.X j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hw_sym π u (π i)]
    have hG_map : G_mv.map (MvPolynomial.rename π).toRingHom = G_mv := by
      dsimp only [G_mv]
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hcongr :
          ∏ x : ι, (Polynomial.X - Polynomial.C ((MvPolynomial.rename π).toRingHom (L_mv x))) =
          ∏ x : ι, (Polynomial.X - Polynomial.C (L_mv (act π x))) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        change Polynomial.X - Polynomial.C (MvPolynomial.rename π (L_mv x)) = _
        rw [hL_ren x]
      rw [hcongr]
      exact Equiv.prod_comp (act π) (fun u => Polynomial.X - Polynomial.C (L_mv u))
    have hcoeff := congrArg (fun P => P.coeff k) hG_map
    simpa [Polynomial.coeff_map] using hcoeff
  -- Step 2: Evaluate `G_mv` at `α` to obtain a monic polynomial `G_C : ℂ[X]` with rational coeffs
  let ev : MvPolynomial σ ℚ →+* ℂ := (MvPolynomial.aeval α).toRingHom
  let G_C : ℂ[X] := G_mv.map ev
  have hG_C_prod : G_C = ∏ u : ι, (Polynomial.X - Polynomial.C (γ u)) := by
    dsimp only [G_C, G_mv]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 1; congr 1
    dsimp only [ev, L_mv, γ]
    change MvPolynomial.aeval α (∑ i : σ, MvPolynomial.C (w u i : ℚ) * MvPolynomial.X i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp
  have hG_C_monic : G_C.Monic := by
    rw [hG_C_prod]
    exact Polynomial.monic_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C (γ u))
  have hG_C_deg : G_C.natDegree = Fintype.card ι := by
    rw [hG_C_prod, Polynomial.natDegree_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C (γ u))]
    simp
  have hcoeff_rat : ∀ k : ℕ, ∃ r : ℚ, (r : ℂ) = G_C.coeff k := by
    intro k
    have hm := hsym (G_mv.coeff k) (hG_mv_sym k)
    rcases hm with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    dsimp only [G_C, ev]
    rw [Polynomial.coeff_map]
    exact hr
  let c_rat : ℕ → ℚ := fun k => Classical.choose (hcoeff_rat k)
  have hc_rat_spec : ∀ k : ℕ, (c_rat k : ℂ) = G_C.coeff k :=
    fun k => Classical.choose_spec (hcoeff_rat k)
  -- Step 3: Clear rational denominators to construct `G_Z : ℤ[X]` with `G_Z.aroots ℂ = univ.map γ`
  let N_deg : ℕ := Fintype.card ι
  let D : ℕ := ∏ k ∈ Finset.range (N_deg + 1), (c_rat k).den
  have hD_pos : 0 < D := Finset.prod_pos (fun k _ => (c_rat k).den_pos)
  let c_int : ℕ → ℤ := fun k => (c_rat k).num * ((D / (c_rat k).den : ℕ) : ℤ)
  have hc_int_cast : ∀ k ∈ Finset.range (N_deg + 1),
      (c_int k : ℂ) = (D : ℂ) * G_C.coeff k := by
    intro k hk
    have hdvd : (c_rat k).den ∣ D := Finset.dvd_prod_of_mem _ hk
    have hD_split : ((c_rat k).den : ℚ) * ((D / (c_rat k).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hq_eq : (c_int k : ℚ) = (D : ℚ) * c_rat k := by
      dsimp only [c_int]
      push_cast
      have hnum : (c_rat k) * ((c_rat k).den : ℚ) = ((c_rat k).num : ℚ) :=
        Rat.mul_den_eq_num (c_rat k)
      calc ((c_rat k).num : ℚ) * ((D / (c_rat k).den : ℕ) : ℚ)
        _ = (c_rat k * ((c_rat k).den : ℚ)) * ((D / (c_rat k).den : ℕ) : ℚ) := by rw [hnum]
        _ = c_rat k * (((c_rat k).den : ℚ) * ((D / (c_rat k).den : ℕ) : ℚ)) := by ring
        _ = (D : ℚ) * c_rat k := by rw [hD_split]; ring
    have hC_eq : ((c_int k : ℚ) : ℂ) = (((D : ℚ) * c_rat k : ℚ) : ℂ) := by rw [hq_eq]
    push_cast at hC_eq
    rwa [hc_rat_spec k] at hC_eq
  let G_Z : ℤ[X] := ∑ k ∈ Finset.range (N_deg + 1), Polynomial.monomial k (c_int k)
  have hG_Z_map : G_Z.map (algebraMap ℤ ℂ) = Polynomial.C (D : ℂ) * G_C := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [G_Z]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ Finset.range (N_deg + 1)
    · rw [Finset.sum_eq_single k
        (fun b _ hb => by simp [hb])
        (fun hnot => absurd hk hnot)]
      simpa using hc_int_cast k hk
    · rw [Finset.sum_eq_zero (fun b hb => by
        have hbk : b ≠ k := fun hEq => hk (hEq ▸ hb)
        simp [hbk])]
      simp only [Finset.mem_range, not_lt] at hk
      have hdeg_lt : G_C.natDegree < k := by rw [hG_C_deg]; exact hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero, map_zero]
  have hD_C_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hG_Z_ne : G_Z ≠ 0 := by
    intro h0
    have hm : G_Z.map (algebraMap ℤ ℂ) = 0 := by simp [h0]
    rw [hG_Z_map] at hm
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hD_C_ne) hG_C_monic.ne_zero hm
  have hG_Z_aroots : G_Z.aroots ℂ = Finset.univ.val.map γ := by
    rw [Polynomial.aroots_def, hG_Z_map, Polynomial.roots_C_mul _ hD_C_ne, hG_C_prod]
    change ((Finset.univ.val.map (fun u : ι => Polynomial.X - Polynomial.C (γ u))).prod).roots = _
    have hcomp :
        Finset.univ.val.map (fun u : ι => (Polynomial.X - Polynomial.C (γ u) : ℂ[X])) =
        (Finset.univ.val.map γ).map (fun c : ℂ => (Polynomial.X - Polynomial.C c : ℂ[X])) := by
      rw [Multiset.map_map]
      rfl
    rw [hcomp]
    exact roots_multiset_prod_X_sub_C (Finset.univ.val.map γ)
  -- Step 4: Strip zero roots `X ^ z * F` from `G_Z`
  obtain ⟨z, F, hF0, hG_Z_fact⟩ := strip_X_powers G_Z.natDegree G_Z le_rfl hG_Z_ne
  have hG_Z_C_ne : G_Z.map (algebraMap ℤ ℂ) ≠ 0 := by
    rw [hG_Z_map]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hD_C_ne) hG_C_monic.ne_zero
  have hsplit_aroots :
      G_Z.aroots ℂ = Multiset.replicate z (0 : ℂ) + F.aroots ℂ := by
    have hmul_ne : (Polynomial.X : ℂ[X]) ^ z * F.map (algebraMap ℤ ℂ) ≠ 0 := by
      simpa [hG_Z_fact] using hG_Z_C_ne
    rw [Polynomial.aroots_def, hG_Z_fact, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.roots_mul hmul_ne, Polynomial.roots_X_pow]
    simp [Multiset.nsmul_singleton, Polynomial.aroots_def]
  have hzero_not_in_F : (0 : ℂ) ∉ F.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    rintro ⟨_, hev⟩
    have hev0 : Polynomial.aeval (0 : ℂ) F = algebraMap ℤ ℂ (F.eval 0) := by
      rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      simp [map_sum]
    rw [hev0] at hev
    exact hF0 (Int.cast_eq_zero.mp hev)
  have hz_eq : z = (Finset.univ.filter (fun u : ι => γ u = 0)).card := by
    have hcnt := congrArg (Multiset.count (0 : ℂ)) (hG_Z_aroots.symm.trans hsplit_aroots)
    rw [Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.mpr hzero_not_in_F, add_zero] at hcnt
    rw [← hcnt, Finset.card_def, Finset.filter_val, Multiset.count_eq_card_filter_eq,
      Multiset.filter_map]
    simp only [Multiset.card_map]
    congr 1
    exact Multiset.filter_congr (fun u _ => eq_comm)
  have hexp_sum :
      (z : ℂ) + ((F.aroots ℂ).map Complex.exp).sum = ∑ u : ι, Complex.exp (γ u) := by
    have hms := congrArg (fun m : Multiset ℂ => (m.map Complex.exp).sum)
      (hG_Z_aroots.symm.trans hsplit_aroots)
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Complex.exp_zero, Multiset.sum_replicate, nsmul_eq_mul, mul_one] at hms
    rw [← hms, Multiset.map_map]
    rfl
  exact ⟨z, F, hF0, hz_eq, hexp_sum⟩

/-! ## Lexicographic Positivity and Formal-Adjoint Non-Cancellation -/

private def lexPosComplex (z : ℂ) : Prop :=
  0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)

private instance : DecidablePred lexPosComplex := fun z =>
  inferInstanceAs (Decidable (0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)))

private lemma lex_max_unique_tuple
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (α : σ → ℂ) (hα : ∀ i : σ, α i ≠ 0)
    (m : ℕ) :
    let jMax : σ → Fin (m + 1) := fun i =>
      if lexPosComplex (α i) then ⟨m, Nat.lt_succ_self m⟩ else ⟨0, Nat.zero_lt_succ m⟩
    ∀ J : σ → Fin (m + 1),
      (∑ i : σ, ((J i).1 : ℂ) * α i) = (∑ i : σ, ((jMax i).1 : ℂ) * α i) → J = jMax := by
  intro jMax J hEq
  have hdiff : ∑ i : σ, Complex.ofReal (((jMax i).1 : ℝ) - ((J i).1 : ℝ)) * α i = 0 := by
    have : (∑ i : σ, Complex.ofReal (((jMax i).1 : ℝ) - ((J i).1 : ℝ)) * α i) =
        (∑ i : σ, ((jMax i).1 : ℂ) * α i) - (∑ i : σ, ((J i).1 : ℂ) * α i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [this, hEq, sub_self]
  -- Look at real parts first: every summand has nonnegative real part!
  have hre_sum : ∑ i : σ, (((jMax i).1 : ℝ) - ((J i).1 : ℝ)) * (α i).re = 0 := by
    have hre := congrArg Complex.re hdiff
    simp only [Complex.zero_re, Complex.re_sum, Complex.re_ofReal_mul] at hre
    exact hre
  have hre_term_nn : ∀ i : σ, 0 ≤ (((jMax i).1 : ℝ) - ((J i).1 : ℝ)) * (α i).re := by
    intro i
    dsimp only [jMax]
    split_ifs with hpos
    · have hj_le : ((J i).1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (J i).2
      have hre_nn : 0 ≤ (α i).re := by
        rcases hpos with h1 | ⟨h1, _⟩ <;> linarith
      exact mul_nonneg (by linarith) hre_nn
    · have hre_np : (α i).re ≤ 0 := by
        unfold lexPosComplex at hpos
        push Not at hpos
        exact hpos.1
      have hj_nn : (0 : ℝ) ≤ ((J i).1 : ℝ) := Nat.cast_nonneg _
      simp only [Nat.cast_zero, zero_sub, neg_mul, Left.nonneg_neg_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hj_nn hre_np
  have hre_each_zero : ∀ i : σ, (((jMax i).1 : ℝ) - ((J i).1 : ℝ)) * (α i).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hre_term_nn i)).mp hre_sum
    |> fun h i => h i (Finset.mem_univ i)
  -- Now look at imaginary parts: every summand also has nonnegative imaginary part!
  have him_sum : ∑ i : σ, (((jMax i).1 : ℝ) - ((J i).1 : ℝ)) * (α i).im = 0 := by
    have him := congrArg Complex.im hdiff
    simp only [Complex.zero_im, Complex.im_sum, Complex.im_ofReal_mul] at him
    exact him
  have him_term_nn : ∀ i : σ, 0 ≤ (((jMax i).1 : ℝ) - ((J i).1 : ℝ)) * (α i).im := by
    intro i
    rcases mul_eq_zero.mp (hre_each_zero i) with hcoeff0 | hre0
    · rw [hcoeff0, zero_mul]
    · dsimp only [jMax]
      split_ifs with hpos
      · have hj_le : ((J i).1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (J i).2
        have him_pos : 0 < (α i).im := by
          rcases hpos with h1 | ⟨_, h2⟩
          · linarith
          · exact h2
        exact mul_nonneg (by linarith) him_pos.le
      · unfold lexPosComplex at hpos
        push Not at hpos
        have him_np : (α i).im ≤ 0 := hpos.2 hre0
        have hj_nn : (0 : ℝ) ≤ ((J i).1 : ℝ) := Nat.cast_nonneg _
        simp only [Nat.cast_zero, zero_sub, neg_mul, Left.nonneg_neg_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hj_nn him_np
  have him_each_zero : ∀ i : σ, (((jMax i).1 : ℝ) - ((J i).1 : ℝ)) * (α i).im = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => him_term_nn i)).mp him_sum
    |> fun h i => h i (Finset.mem_univ i)
  funext i
  have hcoeff0 : ((jMax i).1 : ℝ) - ((J i).1 : ℝ) = 0 := by
    rcases mul_eq_zero.mp (hre_each_zero i) with hc | hre0
    · exact hc
    · rcases mul_eq_zero.mp (him_each_zero i) with hc | him0
      · exact hc
      · exfalso
        apply hα i
        exact Complex.ext hre0 him0
  have hnat_eq : (J i).1 = (jMax i).1 := by
    have : ((J i).1 : ℝ) = ((jMax i).1 : ℝ) := by linarith
    exact_mod_cast this
  exact Fin.ext hnat_eq

/-! ## The Full Hermite–Lindemann Theorem (`Schanuel` Rank `1`) -/

/-- **The Hermite–Lindemann Theorem (Lindemann 1882; Baker, Theorem 1.4)**:
For every nonzero complex number `a : ℂ` that is algebraic over `ℚ`, `Complex.exp a` is
transcendental over `ℚ`. -/
theorem hermite_lindemann_complex (a : ℂ) (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) :
    Transcendental ℚ (Complex.exp a) := by
  intro hexp_alg
  obtain ⟨q, hq_monic, hq0, ha_mem⟩ := exists_monic_rat_poly_eval_zero_ne_zero ha ha0
  obtain ⟨Q, hQ_ne, hQ0, hQ_exp⟩ :=
    exists_nonzero_int_poly_eval_zero_ne_zero hexp_alg (Complex.exp_ne_zero a)
  let m : ℕ := Q.natDegree
  have hm_ge_one : 1 ≤ m := by
    by_contra hm0
    have hm_zero : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hm_zero] at hQ0 hQ_exp
    simp only [Polynomial.eval_C] at hQ0
    rw [Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hQ_exp
    exact hQ0 hQ_exp
  obtain ⟨d, α, i₀, hi₀, hα_ne, hsym⟩ :=
    exists_fin_roots_with_symmetric_eval hq_monic hq0 ha_mem
  let σ := Fin d
  -- Set up the formal-adjoint product space `(σ → Fin (m + 1)) × (σ → Fin (m + 1))`
  let Idx := (σ → Fin (m + 1)) × (σ → Fin (m + 1))
  let wtSingle : (σ → Fin (m + 1)) → ℤ := fun J => ∏ i : σ, Q.coeff (J i).1
  let wt : Idx → ℤ := fun p => wtSingle p.1 * wtSingle p.2
  let γSingle : (σ → Fin (m + 1)) → ℂ := fun J => ∑ i : σ, ((J i).1 : ℂ) * α i
  let actIdx : Equiv.Perm σ → (Idx ≃ Idx) := fun π =>
    { toFun := fun p => (p.1 ∘ π.symm, p.2 ∘ π.symm)
      invFun := fun p => (p.1 ∘ π, p.2 ∘ π)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have hwt_inv : ∀ (π : Equiv.Perm σ) (p : Idx), wt (actIdx π p) = wt p := by
    intro π p
    change (∏ i : σ, Q.coeff (p.1 (π.symm i)).1) * (∏ i : σ, Q.coeff (p.2 (π.symm i)).1) =
      (∏ i : σ, Q.coeff (p.1 i).1) * (∏ i : σ, Q.coeff (p.2 i).1)
    have h1 : (∏ i : σ, Q.coeff (p.1 (π.symm i)).1) = ∏ i : σ, Q.coeff (p.1 i).1 :=
      Equiv.prod_comp π.symm (fun i => Q.coeff (p.1 i).1)
    have h2 : (∏ i : σ, Q.coeff (p.2 (π.symm i)).1) = ∏ i : σ, Q.coeff (p.2 i).1 :=
      Equiv.prod_comp π.symm (fun i => Q.coeff (p.2 i).1)
    rw [h1, h2]
  -- Positive-weight and negative-weight replicated index types
  let Bnd : ℕ := (∑ p : Idx, (wt p).natAbs) + 1
  have hwt_pos_lt : ∀ p : Idx, (wt p).toNat ≤ Bnd := by
    intro p
    have h1 : (wt p).toNat ≤ (wt p).natAbs := by omega
    have h2 : (wt p).natAbs ≤ ∑ q : Idx, (wt q).natAbs :=
      Finset.single_le_sum (f := fun q : Idx => (wt q).natAbs)
        (fun q _ => Nat.zero_le _) (Finset.mem_univ p)
    exact h1.trans (h2.trans (Nat.le_succ _))
  have hwt_neg_lt : ∀ p : Idx, (-wt p).toNat ≤ Bnd := by
    intro p
    have h1 : (-wt p).toNat ≤ (wt p).natAbs := by omega
    have h2 : (wt p).natAbs ≤ ∑ q : Idx, (wt q).natAbs :=
      Finset.single_le_sum (f := fun q : Idx => (wt q).natAbs)
        (fun q _ => Nat.zero_le _) (Finset.mem_univ p)
    exact h1.trans (h2.trans (Nat.le_succ _))
  let ιPos := { x : Idx × Fin Bnd // x.2.1 < (wt x.1).toNat }
  let ιNeg := { x : Idx × Fin Bnd // x.2.1 < (-wt x.1).toNat }
  let actPos : Equiv.Perm σ → (ιPos ≃ ιPos) := fun π =>
    { toFun := fun x => ⟨(actIdx π x.1.1, x.1.2), by simpa [hwt_inv π x.1.1] using x.2⟩
      invFun := fun x => ⟨(actIdx π.symm x.1.1, x.1.2), by simpa [hwt_inv π.symm x.1.1] using x.2⟩
      left_inv := fun x => by ext <;> simp [actIdx]
      right_inv := fun x => by ext <;> simp [actIdx] }
  let actNeg : Equiv.Perm σ → (ιNeg ≃ ιNeg) := fun π =>
    { toFun := fun x => ⟨(actIdx π x.1.1, x.1.2), by simpa [hwt_inv π x.1.1] using x.2⟩
      invFun := fun x => ⟨(actIdx π.symm x.1.1, x.1.2), by simpa [hwt_inv π.symm x.1.1] using x.2⟩
      left_inv := fun x => by ext <;> simp [actIdx]
      right_inv := fun x => by ext <;> simp [actIdx] }
  let wBase : Idx → σ → ℤ := fun p i => ((p.1 i).1 : ℤ) - ((p.2 i).1 : ℤ)
  obtain ⟨zPos, FPos, hFPos0, hzPos_eq, hexpPos⟩ :=
    exists_int_poly_for_symmetric_linear_forms α hsym actPos (fun x i => wBase x.1.1 i)
      (fun π x j => rfl)
  obtain ⟨zNeg, FNeg, hFNeg0, hzNeg_eq, hexpNeg⟩ :=
    exists_int_poly_for_symmetric_linear_forms α hsym actNeg (fun x i => wBase x.1.1 i)
      (fun π x j => rfl)
  -- Helper counting fibers over `Fin Bnd`
  have hcard_fin_lt : ∀ k : ℕ, k ≤ Bnd →
      (Finset.univ.filter (fun r : Fin Bnd => r.1 < k)).card = k := by
    intro k hk
    have hbij : Finset.univ.filter (fun r : Fin Bnd => r.1 < k) =
        Finset.image (fun r : Fin k => (⟨r.1, r.2.trans_le hk⟩ : Fin Bnd)) Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hr => ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨s, hs⟩ => hs ▸ s.2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)),
      Finset.card_fin]
  have hwt_split : ∀ v : ℤ, ((v.toNat : ℤ) - ((-v).toNat : ℤ)) = v := by
    intro v; omega
  -- 1. Show total exponential sum vanishes because `Q(exp(α i₀)) = Q(exp a) = 0`
  have hsum_pos_neg :
      (∑ x : ιPos, Complex.exp (∑ i : σ, (wBase x.1.1 i : ℂ) * α i)) -
      (∑ x : ιNeg, Complex.exp (∑ i : σ, (wBase x.1.1 i : ℂ) * α i)) =
      ∑ p : Idx, (wt p : ℂ) * Complex.exp (∑ i : σ, (wBase p i : ℂ) * α i) := by
    have hpos_sum :
        (∑ x : ιPos, Complex.exp (∑ i : σ, (wBase x.1.1 i : ℂ) * α i)) =
        ∑ p : Idx, ((wt p).toNat : ℂ) * Complex.exp (∑ i : σ, (wBase p i : ℂ) * α i) := by
      rw [← Finset.sum_subtype (p := fun x : Idx × Fin Bnd => x.2.1 < (wt x.1).toNat)
        (Finset.univ.filter (fun x : Idx × Fin Bnd => x.2.1 < (wt x.1).toNat))
        (fun x => by simp)
        (fun x => Complex.exp (∑ i : σ, (wBase x.1 i : ℂ) * α i))]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        hcard_fin_lt (wt p).toNat (hwt_pos_lt p)]
    have hneg_sum :
        (∑ x : ιNeg, Complex.exp (∑ i : σ, (wBase x.1.1 i : ℂ) * α i)) =
        ∑ p : Idx, ((-wt p).toNat : ℂ) * Complex.exp (∑ i : σ, (wBase p i : ℂ) * α i) := by
      rw [← Finset.sum_subtype (p := fun x : Idx × Fin Bnd => x.2.1 < (-wt x.1).toNat)
        (Finset.univ.filter (fun x : Idx × Fin Bnd => x.2.1 < (-wt x.1).toNat))
        (fun x => by simp)
        (fun x => Complex.exp (∑ i : σ, (wBase x.1 i : ℂ) * α i))]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        hcard_fin_lt (-wt p).toNat (hwt_neg_lt p)]
    rw [hpos_sum, hneg_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← sub_mul]
    congr 1
    exact_mod_cast hwt_split (wt p)
  have hprod_vanish :
      ∑ p : Idx, (wt p : ℂ) * Complex.exp (∑ i : σ, (wBase p i : ℂ) * α i) = 0 := by
    have hfactor :
        ∑ p : Idx, (wt p : ℂ) * Complex.exp (∑ i : σ, (wBase p i : ℂ) * α i) =
        (∑ J : σ → Fin (m + 1), (wtSingle J : ℂ) * Complex.exp (γSingle J)) *
        (∑ K : σ → Fin (m + 1), (wtSingle K : ℂ) * Complex.exp (-γSingle K)) := by
      dsimp only [Idx]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      have hexp_diff :
          Complex.exp (∑ i : σ, (wBase (J, K) i : ℂ) * α i) =
          Complex.exp (γSingle J) * Complex.exp (-γSingle K) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp only [wBase, γSingle]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      rw [hexp_diff]
      dsimp only [wt]
      push_cast; ring
    have hfirst_zero :
        ∑ J : σ → Fin (m + 1), (wtSingle J : ℂ) * Complex.exp (γSingle J) = 0 := by
      have hprod_pi :
          ∑ J : σ → Fin (m + 1), (wtSingle J : ℂ) * Complex.exp (γSingle J) =
          ∏ i : σ, ∑ j : Fin (m + 1), (Q.coeff j.1 : ℂ) * Complex.exp ((j.1 : ℂ) * α i) := by
        symm
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        dsimp only [wtSingle, γSingle]
        rw [Complex.exp_sum, Int.cast_prod, ← Finset.prod_mul_distrib]
      rw [hprod_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hi₀]
      have hQ_eval :
          (∑ j : Fin (m + 1), (Q.coeff j.1 : ℂ) * Complex.exp ((j.1 : ℂ) * a)) =
          Polynomial.aeval (Complex.exp a) Q := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self m),
          Fin.sum_univ_eq_sum_range (fun k : ℕ => (Q.coeff k : ℂ) * Complex.exp ((k : ℂ) * a)) (m + 1)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.exp_nat_mul]
        simp [Algebra.smul_def]
      rw [hQ_eval, hQ_exp]
    rw [hfactor, hfirst_zero, zero_mul]
  -- 2. Show `(zPos : ℤ) - (zNeg : ℤ) > 0` by sum-of-squares + `<_lex`-uniqueness of `jMax`
  have hz_diff_pos : 0 < (zPos : ℤ) - (zNeg : ℤ) := by
    have _ := hm_ge_one
    have hzPos_sum :
        (zPos : ℤ) = ∑ p ∈ Finset.univ.filter (fun p : Idx => γSingle p.1 = γSingle p.2),
          ((wt p).toNat : ℤ) := by
      rw [hzPos_eq]
      have hzero_iff : ∀ p : Idx,
          (∑ i : σ, (wBase p i : ℂ) * α i) = 0 ↔ γSingle p.1 = γSingle p.2 := by
        intro p
        have : (∑ i : σ, (wBase p i : ℂ) * α i) = γSingle p.1 - γSingle p.2 := by
          dsimp only [wBase, γSingle]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
        rw [this, sub_eq_zero]
      have hcard_eq :
          (Finset.univ.filter (fun x : ιPos => (∑ i : σ, (wBase x.1.1 i : ℂ) * α i) = 0)).card =
          ∑ p ∈ Finset.univ.filter (fun p : Idx => γSingle p.1 = γSingle p.2), (wt p).toNat := by
        have h1 :
            (Finset.univ.filter (fun x : ιPos => (∑ i : σ, (wBase x.1.1 i : ℂ) * α i) = 0)).card =
            (Finset.univ.filter (fun x : Idx × Fin Bnd =>
              x.2.1 < (wt x.1).toNat ∧ γSingle x.1.1 = γSingle x.1.2)).card := by
          simp_rw [hzero_iff]
          rw [Finset.card_filter, Finset.card_filter]
          rw [← Finset.sum_subtype (p := fun x : Idx × Fin Bnd => x.2.1 < (wt x.1).toNat)
            (Finset.univ.filter (fun x : Idx × Fin Bnd => x.2.1 < (wt x.1).toNat))
            (fun x => by simp)
            (fun x => if γSingle x.1.1 = γSingle x.1.2 then (1 : ℕ) else 0)]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h1 : x.2.1 < (wt x.1).toNat <;> by_cases h2 : γSingle x.1.1 = γSingle x.1.2 <;>
            simp [h1, h2]
        rw [h1, Finset.card_filter, Fintype.sum_prod_type]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : γSingle p.1 = γSingle p.2
        · simp only [hp, and_true, ite_true, ← Finset.card_filter,
            hcard_fin_lt (wt p).toNat (hwt_pos_lt p)]
        · simp [hp]
      rw [hcard_eq]
      push_cast; rfl
    have hzNeg_sum :
        (zNeg : ℤ) = ∑ p ∈ Finset.univ.filter (fun p : Idx => γSingle p.1 = γSingle p.2),
          ((-wt p).toNat : ℤ) := by
      rw [hzNeg_eq]
      have hzero_iff : ∀ p : Idx,
          (∑ i : σ, (wBase p i : ℂ) * α i) = 0 ↔ γSingle p.1 = γSingle p.2 := by
        intro p
        have : (∑ i : σ, (wBase p i : ℂ) * α i) = γSingle p.1 - γSingle p.2 := by
          dsimp only [wBase, γSingle]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
        rw [this, sub_eq_zero]
      have hcard_eq :
          (Finset.univ.filter (fun x : ιNeg => (∑ i : σ, (wBase x.1.1 i : ℂ) * α i) = 0)).card =
          ∑ p ∈ Finset.univ.filter (fun p : Idx => γSingle p.1 = γSingle p.2), (-wt p).toNat := by
        have h1 :
            (Finset.univ.filter (fun x : ιNeg => (∑ i : σ, (wBase x.1.1 i : ℂ) * α i) = 0)).card =
            (Finset.univ.filter (fun x : Idx × Fin Bnd =>
              x.2.1 < (-wt x.1).toNat ∧ γSingle x.1.1 = γSingle x.1.2)).card := by
          simp_rw [hzero_iff]
          rw [Finset.card_filter, Finset.card_filter]
          rw [← Finset.sum_subtype (p := fun x : Idx × Fin Bnd => x.2.1 < (-wt x.1).toNat)
            (Finset.univ.filter (fun x : Idx × Fin Bnd => x.2.1 < (-wt x.1).toNat))
            (fun x => by simp)
            (fun x => if γSingle x.1.1 = γSingle x.1.2 then (1 : ℕ) else 0)]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h1 : x.2.1 < (-wt x.1).toNat <;> by_cases h2 : γSingle x.1.1 = γSingle x.1.2 <;>
            simp [h1, h2]
        rw [h1, Finset.card_filter, Fintype.sum_prod_type]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : γSingle p.1 = γSingle p.2
        · simp only [hp, and_true, ite_true, ← Finset.card_filter,
            hcard_fin_lt (-wt p).toNat (hwt_neg_lt p)]
        · simp [hp]
      rw [hcard_eq]
      push_cast; rfl
    rw [hzPos_sum, hzNeg_sum, ← Finset.sum_sub_distrib]
    have hdiag_eq :
        (∑ p ∈ Finset.univ.filter (fun p : Idx => γSingle p.1 = γSingle p.2),
          (((wt p).toNat : ℤ) - ((-wt p).toNat : ℤ))) =
        ∑ v ∈ Finset.univ.image γSingle,
          (∑ J ∈ Finset.univ.filter (fun J => γSingle J = v), wtSingle J) ^ 2 := by
      simp_rw [hwt_split]
      rw [Finset.sum_filter]
      dsimp only [Idx, wt]
      rw [Fintype.sum_prod_type]
      symm
      calc ∑ v ∈ Finset.univ.image γSingle,
            (∑ J ∈ Finset.univ.filter (fun J => γSingle J = v), wtSingle J) ^ 2
        _ = ∑ v ∈ Finset.univ.image γSingle,
              ∑ J ∈ Finset.univ.filter (fun J => γSingle J = v),
                ∑ K ∈ Finset.univ.filter (fun K => γSingle K = v), wtSingle J * wtSingle K := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [sq, Finset.sum_mul_sum]
        _ = ∑ J : σ → Fin (m + 1),
              ∑ K ∈ Finset.univ.filter (fun K => γSingle K = γSingle J),
                wtSingle J * wtSingle K := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (σ → Fin (m + 1))))
            (t := Finset.univ.image γSingle)
            (g := γSingle)
            (f := fun J : σ → Fin (m + 1) =>
              ∑ K ∈ Finset.univ.filter (fun K => γSingle K = γSingle J), wtSingle J * wtSingle K)
            (fun J _ => Finset.mem_image_of_mem γSingle (Finset.mem_univ J))
          rw [← hfib]
          refine Finset.sum_congr rfl fun v _ => ?_
          refine Finset.sum_congr rfl fun J hJ => ?_
          have hJv : γSingle J = v := (Finset.mem_filter.mp hJ).2
          simp [hJv]
        _ = ∑ J : σ → Fin (m + 1), ∑ K : σ → Fin (m + 1),
              if γSingle J = γSingle K then wtSingle J * wtSingle K else 0 := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun K _ => ?_
          by_cases h : γSingle J = γSingle K
          · simp [h]
          · have h' : ¬ (γSingle K = γSingle J) := fun hc => h hc.symm
            simp [h, h']
    rw [hdiag_eq]
    let jMax : σ → Fin (m + 1) := fun i =>
      if lexPosComplex (α i) then ⟨m, Nat.lt_succ_self m⟩ else ⟨0, Nat.zero_lt_succ m⟩
    have hjMax_uniq := lex_max_unique_tuple α hα_ne m
    have hfiber_singleton :
        Finset.univ.filter (fun J => γSingle J = γSingle jMax) = {jMax} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hjMax_uniq J h, fun h => h ▸ rfl⟩
    have hwt_jMax_ne : wtSingle jMax ≠ 0 := by
      dsimp only [wtSingle]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      dsimp only [jMax]
      split_ifs
      · exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      · rwa [Polynomial.coeff_zero_eq_eval_zero]
    have hsq_pos : 0 < (∑ J ∈ Finset.univ.filter (fun J => γSingle J = γSingle jMax), wtSingle J) ^ 2 := by
      rw [hfiber_singleton, Finset.sum_singleton]
      exact sq_pos_of_ne_zero hwt_jMax_ne
    have hmem_img : γSingle jMax ∈ Finset.univ.image γSingle :=
      Finset.mem_image_of_mem γSingle (Finset.mem_univ jMax)
    exact lt_of_lt_of_le hsq_pos
      (Finset.single_le_sum
        (f := fun v : ℂ => (∑ J ∈ Finset.univ.filter (fun J => γSingle J = v), wtSingle J) ^ 2)
        (fun v _ => sq_nonneg _) hmem_img)
  -- 3. Combine with `symmetric_exponential_form_ne_zero`!
  let aZero : ℤ := (zPos : ℤ) - (zNeg : ℤ)
  have haZero : aZero ≠ 0 := hz_diff_pos.ne'
  let pairList : List (ℤ × ℤ[X]) := [(1, FPos), (-1, FNeg)]
  have hform_zero :
      (aZero : ℂ) +
        (pairList.map
          (fun pair => (pair.1 : ℂ) * ((pair.2.aroots ℂ).map Complex.exp).sum)).sum = 0 := by
    dsimp only [pairList, aZero]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.cast_one, one_mul, Int.cast_neg, neg_one_mul]
    push_cast
    have hcomb :
        ((zPos : ℂ) - (zNeg : ℂ)) +
          (((FPos.aroots ℂ).map Complex.exp).sum + -((FNeg.aroots ℂ).map Complex.exp).sum) =
        ((zPos : ℂ) + ((FPos.aroots ℂ).map Complex.exp).sum) -
          ((zNeg : ℂ) + ((FNeg.aroots ℂ).map Complex.exp).sum) := by ring
    rw [hcomb, hexpPos, hexpNeg, hsum_pos_neg, hprod_vanish]
  refine symmetric_exponential_form_ne_zero aZero haZero pairList ?_ hform_zero
  intro pair hmem
  dsimp only [pairList] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hFPos0
  · exact hFNeg0

/-! ## Corollaries: Hermite (1873), Lindemann (1882), and Rank-One Schanuel -/

/-- **Real Hermite–Lindemann Theorem**:
For every nonzero real number `r` algebraic over `ℚ`, `Real.exp r` is transcendental over `ℚ`. -/
theorem hermite_lindemann_real (r : ℝ) (hr : IsAlgebraic ℚ r) (hr0 : r ≠ 0) :
    Transcendental ℚ (Real.exp r) := by
  rw [← transcendental_complex_ofReal_iff, Complex.ofReal_exp]
  exact hermite_lindemann_complex (r : ℂ)
    ((isAlgebraic_complex_ofReal_iff r).mpr hr)
    (Complex.ofReal_ne_zero.mpr hr0)

/-- Complex Euler's number `exp 1 ∈ ℂ` is transcendental over `ℚ`. -/
theorem transcendental_complex_exp_one : Transcendental ℚ (Complex.exp 1) :=
  hermite_lindemann_complex 1 isAlgebraic_one one_ne_zero

/-- **Hermite's Theorem (1873)**: `eulerNumber = Real.exp 1` is transcendental over `ℚ`. -/
theorem transcendental_eulerNumber : Transcendental ℚ eulerNumber :=
  hermite_lindemann_real 1 isAlgebraic_one one_ne_zero

/-- **Hermite's Theorem over `ℤ`**: `Real.exp 1` is transcendental over `ℤ`. -/
theorem transcendental_eulerNumber_int : Transcendental ℤ (Real.exp 1) :=
  transcendental_int_iff_rat.mpr transcendental_eulerNumber

/-- `eulerNumber = Real.exp 1` is irrational. -/
theorem irrational_eulerNumber : Irrational eulerNumber :=
  transcendental_eulerNumber.irrational

/-- For every nonzero rational `q : ℚ`, `Real.exp q` is transcendental over `ℚ`. -/
theorem transcendental_real_exp_of_rat (q : ℚ) (hq : q ≠ 0) :
    Transcendental ℚ (Real.exp q) :=
  hermite_lindemann_real (q : ℝ) (isAlgebraic_algebraMap q) (Rat.cast_ne_zero.mpr hq)

/-- **Lindemann's Theorem in `ℂ` (1882)**: `(Real.pi : ℂ)` is transcendental over `ℚ`. -/
theorem transcendental_complex_pi : Transcendental ℚ (Real.pi : ℂ) := by
  intro hpi_alg
  have hipi_alg : IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I) :=
    isAlgebraic_mul hpi_alg isAlgebraic_complex_I
  have hipi_ne : ((Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have htr := hermite_lindemann_complex ((Real.pi : ℂ) * Complex.I) hipi_alg hipi_ne
  rw [Complex.exp_pi_mul_I] at htr
  exact htr (isAlgebraic_neg isAlgebraic_one)

/-- **Lindemann's Theorem (1882)**: `Real.pi` is transcendental over `ℚ`. -/
theorem transcendental_pi : Transcendental ℚ Real.pi :=
  (transcendental_complex_ofReal_iff Real.pi).mp transcendental_complex_pi

/-- **Lindemann's Theorem over `ℤ`**: `Real.pi` is transcendental over `ℤ`. -/
theorem transcendental_pi_int : Transcendental ℤ Real.pi :=
  transcendental_int_iff_rat.mpr transcendental_pi

/-- **Rank-Zero Schanuel's Conjecture**: `SchanuelRankClause 0` holds unconditionally. -/
theorem schanuelRankClause_zero : SchanuelRankClause 0 := by
  intro z _
  simp

/-- **Unconditional Rank-One Schanuel's Conjecture (`SchanuelRankClause 1`)**:
For every `ℚ`-linearly independent `z : Fin 1 → ℂ`, the `ℚ`-subalgebra `ℚ[z₀, exp(z₀)]` has
transcendence degree at least `1` over `ℚ`. -/
theorem schanuelRankClause_one : SchanuelRankClause 1 := by
  intro z hz
  have hz0_ne : z 0 ≠ 0 := hz.ne_zero 0
  have hexists_tr : ∃ elem : schanuelSubalgebra z, Transcendental ℚ elem := by
    by_cases hz_alg : IsAlgebraic ℚ (z 0)
    · have hexp_tr := hermite_lindemann_complex (z 0) hz_alg hz0_ne
      refine ⟨⟨Complex.exp (z 0), Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)⟩, ?_⟩
      intro halg
      exact hexp_tr (halg.algHom (schanuelSubalgebra z).val)
    · refine ⟨⟨z 0, Algebra.subset_adjoin (Or.inl ⟨0, rfl⟩)⟩, ?_⟩
      intro halg
      exact hz_alg (halg.algHom (schanuelSubalgebra z).val)
  rcases hexists_tr with ⟨elem, helem_tr⟩
  have halg_indep : AlgebraicIndependent ℚ (fun _ : Fin 1 => elem) :=
    (algebraicIndependent_singleton_iff (R := ℚ) (x := fun _ : Fin 1 => elem) 0).mpr helem_tr
  have hle := halg_indep.cardinalMk_le_trdeg
  simpa using hle

end TruthMines.PiPlusEAndHermiteLindemann

end
