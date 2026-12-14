import TruthMines.PlanarJacobianCremona.HigherDegreePostExclusion

/-!
# Universal Fiber-Affine De Jonquières Reduced-Eliminant Quotient Law and UFD Valuation Lemmas

Building on `HigherDegreePostExclusion.lean`, this compact module establishes:

1. **UFD Prime-Power Valuation, Ultrametric Triangle, and Homogeneous Exponent-Equality Lemmas**
   on `MvPolynomial (Fin 2) K`: exact prime-power extraction `exists_pow_mul_not_dvd_mvPoly`,
   exponent uniqueness and divisibility monotonicity, the three-term ultrametric minimum-equality
   law `pow_mul_not_dvd_add_min_two_mvPoly`, and the squarefree uniform-exponent power theorem
   `eq_C_mul_pow_of_squarefree_same_exponent`.
2. **Squarefree Kernel Derivation Divisibility** (`dvd_derivation_of_forall_irreducible_dvd`,
   `dvd_derivation_of_squarefree_eq_zero`): if `D(S) = 0` on a squarefree polynomial `S`, every
   irreducible factor `π ∣ S` satisfies `π ∣ D(π)`, and any polynomial `G₀` whose irreducible
   factors all satisfy `π ∣ D(π)` satisfies `G₀ ∣ D(G₀)` (`D(G₀) = G₀ · E₁`).
3. **Universal Fiber-Affine De Jonquières Reduced-Eliminant Quotient Law**
   (`fiberAffineDeJonquieres_reducedEliminant_quotient_law`): for **every** non-collinear curve
   `(p, q)`, **every** primitive tangent-parallel velocity `(u₀, v₀)`, **every** arbitrary-depth
   pre-Cremona map `φ ∈ Cr₂(L)`, and **every** fiber-affine de Jonquières post-Cremona map `Ψ`
   whose inverse has the form `(R₁(u₁) / M(u₁), (a(u₁) u₂ + b(u₁)) / M(u₁))` (`M ≠ 0`), proves
   `D₁(G₀) = G₀ · E₁` and the exact cancelled identity
   `Q₂ · (D₁(W₁) - W₁ · E₁) = - a(F₁) · B_{u₀}(G₀, W₁)`, forcing `Q₂ ∣ a(F₁) · B_{u₀}(G₀, W₁)`
   and `B_{W₀}(G₀, W₁) ∣ a(F₁) · B_{u₀}(G₀, W₁)` universally.
-/

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial
open TruthMines.JacobianConjecture

noncomputable section

theorem derivation_pow_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (G : A) :
    ∀ k : ℕ, D (G ^ k) = (k : R) • (G ^ (k - 1) * D G)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have hsub : k + 2 - 1 = k + 1 := rfl
      rw [hsub, pow_succ, Derivation.leibniz, derivation_pow_eq D G (k + 1)]
      simp only [Nat.add_sub_cancel, smul_eq_mul, Algebra.smul_def, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat, map_add, map_one, map_ofNat]
      have hpow : G ^ (k + 1) = G ^ k * G := pow_succ G k
      rw [hpow]
      ring

theorem dvd_derivation_of_squarefree_eq_zero {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    {S π : MvPolynomial (Fin 2) K}
    (hsq : Squarefree S) (hDS : D S = 0) (hπ : Irreducible π) (hπS : π ∣ S) :
    π ∣ D π := by
  rcases hπS with ⟨S₁, rfl⟩
  have hnπ_S₁ : ¬ (π ∣ S₁) := by
    rintro ⟨K₀, rfl⟩
    exact hπ.not_isUnit (hsq π ⟨K₀, by ring⟩)
  have hleib : π * D S₁ + S₁ * D π = 0 := by
    have h0 := hDS
    rw [Derivation.leibniz] at h0
    simpa only [smul_eq_mul] using h0
  have hdvd : π ∣ S₁ * D π := ⟨- D S₁, by linear_combination hleib⟩
  exact (hπ.prime.dvd_or_dvd hdvd).resolve_left hnπ_S₁

theorem dvd_derivation_of_forall_irreducible_dvd {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    {G₀ : MvPolynomial (Fin 2) K}
    (hall : ∀ π : MvPolynomial (Fin 2) K, Irreducible π → π ∣ G₀ → π ∣ D π) :
    G₀ ∣ D G₀ := by
  revert hall
  refine WfDvdMonoid.induction_on_irreducible G₀ ?_ ?_ ?_
  · intro _; simp
  · intro u hu _; exact hu.dvd
  · intro b p _ hp ih hall
    have hpD : p ∣ D p := hall p hp (dvd_mul_right p b)
    have hbD : b ∣ D b :=
      ih (fun q hq hqb => hall q hq (dvd_trans hqb (dvd_mul_left b p)))
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    exact dvd_add (mul_dvd_mul_left p hbD)
      (by rw [mul_comm b (D p)]; exact mul_dvd_mul_right hpD b)

theorem exists_pow_mul_not_dvd_mvPoly {K : Type*} [Field K]
    {π : MvPolynomial (Fin 2) K} (hπ : Irreducible π) :
    ∀ {H : MvPolynomial (Fin 2) K}, H ≠ 0 →
      ∃ (a : ℕ) (H' : MvPolynomial (Fin 2) K), H = π ^ a * H' ∧ ¬ (π ∣ H') := by
  intro H
  refine WfDvdMonoid.induction_on_irreducible H ?_ ?_ ?_
  · intro h0; exact False.elim (h0 rfl)
  · intro u hu _
    exact ⟨0, u, by simp, fun h => hπ.not_isUnit (isUnit_of_dvd_unit h hu)⟩
  · intro b q hb hq ih _
    obtain ⟨a, B', rfl, hnB'⟩ := ih hb
    by_cases hπq : π ∣ q
    · have hassoc : Associated π q := hπ.associated_of_dvd hq hπq
      rcases hassoc with ⟨u, hu⟩
      refine ⟨a + 1, (u : MvPolynomial (Fin 2) K) * B', ?_, ?_⟩
      · rw [← hu, pow_succ]; ring
      · intro hd
        rcases hπ.prime.dvd_or_dvd hd with hπu | hπB
        · exact hπ.not_isUnit (isUnit_of_dvd_unit hπu u.isUnit)
        · exact hnB' hπB
    · refine ⟨a, q * B', by ring, ?_⟩
      intro hd
      exact (hπ.prime.dvd_or_dvd hd).elim hπq hnB'
theorem pow_mul_not_dvd_unique_mvPoly {K : Type*} [Field K]
    {π A' B' : MvPolynomial (Fin 2) K} (hπ : Irreducible π)
    {a b : ℕ} (hA : ¬ (π ∣ A')) (hB : ¬ (π ∣ B'))
    (heq : π ^ a * A' = π ^ b * B') :
    a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    have hsub : b = a + (b - a) := by omega
    rw [hsub, pow_add, mul_assoc] at heq
    have hA_eq : A' = π ^ (b - a) * B' := mul_left_cancel₀ (pow_ne_zero a hπ.ne_zero) heq
    have hpos : b - a = 1 + (b - a - 1) := by omega
    rw [hpos, pow_add, pow_one, mul_assoc] at hA_eq
    exact hA ⟨_, hA_eq⟩
  · rfl
  · exfalso
    have hsub : a = b + (a - b) := by omega
    rw [hsub, pow_add, mul_assoc] at heq
    have hB_eq : B' = π ^ (a - b) * A' :=
      (mul_left_cancel₀ (pow_ne_zero b hπ.ne_zero) heq).symm
    have hpos : a - b = 1 + (a - b - 1) := by omega
    rw [hpos, pow_add, pow_one, mul_assoc] at hB_eq
    exact hB ⟨_, hB_eq⟩

theorem pow_mul_not_dvd_le_of_dvd_mvPoly {K : Type*} [Field K]
    {π H₁ H₂ H₁' H₂' : MvPolynomial (Fin 2) K} (hπ : Irreducible π)
    {a₁ a₂ : ℕ} (hH₂ : H₂ ≠ 0)
    (heq₁ : H₁ = π ^ a₁ * H₁') (hn₁ : ¬ (π ∣ H₁'))
    (heq₂ : H₂ = π ^ a₂ * H₂') (hn₂ : ¬ (π ∣ H₂'))
    (hdvd : H₁ ∣ H₂) :
    a₁ ≤ a₂ := by
  rcases hdvd with ⟨C, hC⟩
  have hC_ne : C ≠ 0 := fun h0 => hH₂ (by rw [hC, h0, mul_zero])
  obtain ⟨c, C', rfl, hnC'⟩ := exists_pow_mul_not_dvd_mvPoly hπ hC_ne
  have hcomb : π ^ a₂ * H₂' = π ^ (a₁ + c) * (H₁' * C') := by
    rw [← heq₂, hC, heq₁, pow_add]; ring
  have hn_prod : ¬ (π ∣ H₁' * C') :=
    fun hd => (hπ.prime.dvd_or_dvd hd).elim hn₁ hnC'
  have ha₂ : a₂ = a₁ + c := pow_mul_not_dvd_unique_mvPoly hπ hn₂ hn_prod hcomb
  omega

theorem pow_mul_not_dvd_add_min_two_mvPoly {K : Type*} [Field K]
    {π A B C A' B' C' : MvPolynomial (Fin 2) K} (hπ : Irreducible π)
    {a b c : ℕ}
    (hA : A = π ^ a * A') (hnA : ¬ (π ∣ A'))
    (hB : B = π ^ b * B') (hnB : ¬ (π ∣ B'))
    (hC : C = π ^ c * C') (hnC : ¬ (π ∣ C'))
    (hsum : A + B = C) :
    (a = b ∧ a ≤ c) ∨ (a = c ∧ a < b) ∨ (b = c ∧ b < a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · right; left
    refine ⟨?_, hab⟩
    have hsub : b = a + (b - a) := by omega
    have hpos : b - a = 1 + (b - a - 1) := by omega
    have hC_eq : π ^ a * (A' + π ^ (b - a) * B') = π ^ c * C' := by
      calc π ^ a * (A' + π ^ (b - a) * B')
          = π ^ a * A' + π ^ (a + (b - a)) * B' := by rw [pow_add]; ring
        _ = A + B := by rw [← hsub, ← hA, ← hB]
        _ = π ^ c * C' := by rw [hsum, hC]
    have hn_sum : ¬ (π ∣ A' + π ^ (b - a) * B') := by
      intro hd
      have hd_right : π ∣ π ^ (b - a) * B' := by
        rw [hpos, pow_add, pow_one, mul_assoc]; exact dvd_mul_right π _
      have hdA : π ∣ A' := by
        have : A' = (A' + π ^ (b - a) * B') - π ^ (b - a) * B' := by ring
        rw [this]; exact dvd_sub hd hd_right
      exact hnA hdA
    exact pow_mul_not_dvd_unique_mvPoly hπ hn_sum hnC hC_eq
  · left
    refine ⟨rfl, ?_⟩
    have hπa_C : π ^ a ∣ C := by
      rw [← hsum, hA, hB]; exact ⟨A' + B', by ring⟩
    have hC_ne : C ≠ 0 := by
      rw [hC]; exact mul_ne_zero (pow_ne_zero c hπ.ne_zero) (fun h0 => hnC (h0 ▸ dvd_zero π))
    exact pow_mul_not_dvd_le_of_dvd_mvPoly hπ hC_ne (by ring : π ^ a = π ^ a * 1)
      (fun h => hπ.not_isUnit (isUnit_of_dvd_one h)) hC hnC hπa_C
  · right; right
    refine ⟨?_, hba⟩
    have hsub : a = b + (a - b) := by omega
    have hpos : a - b = 1 + (a - b - 1) := by omega
    have hC_eq : π ^ b * (π ^ (a - b) * A' + B') = π ^ c * C' := by
      calc π ^ b * (π ^ (a - b) * A' + B')
          = π ^ (b + (a - b)) * A' + π ^ b * B' := by rw [pow_add]; ring
        _ = A + B := by rw [← hsub, ← hA, ← hB]
        _ = π ^ c * C' := by rw [hsum, hC]
    have hn_sum : ¬ (π ∣ π ^ (a - b) * A' + B') := by
      intro hd
      have hd_left : π ∣ π ^ (a - b) * A' := by
        rw [hpos, pow_add, pow_one, mul_assoc]; exact dvd_mul_right π _
      have hdB : π ∣ B' := by
        have : B' = (π ^ (a - b) * A' + B') - π ^ (a - b) * A' := by ring
        rw [this]; exact dvd_sub hd hd_left
      exact hnB hdB
    exact pow_mul_not_dvd_unique_mvPoly hπ hn_sum hnC hC_eq
theorem dvd_of_forall_irreducible_pow_dvd_mvPoly {K : Type*} [Field K]
    {A B : MvPolynomial (Fin 2) K}
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hall : ∀ (π : MvPolynomial (Fin 2) K) (k : ℕ), Irreducible π → π ^ k ∣ A → π ^ k ∣ B) :
    A ∣ B := by
  suffices hgen : ∀ B' : MvPolynomial (Fin 2) K, A ≠ 0 → B' ≠ 0 →
      (∀ (π : MvPolynomial (Fin 2) K) (k : ℕ), Irreducible π → π ^ k ∣ A → π ^ k ∣ B') →
      A ∣ B' from hgen B hA hB hall
  refine WfDvdMonoid.induction_on_irreducible A ?_ ?_ ?_
  · intro _ hA0; exact False.elim (hA0 rfl)
  · intro u hu _ _ _ _; exact hu.dvd
  · intro A₀ π hA₀ hπ ih B' _ hB0 hall'
    have hπB : π ∣ B' := by
      simpa only [pow_one] using hall' π 1 hπ (by rw [pow_one]; exact dvd_mul_right π A₀)
    rcases hπB with ⟨B₀, rfl⟩
    have hB₀ : B₀ ≠ 0 := fun h0 => hB0 (by rw [h0, mul_zero])
    refine mul_dvd_mul_left π (ih B₀ hA₀ hB₀ (fun σ k hσ hσA₀ => ?_))
    by_cases hπσ : π ∣ σ
    · rcases hπ.associated_of_dvd hσ hπσ with ⟨u, hu⟩
      have hu_inv : (u : MvPolynomial (Fin 2) K) * ↑(u⁻¹) = 1 := Units.mul_inv u
      have hσ_succ : σ ^ (k + 1) ∣ π * A₀ := by
        rcases hσA₀ with ⟨C₀, hC₀⟩
        refine ⟨(↑(u⁻¹) : MvPolynomial (Fin 2) K) * C₀, ?_⟩
        calc π * A₀
            = π * (((u : MvPolynomial (Fin 2) K) * ↑(u⁻¹)) * (σ ^ k * C₀)) := by
              rw [hu_inv, one_mul, hC₀]
          _ = ((π * (u : MvPolynomial (Fin 2) K)) * σ ^ k) *
                ((↑(u⁻¹) : MvPolynomial (Fin 2) K) * C₀) := by ring
          _ = σ ^ (k + 1) * ((↑(u⁻¹) : MvPolynomial (Fin 2) K) * C₀) := by
              rw [hu, ← pow_succ']
      have hσB : σ ^ (k + 1) ∣ π * B₀ := hall' σ (k + 1) hσ hσ_succ
      rcases hσB with ⟨D₀, hD₀⟩
      have hD₀' : π * B₀ = π * (σ ^ k * ((u : MvPolynomial (Fin 2) K) * D₀)) := by
        calc π * B₀ = σ ^ (k + 1) * D₀ := hD₀
          _ = (σ * σ ^ k) * D₀ := by rw [pow_succ']
          _ = ((π * (u : MvPolynomial (Fin 2) K)) * σ ^ k) * D₀ := by rw [← hu]
          _ = π * (σ ^ k * ((u : MvPolynomial (Fin 2) K) * D₀)) := by ring
      exact ⟨(u : MvPolynomial (Fin 2) K) * D₀, mul_left_cancel₀ hπ.ne_zero hD₀'⟩
    · have hnσπ : ¬ (σ ∣ π) := fun hσπ =>
        hπσ (hσ.associated_of_dvd hπ hσπ).symm.dvd
      have hσB : σ ^ k ∣ π * B₀ := hall' σ k hσ (dvd_trans hσA₀ (dvd_mul_left A₀ π))
      have hcop : ∀ (m : ℕ) (C₀ : MvPolynomial (Fin 2) K), σ ^ m ∣ π * C₀ → σ ^ m ∣ C₀ := by
        intro m
        induction m with
        | zero => intro _ _; simp
        | succ m ihm =>
            intro C₀ hm
            have h1 : σ ∣ π * C₀ :=
              dvd_trans (by rw [pow_succ']; exact dvd_mul_right σ (σ ^ m)) hm
            have hσC₀ : σ ∣ C₀ := (hσ.prime.dvd_or_dvd h1).resolve_left hnσπ
            rcases hσC₀ with ⟨B₁, rfl⟩
            rw [pow_succ'] at hm ⊢
            have hm' : σ ^ m ∣ π * B₁ :=
              (mul_dvd_mul_iff_left hσ.ne_zero).mp (by simpa [mul_left_comm, mul_assoc] using hm)
            exact mul_dvd_mul_left σ (ihm B₁ hm')
      exact hcop k B₀ hσB

theorem eq_C_mul_pow_of_squarefree_same_exponent {K : Type*} [Field K]
    {F₁ G₀ : MvPolynomial (Fin 2) K} {a₀ : ℕ}
    (hsq : Squarefree F₁) (hF₁ : F₁ ≠ 0) (hG₀ : G₀ ≠ 0)
    (hsupp : ∀ π : MvPolynomial (Fin 2) K, Irreducible π → π ∣ G₀ → π ∣ F₁)
    (hexp : ∀ π : MvPolynomial (Fin 2) K, Irreducible π → π ∣ F₁ →
      ∃ G₀' : MvPolynomial (Fin 2) K, G₀ = π ^ a₀ * G₀' ∧ ¬ (π ∣ G₀')) :
    ∃ c₀ : K, c₀ ≠ 0 ∧ G₀ = MvPolynomial.C c₀ * F₁ ^ a₀ := by
  have hFpow_ne : F₁ ^ a₀ ≠ 0 := pow_ne_zero a₀ hF₁
  have hFexp : ∀ π : MvPolynomial (Fin 2) K, Irreducible π → π ∣ F₁ →
      ∃ S' : MvPolynomial (Fin 2) K, F₁ ^ a₀ = π ^ a₀ * S' ∧ ¬ (π ∣ S') := by
    intro π hπ hπF
    rcases hπF with ⟨S₁, hF₁_eq⟩
    have hnS₁ : ¬ (π ∣ S₁) := by
      rintro ⟨K₀, rfl⟩
      exact hπ.not_isUnit (hsq π ⟨K₀, by rw [hF₁_eq]; ring⟩)
    exact ⟨S₁ ^ a₀, by rw [hF₁_eq, mul_pow],
      fun hd => hnS₁ (hπ.prime.dvd_of_dvd_pow hd)⟩
  have hG_dvd_F : G₀ ∣ F₁ ^ a₀ := by
    refine dvd_of_forall_irreducible_pow_dvd_mvPoly hG₀ hFpow_ne (fun π k hπ hkG => ?_)
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]; exact one_dvd _
    · have hk1 : k = 1 + (k - 1) := by omega
      have hπG : π ∣ G₀ :=
        dvd_trans (by rw [hk1, pow_add, pow_one]; exact dvd_mul_right π _) hkG
      have hπF : π ∣ F₁ := hsupp π hπ hπG
      obtain ⟨G₀', hGeq, hnG'⟩ := hexp π hπ hπF
      obtain ⟨S', hFeq, _⟩ := hFexp π hπ hπF
      have hkle : k ≤ a₀ :=
        pow_mul_not_dvd_le_of_dvd_mvPoly hπ hG₀ (by ring : π ^ k = π ^ k * 1)
          (fun h => hπ.not_isUnit (isUnit_of_dvd_one h)) hGeq hnG' hkG
      have hsub : a₀ = k + (a₀ - k) := by omega
      rw [hFeq, hsub, pow_add, mul_assoc]
      exact dvd_mul_right (π ^ k) _
  have hF_dvd_G : F₁ ^ a₀ ∣ G₀ := by
    refine dvd_of_forall_irreducible_pow_dvd_mvPoly hFpow_ne hG₀ (fun π k hπ hkF => ?_)
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]; exact one_dvd _
    · have hk1 : k = 1 + (k - 1) := by omega
      have hπFpow : π ∣ F₁ ^ a₀ :=
        dvd_trans (by rw [hk1, pow_add, pow_one]; exact dvd_mul_right π _) hkF
      have hπF : π ∣ F₁ := hπ.prime.dvd_of_dvd_pow hπFpow
      obtain ⟨G₀', hGeq, _⟩ := hexp π hπ hπF
      obtain ⟨S', hFeq, hnS'⟩ := hFexp π hπ hπF
      have hkle : k ≤ a₀ :=
        pow_mul_not_dvd_le_of_dvd_mvPoly hπ hFpow_ne (by ring : π ^ k = π ^ k * 1)
          (fun h => hπ.not_isUnit (isUnit_of_dvd_one h)) hFeq hnS' hkF
      have hsub : a₀ = k + (a₀ - k) := by omega
      rw [hGeq, hsub, pow_add, mul_assoc]
      exact dvd_mul_right (π ^ k) _
  rcases hF_dvd_G with ⟨U₀, hGU⟩
  rcases hG_dvd_F with ⟨V₀, hFV⟩
  have hUV : U₀ * V₀ = 1 := by
    apply mul_left_cancel₀ hFpow_ne
    calc F₁ ^ a₀ * (U₀ * V₀) = (F₁ ^ a₀ * U₀) * V₀ := by ring
      _ = G₀ * V₀ := by rw [← hGU]
      _ = F₁ ^ a₀ * 1 := by rw [← hFV, mul_one]
  have hU_unit : IsUnit U₀ := ⟨⟨U₀, V₀, hUV, by rw [mul_comm]; exact hUV⟩, rfl⟩
  obtain ⟨c₀, hc₀, hUc⟩ := exists_eq_C_of_isUnit_mvPoly hU_unit
  exact ⟨c₀, hc₀, by rw [hGU, hUc]; ring⟩

/-- **Universal Fiber-Affine De Jonquières Reduced-Eliminant Quotient Law**:
For **every** non-collinear curve `(p, q)`, **every** primitive velocity `(u₀, v₀)`, **every**
`φ ∈ Cr₂(L)`, and **every** fiber-affine de Jonquières post-Cremona map `Ψ` with inverse
`(r₁(u₁) / m(u₁), (a(u₁) u₂ + b(u₁)) / m(u₁))` (`m ≠ 0`), `D₁(G₀) = G₀ · E₁` and
`Q₂ · (D₁(W₁) - W₁ · E₁) = - a(F₁) · B_{u₀}(G₀, W₁)`, so `Q₂` and `B_{W₀}` divide
`a(F₁) · B_{u₀}(G₀, W₁)`. -/
theorem fiberAffineDeJonquieres_reducedEliminant_quotient_law
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ m_poly r₁_poly a_poly b_poly : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hm_ne : m_poly ≠ 0)
    {F₁ F₂ G₀ W₁ G₂ Q₂ Q_γ : MvPolynomial (Fin 2) L}
    (hK : IsPlanarKellerPair F₁ F₂) (hG₀ : G₀ ≠ 0) (hG₂ : G₂ ≠ 0)
    (hMF_G₂ : MvPolynomial.aeval ![F₁, F₂]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly) =
      G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂)
    (hQ₂_W : Q₂ = bivHomog (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree
      (u₀ * v₀.derivative - v₀ * u₀.derivative) G₀ W₁ * Q_γ)
    (κ_inv : L)
    (hbal1 :
      (G₀ ^ ((v₀ * p - u₀ * q).natDegree - 1 - max u₀.natDegree v₀.natDegree) * G₂) * Q₂ *
        (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
          W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀) =
      MvPolynomial.aeval ![F₁, F₂]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly *
            MvPolynomial.pderiv 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) r₁_poly) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) r₁_poly *
            MvPolynomial.pderiv 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly)) *
        bivHomog (max u₀.natDegree v₀.natDegree) v₀ G₀ W₁ -
      MvPolynomial.aeval ![F₁, F₂]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly *
            MvPolynomial.pderiv 1
              (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a_poly * X 1 +
                Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b_poly) -
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a_poly * X 1 +
              Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b_poly) *
            MvPolynomial.pderiv 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly)) *
        bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁) :
    ∃ E₁ : MvPolynomial (Fin 2) L,
      kellerDualDerivation κ_inv F₁ F₂ 1 G₀ = G₀ * E₁ ∧
      Q₂ * (kellerDualDerivation κ_inv F₁ F₂ 1 W₁ - W₁ * E₁) =
        - (Polynomial.aeval F₁ a_poly *
            bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁) ∧
      Q₂ ∣ Polynomial.aeval F₁ a_poly *
        bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁ ∧
      bivHomog (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree
        (u₀ * v₀.derivative - v₀ * u₀.derivative) G₀ W₁ ∣
        Polynomial.aeval F₁ a_poly *
          bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁ := by
  let D₁ := kellerDualDerivation κ_inv F₁ F₂ 1
  have hD₁_F₁ : D₁ F₁ = 0 := by
    change MvPolynomial.C κ_inv * jacobianBracket F₁ F₁ = 0
    unfold jacobianBracket; ring
  obtain ⟨_, hdeg_lt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  have hMF_comp :
      MvPolynomial.aeval ![F₁, F₂] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly) =
        Polynomial.aeval F₁ m_poly := by
    rw [← Polynomial.aeval_algHom_apply]; simp
  have hG₀_D₁ : G₀ ∣ D₁ G₀ := by
    refine dvd_derivation_of_forall_irreducible_dvd D₁ (fun π hπ hπG₀ => ?_)
    have hdm_split : d - m_uv = 1 + (d - m_uv - 1) := by omega
    have hπ_Gpow : π ∣ G₀ ^ (d - m_uv) := by
      rw [hdm_split, pow_add, pow_one]; exact dvd_mul_of_dvd_left hπG₀ _
    have hπ_mF : π ∣ Polynomial.aeval F₁ m_poly := by
      rw [← hMF_comp, hMF_G₂]; exact dvd_mul_of_dvd_left hπ_Gpow G₂
    obtain ⟨α, hπ_lin⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ.prime hm_ne hπ_mF
    have hirr_lin : Irreducible ((X 0 : MvPolynomial (Fin 2) L) - MvPolynomial.C α) := by
      have heq : (X 0 : MvPolynomial (Fin 2) L) - MvPolynomial.C α =
          MvPolynomial.C 1 * X 0 + MvPolynomial.C 0 * X 1 + MvPolynomial.C (-α) := by
        simp [sub_eq_add_neg]
      rw [heq]
      exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
    have hsq_lin : Squarefree (F₁ - MvPolynomial.C α) := by
      have := (squarefree_aeval_of_irreducible hK hirr_lin).1
      simpa using this
    have hD₁_lin : D₁ (F₁ - MvPolynomial.C α) = 0 := by
      have hDC : D₁ (MvPolynomial.C α) = 0 := by
        rw [← MvPolynomial.algebraMap_eq]; exact D₁.map_algebraMap α
      rw [map_sub, hD₁_F₁, hDC, sub_zero]
    exact dvd_derivation_of_squarefree_eq_zero D₁ hsq_lin hD₁_lin hπ hπ_lin
  rcases hG₀_D₁ with ⟨E₁, hE₁⟩
  have hp1_X0 : ∀ f : Polynomial L,
      MvPolynomial.pderiv (1 : Fin 2) (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) f) = 0 := by
    intro f; rw [pderiv_aeval_poly]; simp [pderiv_X]
  have hA1_1 :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly *
          MvPolynomial.pderiv 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) r₁_poly) -
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) r₁_poly *
          MvPolynomial.pderiv 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly) = 0 := by
    rw [hp1_X0, hp1_X0]; ring
  have hA1_2 :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly *
          MvPolynomial.pderiv 1
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a_poly * X 1 +
              Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b_poly) -
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a_poly * X 1 +
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) b_poly) *
          MvPolynomial.pderiv 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) m_poly *
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a_poly := by
    rw [map_add, Derivation.leibniz, hp1_X0, hp1_X0, hp1_X0]
    simp [pderiv_X]
  have haF_comp :
      MvPolynomial.aeval ![F₁, F₂] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) L) a_poly) =
        Polynomial.aeval F₁ a_poly := by
    rw [← Polynomial.aeval_algHom_apply]; simp
  have hb1 := hbal1
  rw [hA1_1, hA1_2, map_zero, zero_mul, zero_sub, map_mul, hMF_G₂, haF_comp] at hb1
  change (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₁ W₁ - W₁ * D₁ G₀) =
      - ((G₀ ^ (d - m_uv) * G₂) * Polynomial.aeval F₁ a_poly *
          bivHomog m_uv u₀ G₀ W₁) at hb1
  rw [hE₁] at hb1
  have hpow_split : G₀ ^ (d - m_uv) = G₀ ^ (d - 1 - m_uv) * G₀ := by
    have : d - m_uv = (d - 1 - m_uv) + 1 := by omega
    rw [this, pow_succ]
  have hquot : Q₂ * (D₁ W₁ - W₁ * E₁) =
      - (Polynomial.aeval F₁ a_poly * bivHomog m_uv u₀ G₀ W₁) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (d - m_uv) hG₀) hG₂)
    calc (G₀ ^ (d - m_uv) * G₂) * (Q₂ * (D₁ W₁ - W₁ * E₁))
        = (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₁ W₁ - W₁ * (G₀ * E₁)) := by
          rw [hpow_split]; ring
      _ = - ((G₀ ^ (d - m_uv) * G₂) * Polynomial.aeval F₁ a_poly *
            bivHomog m_uv u₀ G₀ W₁) := hb1
      _ = (G₀ ^ (d - m_uv) * G₂) *
            (- (Polynomial.aeval F₁ a_poly * bivHomog m_uv u₀ G₀ W₁)) := by ring
  have hQ₂_dvd : Q₂ ∣ Polynomial.aeval F₁ a_poly * bivHomog m_uv u₀ G₀ W₁ :=
    ⟨- (D₁ W₁ - W₁ * E₁), by linear_combination hquot⟩
  have hBW₀_dvd :
      bivHomog (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree
        (u₀ * v₀.derivative - v₀ * u₀.derivative) G₀ W₁ ∣
      Polynomial.aeval F₁ a_poly * bivHomog m_uv u₀ G₀ W₁ :=
    dvd_trans ⟨Q_γ, hQ₂_W⟩ hQ₂_dvd
  exact ⟨E₁, hE₁, hquot, hQ₂_dvd, hBW₀_dvd⟩

end

end TruthMines.PlanarJacobianCremona
