import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieveSum

/-!
# Coupled Prime-by-Prime CRT Factorization and Single-Configuration Asymptotics

Completes the bridge from the finite-universe average modulo `universeModulus W' N`
(`ProbedOrdinarySieveSum.lean`) to the continuum analytic pairing `multiSitePairing`
(`ProbedEulerBromwich.lean`) for a pair of smooth exponential-simplex atoms `(A₁, A₂)`
and any `SiteInsertion` configuration `cfg` with at most `4` active sites.

## Main Results
- `coupledSmoothDirichletSum_eq_prod`: exact prime-by-prime Euler factorization of the
  pairwise-coprime tuple sum `coupledSmoothDirichletSum` over `primeUniverse W' N`.
- `universeProbedAtomAvg_eq_bromwich`: exact CRT factorization of the finite-universe average
  into the double Bromwich contour integral of `coupledPrimeProd`.
- `norm_coupledPrimeProd_sub_jointPrimeProd_le`: `O_k(1 / w₀)` perturbation bound between
  `coupledPrimeProd` and `jointPrimeProd` uniformly on `Re ≥ 1`.
- `probedSieve_atoms_config_asymptotic`: complete asymptotic theorem for a single smooth-atom pair
  `(A₁, A₂)` and any probe configuration `cfg` with `≤ 4` active sites under
  `γ₁ + γ₂ + ∑_i (cfg i).cutoff ≤ 15 / 4`.
-/

open scoped BigOperators Interval Classical
open Complex MeasureTheory Set Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: Prime-by-Prime Factorization of `coupledSmoothDirichletSum` -/

lemma cpow_mul_neg_div_logR {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {logR : ℝ} (hlogR : 0 < logR) (w : ℂ) :
    (((a * b : ℕ) : ℂ) ^ (-w / (logR : ℂ))) =
      ((a : ℂ) ^ (-w / (logR : ℂ))) * ((b : ℂ) ^ (-w / (logR : ℂ))) := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  rw [← exp_neg_log_div_mul_eq_cpow hab hlogR w,
    ← exp_neg_log_div_mul_eq_cpow ha hlogR w,
    ← exp_neg_log_div_mul_eq_cpow hb hlogR w,
    ← Complex.exp_add]
  congr 1
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Nat.cast_mul, Real.log_mul ha_ne hb_ne, add_div]
  push_cast
  ring

/-- Coupled Dirichlet-`χ` sum over `coupledPrimeSet n S`. -/
noncomputable def coupledPrimeDirichletSum (n : ℕ) (S : Finset ℕ) (logR : ℝ)
    (z : Fin n → ℂ) (M : Fin n → ℕ) : ℂ :=
  ∑ u ∈ coupledPrimeSet n S,
    ∏ i : Fin n, (((u i : ℂ) ^ (-z i / (logR : ℂ))) * ((chiSqFree (u i) (M i) : ℝ) : ℂ))

/-- Coupled Dirichlet-`χ` sum over `coupledSmoothSet n W' N`. -/
noncomputable def coupledSmoothDirichletSum (n W' N : ℕ) (logR : ℝ)
    (z : Fin n → ℂ) (M : Fin n → ℕ) : ℂ :=
  coupledPrimeDirichletSum n (primeUniverse W' N) logR z M

private lemma mem_primePowersetImage_props {s : Finset ℕ} {p₀ : ℕ}
    (hs_pr : ∀ p ∈ s, Nat.Prime p) (hp₀_pr : Nat.Prime p₀) (hp₀_not : p₀ ∉ s)
    {x : ℕ} (hx : x ∈ s.powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p)) :
    1 ≤ x ∧ Nat.Coprime p₀ x ∧ ¬ (p₀ ∣ x) := by
  rcases Finset.mem_image.mp hx with ⟨T, hT, rfl⟩
  have hsub := Finset.mem_powerset.mp hT
  have h1 : 1 ≤ ∏ p ∈ T, p :=
    Nat.succ_le_of_lt (Finset.prod_pos (fun p hp => (hs_pr p (hsub hp)).pos))
  have hcop : Nat.Coprime p₀ (∏ p ∈ T, p) :=
    Nat.Coprime.prod_right (fun p hp =>
      hp₀_pr.coprime_iff_not_dvd.mpr fun hdvd =>
        hp₀_not (((Nat.dvd_prime (hs_pr p (hsub hp))).mp hdvd).resolve_left hp₀_pr.ne_one ▸ hsub hp))
  exact ⟨h1, hcop, hp₀_pr.coprime_iff_not_dvd.mp hcop⟩

private lemma mem_cons_primePowersetImage_split {s : Finset ℕ} {p₀ : ℕ}
    (hs_pr : ∀ p ∈ s, Nat.Prime p) (hp₀_pr : Nat.Prime p₀) (hp₀_not : p₀ ∉ s)
    {y : ℕ} (hy : y ∈ (Finset.cons p₀ s hp₀_not).powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p)) :
    (¬ (p₀ ∣ y) ∧ y ∈ s.powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p)) ∨
    (p₀ ∣ y ∧ y / p₀ ∈ s.powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p) ∧ y = p₀ * (y / p₀)) := by
  classical
  rcases Finset.mem_image.mp hy with ⟨T, hT, rfl⟩
  have hsub := Finset.mem_powerset.mp hT
  by_cases hpT : p₀ ∈ T
  · right
    have hT_eq : T = insert p₀ (T.erase p₀) := (Finset.insert_erase hpT).symm
    have herase_sub : T.erase p₀ ⊆ s := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hq_ne, hqT⟩
      rcases Finset.mem_cons.mp (hsub hqT) with rfl | hqs
      · exact False.elim (hq_ne rfl)
      · exact hqs
    have hprod_eq : (∏ p ∈ T, p) = p₀ * (∏ p ∈ T.erase p₀, p) := by
      conv_lhs => rw [hT_eq]
      exact Finset.prod_insert (Finset.notMem_erase p₀ T)
    have hdiv_eq : (∏ p ∈ T, p) / p₀ = ∏ p ∈ T.erase p₀, p := by
      rw [hprod_eq, Nat.mul_div_right _ hp₀_pr.pos]
    refine ⟨⟨∏ p ∈ T.erase p₀, p, hprod_eq⟩, ?_, ?_⟩
    · rw [hdiv_eq]
      exact Finset.mem_image.mpr ⟨T.erase p₀, Finset.mem_powerset.mpr herase_sub, rfl⟩
    · rw [hdiv_eq]; exact hprod_eq
  · left
    have hsub_s : T ⊆ s := by
      intro q hq
      rcases Finset.mem_cons.mp (hsub hq) with rfl | hqs
      · exact False.elim (hpT hq)
      · exact hqs
    have hmem_s : (∏ p ∈ T, p) ∈ s.powerset.image (fun U : Finset ℕ => ∏ p ∈ U, p) :=
      Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hsub_s, rfl⟩
    exact ⟨(mem_primePowersetImage_props hs_pr hp₀_pr hp₀_not hmem_s).2.2, hmem_s⟩

private def extPrimeTuple {n : ℕ} (p₀ : ℕ) (o : Option (Fin n)) (u : Fin n → ℕ) : Fin n → ℕ :=
  match o with
  | none => u
  | some i₀ => Function.update u i₀ (p₀ * u i₀)

/-- **Exact Prime-by-Prime Factorization of `coupledPrimeDirichletSum`**:
Pairwise coprimality across `n` coordinates means each prime `p ∈ S` divides at most one coordinate,
so summing over `coupledPrimeSet n S` factors identically into `∏_{p ∈ S} (1 + ∑_i p^{-z_i/logR} χ_p(M_i))`. -/
theorem coupledPrimeDirichletSum_eq_prod {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) {logR : ℝ} (hlogR : 0 < logR)
    (z : Fin n → ℂ) (M : Fin n → ℕ) :
    coupledPrimeDirichletSum n S logR z M =
      ∏ p ∈ S,
        (1 + ∑ i : Fin n, ((p : ℂ) ^ (-z i / (logR : ℂ))) * ((chiPrime p (M i) : ℝ) : ℂ)) := by
  classical
  induction S using Finset.cons_induction with
  | empty =>
    unfold coupledPrimeDirichletSum
    have hset : coupledPrimeSet n ∅ = {fun _ : Fin n => 1} := by
      ext u
      simp only [coupledPrimeSet, Finset.powerset_empty, Finset.image_singleton,
        Finset.prod_empty, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩
        funext i; exact h1 i
      · rintro rfl
        exact ⟨fun _ => rfl, fun _ _ _ => Nat.coprime_one_left _⟩
    rw [hset, Finset.sum_singleton, Finset.prod_empty]
    refine Finset.prod_eq_one (fun _ _ => ?_)
    simp [Complex.one_cpow]
  | cons p₀ s hp₀ ih =>
    have hp₀_pr : Nat.Prime p₀ := hS p₀ (Finset.mem_cons_self p₀ s)
    have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_cons_of_mem hp)
    rw [Finset.prod_cons, ← ih hs_pr]
    unfold coupledPrimeDirichletSum
    let Im_s := s.powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p)
    let Im_c := (Finset.cons p₀ s hp₀).powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p)
    have hmem_sub : Im_s ⊆ Im_c := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨T, hT, rfl⟩
      exact Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hT).trans (Finset.subset_cons hp₀)), rfl⟩
    have hmul_mem : ∀ x ∈ Im_s, p₀ * x ∈ Im_c := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨T, hT, rfl⟩
      have hsub := Finset.mem_powerset.mp hT
      have hpT : p₀ ∉ T := fun h => hp₀ (hsub h)
      refine Finset.mem_image.mpr ⟨insert p₀ T, Finset.mem_powerset.mpr ?_, Finset.prod_insert hpT⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with hq_eq | hqT
      · exact hq_eq ▸ Finset.mem_cons_self p₀ s
      · exact Finset.mem_cons_of_mem (hsub hqT)
    let term : (Fin n → ℕ) → ℂ := fun u =>
      ∏ i : Fin n, (((u i : ℂ) ^ (-z i / (logR : ℂ))) * ((chiSqFree (u i) (M i) : ℝ) : ℂ))
    let optWeight : Option (Fin n) → ℂ := fun o =>
      match o with
      | none => 1
      | some i₀ => ((p₀ : ℂ) ^ (-z i₀ / (logR : ℂ))) * ((chiPrime p₀ (M i₀) : ℝ) : ℂ)
    have hdvd_iff : ∀ (o : Option (Fin n)) {u : Fin n → ℕ},
        u ∈ coupledPrimeSet n s → ∀ i : Fin n, p₀ ∣ extPrimeTuple p₀ o u i ↔ o = some i := by
      intro o u hu i
      have hu_im : ∀ j : Fin n, u j ∈ Im_s :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
      cases o with
      | none =>
        dsimp [extPrimeTuple]
        simp [(mem_primePowersetImage_props hs_pr hp₀_pr hp₀ (hu_im i)).2.2]
      | some i₀ =>
        dsimp [extPrimeTuple]
        by_cases hi : i = i₀
        · subst hi
          simp [Function.update_self]
        · rw [Function.update_of_ne hi]
          have hne : some i₀ ≠ some i := fun hc => hi (Option.some.inj hc).symm
          simp [(mem_primePowersetImage_props hs_pr hp₀_pr hp₀ (hu_im i)).2.2, hne]
    have hbij :
        (∑ u' ∈ coupledPrimeSet n (Finset.cons p₀ s hp₀), term u') =
        ∑ q ∈ (Finset.univ : Finset (Option (Fin n))) ×ˢ coupledPrimeSet n s,
          optWeight q.1 * term q.2 := by
      symm
      refine Finset.sum_bij (fun (q : Option (Fin n) × (Fin n → ℕ)) _ =>
          extPrimeTuple p₀ q.1 q.2) ?_ ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_product.mp hq with ⟨_, hu⟩
        rcases Finset.mem_filter.mp hu with ⟨hu_pi, hu_pw⟩
        have hu_im : ∀ j : Fin n, q.2 j ∈ Im_s := Fintype.mem_piFinset.mp hu_pi
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), fun i j hij => ?_⟩
        · cases hq1 : q.1 with
          | none => exact hmem_sub (hu_im i)
          | some i₀ =>
            dsimp [extPrimeTuple]
            by_cases hi : i = i₀
            · subst hi; rw [Function.update_self]; exact hmul_mem _ (hu_im i)
            · rw [Function.update_of_ne hi]; exact hmem_sub (hu_im i)
        · cases hq1 : q.1 with
          | none => exact hu_pw i j hij
          | some i₀ =>
            dsimp [extPrimeTuple]
            by_cases hi : i = i₀
            · subst hi
              have hj : j ≠ i := hij.symm
              rw [Function.update_self, Function.update_of_ne hj]
              exact Nat.Coprime.mul_left
                (mem_primePowersetImage_props hs_pr hp₀_pr hp₀ (hu_im j)).2.1
                (hu_pw i j hij)
            · rw [Function.update_of_ne hi]
              by_cases hj : j = i₀
              · subst hj
                rw [Function.update_self]
                exact Nat.Coprime.mul_right
                  (mem_primePowersetImage_props hs_pr hp₀_pr hp₀ (hu_im i)).2.1.symm
                  (hu_pw i j hij)
              · rw [Function.update_of_ne hj]; exact hu_pw i j hij
      · intro q₁ hq₁ q₂ hq₂ heq
        rcases Finset.mem_product.mp hq₁ with ⟨_, hu₁⟩
        rcases Finset.mem_product.mp hq₂ with ⟨_, hu₂⟩
        have ho_eq : q₁.1 = q₂.1 := by
          cases ho₁ : q₁.1 with
          | none =>
            cases ho₂ : q₂.1 with
            | none => rfl
            | some i₂ =>
              have h2 : p₀ ∣ extPrimeTuple p₀ (some i₂) q₂.2 i₂ :=
                (hdvd_iff (some i₂) hu₂ i₂).mpr rfl
              rw [← ho₂, ← heq, ho₁] at h2
              have hf : (none : Option (Fin n)) = some i₂ := (hdvd_iff none hu₁ i₂).mp h2
              exact False.elim (by cases hf)
          | some i₁ =>
            have h1 : p₀ ∣ extPrimeTuple p₀ (some i₁) q₁.2 i₁ :=
              (hdvd_iff (some i₁) hu₁ i₁).mpr rfl
            rw [← ho₁, heq] at h1
            exact ((hdvd_iff q₂.1 hu₂ i₁).mp h1).symm
        have hu_eq : q₁.2 = q₂.2 := by
          funext i
          have hi_eq : extPrimeTuple p₀ q₁.1 q₁.2 i = extPrimeTuple p₀ q₂.1 q₂.2 i :=
            congrFun heq i
          rw [← ho_eq] at hi_eq
          cases ho₁ : q₁.1 with
          | none =>
            rw [ho₁] at hi_eq; exact hi_eq
          | some i₀ =>
            rw [ho₁] at hi_eq
            dsimp [extPrimeTuple] at hi_eq
            by_cases hi : i = i₀
            · subst hi
              rw [Function.update_self, Function.update_self] at hi_eq
              exact Nat.eq_of_mul_eq_mul_left hp₀_pr.pos hi_eq
            · rwa [Function.update_of_ne hi, Function.update_of_ne hi] at hi_eq
        exact Prod.ext ho_eq hu_eq
      · intro u' hu'
        rcases Finset.mem_filter.mp hu' with ⟨hu'_pi, hu'_pw⟩
        have hu'_im : ∀ i : Fin n, u' i ∈ Im_c := Fintype.mem_piFinset.mp hu'_pi
        by_cases hex : ∃ i₀ : Fin n, p₀ ∣ u' i₀
        · rcases hex with ⟨i₀, hi₀⟩
          have hother : ∀ j : Fin n, j ≠ i₀ → ¬ (p₀ ∣ u' j) := by
            intro j hj hdvd_j
            have hcop := hu'_pw i₀ j hj.symm
            exact hp₀_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hi₀ hdvd_j)
          let u : Fin n → ℕ := Function.update u' i₀ (u' i₀ / p₀)
          have hu_mem : u ∈ coupledPrimeSet n s := by
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), fun i j hij => ?_⟩
            · dsimp [u]
              by_cases hi : i = i₀
              · subst hi
                rw [Function.update_self]
                rcases mem_cons_primePowersetImage_split hs_pr hp₀_pr hp₀ (hu'_im i) with hno | hyes
                · exact False.elim (hno.1 hi₀)
                · exact hyes.2.1
              · rw [Function.update_of_ne hi]
                rcases mem_cons_primePowersetImage_split hs_pr hp₀_pr hp₀ (hu'_im i) with hno | hyes
                · exact hno.2
                · exact False.elim (hother i hi hyes.1)
            · have hdvd_u : ∀ k : Fin n, u k ∣ u' k := by
                intro k; dsimp [u]
                by_cases hk : k = i₀
                · subst hk; rw [Function.update_self]
                  rcases mem_cons_primePowersetImage_split hs_pr hp₀_pr hp₀ (hu'_im k) with hno | hyes
                  · exact False.elim (hno.1 hi₀)
                  · exact ⟨p₀, (hyes.2.2).trans (mul_comm _ _)⟩
                · rw [Function.update_of_ne hk]
              exact ((hu'_pw i j hij).coprime_dvd_left (hdvd_u i)).coprime_dvd_right (hdvd_u j)
          refine ⟨(some i₀, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu_mem⟩, ?_⟩
          funext i
          dsimp [extPrimeTuple, u]
          by_cases hi : i = i₀
          · subst hi
            rw [Function.update_self, Function.update_self]
            rcases mem_cons_primePowersetImage_split hs_pr hp₀_pr hp₀ (hu'_im i) with hno | hyes
            · exact False.elim (hno.1 hi₀)
            · exact hyes.2.2.symm
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        · push Not at hex
          have hu_mem : u' ∈ coupledPrimeSet n s := by
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hu'_pw⟩
            rcases mem_cons_primePowersetImage_split hs_pr hp₀_pr hp₀ (hu'_im i) with hno | hyes
            · exact hno.2
            · exact False.elim (hex i hyes.1)
          exact ⟨(none, u'), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu_mem⟩, rfl⟩
      · intro q hq
        rcases Finset.mem_product.mp hq with ⟨_, hu⟩
        have hu_im : ∀ j : Fin n, q.2 j ∈ Im_s :=
          Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
        cases ho : q.1 with
        | none =>
          dsimp [optWeight, extPrimeTuple, term]
          rw [one_mul]
        | some i₀ =>
          dsimp [optWeight, extPrimeTuple, term]
          rcases mem_primePowersetImage_props hs_pr hp₀_pr hp₀ (hu_im i₀) with ⟨hu1, hcop, _⟩
          symm
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            Function.update_self,
            cpow_mul_neg_div_logR hp₀_pr.one_le hu1 hlogR (z i₀),
            chiSqFree_mul_of_coprime hcop (M i₀), chiSqFree_prime hp₀_pr (M i₀)]
          have herase_eq :
              (∏ x ∈ Finset.univ.erase i₀,
                (((Function.update q.2 i₀ (p₀ * q.2 i₀) x : ℕ) : ℂ) ^ (-z x / (logR : ℂ))) *
                  ((chiSqFree (Function.update q.2 i₀ (p₀ * q.2 i₀) x) (M x) : ℝ) : ℂ)) =
              (∏ x ∈ Finset.univ.erase i₀,
                (((q.2 x : ℕ) : ℂ) ^ (-z x / (logR : ℂ))) *
                  ((chiSqFree (q.2 x) (M x) : ℝ) : ℂ)) := by
            refine Finset.prod_congr rfl (fun x hx => ?_)
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [herase_eq, Complex.ofReal_mul]
          have hfull :
              (((q.2 i₀ : ℂ) ^ (-z i₀ / (logR : ℂ))) * ((chiSqFree (q.2 i₀) (M i₀) : ℝ) : ℂ)) *
                (∏ x ∈ Finset.univ.erase i₀,
                  (((q.2 x : ℕ) : ℂ) ^ (-z x / (logR : ℂ))) *
                    ((chiSqFree (q.2 x) (M x) : ℝ) : ℂ)) =
              ∏ i : Fin n,
                (((q.2 i : ℂ) ^ (-z i / (logR : ℂ))) * ((chiSqFree (q.2 i) (M i) : ℝ) : ℂ)) :=
            Finset.mul_prod_erase Finset.univ
              (fun i : Fin n =>
                (((q.2 i : ℂ) ^ (-z i / (logR : ℂ))) * ((chiSqFree (q.2 i) (M i) : ℝ) : ℂ)))
              (Finset.mem_univ i₀)
          rw [← hfull]
          ring
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    congr 1
    rw [Fintype.sum_option]

/-- Specialization of `coupledPrimeDirichletSum_eq_prod` to `primeUniverse W' N`. -/
theorem coupledSmoothDirichletSum_eq_prod (n W' N : ℕ) {logR : ℝ} (hlogR : 0 < logR)
    (z : Fin n → ℂ) (M : Fin n → ℕ) :
    coupledSmoothDirichletSum n W' N logR z M =
      ∏ p ∈ primeUniverse W' N,
        (1 + ∑ i : Fin n, ((p : ℂ) ^ (-z i / (logR : ℂ))) * ((chiPrime p (M i) : ℝ) : ℂ)) :=
  coupledPrimeDirichletSum_eq_prod (fun _ hp => (mem_primeUniverse.mp hp).2.1) hlogR z M


/-! ## Section 2: CRT Average Over `universeModulus` and Bromwich Representation -/

/-- Exact coupled prime factor for the pair of Selberg `sieveFactor`s averaged modulo `p > w₀`:
`(p - n)/p * U₀ * V₀ + (1/p) * ∑_{i₀} C_hit(i₀)`, where at each prime `p` at most one site
in `u` and at most one site in `v` carries `p`. -/
noncomputable def coupledPrimeFactor (n : ℕ) (logR : ℝ) (cfg : Fin n → SiteInsertion)
    (p : ℕ) (s t u v : Fin n → ℂ) : ℂ :=
  let α : Fin n → ℂ := fun i => (p : ℂ) ^ (-s i / (logR : ℂ))
  let β : Fin n → ℂ := fun i => (p : ℂ) ^ (-t i / (logR : ℂ))
  let U₀ : ℂ := 1 + ∑ i : Fin n, α i / (((p - 1 : ℕ) : ℂ))
  let V₀ : ℂ := 1 + ∑ i : Fin n, β i / (((p - 1 : ℕ) : ℂ))
  let C_hit : Fin n → ℂ := fun i₀ =>
    (1 - α i₀ + ∑ j ∈ Finset.univ.erase i₀, α j / (((p - 1 : ℕ) : ℂ))) *
    (1 - β i₀ + ∑ j ∈ Finset.univ.erase i₀, β j / (((p - 1 : ℕ) : ℂ))) *
    (1 + siteProbePrimeWeight logR (cfg i₀) p (u i₀) (v i₀))
  ((((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (U₀ * V₀)) +
    (1 / (p : ℂ)) * ∑ i₀ : Fin n, C_hit i₀

/-- Product of `coupledPrimeFactor` over `primeUniverse W N`. -/
noncomputable def coupledPrimeProd (n W N : ℕ) (logR : ℝ) (cfg : Fin n → SiteInsertion)
    (s t u v : Fin n → ℂ) : ℂ :=
  ∏ p ∈ primeUniverse W N, coupledPrimeFactor n logR cfg p s t u v

/-- CRT factorization of an average over `Finset.range (∏ p ∈ S, p)` of a product of `p`-periodic
functions into the product of `1 / p` residue averages. -/
lemma crt_avg_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (g : ℕ → ℕ → ℂ) (hper : ∀ p ∈ S, ∀ r : ℕ, g p r = g p (r % p)) :
    (1 / (((∏ p ∈ S, p : ℕ) : ℂ))) *
      (∑ r ∈ Finset.range (∏ p ∈ S, p), ∏ p ∈ S, g p r) =
      ∏ p ∈ S, ((1 / (p : ℂ)) * ∑ c ∈ Finset.range p, g p c) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p₀ s hp₀ ih =>
    have hp₀_pr : Nat.Prime p₀ := hS p₀ (Finset.mem_cons_self p₀ s)
    have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_cons_of_mem hp)
    have hper_s : ∀ p ∈ s, ∀ r : ℕ, g p r = g p (r % p) :=
      fun p hp r => hper p (Finset.mem_cons_of_mem hp) r
    have hper₀ : ∀ r : ℕ, g p₀ r = g p₀ (r % p₀) :=
      fun r => hper p₀ (Finset.mem_cons_self p₀ s) r
    let Q : ℕ := ∏ p ∈ s, p
    have hQ_pos : 0 < Q := Finset.prod_pos (fun p hp => (hs_pr p hp).pos)
    have hcop : Nat.Coprime p₀ Q :=
      Nat.Coprime.prod_right (fun p hp =>
        hp₀_pr.coprime_iff_not_dvd.mpr fun hdvd =>
          hp₀ (((Nat.dvd_prime (hs_pr p hp)).mp hdvd).resolve_left hp₀_pr.ne_one ▸ hp))
    rw [Finset.prod_cons, Finset.prod_cons, ← ih hs_pr hper_s]
    have hbij :
        (∑ r ∈ Finset.range (p₀ * Q), (g p₀ r * ∏ p ∈ s, g p r)) =
        ∑ x ∈ Finset.range p₀ ×ˢ Finset.range Q, (g p₀ x.1 * ∏ p ∈ s, g p x.2) := by
      refine Finset.sum_bij (fun (r : ℕ) _ => (r % p₀, r % Q)) ?_ ?_ ?_ ?_
      · intro r _
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt r hp₀_pr.pos),
            Finset.mem_range.mpr (Nat.mod_lt r hQ_pos)⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁ ≡ r₂ [MOD p₀] := Prod.mk.inj heq |>.1
        have h2 : r₁ ≡ r₂ [MOD Q] := Prod.mk.inj heq |>.2
        have h12 : r₁ ≡ r₂ [MOD p₀ * Q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        have hlt1 : r₁ < p₀ * Q := Finset.mem_range.mp hr₁
        have hlt2 : r₂ < p₀ * Q := Finset.mem_range.mp hr₂
        have hm_eq : r₁ % (p₀ * Q) = r₂ % (p₀ * Q) := h12
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm_eq
      · intro x hx
        rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
        let crt := Nat.chineseRemainder hcop x.1 x.2
        let r : ℕ := crt.1 % (p₀ * Q)
        have hr_mem : r ∈ Finset.range (p₀ * Q) :=
          Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp₀_pr.pos hQ_pos))
        refine ⟨r, hr_mem, Prod.ext ?_ ?_⟩
        · have hm1 : r % p₀ = crt.1 % p₀ :=
            Nat.mod_mod_of_dvd crt.1 (dvd_mul_right p₀ Q)
          have hm2 : crt.1 % p₀ = x.1 % p₀ := crt.2.1
          rw [hm1, hm2, Nat.mod_eq_of_lt (Finset.mem_range.mp hx1)]
        · have hm1 : r % Q = crt.1 % Q :=
            Nat.mod_mod_of_dvd crt.1 (dvd_mul_left Q p₀)
          have hm2 : crt.1 % Q = x.2 % Q := crt.2.2
          rw [hm1, hm2, Nat.mod_eq_of_lt (Finset.mem_range.mp hx2)]
      · intro r _
        dsimp only
        rw [← hper₀ r]
        congr 1
        refine Finset.prod_congr rfl (fun p hp => ?_)
        rw [hper_s p hp r, hper_s p hp (r % Q),
          Nat.mod_mod_of_dvd r (Finset.dvd_prod_of_mem _ hp)]
    simp_rw [Finset.prod_cons]
    change (1 / (((p₀ * Q : ℕ) : ℂ))) *
        (∑ r ∈ Finset.range (p₀ * Q), (g p₀ r * ∏ p ∈ s, g p r)) =
      ((1 / (p₀ : ℂ)) * ∑ c ∈ Finset.range p₀, g p₀ c) *
        ((1 / (Q : ℂ)) * ∑ r ∈ Finset.range Q, ∏ p ∈ s, g p r)
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, Nat.cast_mul]
    ring

/-- Per-prime residue factor appearing inside `multiSiteFreqApply` before CRT averaging. -/
noncomputable def primeResidueTerm (n : ℕ) (logR : ℝ) (cfg : Fin n → SiteInsertion)
    (h_vec : Fin n → ℕ) (s t u v : Fin n → ℂ) (p r : ℕ) : ℂ :=
  (1 + ∑ i : Fin n, ((p : ℂ) ^ (-s i / (logR : ℂ))) * ((chiPrime p (r + h_vec i) : ℝ) : ℂ)) *
  (1 + ∑ i : Fin n, ((p : ℂ) ^ (-t i / (logR : ℂ))) * ((chiPrime p (r + h_vec i) : ℝ) : ℂ)) *
  (∏ i : Fin n, if p ∣ r + h_vec i then 1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i) else 1)

lemma primeResidueTerm_periodic (n : ℕ) (logR : ℝ) (cfg : Fin n → SiteInsertion)
    (h_vec : Fin n → ℕ) (s t u v : Fin n → ℂ) (p r : ℕ) :
    primeResidueTerm n logR cfg h_vec s t u v p r =
      primeResidueTerm n logR cfg h_vec s t u v p (r % p) := by
  unfold primeResidueTerm
  have hdvd_eq : ∀ i : Fin n, (p ∣ r + h_vec i) ↔ (p ∣ r % p + h_vec i) := by
    intro i
    have hmod : (r + h_vec i) % p = (r % p + h_vec i) % p :=
      (Nat.mod_add_mod r p (h_vec i)).symm
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]
  have hchi_eq : ∀ i : Fin n, chiPrime p (r + h_vec i) = chiPrime p (r % p + h_vec i) := by
    intro i
    unfold chiPrime
    by_cases h : p ∣ r + h_vec i
    · have hm : p ∣ r % p + h_vec i := (hdvd_eq i).mp h
      simp [h, hm]
    · have hm : ¬ (p ∣ r % p + h_vec i) := fun hc => h ((hdvd_eq i).mpr hc)
      simp [h, hm]
  simp_rw [hchi_eq]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : p ∣ r + h_vec i
  · have hm : p ∣ r % p + h_vec i := (hdvd_eq i).mp h
    simp [h, hm]
  · have hm : ¬ (p ∣ r % p + h_vec i) := fun hc => h ((hdvd_eq i).mpr hc)
    simp [h, hm]

private lemma hitRes_spec {p : ℕ} (hp : 0 < p) {h : ℕ} (hh : h < p) {c : ℕ} (hc : c < p) :
    p ∣ c + h ↔ c = (p - h) % p := by
  by_cases hh0 : h = 0
  · subst hh0
    rw [Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd hc, fun hr => hr ▸ dvd_zero p⟩
  · have hsub_lt : p - h < p := Nat.sub_lt hp (Nat.pos_of_ne_zero hh0)
    rw [Nat.mod_eq_of_lt hsub_lt]
    constructor
    · rintro ⟨k, hk⟩
      have hk_ne0 : k ≠ 0 := by
        rintro rfl
        have : 0 < h := Nat.pos_of_ne_zero hh0
        omega
      have hk_lt2 : k < 2 := by
        by_contra hge2
        push Not at hge2
        have hp2 : p * 2 ≤ p * k := Nat.mul_le_mul_left p hge2
        omega
      have hk1 : k = 1 := by omega
      subst hk1
      omega
    · rintro rfl
      exact ⟨1, by omega⟩

/-- Exact evaluation of the `1 / p` residue sum of `primeResidueTerm` for `p > w₀`:
injective shifts `h_vec i ≤ w₀ < p` hit `n` distinct residue classes `(p - h_vec i₀) % p`
and miss the remaining `p - n` residue classes. -/
lemma primeResidueTerm_avg_eq_coupledPrimeFactor {n p w₀ : ℕ}
    (hp_pr : Nat.Prime p) (hw₀_lt : w₀ < p)
    {h_vec : Fin n → ℕ} (hinj : Function.Injective h_vec)
    (hh_le : ∀ i : Fin n, h_vec i ≤ w₀)
    (logR : ℝ) (cfg : Fin n → SiteInsertion) (s t u v : Fin n → ℂ) :
    (1 / (p : ℂ)) * (∑ c ∈ Finset.range p, primeResidueTerm n logR cfg h_vec s t u v p c) =
      coupledPrimeFactor n logR cfg p s t u v := by
  classical
  let hit : Fin n → ℕ := fun i => (p - h_vec i) % p
  have hhit_lt : ∀ i : Fin n, hit i < p := fun i => Nat.mod_lt _ hp_pr.pos
  have hhit_iff : ∀ {c : ℕ}, c < p → ∀ i : Fin n, p ∣ c + h_vec i ↔ c = hit i :=
    fun hc i => hitRes_spec hp_pr.pos (lt_of_le_of_lt (hh_le i) hw₀_lt) hc
  have hhit_inj : Function.Injective hit := by
    intro i₁ i₂ heq
    have hd1 : p ∣ hit i₁ + h_vec i₁ := (hhit_iff (hhit_lt i₁) i₁).mpr rfl
    have hd2 : p ∣ hit i₁ + h_vec i₂ := (hhit_iff (hhit_lt i₁) i₂).mpr heq
    have hh1 : h_vec i₁ < p := lt_of_le_of_lt (hh_le i₁) hw₀_lt
    have hh2 : h_vec i₂ < p := lt_of_le_of_lt (hh_le i₂) hw₀_lt
    have hval_eq : h_vec i₁ = h_vec i₂ := by
      rcases le_total (h_vec i₁) (h_vec i₂) with hle | hle
      · have hsub : (hit i₁ + h_vec i₂) - (hit i₁ + h_vec i₁) = h_vec i₂ - h_vec i₁ := by omega
        have hd : p ∣ h_vec i₂ - h_vec i₁ := hsub ▸ Nat.dvd_sub hd2 hd1
        have h0 : h_vec i₂ - h_vec i₁ = 0 :=
          Nat.eq_zero_of_dvd_of_lt hd (lt_of_le_of_lt (Nat.sub_le _ _) hh2)
        omega
      · have hsub : (hit i₁ + h_vec i₁) - (hit i₁ + h_vec i₂) = h_vec i₁ - h_vec i₂ := by omega
        have hd : p ∣ h_vec i₁ - h_vec i₂ := hsub ▸ Nat.dvd_sub hd1 hd2
        have h0 : h_vec i₁ - h_vec i₂ = 0 :=
          Nat.eq_zero_of_dvd_of_lt hd (lt_of_le_of_lt (Nat.sub_le _ _) hh1)
        omega
    exact hinj hval_eq
  let H : Finset ℕ := Finset.univ.image hit
  have hH_sub : H ⊆ Finset.range p := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (hhit_lt i)
  have hH_card : H.card = n := by
    dsimp [H]
    rw [Finset.card_image_of_injective _ hhit_inj, Finset.card_univ, Fintype.card_fin]
  have hn_le_p : n ≤ p := by
    have := Finset.card_le_card hH_sub
    rwa [hH_card, Finset.card_range] at this
  have hsplit :
      (∑ c ∈ Finset.range p, primeResidueTerm n logR cfg h_vec s t u v p c) =
      (∑ c ∈ (Finset.range p) \ H, primeResidueTerm n logR cfg h_vec s t u v p c) +
        (∑ c ∈ H, primeResidueTerm n logR cfg h_vec s t u v p c) := by
    rw [Finset.sum_sdiff hH_sub]
  rw [hsplit]
  let α : Fin n → ℂ := fun i => (p : ℂ) ^ (-s i / (logR : ℂ))
  let β : Fin n → ℂ := fun i => (p : ℂ) ^ (-t i / (logR : ℂ))
  let U₀ : ℂ := 1 + ∑ i : Fin n, α i / (((p - 1 : ℕ) : ℂ))
  let V₀ : ℂ := 1 + ∑ i : Fin n, β i / (((p - 1 : ℕ) : ℂ))
  let C_hit : Fin n → ℂ := fun i₀ =>
    (1 - α i₀ + ∑ j ∈ Finset.univ.erase i₀, α j / (((p - 1 : ℕ) : ℂ))) *
    (1 - β i₀ + ∑ j ∈ Finset.univ.erase i₀, β j / (((p - 1 : ℕ) : ℂ))) *
    (1 + siteProbePrimeWeight logR (cfg i₀) p (u i₀) (v i₀))
  have hgeneric : ∀ c ∈ (Finset.range p) \ H,
      primeResidueTerm n logR cfg h_vec s t u v p c = U₀ * V₀ := by
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hc_lt, hc_notH⟩
    have hc_not_dvd : ∀ i : Fin n, ¬ (p ∣ c + h_vec i) := by
      intro i hd
      have heq := (hhit_iff (Finset.mem_range.mp hc_lt) i).mp hd
      exact hc_notH (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
    unfold primeResidueTerm
    have hchi_gen : ∀ i : Fin n,
        ((chiPrime p (c + h_vec i) : ℝ) : ℂ) = 1 / (((p - 1 : ℕ) : ℂ)) := by
      intro i
      unfold chiPrime
      rw [ite_eq_right (hc_not_dvd i)]
      push_cast; rfl
    have hprobe_gen :
        (∏ i : Fin n, if p ∣ c + h_vec i then
          1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i) else 1) = 1 :=
      Finset.prod_eq_one (fun i _ => ite_eq_right (hc_not_dvd i))
    simp_rw [hchi_gen, hprobe_gen, mul_one, mul_one_div]
    rfl
  have hhit_eval : ∀ i₀ : Fin n,
      primeResidueTerm n logR cfg h_vec s t u v p (hit i₀) = C_hit i₀ := by
    intro i₀
    unfold primeResidueTerm
    have hd_self : p ∣ hit i₀ + h_vec i₀ := (hhit_iff (hhit_lt i₀) i₀).mpr rfl
    have hd_other : ∀ j ∈ Finset.univ.erase i₀, ¬ (p ∣ hit i₀ + h_vec j) := by
      intro j hj hd
      have heq := hhit_inj ((hhit_iff (hhit_lt i₀) j).mp hd)
      exact (Finset.ne_of_mem_erase hj) heq.symm
    have hsum_α :
        (1 + ∑ i : Fin n, α i * ((chiPrime p (hit i₀ + h_vec i) : ℝ) : ℂ)) =
          1 - α i₀ + ∑ j ∈ Finset.univ.erase i₀, α j / (((p - 1 : ℕ) : ℂ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : ((chiPrime p (hit i₀ + h_vec i₀) : ℝ) : ℂ) = -1 := by
        unfold chiPrime; rw [ite_eq_left hd_self]; push_cast; rfl
      have hrest :
          (∑ j ∈ Finset.univ.erase i₀, α j * ((chiPrime p (hit i₀ + h_vec j) : ℝ) : ℂ)) =
          ∑ j ∈ Finset.univ.erase i₀, α j / (((p - 1 : ℕ) : ℂ)) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        unfold chiPrime
        rw [ite_eq_right (hd_other j hj)]
        push_cast; ring
      rw [h0, hrest]; ring
    have hsum_β :
        (1 + ∑ i : Fin n, β i * ((chiPrime p (hit i₀ + h_vec i) : ℝ) : ℂ)) =
          1 - β i₀ + ∑ j ∈ Finset.univ.erase i₀, β j / (((p - 1 : ℕ) : ℂ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : ((chiPrime p (hit i₀ + h_vec i₀) : ℝ) : ℂ) = -1 := by
        unfold chiPrime; rw [ite_eq_left hd_self]; push_cast; rfl
      have hrest :
          (∑ j ∈ Finset.univ.erase i₀, β j * ((chiPrime p (hit i₀ + h_vec j) : ℝ) : ℂ)) =
          ∑ j ∈ Finset.univ.erase i₀, β j / (((p - 1 : ℕ) : ℂ)) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        unfold chiPrime
        rw [ite_eq_right (hd_other j hj)]
        push_cast; ring
      rw [h0, hrest]; ring
    have hprod_probe :
        (∏ i : Fin n, if p ∣ hit i₀ + h_vec i then
          1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i) else 1) =
        1 + siteProbePrimeWeight logR (cfg i₀) p (u i₀) (v i₀) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ite_eq_left hd_self,
        Finset.prod_eq_one (fun j hj => ite_eq_right (hd_other j hj)), mul_one]
    change (1 + ∑ i : Fin n, α i * ((chiPrime p (hit i₀ + h_vec i) : ℝ) : ℂ)) *
        (1 + ∑ i : Fin n, β i * ((chiPrime p (hit i₀ + h_vec i) : ℝ) : ℂ)) *
        (∏ i : Fin n, if p ∣ hit i₀ + h_vec i then
          1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i) else 1) = C_hit i₀
    rw [hsum_α, hsum_β, hprod_probe]
  have hsum_sdiff :
      (∑ c ∈ (Finset.range p) \ H, primeResidueTerm n logR cfg h_vec s t u v p c) =
        ((p : ℂ) - (n : ℂ)) * (U₀ * V₀) := by
    rw [Finset.sum_congr rfl hgeneric, Finset.sum_const, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hH_sub, Finset.card_range, hH_card, nsmul_eq_mul,
      Nat.cast_sub hn_le_p]
  have hsum_H :
      (∑ c ∈ H, primeResidueTerm n logR cfg h_vec s t u v p c) =
        ∑ i₀ : Fin n, C_hit i₀ := by
    dsimp [H]
    rw [Finset.sum_image (fun i₁ _ i₂ _ h => hhit_inj h)]
    exact Finset.sum_congr rfl (fun i₀ _ => hhit_eval i₀)
  rw [hsum_sdiff, hsum_H]
  unfold coupledPrimeFactor
  dsimp only [α, β, U₀, V₀, C_hit]
  ring

/-- Finite-universe average of the probed atom product modulo `universeModulus W' N`. -/
noncomputable def universeProbedAtomAvg {n : ℕ} (W' N : ℕ) (logR : ℝ)
    (cfg : Fin n → SiteInsertion) (A₁ A₂ : SmoothExpSimplexAtom n)
    (h_vec : Fin n → ℕ) : ℝ :=
  (1 / (universeModulus W' N : ℝ)) *
    ∑ r ∈ Finset.range (universeModulus W' N),
      (∑ u ∈ coupledSmoothSet n W' N,
        A₁.eval (fun i => Real.log (u i : ℝ) / logR) *
          ∏ i : Fin n, chiSqFree (u i) (r + h_vec i)) *
      (∑ v ∈ coupledSmoothSet n W' N,
        A₂.eval (fun i => Real.log (v i : ℝ) / logR) *
          ∏ i : Fin n, chiSqFree (v i) (r + h_vec i)) *
      (∏ i : Fin n, siteProbeVal W' N logR (r + h_vec i) (cfg i))

private lemma integrable_atom_dirichlet_factor {n : ℕ} (W' N : ℕ)
    {logR : ℝ} (hlogR : 0 < logR) (A : SmoothExpSimplexAtom n) (M : Fin n → ℕ) :
    Integrable (fun τ : ℝ =>
      A.bromwichWeight 1 τ * coupledSmoothDirichletSum n W' N logR (A.freq 1 τ) M) ∧
    (((∑ u ∈ coupledSmoothSet n W' N,
        A.eval (fun i => Real.log (u i : ℝ) / logR) *
          ∏ i : Fin n, chiSqFree (u i) (M i) : ℝ) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ τ : ℝ, A.bromwichWeight 1 τ * coupledSmoothDirichletSum n W' N logR (A.freq 1 τ) M := by
  classical
  let g_u : (Fin n → ℕ) → ℝ → ℂ := fun u τ =>
    A.bromwichWeight 1 τ *
      ∏ i : Fin n, (((u i : ℂ) ^ (-A.freq 1 τ i / (logR : ℂ))) * ((chiSqFree (u i) (M i) : ℝ) : ℂ))
  have hgu_int : ∀ u ∈ coupledSmoothSet n W' N, Integrable (g_u u) := by
    intro u hu
    have hu_one : ∀ i : Fin n, 1 ≤ u i :=
      fun i => (mem_smoothSqFreeSet_props ((mem_coupledSmoothSet.mp hu).1 i)).1
    have hcont : Continuous (g_u u) := by
      refine (A.continuous_bromwichWeight zero_lt_one).mul
        (continuous_finsetProd _ (fun i _ => ?_))
      have hexp_eq :
          (fun τ : ℝ => (u i : ℂ) ^ (-A.freq 1 τ i / (logR : ℂ))) =
          (fun τ : ℝ => Complex.exp (-(((Real.log (u i : ℝ) / logR : ℝ) : ℂ)) * A.freq 1 τ i)) := by
        ext τ
        exact (exp_neg_log_div_mul_eq_cpow (hu_one i) hlogR (A.freq 1 τ i)).symm
      have hf_cont : Continuous (fun τ : ℝ => A.freq 1 τ i) := by
        dsimp [SmoothExpSimplexAtom.freq]; fun_prop
      have hc1 : Continuous (fun τ : ℝ => (u i : ℂ) ^ (-A.freq 1 τ i / (logR : ℂ))) := by
        rw [hexp_eq]
        exact Complex.continuous_exp.comp (continuous_const.mul hf_cont)
      exact hc1.mul continuous_const
    let C_u : ℝ := Real.exp A.cutoff * ∏ i : Fin n, |chiSqFree (u i) (M i)|
    refine integrable_of_continuous_le_inv_one_add_sq hcont (C := C_u) (fun τ => ?_)
    dsimp [g_u]
    rw [norm_mul, norm_finset_prod_complex]
    have hbw : ‖A.bromwichWeight 1 τ‖ ≤ Real.exp A.cutoff / (1 + τ ^ 2) := by
      have h500 : ‖A.bromwichWeight 1 τ‖ ≤ Real.exp A.cutoff / (1 + τ ^ 2) ^ 500 := by
        simpa [mul_one] using A.norm_bromwichWeight_le_inv_pow500 le_rfl τ
      have h1 : 1 + τ ^ 2 ≤ (1 + τ ^ 2) ^ 500 := by
        have hge1 : 1 ≤ 1 + τ ^ 2 := by nlinarith [sq_nonneg τ]
        simpa using pow_le_pow_right₀ hge1 (by omega : 1 ≤ 500)
      exact h500.trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) h1)
    have hprod_le :
        (∏ i : Fin n, ‖((u i : ℂ) ^ (-A.freq 1 τ i / (logR : ℂ))) *
            ((chiSqFree (u i) (M i) : ℝ) : ℂ)‖) ≤
        ∏ i : Fin n, |chiSqFree (u i) (M i)| := by
      refine prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hc1 : ‖(u i : ℂ) ^ (-A.freq 1 τ i / (logR : ℂ))‖ ≤ 1 :=
        norm_cpow_neg_div_logR_le_one (hu_one i) hlogR (le_trans zero_le_one (A.le_freq_re 1 τ i))
      exact (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)).trans_eq (one_mul _)
    calc ‖A.bromwichWeight 1 τ‖ * _
        ≤ (Real.exp A.cutoff / (1 + τ ^ 2)) * (∏ i : Fin n, |chiSqFree (u i) (M i)|) :=
          mul_le_mul hbw hprod_le (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = C_u / (1 + τ ^ 2) := by dsimp [C_u]; ring
  have hsum_eq_fn :
      (fun τ : ℝ => A.bromwichWeight 1 τ * coupledSmoothDirichletSum n W' N logR (A.freq 1 τ) M) =
      (fun τ : ℝ => ∑ u ∈ coupledSmoothSet n W' N, g_u u τ) := by
    ext τ
    unfold coupledSmoothDirichletSum coupledPrimeDirichletSum
    change A.bromwichWeight 1 τ *
        (∑ u ∈ coupledSmoothSet n W' N,
          ∏ i : Fin n, (((u i : ℂ) ^ (-A.freq 1 τ i / (logR : ℂ))) *
            ((chiSqFree (u i) (M i) : ℝ) : ℂ))) = _
    rw [Finset.mul_sum]
  refine ⟨hsum_eq_fn ▸ integrable_finsetSum _ hgu_int, ?_⟩
  rw [hsum_eq_fn, integral_finsetSum _ hgu_int, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hu_one : ∀ i : Fin n, 1 ≤ u i :=
    fun i => (mem_smoothSqFreeSet_props ((mem_coupledSmoothSet.mp hu).1 i)).1
  have hgu_rw :
      (fun τ : ℝ => g_u u τ) =
      (fun τ : ℝ =>
        (A.bromwichWeight 1 τ *
          ∏ i : Fin n, Complex.exp (-(((Real.log (u i : ℝ) / logR : ℝ) : ℂ)) * A.freq 1 τ i)) *
        (∏ i : Fin n, ((chiSqFree (u i) (M i) : ℝ) : ℂ))) := by
    ext τ
    dsimp [g_u]
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    congr 2
    exact Finset.prod_congr rfl (fun i _ =>
      (exp_neg_log_div_mul_eq_cpow (hu_one i) hlogR (A.freq 1 τ i)).symm)
  rw [hgu_rw, integral_mul_const, ← mul_assoc,
    A.bromwich_eval zero_lt_one (fun i => Real.log (u i : ℝ) / logR),
    Complex.ofReal_mul, Complex.ofReal_prod]

private lemma isFreqBounded_probePrimeProd {n : ℕ} (W' N : ℕ)
    {logR : ℝ} (hlogR : 0 < logR) (cfg : Fin n → SiteInsertion) (M : Fin n → ℕ) :
    IsFreqBounded n (fun u v =>
      ∏ i : Fin n, ∏ p ∈ (primeUniverse W' N).filter (fun p => p ∣ M i),
        (1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i))) := by
  classical
  refine ⟨?_, (4 : ℝ) ^ (n * (primeUniverse W' N).card), by positivity, fun u v huv => ?_⟩
  · have hcont_i : ∀ i : Fin n,
        Continuous (fun q : (Fin n → ℂ) × (Fin n → ℂ) =>
          ∏ p ∈ (primeUniverse W' N).filter (fun p => p ∣ M i),
            (1 + siteProbePrimeWeight logR (cfg i) p (q.1 i) (q.2 i))) := by
      intro i
      refine continuous_finsetProd _ (fun p hp => ?_)
      have hp1 : 1 ≤ p := (mem_primeUniverse.mp (Finset.mem_filter.mp hp).1).1.1
      have harg : Continuous (fun q : (Fin n → ℂ) × (Fin n → ℂ) => (q.1 i, q.2 i)) :=
        ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
      exact continuous_const.add ((continuous_siteProbePrimeWeight_uv hlogR (cfg i) hp1).comp harg)
    exact continuous_finsetProd _ (fun i _ => hcont_i i)
  · rw [norm_finset_prod_complex]
    have hconst : (∏ _i : Fin n, (4 : ℝ) ^ (primeUniverse W' N).card) =
        (4 : ℝ) ^ (n * (primeUniverse W' N).card) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [← hconst]
    refine prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    rw [norm_finset_prod_complex]
    have hsub_card : ((primeUniverse W' N).filter (fun p => p ∣ M i)).card ≤
        (primeUniverse W' N).card := Finset.card_filter_le _ _
    calc (∏ p ∈ (primeUniverse W' N).filter (fun p => p ∣ M i),
            ‖1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i)‖)
        ≤ ∏ _p ∈ (primeUniverse W' N).filter (fun p => p ∣ M i), (4 : ℝ) := by
          refine prod_le_prod_finset _ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
          have hp1 : 1 ≤ p := (mem_primeUniverse.mp (Finset.mem_filter.mp hp).1).1.1
          have hZu : ‖(p : ℂ) ^ (-u i / (logR : ℂ))‖ ≤ 1 :=
            norm_cpow_neg_div_logR_le_one hp1 hlogR (by linarith [(huv i).1])
          have hZv : ‖(p : ℂ) ^ (-v i / (logR : ℂ))‖ ≤ 1 :=
            norm_cpow_neg_div_logR_le_one hp1 hlogR (by linarith [(huv i).2])
          have hW3 : ‖siteProbePrimeWeight logR (cfg i) p (u i) (v i)‖ ≤ 3 := by
            cases cfg i with
            | none => dsimp [siteProbePrimeWeight]; simp
            | one _ => dsimp [siteProbePrimeWeight]; rw [norm_neg]; linarith
            | two _ _ =>
              dsimp [siteProbePrimeWeight]
              let Zu : ℂ := (p : ℂ) ^ (-u i / (logR : ℂ))
              let Zv : ℂ := (p : ℂ) ^ (-v i / (logR : ℂ))
              have ht1 := (norm_add_le (-Zu - Zv) (Zu * Zv)).trans
                (add_le_add (norm_sub_le (-Zu) Zv) (norm_mul Zu Zv).le)
              rw [norm_neg] at ht1
              have hmul : ‖Zu‖ * ‖Zv‖ ≤ 1 := by nlinarith [norm_nonneg Zu, norm_nonneg Zv]
              linarith
          exact (norm_add_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
      _ = (4 : ℝ) ^ ((primeUniverse W' N).filter (fun p => p ∣ M i)).card := by simp
      _ ≤ (4 : ℝ) ^ (primeUniverse W' N).card := pow_le_pow_right₀ (by norm_num) hsub_card

set_option maxHeartbeats 400000 in
/-- **Exact CRT-Bromwich Representation of `universeProbedAtomAvg`**:
Averaging the smooth-atom pair `(A₁, A₂)` and site probe configuration `cfg` modulo
`universeModulus W' N` equals the double Bromwich contour integral of `coupledPrimeProd`. -/
theorem universeProbedAtomAvg_eq_bromwich {n W' N w₀ : ℕ}
    (hW'_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W')
    {h_vec : Fin n → ℕ} (hinj : Function.Injective h_vec)
    (hh_le : ∀ i : Fin n, h_vec i ≤ w₀)
    {logR : ℝ} (hlogR : 0 < logR)
    (cfg : Fin n → SiteInsertion) (A₁ A₂ : SmoothExpSimplexAtom n) :
    (((universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec : ℝ) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 *
        ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
          (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
            multiSiteFreqApply n cfg (fun u v =>
              coupledPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) := by
  classical
  unfold universeProbedAtomAvg
  let P : ℕ := universeModulus W' N
  let g₁ : ℕ → ℝ → ℂ := fun r τ₁ =>
    A₁.bromwichWeight 1 τ₁ *
      coupledSmoothDirichletSum n W' N logR (A₁.freq 1 τ₁) (fun i => r + h_vec i)
  let g₂ : ℕ → ℝ → ℂ := fun r τ₂ =>
    A₂.bromwichWeight 1 τ₂ *
      coupledSmoothDirichletSum n W' N logR (A₂.freq 1 τ₂) (fun i => r + h_vec i)
  let C_r : ℕ → ℂ := fun r =>
    (((∏ i : Fin n, siteProbeVal W' N logR (r + h_vec i) (cfg i) : ℝ) : ℂ))
  have hg₁ : ∀ r : ℕ, Integrable (g₁ r) ∧
      (((∑ u ∈ coupledSmoothSet n W' N,
          A₁.eval (fun i => Real.log (u i : ℝ) / logR) *
            ∏ i : Fin n, chiSqFree (u i) (r + h_vec i) : ℝ) : ℂ)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ₁ : ℝ, g₁ r τ₁ :=
    fun r => integrable_atom_dirichlet_factor W' N hlogR A₁ (fun i => r + h_vec i)
  have hg₂ : ∀ r : ℕ, Integrable (g₂ r) ∧
      (((∑ v ∈ coupledSmoothSet n W' N,
          A₂.eval (fun i => Real.log (v i : ℝ) / logR) *
            ∏ i : Fin n, chiSqFree (v i) (r + h_vec i) : ℝ) : ℂ)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ₂ : ℝ, g₂ r τ₂ :=
    fun r => integrable_atom_dirichlet_factor W' N hlogR A₂ (fun i => r + h_vec i)
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  have hterm_rw : ∀ r ∈ Finset.range P,
      ((((∑ u ∈ coupledSmoothSet n W' N,
            A₁.eval (fun i => Real.log (u i : ℝ) / logR) *
              ∏ i : Fin n, chiSqFree (u i) (r + h_vec i)) *
          (∑ v ∈ coupledSmoothSet n W' N,
            A₂.eval (fun i => Real.log (v i : ℝ) / logR) *
              ∏ i : Fin n, chiSqFree (v i) (r + h_vec i)) *
          (∏ i : Fin n, siteProbeVal W' N logR (r + h_vec i) (cfg i)) : ℝ) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 *
        ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, (g₁ r τ₁ * g₂ r τ₂) * C_r r := by
    intro r _
    rw [Complex.ofReal_mul, Complex.ofReal_mul, (hg₁ r).2, (hg₂ r).2]
    change (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ₁ : ℝ, g₁ r τ₁) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ τ₂ : ℝ, g₂ r τ₂) * C_r r = _
    have hpull1 :
        (∫ τ₁ : ℝ, ∫ τ₂ : ℝ, (g₁ r τ₁ * g₂ r τ₂) * C_r r) =
        (∫ τ₁ : ℝ, g₁ r τ₁) * (∫ τ₂ : ℝ, g₂ r τ₂) * C_r r := by
      have hinner : ∀ τ₁ : ℝ,
          (∫ τ₂ : ℝ, (g₁ r τ₁ * g₂ r τ₂) * C_r r) =
            g₁ r τ₁ * ((∫ τ₂ : ℝ, g₂ r τ₂) * C_r r) := by
        intro τ₁
        have hrw : (fun τ₂ : ℝ => (g₁ r τ₁ * g₂ r τ₂) * C_r r) =
            (fun τ₂ : ℝ => g₁ r τ₁ * (g₂ r τ₂ * C_r r)) := by ext τ₂; ring
        rw [hrw, integral_const_mul, integral_mul_const]
      simp_rw [hinner]
      rw [integral_mul_const]
      ring
    rw [hpull1]
    ring
  rw [Finset.sum_congr rfl hterm_rw, ← Finset.mul_sum, ← mul_assoc,
    mul_comm (((1 / (P : ℝ) : ℝ) : ℂ)) (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2), mul_assoc]
  congr 1
  -- Pull `(1 / P) * ∑_{r ∈ range P}` inside `∫ τ₁ : ℝ` and then inside `∫ τ₂ : ℝ`
  have houter_int : ∀ r ∈ Finset.range P,
      Integrable (fun τ₁ : ℝ => ∫ τ₂ : ℝ, (g₁ r τ₁ * g₂ r τ₂) * C_r r) := by
    intro r _
    have hrw : (fun τ₁ : ℝ => ∫ τ₂ : ℝ, (g₁ r τ₁ * g₂ r τ₂) * C_r r) =
        (fun τ₁ : ℝ => g₁ r τ₁ * ((∫ τ₂ : ℝ, g₂ r τ₂) * C_r r)) := by
      ext τ₁
      have h1 : (fun τ₂ : ℝ => (g₁ r τ₁ * g₂ r τ₂) * C_r r) =
          (fun τ₂ : ℝ => g₁ r τ₁ * (g₂ r τ₂ * C_r r)) := by ext τ₂; ring
      rw [h1, integral_const_mul, integral_mul_const]
    rw [hrw]
    exact (hg₁ r).1.mul_const _
  rw [← integral_finsetSum _ houter_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ₁ => ?_)
  dsimp only
  have hinner_int : ∀ r ∈ Finset.range P,
      Integrable (fun τ₂ : ℝ => (g₁ r τ₁ * g₂ r τ₂) * C_r r) := by
    intro r _
    have hrw : (fun τ₂ : ℝ => (g₁ r τ₁ * g₂ r τ₂) * C_r r) =
        (fun τ₂ : ℝ => g₁ r τ₁ * (g₂ r τ₂ * C_r r)) := by ext τ₂; ring
    rw [hrw]
    exact ((hg₂ r).1.mul_const _).const_mul _
  rw [← integral_finsetSum _ hinner_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ₂ => ?_)
  dsimp only
  -- Factor `A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂` out of the `r`-average
  let D_r : ℕ → ℂ := fun r =>
    coupledSmoothDirichletSum n W' N logR (A₁.freq 1 τ₁) (fun i => r + h_vec i) *
      coupledSmoothDirichletSum n W' N logR (A₂.freq 1 τ₂) (fun i => r + h_vec i)
  have hbw_pull :
      (((1 / (P : ℝ) : ℝ) : ℂ) * ∑ r ∈ Finset.range P, (g₁ r τ₁ * g₂ r τ₂) * C_r r) =
      (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
        ((1 / ((P : ℕ) : ℂ)) * ∑ r ∈ Finset.range P, D_r r * C_r r) := by
    have hp_cast : (((1 / (P : ℝ) : ℝ) : ℂ)) = 1 / ((P : ℕ) : ℂ) := by push_cast; rfl
    rw [hp_cast, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    dsimp only [g₁, g₂, D_r]
    ring
  rw [hbw_pull]
  congr 1
  -- Pull `(1 / P) * ∑ r ∈ range P` inside `multiSiteFreqApply n cfg`
  let Ψ_probe : ℕ → (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun r u v =>
    ∏ i : Fin n, ∏ p ∈ (primeUniverse W' N).filter (fun p => p ∣ r + h_vec i),
      (1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i))
  have hΨ_fb : ∀ r ∈ Finset.range P,
      IsFreqBounded n (fun u v => D_r r * Ψ_probe r u v) := fun r _ =>
    IsFreqBounded.const_mul (D_r r)
      (isFreqBounded_probePrimeProd W' N hlogR cfg (fun i => r + h_vec i))
  have hDr_Cr : ∀ r ∈ Finset.range P,
      D_r r * C_r r = multiSiteFreqApply n cfg (fun u v => D_r r * Ψ_probe r u v) := by
    intro r _
    dsimp [C_r]
    rw [ofReal_prod_siteProbeVal_eq_multiSiteFreqApply W' N hlogR cfg (fun i => r + h_vec i),
      ← multiSiteFreqApply_const_mul]
  rw [Finset.sum_congr rfl hDr_Cr,
    ← multiSiteFreqApply_finset_sum cfg (Finset.range P) (fun r u v => D_r r * Ψ_probe r u v) hΨ_fb,
    ← multiSiteFreqApply_const_mul]
  -- Pointwise inside `multiSiteFreqApply`, evaluate the CRT average!
  have hfn_eq :
      (fun u v : Fin n → ℂ =>
        (1 / ((P : ℕ) : ℂ)) * ∑ r ∈ Finset.range P, D_r r * Ψ_probe r u v) =
      (fun u v : Fin n → ℂ =>
        coupledPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) := by
    ext u v
    have hper_r : ∀ r : ℕ,
        D_r r * Ψ_probe r u v =
          ∏ p ∈ primeUniverse W' N,
            primeResidueTerm n logR cfg h_vec (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v p r := by
      intro r
      dsimp [D_r, Ψ_probe]
      rw [coupledSmoothDirichletSum_eq_prod n W' N hlogR (A₁.freq 1 τ₁) (fun i => r + h_vec i),
        coupledSmoothDirichletSum_eq_prod n W' N hlogR (A₂.freq 1 τ₂) (fun i => r + h_vec i)]
      have hprobe_swap :
          (∏ i : Fin n, ∏ p ∈ (primeUniverse W' N).filter (fun p => p ∣ r + h_vec i),
            (1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i))) =
          ∏ p ∈ primeUniverse W' N, ∏ i : Fin n,
            (if p ∣ r + h_vec i then 1 + siteProbePrimeWeight logR (cfg i) p (u i) (v i) else 1) := by
        simp_rw [Finset.prod_filter]
        exact Finset.prod_comm
      rw [hprobe_swap, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rfl
    simp_rw [hper_r]
    dsimp [P, universeModulus]
    rw [crt_avg_prod_primes (fun _ hp => (mem_primeUniverse.mp hp).2.1)
      (fun p r => primeResidueTerm n logR cfg h_vec (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v p r)
      (fun p _ r => primeResidueTerm_periodic n logR cfg h_vec (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v p r)]
    unfold coupledPrimeProd
    refine Finset.prod_congr rfl (fun p hp => ?_)
    exact primeResidueTerm_avg_eq_coupledPrimeFactor
      (mem_primeUniverse.mp hp).2.1
      (gt_wheel_of_mem_primeUniverse hW'_wheel hp)
      hinj hh_le logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v
  rw [hfn_eq]


/-! ## Section 3: `O_n(1 / w₀)` Perturbation Against `jointPrimeProd` & Final Asymptotics -/

lemma continuous_coupledPrimeProd_param {α : Type*} [TopologicalSpace α]
    (n W N : ℕ) {logR : ℝ} (hlogR : 0 < logR) (cfg : Fin n → SiteInsertion)
    {s t u v : α → Fin n → ℂ}
    (hs : ∀ i : Fin n, Continuous (fun a => s a i))
    (ht : ∀ i : Fin n, Continuous (fun a => t a i))
    (hu : ∀ i : Fin n, Continuous (fun a => u a i))
    (hv : ∀ i : Fin n, Continuous (fun a => v a i)) :
    Continuous (fun a => coupledPrimeProd n W N logR cfg (s a) (t a) (u a) (v a)) := by
  unfold coupledPrimeProd
  refine continuous_finsetProd _ (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_primeUniverse.mp hp).1.1
  have hcp_s : ∀ i : Fin n, Continuous (fun a => (p : ℂ) ^ (-s a i / (logR : ℂ))) := by
    intro i
    have hrw : (fun a => (p : ℂ) ^ (-s a i / (logR : ℂ))) =
        (fun a => Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * s a i)) := by
      ext a; exact (exp_neg_log_div_mul_eq_cpow hp1 hlogR (s a i)).symm
    rw [hrw]
    exact Complex.continuous_exp.comp (continuous_const.mul (hs i))
  have hcp_t : ∀ i : Fin n, Continuous (fun a => (p : ℂ) ^ (-t a i / (logR : ℂ))) := by
    intro i
    have hrw : (fun a => (p : ℂ) ^ (-t a i / (logR : ℂ))) =
        (fun a => Complex.exp (-(((Real.log (p : ℝ) / logR : ℝ) : ℂ)) * t a i)) := by
      ext a; exact (exp_neg_log_div_mul_eq_cpow hp1 hlogR (t a i)).symm
    rw [hrw]
    exact Complex.continuous_exp.comp (continuous_const.mul (ht i))
  have hW_cont : ∀ i : Fin n,
      Continuous (fun a => siteProbePrimeWeight logR (cfg i) p (u a i) (v a i)) :=
    fun i => (continuous_siteProbePrimeWeight_uv hlogR (cfg i) hp1).comp
      ((hu i).prodMk (hv i))
  unfold coupledPrimeFactor
  have hU₀ : Continuous (fun a =>
      (1 : ℂ) + ∑ i : Fin n, ((p : ℂ) ^ (-s a i / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))) :=
    continuous_const.add (continuous_finsetSum _ (fun i _ => (hcp_s i).div_const _))
  have hV₀ : Continuous (fun a =>
      (1 : ℂ) + ∑ i : Fin n, ((p : ℂ) ^ (-t a i / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))) :=
    continuous_const.add (continuous_finsetSum _ (fun i _ => (hcp_t i).div_const _))
  have hChit : ∀ i₀ : Fin n, Continuous (fun a =>
      ((1 : ℂ) - (p : ℂ) ^ (-s a i₀ / (logR : ℂ)) +
        ∑ j ∈ Finset.univ.erase i₀, ((p : ℂ) ^ (-s a j / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))) *
      ((1 : ℂ) - (p : ℂ) ^ (-t a i₀ / (logR : ℂ)) +
        ∑ j ∈ Finset.univ.erase i₀, ((p : ℂ) ^ (-t a j / (logR : ℂ))) / (((p - 1 : ℕ) : ℂ))) *
      (1 + siteProbePrimeWeight logR (cfg i₀) p (u a i₀) (v a i₀))) := by
    intro i₀
    refine (((continuous_const.sub (hcp_s i₀)).add
        (continuous_finsetSum _ (fun j _ => (hcp_s j).div_const _))).mul
      ((continuous_const.sub (hcp_t i₀)).add
        (continuous_finsetSum _ (fun j _ => (hcp_t j).div_const _)))).mul
      (continuous_const.add (hW_cont i₀))
  exact (continuous_const.mul (hU₀.mul hV₀)).add
    (continuous_const.mul (continuous_finsetSum _ (fun i₀ _ => hChit i₀)))

private lemma coupled_hit_diff_alg (x₀ y₀ Sx Sy Px₀ Py₀ w : ℂ) :
    ((1 - x₀ + Sx) * (1 - y₀ + Sy) * (1 + w)) -
      ((1 - x₀) * (1 - y₀) * (1 + w) * (Px₀ * Py₀)) =
    (((1 - x₀ + Sx) * (Sy - (1 - y₀) * (Py₀ - 1))) +
      ((Sx - (1 - x₀) * (Px₀ - 1)) * ((1 - y₀) * Py₀))) * (1 + w) := by
  ring

set_option maxHeartbeats 400000 in
private lemma coupled_prime_single_step {n p : ℕ}
    (hp_ge : 15000 * (n + 1) ^ 2 < p)
    {logR : ℝ} (hlogR : 0 < logR) (cfg : Fin n → SiteInsertion)
    {s t u v : Fin n → ℂ}
    (hs : ∀ i : Fin n, 1 ≤ (s i).re) (ht : ∀ i : Fin n, 1 ≤ (t i).re)
    (hu : ∀ i : Fin n, 1 ≤ (u i).re) (hv : ∀ i : Fin n, 1 ≤ (v i).re) :
    (∏ i : Fin n, oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)) ≠ 0 ∧
      ‖coupledPrimeFactor n logR cfg p s t u v /
        (∏ i : Fin n, oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)) - 1‖ ≤
        (7500 * ((n : ℝ) + 1) ^ 2) / (p : ℝ) ^ 2 := by
  classical
  have hp10 : 10 ≤ p := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    omega
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpm1_ge_half : (p : ℝ) / 2 ≤ (((p - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
    have : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
    linarith
  have hpm1_pos : (0 : ℝ) < (((p - 1 : ℕ) : ℝ)) := by linarith
  have hinv_pm1_le : (1 : ℝ) / (((p - 1 : ℕ) : ℝ)) ≤ 2 / (p : ℝ) := by
    rw [div_le_div_iff₀ hpm1_pos hp_pos_r]; linarith
  have hp_cast15 : (15000 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge.le
  let X : Fin n → ℂ := fun i => (p : ℂ) ^ (-s i / (logR : ℂ))
  let Y : Fin n → ℂ := fun i => (p : ℂ) ^ (-t i / (logR : ℂ))
  let Wp : Fin n → ℂ := fun i => siteProbePrimeWeight logR (cfg i) p (u i) (v i)
  let q : ℂ := (((p - 1 : ℕ) : ℂ))
  let A : Fin n → ℂ := fun i => (1 + X i / q) * (1 + Y i / q)
  let B : Fin n → ℂ := fun i => (1 - X i) * (1 - Y i) * (1 + Wp i)
  let L : Fin n → ℂ := fun i => oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)
  have hX1 : ∀ i : Fin n, ‖X i‖ ≤ 1 :=
    fun i => norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hs i))
  have hY1 : ∀ i : Fin n, ‖Y i‖ ≤ 1 :=
    fun i => norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (ht i))
  have hW3 : ∀ i : Fin n, ‖Wp i‖ ≤ 3 := by
    intro i
    have hZu : ‖(p : ℂ) ^ (-u i / (logR : ℂ))‖ ≤ 1 :=
      norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hu i))
    have hZv : ‖(p : ℂ) ^ (-v i / (logR : ℂ))‖ ≤ 1 :=
      norm_cpow_neg_div_logR_le_one hp1 hlogR (le_trans zero_le_one (hv i))
    cases hci : cfg i with
    | none => dsimp [Wp, siteProbePrimeWeight]; rw [hci]; simp
    | one _ => dsimp [Wp, siteProbePrimeWeight]; rw [hci, norm_neg]; linarith
    | two _ _ =>
      dsimp [Wp, siteProbePrimeWeight]; rw [hci]
      let Zu : ℂ := (p : ℂ) ^ (-u i / (logR : ℂ))
      let Zv : ℂ := (p : ℂ) ^ (-v i / (logR : ℂ))
      have ht1 := (norm_add_le (-Zu - Zv) (Zu * Zv)).trans
        (add_le_add (norm_sub_le (-Zu) Zv) (norm_mul Zu Zv).le)
      rw [norm_neg] at ht1
      have hmul : ‖Zu‖ * ‖Zv‖ ≤ 1 := by nlinarith [norm_nonneg Zu, norm_nonneg Zv]
      linarith
  have hXq : ∀ i : Fin n, ‖X i / q‖ ≤ 2 / (p : ℝ) := fun i => by
    dsimp [q]; rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (hX1 i) hpm1_pos.le).trans hinv_pm1_le
  have hYq : ∀ i : Fin n, ‖Y i / q‖ ≤ 2 / (p : ℝ) := fun i => by
    dsimp [q]; rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (hY1 i) hpm1_pos.le).trans hinv_pm1_le
  -- Step A: `‖∏ i, L i‖ ≥ 1 / 4`
  have ha_le : ∀ i : Fin n, ‖A i - 1‖ ≤ 5 / (p : ℝ) := by
    intro i
    have halg : A i - 1 = X i / q + Y i / q + (X i / q) * (Y i / q) := by dsimp [A]; ring
    rw [halg]
    have h12 := (norm_add_le (X i / q + Y i / q) ((X i / q) * (Y i / q))).trans
      (add_le_add (norm_add_le (X i / q) (Y i / q)) (norm_mul _ _).le)
    have h2p_le : 2 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos_r (by norm_num)]
      have : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
      linarith
    have hmul_q : ‖X i / q‖ * ‖Y i / q‖ ≤ 1 / (p : ℝ) := by
      calc ‖X i / q‖ * ‖Y i / q‖ ≤ (1 / 2) * (2 / (p : ℝ)) :=
            mul_le_mul (le_trans (hXq i) h2p_le) (hYq i) (norm_nonneg _) (by norm_num)
        _ = 1 / (p : ℝ) := by ring
    calc ‖X i / q + Y i / q + (X i / q) * (Y i / q)‖
        ≤ 2 / (p : ℝ) + 2 / (p : ℝ) + 1 / (p : ℝ) :=
          h12.trans (add_le_add (add_le_add (hXq i) (hYq i)) hmul_q)
      _ = 5 / (p : ℝ) := by ring
  have hsum_5p : (∑ _i : Fin n, (5 / (p : ℝ))) ≤ 1 / 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_le_iff₀ hp_pos_r]
    have : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hprod_A_ge : (1 / 2 : ℝ) ≤ ‖∏ i : Fin n, A i‖ := by
    have hrw : (∏ i : Fin n, A i) = ∏ i : Fin n, (1 + (A i - 1)) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    rw [hrw]
    exact norm_prod_one_add_ge_half Finset.univ (fun i => A i - 1) (fun _ => 5 / (p : ℝ))
      (fun i _ => ha_le i) (fun _ _ => by positivity) hsum_5p
  have hA_bounds : ∀ i : Fin n, (1 / 2 : ℝ) ≤ ‖A i‖ ∧ ‖A i‖ ≤ 3 := by
    intro i
    have h5p_le : 5 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos_r (by norm_num)]
      have : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
      linarith
    have hlo : 1 - ‖A i - 1‖ ≤ ‖A i‖ := by
      have h := norm_sub_le (A i) (A i - 1)
      rw [sub_sub_cancel, norm_one] at h; linarith
    have hhi : ‖A i‖ ≤ 1 + ‖A i - 1‖ := by
      have h := norm_add_le (1 : ℂ) (A i - 1)
      rw [add_sub_cancel, norm_one] at h; linarith
    exact ⟨by linarith [ha_le i], by linarith [ha_le i]⟩
  have hA_ne : ∀ i : Fin n, A i ≠ 0 := fun i h0 => by
    have := (hA_bounds i).1; rw [h0, norm_zero] at this; norm_num at this
  let d : Fin n → ℂ := fun i => (L i - A i) / A i
  have hd_le : ∀ i : Fin n, ‖d i‖ ≤ 38 / (p : ℝ) := by
    intro i
    have hLA : L i - A i = (B i - A i) / (p : ℂ) :=
      (oneSite_linearization_alg hp2 (X i) (Y i) (Wp i)).symm
    dsimp only [d]
    rw [hLA, div_div, norm_div, norm_mul, Complex.norm_natCast]
    have hB_le : ‖B i‖ ≤ 16 := by
      dsimp [B]; rw [norm_mul, norm_mul]
      have h1 : ‖1 - X i‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hX1 i])
      have h2 : ‖1 - Y i‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hY1 i])
      have h3 : ‖1 + Wp i‖ ≤ 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [hW3 i])
      have h12 : ‖1 - X i‖ * ‖1 - Y i‖ ≤ 4 := by nlinarith [norm_nonneg (1 - X i), norm_nonneg (1 - Y i)]
      nlinarith [norm_nonneg (1 + Wp i)]
    have hBA : ‖B i - A i‖ ≤ 19 := (norm_sub_le _ _).trans (by linarith [(hA_bounds i).2, hB_le])
    have hden_ge : (p : ℝ) * (1 / 2) ≤ (p : ℝ) * ‖A i‖ :=
      mul_le_mul_of_nonneg_left (hA_bounds i).1 hp_pos_r.le
    calc ‖B i - A i‖ / ((p : ℝ) * ‖A i‖)
        ≤ 19 / ((p : ℝ) * (1 / 2)) :=
          (div_le_div_of_nonneg_right hBA (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge)
      _ = 38 / (p : ℝ) := by ring
  have hsum_38p : (∑ _i : Fin n, (38 / (p : ℝ))) ≤ 1 / 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_le_iff₀ hp_pos_r]
    have : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hprod_d_ge : (1 / 2 : ℝ) ≤ ‖∏ i : Fin n, (1 + d i)‖ :=
    norm_prod_one_add_ge_half Finset.univ d (fun _ => 38 / (p : ℝ))
      (fun i _ => hd_le i) (fun _ _ => by positivity) hsum_38p
  have hprod_d_ne : (∏ i : Fin n, (1 + d i)) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hprod_d_ge; norm_num at hprod_d_ge
  have hprod_L_eq : (∏ i : Fin n, L i) = (∏ i : Fin n, A i) * (∏ i : Fin n, (1 + d i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by dsimp only [d]; field_simp [hA_ne i]; ring)
  have hprod_L_ge : (1 / 4 : ℝ) ≤ ‖∏ i : Fin n, L i‖ := by
    rw [hprod_L_eq, norm_mul]; nlinarith [hprod_A_ge, hprod_d_ge]
  have hprod_L_ne : (∏ i : Fin n, L i) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hprod_L_ge; norm_num at hprod_L_ge
  -- Step B: Bound `‖coupledPrimeFactor - jointPrimeFactor‖ ≤ 272 * n^2 / p^2`
  have hsum_2p : (∑ _i : Fin n, (2 / (p : ℝ))) ≤ 1 / 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_le_iff₀ hp_pos_r]
    have : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  let Px : ℂ := ∏ i : Fin n, (1 + X i / q)
  let Py : ℂ := ∏ i : Fin n, (1 + Y i / q)
  let Lx : ℂ := 1 + ∑ i : Fin n, X i / q
  let Ly : ℂ := 1 + ∑ i : Fin n, Y i / q
  have hPx_Lx : ‖Px - Lx‖ ≤ (8 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    have h := norm_prod_one_add_sub_linear_le Finset.univ (fun i => X i / q) (fun _ => 2 / (p : ℝ))
      (fun i _ => hXq i) (fun _ _ => by positivity) (by linarith)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.trans_eq (by ring)
  have hPy_Ly : ‖Py - Ly‖ ≤ (8 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    have h := norm_prod_one_add_sub_linear_le Finset.univ (fun i => Y i / q) (fun _ => 2 / (p : ℝ))
      (fun i _ => hYq i) (fun _ _ => by positivity) (by linarith)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.trans_eq (by ring)
  have hLx_le2 : ‖Lx‖ ≤ 2 := by
    have h1 : ‖∑ i : Fin n, X i / q‖ ≤ ∑ _i : Fin n, (2 / (p : ℝ)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hXq i))
    exact (norm_add_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have hPy_le2 : ‖Py‖ ≤ 2 := by
    have h1 := norm_prod_one_add_sub_one_le Finset.univ (fun i => Y i / q) (fun _ => 2 / (p : ℝ))
      (fun i _ => hYq i) (fun _ _ => by positivity) (by linarith)
    have h2 : ‖Py‖ - 1 ≤ ‖Py - 1‖ := by
      have := norm_add_le (1 : ℂ) (Py - 1); rw [add_sub_cancel, norm_one] at this; linarith
    linarith
  have hgen_diff : ‖Lx * Ly - Px * Py‖ ≤ (32 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    have halg : Lx * Ly - Px * Py = Lx * (Ly - Py) + (Lx - Px) * Py := by ring
    rw [halg]
    have h1 := (norm_add_le (Lx * (Ly - Py)) ((Lx - Px) * Py)).trans
      (add_le_add (norm_mul Lx (Ly - Py)).le (norm_mul (Lx - Px) Py).le)
    rw [norm_sub_rev Ly Py, norm_sub_rev Lx Px] at h1
    calc ‖Lx * (Ly - Py) + (Lx - Px) * Py‖
        ≤ 2 * ((8 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2) + ((8 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2) * 2 :=
          h1.trans (add_le_add
            (mul_le_mul hLx_le2 hPy_Ly (norm_nonneg _) (by norm_num))
            (mul_le_mul hPx_Lx hPy_le2 (norm_nonneg _) (by positivity)))
      _ = (32 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by ring
  have hpn_div_le1 : ‖((p : ℂ) - (n : ℂ)) / (p : ℂ)‖ ≤ 1 := by
    have hn_le_p : n ≤ p := by
      have : n ≤ 15000 * (n + 1) ^ 2 := by
        have : n ≤ (n + 1) ^ 2 := by nlinarith
        omega
      omega
    have hcast : ((p : ℂ) - (n : ℂ)) / (p : ℂ) = ((((p - n : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
      rw [Nat.cast_sub hn_le_p]; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one hp_pos_r]
    exact_mod_cast Nat.sub_le p n
  have hhit_per : ∀ i₀ : Fin n,
      ‖((1 - X i₀ + ∑ j ∈ Finset.univ.erase i₀, X j / q) *
          (1 - Y i₀ + ∑ j ∈ Finset.univ.erase i₀, Y j / q) * (1 + Wp i₀)) -
        ((1 - X i₀) * (1 - Y i₀) * (1 + Wp i₀) *
          (∏ j ∈ Finset.univ.erase i₀, A j))‖ ≤ (240 * (n : ℝ)) / (p : ℝ) := by
    intro i₀
    let S₀ := Finset.univ.erase i₀
    let Sx : ℂ := ∑ j ∈ S₀, X j / q
    let Sy : ℂ := ∑ j ∈ S₀, Y j / q
    let Px₀ : ℂ := ∏ j ∈ S₀, (1 + X j / q)
    let Py₀ : ℂ := ∏ j ∈ S₀, (1 + Y j / q)
    have hsum_S0 : (∑ _j ∈ S₀, (2 / (p : ℝ))) ≤ 1 / 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => by positivity)).trans hsum_2p
    have hcard_S0 : (S₀.card : ℝ) ≤ (n : ℝ) := by
      have := Finset.card_le_card (Finset.erase_subset i₀ (Finset.univ : Finset (Fin n)))
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hPx0_1 : ‖Px₀ - 1‖ ≤ (4 * (n : ℝ)) / (p : ℝ) := by
      have h := norm_prod_one_add_sub_one_le S₀ (fun j => X j / q) (fun _ => 2 / (p : ℝ))
        (fun j _ => hXq j) (fun _ _ => by positivity) (by linarith)
      simp only [Finset.sum_const, nsmul_eq_mul] at h
      calc ‖Px₀ - 1‖ ≤ 2 * ((S₀.card : ℝ) * (2 / (p : ℝ))) := h
        _ ≤ 2 * ((n : ℝ) * (2 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_S0 (by positivity)) zero_le_two
        _ = (4 * (n : ℝ)) / (p : ℝ) := by ring
    have hPy0_1 : ‖Py₀ - 1‖ ≤ (4 * (n : ℝ)) / (p : ℝ) := by
      have h := norm_prod_one_add_sub_one_le S₀ (fun j => Y j / q) (fun _ => 2 / (p : ℝ))
        (fun j _ => hYq j) (fun _ _ => by positivity) (by linarith)
      simp only [Finset.sum_const, nsmul_eq_mul] at h
      calc ‖Py₀ - 1‖ ≤ 2 * ((S₀.card : ℝ) * (2 / (p : ℝ))) := h
        _ ≤ 2 * ((n : ℝ) * (2 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_S0 (by positivity)) zero_le_two
        _ = (4 * (n : ℝ)) / (p : ℝ) := by ring
    have h1X : ‖1 - X i₀‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hX1 i₀])
    have h1Y : ‖1 - Y i₀‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hY1 i₀])
    have hSx_le : ‖Sx‖ ≤ (2 * (n : ℝ)) / (p : ℝ) := by
      calc ‖Sx‖ ≤ ∑ _j ∈ S₀, (2 / (p : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hXq j))
        _ = (S₀.card : ℝ) * (2 / (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_right hcard_S0 (by positivity)
        _ = (2 * (n : ℝ)) / (p : ℝ) := by ring
    have hSy_le : ‖Sy‖ ≤ (2 * (n : ℝ)) / (p : ℝ) := by
      calc ‖Sy‖ ≤ ∑ _j ∈ S₀, (2 / (p : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hYq j))
        _ = (S₀.card : ℝ) * (2 / (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_right hcard_S0 (by positivity)
        _ = (2 * (n : ℝ)) / (p : ℝ) := by ring
    have hdx : ‖Sx - (1 - X i₀) * (Px₀ - 1)‖ ≤ (10 * (n : ℝ)) / (p : ℝ) := by
      have hm : ‖(1 - X i₀) * (Px₀ - 1)‖ ≤ (8 * (n : ℝ)) / (p : ℝ) := by
        rw [norm_mul]
        exact (mul_le_mul h1X hPx0_1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      exact (norm_sub_le _ _).trans ((add_le_add hSx_le hm).trans_eq (by ring))
    have hdy : ‖Sy - (1 - Y i₀) * (Py₀ - 1)‖ ≤ (10 * (n : ℝ)) / (p : ℝ) := by
      have hm : ‖(1 - Y i₀) * (Py₀ - 1)‖ ≤ (8 * (n : ℝ)) / (p : ℝ) := by
        rw [norm_mul]
        exact (mul_le_mul h1Y hPy0_1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      exact (norm_sub_le _ _).trans ((add_le_add hSy_le hm).trans_eq (by ring))
    have hCx_le3 : ‖1 - X i₀ + Sx‖ ≤ 3 := by
      have h2 : ‖Sx‖ ≤ 1 / 4 :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hXq j))).trans hsum_S0
      exact (norm_add_le _ _).trans (by linarith)
    have hJy_le3 : ‖(1 - Y i₀) * Py₀‖ ≤ 3 := by
      rw [norm_mul]
      have h2 : ‖Py₀‖ ≤ 3 / 2 := by
        have hb := norm_prod_one_add_sub_one_le S₀ (fun j => Y j / q) (fun _ => 2 / (p : ℝ))
          (fun j _ => hYq j) (fun _ _ => by positivity) (by linarith)
        have ht := norm_add_le (1 : ℂ) (Py₀ - 1); rw [add_sub_cancel, norm_one] at ht
        linarith
      nlinarith [norm_nonneg (1 - Y i₀), norm_nonneg Py₀]
    have hprod_A_S0 : (∏ j ∈ S₀, A j) = Px₀ * Py₀ := Finset.prod_mul_distrib
    change ‖((1 - X i₀ + Sx) * (1 - Y i₀ + Sy) * (1 + Wp i₀)) -
        ((1 - X i₀) * (1 - Y i₀) * (1 + Wp i₀) * (∏ j ∈ S₀, A j))‖ ≤ _
    rw [hprod_A_S0, coupled_hit_diff_alg, norm_mul]
    have hW4 : ‖1 + Wp i₀‖ ≤ 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [hW3 i₀])
    have hmid :
        ‖((1 - X i₀ + Sx) * (Sy - (1 - Y i₀) * (Py₀ - 1))) +
          ((Sx - (1 - X i₀) * (Px₀ - 1)) * ((1 - Y i₀) * Py₀))‖ ≤ (60 * (n : ℝ)) / (p : ℝ) := by
      have ht := (norm_add_le
        ((1 - X i₀ + Sx) * (Sy - (1 - Y i₀) * (Py₀ - 1)))
        ((Sx - (1 - X i₀) * (Px₀ - 1)) * ((1 - Y i₀) * Py₀))).trans
        (add_le_add
          (norm_mul (1 - X i₀ + Sx) (Sy - (1 - Y i₀) * (Py₀ - 1))).le
          (norm_mul (Sx - (1 - X i₀) * (Px₀ - 1)) ((1 - Y i₀) * Py₀)).le)
      exact ht.trans ((add_le_add
        (mul_le_mul hCx_le3 hdy (norm_nonneg _) (by norm_num))
        (mul_le_mul hdx hJy_le3 (norm_nonneg _) (by positivity))).trans_eq (by ring))
    exact (mul_le_mul hmid hW4 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hCJ_diff :
      ‖coupledPrimeFactor n logR cfg p s t u v -
        jointPrimeFactor n logR cfg p s t u v‖ ≤ (272 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    have hPA : (∏ i : Fin n, A i) = Px * Py := Finset.prod_mul_distrib
    have hdiff_split :
        coupledPrimeFactor n logR cfg p s t u v - jointPrimeFactor n logR cfg p s t u v =
        ((((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (Lx * Ly - Px * Py)) +
          (1 / (p : ℂ)) * ∑ i₀ : Fin n,
            (((1 - X i₀ + ∑ j ∈ Finset.univ.erase i₀, X j / q) *
                (1 - Y i₀ + ∑ j ∈ Finset.univ.erase i₀, Y j / q) * (1 + Wp i₀)) -
              ((1 - X i₀) * (1 - Y i₀) * (1 + Wp i₀) * (∏ j ∈ Finset.univ.erase i₀, A j))) := by
      unfold coupledPrimeFactor jointPrimeFactor
      change ((((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (Lx * Ly) +
          (1 / (p : ℂ)) * ∑ i₀ : Fin n,
            ((1 - X i₀ + ∑ j ∈ Finset.univ.erase i₀, X j / q) *
              (1 - Y i₀ + ∑ j ∈ Finset.univ.erase i₀, Y j / q) * (1 + Wp i₀))) -
        ((((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (∏ i : Fin n, A i) +
          (1 / (p : ℂ)) * ∑ i₀ : Fin n,
            ((1 - X i₀) * (1 - Y i₀) * (1 + Wp i₀) * (∏ j ∈ Finset.univ.erase i₀, A j))) = _
      rw [hPA]
      have halg_s :
          ((((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (Lx * Ly) +
            (1 / (p : ℂ)) * ∑ i₀ : Fin n,
              ((1 - X i₀ + ∑ j ∈ Finset.univ.erase i₀, X j / q) *
                (1 - Y i₀ + ∑ j ∈ Finset.univ.erase i₀, Y j / q) * (1 + Wp i₀))) -
          ((((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (Px * Py) +
            (1 / (p : ℂ)) * ∑ i₀ : Fin n,
              ((1 - X i₀) * (1 - Y i₀) * (1 + Wp i₀) * (∏ j ∈ Finset.univ.erase i₀, A j))) =
          ((((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (Lx * Ly - Px * Py)) +
            (1 / (p : ℂ)) *
              ((∑ i₀ : Fin n,
                  ((1 - X i₀ + ∑ j ∈ Finset.univ.erase i₀, X j / q) *
                    (1 - Y i₀ + ∑ j ∈ Finset.univ.erase i₀, Y j / q) * (1 + Wp i₀))) -
                (∑ i₀ : Fin n,
                  ((1 - X i₀) * (1 - Y i₀) * (1 + Wp i₀) * (∏ j ∈ Finset.univ.erase i₀, A j)))) := by
        ring
      rw [halg_s, ← Finset.sum_sub_distrib]
    rw [hdiff_split]
    have h1 : ‖(((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (Lx * Ly - Px * Py)‖ ≤
        (32 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul hpn_div_le1 hgen_diff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : ‖(1 / (p : ℂ)) * ∑ i₀ : Fin n,
        (((1 - X i₀ + ∑ j ∈ Finset.univ.erase i₀, X j / q) *
            (1 - Y i₀ + ∑ j ∈ Finset.univ.erase i₀, Y j / q) * (1 + Wp i₀)) -
          ((1 - X i₀) * (1 - Y i₀) * (1 + Wp i₀) * (∏ j ∈ Finset.univ.erase i₀, A j)))‖ ≤
        (240 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hsum_le :
          ‖∑ i₀ : Fin n,
            (((1 - X i₀ + ∑ j ∈ Finset.univ.erase i₀, X j / q) *
                (1 - Y i₀ + ∑ j ∈ Finset.univ.erase i₀, Y j / q) * (1 + Wp i₀)) -
              ((1 - X i₀) * (1 - Y i₀) * (1 + Wp i₀) * (∏ j ∈ Finset.univ.erase i₀, A j)))‖ ≤
          (n : ℝ) * ((240 * (n : ℝ)) / (p : ℝ)) := by
        calc _ ≤ ∑ _i₀ : Fin n, ((240 * (n : ℝ)) / (p : ℝ)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i₀ _ => hhit_per i₀))
          _ = (n : ℝ) * ((240 * (n : ℝ)) / (p : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  -- Step C: Combine with `jointPrimeFactor / (∏ L i) - 1`
  have hprod_A_ne : (∏ i : Fin n, A i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hA_ne i)
  have hJ_eq : jointPrimeFactor n logR cfg p s t u v =
      (∏ i : Fin n, A i) * (1 + ∑ i : Fin n, d i) := by
    unfold jointPrimeFactor
    have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have herase : ∀ i₀ : Fin n,
        B i₀ * (∏ j ∈ Finset.univ.erase i₀, A j) =
          (∏ i : Fin n, A i) * (B i₀ / A i₀) := by
      intro i₀
      rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i₀)]
      field_simp [hA_ne i₀]
    change (((p : ℂ) - (n : ℂ)) / (p : ℂ)) * (∏ i : Fin n, A i) +
        (1 / (p : ℂ)) * ∑ i₀ : Fin n, B i₀ * (∏ j ∈ Finset.univ.erase i₀, A j) = _
    simp_rw [herase, ← Finset.mul_sum]
    have hd_sum : (∑ i : Fin n, d i) =
        (1 / (p : ℂ)) * (∑ i : Fin n, B i / A i) - (n : ℂ) / (p : ℂ) := by
      have hEach : ∀ i : Fin n, d i = (1 / (p : ℂ)) * (B i / A i) - 1 / (p : ℂ) := by
        intro i
        have hlin : (B i - A i) / (p : ℂ) = L i - A i :=
          oneSite_linearization_alg hp2 (X i) (Y i) (Wp i)
        dsimp only [d]
        rw [← hlin]
        field_simp [hpC_ne, hA_ne i]
      rw [Finset.sum_congr rfl (fun i _ => hEach i), Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      simp [div_eq_mul_inv]
    rw [hd_sum]
    field_simp [hpC_ne]
    ring
  have hηJ_le :
      ‖jointPrimeFactor n logR cfg p s t u v / (∏ i : Fin n, L i) - 1‖ ≤
        (5776 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    have hη_eq :
        jointPrimeFactor n logR cfg p s t u v / (∏ i : Fin n, L i) - 1 =
          ((1 + ∑ i : Fin n, d i) - (∏ i : Fin n, (1 + d i))) /
            (∏ i : Fin n, (1 + d i)) := by
      rw [hJ_eq, hprod_L_eq, mul_div_mul_left _ _ hprod_A_ne]
      field_simp [hprod_d_ne]
    rw [hη_eq, norm_div, norm_sub_rev]
    have hquad := norm_prod_one_add_sub_linear_le Finset.univ d (fun _ => 38 / (p : ℝ))
      (fun i _ => hd_le i) (fun _ _ => by positivity) (by linarith)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hquad
    calc ‖(∏ i : Fin n, (1 + d i)) - (1 + ∑ i : Fin n, d i)‖ / ‖∏ i : Fin n, (1 + d i)‖
        ≤ (2 * ((n : ℝ) * (38 / (p : ℝ))) ^ 2) / (1 / 2) :=
          (div_le_div_of_nonneg_right hquad (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod_d_ge)
      _ = (5776 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by ring
  refine ⟨hprod_L_ne, ?_⟩
  have hη_split :
      coupledPrimeFactor n logR cfg p s t u v / (∏ i : Fin n, L i) - 1 =
        (coupledPrimeFactor n logR cfg p s t u v - jointPrimeFactor n logR cfg p s t u v) /
          (∏ i : Fin n, L i) +
        (jointPrimeFactor n logR cfg p s t u v / (∏ i : Fin n, L i) - 1) := by
    ring
  change ‖coupledPrimeFactor n logR cfg p s t u v / (∏ i : Fin n, L i) - 1‖ ≤ _
  rw [hη_split]
  have hpart1 :
      ‖(coupledPrimeFactor n logR cfg p s t u v - jointPrimeFactor n logR cfg p s t u v) /
        (∏ i : Fin n, L i)‖ ≤ (1088 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
    rw [norm_div]
    exact ((div_le_div_of_nonneg_right hCJ_diff (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod_L_ge)).trans_eq (by ring)
  calc ‖_ + _‖
      ≤ (1088 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 + (5776 * (n : ℝ) ^ 2) / (p : ℝ) ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hpart1 hηJ_le)
    _ ≤ (7500 * ((n : ℝ) + 1) ^ 2) / (p : ℝ) ^ 2 := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Uniform `O_n(1 / w₀)` Comparison of `coupledPrimeProd` Against `∏_i oneSitePrimeProd`**: -/
theorem norm_coupledPrimeProd_sub_prod_oneSite_le {n W N w₀ : ℕ}
    (hw₀ : 15000 * (n + 1) ^ 2 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR : ℝ} (hlogR : 0 < logR) (cfg : Fin n → SiteInsertion)
    {s t u v : Fin n → ℂ}
    (hs : ∀ i : Fin n, 1 ≤ (s i).re) (ht : ∀ i : Fin n, 1 ≤ (t i).re)
    (hu : ∀ i : Fin n, 1 ≤ (u i).re) (hv : ∀ i : Fin n, 1 ≤ (v i).re) :
    ‖coupledPrimeProd n W N logR cfg s t u v -
        ∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)‖ ≤
      ((15000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ)) *
        ∏ i : Fin n, ‖oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)‖ := by
  classical
  have hw₀_ge1 : 1 ≤ w₀ := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    omega
  let η_c : ℕ → ℂ := fun p =>
    coupledPrimeFactor n logR cfg p s t u v /
      (∏ i : Fin n, oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)) - 1
  let r_p : ℕ → ℝ := fun p => (7500 * ((n : ℝ) + 1) ^ 2) / (p : ℝ) ^ 2
  have hprime_step : ∀ p ∈ primeUniverse W N,
      (∏ i : Fin n, oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)) ≠ 0 ∧
        ‖η_c p‖ ≤ r_p p := fun p hp =>
    coupled_prime_single_step (lt_of_le_of_lt hw₀ (gt_wheel_of_mem_primeUniverse hW_wheel hp))
      hlogR cfg hs ht hu hv
  have hsum_rp_le : (∑ p ∈ primeUniverse W N, r_p p) ≤
      (7500 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) := by
    dsimp [r_p]
    have hrw : (∑ p ∈ primeUniverse W N, (7500 * ((n : ℝ) + 1) ^ 2) / (p : ℝ) ^ 2) =
        (7500 * ((n : ℝ) + 1) ^ 2) * (∑ p ∈ primeUniverse W N, (1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hrw]
    exact (mul_le_mul_of_nonneg_left
      (sum_primeUniverse_inv_sq_le hw₀_ge1 hW_wheel) (by positivity)).trans_eq
      (mul_one_div _ _)
  have hsum_rp_half : (∑ p ∈ primeUniverse W N, r_p p) ≤ 1 / 2 := by
    refine hsum_rp_le.trans ?_
    have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast hw₀_ge1
    rw [div_le_iff₀ hw_pos]
    have hw_cast : (15000 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ (w₀ : ℝ) := by exact_mod_cast hw₀
    linarith
  have hfactor :
      coupledPrimeProd n W N logR cfg s t u v -
        (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)) =
      (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)) *
        ((∏ p ∈ primeUniverse W N, (1 + η_c p)) - 1) := by
    unfold coupledPrimeProd oneSitePrimeProd
    rw [Finset.prod_comm (s := Finset.univ) (t := primeUniverse W N)]
    have hC_eq :
        (∏ p ∈ primeUniverse W N, coupledPrimeFactor n logR cfg p s t u v) =
        (∏ p ∈ primeUniverse W N,
          (∏ i : Fin n, oneSitePrimeFactor logR (cfg i) p (s i) (t i) (u i) (v i)) * (1 + η_c p)) := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hne := (hprime_step p hp).1
      dsimp [η_c]
      field_simp [hne]; ring
    rw [hC_eq, Finset.prod_mul_distrib]
    ring
  rw [hfactor, norm_mul, norm_finset_prod_complex, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  calc ‖(∏ p ∈ primeUniverse W N, (1 + η_c p)) - 1‖
      ≤ 2 * (∑ p ∈ primeUniverse W N, r_p p) :=
        norm_prod_one_add_sub_one_le (primeUniverse W N) η_c r_p
          (fun p hp => (hprime_step p hp).2) (fun _ _ => by dsimp [r_p]; positivity) hsum_rp_half
    _ ≤ 2 * ((7500 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_rp_le zero_le_two
    _ = (15000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) := by ring

/-- Triangle-inequality corollary comparing `coupledPrimeProd` directly against `jointPrimeProd`. -/
theorem norm_coupledPrimeProd_sub_jointPrimeProd_le {n W N w₀ : ℕ}
    (hw₀ : 15000 * (n + 1) ^ 2 ≤ w₀)
    (hW_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W)
    {logR : ℝ} (hlogR : 0 < logR) (cfg : Fin n → SiteInsertion)
    {s t u v : Fin n → ℂ}
    (hs : ∀ i : Fin n, 1 ≤ (s i).re) (ht : ∀ i : Fin n, 1 ≤ (t i).re)
    (hu : ∀ i : Fin n, 1 ≤ (u i).re) (hv : ∀ i : Fin n, 1 ≤ (v i).re) :
    ‖coupledPrimeProd n W N logR cfg s t u v -
        jointPrimeProd n W N logR cfg s t u v‖ ≤
      ((27000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ)) *
        ∏ i : Fin n, ‖oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i)‖ := by
  have hw₀_12k : 12000 * (n + 1) ^ 2 ≤ w₀ :=
    le_trans (Nat.mul_le_mul_right ((n + 1) ^ 2) (by decide : 12000 ≤ 15000)) hw₀
  have h1 := norm_coupledPrimeProd_sub_prod_oneSite_le (N := N) hw₀ hW_wheel hlogR cfg hs ht hu hv
  have h2 := norm_jointPrimeProd_sub_prod_oneSite_le (N := N) hw₀_12k hW_wheel hlogR cfg hs ht hu hv
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (coupledPrimeProd n W N logR cfg s t u v)
    (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i))
    (jointPrimeProd n W N logR cfg s t u v)
  rw [norm_sub_rev (∏ i : Fin n, oneSitePrimeProd W N logR (cfg i) (s i) (t i) (u i) (v i))] at htri
  exact htri.trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma atom_eval_abs_le {n : ℕ} (A : SmoothExpSimplexAtom n)
    {t : Fin n → ℝ} (ht : ∀ i : Fin n, 0 ≤ t i) :
    |A.eval t| ≤ A.cutoff ^ A.order := by
  unfold SmoothExpSimplexAtom.eval
  have hrate_nn : 0 ≤ ∑ i : Fin n, A.rate i * t i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (A.rate_nonneg i) (ht i))
  have hexp_le1 : Real.exp (- ∑ i : Fin n, A.rate i * t i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hmax_le : max (0 : ℝ) (A.cutoff - ∑ i : Fin n, t i) ≤ A.cutoff := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, t i := Finset.sum_nonneg (fun i _ => ht i)
    exact max_le A.cutoff_nonneg (by linarith)
  have hfact_ge1 : (1 : ℝ) ≤ (A.order.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos A.order
  have hval_nn : 0 ≤ Real.exp (- ∑ i : Fin n, A.rate i * t i) *
      ((max 0 (A.cutoff - ∑ i : Fin n, t i)) ^ A.order / (A.order.factorial : ℝ)) := by
    positivity
  rw [abs_of_nonneg hval_nn]
  calc Real.exp (- ∑ i : Fin n, A.rate i * t i) *
        ((max 0 (A.cutoff - ∑ i : Fin n, t i)) ^ A.order / (A.order.factorial : ℝ))
      ≤ 1 * (A.cutoff ^ A.order / 1) :=
        mul_le_mul hexp_le1
          ((div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (le_max_left _ _) hmax_le A.order) (by positivity)).trans
            (div_le_div_of_nonneg_left (pow_nonneg A.cutoff_nonneg _) zero_lt_one hfact_ge1))
          (by positivity) zero_le_one
    _ = A.cutoff ^ A.order := by ring

set_option maxHeartbeats 600000 in
/-- **Master Single-Configuration Asymptotic Theorem for Smooth Simplex Atoms**:
For any probe configuration `cfg : Fin (k + 1) → SiteInsertion` with `≤ 4` active sites and
exponent budget `γ₁ + γ₂ + ∑_i (cfg i).cutoff ≤ 15 / 4`, and any two smooth atoms `A₁, A₂`
(`A₁.cutoff ≤ γ₁`, `A₂.cutoff ≤ γ₂`), the normalized progression sum over
`(X, 2X] ∩ {m ≡ v₀ (mod W₀)}` converges to `(u_{W'})^{k + 1} * multiSitePairing (k + 1) cfg (A₁.evalOrth * A₂.evalOrth)`
within `(u_{W'})^{k + 1} * ε + C_X * W₀ / X^{1/32}`, uniformly across all wheel moduli `W₀ ∣ W'`. -/
theorem probedSieve_atoms_config_asymptotic
    (k : ℕ) (cfg : Fin (k + 1) → SiteInsertion)
    (hactive : (Finset.univ.filter fun i : Fin (k + 1) => cfg i ≠ SiteInsertion.none).card ≤ 4)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hbudget : γ₁ + γ₂ + (∑ i : Fin (k + 1), (cfg i).cutoff) ≤ 15 / 4)
    (A₁ A₂ : SmoothExpSimplexAtom (k + 1))
    (hcut₁ : A₁.cutoff ≤ γ₁) (hcut₂ : A₂.cutoff ≤ γ₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w₀_min J_min : ℕ) (R_min : ℝ),
      max 16 (15000 * (k + 2) ^ 2) ≤ w₀_min ∧ 1 ≤ J_min ∧ 2 ≤ R_min ∧
      ∀ (ω_max : ℕ),
        ∃ (uW_min C_X : ℝ),
          totientLogErrConst ω_max 0 + 1 ≤ uW_min ∧ 0 < C_X ∧
          ∀ {W₀ v₀ W' w₀ N X : ℕ} {R : ℝ} {h_vec : Fin (k + 1) → ℕ},
        1 ≤ X → 1 ≤ W₀ → W₀ ∣ W' → 1 ≤ W' → W'.primeFactors.card ≤ ω_max →
        w₀_min ≤ w₀ →
        (∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W₀) →
        Function.Injective h_vec → (∀ i : Fin (k + 1), h_vec i ≤ w₀) →
        1 ≤ R → R_min ≤ Real.log R → R ≤ fourthRoot (X : ℝ) →
        Real.exp ((J_min : ℝ) * Real.log R) ≤ (N : ℝ) →
        uW_min ≤ ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R →
        let logR : ℝ := Real.log R
        let u_W' : ℝ := ((W'.totient : ℝ) / (W' : ℝ)) * logR
        let Z₁ : ℝ := Real.exp (γ₁ * logR)
        let Z₂ : ℝ := Real.exp (γ₂ * logR)
        let y₁ : (Fin (k + 1) → ℕ) → ℝ := fun u => A₁.eval (fun i => Real.log (u i : ℝ) / logR)
        let y₂ : (Fin (k + 1) → ℕ) → ℝ := fun u => A₂.eval (fun i => Real.log (u i : ℝ) / logR)
        |((W₀ : ℝ) / (X : ℝ)) *
            (∑ m ∈ (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀]),
              sieveFactor W' Z₁ y₁ h_vec m *
                sieveFactor W' Z₂ y₂ h_vec m *
                (∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg i))) -
          (u_W' ^ (k + 1)) *
            multiSitePairing (k + 1) cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y)| ≤
          (u_W' ^ (k + 1)) * ε + (C_X * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) := by
  classical
  let n : ℕ := k + 1
  let M₁ : ℝ := A₁.cutoff ^ A₁.order
  let M₂ : ℝ := A₂.cutoff ^ A₂.order
  have hM₁_nn : 0 ≤ M₁ := pow_nonneg A₁.cutoff_nonneg _
  have hM₂_nn : 0 ≤ M₂ := pow_nonneg A₂.cutoff_nonneg _
  -- Step 1: `multiSite_euler_bromwich_approx` at `ε / 2` (independent of `ω_max`)
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases multiSite_euler_bromwich_approx n cfg hactive A₁ A₂ hε2
    with ⟨w_eb, J_eb, R_eb, hw_eb, hJ_eb, hR_eb, h_eb_ω⟩
  -- Step 2: Coupled-vs-joint Bromwich decoupling threshold `w_cj` (independent of `ω_max`)
  let W_L1 : ℝ := ∏ i : Fin n, siteFreqL1Weight (cfg i)
  have hWL1_nn : 0 ≤ W_L1 := Finset.prod_nonneg (fun i _ => siteFreqL1Weight_nonneg (cfg i))
  let C_cj : ℝ :=
    1 + bromwichDecayConst A₁ A₂ * (27000 * ((n : ℝ) + 1) ^ 2) *
      (siteOneProdConst A₁) ^ n * W_L1
  have hCcj_pos : 0 < C_cj := by
    have : 0 ≤ bromwichDecayConst A₁ A₂ * (27000 * ((n : ℝ) + 1) ^ 2) *
        (siteOneProdConst A₁) ^ n * W_L1 := by
      have hdec := bromwichDecayConst_pos A₁ A₂
      have h1 : 0 ≤ (siteOneProdConst A₁) ^ n :=
        pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
      positivity
    dsimp [C_cj]; linarith
  let w_cj : ℕ := ⌈2 * C_cj / (ε / 2)⌉₊ + 1
  let w₀_min : ℕ := max (max 16 (15000 * (k + 2) ^ 2)) (max w_eb w_cj)
  let J_min : ℕ := max J_eb 4
  let R_min : ℝ := R_eb
  refine ⟨w₀_min, J_min, R_min, le_max_left _ _,
    le_trans hJ_eb (le_max_left _ _), hR_eb, fun ω_max => ?_⟩
  -- Step 3: Instantiate `ω_max`-dependent progression duality and totient thresholds
  rcases abs_probedSieveBilinear_sub_universeAvg_le k ω_max cfg hγ₁ hγ₂ hbudget hM₁_nn hM₂_nn
    with ⟨C_X, hCX_pos, h_duality⟩
  rcases h_eb_ω ω_max with ⟨uW_eb, huW_eb, h_eb⟩
  let uW_min : ℝ := uW_eb
  refine ⟨uW_min, C_X, huW_eb, hCX_pos, ?_⟩
  intro W₀ v₀ W' w₀ N X R h_vec hX hW₀ hW_dvd hW' hω' hw₀ hW₀_wheel hinj hh_le
    hR1 hlogR hR_le hNJ huW logR u_W' Z₁ Z₂ y₁ y₂
  have hW'_wheel : ∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W' :=
    fun q hq hle => dvd_trans (hW₀_wheel q hq hle) hW_dvd
  have hlogR2 : 2 ≤ logR := le_trans hR_eb hlogR
  have hlogR_pos : 0 < logR := by linarith
  have hw₀_15k : 15000 * (n + 1) ^ 2 ≤ w₀ := by
    have : 15000 * (k + 2) ^ 2 ≤ w₀ :=
      le_trans (le_trans (le_max_right 16 _) (le_max_left _ _)) hw₀
    simpa [n, Nat.add_assoc] using this
  have hw₀16 : 16 ≤ w₀ := le_trans (le_trans (le_max_left 16 _) (le_max_left _ _)) hw₀
  have hw₀_eb : w_eb ≤ w₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw₀
  have hw₀_cj : w_cj ≤ w₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw₀
  have hJ_eb_N : Real.exp ((J_eb : ℝ) * logR) ≤ (N : ℝ) := by
    have hle : (J_eb : ℝ) ≤ (J_min : ℝ) := by exact_mod_cast (le_max_left J_eb 4)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hlogR_pos.le)).trans hNJ
  have h4_N : Real.exp (4 * logR) ≤ (N : ℝ) := by
    have hle : (4 : ℝ) ≤ (J_min : ℝ) := by exact_mod_cast (le_max_right J_eb 4)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hlogR_pos.le)).trans hNJ
  have hcut_nn : 0 ≤ ∑ i : Fin (k + 1), (cfg i).cutoff :=
    Finset.sum_nonneg (fun i _ => SiteInsertion.cutoff_nonneg (cfg i))
  have hN₁ : Real.exp (γ₁ * logR) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hlogR_pos.le)).trans h4_N
  have hN₂ : Real.exp (γ₂ * logR) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hlogR_pos.le)).trans h4_N
  have hN_cfg : ∀ i : Fin (k + 1), Real.exp ((cfg i).cutoff * logR) ≤ (N : ℝ) := by
    intro i
    have hi_le : (cfg i).cutoff ≤ ∑ j : Fin (k + 1), (cfg j).cutoff :=
      Finset.single_le_sum (fun j _ => SiteInsertion.cutoff_nonneg (cfg j)) (Finset.mem_univ i)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hlogR_pos.le)).trans h4_N
  have hy₁_bd : ∀ u ∈ coupledSimplex (k + 1) W' Z₁, |y₁ u| ≤ M₁ := by
    intro u hu
    have hu_coord := ((mem_coupledSimplex (Real.exp_pos _).le).mp hu).1
    exact atom_eval_abs_le A₁ (fun i =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (hu_coord i).1)) hlogR_pos.le)
  have hy₂_bd : ∀ u ∈ coupledSimplex (k + 1) W' Z₂, |y₂ u| ≤ M₂ := by
    intro u hu
    have hu_coord := ((mem_coupledSimplex (Real.exp_pos _).le).mp hu).1
    exact atom_eval_abs_le A₂ (fun i =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (hu_coord i).1)) hlogR_pos.le)
  -- Apply progression duality!
  have hdual_step := h_duality (v₀ := v₀) hX hW₀ hW_dvd hW' hω' hW₀_wheel hinj hh_le
    hR1 (by linarith) hR_le hN₁ hN₂ hN_cfg hy₁_bd hy₂_bd
  -- Rewrite the finite-universe sum to `universeProbedAtomAvg`
  have huniv_eq_atomAvg :
      (1 / (universeModulus W' N : ℝ)) *
        (∑ r ∈ Finset.range (universeModulus W' N),
          sieveFactor W' Z₁ y₁ h_vec r *
            sieveFactor W' Z₂ y₂ h_vec r *
            (∏ i : Fin (k + 1), siteProbeVal W' N logR (r + h_vec i) (cfg i))) =
      universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec := by
    unfold universeProbedAtomAvg
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [sieveFactor_atom_eq_sum_coupledSmoothSet hlogR_pos A₁ hcut₁ hN₁ h_vec r,
      sieveFactor_atom_eq_sum_coupledSmoothSet hlogR_pos A₂ hcut₂ hN₂ h_vec r]
  dsimp only at hdual_step
  rw [huniv_eq_atomAvg] at hdual_step
  -- Compare `universeProbedAtomAvg` against `(u_W' ^ n) * multiSitePairing` in `ℂ`
  have huW_base : totientLogErrConst ω_max 0 + 1 ≤ u_W' := le_trans huW_eb huW
  have hCtot_pos : 0 < totientLogErrConst ω_max 0 := totientLogErrConst_pos ω_max 0
  have huW_pos : 0 < u_W' := by linarith
  have huWn_pos : 0 < u_W' ^ n := pow_pos huW_pos n
  have huWC_ne : (u_W' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huW_pos.ne'
  have huWC_pow_ne : ((u_W' : ℂ) ^ n) ≠ 0 := pow_ne_zero n huWC_ne
  let f_coup : ℝ → ℝ → ℂ := fun τ₁ τ₂ =>
    (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
      (multiSiteFreqApply n cfg (fun u v =>
        coupledPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) / ((u_W' : ℂ) ^ n))
  let f_joint : ℝ → ℝ → ℂ := fun τ₁ τ₂ =>
    (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
      (multiSiteFreqApply n cfg (fun u v =>
        jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) / ((u_W' : ℂ) ^ n))
  let M_crude1 : ℝ := ((8 : ℝ) ^ (primeUniverse W' N).card) ^ n
  let M_crude2 : ℝ := 2 * M_crude1
  have hΨP_crude : ∀ (p : ℝ × ℝ) (u v : Fin n → ℂ),
      (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) →
      (∏ i : Fin n, ‖oneSitePrimeProd W' N logR (cfg i)
          (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i)‖) ≤ M_crude1 := by
    intro p u v huv
    have hconst : (∏ _i : Fin n, (8 : ℝ) ^ (primeUniverse W' N).card) = M_crude1 := by
      simp [M_crude1]
    rw [← hconst]
    refine prod_le_prod_finset Finset.univ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    exact norm_oneSitePrimeProd_crude_le W' N hlogR_pos (cfg i)
      (le_trans zero_le_one (A₁.le_freq_re 1 p.1 i))
      (le_trans zero_le_one (A₂.le_freq_re 1 p.2 i))
      (by linarith [(huv i).1]) (by linarith [(huv i).2])
  have hw_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hw₀16)
  have hΨC_crude : ∀ (p : ℝ × ℝ) (u v : Fin n → ℂ),
      (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) →
      ‖coupledPrimeProd n W' N logR cfg (A₁.freq 1 p.1) (A₂.freq 1 p.2) u v‖ ≤ M_crude2 := by
    intro p u v huv
    have hsub := norm_coupledPrimeProd_sub_prod_oneSite_le (N := N) hw₀_15k hW'_wheel hlogR_pos cfg
      (fun i => A₁.le_freq_re 1 p.1 i) (fun i => A₂.le_freq_re 1 p.2 i)
      (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
    have hratio : (15000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hw_pos, one_mul]; exact_mod_cast hw₀_15k
    have hp_bd := hΨP_crude p u v huv
    have hp_norm : ‖∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i)
        (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i)‖ ≤ M_crude1 := by
      rwa [norm_finset_prod_complex]
    have hsub' := hsub.trans ((mul_le_mul hratio hp_bd (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one).trans_eq (one_mul _))
    have htri := norm_add_le
      (∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i) (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i))
      (coupledPrimeProd n W' N logR cfg (A₁.freq 1 p.1) (A₂.freq 1 p.2) u v -
        ∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i) (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i))
    rw [add_sub_cancel] at htri
    dsimp [M_crude2]; linarith
  have hΨJ_crude : ∀ (p : ℝ × ℝ) (u v : Fin n → ℂ),
      (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) →
      ‖jointPrimeProd n W' N logR cfg (A₁.freq 1 p.1) (A₂.freq 1 p.2) u v‖ ≤ M_crude2 := by
    intro p u v huv
    have hw₀_12k : 12000 * (n + 1) ^ 2 ≤ w₀ := le_trans (Nat.mul_le_mul_right ((n + 1) ^ 2) (by decide : 12000 ≤ 15000)) hw₀_15k
    have hsub := norm_jointPrimeProd_sub_prod_oneSite_le (N := N) hw₀_12k hW'_wheel hlogR_pos cfg
      (fun i => A₁.le_freq_re 1 p.1 i) (fun i => A₂.le_freq_re 1 p.2 i)
      (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
    have hratio : (12000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hw_pos, one_mul]; exact_mod_cast hw₀_12k
    have hp_bd := hΨP_crude p u v huv
    have hp_norm : ‖∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i)
        (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i)‖ ≤ M_crude1 := by
      rwa [norm_finset_prod_complex]
    have hsub' := hsub.trans ((mul_le_mul hratio hp_bd (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one).trans_eq (one_mul _))
    have htri := norm_add_le
      (∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i) (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i))
      (jointPrimeProd n W' N logR cfg (A₁.freq 1 p.1) (A₂.freq 1 p.2) u v -
        ∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i) (A₁.freq 1 p.1 i) (A₂.freq 1 p.2 i) (u i) (v i))
    rw [add_sub_cancel] at htri
    dsimp [M_crude2]; linarith
  have hfreq1_cont : ∀ i : Fin n, Continuous (fun τ : ℝ => A₁.freq 1 τ i) := fun i => by
    dsimp [SmoothExpSimplexAtom.freq]; fun_prop
  have hfreq2_cont : ∀ i : Fin n, Continuous (fun τ : ℝ => A₂.freq 1 τ i) := fun i => by
    dsimp [SmoothExpSimplexAtom.freq]; fun_prop
  have hbw_cont : Continuous (fun p : ℝ × ℝ => A₁.bromwichWeight 1 p.1 * A₂.bromwichWeight 1 p.2) :=
    ((A₁.continuous_bromwichWeight zero_lt_one).comp continuous_fst).mul
      ((A₂.continuous_bromwichWeight zero_lt_one).comp continuous_snd)
  have hf_coup_cont : Continuous (fun p : ℝ × ℝ => f_coup p.1 p.2) := by
    have hΨC_cont : Continuous (fun q : (ℝ × ℝ) × ((Fin n → ℂ) × (Fin n → ℂ)) =>
        coupledPrimeProd n W' N logR cfg
          (A₁.freq 1 q.1.1) (A₂.freq 1 q.1.2) q.2.1 q.2.2) :=
      continuous_coupledPrimeProd_param n W' N hlogR_pos cfg
        (fun i => (hfreq1_cont i).comp (continuous_fst.comp continuous_fst))
        (fun i => (hfreq2_cont i).comp (continuous_snd.comp continuous_fst))
        (fun i => (continuous_apply i).comp (continuous_fst.comp continuous_snd))
        (fun i => (continuous_apply i).comp (continuous_snd.comp continuous_snd))
    have hm_cont := (continuous_and_norm_multiSiteFreqApply_param n (α := ℝ × ℝ) cfg
      (M := M_crude2) (by dsimp [M_crude2, M_crude1]; positivity) hΨC_cont hΨC_crude).1
    exact hbw_cont.mul (hm_cont.div_const _)
  have hf_joint_cont : Continuous (fun p : ℝ × ℝ => f_joint p.1 p.2) := by
    have hΨJ_cont : Continuous (fun q : (ℝ × ℝ) × ((Fin n → ℂ) × (Fin n → ℂ)) =>
        jointPrimeProd n W' N logR cfg
          (A₁.freq 1 q.1.1) (A₂.freq 1 q.1.2) q.2.1 q.2.2) :=
      continuous_jointPrimeProd_param n W' N hlogR_pos cfg
        (fun i => (hfreq1_cont i).comp (continuous_fst.comp continuous_fst))
        (fun i => (hfreq2_cont i).comp (continuous_snd.comp continuous_fst))
        (fun i => (continuous_apply i).comp (continuous_fst.comp continuous_snd))
        (fun i => (continuous_apply i).comp (continuous_snd.comp continuous_snd))
    have hm_cont := (continuous_and_norm_multiSiteFreqApply_param n (α := ℝ × ℝ) cfg
      (M := M_crude2) (by dsimp [M_crude2, M_crude1]; positivity) hΨJ_cont hΨJ_crude).1
    exact hbw_cont.mul (hm_cont.div_const _)
  -- Pointwise bounds on `f_joint`, `f_coup - f_joint`, and `f_coup`
  let M_fj : ℝ := 2 * bromwichDecayConst A₁ A₂ * (siteOneProdConst A₁) ^ n * W_L1 + 1
  have hMfj_pos : 0 < M_fj := by
    have hdec := bromwichDecayConst_pos A₁ A₂
    have h1 : 0 ≤ (siteOneProdConst A₁) ^ n :=
      pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
    dsimp [M_fj]; positivity
  have hf_joint_bd : ∀ τ₁ τ₂ : ℝ,
      ‖f_joint τ₁ τ₂‖ ≤ M_fj / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
    intro τ₁ τ₂
    dsimp [f_joint]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
    let M_ptJ : ℝ := 2 * ((siteOneProdConst A₁) ^ n * poly768 τ₁ * (u_W' ^ n))
    have hMptJ_nn : 0 ≤ M_ptJ := by
      have : 0 ≤ (siteOneProdConst A₁) ^ n :=
        pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
      have : 0 ≤ poly768 τ₁ := poly768_nonneg τ₁
      dsimp [M_ptJ]; positivity
    have hJ_pt : ∀ u v : Fin n → ℂ, (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) →
        ‖jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v‖ ≤ M_ptJ := by
      intro u v huv
      have hw₀_12k : 12000 * (n + 1) ^ 2 ≤ w₀ := le_trans (Nat.mul_le_mul_right ((n + 1) ^ 2) (by decide : 12000 ≤ 15000)) hw₀_15k
      have h1 := norm_jointPrimeProd_sub_prod_oneSite_le (N := N) hw₀_12k hW'_wheel hlogR_pos cfg
        (fun i => A₁.le_freq_re 1 τ₁ i) (fun i => A₂.le_freq_re 1 τ₂ i)
        (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
      have hratio : (12000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hw_pos, one_mul]; exact_mod_cast hw₀_12k
      have h2 := prod_oneSitePrimeProd_div_uW_le hW' hω' hw₀16 hW'_wheel hlogR2 N
        huW_base cfg hactive A₁ A₂ τ₁ τ₂
        (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
      rw [div_le_iff₀ huWn_pos] at h2
      have hsub' : ‖jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v -
          ∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i)
            (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i)‖ ≤
          (siteOneProdConst A₁) ^ n * poly768 τ₁ * (u_W' ^ n) :=
        h1.trans ((mul_le_mul hratio h2 (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one).trans_eq (one_mul _))
      have htri := norm_add_le
        (∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i))
        (jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v -
          ∏ i : Fin n, oneSitePrimeProd W' N logR (cfg i) (A₁.freq 1 τ₁ i) (A₂.freq 1 τ₂ i) (u i) (v i))
      rw [add_sub_cancel, norm_finset_prod_complex] at htri
      dsimp [M_ptJ]; linarith
    have hm_le := norm_multiSiteFreqApply_le cfg hMptJ_nn
      (continuous_jointPrimeProd_param n W' N hlogR_pos cfg
        (fun _ => continuous_const) (fun _ => continuous_const)
        (fun i => (continuous_apply i).comp continuous_fst)
        (fun i => (continuous_apply i).comp continuous_snd)) hJ_pt
    have hdiv_le :
        ‖multiSiteFreqApply n cfg (fun u v =>
          jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v)‖ / (u_W' ^ n) ≤
        (2 * (siteOneProdConst A₁) ^ n * W_L1) * (poly768 τ₁ * poly768 τ₂) := by
      have h1 := div_le_div_of_nonneg_right hm_le huWn_pos.le
      have hrw : (M_ptJ * W_L1) / (u_W' ^ n) =
          (2 * (siteOneProdConst A₁) ^ n * W_L1) * poly768 τ₁ := by
        dsimp [M_ptJ]; field_simp [huWn_pos.ne']
      rw [hrw] at h1
      have hcoeff_nn : 0 ≤ 2 * (siteOneProdConst A₁) ^ n * W_L1 := by
        have : 0 ≤ (siteOneProdConst A₁) ^ n :=
          pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
        positivity
      have hm2 := mul_le_mul_of_nonneg_left (one_le_poly768 τ₂)
        (mul_nonneg hcoeff_nn (poly768_nonneg τ₁))
      have halg_p1 : (2 * (siteOneProdConst A₁) ^ n * W_L1) * poly768 τ₁ * poly768 τ₂ =
          (2 * (siteOneProdConst A₁) ^ n * W_L1) * (poly768 τ₁ * poly768 τ₂) := by ring
      exact h1.trans (by linarith [hm2, halg_p1])
    have hbw := bromwich_weight_mul_poly768_le A₁ A₂ τ₁ τ₂
    calc ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ * _
        ≤ ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
            ((2 * (siteOneProdConst A₁) ^ n * W_L1) * (poly768 τ₁ * poly768 τ₂)) :=
          mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
      _ = (2 * (siteOneProdConst A₁) ^ n * W_L1) *
            (‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ * (poly768 τ₁ * poly768 τ₂)) := by ring
      _ ≤ (2 * (siteOneProdConst A₁) ^ n * W_L1) *
            (bromwichDecayConst A₁ A₂ / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbw (by
            have : 0 ≤ (siteOneProdConst A₁) ^ n :=
              pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
            positivity)
      _ ≤ M_fj / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
          have hrw : (2 * (siteOneProdConst A₁) ^ n * W_L1) *
              (bromwichDecayConst A₁ A₂ / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2)) =
            (2 * bromwichDecayConst A₁ A₂ * (siteOneProdConst A₁) ^ n * W_L1) /
              ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by ring
          rw [hrw]
          exact div_le_div_of_nonneg_right (by dsimp [M_fj]; linarith) (by positivity)
  have hf_cj_bd : ∀ τ₁ τ₂ : ℝ,
      ‖f_coup τ₁ τ₂ - f_joint τ₁ τ₂‖ ≤
        (C_cj / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
    intro τ₁ τ₂
    have hfb_C : IsFreqBounded n (fun u v =>
        coupledPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) :=
      ⟨continuous_coupledPrimeProd_param n W' N hlogR_pos cfg
          (fun _ => continuous_const) (fun _ => continuous_const)
          (fun i => (continuous_apply i).comp continuous_fst)
          (fun i => (continuous_apply i).comp continuous_snd),
        M_crude2, by dsimp [M_crude2, M_crude1]; positivity,
        fun u v huv => hΨC_crude (τ₁, τ₂) u v huv⟩
    have hfb_J : IsFreqBounded n (fun u v =>
        jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) :=
      ⟨continuous_jointPrimeProd_param n W' N hlogR_pos cfg
          (fun _ => continuous_const) (fun _ => continuous_const)
          (fun i => (continuous_apply i).comp continuous_fst)
          (fun i => (continuous_apply i).comp continuous_snd),
        M_crude2, by dsimp [M_crude2, M_crude1]; positivity,
        fun u v huv => hΨJ_crude (τ₁, τ₂) u v huv⟩
    have hdiff_eq : f_coup τ₁ τ₂ - f_joint τ₁ τ₂ =
        (A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂) *
          (multiSiteFreqApply n cfg (fun u v =>
            coupledPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v -
              jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v) / ((u_W' : ℂ) ^ n)) := by
      have hsub_m := multiSiteFreqApply_sub cfg hfb_C hfb_J
      dsimp only [f_coup, f_joint]
      rw [← mul_sub, ← sub_div, ← hsub_m]
    rw [hdiff_eq, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
    let M_pt : ℝ := ((27000 * ((n : ℝ) + 1) ^ 2) / (w₀ : ℝ)) *
      ((siteOneProdConst A₁) ^ n * poly768 τ₁ * (u_W' ^ n))
    have hMpt_nn : 0 ≤ M_pt := by
      have : 0 ≤ (siteOneProdConst A₁) ^ n :=
        pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
      have : 0 ≤ poly768 τ₁ := poly768_nonneg τ₁
      dsimp [M_pt]; positivity
    have hsub_pt : ∀ u v : Fin n → ℂ, (∀ i : Fin n, (u i).re = 1 ∧ (v i).re = 1) →
        ‖coupledPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v -
          jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v‖ ≤ M_pt := by
      intro u v huv
      have h1 := norm_coupledPrimeProd_sub_jointPrimeProd_le (N := N) hw₀_15k hW'_wheel hlogR_pos cfg
        (fun i => A₁.le_freq_re 1 τ₁ i) (fun i => A₂.le_freq_re 1 τ₂ i)
        (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
      have h2 := prod_oneSitePrimeProd_div_uW_le hW' hω' hw₀16 hW'_wheel hlogR2 N
        huW_base cfg hactive A₁ A₂ τ₁ τ₂
        (fun i => by linarith [(huv i).1]) (fun i => by linarith [(huv i).2])
      rw [div_le_iff₀ huWn_pos] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hm_le := norm_multiSiteFreqApply_le cfg hMpt_nn (hfb_C.1.sub hfb_J.1) hsub_pt
    have hdiv_le :
        ‖multiSiteFreqApply n cfg (fun u v =>
          coupledPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v -
            jointPrimeProd n W' N logR cfg (A₁.freq 1 τ₁) (A₂.freq 1 τ₂) u v)‖ / (u_W' ^ n) ≤
        (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
          (poly768 τ₁ * poly768 τ₂) := by
      have h1 := div_le_div_of_nonneg_right hm_le huWn_pos.le
      have hrw : (M_pt * W_L1) / (u_W' ^ n) =
          (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
            poly768 τ₁ := by
        dsimp [M_pt]; field_simp [huWn_pos.ne', hw_pos.ne']
      rw [hrw] at h1
      have hcoeff_nn : 0 ≤ ((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ) := by
        have : 0 ≤ (siteOneProdConst A₁) ^ n :=
          pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
        positivity
      have hm2 := mul_le_mul_of_nonneg_left (one_le_poly768 τ₂)
        (mul_nonneg hcoeff_nn (poly768_nonneg τ₁))
      have halg_p2 : (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
          poly768 τ₁ * poly768 τ₂ =
        (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
          (poly768 τ₁ * poly768 τ₂) := by ring
      exact h1.trans (by linarith [hm2, halg_p2])
    have hbw := bromwich_weight_mul_poly768_le A₁ A₂ τ₁ τ₂
    have hcoeff_le :
        bromwichDecayConst A₁ A₂ *
          (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) ≤
        C_cj / (w₀ : ℝ) := by
      have hrw : bromwichDecayConst A₁ A₂ *
          (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) =
        (bromwichDecayConst A₁ A₂ * (27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) /
          (w₀ : ℝ) := by ring
      rw [hrw]
      exact div_le_div_of_nonneg_right (by dsimp [C_cj]; linarith) hw_pos.le
    calc ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ * _
        ≤ ‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ *
            ((((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
              (poly768 τ₁ * poly768 τ₂)) :=
          mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
      _ = (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
            (‖A₁.bromwichWeight 1 τ₁ * A₂.bromwichWeight 1 τ₂‖ * (poly768 τ₁ * poly768 τ₂)) := by ring
      _ ≤ (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ)) *
            (bromwichDecayConst A₁ A₂ / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbw (by
            have : 0 ≤ (siteOneProdConst A₁) ^ n :=
              pow_nonneg (le_trans (by norm_num) (eight_le_siteOneProdConst A₁)) n
            positivity)
      _ = (bromwichDecayConst A₁ A₂ *
            (((27000 * ((n : ℝ) + 1) ^ 2) * (siteOneProdConst A₁) ^ n * W_L1) / (w₀ : ℝ))) /
            ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by ring
      _ ≤ (C_cj / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) :=
          div_le_div_of_nonneg_right hcoeff_le (by positivity)
  have hf_coup_bd : ∀ τ₁ τ₂ : ℝ,
      ‖f_coup τ₁ τ₂‖ ≤ (M_fj + C_cj / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by
    intro τ₁ τ₂
    have htri : ‖f_coup τ₁ τ₂‖ ≤ ‖f_joint τ₁ τ₂‖ + ‖f_coup τ₁ τ₂ - f_joint τ₁ τ₂‖ := by
      have h := norm_add_le (f_joint τ₁ τ₂) (f_coup τ₁ τ₂ - f_joint τ₁ τ₂)
      rw [add_sub_cancel] at h; exact h
    calc ‖f_coup τ₁ τ₂‖ ≤ ‖f_joint τ₁ τ₂‖ + ‖f_coup τ₁ τ₂ - f_joint τ₁ τ₂‖ := htri
      _ ≤ M_fj / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) +
            (C_cj / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) :=
          add_le_add (hf_joint_bd τ₁ τ₂) (hf_cj_bd τ₁ τ₂)
      _ = (M_fj + C_cj / (w₀ : ℝ)) / ((1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2) := by ring
  have hstep_cj :
      ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_coup τ₁ τ₂) -
        (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_joint τ₁ τ₂)‖ ≤ ε / 2 := by
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbox_cj : ∀ τ₁ τ₂ : ℝ, |τ₁| ≤ 1 → |τ₂| ≤ 1 →
        ‖f_coup τ₁ τ₂ - f_joint τ₁ τ₂‖ ≤ C_cj / (w₀ : ℝ) := by
      intro τ₁ τ₂ _ _
      have hd1 : (1 : ℝ) ≤ (1 + τ₁ ^ 2) ^ 2 * (1 + τ₂ ^ 2) ^ 2 := one_le_prod_one_add_sq_pow2 τ₁ τ₂
      exact (hf_cj_bd τ₁ τ₂).trans
        ((div_le_div_of_nonneg_left (div_nonneg hCcj_pos.le hw_pos.le) zero_lt_one hd1).trans_eq (div_one _))
    have hint_cj := (norm_double_integral_sub_of_measurable_le f_coup f_joint
      hf_coup_cont.measurable hf_joint_cont.measurable
      (add_nonneg hMfj_pos.le (div_nonneg hCcj_pos.le hw_pos.le))
      hMfj_pos.le (div_nonneg hCcj_pos.le hw_pos.le) le_rfl
      (div_nonneg hCcj_pos.le hw_pos.le) hf_coup_bd hf_joint_bd hbox_cj hf_cj_bd).2
    have hm1 := (mul_le_mul_of_nonneg_left hint_cj (by positivity : (0 : ℝ) ≤ (1 / (2 * Real.pi)) ^ 2)).trans
      (decouple_box_tail_algebra hCcj_pos.le hw_pos)
    refine hm1.trans ?_
    have hw_gt : 2 * C_cj / (ε / 2) ≤ (w₀ : ℝ) := by
      have h1 := Nat.le_ceil (2 * C_cj / (ε / 2))
      have h2 : (⌈2 * C_cj / (ε / 2)⌉₊ : ℝ) ≤ (w₀ : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _) hw₀_cj)
      exact h1.trans h2
    rw [div_le_iff₀ hw_pos]
    have hm2 := (div_le_iff₀ hε2).mp hw_gt
    linarith [mul_comm (ε / 2) (w₀ : ℝ)]
  have hstep_eb :
      ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_joint τ₁ τ₂) -
        (((multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) : ℝ) : ℂ))‖ ≤
        ε / 2 :=
    h_eb hW' hω' hw₀_eb hW'_wheel hlogR hJ_eb_N huW
  -- Connect `f_coup` integral back to `universeProbedAtomAvg / (u_W' ^ n)`
  have hcoup_eq_avg :
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_coup τ₁ τ₂) =
        (((universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec / (u_W' ^ n) : ℝ) : ℂ)) := by
    conv_rhs =>
      rw [Complex.ofReal_div, Complex.ofReal_pow,
        universeProbedAtomAvg_eq_bromwich hW'_wheel hinj hh_le hlogR_pos cfg A₁ A₂]
    dsimp only [f_coup]
    simp_rw [← mul_div_assoc, integral_div]
    rw [mul_div_assoc]
  have huniv_diff_norm :
      |universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec / (u_W' ^ n) -
          multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y)| ≤ ε := by
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_coup τ₁ τ₂)
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_joint τ₁ τ₂)
      (((multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) : ℝ) : ℂ))
    have hcomb : ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ∫ τ₁ : ℝ, ∫ τ₂ : ℝ, f_coup τ₁ τ₂) -
        (((multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) : ℝ) : ℂ))‖ ≤ ε :=
      htri.trans ((add_le_add hstep_cj hstep_eb).trans_eq (add_halves ε))
    rw [hcoup_eq_avg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hcomb
    exact hcomb
  have huniv_scaled :
      |universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec -
          (u_W' ^ (k + 1)) *
            multiSitePairing (k + 1) cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y)| ≤
        (u_W' ^ (k + 1)) * ε := by
    have halg :
        universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec -
          (u_W' ^ n) * multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y) =
        (u_W' ^ n) *
          (universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec / (u_W' ^ n) -
            multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y)) := by
      field_simp [huWn_pos.ne']
    change |universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec -
        (u_W' ^ n) * multiSitePairing n cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y)| ≤
      (u_W' ^ n) * ε
    rw [halg, abs_mul, abs_of_pos huWn_pos]
    exact mul_le_mul_of_nonneg_left huniv_diff_norm huWn_pos.le
  -- Combine progression duality and finite-universe asymptotic via triangle inequality!
  have hfinal_tri := abs_sub_le
    (((W₀ : ℝ) / (X : ℝ)) *
      (∑ m ∈ (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀]),
        sieveFactor W' Z₁ y₁ h_vec m *
          sieveFactor W' Z₂ y₂ h_vec m *
          (∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg i))))
    (universeProbedAtomAvg W' N logR cfg A₁ A₂ h_vec)
    ((u_W' ^ (k + 1)) *
      multiSitePairing (k + 1) cfg (fun x y => A₁.evalOrth x * A₂.evalOrth y))
  linarith

end TruthMines.UnconditionalPrimeGaps
