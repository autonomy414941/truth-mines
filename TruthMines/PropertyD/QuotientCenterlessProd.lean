import TruthMines.PropertyD.Defs
import TruthMines.PropertyD.SolvableEscape
import TruthMines.PropertyD.PerfectSemidirect

/-!
# Quotient-Centerless Direct Products and Non-Monolithic Perfect Property-`D` Groups

This module establishes a general normal-subgroup splitting criterion for direct products `G × H`
without coprimality or simplicity assumptions, and applies it to Das (`arXiv:2611.36043v1`)
Problem 7.3:

1. `EveryQuotientCenterless G`: every quotient `G ⧸ N` has trivial center (equivalently,
   `∀ N ⊴ G, ∀ g, (∀ x, [g, x] ∈ N) → g ∈ N`).
2. `normal_eq_prod_of_everyQuotientCenterless`: if `EveryQuotientCenterless G`, then for *any*
   group `H`, every normal subgroup `K ⊴ G × H` splits as `N₁.prod N₂` with `N₁ ⊴ G`, `N₂ ⊴ H`.
3. `hasPropertyD_prod_iff_of_everyQuotientCenterless`: exact arithmetic characterization of
   `HasPropertyD (G × H)` via injectivity of `(N₁, N₂) ↦ Nat.card N₁ * Nat.card N₂` on pairs of
   normal subgroups.
4. `everyQuotientCenterless_perfectAffineGroup`: every `PerfectAffineGroup n` (`V_n ⋊ A_n`,
   odd `n ≥ 5`) satisfies `EveryQuotientCenterless`.
5. `exists_nonmonolithic_perfect_propertyD_family`: for every pair of odd integers `5 ≤ n < m`,
   `PerfectAffineGroup n × PerfectAffineGroup m` is a finite centerless perfect group with
   property `D` and two distinct minimal normal abelian subgroups (hence non-monolithic and
   non-semisimple, strictly beyond both central extensions of simple products and monolithic
   `V_n ⋊ A_n`).
-/

set_option autoImplicit false

namespace TruthMines.PropertyD

section QuotientCenterless

private theorem normal_prod {G H : Type*} [Group G] [Group H]
    {N₁ : Subgroup G} {N₂ : Subgroup H} (h₁ : N₁.Normal) (h₂ : N₂.Normal) :
    (N₁.prod N₂).Normal :=
  ⟨fun x hx g => ⟨h₁.conj_mem x.1 hx.1 g.1, h₂.conj_mem x.2 hx.2 g.2⟩⟩

/-- A group `G` is *quotient-centerless* if every quotient `G ⧸ N` has trivial center:
whenever `[g, x] ∈ N` for all `x : G`, we have `g ∈ N`. -/
def EveryQuotientCenterless (G : Type*) [Group G] : Prop :=
  ∀ (N : Subgroup G), N.Normal → ∀ g : G, (∀ x : G, g * x * g⁻¹ * x⁻¹ ∈ N) → g ∈ N

/-- If `G` is quotient-centerless, then for *any* group `H`, every normal subgroup `K ⊴ G × H`
splits as the direct product of its `inl`- and `inr`-preimages. -/
theorem normal_eq_prod_of_everyQuotientCenterless {G H : Type*} [Group G] [Group H]
    (hG : EveryQuotientCenterless G) (K : Subgroup (G × H)) (hK : K.Normal) :
    K = (K.comap (MonoidHom.inl G H)).prod (K.comap (MonoidHom.inr G H)) := by
  let N₁ : Subgroup G := K.comap (MonoidHom.inl G H)
  let N₂ : Subgroup H := K.comap (MonoidHom.inr G H)
  have hN₁ : N₁.Normal := normal_comap (MonoidHom.inl G H) hK
  ext ⟨g, h⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_comap, MonoidHom.inl_apply, MonoidHom.inr_apply]
  constructor
  · intro hgh
    have hg : (g, (1 : H)) ∈ K := by
      change g ∈ N₁
      refine hG N₁ hN₁ g fun x => ?_
      change (g * x * g⁻¹ * x⁻¹, (1 : H)) ∈ K
      have hconj : (g, h) * ((x, (1 : H)) * (g, h)⁻¹ * (x, (1 : H))⁻¹) ∈ K :=
        K.mul_mem hgh (hK.conj_mem _ (K.inv_mem hgh) (x, (1 : H)))
      have heq : (g, h) * ((x, (1 : H)) * (g, h)⁻¹ * (x, (1 : H))⁻¹) =
          (g * x * g⁻¹ * x⁻¹, (1 : H)) := by
        ext <;> simp [mul_assoc]
      rwa [heq] at hconj
    have hh : ((1 : G), h) ∈ K := by
      have hmul : (g, (1 : H))⁻¹ * (g, h) ∈ K := K.mul_mem (K.inv_mem hg) hgh
      have heq : (g, (1 : H))⁻¹ * (g, h) = ((1 : G), h) := by
        ext <;> simp
      rwa [heq] at hmul
    exact ⟨hg, hh⟩
  · rintro ⟨hg, hh⟩
    have heq : (g, (1 : H)) * ((1 : G), h) = (g, h) := by ext <;> simp
    rw [← heq]
    exact K.mul_mem hg hh

/-- Exact characterization of `HasPropertyD (G × H)` whenever `G` is quotient-centerless:
`G × H` has property `D` if and only if `(N₁, N₂) ↦ Nat.card N₁ * Nat.card N₂` is injective
on pairs of normal subgroups `(N₁, N₂)` of `G` and `H`. -/
theorem hasPropertyD_prod_iff_of_everyQuotientCenterless {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hG : EveryQuotientCenterless G) :
    HasPropertyD (G × H) ↔
      ∀ (N₁ N₁' : Subgroup G) (N₂ N₂' : Subgroup H),
        N₁.Normal → N₁'.Normal → N₂.Normal → N₂'.Normal →
        Nat.card N₁ * Nat.card N₂ = Nat.card N₁' * Nat.card N₂' →
        N₁ = N₁' ∧ N₂ = N₂' := by
  have hcard_prod : ∀ (A : Subgroup G) (B : Subgroup H),
      Nat.card (A.prod B) = Nat.card A * Nat.card B := by
    intro A B
    rw [← Nat.card_prod]
    exact Nat.card_congr (Subgroup.prodEquiv A B).toEquiv
  constructor
  · intro hD N₁ N₁' N₂ N₂' hN₁ hN₁' hN₂ hN₂' hcard
    have h12 : N₁.prod N₂ = N₁'.prod N₂' := by
      apply hD _ _ (normal_prod hN₁ hN₂) (normal_prod hN₁' hN₂')
      rw [hcard_prod, hcard_prod, hcard]
    constructor
    · ext g
      have hmem : (g, (1 : H)) ∈ N₁.prod N₂ ↔ (g, (1 : H)) ∈ N₁'.prod N₂' := by rw [h12]
      simp only [Subgroup.mem_prod, Subgroup.one_mem, and_true] at hmem
      exact hmem
    · ext h
      have hmem : ((1 : G), h) ∈ N₁.prod N₂ ↔ ((1 : G), h) ∈ N₁'.prod N₂' := by rw [h12]
      simp only [Subgroup.mem_prod, Subgroup.one_mem, true_and] at hmem
      exact hmem
  · intro hinj K₁ K₂ hK₁ hK₂ hcard
    have hsp₁ := normal_eq_prod_of_everyQuotientCenterless hG K₁ hK₁
    have hsp₂ := normal_eq_prod_of_everyQuotientCenterless hG K₂ hK₂
    rw [hsp₁, hsp₂] at hcard ⊢
    rw [hcard_prod, hcard_prod] at hcard
    have ⟨hA, hB⟩ := hinj _ _ _ _
      (normal_comap (MonoidHom.inl G H) hK₁)
      (normal_comap (MonoidHom.inl G H) hK₂)
      (normal_comap (MonoidHom.inr G H) hK₁)
      (normal_comap (MonoidHom.inr G H) hK₂)
      hcard
    rw [hA, hB]

end QuotientCenterless

section PerfectAffineProd

/-- For every odd `n ≥ 5`, `PerfectAffineGroup n` (`V_n ⋊ A_n`) is quotient-centerless. -/
theorem everyQuotientCenterless_perfectAffineGroup {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    EveryQuotientCenterless (PerfectAffineGroup n) := by
  intro N hN g hcomm
  have := hN
  rcases normal_subgroups_perfectAffineGroup hn hodd N with hbot | hV | htop
  · -- `N = ⊥`: `g ∈ Z(PerfectAffineGroup n) = ⊥`.
    have hZbot : Subgroup.center (PerfectAffineGroup n) = ⊥ :=
      (perfectAffineGroup_properties hn hodd).2.2.2.1
    rw [hbot] at hcomm ⊢
    rw [Subgroup.mem_bot]
    have hgZ : g ∈ Subgroup.center (PerfectAffineGroup n) := by
      rw [Subgroup.mem_center_iff]
      intro x
      have hx := hcomm x
      rw [Subgroup.mem_bot] at hx
      exact (mul_eq_of_eq_mul_inv (mul_inv_eq_one.mp (by simpa [mul_assoc] using hx))).symm
    rw [hZbot, Subgroup.mem_bot] at hgZ
    exact hgZ
  · -- `N = inl.range`: `g.right` lies in `Z(A_n) = ⊥`, so `g.right = 1` and `g ∈ inl.range`.
    rw [hV] at hcomm ⊢
    have hAn_simple : IsSimpleGroup (alternatingGroup (Fin n)) :=
      alternatingGroup.isSimpleGroup (by simpa using hn)
    have hAn_nonab : ¬ IsMulCommutative (alternatingGroup (Fin n)) := by
      intro hcommAn
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      let i3 : Fin n := ⟨3, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
      have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
      have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
      let σ0 : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i1 i2
      let τ0 : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i2 i3
      have hσ : Equiv.Perm.sign σ0 = 1 := by
        simp [σ0, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
      have hτ : Equiv.Perm.sign τ0 = 1 := by
        simp [τ0, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h23]
      have hmul_eq : (⟨σ0, hσ⟩ : alternatingGroup (Fin n)) * ⟨τ0, hτ⟩ =
          ⟨τ0, hτ⟩ * ⟨σ0, hσ⟩ := hcommAn.is_comm.comm _ _
      have hmul := congrArg (fun p : alternatingGroup (Fin n) => p.1 i0) hmul_eq
      change (σ0 * τ0) i0 = (τ0 * σ0) i0 at hmul
      have hL : (σ0 * τ0) i0 = i2 := by
        simp [Equiv.Perm.mul_apply, σ0, τ0, Equiv.swap_apply_of_ne_of_ne h02 h03,
          Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      have hR : (τ0 * σ0) i0 = i0 := by
        simp [Equiv.Perm.mul_apply, σ0, τ0, Equiv.swap_apply_of_ne_of_ne h01 h02,
          Equiv.swap_apply_of_ne_of_ne h12 h13]
      rw [hL, hR] at hmul
      exact h02 hmul.symm
    have hZAn : Subgroup.center (alternatingGroup (Fin n)) = ⊥ := by
      rcases hAn_simple.eq_bot_or_eq_top_of_normal (Subgroup.center (alternatingGroup (Fin n)))
          inferInstance with hbotZ | htopZ
      · exact hbotZ
      · exfalso
        apply hAn_nonab
        refine ⟨⟨fun a b => ?_⟩⟩
        have ha : a ∈ Subgroup.center (alternatingGroup (Fin n)) := by rw [htopZ]; trivial
        exact (Subgroup.mem_center_iff.mp ha b).symm
    have hgr : g.right ∈ Subgroup.center (alternatingGroup (Fin n)) := by
      rw [Subgroup.mem_center_iff]
      intro σ
      have hx := hcomm (SemidirectProduct.inr σ)
      obtain ⟨v, hv⟩ := hx
      have hr := congrArg SemidirectProduct.right hv
      simp at hr
      exact (mul_eq_of_eq_mul_inv (mul_inv_eq_one.mp (by simpa [mul_assoc] using hr.symm))).symm
    rw [hZAn, Subgroup.mem_bot] at hgr
    refine ⟨g.left, SemidirectProduct.ext ?_ ?_⟩
    · simp
    · simp [hgr]
  · rw [htop]; trivial

/-- Helper: an odd number `k ≥ 3` cannot divide any power of `2`. -/
private theorem not_dvd_two_pow_of_odd_ge_three {k e : ℕ} (hk3 : 3 ≤ k) (hodd : Odd k) :
    ¬ (k ∣ 2 ^ e) := by
  intro hdvd
  obtain ⟨r, _, hkr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases r with _ | r
  · simp at hkr; omega
  · have heven : 2 ∣ k := by rw [hkr]; exact dvd_pow_self 2 (Nat.succ_ne_zero r)
    obtain ⟨t, ht⟩ := hodd
    omega

/-- Helper: for odd `5 ≤ n < m`, `2^(n - 1) * (n! / 2) ≠ m! / 2`. -/
private theorem two_pow_mul_half_factorial_ne {n m : ℕ} (hn : 5 ≤ n) (hnm : n < m)
    (hodd_n : Odd n) (hodd_m : Odd m) :
    2 ^ (n - 1) * (n.factorial / 2) ≠ m.factorial / 2 := by
  intro heq
  have hn2 : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hm2 : 2 ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hfac_eq : 2 ^ (n - 1) * n.factorial = m.factorial := by
    have h1 := congrArg (· * 2) heq
    rw [mul_assoc, Nat.div_mul_cancel hn2, Nat.div_mul_cancel hm2] at h1
    exact h1
  have hnm2 : n + 2 ≤ m := by
    obtain ⟨a, rfl⟩ := hodd_n
    obtain ⟨b, rfl⟩ := hodd_m
    omega
  have hdvd_n2 : (n + 2) * n.factorial ∣ (n + 2).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    refine ⟨n + 1, ?_⟩
    ring
  have hdvd_m : (n + 2) * n.factorial ∣ m.factorial :=
    hdvd_n2.trans (Nat.factorial_dvd_factorial hnm2)
  rw [← hfac_eq] at hdvd_m
  have hdvd_pow : n + 2 ∣ 2 ^ (n - 1) :=
    (mul_dvd_mul_iff_right (Nat.factorial_ne_zero n)).mp hdvd_m
  have hodd_n2 : Odd (n + 2) := by
    obtain ⟨a, rfl⟩ := hodd_n
    exact ⟨a + 1, by ring⟩
  exact not_dvd_two_pow_of_odd_ge_three (by omega) hodd_n2 hdvd_pow

/-- Helper: `3 ∣ n! / 2` for all `n ≥ 5`. -/
private theorem three_dvd_half_factorial {n : ℕ} (hn : 5 ≤ n) : 3 ∣ n.factorial / 2 := by
  have h6 : 6 ∣ n.factorial := by
    have h3 : (3).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
    have hf3 : (3).factorial = 6 := by decide
    rwa [hf3] at h3
  obtain ⟨k, hk⟩ := h6
  refine ⟨k, ?_⟩
  omega

/-- Helper: `3` does not divide `2 ^ e`. -/
private theorem not_three_dvd_two_pow (e : ℕ) : ¬ (3 ∣ 2 ^ e) :=
  not_dvd_two_pow_of_odd_ge_three (by omega) ⟨1, by ring⟩

/-- Pure arithmetic injectivity on the 9 products `{1, a, A} × {1, b, B}` when `a, b, a*b` are
not divisible by `3`, `3 ∣ A`, `3 ∣ B`, `1 < a < b`, `a < A < B`, `b < B`, `A * b ≠ B`, and
`A * b ≠ a * B`. -/
private theorem nine_prod_inj {a b A B : ℕ}
    (ha : 1 < a) (hab : a < b) (hA : a < A) (hB : b < B) (hAB : A < B)
    (h3A : 3 ∣ A) (h3B : 3 ∣ B)
    (hn3_a : ¬ (3 ∣ a)) (hn3_b : ¬ (3 ∣ b)) (hn3_ab : ¬ (3 ∣ a * b))
    (hbA_ne_B : A * b ≠ B) (hbA_ne_aB : A * b ≠ a * B) :
    Function.Injective (fun p : Fin 3 × Fin 3 => (![1, a, A] p.1) * (![1, b, B] p.2)) := by
  have ha_lt_ab : a < a * b := by nlinarith
  have hb_lt_ab : b < a * b := by nlinarith
  have hA_lt_Ab : A < A * b := by nlinarith
  have hA_lt_AB : A < A * B := by nlinarith
  have hB_lt_aB : B < a * B := by nlinarith
  have hB_lt_AB : B < A * B := by nlinarith
  have hAb_lt_AB : A * b < A * B := Nat.mul_lt_mul_of_pos_left hB (by omega)
  have haB_lt_AB : a * B < A * B := Nat.mul_lt_mul_of_pos_right hA (by omega)
  have h3_iff : ∀ p : Fin 3 × Fin 3,
      3 ∣ (![1, a, A] p.1) * (![1, b, B] p.2) ↔ p.1 = 2 ∨ p.2 = 2 := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one]
    · exact hn3_b
    · exact h3B
    · exact hn3_a
    · exact hn3_ab
    · exact dvd_mul_of_dvd_right h3B a
    · exact h3A
    · exact dvd_mul_of_dvd_left h3A b
    · exact dvd_mul_of_dvd_left h3A B
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  dsimp only at h
  have hdiv : (i₁ = 2 ∨ j₁ = 2) ↔ (i₂ = 2 ∨ j₂ = 2) := by
    rw [← h3_iff (i₁, j₁), ← h3_iff (i₂, j₂)]
    exact h ▸ Iff.rfl
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
  all_goals try rfl
  all_goals
    exfalso
    simp [Fin.zero_eta, Fin.mk_one] at h hdiv
  all_goals omega

private theorem finite_perfectAffineGroup' (k : ℕ) : Finite (PerfectAffineGroup k) :=
  Finite.of_injective (fun g : PerfectAffineGroup k => (g.left, g.right))
    (fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- For every pair of odd integers `5 ≤ n < m`, `PerfectAffineGroup n × PerfectAffineGroup m`
is a finite centerless perfect group with property `D` and two distinct minimal normal abelian
subgroups. -/
theorem perfectAffineGroup_prod_properties {n m : ℕ} (hn : 5 ≤ n) (hnm : n < m)
    (hodd_n : Odd n) (hodd_m : Odd m) :
    let G := PerfectAffineGroup n × PerfectAffineGroup m
    Nat.card G = (2 ^ (n - 1) * (n.factorial / 2)) * (2 ^ (m - 1) * (m.factorial / 2)) ∧
    HasPropertyD G ∧
    commutator G = ⊤ ∧
    Subgroup.center G = ⊥ ∧
    ∃ V₁ V₂ : Subgroup G,
      IsMinimalNormal V₁ ∧ IsMinimalNormal V₂ ∧ V₁ ≠ V₂ ∧
      IsMulCommutative V₁ ∧ IsMulCommutative V₂ := by
  have hm : 5 ≤ m := by omega
  have : Finite (PerfectAffineGroup n) := finite_perfectAffineGroup' n
  have : Finite (PerfectAffineGroup m) := finite_perfectAffineGroup' m
  obtain ⟨hcard_n, _, hcomm_n, hZ_n, _⟩ := perfectAffineGroup_properties hn hodd_n
  obtain ⟨hcard_m, _, hcomm_m, hZ_m, _⟩ := perfectAffineGroup_properties hm hodd_m
  let Vn : Subgroup (PerfectAffineGroup n) := SemidirectProduct.inl.range
  let Vm : Subgroup (PerfectAffineGroup m) := SemidirectProduct.inl.range
  have hcard_Vn : Nat.card Vn = 2 ^ (n - 1) := by
    have hbij : Function.Bijective (fun v : PermMod n =>
        (⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩ : Vn)) := by
      refine ⟨fun u v h => ?_, fun ⟨_, v, rfl⟩ => ⟨v, rfl⟩⟩
      have := congrArg (fun x : Vn => x.1.left) h
      simpa using this
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
    exact card_permMod (by omega)
  have hcard_Vm : Nat.card Vm = 2 ^ (m - 1) := by
    have hbij : Function.Bijective (fun v : PermMod m =>
        (⟨SemidirectProduct.inl v, ⟨v, rfl⟩⟩ : Vm)) := by
      refine ⟨fun u v h => ?_, fun ⟨_, v, rfl⟩ => ⟨v, rfl⟩⟩
      have := congrArg (fun x : Vm => x.1.left) h
      simpa using this
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
    exact card_permMod (by omega)
  have hcard_top_n : Nat.card (⊤ : Subgroup (PerfectAffineGroup n)) =
      2 ^ (n - 1) * (n.factorial / 2) := by
    rw [Subgroup.card_top, hcard_n]
  have hcard_top_m : Nat.card (⊤ : Subgroup (PerfectAffineGroup m)) =
      2 ^ (m - 1) * (m.factorial / 2) := by
    rw [Subgroup.card_top, hcard_m]
  have hG_card : Nat.card (PerfectAffineGroup n × PerfectAffineGroup m) =
      (2 ^ (n - 1) * (n.factorial / 2)) * (2 ^ (m - 1) * (m.factorial / 2)) := by
    rw [Nat.card_prod, hcard_n, hcard_m]
  have ha_pos : 1 < 2 ^ (n - 1) := by
    calc 1 < 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb_gt_a : 2 ^ (n - 1) < 2 ^ (m - 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hfn_gt : 1 < n.factorial / 2 := by
    have h1 : (5).factorial ≤ n.factorial := Nat.factorial_le hn
    have h5 : (5).factorial = 120 := by decide
    omega
  have hfm_gt : n.factorial / 2 < m.factorial / 2 := by
    have h1 : n.factorial * (n + 1) ≤ m.factorial := by
      have : (n + 1).factorial ≤ m.factorial := Nat.factorial_le (by omega)
      simpa [Nat.factorial_succ, mul_comm] using this
    have hpos : 0 < n.factorial := Nat.factorial_pos n
    have h2 : n.factorial * 2 ≤ m.factorial := by nlinarith
    omega
  have hA_gt_a : 2 ^ (n - 1) < 2 ^ (n - 1) * (n.factorial / 2) := by nlinarith
  have hB_gt_b : 2 ^ (m - 1) < 2 ^ (m - 1) * (m.factorial / 2) := by nlinarith
  have hB_gt_A : 2 ^ (n - 1) * (n.factorial / 2) < 2 ^ (m - 1) * (m.factorial / 2) :=
    Nat.mul_lt_mul'' hb_gt_a hfm_gt
  have h3A : 3 ∣ 2 ^ (n - 1) * (n.factorial / 2) :=
    dvd_mul_of_dvd_right (three_dvd_half_factorial hn) _
  have h3B : 3 ∣ 2 ^ (m - 1) * (m.factorial / 2) :=
    dvd_mul_of_dvd_right (three_dvd_half_factorial hm) _
  have hbA_ne_B : 2 ^ (n - 1) * (n.factorial / 2) * 2 ^ (m - 1) ≠
      2 ^ (m - 1) * (m.factorial / 2) := by
    intro h
    apply two_pow_mul_half_factorial_ne hn hnm hodd_n hodd_m
    have hpos : 0 < 2 ^ (m - 1) := by positivity
    have h' : 2 ^ (n - 1) * (n.factorial / 2) * 2 ^ (m - 1) =
        (m.factorial / 2) * 2 ^ (m - 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_right hpos h'
  have hbA_ne_aB : 2 ^ (n - 1) * (n.factorial / 2) * 2 ^ (m - 1) ≠
      2 ^ (n - 1) * (2 ^ (m - 1) * (m.factorial / 2)) := by
    intro h
    have hpos : 0 < 2 ^ (n - 1) * 2 ^ (m - 1) := by positivity
    have h' : (n.factorial / 2) * (2 ^ (n - 1) * 2 ^ (m - 1)) =
        (m.factorial / 2) * (2 ^ (n - 1) * 2 ^ (m - 1)) := by ring_nf at h ⊢; linarith
    have := Nat.eq_of_mul_eq_mul_right hpos h'
    omega
  have h9inj := nine_prod_inj ha_pos hb_gt_a hA_gt_a hB_gt_b hB_gt_A h3A h3B
    (not_three_dvd_two_pow (n - 1)) (not_three_dvd_two_pow (m - 1))
    (by rw [← pow_add]; exact not_three_dvd_two_pow _)
    hbA_ne_B hbA_ne_aB
  -- Map each normal subgroup of `PerfectAffineGroup k` to its index in `Fin 3`.
  have hcls_n : ∀ N : Subgroup (PerfectAffineGroup n), N.Normal →
      ∃ i : Fin 3, N = ![⊥, Vn, ⊤] i ∧
        Nat.card N = ![1, 2 ^ (n - 1), 2 ^ (n - 1) * (n.factorial / 2)] i := by
    intro N hN
    rcases @normal_subgroups_perfectAffineGroup n hn hodd_n N hN with rfl | rfl | rfl
    · exact ⟨0, rfl, Subgroup.card_bot⟩
    · exact ⟨1, rfl, hcard_Vn⟩
    · exact ⟨2, rfl, hcard_top_n⟩
  have hcls_m : ∀ N : Subgroup (PerfectAffineGroup m), N.Normal →
      ∃ j : Fin 3, N = ![⊥, Vm, ⊤] j ∧
        Nat.card N = ![1, 2 ^ (m - 1), 2 ^ (m - 1) * (m.factorial / 2)] j := by
    intro N hN
    rcases @normal_subgroups_perfectAffineGroup m hm hodd_m N hN with rfl | rfl | rfl
    · exact ⟨0, rfl, Subgroup.card_bot⟩
    · exact ⟨1, rfl, hcard_Vm⟩
    · exact ⟨2, rfl, hcard_top_m⟩
  -- Property D via `hasPropertyD_prod_iff_of_everyQuotientCenterless`.
  have hD : HasPropertyD (PerfectAffineGroup n × PerfectAffineGroup m) := by
    rw [hasPropertyD_prod_iff_of_everyQuotientCenterless
      (everyQuotientCenterless_perfectAffineGroup hn hodd_n)]
    intro N₁ N₁' N₂ N₂' hN₁ hN₁' hN₂ hN₂' hcard
    obtain ⟨i₁, hi₁, hc₁⟩ := hcls_n N₁ hN₁
    obtain ⟨i₁', hi₁', hc₁'⟩ := hcls_n N₁' hN₁'
    obtain ⟨j₂, hj₂, hc₂⟩ := hcls_m N₂ hN₂
    obtain ⟨j₂', hj₂', hc₂'⟩ := hcls_m N₂' hN₂'
    rw [hc₁, hc₁', hc₂, hc₂'] at hcard
    have hij : (i₁, j₂) = (i₁', j₂') := h9inj hcard
    cases hij
    exact ⟨hi₁.trans hi₁'.symm, hj₂.trans hj₂'.symm⟩
  -- Perfectness: `[G_n × G_m, G_n × G_m] = ⊤`.
  have hcomm_prod : commutator (PerfectAffineGroup n × PerfectAffineGroup m) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have hx : x ∈ commutator (PerfectAffineGroup n) := by rw [hcomm_n]; trivial
    have hy : y ∈ commutator (PerfectAffineGroup m) := by rw [hcomm_m]; trivial
    have h1 : (x, (1 : PerfectAffineGroup m)) ∈
        commutator (PerfectAffineGroup n × PerfectAffineGroup m) := by
      have hle : (commutator (PerfectAffineGroup n)).map
            (MonoidHom.inl (PerfectAffineGroup n) (PerfectAffineGroup m)) ≤
          commutator (PerfectAffineGroup n × PerfectAffineGroup m) := by
        change Subgroup.map (MonoidHom.inl (PerfectAffineGroup n) (PerfectAffineGroup m)) ⁅⊤, ⊤⁆ ≤
          ⁅⊤, ⊤⁆
        rw [Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact hle ⟨x, hx, rfl⟩
    have h2 : ((1 : PerfectAffineGroup n), y) ∈
        commutator (PerfectAffineGroup n × PerfectAffineGroup m) := by
      have hle : (commutator (PerfectAffineGroup m)).map
            (MonoidHom.inr (PerfectAffineGroup n) (PerfectAffineGroup m)) ≤
          commutator (PerfectAffineGroup n × PerfectAffineGroup m) := by
        change Subgroup.map (MonoidHom.inr (PerfectAffineGroup n) (PerfectAffineGroup m)) ⁅⊤, ⊤⁆ ≤
          ⁅⊤, ⊤⁆
        rw [Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact hle ⟨y, hy, rfl⟩
    have heq : (x, (1 : PerfectAffineGroup m)) * ((1 : PerfectAffineGroup n), y) = (x, y) := by
      ext <;> simp
    rw [← heq]
    exact Subgroup.mul_mem _ h1 h2
  -- Centerlessness: `Z(G_n × G_m) = ⊥`.
  have hZ_prod : Subgroup.center (PerfectAffineGroup n × PerfectAffineGroup m) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    rw [Subgroup.mem_bot]
    have hx : x ∈ Subgroup.center (PerfectAffineGroup n) := by
      rw [Subgroup.mem_center_iff]
      intro a
      exact congrArg Prod.fst (Subgroup.mem_center_iff.mp hxy (a, 1))
    have hy : y ∈ Subgroup.center (PerfectAffineGroup m) := by
      rw [Subgroup.mem_center_iff]
      intro b
      exact congrArg Prod.snd (Subgroup.mem_center_iff.mp hxy (1, b))
    rw [hZ_n, Subgroup.mem_bot] at hx
    rw [hZ_m, Subgroup.mem_bot] at hy
    exact Prod.ext hx hy
  -- Two distinct minimal normal abelian subgroups: `V_n × ⊥` and `⊥ × V_m`.
  have hVn_norm : Vn.Normal := by
    constructor
    rintro _ ⟨v, rfl⟩ g
    refine ⟨g.left * permAction n g.right v * g.left⁻¹, SemidirectProduct.ext ?_ ?_⟩ <;>
      simp [mul_assoc]
  have hVm_norm : Vm.Normal := by
    constructor
    rintro _ ⟨v, rfl⟩ g
    refine ⟨g.left * permAction m g.right v * g.left⁻¹, SemidirectProduct.ext ?_ ?_⟩ <;>
      simp [mul_assoc]
  let V₁ : Subgroup (PerfectAffineGroup n × PerfectAffineGroup m) := Vn.prod ⊥
  let V₂ : Subgroup (PerfectAffineGroup n × PerfectAffineGroup m) := (⊥ : Subgroup _).prod Vm
  have hV₁_ne : V₁ ≠ ⊥ := by
    intro h
    have hc : Nat.card V₁ = 1 := by rw [h, Subgroup.card_bot]
    have hc' : Nat.card V₁ = 2 ^ (n - 1) := by
      have : Nat.card V₁ = Nat.card Vn * Nat.card (⊥ : Subgroup (PerfectAffineGroup m)) := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (Subgroup.prodEquiv Vn ⊥).toEquiv
      rw [this, hcard_Vn, Subgroup.card_bot, mul_one]
    omega
  have hV₂_ne : V₂ ≠ ⊥ := by
    intro h
    have hc : Nat.card V₂ = 1 := by rw [h, Subgroup.card_bot]
    have hc' : Nat.card V₂ = 2 ^ (m - 1) := by
      have : Nat.card V₂ = Nat.card (⊥ : Subgroup (PerfectAffineGroup n)) * Nat.card Vm := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (Subgroup.prodEquiv ⊥ Vm).toEquiv
      rw [this, hcard_Vm, Subgroup.card_bot, one_mul]
    omega
  have hV₁_min : IsMinimalNormal V₁ := by
    refine ⟨normal_prod hVn_norm inferInstance, hV₁_ne, fun K hK hKlt => ?_⟩
    have hsp := normal_eq_prod_of_everyQuotientCenterless
      (everyQuotientCenterless_perfectAffineGroup hn hodd_n) K hK
    have hK1 : (K.comap (MonoidHom.inl _ _)).Normal := normal_comap _ hK
    have hK2 : (K.comap (MonoidHom.inr _ _)).Normal := normal_comap _ hK
    rcases @normal_subgroups_perfectAffineGroup n hn hodd_n _ hK1 with h1 | h1 | h1 <;>
    rcases @normal_subgroups_perfectAffineGroup m hm hodd_m _ hK2 with h2 | h2 | h2
    · rw [hsp, h1, h2]; ext ⟨x, y⟩; simp
    · exfalso
      have hle : V₂ ≤ V₁ := by
        calc V₂ = (⊥ : Subgroup _).prod Vm := rfl
          _ = K := by rw [hsp, h1, h2]
          _ ≤ V₁ := hKlt.le
      apply hV₂_ne
      rw [eq_bot_iff]
      rintro ⟨x, y⟩ hxy
      have hxy1 := hle hxy
      simp [V₁, V₂] at hxy hxy1 ⊢
      exact ⟨hxy.1, hxy1.2⟩
    · exfalso
      have hle : ((⊥ : Subgroup _).prod ⊤) ≤ V₁ := by
        calc (⊥ : Subgroup _).prod ⊤ = K := by rw [hsp, h1, h2]
          _ ≤ V₁ := hKlt.le
      have hle2 : V₂ ≤ V₁ := le_trans (Subgroup.prod_mono le_rfl le_top) hle
      apply hV₂_ne
      rw [eq_bot_iff]
      rintro ⟨x, y⟩ hxy
      have hxy1 := hle2 hxy
      simp [V₁, V₂] at hxy hxy1 ⊢
      exact ⟨hxy.1, hxy1.2⟩
    · exfalso; exact hKlt.ne (by rw [hsp, h1, h2])
    · exfalso
      have hle : V₁ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono le_rfl bot_le
      exact hKlt.not_ge hle
    · exfalso
      have hle : V₁ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono le_rfl bot_le
      exact hKlt.not_ge hle
    · exfalso
      have hle : V₁ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono le_top bot_le
      exact hKlt.not_ge hle
    · exfalso
      have hle : V₁ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono le_top bot_le
      exact hKlt.not_ge hle
    · exfalso
      have hle : V₁ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono le_top bot_le
      exact hKlt.not_ge hle
  have hV₂_min : IsMinimalNormal V₂ := by
    refine ⟨normal_prod inferInstance hVm_norm, hV₂_ne, fun K hK hKlt => ?_⟩
    have hsp := normal_eq_prod_of_everyQuotientCenterless
      (everyQuotientCenterless_perfectAffineGroup hn hodd_n) K hK
    have hK1 : (K.comap (MonoidHom.inl _ _)).Normal := normal_comap _ hK
    have hK2 : (K.comap (MonoidHom.inr _ _)).Normal := normal_comap _ hK
    rcases @normal_subgroups_perfectAffineGroup n hn hodd_n _ hK1 with h1 | h1 | h1 <;>
    rcases @normal_subgroups_perfectAffineGroup m hm hodd_m _ hK2 with h2 | h2 | h2
    · rw [hsp, h1, h2]; ext ⟨x, y⟩; simp
    · exfalso; exact hKlt.ne (by rw [hsp, h1, h2])
    · exfalso
      have hle : V₂ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono le_rfl le_top
      exact hKlt.not_ge hle
    · exfalso
      have hle : V₁ ≤ V₂ := by
        calc V₁ = Vn.prod ⊥ := rfl
          _ = K := by rw [hsp, h1, h2]
          _ ≤ V₂ := hKlt.le
      apply hV₁_ne
      rw [eq_bot_iff]
      rintro ⟨x, y⟩ hxy
      have hxy2 := hle hxy
      simp [V₁, V₂] at hxy hxy2 ⊢
      exact ⟨hxy2.1, hxy.2⟩
    · exfalso
      have hle : V₂ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono bot_le le_rfl
      exact hKlt.not_ge hle
    · exfalso
      have hle : V₂ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono bot_le le_top
      exact hKlt.not_ge hle
    · exfalso
      have hle : (⊤ : Subgroup _).prod ⊥ ≤ V₂ := by
        calc (⊤ : Subgroup _).prod ⊥ = K := by rw [hsp, h1, h2]
          _ ≤ V₂ := hKlt.le
      have hle1 : V₁ ≤ V₂ := le_trans (Subgroup.prod_mono le_top le_rfl) hle
      apply hV₁_ne
      rw [eq_bot_iff]
      rintro ⟨x, y⟩ hxy
      have hxy2 := hle1 hxy
      simp [V₁, V₂] at hxy hxy2 ⊢
      exact ⟨hxy2.1, hxy.2⟩
    · exfalso
      have hle : V₂ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono bot_le le_rfl
      exact hKlt.not_ge hle
    · exfalso
      have hle : V₂ ≤ K := by rw [hsp, h1, h2]; exact Subgroup.prod_mono bot_le le_top
      exact hKlt.not_ge hle
  have hV₁_ne_V₂ : V₁ ≠ V₂ := by
    intro h
    apply hV₁_ne
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    have hxy2 : (x, y) ∈ V₂ := h ▸ hxy
    simp [V₁, V₂] at hxy hxy2 ⊢
    exact ⟨hxy2.1, hxy.2⟩
  have hV₁_ab : IsMulCommutative V₁ := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨⟨u, hu⟩, h1a⟩ := a.2
    obtain ⟨⟨v, hv⟩, h1b⟩ := b.2
    apply Subtype.ext
    apply Prod.ext
    · change a.1.1 * b.1.1 = b.1.1 * a.1.1
      rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm]
    · simp at h1a h1b
      change a.1.2 * b.1.2 = b.1.2 * a.1.2
      rw [h1a, h1b]
  have hV₂_ab : IsMulCommutative V₂ := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨h1a, ⟨u, hu⟩⟩ := a.2
    obtain ⟨h1b, ⟨v, hv⟩⟩ := b.2
    apply Subtype.ext
    apply Prod.ext
    · simp at h1a h1b
      change a.1.1 * b.1.1 = b.1.1 * a.1.1
      rw [h1a, h1b]
    · change a.1.2 * b.1.2 = b.1.2 * a.1.2
      rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm]
  exact ⟨hG_card, hD, hcomm_prod, hZ_prod, V₁, V₂, hV₁_min, hV₂_min, hV₁_ne_V₂, hV₁_ab, hV₂_ab⟩

/-- For every pair of odd integers `5 ≤ n < m`, there exists a finite centerless perfect group of
order `(2^(n - 1) * (n! / 2)) * (2^(m - 1) * (m! / 2))` with property `D` and two distinct minimal
normal abelian subgroups. -/
theorem exists_nonmonolithic_perfect_propertyD_family (n m : ℕ) (hn : 5 ≤ n) (hnm : n < m)
    (hodd_n : Odd n) (hodd_m : Odd m) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = (2 ^ (n - 1) * (n.factorial / 2)) * (2 ^ (m - 1) * (m.factorial / 2)) ∧
      HasPropertyD G ∧
      commutator G = ⊤ ∧
      Subgroup.center G = ⊥ ∧
      ∃ V₁ V₂ : Subgroup G,
        IsMinimalNormal V₁ ∧ IsMinimalNormal V₂ ∧ V₁ ≠ V₂ ∧
        IsMulCommutative V₁ ∧ IsMulCommutative V₂ := by
  have : Finite (PerfectAffineGroup n) := finite_perfectAffineGroup' n
  have : Finite (PerfectAffineGroup m) := finite_perfectAffineGroup' m
  exact ⟨PerfectAffineGroup n × PerfectAffineGroup m, inferInstance, inferInstance,
    perfectAffineGroup_prod_properties hn hnm hodd_n hodd_m⟩

end PerfectAffineProd

end TruthMines.PropertyD
