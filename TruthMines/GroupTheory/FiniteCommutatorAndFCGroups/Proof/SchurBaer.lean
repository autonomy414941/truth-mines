/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Statement

import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Transfer

set_option autoImplicit false

/-!
# Proofs of Schur's Theorem and Baer's Theorem

This file establishes:
- General Three Subgroups Lemma modulo a normal subgroup, together with the
  commutator bounds between the lower and upper central series;
- A unified transfer lemma (`finite_commutator_top_of_finiteIndex_center_subgroupOf`)
  proving that if `K ◁ G` has `[K : K ∩ Z(G)] < ∞` and `⁅K, H⁆ = ⊥` for some
  finite-index subgroup `H ≤ G`, then `⁅K, ⊤⁆` is finite;
- Schur's Theorem (1904; Robinson 1996, Theorem 10.1.4);
- Baer's Theorem (1952; Robinson 1996, Theorem 14.5.1).
-/

public section

namespace TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof

open Subgroup
open scoped commutatorElement

/-- **Three Subgroups Lemma modulo a normal subgroup**: if `N ◁ G`,
`⁅⁅H₂, H₃⁆, H₁⁆ ≤ N`, and `⁅⁅H₃, H₁⁆, H₂⁆ ≤ N`, then `⁅⁅H₁, H₂⁆, H₃⁆ ≤ N`. -/
lemma commutator_commutator_le_of_rotate {G : Type*} [Group G]
    {H₁ H₂ H₃ N : Subgroup G} [N.Normal]
    (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) :
    ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  let π := QuotientGroup.mk' N
  have hmap : ∀ A : Subgroup G, A ≤ N ↔ A.map π = ⊥ := fun A => by
    rw [eq_bot_iff, Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  rw [hmap, Subgroup.map_commutator, Subgroup.map_commutator]
  refine Subgroup.commutator_commutator_eq_bot_of_rotate ?_ ?_
  · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, ← hmap]; exact h1
  · rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, ← hmap]; exact h2

/-- Commutator bound within the lower central series:
`⁅γ_{a+1}(G), γ_{b+1}(G)⁆ ≤ γ_{a+b+2}(G)` (in Mathlib's 0-indexed convention). -/
lemma commutator_lowerCentralSeries_le {G : Type*} [Group G] (a b : ℕ) :
    ⁅lowerCentralSeries (⊤ : Subgroup G) a, lowerCentralSeries (⊤ : Subgroup G) b⁆ ≤
      lowerCentralSeries (⊤ : Subgroup G) (a + b + 1) := by
  induction b generalizing a with
  | zero =>
    rw [lowerCentralSeries_zero, add_zero, ← lowerCentralSeries_succ]
  | succ b ih =>
    rw [lowerCentralSeries_succ, Subgroup.commutator_comm (lowerCentralSeries ⊤ a)]
    have h1 : ⁅⁅(⊤ : Subgroup G), lowerCentralSeries (⊤ : Subgroup G) a⁆,
        lowerCentralSeries (⊤ : Subgroup G) b⁆ ≤
        lowerCentralSeries (⊤ : Subgroup G) (a + (b + 1) + 1) := by
      rw [Subgroup.commutator_comm (⊤ : Subgroup G), ← lowerCentralSeries_succ]
      have := ih (a + 1)
      rwa [show a + 1 + b + 1 = a + (b + 1) + 1 by omega] at this
    have h2 : ⁅⁅lowerCentralSeries (⊤ : Subgroup G) a, lowerCentralSeries (⊤ : Subgroup G) b⁆,
        (⊤ : Subgroup G)⁆ ≤
        lowerCentralSeries (⊤ : Subgroup G) (a + (b + 1) + 1) := by
      calc ⁅⁅lowerCentralSeries (⊤ : Subgroup G) a, lowerCentralSeries (⊤ : Subgroup G) b⁆, ⊤⁆
          ≤ ⁅lowerCentralSeries (⊤ : Subgroup G) (a + b + 1), ⊤⁆ :=
            Subgroup.commutator_mono_left (ih a)
        _ = lowerCentralSeries (⊤ : Subgroup G) (a + (b + 1) + 1) := by
            rw [← lowerCentralSeries_succ, show a + b + 1 + 1 = a + (b + 1) + 1 by omega]
    exact commutator_commutator_le_of_rotate h1 h2

/-- Commutator bound between the lower and upper central series:
`⁅γ_{a+1}(G), Z_m(G)⁆ ≤ Z_{m - (a + 1)}(G)` (with truncated subtraction on `ℕ`). -/
lemma commutator_lowerCentralSeries_upperCentralSeries_le {G : Type*} [Group G] (a m : ℕ) :
    ⁅lowerCentralSeries (⊤ : Subgroup G) a, upperCentralSeries G m⁆ ≤
      upperCentralSeries G (m - (a + 1)) := by
  induction a generalizing m with
  | zero =>
    rw [lowerCentralSeries_zero, Subgroup.commutator_comm]
    cases m with
    | zero => simp [upperCentralSeries_zero]
    | succ m =>
      simpa using Subgroup.commutator_upperCentralSeries_top_le (G := G) m
  | succ a ih =>
    rw [lowerCentralSeries_succ]
    have h1 : ⁅⁅(⊤ : Subgroup G), upperCentralSeries G m⁆,
        lowerCentralSeries (⊤ : Subgroup G) a⁆ ≤
        upperCentralSeries G (m - (a + 1 + 1)) := by
      rw [Subgroup.commutator_comm (⊤ : Subgroup G), Subgroup.commutator_comm]
      cases m with
      | zero => simp [upperCentralSeries_zero]
      | succ m =>
        calc ⁅lowerCentralSeries (⊤ : Subgroup G) a, ⁅upperCentralSeries G (m + 1), ⊤⁆⁆
            ≤ ⁅lowerCentralSeries (⊤ : Subgroup G) a, upperCentralSeries G m⁆ :=
              Subgroup.commutator_mono_right
                (Subgroup.commutator_upperCentralSeries_top_le (G := G) m)
          _ ≤ upperCentralSeries G (m - (a + 1)) := ih m
          _ = upperCentralSeries G (m + 1 - (a + 1 + 1)) := by
              congr 1; omega
    have h2 : ⁅⁅upperCentralSeries G m, lowerCentralSeries (⊤ : Subgroup G) a⁆,
        (⊤ : Subgroup G)⁆ ≤
        upperCentralSeries G (m - (a + 1 + 1)) := by
      rw [Subgroup.commutator_comm (upperCentralSeries G m)]
      calc ⁅⁅lowerCentralSeries (⊤ : Subgroup G) a, upperCentralSeries G m⁆, ⊤⁆
          ≤ ⁅upperCentralSeries G (m - (a + 1)), ⊤⁆ :=
            Subgroup.commutator_mono_left (ih m)
        _ ≤ upperCentralSeries G (m - (a + 1 + 1)) := by
            cases h : m - (a + 1) with
            | zero => simp [upperCentralSeries_zero]
            | succ r =>
              have hr : r = m - (a + 1 + 1) := by omega
              rw [← hr]
              exact Subgroup.commutator_upperCentralSeries_top_le (G := G) r
    exact commutator_commutator_le_of_rotate h1 h2

/-- Pulling back a finite-index subgroup along any group homomorphism yields a
finite-index subgroup. -/
lemma finiteIndex_comap {G H : Type*} [Group G] [Group H]
    (f : G →* H) (K : Subgroup H) [K.FiniteIndex] : (K.comap f).FiniteIndex := by
  have : Finite (H ⧸ K) := K.finite_quotient_of_finiteIndex
  let φ : G ⧸ K.comap f → H ⧸ K :=
    Quotient.lift (fun g => QuotientGroup.mk (f g)) (fun a b hab => by
      have hab' : a⁻¹ * b ∈ K.comap f := QuotientGroup.leftRel_apply.mp hab
      apply Quotient.sound
      change (QuotientGroup.leftRel K) (f a) (f b)
      rw [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
      exact hab')
  have hφ : Function.Injective φ := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        have h : (f a)⁻¹ * f b ∈ K := QuotientGroup.leftRel_apply.mp (Quotient.exact hxy)
        change (QuotientGroup.leftRel (K.comap f)) a b
        rw [QuotientGroup.leftRel_apply]
        change f (a⁻¹ * b) ∈ K
        simpa [map_mul, map_inv] using h
  have : Finite (G ⧸ K.comap f) := Finite.of_injective φ hφ
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A group with a finite subgroup of finite index is finite. -/
lemma finite_of_finite_subgroup_of_finiteIndex {G : Type*} [Group G]
    (H : Subgroup G) [Finite H] [H.FiniteIndex] : Finite G := by
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  let ψ : (G ⧸ H) × H → G := fun p => Quotient.out p.1 * (p.2 : G)
  have hψ : Function.Surjective ψ := by
    intro g
    have hq : QuotientGroup.mk (s := H) (Quotient.out (QuotientGroup.mk (s := H) g)) =
        QuotientGroup.mk (s := H) g := Quotient.out_eq _
    have hmem : (Quotient.out (QuotientGroup.mk (s := H) g))⁻¹ * g ∈ H :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
    refine ⟨(QuotientGroup.mk g, ⟨_, hmem⟩), ?_⟩
    simp [ψ]
  exact Finite.of_surjective ψ hψ

/-- A finitely generated commutative group of positive finite exponent is finite. -/
private lemma finite_of_fg_comm_of_pow_eq_one {A : Type*} [CommGroup A] [Group.FG A]
    {m : ℕ} (hm : 0 < m) (hpow : ∀ a : A, a ^ m = 1) : Finite A := by
  by_cases hm1 : m = 1
  · subst hm1
    have : Subsingleton A := ⟨fun a b => by
      have ha := hpow a; have hb := hpow b; simp_all⟩
    infer_instance
  have hm2 : 1 < m := by omega
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG (G := A)
  classical
  let f : (S → Fin m) → A := fun e => ∏ s : S, (s : A) ^ (e s : ℕ)
  have hf_surj : Function.Surjective f := by
    let P : Subgroup A :=
      { carrier := Set.range f
        one_mem' := ⟨fun _ => ⟨0, hm⟩, by simp [f]⟩
        mul_mem' := by
          rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
          refine ⟨fun s => ⟨((e₁ s : ℕ) + (e₂ s : ℕ)) % m, Nat.mod_lt _ hm⟩, ?_⟩
          simp only [f, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [← pow_add]
          have hdiv := (Nat.div_add_mod ((e₁ s : ℕ) + (e₂ s : ℕ)) m).symm
          calc (s : A) ^ (((e₁ s : ℕ) + (e₂ s : ℕ)) % m)
              = ((s : A) ^ m) ^ (((e₁ s : ℕ) + (e₂ s : ℕ)) / m) *
                  (s : A) ^ (((e₁ s : ℕ) + (e₂ s : ℕ)) % m) := by
                rw [hpow (s : A), one_pow, one_mul]
            _ = (s : A) ^ ((e₁ s : ℕ) + (e₂ s : ℕ)) := by
                rw [← pow_mul, ← pow_add, ← hdiv]
        inv_mem' := by
          rintro _ ⟨e, rfl⟩
          refine ⟨fun s => ⟨(m - (e s : ℕ)) % m, Nat.mod_lt _ hm⟩, ?_⟩
          simp only [f, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← pow_add]
          by_cases h0 : (e s : ℕ) = 0
          · simp [h0]
          · have hlt : (e s : ℕ) < m := (e s).isLt
            have hsub : m - (e s : ℕ) < m := by omega
            rw [Nat.mod_eq_of_lt hsub, show m - (e s : ℕ) + (e s : ℕ) = m by omega, hpow] }
    have htop : P = ⊤ := by
      rw [eq_top_iff, ← hS, Subgroup.closure_le]
      intro a ha
      refine ⟨fun s => if s = ⟨a, ha⟩ then ⟨1, hm2⟩ else ⟨0, hm⟩, ?_⟩
      simp only [f]
      rw [Finset.prod_eq_single ⟨a, ha⟩]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro a
    change a ∈ P
    rw [htop]
    trivial
  exact Finite.of_surjective f hf_surj

/-- Unified transfer lemma behind Schur's and Baer's theorems:
if `K ◁ G`, `H ≤ G` has finite index with `⁅K, H⁆ = ⊥`, and `K ∩ Z(G)` has
finite index in `K`, then `⁅K, ⊤⁆` is finite. -/
private lemma finite_commutator_top_of_finiteIndex_center_subgroupOf {G : Type*} [Group G]
    (K H : Subgroup G) [K.Normal] [H.FiniteIndex]
    (hZ : ((Subgroup.center G).subgroupOf K).FiniteIndex)
    (hKH : ⁅K, H⁆ = ⊥) :
    Finite (⁅K, (⊤ : Subgroup G)⁆ : Subgroup G) := by
  let Z : Subgroup K := (Subgroup.center G).subgroupOf K
  have : Z.FiniteIndex := hZ
  have : Finite (K ⧸ Z) := Z.finite_quotient_of_finiteIndex
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  -- Step 1: The generating set `{⁅x, g⁆ | x ∈ K, g ∈ G}` of `⁅K, ⊤⁆` is finite.
  have hcomm_H : ∀ x ∈ K, ∀ h ∈ H, ⁅x, h⁆ = 1 := fun x hx h hh => by
    have : ⁅x, h⁆ ∈ ⁅K, H⁆ := Subgroup.commutator_mem_commutator hx hh
    rwa [hKH, Subgroup.mem_bot] at this
  let φ : (K ⧸ Z) × (G ⧸ H) → G := fun p =>
    Quotient.liftOn₂' p.1 p.2 (fun (x : K) (g : G) => ⁅(x : G), g⁆) (by
      intro x₁ g₁ x₂ g₂ hx hg
      rw [QuotientGroup.leftRel_apply] at hx hg
      have hz : (x₁ : G)⁻¹ * (x₂ : G) ∈ Subgroup.center G := hx
      have hxz : (x₂ : G) = (x₁ : G) * ((x₁ : G)⁻¹ * (x₂ : G)) := by group
      have hgh : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      have hc1 : ∀ a b c : G, c ∈ Subgroup.center G → ⁅a * c, b⁆ = ⁅a, b⁆ := by
        intro a b c hc
        have hbc : b * c = c * b := Subgroup.mem_center_iff.mp hc b
        simp only [commutatorElement_def]
        calc a * c * b * (a * c)⁻¹ * b⁻¹
            = a * (c * b) * c⁻¹ * a⁻¹ * b⁻¹ := by group
          _ = a * (b * c) * c⁻¹ * a⁻¹ * b⁻¹ := by rw [← hbc]
          _ = a * b * a⁻¹ * b⁻¹ := by group
      have hc2 : ⁅(x₁ : G), g₁ * (g₁⁻¹ * g₂)⁆ = ⁅(x₁ : G), g₁⁆ := by
        rw [commutatorElement_mul_right_eq_mul_conj, hcomm_H _ x₁.2 _ hg]
        simp
      rw [hxz, hc1 _ _ _ hz, hgh, hc2])
  let S : Set G := {w : G | ∃ x ∈ K, ∃ g : G, ⁅x, g⁆ = w}
  have hS_sub : S ⊆ Set.range φ := by
    rintro w ⟨x, hx, g, rfl⟩
    exact ⟨(QuotientGroup.mk ⟨x, hx⟩, QuotientGroup.mk g), rfl⟩
  have hS_fin : S.Finite := (Set.finite_range φ).subset hS_sub
  let M : Subgroup G := ⁅K, (⊤ : Subgroup G)⁆
  have hM_eq : M = Subgroup.closure S := by
    change ⁅K, (⊤ : Subgroup G)⁆ = Subgroup.closure S
    rw [Subgroup.commutator_def]
    congr 1
    ext w
    simp [S]
  have : Group.FG M := by
    rw [hM_eq]
    have : Finite S := hS_fin.to_subtype
    exact Group.closure_finite_fg S
  -- Step 2: `M ≤ K`, and `ZM := center(G) ∩ M` has finite index in `M`, hence is FG abelian.
  have hMK : M ≤ K := Subgroup.commutator_le_left K ⊤
  let ZM : Subgroup M := (Subgroup.center G).subgroupOf M
  have hZM_eq : ZM = Z.comap (Subgroup.inclusion hMK) := by
    ext x; rfl
  have : ZM.FiniteIndex := by
    rw [hZM_eq]
    exact finiteIndex_comap (Subgroup.inclusion hMK) Z
  have : Group.FG ZM := Subgroup.fg_of_index_ne_zero ZM
  let _ : CommGroup ZM :=
    { (inferInstance : Group ZM) with
      mul_comm := fun a b => Subtype.ext <| Subtype.ext <|
        (Subgroup.mem_center_iff.mp a.2 (b : G)).symm }
  -- Step 3: Transfer `τ : K →* Z` kills `M` and acts by `x ↦ x ^ Z.index`.
  let _ : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b => Subtype.ext <| Subtype.ext <|
        (Subgroup.mem_center_iff.mp a.2 (b : G)).symm }
  let τ : K →* Z := MonoidHom.transfer (MonoidHom.id Z)
  have hτ_apply : ∀ x : K, ((τ x : K) : G) = (x : G) ^ Z.index := by
    intro x
    have hpow := MonoidHom.transfer_eq_pow (MonoidHom.id Z) x (fun k g₀ hk => by
      apply Subtype.ext
      have hcz : ((g₀⁻¹ * x ^ k * g₀ : K) : G) ∈ Subgroup.center G := hk
      have hcomm := Subgroup.mem_center_iff.mp hcz (g₀ : G)
      push_cast at hcomm ⊢
      calc (g₀ : G)⁻¹ * (x : G) ^ k * (g₀ : G)
          = (g₀ : G) * ((g₀ : G)⁻¹ * (x : G) ^ k * (g₀ : G)) * (g₀ : G)⁻¹ := by
            rw [hcomm]; group
        _ = (x : G) ^ k := by group)
    have hval := congrArg (fun z : Z => ((z : K) : G)) hpow
    simpa [τ] using hval
  have hM_ker : M.subgroupOf K ≤ τ.ker := by
    rw [show M.subgroupOf K = Subgroup.closure ((K.subtype) ⁻¹' S) from by
      apply le_antisymm
      · intro x hx
        have hx' : (x : G) ∈ Subgroup.closure S := hM_eq ▸ hx
        refine Subgroup.closure_induction
          (p := fun g hg => ∀ hK : g ∈ K, (⟨g, hK⟩ : K) ∈ Subgroup.closure (K.subtype ⁻¹' S))
          ?_ ?_ ?_ ?_ hx' x.2
        · intro g hg hK; exact Subgroup.subset_closure hg
        · intro _; exact Subgroup.one_mem _
        · intro a b ha hb iha ihb hK
          have haK : a ∈ K := hMK (hM_eq.symm ▸ ha)
          have hbK : b ∈ K := hMK (hM_eq.symm ▸ hb)
          exact Subgroup.mul_mem _ (iha haK) (ihb hbK)
        · intro a ha iha hK
          have haK : a ∈ K := hMK (hM_eq.symm ▸ ha)
          exact Subgroup.inv_mem _ (iha haK)
      · rw [Subgroup.closure_le]
        intro x hx
        exact hM_eq.symm ▸ Subgroup.subset_closure hx]
    rw [Subgroup.closure_le]
    rintro x ⟨a, haK, g, hax⟩
    change τ x = 1
    let aK : K := ⟨a, haK⟩
    let bK : K := ⟨g * a * g⁻¹, ‹K.Normal›.conj_mem a haK g⟩
    have hx_eq : x = aK * bK⁻¹ := by
      apply Subtype.ext
      have hax' : ⁅a, g⁆ = (x : G) := hax
      change (x : G) = a * (g * a * g⁻¹)⁻¹
      rw [← hax', commutatorElement_def]
      group
    rw [hx_eq, map_mul, map_inv, mul_inv_eq_one]
    apply Subtype.ext; apply Subtype.ext
    rw [hτ_apply aK, hτ_apply bK]
    have hpow_center : (aK : G) ^ Z.index ∈ Subgroup.center G := by
      rw [← hτ_apply aK]
      exact (τ aK).2
    change a ^ Z.index = (g * a * g⁻¹) ^ Z.index
    rw [conj_pow]
    have hcomm := Subgroup.mem_center_iff.mp hpow_center g
    change g * a ^ Z.index = a ^ Z.index * g at hcomm
    calc a ^ Z.index = g * (a ^ Z.index) * g⁻¹ := by
          rw [hcomm]; group
      _ = g * a ^ Z.index * g⁻¹ := rfl
  -- Step 4: Every element of `ZM` has order dividing `Z.index > 0`, so `ZM` and `M` are finite.
  have hm_pos : 0 < Z.index := Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp hZ)
  have hZM_pow : ∀ z : ZM, z ^ Z.index = 1 := by
    intro z
    apply Subtype.ext; apply Subtype.ext
    have hzK : ((z : M) : G) ∈ K := hMK z.1.2
    have hzM : (⟨((z : M) : G), hzK⟩ : K) ∈ M.subgroupOf K := z.1.2
    have hker : τ ⟨((z : M) : G), hzK⟩ = 1 := hM_ker hzM
    have hval := congrArg (fun w : Z => ((w : K) : G)) hker
    rw [hτ_apply] at hval
    simpa using hval
  have : Finite ZM := finite_of_fg_comm_of_pow_eq_one hm_pos hZM_pow
  exact finite_of_finite_subgroup_of_finiteIndex ZM

/-- Internal Schur helper used by `Proof.DietzmannFC` and `Proof.NeumannBFC`
(compare `Mathlib.GroupTheory.Schreier` for
`[Finite (commutatorSet G)] : Finite (_root_.commutator G)`). -/
theorem schur_finite_commutator_of_finite_central_index
    (G : Type*) [Group G] (hZ : (Subgroup.center G).FiniteIndex) :
    Finite (_root_.commutator G) := by
  have : (Subgroup.center G).FiniteIndex := hZ
  have hZtop : ((Subgroup.center G).subgroupOf (⊤ : Subgroup G)).FiniteIndex :=
    finiteIndex_comap (⊤ : Subgroup G).subtype (Subgroup.center G)
  have hfin := finite_commutator_top_of_finiteIndex_center_subgroupOf
    (⊤ : Subgroup G) (Subgroup.center G) hZtop (Subgroup.commutator_center_right ⊤)
  rwa [show ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = _root_.commutator G from rfl] at hfin

/-- **Baer's Theorem** (Baer 1952; Robinson 1996, Theorem 14.5.1). -/
theorem baer_finite_lower_central_of_finite_upper_central_index :
    Claim.baer_finite_lower_central_of_finite_upper_central_index := by
  intro G _ k
  induction k generalizing G with
  | zero =>
    intro h0
    have : (⊥ : Subgroup G).FiniteIndex := by rwa [upperCentralSeries_zero] at h0
    have : Finite (G ⧸ (⊥ : Subgroup G)) := (⊥ : Subgroup G).finite_quotient_of_finiteIndex
    have : Finite G :=
      Finite.of_equiv (G ⧸ (⊥ : Subgroup G)) (QuotientGroup.quotientBot.toEquiv)
    rw [lowerCentralSeries_zero]
    infer_instance
  | succ k ih =>
    intro hk1
    have : (upperCentralSeries G (k + 1)).FiniteIndex := hk1
    let π := QuotientGroup.mk' (Subgroup.center G)
    have hcomap : (upperCentralSeries (G ⧸ Subgroup.center G) k).comap π =
        upperCentralSeries G (k + 1) :=
      Subgroup.comap_upperCentralSeries_quotient_center k
    have hQk : (upperCentralSeries (G ⧸ Subgroup.center G) k).FiniteIndex := by
      rw [Subgroup.finiteIndex_iff]
      have hidx := Subgroup.index_comap_of_surjective
        (H := upperCentralSeries (G ⧸ Subgroup.center G) k) (QuotientGroup.mk'_surjective _)
      rw [hcomap] at hidx
      rw [← hidx]
      exact Subgroup.finiteIndex_iff.mp hk1
    have hQfin : Finite (lowerCentralSeries (⊤ : Subgroup (G ⧸ Subgroup.center G)) k) :=
      ih (G ⧸ Subgroup.center G) hQk
    let K : Subgroup G := lowerCentralSeries (⊤ : Subgroup G) k
    have hKmap : K.map π = lowerCentralSeries (⊤ : Subgroup (G ⧸ Subgroup.center G)) k := by
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
    have : Finite (K.map π) := by rwa [hKmap]
    have hZK : ((Subgroup.center G).subgroupOf K).FiniteIndex := by
      have hker : (π.comp K.subtype).ker = (Subgroup.center G).subgroupOf K := by
        ext x
        simp [π, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
      have hrange : (π.comp K.subtype).range = K.map π := by
        ext y
        simp [Subgroup.mem_map]
      have : Finite (π.comp K.subtype).range := by rwa [hrange]
      have : Finite (K ⧸ (π.comp K.subtype).ker) :=
        Finite.of_equiv (π.comp K.subtype).range
          (QuotientGroup.quotientKerEquivRange (π.comp K.subtype)).symm.toEquiv
      rw [← hker]
      exact Subgroup.finiteIndex_of_finite_quotient
    have hKH : ⁅K, upperCentralSeries G (k + 1)⁆ = ⊥ := by
      rw [← le_bot_iff]
      simpa [upperCentralSeries_zero] using
        commutator_lowerCentralSeries_upperCentralSeries_le (G := G) k (k + 1)
    rw [lowerCentralSeries_succ]
    exact finite_commutator_top_of_finiteIndex_center_subgroupOf
      K (upperCentralSeries G (k + 1)) hZK hKH

end TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof
