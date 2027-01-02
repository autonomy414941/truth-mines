/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Statement
import TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof.SchurBaer

import Mathlib.Algebra.Group.Commutator

set_option autoImplicit false

/-!
# Proof of P. Hall's Converse Theorem

This file establishes P. Hall's Converse Theorem (P. Hall 1956; Robinson 1996,
Theorem 14.5.3): for every `k : ℕ`, if the `(k + 1)`-th lower central term
`γ_{k+1}(G)` (Mathlib's 0-indexed `Subgroup.lowerCentralSeries ⊤ k`) is finite,
then the `2k`-th upper central term `Z_{2k}(G)` has finite index in `G`.

The proof proceeds in three stages for `k ≥ 1`, setting `K := lowerCentralSeries ⊤ k`
and `C := centralizer K` (`[G : C] < ∞`):
1. A pure commutator induction in `G` proves `⁅L a ⊓ C, L b ⊓ C⁆ ≤ Z_k(G)`
   whenever `a + b + 1 ≥ k`.
2. Passing to `Q := G ⧸ Z_k(G)` and `M a := (L a ⊓ C).map π`, we have
   `⁅M a, M b⁆ = ⊥` whenever `a + b + 1 ≥ k`, and a combined upward/downward
   filtration induction lifts any subgroup `H ≤ M a` with `⁅R, H⁆ ≤ Z_{k-a-1}(Q)`
   into `Z_{k-a}(Q)`.
3. Downward induction on `a` from `k` to `0` shows `[M a : M a ∩ Z_{k-a}(Q)] < ∞`,
   yielding `[Q : Z_k(Q)] < ∞` and hence `[G : Z_{2k}(G)] < ∞`.
-/

public section

namespace TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof

open Subgroup
open scoped commutatorElement

/-- Characterization of membership in `upperCentralSeries G (n + 1)` via
commutators `⁅g, x⁆`. -/
private lemma mem_upperCentralSeries_succ_iff_commutator {G : Type*} [Group G]
    {n : ℕ} {x : G} :
    x ∈ upperCentralSeries G (n + 1) ↔ ∀ g : G, ⁅g, x⁆ ∈ upperCentralSeries G n := by
  have hstep : upperCentralSeries G (n + 1) =
      Subgroup.comap (QuotientGroup.mk' (upperCentralSeries G n))
        (Subgroup.center (G ⧸ upperCentralSeries G n)) :=
    Subgroup.upperCentralSeriesStep_eq_comap_center (upperCentralSeries G n)
  rw [hstep, Subgroup.mem_comap, Subgroup.mem_center_iff]
  constructor
  · intro hx g
    have hq : QuotientGroup.mk (s := upperCentralSeries G n) (g * x) =
        QuotientGroup.mk (s := upperCentralSeries G n) (x * g) := hx (QuotientGroup.mk g)
    have hmem : (x * g)⁻¹ * (g * x) ∈ upperCentralSeries G n := QuotientGroup.eq.mp hq.symm
    have hconj := (inferInstance : (upperCentralSeries G n).Normal).conj_mem _ hmem (x * g)
    have heq : (x * g) * ((x * g)⁻¹ * (g * x)) * (x * g)⁻¹ = ⁅g, x⁆ := by
      simp [commutatorElement_def]; group
    rwa [heq] at hconj
  · intro hx q
    induction q using Quotient.inductionOn with
    | h g =>
      change QuotientGroup.mk (s := upperCentralSeries G n) (g * x) =
        QuotientGroup.mk (s := upperCentralSeries G n) (x * g)
      rw [QuotientGroup.eq]
      have hmem : ⁅g, x⁆ ∈ upperCentralSeries G n := hx g
      have hconj :=
        (inferInstance : (upperCentralSeries G n).Normal).conj_mem _
          ((upperCentralSeries G n).inv_mem hmem) (g * x)⁻¹
      have heq : (g * x)⁻¹ * ⁅g, x⁆⁻¹ * ((g * x)⁻¹)⁻¹ = (g * x)⁻¹ * (x * g) := by
        simp [commutatorElement_def]; group
      rwa [heq] at hconj

/-- Pulling back the upper central series of `G ⧸ Z_m(G)` along the quotient map
recovers `Z_{m + n}(G)`. -/
private lemma comap_upperCentralSeries_quotient {G : Type*} [Group G] (m n : ℕ) :
    (upperCentralSeries (G ⧸ upperCentralSeries G m) n).comap
        (QuotientGroup.mk' (upperCentralSeries G m)) =
      upperCentralSeries G (m + n) := by
  induction n with
  | zero =>
    simp [upperCentralSeries_zero, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  | succ n ih =>
    ext x
    rw [Subgroup.mem_comap, mem_upperCentralSeries_succ_iff_commutator,
      show m + (n + 1) = (m + n) + 1 by omega,
      mem_upperCentralSeries_succ_iff_commutator]
    constructor
    · intro hx g
      have hg := hx (QuotientGroup.mk' (upperCentralSeries G m) g)
      rw [← map_commutatorElement] at hg
      have : ⁅g, x⁆ ∈ (upperCentralSeries (G ⧸ upperCentralSeries G m) n).comap
          (QuotientGroup.mk' (upperCentralSeries G m)) := hg
      rwa [ih] at this
    · intro hx q
      induction q using Quotient.inductionOn with
      | h g =>
        change ⁅QuotientGroup.mk' (upperCentralSeries G m) g,
          QuotientGroup.mk' (upperCentralSeries G m) x⁆ ∈ _
        rw [← map_commutatorElement]
        have : ⁅g, x⁆ ∈ (upperCentralSeries (G ⧸ upperCentralSeries G m) n).comap
            (QuotientGroup.mk' (upperCentralSeries G m)) := by
          rw [ih]; exact hx g
        exact this

/-- If `K ◁ G` is finite, then its centralizer `C_G(K)` has finite index. -/
private lemma finiteIndex_centralizer_of_finite_normal {G : Type*} [Group G]
    (K : Subgroup G) [K.Normal] [Finite K] :
    (Subgroup.centralizer (K : Set G)).FiniteIndex := by
  let φ : G ⧸ Subgroup.centralizer (K : Set G) → (K → K) :=
    Quotient.lift
      (fun g => fun x : K => ⟨g * (x : G) * g⁻¹, ‹K.Normal›.conj_mem _ x.2 g⟩)
      (fun a b hab => by
        funext x
        apply Subtype.ext
        have hc : a⁻¹ * b ∈ Subgroup.centralizer (K : Set G) :=
          QuotientGroup.leftRel_apply.mp hab
        have hcomm := hc (x : G) x.2
        calc a * (x : G) * a⁻¹ = a * ((x : G) * (a⁻¹ * b)) * b⁻¹ := by group
          _ = a * ((a⁻¹ * b) * (x : G)) * b⁻¹ := by rw [hcomm]
          _ = b * (x : G) * b⁻¹ := by group)
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h a =>
      induction q₂ using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        change (QuotientGroup.leftRel (Subgroup.centralizer (K : Set G))) a b
        rw [QuotientGroup.leftRel_apply]
        intro x hx
        have hval : a * x * a⁻¹ = b * x * b⁻¹ :=
          congrArg (fun f : K → K => (f ⟨x, hx⟩ : G)) hq
        calc x * (a⁻¹ * b) = a⁻¹ * (a * x * a⁻¹) * b := by group
          _ = a⁻¹ * (b * x * b⁻¹) * b := by rw [hval]
          _ = a⁻¹ * b * x := by group
  have : Finite (G ⧸ Subgroup.centralizer (K : Set G)) := Finite.of_injective φ hφ_inj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Commutator bound for an `iSup` of subgroups when a subgroup `M` containing
all `A i` normalizes the target `C`. -/
private lemma commutator_iSup_le {G : Type*} [Group G] {ι : Sort*}
    {A : ι → Subgroup G} {B C M : Subgroup G}
    (hAB : ∀ i, ⁅A i, B⁆ ≤ C)
    (hAM : ∀ i, A i ≤ M)
    (hMnorm : ∀ m ∈ M, ∀ c ∈ C, m * c * m⁻¹ ∈ C) :
    ⁅⨆ i, A i, B⁆ ≤ C := by
  rw [Subgroup.commutator_le]
  let P : Subgroup G :=
    { carrier := {g : G | g ∈ M ∧ ∀ b ∈ B, ⁅g, b⁆ ∈ C}
      one_mem' := ⟨M.one_mem, fun b _ => by simp [C.one_mem]⟩
      mul_mem' := by
        rintro x y ⟨hxM, hxC⟩ ⟨hyM, hyC⟩
        refine ⟨M.mul_mem hxM hyM, fun b hb => ?_⟩
        rw [commutatorElement_mul_left_eq_conj_mul]
        exact C.mul_mem (hMnorm x hxM ⁅y, b⁆ (hyC b hb)) (hxC b hb)
      inv_mem' := by
        rintro x ⟨hxM, hxC⟩
        refine ⟨M.inv_mem hxM, fun b hb => ?_⟩
        rw [commutatorElement_inv_left, ← commutatorElement_inv]
        simpa [inv_inv] using hMnorm x⁻¹ (M.inv_mem hxM) ⁅x, b⁆⁻¹ (C.inv_mem (hxC b hb)) }
  have hle : ⨆ i, A i ≤ P := iSup_le fun i x hx =>
    ⟨hAM i hx, fun b hb => hAB i (Subgroup.commutator_mem_commutator hx hb)⟩
  intro x hx y hy
  exact (hle hx).2 y hy

/-- **Stage 1 (Pure commutator lemma in `G`)**:
with `L n := lowerCentralSeries ⊤ n`, `C := centralizer (L k)`, and `N a := L a ⊓ C`,
we have `⁅N a, N b⁆ ≤ upperCentralSeries G k` whenever `1 ≤ k` and `k ≤ a + b + 1`. -/
private lemma commutator_N_le_upperCentralSeries_k {G : Type*} [Group G]
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℕ → Subgroup G := fun n => lowerCentralSeries (⊤ : Subgroup G) n
    let C : Subgroup G := Subgroup.centralizer (L k : Set G)
    let N : ℕ → Subgroup G := fun a => L a ⊓ C
    ∀ a b : ℕ, k ≤ a + b + 1 → ⁅N a, N b⁆ ≤ upperCentralSeries G k := by
  intro L C N
  have hC_norm : C.Normal := by
    constructor
    intro c hc g x hx
    have hgx : g⁻¹ * x * g ∈ L k := by
      simpa [inv_inv] using (inferInstance : (L k).Normal).conj_mem x hx g⁻¹
    have hcomm := hc (g⁻¹ * x * g) hgx
    calc x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcomm]
      _ = g * c * g⁻¹ * x := by group
  have hN_step : ∀ a : ℕ, ∀ x ∈ N a, ∀ g : G, ⁅g, x⁆ ∈ N (a + 1) := by
    intro a x hx g
    refine ⟨?_, ?_⟩
    · have : ⁅g, x⁆ ∈ ⁅(⊤ : Subgroup G), L a⁆ :=
        Subgroup.commutator_mem_commutator trivial hx.1
      rwa [Subgroup.commutator_comm, ← lowerCentralSeries_succ] at this
    · have : ⁅g, x⁆ ∈ ⁅(⊤ : Subgroup G), C⁆ :=
        Subgroup.commutator_mem_commutator trivial hx.2
      exact Subgroup.commutator_le_right ⊤ C this
  have hcomm_in_Lk : ∀ a b : ℕ, k ≤ a + b + 1 → ∀ x ∈ N a, ∀ y ∈ N b, ⁅x, y⁆ ∈ L k := by
    intro a b hab x hx y hy
    have h1 : ⁅x, y⁆ ∈ L (a + b + 1) :=
      commutator_lowerCentralSeries_le a b (Subgroup.commutator_mem_commutator hx.1 hy.1)
    exact Subgroup.lowerCentralSeries_antitone (S := (⊤ : Subgroup G)) hab h1
  let d : ℕ → ℕ := fun a => (k - 1) - a
  have hmain : ∀ s : ℕ, ∀ a b : ℕ, d a + d b = s → k ≤ a + b + 1 →
      ∀ x ∈ N a, ∀ y ∈ N b, ⁅x, y⁆ ∈ upperCentralSeries G (s + 1) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hs hab x hx y hy
      rw [mem_upperCentralSeries_succ_iff_commutator]
      intro g
      let u : G := ⁅g, x⁆
      let v : G := ⁅g, y⁆
      have hu : u ∈ N (a + 1) := hN_step a x hx g
      have hv : v ∈ N (b + 1) := hN_step b y hy g
      have hgx : g * x * g⁻¹ = u * x := by simp [u, commutatorElement_def]
      have hgy : g * y * g⁻¹ = v * y := by simp [v, commutatorElement_def]
      have hxy_Lk : ⁅x, y⁆ ∈ L k := hcomm_in_Lk a b hab x hx y hy
      have hxv_Lk : ⁅x, v⁆ ∈ L k := hcomm_in_Lk a (b + 1) (by omega) x hx v hv
      have huy_Lk : ⁅u, y⁆ ∈ L k := hcomm_in_Lk (a + 1) b (by omega) u hu y hy
      have huv_Lk : ⁅u, v⁆ ∈ L k := hcomm_in_Lk (a + 1) (b + 1) (by omega) u hu v hv
      have hxy_C : ⁅x, y⁆ ∈ C := C.mul_mem (C.mul_mem (C.mul_mem hx.2 hy.2) (C.inv_mem hx.2)) (C.inv_mem hy.2)
      have hconj_eq : ∀ c ∈ C, ∀ w ∈ L k, c * w * c⁻¹ = w := fun c hc w hw => by
        have := hc w hw
        calc c * w * c⁻¹ = (w * c) * c⁻¹ := by rw [← this]
          _ = w := by group
      have hcomm_C_Lk : ∀ c ∈ C, ∀ w ∈ L k, c * w = w * c := fun c hc w hw => (hc w hw).symm
      have hstep1 : ⁅x, v * y⁆ = ⁅x, v⁆ * ⁅x, y⁆ := by
        rw [commutatorElement_mul_right_eq_mul_conj]
        calc ⁅x, v⁆ * v * ⁅x, y⁆ * v⁻¹ = ⁅x, v⁆ * (v * ⁅x, y⁆ * v⁻¹) := by group
          _ = ⁅x, v⁆ * ⁅x, y⁆ := by rw [hconj_eq v hv.2 ⁅x, y⁆ hxy_Lk]
      have hstep2 : ⁅u, v * y⁆ = ⁅u, v⁆ * ⁅u, y⁆ := by
        rw [commutatorElement_mul_right_eq_mul_conj]
        calc ⁅u, v⁆ * v * ⁅u, y⁆ * v⁻¹ = ⁅u, v⁆ * (v * ⁅u, y⁆ * v⁻¹) := by group
          _ = ⁅u, v⁆ * ⁅u, y⁆ := by rw [hconj_eq v hv.2 ⁅u, y⁆ huy_Lk]
      have hconj_xy : g * ⁅x, y⁆ * g⁻¹ = ⁅x, v⁆ * ⁅u, v⁆ * ⁅u, y⁆ * ⁅x, y⁆ := by
        rw [conjugate_commutatorElement, hgx, hgy, commutatorElement_mul_left_eq_conj_mul,
          hstep1, hstep2]
        have hu1 : u * (⁅x, v⁆ * ⁅x, y⁆) * u⁻¹ = ⁅x, v⁆ * ⁅x, y⁆ :=
          hconj_eq u hu.2 (⁅x, v⁆ * ⁅x, y⁆) ((L k).mul_mem hxv_Lk hxy_Lk)
        rw [hu1]
        have hc1 : ⁅x, y⁆ * ⁅u, v⁆ = ⁅u, v⁆ * ⁅x, y⁆ := hcomm_C_Lk ⁅x, y⁆ hxy_C ⁅u, v⁆ huv_Lk
        have hc2 : ⁅x, y⁆ * ⁅u, y⁆ = ⁅u, y⁆ * ⁅x, y⁆ := hcomm_C_Lk ⁅x, y⁆ hxy_C ⁅u, y⁆ huy_Lk
        calc ⁅x, v⁆ * ⁅x, y⁆ * (⁅u, v⁆ * ⁅u, y⁆)
            = ⁅x, v⁆ * (⁅x, y⁆ * ⁅u, v⁆) * ⁅u, y⁆ := by group
          _ = ⁅x, v⁆ * (⁅u, v⁆ * ⁅x, y⁆) * ⁅u, y⁆ := by rw [hc1]
          _ = ⁅x, v⁆ * ⁅u, v⁆ * (⁅x, y⁆ * ⁅u, y⁆) := by group
          _ = ⁅x, v⁆ * ⁅u, v⁆ * (⁅u, y⁆ * ⁅x, y⁆) := by rw [hc2]
          _ = ⁅x, v⁆ * ⁅u, v⁆ * ⁅u, y⁆ * ⁅x, y⁆ := by group
      have hcomm_g_xy : ⁅g, ⁅x, y⁆⁆ = ⁅x, v⁆ * ⁅u, v⁆ * ⁅u, y⁆ := by
        rw [commutatorElement_def g ⁅x, y⁆, hconj_xy]
        group
      rw [hcomm_g_xy]
      have hxv_Z : ⁅x, v⁆ ∈ upperCentralSeries G s := by
        by_cases hb : k - 1 ≤ b
        · have hv_Lk : v ∈ L k :=
            Subgroup.lowerCentralSeries_antitone (S := (⊤ : Subgroup G)) (by omega) hv.1
          have h1 : ⁅x, v⁆ = 1 := by
            simp only [commutatorElement_def]
            have := hx.2 v hv_Lk
            calc x * v * x⁻¹ * v⁻¹ = (v * x) * x⁻¹ * v⁻¹ := by rw [← this]
              _ = 1 := by group
          rw [h1]; exact (upperCentralSeries G s).one_mem
        · have hs' : d a + d (b + 1) < s := by dsimp [d] at hs ⊢; omega
          have heq : d a + d (b + 1) + 1 = s := by dsimp [d] at hs ⊢; omega
          rw [← heq]
          exact ih (d a + d (b + 1)) hs' a (b + 1) rfl (by omega) x hx v hv
      have huy_Z : ⁅u, y⁆ ∈ upperCentralSeries G s := by
        by_cases ha : k - 1 ≤ a
        · have hu_Lk : u ∈ L k :=
            Subgroup.lowerCentralSeries_antitone (S := (⊤ : Subgroup G)) (by omega) hu.1
          have h1 : ⁅u, y⁆ = 1 := by
            simp only [commutatorElement_def]
            have := hy.2 u hu_Lk
            calc u * y * u⁻¹ * y⁻¹ = (y * u) * u⁻¹ * y⁻¹ := by rw [this]
              _ = 1 := by group
          rw [h1]; exact (upperCentralSeries G s).one_mem
        · have hs' : d (a + 1) + d b < s := by dsimp [d] at hs ⊢; omega
          have heq : d (a + 1) + d b + 1 = s := by dsimp [d] at hs ⊢; omega
          rw [← heq]
          exact ih (d (a + 1) + d b) hs' (a + 1) b rfl (by omega) u hu y hy
      have huv_Z : ⁅u, v⁆ ∈ upperCentralSeries G s := by
        by_cases ha : k - 1 ≤ a
        · have hu_Lk : u ∈ L k :=
            Subgroup.lowerCentralSeries_antitone (S := (⊤ : Subgroup G)) (by omega) hu.1
          have h1 : ⁅u, v⁆ = 1 := by
            simp only [commutatorElement_def]
            have := hv.2 u hu_Lk
            calc u * v * u⁻¹ * v⁻¹ = (v * u) * u⁻¹ * v⁻¹ := by rw [this]
              _ = 1 := by group
          rw [h1]; exact (upperCentralSeries G s).one_mem
        · by_cases hb : k - 1 ≤ b
          · have hv_Lk : v ∈ L k :=
              Subgroup.lowerCentralSeries_antitone (S := (⊤ : Subgroup G)) (by omega) hv.1
            have h1 : ⁅u, v⁆ = 1 := by
              simp only [commutatorElement_def]
              have := hu.2 v hv_Lk
              calc u * v * u⁻¹ * v⁻¹ = (v * u) * u⁻¹ * v⁻¹ := by rw [← this]
                _ = 1 := by group
            rw [h1]; exact (upperCentralSeries G s).one_mem
          · have hs' : d (a + 1) + d (b + 1) < s := by dsimp [d] at hs ⊢; omega
            have hle : d (a + 1) + d (b + 1) + 1 ≤ s := by dsimp [d] at hs ⊢; omega
            exact Subgroup.upperCentralSeries_mono (G := G) hle
              (ih (d (a + 1) + d (b + 1)) hs' (a + 1) (b + 1) rfl (by omega) u hu v hv)
      exact (upperCentralSeries G s).mul_mem
        ((upperCentralSeries G s).mul_mem hxv_Z huv_Z) huy_Z
  intro a b hab
  rw [Subgroup.commutator_le]
  intro x hx y hy
  have hle : d a + d b + 1 ≤ k := by dsimp [d]; omega
  exact Subgroup.upperCentralSeries_mono (G := G) hle (hmain (d a + d b) a b rfl hab x hx y hy)

/-- Elements of `H ⊔ K` factor as `h * k` when `H` is normal. -/
private lemma mem_sup_of_normal_left {G : Type*} [Group G]
    (H K : Subgroup G) [H.Normal] {x : G} (hx : x ∈ H ⊔ K) :
    ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  let P : Subgroup G :=
    { carrier := {x : G | ∃ h ∈ H, ∃ k ∈ K, h * k = x}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        refine ⟨h₁ * (k₁ * h₂ * k₁⁻¹), H.mul_mem hh₁ (Subgroup.Normal.conj_mem ‹_› h₂ hh₂ k₁),
          k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        refine ⟨k⁻¹ * h⁻¹ * k, Subgroup.Normal.conj_mem' ‹_› h⁻¹ (H.inv_mem hh) k,
          k⁻¹, K.inv_mem hk, ?_⟩
        group }
  have hle : H ⊔ K ≤ P := sup_le
    (fun h hh => ⟨h, hh, 1, K.one_mem, mul_one h⟩)
    (fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩)
  exact hle hx

/-- Recursive commutator filtration `W_0 = H`, `W_{d+1} = ⨆_{j ≤ d} ⁅W_{d-j}, M_j⁆`. -/
private def hallFiltration {Q : Type*} [Group Q] (M : ℕ → Subgroup Q) (H : Subgroup Q) :
    ℕ → Subgroup Q
  | 0 => H
  | d + 1 => ⨆ j : Fin (d + 1), ⁅hallFiltration M H (d - j.1), M j.1⁆

/-- **Stage 2 (Algebraic filtration lift inside `Q`)**:
given a descending normal chain `M : ℕ → Subgroup Q` with `M a ≤ lowerCentralSeries ⊤ a`,
`⁅M a, M b⁆ ≤ M (a + b + 1)`, `⁅M a, M b⁆ = ⊥` whenever `a + b + 1 ≥ k`, and a set `R`
of coset representatives of `M 0` in `Q`, any subgroup `H ≤ M a` (`a < k`) satisfying
`∀ r ∈ R, ∀ x ∈ H, ⁅r, x⁆ ∈ Z_{k - a - 1}(Q)` is contained in `Z_{k - a}(Q)`. -/
private lemma subgroup_le_upperCentralSeries_of_commutator_reps {Q : Type*} [Group Q]
    {k : ℕ} (M : ℕ → Subgroup Q)
    (hM_anti : Antitone M)
    (hM_norm : ∀ n, (M n).Normal)
    (hM_le_L : ∀ n, M n ≤ lowerCentralSeries (⊤ : Subgroup Q) n)
    (hM_step : ∀ n, ⁅M n, (⊤ : Subgroup Q)⁆ ≤ M (n + 1))
    (hM_comm : ∀ p q, ⁅M p, M q⁆ ≤ M (p + q + 1))
    (hM_bot : ∀ p q, k ≤ p + q + 1 → ⁅M p, M q⁆ = ⊥)
    (R : Set Q) (hR : ∀ q : Q, ∃ r ∈ R, ∃ c ∈ M 0, q = r * c)
    {a : ℕ} (ha : a < k) (H : Subgroup Q) (hHM : H ≤ M a)
    (hHR : ∀ r ∈ R, ∀ x ∈ H, ⁅r, x⁆ ∈ upperCentralSeries Q (k - a - 1)) :
    H ≤ upperCentralSeries Q (k - a) := by
  let W : ℕ → Subgroup Q := hallFiltration M H
  have hW_zero : W 0 = H := by simp [W, hallFiltration]
  have hW_succ : ∀ d : ℕ, W (d + 1) = ⨆ j : Fin (d + 1), ⁅W (d - j.1), M j.1⁆ := fun d => by
    simp [W, hallFiltration]
  let U : ℕ → Subgroup Q := fun d => ⨆ n : {n : ℕ // d ≤ n}, W n.1
  have hW_le_U : ∀ {d n : ℕ}, d ≤ n → W n ≤ U d := fun {d _} hdn =>
    le_iSup (fun m : {n : ℕ // d ≤ n} => W m.1) ⟨_, hdn⟩
  have hW_le_M : ∀ d : ℕ, W d ≤ M (a + d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      cases d with
      | zero => simpa [hW_zero] using hHM
      | succ d =>
        rw [hW_succ]
        refine iSup_le fun j => ?_
        calc ⁅W (d - j.1), M j.1⁆
            ≤ ⁅M (a + (d - j.1)), M j.1⁆ :=
              Subgroup.commutator_mono_left (ih (d - j.1) (by omega))
          _ ≤ M (a + (d - j.1) + j.1 + 1) := hM_comm _ _
          _ = M (a + (d + 1)) := by congr 1; omega
  have hW_bot : ∀ d : ℕ, k - a ≤ d → W d = ⊥ := by
    intro d hd
    cases d with
    | zero => omega
    | succ d =>
      rw [hW_succ, eq_bot_iff]
      refine iSup_le fun j => ?_
      calc ⁅W (d - j.1), M j.1⁆
          ≤ ⁅M (a + (d - j.1)), M j.1⁆ := Subgroup.commutator_mono_left (hW_le_M _)
        _ = ⊥ := hM_bot (a + (d - j.1)) j.1 (by omega)
  have hU_bot : U (k - a) = ⊥ := by
    rw [eq_bot_iff]
    exact iSup_le fun ⟨n, hn⟩ => (hW_bot n hn).le
  have hcomm_W_M : ∀ i j : ℕ, ⁅W i, M j⁆ ≤ W (i + j + 1) := by
    intro i j
    rw [hW_succ (i + j)]
    have hlt : j < i + j + 1 := by omega
    have hsub : i + j - j = i := by omega
    calc ⁅W i, M j⁆ = ⁅W (i + j - j), M j⁆ := by rw [hsub]
      _ ≤ ⨆ j' : Fin (i + j + 1), ⁅W (i + j - j'.1), M j'.1⁆ :=
        le_iSup (fun j' : Fin (i + j + 1) => ⁅W (i + j - j'.1), M j'.1⁆) ⟨j, hlt⟩
  have hW_le_M0 : ∀ d : ℕ, W d ≤ M 0 := fun d =>
    le_trans (hW_le_M d) (hM_anti (Nat.zero_le _))
  have hM0_conj_U : ∀ d : ℕ, ∀ m ∈ M 0, ∀ u ∈ U d, m * u * m⁻¹ ∈ U d := by
    intro d m hm
    let P : Subgroup Q :=
      { carrier := {x : Q | m * x * m⁻¹ ∈ U d}
        one_mem' := by simp
        mul_mem' := by
          intro x y hx hy
          change m * (x * y) * m⁻¹ ∈ U d
          have : m * (x * y) * m⁻¹ = (m * x * m⁻¹) * (m * y * m⁻¹) := by group
          rw [this]
          exact (U d).mul_mem hx hy
        inv_mem' := by
          intro x hx
          change m * x⁻¹ * m⁻¹ ∈ U d
          have : m * x⁻¹ * m⁻¹ = (m * x * m⁻¹)⁻¹ := by group
          rw [this]
          exact (U d).inv_mem hx }
    have hle : U d ≤ P := iSup_le fun ⟨n, hn⟩ w hw => by
      have hcomm : ⁅m, w⁆ ∈ U d := by
        have h1 : ⁅m, w⁆ ∈ ⁅M 0, W n⁆ := Subgroup.commutator_mem_commutator hm hw
        rw [Subgroup.commutator_comm] at h1
        exact hW_le_U (by omega : d ≤ n + 0 + 1) (hcomm_W_M n 0 h1)
      have hmul : m * w * m⁻¹ = ⁅m, w⁆ * w := by simp [commutatorElement_def]
      change m * w * m⁻¹ ∈ U d
      rw [hmul]
      exact (U d).mul_mem hcomm (hW_le_U hn hw)
    intro u hu
    exact hle hu
  have hcomm_U_M : ∀ i j : ℕ, ⁅U i, M j⁆ ≤ U (i + j + 1) := by
    intro i j
    refine commutator_iSup_le (M := M 0) (fun ⟨n, hn⟩ => ?_)
      (fun ⟨n, _⟩ => hW_le_M0 n) (hM0_conj_U (i + j + 1))
    exact le_trans (hcomm_W_M n j) (hW_le_U (by omega))
  -- Claim A: Pure upward induction on `d`: `⁅r, w⁆ ∈ Z_{k - a - d - 1}(Q) ⊔ U (d + 1)`.
  have hClaimA : ∀ d : ℕ, ∀ r ∈ R, ∀ w ∈ W d,
      ⁅r, w⁆ ∈ upperCentralSeries Q (k - a - d - 1) ⊔ U (d + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hr
      cases d with
      | zero =>
        intro w hw
        rw [hW_zero] at hw
        exact Subgroup.mem_sup_left (hHR r hr w hw)
      | succ d₀ =>
        let d := d₀ + 1
        let Z : Subgroup Q := upperCentralSeries Q (k - a - d - 1)
        let Nd : Subgroup Q := Z ⊔ U (d + 1)
        have hM0_conj_Nd : ∀ m ∈ M 0, ∀ y ∈ Nd, m * y * m⁻¹ ∈ Nd := by
          intro m hm y hy
          rcases mem_sup_of_normal_left Z (U (d + 1)) hy with ⟨z, hz, u, hu, rfl⟩
          have hz' : m * z * m⁻¹ ∈ Z := (inferInstance : Z.Normal).conj_mem z hz m
          have hu' : m * u * m⁻¹ ∈ U (d + 1) := hM0_conj_U (d + 1) m hm u hu
          have heq : m * (z * u) * m⁻¹ = (m * z * m⁻¹) * (m * u * m⁻¹) := by group
          rw [heq]
          exact Nd.mul_mem (Subgroup.mem_sup_left hz') (Subgroup.mem_sup_right hu')
        let P : Subgroup Q :=
          { carrier := {w : Q | w ∈ M 0 ∧ ⁅r, w⁆ ∈ Nd}
            one_mem' := ⟨(M 0).one_mem, by simp [Nd.one_mem]⟩
            mul_mem' := by
              rintro w₁ w₂ ⟨hw₁M, hw₁N⟩ ⟨hw₂M, hw₂N⟩
              refine ⟨(M 0).mul_mem hw₁M hw₂M, ?_⟩
              rw [commutatorElement_mul_right_eq_mul_conj]
              have hconj : w₁ * ⁅r, w₂⁆ * w₁⁻¹ ∈ Nd := hM0_conj_Nd w₁ hw₁M ⁅r, w₂⁆ hw₂N
              have : ⁅r, w₁⁆ * w₁ * ⁅r, w₂⁆ * w₁⁻¹ = ⁅r, w₁⁆ * (w₁ * ⁅r, w₂⁆ * w₁⁻¹) := by group
              rw [this]
              exact Nd.mul_mem hw₁N hconj
            inv_mem' := by
              rintro w ⟨hwM, hwN⟩
              refine ⟨(M 0).inv_mem hwM, ?_⟩
              rw [commutatorElement_inv_right, ← commutatorElement_inv]
              simpa [inv_inv] using hM0_conj_Nd w⁻¹ ((M 0).inv_mem hwM) ⁅r, w⁆⁻¹ (Nd.inv_mem hwN) }
        suffices hle : W d ≤ P by
          intro w hw
          exact (hle hw).2
        rw [hW_succ d₀]
        refine iSup_le fun j => ?_
        let i : ℕ := d₀ - j.1
        have hid : i < d := by omega
        have hsum : i + j.1 + 1 = d := by omega
        rw [Subgroup.commutator_le]
        intro u hu y hy
        refine ⟨hW_le_M0 d (by
          rw [← hsum]; exact hcomm_W_M i j.1 (Subgroup.commutator_mem_commutator hu hy)), ?_⟩
        have hru := ih i hid r hr u hu
        rcases mem_sup_of_normal_left (upperCentralSeries Q (k - a - i - 1)) (U (i + 1)) hru with
          ⟨z, hz, w', hw', hru_eq⟩
        let v : Q := ⁅r, y⁆
        have hv : v ∈ M (j.1 + 1) := by
          have : ⁅r, y⁆ ∈ ⁅(⊤ : Subgroup Q), M j.1⁆ :=
            Subgroup.commutator_mem_commutator trivial hy
          rw [Subgroup.commutator_comm] at this
          exact hM_step j.1 this
        have hvy : v * y ∈ M j.1 := (M j.1).mul_mem (hM_anti (Nat.le_succ j.1) hv) hy
        have hru_conj : r * u * r⁻¹ = z * (w' * u) := by
          have : r * u * r⁻¹ = ⁅r, u⁆ * u := by simp [commutatorElement_def]
          rw [this, ← hru_eq, mul_assoc]
        have hry_conj : r * y * r⁻¹ = v * y := by simp [v, commutatorElement_def]
        have hz_comm_Mj : ∀ t ∈ M j.1, ⁅z, t⁆ ∈ Z := by
          intro t ht
          have h1 : ⁅t, z⁆ ∈ ⁅lowerCentralSeries (⊤ : Subgroup Q) j.1,
              upperCentralSeries Q (k - a - i - 1)⁆ :=
            Subgroup.commutator_mem_commutator (hM_le_L j.1 ht) hz
          have h2 := commutator_lowerCentralSeries_upperCentralSeries_le j.1 (k - a - i - 1) h1
          have hidx : k - a - i - 1 - (j.1 + 1) = k - a - d - 1 := by omega
          rw [hidx] at h2
          rw [← commutatorElement_inv]
          exact Z.inv_mem h2
        have hwu_vy_Mj : ⁅w' * u, v * y⁆ ∈ M j.1 :=
          Subgroup.commutator_le_right (⊤ : Subgroup Q) (M j.1)
            (Subgroup.commutator_mem_commutator trivial hvy)
        have hu_vy_Mj : ⁅u, v * y⁆ ∈ M j.1 :=
          Subgroup.commutator_le_right (⊤ : Subgroup Q) (M j.1)
            (Subgroup.commutator_mem_commutator trivial hvy)
        have hz1 : ⁅z, ⁅w' * u, v * y⁆⁆ ∈ Z := hz_comm_Mj _ hwu_vy_Mj
        have hz2 : ⁅z, v * y⁆ ∈ Z := hz_comm_Mj _ hvy
        have hu1 : ⁅w', ⁅u, v * y⁆⁆ ∈ U (d + 1) := by
          have := hcomm_U_M (i + 1) j.1 (Subgroup.commutator_mem_commutator hw' hu_vy_Mj)
          rwa [show i + 1 + j.1 + 1 = d + 1 by omega] at this
        have hu2 : ⁅w', v * y⁆ ∈ U (d + 1) := by
          have := hcomm_U_M (i + 1) j.1 (Subgroup.commutator_mem_commutator hw' hvy)
          rwa [show i + 1 + j.1 + 1 = d + 1 by omega] at this
        have hu3 : ⁅u, v⁆ ∈ U (d + 1) := by
          have := hcomm_W_M i (j.1 + 1) (Subgroup.commutator_mem_commutator hu hv)
          exact hW_le_U (by omega : d + 1 ≤ i + (j.1 + 1) + 1) this
        have hw_Wd : ⁅u, y⁆ ∈ W d := by
          rw [← hsum]
          exact hcomm_W_M i j.1 (Subgroup.commutator_mem_commutator hu hy)
        have hu4 : ⁅v, ⁅u, y⁆⁆ ∈ U (d + 1) := by
          have : ⁅v, ⁅u, y⁆⁆ ∈ ⁅M (j.1 + 1), W d⁆ :=
            Subgroup.commutator_mem_commutator hv hw_Wd
          rw [Subgroup.commutator_comm] at this
          exact hW_le_U (by omega : d + 1 ≤ d + (j.1 + 1) + 1) (hcomm_W_M d (j.1 + 1) this)
        have hstep_A : ⁅u, v * y⁆ = ⁅u, v⁆ * ⁅v, ⁅u, y⁆⁆ * ⁅u, y⁆ := by
          rw [commutatorElement_mul_right_eq_mul_conj]
          simp only [commutatorElement_def]
          group
        have hstep_B : ⁅w' * u, v * y⁆ =
            ⁅w', ⁅u, v * y⁆⁆ * (⁅u, v⁆ * ⁅v, ⁅u, y⁆⁆ * ⁅u, y⁆) * ⁅w', v * y⁆ := by
          rw [commutatorElement_mul_left_eq_conj_mul]
          have hconj : w' * ⁅u, v * y⁆ * w'⁻¹ = ⁅w', ⁅u, v * y⁆⁆ * ⁅u, v * y⁆ := by
            rw [commutatorElement_def]; group
          rw [hconj, hstep_A]
        have hstep_C : r * ⁅u, y⁆ * r⁻¹ =
            ⁅z, ⁅w' * u, v * y⁆⁆ *
              (⁅w', ⁅u, v * y⁆⁆ * (⁅u, v⁆ * ⁅v, ⁅u, y⁆⁆ * ⁅u, y⁆) * ⁅w', v * y⁆) *
              ⁅z, v * y⁆ := by
          rw [conjugate_commutatorElement, hru_conj, hry_conj,
            commutatorElement_mul_left_eq_conj_mul]
          have hconj : z * ⁅w' * u, v * y⁆ * z⁻¹ = ⁅z, ⁅w' * u, v * y⁆⁆ * ⁅w' * u, v * y⁆ := by
            rw [commutatorElement_def]; group
          rw [hconj, hstep_B]
        have hw_M0 : ⁅u, y⁆ ∈ M 0 := hW_le_M0 d hw_Wd
        have hu2_conj : ⁅u, y⁆ * ⁅w', v * y⁆ * ⁅u, y⁆⁻¹ ∈ U (d + 1) :=
          hM0_conj_U (d + 1) ⁅u, y⁆ hw_M0 ⁅w', v * y⁆ hu2
        have hz2_conj : ⁅u, y⁆ * ⁅z, v * y⁆ * ⁅u, y⁆⁻¹ ∈ Z :=
          (inferInstance : Z.Normal).conj_mem _ hz2 ⁅u, y⁆
        have hfinal : ⁅r, ⁅u, y⁆⁆ =
            ⁅z, ⁅w' * u, v * y⁆⁆ * ⁅w', ⁅u, v * y⁆⁆ * ⁅u, v⁆ * ⁅v, ⁅u, y⁆⁆ *
              (⁅u, y⁆ * ⁅w', v * y⁆ * ⁅u, y⁆⁻¹) * (⁅u, y⁆ * ⁅z, v * y⁆ * ⁅u, y⁆⁻¹) := by
          have : ⁅r, ⁅u, y⁆⁆ = (r * ⁅u, y⁆ * r⁻¹) * ⁅u, y⁆⁻¹ := by simp [commutatorElement_def]
          rw [this, hstep_C]
          group
        rw [hfinal]
        exact Nd.mul_mem
          (Nd.mul_mem
            (Nd.mul_mem
              (Nd.mul_mem
                (Nd.mul_mem (Subgroup.mem_sup_left hz1) (Subgroup.mem_sup_right hu1))
                (Subgroup.mem_sup_right hu3))
              (Subgroup.mem_sup_right hu4))
            (Subgroup.mem_sup_right hu2_conj))
          (Subgroup.mem_sup_left hz2_conj)
  -- Claim B: Pure downward induction on `t` from `0` to `k - a`: `U (k - a - t) ≤ Z_t(Q)`.
  have hClaimB : ∀ t : ℕ, t ≤ k - a → U (k - a - t) ≤ upperCentralSeries Q t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [hU_bot]
    | succ t iht =>
      intro ht
      have hU_next : U (k - a - (t + 1) + 1) ≤ upperCentralSeries Q t := by
        rw [show k - a - (t + 1) + 1 = k - a - t by omega]
        exact iht (by omega)
      refine iSup_le fun ⟨n, hn⟩ => ?_
      by_cases hgt : k - a - (t + 1) + 1 ≤ n
      · exact le_trans (hW_le_U hgt)
          (le_trans hU_next (Subgroup.upperCentralSeries_mono (G := Q) (Nat.le_succ t)))
      · have hneq : n = k - a - (t + 1) := by omega
        subst hneq
        intro w hw
        rw [mem_upperCentralSeries_succ_iff_commutator]
        intro q
        obtain ⟨r, hr, c, hc, rfl⟩ := hR q
        rw [commutatorElement_mul_left_eq_conj_mul]
        have hcw : ⁅c, w⁆ ∈ upperCentralSeries Q t := by
          have h1 : ⁅c, w⁆ ∈ ⁅M 0, W (k - a - (t + 1))⁆ :=
            Subgroup.commutator_mem_commutator hc hw
          rw [Subgroup.commutator_comm] at h1
          have h2 : ⁅c, w⁆ ∈ U (k - a - (t + 1) + 1) :=
            hW_le_U (le_refl _) (hcomm_W_M _ 0 h1)
          exact hU_next h2
        have hrw : ⁅r, w⁆ ∈ upperCentralSeries Q t := by
          have hA := hClaimA (k - a - (t + 1)) r hr w hw
          have hidx : k - a - (k - a - (t + 1)) - 1 = t := by omega
          rw [hidx] at hA
          have hsup : upperCentralSeries Q t ⊔ U (k - a - (t + 1) + 1) ≤ upperCentralSeries Q t :=
            sup_le le_rfl hU_next
          exact hsup hA
        have hcw_conj : r * ⁅c, w⁆ * r⁻¹ ∈ upperCentralSeries Q t :=
          (inferInstance : (upperCentralSeries Q t).Normal).conj_mem _ hcw r
        exact (upperCentralSeries Q t).mul_mem hcw_conj hrw
  have h0 : U 0 ≤ upperCentralSeries Q (k - a) := by
    simpa [Nat.sub_self] using hClaimB (k - a) le_rfl
  exact le_trans (by rw [← hW_zero]; exact hW_le_U (le_refl 0)) h0

/-- **P. Hall's Converse Theorem** (P. Hall 1956; Robinson 1996, Theorem 14.5.3). -/
theorem hall_finite_upper_central_index_of_finite_lower_central :
    Claim.hall_finite_upper_central_index_of_finite_lower_central := by
  intro G _ k hLk_fin
  cases k with
  | zero =>
    rw [lowerCentralSeries_zero] at hLk_fin
    have : Finite G := Finite.of_equiv (⊤ : Subgroup G) Subgroup.topEquiv.toEquiv
    have : Finite (G ⧸ upperCentralSeries G 0) := inferInstance
    exact Subgroup.finiteIndex_of_finite_quotient
  | succ k' =>
    let k := k' + 1
    have hk : 1 ≤ k := Nat.succ_pos k'
    let L : ℕ → Subgroup G := fun n => lowerCentralSeries (⊤ : Subgroup G) n
    have : Finite (L k) := hLk_fin
    let C : Subgroup G := Subgroup.centralizer (L k : Set G)
    have hC_norm : C.Normal := by
      constructor
      intro c hc g x hx
      have hgx : g⁻¹ * x * g ∈ L k := by
        simpa [inv_inv] using (inferInstance : (L k).Normal).conj_mem x hx g⁻¹
      have hcomm := hc (g⁻¹ * x * g) hgx
      calc x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
        _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcomm]
        _ = g * c * g⁻¹ * x := by group
    have hC_finIdx : C.FiniteIndex := finiteIndex_centralizer_of_finite_normal (L k)
    let N : ℕ → Subgroup G := fun a => L a ⊓ C
    have hN_norm : ∀ a, (N a).Normal := fun a => @Subgroup.normal_inf_normal _ _ (L a) C inferInstance hC_norm
    -- Pass to `Q := G ⧸ Z_k(G)`.
    let Q := G ⧸ upperCentralSeries G k
    let π := QuotientGroup.mk' (upperCentralSeries G k)
    let M : ℕ → Subgroup Q := fun a => (N a).map π
    have hM_anti : Antitone M := fun a b hab =>
      Subgroup.map_mono (inf_le_inf_right C (Subgroup.lowerCentralSeries_antitone (S := (⊤ : Subgroup G)) hab))
    have hM_norm : ∀ a, (M a).Normal := fun a =>
      Subgroup.Normal.map (hN_norm a) π (QuotientGroup.mk'_surjective _)
    have hM_le_L : ∀ a, M a ≤ lowerCentralSeries (⊤ : Subgroup Q) a := by
      intro a
      calc (L a ⊓ C).map π ≤ (L a).map π := Subgroup.map_mono inf_le_left
        _ = lowerCentralSeries (⊤ : Subgroup Q) a := by
          rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top,
            MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
    have hM_step : ∀ a, ⁅M a, (⊤ : Subgroup Q)⁆ ≤ M (a + 1) := by
      intro a
      have htop : (⊤ : Subgroup Q) = (⊤ : Subgroup G).map π := by
        rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
      rw [htop, ← Subgroup.map_commutator]
      refine Subgroup.map_mono ?_
      refine le_inf ?_ ?_
      · calc ⁅L a ⊓ C, ⊤⁆ ≤ ⁅L a, ⊤⁆ := Subgroup.commutator_mono_left inf_le_left
          _ = L (a + 1) := (lowerCentralSeries_succ _ _).symm
      · calc ⁅L a ⊓ C, ⊤⁆ ≤ ⁅C, ⊤⁆ := Subgroup.commutator_mono_left inf_le_right
          _ ≤ C := Subgroup.commutator_le_left C ⊤
    have hM_comm : ∀ p q, ⁅M p, M q⁆ ≤ M (p + q + 1) := by
      intro p q
      rw [← Subgroup.map_commutator]
      refine Subgroup.map_mono (le_inf ?_ ?_)
      · calc ⁅L p ⊓ C, L q ⊓ C⁆ ≤ ⁅L p, L q⁆ := Subgroup.commutator_mono inf_le_left inf_le_left
          _ ≤ L (p + q + 1) := commutator_lowerCentralSeries_le p q
      · calc ⁅L p ⊓ C, L q ⊓ C⁆ ≤ ⁅C, C⁆ := Subgroup.commutator_mono inf_le_right inf_le_right
          _ ≤ C := Subgroup.commutator_le_left C C
    have hM_bot : ∀ p q, k ≤ p + q + 1 → ⁅M p, M q⁆ = ⊥ := by
      intro p q hpq
      rw [← Subgroup.map_commutator, eq_bot_iff, Subgroup.map_le_iff_le_comap,
        MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact commutator_N_le_upperCentralSeries_k hk p q hpq
    have hM0_finIdx : (M 0).FiniteIndex := by
      have hN0 : N 0 = C := by simp [N, L, lowerCentralSeries_zero]
      rw [Subgroup.finiteIndex_iff]
      intro h0
      have hdvd := Subgroup.index_map_dvd (H := N 0) (QuotientGroup.mk'_surjective (upperCentralSeries G k))
      rw [h0, zero_dvd_iff, hN0] at hdvd
      exact Subgroup.finiteIndex_iff.mp hC_finIdx hdvd
    have hMk_fin : Finite (M k) := by
      have : Finite (N k) :=
        Finite.of_injective (fun x : N k => (⟨x.1, x.2.1⟩ : L k))
          (fun x y h => Subtype.ext (congrArg (fun z : L k => (z : G)) h))
      exact Finite.of_surjective
        (fun x : N k => (⟨π x.1, ⟨x.1, x.2, rfl⟩⟩ : M k))
        (by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    -- Finite set `R` of coset representatives of `M 0` in `Q`.
    have : Finite (Q ⧸ M 0) := (M 0).finite_quotient_of_finiteIndex
    let R : Set Q := Set.range (fun q : Q ⧸ M 0 => Quotient.out q)
    have hR_fin : R.Finite := Set.finite_range _
    have hR_cov : ∀ q : Q, ∃ r ∈ R, ∃ c ∈ M 0, q = r * c := by
      intro q
      let r : Q := Quotient.out (QuotientGroup.mk (s := M 0) q)
      have hq : QuotientGroup.mk (s := M 0) r = QuotientGroup.mk (s := M 0) q := Quotient.out_eq _
      have hc : r⁻¹ * q ∈ M 0 := QuotientGroup.eq.mp hq
      exact ⟨r, ⟨QuotientGroup.mk q, rfl⟩, r⁻¹ * q, hc, by group⟩
    -- Stage 3: Induction on `t ≤ k` showing `[M (k - t) : M (k - t) ∩ Z_t(Q)] < ∞`.
    have hStage3 : ∀ t : ℕ, t ≤ k →
        ((upperCentralSeries Q t).subgroupOf (M (k - t))).FiniteIndex := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        have : Finite (M k ⧸ (upperCentralSeries Q 0).subgroupOf (M k)) := inferInstance
        exact Subgroup.finiteIndex_of_finite_quotient
      | succ t iht =>
        intro ht
        let a : ℕ := k - (t + 1)
        have ha : a < k := by omega
        have ha1 : a + 1 = k - t := by omega
        have hka : k - a = t + 1 := by omega
        have hA_finIdx : ((upperCentralSeries Q t).subgroupOf (M (a + 1))).FiniteIndex := by
          rw [ha1]; exact iht (by omega)
        let A : Subgroup (M (a + 1)) := (upperCentralSeries Q t).subgroupOf (M (a + 1))
        have hA_norm : A.Normal := by
          constructor
          intro x hx y
          change (y : Q) * (x : Q) * (y : Q)⁻¹ ∈ upperCentralSeries Q t
          exact (inferInstance : (upperCentralSeries Q t).Normal).conj_mem _ hx (y : Q)
        let F := M (a + 1) ⧸ A
        have : Finite F := A.finite_quotient_of_finiteIndex
        -- `S ≤ M a` is the kernel of the conjugation action of `M a` on the finite group `F`.
        let conjAction : M a → (F → F) := fun x q =>
          Quotient.liftOn' q
            (fun y : M (a + 1) =>
              QuotientGroup.mk (s := A)
                ⟨(x : Q) * (y : Q) * (x : Q)⁻¹, (hM_norm (a + 1)).conj_mem _ y.2 (x : Q)⟩)
            (fun y₁ y₂ hy => by
              apply Quotient.sound
              have hy' : y₁⁻¹ * y₂ ∈ A := QuotientGroup.leftRel_apply.mp hy
              change (QuotientGroup.leftRel A) _ _
              rw [QuotientGroup.leftRel_apply]
              change ((x : Q) * (y₁ : Q) * (x : Q)⁻¹)⁻¹ * ((x : Q) * (y₂ : Q) * (x : Q)⁻¹) ∈
                upperCentralSeries Q t
              have heq : ((x : Q) * (y₁ : Q) * (x : Q)⁻¹)⁻¹ * ((x : Q) * (y₂ : Q) * (x : Q)⁻¹) =
                  (x : Q) * ((y₁ : Q)⁻¹ * (y₂ : Q)) * (x : Q)⁻¹ := by group
              rw [heq]
              exact (inferInstance : (upperCentralSeries Q t).Normal).conj_mem _ hy' (x : Q))
        let S : Subgroup (M a) :=
          { carrier := {x : M a | ∀ q : F, conjAction x q = q}
            one_mem' := fun q => by
              induction q using Quotient.inductionOn with
              | h y =>
                change QuotientGroup.mk (s := A) _ = QuotientGroup.mk (s := A) y
                congr 1; apply Subtype.ext; simp
            mul_mem' := by
              intro x₁ x₂ hx₁ hx₂ q
              have hcomp : conjAction (x₁ * x₂) q = conjAction x₁ (conjAction x₂ q) := by
                induction q using Quotient.inductionOn with
                | h y =>
                  change QuotientGroup.mk (s := A) _ = QuotientGroup.mk (s := A) _
                  congr 1; apply Subtype.ext; simp [mul_assoc]
              rw [hcomp, hx₂ q, hx₁ q]
            inv_mem' := by
              intro x hx q
              have hcomp : conjAction x (conjAction x⁻¹ q) = q := by
                induction q using Quotient.inductionOn with
                | h y =>
                  change QuotientGroup.mk (s := A) _ = QuotientGroup.mk (s := A) y
                  congr 1; apply Subtype.ext; simp [mul_assoc]
              have := hx (conjAction x⁻¹ q)
              rw [hcomp] at this
              exact this.symm }
        have hS_finIdx : S.FiniteIndex := by
          let ψ : M a ⧸ S → (F → F) :=
            Quotient.lift conjAction (fun x₁ x₂ hx => by
              funext q
              have hmem : x₁⁻¹ * x₂ ∈ S := QuotientGroup.leftRel_apply.mp hx
              have hcomp : conjAction x₂ q = conjAction x₁ (conjAction (x₁⁻¹ * x₂) q) := by
                induction q using Quotient.inductionOn with
                | h y =>
                  change QuotientGroup.mk (s := A) _ = QuotientGroup.mk (s := A) _
                  congr 1; apply Subtype.ext
                  change (x₂ : Q) * (y : Q) * (x₂ : Q)⁻¹ =
                    (x₁ : Q) * (((x₁ : Q)⁻¹ * (x₂ : Q)) * (y : Q) * ((x₁ : Q)⁻¹ * (x₂ : Q))⁻¹) * (x₁ : Q)⁻¹
                  group
              rw [hcomp, hmem q])
          have hψ_inj : Function.Injective ψ := by
            intro q₁ q₂ hq
            induction q₁ using Quotient.inductionOn with
            | h x₁ =>
              induction q₂ using Quotient.inductionOn with
              | h x₂ =>
                apply Quotient.sound
                change (QuotientGroup.leftRel S) x₁ x₂
                rw [QuotientGroup.leftRel_apply]
                intro y
                have hy_eq : conjAction x₁ y = conjAction x₂ y := congrFun hq y
                have hcomp : conjAction (x₁⁻¹ * x₂) y = conjAction x₁⁻¹ (conjAction x₂ y) := by
                  induction y using Quotient.inductionOn with
                  | h w =>
                    change QuotientGroup.mk (s := A) _ = QuotientGroup.mk (s := A) _
                    congr 1; apply Subtype.ext
                    change ((x₁ : Q)⁻¹ * (x₂ : Q)) * (w : Q) * ((x₁ : Q)⁻¹ * (x₂ : Q))⁻¹ =
                      (x₁ : Q)⁻¹ * ((x₂ : Q) * (w : Q) * (x₂ : Q)⁻¹) * ((x₁ : Q)⁻¹)⁻¹
                    group
                have hinv : conjAction x₁⁻¹ (conjAction x₁ y) = y := by
                  induction y using Quotient.inductionOn with
                  | h w =>
                    change QuotientGroup.mk (s := A) _ = QuotientGroup.mk (s := A) w
                    congr 1; apply Subtype.ext; simp [mul_assoc]
                rw [hcomp, ← hy_eq, hinv]
          have : Finite (M a ⧸ S) := Finite.of_injective ψ hψ_inj
          exact Subgroup.finiteIndex_of_finite_quotient
        -- For each `r ∈ R`, `x ↦ ⁅r, x⁆ mod A` is a homomorphism `S →* F`.
        have hcomm_M_a1 : ∀ r : Q, ∀ x : M a, ⁅r, (x : Q)⁆ ∈ M (a + 1) := by
          intro r x
          have : ⁅r, (x : Q)⁆ ∈ ⁅(⊤ : Subgroup Q), M a⁆ :=
            Subgroup.commutator_mem_commutator trivial x.2
          rw [Subgroup.commutator_comm] at this
          exact hM_step a this
        let φ : R → (S →* F) := fun r =>
          { toFun := fun x => QuotientGroup.mk (s := A) ⟨⁅r.1, ((x : M a) : Q)⁆, hcomm_M_a1 r.1 x.1⟩
            map_one' := by
              change QuotientGroup.mk (s := A) _ = 1
              rw [QuotientGroup.eq_one_iff]
              change ⁅r.1, (1 : Q)⁆ ∈ upperCentralSeries Q t
              simp [(upperCentralSeries Q t).one_mem]
            map_mul' := by
              intro x y
              change QuotientGroup.mk (s := A) _ =
                QuotientGroup.mk (s := A) _ * QuotientGroup.mk (s := A) _
              rw [← QuotientGroup.mk_mul]
              have hxy_conj :
                  QuotientGroup.mk (s := A)
                    ⟨((x : M a) : Q) * ⁅r.1, ((y : M a) : Q)⁆ * ((x : M a) : Q)⁻¹,
                      (hM_norm (a + 1)).conj_mem _ (hcomm_M_a1 r.1 y.1) ((x : M a) : Q)⟩ =
                  QuotientGroup.mk (s := A) ⟨⁅r.1, ((y : M a) : Q)⁆, hcomm_M_a1 r.1 y.1⟩ :=
                x.2 (QuotientGroup.mk (s := A) ⟨⁅r.1, ((y : M a) : Q)⁆, hcomm_M_a1 r.1 y.1⟩)
              have hmul_eq :
                  (⟨⁅r.1, (((x * y : S) : M a) : Q)⁆, hcomm_M_a1 r.1 (x * y).1⟩ : M (a + 1)) =
                  ⟨⁅r.1, ((x : M a) : Q)⁆, hcomm_M_a1 r.1 x.1⟩ *
                  ⟨((x : M a) : Q) * ⁅r.1, ((y : M a) : Q)⁆ * ((x : M a) : Q)⁻¹,
                    (hM_norm (a + 1)).conj_mem _ (hcomm_M_a1 r.1 y.1) ((x : M a) : Q)⟩ := by
                apply Subtype.ext
                change ⁅r.1, ((x : M a) : Q) * ((y : M a) : Q)⁆ =
                  ⁅r.1, ((x : M a) : Q)⁆ *
                    (((x : M a) : Q) * ⁅r.1, ((y : M a) : Q)⁆ * ((x : M a) : Q)⁻¹)
                rw [commutatorElement_mul_right_eq_mul_conj]
                group
              rw [hmul_eq, QuotientGroup.mk_mul, hxy_conj, ← QuotientGroup.mk_mul] }
        let HS : Subgroup S := ⨅ r : R, (φ r).ker
        have hHS_finIdx : HS.FiniteIndex := by
          have : Finite R := hR_fin.to_subtype
          rw [Subgroup.finiteIndex_iff]
          refine Subgroup.index_iInf_ne_zero fun r => ?_
          have : Finite (φ r).range := inferInstance
          have : Finite (S ⧸ (φ r).ker) :=
            Finite.of_equiv (φ r).range (QuotientGroup.quotientKerEquivRange (φ r)).symm.toEquiv
          exact Subgroup.finiteIndex_iff.mp Subgroup.finiteIndex_of_finite_quotient
        -- Map `HS` into `M a` and into `Q`, apply Stage 2!
        let HMa : Subgroup (M a) := HS.map S.subtype
        have hHMa_finIdx : HMa.FiniteIndex := by
          rw [Subgroup.finiteIndex_iff, Subgroup.index_map_of_injective (H := HS) S.subtype_injective]
          rw [Subgroup.subtype_range]
          exact mul_ne_zero (Subgroup.finiteIndex_iff.mp hHS_finIdx)
            (Subgroup.finiteIndex_iff.mp hS_finIdx)
        let HQ : Subgroup Q := HMa.map (M a).subtype
        have hHQ_le_Ma : HQ ≤ M a := by
          rintro _ ⟨x, _, rfl⟩; exact x.2
        have hHQ_R : ∀ r ∈ R, ∀ x ∈ HQ, ⁅r, x⁆ ∈ upperCentralSeries Q (k - a - 1) := by
          rintro r hr _ ⟨_, ⟨x, hxHS, rfl⟩, rfl⟩
          have hxker : x ∈ (φ ⟨r, hr⟩).ker := Subgroup.mem_iInf.mp hxHS ⟨r, hr⟩
          have hq1 : QuotientGroup.mk (s := A) ⟨⁅r, ((x : M a) : Q)⁆, hcomm_M_a1 r x.1⟩ = 1 := hxker
          rw [QuotientGroup.eq_one_iff] at hq1
          have hidx : k - a - 1 = t := by omega
          rw [hidx]
          exact hq1
        have hHQ_Z : HQ ≤ upperCentralSeries Q (t + 1) := by
          rw [← hka]
          exact subgroup_le_upperCentralSeries_of_commutator_reps
            M hM_anti hM_norm hM_le_L hM_step hM_comm hM_bot R hR_cov ha HQ hHQ_le_Ma hHQ_R
        have hHMa_le : HMa ≤ (upperCentralSeries Q (t + 1)).subgroupOf (M a) := by
          intro x hx
          exact hHQ_Z ⟨x, hx, rfl⟩
        exact Subgroup.finiteIndex_of_le (H := HMa) hHMa_le
    -- At `t = k`: `[M 0 : M 0 ∩ Z_k(Q)] < ∞` and `[Q : M 0] < ∞`, so `[Q : Z_k(Q)] < ∞`.
    have hZ_M0 : ((upperCentralSeries Q k).subgroupOf (M 0)).FiniteIndex := by
      have h := hStage3 k le_rfl
      rwa [Nat.sub_self] at h
    have hInf_finIdx : (upperCentralSeries Q k ⊓ M 0).FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, Subgroup.index_inf]
      exact mul_ne_zero (Subgroup.finiteIndex_iff.mp hZ_M0) (Subgroup.finiteIndex_iff.mp hM0_finIdx)
    have hZQ_finIdx : (upperCentralSeries Q k).FiniteIndex :=
      Subgroup.finiteIndex_of_le (H := upperCentralSeries Q k ⊓ M 0) inf_le_left
    -- Pull back along `π : G →* G ⧸ Z_k(G)` to get `[G : Z_{2k}(G)] < ∞`.
    have hcomap := comap_upperCentralSeries_quotient (G := G) k k
    have hG2k : ((upperCentralSeries Q k).comap π).FiniteIndex :=
      finiteIndex_comap π (upperCentralSeries Q k)
    rw [hcomap, ← two_mul] at hG2k
    exact hG2k

end TruthMines.GroupTheory.FiniteCommutatorAndFCGroups.Proof
