/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Steinitz Non-Free Projective `wedgeIndex` Lattice-Quotient Law, Dedekind Exterior Collapse, Class-Norm Shift, and Non-Principal $\mathbb{Z}[\sqrt{-5}]$ Witness

This module resolves the non-free Steinitz projective $\mathcal{O}_E$-lattice frontier question for
`Arithmetic.Parshin.SchemeSetting.wedgeIndex` and `DegreeIdentities` in Levent Alpöge's December 7,
2026 `BogomolovMiyaokaYau.lean` release (lines 178, 184, 188, 206, 211) over arbitrary number fields
`E` of class number `h_E ≥ 1` (without assuming `Module.Free (𝓞 E) M`):

1. **All-characteristic Dedekind ideal alternating collapse (`dedekind_ideal_alternating_fin2_eq_zero`,
   `dedekind_ideal_exteriorPower_two_subsingleton`)**:
   Over **every** Dedekind domain `R` and for **every** ideal `I : Ideal R`, using
   `Ideal.dvd_span_singleton` (`I * J = R · d` for `0 ≠ d ∈ I`) and integral-domain cancellation
   prior to module evaluation proves that **every** alternating bilinear map
   `B : I [⋀^Fin 2]→ₗ[R] N` vanishes identically (`B = 0`), forcing `Subsingleton (⋀[R]^2 I)` in
   every characteristic (including characteristic `2`).
2. **Exact Steinitz top exterior-power isomorphism (`steinitzExteriorPowerTopEquiv`)**:
   For every Dedekind domain `R`, every ideal `I : Ideal R`, and every `m : ℕ`, the rank-`(m + 1)`
   Steinitz module `SteinitzModule R I m = (Fin m → R) × I` (which represents every finitely
   generated torsion-free / projective `R`-module of rank `m + 1` up to isomorphism) satisfies
   `⋀[R]^(m + 1) ((Fin m → R) × I) ≃ₗ[R] I`, mapping `exteriorPower.ιMulti R (m + 1) ξ` to the
   `(m + 1) × (m + 1)` determinant `(steinitzMatrix ξ).det ∈ I`.
3. **Steinitz non-free `alpogeWedgeIndex` = full module quotient cardinality & class-norm formula
   over arbitrary number fields `E` (`steinitz_alpogeWedgeIndex_ringOfIntegers_eq_quotient_card`)**:
   Over `𝓞 E` for **any** number field `E`, for every nonzero ideal `I : Ideal (𝓞 E)`, every
   `m : ℕ`, and every `𝓞 E`-linearly independent tuple
   `ξ : Fin (m + 1) → (Fin m → 𝓞 E) × I`:
   - `alpogeWedgeIndex (𝓞 E) ξ ≠ 0`,
   - `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (((Fin m → 𝓞 E) × I) ⧸ Submodule.span (𝓞 E) (Set.range ξ))`,
   - `Ideal.absNorm I * alpogeWedgeIndex (𝓞 E) ξ = (Algebra.norm ℤ (steinitzMatrix ξ).det).natAbs`, and
   - `(alpogeWedgeIndex (𝓞 E) ξ : ℝ) = (∏ σ : E →+* ℂ, ‖σ (((steinitzMatrix ξ).det : 𝓞 E) : E)‖) / Ideal.absNorm I`,
   proving that a non-trivial Steinitz ideal class `[I] ∈ Cl(𝓞 E)` shifts `Real.log (wedgeIndex)` by
   `-Real.log (Ideal.absNorm I)`, which cancels identically across frame changes!
4. **Explicit non-principal / non-free class-number-`2` witness in `ℤ[√-5]`
   (`zSqrtNegFiveIdealTwo_not_principal`, `zSqrtNegFiveIdealTwo_not_free_rank_one`)**:
   Proves in `Zsqrtd (-5)` that `I₂ = Ideal.span {2, 1 + √-5}` is nonzero, proper, not principal,
   and admits no `1`-element `ℤ[√-5]`-basis, witnessing that the Steinitz projective regime strictly
   extends the free-module setting whenever `h_E > 1`.
-/

set_option autoImplicit false

namespace TruthMines.SteinitzWedgeAndSzpiroReductions

open scoped BigOperators Matrix NumberField TensorProduct
open Module NumberField

/-! ## 1. Verbatim `BogomolovMiyaokaYau.wedgeIndex` and rank-1 universal identity -/

/-- Verbatim model of `Arithmetic.Parshin.SchemeSetting.wedgeIndex` (`BogomolovMiyaokaYau.lean`
line 184). -/
noncomputable def alpogeWedgeIndex (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R ({exteriorPower.ιMulti R n ξ} : Set (⋀[R]^n M)))

/-- Rank-`1` universality: for **every** commutative ring `R`, **every** `R`-module `M` (free or
not), and **every** `ξ : Fin 1 → M`, `alpogeWedgeIndex R ξ = Nat.card (M ⧸ Submodule.span R (Set.range ξ))`. -/
theorem alpogeWedgeIndex_fin_one_eq_quotient_card (R : Type*) {M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (ξ : Fin 1 → M) :
    alpogeWedgeIndex R ξ = Nat.card (M ⧸ Submodule.span R (Set.range ξ)) := by
  unfold alpogeWedgeIndex
  let φ : M [⋀^Fin 1]→ₗ[R] M :=
    { toFun := fun v => v 0
      map_update_add' := fun v i x y => by
        rcases Fin.eq_zero i with rfl
        simp
      map_update_smul' := fun v i r x => by
        rcases Fin.eq_zero i with rfl
        simp
      map_eq_zero_of_eq' := fun _ i j _ hij => False.elim (hij (Subsingleton.elim i j)) }
  let f : ⋀[R]^1 M →ₗ[R] M := exteriorPower.alternatingMapLinearEquiv φ
  let g : M →ₗ[R] ⋀[R]^1 M :=
    { toFun := fun x => exteriorPower.ιMulti R 1 (fun _ => x)
      map_add' := fun x y => by
        have hup : (fun _ : Fin 1 => x + y) = Function.update (fun _ : Fin 1 => x) 0 (x + y) := by
          ext i; rcases Fin.eq_zero i with rfl; rfl
        have hx : Function.update (fun _ : Fin 1 => x) 0 x = fun _ => x := by
          ext i; rcases Fin.eq_zero i with rfl; rfl
        have hy : Function.update (fun _ : Fin 1 => x) 0 y = fun _ => y := by
          ext i; rcases Fin.eq_zero i with rfl; rfl
        rw [hup, (exteriorPower.ιMulti R 1).map_update_add, hx, hy]
      map_smul' := fun r x => by
        have hup : (fun _ : Fin 1 => r • x) = Function.update (fun _ : Fin 1 => x) 0 (r • x) := by
          ext i; rcases Fin.eq_zero i with rfl; rfl
        rw [hup, (exteriorPower.ιMulti R 1).map_update_smul]
        simp only [RingHom.id_apply]
        congr 2; ext i; rcases Fin.eq_zero i with rfl; rfl }
  have hfg : ∀ x : M, f (g x) = x := fun x => by
    dsimp [f, g]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have hgf_hom : g.comp f = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.id_coe, id_eq]
    dsimp [f, g]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    congr 1
    ext i; rcases Fin.eq_zero i with rfl; rfl
  let e : ⋀[R]^1 M ≃ₗ[R] M :=
    LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) hgf_hom
  have hrange : Set.range ξ = {ξ 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ => by rcases Fin.eq_zero i with rfl; exact hi.symm, fun hx => ⟨0, hx.symm⟩⟩
  have hmap : Submodule.map (e : ⋀[R]^1 M →ₗ[R] M)
      (Submodule.span R ({exteriorPower.ιMulti R 1 ξ} : Set (⋀[R]^1 M))) =
      Submodule.span R (Set.range ξ) := by
    rw [LinearMap.map_span, Set.image_singleton, hrange]
    change Submodule.span R ({f (exteriorPower.ιMulti R 1 ξ)} : Set M) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ e hmap).toEquiv

/-! ## 2. All-characteristic Dedekind ideal alternating collapse (`⋀[R]^2 I` is trivial) -/

private theorem ideal_mul_mem_fin_sum {R : Type*} [CommRing R] {I J : Ideal R} {z : R}
    (hz : z ∈ I * J) :
    ∃ (k : ℕ) (u : Fin k → I) (v : Fin k → J),
      z = ∑ r : Fin k, (u r : R) * (v r : R) := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro a ha b hb
    exact ⟨1, fun _ => ⟨a, ha⟩, fun _ => ⟨b, hb⟩, by simp⟩
  · rintro x y ⟨k₁, u₁, v₁, rfl⟩ ⟨k₂, u₂, v₂, rfl⟩
    refine ⟨k₁ + k₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

private theorem alternating_fin2_swap_add_eq_zero {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (B : M [⋀^Fin 2]→ₗ[R] N) (a b : M) :
    B ![a, b] + B ![b, a] = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h0 : B ![a + b, a + b] = 0 :=
    B.map_eq_zero_of_eq ![a + b, a + b] (i := 0) (j := 1) rfl h01
  have hup0 : (![a + b, a + b] : Fin 2 → M) = Function.update ![a, a + b] 0 (a + b) := by
    ext i; fin_cases i <;> rfl
  rw [hup0, B.map_update_add] at h0
  have h1 : Function.update (![a, a + b] : Fin 2 → M) 0 a = ![a, a + b] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update (![a, a + b] : Fin 2 → M) 0 b = ![b, a + b] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h2] at h0
  have hup1 : (![a, a + b] : Fin 2 → M) = Function.update ![a, a] 1 (a + b) := by
    ext i; fin_cases i <;> rfl
  have hup2 : (![b, a + b] : Fin 2 → M) = Function.update ![b, a] 1 (a + b) := by
    ext i; fin_cases i <;> rfl
  rw [hup1, B.map_update_add, hup2, B.map_update_add] at h0
  have haa : Function.update (![a, a] : Fin 2 → M) 1 a = ![a, a] := by ext i; fin_cases i <;> rfl
  have hab : Function.update (![a, a] : Fin 2 → M) 1 b = ![a, b] := by ext i; fin_cases i <;> rfl
  have hba : Function.update (![b, a] : Fin 2 → M) 1 a = ![b, a] := by ext i; fin_cases i <;> rfl
  have hbb : Function.update (![b, a] : Fin 2 → M) 1 b = ![b, b] := by ext i; fin_cases i <;> rfl
  rw [haa, hab, hba, hbb,
    B.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl h01,
    B.map_eq_zero_of_eq ![b, b] (i := 0) (j := 1) rfl h01,
    zero_add, add_zero] at h0
  exact h0

private theorem symmetric_coeff_alternating_fin2_sum_zero {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (B : M [⋀^Fin 2]→ₗ[R] N) :
    ∀ (k : ℕ) (u : Fin k → M) (c : Fin k → Fin k → R),
      (∀ r s : Fin k, c r s = c s r) →
      (∑ r : Fin k, ∑ s : Fin k, c r s • B ![u r, u s]) = 0 := by
  intro k
  induction k with
  | zero => intros; simp
  | succ k ih =>
      intro u c hsym
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.sum_univ_castSucc]
      rw [Finset.sum_add_distrib]
      have hmid :
          (∑ r : Fin k, c r.castSucc (Fin.last k) • B ![u r.castSucc, u (Fin.last k)]) +
            (∑ s : Fin k, c (Fin.last k) s.castSucc • B ![u (Fin.last k), u s.castSucc]) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hsym (Fin.last k) r.castSucc, ← smul_add,
          alternating_fin2_swap_add_eq_zero B (u r.castSucc) (u (Fin.last k)), smul_zero]
      have hlast : c (Fin.last k) (Fin.last k) • B ![u (Fin.last k), u (Fin.last k)] = 0 := by
        rw [B.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide : (0 : Fin 2) ≠ 1), smul_zero]
      have hinit :
          (∑ r : Fin k, ∑ s : Fin k, c r.castSucc s.castSucc • B ![u r.castSucc, u s.castSucc]) = 0 :=
        ih (fun r => u r.castSucc) (fun r s => c r.castSucc s.castSucc)
          (fun r s => hsym r.castSucc s.castSucc)
      rw [hinit, hlast, zero_add, add_zero, hmid]

/-- **All-Characteristic Dedekind Ideal Alternating Collapse**:
over **every** Dedekind domain `R` and for **every** ideal `I : Ideal R`, every alternating
bilinear map `B : I [⋀^Fin 2]→ₗ[R] N` into any `R`-module `N` vanishes identically (`B = 0`). -/
theorem dedekind_ideal_alternating_fin2_eq_zero {R N : Type*} [CommRing R]
    [IsDedekindDomain R] [AddCommGroup N] [Module R N]
    (I : Ideal R) (B : I [⋀^Fin 2]→ₗ[R] N) :
    B = 0 := by
  ext w
  by_cases hI : I = ⊥
  · have hw0 : w 0 = 0 := Subtype.ext (by simpa [hI] using (w 0).2)
    have hup : w = Function.update w 0 0 := by
      funext i; fin_cases i
      · exact hw0
      · rfl
    rw [hup, B.map_update_zero]
    rfl
  · obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨J, hIJ⟩ := Ideal.dvd_span_singleton.mpr hd_mem
    have hd_IJ : d ∈ I * J := by
      rw [← hIJ]
      exact Ideal.mem_span_singleton_self d
    obtain ⟨k, u, v, hd_sum⟩ := ideal_mul_mem_fin_sum hd_IJ
    have hex_coeff : ∀ x : I, ∀ r : Fin k, ∃ α : R, (x : R) * (v r : R) = d * α := by
      intro x r
      have hmem : (x : R) * (v r : R) ∈ Ideal.span ({d} : Set R) := by
        rw [hIJ]
        exact Ideal.mul_mem_mul x.2 (v r).2
      rcases Ideal.mem_span_singleton.mp hmem with ⟨α, hα⟩
      exact ⟨α, hα⟩
    choose α hα using hex_coeff (w 0)
    choose β hβ using hex_coeff (w 1)
    have hw0_sum : w 0 = ∑ r : Fin k, α r • u r := by
      apply Subtype.ext
      have hmul : d * ((w 0 : R) - ∑ r : Fin k, α r * (u r : R)) = 0 := by
        rw [mul_sub, Finset.mul_sum]
        have hsum_eq :
            (∑ r : Fin k, d * (α r * (u r : R))) = d * (w 0 : R) := by
          calc (∑ r : Fin k, d * (α r * (u r : R)))
              = ∑ r : Fin k, ((w 0 : R) * (v r : R)) * (u r : R) := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [← mul_assoc, ← hα r]
            _ = (w 0 : R) * ∑ r : Fin k, (u r : R) * (v r : R) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ = d * (w 0 : R) := by rw [← hd_sum, mul_comm]
        rw [hsum_eq, sub_self]
      have hsub0 : (w 0 : R) - ∑ r : Fin k, α r * (u r : R) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hd_ne
      rw [sub_eq_zero.mp hsub0, AddSubmonoidClass.coe_finsetSum]
      rfl
    have hw1_sum : w 1 = ∑ s : Fin k, β s • u s := by
      apply Subtype.ext
      have hmul : d * ((w 1 : R) - ∑ s : Fin k, β s * (u s : R)) = 0 := by
        rw [mul_sub, Finset.mul_sum]
        have hsum_eq :
            (∑ s : Fin k, d * (β s * (u s : R))) = d * (w 1 : R) := by
          calc (∑ s : Fin k, d * (β s * (u s : R)))
              = ∑ s : Fin k, ((w 1 : R) * (v s : R)) * (u s : R) := by
                  refine Finset.sum_congr rfl fun s _ => ?_
                  rw [← mul_assoc, ← hβ s]
            _ = (w 1 : R) * ∑ s : Fin k, (u s : R) * (v s : R) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ => by ring
            _ = d * (w 1 : R) := by rw [← hd_sum, mul_comm]
        rw [hsum_eq, sub_self]
      have hsub0 : (w 1 : R) - ∑ s : Fin k, β s * (u s : R) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hd_ne
      rw [sub_eq_zero.mp hsub0, AddSubmonoidClass.coe_finsetSum]
      rfl
    have hsym : ∀ r s : Fin k, α r * β s = α s * β r := by
      intro r s
      have hd2_ne : d * d ≠ 0 := mul_ne_zero hd_ne hd_ne
      apply mul_left_cancel₀ hd2_ne
      calc (d * d) * (α r * β s)
          = (d * α r) * (d * β s) := by ring
        _ = ((w 0 : R) * (v r : R)) * ((w 1 : R) * (v s : R)) := by rw [← hα r, ← hβ s]
        _ = ((w 1 : R) * (v r : R)) * ((w 0 : R) * (v s : R)) := by ring
        _ = (d * β r) * (d * α s) := by rw [hβ r, hα s]
        _ = (d * d) * (α s * β r) := by ring
    have hw_eq : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw_eq, hw0_sum, hw1_sum]
    have hup0 :
        (![∑ r : Fin k, α r • u r, ∑ s : Fin k, β s • u s] : Fin 2 → I) =
          Function.update ![0, ∑ s : Fin k, β s • u s] 0 (∑ r : Fin k, α r • u r) := by
      ext i; fin_cases i <;> rfl
    rw [hup0, B.map_update_sum]
    have hexpand :
        (∑ r : Fin k,
          B (Function.update (![0, ∑ s : Fin k, β s • u s] : Fin 2 → I) 0 (α r • u r))) =
        ∑ r : Fin k, ∑ s : Fin k, (α r * β s) • B ![u r, u s] := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [B.map_update_smul]
      have hup1 :
          Function.update (![0, ∑ s : Fin k, β s • u s] : Fin 2 → I) 0 (u r) =
            Function.update ![u r, 0] 1 (∑ s : Fin k, β s • u s) := by
        ext i; fin_cases i <;> rfl
      rw [hup1, B.map_update_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [B.map_update_smul, smul_smul]
      congr 2
      ext i; fin_cases i <;> rfl
    rw [hexpand]
    exact symmetric_coeff_alternating_fin2_sum_zero B k u (fun r s => α r * β s) hsym

/-- Every ideal `I` of a Dedekind domain `R` has trivial second exterior power `⋀[R]^2 I`. -/
theorem dedekind_ideal_exteriorPower_two_subsingleton {R : Type*} [CommRing R]
    [IsDedekindDomain R] (I : Ideal R) :
    Subsingleton (⋀[R]^2 I) := by
  refine Subsingleton.intro fun x y => ?_
  have hid : (LinearMap.id : ⋀[R]^2 I →ₗ[R] ⋀[R]^2 I) = 0 := by
    rw [← exteriorPower.alternatingMapLinearEquiv_ιMulti,
      dedekind_ideal_alternating_fin2_eq_zero I (exteriorPower.ιMulti R 2), map_zero]
  have hx : LinearMap.id x = (0 : ⋀[R]^2 I →ₗ[R] ⋀[R]^2 I) x := congrFun (congrArg DFunLike.coe hid) x
  have hy : LinearMap.id y = (0 : ⋀[R]^2 I →ₗ[R] ⋀[R]^2 I) y := congrFun (congrArg DFunLike.coe hid) y
  simpa using hx.trans hy.symm

/-! ## 3. Exact Steinitz top exterior-power isomorphism `⋀[R]^(m + 1) ((Fin m → R) × I) ≃ₗ[R] I` -/

/-- The rank-`(m + 1)` Steinitz module `(Fin m → R) × I` attached to an ideal `I : Ideal R`. -/
abbrev SteinitzModule (R : Type*) [CommRing R] (I : Ideal R) (m : ℕ) : Type _ :=
  (Fin m → R) × I

/-- Canonical `R`-linear embedding `(x, a) ↦ Fin.snoc x (a : R)` of `SteinitzModule R I m` into
`Fin (m + 1) → R`. -/
def steinitzToAmbientLM {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    SteinitzModule R I m →ₗ[R] (Fin (m + 1) → R) where
  toFun v := Fin.snoc v.1 (v.2 : R)
  map_add' x y := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  map_smul' r x := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]

theorem steinitzToAmbientLM_injective {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    Function.Injective (steinitzToAmbientLM I m) := by
  intro x y hxy
  ext j
  · have hj := congrFun hxy j.castSucc
    simpa [steinitzToAmbientLM, Fin.snoc_castSucc] using hj
  · have hl := congrFun hxy (Fin.last m)
    simpa [steinitzToAmbientLM, Fin.snoc_last] using hl

/-- The `(m + 1) × (m + 1)` ambient matrix attached to `ξ : Fin (m + 1) → SteinitzModule R I m`. -/
def steinitzMatrix {R : Type*} [CommRing R] {I : Ideal R} {m : ℕ}
    (ξ : Fin (m + 1) → SteinitzModule R I m) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i k => steinitzToAmbientLM I m (ξ i) k

theorem steinitzMatrix_det_mem_ideal {R : Type*} [CommRing R] {I : Ideal R} {m : ℕ}
    (ξ : Fin (m + 1) → SteinitzModule R I m) :
    (steinitzMatrix ξ).det ∈ I := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem I fun σ _ => ?_
  have hprod_mem : (∏ k : Fin (m + 1), steinitzMatrix ξ (σ k) k) ∈ I := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last m))]
    have hlast : steinitzMatrix ξ (σ (Fin.last m)) (Fin.last m) ∈ I := by
      change steinitzToAmbientLM I m (ξ (σ (Fin.last m))) (Fin.last m) ∈ I
      simp [steinitzToAmbientLM]
    exact Ideal.mul_mem_right _ I hlast
  exact zsmul_mem hprod_mem (Equiv.Perm.sign σ)

/-- The alternating `(m + 1)`-multilinear determinant map `SteinitzModule R I m → I`. -/
noncomputable def steinitzDetAlternating {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    SteinitzModule R I m [⋀^Fin (m + 1)]→ₗ[R] I :=
  ((Matrix.detRowAlternating : (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R).compLinearMap
    (steinitzToAmbientLM I m)).codRestrict I fun ξ => steinitzMatrix_det_mem_ideal ξ

@[simp]
theorem steinitzDetAlternating_coe {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ)
    (ξ : Fin (m + 1) → SteinitzModule R I m) :
    (steinitzDetAlternating I m ξ : R) = (steinitzMatrix ξ).det :=
  rfl

private def steinitzBasisElem {R : Type*} [CommRing R] (I : Ideal R) {m : ℕ} (j : Fin m) :
    SteinitzModule R I m :=
  (Pi.single j 1, 0)

private def steinitzStdFrame {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) (a : I) :
    Fin (m + 1) → SteinitzModule R I m :=
  Fin.snoc (fun j : Fin m => steinitzBasisElem I j) (0, a)

/-- Forward `R`-linear map `⋀[R]^(m + 1) (SteinitzModule R I m) →ₗ[R] I` induced by
`steinitzDetAlternating`. -/
noncomputable def steinitzDetHom {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    ⋀[R]^(m + 1) (SteinitzModule R I m) →ₗ[R] I :=
  exteriorPower.alternatingMapLinearEquiv (steinitzDetAlternating I m)

/-- Inverse `R`-linear map `I →ₗ[R] ⋀[R]^(m + 1) (SteinitzModule R I m)` sending `a ∈ I` to
`e_0 ∧ ⋯ ∧ e_{m - 1} ∧ (0, a)`. -/
noncomputable def steinitzWedgeInsertHom {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    I →ₗ[R] ⋀[R]^(m + 1) (SteinitzModule R I m) where
  toFun a := exteriorPower.ιMulti R (m + 1) (steinitzStdFrame I m a)
  map_add' a b := by
    have hup :
        steinitzStdFrame I m (a + b) =
          Function.update (steinitzStdFrame I m 0) (Fin.last m) ((0, a) + (0, b)) := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · ext <;> simp [steinitzStdFrame, Fin.snoc_last]
      · simp [steinitzStdFrame, Fin.snoc_castSucc]
    rw [hup, (exteriorPower.ιMulti R (m + 1)).map_update_add]
    congr 1
    · congr 1; funext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [steinitzStdFrame]
    · congr 1; funext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [steinitzStdFrame]
  map_smul' r a := by
    have hup :
        steinitzStdFrame I m (r • a) =
          Function.update (steinitzStdFrame I m 0) (Fin.last m) (r • ((0 : Fin m → R), a)) := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · ext <;> simp [steinitzStdFrame, Fin.snoc_last]
      · simp [steinitzStdFrame, Fin.snoc_castSucc]
    rw [hup, (exteriorPower.ιMulti R (m + 1)).map_update_smul]
    simp only [RingHom.id_apply]
    congr 2
    funext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [steinitzStdFrame]

private theorem steinitzDetAlternating_stdFrame {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ)
    (a : I) :
    steinitzDetAlternating I m (steinitzStdFrame I m a) = a := by
  apply Subtype.ext
  rw [steinitzDetAlternating_coe]
  have hdiag :
      steinitzMatrix (steinitzStdFrame I m a) =
        Matrix.diagonal (Fin.snoc (fun _ : Fin m => (1 : R)) (a : R)) := by
    apply Matrix.ext
    intro i k
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine Fin.lastCases ?_ (fun l => ?_) k
      · simp [steinitzMatrix, steinitzToAmbientLM, steinitzStdFrame]
      · rw [Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last l).symm]
        simp [steinitzMatrix, steinitzToAmbientLM, steinitzStdFrame]
    · refine Fin.lastCases ?_ (fun l => ?_) k
      · rw [Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j)]
        simp [steinitzMatrix, steinitzToAmbientLM, steinitzStdFrame, steinitzBasisElem]
      · by_cases hjl : j = l
        · subst hjl
          simp [steinitzMatrix, steinitzToAmbientLM, steinitzStdFrame, steinitzBasisElem]
        · have hne : j.castSucc ≠ l.castSucc := fun h => hjl (Fin.castSucc_inj.mp h)
          simp [steinitzMatrix, steinitzToAmbientLM, steinitzStdFrame, steinitzBasisElem,
            hne, hjl]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp

private def idealInsertLM {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    I →ₗ[R] SteinitzModule R I m where
  toFun a := (0, a)
  map_add' a b := by ext <;> simp
  map_smul' r a := by ext <;> simp

private def twoSlotIdealRestriction {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {I : Ideal R} {m : ℕ} (A : SteinitzModule R I m [⋀^Fin (m + 1)]→ₗ[R] N)
    (v : Fin (m + 1) → SteinitzModule R I m) {k₁ k₂ : Fin (m + 1)} (hk₁₂ : k₁ ≠ k₂) :
    I [⋀^Fin 2]→ₗ[R] N where
  toFun w := A (Function.update (Function.update v k₁ (idealInsertLM I m (w 0)))
    k₂ (idealInsertLM I m (w 1)))
  map_update_add' w p x y := by
    have h01 : (0 : Fin 2) ≠ 1 := fun h => by
      have := congrArg Fin.val h; norm_num at this
    have hs0 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · have hcomm : ∀ z : I,
          Function.update (Function.update v k₁ (idealInsertLM I m (Function.update w 0 z 0)))
            k₂ (idealInsertLM I m (Function.update w 0 z 1)) =
          Function.update (Function.update v k₂ (idealInsertLM I m (w 1)))
            k₁ (idealInsertLM I m z) := fun z => by
        rw [Function.update_self, Function.update_of_ne h01.symm, Function.update_comm hk₁₂]
      rw [hcomm (x + y), hcomm x, hcomm y, map_add (idealInsertLM I m), A.map_update_add]
    · rcases Fin.eq_zero q with rfl
      rw [hs0]
      have h1 : ∀ z : I,
          Function.update (Function.update v k₁ (idealInsertLM I m (Function.update w 1 z 0)))
            k₂ (idealInsertLM I m (Function.update w 1 z 1)) =
          Function.update (Function.update v k₁ (idealInsertLM I m (w 0)))
            k₂ (idealInsertLM I m z) := fun z => by
        rw [Function.update_self, Function.update_of_ne h01]
      rw [h1 (x + y), h1 x, h1 y, map_add (idealInsertLM I m), A.map_update_add]
  map_update_smul' w p r x := by
    have h01 : (0 : Fin 2) ≠ 1 := fun h => by
      have := congrArg Fin.val h; norm_num at this
    have hs0 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · have hcomm : ∀ z : I,
          Function.update (Function.update v k₁ (idealInsertLM I m (Function.update w 0 z 0)))
            k₂ (idealInsertLM I m (Function.update w 0 z 1)) =
          Function.update (Function.update v k₂ (idealInsertLM I m (w 1)))
            k₁ (idealInsertLM I m z) := fun z => by
        rw [Function.update_self, Function.update_of_ne h01.symm, Function.update_comm hk₁₂]
      rw [hcomm (r • x), hcomm x, map_smul (idealInsertLM I m), A.map_update_smul]
    · rcases Fin.eq_zero q with rfl
      rw [hs0]
      have h1 : ∀ z : I,
          Function.update (Function.update v k₁ (idealInsertLM I m (Function.update w 1 z 0)))
            k₂ (idealInsertLM I m (Function.update w 1 z 1)) =
          Function.update (Function.update v k₁ (idealInsertLM I m (w 0)))
            k₂ (idealInsertLM I m z) := fun z => by
        rw [Function.update_self, Function.update_of_ne h01]
      rw [h1 (r • x), h1 x, map_smul (idealInsertLM I m), A.map_update_smul]
  map_eq_zero_of_eq' w p₁ p₂ hwp hpne := by
    have hw01 : w 0 = w 1 := by
      rcases Fin.eq_zero_or_eq_succ p₁ with rfl | ⟨q₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ p₂ with rfl | ⟨q₂, rfl⟩
      · exact False.elim (hpne rfl)
      · rcases Fin.eq_zero q₂ with rfl; exact hwp
      · rcases Fin.eq_zero q₁ with rfl; exact hwp.symm
      · rcases Fin.eq_zero q₁ with rfl; rcases Fin.eq_zero q₂ with rfl; exact False.elim (hpne rfl)
    let u := Function.update (Function.update v k₁ (idealInsertLM I m (w 0)))
      k₂ (idealInsertLM I m (w 1))
    have hu_eq : u k₁ = u k₂ := by
      dsimp [u]
      rw [Function.update_of_ne hk₁₂, Function.update_self, Function.update_self, hw01]
    exact A.map_eq_zero_of_eq u hu_eq hk₁₂

private theorem alternating_eq_zero_of_two_ideal_slots {R N : Type*} [CommRing R]
    [IsDedekindDomain R] [AddCommGroup N] [Module R N]
    {I : Ideal R} {m : ℕ} (A : SteinitzModule R I m [⋀^Fin (m + 1)]→ₗ[R] N)
    (v : Fin (m + 1) → SteinitzModule R I m) {k₁ k₂ : Fin (m + 1)} (hk₁₂ : k₁ ≠ k₂)
    {a₁ a₂ : I} (hv₁ : v k₁ = (0, a₁)) (hv₂ : v k₂ = (0, a₂)) :
    A v = 0 := by
  have hB0 : twoSlotIdealRestriction A v hk₁₂ = 0 :=
    dedekind_ideal_alternating_fin2_eq_zero I (twoSlotIdealRestriction A v hk₁₂)
  have hval := congrFun (congrArg DFunLike.coe hB0) ![a₁, a₂]
  have hv_upd :
      Function.update (Function.update v k₁ (idealInsertLM I m a₁))
        k₂ (idealInsertLM I m a₂) = v := by
    funext k
    by_cases hk2 : k = k₂
    · subst hk2; simp [idealInsertLM, hv₂]
    · rw [Function.update_of_ne hk2]
      by_cases hk1 : k = k₁
      · subst hk1; simp [idealInsertLM, hv₁]
      · rw [Function.update_of_ne hk1]
  simpa [twoSlotIdealRestriction, hv_upd] using hval

/-- **Exact Steinitz Top Exterior-Power Isomorphism**:
for **every** Dedekind domain `R`, **every** ideal `I : Ideal R`, and **every** `m : ℕ`,
`⋀[R]^(m + 1) ((Fin m → R) × I) ≃ₗ[R] I`, sending `exteriorPower.ιMulti R (m + 1) ξ` to
`⟨(steinitzMatrix ξ).det, steinitzMatrix_det_mem_ideal ξ⟩`. -/
noncomputable def steinitzExteriorPowerTopEquiv {R : Type*} [CommRing R]
    [IsDedekindDomain R] (I : Ideal R) (m : ℕ) :
    ⋀[R]^(m + 1) (SteinitzModule R I m) ≃ₗ[R] I := by
  refine LinearEquiv.ofLinearMap (steinitzDetHom I m) (steinitzWedgeInsertHom I m) ?_ ?_
  · apply LinearMap.ext
    intro a
    change steinitzDetHom I m (exteriorPower.ιMulti R (m + 1) (steinitzStdFrame I m a)) = a
    unfold steinitzDetHom
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact steinitzDetAlternating_stdFrame I m a
  · classical
    let s : Set (SteinitzModule R I m) :=
      Set.range (steinitzBasisElem I (m := m)) ∪ Set.range (fun a : I => ((0 : Fin m → R), a))
    have hs_span : Submodule.span R s = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_decomp :
          v = (∑ j : Fin m, v.1 j • steinitzBasisElem I j) + ((0 : Fin m → R), v.2) := by
        apply Prod.ext
        · ext j
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, steinitzBasisElem, add_zero]
          rw [Finset.sum_apply]
          simp [Pi.single_apply]
        · rw [Prod.snd_add, Prod.snd_sum]
          simp [steinitzBasisElem]
      rw [hv_decomp]
      refine Submodule.add_mem _ ?_ (Submodule.subset_span (Or.inr ⟨v.2, rfl⟩))
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (v.1 j) (Submodule.subset_span (Or.inl ⟨j, rfl⟩))
    have htop := exteriorPower.ιMulti_span_of_span R (m + 1) (SteinitzModule R I m) hs_span
    rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ htop]
    rintro ⟨_, ⟨v, hv_mem, rfl⟩⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
    unfold steinitzDetHom
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    let T : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun k => ∃ a : I, v k = (0, a)
    by_cases hcard0 : T.card = 0
    · rw [Finset.card_eq_zero] at hcard0
      have hall_left : ∀ k : Fin (m + 1), ∃ j : Fin m, v k = steinitzBasisElem I j := by
        intro k
        rcases hv_mem (Set.mem_range_self k) with ⟨j, hj⟩ | ⟨a, ha⟩
        · exact ⟨j, hj.symm⟩
        · exfalso
          have hkT : k ∈ T := by simp [T, ha.symm]
          simp [hcard0] at hkT
      choose idx hidx using hall_left
      obtain ⟨k₁, k₂, hk_ne, hidx_eq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt idx (by simp : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)))
      have hv_eq : v k₁ = v k₂ := by rw [hidx k₁, hidx k₂, hidx_eq]
      rw [(steinitzDetAlternating I m).map_eq_zero_of_eq v hv_eq hk_ne,
        (exteriorPower.ιMulti R (m + 1)).map_eq_zero_of_eq v hv_eq hk_ne, map_zero]
    · by_cases hcard1 : T.card = 1
      · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
        have hk₀_mem : k₀ ∈ T := by rw [hk₀]; exact Finset.mem_singleton_self k₀
        obtain ⟨a₀, ha₀⟩ : ∃ a : I, v k₀ = (0, a) := (Finset.mem_filter.mp hk₀_mem).2
        have hother : ∀ k : Fin (m + 1), k ≠ k₀ → ∃ j : Fin m, v k = steinitzBasisElem I j := by
          intro k hk
          rcases hv_mem (Set.mem_range_self k) with ⟨j, hj⟩ | ⟨a, ha⟩
          · exact ⟨j, hj.symm⟩
          · exfalso
            have hkT : k ∈ T := by simp [T, ha.symm]
            rw [hk₀, Finset.mem_singleton] at hkT
            exact hk hkT
        by_cases hdup : ∃ k₁ k₂ : {k : Fin (m + 1) // k ≠ k₀},
            k₁ ≠ k₂ ∧ Classical.choose (hother k₁.1 k₁.2) = Classical.choose (hother k₂.1 k₂.2)
        · rcases hdup with ⟨k₁, k₂, hk_ne, hch_eq⟩
          have hk12_ne : k₁.1 ≠ k₂.1 := fun h => hk_ne (Subtype.ext h)
          have hv_eq : v k₁.1 = v k₂.1 := by
            rw [Classical.choose_spec (hother k₁.1 k₁.2),
              Classical.choose_spec (hother k₂.1 k₂.2), hch_eq]
          rw [(steinitzDetAlternating I m).map_eq_zero_of_eq v hv_eq hk12_ne,
            (exteriorPower.ιMulti R (m + 1)).map_eq_zero_of_eq v hv_eq hk12_ne, map_zero]
        · push Not at hdup
          let f : Fin (m + 1) → Fin (m + 1) := fun k =>
            if hk : k = k₀ then Fin.last m
            else (Classical.choose (hother k hk)).castSucc
          have hf_inj : Function.Injective f := by
            intro k₁ k₂ hfk
            dsimp [f] at hfk
            split_ifs at hfk with h1 h2 h2
            · rw [h1, h2]
            · exact False.elim (Fin.castSucc_ne_last _ hfk.symm)
            · exact False.elim (Fin.castSucc_ne_last _ hfk)
            · have hj_eq := Fin.castSucc_inj.mp hfk
              by_contra hne
              exact absurd hj_eq (fun h => by
                have := hdup ⟨k₁, h1⟩ ⟨k₂, h2⟩ (fun hs => hne (congrArg Subtype.val hs))
                exact this h)
          let σ : Equiv.Perm (Fin (m + 1)) :=
            Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
          have hv_perm : v = steinitzStdFrame I m a₀ ∘ σ := by
            funext k
            change v k = steinitzStdFrame I m a₀ (f k)
            dsimp [f]
            split_ifs with hk
            · subst hk
              rw [ha₀]
              simp [steinitzStdFrame, Fin.snoc_last]
            · have hj : v k = steinitzBasisElem I (Classical.choose (hother k hk)) :=
                Classical.choose_spec (hother k hk)
              exact hj.trans (by simp [steinitzStdFrame, Fin.snoc_castSucc])
          rw [hv_perm,
            (steinitzDetAlternating I m).map_perm (steinitzStdFrame I m a₀) σ,
            (exteriorPower.ιMulti R (m + 1)).map_perm (steinitzStdFrame I m a₀) σ,
            steinitzDetAlternating_stdFrame I m a₀]
          simp only [Units.smul_def, map_zsmul]
          rfl
      · have hgt1 : 1 < T.card := by omega
        obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp hgt1
        obtain ⟨a₁, ha₁⟩ := (Finset.mem_filter.mp hk₁).2
        obtain ⟨a₂, ha₂⟩ := (Finset.mem_filter.mp hk₂).2
        rw [alternating_eq_zero_of_two_ideal_slots (steinitzDetAlternating I m) v hk₁₂ ha₁ ha₂,
          alternating_eq_zero_of_two_ideal_slots (exteriorPower.ιMulti R (m + 1)) v hk₁₂ ha₁ ha₂,
          map_zero]

@[simp]
theorem steinitzExteriorPowerTopEquiv_apply_ιMulti {R : Type*} [CommRing R]
    [IsDedekindDomain R] (I : Ideal R) (m : ℕ)
    (ξ : Fin (m + 1) → SteinitzModule R I m) :
    ((steinitzExteriorPowerTopEquiv I m (exteriorPower.ιMulti R (m + 1) ξ)) : R) =
      (steinitzMatrix ξ).det := by
  change ((steinitzDetHom I m (exteriorPower.ιMulti R (m + 1) ξ)) : R) = _
  unfold steinitzDetHom
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, steinitzDetAlternating_coe]

/-- Over **every** Dedekind domain `R`, **every** ideal `I : Ideal R`, and **every** `m : ℕ`,
`alpogeWedgeIndex R ξ` on `SteinitzModule R I m` equals the quotient cardinality of `I` modulo the
`R`-span of `(steinitzMatrix ξ).det ∈ I`. -/
theorem steinitz_alpogeWedgeIndex_eq_ideal_quotient_card {R : Type*} [CommRing R]
    [IsDedekindDomain R] (I : Ideal R) (m : ℕ)
    (ξ : Fin (m + 1) → SteinitzModule R I m) :
    alpogeWedgeIndex R ξ =
      Nat.card (I ⧸ Submodule.span R ({⟨(steinitzMatrix ξ).det, steinitzMatrix_det_mem_ideal ξ⟩} : Set I)) := by
  unfold alpogeWedgeIndex
  let e := steinitzExteriorPowerTopEquiv I m
  have hmap :
      Submodule.map (e : ⋀[R]^(m + 1) (SteinitzModule R I m) →ₗ[R] I)
        (Submodule.span R
          ({exteriorPower.ιMulti R (m + 1) ξ} : Set (⋀[R]^(m + 1) (SteinitzModule R I m)))) =
      Submodule.span R ({⟨(steinitzMatrix ξ).det, steinitzMatrix_det_mem_ideal ξ⟩} : Set I) := by
    rw [LinearMap.map_span, Set.image_singleton]
    have himg :
        e (exteriorPower.ιMulti R (m + 1) ξ) =
          ⟨(steinitzMatrix ξ).det, steinitzMatrix_det_mem_ideal ξ⟩ := by
      apply Subtype.ext
      exact steinitzExteriorPowerTopEquiv_apply_ιMulti I m ξ
    change Submodule.span R ({e (exteriorPower.ιMulti R (m + 1) ξ)} : Set I) = _
    rw [himg]
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ e hmap).toEquiv

/-! ## 4. Non-free Steinitz projective `wedgeIndex` = lattice quotient cardinality & class-norm shift over arbitrary number fields `E` -/

private theorem abs_intNorm_eq_prod_embeddings {E : Type*} [Field E] [NumberField E] (r : 𝓞 E) :
    |(Algebra.norm ℤ r : ℝ)| = ∏ σ : E →+* ℂ, ‖σ (r : E)‖ := by
  classical
  have hq : ((Algebra.norm ℤ r : ℚ) : ℝ) = (Algebra.norm ℤ r : ℝ) := by norm_cast
  rw [← hq, Algebra.coe_norm_int]
  let q : ℚ := Algebra.norm ℚ (r : E)
  change |(q : ℝ)| = ∏ σ : E →+* ℂ, ‖σ (r : E)‖
  have hrat_norm : |(q : ℝ)| = ‖algebraMap ℚ ℂ q‖ := (Complex.norm_ratCast q).symm
  rw [hrat_norm]
  dsimp [q]
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (r : E), norm_prod]
  let eAlg : (E →ₐ[ℚ] ℂ) ≃ (E →+* ℂ) :=
    { toFun := fun τ => τ.toRingHom
      invFun := fun σ => σ.toRatAlgHom
      left_inv := fun τ => by ext x; rfl
      right_inv := fun σ => by ext x; rfl }
  exact Fintype.prod_equiv eAlg
    (fun τ : E →ₐ[ℚ] ℂ => ‖τ (r : E)‖)
    (fun σ : E →+* ℂ => ‖σ (r : E)‖)
    (fun _ => rfl)

private theorem submodule_quotient_card_eq_toAddSubgroup_index {R G : Type*} [CommRing R]
    [AddCommGroup G] [Module R G] (S : Submodule R G) :
    Nat.card (G ⧸ S) = S.toAddSubgroup.index := by
  rw [AddSubgroup.index_eq_card]
  let qEquiv : (G ⧸ S) ≃ (G ⧸ S.toAddSubgroup) :=
    { toFun := Quotient.map' id (fun _ _ h => h)
      invFun := Quotient.map' id (fun _ _ h => h)
      left_inv := fun q => by induction q using Quotient.inductionOn'; rfl
      right_inv := fun q => by induction q using Quotient.inductionOn'; rfl }
  exact Nat.card_congr qEquiv

private theorem free_ambient_det_eq_quotient_card
    (E : Type*) [Field E] [NumberField E] {n : ℕ}
    {η : Fin n → (Fin n → 𝓞 E)} (hη : LinearIndependent (𝓞 E) η) :
    (Algebra.norm ℤ ((Pi.basisFun (𝓞 E) (Fin n)).det η)).natAbs =
        Nat.card ((Fin n → 𝓞 E) ⧸ Submodule.span (𝓞 E) (Set.range η)) ∧
      Nat.card ((Fin n → 𝓞 E) ⧸ Submodule.span (𝓞 E) (Set.range η)) ≠ 0 := by
  let M := Fin n → 𝓞 E
  let b := Pi.basisFun (𝓞 E) (Fin n)
  let _ : Module.Free ℤ M := Module.Free.trans (R := ℤ) (S := 𝓞 E) (M := M)
  let _ : Module.Finite ℤ M := Module.Finite.trans (R := ℤ) (A := 𝓞 E) (M := M)
  let N : Submodule (𝓞 E) M := Submodule.span (𝓞 E) (Set.range η)
  let bN : Module.Basis (Fin n) (𝓞 E) N := Module.Basis.span hη
  let e : M ≃ₗ[𝓞 E] N := b.equiv bN (Equiv.refl (Fin n))
  let f : M →ₗ[𝓞 E] M := N.subtype.comp (e : M →ₗ[𝓞 E] N)
  have hf_det : LinearMap.det f = b.det η := by
    have hfb : ∀ j : Fin n, f (b j) = η j := by
      intro j
      change (e (b j) : M) = η j
      dsimp [e, bN]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.span_apply]
    have hmat : LinearMap.toMatrix b b f = b.toMatrix η := by
      apply Matrix.ext
      intro i j
      rw [LinearMap.toMatrix_apply, hfb j, Module.Basis.toMatrix_apply]
    rw [← LinearMap.det_toMatrix b f, Module.Basis.det_apply, hmat]
  let N_Z : Submodule ℤ M := N.restrictScalars ℤ
  let e_Z : M ≃ₗ[ℤ] N_Z := e.restrictScalars ℤ
  have hfZ_eq :
      N_Z.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e_Z : M →+ N_Z) =
        f.restrictScalars ℤ := by
    ext x; rfl
  have hcard_Z :
      (Algebra.norm ℤ (b.det η)).natAbs = Nat.card (M ⧸ N_Z) := by
    have h1 := Submodule.natAbs_det_equiv N_Z e_Z
    rw [hfZ_eq, LinearMap.det_restrictScalars (R := ℤ) (S := 𝓞 E), hf_det] at h1
    exact h1
  let qEquiv : (M ⧸ N_Z) ≃ (M ⧸ N) :=
    { toFun := Quotient.map' id (fun _ _ h => h)
      invFun := Quotient.map' id (fun _ _ h => h)
      left_inv := fun q => by induction q using Quotient.inductionOn'; rfl
      right_inv := fun q => by induction q using Quotient.inductionOn'; rfl }
  have hcard_eq : Nat.card (M ⧸ N_Z) = Nat.card (M ⧸ N) := Nat.card_congr qEquiv
  have hrank : Module.finrank ℤ N_Z = Module.finrank ℤ M := e_Z.symm.finrank_eq
  have hfinQ : Finite (M ⧸ N_Z) := Submodule.finiteQuotientOfFreeOfRankEq N_Z hrank
  have hpos : 0 < Nat.card (M ⧸ N_Z) := @Nat.card_pos (M ⧸ N_Z) inferInstance hfinQ
  exact ⟨hcard_Z.trans hcard_eq, hcard_eq ▸ ne_of_gt hpos⟩

/-- **Non-Free Steinitz Projective `alpogeWedgeIndex` Lattice-Quotient Theorem & Class-Norm Formula
over Arbitrary Number Fields `E` (`BogomolovMiyaokaYau.lean` lines 178, 184, 206)**:
for **every** number field `E` (of arbitrary class number `h_E ≥ 1`), **every** nonzero ideal
`I : Ideal (𝓞 E)` (principal or non-principal), **every** `m : ℕ`, and **every** `𝓞 E`-linearly
independent `(m + 1)`-tuple `ξ : Fin (m + 1) → SteinitzModule (𝓞 E) I m`:
1. `alpogeWedgeIndex (𝓞 E) ξ ≠ 0`,
2. `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (SteinitzModule (𝓞 E) I m ⧸ Submodule.span (𝓞 E) (Set.range ξ))`,
3. `alpogeWedgeIndex (𝓞 E) ξ * Ideal.absNorm I = (Algebra.norm ℤ (steinitzMatrix ξ).det).natAbs`, and
4. `(alpogeWedgeIndex (𝓞 E) ξ : ℝ) = (∏ σ : E →+* ℂ, ‖σ (((steinitzMatrix ξ).det : 𝓞 E) : E)‖) / (Ideal.absNorm I : ℝ)`. -/
theorem steinitz_alpogeWedgeIndex_ringOfIntegers_eq_quotient_card
    (E : Type*) [Field E] [NumberField E]
    (I : Ideal (𝓞 E)) (m : ℕ)
    {ξ : Fin (m + 1) → SteinitzModule (𝓞 E) I m}
    (hξ : LinearIndependent (𝓞 E) ξ) :
    alpogeWedgeIndex (𝓞 E) ξ ≠ 0 ∧
      alpogeWedgeIndex (𝓞 E) ξ =
        Nat.card (SteinitzModule (𝓞 E) I m ⧸ Submodule.span (𝓞 E) (Set.range ξ)) ∧
      alpogeWedgeIndex (𝓞 E) ξ * Ideal.absNorm I =
        (Algebra.norm ℤ (steinitzMatrix ξ).det).natAbs ∧
      (alpogeWedgeIndex (𝓞 E) ξ : ℝ) =
        (∏ σ : E →+* ℂ, ‖σ (((steinitzMatrix ξ).det : 𝓞 E) : E)‖) / (Ideal.absNorm I : ℝ) := by
  let F := Fin (m + 1) → 𝓞 E
  let bF := Pi.basisFun (𝓞 E) (Fin (m + 1))
  let ι := steinitzToAmbientLM I m
  have hι_inj : Function.Injective ι := steinitzToAmbientLM_injective I m
  let η : Fin (m + 1) → F := ι ∘ ξ
  have hη : LinearIndependent (𝓞 E) η :=
    hξ.map' ι (LinearMap.ker_eq_bot.mpr hι_inj)
  have hbF_det : bF.det η = (steinitzMatrix ξ).det := by
    have hmat_tr : bF.toMatrix η = (steinitzMatrix ξ)ᵀ := by
      apply Matrix.ext
      intro k i
      rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      rfl
    rw [Module.Basis.det_apply, hmat_tr, Matrix.det_transpose]
  obtain ⟨hamb_card, hamb_ne⟩ := free_ambient_det_eq_quotient_card E hη
  rw [hbF_det] at hamb_card
  let δ : 𝓞 E := (steinitzMatrix ξ).det
  have hδ_mem : δ ∈ I := steinitzMatrix_det_mem_ideal ξ
  -- Side A: `alpogeWedgeIndex (𝓞 E) ξ * Ideal.absNorm I = (Algebra.norm ℤ δ).natAbs`
  have hwedge_mul : alpogeWedgeIndex (𝓞 E) ξ * Ideal.absNorm I = (Algebra.norm ℤ δ).natAbs := by
    rw [steinitz_alpogeWedgeIndex_eq_ideal_quotient_card I m ξ]
    let Jsub : Submodule (𝓞 E) I := Submodule.span (𝓞 E) ({⟨δ, hδ_mem⟩} : Set I)
    have hJ_idx : Nat.card (I ⧸ Jsub) = (Ideal.span ({δ} : Set (𝓞 E))).toAddSubgroup.relIndex I.toAddSubgroup := by
      rw [submodule_quotient_card_eq_toAddSubgroup_index Jsub]
      change Jsub.toAddSubgroup.index =
        ((Ideal.span ({δ} : Set (𝓞 E))).toAddSubgroup.addSubgroupOf I.toAddSubgroup).index
      congr 1
      ext x
      change x ∈ Jsub ↔ (x : 𝓞 E) ∈ Ideal.span ({δ} : Set (𝓞 E))
      rw [Ideal.mem_span_singleton]
      simp only [Jsub, Submodule.mem_span_singleton, Subtype.ext_iff]
      exact ⟨fun ⟨a, ha⟩ => ⟨a, by
          have h1 : a * δ = (x : 𝓞 E) := ha
          rw [← h1, mul_comm]⟩,
        fun ⟨a, ha⟩ => ⟨a, by
          change a * δ = (x : 𝓞 E)
          rw [ha, mul_comm]⟩⟩
    rw [hJ_idx, Ideal.absNorm_eq_index]
    have hle_ideal : (Ideal.span ({δ} : Set (𝓞 E))).toAddSubgroup ≤ I.toAddSubgroup :=
      Submodule.toAddSubgroup_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hδ_mem))
    rw [AddSubgroup.relIndex_mul_index hle_ideal, ← Ideal.absNorm_eq_index,
      Ideal.absNorm_span_singleton]
  have hmul_ne : alpogeWedgeIndex (𝓞 E) ξ * Ideal.absNorm I ≠ 0 := by
    rw [hwedge_mul, hamb_card]
    exact hamb_ne
  have hwedge_ne0 : alpogeWedgeIndex (𝓞 E) ξ ≠ 0 := left_ne_zero_of_mul hmul_ne
  have hnormI_ne : Ideal.absNorm I ≠ 0 := right_ne_zero_of_mul hmul_ne
  -- Side B: `Nat.card (M ⧸ span ξ) * Ideal.absNorm I = (Algebra.norm ℤ δ).natAbs`
  let N : Submodule (𝓞 E) (SteinitzModule (𝓞 E) I m) := Submodule.span (𝓞 E) (Set.range ξ)
  let M' : Submodule (𝓞 E) F := LinearMap.range ι
  let N' : Submodule (𝓞 E) F := Submodule.span (𝓞 E) (Set.range η)
  have hN'_le_M' : N' ≤ M' := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨ξ i, rfl⟩
  have hquot_M_M' :
      Nat.card (SteinitzModule (𝓞 E) I m ⧸ N) =
        N'.toAddSubgroup.relIndex M'.toAddSubgroup := by
    let eM : SteinitzModule (𝓞 E) I m ≃ₗ[𝓞 E] M' := LinearEquiv.ofInjective ι hι_inj
    have hmap_span : Submodule.map ι N = N' := by
      dsimp [N, N', η]
      rw [LinearMap.map_span, ← Set.range_comp]
    have hmap_N : Submodule.map (eM : SteinitzModule (𝓞 E) I m →ₗ[𝓞 E] M') N =
        N'.comap M'.subtype := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        change ι x ∈ N'
        rw [← hmap_span]
        exact ⟨x, hx, rfl⟩
      · intro hy
        rw [← hmap_span] at hy
        rcases hy with ⟨x, hx, hxy⟩
        refine ⟨x, hx, ?_⟩
        apply Subtype.ext
        exact hxy
    have h1 : Nat.card (SteinitzModule (𝓞 E) I m ⧸ N) =
        Nat.card (M' ⧸ N'.comap M'.subtype) :=
      Nat.card_congr (Submodule.Quotient.equiv N (N'.comap M'.subtype) eM hmap_N).toEquiv
    rw [h1, submodule_quotient_card_eq_toAddSubgroup_index]
    rfl
  have hM'_index : M'.toAddSubgroup.index = Ideal.absNorm I := by
    let π : F →ₗ[𝓞 E] ((𝓞 E) ⧸ I) :=
      (Submodule.mkQ I).comp (LinearMap.proj (Fin.last m))
    have hπ_surj : Function.Surjective π := by
      intro q
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
      exact ⟨fun _ => r, rfl⟩
    have hπ_ker : LinearMap.ker π = M' := by
      ext u
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      dsimp [π]
      rw [LinearMap.proj_apply, Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hu
        refine ⟨(fun j => u j.castSucc, ⟨u (Fin.last m), hu⟩), ?_⟩
        funext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [ι, steinitzToAmbientLM]
        · simp [ι, steinitzToAmbientLM]
      · rintro ⟨⟨x, a⟩, rfl⟩
        dsimp [ι, steinitzToAmbientLM]
        rw [Fin.snoc_last]
        exact a.2
    rw [← submodule_quotient_card_eq_toAddSubgroup_index M', ← hπ_ker]
    have hcard_q : Nat.card (F ⧸ LinearMap.ker π) = Nat.card ((𝓞 E) ⧸ I) :=
      Nat.card_congr (LinearMap.quotKerEquivOfSurjective π hπ_surj).toEquiv
    rw [hcard_q, submodule_quotient_card_eq_toAddSubgroup_index I, ← Ideal.absNorm_eq_index]
  have hmod_mul :
      Nat.card (SteinitzModule (𝓞 E) I m ⧸ N) * Ideal.absNorm I =
        (Algebra.norm ℤ δ).natAbs := by
    rw [hquot_M_M', ← hM'_index,
      AddSubgroup.relIndex_mul_index (Submodule.toAddSubgroup_mono hN'_le_M'),
      ← submodule_quotient_card_eq_toAddSubgroup_index N', ← hamb_card]
  have heq_card :
      alpogeWedgeIndex (𝓞 E) ξ = Nat.card (SteinitzModule (𝓞 E) I m ⧸ N) :=
    Nat.mul_right_cancel (Nat.pos_of_ne_zero hnormI_ne) (hwedge_mul.trans hmod_mul.symm)
  have hreal :
      (alpogeWedgeIndex (𝓞 E) ξ : ℝ) =
        (∏ σ : E →+* ℂ, ‖σ ((δ : 𝓞 E) : E)‖) / (Ideal.absNorm I : ℝ) := by
    have hnormI_real_ne : (Ideal.absNorm I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnormI_ne
    rw [eq_div_iff hnormI_real_ne]
    have hcast : ((alpogeWedgeIndex (𝓞 E) ξ * Ideal.absNorm I : ℕ) : ℝ) =
        (((Algebra.norm ℤ δ).natAbs : ℕ) : ℝ) := by
      exact_mod_cast hwedge_mul
    push_cast at hcast
    rw [hcast, Nat.cast_natAbs, Int.cast_abs, abs_intNorm_eq_prod_embeddings δ]
  exact ⟨hwedge_ne0, heq_card, hwedge_mul, hreal⟩

/-! ## 5. Explicit non-principal / non-free class-number-`2` witness in `ℤ[√-5]` -/

/-- The classical non-principal prime ideal `I₂ = (2, 1 + √-5)` in `ℤ[√-5] = Zsqrtd (-5)`. -/
def zSqrtNegFiveIdealTwo : Ideal (Zsqrtd (-5)) :=
  Ideal.span ({(2 : Zsqrtd (-5)), (⟨1, 1⟩ : Zsqrtd (-5))} : Set (Zsqrtd (-5)))

theorem zSqrtNegFive_mem_idealTwo_parity {z : Zsqrtd (-5)}
    (hz : z ∈ zSqrtNegFiveIdealTwo) :
    (z.re + z.im) % 2 = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro x (rfl | rfl)
    · decide
    · decide
  · decide
  · intro x y _ _ hx hy
    change ((x.re + y.re) + (x.im + y.im)) % 2 = 0
    omega
  · intro a x _ hx
    change ((a * x).re + (a * x).im) % 2 = 0
    have hare : (a * x).re = a.re * x.re - 5 * a.im * x.im := by simp; ring
    have haim : (a * x).im = a.re * x.im + a.im * x.re := by simp
    rw [hare, haim]
    have hk : x.re + x.im = 2 * ((x.re + x.im) / 2) := by omega
    have hlin :
        a.re * x.re - 5 * a.im * x.im + (a.re * x.im + a.im * x.re) =
          (a.re + a.im) * (x.re + x.im) - 2 * (3 * a.im * x.im) := by ring
    rw [hlin, hk]
    have hmul2 :
        (a.re + a.im) * (2 * ((x.re + x.im) / 2)) - 2 * (3 * a.im * x.im) =
          2 * ((a.re + a.im) * ((x.re + x.im) / 2) - 3 * a.im * x.im) := by ring
    rw [hmul2]
    omega

theorem zSqrtNegFive_norm_ne_two (g : Zsqrtd (-5)) :
    g.norm ≠ 2 ∧ g.norm ≠ -2 := by
  have hnorm : g.norm = g.re * g.re + 5 * (g.im * g.im) := by
    simp [Zsqrtd.norm_def]
    ring
  rw [hnorm]
  constructor
  · intro h2
    by_cases him0 : g.im = 0
    · rw [him0] at h2
      have hre_sq : g.re * g.re = 2 := by linarith
      have habs : g.re ≤ -2 ∨ g.re = -1 ∨ g.re = 0 ∨ g.re = 1 ∨ 2 ≤ g.re := by omega
      rcases habs with h | h | h | h | h <;> nlinarith
    · have him_sq : 1 ≤ g.im * g.im := by
        have : g.im ≤ -1 ∨ 1 ≤ g.im := by omega
        rcases this with h | h <;> nlinarith
      have hre_nn : 0 ≤ g.re * g.re := mul_self_nonneg g.re
      linarith
  · intro hm2
    have hnn : 0 ≤ g.re * g.re + 5 * (g.im * g.im) :=
      add_nonneg (mul_self_nonneg g.re) (by nlinarith [mul_self_nonneg g.im])
    linarith

/-- **Non-Principality and Properness of `I₂ = (2, 1 + √-5)` in `ℤ[√-5]`**:
`I₂` is nonzero, proper (`I₂ ≠ ⊤`), and **not principal** (`¬ I₂.IsPrincipal`). -/
theorem zSqrtNegFiveIdealTwo_not_principal :
    zSqrtNegFiveIdealTwo ≠ ⊥ ∧
      zSqrtNegFiveIdealTwo ≠ ⊤ ∧
      ¬ zSqrtNegFiveIdealTwo.IsPrincipal := by
  have h2_mem : (2 : Zsqrtd (-5)) ∈ zSqrtNegFiveIdealTwo :=
    Ideal.subset_span (by simp)
  have hw_mem : (⟨1, 1⟩ : Zsqrtd (-5)) ∈ zSqrtNegFiveIdealTwo :=
    Ideal.subset_span (by simp)
  have hne_bot : zSqrtNegFiveIdealTwo ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at h2_mem
    have := congrArg Zsqrtd.re h2_mem
    norm_num at this
  have hne_top : zSqrtNegFiveIdealTwo ≠ ⊤ := by
    intro htop
    have h1_mem : (1 : Zsqrtd (-5)) ∈ zSqrtNegFiveIdealTwo := by rw [htop]; trivial
    have hpar := zSqrtNegFive_mem_idealTwo_parity h1_mem
    norm_num at hpar
  refine ⟨hne_bot, hne_top, ?_⟩
  rintro ⟨⟨g, hg⟩⟩
  rw [hg] at h2_mem hw_mem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h2_mem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hw_mem
  have hnu : g.norm * u.norm = 4 := by
    have := congrArg Zsqrtd.norm hu.symm
    rw [Zsqrtd.norm_mul] at this
    simpa [Zsqrtd.norm_def] using this
  have hnv : g.norm * v.norm = 6 := by
    have := congrArg Zsqrtd.norm hv.symm
    rw [Zsqrtd.norm_mul] at this
    simpa [Zsqrtd.norm_def] using this
  have hgn_nn : 0 ≤ g.norm := by
    have : g.norm = g.re * g.re + 5 * (g.im * g.im) := by simp [Zsqrtd.norm_def]; ring
    rw [this]
    exact add_nonneg (mul_self_nonneg _) (by nlinarith [mul_self_nonneg g.im])
  have hdvd2 : g.norm ∣ 2 := by
    refine ⟨v.norm - u.norm, ?_⟩
    linarith
  have hle2 : g.norm ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
  have hcases : g.norm = 0 ∨ g.norm = 1 ∨ g.norm = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0, zero_mul] at hnu
    norm_num at hnu
  · let gBar : Zsqrtd (-5) := ⟨g.re, -g.im⟩
    have hunit : g * gBar = 1 := by
      have : g * gBar = (g.norm : Zsqrtd (-5)) := by
        ext
        · simp [gBar, Zsqrtd.norm_def]
        · simp [gBar, Zsqrtd.norm_def]; ring
      rw [this, h1]
      rfl
    have h1_mem : (1 : Zsqrtd (-5)) ∈ zSqrtNegFiveIdealTwo := by
      rw [hg]
      exact Ideal.mem_span_singleton.mpr ⟨gBar, hunit.symm⟩
    exact hne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
  · exact (zSqrtNegFive_norm_ne_two g).1 h2

/-- `I₂ = (2, 1 + √-5)` admits no `1`-element `ℤ[√-5]`-basis, witnessing that rank-`1` Steinitz
projective modules over `h_E > 1` rings of integers are genuinely non-free. -/
theorem zSqrtNegFiveIdealTwo_not_free_rank_one :
    ¬ Nonempty (Module.Basis (Fin 1) (Zsqrtd (-5)) zSqrtNegFiveIdealTwo) := by
  rintro ⟨b⟩
  refine zSqrtNegFiveIdealTwo_not_principal.2.2 ⟨⟨(b 0 : Zsqrtd (-5)), ?_⟩⟩
  ext x
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨(b.repr ⟨x, hx⟩) 0, ?_⟩
    have hsum := b.sum_repr ⟨x, hx⟩
    rw [Fin.sum_univ_one] at hsum
    have hval := congrArg Subtype.val hsum
    simpa [mul_comm] using hval.symm
  · rintro ⟨c, rfl⟩
    exact Ideal.mul_mem_right c _ (b 0).2

end TruthMines.SteinitzWedgeAndSzpiroReductions
