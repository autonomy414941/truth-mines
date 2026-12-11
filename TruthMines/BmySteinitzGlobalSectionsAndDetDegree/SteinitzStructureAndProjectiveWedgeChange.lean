/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Full Steinitz Structure Theorem and Universal Non-Free Projective `wedgeIndex` Frame Change

This module proves the full Steinitz structure theorem for arbitrary finitely generated
torsion-free modules embedded in vector spaces over the fraction field of any Dedekind domain `R`,
combines it with `steinitzExteriorPowerTopEquiv` (`⋀[R]^(m + 1) ((Fin m → R) × I) ≃ₗ[R] I`),
and establishes the universal non-free rational (`GL_n(E)`) frame-change formula for
`BogomolovMiyaokaYau.wedgeIndex (𝓞 E)` across arbitrary number fields `E` (of arbitrary class
number `h_E ≥ 1`, without assuming `Module.Free (𝓞 E)`).
-/

set_option autoImplicit false

namespace TruthMines.BmySteinitzGlobalSectionsAndDetDegree

open Ideal Module NumberField UniqueFactorizationMonoid
open scoped BigOperators Classical Matrix NumberField TensorProduct nonZeroDivisors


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


/-! ## 5. Full Steinitz Structure Theorem -/

section SteinitzProto

lemma dedekind_exists_coprime_iso_ideal {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ∃ I' : Ideal R, I' ≠ ⊥ ∧ I' ⊔ J = ⊤ ∧ Nonempty (I ≃ₗ[R] I') := by
  by_cases hJtop : J = ⊤
  · exact ⟨I, hI, by simp [hJtop], ⟨LinearEquiv.refl R I⟩⟩
  let K := FractionRing R
  let If : FractionalIdeal R⁰ K := (I : FractionalIdeal R⁰ K)
  let If_inv : FractionalIdeal R⁰ K := If⁻¹
  have hinv_f : If * If_inv = 1 := FractionalIdeal.coe_ideal_mul_inv I hI
  have hinv : (If : Submodule R K) * (If_inv : Submodule R K) = 1 := by
    rw [← FractionalIdeal.coe_one, ← hinv_f, FractionalIdeal.coe_mul]
  let s : Finset (Ideal R) := (normalizedFactors J).toFinset.filter (fun P => P.IsMaximal)
  have hs_mem : ∀ M : Ideal R, M.IsMaximal → J ≤ M → M ∈ s := by
    intro M hM hJM
    have hM0 : M ≠ ⊥ := fun h0 => by
      subst h0
      exact hJ (le_bot_iff.mp hJM)
    have hMdvd : M ∣ J := Ideal.dvd_iff_le.mpr hJM
    have hMirr : Irreducible M := (Ideal.prime_of_isPrime hM0 hM.isPrime).irreducible
    have hmem_nf : M ∈ normalizedFactors J := by
      obtain ⟨Q, hQnf, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hJ hMirr hMdvd
      rwa [← associated_iff_eq.mp hassoc] at hQnf
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem_nf, hM⟩
  obtain ⟨M₀, hM₀_max, hJM₀⟩ := Ideal.exists_le_maximal J hJtop
  have hM_max : ∀ M ∈ s, M.IsMaximal := fun M hM => (Finset.mem_filter.mp hM).2
  have coprime : ∀ M ∈ s, ∀ M' ∈ s.erase M, M ⊔ M' = ⊤ := by
    intro M hM M' hM'
    rcases Finset.mem_erase.mp hM' with ⟨hne, hM's⟩
    exact Ideal.IsMaximal.coprime_of_ne (hM_max M hM) (hM_max M' hM's) hne.symm
  have nle : ∀ M ∈ s, ¬ (⨅ M' ∈ s.erase M, M') ≤ M := fun M hM =>
    left_lt_sup.1 (((hM_max M hM).lt_top).trans_eq (Ideal.sup_iInf_eq_top (coprime M hM)).symm)
  have hex_ab : ∀ M ∈ s, ∃ a ∈ (If : Submodule R K), ∃ b ∈ (If_inv : Submodule R K),
      a * b ∉ IsLocalization.coeSubmodule K M := by
    intro M hM
    by_contra! h
    have h1mem : (1 : K) ∈ IsLocalization.coeSubmodule K M := by
      have h1 : (1 : K) ∈ (1 : Submodule R K) := Submodule.mem_one.mpr ⟨1, by simp⟩
      rw [← hinv] at h1
      exact Submodule.mul_le.mpr h h1
    rcases h1mem with ⟨r, hrM, hr1⟩
    have hr_eq : r = 1 := IsFractionRing.injective R K (hr1.trans (map_one _).symm)
    rw [hr_eq] at hrM
    exact (hM_max M hM).ne_top (Ideal.eq_top_of_isUnit_mem M hrM isUnit_one)
  choose! a ha b hb hm using hex_ab
  have hex_u : ∀ M ∈ s, ∃ u : R, u ∈ (⨅ M' ∈ s.erase M, M') ∧ u ∉ M := by
    intro M hM
    by_contra! h
    exact nle M hM h
  choose! u hu hum using hex_u
  let v : K := ∑ M ∈ s, u M • b M
  have hv : v ∈ (If_inv : Submodule R K) :=
    Submodule.sum_mem _ fun M hM => Submodule.smul_mem _ _ (hb M hM)
  have hmul_int : ∀ x ∈ (If : Submodule R K), ∀ y ∈ (If_inv : Submodule R K),
      ∃ c : R, algebraMap R K c = x * y := by
    intro x hx y hy
    have h1 : x * y ∈ (1 : Submodule R K) := hinv ▸ Submodule.mul_mem_mul hx hy
    rw [Submodule.mem_one] at h1
    rcases h1 with ⟨c, hc⟩
    exact ⟨c, by simpa using hc⟩
  let I' : Ideal R :=
    Submodule.comap (Algebra.linearMap R K) ((If : Submodule R K) * Submodule.span R {v})
  have hnot_in_M : ∀ M ∈ s, ¬ I' ≤ M := by
    intro M hMs hI'M
    have hmem : a M * v ∈ IsLocalization.coeSubmodule K M := by
      obtain ⟨c, hc⟩ := hmul_int _ (ha M hMs) v hv
      refine IsLocalization.coeSubmodule_mono K hI'M ⟨c, ?_, hc⟩
      change algebraMap R K c ∈ (If : Submodule R K) * Submodule.span R {v}
      rw [hc]
      exact Submodule.mul_mem_mul (ha M hMs) (Submodule.mem_span_singleton_self v)
    have hsum : a M * v = u M • (a M * b M) + ∑ M' ∈ s.erase M, u M' • (a M * b M') := by
      dsimp [v]
      rw [Finset.mul_sum]
      simp_rw [mul_smul_comm]
      rw [← s.add_sum_erase _ hMs]
    rw [hsum, Submodule.add_mem_iff_left] at hmem
    · refine hm M hMs ?_
      obtain ⟨c, hc⟩ := hmul_int _ (ha M hMs) _ (hb M hMs)
      rw [← hc, Algebra.smul_def, ← map_mul] at hmem
      rcases hmem with ⟨d, hdM, heq⟩
      rw [IsFractionRing.injective R K heq] at hdM
      have hcM : c ∈ M := ((hM_max M hMs).isPrime.mem_or_mem hdM).resolve_left (hum M hMs)
      exact ⟨c, hcM, hc⟩
    · refine Submodule.sum_mem _ fun M' hM' => ?_
      rcases Finset.mem_erase.mp hM' with ⟨hne, hM's⟩
      obtain ⟨c, hc⟩ := hmul_int _ (ha M hMs) _ (hb M' hM's)
      rw [← hc, Algebra.smul_def, ← map_mul]
      have huM : u M' ∈ M := by
        have h1 := hu M' hM's
        simp only [Ideal.mem_iInf, Finset.mem_erase] at h1
        exact h1 M ⟨hne.symm, hMs⟩
      exact ⟨u M' * c, M.mul_mem_right c huM, rfl⟩
  have hcop : I' ⊔ J = ⊤ := by
    by_contra hne_top
    obtain ⟨M, hM, hleM⟩ := Ideal.exists_le_maximal (I' ⊔ J) hne_top
    exact hnot_in_M M (hs_mem M hM (le_trans le_sup_right hleM)) (le_trans le_sup_left hleM)
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    apply hnot_in_M M₀ (hs_mem M₀ hM₀_max hJM₀)
    intro r hr
    change algebraMap R K r ∈ (If : Submodule R K) * Submodule.span R {v} at hr
    rw [hv0, Submodule.span_zero_singleton, Submodule.mul_bot, Submodule.mem_bot] at hr
    rw [IsFractionRing.injective R K (hr.trans (map_zero _).symm)]
    exact M₀.zero_mem
  have hxIf_mem : ∀ x : I, algebraMap R K x.1 ∈ (If : Submodule R K) := fun x =>
    ⟨x.1, x.2, rfl⟩
  have hx_int : ∀ x : I, ∃ c : R, algebraMap R K c = algebraMap R K x.1 * v := fun x =>
    hmul_int _ (hxIf_mem x) v hv
  have hx_mem_I' : ∀ x : I, (hx_int x).choose ∈ I' := by
    intro x
    change algebraMap R K (hx_int x).choose ∈ (If : Submodule R K) * Submodule.span R {v}
    rw [(hx_int x).choose_spec]
    exact Submodule.mul_mem_mul (hxIf_mem x) (Submodule.mem_span_singleton_self v)
  have hI'_surj : ∀ y : I', ∃ x : I, (hx_int x).choose = y.1 := by
    intro y
    have hy : algebraMap R K y.1 ∈ (If : Submodule R K) * Submodule.span R {v} := y.2
    obtain ⟨w, hwIf, hwv⟩ := Submodule.mem_mul_span_singleton.mp hy
    rcases (show w ∈ IsLocalization.coeSubmodule K I from hwIf) with ⟨r, hrI, rfl⟩
    refine ⟨⟨r, hrI⟩, IsFractionRing.injective R K ?_⟩
    rw [(hx_int ⟨r, hrI⟩).choose_spec]; exact hwv
  let φ : I ≃ₗ[R] I' :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨(hx_int x).choose, hx_mem_I' x⟩
        map_add' := fun x₁ x₂ => by
          apply Subtype.ext
          apply IsFractionRing.injective R K
          change algebraMap R K (hx_int (x₁ + x₂)).choose =
            algebraMap R K ((hx_int x₁).choose + (hx_int x₂).choose)
          rw [map_add, (hx_int (x₁ + x₂)).choose_spec, (hx_int x₁).choose_spec,
            (hx_int x₂).choose_spec, Submodule.coe_add, map_add, add_mul]
        map_smul' := fun r x => by
          apply Subtype.ext
          apply IsFractionRing.injective R K
          change algebraMap R K (hx_int (r • x)).choose =
            algebraMap R K (r * (hx_int x).choose)
          rw [map_mul, (hx_int (r • x)).choose_spec, (hx_int x).choose_spec,
            SetLike.val_smul, smul_eq_mul, map_mul, mul_assoc] }
      ⟨fun x₁ x₂ h => by
          apply Subtype.ext
          apply IsFractionRing.injective R K
          have h1 : algebraMap R K (hx_int x₁).choose = algebraMap R K (hx_int x₂).choose :=
            congrArg (fun z : I' => algebraMap R K z.1) h
          rw [(hx_int x₁).choose_spec, (hx_int x₂).choose_spec] at h1
          exact mul_right_cancel₀ hv_ne0 h1,
       fun y => by
          obtain ⟨x, hx⟩ := hI'_surj y
          exact ⟨x, Subtype.ext hx⟩⟩
  have hI'_ne : I' ≠ ⊥ := by
    intro h0
    obtain ⟨r, hrI, hr0⟩ := (Submodule.ne_bot_iff I).mp hI
    have hφ0 : (φ ⟨r, hrI⟩).1 = 0 := by
      let z0 : R := (φ ⟨r, hrI⟩).1
      have hm2 : z0 ∈ I' := (φ ⟨r, hrI⟩).2
      rw [h0] at hm2
      exact (Submodule.mem_bot R).mp hm2
    have h1 := (hx_int ⟨r, hrI⟩).choose_spec
    change algebraMap R K (φ ⟨r, hrI⟩).1 = _ at h1
    rw [hφ0, map_zero] at h1
    rcases mul_eq_zero.mp h1.symm with hrz | hvz
    · exact hr0 (IsFractionRing.injective R K (hrz.trans (map_zero _).symm))
    · exact hv_ne0 hvz
  exact ⟨I', hI'_ne, hcop, ⟨φ⟩⟩

lemma steinitz_ideal_prod_equiv {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ∃ L : Ideal R, L ≠ ⊥ ∧ Nonempty ((I × J) ≃ₗ[R] (R × L)) := by
  obtain ⟨I', hI', hcop, ⟨eI⟩⟩ := dedekind_exists_coprime_iso_ideal hI hJ
  have h1mem : (1 : R) ∈ I' ⊔ J := by rw [hcop]; trivial
  obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := Submodule.mem_sup.mp h1mem
  let L : Ideal R := I' * J
  have hL_ne : L ≠ ⊥ := mul_ne_zero hI' hJ
  have hL_le_I' : L ≤ I' := Ideal.mul_le_left
  have hL_le_J : L ≤ J := Ideal.mul_le_right
  let eCop : (I' × J) ≃ₗ[R] (R × L) :=
    { toFun := fun p =>
        (p.1.1 + p.2.1,
         ⟨p.1.1 * v₀ - p.2.1 * u₀,
          L.sub_mem (Ideal.mul_mem_mul p.1.2 hv₀) (by rw [mul_comm]; exact Ideal.mul_mem_mul hu₀ p.2.2)⟩)
      map_add' := fun p q => by
        ext <;> dsimp <;> ring
      map_smul' := fun r p => by
        ext <;> dsimp <;> ring
      invFun := fun q =>
        (⟨q.1 * u₀ + q.2.1, I'.add_mem (I'.mul_mem_left q.1 hu₀) (hL_le_I' q.2.2)⟩,
         ⟨q.1 * v₀ - q.2.1, J.sub_mem (J.mul_mem_left q.1 hv₀) (hL_le_J q.2.2)⟩)
      left_inv := fun p => by
        ext
        · dsimp
          calc (p.1.1 + p.2.1) * u₀ + (p.1.1 * v₀ - p.2.1 * u₀)
              = p.1.1 * (u₀ + v₀) := by ring
            _ = p.1.1 := by rw [huv, mul_one]
        · dsimp
          calc (p.1.1 + p.2.1) * v₀ - (p.1.1 * v₀ - p.2.1 * u₀)
              = p.2.1 * (u₀ + v₀) := by ring
            _ = p.2.1 := by rw [huv, mul_one]
      right_inv := fun q => by
        ext
        · dsimp
          calc (q.1 * u₀ + q.2.1) + (q.1 * v₀ - q.2.1)
              = q.1 * (u₀ + v₀) := by ring
            _ = q.1 := by rw [huv, mul_one]
        · dsimp
          calc (q.1 * u₀ + q.2.1) * v₀ - (q.1 * v₀ - q.2.1) * u₀
              = q.2.1 * (u₀ + v₀) := by ring
            _ = q.2.1 := by rw [huv, mul_one] }
  exact ⟨L, hL_ne, ⟨(eI.prodCongr (LinearEquiv.refl R J)).trans eCop⟩⟩

lemma dedekind_ideal_split_surjective {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] {J : Ideal R} (hJ : J ≠ ⊥)
    (f : M →ₗ[R] J) (hf : Function.Surjective f) :
    Nonempty (M ≃ₗ[R] (LinearMap.ker f × J)) := by
  let K := FractionRing R
  let Jf : FractionalIdeal R⁰ K := (J : FractionalIdeal R⁰ K)
  let Jf_inv : FractionalIdeal R⁰ K := Jf⁻¹
  have hinv_f : Jf * Jf_inv = 1 := FractionalIdeal.coe_ideal_mul_inv J hJ
  have hmul : (Jf : Submodule R K) * (Jf_inv : Submodule R K) = 1 := by
    rw [← FractionalIdeal.coe_one, ← hinv_f, FractionalIdeal.coe_mul]
  have h1mem : (1 : K) ∈ (Jf : Submodule R K) * (Jf_inv : Submodule R K) := by
    rw [hmul, Submodule.mem_one]
    exact ⟨1, by simp⟩
  have hex_sec : ∀ z ∈ (Jf : Submodule R K) * (Jf_inv : Submodule R K),
      ∃ σ : J →ₗ[R] M, ∀ y : J, algebraMap R K (f (σ y)).1 = z * algebraMap R K y.1 := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rcases (show a ∈ IsLocalization.coeSubmodule K J from ha) with ⟨r, hrJ, rfl⟩
      obtain ⟨m₀, hm₀⟩ := hf ⟨r, hrJ⟩
      have hb_int : ∀ y : J, ∃ c : R, algebraMap R K c = b * algebraMap R K y.1 := by
        intro y
        have hyJf : algebraMap R K y.1 ∈ (Jf : Submodule R K) := ⟨y.1, y.2, rfl⟩
        have hprod : b * algebraMap R K y.1 ∈ (1 : Submodule R K) := by
          rw [mul_comm, ← hmul]
          exact Submodule.mul_mem_mul hyJf hb
        rw [Submodule.mem_one] at hprod
        rcases hprod with ⟨c, hc⟩
        exact ⟨c, by simpa using hc⟩
      let φ : J →ₗ[R] R :=
        { toFun := fun y => (hb_int y).choose
          map_add' := fun y₁ y₂ => by
            apply IsFractionRing.injective R K
            rw [map_add, (hb_int (y₁ + y₂)).choose_spec, (hb_int y₁).choose_spec,
              (hb_int y₂).choose_spec, Submodule.coe_add, map_add, mul_add]
          map_smul' := fun c y => by
            apply IsFractionRing.injective R K
            rw [RingHom.id_apply, smul_eq_mul, map_mul, (hb_int (c • y)).choose_spec,
              (hb_int y).choose_spec, SetLike.val_smul, smul_eq_mul, map_mul]
            ring }
      refine ⟨φ.smulRight m₀, fun y => ?_⟩
      change algebraMap R K (f (φ y • m₀)).1 = (algebraMap R K r * b) * algebraMap R K y.1
      have hfm : (f (φ y • m₀)).1 = φ y * r := by
        rw [map_smul, hm₀]
        rfl
      rw [hfm, map_mul]
      change algebraMap R K (hb_int y).choose * algebraMap R K r = _
      rw [(hb_int y).choose_spec]
      ring
    · rintro z₁ z₂ ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩
      refine ⟨σ₁ + σ₂, fun y => ?_⟩
      change algebraMap R K (f (σ₁ y + σ₂ y)).1 = (z₁ + z₂) * algebraMap R K y.1
      rw [map_add, Submodule.coe_add, map_add, hσ₁ y, hσ₂ y, add_mul]
  obtain ⟨σ, hσ⟩ := hex_sec 1 h1mem
  have hfσ : ∀ y : J, f (σ y) = y := fun y => by
    ext
    apply IsFractionRing.injective R K
    rw [hσ y, one_mul]
  exact ⟨{
    toFun := fun m => (⟨m - σ (f m), by simp [LinearMap.mem_ker, hfσ]⟩, f m)
    map_add' := fun m₁ m₂ => by ext <;> simp [sub_add_sub_comm]
    map_smul' := fun r m => by ext <;> simp [smul_sub]
    invFun := fun p => p.1.1 + σ p.2
    left_inv := fun m => by dsimp; abel
    right_inv := fun p => by
      ext
      · dsimp
        have hp0 : f p.1.1 = 0 := p.1.2
        rw [map_add, hp0, zero_add, hfσ]
        abel
      · dsimp
        have hp0 : f p.1.1 = 0 := p.1.2
        rw [map_add, hp0, zero_add, hfσ] }⟩

end SteinitzProto

section InductProto

lemma span_fraction_mem_exists_denom {R E V : Type*} [CommRing R] [IsDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V]
    (M : Submodule R V) {w : V} (hw : w ∈ Submodule.span E (M : Set V)) :
    ∃ (s : R⁰) (x : M), w = (algebraMap R E (s : R))⁻¹ • (x : V) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · intro x hx
    exact ⟨1, ⟨x, hx⟩, by simp⟩
  · exact ⟨1, 0, by simp⟩
  · rintro w₁ w₂ - - ⟨s₁, x₁, rfl⟩ ⟨s₂, x₂, rfl⟩
    have hs1 : algebraMap R E (s₁ : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s₁.2
    have hs2 : algebraMap R E (s₂ : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s₂.2
    refine ⟨s₁ * s₂, (s₂ : R) • x₁ + (s₁ : R) • x₂, ?_⟩
    have hcoe : (((s₂ : R) • x₁ + (s₁ : R) • x₂ : M) : V) =
        algebraMap R E (s₂ : R) • (x₁ : V) + algebraMap R E (s₁ : R) • (x₂ : V) := by
      rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
        algebraMap_smul, algebraMap_smul]
    have hmul_s : algebraMap R E ((s₁ * s₂ : R⁰) : R) =
        algebraMap R E (s₁ : R) * algebraMap R E (s₂ : R) := by
      simp [Submonoid.coe_mul]
    rw [hcoe, hmul_s, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp [hs1, hs2]
    · congr 1; field_simp [hs1, hs2]
  · rintro c w - ⟨s, x, rfl⟩
    obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ c
    have hs : algebraMap R E (s : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    have ht : algebraMap R E (t : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors t.2
    refine ⟨t * s, r • x, ?_⟩
    dsimp only
    rw [IsFractionRing.mk'_eq_div]
    have hcoe : ((r • x : M) : V) = algebraMap R E r • (x : V) := by
      rw [SetLike.val_smul, algebraMap_smul]
    have hmul_ts : algebraMap R E ((t * s : R⁰) : R) =
        algebraMap R E (t : R) * algebraMap R E (s : R) := by
      simp [Submonoid.coe_mul]
    rw [hcoe, hmul_ts, smul_smul, smul_smul]
    congr 1
    field_simp [hs, ht]

lemma fg_submodule_of_fraction_iso_ideal {R E : Type*} [CommRing R] [IsDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    (F : Submodule R E) (hF_fg : F.FG) (hF_ne : F ≠ ⊥) :
    ∃ J : Ideal R, J ≠ ⊥ ∧ Nonempty (F ≃ₗ[R] J) := by
  rcases hF_fg with ⟨S, hS⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ S
  have hd_ne0 : algebraMap R E (d : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have hall_int : ∀ y ∈ F, ∃ r : R, algebraMap R E r = algebraMap R E (d : R) * y := by
    intro y hy
    rw [← hS] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      obtain ⟨r, hr⟩ := hd x hx
      exact ⟨r, by rw [hr, Algebra.smul_def]⟩
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ - - ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
      exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂, mul_add]⟩
    · rintro c y - ⟨r, hr⟩
      exact ⟨c * r, by rw [map_mul, hr, Algebra.smul_def]; ring⟩
  let J : Ideal R :=
    { carrier := {r : R | ∃ y ∈ F, algebraMap R E r = algebraMap R E (d : R) * y}
      zero_mem' := ⟨0, F.zero_mem, by simp⟩
      add_mem' := by
        rintro r₁ r₂ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
        exact ⟨y₁ + y₂, F.add_mem hy₁ hy₂, by rw [map_add, h₁, h₂, mul_add]⟩
      smul_mem' := by
        rintro c r ⟨y, hy, h⟩
        refine ⟨c • y, F.smul_mem c hy, ?_⟩
        rw [smul_eq_mul, map_mul, h, Algebra.smul_def]
        ring }
  have hJ_ne : J ≠ ⊥ := by
    obtain ⟨y, hyF, hy0⟩ := (Submodule.ne_bot_iff F).mp hF_ne
    obtain ⟨r, hr⟩ := hall_int y hyF
    have hrJ : r ∈ J := ⟨y, hyF, hr⟩
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hr
      exact mul_ne_zero hd_ne0 hy0 hr.symm
    exact (Submodule.ne_bot_iff J).mpr ⟨r, hrJ, hr0⟩
  let e : F ≃ₗ[R] J :=
    LinearEquiv.ofBijective
      { toFun := fun y => ⟨(hall_int y.1 y.2).choose, y.1, y.2, (hall_int y.1 y.2).choose_spec⟩
        map_add' := fun y₁ y₂ => by
          apply Subtype.ext
          apply IsFractionRing.injective R E
          change algebraMap R E (hall_int (y₁ + y₂).1 (y₁ + y₂).2).choose =
            algebraMap R E ((hall_int y₁.1 y₁.2).choose + (hall_int y₂.1 y₂.2).choose)
          rw [map_add, (hall_int (y₁ + y₂).1 (y₁ + y₂).2).choose_spec,
            (hall_int y₁.1 y₁.2).choose_spec, (hall_int y₂.1 y₂.2).choose_spec,
            Submodule.coe_add, mul_add]
        map_smul' := fun c y => by
          apply Subtype.ext
          apply IsFractionRing.injective R E
          change algebraMap R E (hall_int (c • y).1 (c • y).2).choose =
            algebraMap R E (c * (hall_int y.1 y.2).choose)
          rw [map_mul, (hall_int (c • y).1 (c • y).2).choose_spec,
            (hall_int y.1 y.2).choose_spec, SetLike.val_smul, Algebra.smul_def]
          ring }
      ⟨fun y₁ y₂ h => by
          apply Subtype.ext
          have h1 : algebraMap R E (hall_int y₁.1 y₁.2).choose =
              algebraMap R E (hall_int y₂.1 y₂.2).choose :=
            congrArg (fun z : J => algebraMap R E z.1) h
          rw [(hall_int y₁.1 y₁.2).choose_spec, (hall_int y₂.1 y₂.2).choose_spec] at h1
          exact mul_left_cancel₀ hd_ne0 h1,
       fun z => by
          rcases z.2 with ⟨y, hyF, hz⟩
          refine ⟨⟨y, hyF⟩, Subtype.ext (IsFractionRing.injective R E ?_)⟩
          change algebraMap R E (hall_int y hyF).choose = algebraMap R E z.1
          rw [(hall_int y hyF).choose_spec, ← hz]⟩
  exact ⟨J, hJ_ne, ⟨e⟩⟩

lemma exists_steinitz_decomp_of_span_finrank {R E V : Type*} [CommRing R] [IsDedekindDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V] :
    ∀ (m : ℕ) (M : Submodule R V), [Module.Finite R M] →
      Module.finrank E (Submodule.span E (M : Set V)) = m + 1 →
      ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] ((Fin m → R) × I))
  | m, M, _, hrank => by
      let W : Submodule E V := Submodule.span E (M : Set V)
      have hW_fg : W.FG := by
        rcases Module.Finite.fg_top (R := R) (M := M) with ⟨S, hS⟩
        refine ⟨S.image (fun x : M => (x : V)), ?_⟩
        apply le_antisymm
        · rw [Submodule.span_le]
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨x, -, rfl⟩
          exact Submodule.subset_span x.2
        · change Submodule.span E (M : Set V) ≤ _
          rw [Submodule.span_le]
          intro v hv
          have hx_top : (⟨v, hv⟩ : M) ∈ (⊤ : Submodule R M) := trivial
          rw [← hS] at hx_top
          have hmem : ∀ z : M, z ∈ Submodule.span R (S : Set M) →
              (z : V) ∈ Submodule.span E ((S.image fun x : M => (x : V)) : Set V) := by
            intro z hz
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
            · intro x hx
              exact Submodule.subset_span (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
            · simp
            · intro x y _ _ hx hy
              rw [Submodule.coe_add]
              exact Submodule.add_mem _ hx hy
            · intro r x _ hx
              rw [SetLike.val_smul, ← algebraMap_smul E r]
              exact Submodule.smul_mem _ _ hx
          exact hmem ⟨v, hv⟩ hx_top
      have : FiniteDimensional E W := Module.Finite.iff_fg.mpr hW_fg
      let b : Module.Basis (Fin (m + 1)) E W := Module.finBasisOfFinrankEq E W hrank
      let lamE : W →ₗ[E] E := b.coord (Fin.last m)
      let lamM : M →ₗ[R] E :=
        { toFun := fun x => lamE ⟨x.1, Submodule.subset_span x.2⟩
          map_add' := fun x y => by
            have heq : (⟨(x + y).1, Submodule.subset_span (x + y).2⟩ : W) =
                ⟨x.1, Submodule.subset_span x.2⟩ + ⟨y.1, Submodule.subset_span y.2⟩ := by
              ext; rfl
            rw [heq, map_add]
          map_smul' := fun r x => by
            have heq : (⟨(r • x).1, Submodule.subset_span (r • x).2⟩ : W) =
                algebraMap R E r • (⟨x.1, Submodule.subset_span x.2⟩ : W) := by
              apply Subtype.ext
              change r • (x : V) = algebraMap R E r • (x : V)
              rw [algebraMap_smul]
            rw [heq, map_smul, RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
      let F : Submodule R E := LinearMap.range lamM
      have hF_fg : F.FG := Module.Finite.iff_fg.mp (Module.Finite.range lamM)
      have hF_ne : F ≠ ⊥ := by
        intro hF0
        have hM_in_ker : (M : Set V) ⊆ ((LinearMap.ker lamE).map W.subtype : Set V) := by
          intro v hv
          refine ⟨⟨v, Submodule.subset_span hv⟩, ?_, rfl⟩
          change lamE ⟨v, Submodule.subset_span hv⟩ = 0
          have hmem : lamM ⟨v, hv⟩ ∈ F := ⟨⟨v, hv⟩, rfl⟩
          rwa [hF0, Submodule.mem_bot] at hmem
        have hW_le : W ≤ (LinearMap.ker lamE).map W.subtype := Submodule.span_le.mpr hM_in_ker
        have hb_mem : (b (Fin.last m) : V) ∈ (LinearMap.ker lamE).map W.subtype :=
          hW_le (b (Fin.last m)).2
        rcases hb_mem with ⟨w, hw_ker, hweq⟩
        have hw_eq_b : w = b (Fin.last m) := Subtype.ext hweq
        rw [hw_eq_b] at hw_ker
        have h0 : lamE (b (Fin.last m)) = 0 := hw_ker
        have h1 : lamE (b (Fin.last m)) = 1 := by simp [lamE]
        exact one_ne_zero (h1.symm.trans h0)
      obtain ⟨J, hJ_ne, ⟨eFJ⟩⟩ := fg_submodule_of_fraction_iso_ideal F hF_fg hF_ne
      let f : M →ₗ[R] J := eFJ.toLinearMap.comp lamM.rangeRestrict
      have hf_surj : Function.Surjective f := eFJ.surjective.comp lamM.surjective_rangeRestrict
      have hker_eq : LinearMap.ker f = LinearMap.ker lamM := by
        ext x
        simp [f, LinearMap.mem_ker]
      obtain ⟨eSplit⟩ := dedekind_ideal_split_surjective hJ_ne f hf_surj
      let M' : Submodule R V := (LinearMap.ker lamM).map M.subtype
      have : Module.Finite R (LinearMap.ker lamM) := inferInstance
      have : Module.Finite R M' := Module.Finite.map _ _
      let eKerM' : (LinearMap.ker f) ≃ₗ[R] M' :=
        (LinearEquiv.ofEq _ _ hker_eq).trans
          (Submodule.equivMapOfInjective M.subtype Subtype.coe_injective (LinearMap.ker lamM))
      have hspan_M' : Submodule.span E (M' : Set V) = (LinearMap.ker lamE).map W.subtype := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro v ⟨x, hx_ker, rfl⟩
          exact ⟨⟨x.1, Submodule.subset_span x.2⟩, hx_ker, rfl⟩
        · rintro v ⟨w, hw_ker, rfl⟩
          obtain ⟨s, x, hwx⟩ := span_fraction_mem_exists_denom M w.2
          have hs_ne : algebraMap R E (s : R) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
          have hw_eq : w = (algebraMap R E (s : R))⁻¹ • (⟨x.1, Submodule.subset_span x.2⟩ : W) := by
            ext; exact hwx
          have h0 : lamE w = 0 := hw_ker
          rw [hw_eq, map_smul, smul_eq_mul, mul_eq_zero] at h0
          have hlamx : lamM x = 0 := h0.resolve_left (inv_ne_zero hs_ne)
          have hxM' : (x : V) ∈ M' := ⟨x, hlamx, rfl⟩
          change (w : V) ∈ Submodule.span E (M' : Set V)
          rw [hwx]
          exact Submodule.smul_mem _ _ (Submodule.subset_span hxM')
      have hker_equiv : (Fin m → E) ≃ₗ[E] LinearMap.ker lamE :=
        { toFun := fun g => ⟨∑ j : Fin m, g j • b j.castSucc, by
            change lamE (∑ j : Fin m, g j • b j.castSucc) = 0
            simp [lamE, map_sum, Fin.castSucc_ne_last]⟩
          map_add' := fun g₁ g₂ => by
            apply Subtype.ext
            simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c g => by
            apply Subtype.ext
            simp [Finset.smul_sum, smul_smul]
          invFun := fun w j => b.repr w.1 j.castSucc
          left_inv := fun g => by
            funext j
            simp [map_sum, Finsupp.single_apply, Fin.castSucc_inj]
          right_inv := fun w => by
            apply Subtype.ext
            have hlast : b.repr w.1 (Fin.last m) = 0 := w.2
            conv_rhs => rw [← b.sum_repr w.1]
            rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] }
      have hker_rank : Module.finrank E (LinearMap.ker lamE) = m := by
        rw [← hker_equiv.finrank_eq, Module.finrank_fin_fun]
      have hW'_rank : Module.finrank E (Submodule.span E (M' : Set V)) = m := by
        rw [hspan_M']
        exact (Submodule.equivMapOfInjective W.subtype Subtype.coe_injective
          (LinearMap.ker lamE)).symm.finrank_eq.trans hker_rank
      cases m with
      | zero =>
          have hM'_sub : Subsingleton M' := by
            refine ⟨fun x₁ x₂ => Subtype.ext ?_⟩
            have hzero_ker : ∀ w : LinearMap.ker lamE, (w : W) = 0 := fun w => by
              have hsymm0 : hker_equiv.symm w = 0 := funext fun i => i.elim0
              have hw0 : w = 0 := by
                rw [← hker_equiv.apply_symm_apply w, hsymm0, map_zero]
              exact congrArg Subtype.val hw0
            have hx1 : (x₁ : V) ∈ Submodule.span E (M' : Set V) := Submodule.subset_span x₁.2
            rw [hspan_M'] at hx1
            rcases hx1 with ⟨w₁, hw₁, hx1eq⟩
            have hx10 : (x₁ : V) = 0 := by
              rw [← hx1eq]; exact congrArg Subtype.val (hzero_ker ⟨w₁, hw₁⟩)
            have hx2 : (x₂ : V) ∈ Submodule.span E (M' : Set V) := Submodule.subset_span x₂.2
            rw [hspan_M'] at hx2
            rcases hx2 with ⟨w₂, hw₂, hx2eq⟩
            have hx20 : (x₂ : V) = 0 := by
              rw [← hx2eq]; exact congrArg Subtype.val (hzero_ker ⟨w₂, hw₂⟩)
            exact hx10.trans hx20.symm
          let eZero : M' ≃ₗ[R] (Fin 0 → R) :=
            { toFun := fun _ => Fin.elim0
              map_add' := fun _ _ => funext fun i => i.elim0
              map_smul' := fun _ _ => funext fun i => i.elim0
              invFun := fun _ => 0
              left_inv := fun x => Subsingleton.elim _ _
              right_inv := fun g => funext fun i => i.elim0 }
          exact ⟨J, hJ_ne, ⟨eSplit.trans ((eKerM'.trans eZero).prodCongr (LinearEquiv.refl R J))⟩⟩
      | succ k =>
          obtain ⟨I, hI_ne, ⟨eIH⟩⟩ := exists_steinitz_decomp_of_span_finrank k M' hW'_rank
          obtain ⟨L, hL_ne, ⟨eProd⟩⟩ := steinitz_ideal_prod_equiv hI_ne hJ_ne
          let ePiSnoc : ((Fin k → R) × R) ≃ₗ[R] (Fin (k + 1) → R) :=
            { toFun := fun p => Fin.snoc p.1 p.2
              map_add' := fun p q => by
                funext i
                refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
              map_smul' := fun r p => by
                funext i
                refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
              invFun := fun g => (fun j => g j.castSucc, g (Fin.last k))
              left_inv := fun p => by ext <;> simp
              right_inv := fun g => by
                funext i
                refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
          let eAssoc1 : (((Fin k → R) × I) × J) ≃ₗ[R] ((Fin k → R) × (I × J)) :=
            LinearEquiv.prodAssoc R (Fin k → R) I J
          let eAssoc2 : ((Fin k → R) × (R × L)) ≃ₗ[R] (((Fin k → R) × R) × L) :=
            (LinearEquiv.prodAssoc R (Fin k → R) R L).symm
          let eTotal : M ≃ₗ[R] ((Fin (k + 1) → R) × L) :=
            eSplit.trans <|
              ((eKerM'.trans eIH).prodCongr (LinearEquiv.refl R J)).trans <|
                eAssoc1.trans <|
                  ((LinearEquiv.refl R (Fin k → R)).prodCongr eProd).trans <|
                    eAssoc2.trans (ePiSnoc.prodCongr (LinearEquiv.refl R L))
          exact ⟨L, hL_ne, ⟨eTotal⟩⟩

end InductProto

/-! ## 6. Exterior-Power Functoriality, `finrank` Matching, and Universal Non-Free Rational Frame Change -/

section ExteriorAndFrameChange

lemma algHom_map_submodule_pow_mem {R A B : Type*} [CommRing R]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (φ : A →ₐ[R] B) {S : Submodule R A} {T : Submodule R B}
    (hST : ∀ s ∈ S, φ s ∈ T) :
    ∀ (n : ℕ) {x : A}, x ∈ S ^ n → φ x ∈ T ^ n
  | 0, x, hx => by
      rw [pow_zero, Submodule.mem_one] at hx ⊢
      rcases hx with ⟨r, rfl⟩
      exact ⟨r, (φ.commutes r).symm⟩
  | n + 1, x, hx => by
      rw [pow_succ'] at hx ⊢
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro s hs y hy
        rw [map_mul]
        exact Submodule.mul_mem_mul (hST s hs) (algHom_map_submodule_pow_mem φ hST n hy)
      · intro u v hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv

/-- Canonical `R`-linear equivalence `⋀[R]^n M ≃ₗ[R] ⋀[R]^n N` induced by `e : M ≃ₗ[R] N`. -/
noncomputable def exteriorPowerLinearEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) := by
  let φ : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R N :=
    ExteriorAlgebra.lift R ⟨(ExteriorAlgebra.ι R).comp e.toLinearMap, fun x => by simp⟩
  let ψ : ExteriorAlgebra R N →ₐ[R] ExteriorAlgebra R M :=
    ExteriorAlgebra.lift R ⟨(ExteriorAlgebra.ι R).comp e.symm.toLinearMap, fun y => by simp⟩
  have hψφ : ψ.comp φ = AlgHom.id R (ExteriorAlgebra R M) := by
    apply ExteriorAlgebra.hom_ext
    ext x
    simp [φ, ψ]
  have hφψ : φ.comp ψ = AlgHom.id R (ExteriorAlgebra R N) := by
    apply ExteriorAlgebra.hom_ext
    ext y
    simp [φ, ψ]
  have hφ_mem : ∀ x ∈ (⋀[R]^n M), φ x ∈ (⋀[R]^n N) := by
    intro x hx
    refine algHom_map_submodule_pow_mem φ ?_ n hx
    rintro _ ⟨m, rfl⟩
    exact ⟨e m, by simp [φ]⟩
  have hψ_mem : ∀ y ∈ (⋀[R]^n N), ψ y ∈ (⋀[R]^n M) := by
    intro y hy
    refine algHom_map_submodule_pow_mem ψ ?_ n hy
    rintro _ ⟨m, rfl⟩
    exact ⟨e.symm m, by simp [ψ]⟩
  exact
    { toFun := fun x => ⟨φ x.1, hφ_mem x.1 x.2⟩
      map_add' := fun x y => by ext; exact map_add φ x.1 y.1
      map_smul' := fun r x => by ext; exact AlgHom.map_smul_of_tower φ r x.1
      invFun := fun y => ⟨ψ y.1, hψ_mem y.1 y.2⟩
      left_inv := fun x => by
        ext
        exact AlgHom.congr_fun hψφ x.1
      right_inv := fun y => by
        ext
        exact AlgHom.congr_fun hφψ y.1 }

lemma exteriorPowerLinearEquiv_apply_ιMulti {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) (ξ : Fin n → M) :
    exteriorPowerLinearEquiv e n (exteriorPower.ιMulti R n ξ) =
      exteriorPower.ιMulti R n (e ∘ ξ) := by
  ext
  change (ExteriorAlgebra.lift R ⟨(ExteriorAlgebra.ι R).comp e.toLinearMap, _⟩)
      (ExteriorAlgebra.ιMulti R n ξ) = ExteriorAlgebra.ιMulti R n (e ∘ ξ)
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
  congr 1
  ext i
  simp

/-- Transport of `alpogeWedgeIndex` across any `R`-linear equivalence `e : M ≃ₗ[R] N`. -/
theorem alpogeWedgeIndex_congr_equiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) {n : ℕ} (ξ : Fin n → M) :
    alpogeWedgeIndex R (e ∘ ξ) = alpogeWedgeIndex R ξ := by
  unfold alpogeWedgeIndex
  let eW := exteriorPowerLinearEquiv e n
  let S_M := Submodule.span R ({exteriorPower.ιMulti R n ξ} : Set (⋀[R]^n M))
  let S_N := Submodule.span R ({exteriorPower.ιMulti R n (e ∘ ξ)} : Set (⋀[R]^n N))
  have hmap : Submodule.map (eW : (⋀[R]^n M) →ₗ[R] (⋀[R]^n N)) S_M = S_N := by
    dsimp [S_M, S_N, eW]
    rw [LinearMap.map_span, Set.image_singleton]
    congr 1
    exact congrArg (fun z => ({z} : Set (⋀[R]^n N))) (exteriorPowerLinearEquiv_apply_ιMulti e n ξ)
  exact (Nat.card_congr (Submodule.Quotient.equiv S_M S_N eW hmap).toEquiv).symm

/-- Degree-`0` `alpogeWedgeIndex` equals `1` over any commutative ring `R`. -/
theorem alpogeWedgeIndex_fin_zero (R : Type*) {M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (ξ : Fin 0 → M) :
    alpogeWedgeIndex R ξ = 1 := by
  unfold alpogeWedgeIndex
  have htop : Submodule.span R ({exteriorPower.ιMulti R 0 ξ} : Set (⋀[R]^0 M)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ (1 : Submodule R (ExteriorAlgebra R M)) := by
      simpa only [ExteriorAlgebra.exteriorPower, pow_zero] using x.2
    rw [Submodule.mem_one] at hx
    rcases hx with ⟨r, hr⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    ext
    change r • (ExteriorAlgebra.ιMulti R 0 ξ) = x.1
    rw [ExteriorAlgebra.ιMulti_zero_apply, Algebra.smul_def, mul_one]
    exact hr
  rw [htop]
  have : Subsingleton ((⋀[R]^0 M) ⧸ (⊤ : Submodule R (⋀[R]^0 M))) :=
    ⟨fun a b => Submodule.Quotient.induction_on _ a fun _ =>
      Submodule.Quotient.induction_on _ b fun _ => (Submodule.Quotient.eq ⊤).mpr trivial⟩
  exact Nat.card_unique

/-- `Module.finrank R ((Fin m → R) × I) = m + 1` for every nonzero ideal `I` of a Dedekind domain `R`. -/
lemma steinitzModule_finrank_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) (m : ℕ) :
    Module.finrank R (SteinitzModule R I m) = m + 1 := by
  obtain ⟨d, hdI, hd0⟩ := (Submodule.ne_bot_iff I).mp hI
  let f_in : (Fin (m + 1) → R) →ₗ[R] SteinitzModule R I m :=
    { toFun := fun g => (fun j => g j.castSucc, ⟨g (Fin.last m) * d, I.mul_mem_left _ hdI⟩)
      map_add' := fun g₁ g₂ => by
        ext j
        · rfl
        · dsimp; ring
      map_smul' := fun r g => by
        ext j
        · rfl
        · dsimp; ring }
  have hf_in_inj : Function.Injective f_in := by
    intro g₁ g₂ h
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h2 : g₁ (Fin.last m) * d = g₂ (Fin.last m) * d :=
        congrArg (fun p : SteinitzModule R I m => p.2.1) h
      exact mul_right_cancel₀ hd0 h2
    · exact congrArg (fun p : SteinitzModule R I m => p.1 j) h
  have hle1 : Module.rank R (Fin (m + 1) → R) ≤ Module.rank R (SteinitzModule R I m) :=
    LinearMap.rank_le_of_injective f_in hf_in_inj
  have hle2 : Module.rank R (SteinitzModule R I m) ≤ Module.rank R (Fin (m + 1) → R) :=
    LinearMap.rank_le_of_injective (steinitzToAmbientLM I m) (steinitzToAmbientLM_injective I m)
  have hrank_eq : Module.rank R (SteinitzModule R I m) = Module.rank R (Fin (m + 1) → R) :=
    le_antisymm hle2 hle1
  unfold Module.finrank
  rw [hrank_eq]
  exact Module.finrank_fin_fun R

/-- For any finitely generated `R`-submodule `M : Submodule R V` of a vector space `V` over
`E` (`IsFractionRing R E`, `IsDedekindDomain R`), `Module.finrank R M = Module.finrank E (Submodule.span E (M : Set V))`. -/
theorem submodule_finrank_eq_span_finrank {R E V : Type*} [CommRing R] [IsDedekindDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V]
    (M : Submodule R V) [Module.Finite R M] :
    Module.finrank R M = Module.finrank E (Submodule.span E (M : Set V)) := by
  let W : Submodule E V := Submodule.span E (M : Set V)
  have hW_fg : W.FG := by
    rcases Module.Finite.fg_top (R := R) (M := M) with ⟨S, hS⟩
    refine ⟨S.image (fun x : M => (x : V)), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, -, rfl⟩
      exact Submodule.subset_span x.2
    · change Submodule.span E (M : Set V) ≤ _
      rw [Submodule.span_le]
      intro v hv
      have hx_top : (⟨v, hv⟩ : M) ∈ (⊤ : Submodule R M) := trivial
      rw [← hS] at hx_top
      have hmem : ∀ z : M, z ∈ Submodule.span R (S : Set M) →
          (z : V) ∈ Submodule.span E ((S.image fun x : M => (x : V)) : Set V) := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · intro x hx
          exact Submodule.subset_span (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        · simp
        · intro x y _ _ hx hy
          rw [Submodule.coe_add]
          exact Submodule.add_mem _ hx hy
        · intro r x _ hx
          rw [SetLike.val_smul, ← algebraMap_smul E r]
          exact Submodule.smul_mem _ _ hx
      exact hmem ⟨v, hv⟩ hx_top
  have : FiniteDimensional E W := Module.Finite.iff_fg.mpr hW_fg
  cases hdim : Module.finrank E W with
  | zero =>
      have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim
      have : Subsingleton M := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : (a : V) ∈ W := Submodule.subset_span a.2
        have hb : (b : V) ∈ W := Submodule.subset_span b.2
        rw [hW_bot] at ha hb
        exact ((Submodule.mem_bot E).mp ha).trans ((Submodule.mem_bot E).mp hb).symm
      exact Module.finrank_zero_of_subsingleton
  | succ m =>
      obtain ⟨I, hI_ne, ⟨e⟩⟩ := exists_steinitz_decomp_of_span_finrank m M hdim
      exact e.finrank_eq.trans (steinitzModule_finrank_eq hI_ne m)

/-- Full Steinitz Structure Theorem indexed directly by `Module.finrank R M = m + 1`. -/
theorem exists_steinitz_decomp_of_finrank {R E V : Type*} [CommRing R] [IsDedekindDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V]
    (M : Submodule R V) [Module.Finite R M] {m : ℕ}
    (hrank : Module.finrank R M = m + 1) :
    ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] SteinitzModule R I m) :=
  exists_steinitz_decomp_of_span_finrank m M ((submodule_finrank_eq_span_finrank (E := E) M).symm.trans hrank)

/-- Any `R`-linearly independent tuple `ξ : Fin n → M` inside `M : Submodule R V` remains
`E`-linearly independent in `V` (`E` fraction field of `R`). -/
lemma linearIndependent_fraction_of_submodule {R E V : Type*} [CommRing R] [IsDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V]
    {M : Submodule R V} {n : ℕ} {ξ : Fin n → M}
    (hξ : LinearIndependent R ξ) :
    LinearIndependent E (fun j : Fin n => (ξ j : V)) := by
  rw [Fintype.linearIndependent_iff] at hξ ⊢
  intro c hc j
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ (Finset.univ.image c)
  have hd_ne : algebraMap R E (d : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have hint : ∀ k : Fin n, ∃ r : R, algebraMap R E r = algebraMap R E (d : R) * c k := by
    intro k
    obtain ⟨r, hr⟩ := hd (c k) (Finset.mem_image_of_mem c (Finset.mem_univ k))
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  have hsum_R : ∑ k : Fin n, (hint k).choose • ξ k = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    have heq : (∑ k : Fin n, (((hint k).choose • ξ k : M) : V)) =
        algebraMap R E (d : R) • ∑ k : Fin n, c k • (ξ k : V) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [SetLike.val_smul, ← algebraMap_smul E (hint k).choose, (hint k).choose_spec, smul_smul]
    rw [heq, hc, smul_zero]
  have hr0 : (hint j).choose = 0 := hξ _ hsum_R j
  have hmul0 : algebraMap R E (d : R) * c j = 0 := by
    rw [← (hint j).choose_spec, hr0, map_zero]
  exact (mul_eq_zero.mp hmul0).resolve_left hd_ne

/-- **Universal Non-Free Rational Frame-Change Theorem for `alpogeWedgeIndex (𝓞 E)`**:
for **every** number field `E` (of arbitrary class number `h_E ≥ 1`), **every** `E`-vector space `V`,
**every** finitely generated `(𝓞 E)`-submodule `M : Submodule (𝓞 E) V` (`[Module.Finite (𝓞 E) M]`)
of `Module.finrank (𝓞 E) M = n`, and **any** `(𝓞 E)`-linearly independent frames
`ξ, ξ' : Fin n → M`:
1. `alpogeWedgeIndex (𝓞 E) ξ ≠ 0` and
   `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))`, and
2. There exist invertible rational transition matrices `T, T_inv : Matrix (Fin n) (Fin n) E`
   (`T * T_inv = 1`, `T_inv * T = 1`, `T.det ≠ 0`) such that
   - `∀ j, (ξ' j : V) = ∑ k, T j k • (ξ k : V)`,
   - `∀ k, (ξ k : V) = ∑ j, T_inv k j • (ξ' j : V)`, and
   - `(alpogeWedgeIndex (𝓞 E) ξ' : ℝ) = (∏ σ : E →+* ℂ, ‖σ T.det‖) * (alpogeWedgeIndex (𝓞 E) ξ : ℝ)`. -/
theorem nonfree_submodule_wedgeIndex_and_frame_change
    (E : Type*) [Field E] [NumberField E]
    {V : Type*} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (M : Submodule (𝓞 E) V) [Module.Finite (𝓞 E) M]
    {n : ℕ} (hrank : Module.finrank (𝓞 E) M = n)
    {ξ ξ' : Fin n → M} (hξ : LinearIndependent (𝓞 E) ξ) (hξ' : LinearIndependent (𝓞 E) ξ') :
    (alpogeWedgeIndex (𝓞 E) ξ ≠ 0 ∧
      alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))) ∧
    ∃ (T T_inv : Matrix (Fin n) (Fin n) E),
      T * T_inv = 1 ∧ T_inv * T = 1 ∧ T.det ≠ 0 ∧
      (∀ j : Fin n, (ξ' j : V) = ∑ k : Fin n, T j k • (ξ k : V)) ∧
      (∀ k : Fin n, (ξ k : V) = ∑ j : Fin n, T_inv k j • (ξ' j : V)) ∧
      (alpogeWedgeIndex (𝓞 E) ξ' : ℝ) =
        (∏ σ : E →+* ℂ, ‖σ T.det‖) * (alpogeWedgeIndex (𝓞 E) ξ : ℝ) := by
  let W : Submodule E V := Submodule.span E (M : Set V)
  have hW_fg : W.FG := by
    rcases Module.Finite.fg_top (R := 𝓞 E) (M := M) with ⟨S, hS⟩
    refine ⟨S.image (fun x : M => (x : V)), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, -, rfl⟩
      exact Submodule.subset_span x.2
    · change Submodule.span E (M : Set V) ≤ _
      rw [Submodule.span_le]
      intro v hv
      have hx_top : (⟨v, hv⟩ : M) ∈ (⊤ : Submodule (𝓞 E) M) := trivial
      rw [← hS] at hx_top
      have hmem : ∀ z : M, z ∈ Submodule.span (𝓞 E) (S : Set M) →
          (z : V) ∈ Submodule.span E ((S.image fun x : M => (x : V)) : Set V) := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · intro x hx
          exact Submodule.subset_span (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        · simp
        · intro x y _ _ hx hy
          rw [Submodule.coe_add]
          exact Submodule.add_mem _ hx hy
        · intro r x _ hx
          rw [SetLike.val_smul, ← algebraMap_smul E r]
          exact Submodule.smul_mem _ _ hx
      exact hmem ⟨v, hv⟩ hx_top
  have : FiniteDimensional E W := Module.Finite.iff_fg.mpr hW_fg
  have hW_rank : Module.finrank E W = n :=
    (submodule_finrank_eq_span_finrank (E := E) M).symm.trans hrank
  cases n with
  | zero =>
      have hw0 : alpogeWedgeIndex (𝓞 E) ξ = 1 := alpogeWedgeIndex_fin_zero (𝓞 E) ξ
      have hw0' : alpogeWedgeIndex (𝓞 E) ξ' = 1 := alpogeWedgeIndex_fin_zero (𝓞 E) ξ'
      have hM_sub : Subsingleton M := by
        have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hW_rank
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : (a : V) ∈ W := Submodule.subset_span a.2
        have hb : (b : V) ∈ W := Submodule.subset_span b.2
        rw [hW_bot] at ha hb
        exact ((Submodule.mem_bot E).mp ha).trans ((Submodule.mem_bot E).mp hb).symm
      have hq_card : Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ)) = 1 := Nat.card_unique
      refine ⟨⟨by rw [hw0]; exact one_ne_zero, hw0.trans hq_card.symm⟩,
        1, 1, Matrix.mul_one 1, Matrix.mul_one 1, by simp,
        fun j => j.elim0, fun k => k.elim0, ?_⟩
      rw [hw0, hw0', Matrix.det_one]
      simp
  | succ m =>
      let ξW : Fin (m + 1) → W := fun j => ⟨(ξ j : V), Submodule.subset_span (ξ j).2⟩
      let ξ'W : Fin (m + 1) → W := fun j => ⟨(ξ' j : V), Submodule.subset_span (ξ' j).2⟩
      have hξW_li : LinearIndependent E ξW := by
        have hV := linearIndependent_fraction_of_submodule (E := E) hξ
        rw [Fintype.linearIndependent_iff] at hV ⊢
        intro c hc
        exact hV c (by simpa using congrArg (fun w : W => (w : V)) hc)
      have hξ'W_li : LinearIndependent E ξ'W := by
        have hV := linearIndependent_fraction_of_submodule (E := E) hξ'
        rw [Fintype.linearIndependent_iff] at hV ⊢
        intro c hc
        exact hV c (by simpa using congrArg (fun w : W => (w : V)) hc)
      let bξ : Module.Basis (Fin (m + 1)) E W :=
        basisOfLinearIndependentOfCardEqFinrank hξW_li (by simp [hW_rank])
      let bξ' : Module.Basis (Fin (m + 1)) E W :=
        basisOfLinearIndependentOfCardEqFinrank hξ'W_li (by simp [hW_rank])
      let T : Matrix (Fin (m + 1)) (Fin (m + 1)) E := fun j k => bξ.repr (ξ'W j) k
      let T_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) E := fun k j => bξ'.repr (ξW k) j
      have hbξ_apply : ∀ l' : Fin (m + 1), bξ l' = ξW l' := fun l' => by
        simp [bξ, basisOfLinearIndependentOfCardEqFinrank]
      have hbξ'_apply : ∀ l' : Fin (m + 1), bξ' l' = ξ'W l' := fun l' => by
        simp [bξ', basisOfLinearIndependentOfCardEqFinrank]
      have hrel1_W : ∀ j : Fin (m + 1), ξ'W j = ∑ k : Fin (m + 1), T j k • ξW k := fun j => by
        conv_lhs => rw [← bξ.sum_repr (ξ'W j)]
        simp [T, hbξ_apply]
      have hrel2_W : ∀ k : Fin (m + 1), ξW k = ∑ j : Fin (m + 1), T_inv k j • ξ'W j := fun k => by
        conv_lhs => rw [← bξ'.sum_repr (ξW k)]
        simp [T_inv, hbξ'_apply]
      have hrel1 : ∀ j : Fin (m + 1), (ξ' j : V) = ∑ k : Fin (m + 1), T j k • (ξ k : V) := fun j => by
        simpa using congrArg (fun w : W => (w : V)) (hrel1_W j)
      have hrel2 : ∀ k : Fin (m + 1), (ξ k : V) = ∑ j : Fin (m + 1), T_inv k j • (ξ' j : V) := fun k => by
        simpa using congrArg (fun w : W => (w : V)) (hrel2_W k)
      have hTT_inv : T * T_inv = 1 := by
        ext j l
        rw [Matrix.mul_apply, Matrix.one_apply]
        have h1 : ξ'W j = ∑ l' : Fin (m + 1), (∑ k : Fin (m + 1), T j k * T_inv k l') • ξ'W l' := by
          calc ξ'W j = ∑ k : Fin (m + 1), T j k • ξW k := hrel1_W j
            _ = ∑ k : Fin (m + 1), T j k • (∑ l' : Fin (m + 1), T_inv k l' • ξ'W l') := by
                  refine Finset.sum_congr rfl fun k _ => by rw [hrel2_W k]
            _ = ∑ l' : Fin (m + 1), (∑ k : Fin (m + 1), T j k * T_inv k l') • ξ'W l' := by
                  simp_rw [Finset.smul_sum, smul_smul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l' _ => by rw [← Finset.sum_smul]
        have hrepr := congrArg (fun w => bξ'.repr w l) h1
        simp only [← hbξ'_apply, map_sum, map_smul, Basis.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one, Finsupp.finsetSum_apply, Finsupp.single_apply] at hrepr
        simpa [eq_comm] using hrepr.symm
      have hT_invT : T_inv * T = 1 := by
        ext k l
        rw [Matrix.mul_apply, Matrix.one_apply]
        have h1 : ξW k = ∑ l' : Fin (m + 1), (∑ j : Fin (m + 1), T_inv k j * T j l') • ξW l' := by
          calc ξW k = ∑ j : Fin (m + 1), T_inv k j • ξ'W j := hrel2_W k
            _ = ∑ j : Fin (m + 1), T_inv k j • (∑ l' : Fin (m + 1), T j l' • ξW l') := by
                  refine Finset.sum_congr rfl fun j _ => by rw [hrel1_W j]
            _ = ∑ l' : Fin (m + 1), (∑ j : Fin (m + 1), T_inv k j * T j l') • ξW l' := by
                  simp_rw [Finset.smul_sum, smul_smul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l' _ => by rw [← Finset.sum_smul]
        have hrepr := congrArg (fun w => bξ.repr w l) h1
        simp only [← hbξ_apply, map_sum, map_smul, Basis.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one, Finsupp.finsetSum_apply, Finsupp.single_apply] at hrepr
        simpa [eq_comm] using hrepr.symm
      have hT_det_ne : T.det ≠ 0 := by
        intro h0
        have h1 : (T * T_inv).det = 1 := by rw [hTT_inv, Matrix.det_one]
        rw [Matrix.det_mul, h0, zero_mul] at h1
        exact zero_ne_one h1
      obtain ⟨I, hI_ne, ⟨eSteinitz⟩⟩ := exists_steinitz_decomp_of_finrank (E := E) M hrank
      have heξ_li : LinearIndependent (𝓞 E) (eSteinitz ∘ ξ) :=
        hξ.map' eSteinitz.toLinearMap eSteinitz.ker
      have heξ'_li : LinearIndependent (𝓞 E) (eSteinitz ∘ ξ') :=
        hξ'.map' eSteinitz.toLinearMap eSteinitz.ker
      obtain ⟨hw_ne, hw_card, _, hw_real⟩ :=
        steinitz_alpogeWedgeIndex_ringOfIntegers_eq_quotient_card E I m heξ_li
      obtain ⟨_, _, _, hw'_real⟩ :=
        steinitz_alpogeWedgeIndex_ringOfIntegers_eq_quotient_card E I m heξ'_li
      have hidx_eq : alpogeWedgeIndex (𝓞 E) (eSteinitz ∘ ξ) = alpogeWedgeIndex (𝓞 E) ξ :=
        alpogeWedgeIndex_congr_equiv eSteinitz ξ
      have hidx'_eq : alpogeWedgeIndex (𝓞 E) (eSteinitz ∘ ξ') = alpogeWedgeIndex (𝓞 E) ξ' :=
        alpogeWedgeIndex_congr_equiv eSteinitz ξ'
      rw [hidx_eq] at hw_ne hw_card hw_real
      rw [hidx'_eq] at hw'_real
      have hquot_congr :
          Nat.card (SteinitzModule (𝓞 E) I m ⧸ Submodule.span (𝓞 E) (Set.range (eSteinitz ∘ ξ))) =
            Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ)) := by
        let SM := Submodule.span (𝓞 E) (Set.range ξ)
        let SN := Submodule.span (𝓞 E) (Set.range (eSteinitz ∘ ξ))
        have hmap : Submodule.map (eSteinitz : M →ₗ[𝓞 E] SteinitzModule (𝓞 E) I m) SM = SN := by
          dsimp [SM, SN]
          rw [LinearMap.map_span, ← Set.range_comp]
          rfl
        exact (Nat.card_congr (Submodule.Quotient.equiv SM SN eSteinitz hmap).toEquiv).symm
      rw [hquot_congr] at hw_card
      -- Show `(steinitzMatrix (eSteinitz ∘ ξ')).map (algebraMap (𝓞 E) E) = T * (steinitzMatrix (eSteinitz ∘ ξ)).map (algebraMap (𝓞 E) E)`
      let M_ξ : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
        (steinitzMatrix (eSteinitz ∘ ξ)).map (algebraMap (𝓞 E) E)
      let M_ξ' : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
        (steinitzMatrix (eSteinitz ∘ ξ')).map (algebraMap (𝓞 E) E)
      have hmat_eq : M_ξ' = T * M_ξ := by
        ext j l
        rw [Matrix.mul_apply]
        obtain ⟨d, hd⟩ :=
          IsLocalization.exist_integer_multiples_of_finset (𝓞 E)⁰ (Finset.univ.image (T j))
        have hd_ne : algebraMap (𝓞 E) E (d : 𝓞 E) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
        have hint : ∀ k : Fin (m + 1),
            ∃ r : 𝓞 E, algebraMap (𝓞 E) E r = algebraMap (𝓞 E) E (d : 𝓞 E) * T j k := by
          intro k
          obtain ⟨r, hr⟩ := hd (T j k) (Finset.mem_image_of_mem (T j) (Finset.mem_univ k))
          exact ⟨r, by rw [hr, Algebra.smul_def]⟩
        have hM_rel : (d : 𝓞 E) • ξ' j = ∑ k : Fin (m + 1), (hint k).choose • ξ k := by
          apply Subtype.ext
          rw [SetLike.val_smul, ← algebraMap_smul E (d : 𝓞 E), hrel1 j, Finset.smul_sum,
            Submodule.coe_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [SetLike.val_smul, ← algebraMap_smul E (hint k).choose, (hint k).choose_spec,
            smul_smul]
        let Φ : M →ₗ[𝓞 E] (Fin (m + 1) → 𝓞 E) :=
          (steinitzToAmbientLM I m).comp eSteinitz.toLinearMap
        have hΦ := congrArg (fun z => Φ z l) hM_rel
        simp only [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, map_sum,
          Finset.sum_apply] at hΦ
        -- `Φ z l = steinitzMatrix (eSteinitz ∘ _) _ l`!
        have hΦ_apply : ∀ (ζ : Fin (m + 1) → M) (idx : Fin (m + 1)),
            Φ (ζ idx) l = steinitzMatrix (eSteinitz ∘ ζ) idx l := fun _ _ => rfl
        simp_rw [hΦ_apply] at hΦ
        have hΦ_E := congrArg (algebraMap (𝓞 E) E) hΦ
        simp only [map_mul, map_sum, (hint _).choose_spec] at hΦ_E
        have hΦ_E' : algebraMap (𝓞 E) E (d : 𝓞 E) * M_ξ' j l =
            algebraMap (𝓞 E) E (d : 𝓞 E) * ∑ k : Fin (m + 1), T j k * M_ξ k l := by
          simpa [M_ξ, M_ξ', Finset.mul_sum, mul_assoc] using hΦ_E
        exact mul_left_cancel₀ hd_ne hΦ_E'
      have hdet_M_ξ : (((steinitzMatrix (eSteinitz ∘ ξ)).det : 𝓞 E) : E) = M_ξ.det := by
        change (algebraMap (𝓞 E) E) (steinitzMatrix (eSteinitz ∘ ξ)).det = _
        rw [RingHom.map_det]
        rfl
      have hdet_M_ξ' : (((steinitzMatrix (eSteinitz ∘ ξ')).det : 𝓞 E) : E) = M_ξ'.det := by
        change (algebraMap (𝓞 E) E) (steinitzMatrix (eSteinitz ∘ ξ')).det = _
        rw [RingHom.map_det]
        rfl
      have hdet_mul : M_ξ'.det = T.det * M_ξ.det := by
        rw [hmat_eq, Matrix.det_mul]
      refine ⟨⟨hw_ne, hw_card⟩, T, T_inv, hTT_inv, hT_invT, hT_det_ne, hrel1, hrel2, ?_⟩
      rw [hw'_real, hw_real, hdet_M_ξ, hdet_M_ξ', hdet_mul]
      have hprod_mul :
          (∏ σ : E →+* ℂ, ‖σ (T.det * M_ξ.det)‖) =
            (∏ σ : E →+* ℂ, ‖σ T.det‖) * (∏ σ : E →+* ℂ, ‖σ M_ξ.det‖) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun σ _ => by rw [map_mul, norm_mul]
      rw [hprod_mul, mul_div_assoc]

end ExteriorAndFrameChange

end TruthMines.BmySteinitzGlobalSectionsAndDetDegree
